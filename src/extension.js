/**
 * Stage Manager — macOS-style window grouping sidebar for GNOME Shell (46+, ESM).
 */

import Meta from 'gi://Meta';
import St from 'gi://St';
import Clutter from 'gi://Clutter';
import GLib from 'gi://GLib';
import Shell from 'gi://Shell';

import * as Main from 'resource:///org/gnome/shell/ui/main.js';
import { Extension, gettext as _, ngettext } from 'resource:///org/gnome/shell/extensions/extension.js';


// Stage coordinates are PHYSICAL pixels, so every logical length below (and
// every user-facing "pixel" setting) is multiplied by scale_factor before use.
const THUMB_W = 170;   // reference width: sets the fan-out ratio and fallback aspect
const THUMB_H = 110;
const ICON_SIZE = 22;
const MAX_GROUPS = 8;
const TALL_STAGE_DISPLAY_HEIGHT = 1080; // Logical pixels, before the top panel.
const STAGE_COLUMN_MAX_WIDTH = 0.24; // fraction of the monitor width
const STAGE_COLUMN_WIDTH_PER_HEIGHT = 0.44;
const BELL_SIGMA = 0.9;   // tight: only 1-2 neighbors affected
const MAX_STACK = 3;
const STACK_H = 14;   // horizontal fan-out at THUMB_W; scaled proportionally
const STACK_V = 4;    // vertical offset at THUMB_W; scaled proportionally
// Safety floor only; must stay below the narrowest fit the settings allow (~57px)
// or it fights _thumbSize()'s own fit.
const MIN_THUMB_W = 48;
const MIN_VERTICAL_THUMB_SCALE = 0.68;
const VERTICAL_THUMB_HEIGHT_RATIO = 0.72;
const VERTICAL_STAGE_PREVIEW_SCALE = 0.9;
// Must match the padding of .stage-card-vertical and .stage-card in stylesheet.css.
const VERTICAL_CARD_PAD_X = 9;
const VERTICAL_CARD_PAD_Y = 6;
const STACK_TOP_PADDING = 24;
const STACK_BOTTOM_PADDING = 48;
const CARD_PAD_Y = 8;
const CARD_MARGIN = 8;    // breathing room between the card and the panel edges
const HIDE_POINTER_POLL_MS = 40;
const SCROLL_STEP = 55;   // wheel travel per notch
const PERSP_HEADROOM = 0.18;   // extra width to budget for a rotated card's projection
// Clamp window shape so an extreme window (sliver, ultrawide) can't produce an absurd card.
const THUMB_ASPECT_MIN = 0.7;
const THUMB_ASPECT_MAX = 2.4;
const CARD_REST_OPACITY = 190;    // resting card opacity
const VERTICAL_CARD_REST_OPACITY = 248;
const CARD_HOVER_OPACITY = 255;   // fully opaque at the centre of the bell curve
// Fallback stills are full-resolution textures, so only a handful are kept.
const MAX_SNAPSHOTS = 8;
const KEYBIND_NAME = 'toggle-sidebar';
const APP_DRAG_THRESHOLD = 18;    // logical px — past this, a press+release is a drag, not a click
// Last-resort geometry when the compositor reports no monitor at all (see _getMon).
const MON_FALLBACK = { x: 0, y: 0, width: 1920, height: 1080, index: 0 };


// ─── Helpers ────────────────────────────────────────────────────────────────

/** Primary monitor, from Meta.Display — Main.layoutManager.primaryMonitor is
 *  empty under gnome-remote-desktop (issue #8). Always carries `index`, which
 *  _fullscreen() needs. Never returns null. */
function _getMon() {
    const display = global.display;
    const primary = display.get_primary_monitor();
    const index = primary >= 0 ? primary : 0;   // -1 before the config is read

    if (display.get_n_monitors() > index) {
        const rect = display.get_monitor_geometry(index);
        return { x: rect.x, y: rect.y, width: rect.width, height: rect.height, index };
    }
    return Main.layoutManager.primaryMonitor ?? MON_FALLBACK;
}


function _isNormal(win) {
    if (!win) return false;
    if (win.get_window_type() !== Meta.WindowType.NORMAL) return false;
    if (win.skip_taskbar || win.is_attached_dialog()) return false;
    if (win.is_always_on_all_workspaces()) return false;
    return true;
}

function _nullCloneSources(actor) {
    if (!actor) return;
    if (actor instanceof Clutter.Clone)
        actor.set_source(null);
    for (const child of actor.get_children?.() ?? [])
        _nullCloneSources(child);
}

function _bellCurve(dist, sigma) {
    return Math.exp(-(dist * dist) / (2 * sigma * sigma));
}

/** Group windows by app ('apps' mode). Merged apps (drag-to-merge) fold into
 *  one group; every group carries `key` and `apps` so callers never branch. */
function _groupByApp(workspace, focusedWindow, mergeMap = new Map()) {
    const tracker = Shell.WindowTracker.get_default();
    const appMap = new Map();

    const allWins = workspace.list_windows().filter(w => _isNormal(w));
    const sorted = allWins.sort((a, b) =>
        (b.get_user_time() || 0) - (a.get_user_time() || 0)
    );

    let activeAppId = null;
    if (focusedWindow) {
        const fa = tracker.get_window_app(focusedWindow);
        if (fa) activeAppId = fa.get_id();
    }

    for (const win of sorted) {
        const app = tracker.get_window_app(win);
        if (!app) continue;
        const id = app.get_id();
        if (id === activeAppId) continue;

        if (!appMap.has(id))
            appMap.set(id, { app, windows: [] });
        appMap.get(id).windows.push(win);
    }

    const byGroup = new Map(); // resolved key -> { apps: [], windows: [] }
    for (const [appId, entry] of appMap) {
        const key = mergeMap.get(appId) ?? appId;
        if (!byGroup.has(key)) byGroup.set(key, { apps: [], windows: [] });
        const bucket = byGroup.get(key);
        bucket.apps.push(entry.app);
        bucket.windows.push(...entry.windows);
    }

    return [...byGroup.entries()].map(([key, g]) =>
        ({ key, app: g.apps[0], apps: g.apps, windows: g.windows }));
}


// ─── MaximizeToWorkspace ────────────────────────────────────────────────────

class MaximizeToWorkspace {
    constructor(settings) {
        this._settings = settings;
        this._sigSources = new Set();
        this._timers = [];
        this._moved = new Set();
        // win → origin Meta.Workspace, never an index — mutter reaps empty
        // workspaces, so a stored index can end up pointing at the wrong one.
        this._origin = new Map();
    }

    enable() {
        this._sig(global.window_manager, 'size-change', this._onSize.bind(this));
        this._sig(global.window_manager, 'destroy', (_wm, actor) => {
            const w = actor?.meta_window;
            if (w) {
                this._moved.delete(w);
                this._origin.delete(w);
            }
        });
    }

    disable() {
        this._sigSources.forEach(o => o.disconnectObject(this));
        this._sigSources.clear();
        this._timers.splice(0).forEach(id => GLib.source_remove(id));
        this._moved.clear();
        this._origin.clear();
    }

    _sig(o, s, cb) {
        o.connectObject(s, cb, this);
        this._sigSources.add(o);
    }

    /** Drop an id from this._timers once its source is gone. Every timeout is
     *  pushed to that array at creation so disable() can loop over the rest. */
    _untrackTimer(id) {
        const i = this._timers.indexOf(id);
        if (i >= 0) this._timers.splice(i, 1);
    }

    /** True while `ws` is still one of the live workspaces. */
    _workspaceAlive(ws) {
        if (!ws) return false;
        const wsm = global.workspace_manager;
        for (let i = 0; i < wsm.get_n_workspaces(); i++) {
            if (wsm.get_workspace_by_index(i) === ws) return true;
        }
        return false;
    }

    _onSize(_wm, actor, change) {
        const win = actor.meta_window;
        if (!win || !_isNormal(win)) return;

        if (change === Meta.SizeChange.MAXIMIZE) {
            // Only the outbound move is opt-in — a window already parked must
            // still be able to return even if the setting was since changed.
            if (this._settings.get_string('maximize-behavior') !== 'workspace') return;
            this._handleMaximize(win);
        } else if (change === Meta.SizeChange.UNMAXIMIZE) {
            this._handleUnmaximize(win);
        }
    }

    _handleMaximize(win) {
        if (this._moved.has(win)) return;

        const wsm = global.workspace_manager;
        const ci = wsm.get_active_workspace_index();
        const cws = wsm.get_workspace_by_index(ci);
        const siblings = cws.list_windows().filter(w => w !== win && _isNormal(w) && !w.minimized);
        if (siblings.length === 0) return;

        let ti = -1;
        for (let i = 0; i < wsm.get_n_workspaces(); i++) {
            if (i === ci) continue;
            if (wsm.get_workspace_by_index(i).list_windows().filter(w => w !== win && _isNormal(w)).length === 0) {
                ti = i; break;
            }
        }
        if (ti === -1) {
            wsm.append_new_workspace(false, global.get_current_time());
            ti = wsm.get_n_workspaces() - 1;
        }
        if (ti === ci) return;

        this._moved.add(win);
        this._origin.set(win, cws);
        win.change_workspace_by_index(ti, false);
        const id = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 50, () => {
            this._untrackTimer(id);
            const ws = wsm.get_workspace_by_index(ti);
            if (ws) { ws.activate(global.get_current_time()); win.activate(global.get_current_time()); }
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(id);
    }

    _handleUnmaximize(win) {
        const originWs = this._origin.get(win);
        if (!originWs) return;

        this._origin.delete(win);
        this._moved.delete(win);

        // The origin may be gone entirely (user closed all its windows and
        // mutter reaped it), in which case leave the window where it is.
        if (!this._workspaceAlive(originWs)) return;
        if (win.get_workspace() === originWs) return;

        win.change_workspace(originWs);
        const id = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 50, () => {
            this._untrackTimer(id);
            if (this._workspaceAlive(originWs)) {
                originWs.activate(global.get_current_time());
                win.activate(global.get_current_time());
            }
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(id);
    }
}


// ─── StageSidebar ───────────────────────────────────────────────────────────

class StageSidebar {
    constructor(settings) {
        this._settings = settings;
        this._sigSources = new Set();      // persistent signal sources (cleared in disable)
        this._cardSigSources = new Set();  // per-card signal sources (cleared each refresh)
        this._cards = [];
        this._panel = null;
        this._edge = null;
        this._box = null;
        this._scroll = null;
        this._timers = [];               // every live timeout id (drained in disable)
        this._refreshTimer = null;
        this._hideTimer = null;
        this._swapTimer = null;
        this._edgeTimer = null;          // pointer-dwell before an edge reveal
        this._overlapTimer = null;
        this._thumbnailBand = [0, 0];
        this._stageThumbnailFit = 1;
        this._visible = false;
        this._hovered = false;
        this._hoveredIdx = -1;
        this._keybindingAdded = false;

        // Cached HiDPI / theme state — recomputed on relevant signals.
        this._scaleFactor = 1;
        this._themeClass = '';     // '' (dark default) or 'light'

        // Group tracking ('groups' mode) — every group carries its workspace, so
        // a stage never pulls in or minimizes windows from another workspace.
        this._groups = [];          // [{ id, ws, windows: Set }]
        this._activeIds = new Map();   // Meta.Workspace → active group id
        this._nextGid = 0;
        this._newStageWindows = new WeakSet();
        this._switchingStage = false;

        // Windows whose next minimize/unminimize was caused by us during a swap
        // (consumed by the handlers, so it's never mistaken for the user's own action).
        this._expectMinimize = new Set();
        this._expectUnminimize = new Set();

        this._signature = null;     // fingerprint of what is currently rendered

        // Chrome registration state — the panel is re-registered when its
        // struts setting changes (see _applyChrome).
        this._chromeAdded = false;
        this._chromeStruts = false;

        // win → cached still, used only when the live actor is unusable at draw
        // time. Insertion-ordered, capped at MAX_SNAPSHOTS (oldest evicted).
        this._snapshots = new Map();

        this._appMergeMap = new Map();   // appId -> resolved merge-group key, see _groupByApp
        this._appDrag = null;            // in-flight drag-to-merge candidate, see _startAppDragCandidate

        // win → group id it was promoted out of by maximize-behavior='stage',
        // so unmaximize can put it back instead of stranding it in a lone stage.
        this._maxOrigin = new Map();
    }

    // ── Signal & timer tracking ─────────────────────────────────────────
    // Every signal must flow through _sig()/_cardSig() (connectObject, tracked
    // per-source) so disable() can disconnectObject(this) on each (EGO-L-003).

    _sig(obj, signal, cb) {
        obj.connectObject(signal, cb, this);
        this._sigSources.add(obj);
    }

    _cardSig(obj, signal, cb) {
        obj.connectObject(signal, cb, this);
        this._cardSigSources.add(obj);
    }

    _disconnectCardSigs() {
        this._cardSigSources.forEach(o => o.disconnectObject(this));
        this._cardSigSources.clear();
    }

    // ── Settings getters ──
    // User "pixel" settings are logical units (like CSS px) — scaled to stage
    // (physical) coordinates here.
    get _PANEL_W() {
        const configured = this._settings.get_int('sidebar-width') * this._scaleFactor;
        if (!this._FIT_STAGE_COLUMN) return configured;
        const { width, height } = _getMon();
        const responsive = Math.min(width * STAGE_COLUMN_MAX_WIDTH, height * STAGE_COLUMN_WIDTH_PER_HEIGHT);
        return Math.round(Math.max(configured, responsive));
    }
    get _SLIDE_MS() { return this._settings.get_int('animation-duration'); }
    get _HIDE_DELAY_MS() { return this._settings.get_int('auto-hide-delay'); }
    get _EDGE_W() { return this._settings.get_int('edge-trigger-width') * this._scaleFactor; }
    /** Pointer dwell before an edge reveal. A duration, so it is NOT scaled. */
    get _EDGE_DELAY_MS() { return this._settings.get_int('edge-trigger-delay'); }
    get _BASE_SCALE() {
        const configured = this._settings.get_int('card-base-scale') / 100.0;
        return this._FIT_STAGE_COLUMN ? Math.max(0.94, configured) : configured;
    }
    get _PERSP_ANGLE() { return this._settings.get_int('perspective-angle'); }
    get _POS() { return this._settings.get_string('stack-panel-position'); }
    /** Left/right stack the cards in a column; bottom lays them in a row.
     *  Everything position-dependent branches on this, not on _POS. */
    get _VERTICAL() { return this._POS !== 'bottom'; }
    get _STACK_X_ALIGN() {
        return this._POS === 'right' ? Clutter.ActorAlign.END : Clutter.ActorAlign.START;
    }
    get _FIT_STAGE_COLUMN() {
        return this._VERTICAL && this._settings.get_string('sidebar-mode') === 'groups';
    }
    get _RECENT_STAGE_LIMIT() {
        const logicalHeight = _getMon().height / this._scaleFactor;
        return logicalHeight >= TALL_STAGE_DISPLAY_HEIGHT ? 6 : 5;
    }
    get _REST_OPACITY() { return this._VERTICAL ? VERTICAL_CARD_REST_OPACITY : CARD_REST_OPACITY; }
    get _REST_ANGLE() { return this._VERTICAL ? 0 : this._PERSP_ANGLE * this._ROT_SIGN; }
    /** Perspective tilt direction — mirrored on the right so cards still
     *  face into the screen instead of away from it. */
    get _ROT_SIGN() { return this._POS === 'right' ? -1 : 1; }

    // ── Position-aware geometry (left = default; right mirrors, bottom rotates).
    // sidebar-width is the panel's THICKNESS on whichever edge it occupies. ──
    _panelSize(mon, topH) {
        return this._VERTICAL
            ? [this._PANEL_W, mon.height - topH]
            : [mon.width, this._PANEL_W];
    }
    _panelVisiblePos(mon, topH) {
        if (!this._VERTICAL) return [mon.x, mon.y + mon.height - this._PANEL_W];
        return [this._POS === 'right' ? mon.x + mon.width - this._PANEL_W : mon.x, mon.y + topH];
    }
    _panelHiddenPos(mon, topH) {
        if (!this._VERTICAL) return [mon.x, mon.y + mon.height];
        return [this._POS === 'right' ? mon.x + mon.width : mon.x - this._PANEL_W, mon.y + topH];
    }
    /** [x, y, w, h] of the edge trigger strip. */
    _edgeGeom(mon, topH) {
        const t = this._EDGE_W;
        return this._VERTICAL
            ? [this._POS === 'right' ? mon.x + mon.width - t : mon.x, mon.y + topH, t, mon.height - topH]
            : [mon.x, mon.y + mon.height - t, mon.width, t];
    }

    enable() {
        this._recomputeScale();
        this._recomputeThemeClass();
        this._loadAppMergeMap();
        this._build();
        this._wire();
        this._initGroups();
        this._addKeybinding();
        this._syncDesktopVisibility();
    }

    disable() {
        // Timers first — must run before any actor destroy so timer callbacks
        // can't fire against half-destroyed state.
        this._killRefreshTimer();
        this._killHideTimer();
        this._killSwapTimer();
        this._killEdgeTimer();
        this._overlapTimer = null;
        // Anything the named fields above did not cover.
        this._timers.splice(0).forEach(id => GLib.source_remove(id));
        // Keybinding before signals so the wm doesn't keep a stale handler.
        this._removeKeybinding();
        // Signals next (EGO-L-003).
        this._sigSources.forEach(o => o.disconnectObject(this));
        this._sigSources.clear();
        this._disconnectCardSigs();
        this._cancelAppDrag();
        // Then preview + card content (cards live inside _box).
        this._safeDestroyContent();
        this._cards = [];
        this._groups = [];
        this._activeIds.clear();
        this._expectMinimize.clear();
        this._expectUnminimize.clear();
        this._snapshots.clear();
        this._appMergeMap.clear();
        this._maxOrigin.clear();
        this._signature = null;
        // Explicit destroy for every actor created in _build() (EGO-L-002).
        // Destroy children before parents so set_child(null) calls don't dangle.
        if (this._box) {
            this._box.destroy();
            this._box = null;
        }
        if (this._scroll) {
            this._scroll.destroy();
            this._scroll = null;
        }
        if (this._panel) {
            Main.layoutManager.removeChrome(this._panel);
            this._panel.destroy();
            this._panel = null;
        }
        if (this._edge) {
            Main.layoutManager.removeChrome(this._edge);
            this._edge.destroy();
            this._edge = null;
        }
    }

    // ── Build UI ──

    _build() {
        const mon = _getMon();
        const topH = Main.panel ? Main.panel.height : 0;
        const vertical = this._VERTICAL;
        const [panelW, panelH] = this._panelSize(mon, topH);
        const [edgeX, edgeY, edgeW, edgeH] = this._edgeGeom(mon, topH);

        // Edge trigger — reactive by necessity, kept hidden except when needed
        // (_syncEdge), or it eats clicks/resize-grabs along the screen edge.
        this._edge = new St.Widget({
            reactive: true,
            style: 'background-color: transparent;',
        });
        this._edge.set_size(edgeW, edgeH);
        this._edge.set_position(edgeX, edgeY);
        Main.layoutManager.addChrome(this._edge, { trackFullscreen: false });
        this._sig(this._edge, 'enter-event', () => {
            if (this._desktopBlocked()) return;
            const delay = this._EDGE_DELAY_MS;
            if (delay <= 0) {
                this._revealFromEdge();
                return;
            }
            this._killEdgeTimer();
            this._edgeTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, delay, () => {
                this._untrackTimer(this._edgeTimer); this._edgeTimer = null;
                // The desktop can disappear during the edge dwell.
                if (!this._desktopBlocked()) this._revealFromEdge();
                return GLib.SOURCE_REMOVE;
            });
            this._timers.push(this._edgeTimer);
        });
        // Pointer left before the dwell elapsed — it was a brush-past, not an
        // intent to open (issue #2: apps with their own left-edge hover UI).
        this._sig(this._edge, 'leave-event', () => this._killEdgeTimer());

        // reactive MUST stay false (here and on the scroll view) — a reactive
        // full-height panel would swallow every click/scroll in its column.
        this._panel = new St.Widget({
            reactive: false,
            style: 'background-color: transparent;',
        });
        this._panel.set_size(panelW, panelH);
        this._panel.set_position(...this._panelHiddenPos(mon, topH));
        this._visible = false;
        this._applyChrome();

        // ScrollView → BoxLayout. EXTERNAL, not NEVER, on the scrolling axis —
        // NEVER gives the adjustment no range, so scrolling could never move it.
        // EXTERNAL keeps the range and just hides the bar. The axis follows the
        // edge: a bottom strip scrolls horizontally, a side column vertically.
        this._scroll = new St.ScrollView({
            reactive: false,
            overlay_scrollbars: true,
            hscrollbar_policy: vertical ? St.PolicyType.NEVER : St.PolicyType.EXTERNAL,
            vscrollbar_policy: vertical ? St.PolicyType.EXTERNAL : St.PolicyType.NEVER,
            clip_to_allocation: true,
        });
        this._scroll.set_size(panelW, panelH);
        this._panel.add_child(this._scroll);

        const sf = this._scaleFactor;
        // Unlike the panel and scroll view, the card column IS reactive — the
        // smallest region that fixes scrolling without swallowing clicks elsewhere.
        this._box = new St.BoxLayout({
            reactive: true,
            x_align: this._STACK_X_ALIGN,
            y_align: vertical ? Clutter.ActorAlign.START : Clutter.ActorAlign.CENTER,
            style: vertical
                ? `padding: ${Math.round(STACK_TOP_PADDING * sf)}px 0px ${Math.round(STACK_BOTTOM_PADDING * sf)}px; spacing: ${Math.round(10 * sf)}px;`
                : `padding: 0px ${Math.round(24 * sf)}px; spacing: ${Math.round(10 * sf)}px;`,
        });
        this._setOrientation(this._box, vertical);
        this._scroll.set_child(this._box);

        // Bound on the column, on each card (_wireCardEvents) and on the scroll
        // view — never rely on one alone, since the scroll view isn't reactive.
        this._sig(this._box, 'scroll-event', (_actor, event) => this._onScrollEvent(event));
        this._sig(this._scroll, 'scroll-event', (_actor, event) => this._onScrollEvent(event));
        this._sig(this._box, 'button-release-event', () => { this._endAppDragCandidate(); return Clutter.EVENT_PROPAGATE; });

        // Fires for events bubbling up from the reactive cards.
        this._sig(this._panel, 'enter-event', () => {
            this._hovered = true;
            return Clutter.EVENT_PROPAGATE;
        });
        this._sig(this._panel, 'leave-event', (_actor, event) => {
            // Ignore a leave when the pointer is only moving to another actor
            // inside the panel, or the preview/card scales tear down mid-gesture.
            if (this._insidePanel(this._crossingRelated(event)))
                return Clutter.EVENT_PROPAGATE;

            this._hovered = false;
            this._hoveredIdx = -1;
            this._resetAllCardScales();
            if (this._shouldAutoHide()) this._scheduleHide();
            return Clutter.EVENT_PROPAGATE;
        });
    }

    /** Whether the sidebar should claim a strut right now. Struts are
     *  geometry-based and can't animate, so only true while genuinely parked on screen. */
    _wantStruts() {
        return this._settings.get_boolean('sidebar-reserve-space') &&
               !this._settings.get_boolean('sidebar-auto-hide') &&
               this._visible && !this._desktopBlocked();
    }

    _windowCoversThumbnails() {
        const [offset, height] = this._thumbnailBand;
        if (!height) return false;
        const mon = _getMon();
        const top = Main.panel?.height ?? 0;
        const [x, panelY] = this._panelVisiblePos(mon, top);
        const [width] = this._panelSize(mon, top);
        const y = panelY + offset;
        return this._activeWs()?.list_windows().some(win => {
            if (win.get_window_type() !== Meta.WindowType.NORMAL ||
                win.minimized || !win.showing_on_its_workspace()) return false;
            const rect = win.get_frame_rect();
            return rect.x < x + width && rect.x + rect.width > x &&
                   rect.y < y + height && rect.y + rect.height > y;
        }) ?? false;
    }

    _shouldAutoHide() {
        return this._settings.get_boolean('sidebar-auto-hide') ||
            (!this._settings.get_boolean('sidebar-reserve-space') && this._windowCoversThumbnails());
    }

    _pointerOverSidebar() {
        const [x, y] = global.get_pointer();
        const mon = _getMon();
        const top = Main.panel?.height ?? 0;
        const contains = (left, upper, width, height) =>
            x >= left && x < left + width && y >= upper && y < upper + height;
        // Keep the sidebar open while the pointer is still on the reveal edge,
        // even when that part of the edge is beside an empty stretch of column.
        if (contains(...this._edgeGeom(mon, top))) return true;

        const containsActor = actor =>
            contains(...actor.get_transformed_position(), ...actor.get_transformed_size());
        return containsActor(this._scroll) &&
            this._cards.some(card => card.mapped && containsActor(card));
    }

    _revealFromEdge() {
        this._show();
        if (this._shouldAutoHide()) this._scheduleHide();
    }

    _queueOverlapCheck() {
        if (this._overlapTimer !== null) return;
        this._overlapTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 100, () => {
            this._untrackTimer(this._overlapTimer);
            this._overlapTimer = null;
            if (!this._desktopBlocked() && !this._settings.get_boolean('sidebar-auto-hide')) {
                if (this._shouldAutoHide()) {
                    if (this._visible && this._hideTimer === null) this._scheduleHide();
                } else {
                    this._killHideTimer();
                    if (!this._visible) this._show();
                }
            }
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(this._overlapTimer);
    }

    _watchWindowOverlap(win) {
        if (!win || win.get_window_type() !== Meta.WindowType.NORMAL) return;
        for (const signal of ['position-changed', 'workspace-changed'])
            this._sig(win, signal, () => this._queueOverlapCheck());
        this._sig(win, 'size-changed', () => {
            this._queueOverlapCheck();
            if (this._VERTICAL) this._scheduleRefresh();
        });
        this._sig(win, 'unmanaged', () => {
            win.disconnectObject(this);
            this._sigSources.delete(win);
            this._queueOverlapCheck();
        });
    }

    /** Re-register the panel's chrome with the struts setting it needs. addChrome()
     *  throws if already tracked, so untrack first; skip when the answer is unchanged. */
    _applyChrome() {
        if (!this._panel) return;
        const wanted = this._wantStruts();
        if (this._chromeAdded && this._chromeStruts === wanted) return;

        if (this._chromeAdded)
            Main.layoutManager.removeChrome(this._panel);
        Main.layoutManager.addChrome(this._panel, {
            trackFullscreen: false,
            affectsStruts: wanted,
        });
        this._chromeAdded = true;
        this._chromeStruts = wanted;
    }

    /** Scroll the card list. Bound on the scroll view and every card; EVENT_STOP
     *  from whichever fires first stops the other from moving the adjustment twice. */
    _onScrollEvent(event) {
        // The scrolling axis follows the edge — a bottom strip scrolls its
        // hadjustment, a side column its vadjustment.
        const adj = this._VERTICAL ? this._scroll?.vadjustment : this._scroll?.hadjustment;
        if (!adj) return Clutter.EVENT_PROPAGATE;

        // Legacy mice only report a direction; get_scroll_delta() only means
        // something for SMOOTH, so branch on direction first, not probe it.
        let delta = 0;
        const vertical = this._VERTICAL;
        const dir = event.get_scroll_direction();
        if (dir === Clutter.ScrollDirection.SMOOTH) {
            const [dx, dy] = event.get_scroll_delta();
            // A plain wheel reports only dy, so a bottom strip takes either axis.
            delta = vertical ? dy : (dx || dy);
        } else if (dir === Clutter.ScrollDirection.UP) {
            delta = -1;
        } else if (dir === Clutter.ScrollDirection.DOWN) {
            delta = 1;
        } else if (!vertical && dir === Clutter.ScrollDirection.LEFT) {
            delta = -1;
        } else if (!vertical && dir === Clutter.ScrollDirection.RIGHT) {
            delta = 1;
        }
        // A smooth-scroll gesture ends with a zero-delta event; let it through
        // instead of swallowing it.
        if (delta === 0) return Clutter.EVENT_PROPAGATE;

        const step = SCROLL_STEP * this._scaleFactor;
        const max = Math.max(0, adj.upper - adj.page_size);
        adj.value = Math.max(0, Math.min(max, adj.value + delta * step));
        return Clutter.EVENT_STOP;
    }

    /** Merge gesture: press starts a candidate, stage motion flags it as a
     *  drag past threshold, release on a different app card commits it. */
    _startAppDragCandidate(group, card) {
        this._cancelAppDrag();
        const [px, py] = global.get_pointer();
        this._appDrag = { group, card, startX: px, startY: py, moved: false };
        this._sig(global.stage, 'motion-event', (_a, event) => this._onAppDragMotion(event));
    }

    _onAppDragMotion(event) {
        if (!this._appDrag) return Clutter.EVENT_PROPAGATE;
        const [px, py] = event.get_coords();
        const dx = px - this._appDrag.startX;
        const dy = py - this._appDrag.startY;
        if (Math.hypot(dx, dy) > APP_DRAG_THRESHOLD * this._scaleFactor)
            this._appDrag.moved = true;
        return Clutter.EVENT_PROPAGATE;
    }

    /** Resolve a pending drag on release; true = consumed, caller skips its
     *  click-activate. Target is hit-tested live — Clutter's implicit grab means release always fires on the origin card, not the pointer's target. */
    _endAppDragCandidate() {
        const drag = this._appDrag;
        if (!drag) return false;
        this._cancelAppDrag();
        if (!drag.moved) return false;
        const releaseGroup = this._appCardGroupAtPointer();
        if (releaseGroup && releaseGroup !== drag.group) this._onDragCommit(drag.group, releaseGroup);
        return true;
    }

    /** Group under the pointer, or null over blank space. Walks up from the
     *  hit actor since the pick can land on a card's child, not the card itself. */
    _appCardGroupAtPointer() {
        const [px, py] = global.get_pointer();
        let actor = global.stage.get_actor_at_pos(Clutter.PickMode.ALL, px, py);
        while (actor) {
            if (actor._group) return actor._group;
            actor = actor.get_parent();
        }
        return null;
    }

    _cancelAppDrag() {
        this._appDrag = null;
        global.stage.disconnectObject(this);
    }

    _onDragCommit(sourceGroup, targetGroup) {
        for (const app of sourceGroup.apps) this._applyMerge(app.get_id(), targetGroup.key);
        this._saveAppMergeMap();
        this._scheduleRefresh();
    }

    /** The actor a crossing event is travelling to/from, if the event exposes one. */
    _crossingRelated(event) {
        return event?.get_related() ?? null;
    }

    _insidePanel(actor) {
        if (!actor || !this._panel) return false;
        return actor === this._panel || this._panel.contains(actor);
    }

    /** ease() property for the perspective tilt — Y axis for a column, X for a
     *  bottom strip, so the tilt always leans into the screen. */
    _rotProp(angle) {
        return this._VERTICAL ? { rotation_angle_y: angle } : { rotation_angle_x: angle };
    }

    /** `vertical` is deprecated in favor of `orientation` on GNOME 48+ — set
     *  whichever the running shell offers. */
    _setOrientation(box, vertical) {
        if ('orientation' in St.BoxLayout.prototype)
            box.orientation = vertical ? Clutter.Orientation.VERTICAL : Clutter.Orientation.HORIZONTAL;
        else
            box.vertical = vertical;
    }

    /** Only expose the edge trigger while the desktop can reveal the sidebar. */
    _syncEdge() {
        if (!this._edge) return;
        const wanted = !this._visible && !this._desktopBlocked();
        if (wanted) this._edge.show();
        else this._edge.hide();
    }

    // ── Layout rebuild (monitor / scale / size setting change) ───────────

    _rebuildLayout() {
        if (!this._panel || !this._edge || !this._scroll) return;
        const mon = _getMon();
        const topH = Main.panel ? Main.panel.height : 0;
        const vertical = this._VERTICAL;
        const [panelW, panelH] = this._panelSize(mon, topH);
        const [edgeX, edgeY, edgeW, edgeH] = this._edgeGeom(mon, topH);

        this._edge.set_size(edgeW, edgeH);
        this._edge.set_position(edgeX, edgeY);

        // The edge can change axis, not just size — re-apply orientation and the
        // scrolling axis so a left↔bottom switch doesn't keep the old ones.
        const sf = this._scaleFactor;
        this._setOrientation(this._box, vertical);
        this._box.x_align = this._STACK_X_ALIGN;
        this._box.y_align = vertical ? Clutter.ActorAlign.START : Clutter.ActorAlign.CENTER;
        this._box.set_style(vertical
            ? `padding: ${Math.round(STACK_TOP_PADDING * sf)}px 0px ${Math.round(STACK_BOTTOM_PADDING * sf)}px; spacing: ${Math.round(10 * sf)}px;`
            : `padding: 0px ${Math.round(24 * sf)}px; spacing: ${Math.round(10 * sf)}px;`);
        this._scroll.hscrollbar_policy = vertical ? St.PolicyType.NEVER : St.PolicyType.EXTERNAL;
        this._scroll.vscrollbar_policy = vertical ? St.PolicyType.EXTERNAL : St.PolicyType.NEVER;

        // Drop any in-flight slide first — it's aimed at the old edge and
        // would otherwise leave the panel at a stale offset.
        this._panel.remove_all_transitions();
        this._panel.set_size(panelW, panelH);
        this._panel.set_position(...(this._visible
            ? this._panelVisiblePos(mon, topH)
            : this._panelHiddenPos(mon, topH)));
        this._layoutStackViewport(panelW, panelH);
        this._syncEdge();

        if (this._visible) this._refresh();
        this._queueOverlapCheck();
    }

    _recomputeScale() {
        this._scaleFactor = St.ThemeContext.get_for_stage(global.stage).scale_factor || 1;
    }

    _recomputeThemeClass() {
        // GNOME 47+ exposes color_scheme; PREFER_LIGHT is the light variant.
        const cs = St.Settings.get().color_scheme;
        this._themeClass = (cs === St.SystemColorScheme.PREFER_LIGHT) ? 'light' : '';
    }

    // ── Wire signals ──

    _wire() {
        this._sig(global.window_manager, 'map', (_wm, actor) => {
            const win = actor?.meta_window;
            if (win) this._onWindowMap(win);
        });
        this._sig(global.window_manager, 'destroy', (_wm, actor) => {
            const win = actor?.meta_window;
            if (win) this._onWindowDestroy(win);
        });
        this._sig(global.window_manager, 'minimize', (_wm, actor) => {
            const win = actor?.meta_window;
            if (win) this._onWindowMinimize(win);
        });
        this._sig(global.window_manager, 'unminimize', (_wm, actor) => {
            const win = actor?.meta_window;
            if (win) this._onWindowUnminimize(win);
        });
        this._sig(global.window_manager, 'size-change', (_wm, actor, change) => {
            const win = actor?.meta_window;
            if (win) this._onWindowSizeChange(win, change);
        });

        for (const actor of global.get_window_actors())
            this._watchWindowOverlap(actor.meta_window);
        this._sig(global.display, 'window-created', (_display, win) => this._watchWindowOverlap(win));
        for (const signal of ['map', 'destroy', 'minimize', 'unminimize', 'size-change'])
            this._sig(global.window_manager, signal, () => this._queueOverlapCheck());
        this._sig(global.display, 'notify::focus-window', () => this._onStageFocus());
        this._sig(global.workspace_manager, 'active-workspace-changed', () => {
            this._initGroups();
            this._scheduleRefresh();
            this._queueOverlapCheck();
        });
        this._sig(global.workspace_manager, 'workspace-added', () => this._scheduleRefresh());
        this._sig(global.workspace_manager, 'workspace-removed', () => {
            // A dead workspace's stages would otherwise keep their windows alive forever.
            this._pruneDeadWorkspaces();
            this._scheduleRefresh();
        });
        this._sig(global.display, 'in-fullscreen-changed', () => this._syncDesktopVisibility());
        this._sig(Main.overview, 'showing', () => this._syncDesktopVisibility());
        this._sig(Main.overview, 'hidden', () => {
            this._onStageFocus();
            this._syncDesktopVisibility();
        });
        this._sig(Main.layoutManager, 'monitors-changed', () => this._rebuildLayout());

        const themeCtx = St.ThemeContext.get_for_stage(global.stage);
        this._sig(themeCtx, 'notify::scale-factor', () => {
            this._recomputeScale();
            this._rebuildLayout();
        });

        this._sig(St.Settings.get(), 'notify::color-scheme', () => {
            this._recomputeThemeClass();
            if (this._visible) this._refresh();
        });

        this._sig(this._settings, 'changed::sidebar-reserve-space', () => {
            this._applyChrome();
            this._queueOverlapCheck();
        });
        this._sig(this._settings, 'changed::sidebar-mode', () => {
            this._initGroups();
            this._rebuildLayout();
        });
        this._sig(this._settings, 'changed::app-merge-map', () => {
            this._loadAppMergeMap();
            if (this._visible) this._refresh();
        });

        this._sig(this._settings, 'changed::sidebar-width', () => this._rebuildLayout());
        this._sig(this._settings, 'changed::edge-trigger-width', () => this._rebuildLayout());
        this._sig(this._settings, 'changed::stack-panel-position', () => this._rebuildLayout());
        this._sig(this._settings, 'changed::sidebar-auto-hide', () => {
            if (this._settings.get_boolean('sidebar-auto-hide')) {
                if (!this._shouldForceShow()) this._scheduleHide();
                else if (this._shouldForceShow()) this._show();
            } else {
                this._queueOverlapCheck();
            }
            this._applyChrome();
        });
        this._sig(this._settings, 'changed::show-on-empty-workspace', () => {
            this._syncForceShow();
        });
        this._sig(this._settings, 'changed::show-app-icons', () => {
            if (this._visible) this._refresh();
        });
        this._sig(this._settings, 'changed::show-group-count', () => {
            if (this._visible) this._refresh();
        });
        this._sig(this._settings, 'changed::card-base-scale', () => {
            if (this._visible) this._refresh();
        });
        this._sig(this._settings, 'changed::perspective-angle', () => {
            if (this._visible) this._refresh();
        });
    }

    // ── Group management (for 'groups' mode) ─────────────────────────────

    _activeWs() {
        return global.workspace_manager.get_active_workspace();
    }

    /** Groups belonging to one workspace. */
    _groupsFor(ws) {
        return this._groups.filter(g => g.ws === ws);
    }

    /** Sync stages for the active workspace. Seeded from window state only the
     *  FIRST time a workspace becomes active, or switching back collapsed the user's arrangement. */
    _initGroups() {
        this._pruneDeadWorkspaces();
        this._reapMovedWindows();
        const ws = this._activeWs();
        if (!ws) return;

        if (this._groupsFor(ws).length === 0)
            this._seedGroups(ws);
        else
            this._adoptStrayWindows(ws);

        if (this._visible) this._refresh();
        this._syncForceShow();
    }

    _seedGroups(ws) {
        const allWins = ws.list_windows().filter(w => _isNormal(w));

        const visible = allWins.filter(w => !w.minimized);
        if (visible.length > 0) {
            const g = { id: this._nextGid++, ws, windows: new Set(visible) };
            this._groups.push(g);
            this._activeIds.set(ws, g.id);
        }

        const tracker = Shell.WindowTracker.get_default();
        const byApp = new Map();
        for (const win of allWins.filter(w => w.minimized)) {
            const app = tracker.get_window_app(win);
            const key = app ? app.get_id() : `_anon_${win.get_id()}`;
            if (!byApp.has(key)) byApp.set(key, []);
            byApp.get(key).push(win);
        }
        for (const [, wins] of byApp) {
            this._groups.push({ id: this._nextGid++, ws, windows: new Set(wins) });
        }
    }

    /** Fold windows that appeared on `ws` while it was off screen into its stages. */
    _adoptStrayWindows(ws) {
        const known = new Set();
        for (const g of this._groupsFor(ws)) {
            for (const win of g.windows) known.add(win);
        }

        const strays = ws.list_windows().filter(w => _isNormal(w) && !known.has(w));
        if (strays.length === 0) return;

        const visible = strays.filter(w => !w.minimized);
        if (visible.length > 0) {
            const active = this._ensureActiveGroup(ws);
            for (const win of visible) active.windows.add(win);
        }
        for (const win of strays.filter(w => w.minimized))
            this._groups.push({ id: this._nextGid++, ws, windows: new Set([win]) });
    }

    /** Forget stages whose workspace no longer exists. */
    _pruneDeadWorkspaces() {
        const wsm = global.workspace_manager;
        const live = new Set();
        for (let i = 0; i < wsm.get_n_workspaces(); i++)
            live.add(wsm.get_workspace_by_index(i));

        this._groups = this._groups.filter(g => live.has(g.ws));
        for (const ws of [...this._activeIds.keys()]) {
            if (!live.has(ws)) this._activeIds.delete(ws);
        }
    }

    _getActiveGroup(ws = this._activeWs()) {
        const id = this._activeIds.get(ws);
        if (id === undefined) return null;
        return this._groups.find(g => g.id === id) || null;
    }

    _ensureActiveGroup(ws = this._activeWs()) {
        let active = this._getActiveGroup(ws);
        if (!active) {
            active = { id: this._nextGid++, ws, windows: new Set() };
            this._groups.push(active);
            this._activeIds.set(ws, active.id);
        }
        return active;
    }

    _getInactiveGroups() {
        const ws = this._activeWs();
        const activeId = this._activeIds.get(ws);
        const groups = this._groups.filter(g =>
            g.ws === ws && g.id !== activeId && this._groupWindows(g).length > 0);
        if (this._FIT_STAGE_COLUMN) {
            const activationTime = group => this._groupWindows(group)[0]?.get_user_time() ?? 0;
            groups.sort((a, b) => (b.lastUsed ?? 0) - (a.lastUsed ?? 0) ||
                activationTime(b) - activationTime(a) || b.id - a.id);
        }
        return groups;
    }

    /** Windows of `group` still on its workspace, most recent first — a window
     *  dragged elsewhere is skipped rather than minimized/cloned from the wrong stage. */
    _groupWindows(group) {
        return [...group.windows]
            .filter(w => w.get_workspace() === group.ws)
            .sort((a, b) => (b.get_user_time() || 0) - (a.get_user_time() || 0));
    }

    _findGroupForWindow(win) {
        return this._groups.find(g => g.windows.has(win)) || null;
    }

    _isActiveGroup(group) {
        return !!group && this._activeIds.get(group.ws) === group.id;
    }

    // ── App merge/un-merge ('apps' mode) ─────────────────────────────

    _loadAppMergeMap() {
        const raw = this._settings.get_string('app-merge-map');
        let obj = {};
        // JSON.parse genuinely throws on malformed input (hand-edited dconf) —
        // the one deliberate exception to this file's zero-try-catch rule.
        try { obj = JSON.parse(raw); } catch (_e) { obj = {}; }
        this._appMergeMap = new Map(Object.entries(obj));
    }

    _saveAppMergeMap() {
        const obj = Object.fromEntries(this._appMergeMap);
        this._settings.set_string('app-merge-map', JSON.stringify(obj));
    }

    /** Point sourceAppId at targetKey, flattening anyone already pointing at
     *  sourceAppId onto targetKey — keeps every entry a single hop. Map-only; callers save once. */
    _applyMerge(sourceAppId, targetKey) {
        if (sourceAppId === targetKey) return;
        this._appMergeMap.set(sourceAppId, targetKey);
        for (const [appId, key] of [...this._appMergeMap]) {
            if (key === sourceAppId) this._appMergeMap.set(appId, targetKey);
        }
    }

    _mergeApp(sourceAppId, targetKey) {
        this._applyMerge(sourceAppId, targetKey);
        this._saveAppMergeMap();
    }

    _unmergeGroup(group) {
        if (group.apps.length <= 1) return;
        for (const app of group.apps) this._appMergeMap.delete(app.get_id());
        this._saveAppMergeMap();
    }

    _workspaceOf(win) {
        return win.get_workspace();
    }

    /** Drop `win` from a stage whose workspace it no longer lives on — otherwise
     *  it ends up a member of two stages at once. */
    _evictIfMoved(win) {
        const group = this._findGroupForWindow(win);
        if (!group) return;
        const ws = this._workspaceOf(win);
        if (ws && group.ws !== ws) {
            group.windows.delete(win);
            this._cleanupEmptyGroups();
        }
    }

    /** Sweep every stage for windows that have since changed workspace. */
    _reapMovedWindows() {
        for (const group of this._groups) {
            for (const win of [...group.windows]) {
                if (this._workspaceOf(win) !== group.ws) group.windows.delete(win);
            }
        }
        this._cleanupEmptyGroups();
    }

    _cleanupEmptyGroups() {
        this._groups = this._groups.filter(g => g.windows.size > 0);
        for (const [ws, id] of [...this._activeIds]) {
            if (!this._groups.some(g => g.id === id)) this._activeIds.delete(ws);
        }
    }

    _onWindowMinimize(win) {
        if (!_isNormal(win)) return;
        // Our own swap minimized this one — consume it, it is not the user
        // parking a window. (The swap already captured its snapshot.)
        if (this._expectMinimize.delete(win)) return;

        // Grab a still before the actor goes quiet — best-effort, the icon
        // fallback covers it if the compositor already unmapped the window.
        this._captureSnapshot(win);

        if (this._settings.get_string('sidebar-mode') === 'groups') {
            const ws = this._workspaceOf(win);
            this._evictIfMoved(win);
            const group = this._findGroupForWindow(win);
            if (ws && (!group || this._isActiveGroup(group))) {
                // A manually minimized window becomes its own recent stage.
                group?.windows.delete(win);
                this._groups.push({
                    id: this._nextGid++, ws, windows: new Set([win]),
                    lastUsed: GLib.get_monotonic_time(),
                });
                this._cleanupEmptyGroups();
            }
        }
        this._scheduleRefresh();
        this._syncForceShow();
    }

    _onWindowUnminimize(win) {
        if (!_isNormal(win)) return;
        // The window is live again, so its cached still is now stale.
        this._dropSnapshot(win);
        if (this._expectUnminimize.delete(win)) return;

        if (this._settings.get_string('sidebar-mode') === 'groups') {
            const ws = this._workspaceOf(win);
            if (!ws) return;
            this._evictIfMoved(win);
            const group = this._findGroupForWindow(win);
            if (this._FIT_STAGE_COLUMN && ws === this._activeWs() && group && !this._isActiveGroup(group)) {
                this._swapToGroup(group, win);
                return;
            }
            if (group && !this._isActiveGroup(group)) group.windows.delete(win);
            this._ensureActiveGroup(ws).windows.add(win);
            this._cleanupEmptyGroups();
        }
        this._scheduleRefresh();
        this._syncForceShow();
    }

    _onWindowMap(win) {
        if (!_isNormal(win)) return;
        if (this._settings.get_string('sidebar-mode') === 'groups') {
            // A window opening on another workspace belongs to THAT workspace's
            // stages, not the one currently on screen.
            const ws = win.get_workspace();
            if (ws && (!this._FIT_STAGE_COLUMN || !this._findGroupForWindow(win))) {
                this._ensureActiveGroup(ws).windows.add(win);
                if (this._FIT_STAGE_COLUMN && ws === this._activeWs()) {
                    // Background launches join the current stage until focused.
                    this._newStageWindows.add(win);
                    if (global.display.get_focus_window() === win) this._onStageFocus();
                }
            }
        }
        this._scheduleRefresh();
        this._syncForceShow();
    }

    _stageAppId(win) {
        const app = Shell.WindowTracker.get_default().get_window_app(win);
        return app && !app.is_window_backed() ? app.get_id() : win.get_wm_class();
    }

    _onStageFocus() {
        if (Main.overview.visible) return;
        const win = global.display.get_focus_window();
        if (!this._FIT_STAGE_COLUMN || this._switchingStage || !_isNormal(win)) {
            this._scheduleRefresh();
            return;
        }
        let group = this._findGroupForWindow(win);
        const ws = this._activeWs();
        if (!group || group.ws !== ws) {
            this._scheduleRefresh();
            return;
        }

        if (this._newStageWindows.delete(win) && this._isActiveGroup(group)) {
            const app = this._stageAppId(win);
            const otherWindows = this._groupWindows(group).filter(window => window !== win);
            if (app && otherWindows.length && !otherWindows.some(window => this._stageAppId(window) === app)) {
                // A newly focused app takes over the stage. A new window from an
                // app already present in the foreground stays with that app.
                let target = this._getInactiveGroups().find(stage =>
                    this._groupWindows(stage).some(window => this._stageAppId(window) === app));
                if (!target) {
                    target = { id: this._nextGid++, ws, windows: new Set() };
                    this._groups.push(target);
                }
                group.windows.delete(win);
                target.windows.add(win);
                group = target;
            }
        }

        if (!this._isActiveGroup(group)) this._swapToGroup(group, win);
        else {
            group.lastUsed = GLib.get_monotonic_time();
            this._scheduleRefresh();
        }
    }

    /** Opt-in (issue #10): maximizing gives a window a stage of its own and
     *  parks its former stage-mates as a card; unmaximizing returns it.
     *  Groups mode only — apps/workspaces modes derive their stages elsewhere. */
    _onWindowSizeChange(win, change) {
        if (!_isNormal(win)) return;
        // Only the outbound promotion is gated (same rule as maximize-to-
        // workspace): a window promoted earlier must still get home if the
        // setting or the mode changed while it was maximized.
        if (change === Meta.SizeChange.UNMAXIMIZE) { this._returnFromOwnGroup(win); return; }
        if (change !== Meta.SizeChange.MAXIMIZE) return;

        // One enum, so 'workspace' and 'stage' can no longer both fire — which
        // used to park the stage-mates and then strand an empty stage.
        if (this._settings.get_string('maximize-behavior') !== 'stage') return;
        if (this._settings.get_string('sidebar-mode') !== 'groups') return;
        this._promoteToOwnGroup(win);
    }

    _promoteToOwnGroup(win) {
        const group = this._findGroupForWindow(win);
        // Already alone on its stage — promoting would just renumber it.
        if (!group || this._groupWindows(group).length < 2) return;
        // _swapToGroup only acts on the active workspace, so promoting a
        // background stage would split it and never park anything.
        if (group.ws !== this._activeWs()) return;

        group.windows.delete(win);
        this._maxOrigin.set(win, group.id);
        const promoted = { id: this._nextGid++, ws: group.ws, windows: new Set([win]) };
        this._groups.push(promoted);
        this._swapToGroup(promoted);
    }

    _returnFromOwnGroup(win) {
        const originId = this._maxOrigin.get(win);
        if (originId === undefined) return;
        this._maxOrigin.delete(win);

        const origin = this._groups.find(g => g.id === originId);
        // The origin stage can be gone (its windows were all closed) or the
        // window dragged away since — leave it where it is rather than rebuild.
        if (!origin || origin.ws !== this._workspaceOf(win)) return;

        const promoted = this._findGroupForWindow(win);
        // Read before _cleanupEmptyGroups drops the emptied stage and its active id.
        const onPromoted = this._isActiveGroup(promoted);
        promoted?.windows.delete(win);
        origin.windows.add(win);
        this._cleanupEmptyGroups();
        // Only follow the window home if the user is still on its stage —
        // unmaximizing a parked window is bookkeeping, not a navigation request.
        if (onPromoted) this._swapToGroup(origin);
        else this._scheduleRefresh();
    }

    _onWindowDestroy(win) {
        this._expectMinimize.delete(win);
        this._expectUnminimize.delete(win);
        this._maxOrigin.delete(win);
        this._dropSnapshot(win);
        for (const group of this._groups) {
            group.windows.delete(win);
        }
        this._cleanupEmptyGroups();
        this._scheduleRefresh();
        this._syncForceShow();
    }

    _swapToGroup(targetGroup, preferredWindow = null) {
        const ws = this._activeWs();
        if (!targetGroup || targetGroup.ws !== ws) return;
        if (targetGroup.id === this._activeIds.get(ws)) return;


        const activeGroup = this._getActiveGroup(ws);
        if (activeGroup) activeGroup.lastUsed = GLib.get_monotonic_time();
        targetGroup.lastUsed = GLib.get_monotonic_time();
        this._activeIds.set(ws, targetGroup.id);
        this._switchingStage = true;
        try {
            for (const win of activeGroup ? this._groupWindows(activeGroup) : []) {
                if (win.minimized) continue;
                // Keep the last frame in case the application stops painting.
                this._captureSnapshot(win);
                this._expectMinimize.add(win);
                win.minimize();
            }

            const targetWins = this._groupWindows(targetGroup);
            for (const win of targetWins) {
                if (!win.minimized) continue;
                this._expectUnminimize.add(win);
                win.unminimize();
            }
            const focused = targetWins.includes(preferredWindow) ? preferredWindow : targetWins[0];
            focused?.activate(global.get_current_time());
        } finally {
            this._switchingStage = false;
        }

        // Safety net only: a compositor that refuses a minimize would otherwise
        // leave a stale expectation behind that swallows the user's next one.
        this._killSwapTimer();
        this._swapTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 2000, () => {
            this._untrackTimer(this._swapTimer); this._swapTimer = null;
            this._expectMinimize.clear();
            this._expectUnminimize.clear();
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(this._swapTimer);

        this._hovered = false;
        // Reuses the single _refreshTimer slot — killing it first means a swap
        // refresh and a debounced refresh can never both be queued.
        this._killRefreshTimer();
        this._refreshTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 120, () => {
            this._untrackTimer(this._refreshTimer); this._refreshTimer = null;
            if (this._visible) this._refresh();
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(this._refreshTimer);

        if (this._settings.get_boolean('sidebar-auto-hide') && !this._shouldForceShow())
            this._scheduleHide();
    }

    // ── Overview and fullscreen ──

    _fullscreen() {
        return global.display.get_monitor_in_fullscreen(_getMon().index);
    }

    _desktopBlocked() {
        return Main.overview.visible || this._fullscreen();
    }

    _syncDesktopVisibility() {
        if (!this._panel) return;
        if (this._desktopBlocked()) {
            this._killEdgeTimer();
            this._killHideTimer();
            this._visible = false;
            this._hovered = false;
            this._signature = null;
            this._panel.remove_all_transitions();
            this._panel.hide();
            this._panel.set_position(...this._panelHiddenPos(_getMon(), Main.panel?.height ?? 0));
            this._syncEdge();
            this._applyChrome();
        } else {
            this._panel.show();
            this._syncEdge();
            if (this._shouldForceShow() || !this._shouldAutoHide()) this._show();
            this._queueOverlapCheck();
        }
    }

    // ── Keybinding ──

    _addKeybinding() {
        Main.wm.addKeybinding(
            KEYBIND_NAME,
            this._settings,
            Meta.KeyBindingFlags.NONE,
            Shell.ActionMode.NORMAL | Shell.ActionMode.OVERVIEW,
            () => this._toggleVisible(),
        );
        this._keybindingAdded = true;
    }

    _removeKeybinding() {
        if (!this._keybindingAdded) return;
        Main.wm.removeKeybinding(KEYBIND_NAME);
        this._keybindingAdded = false;
    }

    _toggleVisible() {
        if (this._visible) this._hide();
        else this._show();
    }

    // ── Show / Hide ──

    // `_visible` alone gates entry — no separate `_animating` flag. Gating on
    // one meant a pointer returning mid-slide-out was dropped with nothing to retry.
    _show() {
        if (this._visible || !this._panel) return;
        if (this._desktopBlocked()) return;

        this._visible = true;
        this._killHideTimer();
        this._refresh();
        this._syncEdge();

        const [vx, vy] = this._panelVisiblePos(_getMon(), Main.panel ? Main.panel.height : 0);
        this._panel.remove_all_transitions();
        this._panel.ease({
            x: vx, y: vy,
            duration: this._SLIDE_MS,
            mode: Clutter.AnimationMode.EASE_OUT_QUAD,
            // Claimed only once settled — mid-slide would resize every window on every frame.
            onComplete: () => this._applyChrome(),
        });
    }

    _hide() {
        if (!this._visible || !this._panel) return;

        this._visible = false;
        this._killHideTimer();
        this._hovered = false;
        this._syncEdge();
        // Give the space back before moving, so windows reflow once rather than
        // tracking the panel across the screen.
        this._applyChrome();
        // Drop the fingerprint so the next reveal replays the entrance animation
        // instead of showing stale cards.
        this._signature = null;

        const [hx, hy] = this._panelHiddenPos(_getMon(), Main.panel ? Main.panel.height : 0);
        this._panel.remove_all_transitions();
        this._panel.ease({
            x: hx, y: hy,
            duration: this._SLIDE_MS,
            mode: Clutter.AnimationMode.EASE_OUT_QUAD,
        });
    }

    _scheduleHide() {
        if (this._hideTimer || !this._visible || !this._shouldAutoHide() || this._shouldForceShow()) return;
        let lastInside = GLib.get_monotonic_time();
        // Keep checking while revealed. Hover enter/leave signals may end on
        // the transparent column, or disappear when the cards are rebuilt.
        this._hideTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, HIDE_POINTER_POLL_MS, () => {
            const hide = this._shouldAutoHide() && !this._shouldForceShow();
            if (hide) {
                const now = GLib.get_monotonic_time();
                if (this._appDrag || this._pointerOverSidebar()) lastInside = now;
                if (now - lastInside < 1000 * this._HIDE_DELAY_MS) return GLib.SOURCE_CONTINUE;
            }
            this._untrackTimer(this._hideTimer); this._hideTimer = null;
            if (hide) this._hide();
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(this._hideTimer);
    }

    _scheduleRefresh() {
        // EGO-L-007: must remove any in-flight timer before re-arming. Inlined
        // (not via _killRefreshTimer) — shexli wants the remove textually adjacent.
        if (this._refreshTimer) { GLib.source_remove(this._refreshTimer); this._untrackTimer(this._refreshTimer); this._refreshTimer = null; }
        this._refreshTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 200, () => {
            this._untrackTimer(this._refreshTimer); this._refreshTimer = null;
            if (!this._hovered && (this._visible ||
                (!this._desktopBlocked() && !this._settings.get_boolean('sidebar-auto-hide'))))
                this._refresh();
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(this._refreshTimer);
    }

    // ── Render ──────────────────────────────────────────────────────────

    _layoutStackViewport(width, height) {
        // Center the visible column when it fits. If it overflows, start
        // at the top and give the scroll view the full available height.
        let offset = 0;
        if (this._VERTICAL) {
            // The box's preferred size can still reflect its previous children.
            const cards = this._box.get_children().filter(card => card.visible);
            const theme = this._box.get_theme_node();
            const cardsHeight = cards.reduce((total, card) => total + card.get_preferred_height(width)[1], 0);
            const spacing = Math.max(0, cards.length - 1) * theme.get_length('spacing');
            const top = theme.get_padding(St.Side.TOP);
            const bottom = theme.get_padding(St.Side.BOTTOM);
            const free = height - cardsHeight - spacing - top - bottom;
            // Center the cards inside the work area after reserving the margins.
            offset = Math.max(0, Math.floor(free / 2));
            this._thumbnailBand = cards.length
                ? [offset + top, Math.max(0, Math.min(cardsHeight + spacing, height - offset - top - bottom))]
                : [0, 0];
        } else {
            this._thumbnailBand = this._box.get_n_children() ? [0, height] : [0, 0];
        }
        this._scroll.set_position(0, offset);
        this._scroll.set_size(width, height - offset);
    }

    _refresh() {
        if (!this._box) return;

        const mode = this._settings.get_string('sidebar-mode');
        let groups = mode === 'groups' ? this._getInactiveGroups() : [];
        this._stageThumbnailFit = 1;
        if (this._FIT_STAGE_COLUMN) {
            groups = groups.slice(0, this._RECENT_STAGE_LIMIT);
            this._stageThumbnailFit = this._fitVerticalStages(groups) * VERTICAL_STAGE_PREVIEW_SCALE;
        }

        // Nothing to redraw? Then don't — every rebuild recreates a window clone
        // per thumbnail, and this runs on every focus change.
        const signature = this._renderSignature(mode, groups);
        if (signature === this._signature) return;
        this._signature = signature;

        // Cards about to be destroyed may be under the pointer with no leave-event
        // coming — tear down hover state here or `_hovered` sticks true forever.
        this._hovered = false;

        this._disconnectCardSigs();
        this._cards = [];
        this._hoveredIdx = -1;
        this._safeDestroyContent();

        if (mode === 'workspaces')
            this._refreshWorkspaces();
        else if (mode === 'apps')
            this._refreshApps();
        else if (mode === 'all-windows')
            this._refreshAllWindows();
        else
            this._refreshGroups(groups);

        this._layoutStackViewport(...this._panel.get_size());
        this._queueOverlapCheck();
        if (this._visible) this._animateCardsEntrance();
    }

    /** Fingerprint of everything _refresh() would draw, so a refresh is skipped
     *  when the result would be pixel-identical. */
    _renderSignature(mode, groups) {
        const parts = [
            mode, this._scaleFactor, this._themeClass, this._PANEL_W, this._POS,
            this._BASE_SCALE, this._PERSP_ANGLE,
            this._settings.get_boolean('show-app-icons') ? 1 : 0,
            this._settings.get_boolean('show-group-count') ? 1 : 0,
        ];

        // A card follows the front window's shape and, in a column, its size.
        const ids = wins => {
            const size = this._stackThumbSize(wins).join('x');
            return `${wins.map(w => w.get_id()).join('.')}@${size}`;
        };

        if (mode === 'workspaces') {
            const wsm = global.workspace_manager;
            const activeIdx = wsm.get_active_workspace_index();
            parts.push(activeIdx, this._settings.get_boolean('show-workspace-current') ? 1 : 0);
            for (let i = 0; i < wsm.get_n_workspaces(); i++) {
                const ws = wsm.get_workspace_by_index(i);
                parts.push(`${i}:${ids(ws.list_windows().filter(w => _isNormal(w)))}`);
            }
        } else if (mode === 'apps') {
            const groups = _groupByApp(this._activeWs(), global.display.get_focus_window(), this._appMergeMap);
            for (const g of groups)
                parts.push(`${g.key}:${ids(g.windows)}`);
        } else if (mode === 'all-windows') {
            // Each window is the front window of its own card.
            const wsm = global.workspace_manager;
            const focused = global.display.get_focus_window();
            parts.push(focused ? focused.get_id() : 0);
            for (let i = 0; i < wsm.get_n_workspaces(); i++) {
                const ws = wsm.get_workspace_by_index(i);
                if (!ws) continue;
                const wins = ws.list_windows().filter(w => _isNormal(w) && w !== focused);
                parts.push(`${i}:${wins.map(w => ids([w])).join('.')}`);
            }
        } else {
            for (const g of groups)
                parts.push(`${g.id}:${ids(this._groupWindows(g))}`);
        }
        return parts.join('|');
    }

    _refreshGroups(groups) {
        const shown = this._FIT_STAGE_COLUMN ? groups : groups.slice(0, MAX_GROUPS);
        for (const group of shown) {
            const card = this._makeGroupCard(group);
            if (card) { this._box.add_child(card); this._cards.push(card); }
        }
        if (!this._FIT_STAGE_COLUMN) this._addOverflowLabel(groups.length - shown.length);
    }

    _fitVerticalStages(groups) {
        if (!groups.length) return 1;

        const sf = this._scaleFactor;
        const theme = this._box.get_theme_node();
        const gaps = groups.length - 1;
        const gutters = theme.get_vertical_padding() + gaps * theme.get_length('spacing') +
            groups.length * (2 * VERTICAL_CARD_PAD_Y * sf + 1);
        const budget = Math.max(1, this._panel.height - gutters);
        const naturalHeight = groups.reduce((height, group) => {
            const windows = this._groupWindows(group);
            const [width, thumbHeight] = this._stackThumbSize(windows, 1);
            const [, step] = this._stackStep(width);
            return height + thumbHeight + (Math.min(windows.length, MAX_STACK) - 1) * step;
        }, 0);
        return Math.min(1, budget / naturalHeight);
    }

    _refreshApps() {
        const focusedWin = global.display.get_focus_window();
        const all = _groupByApp(this._activeWs(), focusedWin, this._appMergeMap);
        for (const group of all.slice(0, MAX_GROUPS)) {
            const card = this._makeAppCard(group);
            if (card) { this._box.add_child(card); this._cards.push(card); }
        }
        this._addOverflowLabel(all.length - MAX_GROUPS);
    }

    /** Every window on every workspace, one card each. Deliberately read-only —
     *  never minimizes/regroups/moves a window; click just activates and lets mutter switch workspace. */
    _refreshAllWindows() {
        const wsm = global.workspace_manager;
        const focused = global.display.get_focus_window();
        const n = wsm.get_n_workspaces();
        let shown = 0;
        let total = 0;

        for (let i = 0; i < n; i++) {
            const ws = wsm.get_workspace_by_index(i);
            if (!ws) continue;
            // The focused window is already in front of you — showing it would
            // just be a card of what you are looking at.
            const wins = ws.list_windows()
                .filter(w => _isNormal(w) && w !== focused)
                .sort((a, b) => (b.get_user_time() || 0) - (a.get_user_time() || 0));
            total += wins.length;
            if (wins.length === 0) continue;

            // Header only when at least one of this workspace's cards will fit,
            // or an empty heading is left dangling at the cap.
            if (shown >= MAX_GROUPS) continue;
            this._addWorkspaceHeader(i);

            for (const win of wins) {
                if (shown >= MAX_GROUPS) break;
                const card = this._makeWindowCard(win);
                if (card) { this._box.add_child(card); this._cards.push(card); shown++; }
            }
        }
        this._addOverflowLabel(total - shown);
    }

    /** Workspace heading in all-windows mode. Not pushed to `_cards` — it is a
     *  label, not a hover/bell-curve target (same rule as the overflow label). */
    _addWorkspaceHeader(wsIndex) {
        const text = _('Workspace %d').replace('%d', `${wsIndex + 1}`);
        if (this._box)
            this._box.add_child(new St.Label({
                text, reactive: false,
                x_align: Clutter.ActorAlign.CENTER,
                style_class: this._cls('stage-ws-header'),
            }));
    }

    /** A single-window card for all-windows mode. */
    _makeWindowCard(win) {
        const windows = [win];
        const card = this._wrapCard();
        const thumb = this._makeStackedThumb(windows);
        card.add_child(thumb);
        card._thumb = thumb;

        this._addCardIcons(card, thumb, windows);

        const idx = this._cards.length;
        this._wireCardEvents(card, thumb, idx);
        this._cardSig(card, 'button-release-event', () => {
            this._activateWindow(win);
            return Clutter.EVENT_STOP;
        });
        return card;
    }

    /** Bring one window to the front. mutter switches to its workspace itself,
     *  so no window is ever moved between workspaces here. */
    _activateWindow(win) {
        if (win.minimized) win.unminimize();
        win.activate(global.get_current_time());
        if (this._settings.get_boolean('sidebar-auto-hide')) this._scheduleHide();
        this._scheduleRefresh();
    }

    /** Show "+N" for stages beyond MAX_GROUPS instead of dropping them silently.
     *  Not pushed to `_cards` — it's a label, not a hover/bell-curve target. */
    _addOverflowLabel(hidden) {
        if (hidden <= 0) return;
        if (!this._box) return;
        this._box.add_child(new St.Label({
            text: `+${hidden}`,
            reactive: false,
            x_align: Clutter.ActorAlign.CENTER,
            style_class: this._cls('stage-overflow'),
        }));
    }

    _refreshWorkspaces() {
        const wsm = global.workspace_manager;
        const activeIdx = wsm.get_active_workspace_index();
        const n = wsm.get_n_workspaces();
        const showCurrent = this._settings.get_boolean('show-workspace-current');
        for (let i = 0; i < n; i++) {
            if (!showCurrent && i === activeIdx) continue;
            const ws = wsm.get_workspace_by_index(i);
            const wins = ws.list_windows().filter(w => _isNormal(w));
            if (wins.length === 0 && i !== activeIdx) continue;
            const card = this._makeWorkspaceCard(ws, wins, i, i === activeIdx);
            if (card) { this._box.add_child(card); this._cards.push(card); }
        }
    }

    _safeDestroyContent() {
        if (!this._box) return;
        _nullCloneSources(this._box);
        this._box.destroy_all_children();
    }

    // ── Entrance animation ──

    _animateCardsEntrance() {
        const base = this._BASE_SCALE;
        const angle = this._REST_ANGLE;

        for (let i = 0; i < this._cards.length; i++) {
            const card = this._cards[i];

            // Start invisible, shifted down
            card.set_opacity(0);
            card.translation_y = 24;
            card.set_scale(base * 0.82, base * 0.82);

            // Side cards stay flat; the bottom strip still tilts around X.
            if (this._VERTICAL) card.rotation_angle_y = angle;
            else card.rotation_angle_x = angle;

            card.ease({
                opacity: this._REST_OPACITY,
                translation_y: 0,
                scale_x: base,
                scale_y: base,
                duration: 300,
                delay: i * 55,
                mode: Clutter.AnimationMode.EASE_OUT_CUBIC,
            });
        }
    }

    // ── Card builders ───────────────────────────────────────────────────

    /** Card wrapper around the window thumbnail (see stylesheet.css).
     *  The only reactive actor in the sidebar — the panel passes input through. */
    _wrapCard() {
        const card = new St.BoxLayout({
            reactive: true,
            x_align: this._VERTICAL ? this._STACK_X_ALIGN : Clutter.ActorAlign.CENTER,
            style_class: this._cardStyle(),
        });
        // The bottom strip's icon row and workspace labels sit below thumbnails.
        this._setOrientation(card, true);
        // Keep the screen-facing edge anchored during entry and hover scaling.
        card.set_pivot_point(this._VERTICAL ? (this._POS === 'right' ? 1 : 0) : 0.5, 0.5);
        return card;
    }

    /** Build a style_class string with the active theme variant appended. */
    _cls(...names) {
        if (this._themeClass)
            return [...names, this._themeClass].join(' ');
        return names.join(' ');
    }

    _cardStyle(hovered = false) {
        const classes = ['stage-card'];
        if (this._VERTICAL) classes.push('stage-card-vertical');
        if (hovered) classes.push('stage-card-hover');
        return this._cls(...classes);
    }

    _addCardIcons(card, thumb, windows, apps = null) {
        if (!this._settings.get_boolean('show-app-icons')) return;
        if (!apps) {
            const tracker = Shell.WindowTracker.get_default();
            apps = windows.map(win => tracker.get_window_app(win));
        }
        const unique = new Map(apps.filter(Boolean).map(app => [app.get_id(), app]));
        if (!unique.size) return;

        const row = new St.BoxLayout({
            reactive: false,
            x_align: Clutter.ActorAlign.CENTER,
            style: this._VERTICAL ? 'spacing: 3px;' : 'margin-top: 5px; spacing: 4px;',
        });
        let iconSize = ICON_SIZE;
        let limit = unique.size;
        if (this._VERTICAL) {
            const sf = this._scaleFactor;
            const frame = thumb._frontLayer ?? thumb;
            const { width, height } = frame;
            const inset = 4 * sf;
            const spacing = 3 * sf;
            iconSize = Math.max(1, Math.floor(Math.min(26, (width - 2 * inset) / sf,
                (height - 2 * inset) / sf)));
            limit = Math.max(1, Math.floor((width - 2 * inset + spacing) / (iconSize * sf + spacing)));
            row.set_position((thumb._frontLayer?.x ?? 0) + inset,
                (thumb._frontLayer?.y ?? 0) + height - inset - iconSize * sf);
            thumb.add_child(row);
        } else {
            card.add_child(row);
        }

        for (const app of [...unique.values()].slice(0, limit))
            row.add_child(app.create_icon_texture(iconSize));
    }

    _makeGroupCard(group) {
        const windows = this._groupWindows(group);
        if (windows.length === 0) return null;

        const card = this._wrapCard();
        const thumb = this._makeStackedThumb(windows);
        card.add_child(thumb);
        card._thumb = thumb;

        this._addCardIcons(card, thumb, windows);

        const idx = this._cards.length;
        this._wireCardEvents(card, thumb, idx);

        this._cardSig(card, 'button-release-event', () => {
            this._swapToGroup(group);
            return Clutter.EVENT_STOP;
        });

        return card;
    }

    _makeAppCard(group) {
        const { windows } = group;
        const card = this._wrapCard();
        // Tagged so _appCardGroupAtPointer() can resolve a drag's drop target
        // by hit-testing, without trusting which card's own handler fired.
        card._group = group;
        const thumb = this._makeStackedThumb(windows);
        card.add_child(thumb);
        card._thumb = thumb;

        this._addCardIcons(card, thumb, windows, group.apps);

        const idx = this._cards.length;
        this._wireCardEvents(card, thumb, idx);

        this._cardSig(card, 'button-press-event', (_a, event) => {
            if (event.get_button() === 3 && group.apps.length > 1) {
                this._unmergeGroup(group);
                return Clutter.EVENT_STOP;
            }
            if (event.get_button() === 1) this._startAppDragCandidate(group, card);
            return Clutter.EVENT_PROPAGATE;
        });
        this._cardSig(card, 'button-release-event', () => {
            if (this._endAppDragCandidate()) return Clutter.EVENT_STOP;
            this._activateApp(group);
            return Clutter.EVENT_STOP;
        });

        return card;
    }

    _activateApp(group) {
        const { windows } = group;
        if (windows.length === 0) return;
        for (const win of windows) { if (win.minimized) win.unminimize(); }
        windows[0].activate(global.get_current_time());
        if (this._settings.get_boolean('sidebar-auto-hide')) this._scheduleHide();
        this._scheduleRefresh();
    }

    /** Fit a clone or still to the available size, optionally trimming outside the frame. */
    _makeWindowClone(win, maxW, maxH, maxScale = Infinity, trimFrame = false) {
        // Live clone preferred (works for minimized windows too, like alt-tab);
        // the cached still is only a fallback for a gone/unusable actor.
        const geom = this._windowGeometry(win) ?? this._snapshots.get(win);
        if (!geom) return null;

        const { aw, ah } = geom;
        const bounds = trimFrame ? this._frameBounds(win, aw, ah) : { x: 0, y: 0, width: aw, height: ah };
        const scale = Math.min(maxW / bounds.width, maxH / bounds.height, maxScale);

        const inner = geom.content
            ? new St.Widget({ reactive: false, content: geom.content })
            : new Clutter.Clone({ source: geom.actor, reactive: false });
        inner.set_size(Math.round(aw * scale), Math.round(ah * scale));
        if (bounds.width === aw && bounds.height === ah) return inner;

        const viewport = new St.Widget({ reactive: false, clip_to_allocation: true });
        viewport.set_size(Math.round(bounds.width * scale), Math.round(bounds.height * scale));
        inner.set_position(-Math.round(bounds.x * scale), -Math.round(bounds.y * scale));
        viewport.add_child(inner);
        return viewport;
    }

    _frameBounds(win, width, height) {
        const frame = win.get_frame_rect();
        const buffer = win.get_buffer_rect();
        if (buffer.width > 0 && buffer.height > 0) {
            const left = Math.max(0, frame.x - buffer.x);
            const top = Math.max(0, frame.y - buffer.y);
            const right = Math.min(buffer.width, frame.x + frame.width - buffer.x);
            const bottom = Math.min(buffer.height, frame.y + frame.height - buffer.y);
            if (right > left && bottom > top)
                return {
                    x: left * width / buffer.width,
                    y: top * height / buffer.height,
                    width: (right - left) * width / buffer.width,
                    height: (bottom - top) * height / buffer.height,
                };
        }
        return { x: 0, y: 0, width, height };
    }

    /** Size of `win`'s compositor actor — the whole thing, shadow included. */
    _windowGeometry(win) {
        const actor = win.get_compositor_private?.();
        if (!actor) return null;

        const [aw, ah] = actor.get_size();
        if (!(aw > 0) || !(ah > 0)) return null;

        return { aw, ah, actor, content: null };
    }

    /** Freeze win's appearance as a last-resort thumbnail for when its actor is
     *  gone by draw time. Call while still on screen; cache is capped, oldest evicted first. */
    _captureSnapshot(win) {
        const geom = this._windowGeometry(win);
        if (!geom) return;

        // Returns null when the actor has no drawable buffer; the icon
        // fallback covers that case.
        const content = geom.actor.paint_to_content(null);
        if (!content) return;
        this._snapshots.delete(win);   // re-insert so it counts as newest
        this._snapshots.set(win, { aw: geom.aw, ah: geom.ah, actor: null, content });
        while (this._snapshots.size > MAX_SNAPSHOTS)
            this._snapshots.delete(this._snapshots.keys().next().value);
    }

    _dropSnapshot(win) {
        this._snapshots.delete(win);
    }

    /** Clamp an aspect ratio into the range a card can sensibly display. */
    _clampAspect(ratio) {
        if (!(ratio > 0)) return null;
        return Math.min(THUMB_ASPECT_MAX, Math.max(THUMB_ASPECT_MIN, ratio));
    }

    /** Shape of what will actually be drawn, so the window fills its card
     *  (frame rect is only a fallback for a window with no actor yet). */
    _windowAspect(win) {
        const geom = this._windowGeometry(win) ?? this._snapshots.get(win);
        if (geom) {
            const bounds = this._VERTICAL ? this._frameBounds(win, geom.aw, geom.ah)
                : { width: geom.aw, height: geom.ah };
            return this._clampAspect(bounds.width / bounds.height);
        }
        const r = win.get_frame_rect();
        if (r && r.width > 0 && r.height > 0)
            return this._clampAspect(r.width / r.height);
        return null;
    }

    /** Shape of the display — what a maximized window looks like. */
    _monitorAspect() {
        const mon = _getMon();
        return (mon && this._clampAspect(mon.width / mon.height)) ??
               this._clampAspect(THUMB_W / THUMB_H);
    }

    /** Thumbnail size for a stack of `count` windows, derived from the sidebar
     *  width — a fixed THUMB_W doesn't fit once fan-out + card padding are added. */
    _thumbSize(count, aspect = null, scale = 1) {
        const sf = this._scaleFactor;
        const layers = Math.min(Math.max(count, 1), MAX_STACK);
        const perspective = 1 + (this._FIT_STAGE_COLUMN ? 0 : this._PERSP_ANGLE / 45) * PERSP_HEADROOM;
        const ratio = aspect ?? this._monitorAspect();

        // Fan-out is a fraction of the thumbnail, not a fixed offset, so
        // `size + (layers-1)·size·k ≤ budget` always has a solution.
        if (!this._VERTICAL) {
            // Bottom strip: the panel's thickness caps the HEIGHT, and width
            // follows the aspect. The icon row sits below the thumb, so it comes
            // out of the same budget.
            const iconRow = this._settings.get_boolean('show-app-icons')
                ? (ICON_SIZE + 5) * sf : 0;
            const budgetH = (this._PANEL_W - CARD_MARGIN * sf) / perspective -
                            2 * CARD_PAD_Y * sf - iconRow;
            const kv = STACK_V / THUMB_W;
            const fittedH = budgetH / (1 + (layers - 1) * kv);
            const h = Math.round(Math.max(MIN_THUMB_W * sf / THUMB_ASPECT_MAX, fittedH));
            return [Math.round(h * ratio), h];
        }

        const budget = (this._PANEL_W - CARD_MARGIN * sf) / perspective -
            2 * VERTICAL_CARD_PAD_X * sf;
        const k = STACK_H / THUMB_W;
        const fitted = Math.max(MIN_THUMB_W * sf, budget / (1 + (layers - 1) * k));

        // Fit each shape inside a common envelope. Portrait windows reach its
        // height limit before its width limit, so they don't dominate the column.
        const maxW = Math.max(MIN_THUMB_W * sf, fitted * scale);
        const maxH = maxW * VERTICAL_THUMB_HEIGHT_RATIO;
        const w = Math.round(Math.min(maxW, maxH * ratio));
        return [w, Math.round(w / ratio)];
    }

    _stackThumbSize(windows, fit = this._stageThumbnailFit) {
        const front = windows[0];
        if (!front) return this._thumbSize(0);

        let scale = 1;
        if (this._VERTICAL) {
            const { width, height } = front.get_frame_rect();
            const monitor = _getMon();
            if (width > 0 && height > 0 && monitor.width > 0 && monitor.height > 0) {
                // Relative window area determines the linear scale. Use 5% steps
                // to avoid rebuilding a thumbnail on every pixel of a resize.
                const relativeSize = Math.sqrt(width * height / (monitor.width * monitor.height));
                const fraction = Math.min(1, Math.round(relativeSize * 20) / 20);
                scale = MIN_VERTICAL_THUMB_SCALE + (1 - MIN_VERTICAL_THUMB_SCALE) * fraction;
            }
        }
        const size = this._thumbSize(windows.length, this._windowAspect(front), scale);
        return fit === 1 ? size : size.map(length => Math.max(1, Math.floor(length * fit)));
    }

    /** Per-layer stack offsets, kept proportional to the thumbnail size. */
    _stackStep(thumbW) {
        return [thumbW * (STACK_H / THUMB_W), thumbW * (STACK_V / THUMB_W)];
    }

    _makeStackedThumb(windows) {
        const sf = this._scaleFactor;
        const [tw, th] = this._stackThumbSize(windows);
        const [sh, sv] = this._stackStep(tw);
        const n = Math.min(windows.length, MAX_STACK);
        // An empty stage still renders one empty slot; `n - 1` would otherwise
        // give the container a negative fan-out and shrink it below the layer.
        const layers = Math.max(n, 1);
        const totalH = (layers - 1) * sh;
        const totalV = (layers - 1) * sv;
        const container = new St.Widget({ reactive: false });
        container.set_size(tw + totalH, th + totalV);

        // Render back → front: back cards fan out to the right
        for (let i = n - 1; i >= 0; i--) {
            const win = windows[i];
            const x = i * sh;
            const y = i * sv;
            const isFront = (i === 0);
            const layerOpacity = isFront ? 255 : Math.max(140, 210 - i * 30);

            const layer = new St.Widget({
                reactive: false,
                style_class: this._cls(isFront ? 'stage-thumb-layer' : 'stage-thumb-layer-back'),
                opacity: layerOpacity,
            });
            layer.set_size(tw, th);
            layer.set_position(x, y);

            const content = this._makeWindowClone(win, tw, th, Infinity, this._VERTICAL);
            if (content) {
                if (this._VERTICAL) {
                    // The visible frame defines the backing, including for narrow
                    // windows with a much larger client-side shadow buffer.
                    layer.set_size(content.width, content.height);
                    layer.set_position(x + (this._POS === 'right' ? tw - content.width : 0),
                        y + Math.round((th - content.height) / 2));
                } else {
                    content.set_position(Math.round((tw - content.width) / 2),
                        Math.round((th - content.height) / 2));
                }
                layer.add_child(content);
            } else {
                this._addIconFallback(layer, win, tw, th);
            }

            container.add_child(layer);
        }

        const children = container.get_children();
        container._frontLayer = children.length > 0 ? children[children.length - 1] : null;

        // Move the count clear of the application icons on side cards.
        if (windows.length > 1 && this._settings.get_boolean('show-group-count')) {
            const badge = new St.Label({
                text: `${windows.length}`,
                style_class: this._cls('stage-badge'),
                reactive: false,
            });
            container.add_child(badge);
            if (this._VERTICAL) {
                const [, width] = badge.get_preferred_width(-1);
                const front = container._frontLayer;
                badge.set_position((front?.x ?? 0) + Math.max(0, (front?.width ?? tw) - width - 4 * sf),
                    (front?.y ?? 0) + 4 * sf);
            } else {
                badge.set_position(4 * sf, th - 20 * sf);
            }
        }

        return container;
    }

    _addIconFallback(layer, win, tw, th) {
        const tracker = Shell.WindowTracker.get_default();
        const app = tracker.get_window_app(win);
        if (app) {
            const sf = this._scaleFactor;
            const iconSize = Math.max(1, Math.floor(Math.min(48, tw / sf, th / sf)));
            const iconPx = iconSize * sf;
            const icon = app.create_icon_texture(iconSize);
            icon.set_position((tw - iconPx) / 2, (th - iconPx) / 2);
            layer.add_child(icon);
        }
    }

    _makeWorkspaceCard(ws, wins, wsIndex, isCurrent) {
        const card = this._wrapCard();
        const thumb = this._makeStackedThumb(wins);
        card.add_child(thumb);
        card._thumb = thumb;

        // %d is substituted rather than interpolated so translators keep control
        // of word order.
        const wsName = isCurrent
            ? _('Workspace %d (current)').replace('%d', `${wsIndex + 1}`)
            : _('Workspace %d').replace('%d', `${wsIndex + 1}`);
        card.add_child(new St.Label({
            text: wsName,
            x_align: Clutter.ActorAlign.CENTER,
            style_class: this._cls(isCurrent ? 'stage-ws-label-current' : 'stage-ws-label'),
        }));
        if (wins.length > 0) {
            card.add_child(new St.Label({
                text: ngettext('%d window', '%d windows', wins.length)
                    .replace('%d', `${wins.length}`),
                x_align: Clutter.ActorAlign.CENTER,
                style_class: this._cls('stage-ws-meta'),
            }));
        }

        const idx = this._cards.length;
        this._wireCardEvents(card, thumb, idx);
        this._cardSig(card, 'button-release-event', () => {
            if (!isCurrent) ws.activate(global.get_current_time());
            if (this._settings.get_boolean('sidebar-auto-hide')) this._scheduleHide();
            this._scheduleRefresh();
            return Clutter.EVENT_STOP;
        });
        return card;
    }

    // ── Bell curve scaling ──────────────────────────────────────────────

    /** Ease all cards back to resting state. Eases rather than snaps — snapping
     *  cancelled a card's own in-flight leave-event ease, causing a visible jump. */
    _resetAllCardScales() {
        const base = this._BASE_SCALE;
        const angle = this._REST_ANGLE;
        for (const card of this._cards) {
            card.ease({
                scale_x: base, scale_y: base,
                opacity: this._REST_OPACITY,
                ...this._rotProp(angle),
                duration: 200,
                mode: Clutter.AnimationMode.EASE_OUT_QUAD,
            });
        }
    }

    /** Bell curve: hovered card scales to 1.0 and goes flat; only 1-2 neighbors
     *  are affected (tight sigma). */
    _applyBellCurve(hoveredIdx) {
        const base = this._BASE_SCALE;
        const angle = this._REST_ANGLE;
        const restOpacity = this._REST_OPACITY;

        for (let i = 0; i < this._cards.length; i++) {
            const dist = Math.abs(i - hoveredIdx);
            const factor = _bellCurve(dist, BELL_SIGMA);
            const s = base + (1.0 - base) * factor;
            const op = Math.round(
                restOpacity + (CARD_HOVER_OPACITY - restOpacity) * factor);
            // Perspective: hovered card goes flat, distant ones keep full angle.
            const rot = angle * (1.0 - factor);

            this._cards[i].ease({
                scale_x: s, scale_y: s,
                opacity: op,
                ...this._rotProp(rot),
                duration: 180,
                mode: Clutter.AnimationMode.EASE_OUT_QUAD,
            });
        }
    }

    // ── Card events ─────────────────────────────────────────────────────

    _wireCardEvents(card, thumb, cardIdx) {
        // Cards are the only reactive actors in the sidebar, so the wheel has to
        // be handled here — not just on the (non-reactive) scroll view.
        this._cardSig(card, 'scroll-event', (_actor, event) => this._onScrollEvent(event));

        this._cardSig(card, 'enter-event', () => {
            this._hovered = true;
            this._hoveredIdx = cardIdx;

            this._applyBellCurve(cardIdx);

            // Glow on front layer + highlight card pill — use style classes
            // so light/dark theme variants apply.
            const front = thumb._frontLayer;
            if (front)
                front.set_style_class_name(this._cls('stage-thumb-layer-front-hover'));
            card.set_style_class_name(this._cardStyle(true));

        });

        this._cardSig(card, 'leave-event', (_actor, event) => {
            this._hoveredIdx = -1;
            this._resetAllCardScales();

            // Restore base style classes
            const front = thumb._frontLayer;
            if (front)
                front.set_style_class_name(this._cls('stage-thumb-layer'));
            card.set_style_class_name(this._cardStyle());


            // Auto-hide is driven from the cards too, since they're the only
            // reactive actors now — both this and the panel's handler running is harmless.
            if (!this._insidePanel(this._crossingRelated(event))) {
                this._hovered = false;
                if (this._shouldAutoHide()) this._scheduleHide();
            }
        });
    }

    // ── Util ──
    // Per-timer kill helpers — named explicitly so shexli (EGO-L-004) can trace
    // GLib.source_remove(this._fooTimer) statically.

    _untrackTimer(id) {
        const i = this._timers.indexOf(id);
        if (i >= 0) this._timers.splice(i, 1);
    }

    _killRefreshTimer() {
        if (this._refreshTimer) { GLib.source_remove(this._refreshTimer); this._untrackTimer(this._refreshTimer); this._refreshTimer = null; }
    }

    _killHideTimer() {
        if (this._hideTimer) { GLib.source_remove(this._hideTimer); this._untrackTimer(this._hideTimer); this._hideTimer = null; }
    }

    _killSwapTimer() {
        if (this._swapTimer) { GLib.source_remove(this._swapTimer); this._untrackTimer(this._swapTimer); this._swapTimer = null; }
    }

    _killEdgeTimer() {
        if (this._edgeTimer) { GLib.source_remove(this._edgeTimer); this._untrackTimer(this._edgeTimer); this._edgeTimer = null; }
    }

    // ── Show-on-empty-workspace ──────────────────────────────────────────

    /**
      * Whether the active workspace has any visible (non-minimized) normal
      * windows. Returns false when every window is minimized, i.e. the user
      * is looking at bare wallpaper.
      */
    _wsHasVisibleWindows() {
        const ws = this._activeWs();
        if (!ws) return false;
        return ws.list_windows().some(w => _isNormal(w) && !w.minimized);
    }

    /**
      * Whether the sidebar should be force-shown right now, overriding
      * auto-hide. True only when ALL of:
      *   1. The 'show-on-empty-workspace' setting is on.
      *   2. The sidebar is enabled.
      *   3. The active workspace has no visible (non-minimized) normal windows.
      * Works in all 3 sidebar modes (groups, apps, workspaces).
      */
    _shouldForceShow() {
        return this._settings.get_boolean('show-on-empty-workspace') &&
            !this._wsHasVisibleWindows();
    }

    /**
      * Re-evaluate whether force-show should kick in or recede. Called on
      * every state change that could flip the answer: workspace switch,
      * minimize, unminimize, window map/destroy, and setting toggle.
      */
    _syncForceShow() {
        if (this._desktopBlocked()) return;

        if (this._shouldForceShow()) {
            // Empty desktop — make sure sidebar is visible.
            this._killHideTimer();
            if (!this._visible) this._show();
        } else if (this._settings.get_boolean('sidebar-auto-hide') &&
            this._visible && !this._hovered) {
            // Desktop is no longer empty and auto-hide is on — recede.
            this._scheduleHide();
        }
    }
}


// ─── ArcSidebar ─────────────────────────────────────────────────────────────
// Carousel-style sidebar; owns its own actors/settings/timers/signals, never
// shares state with StageSidebar. Spec: docs/superpowers/specs/2026-07-30-arc-sidebar-design.md.

const ARC_BASE_GRID_W    = 158;
const ARC_BASE_GRID_H    = 89;
const ARC_BASE_ICON_SIZE = 42;
const ARC_ICON_OVL       = 20;
const ARC_PAD_H          = 12;
const ARC_MAX_ANGLE      = 52;
const ARC_SCROLL_FRICTION = 0.82;
const ARC_SCROLL_MIN_VEL  = 0.005;
const ARC_DRAG_THRESHOLD  = 18;   // logical px — scaled by _scaleFactor before use
const ARC_GHOST_SIZE      = 100;  // logical px — scaled by _scaleFactor before use
const ARC_RADIUS_RATIO   = 0.48;  // fraction of workarea height/width
const ARC_MIN_RADIUS     = 200;   // logical px floor for a degenerate (very short) workarea

const ARC_KEYBINDINGS = [
    'toggle-sidebar',
    'keybinding-arc-next',
    'keybinding-arc-prev',
    'keybinding-arc-activate',
    'keybinding-arc-close',
];

class ArcSidebar {
    constructor(settings) {
        this._settings = settings;
        this._sigSources = new Set();
        this._cardSigSources = new Set();

        this._monitor = null;
        this._isVisible = false;
        this._persistMode = false;
        this._persistEnabled = false;
        this._scaleFactor = 1;

        this._timers = [];               // every live timeout id (drained in disable)
        this._hideTimer = null;
        this._physicsTimer = null;
        this._persistTimer = null;
        this._scrollTimer = null;
        this._refreshTimer = null;
        this._dragPollTimer = null;
        this._edgeTimer = null;          // pointer-dwell before an edge reveal

        this._groups = [];
        this._offset = 0;
        this._velocity = 0;
        this._containers = [];
        this._drag = null;
        this._dragGhost = null;

        this._mergeMap = new Map();
        this._orderMap = new Map();
        this._groupStates = new Map();

        this._panel = null;
        this._edge = null;
        this._geo = null;

        this._boundKeys = [];
    }

    enable() {
        this._scaleFactor = St.ThemeContext.get_for_stage(global.stage).scale_factor || 1;
        this._monitor = this._pickMonitor();
        this._loadMergeMap();
        this._loadOrderMap();
        this._loadConfig();
        this._buildUI();
        this._addKeybindings();

        this._sig(global.display, 'notify::focus-window', () => {
            this._trackFocus();
            this._scheduleRefresh();
        });
        this._sig(Main.layoutManager, 'monitors-changed', () => this._rebuild());
        this._sig(this._settings, 'changed', (_s, key) => {
            if (key === 'arc-order-map') { this._loadOrderMap(); this._scheduleRefresh(); }
            else if (key === 'arc-merge-map') { this._loadMergeMap(); this._scheduleRefresh(); }
            else if (key === 'arc-persistent-mode') {
                this._persistEnabled = this._settings.get_boolean('arc-persistent-mode');
                if (this._persistEnabled) this._armPersistTimer();
                else { this._killPersistTimer(); this._persistMode = false; }
            }
            else if (ARC_KEYBINDINGS.includes(key)) { this._removeKeybindings(); this._addKeybindings(); }
            else this._rebuild();
        });

        this._scheduleRefresh();
        if (this._settings.get_boolean('arc-persistent-mode')) this._armPersistTimer();
    }

    disable() {
        this._cancelDrag();
        this._removeKeybindings();
        this._killHideTimer();
        this._killPhysicsTimer();
        this._killScrollTimer();
        this._killPersistTimer();
        this._killRefreshTimer();
        this._killEdgeTimer();
        this._killCardTimers();
        // Anything the named fields above did not cover.
        this._timers.splice(0).forEach(id => GLib.source_remove(id));

        this._sigSources.forEach(o => o.disconnectObject(this));
        this._sigSources.clear();
        this._disconnectCardSigs();

        this._destroyUI();
        this._settings = null;
    }

    // ── Signal / timer helpers (same pattern as StageSidebar, EGO-L-003/004) ──

    _sig(obj, signal, cb) {
        obj.connectObject(signal, cb, this);
        this._sigSources.add(obj);
    }

    _cardSig(obj, signal, cb) {
        obj.connectObject(signal, cb, this);
        this._cardSigSources.add(obj);
    }

    _disconnectCardSigs() {
        this._cardSigSources.forEach(o => o.disconnectObject(this));
        this._cardSigSources.clear();
    }

    _untrackTimer(id) {
        const i = this._timers.indexOf(id);
        if (i >= 0) this._timers.splice(i, 1);
    }

    _killHideTimer() { if (this._hideTimer) { GLib.source_remove(this._hideTimer); this._untrackTimer(this._hideTimer); this._hideTimer = null; } }
    _killPhysicsTimer() { if (this._physicsTimer) { GLib.source_remove(this._physicsTimer); this._untrackTimer(this._physicsTimer); this._physicsTimer = null; } }
    _killScrollTimer() { if (this._scrollTimer) { GLib.source_remove(this._scrollTimer); this._untrackTimer(this._scrollTimer); this._scrollTimer = null; } }
    _killPersistTimer() { if (this._persistTimer) { GLib.source_remove(this._persistTimer); this._untrackTimer(this._persistTimer); this._persistTimer = null; } }
    _killRefreshTimer() { if (this._refreshTimer) { GLib.source_remove(this._refreshTimer); this._untrackTimer(this._refreshTimer); this._refreshTimer = null; } }
    _killDragPollTimer() { if (this._dragPollTimer) { GLib.source_remove(this._dragPollTimer); this._untrackTimer(this._dragPollTimer); this._dragPollTimer = null; } }
    _killEdgeTimer() { if (this._edgeTimer) { GLib.source_remove(this._edgeTimer); this._untrackTimer(this._edgeTimer); this._edgeTimer = null; } }

    _killCardTimers() {
        this._containers.forEach(c => this._killGridTimers(c._grid));
    }

    /** Drop a grid's fan/close timeouts. Also what its 'destroy' handler runs,
     *  so a card that goes away on its own takes its timeouts with it. */
    _killGridTimers(g) {
        if (!g) return;
        if (g._fanTimer) { GLib.source_remove(g._fanTimer); this._untrackTimer(g._fanTimer); g._fanTimer = null; }
        if (g._closeTimer) { GLib.source_remove(g._closeTimer); this._untrackTimer(g._closeTimer); g._closeTimer = null; }
    }

    _armPersistTimer() {
        this._killPersistTimer();
        this._persistTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 500, () => {
            this._checkPersistence();
            return GLib.SOURCE_CONTINUE;
        });
        this._timers.push(this._persistTimer);
    }

    // ── Filled in by later tasks ──

    _pickMonitor() { return _getMon(); }

    _loadMergeMap() {
        const raw = this._settings.get_string('arc-merge-map');
        try {
            this._mergeMap = new Map(Object.entries(JSON.parse(raw)));
        } catch (_) {
            this._mergeMap = new Map();
        }
        // Repair maps from versions that folded a group key back in as an app id:
        // drop those phantom entries (no app id contains the join separator),
        // then collapse the duplicate segments they left behind.
        for (const [aId, gKey] of [...this._mergeMap]) {
            if (aId.includes('|')) this._mergeMap.delete(aId);
            else this._mergeMap.set(aId, [...new Set(gKey.split('|'))].sort().join('|'));
        }
    }

    _saveMergeMap() {
        this._settings.set_string('arc-merge-map', JSON.stringify(Object.fromEntries(this._mergeMap)));
    }

    _loadOrderMap() {
        const raw = this._settings.get_string('arc-order-map');
        try {
            this._orderMap = new Map(Object.entries(JSON.parse(raw)).map(([k, v]) => [k, Number(v)]));
        } catch (_) {
            this._orderMap = new Map();
        }
    }

    _saveOrderMap() {
        this._settings.set_string('arc-order-map', JSON.stringify(Object.fromEntries(this._orderMap)));
    }

    _mergeApps(sourceAppId, targetAppId) {
        const targetKey = this._mergeMap.get(targetAppId) ?? targetAppId;
        // Seed with the target's app id, never its group key: a key is a join of
        // ids, so folding one back in as an id doubles the key on every merge.
        const members = new Set([targetAppId, sourceAppId]);
        this._mergeMap.forEach((gKey, aId) => { if (gKey === targetKey) members.add(aId); });
        const newKey = [...members].sort().join('|');
        members.forEach(aId => this._mergeMap.set(aId, newKey));
        this._saveMergeMap();
    }

    _unmergeApp(appId) {
        this._mergeMap.delete(appId);
        const counts = new Map();
        this._mergeMap.forEach(gKey => counts.set(gKey, (counts.get(gKey) ?? 0) + 1));
        const toDelete = [];
        this._mergeMap.forEach((gKey, aId) => { if ((counts.get(gKey) ?? 0) <= 1) toDelete.push(aId); });
        toDelete.forEach(aId => this._mergeMap.delete(aId));
        this._saveMergeMap();
    }

    _buildGroups() {
        const workspace = global.workspace_manager.get_active_workspace();
        const tracker   = Shell.WindowTracker.get_default();
        const byApp     = new Map();

        workspace.list_windows().forEach(win => {
            if (!_isNormal(win)) return;
            const app = tracker.get_window_app(win);
            if (!app) return;
            const id = app.get_id();
            if (!byApp.has(id)) byApp.set(id, { app, windows: [] });
            byApp.get(id).windows.push(win);
        });

        const byGroup = new Map();
        byApp.forEach(({ app, windows }, appId) => {
            const groupKey = this._mergeMap.get(appId) ?? appId;
            if (!byGroup.has(groupKey)) byGroup.set(groupKey, { appIds: [], apps: [], windows: [], key: groupKey });
            const g = byGroup.get(groupKey);
            g.appIds.push(appId);
            g.apps.push(app);
            g.windows.push(...windows);
        });

        this._groups = [...byGroup.values()].map(g => {
            g.appIds.sort();
            g.app = g.apps[0];
            return g;
        });

        const liveAppIds = new Set(byApp.keys());
        this._groupStates.forEach((_, id) => { if (!liveAppIds.has(id)) this._groupStates.delete(id); });

        this._groups.sort((a, b) => {
            const oa = this._orderMap.has(a.key) ? this._orderMap.get(a.key) : Number.MAX_SAFE_INTEGER;
            const ob = this._orderMap.has(b.key) ? this._orderMap.get(b.key) : Number.MAX_SAFE_INTEGER;
            return oa - ob;
        });

        this._offset = Math.max(0, Math.min(this._offset, this._groups.length - 1));

        const focused = global.display.get_focus_window();
        if (focused) {
            this._groups.forEach(g => {
                const fi = g.windows.indexOf(focused);
                if (fi > 0) {
                    g.windows.splice(fi, 1);
                    g.windows.unshift(focused);
                    const fApp = Shell.WindowTracker.get_default().get_window_app(focused);
                    if (fApp) g.app = fApp;
                }
            });
        }
    }

    _loadConfig() {
        const s   = this._settings;
        const pct = s.get_int('arc-card-scale') / 100;

        this._gW        = Math.round(ARC_BASE_GRID_W * pct * this._scaleFactor);
        this._gH        = Math.round(ARC_BASE_GRID_H * pct * this._scaleFactor);
        this._iS        = Math.round(ARC_BASE_ICON_SIZE * pct * this._scaleFactor);
        this._panelSize = Math.ceil(this._gW * 1.12 + ARC_PAD_H * this._scaleFactor * 2);
        this._cxOffset  = ARC_PAD_H * this._scaleFactor + this._gW / 2;
        this._angleStep = s.get_int('arc-angle-step');
        this._hideDelay = s.get_int('auto-hide-delay');
        this._scrollStep = this._mapSpeed(s.get_int('arc-scroll-speed'));
        this._pos       = s.get_string('arc-panel-position');
        this._persistEnabled = s.get_boolean('arc-persistent-mode');
        this._geo       = this._computeGeo();
    }

    _mapSpeed(val) {
        return 0.01 + (val - 1) * (0.15 - 0.01) / 19;
    }

    get _EDGE_W() { return this._settings.get_int('edge-trigger-width') * this._scaleFactor; }
    /** Pointer dwell before an edge reveal. A duration, so it is NOT scaled. */
    get _EDGE_DELAY_MS() { return this._settings.get_int('edge-trigger-delay'); }

    _computeGeo() {
        const mon = this._monitor;
        const PS  = this._panelSize;
        const CX  = this._cxOffset;
        const sf  = this._scaleFactor;

        const monIdx = Main.layoutManager.monitors.indexOf(mon);
        const wa = Main.layoutManager.getWorkAreaForMonitor(monIdx >= 0 ? monIdx : 0);

        const R_side   = Math.max(Math.round(ARC_MIN_RADIUS * sf), Math.round(wa.height * ARC_RADIUS_RATIO));
        const R_bottom = Math.max(Math.round(ARC_MIN_RADIUS * sf), Math.round(wa.width  * ARC_RADIUS_RATIO));

        const waCY = wa.y - mon.y + wa.height / 2;
        const waCX = wa.x - mon.x + wa.width  / 2;
        const hotLen = Math.round(Math.min(wa.height, wa.width) * 0.35);
        const latY = wa.y - mon.y;
        const latH = wa.height;

        switch (this._pos) {
            case 'right':
                return {
                    panelX: mon.x + mon.width,       panelY: mon.y + latY,
                    panelW: PS,                       panelH: latH,
                    visX:   mon.x + mon.width - PS,   visY:   mon.y + latY,
                    hidX:   mon.x + mon.width,        hidY:   mon.y + latY,
                    edgeX:  mon.x + mon.width - this._EDGE_W,
                    edgeY:  mon.y + waCY - hotLen / 2,
                    edgeW:  this._EDGE_W, edgeH: hotLen,
                    arcCX:  PS - CX + R_side,
                    arcCY:  waCY - latY,
                    centerAngle: 180,
                    arcR: R_side,
                };
            case 'bottom':
                return {
                    panelX: mon.x,      panelY: mon.y + mon.height,
                    panelW: mon.width,  panelH: PS,
                    visX:   mon.x,      visY:   mon.y + mon.height - PS,
                    hidX:   mon.x,      hidY:   mon.y + mon.height,
                    edgeX:  mon.x + waCX - hotLen / 2,
                    edgeY:  mon.y + mon.height - this._EDGE_W,
                    edgeW:  hotLen, edgeH: this._EDGE_W,
                    arcCX:  waCX,
                    arcCY:  PS - CX + R_bottom,
                    centerAngle: -90,
                    arcR: R_bottom,
                };
            default: // left
                return {
                    panelX: mon.x - PS, panelY: mon.y + latY,
                    panelW: PS,         panelH: latH,
                    visX:   mon.x,      visY:   mon.y + latY,
                    hidX:   mon.x - PS, hidY:   mon.y + latY,
                    edgeX:  mon.x,
                    edgeY:  mon.y + waCY - hotLen / 2,
                    edgeW:  this._EDGE_W, edgeH: hotLen,
                    arcCX:  CX - R_side,
                    arcCY:  waCY - latY,
                    centerAngle: 0,
                    arcR: R_side,
                };
        }
    }

    _buildGrid(group, gridW, gridH, scale) {
        const windows = group.windows.slice(0, 4);
        const r = Math.round(10 * scale);

        const grid = new St.Widget({
            reactive: false,
            width: gridW, height: gridH,
            clip_to_allocation: false,
            style: `border-radius: ${Math.round(14 * scale)}px;`,
        });
        grid._cards = [];
        grid._fanned = false;
        grid._fanTimer = null;
        grid._closeTimer = null;
        this._cardSig(grid, 'destroy', () => this._killGridTimers(grid));
        grid._gridW = gridW;
        grid._gridH = gridH;
        grid._scale = scale;

        windows.forEach((win, idx) => {
            const actor = win.get_compositor_private();
            const fr    = win.get_frame_rect();
            const winW  = fr.width  || gridW;
            const winH  = fr.height || gridH;
            const s     = Math.min(gridW / winW, gridH / winH);
            const cW    = Math.round(winW * s);
            const cH    = Math.round(winH * s);

            const card = new St.Widget({
                reactive: true, width: cW, height: cH,
                clip_to_allocation: true,
                style: `border-radius: ${r}px;`,
            });
            card.set_pivot_point(0.5, 0.5);

            if (actor)
                card.add_child(new Clutter.Clone({ source: actor, width: cW, height: cH }));
            else
                card.add_child(new St.Widget({ style: `background-color:#2a2a2a; border-radius:${r}px;`, width: cW, height: cH }));

            const dim = new St.Widget({
                reactive: false, width: cW, height: cH,
                style: 'background-color: rgba(0,0,0,0.45); border-radius: inherit;',
                opacity: 0,
            });

            this._cardSig(card, 'button-release-event', (_a, ev) => {
                if (ev.get_button() === 2) {
                    win.delete(global.get_current_time());
                    this._scheduleRefresh();
                    return Clutter.EVENT_STOP;
                }
                if (ev.get_button() !== 1) return Clutter.EVENT_PROPAGATE;
                if (idx > 0) { group.windows.splice(idx, 1); group.windows.unshift(win); }
                this._activateGroup(group, win);
                return Clutter.EVENT_STOP;
            });

            grid._cards.push({ card, dim, win, cW, cH });
        });

        [...grid._cards].reverse().forEach(({ card, dim }) => {
            grid.add_child(card);
            grid.add_child(dim);
        });

        this._positionStack(grid, false);
        return grid;
    }

    _positionStack(grid, animate = true) {
        const scale = grid._scale;
        const OFFSETS = [
            { dx: 0,                      dy: 0,                      rot:  0.0 },
            { dx: Math.round(10 * scale), dy: Math.round( 7 * scale), rot:  3.8 },
            { dx: Math.round(19 * scale), dy: Math.round(13 * scale), rot: -2.6 },
            { dx: Math.round(27 * scale), dy: Math.round(18 * scale), rot:  2.0 },
        ];
        grid._cards.forEach(({ card, dim, icon, iconBaseX, iconBaseY }, i) => {
            const off = OFFSETS[i] ?? OFFSETS[OFFSETS.length - 1];
            if (animate) {
                card.ease({
                    x: off.dx, y: off.dy, rotation_angle_z: off.rot, opacity: 255,
                    duration: 240, mode: Clutter.AnimationMode.EASE_OUT_QUAD
                });
            } else {
                card.set_position(off.dx, off.dy);
                card.opacity = 255;
            }
            dim.set_position(off.dx, off.dy);
            if (icon && iconBaseX !== undefined) {
                if (animate) icon.ease({ x: iconBaseX, y: iconBaseY, duration: 240, mode: Clutter.AnimationMode.EASE_OUT_QUAD });
                else icon.set_position(iconBaseX, iconBaseY);
            }
        });
        grid._fanned = false;
    }

    _positionFan(grid) {
        const count = grid._cards.length;
        if (count <= 1) return { shift: 0, isBottom: this._pos === 'bottom' };
        const isBottom = this._pos === 'bottom';
        const step = isBottom ? Math.round(grid._gridW * 0.90) : Math.round(grid._gridH * 0.88);

        const padH = grid._padH ?? 0;
        const sz   = grid._iconSz ?? 0;
        const ovf  = grid._iconOvf ?? 0;

        grid._cards.forEach(({ card, dim, icon, cW, cH }, i) => {
            const dx = isBottom ? i * step : 0;
            const dy = isBottom ? 0 : i * step;
            card.ease({
                x: dx, y: dy, rotation_angle_z: 0, opacity: 255,
                duration: 280, mode: Clutter.AnimationMode.EASE_OUT_BACK
            });
            dim.set_position(dx, dy);
            if (icon && sz) {
                let ix, iy;
                if (isBottom) { ix = padH + dx - ovf; iy = dy - ovf; }
                else if (this._pos === 'right') { ix = padH + dx + cW - sz + ovf; iy = dy + cH - sz + ovf; }
                else { ix = padH + dx - ovf; iy = dy + cH - sz + ovf; }
                icon.ease({ x: ix, y: iy, duration: 280, mode: Clutter.AnimationMode.EASE_OUT_BACK });
            }
        });
        grid._fanned = true;
        return { shift: (count - 1) * step, isBottom };
    }

    _buildIconRow(container, group, gridW, iconSize, iconOvl, padH, scale, grid) {
        const tracker = Shell.WindowTracker.get_default();
        const sz  = Math.round(iconSize * 0.92);
        const ovf = Math.round(sz * 0.28);
        const dX  = Math.round(sz * 0.72);
        const dY  = Math.round(sz * 0.14);

        grid._padH = padH;
        grid._iconSz = sz;
        grid._iconOvf = ovf;

        grid._cards.forEach(({ win, cW, cH }, i) => {
            const app = tracker.get_window_app(win);
            if (!app) return;

            // Anchor to the card's own fitted size (cW/cH), not the nominal box —
            // a letterboxed card is smaller, so anchoring to the box's far edge stranded the badge in blank space.
            let bx, by;
            if (this._pos === 'right') { bx = padH + cW - sz + ovf - i * dX; by = cH - sz + ovf - i * dY; }
            else if (this._pos === 'bottom') { bx = padH - ovf + i * dX; by = -ovf + i * dY; }
            else { bx = padH - ovf + i * dX; by = cH - sz + ovf - i * dY; }

            const icon = new St.Widget({ width: sz, height: sz, reactive: true });
            icon.add_child(app.create_icon_texture(sz));
            icon.set_position(bx, by);
            container.add_child(icon);

            this._cardSig(icon, 'button-release-event', (_a, ev) => {
                if (ev.get_button() === 2) {
                    win.delete(global.get_current_time());
                    this._scheduleRefresh();
                    return Clutter.EVENT_STOP;
                }
                if (ev.get_button() !== 1) return Clutter.EVENT_PROPAGATE;
                if (i > 0) { group.windows.splice(i, 1); group.windows.unshift(win); }
                this._activateGroup(group, win);
                return Clutter.EVENT_STOP;
            });

            grid._cards[i].icon = icon;
            grid._cards[i].iconBaseX = bx;
            grid._cards[i].iconBaseY = by;
        });
    }

    _buildUI() {
        const geo = this._geo;

        // Not clipped: cards extend past this nominal box as they curve away
        // from the front — clipping would hide cards the angle cull already chose to show.
        this._panel = new St.Widget({
            reactive: true, clip_to_allocation: false,
            width: geo.panelW, height: geo.panelH,
        });
        this._panel.set_position(geo.panelX, geo.panelY);
        Main.layoutManager.addChrome(this._panel, { trackFullscreen: true });

        this._edge = new St.Widget({ reactive: true, width: geo.edgeW, height: geo.edgeH });
        this._edge.set_position(geo.edgeX, geo.edgeY);
        Main.layoutManager.addChrome(this._edge, { trackFullscreen: false });

        // Same dwell as StageSidebar — see the enter-event there and issue #2.
        this._sig(this._edge, 'enter-event', () => {
            if (this._isVisible) return;
            const delay = this._EDGE_DELAY_MS;
            if (delay <= 0) {
                this._showPanel();
                return;
            }
            this._killEdgeTimer();
            this._edgeTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, delay, () => {
                this._untrackTimer(this._edgeTimer); this._edgeTimer = null;
                if (!this._isVisible) this._showPanel();
                return GLib.SOURCE_REMOVE;
            });
            this._timers.push(this._edgeTimer);
        });
        this._sig(this._edge, 'leave-event', () => this._killEdgeTimer());
        this._sig(this._panel, 'enter-event', () => { if (!this._drag) this._cancelHide(); });
        this._sig(this._panel, 'leave-event', () => { if (this._isVisible && !this._drag) this._startHide(); });
        this._sig(this._panel, 'scroll-event', (_a, event) => { this._handleScroll(event); return Clutter.EVENT_STOP; });
    }

    _destroyUI() {
        this._cancelHide();
        this._containers.forEach(c => c.destroy());
        this._containers = [];
        if (this._edge)  { this._edge.destroy();  this._edge = null; }
        if (this._panel) { this._panel.destroy(); this._panel = null; }
    }

    _rebuild() {
        const wasVisible = this._isVisible;
        this._isVisible = false;
        this._monitor = this._pickMonitor();
        this._destroyUI();
        this._loadConfig();
        this._buildUI();
        if (wasVisible) this._showPanel();
        else this._scheduleRefresh();
    }

    _scheduleRefresh() {
        this._killRefreshTimer();
        this._refreshTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 50, () => {
            this._untrackTimer(this._refreshTimer); this._refreshTimer = null;
            this._buildGroups();
            this._redraw();
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(this._refreshTimer);
    }

    _trackFocus() {
        const focused = global.display.get_focus_window();
        if (!focused) return;
        const app = Shell.WindowTracker.get_default().get_window_app(focused);
        if (!app) return;
        const id = app.get_id();
        if (!this._groupStates.has(id)) this._groupStates.set(id, { savedLayout: new Map(), lastFocused: focused });
        else this._groupStates.get(id).lastFocused = focused;
    }

    _redraw() {
        if (!this._panel) return;

        this._killCardTimers();
        this._disconnectCardSigs();
        this._containers.forEach(c => c.destroy());
        this._containers = [];
        if (this._groups.length === 0) return;

        const geo = this._geo;

        this._groups.forEach((group, idx) => {
            const relIdx = idx - this._offset;
            if (Math.abs(relIdx * this._angleStep) > ARC_MAX_ANGLE + this._angleStep) return;

            const angleDeg = geo.centerAngle + relIdx * this._angleStep;
            const angleRad = angleDeg * Math.PI / 180;
            const itemCX = geo.arcCX + geo.arcR * Math.cos(angleRad);
            const itemCY = geo.arcCY + geo.arcR * Math.sin(angleRad);

            const dist  = Math.abs(relIdx);
            const scale = Math.pow(0.78, dist);

            const sW = Math.round(this._gW * scale);
            const sH = Math.round(this._gH * scale);
            const sI = Math.round(this._iS * scale);
            const sOvl = Math.round(ARC_ICON_OVL * this._scaleFactor * scale);
            const sP = Math.round(ARC_PAD_H * this._scaleFactor * scale);
            const totH = sH + sI - sOvl;

            const baseX = Math.round(itemCX - sW / 2 - sP);
            const baseY = Math.round(itemCY - totH / 2);

            const container = new St.Widget({
                reactive: true, track_hover: true,
                width: sW + sP * 2, height: totH,
            });
            container.set_pivot_point(0.5, 0.5);
            container.set_position(baseX, baseY);
            container._baseX = baseX;
            container._baseY = baseY;
            container._groupRef = group;

            const grid = this._buildGrid(group, sW, sH, scale);
            grid.set_position(sP, 0);
            container.add_child(grid);
            container._grid = grid;

            this._buildIconRow(container, group, sW, sI, sOvl, sP, scale, grid);

            this._cardSig(container, 'notify::hover', () => this._onCardHover(container));
            this._cardSig(container, 'button-press-event', (_a, event) => this._onCardPress(container, group, event));
            this._cardSig(container, 'button-release-event', (_a, event) => this._onCardRelease(container, group, idx, event));

            this._containers.push(container);
            this._panel.add_child(container);
        });
    }

    _onCardHover(container) {
        if (container.hover) {
            this._containers.forEach(c => {
                const isThis = c === container;
                c.ease({
                    scale_x: isThis ? 1.08 : 0.95, scale_y: isThis ? 1.08 : 0.95,
                    duration: 180, mode: Clutter.AnimationMode.EASE_OUT_QUAD
                });
            });
            this._panel.set_child_above_sibling(container, null);
            const g = container._grid;
            if (g && !g._fanned && !g._fanTimer) {
                g._fanTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 350, () => {
                    this._untrackTimer(g._fanTimer); g._fanTimer = null;
                    if (container.hover) {
                        const { shift, isBottom } = this._positionFan(g);
                        this._pushSiblings(container, shift, isBottom);
                    }
                    return GLib.SOURCE_REMOVE;
                });
                this._timers.push(g._fanTimer);
            }
        } else {
            const g = container._grid;
            this._killGridTimers(g);
            if (g?._fanned) {
                if (g._closeTimer) { GLib.source_remove(g._closeTimer); this._untrackTimer(g._closeTimer); g._closeTimer = null; }
                g._closeTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 470, () => {
                    this._untrackTimer(g._closeTimer); g._closeTimer = null;
                    if (!container.hover) {
                        this._positionStack(g);
                        this._pushSiblings(container, 0, this._pos === 'bottom');
                    }
                    return GLib.SOURCE_REMOVE;
                });
                this._timers.push(g._closeTimer);
            }
        }
    }

    /** Shoves arc siblings out of a fanned card's way (else the fan just paints
     *  over the next group). Only siblings ahead of `container` move, matching _positionFan()'s direction. */
    _pushSiblings(container, shift, isBottom) {
        const idx = this._containers.indexOf(container);
        this._containers.forEach((c, i) => {
            if (c === container || i <= idx) return;
            c.ease({
                x: c._baseX + (isBottom ? shift : 0),
                y: c._baseY + (isBottom ? 0 : shift),
                duration: 240, mode: Clutter.AnimationMode.EASE_OUT_QUAD,
            });
        });
    }

    _activateGroup(group, focusWin = null) {
        const tracker = Shell.WindowTracker.get_default();
        const focused = global.display.get_focus_window();
        if (focused) {
            const app = tracker.get_window_app(focused);
            if (app) {
                const fid = app.get_id();
                if (!this._groupStates.has(fid)) this._groupStates.set(fid, { savedLayout: new Map(), lastFocused: focused });
                const state = this._groupStates.get(fid);
                state.savedLayout.clear();
                global.workspace_manager.get_active_workspace().list_windows().forEach(win => {
                    const wa = tracker.get_window_app(win);
                    if (wa && wa.get_id() === fid) state.savedLayout.set(win, win.get_frame_rect());
                });
            }
        }

        global.workspace_manager.get_active_workspace().list_windows().forEach(win => {
            if (_isNormal(win) && !group.windows.includes(win) && !win.minimized) win.minimize();
        });

        group.windows.forEach(win => {
            if (win.minimized) win.unminimize();
            const app = tracker.get_window_app(win);
            if (app) {
                const state = this._groupStates.get(app.get_id());
                if (state?.savedLayout.has(win)) {
                    const rect = state.savedLayout.get(win);
                    win.move_resize_frame?.(true, rect.x, rect.y, rect.width, rect.height);
                }
            }
        });

        let target = focusWin ?? null;
        if (!target) group.appIds.forEach(id => { if (!target) target = this._groupStates.get(id)?.lastFocused; });
        (target ?? group.windows[0])?.activate(global.get_current_time());

        this._hidePanel();
    }

    _onCardPress(container, group, event) {
        if (event.get_button() === 3 && group.appIds.length > 1) {
            group.appIds.forEach(id => this._unmergeApp(id));
            this._scheduleRefresh();
            return Clutter.EVENT_STOP;
        }
        if (event.get_button() === 1) {
            this._cancelDrag();
            const [px, py] = global.get_pointer();
            this._drag = { group, card: container, startX: px, startY: py, moved: false };
            this._sig(global.stage, 'motion-event', (_a, ev) => this._onDragMotion(ev));
            this._armDragPollTimer();
        }
        return Clutter.EVENT_PROPAGATE;
    }

    /** Safety net: resolves the drag from live pointer-button state, not just
     *  release-event — covers the origin card dying mid-drag, which kills Clutter's implicit grab before release fires. */
    _armDragPollTimer() {
        this._killDragPollTimer();
        this._dragPollTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 50, () => {
            if (!this._drag) { this._untrackTimer(this._dragPollTimer); this._dragPollTimer = null; return GLib.SOURCE_REMOVE; }
            const [px, py, mask] = global.get_pointer();
            if (mask & Clutter.ModifierType.BUTTON1_MASK) return GLib.SOURCE_CONTINUE;

            this._dragPollTimer = null;
            const drag = this._drag;
            this._cancelDrag();
            if (drag.moved) this._commitDrag(drag.group, px, py);
            else this._activateGroup(drag.group);
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(this._dragPollTimer);
    }

    _onDragMotion(event) {
        if (!this._drag) return Clutter.EVENT_PROPAGATE;
        const [px, py] = event.get_coords();
        const dx = px - this._drag.startX;
        const dy = py - this._drag.startY;
        if (!this._drag.moved && Math.hypot(dx, dy) > ARC_DRAG_THRESHOLD * this._scaleFactor) {
            this._drag.moved = true;
            this._startDragGhost(this._drag.group);
        }
        if (this._drag.moved) this._updateDragGhost(px, py);
        return Clutter.EVENT_PROPAGATE;
    }

    _onCardRelease(_container, group, idx, event) {
        if (event.get_button() !== 1) return Clutter.EVENT_PROPAGATE;
        const drag = this._drag;
        if (!drag) return Clutter.EVENT_PROPAGATE;
        const [px, py] = global.get_pointer();
        this._cancelDrag();

        if (!drag.moved) {
            if (idx !== Math.round(this._offset)) this._scrollTo(idx, () => this._activateGroup(group));
            else this._activateGroup(group);
            return Clutter.EVENT_STOP;
        }

        this._commitDrag(drag.group, px, py);
        return Clutter.EVENT_STOP;
    }

    _commitDrag(group, px, py) {
        const geo = this._geo;
        const inside = px >= geo.visX && px <= geo.visX + geo.panelW &&
                       py >= geo.visY && py <= geo.visY + geo.panelH;
        if (inside) this._reorderGroup(group, px, py);
        else this._mergeIntoActive(group);
    }

    _mergeIntoActive(sourceGroup) {
        const focused = global.display.get_focus_window();
        const activeApp = focused ? Shell.WindowTracker.get_default().get_window_app(focused) : null;
        const sourceAppId = sourceGroup.app.get_id ? sourceGroup.app.get_id() : sourceGroup.appIds[0];
        const activeAppId = activeApp?.get_id();

        // No distinct app to merge into — dropping outside the panel still
        // opens the group rather than stranding it mid-drag.
        if (!activeApp || activeAppId === sourceAppId) {
            this._activateGroup(sourceGroup);
            return;
        }

        this._mergeApps(sourceAppId, activeAppId);
        sourceGroup.windows.forEach(win => { if (win.minimized) win.unminimize(); win.raise?.(); });
        this._hidePanel();
        this._scheduleRefresh();
    }

    _reorderGroup(group, px, py) {
        if (this._groups.length < 2 || this._containers.length < 2) return;
        const sourceIdx = this._groups.indexOf(group);
        if (sourceIdx === -1) return;

        let targetIdx = sourceIdx;
        let minDist = Infinity;
        this._containers.forEach((c, i) => {
            const cx = c.x + c.width / 2;
            const cy = c.y + c.height / 2;
            const dist = this._pos === 'bottom' ? Math.abs(px - cx) : Math.abs(py - cy);
            if (dist < minDist) { minDist = dist; targetIdx = i; }
        });
        if (targetIdx === sourceIdx) return;

        const ordered = [...this._groups];
        const [moved] = ordered.splice(sourceIdx, 1);
        ordered.splice(targetIdx, 0, moved);
        this._orderMap.clear();
        ordered.forEach((g, i) => this._orderMap.set(g.key, i));
        this._saveOrderMap();
        this._scheduleRefresh();
    }

    _startDragGhost(group) {
        const size = Math.round(ARC_GHOST_SIZE * this._scaleFactor);
        const ghost = new St.Widget({
            width: size, height: size, opacity: 220,
            style: 'background-color: rgba(30,30,30,0.88); border-radius: 18px; border: 2px solid rgba(255,255,255,0.28);',
        });
        ghost.set_pivot_point(0.5, 0.5);
        const iconSize = Math.round(48 * this._scaleFactor);
        const icon = new St.Widget({ width: iconSize, height: iconSize });
        icon.add_child(group.app.create_icon_texture(iconSize));
        icon.set_position(size / 2 - iconSize / 2, size / 2 - iconSize / 2);
        ghost.add_child(icon);
        Main.uiGroup.add_child(ghost);
        this._dragGhost = ghost;
    }

    _updateDragGhost(px, py) {
        if (!this._dragGhost) return;
        const size = Math.round(ARC_GHOST_SIZE * this._scaleFactor);
        this._dragGhost.set_position(px - size / 2, py - size / 2);
    }

    _killDragGhost() { if (this._dragGhost) { this._dragGhost.destroy(); this._dragGhost = null; } }

    _cancelDrag() {
        this._killDragPollTimer();
        this._killDragGhost();
        // Unconditional — disable() calls this, and an early return here would
        // read as selective disable (same fix as _cancelAppDrag).
        this._drag = null;
        global.stage.disconnectObject(this);
    }

    _handleScroll(event) {
        const dir = event.get_scroll_direction();
        const isBottom = this._pos === 'bottom';
        if (dir === Clutter.ScrollDirection.SMOOTH) {
            const [dx, dy] = event.get_scroll_delta();
            const delta = isBottom ? dx : dy;
            if (Math.abs(delta) > 0.01) { this._velocity += delta * this._scrollStep; this._startPhysics(); }
        } else if (dir === Clutter.ScrollDirection.DOWN || dir === Clutter.ScrollDirection.RIGHT) {
            this._velocity += this._scrollStep; this._startPhysics();
        } else if (dir === Clutter.ScrollDirection.UP || dir === Clutter.ScrollDirection.LEFT) {
            this._velocity -= this._scrollStep; this._startPhysics();
        }
    }

    _startPhysics() {
        this._killScrollTimer();
        // EGO-L-007: inlined, not via _killPhysicsTimer — shexli wants the
        // remove textually adjacent to this re-arm (see _scrollTo() below).
        if (this._physicsTimer) { GLib.source_remove(this._physicsTimer); this._untrackTimer(this._physicsTimer); this._physicsTimer = null; }
        this._physicsTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 16, () => {
            this._offset += this._velocity;
            this._velocity *= ARC_SCROLL_FRICTION;
            const max = Math.max(0, this._groups.length - 1);
            if (this._offset < 0) { this._offset = 0; this._velocity = 0; }
            if (this._offset > max) { this._offset = max; this._velocity = 0; }
            this._redraw();
            if (Math.abs(this._velocity) < ARC_SCROLL_MIN_VEL) {
                this._velocity = 0;
                this._untrackTimer(this._physicsTimer); this._physicsTimer = null;
                return GLib.SOURCE_REMOVE;
            }
            return GLib.SOURCE_CONTINUE;
        });
        this._timers.push(this._physicsTimer);
    }

    _scrollTo(targetIdx, onComplete) {
        this._velocity = 0;
        targetIdx = Math.max(0, Math.min(targetIdx, this._groups.length - 1));
        const start = this._offset;
        const frames = Math.max(8, Math.round(Math.abs(targetIdx - start) * 12));
        let frame = 0;
        this._killPhysicsTimer();
        // EGO-L-007: inlined, not via _killScrollTimer — shexli wants the
        // remove textually adjacent to this re-arm.
        if (this._scrollTimer) { GLib.source_remove(this._scrollTimer); this._untrackTimer(this._scrollTimer); this._scrollTimer = null; }
        this._scrollTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, 16, () => {
            frame++;
            this._offset = start + (targetIdx - start) * (1 - Math.pow(1 - frame / frames, 3));
            this._redraw();
            if (frame >= frames) {
                this._offset = targetIdx;
                this._untrackTimer(this._scrollTimer); this._scrollTimer = null;
                this._redraw();
                onComplete?.();
                return GLib.SOURCE_REMOVE;
            }
            return GLib.SOURCE_CONTINUE;
        });
        this._timers.push(this._scrollTimer);
    }

    _showPanel() {
        if (this._isVisible || !this._panel) return;
        this._isVisible = true;
        this._cancelHide();
        this._scheduleRefresh();
        const geo = this._geo;
        this._panel.ease({ x: geo.visX, y: geo.visY, duration: 220, mode: Clutter.AnimationMode.EASE_OUT_QUAD });
    }

    _hidePanel() {
        if (!this._isVisible || !this._panel) return;
        this._isVisible = false;
        this._cancelHide();
        const geo = this._geo;
        this._panel.ease({ x: geo.hidX, y: geo.hidY, duration: 220, mode: Clutter.AnimationMode.EASE_OUT_QUAD });
    }

    _startHide() {
        if (this._persistMode) return;
        this._cancelHide();
        this._hideTimer = GLib.timeout_add(GLib.PRIORITY_DEFAULT, this._hideDelay, () => {
            this._hidePanel();
            this._untrackTimer(this._hideTimer); this._hideTimer = null;
            return GLib.SOURCE_REMOVE;
        });
        this._timers.push(this._hideTimer);
    }

    _cancelHide() { this._killHideTimer(); }

    _checkPersistence() {
        if (!this._persistEnabled) {
            if (this._persistMode) { this._persistMode = false; this._hidePanel(); }
            return;
        }
        const ws = global.workspace_manager.get_active_workspace();
        const geo = this._geo;
        const px1 = geo.visX, py1 = geo.visY, px2 = geo.visX + geo.panelW, py2 = geo.visY + geo.panelH;
        const clear = !ws.list_windows().some(win => {
            if (win.minimized || !_isNormal(win)) return false;
            const r = win.get_frame_rect();
            return r.x < px2 && r.x + r.width > px1 && r.y < py2 && r.y + r.height > py1;
        });
        if (clear && !this._persistMode) { this._persistMode = true; if (!this._isVisible) this._showPanel(); }
        else if (!clear && this._persistMode) { this._persistMode = false; this._hidePanel(); }
    }

    _addKeybindings() {
        this._boundKeys = [];
        ARC_KEYBINDINGS.forEach(key => {
            const binding = this._settings.get_strv(key)[0];
            if (!binding || binding === '') return;
            Main.wm.addKeybinding(
                key, this._settings,
                Meta.KeyBindingFlags.NONE,
                Shell.ActionMode.NORMAL | Shell.ActionMode.OVERVIEW,
                this._keybindingCallback(key),
            );
            this._boundKeys.push(key);
        });
    }

    _keybindingCallback(key) {
        switch (key) {
            case 'toggle-sidebar': return () => this._toggleVisible();
            case 'keybinding-arc-next': return () => this._scrollTo(Math.round(this._offset) + 1);
            case 'keybinding-arc-prev': return () => this._scrollTo(Math.round(this._offset) - 1);
            case 'keybinding-arc-activate': return () => {
                const idx = Math.round(this._offset);
                if (this._groups[idx]) { if (!this._isVisible) this._showPanel(); this._activateGroup(this._groups[idx]); }
            };
            case 'keybinding-arc-close': return () => {
                const idx = Math.round(this._offset);
                const grp = this._groups[idx];
                if (grp?.windows[0]) {
                    grp.windows[0].delete(global.get_current_time());
                    this._scheduleRefresh();
                }
            };
        }
        return () => {};
    }

    _removeKeybindings() {
        this._boundKeys.forEach(key => Main.wm.removeKeybinding(key));
        this._boundKeys = [];
    }

    _toggleVisible() {
        if (this._isVisible) this._hidePanel();
        else this._showPanel();
    }
}


// ─── Main ───────────────────────────────────────────────────────────────────

export default class StageManagerExtension extends Extension {
    enable() {
        this._sigSources = new Set();
        this._settings = this.getSettings();
        this._migrateMaximize();
        this._max = new MaximizeToWorkspace(this._settings);
        this._max.enable();
        this._buildActiveSidebar();
        this._sig(this._settings, 'changed::sidebar-layout', () => this._swapSidebar());
    }

    /** Fold the two deprecated maximize switches into maximize-behavior once.
     *  Workspace wins when both were on — that was the old precedence. */
    _migrateMaximize() {
        if (this._settings.get_boolean('maximize-migrated')) return;
        if (this._settings.get_boolean('enable-maximize-to-workspace'))
            this._settings.set_string('maximize-behavior', 'workspace');
        else if (this._settings.get_boolean('maximize-to-new-group'))
            this._settings.set_string('maximize-behavior', 'stage');
        this._settings.set_boolean('maximize-migrated', true);
    }

    _sig(obj, signal, cb) {
        obj.connectObject(signal, cb, this);
        this._sigSources.add(obj);
    }

    _buildActiveSidebar() {
        const arc = this._settings.get_string('sidebar-layout') === 'arc';
        this._side = arc ? new ArcSidebar(this._settings) : new StageSidebar(this._settings);
        this._side.enable();
    }

    _swapSidebar() {
        if (this._side) this._side.disable();
        this._buildActiveSidebar();
    }

    disable() {
        // Null-guarded: if enable() threw part-way through, one of these is
        // still unset and an unguarded call would throw again out of disable().
        if (this._side) this._side.disable();
        if (this._max) this._max.disable();
        this._side = null;
        this._max = null;
        this._sigSources.forEach(o => o.disconnectObject(this));
        this._sigSources.clear();
        this._settings = null;
    }
}
