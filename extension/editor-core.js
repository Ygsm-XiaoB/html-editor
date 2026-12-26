/* ============================================================
   HTML 页内编辑器 · 核心（通用版）v1.4
   用于：浏览器扩展 / 独立编辑器 / 任意页面手动注入

   用法：
     __HEDIT__.init()        右下角出现编辑圆钮
     __HEDIT__.mount()       直接进入编辑
     __HEDIT__.unmount()     退出编辑
     __HEDIT__.toggle()      开关编辑
     __HEDIT__.exportHtml()  导出并下载当前页面
     __HEDIT__.getHtml()     仅返回干净的 HTML 字符串
     __HEDIT__.isDirty()     是否有尚未导出的修改
     __HEDIT__.onChange(fn)  内容 / 模式变化时回调，返回取消订阅函数
     __HEDIT__.setDownloadName('xxx.html')  自定义导出文件名

   设计：
     - UI 全部活在 Shadow DOM 里，不污染宿主页面的样式
     - 不改宿主页面的布局结构：移动用 transform: translate 叠加在原有内联变换之后
     - 所有会改动页面的操作（改字、调样式、拖动、增删、复制）都进撤销栈
     - 导出时清理编辑器自身添加的节点、属性
   ============================================================ */
(function () {
  'use strict';
  if (window.__HEDIT__) return;

  var W = window;
  var VERSION = '1.4.0';
  var SVGNS = 'http://www.w3.org/2000/svg';
  var HOST_ID = '__hedit_host';
  var HIST_LIMIT = 100;
  var DRAG_THRESHOLD = 4;
  var MERGE_WINDOW = 900;
  var RESIZE_MIN = 8;      /* 手柄拖拽的最小布局尺寸（px） */
  var RESIZE_MAX = 20000;  /* 手柄 / 面板允许的最大尺寸（px） */

  var NAME = {
    div: '容器', section: '区块', article: '区块', main: '主区', header: '页头',
    footer: '页脚', nav: '导航', aside: '侧栏', figure: '图组', figcaption: '图注',
    h1: '主标题', h2: '标题', h3: '小标题', h4: '小标题', h5: '小标题', h6: '小标题',
    p: '段落', span: '文本', b: '强调', strong: '强调', em: '斜体', i: '斜体',
    a: '链接', li: '列表项', ul: '列表', ol: '有序列表', dl: '定义列表',
    td: '表格单元', th: '表头', tr: '表格行', thead: '表头区', tbody: '表体',
    table: '表格', img: '图片', picture: '图片', video: '视频', canvas: '画布',
    button: '按钮', input: '输入框', textarea: '文本框', select: '下拉框',
    svg: '图形组', g: '图形组', rect: '矩形', circle: '圆', ellipse: '椭圆',
    line: '直线', path: '路径', polygon: '多边形', polyline: '折线',
    text: '图中文字', tspan: '图中文字', use: '图形引用', defs: '定义',
    iframe: '内嵌页', br: '换行', hr: '分割线', label: '标签', form: '表单',
    code: '代码', pre: '代码块', blockquote: '引用', small: '小字', mark: '高亮',
    audio: '音频', source: '资源', details: '详情', summary: '摘要'
  };

  /* 不可直接进入文字编辑的元素 */
  var NON_TEXT = {
    IMG: 1, INPUT: 1, TEXTAREA: 1, SELECT: 1, OPTION: 1, VIDEO: 1, AUDIO: 1,
    CANVAS: 1, IFRAME: 1, OBJECT: 1, EMBED: 1, BR: 1, HR: 1, SCRIPT: 1, STYLE: 1,
    LINK: 1, META: 1, TEMPLATE: 1, SOURCE: 1, TRACK: 1, PARAM: 1, PICTURE: 1, TITLE: 1
  };
  var BLOCK_DISPLAY = /^(block|flex|grid|table|table-row|table-cell|table-row-group|table-caption|table-footer-group|table-header-group|list-item|flow-root)$/;
  var REPLACED = { IMG: 1, INPUT: 1, TEXTAREA: 1, SELECT: 1, BUTTON: 1, CANVAS: 1, VIDEO: 1, IFRAME: 1, AUDIO: 1, EMBED: 1, OBJECT: 1, SVG: 1 };

  /* ---------------- 运行状态 ---------------- */
  var on = false;
  var host = null, sh = null;
  var sel = null, drag = null, resize = null, editingText = null, editBefore = null;
  var picked = [];            /* 当前选中的元素（按加入顺序）；多选时 sel 为最后一个加入的主选元素 */
  var multiMode = false;      /* 显式“多选”模式：普通点击也切换复选，无需按修饰键 */
  var pickSig = '';           /* 已渲染的复选清单签名 */
  var trigger = null;
  var helpOpen = false;
  var toastTimer = 0, rafId = 0;
  /* 历史状态编号：每条历史记录携带操作前后的状态号，用于准确判断“是否有未导出修改” */
  var stateSeq = 0, currentStateId = 0, savedStateId = 0;
  var listeners = [];
  var downloadName = '';
  var exportHandler = null;
  var sessionSeq = 0;
  var uidSeq = 0;
  var uidMap = new WeakMap();
  var moveState = new WeakMap();
  var scaleOnly = new WeakSet();  /* 记录无法用 width / height 调整、只能走变换缩放的元素 */
  var hist = { undo: [], redo: [] };
  var boxCache = {};
  var colorProbe = null;
  var STACK_TITLES = {
    pTop: '移到同层元素的最上方', pRaise: '上移一层',
    pLower: '下移一层', pBottom: '移到同层元素的最下方'
  };

  /* ---------------- 基础工具 ---------------- */
  function $(id) { return sh ? sh.getElementById(id) : null; }

  function isSVG(el) { return !!el && el.namespaceURI === SVGNS; }

  function uid(el) {
    var v = uidMap.get(el);
    if (!v) { v = ++uidSeq; uidMap.set(el, v); }
    return v;
  }

  function nowMs() {
    return (W.performance && W.performance.now) ? W.performance.now() : Date.now();
  }

  function firstTarget(e) {
    if (e.composedPath) {
      var p = e.composedPath();
      if (p && p.length) return p[0];
    }
    return e.target;
  }

  function inHost(e) {
    if (!host) return false;
    if (e.composedPath) {
      var p = e.composedPath();
      for (var i = 0; i < p.length; i++) if (p[i] === host) return true;
      return false;
    }
    return host.contains(e.target);
  }

  function activeInRoot() {
    return (sh && sh.activeElement) ? sh.activeElement : null;
  }

  function clamp(v, lo, hi) { return Math.min(hi, Math.max(lo, v)); }

  function round2(n) { return Math.round(n * 100) / 100; }

  function fmtNum(n) {
    var v = round2(n);
    return String(v === 0 ? 0 : v);
  }

  /* 缩放系数比平移需要更高精度，否则大元素拖动时会一格一格地跳 */
  function fmtScale(n) {
    var v = Math.round(n * 1e6) / 1e6;
    return String(v === 0 ? 0 : v);
  }

  function put(el, text) {
    if (!el) return;
    var s = String(text);
    if (el.textContent !== s) el.textContent = s;
  }

  function setInput(input, value, active) {
    if (!input || input === active) return;
    if (input.value !== String(value)) input.value = value;
  }

  function describe(el) {
    if (!el || el.nodeType !== 1) return '—';
    var tag = el.tagName ? el.tagName.toLowerCase() : '?';
    var s = '<' + tag + '>';
    if (el.id) s += '#' + el.id;
    var cls = (typeof el.className === 'string') ? el.className.trim() : '';
    if (cls && cls.indexOf('__hedit') === -1) s += '.' + cls.split(/\s+/).slice(0, 2).join('.');
    return s + ' · ' + (NAME[tag] || tag);
  }

  /* ---------------- 颜色 ---------------- */
  function probeColor(value) {
    if (!colorProbe) {
      try { colorProbe = document.createElement('canvas').getContext('2d'); } catch (e) { colorProbe = null; }
    }
    if (!colorProbe) return '';
    colorProbe.fillStyle = '#000000';
    colorProbe.fillStyle = value;
    return String(colorProbe.fillStyle || '');
  }

  function rgb2hex(str, fallback) {
    var fb = fallback || '#000000';
    if (!str) return fb;
    if (typeof str !== 'string') return fb;
    str = str.trim();
    if (/^#[0-9a-f]{6}$/i.test(str)) return str.toLowerCase();
    if (/^#[0-9a-f]{3}$/i.test(str)) {
      return ('#' + str[1] + str[1] + str[2] + str[2] + str[3] + str[3]).toLowerCase();
    }
    var norm = str;
    if (!/^(rgb|hsl)a?\(/i.test(str)) norm = probeColor(str);
    if (/^#[0-9a-f]{6}$/i.test(norm)) return norm.toLowerCase();
    var m = norm.match(/^rgba?\(([^)]+)\)$/i);
    if (m) {
      var parts = m[1].split(',');
      return '#' + parts.slice(0, 3).map(function (v) {
        var n = clamp(Math.round(parseFloat(v)), 0, 255);
        var h = n.toString(16);
        return h.length === 1 ? '0' + h : h;
      }).join('');
    }
    return fb;
  }

  function pickerHex(color, isTransparentFallback) {
    if (isTransparentFallback) return '#ffffff';
    if (!color || color === 'none' || color === 'transparent' || /^url\(/i.test(color)) return isTransparentFallback ? '#ffffff' : '#000000';
    return rgb2hex(color, isTransparentFallback ? '#ffffff' : '#000000');
  }

  function isTransparentColor(color) {
    if (!color) return true;
    color = String(color).trim().toLowerCase();
    if (color === 'transparent' || color === 'none') return true;
    var m = color.match(/^rgba\(([^)]+)\)$/);
    if (m) {
      var parts = m[1].split(',');
      if (parts.length >= 4 && parseFloat(parts[3]) === 0) return true;
    }
    return false;
  }

  /* ---------------- 变换与坐标换算 ---------------- */
  /* 累乘祖先链上的 transform 缩放（纯缩放兜底） */
  function pageScale(el) {
    var s = 1, n = el;
    while (n && n.nodeType === 1) {
      var t = getComputedStyle(n).transform;
      if (t && t !== 'none') {
        var m = t.match(/^matrix\(([^)]+)\)/);
        if (m) {
          var a = parseFloat(m[1].split(',')[0]);
          if (a > 0 && a !== 1) s *= a;
        }
      }
      n = n.parentElement;
    }
    return s || 1;
  }

  /* 最外层的 <svg> 是父文档里的替换元素：它的 CSS transform（translate / scale）以父级 CSS 像素为单位，
     与内部图形使用的 SVG 用户坐标不同。内部图形与嵌套 svg 继续使用 getScreenCTM。 */
  function isOuterSVG(el) {
    return isSVG(el) && el.tagName && el.tagName.toLowerCase() === 'svg' && (!el.parentNode || !isSVG(el.parentNode));
  }

  /* 元素在屏幕上的线性变换矩阵（不含平移分量，只用于位移方向与缩放换算） */
  function linearTransform(el) {
    try {
      if (isSVG(el) && !isOuterSVG(el) && typeof el.getScreenCTM === 'function') {
        var ctm = el.getScreenCTM();
        if (ctm) return new DOMMatrix([ctm.a, ctm.b, ctm.c, ctm.d, 0, 0]);
      }
    } catch (e) {}
    try {
      if (typeof DOMMatrix !== 'undefined') {
        var chain = [], n = el;
        while (n && n.nodeType === 1) { chain.push(n); n = n.parentElement; }
        var m = new DOMMatrix();
        for (var i = chain.length - 1; i >= 0; i--) {
          var t = getComputedStyle(chain[i]).transform;
          if (t && t !== 'none') {
            try { m = m.multiply(new DOMMatrix(t)); } catch (e2) {}
          }
        }
        return new DOMMatrix([m.a, m.b, m.c, m.d, 0, 0]);
      }
    } catch (e3) {}
    var s = pageScale(el) || 1;
    return { a: s, b: 0, c: 0, d: s };
  }

  /* 去掉编辑器追加的 scale 之后的线性矩阵（当前祖先与元素原始变换 × 原始变换）。
     实时从计算样式推导，因此祖先缩放 / 旋转等动态变化（如舞台整体缩放）也能正确换算。 */
  function baseLinear(el) {
    var m = linearTransform(el);
    var mm = moveState.get(el);
    if (mm && isFinite(mm.sx) && isFinite(mm.sy) && mm.sx > 1e-9 && mm.sy > 1e-9) {
      return { a: m.a / mm.sx, b: m.b / mm.sx, c: m.c / mm.sy, d: m.d / mm.sy };
    }
    return { a: m.a, b: m.b, c: m.c, d: m.d };
  }

  /* 把屏幕位移换成元素本地未缩放坐标中的位移（不受编辑器追加的 scale 影响） */
  function screenDeltaToLocal(el, dx, dy) {
    try {
      var m = baseLinear(el);
      var det = m.a * m.d - m.b * m.c;
      if (Math.abs(det) > 1e-9) {
        var x = (m.d * dx - m.c * dy) / det;
        var y = (-m.b * dx + m.a * dy) / det;
        if (isFinite(x) && isFinite(y)) return { x: x, y: y };
      }
    } catch (e) {}
    var s = pageScale(el) || 1;
    return { x: dx / s, y: dy / s };
  }

  /* 元素本地单位 → 屏幕像素的近似倍率（不含追加缩放，用于字号、圆角的换算） */
  function screenScale(el) {
    try {
      var m = baseLinear(el);
      var det = Math.abs(m.a * m.d - m.b * m.c);
      if (det > 1e-9) return Math.sqrt(det);
    } catch (e) {}
    return pageScale(el) || 1;
  }

  /* 元素本地 x / y 两个轴各自映射到屏幕的倍率（不含追加缩放；非等比缩放时宽高分别换算） */
  function screenAxes(el) {
    try {
      var m = baseLinear(el);
      var sx = Math.sqrt(m.a * m.a + m.b * m.b);
      var sy = Math.sqrt(m.c * m.c + m.d * m.d);
      if (sx > 1e-6 && sy > 1e-6) return { x: sx, y: sy };
    } catch (e) {}
    var s = pageScale(el) || 1;
    return { x: s, y: s };
  }

  /* ---------------- 变换（叠加在原有内联 transform 之后） ----------------
     写法：<原始变换> translate(tx, ty) scale(sx, sy)
     - 首次需要时把原始内联变换（或样式表的计算矩阵）固化为 base；
       不含追加缩放的线性基准每次由计算样式实时推导（baseLinear），以反映祖先变换的动态变化
     - tx / ty 用于移动与锚点补偿；sx / sy 用于“视觉缩放”方式调整大小 */
  function getMove(el) {
    var m = moveState.get(el);
    if (!m) {
      var base = el.style.transform || '';
      if (/^none$/i.test(base.trim())) base = '';
      if (!base) {
        /* 没有内联 transform 时，把它当前由样式表给出的变换矩阵固化为基线，
           这样移动一个带 rotate / scale / 居中的元素不会丢掉原有变换 */
        try {
          var ct = getComputedStyle(el).transform;
          if (ct && ct !== 'none') base = ct;
        } catch (e) {}
      }
      m = { base: base, tx: 0, ty: 0, sx: 1, sy: 1 };
      moveState.set(el, m);
    }
    if (m.sx === undefined) m.sx = 1;
    if (m.sy === undefined) m.sy = 1;
    return m;
  }

  function writeTransform(el, tx, ty, sx, sy) {
    var m = getMove(el);
    m.tx = tx; m.ty = ty;
    if (sx !== undefined && isFinite(sx)) m.sx = sx;
    if (sy !== undefined && isFinite(sy)) m.sy = sy;
    var parts = [];
    if (m.base) parts.push(m.base);
    if (Math.abs(m.tx) > 1e-9 || Math.abs(m.ty) > 1e-9) {
      parts.push('translate(' + fmtNum(m.tx) + 'px, ' + fmtNum(m.ty) + 'px)');
    }
    if (Math.abs(m.sx - 1) > 1e-6 || Math.abs(m.sy - 1) > 1e-6) {
      parts.push('scale(' + fmtScale(m.sx) + ', ' + fmtScale(m.sy) + ')');
    }
    var val = parts.join(' ');
    if (val) el.style.transform = val;
    else el.style.removeProperty('transform');
  }

  /* 只更新平移，保留当前缩放 */
  function writeMove(el, tx, ty) {
    var m = getMove(el);
    writeTransform(el, tx, ty, m.sx, m.sy);
  }

  function restoreMove(el, tx, ty, sx, sy) {
    var m = getMove(el);
    m.tx = tx; m.ty = ty;
    if (sx !== undefined && isFinite(sx)) m.sx = sx;
    if (sy !== undefined && isFinite(sy)) m.sy = sy;
  }

  function snapshotMove(el) {
    var m = getMove(el);
    return { style: el.getAttribute('style'), tx: m.tx, ty: m.ty, sx: m.sx, sy: m.sy };
  }

  function applyStyleAttr(el, str) {
    if (str === null || str === undefined || String(str).trim() === '') el.removeAttribute('style');
    else el.setAttribute('style', str);
  }

  /* ---------------- 提示 ---------------- */
  function toast(msg) {
    var el = $('toast');
    if (!el) return;
    el.textContent = msg;
    el.classList.add('show');
    if (toastTimer) clearTimeout(toastTimer);
    toastTimer = setTimeout(function () {
      el.classList.remove('show');
      toastTimer = 0;
    }, 1900);
  }

  /* ---------------- 文件下载 ---------------- */
  function cleanFileName(name) {
    var s = String(name || '').replace(/[\\/:*?"<>|\r\n\t]+/g, '_').replace(/\s+/g, ' ').trim().slice(0, 100);
    return s || 'page.html';
  }

  function defaultFileName() {
    var base = (document.title || 'page').replace(/[\\/:*?"<>|\s]+/g, '_').replace(/^_+|_+$/g, '').slice(0, 60) || 'page';
    return base + '-edited.html';
  }

  function download(text, name) {
    var blob = new Blob([text], { type: 'text/html;charset=utf-8' });
    var a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = cleanFileName(name);
    a.style.display = 'none';
    /* 临时锚点必须带上标记：编辑模式下的全局 click 拦截器需要放行它，
       否则 a.click() 的默认下载动作会被编辑器自己取消 */
    a.setAttribute('data-hedit-download', '1');
    (document.body || document.documentElement).appendChild(a);
    a.click();
    setTimeout(function () {
      try { URL.revokeObjectURL(a.href); } catch (e) {}
      if (a.parentNode) a.parentNode.removeChild(a);
    }, 4000);
  }

  /* ---------------- 历史（撤销 / 重做） ---------------- */
  function emitChange() {
    var api = W.__HEDIT__;
    if (!api) return;
    for (var i = 0; i < listeners.length; i++) {
      try { listeners[i](api); } catch (err) { console.error('[HEDIT] onChange 回调出错', err); }
    }
  }

  function onChange(fn) {
    if (typeof fn !== 'function') return function () {};
    listeners.push(fn);
    return function () {
      var i = listeners.indexOf(fn);
      if (i >= 0) listeners.splice(i, 1);
    };
  }

  function updateHistoryButtons() {
    var u = $('bUndo'), r = $('bRedo');
    if (u) { u.disabled = hist.undo.length === 0; }
    if (r) { r.disabled = hist.redo.length === 0; }
  }

  function pushHistory(rec, merge) {
    rec.time = nowMs();
    var top = hist.undo[hist.undo.length - 1];
    if (merge && top && rec.mergeKey && top.mergeKey === rec.mergeKey) {
      var sameSession = !!rec.session && top.session === rec.session;
      var idle = !rec.session && !top.session && (rec.time - top.time) < MERGE_WINDOW;
      if (sameSession || idle) {
        top.redo = rec.redo;
        top.label = rec.label || top.label;
        top.time = rec.time;
        top.nextState = ++stateSeq;
        currentStateId = top.nextState;
        hist.redo.length = 0;
        emitChange();
        updateHistoryButtons();
        return;
      }
    }
    rec.prevState = currentStateId;
    rec.nextState = ++stateSeq;
    currentStateId = rec.nextState;
    hist.undo.push(rec);
    while (hist.undo.length > HIST_LIMIT) hist.undo.shift();
    hist.redo.length = 0;
    emitChange();
    updateHistoryButtons();
  }

  /* 结束一次连续调节（颜色 / 透明度），下次修改不再与它合并 */
  function sealHistory() {
    var top = hist.undo[hist.undo.length - 1];
    if (top && !top.session) top.time = -1e15;
  }

  /* 修改行内样式：整体快照 style 属性，撤销/重做最干净 */
  function mutateStyle(el, fn, label, mergeKey) {
    if (!el || !el.style) return false;
    var before = el.getAttribute('style');
    fn(el.style);
    var after = el.getAttribute('style');
    if ((before || '') === (after || '')) {
      if (before === null && after !== null && after === '') el.removeAttribute('style');
      return false;
    }
    pushHistory({
      label: label || '修改样式',
      mergeKey: mergeKey || null,
      session: null,
      undo: function () { applyStyleAttr(el, before); },
      redo: function () { applyStyleAttr(el, after); }
    }, !!mergeKey);
    return true;
  }

  function commitMove(el, before, opts) {
    opts = opts || {};
    var m = getMove(el);
    var after = { style: el.getAttribute('style'), tx: m.tx, ty: m.ty, sx: m.sx, sy: m.sy };
    if ((after.style || '') === (before.style || '')) {
      if (before.style === null && after.style !== null && after.style === '') el.removeAttribute('style');
      return false;
    }
    pushHistory({
      label: opts.label || '移动元素',
      mergeKey: 'move:' + uid(el),
      session: opts.session || null,
      undo: function () { applyStyleAttr(el, before.style); restoreMove(el, before.tx, before.ty, before.sx, before.sy); },
      redo: function () { applyStyleAttr(el, after.style); restoreMove(el, after.tx, after.ty, after.sx, after.sy); }
    }, !!opts.merge);
    return true;
  }

  function afterHistory() {
    if (picked.length) {
      prunePicked();
      if (!picked.length) {
        select(null);
      } else {
        var p = $('panel');
        if (p) p.classList.add('on');
        refreshMultiBoxes();
        if (isMulti()) { hideBox(); syncMultiPanel(true); }
        else { refreshBox(); syncPanel(true); }
      }
    } else if (sel && !sel.isConnected) select(null);
    else if (sel) { refreshBox(); syncPanel(true); refreshMultiBoxes(); }
    updateHistoryButtons();
  }

  function undo() {
    if (!on) return;
    if (drag) finishDrag(false);
    if (resize) finishResize(false);
    leaveText();
    var rec = hist.undo.pop();
    if (!rec) { updateHistoryButtons(); toast('没有可撤销的操作'); return; }
    try { rec.undo(); } catch (err) { console.error('[HEDIT] 撤销失败', err); }
    hist.redo.push(rec);
    currentStateId = rec.prevState;
    afterHistory();
    emitChange();
    toast('已撤销：' + (rec.label || '操作'));
  }

  function redo() {
    if (!on) return;
    if (drag) finishDrag(false);
    if (resize) finishResize(false);
    leaveText();
    var rec = hist.redo.pop();
    if (!rec) { updateHistoryButtons(); toast('没有可重做的操作'); return; }
    try { rec.redo(); } catch (err) { console.error('[HEDIT] 重做失败', err); }
    hist.undo.push(rec);
    currentStateId = rec.nextState;
    afterHistory();
    emitChange();
    toast('已重做：' + (rec.label || '操作'));
  }

  /* ---------------- 样式表 / 界面结构 ---------------- */
  var CSS = [
    ':host{all:initial;}',
    '*,*::before,*::after{box-sizing:border-box;font-family:"Segoe UI","Microsoft YaHei UI","Microsoft YaHei","PingFang SC",system-ui,sans-serif;}',
    'button{font-family:inherit;}',

    /* 顶部工具栏 */
    '#bar{position:fixed;left:50%;top:0;transform:translateX(-50%);z-index:2147483647;display:none;align-items:center;gap:5px;',
    '  max-width:calc(100vw - 12px);padding:6px 10px;background:linear-gradient(180deg,#1e5589,#164371);color:#fff;',
    '  font-size:12.5px;line-height:1;border-radius:0 0 11px 11px;white-space:nowrap;overflow-x:auto;overflow-y:hidden;',
    '  scrollbar-width:none;pointer-events:auto;letter-spacing:.02em;',
    '  box-shadow:0 6px 22px rgba(10,30,55,.32),inset 0 -1px 0 rgba(255,255,255,.06);}',
    '#bar::-webkit-scrollbar{display:none;}',
    '#bar .brand{flex:0 0 auto;display:inline-flex;align-items:center;gap:6px;padding:0 4px 0 2px;font-weight:700;font-size:12px;letter-spacing:.05em;color:#f4f8fc;}',
    '#bar .dot{display:inline-block;width:7px;height:7px;border-radius:50%;background:#f0c36a;box-shadow:0 0 0 3px rgba(240,195,106,.18);animation:heditPulse 2.2s ease-in-out infinite;}',
    '@keyframes heditPulse{0%,100%{opacity:1;}50%{opacity:.45;}}',
    '#bar .sep{flex:0 0 auto;width:1px;height:16px;background:rgba(255,255,255,.18);margin:0 2px;}',
    '#bar button{flex:0 0 auto;display:inline-flex;align-items:center;justify-content:center;height:26px;padding:0 9px;border-radius:6px;',
    '  border:1px solid rgba(255,255,255,.18);background:rgba(255,255,255,.08);color:#f2f7fc;font-family:inherit;font-size:12px;line-height:1;',
    '  cursor:pointer;transition:background .12s,border-color .12s,opacity .12s;}',
    '#bar button:not(:disabled):hover{background:rgba(255,255,255,.2);border-color:rgba(255,255,255,.36);}',
    '#bar button:not(:disabled):active{background:rgba(0,0,0,.18);}',
    '#bar button:focus-visible{outline:2px solid #f0c36a;outline-offset:1px;}',
    '#bar button:disabled{opacity:.35;cursor:default;}',
    '#bar button.primary{background:#fff;color:#164371;border-color:#fff;font-weight:700;padding:0 12px;}',
    '#bar button.primary:not(:disabled):hover{background:#fff5df;border-color:#fff5df;}',
    '#bar button.help{width:26px;padding:0;font-weight:700;}',
    '#bar button.on{background:#f0c36a;color:#164371;border-color:#f0c36a;font-weight:700;}',

    /* 属性面板 */
    '#panel{position:fixed;right:12px;top:48px;width:272px;max-height:calc(100vh - 62px);overflow-y:auto;overscroll-behavior:contain;',
    '  z-index:2147483647;display:none;background:#fff;color:#172538;border:1px solid #dbe3ec;border-radius:12px;',
    '  padding:13px 14px 12px;box-shadow:0 14px 38px rgba(15,35,60,.2),0 2px 6px rgba(15,35,60,.08);font-size:12px;pointer-events:auto;scrollbar-width:thin;scrollbar-color:#cfd9e5 transparent;}',
    '#panel.on{display:block;}',
    '#panel::-webkit-scrollbar{width:6px;}',
    '#panel::-webkit-scrollbar-thumb{background:#d5dde8;border-radius:3px;}',
    '#panel .phead{display:flex;align-items:center;justify-content:space-between;margin-bottom:6px;}',
    '#panel .ptitle{font-size:11px;font-weight:700;color:#7f8da0;letter-spacing:.14em;}',
    '#panel .pbadge{font-size:10px;font-weight:700;letter-spacing:.06em;color:#1a4a78;background:#eef4fb;border-radius:4px;padding:2px 6px;}',
    '#pType{font-size:11.5px;line-height:1.5;color:#1a4a78;background:#f4f8fd;border:1px solid #dfe8f3;border-radius:6px;padding:5px 8px;',
    '  margin-bottom:8px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;min-height:26px;}',
    '#panel .nav{display:flex;gap:6px;}',
    '#panel .nav button{flex:1;padding:5px 0;}',
    '#panel .sec{display:flex;align-items:center;gap:6px;margin:12px 0 7px;padding-top:10px;border-top:1px solid #eef2f6;',
    '  font-size:11px;font-weight:700;color:#7f8da0;letter-spacing:.08em;}',
    '#panel .sec::before{content:"";display:inline-block;width:3px;height:10px;border-radius:2px;background:#ba8c38;}',
    '#panel .nav+.sec{margin-top:10px;}',
    '#panel .grid{display:grid;grid-template-columns:1fr 1fr;gap:7px 8px;}',
    '#panel .field{display:flex;align-items:center;gap:6px;min-width:0;}',
    '#panel .field>span:first-child{flex:0 0 auto;min-width:32px;font-size:11.5px;color:#5a6a7e;white-space:nowrap;}',
    '#panel input[type=number]{flex:1;min-width:0;width:100%;height:28px;padding:3px 7px;border:1px solid #d8e1ec;border-radius:6px;',
    '  background:#fff;color:#172538;font-family:inherit;font-size:12px;line-height:1.2;outline:none;transition:border-color .12s,box-shadow .12s;}',
    '#panel input[type=number]:focus{border-color:#2a6ca8;box-shadow:0 0 0 2px rgba(42,108,168,.15);}',
    '#panel input[type=number]:disabled{background:#f3f5f8;color:#9aa7b7;border-color:#e6eaf0;}',
    '#panel input[type=color]{flex:0 0 auto;width:42px;height:26px;padding:0;border:1px solid #d3dde9;border-radius:6px;background:#fff;cursor:pointer;outline:none;}',
    '#panel input[type=color]::-webkit-color-swatch-wrapper{padding:2px;}',
    '#panel input[type=color]::-webkit-color-swatch{border:none;border-radius:4px;}',
    '#panel input[type=color]:disabled{opacity:.4;cursor:not-allowed;}',
    '#panel .swatchwrap{display:flex;align-items:center;gap:4px;flex:1;min-width:0;}',
    '#panel button{font-family:inherit;font-size:12px;line-height:1.2;color:#243b55;background:#f7f9fc;border:1px solid #d8e1ec;',
    '  border-radius:6px;padding:5px 0;cursor:pointer;transition:background .12s,border-color .12s,color .12s;}',
    '#panel button:not(:disabled):hover{background:#edf3f9;border-color:#c3d2e3;}',
    '#panel button:focus-visible{outline:2px solid #2a6ca8;outline-offset:1px;}',
    '#panel button:disabled{opacity:.38;cursor:not-allowed;}',
    '#panel button.on{background:#e9f1fa;border-color:#1a4a78;color:#164a7b;font-weight:600;}',
    '#panel button.danger{color:#b23a32;border-color:#efd2ce;background:#fdf7f6;}',
    '#panel button.danger:not(:disabled):hover{background:#fbecea;}',
    '#panel button.mini{flex:0 0 auto;padding:0 6px;height:26px;font-size:11px;color:#5a6a7e;}',
    '#panel .alignrow{display:flex;gap:6px;margin-top:8px;}',
    '#panel .alignrow button{flex:1;}',
    '#panel .oprow{display:flex;align-items:center;gap:8px;margin-top:9px;}',
    '#panel .oplabel{flex:0 0 auto;font-size:11.5px;color:#5a6a7e;}',
    '#panel input[type=range]{flex:1;min-width:0;height:16px;padding:0;accent-color:#1a4a78;cursor:pointer;}',
    '#panel .opval{flex:0 0 auto;width:38px;text-align:right;font-size:11.5px;color:#4a5a6e;font-variant-numeric:tabular-nums;}',
    '#panel .stack{display:flex;gap:5px;}',
    '#panel .stack button{flex:1;padding:5px 0;font-size:11.5px;}',
    '#panel .row2{display:flex;gap:6px;}',
    '#panel .row2 button{flex:1;padding:6px 0;}',
    '#panel .hint{font-size:11px;line-height:1.65;color:#8a97a8;margin-top:10px;}',
    '#panel[data-kind=svg] .html-only{display:none !important;}',
    '#panel[data-multi="1"] .single-only{display:none !important;}',
    '#panel .m-picks,#panel .m-align-sec,#panel .m-align,#panel .m-dist,#panel .m-clear{display:none !important;}',
    '#panel[data-multi="1"] .m-picks{display:flex !important;}',
    '#panel[data-multi="1"] .m-align-sec{display:flex !important;}',
    '#panel[data-multi="1"] .m-align{display:grid !important;}',
    '#panel[data-multi="1"] .m-dist{display:flex !important;}',
    '#panel[data-multi="1"] .m-clear{display:block !important;}',
    '#panel .m-picks{flex-direction:column;gap:3px;max-height:112px;overflow:auto;margin:0 0 9px;padding:5px 7px;border:1px solid #e1e9f2;border-radius:7px;background:#fafcfe;}',
    '#panel .pickrow{display:flex;align-items:center;gap:6px;min-width:0;padding:2px 0;cursor:pointer;font-size:11.5px;line-height:1.5;color:#33475e;}',
    '#panel .pickrow input[type=checkbox]{flex:0 0 auto;width:13px;height:13px;margin:0;padding:0;accent-color:#1a4a78;cursor:pointer;}',
    '#panel .pickname{flex:1;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;}',
    '#panel .alignTools{grid-template-columns:repeat(3,1fr);gap:5px;}',
    '#panel .alignTools button{padding:6px 0;font-size:11.5px;}',
    '#panel .distrow{gap:6px;margin-top:6px;}',
    '#panel .distrow button{flex:1;padding:5px 0;font-size:11.5px;}',
    '#panel .m-clear{padding:6px 0 !important;}',
    '#panel input::placeholder{color:#9aa7b7;}',

    /* 选中框 */
    '#box{position:fixed;display:none;z-index:2147483646;pointer-events:none;border:1.5px solid #c4923c;border-radius:1px;',
    '  box-shadow:0 0 0 1px rgba(255,255,255,.62),0 0 0 3px rgba(196,146,60,.16);}',
    '#box.editing{border-style:dashed;border-color:#e0a43a;}',
    '#box .hedit-handle{position:absolute;display:none;pointer-events:auto;width:11px;height:11px;margin:0;padding:0;',
    '  background:#fff;border:1.5px solid #c4923c;border-radius:3px;box-shadow:0 1px 3px rgba(60,40,10,.28);',
    '  transition:background .1s,border-color .1s;}',
    '#box.resizable:not(.editing) .hedit-handle{display:block;}',
    '#box:not(.resizing) .hedit-handle:hover{background:#f3c66b;border-color:#a57a2e;}',
    '#box .hedit-handle[data-h="nw"]{left:-6px;top:-6px;cursor:nwse-resize;}',
    '#box .hedit-handle[data-h="n"]{left:50%;top:-4px;margin-left:-9px;width:18px;height:7px;border-radius:4px;cursor:ns-resize;}',
    '#box .hedit-handle[data-h="ne"]{right:-6px;top:-6px;cursor:nesw-resize;}',
    '#box .hedit-handle[data-h="e"]{right:-4px;top:50%;margin-top:-9px;width:7px;height:18px;border-radius:4px;cursor:ew-resize;}',
    '#box .hedit-handle[data-h="se"]{right:-6px;bottom:-6px;cursor:nwse-resize;}',
    '#box .hedit-handle[data-h="s"]{left:50%;bottom:-4px;margin-left:-9px;width:18px;height:7px;border-radius:4px;cursor:ns-resize;}',
    '#box .hedit-handle[data-h="sw"]{left:-6px;bottom:-6px;cursor:nesw-resize;}',
    '#box .hedit-handle[data-h="w"]{left:-4px;top:50%;margin-top:-9px;width:7px;height:18px;border-radius:4px;cursor:ew-resize;}',
    '#box.compact .hedit-handle[data-h="n"],#box.compact .hedit-handle[data-h="s"],#box.compact .hedit-handle[data-h="e"],#box.compact .hedit-handle[data-h="w"]{display:none;}',
    '#box.resizing{border-color:#e2a93f;}',

    /* 多选轮廓（各元素一个虚线框，主选元素为实线） */
    '#multiLayer{position:fixed;inset:0;display:none;z-index:2147483646;pointer-events:none;}',
    '#multiLayer .hedit-mout{position:fixed;display:none;pointer-events:none;border:1.5px dashed #c4923c;border-radius:2px;',
    '  box-sizing:border-box;background:rgba(240,195,106,.07);box-shadow:0 0 0 1px rgba(255,255,255,.45);}',
    '#multiLayer .hedit-mout.primary{border-style:solid;box-shadow:0 0 0 1px rgba(255,255,255,.62),0 0 0 3px rgba(196,146,60,.14);}',

    /* 右下角入口 */
    '#trig{position:fixed;right:14px;bottom:14px;width:38px;height:38px;border-radius:50%;background:#1a4a78;color:#fff;border:none;',
    '  cursor:pointer;z-index:2147483647;font-size:16px;line-height:1;box-shadow:0 3px 12px rgba(0,0,0,.3);opacity:.46;',
    '  transition:opacity .18s,transform .18s;pointer-events:auto;}',
    '#trig:hover{opacity:1;transform:scale(1.07);}',
    '#hintTip{position:fixed;right:60px;bottom:19px;z-index:2147483647;pointer-events:none;background:#172538;color:#fff;',
    '  font-size:11.5px;padding:6px 10px;border-radius:4px;opacity:0;transition:opacity .2s;white-space:nowrap;}',
    '#trig:hover+#hintTip{opacity:.94;}',

    /* 轻提示 */
    '#toast{position:fixed;left:50%;bottom:28px;transform:translate(-50%,8px);z-index:2147483647;max-width:80vw;',
    '  padding:8px 16px;border-radius:999px;background:#16324f;color:#fff;font-size:12.5px;line-height:1.4;letter-spacing:.02em;',
    '  white-space:nowrap;overflow:hidden;text-overflow:ellipsis;box-shadow:0 6px 20px rgba(8,25,45,.28);opacity:0;',
    '  pointer-events:none;transition:opacity .18s,transform .18s;}',
    '#toast.show{opacity:1;transform:translate(-50%,0);}',

    /* 帮助 */
    '#help{position:fixed;inset:0;z-index:2147483647;display:none;align-items:center;justify-content:center;background:rgba(9,22,38,.5);pointer-events:auto;}',
    '#help.on{display:flex;}',
    '#helpBox{width:min(476px,calc(100vw - 32px));max-height:calc(100vh - 40px);overflow:auto;background:#fff;color:#172538;',
    '  border-radius:14px;padding:20px 22px 16px;box-shadow:0 24px 70px rgba(5,18,35,.38);outline:none;}',
    '#helpBox .helphead{display:flex;align-items:center;justify-content:space-between;margin-bottom:6px;}',
    '#helpBox .helphead b{font-size:15px;font-weight:700;letter-spacing:.02em;color:#172538;}',
    '#helpClose{width:28px;height:28px;border:none;border-radius:8px;background:#f1f4f8;color:#55677c;font-size:18px;line-height:1;cursor:pointer;}',
    '#helpClose:hover{background:#e6ecf4;}',
    '#helpBox .hsub{font-size:11.5px;color:#8a97a8;margin-bottom:10px;}',
    '#helpBox .hrow{display:flex;align-items:center;justify-content:space-between;gap:16px;padding:7px 0;border-bottom:1px dashed #eef1f5;font-size:12.5px;}',
    '#helpBox .hrow:last-child{border-bottom:none;}',
    '#helpBox .hrow>span{color:#3c4d61;}',
    '#helpBox .keys{display:flex;align-items:center;gap:4px;flex:0 0 auto;color:#6d7e92;font-size:11.5px;flex-wrap:wrap;justify-content:flex-end;}',
    '#helpBox kbd{font-family:inherit;font-size:11px;line-height:1.2;padding:3px 6px;border:1px solid #d8e1ec;border-bottom-width:2px;border-radius:5px;background:#f7f9fc;color:#243b55;white-space:nowrap;}',
    '#helpBox .helpfoot{margin-top:12px;padding-top:10px;border-top:1px solid #eef2f6;font-size:11px;line-height:1.65;color:#8a97a8;}'
  ].join('\n');

  var HTML = [
    '<style>' + CSS + '</style>',

    '<button id="trig" type="button" title="编辑这个页面（Alt+Shift+E）" aria-label="进入编辑模式">✎</button>',
    '<div id="hintTip">点击进入编辑（Alt+Shift+E）</div>',

    '<div id="bar" role="toolbar" aria-label="页内编辑器工具栏">',
    '  <span class="brand"><i class="dot" aria-hidden="true"></i>编辑中</span>',
    '  <span class="sep"></span>',
    '  <button type="button" id="bAddText" title="在页面中央添加一段文字">＋文字</button>',
    '  <button type="button" id="bAddHeading" title="在页面中央添加标题">＋标题</button>',
    '  <button type="button" id="bAddButton" title="在页面中央添加按钮">＋按钮</button>',
    '  <button type="button" id="bAddBox" title="在页面中央添加方框">＋方框</button>',
    '  <button type="button" id="bAddImage" title="插入本地图片（以 Base64 嵌入导出的 HTML）">＋图片</button>',
    '  <span class="sep"></span>',
    '  <button type="button" id="bMulti" title="多选模式：开启后点击元素即可加选 / 取消（也可按住 Ctrl 或 Shift 点击元素）" aria-pressed="false">多选</button>',
    '  <span class="sep"></span>',
    '  <button type="button" id="bUndo" title="撤销（Ctrl+Z）" disabled>撤销</button>',
    '  <button type="button" id="bRedo" title="重做（Ctrl+Y）" disabled>重做</button>',
    '  <span class="sep"></span>',
    '  <button type="button" id="bSave" class="primary" title="导出修改后的 HTML（Ctrl+S）">导出 HTML</button>',
    '  <button type="button" id="bHelp" class="help" title="操作与快捷键说明" aria-label="操作与快捷键说明">?</button>',
    '  <button type="button" id="bExit" title="退出编辑模式（Esc）">退出</button>',
    '  <input type="file" id="imgFile" accept="image/*" hidden>',
    '</div>',

    '<div id="panel" role="dialog" aria-label="元素属性" data-kind="html">',
    '  <div class="phead"><span class="ptitle" id="pTitle">选 中 元 素</span><span class="pbadge" id="pKind">HTML</span></div>',
    '  <div id="pType">—</div>',
    '  <div class="picks m-picks" id="pPicks" aria-label="已选元素复选列表"></div>',
    '  <div class="nav single-only"><button type="button" id="pUpLevel">↑ 选父级</button><button type="button" id="pDownLevel">↓ 选子级</button></div>',

    '  <div class="sec m-align-sec">对齐与分布</div>',
    '  <div class="alignTools m-align" role="group" aria-label="多元素对齐与分布">',
    '    <button type="button" id="pAlLeft" title="左对齐：所有所选元素左边缘对齐到最左侧">左对齐</button>',
    '    <button type="button" id="pAlHCenter" title="水平居中：所有所选元素水平中心对齐到选区中心">水平居中</button>',
    '    <button type="button" id="pAlRight" title="右对齐：所有所选元素右边缘对齐到最右侧">右对齐</button>',
    '    <button type="button" id="pAlTop" title="顶对齐：所有所选元素顶边对齐到最上方">顶对齐</button>',
    '    <button type="button" id="pAlVCenter" title="垂直居中：所有所选元素垂直中心对齐到选区中心">垂直居中</button>',
    '    <button type="button" id="pAlBottom" title="底对齐：所有所选元素底边对齐到最下方">底对齐</button>',
    '  </div>',
    '  <div class="distrow m-dist">',
    '    <button type="button" id="pDistH" title="水平等距：至少 3 个元素，按中心水平均匀分布（两端保持不动）">水平等距</button>',
    '    <button type="button" id="pDistV" title="垂直等距：至少 3 个元素，按中心垂直均匀分布（两端保持不动）">垂直等距</button>',
    '  </div>',

    '  <div class="sec single-only">位置与尺寸</div>',
    '  <div class="grid single-only">',
    '    <div class="field"><span>X</span><input type="number" id="pX" step="1" inputmode="decimal" aria-label="水平位置 X"></div>',
    '    <div class="field"><span>Y</span><input type="number" id="pY" step="1" inputmode="decimal" aria-label="垂直位置 Y"></div>',
    '    <div class="field"><span>宽</span><input type="number" id="pW" step="1" min="1" aria-label="宽度"></div>',
    '    <div class="field"><span>高</span><input type="number" id="pH" step="1" min="1" aria-label="高度"></div>',
    '  </div>',

    '  <div class="sec" id="pFmtSec">文字与外观</div>',
    '  <div class="grid">',
    '    <div class="field"><span>字号</span><input type="number" id="pSize" step="1" min="1" aria-label="字号"></div>',
    '    <div class="field html-only"><span>圆角</span><input type="number" id="pRadius" step="1" min="0" aria-label="圆角"></div>',
    '    <div class="field"><span id="pColorLabel">文字色</span><input type="color" id="pColor" aria-label="文字或图形颜色"></div>',
    '    <div class="field html-only"><span>背景</span><span class="swatchwrap"><input type="color" id="pBg" aria-label="背景色"><button type="button" id="pBgClear" class="mini" title="把背景色清为透明">清</button></span></div>',
    '  </div>',
    '  <div class="alignrow"><button type="button" id="pL">左对齐</button><button type="button" id="pC">居中</button><button type="button" id="pR">右对齐</button></div>',
    '  <div class="oprow"><span class="oplabel">透明度</span><input type="range" id="pOp" min="0" max="1" step="0.01" aria-label="透明度"><span class="opval" id="pOpVal">100%</span></div>',

    '  <div class="sec single-only">层叠顺序</div>',
    '  <div class="stack single-only"><button type="button" id="pTop">置顶</button><button type="button" id="pRaise">上移</button><button type="button" id="pLower">下移</button><button type="button" id="pBottom">置底</button></div>',

    '  <div class="sec">操作</div>',
    '  <div class="row2"><button type="button" id="pDup" class="single-only" title="复制一份并偏移 20px（Ctrl+D）">复制元素</button><button type="button" id="pDel" class="danger" title="删除选中元素（Delete）">删除元素</button><button type="button" id="pClearPicks" class="m-clear" title="清空所有选中元素并退出多选">清空多选</button></div>',
    '  <div class="hint" id="pHint">双击文字可直接修改；方向键微调 1px，Shift + 方向键为 10px。</div>',
    '</div>',

    '<div id="help" role="dialog" aria-modal="true" aria-label="操作与快捷键">',
    '  <div id="helpBox" tabindex="-1">',
    '    <div class="helphead"><b>操作与快捷键</b><button type="button" id="helpClose" aria-label="关闭帮助">×</button></div>',
    '    <div class="hsub">编辑模式会暂时屏蔽页面自身的点击与键盘响应，退出后恢复。</div>',
    '    <div class="hrow"><span>进入 / 退出编辑</span><span class="keys"><kbd>Alt</kbd>+<kbd>Shift</kbd>+<kbd>E</kbd></span></div>',
    '    <div class="hrow"><span>选中元素</span><span class="keys">单击页面上的元素</span></div>',
    '    <div class="hrow"><span>复选多个元素</span><span class="keys"><kbd>Ctrl</kbd> / <kbd>Shift</kbd>+点击元素；或开启工具栏「多选」后直接点击加选 / 取消</span></div>',
    '    <div class="hrow"><span>取消多选</span><span class="keys">点空白处，或按 <kbd>Esc</kbd>（先退出多选，再按一次退出编辑）</span></div>',
    '    <div class="hrow"><span>多元素对齐 / 分布</span><span class="keys">多选后用面板「对齐与分布」；3 个以上可水平 / 垂直等距</span></div>',
    '    <div class="hrow"><span>统一调整格式</span><span class="keys">多选后修改字号、圆角、颜色、背景、透明度或文字对齐</span></div>',
    '    <div class="hrow"><span>批量微调 / 删除</span><span class="keys">方向键整体移动所选元素；<kbd>Delete</kbd> 删除全部所选</span></div>',
    '    <div class="hrow"><span>修改文字</span><span class="keys">双击，或选中后按 <kbd>Enter</kbd> / <kbd>F2</kbd></span></div>',
    '    <div class="hrow"><span>完成文字编辑</span><span class="keys"><kbd>Esc</kbd></span></div>',
    '    <div class="hrow"><span>拖动移动元素</span><span class="keys">按住元素拖动，不改变原有布局</span></div>',
    '    <div class="hrow"><span>微调位置</span><span class="keys"><kbd>方向键</kbd> 1px　<kbd>Shift</kbd>+<kbd>方向键</kbd> 10px</span></div>',
    '    <div class="hrow"><span>拖拽调整大小</span><span class="keys">所有可见元素（含 SVG）；<kbd>Shift</kbd>+拖手柄等比</span></div>',
    '    <div class="hrow"><span>撤销 / 重做</span><span class="keys"><kbd>Ctrl</kbd>+<kbd>Z</kbd>　<kbd>Ctrl</kbd>+<kbd>Y</kbd></span></div>',
    '    <div class="hrow"><span>复制选中元素</span><span class="keys"><kbd>Ctrl</kbd>+<kbd>D</kbd></span></div>',
    '    <div class="hrow"><span>删除选中元素</span><span class="keys"><kbd>Delete</kbd> / <kbd>Backspace</kbd></span></div>',
    '    <div class="hrow"><span>导出修改后的 HTML</span><span class="keys"><kbd>Ctrl</kbd>+<kbd>S</kbd></span></div>',
    '    <div class="hrow"><span>退出编辑模式</span><span class="keys"><kbd>Esc</kbd></span></div>',
    '    <div class="hrow"><span>打开本帮助</span><span class="keys"><kbd>?</kbd> 或点工具栏上的 ?</span></div>',
    '    <div class="helpfoot">面板里的「选父级 / 选子级」可逐层挑选被包裹的元素；「上移 / 下移」调整的是层叠顺序。多选时可在列表中勾选 / 取消元素，统一格式、对齐、批量删除各记为一条历史，按 Ctrl+Z 可一次撤销。</div>',
    '  </div>',
    '</div>',

    '<div id="toast" role="status" aria-live="polite"></div>',
    '<div id="box" aria-hidden="true">',
    '  <i class="hedit-handle" data-h="nw"></i><i class="hedit-handle" data-h="n"></i><i class="hedit-handle" data-h="ne"></i>',
    '  <i class="hedit-handle" data-h="e"></i><i class="hedit-handle" data-h="se"></i><i class="hedit-handle" data-h="s"></i>',
    '  <i class="hedit-handle" data-h="sw"></i><i class="hedit-handle" data-h="w"></i>',
    '</div>',
    '<div id="multiLayer" aria-hidden="true"></div>'
  ].join('\n');

  /* ---------------- 构建界面 ---------------- */
  function buildUI() {
    if (host) return;
    host = document.createElement('div');
    host.id = HOST_ID;
    host.style.cssText = 'position:fixed;inset:0;pointer-events:none;z-index:2147483647;';
    sh = host.attachShadow({ mode: 'open' });
    sh.innerHTML = HTML;
    (document.documentElement || document.body).appendChild(host);

    trigger = $('trig');
    trigger.addEventListener('click', function () { mount(); });

    function onUi(id, evt, fn) {
      var el = $(id);
      if (el) el.addEventListener(evt, fn);
    }

    onUi('bExit', 'click', unmount);
    onUi('bSave', 'click', function () { exportHtml(); });
    onUi('bUndo', 'click', undo);
    onUi('bRedo', 'click', redo);
    onUi('bHelp', 'click', openHelp);
    onUi('helpClose', 'click', closeHelp);
    var helpEl = $('help');
    if (helpEl) {
      helpEl.addEventListener('pointerdown', function (e) {
        if (e.target === helpEl) closeHelp();
      });
    }

    onUi('bAddText', 'click', function () { addNew('text'); });
    onUi('bAddHeading', 'click', function () { addNew('heading'); });
    onUi('bAddButton', 'click', function () { addNew('button'); });
    onUi('bAddBox', 'click', function () { addNew('box'); });
    onUi('bAddImage', 'click', function () { var f = $('imgFile'); if (f) f.click(); });
    onUi('imgFile', 'change', onPickImage);
    onUi('bMulti', 'click', function () { setMultiMode(!multiMode); });

    onUi('pUpLevel', 'click', selectParent);
    onUi('pDownLevel', 'click', selectChild);
    onUi('pDel', 'click', delSel);
    onUi('pDup', 'click', duplicateSel);
    onUi('pClearPicks', 'click', function () { if (!picked.length) return; select(null); toast('已清空多选'); });
    var alignBtnDefs = [
      ['pAlLeft', 'left'], ['pAlHCenter', 'hcenter'], ['pAlRight', 'right'],
      ['pAlTop', 'top'], ['pAlVCenter', 'vcenter'], ['pAlBottom', 'bottom'],
      ['pDistH', 'disth'], ['pDistV', 'distv']
    ];
    for (var ai = 0; ai < alignBtnDefs.length; ai++) {
      (function (id, mode) {
        onUi(id, 'click', function () { if (isMulti()) applyMultiAlign(mode); });
      })(alignBtnDefs[ai][0], alignBtnDefs[ai][1]);
    }
    onUi('pTop', 'click', function () { if (sel) stackBy(sel, 'top'); });
    onUi('pRaise', 'click', function () { if (sel) stackBy(sel, 'raise'); });
    onUi('pLower', 'click', function () { if (sel) stackBy(sel, 'lower'); });
    onUi('pBottom', 'click', function () { if (sel) stackBy(sel, 'bottom'); });
    onUi('pL', 'click', function () { applyAlign('left'); });
    onUi('pC', 'click', function () { applyAlign('center'); });
    onUi('pR', 'click', function () { applyAlign('right'); });
    onUi('pBgClear', 'click', function () {
      if (!sel) return;
      if (isMulti()) { applyMultiBgClear(); return; }
      if (isSVG(sel)) return;
      mutateStyle(sel, function (s) { s.backgroundColor = 'transparent'; }, '清除背景色');
      syncPanel(true);
    });

    /* 选框上的 8 向缩放手柄 */
    var handleEls = sh.querySelectorAll('.hedit-handle');
    for (var hi = 0; hi < handleEls.length; hi++) {
      (function (h) {
        h.addEventListener('pointerdown', function (e) {
          if (!on || !sel || resize) return;
          if (e.pointerType === 'mouse' && e.button !== 0) return;
          startResize(e, h.getAttribute('data-h') || '');
        });
      })(handleEls[hi]);
    }

    bindNumber('pX', function (v) { moveAxis('x', Math.round(v)); });
    bindNumber('pY', function (v) { moveAxis('y', Math.round(v)); });
    bindNumber('pW', function (v) { resizeSel('width', v); });
    bindNumber('pH', function (v) { resizeSel('height', v); });
    bindNumber('pSize', function (v) { resizeFont(v); });
    bindNumber('pRadius', function (v) { resizeRadius(v); });

    var pColor = $('pColor');
    if (pColor) {
      pColor.addEventListener('input', function () {
        if (!sel) return;
        var v = String(this.value || '');
        if (!/^#[0-9a-f]{6}$/i.test(v)) return;
        if (isMulti()) { applyMultiColor(v); return; }
        var svg = isSVG(sel);
        var stroke = svg && $('pColorLabel') && $('pColorLabel').textContent === '描边';
        var prop = svg ? (stroke ? 'stroke' : 'fill') : 'color';
        var label = svg ? (stroke ? '修改描边颜色' : '修改填充颜色') : '修改文字颜色';
        mutateStyle(sel, function (s) { s.setProperty(prop, v); }, label, 'color:' + prop + ':' + uid(sel));
      });
      pColor.addEventListener('change', sealHistory);
    }

    var pBg = $('pBg');
    if (pBg) {
      pBg.addEventListener('input', function () {
        if (!sel) return;
        var v = String(this.value || '');
        if (!/^#[0-9a-f]{6}$/i.test(v)) return;
        if (isMulti()) { applyMultiBg(v); return; }
        if (isSVG(sel)) return;
        mutateStyle(sel, function (s) { s.backgroundColor = v; }, '修改背景色', 'bg:' + uid(sel));
        syncPanel(true);
      });
      pBg.addEventListener('change', sealHistory);
    }

    var pOp = $('pOp');
    if (pOp) {
      pOp.addEventListener('input', function () {
        if (!sel) return;
        var v = parseFloat(this.value);
        if (!isFinite(v)) return;
        v = clamp(v, 0, 1);
        if (isMulti()) { applyMultiOpacity(v); return; }
        mutateStyle(sel, function (s) { s.opacity = String(Math.round(v * 100) / 100); }, '调整透明度', 'opacity:' + uid(sel));
        put($('pOpVal'), Math.round(v * 100) + '%');
      });
      pOp.addEventListener('change', sealHistory);
    }
    syncMultiButton();
  }

  /* ---------------- 面板数值输入绑定 ---------------- */
  function bindNumber(id, fn) {
    var el = $(id);
    if (!el) return;
    el.addEventListener('change', function () {
      if (!sel) return;
      var v = parseFloat(el.value);
      if (!isFinite(v)) { syncPanel(true); return; }
      fn(v);
      if (sel) syncPanel(true);
    });
    el.addEventListener('keydown', function (e) {
      if (e.key === 'Enter') { e.preventDefault(); el.blur(); }
      else if (e.key === 'Escape') {
        e.preventDefault();
        e.stopPropagation();
        syncPanel(true);
        el.blur();
      }
    });
    el.addEventListener('blur', function () {
      setTimeout(function () {
        if (!sel || !el.isConnected) return;
        var v = parseFloat(el.value);
        if (!isFinite(v)) syncPanel(true);
      }, 0);
    });
  }

  /* ---------------- 选中（单选 / 多选复选） ---------------- */
  function isMulti() { return picked.length > 1; }

  function validPick(el) {
    return !!el && el.nodeType === 1 && el !== document.body && el !== document.documentElement && el !== host && el.isConnected;
  }

  function prunePicked() {
    var arr = [];
    for (var i = 0; i < picked.length; i++) {
      var el = picked[i];
      if (validPick(el) && arr.indexOf(el) === -1) arr.push(el);
    }
    picked = arr;
    sel = picked.length ? picked[picked.length - 1] : null;
    return picked;
  }

  function syncMultiButton() {
    var b = $('bMulti');
    if (!b) return;
    b.classList.toggle('on', multiMode);
    b.setAttribute('aria-pressed', multiMode ? 'true' : 'false');
    b.title = multiMode
      ? '多选模式已开启：点击页面元素加选 / 取消，再点一次结束多选模式'
      : '多选模式：开启后点击元素即可加选 / 取消（也可按住 Ctrl 或 Shift 点击元素）';
  }

  /* 多选时每个选中元素一个虚线轮廓（主选元素为实线），不拦截鼠标事件 */
  function refreshMultiBoxes() {
    var layer = $('multiLayer');
    if (!layer) return;
    if (!isMulti()) {
      if (layer.style.display !== 'none') layer.style.display = 'none';
      return;
    }
    while (layer.children.length < picked.length) {
      var d = document.createElement('div');
      d.className = 'hedit-mout';
      layer.appendChild(d);
    }
    while (layer.children.length > picked.length) layer.removeChild(layer.lastChild);
    for (var i = 0; i < picked.length; i++) {
      var el = picked[i], node = layer.children[i];
      var r = el.getBoundingClientRect();
      var show = el.isConnected && (r.width > 0 || r.height > 0);
      node.className = 'hedit-mout' + (i === picked.length - 1 ? ' primary' : '');
      if (!show) { node.style.display = 'none'; continue; }
      node.style.display = 'block';
      node.style.left = r.left + 'px';
      node.style.top = r.top + 'px';
      node.style.width = Math.max(r.width, 2) + 'px';
      node.style.height = Math.max(r.height, 2) + 'px';
      node.title = describe(el);
    }
    if (layer.style.display !== 'block') layer.style.display = 'block';
  }

  function applySelectionUI(force) {
    var p = $('panel');
    prunePicked();
    syncMultiButton();
    if (!picked.length) {
      if (p) p.classList.remove('on');
      hideBox();
      refreshMultiBoxes();
      return;
    }
    if (p) p.classList.add('on');
    if (isMulti()) {
      hideBox();
      refreshMultiBoxes();
      syncMultiPanel(true);
    } else {
      refreshMultiBoxes();
      refreshBox();
      syncPanel(force === false ? undefined : true);
    }
  }

  function select(el) {
    if (el && (el === document.documentElement || el === document.body || el === host || el.nodeType !== 1)) el = null;
    var wasMultiMode = multiMode;
    var sameSingle = !!el && sel === el && picked.length === 1 && picked[0] === el && !wasMultiMode;
    multiMode = false;
    if (sameSingle) { syncMultiButton(); refreshBox(); syncPanel(); return; }
    if (!el) {
      picked = [];
      sel = null;
      var p = $('panel');
      if (p) p.classList.remove('on');
      hideBox();
      refreshMultiBoxes();
      syncMultiButton();
      return;
    }
    picked = [el];
    sel = el;
    var p2 = $('panel');
    if (p2) p2.classList.add('on');
    applySelectionUI(true);
  }

  /* 复选切换：Ctrl / Shift + 点击，或“多选”模式下的普通点击。
     与已有选中元素有父子关系的元素会先被移除，保持选中集合互不嵌套。 */
  function toggleMultiPick(t) {
    if (!validPick(t)) return;
    var ae = activeInRoot();
    if (ae && typeof ae.blur === 'function') { try { ae.blur(); } catch (err) {} }
    leaveText();
    var existed = picked.indexOf(t) !== -1;
    var arr = [];
    for (var i = 0; i < picked.length; i++) {
      var x = picked[i];
      if (x === t || !validPick(x)) continue;
      if (x.contains(t) || t.contains(x)) continue;
      arr.push(x);
    }
    if (!existed) arr.push(t);
    picked = arr;
    sel = picked.length ? picked[picked.length - 1] : null;
    applySelectionUI(true);
  }

  function removePickedAt(index) {
    if (index < 0 || index >= picked.length) return;
    picked.splice(index, 1);
    sel = picked.length ? picked[picked.length - 1] : null;
    applySelectionUI(true);
  }

  function setMultiMode(v) {
    v = !!v;
    if (multiMode === v) return;
    multiMode = v;
    syncMultiButton();
    if (v) toast('多选模式已开启：点击页面元素加选 / 取消，再点「多选」结束');
    else toast(isMulti() ? ('已结束多选模式，保留 ' + picked.length + ' 个元素的选择') : '已退出多选模式');
  }

  function hideBox() {
    var b = $('box');
    if (b) b.style.display = 'none';
  }

  function refreshBox() {
    var b = $('box');
    if (!b) return;
    if (isMulti()) { hideBox(); return; }
    if (!sel || !sel.isConnected) { hideBox(); return; }
    var r = sel.getBoundingClientRect();
    if (r.width === 0 && r.height === 0) { hideBox(); return; }
    var l = r.left + 'px', t = r.top + 'px', w = Math.max(r.width, 2) + 'px', h = Math.max(r.height, 2) + 'px';
    if (b.style.display !== 'block') b.style.display = 'block';
    if (boxCache.l !== l) { b.style.left = l; boxCache.l = l; }
    if (boxCache.t !== t) { b.style.top = t; boxCache.t = t; }
    if (boxCache.w !== w) { b.style.width = w; boxCache.w = w; }
    if (boxCache.h !== h) { b.style.height = h; boxCache.h = h; }
    var compact = (r.width < 36 || r.height < 26);
    if (boxCache.compact !== compact) { b.classList.toggle('compact', compact); boxCache.compact = compact; }
  }

  function tick() {
    rafId = 0;
    if (!on) return;
    if (sel) refreshBox();
    refreshMultiBoxes();
    rafId = W.requestAnimationFrame(tick);
  }

  function startTick() {
    if (!rafId && on) rafId = W.requestAnimationFrame(tick);
  }

  function stopTick() {
    if (rafId) { try { W.cancelAnimationFrame(rafId); } catch (e) {} rafId = 0; }
  }

  /* ---------------- 缩放能力与面板同步 ---------------- */
  function canResizeBox(el, cs) {
    var d = cs.display;
    if (d === 'inline' || d === 'contents' || d === 'none') return false;
    return true;
  }

  /* 读取元素的布局宽度 / 高度：css 值、内边距 + 边框、边框盒尺寸。
     面板与手柄修改的都是「边框盒」尺寸，因此带 padding / border 的按钮等也能所见即所得。 */
  function getBoxMetrics(el, cs) {
    cs = cs || getComputedStyle(el);
    var px = function (v) { var n = parseFloat(v); return isFinite(n) ? n : 0; };
    var cssW = parseFloat(cs.width);
    var cssH = parseFloat(cs.height);
    var insetW = px(cs.paddingLeft) + px(cs.paddingRight) + px(cs.borderLeftWidth) + px(cs.borderRightWidth);
    var insetH = px(cs.paddingTop) + px(cs.paddingBottom) + px(cs.borderTopWidth) + px(cs.borderBottomWidth);
    if (!isFinite(cssW)) cssW = Math.max(0, (el.offsetWidth || 0) - insetW);
    if (!isFinite(cssH)) cssH = Math.max(0, (el.offsetHeight || 0) - insetH);
    var borderBox = cs.boxSizing === 'border-box';
    return {
      cssW: cssW, cssH: cssH,
      insetW: insetW, insetH: insetH,
      boxW: cssW + (borderBox ? 0 : insetW),
      boxH: cssH + (borderBox ? 0 : insetH)
    };
  }

  /* 未变换的本地尺寸：HTML 用布局边框盒；SVG 用用户坐标系中的包围盒（getBBox） */
  function getLocalSize(el, cs) {
    cs = cs || getComputedStyle(el);
    if (isSVG(el)) {
      try {
        var b = el.getBBox();
        return { w: Math.max(0, b.width || 0), h: Math.max(0, b.height || 0) };
      } catch (e) {
        return { w: 0, h: 0 };
      }
    }
    if (cs.display === 'inline') {
      return { w: Math.max(0, el.offsetWidth || 0), h: Math.max(0, el.offsetHeight || 0) };
    }
    try {
      var m = getBoxMetrics(el, cs);
      return { w: m.boxW, h: m.boxH };
    } catch (e2) {
      return { w: Math.max(0, el.offsetWidth || 0), h: Math.max(0, el.offsetHeight || 0) };
    }
  }

  /* 有效本地尺寸：对行内元素的 offsetWidth 取不到、或 SVG 水平 / 垂直线 bbox 某一轴为 0 时，
     用屏幕上的框反向推导一个等效本地尺寸，保证缩放系数与面板数值仍可计算。 */
  function getEffectiveLocal(el, cs, r, pmv) {
    var ax = screenAxes(el);
    var sx = (pmv && isFinite(pmv.sx)) ? pmv.sx : 1;
    var sy = (pmv && isFinite(pmv.sy)) ? pmv.sy : 1;
    if (isOuterSVG(el)) {
      /* 最外层 <svg> 本身是一个替换盒：整体尺寸由 CSS 盒 / viewBox 视口决定，而不是内部内容的 getBBox */
      return {
        w: Math.max(r.width, 0.5) / Math.max(1e-6, ax.x * sx),
        h: Math.max(r.height, 0.5) / Math.max(1e-6, ax.y * sy),
        axes: ax
      };
    }
    var ll = getLocalSize(el, cs);
    var w = ll.w, h = ll.h;
    if (!(w > 0.01)) w = Math.max(r.width, 0.5) / Math.max(1e-6, ax.x * sx);
    if (!(h > 0.01)) h = Math.max(r.height, 0.5) / Math.max(1e-6, ax.y * sy);
    return { w: w, h: h, axes: ax };
  }

  function peekMove(el) {
    var m = moveState.get(el);
    return {
      tx: m ? m.tx : 0, ty: m ? m.ty : 0,
      sx: (m && isFinite(m.sx)) ? m.sx : 1,
      sy: (m && isFinite(m.sy)) ? m.sy : 1
    };
  }

  /* 宽 / 高是否带有正的 CSS transition：有过渡时写入 width / height 会延迟生效，
     无法即时测量，直接走变换缩放，避免等待动画或产生双重变化 */
  function hasSizeTransition(cs) {
    var props = String(cs.transitionProperty || '').split(',');
    var durs = String(cs.transitionDuration || '').split(',');
    for (var i = 0; i < props.length; i++) {
      var p = props[i].trim();
      var d = durs[i % durs.length] ? durs[i % durs.length].trim() : '0s';
      var sec = d.indexOf('ms') !== -1 ? parseFloat(d) / 1000 : parseFloat(d);
      if (!(sec > 0)) continue;
      if (p === 'all' || p === 'width' || p === 'height') return true;
    }
    return false;
  }

  /* 是否可以用真实 width / height 调整（“布局尺寸”模式）。
     其余元素（SVG、行内、带旋转 / 翻转 / 自身缩放、有尺寸过渡、以及实测被布局约束的元素）
     使用变换缩放（“视觉缩放”模式）。 */
  function canBoxResize(el, cs) {
    if (!el || !el.style || isSVG(el)) return false;
    if (scaleOnly.has(el)) return false;
    cs = cs || getComputedStyle(el);
    if (!canResizeBox(el, cs)) return false;
    if (hasSizeTransition(cs)) return false;
    var m = baseLinear(el);
    var scaleRef = Math.max(1, Math.abs(m.a), Math.abs(m.d));
    if (Math.abs(m.b) > 0.002 * scaleRef || Math.abs(m.c) > 0.002 * scaleRef) return false;
    return m.a > 1e-6 && m.d > 1e-6;
  }

  function getResizeMode(el, cs) {
    return canBoxResize(el, cs) ? 'box' : 'scale';
  }

  /* CSS transform 对“非替换的行内框”不生效。开始视觉缩放前把它临时转为 inline-block，
     转换会进入样式快照，撤销 / 取消时恢复原来的 display；替换元素（img 等）与 SVG 无需转换。 */
  function ensureTransformable(el, cs) {
    if (!el || !el.style || isSVG(el)) return false;
    if (el.namespaceURI && el.namespaceURI !== 'http://www.w3.org/1999/xhtml') return false;
    if (REPLACED[el.tagName]) return false;
    if (cs.display === 'inline') {
      /* 一旦进入过视觉缩放，后续也固定走缩放模式（即使现在已变成 inline-block） */
      scaleOnly.add(el);
      el.style.display = 'inline-block';
      return true;
    }
    return false;
  }

  /* 给定当前缩放系数，返回某一轴的可用缩放范围：
     缩放后本地视觉尺寸不小于 RESIZE_MIN；原本就比 RESIZE_MIN 更小的元素不允许缩得比原始更小，但允许放大。 */
  function scaleLimits(localSize, s0) {
    if (!(localSize > 0.01)) {
      return { min: Math.max(1e-4, s0 * 0.01), max: Math.max(s0 * 100, s0 + 1) };
    }
    var lo = Math.min(s0, RESIZE_MIN / localSize);
    var hi = Math.max(s0, RESIZE_MAX / localSize);
    if (!(lo > 1e-6)) lo = 1e-6;
    if (hi < lo) hi = lo;
    return { min: lo, max: hi };
  }

  function syncPanel(mode) {
    if (!sel || !sel.isConnected) return;
    if (isMulti()) { syncMultiPanel(mode); return; }
    var force = mode === true || mode === 'force';
    var live = mode === 'live';
    var p = $('panel');
    if (!p) return;
    var cs = getComputedStyle(sel);
    var r = sel.getBoundingClientRect();
    var svg = isSVG(sel);
    var tag = sel.tagName.toLowerCase();
    var visible = (r.width > 0 || r.height > 0);

    if (live) {
      put($('pX'), Math.round(r.left));
      put($('pY'), Math.round(r.top));
      if (visible) {
        try {
          var pmvLive = peekMove(sel);
          var locLive = getEffectiveLocal(sel, cs, r, pmvLive);
          put($('pW'), Math.round(locLive.w * locLive.axes.x * pmvLive.sx));
          put($('pH'), Math.round(locLive.h * locLive.axes.y * pmvLive.sy));
        } catch (e) {}
      }
      return;
    }

    var active = force ? null : activeInRoot();

    /* 元素类型 */
    var desc = describe(sel);
    var pType = $('pType');
    if (pType) { if (pType.textContent !== desc) pType.textContent = desc; pType.title = desc; }
    p.setAttribute('data-kind', svg ? 'svg' : 'html');
    put($('pKind'), svg ? 'SVG' : 'HTML');
    p.setAttribute('data-multi', '0');
    put($('pTitle'), '选 中 元 素');
    put($('pFmtSec'), '文字与外观');
    var pDelBtn = $('pDel');
    if (pDelBtn) { pDelBtn.textContent = '删除元素'; pDelBtn.title = '删除选中元素（Delete）'; }
    var picksBox = $('pPicks');
    if (picksBox && picksBox.children.length) picksBox.innerHTML = '';
    pickSig = '';

    /* 位置与尺寸（面板显示屏幕视觉像素；写入时按元素缩放换算） */
    var scale = screenScale(sel) || 1;
    var axes = screenAxes(sel);
    var pX = $('pX'), pY = $('pY'), pW = $('pW'), pH = $('pH');
    setInput(pX, Math.round(r.left), active);
    setInput(pY, Math.round(r.top), active);
    var pmv = peekMove(sel);
    var locNow = getEffectiveLocal(sel, cs, r, pmv);
    var visualW = visible ? locNow.w * axes.x * pmv.sx : 0;
    var visualH = visible ? locNow.h * axes.y * pmv.sy : 0;
    var canW = visible;
    var boxMode = canBoxResize(sel, cs);
    var canHandles = visible;
    var boxEl = $('box');
    if (boxEl) boxEl.classList.toggle('resizable', canHandles);
    var whTitle;
    if (!visible) whTitle = '当前元素不可见，无法调整大小';
    else if (svg) whTitle = '拖动选框上的手柄，或在此输入宽 / 高（整体缩放，屏幕视觉像素）';
    else if (boxMode) whTitle = '拖动选框上的手柄，或在此输入宽 / 高（屏幕视觉像素，含内边距与边框）';
    else whTitle = '拖动选框上的手柄，或在此输入宽 / 高（整体缩放，屏幕视觉像素）';
    if (pW) { pW.disabled = !canW; pW.title = whTitle; }
    if (pH) { pH.disabled = !canW; pH.title = whTitle; }
    setInput(pW, Math.round(visualW), active);
    setInput(pH, Math.round(visualH), active);

    /* 字号 */
    var fontOk = !svg || tag === 'text' || tag === 'tspan';
    var pSize = $('pSize');
    if (pSize) {
      pSize.disabled = !fontOk;
      pSize.title = fontOk ? '字号（屏幕视觉像素）' : '该 SVG 图形不支持调整字号';
      pSize.placeholder = '';
      setInput(pSize, Math.round((parseFloat(cs.fontSize) || 0) * scale), active);
    }

    /* 圆角（仅 HTML） */
    var pRadius = $('pRadius');
    if (pRadius) {
      var rad = parseFloat(cs.borderTopLeftRadius);
      if (!isFinite(rad)) rad = 0;
      pRadius.placeholder = '';
      setInput(pRadius, Math.round(rad * scale), active);
    }

    /* 颜色 */
    var pColor = $('pColor'), pColorLabel = $('pColorLabel');
    if (pColor && pColorLabel) {
      if (svg) {
        var strokeOnly = (cs.fill === 'none' && cs.stroke !== 'none' && !/^url\(/i.test(cs.stroke || ''));
        var fillIsUrl = /^url\(/i.test(cs.fill || '');
        var useStroke = strokeOnly || (fillIsUrl && cs.stroke !== 'none' && !/^url\(/i.test(cs.stroke || ''));
        var cur = useStroke ? cs.stroke : cs.fill;
        var unavailable = cur === 'none' || /^url\(/i.test(cur || '');
        pColorLabel.textContent = useStroke ? '描边' : '填充';
        pColor.disabled = unavailable;
        pColor.title = unavailable ? '该图形使用渐变或未设置该颜色，请用源码修改' : '修改' + (useStroke ? '描边' : '填充') + '颜色';
        setInput(pColor, pickerHex(cur), active);
      } else {
        pColorLabel.textContent = '文字色';
        pColor.disabled = false;
        pColor.title = '修改文字颜色';
        setInput(pColor, pickerHex(cs.color), active);
      }
    }

    /* 背景（仅 HTML） */
    var pBg = $('pBg'), pBgClear = $('pBgClear');
    if (pBg) {
      var bg = cs.backgroundColor || 'transparent';
      var bgTransparent = isTransparentColor(bg);
      setInput(pBg, bgTransparent ? '#ffffff' : rgb2hex(bg, '#ffffff'), active);
      if (pBgClear) pBgClear.disabled = bgTransparent;
    }

    /* 对齐 */
    var alignOk = !svg || tag === 'text' || tag === 'tspan';
    var curAlign = 'left';
    if (svg) {
      if (alignOk) {
        var ta = (cs.getPropertyValue('text-anchor') || cs.textAnchor || 'start').trim();
        curAlign = ta === 'middle' ? 'center' : (ta === 'end' ? 'right' : 'left');
      }
    } else {
      var t = cs.textAlign || 'start';
      if (t === 'center') curAlign = 'center';
      else if (t === 'right' || t === 'end') curAlign = 'right';
      else curAlign = 'left';
    }
    var alignBtns = [['pL', 'left', '左对齐'], ['pC', 'center', '居中'], ['pR', 'right', '右对齐']];
    for (var i = 0; i < alignBtns.length; i++) {
      var ab = $(alignBtns[i][0]);
      if (!ab) continue;
      ab.disabled = !alignOk;
      ab.classList.toggle('on', alignOk && curAlign === alignBtns[i][1]);
      ab.title = alignOk ? ('文字' + alignBtns[i][2]) : '该 SVG 图形不支持文字对齐';
    }

    /* 透明度 */
    var op = parseFloat(cs.opacity);
    if (!isFinite(op)) op = 1;
    setInput($('pOp'), op, active);
    put($('pOpVal'), Math.round(op * 100) + '%');

    /* 层叠 */
    var stackIds = ['pTop', 'pRaise', 'pLower', 'pBottom'];
    for (var j = 0; j < stackIds.length; j++) {
      var sb = $(stackIds[j]);
      if (!sb) continue;
      sb.disabled = svg;
      sb.title = svg ? 'SVG 图形的层级请在源码中调整' : STACK_TITLES[stackIds[j]];
    }

    /* 层级导航 */
    var up = $('pUpLevel'), down = $('pDownLevel');
    var par = sel.parentElement;
    var canUp = !!par && par !== document.body && par !== document.documentElement && par !== host;
    if (up) { up.disabled = !canUp; up.title = canUp ? '选择上一级父元素' : '已是可选的顶层元素'; }
    var child = sel.firstElementChild;
    if (down) { down.disabled = !child; down.title = child ? '选择第一个子元素' : '该元素没有子元素'; }

    var hintText;
    if (svg) hintText = 'SVG：可拖动、改填充或描边；拖手柄或输入宽 / 高可整体缩放（Shift 等比）。';
    else if (visible && boxMode) hintText = '拖选框上的手柄可改大小（按住 Shift 等比）；双击文字可直接修改；方向键微调 1px。';
    else if (visible) hintText = '拖手柄可整体缩放（Shift 等比），也可输入宽 / 高；双击文字可直接修改。';
    else hintText = '双击文字可直接修改；方向键微调 1px，Shift + 方向键为 10px。';
    put($('pHint'), hintText);
  }

  /* ---------------- 多选面板与批量格式 / 对齐 ---------------- */
  var ALIGN_BTN_DEFS = [
    ['pAlLeft', 'left'], ['pAlHCenter', 'hcenter'], ['pAlRight', 'right'],
    ['pAlTop', 'top'], ['pAlVCenter', 'vcenter'], ['pAlBottom', 'bottom'],
    ['pDistH', 'disth'], ['pDistV', 'distv']
  ];
  var ALIGN_LABELS = {
    left: '左对齐', hcenter: '水平居中', right: '右对齐',
    top: '顶对齐', vcenter: '垂直居中', bottom: '底对齐',
    disth: '水平等距分布', distv: '垂直等距分布'
  };
  var ALIGN_TITLES = {
    left: '左对齐：所有所选元素的左边缘对齐到最左侧',
    hcenter: '水平居中：所有所选元素的水平中心对齐到选区中心',
    right: '右对齐：所有所选元素的右边缘对齐到最右侧',
    top: '顶对齐：所有所选元素的顶边对齐到最上方',
    vcenter: '垂直居中：所有所选元素的垂直中心对齐到选区中心',
    bottom: '底对齐：所有所选元素的底边对齐到最下方',
    disth: '水平等距：至少 3 个元素，按中心水平均匀分布（两端保持不动）',
    distv: '垂直等距：至少 3 个元素，按中心垂直均匀分布（两端保持不动）'
  };

  /* 读取 SVG 图形可改的“主色”属性：纯描边改描边，否则改填充；渐变 / 无填充不可直接改 */
  function svgMainColorInfo(el, cs) {
    cs = cs || getComputedStyle(el);
    var strokeOnly = (cs.fill === 'none' && cs.stroke !== 'none' && !/^url\(/i.test(cs.stroke || ''));
    var fillIsUrl = /^url\(/i.test(cs.fill || '');
    var useStroke = strokeOnly || (fillIsUrl && cs.stroke !== 'none' && !/^url\(/i.test(cs.stroke || ''));
    var cur = useStroke ? cs.stroke : cs.fill;
    return {
      prop: useStroke ? 'stroke' : 'fill',
      color: cur,
      unavailable: cur === 'none' || /^url\(/i.test(cur || '')
    };
  }

  function getColorTarget(el) {
    var cs = getComputedStyle(el);
    if (isSVG(el)) {
      var info = svgMainColorInfo(el, cs);
      return { prop: info.prop, hex: info.unavailable ? '#000000' : pickerHex(info.color), unavailable: info.unavailable };
    }
    return { prop: 'color', hex: pickerHex(cs.color), unavailable: false };
  }

  function commonValue(arr) {
    if (!arr.length) return null;
    for (var i = 1; i < arr.length; i++) if (arr[i] !== arr[0]) return null;
    return arr[0];
  }

  function setCommonNumberInput(input, values, enabled, active) {
    if (!input) return;
    input.placeholder = '混合';
    if (input === active) return;
    var common = null;
    if (enabled && values.length) {
      common = values[0];
      for (var i = 1; i < values.length; i++) if (values[i] !== common) { common = null; break; }
    }
    var v = (enabled && common !== null) ? String(common) : '';
    if (input.value !== v) input.value = v;
  }

  function renderPickList() {
    var box = $('pPicks');
    if (!box) return;
    var sig = picked.map(function (el) { return uid(el) + ':' + describe(el); }).join('|');
    if (pickSig === sig && box.children.length === picked.length) return;
    pickSig = sig;
    box.innerHTML = '';
    for (var i = 0; i < picked.length; i++) {
      (function (idx) {
        var el = picked[idx];
        var row = document.createElement('label');
        row.className = 'pickrow';
        var cb = document.createElement('input');
        cb.type = 'checkbox';
        cb.checked = true;
        cb.setAttribute('data-pick-index', String(idx));
        cb.setAttribute('aria-label', '已选中：' + describe(el) + '，取消勾选可从多选中移除');
        cb.addEventListener('change', function () { if (!this.checked) removePickedAt(idx); });
        var txt = document.createElement('span');
        txt.className = 'pickname';
        txt.textContent = describe(el);
        txt.title = describe(el);
        row.appendChild(cb);
        row.appendChild(txt);
        box.appendChild(row);
      })(i);
    }
  }

  /* 计算一组元素的屏幕外接矩形对齐 / 分布方案（不修改 DOM） */
  function multiAlignPlan(mode) {
    var els = [], rs = [];
    for (var i = 0; i < picked.length; i++) {
      var el = picked[i];
      if (!el || !el.isConnected) continue;
      var r = el.getBoundingClientRect();
      if (!(r.width > 0 || r.height > 0)) continue;
      els.push(el);
      rs.push(r);
    }
    var plan = [];
    if (els.length < 2) return plan;
    if (mode === 'disth' || mode === 'distv') {
      if (els.length < 3) return plan;
      var centers = [];
      for (i = 0; i < els.length; i++) centers.push(mode === 'disth' ? rs[i].left + rs[i].width / 2 : rs[i].top + rs[i].height / 2);
      var order = [];
      for (i = 0; i < els.length; i++) order.push(i);
      order.sort(function (a, b) { return centers[a] - centers[b]; });
      var first = centers[order[0]], last = centers[order[order.length - 1]];
      if (!(last - first > 0.5)) return plan;
      var step = (last - first) / (order.length - 1);
      for (var j = 1; j < order.length - 1; j++) {
        var idx = order[j];
        var dd = first + step * j - centers[idx];
        if (Math.abs(dd) > 0.05) plan.push(mode === 'disth' ? { el: els[idx], dx: dd, dy: 0 } : { el: els[idx], dx: 0, dy: dd });
      }
      return plan;
    }
    var L = Infinity, R = -Infinity, T = Infinity, B = -Infinity;
    for (i = 0; i < rs.length; i++) {
      var q = rs[i];
      if (q.left < L) L = q.left;
      if (q.right > R) R = q.right;
      if (q.top < T) T = q.top;
      if (q.bottom > B) B = q.bottom;
    }
    for (i = 0; i < els.length; i++) {
      q = rs[i];
      var dx = 0, dy = 0;
      if (mode === 'left') dx = L - q.left;
      else if (mode === 'right') dx = R - q.right;
      else if (mode === 'hcenter') dx = (L + R) / 2 - (q.left + q.right) / 2;
      else if (mode === 'top') dy = T - q.top;
      else if (mode === 'bottom') dy = B - q.bottom;
      else if (mode === 'vcenter') dy = (T + B) / 2 - (q.top + q.bottom) / 2;
      if (Math.abs(dx) > 0.05 || Math.abs(dy) > 0.05) plan.push({ el: els[i], dx: dx, dy: dy });
    }
    return plan;
  }

  function snapshotPickedOriginals() {
    var arr = [];
    for (var i = 0; i < picked.length; i++) {
      var el = picked[i];
      if (!validPick(el)) continue;
      var o = snapshotMove(el);
      o.el = el;
      arr.push(o);
    }
    return arr;
  }

  /* 对齐 / 微调前把非替换的行内 HTML 元素临时转为 inline-block（transform 才能生效）；
     转换包含在原子的历史快照中，撤销 / 取消会还原 */
  function convertInlinePicks() {
    for (var i = 0; i < picked.length; i++) {
      var el = picked[i];
      if (!validPick(el) || isSVG(el)) continue;
      try { ensureTransformable(el, getComputedStyle(el)); } catch (e) {}
    }
  }

  function applyMovePlan(plan) {
    for (var i = 0; i < plan.length; i++) {
      var mv = plan[i];
      if (!mv.el.isConnected) continue;
      var d = screenDeltaToLocal(mv.el, mv.dx, mv.dy);
      var m = getMove(mv.el);
      writeMove(mv.el, m.tx + d.x, m.ty + d.y);
    }
  }

  function restoreSnapshots(list) {
    for (var i = 0; i < list.length; i++) {
      var o = list[i];
      if (!o || !o.el) continue;
      applyStyleAttr(o.el, o.style);
      restoreMove(o.el, o.tx, o.ty, o.sx, o.sy);
    }
  }

  /* 把批量移动 / 转换前后的快照写入一条历史（可合并），返回是否有变化 */
  function commitSnapshots(originals, label, mergeKey) {
    var changes = [];
    for (var i = 0; i < originals.length; i++) {
      var o = originals[i];
      if (!o || !o.el) continue;
      var m = getMove(o.el);
      var after = { style: o.el.getAttribute('style'), tx: m.tx, ty: m.ty, sx: m.sx, sy: m.sy };
      if ((after.style || '') !== (o.style || '')) changes.push({ el: o.el, before: o, after: after });
    }
    if (!changes.length) return false;
    pushHistory({
      label: label || '批量操作',
      mergeKey: mergeKey || null,
      session: null,
      undo: function () {
        for (var k = 0; k < changes.length; k++) {
          var c = changes[k];
          applyStyleAttr(c.el, c.before.style);
          restoreMove(c.el, c.before.tx, c.before.ty, c.before.sx, c.before.sy);
        }
      },
      redo: function () {
        for (var k = 0; k < changes.length; k++) {
          var c = changes[k];
          applyStyleAttr(c.el, c.after.style);
          restoreMove(c.el, c.after.tx, c.after.ty, c.after.sx, c.after.sy);
        }
      }
    }, !!mergeKey);
    return true;
  }

  /* 多元素对齐 / 均分：全部只做平移（transform），不改变原有布局与层级 */
  function applyMultiAlign(mode) {
    if (!isMulti()) return;
    var label = ALIGN_LABELS[mode] || '对齐';
    var isDist = mode === 'disth' || mode === 'distv';
    var originals = snapshotPickedOriginals();
    convertInlinePicks();
    var plan = multiAlignPlan(mode);
    if (!plan.length) {
      restoreSnapshots(originals);
      refreshMultiBoxes();
      syncMultiPanel(true);
      toast(isDist ? '所选元素已按中心均匀分布，无需调整' : '所选元素已经对齐，无需调整');
      return;
    }
    applyMovePlan(plan);
    var changed = commitSnapshots(originals, (isDist ? '分布：' : '对齐：') + label, null);
    refreshMultiBoxes();
    syncMultiPanel(true);
    if (changed) toast((isDist ? '已等距分布 ' : '已对齐 ') + plan.length + ' 个元素：' + label);
  }

  function nudgeMulti(sxStep, syStep, label) {
    if (!isMulti()) return;
    var originals = snapshotPickedOriginals();
    convertInlinePicks();
    for (var i = 0; i < originals.length; i++) {
      var o = originals[i];
      if (!o.el.isConnected) continue;
      var d = screenDeltaToLocal(o.el, sxStep, syStep);
      var m = getMove(o.el);
      writeMove(o.el, m.tx + d.x, m.ty + d.y);
    }
    commitSnapshots(originals, label || '微调位置', 'multinudge');
    refreshMultiBoxes();
    syncMultiPanel();
  }

  /* 通用批量样式修改：返回实际变化的元素个数；mergeKey 让连续取色 / 拖动滑块合并为一条历史 */
  function mutateMulti(fn, label, mergeKey) {
    var changes = [];
    for (var i = 0; i < picked.length; i++) {
      var el = picked[i];
      if (!el || !el.style || !el.isConnected) continue;
      var before = el.getAttribute('style');
      fn(el.style, el);
      var after = el.getAttribute('style');
      if ((before || '') !== (after || '')) changes.push({ el: el, before: before, after: after });
    }
    if (!changes.length) return 0;
    pushHistory({
      label: label || '批量修改',
      mergeKey: mergeKey || null,
      session: null,
      undo: function () { for (var k = 0; k < changes.length; k++) applyStyleAttr(changes[k].el, changes[k].before); },
      redo: function () { for (var k = 0; k < changes.length; k++) applyStyleAttr(changes[k].el, changes[k].after); }
    }, !!mergeKey);
    refreshMultiBoxes();
    return changes.length;
  }

  /* 统一字号 / 圆角 / 文字对齐：只作用于支持该属性的元素，其余自动跳过 */
  function applyMultiFormat(kind, val) {
    var applicable = 0;
    var labels = { font: '统一字号', radius: '统一圆角', align: '统一文字对齐' };
    var changed = mutateMulti(function (s, el) {
      var svg = isSVG(el);
      var tag = el.tagName.toLowerCase();
      if (kind === 'font') {
        if (svg && tag !== 'text' && tag !== 'tspan') return;
        applicable++;
        var k = screenScale(el) || 1;
        s.fontSize = Math.round((val / k) * 100) / 100 + 'px';
      } else if (kind === 'radius') {
        if (svg) return;
        applicable++;
        var kr = screenScale(el) || 1;
        s.borderRadius = Math.round((val / kr) * 100) / 100 + 'px';
      } else if (kind === 'align') {
        if (svg) {
          if (tag !== 'text' && tag !== 'tspan') return;
          applicable++;
          s.setProperty('text-anchor', val === 'left' ? 'start' : (val === 'center' ? 'middle' : 'end'));
        } else {
          applicable++;
          s.textAlign = val;
        }
      }
    }, labels[kind] || '统一格式', null);
    return { applicable: applicable, changed: changed };
  }

  function applyMultiColor(hex) {
    if (!/^#[0-9a-f]{6}$/i.test(hex || '')) return;
    mutateMulti(function (s, el) {
      if (isSVG(el)) {
        var info = svgMainColorInfo(el);
        if (info.unavailable) return;
        s.setProperty(info.prop, hex);
      } else {
        s.color = hex;
      }
    }, '统一文字 / 填充颜色', 'multicolor');
    syncMultiPanel();
  }

  function applyMultiBg(hex) {
    if (!/^#[0-9a-f]{6}$/i.test(hex || '')) return;
    mutateMulti(function (s, el) {
      if (isSVG(el)) return;
      s.backgroundColor = hex;
    }, '统一背景色', 'multibg');
    syncMultiPanel();
  }

  function applyMultiBgClear() {
    var n = mutateMulti(function (s, el) {
      if (isSVG(el)) return;
      s.backgroundColor = 'transparent';
    }, '清除所选背景色', null);
    syncMultiPanel(true);
    if (n) toast('已清除 ' + n + ' 个元素的背景色');
    else toast('所选元素均不支持背景色（仅 HTML 元素可设置背景）');
  }

  function applyMultiOpacity(v) {
    v = clamp(v, 0, 1);
    var val = String(Math.round(v * 100) / 100);
    mutateMulti(function (s, el) { s.opacity = val; }, '统一透明度', 'multiOpacity');
    syncMultiPanel();
  }

  function syncMultiPanel(mode) {
    if (!isMulti()) return;
    if (mode === 'live') return;
    var force = mode === true || mode === 'force';
    var p = $('panel');
    if (!p) return;
    var active = force ? null : activeInRoot();
    p.setAttribute('data-kind', 'multi');
    p.setAttribute('data-multi', '1');
    put($('pTitle'), '已 选 多 项');
    put($('pKind'), '多选');
    put($('pType'), '已选 ' + picked.length + ' 个元素 · 可统一调整格式、对齐或批量操作');
    var pType = $('pType');
    if (pType) pType.title = picked.map(function (x) { return describe(x); }).join('、');
    put($('pFmtSec'), '统一调整格式');
    renderPickList();

    var hasHTML = false, hasSVG = false, hasTextSVG = false;
    var i, el, svg, tag;
    for (i = 0; i < picked.length; i++) {
      el = picked[i];
      svg = isSVG(el);
      tag = el.tagName.toLowerCase();
      if (svg) { hasSVG = true; if (tag === 'text' || tag === 'tspan') hasTextSVG = true; }
      else hasHTML = true;
    }

    /* 对齐 / 分布按钮：无需变更或所选数量不足时禁用 */
    for (i = 0; i < ALIGN_BTN_DEFS.length; i++) {
      var def = ALIGN_BTN_DEFS[i];
      var ab = $(def[0]);
      if (!ab) continue;
      var plan = multiAlignPlan(def[1]);
      ab.disabled = plan.length === 0;
      ab.title = ALIGN_TITLES[def[1]] + (plan.length === 0 ? '（已满足，或所选元素不足）' : '');
    }

    /* 字号（HTML + 图中文字） */
    var sizeOk = hasHTML || hasTextSVG;
    var pSize = $('pSize');
    if (pSize) {
      var fs = [];
      for (i = 0; i < picked.length; i++) {
        el = picked[i];
        svg = isSVG(el);
        tag = el.tagName.toLowerCase();
        if (svg && tag !== 'text' && tag !== 'tspan') continue;
        fs.push(Math.round((parseFloat(getComputedStyle(el).fontSize) || 0) * (screenScale(el) || 1)));
      }
      setCommonNumberInput(pSize, fs, sizeOk, active);
      pSize.disabled = !sizeOk;
      pSize.title = sizeOk ? '统一字号（基础视觉像素；应用到 HTML 与图中文字，其余 SVG 图形自动跳过）' : '所选元素都不支持调整字号（SVG 非文字图形除外）';
    }

    /* 圆角（仅 HTML） */
    var pRadius = $('pRadius');
    if (pRadius) {
      var rds = [];
      for (i = 0; i < picked.length; i++) {
        el = picked[i];
        if (isSVG(el)) continue;
        var rad = parseFloat(getComputedStyle(el).borderTopLeftRadius);
        if (!isFinite(rad)) rad = 0;
        rds.push(Math.round(rad * (screenScale(el) || 1)));
      }
      setCommonNumberInput(pRadius, rds, hasHTML, active);
      pRadius.disabled = !hasHTML;
      pRadius.title = hasHTML ? '统一圆角（基础视觉像素；仅 HTML 元素，SVG 自动跳过）' : '所选元素都是 SVG，不支持在此统一圆角';
    }

    /* 颜色：HTML 改文字色；SVG 改填充或描边 */
    var pColor = $('pColor'), pColorLabel = $('pColorLabel');
    if (pColor && pColorLabel) {
      var targetColors = [];
      for (i = 0; i < picked.length; i++) {
        var tgt = getColorTarget(picked[i]);
        if (tgt && !tgt.unavailable) targetColors.push(tgt.hex);
      }
      pColorLabel.textContent = (hasHTML && hasSVG) ? '文字/填充' : (hasSVG ? '填充/描边' : '文字色');
      pColor.disabled = targetColors.length === 0;
      var sameColor = targetColors.length > 0 && targetColors.every(function (h) { return h.toLowerCase() === targetColors[0].toLowerCase(); });
      pColor.title = targetColors.length === 0
        ? '所选元素没有可直接修改的纯色（可能为渐变、无填充或无描边）'
        : (sameColor ? '统一' + (hasSVG && !hasHTML ? '填充 / 描边' : '文字 / 填充') + '颜色' : '统一颜色（当前显示第一个可修改元素的颜色；渐变或无填充的 SVG 图形会自动跳过）');
      if (targetColors.length) setInput(pColor, targetColors[0], active);
    }

    /* 背景（仅 HTML） */
    var pBg = $('pBg'), pBgClear = $('pBgClear');
    if (pBg) {
      var bgHexes = [], anyBgOpaque = false;
      for (i = 0; i < picked.length; i++) {
        el = picked[i];
        if (isSVG(el)) continue;
        var bgc = getComputedStyle(el).backgroundColor || 'transparent';
        if (isTransparentColor(bgc)) bgHexes.push(null);
        else { anyBgOpaque = true; bgHexes.push(rgb2hex(bgc, '#ffffff')); }
      }
      pBg.disabled = !hasHTML;
      var visibleBgs = bgHexes.filter(function (h) { return !!h; });
      var sameBg = visibleBgs.length > 0 && visibleBgs.every(function (h) { return h.toLowerCase() === visibleBgs[0].toLowerCase(); });
      pBg.title = !hasHTML ? '所选元素都是 SVG，不支持在此统一背景色'
        : (anyBgOpaque ? (sameBg ? '统一背景色（仅 HTML 元素）' : '统一背景色（多个颜色不同时显示第一个；透明元素也会改为该颜色）') : '统一背景色（仅 HTML 元素）');
      if (hasHTML) setInput(pBg, anyBgOpaque ? visibleBgs[0] : '#ffffff', active);
      if (pBgClear) {
        pBgClear.disabled = !hasHTML || !anyBgOpaque;
        pBgClear.title = !hasHTML ? 'SVG 不支持在此设置背景色' : (anyBgOpaque ? '把所选 HTML 元素的背景色清为透明' : '所选 HTML 元素背景已经是透明');
      }
    }

    /* 文字对齐 */
    var textAlignOk = hasHTML || hasTextSVG;
    var aligns = [];
    for (i = 0; i < picked.length; i++) {
      el = picked[i];
      svg = isSVG(el);
      tag = el.tagName.toLowerCase();
      if (svg) {
        if (tag !== 'text' && tag !== 'tspan') continue;
        var csa = getComputedStyle(el);
        var ta = (csa.getPropertyValue('text-anchor') || csa.textAnchor || 'start').trim();
        aligns.push(ta === 'middle' ? 'center' : (ta === 'end' ? 'right' : 'left'));
      } else {
        var tAlign = getComputedStyle(el).textAlign || 'start';
        aligns.push(tAlign === 'center' ? 'center' : ((tAlign === 'right' || tAlign === 'end') ? 'right' : 'left'));
      }
    }
    var commonAlign = commonValue(aligns);
    var alignBtns = [['pL', 'left', '左对齐'], ['pC', 'center', '居中'], ['pR', 'right', '右对齐']];
    for (i = 0; i < alignBtns.length; i++) {
      var btn = $(alignBtns[i][0]);
      if (!btn) continue;
      btn.disabled = !textAlignOk;
      btn.classList.toggle('on', textAlignOk && commonAlign === alignBtns[i][1]);
      btn.title = textAlignOk ? ('统一文字' + alignBtns[i][2] + '（HTML 与图中文字；其余 SVG 自动跳过）') : '所选元素都不支持文字对齐';
    }

    /* 透明度：应用到全部所选元素 */
    var ops = [];
    for (i = 0; i < picked.length; i++) {
      var opv = parseFloat(getComputedStyle(picked[i]).opacity);
      if (!isFinite(opv)) opv = 1;
      ops.push(Math.round(opv * 100) / 100);
    }
    var commonOp = null;
    if (ops.length) {
      commonOp = ops[0];
      for (i = 1; i < ops.length; i++) if (Math.abs(ops[i] - commonOp) > 0.005) { commonOp = null; break; }
    }
    var pOp = $('pOp');
    if (pOp) {
      pOp.disabled = false;
      pOp.title = '统一透明度（应用到所有所选元素）';
      if (ops.length) setInput(pOp, commonOp !== null ? commonOp : ops[0], active);
    }
    put($('pOpVal'), commonOp !== null ? Math.round(commonOp * 100) + '%' : '混合');

    var pDelBtn = $('pDel');
    if (pDelBtn) {
      pDelBtn.textContent = '删除所选 (' + picked.length + ')';
      pDelBtn.title = '删除选中的 ' + picked.length + ' 个元素（Delete）';
    }
    put($('pHint'), '多选：点上方按钮对齐 / 等距；修改字号、圆角、颜色、背景、透明度、文字对齐会统一应用到所选元素。方向键整体微调，Delete 删除所选；单击某个元素会退出多选。');
  }

  /* ---------------- 面板操作 ---------------- */
  function moveAxis(axis, val) {
    if (!sel) return;
    if (!isFinite(val)) return;
    var r = sel.getBoundingClientRect();
    var dx = axis === 'x' ? val - r.left : 0;
    var dy = axis === 'y' ? val - r.top : 0;
    var d = screenDeltaToLocal(sel, dx, dy);
    var before = snapshotMove(sel);
    var m = getMove(sel);
    writeMove(sel, m.tx + d.x, m.ty + d.y);
    commitMove(sel, before, {
      label: axis === 'x' ? '调整 X 坐标' : '调整 Y 坐标',
      merge: false,
      session: 'axis-' + (++sessionSeq)
    });
    refreshBox();
  }

  function nudgeByScreen(el, sx, sy, label) {
    if (!el) return;
    var d = screenDeltaToLocal(el, sx, sy);
    var before = snapshotMove(el);
    var m = getMove(el);
    writeMove(el, m.tx + d.x, m.ty + d.y);
    commitMove(el, before, { label: label || '微调位置', merge: true, session: null });
    refreshBox();
    syncPanel();
  }

  /* 记录一次“样式 + 变换状态”的完整变化（宽高、缩放等），用于撤销 / 重做 */
  function recordStyleMoveChange(el, before, label) {
    var m = getMove(el);
    var after = { style: el.getAttribute('style'), tx: m.tx, ty: m.ty, sx: m.sx, sy: m.sy };
    if ((after.style || '') === (before.style || '')) {
      if (before.style === null && after.style !== null && after.style === '') el.removeAttribute('style');
      return false;
    }
    pushHistory({
      label: label || '调整大小',
      mergeKey: null,
      session: null,
      undo: function () { applyStyleAttr(el, before.style); restoreMove(el, before.tx, before.ty, before.sx, before.sy); },
      redo: function () { applyStyleAttr(el, after.style); restoreMove(el, after.tx, after.ty, after.sx, after.sy); }
    }, false);
    return true;
  }

  /* 视觉缩放方式设置宽 / 高（SVG、行内、旋转 / 翻转、有尺寸过渡或被布局约束的元素）：
     按目标视觉尺寸与当前视觉尺寸的比例调整 sx / sy，并保持当前外接框左上角不动 */
  function resizeByScale(el, prop, val, cs) {
    cs = cs || getComputedStyle(el);
    var isW = prop === 'width';
    var pmv = peekMove(el);
    var before = { style: el.getAttribute('style'), tx: pmv.tx, ty: pmv.ty, sx: pmv.sx, sy: pmv.sy };
    if (ensureTransformable(el, cs)) cs = getComputedStyle(el);
    var r0 = el.getBoundingClientRect();
    var axes = screenAxes(el);
    var loc = getEffectiveLocal(el, cs, r0, pmv);
    var target = clamp(Math.round(val), 1, RESIZE_MAX);
    var curVisual = isW ? (loc.w * axes.x * pmv.sx) : (loc.h * axes.y * pmv.sy);
    if (!(curVisual > 0.01)) return false;
    var ratio = target / curVisual;
    if (!isFinite(ratio) || ratio <= 0) return false;
    var sx1 = isW ? pmv.sx * ratio : pmv.sx;
    var sy1 = isW ? pmv.sy : pmv.sy * ratio;
    writeTransform(el, pmv.tx, pmv.ty, sx1, sy1);
    var r1 = el.getBoundingClientRect();
    var dxA = r0.left - r1.left, dyA = r0.top - r1.top;
    if (Math.abs(dxA) > 1e-4 || Math.abs(dyA) > 1e-4) {
      var mvNow = getMove(el);
      var locD = screenDeltaToLocal(el, dxA, dyA);
      writeMove(el, mvNow.tx + locD.x, mvNow.ty + locD.y);
    }
    var changed = recordStyleMoveChange(el, before, isW ? '调整宽度' : '调整高度');
    refreshBox();
    return changed;
  }

  function resizeSel(prop, val) {
    if (!sel || !isFinite(val)) return;
    var el = sel;
    var rBase = el.getBoundingClientRect();
    if (!(rBase.width > 0 || rBase.height > 0)) return; /* 不可见元素没有可调整的大小 */
    var cs = getComputedStyle(el);
    var isW = prop === 'width';
    var label = isW ? '调整宽度' : '调整高度';

    if (getResizeMode(el, cs) === 'box') {
      var m = getBoxMetrics(el, cs);
      var axes = screenAxes(el);
      var k = isW ? axes.x : axes.y;
      if (!(k > 1e-6)) return;
      /* 可布局调整：面板显示与输入的是边框盒的屏幕视觉尺寸 */
      var minVisual = Math.max(1, Math.ceil((isW ? m.insetW : m.insetH) * k));
      var target = clamp(Math.round(val), minVisual, RESIZE_MAX);
      var currentVisual = (isW ? m.boxW : m.boxH) * k;
      var newCss = (isW ? m.cssW : m.cssH) + (target - currentVisual) / k;
      newCss = Math.max(0, Math.round(newCss * 100) / 100);
      var before = snapshotMove(el);
      el.style[prop] = fmtNum(newCss) + 'px';
      var rNow = el.getBoundingClientRect();
      var actual = isW ? rNow.width : rNow.height;
      /* 实测：宽 / 高被 flex / grid / min-max 等约束时，改用整体视觉缩放完成同样目标 */
      if (Math.abs(actual - target) > Math.max(1.5, target * 0.01)) {
        applyStyleAttr(el, before.style);
        restoreMove(el, before.tx, before.ty, before.sx, before.sy);
        scaleOnly.add(el);
        resizeByScale(el, prop, val, getComputedStyle(el));
        return;
      }
      recordStyleMoveChange(el, before, label);
      refreshBox();
      return;
    }
    resizeByScale(el, prop, val, cs);
  }

  function resizeFont(val) {
    if (isMulti()) {
      val = clamp(Math.round(val), 1, 1000);
      var mres = applyMultiFormat('font', val);
      var skipped = picked.length - mres.applicable;
      if (!mres.applicable) toast('所选元素都不支持调整字号');
      else if (mres.changed) toast('已统一 ' + mres.applicable + ' 个元素的字号为 ' + val + 'px' + (skipped ? '（跳过 ' + skipped + ' 个不适用元素）' : ''));
      else toast('所选元素字号已经一致');
      syncMultiPanel(true);
      return;
    }
    if (!sel) return;
    if (isSVG(sel) && sel.tagName.toLowerCase() !== 'text' && sel.tagName.toLowerCase() !== 'tspan') return;
    val = clamp(Math.round(val), 1, 1000);
    var scale = screenScale(sel) || 1;
    var local = Math.round((val / scale) * 100) / 100;
    mutateStyle(sel, function (s) { s.fontSize = local + 'px'; }, '调整字号');
    refreshBox();
  }

  function resizeRadius(val) {
    if (isMulti()) {
      val = clamp(Math.round(val), 0, 5000);
      var rres = applyMultiFormat('radius', val);
      var rskipped = picked.length - rres.applicable;
      if (!rres.applicable) toast('所选元素都不支持调整圆角（仅 HTML 元素可调）');
      else if (rres.changed) toast('已统一 ' + rres.applicable + ' 个元素的圆角为 ' + val + 'px' + (rskipped ? '（跳过 ' + rskipped + ' 个不适用元素）' : ''));
      else toast('所选元素圆角已经一致');
      syncMultiPanel(true);
      return;
    }
    if (!sel || isSVG(sel)) return;
    val = clamp(Math.round(val), 0, 5000);
    var scale = screenScale(sel) || 1;
    var local = Math.round((val / scale) * 100) / 100;
    mutateStyle(sel, function (s) { s.borderRadius = local + 'px'; }, '调整圆角');
    refreshBox();
  }

  function applyAlign(dir) {
    if (isMulti()) {
      var ares = applyMultiFormat('align', dir);
      if (!ares.applicable) toast('所选元素都不支持文字对齐');
      else if (ares.changed) toast('已统一 ' + ares.applicable + ' 个元素的文字对齐');
      else toast('所选元素文字对齐已经一致');
      syncMultiPanel(true);
      return;
    }
    if (!sel) return;
    if (isSVG(sel)) {
      var tag = sel.tagName.toLowerCase();
      if (tag !== 'text' && tag !== 'tspan') return;
      var anchor = dir === 'left' ? 'start' : (dir === 'center' ? 'middle' : 'end');
      mutateStyle(sel, function (s) { s.setProperty('text-anchor', anchor); }, '调整文字对齐');
    } else {
      mutateStyle(sel, function (s) { s.textAlign = dir; }, '调整文字对齐');
    }
    syncPanel(true);
  }

  function siblingZRange(el) {
    var min = 0, max = 0, p = el.parentElement;
    if (!p) return { min: min, max: max };
    var kids = p.children;
    for (var i = 0; i < kids.length; i++) {
      var k = kids[i];
      if (k === el || k === host) continue;
      var z = parseInt(getComputedStyle(k).zIndex, 10);
      if (!isFinite(z)) continue;
      if (z < min) min = z;
      if (z > max) max = z;
    }
    return { min: min, max: max };
  }

  function stackBy(el, mode) {
    if (!el || isSVG(el)) { toast('SVG 图形的层级请在源码中调整'); return; }
    var cs = getComputedStyle(el);
    var cur = parseInt(cs.zIndex, 10);
    var z;
    if (mode === 'top') z = siblingZRange(el).max + 1;
    else if (mode === 'bottom') z = siblingZRange(el).min - 1;
    else if (mode === 'raise') z = (isFinite(cur) ? cur : 0) + 1;
    else z = (isFinite(cur) ? cur : 0) - 1;
    var labels = { top: '置于顶层', bottom: '置于底层', raise: '上移一层', lower: '下移一层' };
    var needPosition = cs.position === 'static';
    var changed = mutateStyle(el, function (s) {
      if (needPosition) s.position = 'relative';
      s.zIndex = String(z);
    }, labels[mode] || '调整层叠顺序');
    if (changed) syncPanel(true);
  }

  function selectParent() {
    if (!sel) return;
    leaveText();
    var p = sel.parentElement;
    if (!p || p === document.body || p === document.documentElement || p === host) {
      toast('已经是可选的顶层元素');
      return;
    }
    select(p);
  }

  function selectChild() {
    if (!sel) return;
    leaveText();
    var c = sel.firstElementChild;
    if (!c) { toast('该元素没有子元素'); return; }
    select(c);
  }

  /* ---------------- 文字编辑 ---------------- */
  function canEditText(el) {
    if (!el || el.nodeType !== 1 || isSVG(el)) return false;
    if (NON_TEXT[el.tagName]) return false;
    if (el === host || el === document.body || el === document.documentElement) return false;
    var kids = el.children;
    for (var i = 0; i < kids.length; i++) {
      var k = kids[i];
      if (k === host) continue;
      var d = getComputedStyle(k).display;
      if (d === 'none') continue;
      if (BLOCK_DISPLAY.test(d)) return false;
    }
    return true;
  }

  function isEditingTarget(e) {
    if (!editingText) return false;
    var t = firstTarget(e);
    if (!t) return false;
    if (t === editingText) return true;
    if (t.nodeType === 1 || t.nodeType === 3) {
      try { return editingText.contains(t); } catch (err) { return false; }
    }
    return false;
  }

  function enterText(el) {
    if (!canEditText(el)) {
      if (isSVG(el)) toast('SVG 图形不支持直接改字');
      else if (el && NON_TEXT[el.tagName]) toast('该元素不支持直接改字');
      else toast('请双击具体的文字，而不是整个区块');
      return;
    }
    if (editingText) {
      if (editingText === el) return;
      leaveText();
    }
    if (sel !== el) select(el);
    editBefore = el.innerHTML;
    el.setAttribute('contenteditable', 'true');
    editingText = el;
    var box = $('box');
    if (box) box.classList.add('editing');
    try { el.focus({ preventScroll: true }); } catch (e) { try { el.focus(); } catch (e2) {} }
    try {
      var rg = document.createRange();
      rg.selectNodeContents(el);
      var ws = W.getSelection();
      if (ws) { ws.removeAllRanges(); ws.addRange(rg); }
    } catch (e3) {}
    refreshBox();
  }

  function leaveText() {
    if (!editingText) return;
    var el = editingText, before = editBefore;
    editingText = null;
    editBefore = null;
    el.removeAttribute('contenteditable');
    try { el.blur(); } catch (e) {}
    var box = $('box');
    if (box) box.classList.remove('editing');
    var after = el.innerHTML;
    if (el.isConnected && before !== null && before !== after) {
      pushHistory({
        label: '修改文字',
        mergeKey: null,
        session: null,
        undo: function () { el.innerHTML = before; },
        redo: function () { el.innerHTML = after; }
      }, false);
    }
    if (sel === el) { refreshBox(); syncPanel(); }
    updateHistoryButtons();
  }

  /* ---------------- 增删改元素 ---------------- */
  function reinsert(el, parent, next) {
    if (!parent) return;
    if (next && next.parentNode === parent) parent.insertBefore(el, next);
    else parent.appendChild(el);
  }

  function placeNew(el) {
    var parent = document.body || document.documentElement;
    parent.appendChild(el);
    var r = el.getBoundingClientRect();
    var tx = W.innerWidth / 2 - (r.left + r.width / 2);
    var ty = W.innerHeight / 2 - (r.top + r.height / 2);
    var d = screenDeltaToLocal(el, tx, ty);
    writeMove(el, d.x, d.y);
  }

  function addElement(el, label, toastMsg) {
    if (drag) finishDrag(false);
    leaveText();
    var parent = document.body || document.documentElement;
    el.removeAttribute('contenteditable');
    placeNew(el);
    pushHistory({
      label: label,
      mergeKey: null,
      session: null,
      undo: function () { el.remove(); },
      redo: function () { parent.appendChild(el); }
    }, false);
    select(el);
    refreshBox();
    toast(toastMsg || ('已添加' + label));
    return el;
  }

  function makeNew(kind) {
    var el;
    if (kind === 'text') {
      el = document.createElement('div');
      el.style.cssText = 'position:absolute;left:0;top:0;margin:0;padding:4px 6px;min-width:80px;' +
        'font-size:20px;line-height:1.6;font-weight:400;white-space:pre-wrap;color:#172538;';
      el.textContent = '双击编辑文字';
    } else if (kind === 'heading') {
      el = document.createElement('h2');
      el.style.cssText = 'position:absolute;left:0;top:0;margin:0;padding:2px 4px;font-size:32px;' +
        'line-height:1.35;font-weight:700;color:#172538;letter-spacing:.01em;';
      el.textContent = '双击编辑标题';
    } else if (kind === 'button') {
      el = document.createElement('button');
      el.type = 'button';
      el.style.cssText = 'position:absolute;left:0;top:0;display:inline-flex;align-items:center;justify-content:center;' +
        'margin:0;padding:10px 22px;font-family:inherit;font-size:15px;font-weight:600;line-height:1.4;' +
        'color:#ffffff;background-color:#1a5f9e;border:1px solid #1a5f9e;border-radius:8px;cursor:pointer;' +
        'box-shadow:0 2px 6px rgba(16,42,67,.18);white-space:nowrap;';
      el.textContent = '按钮文字';
    } else {
      el = document.createElement('div');
      el.style.cssText = 'position:absolute;left:0;top:0;width:200px;height:110px;' +
        'border:1.5px solid #1a4a78;border-radius:10px;background-color:#eef4fa;';
    }
    return el;
  }

  function addNew(kind) {
    if (kind === 'text' || kind === 'heading' || kind === 'button') {
      var msg = { text: '已添加文字，双击可修改内容', heading: '已添加标题，双击可修改内容', button: '已添加按钮，双击可修改文字' }[kind];
      addElement(makeNew(kind), { text: '添加文字', heading: '添加标题', button: '添加按钮' }[kind], msg);
    } else if (kind === 'box') {
      addElement(makeNew('box'), '添加方框', '已添加方框，可在右侧调整样式');
    }
  }

  function onPickImage() {
    var input = $('imgFile');
    if (!input) return;
    var f = input.files && input.files[0];
    if (!f) return;
    var fileName = f.name || '图片';
    input.value = '';
    if (f.size > 8 * 1024 * 1024) {
      toast('图片超过 8MB，请压缩后再插入');
      return;
    }
    var fr = new FileReader();
    fr.onload = function () {
      var dataUrl = String(fr.result || '');
      if (!dataUrl) { toast('读取图片失败'); return; }
      var probe = new Image();
      probe.onload = function () {
        var w = probe.naturalWidth || 240, h = probe.naturalHeight || 160;
        var maxW = Math.min(360, Math.max(180, W.innerWidth * 0.42));
        var maxH = 280;
        var k = Math.min(1, maxW / w, maxH / h);
        var el = document.createElement('img');
        el.src = dataUrl;
        el.alt = fileName.replace(/\.[^.]+$/, '') || '图片';
        el.style.cssText = 'position:absolute;left:0;top:0;width:' + Math.max(1, Math.round(w * k)) + 'px;height:' +
          Math.max(1, Math.round(h * k)) + 'px;max-width:none;border-radius:8px;';
        addElement(el, '插入图片', '已插入图片（以 Base64 嵌入，文件会变大）');
      };
      probe.onerror = function () { toast('这张图片无法解码，请换一张试试'); };
      probe.src = dataUrl;
    };
    fr.onerror = function () { toast('读取图片失败'); };
    fr.readAsDataURL(f);
  }

  /* 批量删除：按 DOM 顺序记录节点与位置，一次撤销 / 重做恢复全部 */
  function deletePicked() {
    leaveText();
    var items = [];
    for (var i = 0; i < picked.length; i++) {
      var el = picked[i];
      if (!validPick(el)) continue;
      var parent = el.parentNode;
      if (!parent) continue;
      var nested = false;
      for (var j = 0; j < picked.length; j++) {
        if (j !== i && picked[j] && picked[j].isConnected && picked[j] !== el && picked[j].contains(el)) { nested = true; break; }
      }
      if (nested) continue;
      items.push({ el: el, parent: parent, next: el.nextSibling });
    }
    if (!items.length) return;
    items.sort(function (a, b) {
      if (a.el === b.el) return 0;
      return (a.el.compareDocumentPosition(b.el) & 4) ? -1 : 1;
    });
    for (i = 0; i < items.length; i++) items[i].el.remove();
    pushHistory({
      label: '删除 ' + items.length + ' 个元素',
      mergeKey: null,
      session: null,
      undo: function () {
        for (var k = items.length - 1; k >= 0; k--) reinsert(items[k].el, items[k].parent, items[k].next);
      },
      redo: function () {
        for (var k = 0; k < items.length; k++) if (items[k].el.parentNode) items[k].el.remove();
      }
    }, false);
    select(null);
    toast('已删除 ' + items.length + ' 个元素，按 Ctrl+Z 可撤销');
  }

  function delSel() {
    if (!sel) return;
    if (isMulti()) { deletePicked(); return; }
    leaveText();
    var el = sel;
    if (el === document.body || el === document.documentElement) { toast('页面根元素不能删除'); return; }
    var parent = el.parentNode;
    if (!parent) return;
    var next = el.nextSibling;
    el.remove();
    pushHistory({
      label: '删除元素',
      mergeKey: null,
      session: null,
      undo: function () { reinsert(el, parent, next); },
      redo: function () { el.remove(); }
    }, false);
    select(null);
    toast('已删除元素，按 Ctrl+Z 可撤销');
  }

  function duplicateSel() {
    if (!sel) return;
    leaveText();
    var el = sel;
    var parent = el.parentNode;
    if (!parent) return;
    var next = el.nextSibling;
    var clone = el.cloneNode(true);
    clone.removeAttribute('contenteditable');
    if (clone.id) clone.removeAttribute('id');
    parent.insertBefore(clone, next);
    var d = screenDeltaToLocal(clone, 20, 20);
    writeMove(clone, d.x, d.y);
    pushHistory({
      label: '复制元素',
      mergeKey: null,
      session: null,
      undo: function () { clone.remove(); },
      redo: function () { reinsert(clone, parent, next); }
    }, false);
    select(clone);
    refreshBox();
    toast('已复制元素，已偏移 20px');
  }

  /* ---------------- 拖动 ---------------- */
  function onPointerDown(e) {
    if (!on) return;
    if (inHost(e)) return;
    if (e.pointerType === 'mouse' && e.button !== 0) return;
    var t = firstTarget(e);
    if (!t || t.nodeType !== 1) return;

    /* 正在编辑文字：落在编辑元素内 → 交给浏览器处理光标和选区 */
    if (editingText && (t === editingText || editingText.contains(t))) return;
    if (editingText) leaveText();
    if (drag) finishDrag(false);

    if (t === document.documentElement || t === document.body) {
      select(null);
      return;
    }
    /* Ctrl / Shift + 点击切换复选；显式多选模式下普通点击也切换复选，不进入拖动 */
    if (e.ctrlKey || e.metaKey || e.shiftKey || multiMode) {
      e.preventDefault();
      toggleMultiPick(t);
      return;
    }
    select(t);

    var m = getMove(t);
    drag = {
      el: t,
      id: e.pointerId,
      x0: e.clientX,
      y0: e.clientY,
      tx: m.tx,
      ty: m.ty,
      beforeStyle: t.getAttribute('style'),
      txBefore: m.tx,
      tyBefore: m.ty,
      sxBefore: m.sx,
      syBefore: m.sy,
      beforeRootStyle: document.documentElement.getAttribute('style'),
      moved: false
    };
  }

  function onPointerMove(e) {
    if (!drag || !on) return;
    if (e.pointerId !== undefined && drag.id !== undefined && e.pointerId !== drag.id && e.pointerType !== 'mouse') return;
    if (!drag.el.isConnected) { drag = null; return; }
    var dx = e.clientX - drag.x0;
    var dy = e.clientY - drag.y0;
    if (!drag.moved) {
      if (Math.abs(dx) < DRAG_THRESHOLD && Math.abs(dy) < DRAG_THRESHOLD) return;
      drag.moved = true;
      document.documentElement.style.userSelect = 'none';
    }
    var d = screenDeltaToLocal(drag.el, dx, dy);
    writeMove(drag.el, drag.tx + d.x, drag.ty + d.y);
    refreshBox();
    syncPanel('live');
  }

  function finishDrag(cancel) {
    if (!drag) return;
    var d = drag;
    drag = null;
    if (d.moved) {
      applyStyleAttr(document.documentElement, d.beforeRootStyle);
      if (cancel) {
        applyStyleAttr(d.el, d.beforeStyle);
        restoreMove(d.el, d.txBefore, d.tyBefore, d.sxBefore, d.syBefore);
      } else {
        commitMove(d.el, { style: d.beforeStyle, tx: d.txBefore, ty: d.tyBefore, sx: d.sxBefore, sy: d.syBefore }, {
          label: '拖动元素',
          merge: false,
          session: 'drag-' + (++sessionSeq)
        });
      }
      refreshBox();
      if (sel === d.el) syncPanel(true);
    }
  }

  function onPointerUp(e) {
    if (!drag || !on) return;
    if (e && e.pointerId !== undefined && drag.id !== undefined && e.pointerId !== drag.id) return;
    finishDrag(false);
  }

  function onPointerCancel(e) {
    if (!drag || !on) return;
    if (e && e.pointerId !== undefined && drag.id !== undefined && e.pointerId !== drag.id) return;
    finishDrag(true);
  }

  /* ---------------- 拖拽手柄调整大小 ---------------- */
  function anchorOf(rect, mode, axis) {
    if (axis === 'x') {
      if (mode === 'left') return rect.left;
      if (mode === 'right') return rect.right;
      return rect.left + rect.width / 2;
    }
    if (mode === 'top') return rect.top;
    if (mode === 'bottom') return rect.bottom;
    return rect.top + rect.height / 2;
  }

  function resizeAnchorModes(dir, shiftEq) {
    var xm, ym;
    if (dir.indexOf('e') !== -1) xm = 'left';
    else if (dir.indexOf('w') !== -1) xm = 'right';
    else xm = shiftEq ? 'center' : 'left';
    if (dir.indexOf('s') !== -1) ym = 'top';
    else if (dir.indexOf('n') !== -1) ym = 'bottom';
    else ym = shiftEq ? 'center' : 'top';
    return { x: xm, y: ym };
  }

  /* 把 resize 初始化为“视觉缩放”模式所需的字段 */
  function initScaleResize(r, cs) {
    var el = r.el;
    var rect = el.getBoundingClientRect();
    var pmv = peekMove(el);
    r.mode = 'scale';
    r.rect0 = { left: rect.left, top: rect.top, right: rect.right, bottom: rect.bottom, width: rect.width, height: rect.height };
    r.axes0 = screenAxes(el);
    r.sx0 = pmv.sx;
    r.sy0 = pmv.sy;
    var loc = getEffectiveLocal(el, cs, rect, pmv);
    r.localW = loc.w;
    r.localH = loc.h;
    r.limX = scaleLimits(r.localW, r.sx0);
    r.limY = scaleLimits(r.localH, r.sy0);
  }

  function startResize(e, dir) {
    if (!on || !sel || resize) return;
    if (isMulti()) return;
    if (!/^(n|s|e|w|ne|nw|se|sw)$/.test(dir)) return;
    var el = sel;
    var rectStart = el.getBoundingClientRect();
    if (!(rectStart.width > 0 || rectStart.height > 0)) return;
    if (drag) finishDrag(false);
    if (editingText) leaveText();
    /* 若此刻面板里的数字输入框仍有焦点，先让它失焦并提交，再以提交后的尺寸为基准 */
    var active = activeInRoot();
    if (active && typeof active.blur === 'function') { try { active.blur(); } catch (err) {} }
    if (!el.isConnected || el !== sel) return;
    var cs = getComputedStyle(el);
    var mv = getMove(el);
    e.preventDefault();
    e.stopPropagation();
    resize = {
      el: el, dir: dir, pointerId: e.pointerId,
      x0: e.clientX, y0: e.clientY,
      beforeStyle: el.getAttribute('style'),
      beforeRootStyle: document.documentElement.getAttribute('style'),
      tx0: mv.tx, ty0: mv.ty, sx0: mv.sx, sy0: mv.sy,
      moved: false
    };
    if (getResizeMode(el, cs) === 'box') {
      var m = getBoxMetrics(el, cs);
      var r = el.getBoundingClientRect();
      resize.mode = 'box';
      resize.baseW = m.boxW; resize.baseH = m.boxH;
      resize.cssW = m.cssW; resize.cssH = m.cssH;
      resize.rect0 = { left: r.left, top: r.top, right: r.right, bottom: r.bottom, width: r.width, height: r.height };
      resize.axes0 = screenAxes(el);
    } else {
      if (ensureTransformable(el, cs)) cs = getComputedStyle(el);
      initScaleResize(resize, cs);
    }
    W.addEventListener('pointermove', onResizeMove, true);
    W.addEventListener('pointerup', onResizeUp, true);
    W.addEventListener('pointercancel', onResizeCancel, true);
    W.addEventListener('blur', onResizeWinBlur, false);
  }

  function onResizeMove(e) {
    if (!resize || !on) return;
    if (e.pointerId !== undefined && resize.pointerId !== undefined && e.pointerId !== resize.pointerId) return;
    var r = resize, el = r.el;
    if (!el.isConnected || el !== sel) { finishResize(true); return; }
    var dxs = e.clientX - r.x0, dys = e.clientY - r.y0;
    if (!r.moved) {
      if (Math.abs(dxs) < 2 && Math.abs(dys) < 2) return;
      r.moved = true;
      document.documentElement.style.userSelect = 'none';
      var boxEl = $('box');
      if (boxEl) boxEl.classList.add('resizing');
    }
    var dir = r.dir;
    var hasE = dir.indexOf('e') !== -1, hasW = dir.indexOf('w') !== -1;
    var hasS = dir.indexOf('s') !== -1, hasN = dir.indexOf('n') !== -1;
    var isCorner = (hasE || hasW) && (hasS || hasN);
    var isEdgeEW = (hasE || hasW) && !isCorner;
    var isEdgeNS = (hasS || hasN) && !isCorner;
    var eq = !!e.shiftKey;

    if (r.mode === 'box') {
      var dl = screenDeltaToLocal(el, dxs, dys);
      var W1 = r.baseW, H1 = r.baseH;
      if (hasE) W1 = r.baseW + dl.x;
      else if (hasW) W1 = r.baseW - dl.x;
      if (hasS) H1 = r.baseH + dl.y;
      else if (hasN) H1 = r.baseH - dl.y;
      var wantW = hasE || hasW || (eq && isEdgeNS);
      var wantH = hasS || hasN || (eq && isEdgeEW);
      var csNow = getComputedStyle(el);
      var mNow = getBoxMetrics(el, csNow);
      var minW = Math.max(RESIZE_MIN, mNow.insetW);
      var minH = Math.max(RESIZE_MIN, mNow.insetH);
      if (eq) {
        var sW = W1 / r.baseW, sH = H1 / r.baseH;
        var s;
        if (isCorner) s = Math.abs(sW - 1) >= Math.abs(sH - 1) ? sW : sH;
        else if (isEdgeEW) s = sW;
        else s = sH;
        var sMin = Math.max(minW / r.baseW, minH / r.baseH);
        var sMax = Math.min(RESIZE_MAX / r.baseW, RESIZE_MAX / r.baseH);
        if (sMax < sMin) sMax = sMin;
        s = clamp(s, sMin, sMax);
        W1 = r.baseW * s;
        H1 = r.baseH * s;
      } else {
        W1 = clamp(W1, minW, RESIZE_MAX);
        H1 = clamp(H1, minH, RESIZE_MAX);
      }
      var targetW = wantW ? W1 : r.baseW;
      var targetH = wantH ? H1 : r.baseH;
      if (wantW) el.style.width = fmtNum(Math.max(0, r.cssW + (targetW - r.baseW))) + 'px';
      if (wantH) el.style.height = fmtNum(Math.max(0, r.cssH + (targetH - r.baseH))) + 'px';

      /* 实测并补偿位置：让拖动的对侧边 / 点（或等比时的中心）保持原位 */
      var now = el.getBoundingClientRect();
      var am = resizeAnchorModes(dir, eq);
      var dxA = anchorOf(r.rect0, am.x, 'x') - anchorOf(now, am.x, 'x');
      var dyA = anchorOf(r.rect0, am.y, 'y') - anchorOf(now, am.y, 'y');
      if (Math.abs(dxA) > 1e-4 || Math.abs(dyA) > 1e-4) {
        var mvNow = getMove(el);
        var loc = screenDeltaToLocal(el, dxA, dyA);
        writeMove(el, mvNow.tx + loc.x, mvNow.ty + loc.y);
      }

      /* 布局约束检测：如果宽高没有按预期变化，自动改用视觉缩放并把当前这次拖拽继续下去 */
      var actual = el.getBoundingClientRect();
      var blocked = false;
      if (wantW) {
        var dw = targetW - r.baseW;
        if (Math.abs(dw) > 2) {
          var actualW = (actual.width - r.rect0.width) / (r.axes0.x || 1);
          if (Math.abs(actualW - dw) > Math.max(1.5, Math.abs(dw) * 0.45)) blocked = true;
        }
      }
      if (!blocked && wantH) {
        var dh = targetH - r.baseH;
        if (Math.abs(dh) > 2) {
          var actualH = (actual.height - r.rect0.height) / (r.axes0.y || 1);
          if (Math.abs(actualH - dh) > Math.max(1.5, Math.abs(dh) * 0.45)) blocked = true;
        }
      }
      if (!blocked) {
        refreshBox();
        syncPanel('live');
        return;
      }
      /* 回退这次未生效的布局写入，切换成整体视觉缩放（本次拖拽按初始状态重新计算） */
      applyStyleAttr(el, r.beforeStyle);
      restoreMove(el, r.tx0, r.ty0, r.sx0, r.sy0);
      scaleOnly.add(el);
      initScaleResize(r, getComputedStyle(el));
    }

    /* ------ 视觉缩放模式：SVG、行内元素、带旋转 / 翻转 / 自身缩放的元素、有尺寸过渡或被布局约束的元素 ------ */
    if (!(r.localW > 0.01) || !(r.localH > 0.01)) { finishResize(true); return; }
    var dloc = screenDeltaToLocal(el, dxs, dys);
    var sx1 = r.sx0, sy1 = r.sy0;
    if (hasE) sx1 = r.sx0 + dloc.x / r.localW;
    else if (hasW) sx1 = r.sx0 - dloc.x / r.localW;
    if (hasS) sy1 = r.sy0 + dloc.y / r.localH;
    else if (hasN) sy1 = r.sy0 - dloc.y / r.localH;
    var adjustX = hasE || hasW || (eq && isEdgeNS);
    var adjustY = hasS || hasN || (eq && isEdgeEW);
    if (eq) {
      var fW = sx1 / r.sx0, fH = sy1 / r.sy0;
      var f;
      if (isCorner) f = Math.abs(fW - 1) >= Math.abs(fH - 1) ? fW : fH;
      else if (isEdgeEW) f = fW;
      else f = fH;
      var fMin = Math.max(r.limX.min / r.sx0, r.limY.min / r.sy0);
      var fMax = Math.min(r.limX.max / r.sx0, r.limY.max / r.sy0);
      if (fMax < fMin) fMax = fMin;
      f = clamp(f, fMin, fMax);
      sx1 = r.sx0 * f;
      sy1 = r.sy0 * f;
    } else {
      sx1 = adjustX ? clamp(sx1, r.limX.min, r.limX.max) : r.sx0;
      sy1 = adjustY ? clamp(sy1, r.limY.min, r.limY.max) : r.sy0;
    }
    if (!isFinite(sx1) || !isFinite(sy1) || sx1 <= 0 || sy1 <= 0) return;
    writeTransform(el, r.tx0, r.ty0, sx1, sy1);
    var nowS = el.getBoundingClientRect();
    var amS = resizeAnchorModes(dir, eq);
    var dxS = anchorOf(r.rect0, amS.x, 'x') - anchorOf(nowS, amS.x, 'x');
    var dyS = anchorOf(r.rect0, amS.y, 'y') - anchorOf(nowS, amS.y, 'y');
    if (Math.abs(dxS) > 1e-4 || Math.abs(dyS) > 1e-4) {
      var mvS = getMove(el);
      var locS = screenDeltaToLocal(el, dxS, dyS);
      writeMove(el, mvS.tx + locS.x, mvS.ty + locS.y);
    }
    refreshBox();
    syncPanel('live');
  }

  function finishResize(cancel) {
    if (!resize) return;
    var r = resize;
    resize = null;
    W.removeEventListener('pointermove', onResizeMove, true);
    W.removeEventListener('pointerup', onResizeUp, true);
    W.removeEventListener('pointercancel', onResizeCancel, true);
    W.removeEventListener('blur', onResizeWinBlur, false);
    var boxEl = $('box');
    if (boxEl) boxEl.classList.remove('resizing');
    if (!r.moved) {
      /* 只是按了下手柄但没有拖动：恢复准备动作（例如行内元素临时转为 inline-block），不留下任何修改 */
      applyStyleAttr(r.el, r.beforeStyle);
      restoreMove(r.el, r.tx0, r.ty0, r.sx0, r.sy0);
      if (r.el.getAttribute('style') === '') r.el.removeAttribute('style');
      return;
    }
    applyStyleAttr(document.documentElement, r.beforeRootStyle);
    if (cancel) {
      applyStyleAttr(r.el, r.beforeStyle);
      restoreMove(r.el, r.tx0, r.ty0, r.sx0, r.sy0);
    } else {
      recordStyleMoveChange(r.el, { style: r.beforeStyle, tx: r.tx0, ty: r.ty0, sx: r.sx0, sy: r.sy0 }, '拖拽调整大小');
    }
    refreshBox();
    if (sel === r.el) syncPanel(true);
    /* 某些布局引擎会在 CSSOM 批量写入后再移除属性时留下空 style=""，这里归一化为无属性 */
    if (r.el.getAttribute('style') === '') r.el.removeAttribute('style');
    updateHistoryButtons();
  }

  function onResizeUp(e) {
    if (!resize || !on) return;
    if (e && e.pointerId !== undefined && resize.pointerId !== undefined && e.pointerId !== resize.pointerId) return;
    finishResize(false);
  }

  function onResizeCancel(e) {
    if (!resize || !on) return;
    if (e && e.pointerId !== undefined && resize.pointerId !== undefined && e.pointerId !== resize.pointerId) return;
    finishResize(true);
  }

  function onResizeWinBlur() {
    if (resize) finishResize(false);
  }

  function onWinBlur() {
    if (drag) finishDrag(false);
    if (resize) finishResize(false);
  }

  /* ---------------- 其他事件 ---------------- */
  function onSelectStart(e) {
    if (!on) return;
    if (inHost(e)) return;
    if (isEditingTarget(e)) return;
    e.preventDefault();
  }

  function onDragStart(e) {
    if (!on) return;
    if (inHost(e)) return;
    e.preventDefault();
    e.stopImmediatePropagation();
  }

  function onDrop(e) {
    if (!on) return;
    if (inHost(e)) return;
    e.preventDefault();
    e.stopImmediatePropagation();
  }

  function onPaste(e) {
    if (!on) return;
    if (inHost(e)) return;
    if (!isEditingTarget(e)) return;
    e.preventDefault();
    e.stopImmediatePropagation();
    var text = '';
    try {
      var cd = e.clipboardData || W.clipboardData;
      if (cd) text = cd.getData('text/plain') || '';
    } catch (err) {}
    if (!text) return;
    var ok = false;
    try { ok = document.execCommand('insertText', false, text); } catch (err2) { ok = false; }
    if (!ok) {
      try {
        var s = W.getSelection();
        if (s && s.rangeCount) {
          var range = s.getRangeAt(0);
          range.deleteContents();
          var lines = text.split(/\r\n|\r|\n/);
          var frag = document.createDocumentFragment();
          var lastNode = null;
          for (var i = 0; i < lines.length; i++) {
            if (i > 0) { lastNode = document.createElement('br'); frag.appendChild(lastNode); }
            if (lines[i]) { lastNode = document.createTextNode(lines[i]); frag.appendChild(lastNode); }
          }
          if (!lastNode) { lastNode = document.createTextNode(''); frag.appendChild(lastNode); }
          range.insertNode(frag);
          range.setStartAfter(lastNode);
          range.collapse(true);
          s.removeAllRanges();
          s.addRange(range);
        }
      } catch (err3) {}
    }
    refreshBox();
  }

  function onInputCapture(e) {
    if (!on) return;
    if (inHost(e)) return;
    if (isEditingTarget(e)) {
      e.stopImmediatePropagation();
      refreshBox();
    }
  }

  function onClick(e) {
    if (!on) return;
    if (inHost(e)) return;
    var t = firstTarget(e);
    /* 编辑器自己发起的临时下载锚点：不拦截默认下载动作，只隔离宿主监听 */
    if (t && t.nodeType === 1 && t.hasAttribute && t.hasAttribute('data-hedit-download')) {
      e.stopImmediatePropagation();
      return;
    }
    e.preventDefault();
    e.stopImmediatePropagation();
  }

  function onDblClick(e) {
    if (!on) return;
    if (inHost(e)) return;
    var t = firstTarget(e);
    if (!t || t.nodeType !== 1) return;
    if (t === document.documentElement || t === document.body) return;
    if (editingText && (t === editingText || editingText.contains(t))) return;
    e.preventDefault();
    e.stopImmediatePropagation();
    if (!canEditText(t)) {
      if (isSVG(t)) toast('SVG 图形不支持直接改字');
      else if (NON_TEXT[t.tagName]) toast('该元素不支持直接改字');
      else toast('请双击具体的文字，而不是整个区块');
      return;
    }
    select(t);
    enterText(t);
  }

  function onKeyUp(e) {
    if (!on) return;
    if (inHost(e)) return;
    e.stopImmediatePropagation();
  }

  function onKeyPress(e) {
    if (!on) return;
    if (inHost(e)) return;
    e.stopImmediatePropagation();
  }

  function isUiField(target) {
    if (!target || target.nodeType !== 1) return false;
    var tag = target.tagName;
    return tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || target.isContentEditable === true;
  }

  function onKeyDown(e) {
    if (!on) return;
    if (resize) {
      /* 正在拖手柄调整大小：Esc 取消并恢复原尺寸，其余按键暂不处理，避免与撤销/移动等冲突 */
      if (e.key === 'Escape' && !e.isComposing) {
        e.preventDefault();
        if (typeof e.stopImmediatePropagation === 'function') e.stopImmediatePropagation();
        finishResize(true);
        toast('已取消调整大小');
      } else if (!inHost(e)) {
        e.stopImmediatePropagation();
      }
      return;
    }
    var ui = inHost(e);
    var uiTarget = firstTarget(e);
    if (helpOpen) {
      if (e.key === 'Escape') {
        e.preventDefault();
        e.stopImmediatePropagation();
        closeHelp();
        return;
      }
      if (ui) return;
      e.stopImmediatePropagation();
      return;
    }
    if (ui) {
      /* 面板 / 工具栏里的输入框、滑块、取色器保留自己的键盘行为 */
      if (isUiField(uiTarget)) return;
      /* 焦点在按钮上时：Enter / Space 激活按钮、Tab 移动焦点，均保留原生行为 */
      if (e.key === 'Enter' || e.key === ' ' || e.key === 'Spacebar' || e.key === 'Tab') return;
      /* 其余按键仍走全局编辑快捷键（例如刚点完面板按钮接着按 Ctrl+Z / 方向键 / Esc） */
    }
    e.stopImmediatePropagation();

    var composing = e.isComposing || e.keyCode === 229;
    var ctrl = e.ctrlKey || e.metaKey;
    var key = e.key;

    if (isEditingTarget(e)) {
      /* 文字编辑中：Esc 完成；Ctrl+S 导出；其余（撤销、复制粘贴、加粗斜体、输入法）交给浏览器原生处理 */
      if (key === 'Escape' && !composing) { e.preventDefault(); leaveText(); return; }
      if (ctrl && !e.altKey && !composing) {
        var ek = String(key || '').toLowerCase();
        if (ek === 's') { e.preventDefault(); exportHtml(); return; }
        if (ek === 'd') { e.preventDefault(); return; }
      }
      return;
    }

    /* 宿主页面里原本就有焦点的表单控件：不要抢它的按键 */
    var t = firstTarget(e);
    if (t && t.nodeType === 1 && t !== document.body && t !== document.documentElement) {
      if (t.isContentEditable || /^(INPUT|TEXTAREA|SELECT)$/.test(t.tagName)) return;
    }

    if (ctrl && !e.altKey) {
      var ck = String(key || '').toLowerCase();
      if (ck === 'z') { e.preventDefault(); if (e.shiftKey) redo(); else undo(); return; }
      if (ck === 'y') { e.preventDefault(); redo(); return; }
      if (ck === 's') { e.preventDefault(); exportHtml(); return; }
      if (ck === 'd') {
        e.preventDefault();
        if (!sel) toast('先选中一个元素，再按 Ctrl+D 复制');
        else if (isMulti()) toast('多选状态暂不支持复制，请先单击选中要复制的单个元素');
        else duplicateSel();
        return;
      }
    }
    if (e.altKey || ctrl) return;

    if (key === 'Escape') {
      if (drag) { finishDrag(true); toast('已取消拖动'); return; }
      if (multiMode || isMulti()) { e.preventDefault(); select(null); toast('已取消多选'); return; }
      e.preventDefault();
      unmount();
      return;
    }

    if (!sel) {
      if (key === '?') { e.preventDefault(); openHelp(); }
      return;
    }

    if (key === 'Delete' || key === 'Backspace') { e.preventDefault(); delSel(); return; }

    if (key === 'ArrowLeft' || key === 'ArrowRight' || key === 'ArrowUp' || key === 'ArrowDown') {
      e.preventDefault();
      var step = e.shiftKey ? 10 : 1;
      var sx = key === 'ArrowLeft' ? -step : (key === 'ArrowRight' ? step : 0);
      var sy = key === 'ArrowUp' ? -step : (key === 'ArrowDown' ? step : 0);
      if (isMulti()) nudgeMulti(sx, sy, step === 10 ? '快速微调位置' : '微调位置');
      else nudgeByScreen(sel, sx, sy, step === 10 ? '快速微调位置' : '微调位置');
      return;
    }

    if (key === 'Enter' || key === 'F2') {
      e.preventDefault();
      if (isMulti()) { toast('多选时暂不支持进入文字编辑，请先单击选中要修改的元素'); return; }
      if (canEditText(sel)) enterText(sel);
      else if (isSVG(sel)) toast('SVG 图形不支持直接改字');
      else if (NON_TEXT[sel.tagName]) toast('该元素不支持直接改字');
      else toast('请双击具体的文字，而不是整个区块');
      return;
    }

    if (key === '?') { e.preventDefault(); openHelp(); return; }
  }

  /* ---------------- 帮助 ---------------- */
  function openHelp() {
    if (!on) return;
    if (drag) finishDrag(false);
    if (resize) finishResize(false);
    leaveText();
    var h = $('help');
    if (!h) return;
    helpOpen = true;
    h.classList.add('on');
    var box = $('helpBox');
    if (box) { try { box.focus({ preventScroll: true }); } catch (e) { try { box.focus(); } catch (e2) {} } }
  }

  function closeHelp() {
    if (!helpOpen) return;
    helpOpen = false;
    var h = $('help');
    if (h) h.classList.remove('on');
    var box = $('helpBox');
    if (box) { try { box.blur(); } catch (e) {} }
  }

  /* ---------------- 导出 ---------------- */
  function currentHtml() {
    var root = document.documentElement;
    var clone = root.cloneNode(true);
    var h = clone.querySelector('#' + HOST_ID);
    if (h && h.parentNode) h.parentNode.removeChild(h);
    /* 清理导出瞬间可能还留在页面里的临时下载锚点 */
    var dl = clone.querySelectorAll('[data-hedit-download]');
    for (var di = dl.length - 1; di >= 0; di--) {
      if (dl[di].parentNode) dl[di].parentNode.removeChild(dl[di]);
    }
    clone.removeAttribute('data-hedit-on');
    clone.removeAttribute('contenteditable');
    var all = clone.querySelectorAll('*');
    for (var i = 0; i < all.length; i++) {
      var el = all[i];
      if (el.hasAttribute('contenteditable')) el.removeAttribute('contenteditable');
      for (var a = el.attributes.length - 1; a >= 0; a--) {
        var nm = el.attributes[a].name;
        if (nm.indexOf('data-hedit') === 0) el.removeAttribute(nm);
      }
    }
    for (var r = clone.attributes.length - 1; r >= 0; r--) {
      var rn = clone.attributes[r].name;
      if (rn.indexOf('data-hedit') === 0) clone.removeAttribute(rn);
    }
    return '<!DOCTYPE html>\n' + clone.outerHTML;
  }

  function exportHtml(opts) {
    if (drag) finishDrag(false);
    if (resize) finishResize(false);
    leaveText();
    var html = currentHtml();
    var autoDownload = !(opts && opts.download === false);
    if (autoDownload) {
      var name = cleanFileName(downloadName || defaultFileName());
      try {
        /* 独立编辑器把画布放在 srcdoc iframe 里，浏览器会拦截 iframe 内发起的下载；
           宿主可以通过 setExportHandler 接管保存动作（由顶层窗口下载）。 */
        if (exportHandler) exportHandler(html, name);
        else download(html, name);
      } catch (err) {
        console.error('[HEDIT] 导出失败', err);
        toast('导出失败：' + ((err && err.message) ? err.message : err));
        emitChange();
        return html;
      }
      toast('已导出 HTML：' + name);
    }
    savedStateId = currentStateId;
    emitChange();
    return html;
  }

  function getHtml() {
    if (drag) finishDrag(false);
    if (resize) finishResize(false);
    leaveText();
    return currentHtml();
  }

  function isDirty() {
    return currentStateId !== savedStateId;
  }

  function setDownloadName(name) {
    downloadName = name ? String(name) : '';
  }

  /* 自定义导出保存函数 fn(html, fileName)；传 null 恢复核心默认的浏览器下载 */
  function setExportHandler(fn) {
    exportHandler = (typeof fn === 'function') ? fn : null;
  }

  /* ---------------- 挂载 / 卸载 ---------------- */
  function init() {
    buildUI();
  }

  var WIN_LISTENERS = [
    ['pointerdown', onPointerDown, true],
    ['pointermove', onPointerMove, true],
    ['pointerup', onPointerUp, true],
    ['pointercancel', onPointerCancel, true],
    ['blur', onWinBlur, false],
    ['dblclick', onDblClick, true],
    ['click', onClick, true],
    ['keydown', onKeyDown, true],
    ['keyup', onKeyUp, true],
    ['keypress', onKeyPress, true],
    ['selectstart', onSelectStart, true],
    ['dragstart', onDragStart, true],
    ['paste', onPaste, true],
    ['input', onInputCapture, true],
    ['drop', onDrop, true]
  ];

  function mount() {
    if (on) return;
    buildUI();
    on = true;
    helpOpen = false;
    drag = null;
    resize = null;
    editingText = null;
    editBefore = null;
    document.documentElement.setAttribute('data-hedit-on', '1');
    var bar = $('bar'); if (bar) bar.style.display = 'flex';
    if (trigger) trigger.style.display = 'none';
    try {
      var ae = document.activeElement;
      if (ae && ae !== document.body && ae !== document.documentElement && typeof ae.blur === 'function') ae.blur();
    } catch (e) {}
    for (var i = 0; i < WIN_LISTENERS.length; i++) {
      var l = WIN_LISTENERS[i];
      W.addEventListener(l[0], l[1], l[2]);
    }
    updateHistoryButtons();
    syncMultiButton();
    refreshMultiBoxes();
    startTick();
    emitChange();
  }

  function unmount() {
    if (!on) return;
    if (drag) finishDrag(false);
    if (resize) finishResize(false);
    on = false;
    closeHelp();
    leaveText();
    select(null);
    for (var i = 0; i < WIN_LISTENERS.length; i++) {
      var l = WIN_LISTENERS[i];
      W.removeEventListener(l[0], l[1], l[2]);
    }
    stopTick();
    var bar = $('bar'); if (bar) bar.style.display = 'none';
    if (trigger) trigger.style.display = 'block';
    document.documentElement.removeAttribute('data-hedit-on');
    emitChange();
  }

  /* Alt+Shift+E 开关（先于其它键盘监听注册，编辑模式下也能第一时间响应） */
  W.addEventListener('keydown', function (e) {
    if (e.altKey && e.shiftKey && !e.ctrlKey && !e.metaKey &&
      (e.code === 'KeyE' || e.key === 'e' || e.key === 'E')) {
      e.preventDefault();
      if (typeof e.stopImmediatePropagation === 'function') e.stopImmediatePropagation();
      if (on) unmount(); else mount();
    }
  }, true);

  W.__HEDIT__ = {
    version: VERSION,
    init: init,
    mount: mount,
    unmount: unmount,
    toggle: function () { if (on) unmount(); else mount(); },
    exportHtml: exportHtml,
    getHtml: getHtml,
    isDirty: isDirty,
    onChange: onChange,
    setDownloadName: setDownloadName,
    setExportHandler: setExportHandler,
    isOn: function () { return on; },
    undo: undo,
    redo: redo
  };

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', init);
  } else {
    setTimeout(init, 0);
  }
})();
