/* 扩展桥接：把工具栏图标的点击转成页内编辑器的开关 */
(function () {
  'use strict';

  try {
    chrome.runtime.onMessage.addListener(function (msg) {
      if (!msg || msg.cmd !== 'toggle') return;
      if (window.__HEDIT__) window.__HEDIT__.toggle();
    });
  } catch (e) {
    /* 非扩展环境（例如被手动注入）时静默跳过 */
  }
})();
