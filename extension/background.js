/* 扩展后台：点击工具栏图标时向当前标签页发送 toggle 指令 */
chrome.action.onClicked.addListener(function (tab) {
  if (!tab || !tab.id) return;
  chrome.tabs.sendMessage(tab.id, { cmd: 'toggle' }, function () {
    /* 页面未注入 content script 时会报错，吞掉即可 */
    void chrome.runtime.lastError;
  });
});
