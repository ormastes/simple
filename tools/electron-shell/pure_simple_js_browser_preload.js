const { contextBridge, ipcRenderer } = require("electron");

contextBridge.exposeInMainWorld("pureSimpleBrowser", {
  getInitial: () => ipcRenderer.invoke("get-initial-state"),
  sendCmd: (payload) => ipcRenderer.invoke("daemon-cmd", payload),
});
