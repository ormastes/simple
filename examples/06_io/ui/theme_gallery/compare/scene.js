// Shared content of the comparison pages. Every column renders exactly this.
"use strict";
module.exports = {
  title: "Release notes",
  crumb: "Projects / theme-pro",
  nav: ["Summary", "Material", "Motion", "Contrast", "Open points"],
  navActive: 1,
  toolbar: { primary: "Publish", secondary: "Share", disabled: "Archive", menu: "More", dialog: "Delete…", toast: "Save" },
  tabs: ["Preview", "Source", "History"],
  field: { label: "Title", value: "Four configs, one material system" },
  search: { label: "Search", placeholder: "Search projects" },
  notify: "Notify reviewers",
  agree: "Include changelog",
  columns: ["Name", "Kind", "Size"],
  rows: [["theme_pro_four_config.md", "Brief", "48 KB"], ["release_notes.md", "Markdown", "6 KB"], ["motion_runtime.js", "Script", "31 KB"], ["wallpaper.png", "Image", "2.1 MB"]],
  menu: ["Open", "Rename", "Duplicate", "Move to archive"],
  dialog: { title: "Delete release notes?", body: "This removes the draft for every reviewer. It cannot be undone.", cancel: "Cancel", ok: "Delete" },
  toast: { title: "Snapshot saved", body: "4 themes regenerated" },
  body: "Body text sits on the reading surface; labels and controls sit on the shell.",
  sheet: {
    select: ["Comfortable", "Compact", "Spacious"],
    radio: ["Light", "Dark", "System"],
    badges: ["Valid", "Stale", "Draft"],
    placeholder: "Type a note…",
    progress: 62,
  },
};
