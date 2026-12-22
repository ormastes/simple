// liquid-glass-react (MIT) is a container, not a control set: its default
// <LiquidGlass> surface holds the window, with shadcn controls inside. Menu,
// dialog and toast stay shadcn's. Parameters are the library defaults.
import React from "react";
import LiquidGlass from "liquid-glass-react";
import base from "./kit_shadcn.jsx";

export default {
  ...base,
  Window: ({ style, children }) => {
    const { left, top, width, height, display, gridTemplateColumns, gap, padding, alignContent } = style;
    return (
      <LiquidGlass cornerRadius={24} padding="0" style={{ position: "fixed", left: left + width / 2, top: top + height / 2 }}>
        <div data-h="win" style={{ width, height, display, gridTemplateColumns, gap, padding, alignContent, overflow: "hidden", textShadow: "none", textAlign: "left", fontSize: 14, fontWeight: 400, lineHeight: 1.5, color: "var(--foreground)" }}>{children}</div>
      </LiquidGlass>
    );
  },
  Side: ({ style, children }) => <nav data-h="sidebar" style={style}>{children}</nav>,
};
