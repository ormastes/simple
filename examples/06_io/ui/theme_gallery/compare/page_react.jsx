// React pages: Radix Themes, shadcn/ui (and palettes on it), glasscn-ui and
// liquid-glass-react. One scene; `kit` maps it onto each library's components.
import React, { useState } from "react";
import { createRoot } from "react-dom/client";
import S from "./scene.js";
import kit from "kit";

const each = (a, f) => a.map((x, i) => <React.Fragment key={i}>{f(x, i)}</React.Fragment>);
const col = { display: "flex", flexDirection: "column", gap: 4 };
const row = { display: "flex", gap: 10, alignItems: "center", flexWrap: "wrap" };
const box = { position: "fixed", left: 120, top: 60, width: 1200, height: 780, overflow: "hidden" };

function App() {
  const t = S.toolbar;
  const { Window, Side, Btn, Menu, DialogBox, ToastHost, showToast, Tabs, Field, Switch, Checkbox, Table, Text, Title } = kit;
  return (
    <>
      <Window style={{ ...box, display: "grid", gridTemplateColumns: "220px 1fr", padding: 0, gap: 0 }}>
        <Side style={{ ...col, padding: "16px 8px" }}>
          {each(S.nav, (n, i) => <Btn h={"nav" + i} kind={i === S.navActive ? "soft" : "ghost"}>{n}</Btn>)}
        </Side>
        <div style={{ display: "flex", flexDirection: "column", gap: 14, padding: "16px 20px", minWidth: 0 }}>
          <Text>{S.crumb}</Text>
          <Title>{S.title}</Title>
          <div style={row} data-h="toolbar">
            <Btn h="btn-primary" kind="primary">{t.primary}</Btn>
            <Btn h="btn-secondary" kind="secondary">{t.secondary}</Btn>
            <Btn h="btn-disabled" kind="secondary" disabled>{t.disabled}</Btn>
            <Menu label={t.menu} items={S.menu} />
            <DialogBox label={t.dialog} d={S.dialog} />
            <Btn h="toast-trigger" kind="ghost" onClick={() => showToast(S.toast)}>{t.toast}</Btn>
          </div>
          <Tabs items={S.tabs} />
          <Field h="input" label={S.field.label} defaultValue={S.field.value} />
          <Field h="search" label={S.search.label} placeholder={S.search.placeholder} />
          <div style={row}>
            <Switch h="switch" label={S.notify} defaultChecked />
            <Checkbox h="checkbox" label={S.agree} />
          </div>
          <Text>{S.body}</Text>
          <Table columns={S.columns} rows={S.rows} />
        </div>
      </Window>
      {ToastHost && <ToastHost />}
    </>
  );
}

function Sheet() {
  const q = S.sheet;
  const { Window, Btn, Tabs, Field, Area, Switch, Checkbox, Radio, Select, Progress, Badge } = kit;
  return (
    <>
      <Window style={{ ...box, display: "grid", gridTemplateColumns: "1fr 1fr", gap: 18, padding: 24, alignContent: "start" }}>
        <div style={row}>
          <Btn h="btn-primary" kind="primary">Primary</Btn>
          <Btn h="btn-secondary" kind="secondary">Default</Btn>
          <Btn h="outline" kind="outline">Outline</Btn>
          <Btn h="subtle" kind="ghost">Ghost</Btn>
          <Btn h="btn-disabled" kind="primary" disabled>Disabled</Btn>
        </div>
        <div style={row}>
          <Switch h="switch" label="On" defaultChecked />
          <Switch h="switch-off" label="Off" />
          <Switch h="switch-disabled" label="Disabled" disabled />
        </div>
        <Field h="input" label="Text" defaultValue={S.field.value} />
        <Field h="search" label="Placeholder" placeholder={q.placeholder} />
        <Field h="input-disabled" label="Disabled" defaultValue={S.field.value} disabled />
        <Area h="textarea" label="Notes" placeholder={q.placeholder} />
        <div style={row}>
          <Checkbox h="checkbox" label="Checked" defaultChecked />
          <Checkbox h="checkbox-off" label="Unchecked" />
          <Checkbox h="checkbox-disabled" label="Disabled" disabled />
        </div>
        <Radio items={q.radio} />
        <Select items={q.select} />
        <Progress value={q.progress} />
        <div style={row}>{each(q.badges, b => <Badge>{b}</Badge>)}</div>
        <Tabs items={S.tabs} />
      </Window>
    </>
  );
}

createRoot(document.getElementById("root")).render(<kit.Root mode={MODE}>{PAGE === "app" ? <App /> : <Sheet />}</kit.Root>);
setTimeout(() => { window.__ready = true; }, 300);
