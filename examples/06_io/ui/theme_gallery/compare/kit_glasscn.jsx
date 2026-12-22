// glasscn-ui (MIT) components with variant="glass" and its own precompiled CSS.
import React, { useState } from "react";
import * as G from "glasscn-ui";

const KIND = { primary: ["default", "primary"], secondary: ["subtle"], outline: ["outline"], ghost: ["ghost"], soft: ["subtle"] };
const Btn = React.forwardRef(({ h, kind, ...p }, ref) => <G.Button ref={ref} data-h={h} variant={KIND[kind][0]} color={KIND[kind][1]} {...p} />);
const pair = { display: "flex", gap: 8, alignItems: "center" };
const stack = { display: "flex", flexDirection: "column", gap: 6 };
const glass = { variant: "glass", blur: "xl" };
let push = () => {};

export default {
  Root: ({ children }) => children,
  Window: ({ style, children }) => <G.Card {...glass} data-h="win" style={style}>{children}</G.Card>,
  Side: ({ style, items, active }) => <nav data-h="sidebar" style={style}>{items.map((n, i) => <Btn key={n} h={"nav" + i} kind={i === active ? "soft" : "ghost"} style={{ justifyContent: "flex-start", width: "100%", margin: 0 }}>{n}</Btn>)}</nav>,
  Btn,
  Text: ({ children }) => <p style={{ margin: 0, fontSize: 14, color: "var(--foreground-muted)" }}>{children}</p>,
  Title: ({ children }) => <h2 style={{ margin: 0, fontSize: 24, fontWeight: 600 }}>{children}</h2>,
  Menu: ({ label, items }) => (
    <G.DropdownMenu>
      <G.DropdownMenuTrigger asChild><Btn h="menu-trigger" kind="secondary">{label}</Btn></G.DropdownMenuTrigger>
      <G.DropdownMenuContent {...glass} data-h="menu">{items.map(i => <G.DropdownMenuItem key={i}>{i}</G.DropdownMenuItem>)}</G.DropdownMenuContent>
    </G.DropdownMenu>
  ),
  DialogBox: ({ label, d }) => (
    <G.Dialog>
      <G.DialogTrigger asChild><Btn h="dialog-trigger" kind="outline">{label}</Btn></G.DialogTrigger>
      <G.DialogContent {...glass} data-h="dialog">
        <G.DialogHeader><G.DialogTitle>{d.title}</G.DialogTitle><G.DialogDescription>{d.body}</G.DialogDescription></G.DialogHeader>
        <G.DialogFooter><G.DialogClose asChild><G.Button variant="subtle">{d.cancel}</G.Button></G.DialogClose><G.Button color="danger">{d.ok}</G.Button></G.DialogFooter>
      </G.DialogContent>
    </G.Dialog>
  ),
  ToastHost: () => {
    const [items, set] = useState([]);
    push = t => set(a => [...a, t]);
    return (
      <G.ToastProvider duration={600000}>
        {items.map((t, i) => <G.Toast key={i} {...glass} data-h="toast"><div><G.ToastTitle>{t.title}</G.ToastTitle><G.ToastDescription>{t.body}</G.ToastDescription></div></G.Toast>)}
        <G.ToastViewport />
      </G.ToastProvider>
    );
  },
  showToast: t => push(t),
  Tabs: ({ items }) => <G.Tabs defaultValue={items[0]} data-h="tabs"><G.TabsList {...glass}>{items.map((n, i) => <G.TabsTrigger key={n} value={n} disabled={i === 2 && location.search.includes("disabledtab")} data-h={"tab" + i}>{n}</G.TabsTrigger>)}</G.TabsList></G.Tabs>,
  Field: ({ h, label, ...p }) => <div style={stack}><G.Label>{label}</G.Label><G.Input {...glass} data-h={h} {...p} /></div>,
  Area: ({ h, label, ...p }) => <div style={stack}><G.Label>{label}</G.Label><G.Textarea {...glass} data-h={h} {...p} /></div>,
  Switch: ({ h, label, ...p }) => <G.Label style={pair}><G.Switch data-h={h} {...p} />{label}</G.Label>,
  Checkbox: ({ h, label, ...p }) => <G.Label style={pair}><G.Checkbox data-h={h} {...p} />{label}</G.Label>,
  Radio: ({ items }) => <G.RadioGroup defaultValue={items[0]} data-h="radio" style={{ display: "flex", gap: 16 }}>{items.map(i => <G.Label key={i} style={pair}><G.RadioGroupItem value={i} />{i}</G.Label>)}</G.RadioGroup>,
  Select: ({ items }) => <G.Select defaultValue={items[0]}><G.SelectTrigger {...glass} data-h="select"><G.SelectValue /></G.SelectTrigger><G.SelectContent {...glass}>{items.map(i => <G.SelectItem key={i} value={i}>{i}</G.SelectItem>)}</G.SelectContent></G.Select>,
  Progress: ({ value }) => <G.Progress data-h="progress" value={value} />,
  Badge: ({ children }) => <G.Badge>{children}</G.Badge>,
  Table: ({ columns, rows }) => (
    <G.Table data-h="table">
      <G.TableHeader><G.TableRow>{columns.map(c => <G.TableHead key={c}>{c}</G.TableHead>)}</G.TableRow></G.TableHeader>
      <G.TableBody>{rows.map(r => <G.TableRow key={r[0]}>{r.map((c, i) => <G.TableCell key={i}>{c}</G.TableCell>)}</G.TableRow>)}</G.TableBody>
    </G.Table>
  ),
};
