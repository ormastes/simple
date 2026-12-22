// Radix Themes 3 components with the default <Theme> (accent and gray unchanged).
import React from "react";
import * as R from "@radix-ui/themes";

const KIND = { primary: "solid", secondary: "soft", outline: "outline", ghost: "ghost", soft: "soft" };
const Btn = React.forwardRef(({ h, kind, style, ...p }, ref) => <R.Button ref={ref} data-h={h} variant={KIND[kind]} style={kind === "ghost" ? { margin: 0, ...style } : style} {...p} />);
const pair = { display: "flex", gap: 8, alignItems: "center" };
const stack = { display: "flex", flexDirection: "column", gap: 6 };

export default {
  Root: ({ mode, children }) => <R.Theme appearance={mode} hasBackground={false}>{children}</R.Theme>,
  Window: ({ style, children }) => <div data-h="win" style={{ ...style, background: "var(--color-panel-solid)", borderRadius: "var(--radius-5)", boxShadow: "var(--shadow-4)" }}>{children}</div>,
  Side: ({ style, items, active }) => <nav data-h="sidebar" style={{ ...style, background: "var(--gray-2)" }}>{items.map((n, i) => <R.Button key={n} data-h={"nav" + i} variant={i === active ? "soft" : "ghost"} color={i === active ? undefined : "gray"} highContrast={i !== active} style={{ justifyContent: "flex-start", width: "100%", margin: 0, height: "var(--space-6)", padding: "0 var(--space-3)" }}>{n}</R.Button>)}</nav>,
  Btn,
  Text: ({ children }) => <R.Text as="p" size="2" color="gray">{children}</R.Text>,
  Title: ({ children }) => <R.Heading size="6">{children}</R.Heading>,
  Menu: ({ label, items }) => (
    <R.DropdownMenu.Root>
      <R.DropdownMenu.Trigger><Btn h="menu-trigger" kind="outline">{label}</Btn></R.DropdownMenu.Trigger>
      <R.DropdownMenu.Content data-h="menu">{items.map(i => <R.DropdownMenu.Item key={i}>{i}</R.DropdownMenu.Item>)}</R.DropdownMenu.Content>
    </R.DropdownMenu.Root>
  ),
  DialogBox: ({ label, d }) => (
    <R.Dialog.Root>
      <R.Dialog.Trigger><Btn h="dialog-trigger" kind="outline">{label}</Btn></R.Dialog.Trigger>
      <R.Dialog.Content data-h="dialog" maxWidth="450px">
        <R.Dialog.Title>{d.title}</R.Dialog.Title>
        <R.Dialog.Description size="2" mb="4">{d.body}</R.Dialog.Description>
        <R.Flex gap="3" justify="end"><R.Dialog.Close><R.Button variant="soft" color="gray">{d.cancel}</R.Button></R.Dialog.Close><R.Button color="red">{d.ok}</R.Button></R.Flex>
      </R.Dialog.Content>
    </R.Dialog.Root>
  ),
  ToastHost: null, // Radix Themes ships no toast.
  showToast: () => {},
  Tabs: ({ items }) => <R.Tabs.Root defaultValue={items[0]} data-h="tabs"><R.Tabs.List>{items.map((n, i) => <R.Tabs.Trigger key={n} value={n} disabled={i === 2 && location.search.includes("disabledtab")} data-h={"tab" + i}>{n}</R.Tabs.Trigger>)}</R.Tabs.List></R.Tabs.Root>,
  Field: ({ h, label, ...p }) => <label style={stack}><R.Text size="2">{label}</R.Text><R.TextField.Root data-h={h} {...p} /></label>,
  Area: ({ h, label, ...p }) => <label style={stack}><R.Text size="2">{label}</R.Text><R.TextArea data-h={h} {...p} /></label>,
  Switch: ({ h, label, ...p }) => <label style={pair}><R.Switch data-h={h} {...p} /><R.Text size="2">{label}</R.Text></label>,
  Checkbox: ({ h, label, ...p }) => <label style={pair}><R.Checkbox data-h={h} {...p} /><R.Text size="2">{label}</R.Text></label>,
  Radio: ({ items }) => <R.RadioGroup.Root defaultValue={items[0]} data-h="radio" style={{ display: "flex", flexDirection: "row", gap: 16 }}>{items.map(i => <R.RadioGroup.Item key={i} value={i}>{i}</R.RadioGroup.Item>)}</R.RadioGroup.Root>,
  Select: ({ items }) => <R.Select.Root defaultValue={items[0]}><R.Select.Trigger data-h="select" /><R.Select.Content>{items.map(i => <R.Select.Item key={i} value={i}>{i}</R.Select.Item>)}</R.Select.Content></R.Select.Root>,
  Progress: ({ value }) => <R.Progress data-h="progress" value={value} />,
  Badge: ({ children }) => <R.Badge>{children}</R.Badge>,
  Table: ({ columns, rows }) => (
    <R.Table.Root data-h="table">
      <R.Table.Header><R.Table.Row>{columns.map(c => <R.Table.ColumnHeaderCell key={c}>{c}</R.Table.ColumnHeaderCell>)}</R.Table.Row></R.Table.Header>
      <R.Table.Body>{rows.map(r => <R.Table.Row key={r[0]}>{r.map((c, i) => <R.Table.Cell key={i}>{c}</R.Table.Cell>)}</R.Table.Row>)}</R.Table.Body>
    </R.Table.Root>
  ),
};
