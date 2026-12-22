// shadcn/ui new-york-v4 registry components, unchanged, default neutral theme.
// The same kit renders the palette columns: only the CSS variables differ.
import React from "react";
import { Button } from "@ui/button";
import { Input } from "@ui/input";
import { Textarea } from "@ui/textarea";
import { Label } from "@ui/label";
import { Switch as Sw } from "@ui/switch";
import { Checkbox as Cb } from "@ui/checkbox";
import { RadioGroup, RadioGroupItem } from "@ui/radio-group";
import { Select as Sel, SelectTrigger, SelectValue, SelectContent, SelectItem } from "@ui/select";
import { Tabs as Tb, TabsList, TabsTrigger } from "@ui/tabs";
import { Table as Tbl, TableHeader, TableBody, TableRow, TableHead, TableCell } from "@ui/table";
import { DropdownMenu, DropdownMenuTrigger, DropdownMenuContent, DropdownMenuItem } from "@ui/dropdown-menu";
import { Dialog, DialogTrigger, DialogContent, DialogHeader, DialogTitle, DialogDescription, DialogFooter, DialogClose } from "@ui/dialog";
import { Toaster } from "@ui/sonner";
import { Card } from "@ui/card";
import { Progress as Pr } from "@ui/progress";
import { Badge } from "@ui/badge";
import { Sidebar, SidebarContent, SidebarGroup, SidebarGroupContent, SidebarMenu, SidebarMenuButton, SidebarMenuItem, SidebarProvider } from "@ui/sidebar";
import { toast } from "sonner";

const KIND = { primary: "default", secondary: "secondary", outline: "outline", ghost: "ghost", soft: "secondary" };
const Btn = React.forwardRef(({ h, kind, ...p }, ref) => <Button ref={ref} data-h={h} variant={KIND[kind]} {...p} />);
const pair = { display: "flex", gap: 8, alignItems: "center" };
const stack = { display: "flex", flexDirection: "column", gap: 6 };

export default {
  Root: ({ children }) => children,
  Window: ({ style, children }) => <Card data-h="win" style={style}>{children}</Card>,
  Side: ({ items, active, background }) => (
    <SidebarProvider className="min-h-0" style={{ "--sidebar-width": "220px" }}>
      <Sidebar collapsible="none" data-h="sidebar" style={{ height: "100%", background }}>
        <SidebarContent><SidebarGroup><SidebarGroupContent><SidebarMenu>
          {items.map((n, i) => <SidebarMenuItem key={n}><SidebarMenuButton data-h={"nav" + i} isActive={i === active}>{n}</SidebarMenuButton></SidebarMenuItem>)}
        </SidebarMenu></SidebarGroupContent></SidebarGroup></SidebarContent>
      </Sidebar>
    </SidebarProvider>
  ),
  Btn,
  Text: ({ children }) => <p className="text-sm text-muted-foreground">{children}</p>,
  Title: ({ children }) => <h2 className="text-2xl font-semibold">{children}</h2>,
  Menu: ({ label, items }) => (
    <DropdownMenu>
      <DropdownMenuTrigger asChild><Btn h="menu-trigger" kind="outline">{label}</Btn></DropdownMenuTrigger>
      <DropdownMenuContent data-h="menu">{items.map(i => <DropdownMenuItem key={i}>{i}</DropdownMenuItem>)}</DropdownMenuContent>
    </DropdownMenu>
  ),
  DialogBox: ({ label, d }) => (
    <Dialog>
      <DialogTrigger asChild><Btn h="dialog-trigger" kind="outline">{label}</Btn></DialogTrigger>
      <DialogContent data-h="dialog">
        <DialogHeader><DialogTitle>{d.title}</DialogTitle><DialogDescription>{d.body}</DialogDescription></DialogHeader>
        <DialogFooter><DialogClose asChild><Button variant="outline">{d.cancel}</Button></DialogClose><Button variant="destructive">{d.ok}</Button></DialogFooter>
      </DialogContent>
    </Dialog>
  ),
  ToastHost: () => <Toaster theme={MODE} />,
  showToast: t => toast(t.title, { description: t.body, duration: 600000 }),
  Tabs: ({ items }) => <Tb defaultValue={items[0]} data-h="tabs"><TabsList>{items.map((n, i) => <TabsTrigger key={n} value={n} disabled={i === 2 && location.search.includes("disabledtab")} data-h={"tab" + i}>{n}</TabsTrigger>)}</TabsList></Tb>,
  Field: ({ h, label, ...p }) => <div style={stack}><Label>{label}</Label><Input data-h={h} {...p} /></div>,
  Area: ({ h, label, ...p }) => <div style={stack}><Label>{label}</Label><Textarea data-h={h} {...p} /></div>,
  Switch: ({ h, label, ...p }) => <Label style={pair}><Sw data-h={h} {...p} />{label}</Label>,
  Checkbox: ({ h, label, ...p }) => <Label style={pair}><Cb data-h={h} {...p} />{label}</Label>,
  Radio: ({ items }) => <RadioGroup defaultValue={items[0]} data-h="radio" style={{ display: "flex", gap: 16 }}>{items.map(i => <Label key={i} style={pair}><RadioGroupItem value={i} />{i}</Label>)}</RadioGroup>,
  Select: ({ items }) => <Sel defaultValue={items[0]}><SelectTrigger data-h="select"><SelectValue /></SelectTrigger><SelectContent>{items.map(i => <SelectItem key={i} value={i}>{i}</SelectItem>)}</SelectContent></Sel>,
  Progress: ({ value }) => <Pr data-h="progress" value={value} />,
  Badge: ({ children }) => <Badge variant="secondary">{children}</Badge>,
  Table: ({ columns, rows }) => (
    <Tbl data-h="table">
      <TableHeader><TableRow>{columns.map(c => <TableHead key={c}>{c}</TableHead>)}</TableRow></TableHeader>
      <TableBody>{rows.map(r => <TableRow key={r[0]}>{r.map((c, i) => <TableCell key={i}>{c}</TableCell>)}</TableRow>)}</TableBody>
    </Tbl>
  ),
};
