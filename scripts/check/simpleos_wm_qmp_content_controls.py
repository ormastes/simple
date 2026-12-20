"""Exercise Browser client-area controls through a live x86 SimpleOS QMP socket."""

import argparse
import json
from pathlib import Path
import re
import socket
import time

WIDTH = 1024
HEIGHT = 768
RECEIPT = re.compile(r"\[wm-controls\] focus=(\S*) length=(\d+) submissions=(\d+) scroll=(\d+)")


def wait_receipt(serial, start, predicate, description):
    deadline = time.monotonic() + 8
    last = ""
    while time.monotonic() < deadline:
        if serial.exists():
            last = serial.read_bytes()[start:].decode(errors="replace")
            for match in RECEIPT.finditer(last):
                focus, length, submissions, scroll = match.groups()
                state = (focus, int(length), int(submissions), int(scroll))
                if predicate(state):
                    return state
        time.sleep(0.025)
    raise RuntimeError(f"missing {description} receipt; serial tail={last[-500:]!r}")


class Qmp:
    def __init__(self, conn):
        self.stream = conn.makefile("rwb")
        greeting = json.loads(self.stream.readline())
        if "QMP" not in greeting:
            raise RuntimeError(f"invalid QMP greeting: {greeting!r}")
        self.call("qmp_capabilities")
        self.x = 0
        self.y = 0

    def call(self, command, arguments=None):
        request = {"execute": command}
        if arguments is not None:
            request["arguments"] = arguments
        self.stream.write(json.dumps(request).encode() + b"\n")
        self.stream.flush()
        while True:
            line = self.stream.readline()
            if not line:
                raise RuntimeError(f"QMP disconnected during {command}")
            response = json.loads(line)
            if "error" in response:
                raise RuntimeError(f"QMP {command}: {response['error']!r}")
            if "return" in response:
                return response["return"]

    def monitor(self, command):
        response = self.call("human-monitor-command", {"command-line": command})
        if response and ("error" in response.lower() or "invalid" in response.lower()):
            raise RuntimeError(f"QMP monitor {command!r}: {response.strip()}")

    def move(self, x, y):
        while (self.x, self.y) != (x, y):
            dx = max(-100, min(100, x - self.x))
            dy = max(-100, min(100, y - self.y))
            self.monitor(f"mouse_move {dx} {dy}")
            self.x += dx
            self.y += dy
            time.sleep(0.03)

    def button(self, pressed):
        self.monitor(f"mouse_button {int(pressed)}")
        time.sleep(0.08)

    def click(self, x, y):
        self.move(x, y)
        self.button(True)
        self.button(False)

    def key(self, key):
        self.monitor(f"sendkey {key}")
        time.sleep(0.15)

    def capture(self, name):
        # Capture the visible device output, independent of BGA address/stride.
        path = name.with_suffix(".ppm")
        self.call("screendump", {"filename": str(path)})
        payload = path.read_bytes()
        header = f"P6\n{WIDTH} {HEIGHT}\n255\n".encode()
        if not payload.startswith(header) or len(payload) != len(header) + WIDTH * HEIGHT * 3:
            raise RuntimeError(f"unexpected framebuffer dimensions or format: {path}")
        return payload[len(header):]


def changed(before, after, region):
    x0, y0, x1, y1 = region
    return any(
        before[(y * WIDTH + x0) * 3:(y * WIDTH + x1) * 3]
        != after[(y * WIDTH + x0) * 3:(y * WIDTH + x1) * 3]
        for y in range(y0, y1)
    )


def release(qmp, serial, expected):
    start = serial.stat().st_size
    qmp.button(False)
    deadline = time.monotonic() + 8
    while time.monotonic() < deadline:
        updates = serial.read_bytes()[start:].decode(errors="replace")
        match = re.search(r"\[wm-control-release\] submissions=(\d+) scroll=(\d+)\s", updates)
        if match:
            if int(match[1]) != expected:
                raise RuntimeError(f"unexpected submission count at release: {match[1]}")
            return int(match[2])
        time.sleep(0.025)
    raise RuntimeError("missing control release")


def check_controls(qmp, serial, out):
    initial = qmp.capture(out / "before")
    start = serial.stat().st_size
    qmp.click(174, 302)
    wait_receipt(serial, start, lambda s: s == ("textbox", 0, 0, 0), "textbox focus")

    start = serial.stat().st_size
    qmp.key("shift-a")
    qmp.key("b")
    wait_receipt(serial, start, lambda s: s == ("textbox", 2, 0, 0), "typed two characters")
    start = serial.stat().st_size
    qmp.key("backspace")
    wait_receipt(serial, start, lambda s: s == ("textbox", 1, 0, 0), "Backspace")
    qmp.move(145, 280)
    edited = qmp.capture(out / "edited")
    if not changed(initial, edited, (160, 292, 340, 314)):
        raise RuntimeError("textbox capture did not change")

    start = serial.stat().st_size
    qmp.move(376, 302)
    qmp.button(True)
    wait_receipt(serial, start, lambda s: s == ("button", 1, 0, 0), "button press")
    qmp.move(334, 302)
    release(qmp, serial, 0)

    start = serial.stat().st_size
    qmp.move(376, 302)
    qmp.button(True)
    wait_receipt(serial, start, lambda s: s == ("button", 1, 0, 0), "second press")
    pressed = qmp.capture(out / "pressed")
    start = serial.stat().st_size
    release(qmp, serial, 1)
    wait_receipt(serial, start, lambda s: s == ("button", 1, 1, 0), "button activation")
    qmp.move(145, 280)
    submitted = qmp.capture(out / "submitted")
    # Compare the interior left of the label, away from cursor and focus border.
    if not changed(pressed, submitted, (356, 294, 364, 312)):
        raise RuntimeError("Apply button fill did not change on release")
    if not changed(edited, submitted, (160, 322, 400, 338)):
        raise RuntimeError("submitted status was not painted")

    start = serial.stat().st_size
    qmp.move(414, 348)
    qmp.button(True)
    qmp.move(414, 397)
    if release(qmp, serial, 1) != 118:
        raise RuntimeError("scrollbar did not reach the bottom")
    state = wait_receipt(serial, start, lambda s: s[1:3] == (1, 1) and s[3] > 0, "scrollbar drag")
    qmp.move(145, 280)
    scrolled = qmp.capture(out / "scrolled")
    if not changed(submitted, scrolled, (160, 340, 402, 398)):
        raise RuntimeError("scrollbar drag did not scroll rendered content")
    if not changed(submitted, scrolled, (407, 340, 420, 398)):
        raise RuntimeError("scrollbar thumb did not move in framebuffer")
    print(f"PASS SimpleOS guest client controls: textbox edited, button once, scroll={state[3]}")


def check_titlebar(qmp, serial, out):
    def action(x, y, name, maximized):
        start = serial.stat().st_size
        qmp.click(x, y)
        marker = re.compile(
            rf"\[wm-state\] input_seq=(\d+) action={name} window=3 maximized={maximized}"
        )
        deadline = time.monotonic() + 8
        while time.monotonic() < deadline:
            updates = serial.read_bytes()[start:].decode(errors="replace")
            match = marker.search(updates)
            if match and f"[wm-frame] input_seq={match[1]} generation=" in updates[match.end():]:
                return
            time.sleep(0.025)
        raise RuntimeError(f"missing Browser {name} action and frame; serial tail={updates[-500:]!r}")

    action(207, 269, "maximize", "true")
    maximized = qmp.capture(out / "maximized")
    action(57, 61, "restore", "false")
    restored = qmp.capture(out / "restored")
    if not changed(maximized, restored, (50, 450, 400, 600)):
        raise RuntimeError("maximize and restore produced no work-area framebuffer change")

    action(188, 269, "minimize", "false")
    minimized = qmp.capture(out / "minimized")
    action(715, 725, "focus", "false")
    focused = qmp.capture(out / "taskbar-restored")
    if not changed(minimized, focused, (160, 280, 404, 397)):
        raise RuntimeError("taskbar activation did not restore Browser framebuffer region")

    action(168, 269, "destroy_window", "false")
    closed = qmp.capture(out / "closed")
    if not changed(focused, closed, (160, 280, 404, 397)):
        raise RuntimeError("closing Browser did not change its framebuffer region")
    print("PASS SimpleOS guest Browser maximize, restore, minimize, taskbar restore and close")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("qmp_socket")
    parser.add_argument("serial", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--content-only", action="store_true")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    with socket.socket(socket.AF_UNIX) as conn:
        conn.settimeout(5)
        conn.connect(args.qmp_socket)
        qmp = Qmp(conn)
        check_controls(qmp, args.serial, out)
        if not args.content_only:
            check_titlebar(qmp, args.serial, out)


if __name__ == "__main__":
    main()
