"""Render a fresh test-only ELF link command from a retained native-build link."""

from pathlib import Path
import shlex
import sys

link_record, wrapper, output = map(Path, sys.argv[1:])
assert wrapper.is_absolute() and wrapper.is_file()
assert output.is_absolute() and not output.exists()
link = shlex.split(link_record.read_text())
assert Path(link[0]).is_absolute() and Path(link[0]).name in ("clang", "gcc", "cc")
assert link.count("-o") == 1
assert any(Path(arg).suffix == ".a" and Path(arg).name == "libsimple_native_all.a" for arg in link)
link[link.index("-o") + 1] = str(output)
symbols = (
    "rt_vulkan_async_session_acquire",
    "rt_vulkan_end_compute",
    "rt_vulkan_async_session_submit",
    "rt_vulkan_async_session_recover",
)
link[1:1] = [str(wrapper), *(f"-Wl,--wrap={symbol}" for symbol in symbols)]
print(shlex.join(link))
