"""Exercise the pre-runner selector in the reusable phase-ladder workflow."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from textwrap import dedent


def test_phase_ladder_selection():
    root = Path(__file__).resolve().parents[3]
    workflow = (root / ".github/workflows/phase-ladder-rung.yml").read_text()
    selector, native = workflow.split("\n  native:\n", 1)
    body = selector.split("        shell: python\n        run: |\n", 1)[1]
    code = dedent(body.split("\n      - ", 1)[0])
    assert "needs: select" in native
    # Both build jobs share the hosted slots of the heavy workflows.
    assert native.count("group: hosted-heavy-") == native.count("queue: max") == 2
    assert "needs.select.outputs.lanes != '[]'" in native
    assert "include: ${{ fromJSON(needs.select.outputs.lanes) }}" in native

    assert "contains(format(',{0},', inputs.lanes), ',freebsd-x86_64,')" in native

    with TemporaryDirectory() as tmp:
        output = Path(tmp) / "output"

        def select(lanes):
            output.write_text("")
            env = dict(os.environ, LANES=lanes, GITHUB_OUTPUT=str(output))
            subprocess.run([sys.executable, "-I", "-c", code], env=env, check=True)
            key, data = output.read_text().split("=", 1)
            assert key == "lanes"
            return [row["platform"] for row in json.loads(data)]

        platforms = select("all")
        assert platforms == [
            "linux-x86_64", "linux-aarch64", "linux-riscv64", "darwin-arm64",
            "darwin-x86_64", "windows-x86_64", "windows-x86_64-msvc",
        ]
        for name in platforms:
            assert select(name) == [name]
        assert select("linux-x86_64,freebsd-x86_64,linux-x86_64,windows-x86_64-msvc") == [
            "linux-x86_64", "windows-x86_64-msvc"
        ]
        for lanes in ("", "freebsd-x86_64", "unknown", "all,linux", " linux-x86_64"):
            assert select(lanes) == []


if __name__ == "__main__":
    test_phase_ladder_selection()
