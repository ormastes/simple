"""Portable regression for canonical path identities in the static census."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CENSUS = Path(__file__).with_name("nogc_family_edge_census.py")


class FamilyCensusPathTest(unittest.TestCase):
    def test_family_inventory_and_host_closure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            files = {
                "src/app/cli/_CliMain/main_and_help.spl": "use lib.nogc_sync_mut.worker\n",
                "src/lib/nogc_sync_mut/worker.spl": (
                    "use lib.helper\nuse lib.nogc_async_mut.bridge\npub fn work():\n"
                ),
                "src/lib/nogc_sync_mut/helper.spl": "pub fn helper():\n",
                "src/lib/nogc_async_mut/bridge.spl": "pub fn bridge():\n",
            }
            for relative, content in files.items():
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content, encoding="utf-8")
            subprocess.run(
                [sys.executable, str(CENSUS), "--repo-root", str(root), "--out", "out"],
                check=True,
                capture_output=True,
                env=dict(os.environ, PYTHONUTF8="1"),
            )
            inventory = (root / "out/family_inventory.sdn").read_text(encoding="utf-8")
            cross = (root / "out/cross_family_edges.sdn").read_text(encoding="utf-8")
            closure = (root / "out/tool_host_closures.sdn").read_text(encoding="utf-8")
            self.assertIn("family |nogc_sync_mut| modules: 2", inventory)
            self.assertIn("src/lib/nogc_sync_mut/worker.spl", inventory)
            self.assertIn("total_cross_family_edges: 1", cross)
            self.assertIn("nogc_sync_mut, nogc_async_mut, src/lib/nogc_sync_mut/worker.spl", cross)
            self.assertIn(
                "host |compiler| scenario: host-mode root: src/app/cli/_CliMain/main_and_help.spl "
                "modules: 4 nogc_async_mut=1 nogc_sync_mut=2 tool=1",
                closure,
            )
            self.assertNotIn("host |compiler| root_missing:", closure)


if __name__ == "__main__":
    unittest.main()
