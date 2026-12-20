"""Exercise the Docker wrapper's receipt checks without requiring a Vulkan host."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class BrowserEvidence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        repo = Path(__file__).resolve().parents[3]
        self.gate = "scripts/check/check-simple-web-browser-docker-vulkan.shs"
        for rel in (self.gate, "scripts/lib/container-memory.shs"):
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repo / rel, self.root / rel)
        check = self.root / "scripts/check"
        (check / "browser_vulkan_evidence.spl").touch()
        (check / "lib").mkdir()
        (check / "lib/require-self-hosted.shs").write_text(
            'require_self_hosted() { SELF_HOSTED_BIN="$1"; }\n'
        )
        self.ppm = self.root / "build/browser-vulkan-docker/browser_vulkan_readback.ppm"
        self.ppm.parent.mkdir(parents=True)
        docker = self.root / "docker"
        docker.write_text("""#!/bin/sh
[ "$1" = run ] || exit 0
if [ -f frame ]; then cp frame build/browser-vulkan-docker/browser_vulkan_readback.ppm; fi
echo lane_selected=live
echo vulkan_init=1
echo readback_source=device_readback
echo pixels_total=76800
echo pixels_nonbg=1
echo pixels_match=1
echo evidence_ppm=build/browser-vulkan-docker/browser_vulkan_readback.ppm
echo verdict=ok
""")
        docker.chmod(0o755)
        self.frame = "P3\n320 240\n255\n255 0 0\n" + "255 255 255\n" * 76799

    def check_frame(self, content, expected):
        if content is not None:
            (self.root / "frame").write_text(content)
        env = dict(os.environ, PATH=str(self.root) + os.pathsep + os.environ["PATH"])
        result = subprocess.run(["sh", self.gate], cwd=self.root, env=env,
                                text=True, encoding="utf-8", capture_output=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)

    def test_stale_image(self):
        self.ppm.write_text(self.frame)
        self.check_frame(None, 1)

    def test_truncated(self):
        self.check_frame(self.frame[:-12], 1)

    def test_wrong_extent(self):
        self.check_frame(self.frame.replace("320 240", "240 320"), 1)

    def test_wrong_foreground_count(self):
        self.check_frame(self.frame.replace("255 0 0", "255 255 255"), 1)

    def test_invalid_channel(self):
        self.check_frame(self.frame.replace("255 0 0", "256 0 0"), 1)

    def test_valid(self):
        self.check_frame(self.frame, 0)


if __name__ == "__main__":
    unittest.main()
