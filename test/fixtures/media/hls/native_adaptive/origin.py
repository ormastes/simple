"""Run the Simple media facade against a local HTTP/1.1 origin."""
import http.server
import subprocess
from pathlib import Path
import sys
import threading
import time

MASTER = b'#EXTM3U\n#EXT-X-STREAM-INF:BANDWIDTH=4000,CODECS="avc1"\nlow.m3u8\n#EXT-X-STREAM-INF:BANDWIDTH=32000,CODECS="avc1"\nhigh.m3u8\n'
FILES = {"master.m3u8": MASTER}
# Independently encoded H.264, one frame per TS. Low is 32x32 Y=64, high is 64x32 Y=160.
for tier in ("low", "high"):
    names = [f"{tier}{i}.ts" for i in range(3)]
    FILES[tier + ".m3u8"] = ("#EXTM3U\n#EXT-X-TARGETDURATION:1\n"
        + "".join(f"#EXTINF:1,\n{name}\n" for name in names)
        + "#EXT-X-ENDLIST\n").encode()
    for name in names:
        FILES[name] = (Path("test/fixtures/media/hls") / (tier + ".ts")).read_bytes()


class Origin(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def do_GET(self):
        name = self.path.removeprefix("/")
        if name not in FILES or self.path != "/" + name:
            self.send_error(404)
            return
        self.server.requests.append(name)
        data = FILES[name]
        self.send_response(200)
        self.send_header("Content-Type", "video/mp2t" if name.endswith(".ts") else "application/vnd.apple.mpegurl")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Connection", "close")
        self.end_headers()
        if name == "high1.ts":
            time.sleep(0.6)
        self.wfile.write(data)


if __name__ == "__main__":
    with http.server.ThreadingHTTPServer(("127.0.0.1", 47962), Origin) as server:
        server.requests = []
        threading.Thread(target=server.serve_forever, daemon=True).start()
        run = subprocess.run([sys.argv[1]], timeout=300)
        expected = ["master.m3u8", "low.m3u8", "low0.ts", "master.m3u8", "high.m3u8", "high1.ts", "master.m3u8", "low.m3u8", "low2.ts", "master.m3u8", "low.m3u8"]
        if run.returncode or server.requests != expected:
            raise SystemExit(f"acquisition failed: exit={run.returncode} observed={server.requests}")
