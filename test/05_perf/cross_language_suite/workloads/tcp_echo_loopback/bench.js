const net = require("net");
const msg = Buffer.from("0123456789abcdef".repeat(8).slice(0, 127) + "\n");
const srv = net.createServer((sock) => {
  sock.setNoDelay(true);
  sock.on("data", (chunk) => sock.write(chunk));
});
srv.listen(0, "127.0.0.1", () => {
  const { port } = srv.address();
  const cli = net.createConnection({ host: "127.0.0.1", port }, () => {
    cli.setNoDelay(true);
    let acc = 0, sent = 0, pending = 0;
    function sendOne() { cli.write(msg); }
    cli.on("data", (chunk) => {
      pending += chunk.length;
      while (pending >= 128) {
        pending -= 128;
        acc += 128;
        sent++;
        if (sent < 500) sendOne();
        else {
          cli.end();
          srv.close();
          console.log(`tcp_echo=${acc}`);
          break;
        }
      }
    });
    sendOne();
  });
});
