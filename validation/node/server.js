// Echo server: one JSON line per request on stdout; response body echoes it too.
const http = require('http');
const upg = process.argv[3] === 'upgrade';
const srv = http.createServer((req, res) => {
  const chunks = [];
  req.on('data', c => chunks.push(c));
  req.on('end', () => {
    const rec = { m: req.method, u: req.url, v: req.httpVersion, h: req.rawHeaders,
                  b: Buffer.concat(chunks).toString('latin1'), t: req.rawTrailers };
    process.stdout.write(JSON.stringify(rec) + '\n');
    res.end(JSON.stringify(rec));
  });
});
if (upg) srv.on('upgrade', (req, sock, head) => { process.stdout.write(JSON.stringify({upgrade: req.url, head: head.toString('latin1')}) + '\n'); sock.end('HTTP/1.1 101 Switching\r\n\r\n'); });
srv.on('clientError', (e, s) => { process.stdout.write(JSON.stringify({err: e.code}) + '\n'); if (s.writable) s.end('HTTP/1.1 400 Bad Request\r\nConnection: close\r\n\r\n'); });
srv.listen(+process.argv[2], () => process.stdout.write('ready\n'));
