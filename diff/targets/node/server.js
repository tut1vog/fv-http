// Garden-style echo server on Node's built-in http module.
const http = require("http");
const port = Number(process.argv[2] || 80);
const b64 = (s) => Buffer.from(s, "latin1").toString("base64");
http.createServer((req, res) => {
  const chunks = [];
  req.on("data", (c) => chunks.push(c));
  req.on("end", () => {
    const headers = [];
    for (let i = 0; i < req.rawHeaders.length; i += 2)
      headers.push([b64(req.rawHeaders[i]), b64(req.rawHeaders[i + 1])]);
    res.end(JSON.stringify({
      headers, body: Buffer.concat(chunks).toString("base64"),
      method: b64(req.method), uri: b64(req.url), version: b64(req.httpVersion),
    }));
  });
}).listen(port);
