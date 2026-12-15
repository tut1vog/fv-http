// Send the response witnesses of theories/LlhttpResp.v to a real Node.js
// http client.
//
// Usage: /path/to/node client_witnesses.js > client-results.md
//
// For each witness a one-shot TCP server writes the response bytes and
// closes the connection; http.request (method as listed) reads them.  The
// script prints, per witness, the 'information' events, the final status,
// the content the client read, and whether the request ended in a
// 'connect'/'upgrade' event (with the bytes handed over as head) or an error.
'use strict';
const http = require('http');
const net = require('net');

const CRLF = '\r\n';
const R = (lines, body = '') => lines.map((l) => l + CRLF).join('') + CRLF + body;

const W = [
  ['llr_smoke_cl', 'GET', R(['HTTP/1.1 200 OK', 'Content-Length: 3'], 'abc')],
  ['llr_smoke_te_after_chunked', 'GET', R(['HTTP/1.1 200 OK', 'Transfer-Encoding: chunked, gzip'], 'abc')],
  ['node_dev_te_param', 'GET', R(['HTTP/1.1 200 OK', 'Transfer-Encoding: chunked;q=1'], '0\r\n\r\n')],
  ['node_dev_te_trailing_comma', 'GET', R(['HTTP/1.1 200 OK', 'Transfer-Encoding: chunked,'], '0\r\n\r\n')],
  ['te_ows (agrees)', 'GET', R(['HTTP/1.1 200 OK', 'Transfer-Encoding: gzip , chunked'], '0\r\n\r\n')],
  ['node_dev_connect_407', 'CONNECT', R(['HTTP/1.1 407 Proxy Authentication Required', 'Content-Length: 2'], 'hiX')],
  ['node_dev_unexpected_101', 'GET', R(['HTTP/1.1 101 Switching Protocols']) + R(['HTTP/1.1 200 OK', 'Content-Length: 0'])],
  ['node_dev_rtsp', 'GET', R(['RTSP/1.0 200 OK', 'Content-Length: 0'])],
  ['node_dev_interim_close', 'GET', R(['HTTP/1.1 100 Continue', 'Connection: close']) + R(['HTTP/1.1 200 OK', 'Content-Length: 0'])],
  ['llr_smoke_exchange', 'GET', R(['HTTP/1.1 100 Continue']) + R(['HTTP/1.1 103 Early Hints', 'Link: </a>']) +
    R(['HTTP/1.1 200 OK', 'Content-Length: 2'], 'hi')],
];

function run([name, method, bytes]) {
  return new Promise((resolve) => {
    const out = { name, info: [], status: null, body: null, end: null };
    const srv = net.createServer((sock) => {
      sock.once('data', () => { sock.end(Buffer.from(bytes, 'latin1')); });
    });
    srv.listen(0, '127.0.0.1', () => {
      const port = srv.address().port;
      let done = false;
      const finish = (end) => {
        if (done) return;
        done = true; out.end = end; srv.close(); resolve(out);
      };
      const req = http.request({ host: '127.0.0.1', port, method, path: method === 'CONNECT' ? 'x:1' : '/', agent: false });
      req.on('information', (i) => out.info.push(i.statusCode));
      req.on('response', (res) => {
        out.status = res.statusCode;
        const chunks = [];
        res.on('data', (d) => chunks.push(d));
        res.on('end', () => { out.body = Buffer.concat(chunks).toString('latin1'); finish('end'); });
        res.on('error', (e) => finish('res error ' + e.code));
        res.on('aborted', () => finish('aborted'));
      });
      req.on('connect', (res, s, head) => { out.status = res.statusCode; s.destroy(); finish('connect head=' + JSON.stringify(head.toString('latin1'))); });
      req.on('upgrade', (res, s, head) => { out.status = res.statusCode; s.destroy(); finish('upgrade head=' + JSON.stringify(head.toString('latin1'))); });
      req.on('error', (e) => finish('error ' + e.code));
      req.end();
      setTimeout(() => finish('timeout'), 2000);
    });
  });
}

(async () => {
  console.log('Node.js ' + process.version + ', llhttp ' + process.versions.llhttp + '\n');
  console.log('| witness | method | 1xx seen | status | content read | how it ended |');
  console.log('| --- | --- | --- | --- | --- | --- |');
  for (const w of W) {
    const o = await run(w);
    console.log(`| ${o.name} | ${w[1]} | ${JSON.stringify(o.info)} | ${o.status} | ${o.body === null ? '-' : JSON.stringify(o.body)} | ${o.end} |`);
  }
})();
