(** * The QPACK static table (RFC 9204 Appendix A)

    GENERATED FILE.  Produced by [scripts/gen-qpack-static.py] from two
    independent transcriptions of RFC 9204 Appendix A (nghttp3 and
    ls-qpack), emitted only when they agree on all 99 entries; do not
    edit by hand.  Elsewhere the static table is a parameter [sget];
    [rfc_sget] is the RFC's. *)

From Stdlib Require Import List.
From FvHttp Require Import Bytes.
Import ListNotations.

Definition qpack_static : list (bytes * bytes) :=
  [
    (*  0 :authority: "" *) ([x3a; x61; x75; x74; x68; x6f; x72; x69; x74; x79], []);
    (*  1 :path: / *) ([x3a; x70; x61; x74; x68], [x2f]);
    (*  2 age: 0 *) ([x61; x67; x65], [x30]);
    (*  3 content-disposition: "" *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x64; x69; x73; x70; x6f; x73; x69; x74; x69; x6f; x6e], []);
    (*  4 content-length: 0 *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x6c; x65; x6e; x67; x74; x68], [x30]);
    (*  5 cookie: "" *) ([x63; x6f; x6f; x6b; x69; x65], []);
    (*  6 date: "" *) ([x64; x61; x74; x65], []);
    (*  7 etag: "" *) ([x65; x74; x61; x67], []);
    (*  8 if-modified-since: "" *) ([x69; x66; x2d; x6d; x6f; x64; x69; x66; x69; x65; x64; x2d; x73; x69; x6e; x63; x65], []);
    (*  9 if-none-match: "" *) ([x69; x66; x2d; x6e; x6f; x6e; x65; x2d; x6d; x61; x74; x63; x68], []);
    (* 10 last-modified: "" *) ([x6c; x61; x73; x74; x2d; x6d; x6f; x64; x69; x66; x69; x65; x64], []);
    (* 11 link: "" *) ([x6c; x69; x6e; x6b], []);
    (* 12 location: "" *) ([x6c; x6f; x63; x61; x74; x69; x6f; x6e], []);
    (* 13 referer: "" *) ([x72; x65; x66; x65; x72; x65; x72], []);
    (* 14 set-cookie: "" *) ([x73; x65; x74; x2d; x63; x6f; x6f; x6b; x69; x65], []);
    (* 15 :method: CONNECT *) ([x3a; x6d; x65; x74; x68; x6f; x64], [x43; x4f; x4e; x4e; x45; x43; x54]);
    (* 16 :method: DELETE *) ([x3a; x6d; x65; x74; x68; x6f; x64], [x44; x45; x4c; x45; x54; x45]);
    (* 17 :method: GET *) ([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54]);
    (* 18 :method: HEAD *) ([x3a; x6d; x65; x74; x68; x6f; x64], [x48; x45; x41; x44]);
    (* 19 :method: OPTIONS *) ([x3a; x6d; x65; x74; x68; x6f; x64], [x4f; x50; x54; x49; x4f; x4e; x53]);
    (* 20 :method: POST *) ([x3a; x6d; x65; x74; x68; x6f; x64], [x50; x4f; x53; x54]);
    (* 21 :method: PUT *) ([x3a; x6d; x65; x74; x68; x6f; x64], [x50; x55; x54]);
    (* 22 :scheme: http *) ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70]);
    (* 23 :scheme: https *) ([x3a; x73; x63; x68; x65; x6d; x65], [x68; x74; x74; x70; x73]);
    (* 24 :status: 103 *) ([x3a; x73; x74; x61; x74; x75; x73], [x31; x30; x33]);
    (* 25 :status: 200 *) ([x3a; x73; x74; x61; x74; x75; x73], [x32; x30; x30]);
    (* 26 :status: 304 *) ([x3a; x73; x74; x61; x74; x75; x73], [x33; x30; x34]);
    (* 27 :status: 404 *) ([x3a; x73; x74; x61; x74; x75; x73], [x34; x30; x34]);
    (* 28 :status: 503 *) ([x3a; x73; x74; x61; x74; x75; x73], [x35; x30; x33]);
    (* 29 accept: */* *) ([x61; x63; x63; x65; x70; x74], [x2a; x2f; x2a]);
    (* 30 accept: application/dns-message *) ([x61; x63; x63; x65; x70; x74], [x61; x70; x70; x6c; x69; x63; x61; x74; x69; x6f; x6e; x2f; x64; x6e; x73; x2d; x6d; x65; x73; x73; x61; x67; x65]);
    (* 31 accept-encoding: gzip, deflate, br *) ([x61; x63; x63; x65; x70; x74; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67], [x67; x7a; x69; x70; x2c; x20; x64; x65; x66; x6c; x61; x74; x65; x2c; x20; x62; x72]);
    (* 32 accept-ranges: bytes *) ([x61; x63; x63; x65; x70; x74; x2d; x72; x61; x6e; x67; x65; x73], [x62; x79; x74; x65; x73]);
    (* 33 access-control-allow-headers: cache-control *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x68; x65; x61; x64; x65; x72; x73], [x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c]);
    (* 34 access-control-allow-headers: content-type *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x68; x65; x61; x64; x65; x72; x73], [x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65]);
    (* 35 access-control-allow-origin: * *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x6f; x72; x69; x67; x69; x6e], [x2a]);
    (* 36 cache-control: max-age=0 *) ([x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c], [x6d; x61; x78; x2d; x61; x67; x65; x3d; x30]);
    (* 37 cache-control: max-age=2592000 *) ([x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c], [x6d; x61; x78; x2d; x61; x67; x65; x3d; x32; x35; x39; x32; x30; x30; x30]);
    (* 38 cache-control: max-age=604800 *) ([x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c], [x6d; x61; x78; x2d; x61; x67; x65; x3d; x36; x30; x34; x38; x30; x30]);
    (* 39 cache-control: no-cache *) ([x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c], [x6e; x6f; x2d; x63; x61; x63; x68; x65]);
    (* 40 cache-control: no-store *) ([x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c], [x6e; x6f; x2d; x73; x74; x6f; x72; x65]);
    (* 41 cache-control: public, max-age=31536000 *) ([x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c], [x70; x75; x62; x6c; x69; x63; x2c; x20; x6d; x61; x78; x2d; x61; x67; x65; x3d; x33; x31; x35; x33; x36; x30; x30; x30]);
    (* 42 content-encoding: br *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67], [x62; x72]);
    (* 43 content-encoding: gzip *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67], [x67; x7a; x69; x70]);
    (* 44 content-type: application/dns-message *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x61; x70; x70; x6c; x69; x63; x61; x74; x69; x6f; x6e; x2f; x64; x6e; x73; x2d; x6d; x65; x73; x73; x61; x67; x65]);
    (* 45 content-type: application/javascript *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x61; x70; x70; x6c; x69; x63; x61; x74; x69; x6f; x6e; x2f; x6a; x61; x76; x61; x73; x63; x72; x69; x70; x74]);
    (* 46 content-type: application/json *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x61; x70; x70; x6c; x69; x63; x61; x74; x69; x6f; x6e; x2f; x6a; x73; x6f; x6e]);
    (* 47 content-type: application/x-www-form-urlencoded *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x61; x70; x70; x6c; x69; x63; x61; x74; x69; x6f; x6e; x2f; x78; x2d; x77; x77; x77; x2d; x66; x6f; x72; x6d; x2d; x75; x72; x6c; x65; x6e; x63; x6f; x64; x65; x64]);
    (* 48 content-type: image/gif *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x69; x6d; x61; x67; x65; x2f; x67; x69; x66]);
    (* 49 content-type: image/jpeg *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x69; x6d; x61; x67; x65; x2f; x6a; x70; x65; x67]);
    (* 50 content-type: image/png *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x69; x6d; x61; x67; x65; x2f; x70; x6e; x67]);
    (* 51 content-type: text/css *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x74; x65; x78; x74; x2f; x63; x73; x73]);
    (* 52 content-type: text/html; charset=utf-8 *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x74; x65; x78; x74; x2f; x68; x74; x6d; x6c; x3b; x20; x63; x68; x61; x72; x73; x65; x74; x3d; x75; x74; x66; x2d; x38]);
    (* 53 content-type: text/plain *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x74; x65; x78; x74; x2f; x70; x6c; x61; x69; x6e]);
    (* 54 content-type: text/plain;charset=utf-8 *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65], [x74; x65; x78; x74; x2f; x70; x6c; x61; x69; x6e; x3b; x63; x68; x61; x72; x73; x65; x74; x3d; x75; x74; x66; x2d; x38]);
    (* 55 range: bytes=0- *) ([x72; x61; x6e; x67; x65], [x62; x79; x74; x65; x73; x3d; x30; x2d]);
    (* 56 strict-transport-security: max-age=31536000 *) ([x73; x74; x72; x69; x63; x74; x2d; x74; x72; x61; x6e; x73; x70; x6f; x72; x74; x2d; x73; x65; x63; x75; x72; x69; x74; x79], [x6d; x61; x78; x2d; x61; x67; x65; x3d; x33; x31; x35; x33; x36; x30; x30; x30]);
    (* 57 strict-transport-security: max-age=31536000; includesubdomains *) ([x73; x74; x72; x69; x63; x74; x2d; x74; x72; x61; x6e; x73; x70; x6f; x72; x74; x2d; x73; x65; x63; x75; x72; x69; x74; x79], [x6d; x61; x78; x2d; x61; x67; x65; x3d; x33; x31; x35; x33; x36; x30; x30; x30; x3b; x20; x69; x6e; x63; x6c; x75; x64; x65; x73; x75; x62; x64; x6f; x6d; x61; x69; x6e; x73]);
    (* 58 strict-transport-security: max-age=31536000; includesubdomains; preload *) ([x73; x74; x72; x69; x63; x74; x2d; x74; x72; x61; x6e; x73; x70; x6f; x72; x74; x2d; x73; x65; x63; x75; x72; x69; x74; x79], [x6d; x61; x78; x2d; x61; x67; x65; x3d; x33; x31; x35; x33; x36; x30; x30; x30; x3b; x20; x69; x6e; x63; x6c; x75; x64; x65; x73; x75; x62; x64; x6f; x6d; x61; x69; x6e; x73; x3b; x20; x70; x72; x65; x6c; x6f; x61; x64]);
    (* 59 vary: accept-encoding *) ([x76; x61; x72; x79], [x61; x63; x63; x65; x70; x74; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67]);
    (* 60 vary: origin *) ([x76; x61; x72; x79], [x6f; x72; x69; x67; x69; x6e]);
    (* 61 x-content-type-options: nosniff *) ([x78; x2d; x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65; x2d; x6f; x70; x74; x69; x6f; x6e; x73], [x6e; x6f; x73; x6e; x69; x66; x66]);
    (* 62 x-xss-protection: 1; mode=block *) ([x78; x2d; x78; x73; x73; x2d; x70; x72; x6f; x74; x65; x63; x74; x69; x6f; x6e], [x31; x3b; x20; x6d; x6f; x64; x65; x3d; x62; x6c; x6f; x63; x6b]);
    (* 63 :status: 100 *) ([x3a; x73; x74; x61; x74; x75; x73], [x31; x30; x30]);
    (* 64 :status: 204 *) ([x3a; x73; x74; x61; x74; x75; x73], [x32; x30; x34]);
    (* 65 :status: 206 *) ([x3a; x73; x74; x61; x74; x75; x73], [x32; x30; x36]);
    (* 66 :status: 302 *) ([x3a; x73; x74; x61; x74; x75; x73], [x33; x30; x32]);
    (* 67 :status: 400 *) ([x3a; x73; x74; x61; x74; x75; x73], [x34; x30; x30]);
    (* 68 :status: 403 *) ([x3a; x73; x74; x61; x74; x75; x73], [x34; x30; x33]);
    (* 69 :status: 421 *) ([x3a; x73; x74; x61; x74; x75; x73], [x34; x32; x31]);
    (* 70 :status: 425 *) ([x3a; x73; x74; x61; x74; x75; x73], [x34; x32; x35]);
    (* 71 :status: 500 *) ([x3a; x73; x74; x61; x74; x75; x73], [x35; x30; x30]);
    (* 72 accept-language: "" *) ([x61; x63; x63; x65; x70; x74; x2d; x6c; x61; x6e; x67; x75; x61; x67; x65], []);
    (* 73 access-control-allow-credentials: FALSE *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x63; x72; x65; x64; x65; x6e; x74; x69; x61; x6c; x73], [x46; x41; x4c; x53; x45]);
    (* 74 access-control-allow-credentials: TRUE *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x63; x72; x65; x64; x65; x6e; x74; x69; x61; x6c; x73], [x54; x52; x55; x45]);
    (* 75 access-control-allow-headers: * *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x68; x65; x61; x64; x65; x72; x73], [x2a]);
    (* 76 access-control-allow-methods: get *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x6d; x65; x74; x68; x6f; x64; x73], [x67; x65; x74]);
    (* 77 access-control-allow-methods: get, post, options *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x6d; x65; x74; x68; x6f; x64; x73], [x67; x65; x74; x2c; x20; x70; x6f; x73; x74; x2c; x20; x6f; x70; x74; x69; x6f; x6e; x73]);
    (* 78 access-control-allow-methods: options *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x61; x6c; x6c; x6f; x77; x2d; x6d; x65; x74; x68; x6f; x64; x73], [x6f; x70; x74; x69; x6f; x6e; x73]);
    (* 79 access-control-expose-headers: content-length *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x65; x78; x70; x6f; x73; x65; x2d; x68; x65; x61; x64; x65; x72; x73], [x63; x6f; x6e; x74; x65; x6e; x74; x2d; x6c; x65; x6e; x67; x74; x68]);
    (* 80 access-control-request-headers: content-type *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x72; x65; x71; x75; x65; x73; x74; x2d; x68; x65; x61; x64; x65; x72; x73], [x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65]);
    (* 81 access-control-request-method: get *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x72; x65; x71; x75; x65; x73; x74; x2d; x6d; x65; x74; x68; x6f; x64], [x67; x65; x74]);
    (* 82 access-control-request-method: post *) ([x61; x63; x63; x65; x73; x73; x2d; x63; x6f; x6e; x74; x72; x6f; x6c; x2d; x72; x65; x71; x75; x65; x73; x74; x2d; x6d; x65; x74; x68; x6f; x64], [x70; x6f; x73; x74]);
    (* 83 alt-svc: clear *) ([x61; x6c; x74; x2d; x73; x76; x63], [x63; x6c; x65; x61; x72]);
    (* 84 authorization: "" *) ([x61; x75; x74; x68; x6f; x72; x69; x7a; x61; x74; x69; x6f; x6e], []);
    (* 85 content-security-policy: script-src 'none'; object-src 'none'; base-uri 'none' *) ([x63; x6f; x6e; x74; x65; x6e; x74; x2d; x73; x65; x63; x75; x72; x69; x74; x79; x2d; x70; x6f; x6c; x69; x63; x79], [x73; x63; x72; x69; x70; x74; x2d; x73; x72; x63; x20; x27; x6e; x6f; x6e; x65; x27; x3b; x20; x6f; x62; x6a; x65; x63; x74; x2d; x73; x72; x63; x20; x27; x6e; x6f; x6e; x65; x27; x3b; x20; x62; x61; x73; x65; x2d; x75; x72; x69; x20; x27; x6e; x6f; x6e; x65; x27]);
    (* 86 early-data: 1 *) ([x65; x61; x72; x6c; x79; x2d; x64; x61; x74; x61], [x31]);
    (* 87 expect-ct: "" *) ([x65; x78; x70; x65; x63; x74; x2d; x63; x74], []);
    (* 88 forwarded: "" *) ([x66; x6f; x72; x77; x61; x72; x64; x65; x64], []);
    (* 89 if-range: "" *) ([x69; x66; x2d; x72; x61; x6e; x67; x65], []);
    (* 90 origin: "" *) ([x6f; x72; x69; x67; x69; x6e], []);
    (* 91 purpose: prefetch *) ([x70; x75; x72; x70; x6f; x73; x65], [x70; x72; x65; x66; x65; x74; x63; x68]);
    (* 92 server: "" *) ([x73; x65; x72; x76; x65; x72], []);
    (* 93 timing-allow-origin: * *) ([x74; x69; x6d; x69; x6e; x67; x2d; x61; x6c; x6c; x6f; x77; x2d; x6f; x72; x69; x67; x69; x6e], [x2a]);
    (* 94 upgrade-insecure-requests: 1 *) ([x75; x70; x67; x72; x61; x64; x65; x2d; x69; x6e; x73; x65; x63; x75; x72; x65; x2d; x72; x65; x71; x75; x65; x73; x74; x73], [x31]);
    (* 95 user-agent: "" *) ([x75; x73; x65; x72; x2d; x61; x67; x65; x6e; x74], []);
    (* 96 x-forwarded-for: "" *) ([x78; x2d; x66; x6f; x72; x77; x61; x72; x64; x65; x64; x2d; x66; x6f; x72], []);
    (* 97 x-frame-options: deny *) ([x78; x2d; x66; x72; x61; x6d; x65; x2d; x6f; x70; x74; x69; x6f; x6e; x73], [x64; x65; x6e; x79]);
    (* 98 x-frame-options: sameorigin *) ([x78; x2d; x66; x72; x61; x6d; x65; x2d; x6f; x70; x74; x69; x6f; x6e; x73], [x73; x61; x6d; x65; x6f; x72; x69; x67; x69; x6e])
  ].

Definition rfc_sget (i : nat) : option (bytes * bytes) := nth_error qpack_static i.

Lemma qpack_static_length : length qpack_static = 99.
Proof. reflexivity. Qed.
