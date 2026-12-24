(* Regression corpus for the extracted reference parser.
   Each case: profile, raw input, expected outcome summary. *)
open Http_spec

let explode s = List.init (String.length s) (String.get s)
let implode l = String.init (List.length l) (List.nth l)

let show_fields fs =
  String.concat ";" (List.map (fun (n, v) -> implode n ^ "=" ^ implode v) fs)

let show = function
  | OAccept (r, rest, close) ->
      let (maj, mn) = r.req_version in
      let maj = Z.to_int maj and mn = Z.to_int mn in
      Printf.sprintf "ACCEPT %s %s %d.%d [%s] body=%S tr=[%s] rest=%S close=%b"
        (implode r.req_method) (implode r.req_target) maj mn (show_fields r.req_fields)
        (implode r.req_body) (show_fields r.req_trailers) (implode rest) close
  | OReject s -> Printf.sprintf "REJECT %d" (Z.to_int s)
  | ONeedMore -> "MORE"

(* [bare_lf] and [unfold_obs_fold] set every position at once; a per-position
   argument overrides that position only. *)
let with_ ?(bare_lf=false) ?bare_lf_start ?bare_lf_fields ?bare_lf_trailer
    ?(skip_leading_empty=false) ?(lenient_request_line=false) ?(consume_ws_lines=false)
    ?(unfold_obs_fold=false) ?unfold_obs_fold_fields ?unfold_obs_fold_trailer
    ?(te_with_cl=false) ?(cl_duplicates=false) ?(te_in_http10=false)
    ?(other_codings=false) ?(bare_cr=false) ?bare_cr_start ?bare_cr_fields ?bare_cr_trailer
    ?bare_cr_chunk ?(nul_sp=false) ?nul_sp_fields ?nul_sp_trailer
    ?(ctl=false) ?ctl_fields ?ctl_trailer ?(userinfo_ok=false) ?(chunked_params=false) ?(ws_colon=false) ?(comp_params=false) () =
  let o d = function Some b -> b | None -> d in
  { bare_lf_start = o bare_lf bare_lf_start;
    bare_lf_fields = o bare_lf bare_lf_fields;
    bare_lf_trailer = o bare_lf bare_lf_trailer;
    skip_leading_empty; lenient_request_line; consume_ws_lines;
    unfold_obs_fold_fields = o unfold_obs_fold unfold_obs_fold_fields;
    unfold_obs_fold_trailer = o unfold_obs_fold unfold_obs_fold_trailer;
    te_with_cl; cl_duplicates; te_in_http10; other_codings;
    bare_cr_start = o bare_cr bare_cr_start;
    bare_cr_fields = o bare_cr bare_cr_fields;
    bare_cr_trailer = o bare_cr bare_cr_trailer;
    bare_cr_chunk = o bare_cr bare_cr_chunk;
    nul_sp_fields = o nul_sp nul_sp_fields;
    nul_sp_trailer = o nul_sp nul_sp_trailer;
    ctl_fields = o ctl ctl_fields;
    ctl_trailer = o ctl ctl_trailer; userinfo_ok; chunked_params; ws_colon; comp_params }

let s = strict
let l = lenient_req

let cases = [
  (* basic *)
  "get", s, "GET / HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "pipelined", s, "GET / HTTP/1.1\r\nHost: a\r\n\r\nGET /2 HTTP/1.1\r\n",
    "ACCEPT GET / 1.1 [Host=a] body=\"\" tr=[] rest=\"GET /2 HTTP/1.1\\r\\n\" close=false";
  "incomplete", s, "GET / HTTP/1.1\r\nHost: a\r\n", "MORE";
  "no-host-11", s, "GET / HTTP/1.1\r\n\r\n", "REJECT 400";
  "no-host-10", s, "GET / HTTP/1.0\r\n\r\n",
    "ACCEPT GET / 1.0 [] body=\"\" tr=[] rest=\"\" close=true";
  "two-hosts", s, "GET / HTTP/1.1\r\nHost: a\r\nhost: b\r\n\r\n", "REJECT 400";
  "version-2", s, "GET / HTTP/2.0\r\nHost: a\r\n\r\n", "REJECT 505";
  "ows-trim", s, "GET / HTTP/1.1\r\nHost: \t a \r\nX: \t b c \r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a;X=b c] body=\"\" tr=[] rest=\"\" close=false";
  (* Host value syntax: Host = uri-host [ ":" port ] (RFC 9110 §7.2, RFC 9112 §3.2) *)
  "host-inner-space", l, "GET / HTTP/1.1\r\nHost: a b\r\n\r\n", "REJECT 400";
  "host-port", s, "GET / HTTP/1.1\r\nHost: a.example:8080\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a.example:8080] body=\"\" tr=[] rest=\"\" close=false";
  "host-empty-port", s, "GET / HTTP/1.1\r\nHost: a:\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a:] body=\"\" tr=[] rest=\"\" close=false";
  "host-ipv6", s, "GET / HTTP/1.1\r\nHost: [::1]:80\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=[::1]:80] body=\"\" tr=[] rest=\"\" close=false";
  "host-empty-value", s, "GET / HTTP/1.1\r\nHost:\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=] body=\"\" tr=[] rest=\"\" close=false";
  "host-obs-text", l, "GET / HTTP/1.1\r\nHost: a\xae\r\n\r\n", "REJECT 400";
  "host-userinfo", l, "GET / HTTP/1.1\r\nHost: u@a\r\n\r\n", "REJECT 400";
  "host-two-ports", l, "GET / HTTP/1.1\r\nHost: a:1:2\r\n\r\n", "REJECT 400";
  "space-before-colon", l, "GET / HTTP/1.1\r\nHost : a\r\n\r\n", "REJECT 400";
  "space-before-colon-trailer", l,
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX : y\r\n\r\n", "REJECT 400";
  "connection-close", s, "GET / HTTP/1.1\r\nHost: a\r\nConnection: Close\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a;Connection=Close] body=\"\" tr=[] rest=\"\" close=true";
  (* Content-Length *)
  "cl", s, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nabcGET",
    "ACCEPT POST / 1.1 [Host=a;Content-Length=3] body=\"abc\" tr=[] rest=\"GET\" close=false";
  "cl-short", s, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nab", "MORE";
  "cl-bad", l, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: +3\r\n\r\nabc", "REJECT 400";
  "cl-differ", l, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\nabcd", "REJECT 400";
  "cl-dup-strict", s, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3, 3\r\n\r\nabc", "REJECT 400";
  "cl-dup-lenient", with_ ~cl_duplicates:true (), "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3, 3\r\n\r\nabc",
    "ACCEPT POST / 1.1 [Host=a;Content-Length=3, 3] body=\"abc\" tr=[] rest=\"\" close=false";
  (* V10: empty list elements are ignored (RFC 9110 §5.6.1.2); "3," is a
     list form, so only a profile that accepts list forms reads it *)
  "cl-trailing-comma", l, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3,\r\n\r\nabc",
    "ACCEPT POST / 1.1 [Host=a;Content-Length=3,] body=\"abc\" tr=[] rest=\"\" close=false";
  "cl-trailing-comma-strict", s, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3,\r\n\r\nabc", "REJECT 400";
  "cl-leading-comma", l, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: , 3\r\n\r\nabc",
    "ACCEPT POST / 1.1 [Host=a;Content-Length=, 3] body=\"abc\" tr=[] rest=\"\" close=false";
  "cl-only-commas", l, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: , ,\r\n\r\nabc", "REJECT 400";
  "cl-comma-mismatch", l, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3,,4\r\n\r\nabc", "REJECT 400";
  (* V11: CTL is never retained in Connection *)
  "conn-ctl", l, "GET / HTTP/1.1\r\nHost: a\r\nConnection: close\x01\r\n\r\n", "REJECT 400";
  "other-ctl", l, "GET / HTTP/1.1\r\nHost: a\r\nX-A: b\x01\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a;X-A=b\x01] body=\"\" tr=[] rest=\"\" close=false";
  "cl-huge", s, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 99999999999999999999999\r\n\r\nabc", "MORE";
  "chunk-size-huge", s, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n10000000000000003\r\nabc\r\n0\r\n\r\n", "MORE";
  "cl-empty", l, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: \r\n\r\n", "REJECT 400";
  (* chunked *)
  "chunked", s, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\nX",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=chunked] body=\"abc\" tr=[] rest=\"X\" close=false";
  "chunked-ext-trailer", s, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: Chunked\r\n\r\nA;x=\"y\"\r\n0123456789\r\n00;z\r\nT: 1\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=Chunked] body=\"0123456789\" tr=[T=1] rest=\"\" close=false";
  "chunked-bare-lf-size", l, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\nabc\r\n0\r\n\r\n", "REJECT 400";
  "chunked-bad-data-end", l, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabcd\r\n0\r\n\r\n", "REJECT 400";
  "chunked-not-final", l, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, gzip\r\n\r\n", "REJECT 400";
  "te-gzip-chunked-strict", s, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n", "REJECT 501";
  "te-cl-strict", s, "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", "REJECT 400";
  "te-cl-lenient", with_ ~te_with_cl:true (), "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\nGET",
    "ACCEPT POST / 1.1 [Host=a;Content-Length=4;Transfer-Encoding=chunked] body=\"\" tr=[] rest=\"GET\" close=true";
  "te-http10-strict", s, "POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", "REJECT 400";
  "chunk-size-space", l, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3 \r\nabc\r\n0\r\n\r\n", "REJECT 400";
  "chunk-ext-bws", s, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3 ; a = b\r\nabc\r\n0\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=chunked] body=\"abc\" tr=[] rest=\"\" close=false";
  "chunked-incomplete", s, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nab", "MORE";
  (* transfer-parameter with quoted-string (RFC 9112 §7, RFC 9110 §5.6.4) *)
  "te-param-quoted-comma", with_ ~other_codings:true ~comp_params:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip;q=\"a, b\", chunked\r\n\r\n0\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=gzip;q=\"a, b\", chunked] body=\"\" tr=[] rest=\"\" close=false";
  "te-param-quoted-strict", s,
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip;q=\"a, b\", chunked\r\n\r\n0\r\n\r\n",
    "REJECT 501";
  "te-param-quoted-escape", with_ ~other_codings:true ~comp_params:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip;q=\"x\\\",y\", chunked\r\n\r\n0\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=gzip;q=\"x\\\",y\", chunked] body=\"\" tr=[] rest=\"\" close=false";
  "te-param-unterminated", l,
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip;q=\"a, chunked\r\n\r\n0\r\n\r\n",
    "REJECT 400";
  "te-chunked-quoted-param", with_ ~chunked_params:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked;a=\"b,c\"\r\n\r\n0\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=chunked;a=\"b,c\"] body=\"\" tr=[] rest=\"\" close=false";
  (* parameters on chunked are a profile choice (RFC 9112 §7) *)
  "te-chunked-param-strict", s, "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked;a=b\r\n\r\n0\r\n\r\n", "REJECT 400";
  "te-chunked-param-ok", with_ ~chunked_params:true (), "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked;a=b\r\n\r\n0\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=chunked;a=b] body=\"\" tr=[] rest=\"\" close=false";
  (* parameters on a compression coding are a profile choice (RFC 9112 §7.2) *)
  "te-gzip-param-strict", with_ ~other_codings:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: GZip;a=b, chunked\r\n\r\n0\r\n\r\n", "REJECT 400";
  "te-xcompress-param-strict", with_ ~other_codings:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: x-compress ; a=b, chunked\r\n\r\n0\r\n\r\n", "REJECT 400";
  "te-gzip-param-ok", with_ ~other_codings:true ~comp_params:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip;a=b, chunked\r\n\r\n0\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=gzip;a=b, chunked] body=\"\" tr=[] rest=\"\" close=false";
  "te-other-param-strict", with_ ~other_codings:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: foo;a=b, chunked\r\n\r\n0\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=foo;a=b, chunked] body=\"\" tr=[] rest=\"\" close=false";
  (* request-target forms (RFC 9112 §3.2 over RFC 3986) *)
  "target-origin-query", s, "GET /a/b%20c?x=1&y=/z? HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT GET /a/b%20c?x=1&y=/z? 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "target-absolute", s, "GET http://a.example:8080/p?q HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT GET http://a.example:8080/p?q 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "target-userinfo-strict", s, "GET http://u:p@a.example/ HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "target-userinfo-ok", with_ ~userinfo_ok:true (), "GET http://u:p@a.example:8080/p?q HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT GET http://u:p@a.example:8080/p?q 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "target-empty-host", l, "GET http:///p HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "target-authority-get", l, "GET 192.0.2.1:443 HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "target-asterisk-get", l, "GET * HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "target-connect-no-port", l, "CONNECT a.example: HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "connect-cl-no-content", s, "CONNECT a:1 HTTP/1.1\r\nHost: a:1\r\nContent-Length: 1\r\n\r\nX",
    "ACCEPT CONNECT a:1 1.1 [Host=a:1;Content-Length=1] body=\"\" tr=[] rest=\"X\" close=false";
  "connect-te-no-content", l, "CONNECT a:1 HTTP/1.1\r\nHost: a:1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
    "ACCEPT CONNECT a:1 1.1 [Host=a:1;Transfer-Encoding=chunked] body=\"\" tr=[] rest=\"0\\r\\n\\r\\n\" close=false";
  "target-connect-origin", l, "CONNECT / HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  (* V13: a CONNECT target names a host *)
  "connect-empty-host", l, "CONNECT :80 HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "connect-port-0", s, "CONNECT a:0 HTTP/1.1\r\nHost: a:0\r\n\r\n", "REJECT 400";
  "connect-port-big", s, "CONNECT a:65536 HTTP/1.1\r\nHost: a:65536\r\n\r\n", "REJECT 400";
  "connect-port-max", s, "CONNECT a:65535 HTTP/1.1\r\nHost: a:65535\r\n\r\n",
    "ACCEPT CONNECT a:65535 1.1 [Host=a:65535] body=\"\" tr=[] rest=\"\" close=false";
  "connect-port-ipv6", s, "CONNECT [::1]:443 HTTP/1.1\r\nHost: [::1]:443\r\n\r\n",
    "ACCEPT CONNECT [::1]:443 1.1 [Host=[::1]:443] body=\"\" tr=[] rest=\"\" close=false";
  "connect-cl-invalid", s, "CONNECT a:1 HTTP/1.1\r\nHost: a:1\r\nContent-Length: abc\r\n\r\n", "REJECT 400";
  "connect-te-cl-strict", s, "CONNECT a:1 HTTP/1.1\r\nHost: a:1\r\nTransfer-Encoding: chunked\r\nContent-Length: 1\r\n\r\n", "REJECT 400";
  "connect-te-cl-lenient", l, "CONNECT a:1 HTTP/1.1\r\nHost: a:1\r\nTransfer-Encoding: chunked\r\nContent-Length: 1\r\n\r\nX",
    "ACCEPT CONNECT a:1 1.1 [Host=a:1;Transfer-Encoding=chunked;Content-Length=1] body=\"\" tr=[] rest=\"X\" close=true";
  "connect-te-not-chunked", l, "CONNECT a:1 HTTP/1.1\r\nHost: a:1\r\nTransfer-Encoding: gzip\r\n\r\n", "REJECT 400";
  "target-other-scheme", s, "GET ftp://x/ HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT GET ftp://x/ 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "target-absolute-ipv6", s, "GET http://[2001:db8::1]:80/ HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT GET http://[2001:db8::1]:80/ 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "target-authority", s, "CONNECT a.example:443 HTTP/1.1\r\nHost: a.example:443\r\n\r\n",
    "ACCEPT CONNECT a.example:443 1.1 [Host=a.example:443] body=\"\" tr=[] rest=\"\" close=false";
  "target-authority-ipv4", s, "CONNECT 192.0.2.1:443 HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT CONNECT 192.0.2.1:443 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "target-asterisk", s, "OPTIONS * HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT OPTIONS * 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "target-bare-digit", l, "GET 1 HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "target-bare-word", l, "GET a HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "target-fragment", l, "GET /a#f HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "target-bad-pct", l, "GET /%zz HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "target-bad-ipv6", l, "GET http://[2001:db8:::1]/ HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "target-backslash", l, "GET /a\\b HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  (* line endings and leniencies *)
  "bare-lf-strict", s, "GET / HTTP/1.1\nHost: a\n\n", "REJECT 400";
  "bare-lf-lenient", with_ ~bare_lf:true (), "GET / HTTP/1.1\nHost: a\r\n\n",
    "ACCEPT GET / 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  (* per-position decision points: nginx accepts a bare LF in the request line
     and the field section but not at the end of a trailer section *)
  "bare-lf-nginx-head", with_ ~bare_lf_start:true ~bare_lf_fields:true (),
    "GET / HTTP/1.1\nHost: a\n\n",
    "ACCEPT GET / 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "bare-lf-nginx-trailer", with_ ~bare_lf_start:true ~bare_lf_fields:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\n",
    "REJECT 400";
  "bare-lf-trailer-on", with_ ~bare_lf:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=chunked] body=\"\" tr=[] rest=\"\" close=false";
  "obs-fold-trailer-only", with_ ~unfold_obs_fold_trailer:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nT: b\r\n c\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Transfer-Encoding=chunked] body=\"\" tr=[T=b c] rest=\"\" close=false";
  "obs-fold-fields-not-trailer", with_ ~unfold_obs_fold_fields:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nT: b\r\n c\r\n\r\n",
    "REJECT 400";
  "leading-crlf-strict", s, "\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "leading-crlf-lenient", with_ ~skip_leading_empty:true (), "\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "reqline-strict", s, "GET  / HTTP/1.1\r\nHost: a\r\n\r\n", "REJECT 400";
  "reqline-lenient", with_ ~lenient_request_line:true (), " GET\t/  HTTP/1.1 \r\nHost: a\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "ws-line-strict", s, "GET / HTTP/1.1\r\n X: y\r\nHost: a\r\n\r\n", "REJECT 400";
  "ws-line-lenient", with_ ~consume_ws_lines:true (), "GET / HTTP/1.1\r\n X: y\r\nHost: a\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a] body=\"\" tr=[] rest=\"\" close=false";
  "obs-fold-strict", s, "GET / HTTP/1.1\r\nHost: a\r\nX: b\r\n  c\r\n\r\n", "REJECT 400";
  "obs-fold-lenient", with_ ~unfold_obs_fold:true (), "GET / HTTP/1.1\r\nHost: a\r\nX: b \r\n  c\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a;X=b c] body=\"\" tr=[] rest=\"\" close=false";
  "obs-fold-cl", with_ ~unfold_obs_fold:true (), "POST / HTTP/1.1\r\nHost: a\r\nContent-Length:\r\n 2\r\n\r\nabc",
    "ACCEPT POST / 1.1 [Host=a;Content-Length=2] body=\"ab\" tr=[] rest=\"c\" close=false";
  (* bare CR, NUL and CTL in field values (RFC 9112 §2.2, RFC 9110 §5.5) *)
  "bare-cr-strict", s, "GET / HTTP/1.1\r\nHost: a\r\nX: b\rc\r\n\r\n", "REJECT 400";
  "bare-cr-sp", with_ ~bare_cr:true (), "GET / HTTP/1.1\r\nHost: a\r\nX: b\rc\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a;X=b c] body=\"\" tr=[] rest=\"\" close=false";
  "nul-strict", s, "GET / HTTP/1.1\r\nHost: a\r\nX: b\000c\r\n\r\n", "REJECT 400";
  "nul-sp", with_ ~nul_sp:true (), "GET / HTTP/1.1\r\nHost: a\r\nX: b\000c\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a;X=b c] body=\"\" tr=[] rest=\"\" close=false";
  "ctl-strict", s, "GET / HTTP/1.1\r\nHost: a\r\nX: b\001c\r\n\r\n", "REJECT 400";
  "ctl-kept", with_ ~ctl:true (), "GET / HTTP/1.1\r\nHost: a\r\nX: b\001c\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a;X=b\001c] body=\"\" tr=[] rest=\"\" close=false";
  "ctl-fields-not-trailer", with_ ~ctl_fields:true (),
    "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nT: b\001\r\n\r\n",
    "REJECT 400";
]

(* Responses (RFC 9112 §4, §6.3): request method, connection closed after
   the input?, profile, raw input, expected outcome summary. *)
let show_conn = function CKeep -> "keep" | CClose -> "close" | CTunnel -> "tunnel"

let show_resp = function
  | RAccept (r, rest, c) ->
      let (maj, mn) = r.rsp_version in
      Printf.sprintf "ACCEPT %d.%d %d %S [%s] body=%S tr=[%s] rest=%S %s"
        (Z.to_int maj) (Z.to_int mn) (Z.to_int r.rsp_status) (implode r.rsp_reason)
        (show_fields r.rsp_fields) (implode r.rsp_body) (show_fields r.rsp_trailers)
        (implode rest) (show_conn c)
  | RReject -> "REJECT"
  | RNeedMore -> "MORE"

let rs = rstrict
let rl = rlenient
let rsl = { rp_base = strict; lenient_status_line = true }

let resp_cases = [
  "resp-cl", "GET", false, rs, "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhiX",
    "ACCEPT 1.1 200 \"OK\" [Content-Length=2] body=\"hi\" tr=[] rest=\"X\" keep";
  "resp-empty-reason", "GET", false, rs, "HTTP/1.1 204 \r\n\r\nX",
    "ACCEPT 1.1 204 \"\" [] body=\"\" tr=[] rest=\"X\" keep";
  "resp-no-second-sp", "GET", false, rs, "HTTP/1.1 204\r\n\r\n", "REJECT";
  "resp-chunked", "GET", false, rs,
    "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi\r\n0\r\n\r\n",
    "ACCEPT 1.1 200 \"OK\" [Transfer-Encoding=chunked] body=\"hi\" tr=[] rest=\"\" keep";
  "resp-head-ignores-cl", "HEAD", false, rs, "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nX",
    "ACCEPT 1.1 200 \"OK\" [Content-Length=5] body=\"\" tr=[] rest=\"X\" keep";
  "resp-304-ignores-te", "GET", false, rs, "HTTP/1.1 304 Not Modified\r\nTransfer-Encoding: chunked\r\n\r\n",
    "ACCEPT 1.1 304 \"Not Modified\" [Transfer-Encoding=chunked] body=\"\" tr=[] rest=\"\" keep";
  "resp-100", "GET", false, rs, "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\n",
    "ACCEPT 1.1 100 \"Continue\" [] body=\"\" tr=[] rest=\"HTTP/1.1 200 OK\\r\\n\" keep";
  "resp-connect-2xx", "CONNECT", false, rs, "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc",
    "ACCEPT 1.1 200 \"OK\" [Content-Length=3] body=\"\" tr=[] rest=\"abc\" tunnel";
  "resp-101", "GET", false, rs, "HTTP/1.1 101 Switching Protocols\r\nUpgrade: x\r\n\r\nzz",
    "ACCEPT 1.1 101 \"Switching Protocols\" [Upgrade=x] body=\"\" tr=[] rest=\"zz\" tunnel";
  "resp-eof-open", "GET", false, rs, "HTTP/1.1 200 OK\r\n\r\nabc", "MORE";
  "resp-eof-closed", "GET", true, rs, "HTTP/1.1 200 OK\r\n\r\nabc",
    "ACCEPT 1.1 200 \"OK\" [] body=\"abc\" tr=[] rest=\"\" close";
  "resp-te-gzip-closed", "GET", true, rs, "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nabc",
    "ACCEPT 1.1 200 \"OK\" [Transfer-Encoding=gzip] body=\"abc\" tr=[] rest=\"\" close";
  "resp-cl-short-closed", "GET", true, rs, "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nab", "REJECT";
  "resp-cl-short-open", "GET", false, rs, "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nab", "MORE";
  "resp-close-field", "GET", false, rs, "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 0\r\n\r\n",
    "ACCEPT 1.1 200 \"OK\" [Connection=close;Content-Length=0] body=\"\" tr=[] rest=\"\" close";
  "resp-http10", "GET", false, rs, "HTTP/1.0 200 OK\r\nContent-Length: 0\r\n\r\n",
    "ACCEPT 1.0 200 \"OK\" [Content-Length=0] body=\"\" tr=[] rest=\"\" close";
  "resp-te-cl-strict", "GET", false, rs,
    "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 3\r\n\r\n0\r\n\r\n", "REJECT";
  "resp-te-cl-lenient", "GET", false, rl,
    "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 3\r\n\r\n0\r\n\r\n",
    "ACCEPT 1.1 200 \"OK\" [Transfer-Encoding=chunked;Content-Length=3] body=\"\" tr=[] rest=\"\" close";
  "resp-http2", "GET", false, rs, "HTTP/2.0 200 OK\r\n\r\n", "REJECT";
  "resp-bad-status", "GET", false, rs, "HTTP/1.1 2000 OK\r\n\r\n", "REJECT";
  (* word-boundary parsing of the status-line (RFC 9112 §4) *)
  "resp-ws-strict", "GET", false, rs, "HTTP/1.1  200\tOK \r\nContent-Length: 0\r\n\r\n", "REJECT";
  "resp-ws-lenient", "GET", false, rsl, "HTTP/1.1  200\tOK \r\nContent-Length: 0\r\n\r\n",
    "ACCEPT 1.1 200 \"OK\" [Content-Length=0] body=\"\" tr=[] rest=\"\" keep";
  "resp-no-sp-lenient", "GET", false, rsl, "HTTP/1.1 204\r\n\r\n",
    "ACCEPT 1.1 204 \"\" [] body=\"\" tr=[] rest=\"\" keep";
  "resp-glued-reason", "GET", false, rl, "HTTP/1.1 200OK\r\n\r\n", "REJECT";
  "resp-reason-trimmed", "GET", false, rs, "HTTP/1.1 200  OK \r\nContent-Length: 0\r\n\r\n",
    "ACCEPT 1.1 200 \"OK\" [Content-Length=0] body=\"\" tr=[] rest=\"\" keep";
  (* whitespace before a field colon (RFC 9112 §5.1): removed by a proxy *)
  "resp-ws-colon-strict", "GET", false, rs, "HTTP/1.1 200 OK\r\nContent-Length : 2\r\n\r\nhi", "REJECT";
  "resp-ws-colon-lenient", "GET", false, rl, "HTTP/1.1 200 OK\r\nContent-Length \t: 2\r\n\r\nhiX",
    "ACCEPT 1.1 200 \"OK\" [Content-Length=2] body=\"hi\" tr=[] rest=\"X\" keep";
]

(* Exchanges: interim 1xx responses, then a final one (RFC 9110 §15.2). *)
let show_exchange = function
  | Ok ((rs, c), rest) ->
      Printf.sprintf "OK [%s] rest=%S %s"
        (String.concat ";" (List.map (fun r -> string_of_int (Z.to_int r.rsp_status)) rs))
        (implode rest) (show_conn c)
  | Err _ -> "REJECT"
  | More | OutOfFuel -> "MORE"

(* A method written "GET+U" stands for a request that offered Upgrade. *)
let method_up m = match String.index_opt m '+' with
  | Some i -> (explode (String.sub m 0 i), true)
  | None -> (explode m, false)

let exchange_cases = [
  "xchg-final", "GET", false, rs, "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\nX", "OK [200] rest=\"X\" keep";
  "xchg-100-200", "POST", false, rs,
    "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\nLink: </a>\r\n\r\nHTTP/1.1 201 Created\r\nContent-Length: 1\r\n\r\nzY",
    "OK [100;103;201] rest=\"Y\" keep";
  "xchg-100-pending", "POST", false, rs, "HTTP/1.1 100 Continue\r\n\r\n", "MORE";
  "xchg-101", "GET+U", false, rs, "HTTP/1.1 101 Switching Protocols\r\n\r\nHTTP/1.1 200 OK\r\n\r\n",
    "OK [101] rest=\"HTTP/1.1 200 OK\\r\\n\\r\\n\" tunnel";
  (* RFC 9110 §15.2: an unexpected 101 (no Upgrade offered) is ignored *)
  "xchg-101-unexpected", "GET", false, rs, "HTTP/1.1 101 OK\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhiX",
    "OK [101;200] rest=\"X\" keep";
  "xchg-bad-after-100", "GET", false, rs, "HTTP/1.1 100 Continue\r\n\r\nHTTP/9 200\r\n\r\n", "REJECT";
]

(* Response streams for a list of outstanding requests (RFC 9112 §9.2). *)
let show_rstream (xs, st) =
  let one rs = String.concat "," (List.map (fun r -> string_of_int (Z.to_int r.rsp_status)) rs) in
  Printf.sprintf "[%s] %s" (String.concat ";" (List.map one xs))
    (match st with
     | RSExtra r -> Printf.sprintf "extra=%S" (implode r)
     | RSClose r -> Printf.sprintf "close=%S" (implode r)
     | RSTunnel r -> Printf.sprintf "tunnel=%S" (implode r)
     | RSReject -> "reject"
     | RSWait -> "wait")

let ok0 = "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"
let rstream_cases = [
  "rs-two", ["GET"; "HEAD"], false, rs, ok0 ^ "HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\n",
    "[200;200] extra=\"\"";
  "rs-extra", ["GET"], false, rs, ok0 ^ ok0, "[200] extra=\"HTTP/1.1 200 OK\\r\\nContent-Length: 0\\r\\n\\r\\n\"";
  "rs-close", ["GET"; "GET"], false, rs, "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 0\r\n\r\n" ^ ok0,
    "[200] close=\"HTTP/1.1 200 OK\\r\\nContent-Length: 0\\r\\n\\r\\n\"";
  "rs-interim", ["POST"; "GET"], false, rs, "HTTP/1.1 100 Continue\r\n\r\n" ^ ok0 ^ ok0, "[100,200;200] extra=\"\"";
  "rs-wait", ["GET"; "GET"], false, rs, ok0, "[200] wait";
  (* RFC 9112 §9.2: CRLF between responses is discarded *)
  "rs-crlf-before", ["GET"], false, rs, "\r\n" ^ ok0, "[200] extra=\"\"";
  "rs-crlf-between", ["GET"; "GET"], false, rs, ok0 ^ "\r\n\r\n" ^ ok0, "[200;200] extra=\"\"";
  "rs-101-upgrade", ["GET+U"], false, rs, "HTTP/1.1 101 OK\r\n\r\nhi", "[101] tunnel=\"hi\"";
]

(* Forwarding (RFC 9110 §7.6): the front end parses with [front], forwards,
   and the strict back end parses the forwarded bytes followed by "NEXT". *)
let forward_cases = [
  "fwd-chunked", l,
    "POST / HTTP/1.1\r\nHost: a\r\nConnection: x-hop\r\nX-Hop: 1\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n",
    "ACCEPT POST / 1.1 [Host=a;Via=1.1 p;Content-Length=3] body=\"abc\" tr=[] rest=\"NEXT\" close=false";
  "fwd-get-10", with_ ~te_in_http10:true (), "GET /x HTTP/1.0\r\nHost: a\r\nKeep-Alive: 5\r\n\r\n",
    "ACCEPT GET /x 1.1 [Host=a;Via=1.0 p] body=\"\" tr=[] rest=\"NEXT\" close=false";
  "fwd-ctl-refused", with_ ~ctl:true (), "GET / HTTP/1.1\r\nHost: a\r\nX: b\001c\r\n\r\n", "NOT FORWARDED";
]

let () =
  let fails = ref 0 in
  List.iter (fun (name, front, input, expected) ->
      let got = match spec front (explode input) with
        | OAccept (r, _, _) ->
            let f = fwd (explode "p") r in
            if ser_ok f then show (spec strict (ser f @ explode "NEXT")) else "NOT FORWARDED"
        | o -> "FRONT " ^ show o in
      if got <> expected then begin
        incr fails;
        Printf.printf "FAIL %s\n  expected: %s\n  got:      %s\n" name expected got
      end) forward_cases;
  Printf.printf "%d/%d forwarding cases passed\n" (List.length forward_cases - !fails) (List.length forward_cases);
  if !fails > 0 then exit 1

let origin_cases = [
  "OPTIONS", "http://a", "*"; "OPTIONS", "http://a:80?x", "/?x"; "GET", "http://a", "/";
  "GET", "HTTP://a?x", "/?x"; "GET", "http://a/p?q", "/p?q"; "OPTIONS", "http://a/", "/";
]

let () =
  let fails = ref 0 in
  List.iter (fun (m, t, expected) ->
      let got = implode (origin_target (explode m) (explode t)) in
      if got <> expected then begin
        incr fails; Printf.printf "FAIL origin %s %s: expected %s got %s\n" m t expected got end) origin_cases;
  let r = { rsp_version = (Z.one, Z.one); rsp_status = Z.of_int 200; rsp_reason = explode "OK";
            rsp_fields = []; rsp_body = explode "hi"; rsp_trailers = [] } in
  let m = explode "GET" in
  let show_c minor =
    match rfwd_client (Z.of_int minor) (explode "p") m r with
    | Some f when rser_ok m f -> show_resp (spec_resp rlenient false m (rser f))
    | _ -> "NOT FORWARDED" in
  let c10 = show_c 0 and c11 = show_c 1 in
  let e10 = "ACCEPT 1.1 200 \"OK\" [Via=1.1 p;Content-Length=2;Connection=close] body=\"hi\" tr=[] rest=\"\" close" in
  let e11 = "ACCEPT 1.1 200 \"OK\" [Via=1.1 p;Content-Length=2] body=\"hi\" tr=[] rest=\"\" keep" in
  if c10 <> e10 then (incr fails; Printf.printf "FAIL rfwd-client-10: %s\n" c10);
  if c11 <> e11 then (incr fails; Printf.printf "FAIL rfwd-client-11: %s\n" c11);
  (match rfwd_client Z.zero (explode "p") m { r with rsp_status = Z.of_int 103; rsp_body = [] } with
   | None -> () | Some _ -> (incr fails; print_endline "FAIL rfwd-client-10-1xx"));
  let r101 = { r with rsp_status = Z.of_int 101; rsp_reason = explode "Switching Protocols";
                      rsp_fields = [explode "Connection", explode "upgrade"; explode "Upgrade", explode "websocket"];
                      rsp_body = [] } in
  let f = rfwd_up (explode "p") m r101 in
  let cu = if rser_ok m f then show_resp (spec_resp rlenient false m (rser f @ explode "WS")) else "NOT FORWARDED" in
  let eu = "ACCEPT 1.1 101 \"Switching Protocols\" [Via=1.1 p;Upgrade=websocket;Connection=upgrade] body=\"\" tr=[] rest=\"WS\" tunnel" in
  if cu <> eu then (incr fails; Printf.printf "FAIL rfwd-up-101: %s\n" cu);
  let n = List.length origin_cases + 4 in
  Printf.printf "%d/%d last-hop cases passed\n" (n - !fails) n;
  if !fails > 0 then exit 1

let () =
  let fails = ref 0 and n = ref 0 in
  let check name got expected =
    incr n; if got <> expected then (incr fails; Printf.printf "FAIL %s: got %s expected %s\n" name got expected) in
  let d s = match http_date (Z.of_int 2026) (explode s) with Some t -> Z.to_string t | None -> "none" in
  check "date-imf" (d "Sun, 06 Nov 1994 08:49:37 GMT") "62951330977";
  check "date-rfc850" (d "Sunday, 06-Nov-94 08:49:37 GMT") "62951330977";
  check "date-asctime" (d "Sun Nov  6 08:49:37 1994") "62951330977";
  check "date-pre-1970" (d "Sun, 01 Jan 1950 00:00:00 GMT") (Z.to_string (Z.sub (Z.of_string "62167219200") (Z.of_string "631152000")));
  check "date-rfc850-future" (d "Thursday, 01-Jan-70 00:00:00 GMT") (Z.to_string (Z.of_string "65322979200"));
  check "date-trailing-sp" (d "Sun, 06 Nov 1994 08:49:37 GMT ") "none";
  check "date-feb-31" (d "Sun, 31 Feb 1994 08:49:37 GMT") "none";
  check "date-leap" (d "Thu, 29 Feb 2024 00:00:00 GMT") "63876384000";
  let tags vs = match etag_list (List.map explode vs) with
    | None -> "invalid" | Some None -> "*"
    | Some (Some l) -> String.concat ";" (List.map (fun e -> (if e.weak then "W/" else "") ^ implode e.opaque) l) in
  check "etag-list" (tags ["\"a\", W/\"b\""]) "a;W/b";
  check "etag-star" (tags ["*"]) "*";
  check "etag-comma-inside" (tags ["\"a,b\", \"c\""]) "a,b;c";
  check "etag-backslash" (tags ["\"a\\\", \"c\""]) "a\\;c";
  check "etag-two-lines" (tags ["\"a\""; "\"b\""]) "a;b";
  check "etag-empty-elems" (tags [", \"a\" ,, "]) "a";
  check "etag-unquoted" (tags ["a"]) "invalid";
  let rep = { r_exists = true; r_etag = Some { weak = false; opaque = explode "x" }; r_lm = Some (Z.of_string "62951330977"); r_lm_strong = true } in
  let pre_of base_ok rep m fields = match precondition true base_ok (Z.of_int 2026) (explode m)
                             (List.map (fun (a, b) -> (explode a, explode b)) fields) rep with
    | PProceed b -> if b then "proceed+range" else "proceed" | PNotModified -> "304" | PFailed -> "412" in
  let pre = pre_of true rep in
  let date = "Sun, 06 Nov 1994 08:49:37 GMT" and earlier = "Sat, 05 Nov 1994 08:49:37 GMT" in
  check "inm-match-get" (pre "GET" ["If-None-Match", "\"x\""]) "304";
  check "inm-weak-match" (pre "GET" ["If-None-Match", "W/\"x\""]) "304";
  check "inm-match-post" (pre "POST" ["If-None-Match", "\"x\""]) "412";
  check "inm-star-put" (pre "PUT" ["If-None-Match", "*"]) "412";
  check "im-weak-fails" (pre "PUT" ["If-Match", "W/\"x\""]) "412";
  check "im-strong-ok" (pre "PUT" ["If-Match", "\"x\""]) "proceed";
  check "ims-same-date" (pre "GET" ["If-Modified-Since", date]) "304";
  check "ims-earlier" (pre "GET" ["If-Modified-Since", earlier]) "proceed";
  check "ims-ignored-with-inm" (pre "GET" ["If-None-Match", "\"y\""; "If-Modified-Since", date]) "proceed";
  check "ims-ignored-with-invalid-inm" (pre "GET" ["If-None-Match", "x"; "If-Modified-Since", date]) "proceed";
  let ird = ["Range", "bytes=0-1"; "If-Range", date] in
  check "ir-strong-date" (pre "GET" ird) "proceed+range";
  check "ir-weak-date" (pre_of true { rep with r_lm_strong = false } "GET" ird) "proceed";
  check "range-not-on-404" (pre_of false rep "GET" ["Range", "bytes=0-1"]) "proceed";
  check "ims-ignored-post" (pre "POST" ["If-Modified-Since", date]) "proceed";
  check "ims-invalid-ignored" (pre "GET" ["If-Modified-Since", "yesterday"]) "proceed";
  check "ius-earlier-fails" (pre "PUT" ["If-Unmodified-Since", earlier]) "412";
  check "ius-ignored-with-im" (pre "PUT" ["If-Match", "\"x\""; "If-Unmodified-Since", earlier]) "proceed";
  check "if-range-match" (pre "GET" ["Range", "bytes=0-1"; "If-Range", "\"x\""]) "proceed+range";
  check "if-range-miss" (pre "GET" ["Range", "bytes=0-1"; "If-Range", "\"y\""]) "proceed";
  check "if-range-weak" (pre "GET" ["Range", "bytes=0-1"; "If-Range", "W/\"x\""]) "proceed";
  check "if-range-date" (pre "GET" ["Range", "bytes=0-1"; "If-Range", date]) "proceed+range";
  check "options-ignored" (pre "OPTIONS" ["If-Match", "\"y\""]) "proceed";
  Printf.printf "%d/%d conditional cases passed\n" (!n - !fails) !n;
  if !fails > 0 then exit 1

let () =
  let fails = ref 0 and n = ref 0 in
  let check name got expected =
    incr n; if got <> expected then (incr fails; Printf.printf "FAIL %s: got %s expected %s\n" name got expected) in
  let rep = explode "0123456789" in
  let dec m vals = match range_decision true true (explode m) (List.map explode vals) (Z.of_int 10) with
    | RFull -> "200" | RUnsatisfiable -> "416"
    | RPartial rs -> "206 " ^ String.concat "," (List.map (fun (a, z) ->
        Printf.sprintf "%s-%s:%s" (Z.to_string a) (Z.to_string z) (implode (partial_body rep (a, z)))) rs) in
  check "range-int" (dec "GET" ["bytes=2-4"]) "206 2-4:234";
  check "range-open" (dec "GET" ["bytes=7-"]) "206 7-9:789";
  check "range-suffix" (dec "GET" ["bytes=-3"]) "206 7-9:789";
  check "range-suffix-long" (dec "GET" ["bytes=-30"]) "206 0-9:0123456789";
  check "range-clamp" (dec "GET" ["bytes=8-100"]) "206 8-9:89";
  check "range-multi-order" (dec "GET" ["bytes=5-6, 0-1"]) "206 5-6:56,0-1:01";
  check "range-skip-unsat" (dec "GET" ["bytes=20-30, 1-1"]) "206 1-1:1";
  check "range-unsat" (dec "GET" ["bytes=10-20"]) "416";
  check "range-unit-case" (dec "GET" ["Bytes=0-0"]) "206 0-0:0";
  check "range-other-unit" (dec "GET" ["items=0-1"]) "200";
  check "range-invalid" (dec "GET" ["bytes=4-2"]) "200";
  check "range-not-get" (dec "HEAD" ["bytes=0-1"]) "200";
  check "range-huge" (dec "GET" ["bytes=99999999999999999999999-"]) "416";
  check "range-empty-elem" (dec "GET" ["bytes=,0-1,"]) "206 0-1:01";
  let cr c = implode (content_range c) in
  check "cr-sat" (cr (CRSat (Z.of_int 2, Z.of_int 4, Z.of_int 10))) "bytes 2-4/10";
  check "cr-unsat" (cr (CRUnsat (Z.of_int 10))) "bytes */10";
  let pcr s = match parse_content_range (explode s) with
    | Some (CRSat (a, z, l)) -> Printf.sprintf "%s-%s/%s" (Z.to_string a) (Z.to_string z) (Z.to_string l)
    | Some (CRUnsat l) -> "*/" ^ Z.to_string l | Some (CRSatU (a, b)) -> Printf.sprintf "%s-%s/*" (Z.to_string a) (Z.to_string b) | None -> "invalid" in
  check "pcr-sat" (pcr "bytes 0-499/1234") "0-499/1234";
  check "pcr-unsat" (pcr "bytes */1234") "*/1234";
  check "pcr-bad" (pcr "bytes 0-499") "invalid";
  check "pcr-reversed" (pcr "bytes 9-6/30") "invalid";
  check "pcr-past-length" (pcr "bytes 0-9/9") "invalid";
  check "pcr-unit-case" (pcr "ByTeS 0-2/9") "0-2/9";
  check "pcr-unknown-length" (pcr "bytes 1-2/*") "1-2/*";
  check "pcr-unknown-reversed" (pcr "bytes 2-1/*") "invalid";
  Printf.printf "%d/%d range cases passed\n" (!n - !fails) !n;
  if !fails > 0 then exit 1

let () =
  let fails = ref 0 and n = ref 0 in
  let check name got expected =
    incr n; if got <> expected then (incr fails; Printf.printf "FAIL %s: got %s expected %s\n" name got expected) in
  let z = Z.of_int and fl l = List.map (fun (a, b) -> (explode a, explode b)) l in
  let t0 = Z.of_string "62951330977" and date = "Sun, 06 Nov 1994 08:49:37 GMT" in
  let cfg ?(shared = false) ?(disc = false) ?(clock = true) ?(qual = false) ?(ci = false) ?mu () =
    { k_shared = shared; k_clock = clock; k_disconnected = disc; k_serve_stale = false;
      k_year = z 2026; k_heur = z 77; k_range = false;
      k_qualified = qual; k_date_ci = ci; k_mu = Option.map (List.map z) mu } in
  let st ?(m = "GET") ?(req = []) ?(status = 200) resp =
    { s_uri = explode "http://a/x"; s_req_method = explode m; s_req = fl req; s_status = z status; s_resp = fl (("Date", date) :: resp);
      s_req_time = t0; s_resp_time = t0 } in
  let use ?(u = "http://a/x") c dt m q s = match reuse c (Z.add t0 (z dt)) (explode u) (explode m) (fl q) s with
    | CServe -> "serve" | CValidate -> "validate" | CForward -> "forward" | CGateway -> "504" in
  let ma = st ["Cache-Control", "max-age=60"] in
  check "reuse-fresh" (use (cfg ()) 10 "GET" [] ma) "serve";
  check "reuse-head-from-get" (use (cfg ()) 10 "HEAD" [] ma) "serve";
  check "reuse-stale" (use (cfg ()) 100 "GET" [] ma) "validate";
  check "reuse-stale-disconnected" (use (cfg ~disc:true ()) 100 "GET" [] ma) "serve";
  check "reuse-must-revalidate-disconnected"
    (use (cfg ~disc:true ()) 100 "GET" [] (st ["Cache-Control", "max-age=60, must-revalidate"])) "504";
  check "reuse-max-stale" (use (cfg ()) 100 "GET" ["Cache-Control", "max-stale"] ma) "serve";
  check "reuse-max-stale-short" (use (cfg ()) 100 "GET" ["Cache-Control", "max-stale=10"] ma) "validate";
  check "reuse-max-stale-enough" (use (cfg ()) 100 "GET" ["Cache-Control", "max-stale=40"] ma) "serve";
  check "reuse-req-max-age" (use (cfg ()) 10 "GET" ["Cache-Control", "max-age=5"] ma) "validate";
  check "reuse-min-fresh" (use (cfg ()) 10 "GET" ["Cache-Control", "min-fresh=55"] ma) "validate";
  check "reuse-resp-no-cache" (use (cfg ()) 10 "GET" [] (st ["Cache-Control", "no-cache, max-age=60"])) "validate";
  check "reuse-req-no-cache" (use (cfg ()) 10 "GET" ["Cache-Control", "no-cache"] ma) "validate";
  check "reuse-no-clock" (use (cfg ~clock:false ()) 10 "GET" [] ma) "validate";
  check "reuse-post" (use (cfg ()) 10 "POST" [] ma) "forward";
  check "reuse-only-if-cached-miss" (use ~u:"http://a/y" (cfg ()) 10 "GET" ["Cache-Control", "only-if-cached"] ma) "504";
  check "reuse-only-if-cached-unsafe" (use (cfg ()) 10 "POST" ["Cache-Control", "only-if-cached"] ma) "forward";
  check "reuse-other-uri" (use ~u:"http://a/y" (cfg ()) 10 "GET" [] ma) "forward";
  check "reuse-vary-star" (use (cfg ()) 10 "GET" [] (st ["Cache-Control", "max-age=60"; "Vary", "*"])) "forward";
  let va = st ~req:["Accept-Encoding", "gzip"] ["Cache-Control", "max-age=60"; "Vary", "accept-encoding"] in
  check "reuse-vary-match" (use (cfg ()) 10 "GET" ["Accept-Encoding", " gzip "] va) "serve";
  check "reuse-vary-miss" (use (cfg ()) 10 "GET" ["Accept-Encoding", "br"] va) "forward";
  check "reuse-age-field" (use (cfg ()) 20 "GET" [] (st ["Cache-Control", "max-age=60"; "Age", "50"])) "validate";
  check "reuse-shared-s-maxage-stale"
    (use (cfg ~shared:true ~disc:true ()) 100 "GET" [] (st ["Cache-Control", "s-maxage=60"])) "504";
  let life c s = Z.to_string (lifetime c s) in
  check "life-max-age" (life (cfg ()) ma) "60";
  check "life-expires" (life (cfg ()) (st ["Expires", "Sun, 06 Nov 1994 08:51:17 GMT"])) "100";
  check "life-max-age-over-expires"
    (life (cfg ()) (st ["Expires", "Sun, 06 Nov 1994 08:51:17 GMT"; "Cache-Control", "max-age=60"])) "60";
  check "life-expires-zero" (life (cfg ()) (st ["Expires", "0"])) "0";
  check "life-s-maxage-shared" (life (cfg ~shared:true ()) (st ["Cache-Control", "max-age=60, s-maxage=5"])) "5";
  check "life-s-maxage-private" (life (cfg ()) (st ["Cache-Control", "max-age=60, s-maxage=5"])) "60";
  check "life-heuristic-200" (life (cfg ()) (st [])) "77";
  check "life-heuristic-302" (life (cfg ()) (st ~status:302 [])) "0";
  check "life-heuristic-302-public" (life (cfg ()) (st ~status:302 ["Cache-Control", "public"])) "77";
  check "life-quoted" (life (cfg ()) (st ["Cache-Control", "max-age=\"60\""])) "60";
  check "life-case" (life (cfg ()) (st ["CACHE-CONTROL", "Max-Age=60"])) "60";
  check "life-unknown-first" (life (cfg ()) (st ["Cache-Control", "foo=\"a,b\", max-age=5"])) "5";
  check "life-first-wins" (life (cfg ()) (st ["Cache-Control", "max-age=5"; "Cache-Control", "max-age=9"])) "5";
  check "life-invalid-arg" (life (cfg ()) (st ["Cache-Control", "max-age=abc"])) "0";
  check "life-huge" (life (cfg ()) (st ["Cache-Control", "max-age=99999999999999999999"])) "2147483648";
  (* dates matched case-insensitively only with k_date_ci (RFC 9111 §4.2) *)
  let lc = st ["Expires", "SUN, 06 nov 1994 08:51:17 gmt"] in
  check "life-expires-case-sensitive" (life (cfg ()) lc) "0";
  check "life-expires-case-insensitive" (life (cfg ~ci:true ()) lc) "100";
  check "life-expires-ci-canonical" (life (cfg ~ci:true ()) (st ["Expires", "Sun, 06 Nov 1994 08:51:17 GMT"])) "100";
  check "life-expires-ci-rfc850"
    (life (cfg ~ci:true ()) (st ["Expires", "sunday, 06-NOV-94 08:51:17 Gmt"])) "100";
  check "life-expires-ci-asctime" (life (cfg ~ci:true ()) (st ["Expires", "sun nov  6 08:51:17 1994"])) "100";
  (* qualified no-cache (RFC 9111 §5.2.2.4) *)
  let qnc = st ["Cache-Control", "no-cache=\"Set-Cookie, X\", max-age=60"; "Set-Cookie", "a=b"; "X", "1"; "Y", "2"] in
  check "reuse-qualified-no-cache-unused" (use (cfg ()) 10 "GET" [] qnc) "validate";
  check "reuse-qualified-no-cache" (use (cfg ~qual:true ()) 10 "GET" [] qnc) "serve";
  check "reuse-unqualified-no-cache-qual-cache"
    (use (cfg ~qual:true ()) 10 "GET" [] (st ["Cache-Control", "no-cache, max-age=60"])) "validate";
  let sq = serve_fields (cfg ~qual:true ()) (Z.add t0 (z 10)) qnc in
  check "serve-qualified-no-cache" (String.concat ";" (List.map (fun (a, _) -> implode a) sq))
    "Date;Cache-Control;Y;Age";
  let age dt s = Z.to_string (current_age (cfg ()) (Z.add t0 (z dt)) s) in
  check "age-list-first" (age 0 (st ["Age", "30, 40"])) "30";
  check "age-invalid" (age 5 (st ["Age", "x"])) "5";
  let store ?(shared = false) ?(range = false) m status q fs =
    string_of_bool (may_store { (cfg ~shared ()) with k_range = range } (explode m) (z status) (fl q) (fl fs)) in
  check "store-basic" (store "GET" 200 [] []) "true";
  check "store-302-no-grounds" (store "GET" 302 [] []) "false";
  check "store-302-max-age" (store "GET" 302 [] ["Cache-Control", "max-age=1"]) "true";
  check "store-no-store" (store "GET" 200 [] ["Cache-Control", "No-Store"]) "false";
  check "store-req-no-store" (store "GET" 200 ["Cache-Control", "no-store"] []) "false";
  check "store-private-shared" (store ~shared:true "GET" 200 [] ["Cache-Control", "private"]) "false";
  check "store-private-private" (store "GET" 302 [] ["Cache-Control", "private"]) "true";
  (* qualified private (RFC 9111 §5.2.2.7) *)
  let qp = ["Cache-Control", "private=\"x-user\", max-age=60"; "X-User", "bob"; "Y", "2"] in
  check "store-qualified-private-unused" (store ~shared:true "GET" 200 [] qp) "false";
  check "store-qualified-private"
    (string_of_bool (may_store (cfg ~shared:true ~qual:true ()) (explode "GET") (z 200) [] (fl qp))) "true";
  check "stored-qualified-private"
    (String.concat ";" (List.map (fun (a, _) -> implode a) (stored_fields (cfg ~shared:true ~qual:true ()) (fl qp))))
    "Cache-Control;Y";
  check "stored-qualified-private-private-cache"
    (String.concat ";" (List.map (fun (a, _) -> implode a) (stored_fields (cfg ~qual:true ()) (fl qp))))
    "Cache-Control;X-User;Y";
  (* must-understand (RFC 9111 §5.2.2.3) *)
  let mus c status = string_of_bool (may_store c (explode "GET") (z status) []
                                       (fl ["Cache-Control", "must-understand, no-store, max-age=60"])) in
  check "store-mu-unimplemented" (mus (cfg ()) 200) "false";
  check "store-mu-understood" (mus (cfg ~mu:[200; 404] ()) 200) "true";
  check "store-mu-not-understood" (mus (cfg ~mu:[404] ()) 200) "false";
  check "store-mu-without-no-store"
    (string_of_bool (may_store (cfg ~mu:[404] ()) (explode "GET") (z 200) [] (fl ["Cache-Control", "must-understand, max-age=60"]))) "false";
  check "store-mu-req-no-store"
    (string_of_bool (may_store (cfg ~mu:[200] ()) (explode "GET") (z 200) (fl ["Cache-Control", "no-store"])
                       (fl ["Cache-Control", "must-understand, no-store, max-age=60"]))) "false";
  check "store-auth-shared" (store ~shared:true "GET" 200 ["Authorization", "x"] []) "false";
  check "store-auth-public" (store ~shared:true "GET" 200 ["Authorization", "x"] ["Cache-Control", "public"]) "true";
  check "store-auth-private-cache" (store "GET" 200 ["Authorization", "x"] []) "true";
  check "store-206-no-range" (store "GET" 206 [] []) "false";
  check "store-206-range" (store ~range:true "GET" 206 [] ["Content-Range", "bytes 0-1/5"]) "true";
  check "store-206-no-content-range" (store ~range:true "GET" 206 [] []) "false";
  check "store-206-unknown-unit" (store ~range:true "GET" 206 [] ["Content-Range", "items 0-1/5"]) "false";
  check "store-1xx" (store "GET" 103 [] ["Cache-Control", "max-age=1"]) "false";
  check "store-304" (store "GET" 304 [] ["Cache-Control", "max-age=1"]) "false";
  check "store-post" (store "POST" 200 [] ["Cache-Control", "max-age=1"]) "false";
  let sf = serve_fields (cfg ()) (Z.add t0 (z 7)) (st ["Age", "3"; "X", "y"]) in
  check "serve-age" (String.concat ";" (List.map (fun (a, b) -> implode a ^ ":" ^ implode b) sf))
    ("Date:" ^ date ^ ";X:y;Age:10");
  let up = update_fields (fl ["ETag", "\"a\""; "X", "1"; "Y", "2"]) (fl ["etag", "\"b\""; "Z", "3"]) in
  check "update-304" (String.concat ";" (List.map (fun (a, b) -> implode a ^ ":" ^ implode b) up))
    "etag:\"b\";Z:3;X:1;Y:2";
  let up2 = update_fields (fl ["Content-Length", "10"; "X", "1"]) (fl ["Content-Length", "0"; "Connection", "foo"; "Foo", "a"; "X", "2"]) in
  check "update-304-excepted" (String.concat ";" (List.map (fun (a, b) -> implode a ^ ":" ^ implode b) up2))
    "X:2;Content-Length:10";
  let inv m s = string_of_bool (invalidates (explode m) (z s)) in
  check "inv-post-201" (inv "POST" 201) "true";
  check "inv-post-500" (inv "POST" 500) "false";
  check "inv-delete-303" (inv "DELETE" 303) "true";
  check "inv-get" (inv "GET" 200) "false";
  let mk d resp = { (st resp) with s_resp = fl (("Date", d) :: resp) } in
  let older = mk "Sat, 05 Nov 1994 08:49:37 GMT" ["Cache-Control", "max-age=60"; "X", "old"] in
  let newer = mk date ["Cache-Control", "max-age=60"; "X", "new"] in
  let sel sts = match select (cfg ()) (explode "GET") [] sts with
    | Some s -> implode (List.hd (field_values (explode "x") s.s_resp)) | None -> "none" in
  check "select-newest" (sel [newer; older]) "new";
  check "select-newest-rev" (sel [older; newer]) "new";
  check "select-none" (sel []) "none";
  let vf sub s = String.concat ";" (List.map (fun (a, b) -> implode a ^ ":" ^ implode b) (validation_fields sub s)) in
  let lmd = "Sat, 05 Nov 1994 08:49:37 GMT" in
  let both = st ["ETag", "\"v1\""; "Last-Modified", lmd] in
  check "validate-full" (vf false both) ("if-none-match:\"v1\";if-modified-since:" ^ lmd);
  check "validate-subrange" (vf true both) "if-range:\"v1\"";
  check "validate-subrange-lm" (vf true (st ["Last-Modified", lmd])) ("if-range:" ^ lmd);
  check "validate-subrange-weak" (vf true (st ["ETag", "W/\"v1\""; "Last-Modified", lmd])) ("if-range:" ^ lmd);
  check "select-skips-206" (sel [{ newer with s_status = z 206 }]) "none";
  let a304 c e = match after_304 c e with AStored -> "200" | ANotModified -> "304" in
  let ev = Some { weak = false; opaque = explode "v1" } in
  check "after-304-unconditional" (a304 None ev) "200";
  check "after-304-listed" (a304 (Some (Some [{ weak = true; opaque = explode "v1" }])) ev) "304";
  check "after-304-star" (a304 (Some None) ev) "304";
  let crg q s = string_of_bool (cache_range (cfg ()) true (explode "GET") (fl q) s) in
  check "cache-range" (crg ["Range", "bytes=0-1"] both) "true";
  check "cache-if-range-match" (crg ["Range", "bytes=0-1"; "If-Range", "\"v1\""] both) "true";
  check "cache-if-range-miss" (crg ["Range", "bytes=0-1"; "If-Range", "\"v2\""] both) "false";
  check "cache-if-range-invalid" (crg ["Range", "bytes=0-1"; "If-Range", "garbage"] both) "false";
  check "cache-if-range-date-no-lm" (crg ["Range", "bytes=0-1"; "If-Range", date] (st [])) "false";
  let ce q s = match cache_eval (cfg ()) (explode "GET") (fl q) s with AStored -> "200" | ANotModified -> "304" in
  check "cache-inm" (ce ["If-None-Match", "\"v1\""] both) "304";
  check "cache-inm-miss" (ce ["If-None-Match", "\"v2\""] both) "200";
  check "cache-ims-date-fallback" (ce ["If-Modified-Since", date] (st [])) "304";
  check "cache-im-ignored" (ce ["If-Match", "\"zzz\""] both) "200";
  let tgt fs sts = string_of_int (List.length (update_targets (cfg ()) (fl fs) sts)) in
  check "304-strong" (tgt ["ETag", "\"v1\""] [both; st ["ETag", "\"v2\""]]) "1";
  check "304-no-match" (tgt ["ETag", "\"v9\""] [both]) "0";
  check "304-single-novalidator" (tgt [] [st []]) "1";
  check "304-single-with-validator" (tgt [] [both]) "0";
  let hu h = match head_update both (fl h) with Some _ -> "update" | None -> "invalidate" in
  check "head-match" (hu ["ETag", "\"v1\""; "X", "1"]) "update";
  check "head-mismatch" (hu ["ETag", "\"v2\""]) "invalidate";
  check "head-cl-mismatch" (hu ["Content-Length", "5"]) "invalidate";
  let p = { p_first = z 3; p_data = explode "3456" } in
  check "piece" (implode (from_piece p (z 4) (z 5))) "45";
  check "render-delta" (implode (render_dir { d_name = explode "max-age"; d_arg = Some (explode "60") })) "max-age=60";
  check "render-list" (implode (render_dir { d_name = explode "no-cache"; d_arg = Some (explode "set-cookie") })) "no-cache=\"set-cookie\"";
  let civ y mo d h mi se = { c_year = z y; c_month = z mo; c_day = z d; c_hour = z h; c_min = z mi; c_sec = z se } in
  check "imf-render" (implode (imf_render (civ 1994 11 6 8 49 37))) date;
  check "imf-render-2024" (implode (imf_render (civ 2024 2 29 0 0 0))) "Thu, 29 Feb 2024 00:00:00 GMT";
  check "imf-render-epoch" (implode (imf_render (civ 1970 1 1 0 0 0))) "Thu, 01 Jan 1970 00:00:00 GMT";
  let shf fs = String.concat ";" (List.map (fun (a, b) -> implode a ^ ":" ^ implode b) fs) in
  check "add-date-missing" (shf (add_date (z 2026) (civ 1994 11 6 8 49 37) (fl ["X", "1"]))) ("X:1;Date:" ^ date);
  check "add-date-invalid" (shf (add_date (z 2026) (civ 1994 11 6 8 49 37) (fl ["Date", "junk"]))) ("Date:" ^ date);
  check "add-date-kept" (shf (add_date (z 2026) (civ 2000 1 1 0 0 0) (fl ["Date", date]))) ("Date:" ^ date);
  check "origin-no-clock" (shf (origin_date_fields false (z 200) (z 2026) (civ 2000 1 1 0 0 0) (fl ["Date", date]))) "";
  check "origin-5xx" (shf (origin_date_fields true (z 503) (z 2026) (civ 2000 1 1 0 0 0) [])) "";
  let lm c a l d = match lm_gen c a (Option.map z l) (z d) with Some t -> Z.to_string t | None -> "none" in
  check "lm-future" (lm true false (Some 50) 10) "10";
  check "lm-past" (lm true false (Some 5) 10) "5";
  check "lm-no-clock" (lm false false (Some 5) 10) "none";
  check "etag-render-weak" (implode (etag_render { weak = true; opaque = explode "a" })) "W/\"a\"";
  let ir b e l = shf (client_if_range b e (Option.map explode l)) in
  check "ir-no-range" (ir false (Some { weak = false; opaque = explode "a" }) None) "";
  check "ir-weak" (ir true (Some { weak = true; opaque = explode "a" }) (Some lmd)) "";
  check "ir-strong" (ir true (Some { weak = false; opaque = explode "a" }) (Some lmd)) "if-range:\"a\"";
  check "ir-date" (ir true None (Some lmd)) ("if-range:" ^ lmd);
  check "gen-304" (shf (gen_304 (fl ["ETag", "\"a\""; "Content-Length", "5"; "Content-Type", "x"; "Vary", "y"]))) "ETag:\"a\";Vary:y";
  let r206 ranges = match resp_206 false (fl ["Content-Length", "10"]) (Some (explode "text/plain")) (explode "B")
                        (explode "0123456789") (List.map (fun (a, b) -> (z a, z b)) ranges) with
                     | Some (h, b) -> shf h ^ "|" ^ implode b | None -> "none" in
  check "206-none" (r206 []) "none";
  check "206-single" (r206 [(2, 4)]) "Content-Type:text/plain;Content-Range:bytes 2-4/10|234";
  check "206-multi" (r206 [(0, 0); (9, 9)])
    ("Content-Type:multipart/byteranges; boundary=B|--B\r\nContent-Type: text/plain\r\nContent-Range: bytes 0-0/10\r\n\r\n0\r\n"
     ^ "--B\r\nContent-Type: text/plain\r\nContent-Range: bytes 9-9/10\r\n\r\n9\r\n--B--\r\n");
  check "recombine-ok" (string_of_bool (recombine_ok (explode "bytes 0-4/10") (z 10))) "true";
  check "recombine-bad-len" (string_of_bool (recombine_ok (explode "bytes 0-4/11") (z 10))) "false";
  check "recombine-unit" (string_of_bool (recombine_ok (explode "items 0-4/10") (z 10))) "false";
  let rcr pp m fs = match request_content_range pp (explode m) (fl fs) with CRIgnore -> "ignore" | CRPartialPut -> "partial" | CR400 -> "400" in
  check "cr-get-ignored" (rcr false "GET" ["Content-Range", "bytes 0-1/2"]) "ignore";
  check "cr-put-400" (rcr false "PUT" ["Content-Range", "bytes 0-1/2"]) "400";
  check "merge-fields" (shf (merge_fields (fl ["Accept", "a"; "Set-Cookie", "x=1"; "accept", "b"; "Set-Cookie", "y=2"; "X", "1"])))
    "accept:a, b;x:1;Set-Cookie:x=1;Set-Cookie:y=2";
  check "conn-gen" (String.concat "," (List.map implode (conn_gen (fl ["TE", "trailers"; "Keep-Alive", "5"; "Cache-Control", "x"]))))
    "keep-alive,te";
  let nz u = let r = normalize u in implode r.u_scheme ^ "://" ^ implode r.u_host ^
    (match r.u_port with Some p -> ":" ^ Z.to_string p | None -> "") ^ implode r.u_path in
  check "normalize" (nz { u_scheme = explode "HTTP"; u_host = explode "Ex.COM"; u_port = Some (z 80); u_path = [] }) "http://ex.com/";
  check "normalize-port" (nz { u_scheme = explode "https"; u_host = explode "a"; u_port = Some (z 80); u_path = explode "/p" }) "https://a:80/p";
  let cr b rs = String.concat "," (List.map (fun (a, b) -> Z.to_string a ^ "-" ^ Z.to_string b)
                                     (client_ranges b (List.map (fun (a, b) -> (z a, z b)) rs))) in
  check "client-ranges-sort" (cr true [(50, 60); (0, 9)]) "0-9,50-60";
  check "client-ranges-merge" (cr true [(0, 9); (10, 20); (15, 30); (40, 41)]) "0-30,40-41";
  check "client-ranges-single" (cr false [(50, 60); (0, 9)]) "0-60";
  check "client-ranges-invalid" (cr true [(5, 1); (0, 0)]) "0-0";
  let pc fs = match client_part (fl fs) with Some (CRSat (a, b, l)) -> Printf.sprintf "%s-%s/%s" (Z.to_string a) (Z.to_string b) (Z.to_string l)
                                           | Some (CRUnsat l) -> "*/" ^ Z.to_string l | Some (CRSatU (a, b)) -> Printf.sprintf "%s-%s/*" (Z.to_string a) (Z.to_string b) | None -> "none" in
  check "client-part" (pc ["Content-Type", "x"; "Content-Range", "bytes 3-5/10"]) "3-5/10";
  check "client-part-two" (pc ["Content-Range", "bytes 3-5/10"; "Content-Range", "bytes 3-5/10"]) "none";
  let p1 = { p_first = z 0; p_data = explode "0123" } and p2 = { p_first = z 2; p_data = explode "23456" } in
  let e = Some { weak = false; opaque = explode "v" } in
  check "combinable" (string_of_bool (combinable e e p1 p2)) "true";
  check "combinable-weak" (string_of_bool (combinable (Some { weak = true; opaque = explode "v" }) e p1 p2)) "false";
  check "combine" (let c = combine p1 p2 in Z.to_string c.p_first ^ ":" ^ implode c.p_data) "0:0123456";
  check "combined-kind" (match combined_kind (z 7) (combine p1 p2) with KComplete -> "200" | KIncomplete200 -> "inc" | K206 -> "206") "200";
  check "combined-fields" (shf (combined_fields (z 206) None (fl ["ETag", "\"v\""; "X", "old"; "Content-Length", "7"]) (fl ["X", "new"; "Content-Range", "bytes 2-6/7"; "Content-Length", "5"]))) "X:new;ETag:\"v\";Content-Length:7";
  check "combined-fields-200" (shf (combined_fields (z 206) (Some (fl ["X", "full"])) (fl ["X", "old"]) (fl ["X", "new"]))) "X:full";
  check "host-empty" (implode (snd (host_field None))) "";
  Printf.printf "%d/%d cache cases passed\n" (!n - !fails) !n;
  if !fails > 0 then exit 1

let client_cases = [
  "client-host-matches", "GET http://a/ HTTP/1.1\r\nHost: a\r\n\r\n", true;
  "client-host-mismatch", "GET http://a/ HTTP/1.1\r\nHost: b\r\n\r\n", false;
  "client-te-chunked", "GET / HTTP/1.1\r\nHost: a\r\nConnection: TE\r\nTE: chunked\r\n\r\n", false;
  "client-te-without-option", "GET / HTTP/1.1\r\nHost: a\r\nTE: trailers\r\n\r\n", false;
  "client-te-with-option", "GET / HTTP/1.1\r\nHost: a\r\nConnection: TE\r\nTE: trailers\r\n\r\n", true;
  "client-te-chunked-param", "GET / HTTP/1.1\r\nHost: a\r\nConnection: TE\r\nTE: chunked;q=0.5\r\n\r\n", false;
  "client-upgrade-no-option", "GET / HTTP/1.1\r\nHost: a\r\nUpgrade: websocket\r\n\r\n", false;
  "client-upgrade-option", "GET / HTTP/1.1\r\nHost: a\r\nConnection: upgrade\r\nUpgrade: websocket\r\n\r\n", true;
  "client-trace-content", "TRACE / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\n\r\nx", false;
  "client-expect-no-content", "GET / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\n\r\n", false;
  "client-expect-content", "POST / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 1\r\n\r\nx", true;
  "client-empty-list-element", "GET / HTTP/1.1\r\nHost: a\r\nConnection: , close\r\n\r\n", false;
  "client-cc-quoted-delta", "GET / HTTP/1.1\r\nHost: a\r\nCache-Control: max-age=\"5\"\r\n\r\n", false;
  "client-cc-token-delta", "GET / HTTP/1.1\r\nHost: a\r\nCache-Control: max-age=5, no-cache\r\n\r\n", true;
  "client-if-range-no-range", "GET / HTTP/1.1\r\nHost: a\r\nIf-Range: \"x\"\r\n\r\n", false;
  "client-if-range-weak", "GET / HTTP/1.1\r\nHost: a\r\nRange: bytes=0-1\r\nIf-Range: W/\"x\"\r\n\r\n", false;
  "client-if-range-ok", "GET / HTTP/1.1\r\nHost: a\r\nRange: bytes=0-1\r\nIf-Range: \"x\"\r\n\r\n", true;
  "client-options-no-type", "OPTIONS / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\n\r\nx", false;
  "client-options-type", "OPTIONS / HTTP/1.1\r\nHost: a\r\nContent-Type: text/plain\r\nContent-Length: 1\r\n\r\nx", true;
]

let () =
  let fails = ref 0 in
  List.iter (fun (name, input, expected) ->
      match spec strict (explode input) with
      | OAccept (r, _, _) ->
          let got = client_ok r in
          if got <> expected then begin
            incr fails; Printf.printf "FAIL %s: expected %b\n" name expected end
      | o -> incr fails; Printf.printf "FAIL %s: %s\n" name (show o)) client_cases;
  Printf.printf "%d/%d client cases passed\n" (List.length client_cases - !fails) (List.length client_cases);
  if !fails > 0 then exit 1

let mkr st reason fields body =
  { rsp_version = (Z.one, Z.one); rsp_status = Z.of_int st; rsp_reason = explode reason;
    rsp_fields = List.map (fun (n, v) -> (explode n, explode v)) fields;
    rsp_body = explode body; rsp_trailers = [] }

let ok200 = mkr 200 "OK" ["Content-Length", "0"] ""
let up_req = "GET / HTTP/1.1\r\nHost: a\r\nConnection: upgrade\r\nUpgrade: websocket\r\n\r\n"
let up_cont_req = "POST / HTTP/1.1\r\nHost: a\r\nConnection: upgrade\r\nUpgrade: websocket\r\nExpect: 100-continue\r\nContent-Length: 1\r\n\r\nx"
let r101 p = mkr 101 "Switching Protocols" ["Connection", "upgrade"; "Upgrade", p] ""
let r100 = mkr 100 "Continue" [] ""

let server_cases = [
  "srv-101-offered", up_req, [r101 "websocket"], "OK [101] rest=\"NEXT\" tunnel";
  "srv-101-not-offered", up_req, [r101 "h2c"], "REFUSED";
  "srv-101-without-upgrade-request", "GET / HTTP/1.1\r\nHost: a\r\n\r\n", [r101 "websocket"], "REFUSED";
  "srv-upgrade-without-connection", up_req, [mkr 101 "" ["Upgrade", "websocket"] ""], "REFUSED";
  "srv-1xx-to-http10", "GET / HTTP/1.0\r\n\r\n", [r100; ok200], "REFUSED";
  "srv-interim-then-final", "GET / HTTP/1.1\r\nHost: a\r\n\r\n", [r100; mkr 103 "" [] ""; ok200],
    "OK [100;103;200] rest=\"NEXT\" keep";
  "srv-no-final", "GET / HTTP/1.1\r\nHost: a\r\n\r\n", [r100], "REFUSED";
  "srv-101-needs-100-first", up_cont_req, [r101 "websocket"], "REFUSED";
  "srv-100-then-101", up_cont_req, [r100; r101 "websocket"], "OK [100;101] rest=\"NEXT\" tunnel";
  "srv-426-without-upgrade", "GET / HTTP/1.1\r\nHost: a\r\n\r\n", [mkr 426 "" ["Content-Length", "0"] ""], "REFUSED";
  "srv-205-with-content", "GET / HTTP/1.1\r\nHost: a\r\n\r\n", [mkr 205 "" ["Content-Length", "1"] "x"], "REFUSED";
]

let () =
  let fails = ref 0 in
  List.iter (fun (name, input, rs, expected) ->
      let got = match spec strict (explode input) with
        | OAccept (q, _, _) ->
            if server_ok q rs then
              show_exchange (spec_exchange rl false (offers_upgrade q) q.req_method (List.concat_map rser rs @ explode "NEXT"))
            else "REFUSED"
        | o -> "REQUEST " ^ show o in
      if got <> expected then begin
        incr fails;
        Printf.printf "FAIL %s\n  expected: %s\n  got:      %s\n" name expected got
      end) server_cases;
  Printf.printf "%d/%d server cases passed\n" (List.length server_cases - !fails) (List.length server_cases);
  if !fails > 0 then exit 1

let proxy_cases = [
  "proxy-host-rewrite", "GET http://b.example/x HTTP/1.1\r\nHost: evil\r\n\r\n",
    "ACCEPT GET http://b.example/x 1.1 [Host=b.example;Via=1.1 p] body=\"\" tr=[] rest=\"NEXT\" close=false";
  "proxy-origin-form-keeps-host", "GET /x HTTP/1.1\r\nHost: a\r\n\r\n",
    "ACCEPT GET /x 1.1 [Host=a;Via=1.1 p] body=\"\" tr=[] rest=\"NEXT\" close=false";
  "proxy-mf-zero", "TRACE / HTTP/1.1\r\nHost: a\r\nMax-Forwards: 0\r\n\r\n", "ANSWER LOCALLY";
  "proxy-mf-dec", "OPTIONS * HTTP/1.1\r\nHost: a\r\nMax-Forwards: 3\r\n\r\n",
    "ACCEPT OPTIONS * 1.1 [Host=a;Max-Forwards=2;Via=1.1 p] body=\"\" tr=[] rest=\"NEXT\" close=false";
  "proxy-te-gzip", "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n", "ANSWER LOCALLY";
  "proxy-mf-get-ignored", "GET / HTTP/1.1\r\nHost: a\r\nMax-Forwards: 0\r\n\r\n",
    "ACCEPT GET / 1.1 [Host=a;Max-Forwards=0;Via=1.1 p] body=\"\" tr=[] rest=\"NEXT\" close=false";
]

let () =
  let fails = ref 0 in
  List.iter (fun (name, input, expected) ->
      let got = match spec l (explode input) with
        | OAccept (r, _, _) ->
            (match proxy_fwd (explode "p") r with
             | None -> "ANSWER LOCALLY"
             | Some f -> if ser_ok f then show (spec strict (ser f @ explode "NEXT")) else "NOT FORWARDED")
        | o -> "FRONT " ^ show o in
      if got <> expected then begin
        incr fails;
        Printf.printf "FAIL %s\n  expected: %s\n  got:      %s\n" name expected got
      end) proxy_cases;
  Printf.printf "%d/%d proxy cases passed\n" (List.length proxy_cases - !fails) (List.length proxy_cases);
  if !fails > 0 then exit 1

let rforward_cases = [
  (* RFC 9112 §5.1: the proxy removes whitespace before the colon *)
  "rfwd-ws-colon", "GET", false, "HTTP/1.1 200 OK\r\nX-A : 1\r\nContent-Length: 0\r\n\r\n",
    "ACCEPT 1.1 200 \"OK\" [X-A=1;Via=1.1 p;Content-Length=0] body=\"\" tr=[] rest=\"NEXT\" keep";
  "rfwd-chunked", "GET", false,
    "HTTP/1.1 200 OK\r\nConnection: x-hop\r\nX-Hop: 1\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n",
    "ACCEPT 1.1 200 \"OK\" [Via=1.1 p;Content-Length=3] body=\"abc\" tr=[] rest=\"NEXT\" keep";
  "rfwd-close-delimited", "GET", true, "HTTP/1.0 200 OK\r\n\r\nhello",
    "ACCEPT 1.1 200 \"OK\" [Via=1.0 p;Content-Length=5] body=\"hello\" tr=[] rest=\"NEXT\" keep";
  (* RFC 9110 §8.6: an invalid Content-Length is never forwarded *)
  "rfwd-head-bad-cl", "HEAD", false, "HTTP/1.1 200 OK\r\nContent-Length: 5, 6\r\n\r\n", "NOT FORWARDED";
  (* RFC 9110 §7.6.3: Via names the version as received *)
  "rfwd-via-10", "HEAD", false, "HTTP/1.0 200 OK\r\nContent-Length: 10\r\n\r\n",
    "ACCEPT 1.1 200 \"OK\" [Via=1.0 p;Content-Length=10] body=\"\" tr=[] rest=\"NEXT\" keep";
  "rfwd-head-keeps-cl", "HEAD", false, "HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n",
    "ACCEPT 1.1 200 \"OK\" [Via=1.1 p;Content-Length=10] body=\"\" tr=[] rest=\"NEXT\" keep";
  "rfwd-204-drops-cl", "GET", false, "HTTP/1.1 204 No Content\r\nContent-Length: 5\r\n\r\n",
    "ACCEPT 1.1 204 \"No Content\" [Via=1.1 p] body=\"\" tr=[] rest=\"NEXT\" keep";
  "rfwd-connect-tunnel", "CONNECT", false, "HTTP/1.1 200 OK\r\n\r\nTUNNEL",
    "ACCEPT 1.1 200 \"OK\" [Via=1.1 p] body=\"\" tr=[] rest=\"NEXT\" tunnel";
]

let () =
  let fails = ref 0 in
  List.iter (fun (name, m, eof, input, expected) ->
      let m = explode m in
      let got = match spec_resp rl eof m (explode input) with
        | RAccept (r, _, _) ->
            let f = rfwd (explode "p") m r in
            if rser_ok m f then show_resp (spec_resp rs false m (rser f @ explode "NEXT")) else "NOT FORWARDED"
        | o -> "FRONT " ^ show_resp o in
      if got <> expected then begin
        incr fails;
        Printf.printf "FAIL %s\n  expected: %s\n  got:      %s\n" name expected got
      end) rforward_cases;
  Printf.printf "%d/%d response-forwarding cases passed\n" (List.length rforward_cases - !fails) (List.length rforward_cases);
  if !fails > 0 then exit 1

let () =
  let fails = ref 0 in
  List.iter (fun (name, ms, eof, p, input, expected) ->
      let got = show_rstream (rstream p eof (List.map method_up ms) (explode input)) in
      if got <> expected then begin
        incr fails;
        Printf.printf "FAIL %s\n  expected: %s\n  got:      %s\n" name expected got
      end) rstream_cases;
  Printf.printf "%d/%d response-stream cases passed\n" (List.length rstream_cases - !fails) (List.length rstream_cases);
  if !fails > 0 then exit 1

let () =
  let fails = ref 0 in
  List.iter (fun (name, m, eof, p, input, expected) ->
      let got = show_exchange (let (m, up) = method_up m in spec_exchange p eof up m (explode input)) in
      if got <> expected then begin
        incr fails;
        Printf.printf "FAIL %s\n  expected: %s\n  got:      %s\n" name expected got
      end) exchange_cases;
  Printf.printf "%d/%d exchange cases passed\n" (List.length exchange_cases - !fails) (List.length exchange_cases);
  if !fails > 0 then exit 1

let () =
  let fails = ref 0 in
  List.iter (fun (name, m, eof, p, input, expected) ->
      let got = show_resp (spec_resp p eof (explode m) (explode input)) in
      if got <> expected then begin
        incr fails;
        Printf.printf "FAIL %s\n  expected: %s\n  got:      %s\n" name expected got
      end) resp_cases;
  Printf.printf "%d/%d response cases passed\n" (List.length resp_cases - !fails) (List.length resp_cases);
  if !fails > 0 then exit 1

let () =
  let fails = ref 0 in
  List.iter (fun (name, p, input, expected) ->
      let got = show (spec p (explode input)) in
      if got <> expected then begin
        incr fails;
        Printf.printf "FAIL %s\n  expected: %s\n  got:      %s\n" name expected got
      end) cases;
  Printf.printf "%d/%d cases passed\n" (List.length cases - !fails) (List.length cases);
  if !fails > 0 then exit 1
