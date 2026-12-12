| Rocq | RFC | 期望 / 实际 | 结果 | 见证 / 说明 |
| --- | --- | --- | --- | --- |
| `ALPHA` | `ALPHA` | = / = | ok |  |
| `DIGIT` | `DIGIT` | = / = | ok |  |
| `HEXDIG` | `HEXDIG` | = / = | ok |  |
| `SP_r` | `SP` | = / = | ok |  |
| `HTAB_r` | `HTAB` | = / = | ok |  |
| `DQUOTE` | `DQUOTE` | = / = | ok |  |
| `VCHAR` | `VCHAR` | = / = | ok |  |
| `CRLF` | `CRLF` | = / = | ok |  |
| `WSP` | `WSP` | = / = | ok |  |
| `OWS` | `OWS` | = / = | ok |  |
| `RWS` | `RWS` | = / = | ok |  |
| `BWS` | `BWS` | = / = | ok |  |
| `tchar` | `tchar` | = / = | ok |  |
| `token` | `token` | = / = | ok |  |
| `obs_text` | `obs-text` | = / = | ok |  |
| `qdtext` | `qdtext` | = / = | ok |  |
| `quoted_pair` | `quoted-pair` | = / = | ok |  |
| `quoted_string` | `quoted-string` | = / = | ok |  |
| `field_name` | `field-name` | = / = | ok |  |
| `field_vchar` | `field-vchar` | = / = | ok |  |
| `field_content` | `field-content` | = / = | ok |  |
| `field_value` | `field-value` | = / = | ok |  |
| `field_line_rest` | `OWS field-value OWS` | = / = | ok |  — RFC 9112 §5 field-line after ":" |
| `HTTP_name` | `HTTP-name` | = / = | ok |  |
| `HTTP_version` | `HTTP-version` | = / = | ok |  |
| `method_r` | `method` | = / = | ok |  |
| `unreserved` | `unreserved` | = / = | ok |  |
| `pct_encoded` | `pct-encoded` | = / = | ok |  |
| `sub_delims` | `sub-delims` | = / = | ok |  |
| `pchar` | `pchar` | = / = | ok |  |
| `segment` | `segment` | = / = | ok |  |
| `segment_nz` | `segment-nz` | = / = | ok |  |
| `query` | `query` | = / = | ok |  |
| `scheme_r` | `scheme` | = / = | ok |  |
| `userinfo` | `userinfo` | = / = | ok |  |
| `dec_octet` | `dec-octet` | = / = | ok |  |
| `IPv4address` | `IPv4address` | = / = | ok |  |
| `h16` | `h16` | = / = | ok |  |
| `ls32` | `ls32` | = / = | ok |  |
| `IPv6address` | `IPv6address` | = / = | ok |  |
| `IPvFuture` | `IPvFuture` | = / = | ok |  |
| `IP_literal` | `IP-literal` | = / = | ok |  |
| `reg_name` | `reg-name` | = / = | ok |  |
| `uri_host` | `uri-host` | = / = | ok |  |
| `port` | `port` | = / = | ok |  |
| `authority` | `authority` | = / = | ok |  |
| `path_abempty` | `path-abempty` | = / = | ok |  |
| `path_absolute` | `path-absolute` | = / = | ok |  |
| `path_rootless` | `path-rootless` | = / = | ok |  |
| `hier_part` | `hier-part` | = / = | ok |  |
| `absolute_URI` | `absolute-URI` | = / = | ok |  |
| `absolute_path` | `absolute-path` | = / = | ok |  |
| `origin_form` | `origin-form` | = / = | ok |  |
| `absolute_form` | `absolute-form` | = / = | ok |  |
| `authority_form` | `authority-form` | = / = | ok |  |
| `connect_authority` | `authority-form` | < / < | ok | RFC only: ':' — RFC 9110 §9.3.6: CONNECT has no default port; an empty port MUST be rejected |
| `host_value` | `Host` | = / = | ok |  |
| `host_ne` | `uri-host` | < / < | ok | RFC only: ε — RFC 9110 §4.2.1/§4.2.2: an http(s) URI MUST NOT have an empty host |
| `http_rest_ui` | `"//" authority path-abempty [ "?" query ]` | < / < | ok | RFC only: '//' — http-URI after "http:" (RFC 9110 §4.2.1), with a non-empty host |
| `http_rest_noui` | `"//" authority path-abempty [ "?" query ]` | < / < | ok | RFC only: '//' — as http_rest_ui, without userinfo (RFC 9110 §4.2.4: SHOULD treat as an error) |
| `asterisk_form` | `asterisk-form` | = / = | ok |  |
| `request_target` | `request-target` | = / = | ok |  |
| `chunk_size` | `chunk-size` | = / = | ok |  |
| `chunk_ext_val` | `chunk-ext-val` | = / = | ok |  |
| `chunk_ext` | `chunk-ext` | = / = | ok |  |
| `zeros` | `1*("0")` | = / = | ok |  — last-chunk prefix |
| `transfer_parameter` | `transfer-parameter` | = / = | ok |  |
| `transfer_coding` | `transfer-coding` | = / = | ok |  |
| `content_length` | `Content-Length` | = / = | ok |  |
| `status_code` | `status-code` | = / = | ok |  |
| `reason_phrase` | `[ reason-phrase ]` | = / = | ok |  — optional in status-line, so Rocq uses * |
