# Differential results

Each cell: number of requests the target framed, then ✓ (some profile of the spec produces exactly that stream), ◐ (early stop: a proper prefix of some profile's stream), ✗ (divergent: no profile frames it this way) or ? (unreachable).

| payload | fvh-strict | fvh-lenient | nginx | node | go | hyper | gunicorn | lean-pc |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| get | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| cl | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| chunked | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| http10-close | 1 ✓ | 1 ✓ | 1 ✓ | 0 ◐ | 1 ✓ | 1 ✓ | 1 ✓ | 1 ✓ |
| http10-keepalive | 2 ✓ | 2 ✓ | 1 ◐ | 1 ◐ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| connection-close | 1 ✓ | 1 ✓ | 1 ✓ | 0 ◐ | 1 ✓ | 1 ✓ | 1 ✓ | 1 ✓ |
| bare-lf-head | 0 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 0 ✓ |
| bare-lf-field | 0 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 0 ✓ |
| bare-lf-chunk-size | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| bare-lf-chunk-data | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| bare-lf-last-chunk | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| bare-lf-trailer-end | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| bare-lf-trailer-end-pipelined | 0 ✓ | 3 ✓ | 0 ✓ | 0 ✓ | 3 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| bare-cr-field | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| leading-crlf | 0 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| leading-2crlf | 0 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 2 ✓ | 0 ✓ | 2 ✓ |
| reqline-double-sp | 0 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| reqline-tab | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| reqline-trailing-sp | 0 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| reqline-lower-http | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| version-1.2 | 2 ✓ | 2 ✓ | 2 ✓ | 0 ◐ | 2 ✓ | 0 ◐ | 2 ✓ | 2 ✓ |
| version-2.0 | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| version-0.9 | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| version-11 | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| method-weird | 2 ✓ | 2 ✓ | 0 ◐ | 0 ◐ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| method-lowercase | 2 ✓ | 2 ✓ | 0 ◐ | 0 ◐ | 2 ✓ | 2 ✓ | 0 ◐ | 2 ✓ |
| target-obs-text | 0 ✓ | 0 ✓ | 2 ✗ | 0 ✓ | 2 ✗ | 0 ✓ | 0 ✓ | 0 ✓ |
| no-host-11 | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 2 ✗ | 2 ✗ | 0 ✓ |
| host-empty | 2 ✓ | 2 ✓ | 0 ◐ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| host-obs-text | 2 ✓ | 2 ✓ | 0 ◐ | 2 ✓ | 0 ◐ | 2 ✓ | 2 ✓ | 0 ◐ |
| two-hosts | 0 ✓ | 0 ✓ | 0 ✓ | 2 ✗ | 0 ✓ | 2 ✗ | 0 ✓ | 0 ✓ |
| space-before-colon | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| ws-line-after-start | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| obs-fold | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| no-colon | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| empty-name | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| nul-in-value | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| vt-in-value | 0 ✓ | 0 ✓ | 2 ✗ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| obs-text-value | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| cl-zero | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| cl-leading-zeros | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| cl-plus | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-minus | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-hex | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-space-inside | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-dup-same | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 0 ✓ |
| cl-list-same | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-dup-differ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-empty | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-trailing-comma | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-huge | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-obs-fold | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| cl-on-get | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| te-uppercase | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| te-trailing-sp | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| te-xchunked | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| te-chunked-gzip | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| te-gzip-chunked | 0 ✓ | 2 ✓ | 0 ✓ | 2 ✓ | 0 ✓ | 2 ✓ | 1 ◐ | 0 ✓ |
| te-identity | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| te-chunked-twice | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ |
| te-two-lines | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| te-empty-elems | 2 ✓ | 2 ✓ | 0 ◐ | 2 ✓ | 0 ◐ | 2 ✓ | 0 ◐ | 2 ✓ |
| te-obs-fold | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| te-param | 2 ✓ | 2 ✓ | 0 ◐ | 0 ◐ | 0 ◐ | 0 ◐ | 0 ◐ | 0 ◐ |
| te-cl | 0 ✓ | 1 ✓ | 0 ✓ | 0 ✓ | 2 ✗ | 1 ✓ | 0 ✓ | 0 ✓ |
| cl-te | 0 ✓ | 1 ✓ | 0 ✓ | 0 ✓ | 2 ✗ | 1 ✓ | 0 ✓ | 0 ✓ |
| te-http10 | 0 ✓ | 1 ✓ | 0 ✓ | 1 ✓ | 1 ✗ | 0 ✓ | 0 ✓ | 0 ✓ |
| chunk-uppercase-hex | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| chunk-leading-zeros | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| chunk-size-0x | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| chunk-size-sp | 0 ✓ | 0 ✓ | 2 ✗ | 0 ✓ | 2 ✗ | 2 ✗ | 0 ✓ | 0 ✓ |
| chunk-size-overflow | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| chunk-ext | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| chunk-ext-bws | 2 ✓ | 2 ✓ | 2 ✓ | 0 ◐ | 0 ◐ | 2 ✓ | 2 ✓ | 2 ✓ |
| chunk-ext-quoted | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| chunk-ext-bare-lf | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| chunk-ext-no-name | 0 ✓ | 0 ✓ | 2 ✗ | 0 ✓ | 2 ✗ | 2 ✗ | 0 ✓ | 0 ✓ |
| chunk-data-too-long | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| chunk-data-cr-only | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| chunk-trailer | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ | 2 ✓ |
| chunk-trailer-cl | 2 ✓ | 2 ✓ | 2 ✓ | 0 ◐ | 2 ✓ | 2 ✓ | 0 ◐ | 2 ✓ |
| chunk-trailer-obs-fold | 0 ✓ | 2 ✓ | 2 ✓ | 0 ✓ | 2 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| chunk-no-last | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| chunk-negative | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |

## Inferred profiles

For each target: how its streams classify, and the fixed profile that explains the most payloads exactly.

- **fvh-strict**: 84 match, 0 early stop, 0 divergent
  - best fixed profile explains 84/84 payloads (1 such profiles): bare_lf=off, skip_leading_empty=off, lenient_request_line=off, consume_ws_lines=off, unfold_obs_fold=off, te_with_cl=off, cl_duplicates=off, te_in_http10=off, other_codings=off
- **fvh-lenient**: 84 match, 0 early stop, 0 divergent
  - best fixed profile explains 84/84 payloads (1 such profiles): bare_lf=on, skip_leading_empty=on, lenient_request_line=on, consume_ws_lines=on, unfold_obs_fold=on, te_with_cl=on, cl_duplicates=on, te_in_http10=on, other_codings=on
- **nginx**: 73 match, 7 early stop, 4 divergent
  - best fixed profile explains 69/84 payloads (2 such profiles): bare_lf=any, skip_leading_empty=on, lenient_request_line=on, consume_ws_lines=off, unfold_obs_fold=off, te_with_cl=off, cl_duplicates=off, te_in_http10=off, other_codings=off
  - matched by some profile, but not the best one: bare-lf-head, bare-lf-field, reqline-tab, chunk-trailer-obs-fold
  - divergent: target-obs-text, vt-in-value, chunk-size-sp, chunk-ext-no-name
  - early-stop: http10-keepalive, method-weird, method-lowercase, host-empty, host-obs-text, te-empty-elems, te-param
- **node**: 74 match, 9 early stop, 1 divergent
  - best fixed profile explains 72/84 payloads (2 such profiles): bare_lf=off, skip_leading_empty=on, lenient_request_line=off, consume_ws_lines=off, unfold_obs_fold=off, te_with_cl=off, cl_duplicates=off, te_in_http10=on, other_codings=any
  - matched by some profile, but not the best one: reqline-double-sp, te-gzip-chunked
  - divergent: two-hosts
  - early-stop: http10-close, http10-keepalive, connection-close, version-1.2, method-weird, method-lowercase, te-param, chunk-ext-bws, chunk-trailer-cl
- **go**: 74 match, 4 early stop, 6 divergent
  - best fixed profile explains 73/84 payloads (8 such profiles): bare_lf=on, skip_leading_empty=off, lenient_request_line=off, consume_ws_lines=off, unfold_obs_fold=on, te_with_cl=any, cl_duplicates=any, te_in_http10=any, other_codings=off
  - matched by some profile, but not the best one: cl-dup-same
  - divergent: target-obs-text, te-cl, cl-te, te-http10, chunk-size-sp, chunk-ext-no-name
  - early-stop: host-obs-text, te-empty-elems, te-param, chunk-ext-bws
- **hyper**: 78 match, 2 early stop, 4 divergent
  - best fixed profile explains 75/84 payloads (4 such profiles): bare_lf=any, skip_leading_empty=on, lenient_request_line=off, consume_ws_lines=off, unfold_obs_fold=off, te_with_cl=on, cl_duplicates=any, te_in_http10=off, other_codings=on
  - matched by some profile, but not the best one: bare-lf-head, bare-lf-field, cl-dup-same
  - divergent: no-host-11, two-hosts, chunk-size-sp, chunk-ext-no-name
  - early-stop: version-1.2, te-param
- **gunicorn**: 78 match, 5 early stop, 1 divergent
  - best fixed profile explains 77/84 payloads (2 such profiles): bare_lf=off, skip_leading_empty=any, lenient_request_line=off, consume_ws_lines=off, unfold_obs_fold=off, te_with_cl=off, cl_duplicates=off, te_in_http10=off, other_codings=off
  - matched by some profile, but not the best one: leading-crlf
  - divergent: no-host-11
  - early-stop: method-lowercase, te-gzip-chunked, te-empty-elems, te-param, chunk-trailer-cl
- **lean-pc**: 82 match, 2 early stop, 0 divergent
  - best fixed profile explains 82/84 payloads (1 such profiles): bare_lf=off, skip_leading_empty=on, lenient_request_line=off, consume_ws_lines=off, unfold_obs_fold=off, te_with_cl=off, cl_duplicates=off, te_in_http10=off, other_codings=off
  - early-stop: host-obs-text, te-param

## Streams no profile produces exactly

### http10-close
```
b'GET /1 HTTP/1.0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): GET /1 1.0 body=''
- **node** (early-stop): (none)

### http10-keepalive
```
b'GET /1 HTTP/1.0\r\nConnection: keep-alive\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): GET /1 1.0 body='' | GET /2 1.1 body=''
- **nginx** (early-stop): GET /1 1.0 body=''
- **node** (early-stop): GET /1 1.0 body=''

### connection-close
```
b'GET /1 HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): GET /1 1.1 body=''
- **node** (early-stop): (none)

### version-1.2
```
b'GET /1 HTTP/1.2\r\nHost: a\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): GET /1 1.2 body='' | GET /2 1.1 body=''
- **node** (early-stop): (none)
- **hyper** (early-stop): (none)

### method-weird
```
b'G!T /1 HTTP/1.1\r\nHost: a\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): G!T /1 1.1 body='' | GET /2 1.1 body=''
- **nginx** (early-stop): (none)
- **node** (early-stop): (none)

### method-lowercase
```
b'get /1 HTTP/1.1\r\nHost: a\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): get /1 1.1 body='' | GET /2 1.1 body=''
- **nginx** (early-stop): (none)
- **node** (early-stop): (none)
- **gunicorn** (early-stop): (none)

### target-obs-text
```
b'GET /\xff HTTP/1.1\r\nHost: a\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): (none)
- **nginx** (divergent): GET /ÿ 1.1 body='' | GET /2 1.1 body=''
- **go** (divergent): GET /ÿ 1.1 body='' | GET /2 1.1 body=''

### no-host-11
```
b'GET /1 HTTP/1.1\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): (none)
- **hyper** (divergent): GET /1 1.1 body='' | GET /2 1.1 body=''
- **gunicorn** (divergent): GET /1 1.1 body='' | GET /2 1.1 body=''

### host-empty
```
b'GET /1 HTTP/1.1\r\nHost:\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): GET /1 1.1 body='' | GET /2 1.1 body=''
- **nginx** (early-stop): (none)

### host-obs-text
```
b'GET /1 HTTP/1.1\r\nHost: \xae\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): GET /1 1.1 body='' | GET /2 1.1 body=''
- **nginx** (early-stop): (none)
- **go** (early-stop): (none)
- **lean-pc** (early-stop): (none)

### two-hosts
```
b'GET /1 HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): (none)
- **node** (divergent): GET /1 1.1 body='' | GET /2 1.1 body=''
- **hyper** (divergent): GET /1 1.1 body='' | GET /2 1.1 body=''

### vt-in-value
```
b'GET /1 HTTP/1.1\r\nHost: a\r\nX: a\x0bb\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): (none)
- **nginx** (divergent): GET /1 1.1 body='' | GET /2 1.1 body=''

### te-gzip-chunked
```
b'POST /1 HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (256 profiles): (none)
- spec (256 profiles): POST /1 1.1 body='abc' | GET /2 1.1 body=''
- **gunicorn** (early-stop): POST /1 1.1 body='abc'

### te-empty-elems
```
b'POST /1 HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: ,chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): POST /1 1.1 body='abc' | GET /2 1.1 body=''
- **nginx** (early-stop): (none)
- **go** (early-stop): (none)
- **gunicorn** (early-stop): (none)

### te-param
```
b'POST /1 HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked;a=b\r\n\r\n3\r\nabc\r\n0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): POST /1 1.1 body='abc' | GET /2 1.1 body=''
- **nginx** (early-stop): (none)
- **node** (early-stop): (none)
- **go** (early-stop): (none)
- **hyper** (early-stop): (none)
- **gunicorn** (early-stop): (none)
- **lean-pc** (early-stop): (none)

### te-cl
```
b'POST /1 HTTP/1.1\r\nHost: a\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (256 profiles): (none)
- spec (256 profiles): POST /1 1.1 body=''
- **go** (divergent): POST /1 1.1 body='' | GET /2 1.1 body=''

### cl-te
```
b'POST /1 HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: 4\r\n\r\n0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (256 profiles): (none)
- spec (256 profiles): POST /1 1.1 body=''
- **go** (divergent): POST /1 1.1 body='' | GET /2 1.1 body=''

### te-http10
```
b'POST /1 HTTP/1.0\r\nTransfer-Encoding: chunked\r\nConnection: keep-alive\r\n\r\n3\r\nabc\r\n0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (256 profiles): (none)
- spec (256 profiles): POST /1 1.0 body='abc'
- **go** (divergent): POST /1 1.0 body=''

### chunk-size-sp
```
b'POST /1 HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3 \r\nabc\r\n0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): (none)
- **nginx** (divergent): POST /1 1.1 body='abc' | GET /2 1.1 body=''
- **go** (divergent): POST /1 1.1 body='abc' | GET /2 1.1 body=''
- **hyper** (divergent): POST /1 1.1 body='abc' | GET /2 1.1 body=''

### chunk-ext-bws
```
b'POST /1 HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3 ; a = b\r\nabc\r\n0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): POST /1 1.1 body='abc' | GET /2 1.1 body=''
- **node** (early-stop): (none)
- **go** (early-stop): (none)

### chunk-ext-no-name
```
b'POST /1 HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3;\r\nabc\r\n0\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): (none)
- **nginx** (divergent): POST /1 1.1 body='abc' | GET /2 1.1 body=''
- **go** (divergent): POST /1 1.1 body='abc' | GET /2 1.1 body=''
- **hyper** (divergent): POST /1 1.1 body='abc' | GET /2 1.1 body=''

### chunk-trailer-cl
```
b'POST /1 HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\nContent-Length: 5\r\n\r\nGET /2 HTTP/1.1\r\nHost: a\r\n\r\n'
```
- spec (512 profiles): POST /1 1.1 body='abc' | GET /2 1.1 body=''
- **node** (early-stop): (none)
- **gunicorn** (early-stop): (none)

