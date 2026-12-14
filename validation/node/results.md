# Node.js witnesses (v26.15.0 llhttp 9.5.0)

| witness | listener | reads | application saw | wire |
| --- | --- | --- | --- | --- |
| D1 node_dev_lead_cr | no | 1 | GET /d1 v1.1 body='' | 200 |
| D2 node_dev_h20 | no | 1 | GET /d2 v2.0 body='' | 200 |
| D3 node_dev_rtsp | no | 1 | GET /d3 v1.0 body='' | 200 |
| D4 node_dev_target | no | 1 | GET /a{b}#f v1.1 body='' | 200 |
| D5 node_dev_star | no | 1 | GET *x v1.1 body='' | 200 |
| D6 node_dev_two_at | no | 1 | GET http://a@b@c/ v1.1 body='' | 200 |
| D7 node_dev_h09 | no | 1 | GET /d7 v0.9 body='abc'; GET /n2 v1.1 body='' | 200 |
| D8 node_dev_te_junk | no | 1 | POST /d8 v1.1 body='' | 200 |
| D9 node_dev_ext_* | no | 1 | POST /d9 v1.1 body='ab' | 200 |
| D10 node_dev_two_host | no | 1 | GET /d10 v1.1 body='' | 200 |
| D11 node_dev_connect_path | no | 1 | - | - |
| D12 node_dev_upg_te | no | 1 | GET /d12 v1.1 body='' | 200 |
| D13 node_dev_ka_close | no | 1 | GET /d13 v1.0 body=''; GET /n2 v1.1 body='' | 200 |
| D14 node_dev_proxy_ka | no | 1 | GET /d14 v1.0 body=''; GET /n2 v1.1 body='' | 200 |
| D15 node_dev_h10_chunked | no | 1 | POST /d15 v1.0 body=''; GET /n2 v1.1 body='' | 200 |
| D16 node_dev_upgrade_split (one read) | no | 1 | GET /u v1.1 body='' | 200 |
| D16 node_dev_upgrade_split (two reads) | no | 2 | GET /u v1.1 body=''; GET /n2 v1.1 body='' | 200 |
| D16 node_upgrade_next_read | no | 2 | GET /u v1.1 body=''; GET /n3 v1.1 body='' | 200 |
| D16 node_upgrade_listener | yes | 1 | upgrade /u head='GET /n2 HTTP/1.1\r\nHost: a\r\n\r\n' | 101 |
| D17 node_close_pipe | no | 1 | clientError HPE_CLOSED_CONNECTION; GET /d17 v1.1 body='' | 400 |
| D17 node_trailer_close | no | 1 | clientError HPE_CLOSED_CONNECTION; POST /d17t v1.1 body='' | 400 |
| D18 node_dev_upgrade_chunked | no | 1 | GET /d18 v1.1 body='' | 200 |
| D18 node_dev_upgrade_chunked (listener) | yes | 1 | upgrade /d18 head='1\r\nZ\r\n0\r\n\r\nGET /n2 HTTP/1.1\r\nHost: a\r\n\r\n' | 101 |
| JS: HTTP/1.1 without Host, pipelined | no | 1 | GET /n2 v1.1 body='' | 400 |
| JS: CONNECT without listener | no | 1 | - | - |
| JS: Expect: foo | no | 1 | GET /n2 v1.1 body='' | 417 200 |

## Decision points of node_profile

| point | expected | wire | application saw | agrees |
| --- | --- | --- | --- | --- |
| bare_lf_start = false | reject | 400 | clientError HPE_INVALID_VERSION | yes |
| bare_lf_fields = false | reject | 400 | clientError HPE_CR_EXPECTED | yes |
| bare_lf_trailer = false | reject | 400 | clientError HPE_CR_EXPECTED | yes |
| skip_leading_empty = true | accept | 200 | GET /p | yes |
| lenient_request_line = true (SP runs) | accept | 200 | GET /p | yes |
| lenient_request_line: HTAB is not a separator | reject | 400 | clientError HPE_INVALID_METHOD | yes |
| consume_ws_lines = false | reject | 400 | clientError HPE_UNEXPECTED_SPACE | yes |
| unfold_obs_fold_fields = false | reject | 400 | clientError HPE_INVALID_HEADER_TOKEN | yes |
| unfold_obs_fold_trailer = false | reject | 400 | clientError HPE_INVALID_HEADER_TOKEN | yes |
| te_with_cl = false | reject | 400 | clientError HPE_INVALID_TRANSFER_ENCODING | yes |
| cl_duplicates = false (two lines) | reject | 400 | clientError HPE_UNEXPECTED_CONTENT_LENGTH | yes |
| cl_duplicates = false (list) | reject | 400 | clientError HPE_INVALID_CONTENT_LENGTH | yes |
| te_in_http10 = true | accept | 200 | POST /p | yes |
| other_codings = true | accept | 200 | POST /p | yes |
| comp_params = true | accept | 200 | POST /p | yes |
| chunked_params = false | reject | 400 | clientError HPE_INVALID_TRANSFER_ENCODING | yes |
| bare_cr_start = false | reject | 400 | clientError HPE_INVALID_URL | yes |
| bare_cr_fields = false | reject | 400 | clientError HPE_LF_EXPECTED | yes |
| bare_cr_chunk = false | reject | 400 | clientError HPE_STRICT | yes |
| nul_sp_fields = false | reject | 400 | clientError HPE_INVALID_HEADER_TOKEN | yes |
| ctl_fields = false | reject | 400 | clientError HPE_INVALID_HEADER_TOKEN | yes |
| userinfo_ok = true | accept | 200 | GET http://u@a/p | yes |
| ws_colon = false | reject | 400 | clientError HPE_INVALID_HEADER_TOKEN | yes |
| limit: method not in llhttp's list | reject | 400 | clientError HPE_INVALID_METHOD | yes |
| limit: HTTP/1.2 | reject | 400 | clientError HPE_INVALID_VERSION | yes |
