Node.js v26.15.0, llhttp 9.5.0

| witness | method | 1xx seen | status | content read | how it ended |
| --- | --- | --- | --- | --- | --- |
| llr_smoke_cl | GET | [] | 200 | "abc" | end |
| llr_smoke_te_after_chunked | GET | [] | 200 | "abc" | end |
| node_dev_te_param | GET | [] | 200 | "0\r\n\r\n" | end |
| node_dev_te_trailing_comma | GET | [] | 200 | "0\r\n\r\n" | end |
| te_ows (agrees) | GET | [] | 200 | "" | end |
| node_dev_connect_407 | CONNECT | [] | 407 | - | connect head="hiX" |
| node_dev_unexpected_101 | GET | [] | 101 | "" | end |
| node_dev_rtsp | GET | [] | 200 | "" | end |
| node_dev_interim_close | GET | [100] | null | - | error HPE_CLOSED_CONNECTION |
| llr_smoke_exchange | GET | [100,103] | 200 | "hi" | end |
