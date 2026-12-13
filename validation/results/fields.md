种子 1；DATE 2994 条，ETAG 2446 条，RANGE 2985 条，CRANGE 2989 条，DELTA 2938 条，CC 1500 条。

- **CRANGE reads differently**（17 次）：最短见证 `b'bytes 9-6/3'`，规约 `SAT	9	6	3`，参照 `NONE`
- **CRANGE too narrow**（67 次）：最短见证 `b'bYTeS 0-2/9'`，规约 `NONE`，参照 `SAT	0	2	9`
- **CRANGE too narrow**（391 次）：最短见证 `b'byTES 5-5/*'`，规约 `NONE`，参照 `SAT-UNKNOWN`
- **CRANGE too narrow**（770 次）：最短见证 `b'ByteS */0'`，规约 `NONE`，参照 `UNSAT	0`
- **DATE too narrow**（7 次）：最短见证 `b'Sun Aug  6 06:57:10 0909'`，规约 `NONE`，参照 `OK	-33463126970`
- **RANGE too wide**（2 次）：最短见证 `b'BYtEs= -22'`，规约 `BYTES	-22`，参照 `BYTES	-22`
