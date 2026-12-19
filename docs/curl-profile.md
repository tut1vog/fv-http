# curl 8.24.0 的 H1 profile（客户端；函数模型 + 证明 + 实测）

curl 是客户端，方向和 nginx、HAProxy、Tomcat 的 profile 相反：那些讲服务器怎样切请求，curl 的 profile 是一个**响应 profile**（`Response.RProfile`）：怎样读状态行、字段节、按 Content-Length / chunked / 关闭定界的内容、trailer 和 1xx。规范侧对应的是 `Response.v` 的 `Resp`、`Exchange` 和 `RStream.v` 的 `rstream`。请求方向（curl 发出的请求）另做了一组检查，见「curl 发出的请求」。

这份 profile 最初只是读源码加实测（PR #83）。现在多了四层：

1. **函数模型**：`CurlCore.v`、`CurlResp.v` 按 curl 8.24.0 的源码逐段写出 `curl_resp`：状态行（`http_rw_hd`、`http_statusline`，含 `checkhttpprefix` 回退）、行收集与折行（`http_parse_headers`、`Curl_http_to_fold`）、`Curl_verify_header`、Content-Length / Transfer-Encoding / Connection 的处理（`http_header_c`、`http_header_t`、`Curl_build_unencoding_stack`）、chunked 解码器（`httpchunk_readwrite` 的状态机，逐字节）、1xx 循环和 `Curl_http_done` 的截断处理。
2. **偏差定理**：`CurlRespDev.v` 把下面每一条偏差、限制和说明写成关于模型的定理，带着表里的见证。大部分是「curl 接受，**每一个** response profile 都拒绝」（对 `RProfile` 全称量化），少数是「curl 与某个 profile 都接受但读法不同」。没有 `admit`。
3. **一致性定理**：`CurlRespAgree.v` 的 `curl_sl_agree`（状态行）、`CurlChunkAgree.v` 的 `curl_chunked_agree`（chunked 内容），以及 `CurlRespFull.v` 的 `curl_resp_agree`（整个响应）和 `curl_exchange_agree`（含 1xx 的整次交换）：curl 与 RFC 收方**都接受**同一段字节时，读出的状态码、内容相同，并在同一个字节停下。见「整个响应的一致定理」。
4. **对接 C 代码**：`implementations/curl/proofs/verif_strnum.v` 用 VST 证明 curl 的 C 函数 `str_num_base`（原样拷出）计算的正是模型里的 `CurlCore.str_num_base`。Content-Length 和 chunk-size 都经它读数，C7 和 chunk-size 上限 2^63 − 1 都落在它上面。`implementations/curl/proofs/verif_strparse.v` 证明它的调用方（`curlx_str_numblanks` 等）；`implementations/curl/proofs/verif_clength.v` 证明 `http_header_c` 里读 Content-Length 值的整个循环（C7 的处理就在这里）等于模型的 `CurlCore.cl_loop`。`implementations/curl/proofs/verif_verify_header.v` 用同样的办法证明 `Curl_verify_header`（每一行的 CR、NUL、冒号检查）等于 `CurlCore.verify_header`。`implementations/curl/proofs/verif_chunk.v` 证明 chunk 解码器 `httpchunk_readwrite` 在任意输入、任意起始状态下与 `CurlCore.chunk_run` 走到同一状态、交出同样的数据和 trailer 行（含 17 位 chunk-size 上限）。见「与 C 代码的对接（VST）」。

模型的其余部分是照着源码写的，不是从 C 推出来的。这些部分与 C 之间的联系是：每条见证都在按 tag 编出的 `curl` 上跑过且结果与模型一致；`diff/curl.py` 的 1631 段响应、3262 次运行里，curl 与 `rstream curl_rprofile` 的每一处差异都归到了下面某一行。

所以现在能说的是：

- 下面每一条偏差都是定理，不只是实测现象；哪些会让 curl 与 RFC 收方**切出不同的字节**，哪些只是 curl 多接受了 RFC 收方都拒绝的字节，也由定理区分（见「偏差的分类」）；
- 状态行和 chunked 内容上，两边都接受时一定读法相同：C1、C2、C4、C10 这些偏差不可能和 RFC 收方在边界上冲突；
- 实测上没有未归因的差异。

- 整个响应上，除了定理前提排除的 C5、C7、C9、C13 和 obs-fold，两边都接受时读法相同（`curl_resp_agree`、`curl_exchange_agree`）。

还不能说的是：连接是否复用（C3）和同一次读里多出的字节（N1、G9）也一致；这两件事不在 `Resp` 的结论里。

| 项 | 内容 |
| --- | --- |
| 版本 | curl 8.24.0（tag `curl-8_24_0`，commit e84766b6，2026-12-09），cmake 默认配置去掉 TLS、HTTP/2、IDN、PSL |
| 测的对象 | `curl` 命令行，`--http1.1`，其余选项取默认（不带 `--http0.9`、`--tr-encoding`、`--compressed`、`--raw`）。命令行和 libcurl 走同一套解析代码，结论对用默认选项的 libcurl 应用同样成立 |
| Profile | `theories/CurlProfile.v`：`curl_profile`（RFC 选择）、`curl_rprofile`（加上状态行的宽松读法）、`curl_cdev`、`curl_hdev`；限制取值在 `Schema.curl_limits` |
| 模型与定理 | `theories/CurlCore.v`、`CurlResp.v`（模型），`CurlRespDev.v`（偏差、限制、说明），`CurlRespAgree.v`、`CurlChunkAgree.v`（一致性） |
| 实测 | `diff/curl.py`，规范侧 `garden/fvh_resp.ml`，结果 `diff/results/curl/report.md` |

下文的源码位置相对于 curl 源码树的 `lib/`：H = `http.c`，C = `http_chunks.c`，E = `content_encoding.c`，S = `sendf.c`，P = `conncache.c`。

## curl 怎样读一个响应

1. **按行收集字段节**（H `http_parse_headers`，H:4295）：一行在第一个 LF 处结束；行首是 SP/HTAB 时与上一行合并成一个 SP（obs-fold）。第一行必须以 `HTTP/` 开头，否则在默认配置下整个传输失败（不接受 HTTP/0.9）。
2. **逐行检查与识别**（H `http_rw_hd`，H:4097；`Curl_verify_header`，H:3697）：状态行按 `HTTP/1.x`、一个空白、三位数字解析；其他行只检查三件事：CR 只能紧挨着行尾的 LF，不能有 NUL，必须有冒号。字段按前缀 `Name:` 大小写不敏感地识别（H:3034 的 `HD_VAL`），名字本身不做任何检查。
3. **定界**（H `http_header_c`、`http_header_t`、`http_size`、`http_on_response`）：1xx、204、304 和 HEAD 没有内容，忽略 Content-Length 和 Transfer-Encoding；有 chunked 就按 chunked，Content-Length 作废；有 Transfer-Encoding 但不是 chunked 就读到关闭；否则 Content-Length；都没有就读到关闭。
4. **chunked**（C `httpchunk_readwrite`，C:108）：十六进制数字之后一直跳到 LF；数据之后允许任意个 CR 再接 LF；trailer 行在 CR 或 LF 处结束。
5. **连接复用**：读完一个响应后多出来的字节不当作下一个响应（S:269 Content-Length 之后有多余字节就关闭连接；C:460 chunked 之后的多余字节丢弃）。空闲连接上有待读的数据就不再复用（P:1044–1074，源码注释引用的正是 RFC 9112 §9.2）。

## 决策点上的取值

| 决策点 | 取值 | 依据 | 实测 |
| --- | --- | --- | --- |
| `bare_lf_start` / `bare_lf_fields` | `true` / `true` | H:4349 行在 LF 处结束；H:3701 CR 只允许在 LF 前 | ✓ |
| `bare_lf_trailer` | `true` | C:245–330，trailer 行与结尾空行都可以只用 LF | ✓ |
| `skip_leading_empty` | `false` | H:4402 状态行之前的空行算作无效状态行 | ✓ 拒绝（见 L1） |
| `consume_ws_lines` | `true` | H:3713 状态行后第一行以空白开头且有冒号时，作为名字以空格开头的字段保留，不参与定界，边界与「丢弃这一行」相同 | ✓；没有冒号时拒绝，见 L4、G3 |
| `unfold_obs_fold_fields` | `true` | H:4424 obs-fold 换成一个 SP | ✓（包括 `Content-Length:` 折到下一行） |
| `unfold_obs_fold_trailer` | `false` | C:264 trailer 不展开；以空白开头的行只在字段节至少有两行字段时被当作独立的一行接受 | ✓ 拒绝；另一种情况见 G2 |
| `te_with_cl` | `true` | H:3679 chunked 优先，Content-Length 作废 | ✓；不关闭连接，见 C3 |
| `cl_duplicates` | `true` | H:3096–3130 `2, 2` 和重复的同值行都当作一个长度；值不同则失败 | ✓ |
| `te_in_http10` | `true` | H:3480 不看版本就解 chunked；HTTP/1.0 默认读完关闭（H:3641），带 `keep-alive` 时复用（C3） | ✓ |
| `other_codings` | `true` | E:817–934 `identity` 被跳过，第二个 `chunked` 被忽略，所以 `identity, chunked`、`chunked, chunked` 都由最后的 chunked 定界，与这个取值一致；curl 不会解的 coding（`gzip` 等）让传输失败，记为限制 L2。PR #83 取 `false`，把 `chunked, chunked` 记成偏差 C11，是错的（`curl_note_te_twice`、`curl_note_te_identity_chunked`） | ✓ |
| `bare_cr_*` | `false` | H:3701、C:264 “Carriage return found in header” | ✓ 拒绝 |
| `nul_sp_*` | `false` | H:3707 “NUL byte in header” | ✓ 拒绝 |
| `ctl_fields` / `ctl_trailer` | `true` | 不检查，其他 CTL 留在值里 | ✓ |
| `chunked_params` | `false` | E:836–847 `chunked;a=b` 不等于名字 chunked，按未请求的 coding 失败 | ✓ 拒绝 |
| `ws_colon` | `false` | H:3034 按前缀 `Name:` 识别，`Name :` 既不拒绝也不去掉空白 | 见 C5 |
| `lenient_status_line` | `true` | H:4142–4228 版本和状态码之间允许一个 HTAB；状态码后面可以直接是行尾 | ✓；其余见 L1、C4 |
| `lenient_request_line`、`userinfo_ok`、`comp_params` | `false` | 只在请求方向有意义 | |

偏差词汇上：`curl_cdev` 选 `ext_skip`（扩展部分不检查）、不选 `trailer_skip`（trailer 行要过和字段行一样的检查），`size_limit` 记为 2^63 − 1（C:142 至多 17 位十六进制数字，值放进 `curl_off_t`）。`curl_cdev` 还开了 `ext_to_lf`（chunk 行读到 LF，C1）和 `data_crs`（数据后任意多个 CR，C2），由 `XChunkedL` 读。`curl_hdev` 只开 `keep_bad_names`（名字不合法也保留，C6），见 G6。

## 偏差：curl 读法与任何 RFC profile 都不同

「定理」一栏是 `CurlRespDev.v` 里的名字；每条见证也在 curl 8.24.0 上实测复现过。「类」一栏见下一节：**A** = curl 接受、每个 RFC profile 都拒绝；**B** = 两边都接受，但切出的字节不同；**K** = 只影响连接是否复用。

| # | 行为 | 见证 | 定理 | 依据 | 类 |
| --- | --- | --- | --- | --- | --- |
| C1 | chunk-size 行在十六进制数字之后一直跳到 LF：扩展不检查，可以只用 LF 结束，中间可以有裸 CR | `2 junk!\r\n`、`2\n`、`2\rX\n` | `curl_dev_ch_ext_junk`、`_ch_size_lf`、`_ch_size_cr` | C:140–196 | A |
| C2 | chunk 数据之后允许一串 CR 再接 LF，也可以只有 LF；last-chunk 行同样只要 LF | `hi\n`、`hi\r\r\n`、`0\n\n` | `curl_dev_ch_data_lf`、`_ch_data_crcr`、`_ch_last_lf` | C:230–243 | A |
| C3 | 连接该关的时候没有关：HTTP/1.0 带 Transfer-Encoding；TE 与 CL 并存；HTTP/1.0 先 `close` 后 `keep-alive`；HTTP/1.0 的 `keep-alive x`；HTTP/1.1 的 `Connection: ,close`（开头的逗号让 curl 看不到后面的 `close`） | 见定理 | `curl_dev_10_te_keep`、`_te_cl_keep`、`_10_close_keep`、`_10_keep_x`、`_11_comma_close`：curl 复用，**每个** profile 都关闭 | H:3173、H:3480–3498、H:3679、H:1366–1423 | K |
| C4 | 三位状态码后面不检查：`200OK` 读成 200，`2000` 读成 200 | `HTTP/1.1 200OK`、`HTTP/1.1 2000 OK` | `curl_dev_code_glued`、`_code_four` | H:4166–4173 | A |
| C5 | 名字与冒号之间有空白时不识别这个字段：`Content-Length : 2` 被当作未知字段，内容读到关闭 | `Content-Length : 2` 后跟 `AFTER` | `curl_dev_ws_colon`：curl 读到关闭，`rlenient`（`ws_colon`）读 2 字节后停在 `AFTER` | H:3034–3039 | B（只对 `ws_colon` 的 profile） |
| C6 | 字段名、trailer 名和原因短语都不检查：`a@b: 1`、`X Y: 1`、`: 1`、原因短语里的 CTL 都接受 | `a@b: 1`、`HTTP/1.1 200 O\x01K` | `curl_dev_bad_name`、`_name_sp`、`_empty_name`、`_reason_ctl` | H:3697–3724 | A |
| C7 | Content-Length 超出 2^63 − 1 时不报错，忽略这一行并读到关闭；旁边另有一个正常的 Content-Length 时（前后都行）用那一个 | `Content-Length: 99999999999999999999` | `curl_dev_cl_overflow`、`_cl_5_overflow`、`_cl_overflow_5`（只陈述 curl 一侧：规范用一元自然数，算不动 10^20） | H:3104–3111 | A（RFC 收方要么拒绝，要么等 10^20 字节） |
| C8 | transfer coding 名字去掉的是末尾所有「不大于 SP」的字节，而 `char` 有符号，所以 0x80–0xff 也算：`chunked` 后跟 VT 或 0x80 仍是 chunked | `chunked\x0b`、`chunked\x80` | `curl_dev_te_vt`、`_te_x80` | E:836–838 | A |
| C9 | 没有要求升级时收到 101，curl 把它当最终响应，之后的字节都是它的内容 | `101` + 空行 + 一个完整的 200 | `curl_dev_101`：每个 profile 的 `Exchange` 都读出 `[101; 200]` | H:3810–3814 | B（交换层） |
| C10 | 状态行以 `HTTP/`（大小写不敏感）开头但没按 1.x 解析出来时，读成 **HTTP/1.0 200**：`HTTP/2.0 404 …`、`HTTP/2 404`（无原因短语）、`http/1.1 500 …` 都报告 200；`HTTP/2 404 X` 则失败 | 见定理 | `curl_dev_h2_404`、`_h2_404_bare`、`_lower_500` | H:4202–4210、H:2984–3003 | A（但改变状态码：错误响应被当作成功，`--fail` 不失败） |
| C12 | 连接在字段节中途关闭，curl 把已收到的部分当作完整响应并返回成功：`404` 截断后退出码 0；最后一行没收完时根本不经过 `Curl_verify_header`（NUL 也接受）；`HTTP/1.1 100 Continue\r\n` 后关闭得到「成功，状态 100」 | `HTTP/1.1 404 Not Found\r\nX: 1\r\n` 后关闭 | `curl_dev_trunc_404`、`_trunc_nul`、`_trunc_100` | H:1634–1660；transfer.c:282 | A（RFC 9112 §8：不完整的报文必须记为不完整） |
| C13 | **新发现。** `Transfer-Encoding: chunked` 一行之后另一行 `Transfer-Encoding: identity`：curl 仍按 chunked 解（`identity` 在 chunked 之后才被检查，而检查只在同一行内生效），RFC 收方看到最后的 coding 是 identity，读到关闭 | 两行 TE，内容 `2\r\nhi\r\n0\r\n\r\nTAIL` | `curl_dev_te_chunked_identity`：curl 读出 `hi`、剩下 `TAIL`；**每个** profile（包括 strict）读出整段字节 | E:879–901 | **B（对所有 profile）** |
| C14 | **新发现。** 空的 `Transfer-Encoding:` 值：curl 读到关闭，并且忽略 Content-Length | `Transfer-Encoding: ` + `Content-Length: 2` | `curl_dev_te_empty` | H:3480–3498 | A |

原来的 C11（`chunked` 出现两次只解一次）不是偏差：`other_codings = true` 的 profile 也只按最后一个 chunked 定界，见说明 N6。

## 偏差的分类

有了模型以后，「改变边界」可以说得准确：

- **A 类（C1、C2、C4、C6、C7、C8、C10、C12、C14）**：curl 接受，而**每一个** response profile 都拒绝（定理对 `RProfile` 全称量化）。这些字节不会被 curl 和任何 RFC 收方切成两种样子；只有放在一个同样偏离 RFC 的中间方后面才可能不一致。C1、C2、C4、C10 还被一致性定理覆盖：两边都接受的状态行和 chunked 内容一定读法相同。
- **B 类（C5、C9、C13）**：两边都接受，切法不同，是真正的边界冲突。C5 只对选了 `ws_colon` 的 profile 成立（RFC 9112 §5.1 要求代理去掉冒号前空白再转发）；C9 在交换层；**C13 对每一个 profile 都成立，包括 strict**：RFC 收方把 `2\r\nhi\r\n0\r\n\r\nTAIL` 整段当作内容，curl 只看到 `hi`，同一次读到的 `TAIL` 被丢弃，连接还会复用（N1）。一个按 RFC 转发的中间方和 curl 之间，两边看到的内容不同。
- **K 类（C3）**：只影响连接是否复用。

PR #83 把 C1、C2、C7、C8、C11 也记为「改变边界」，依据是「把裸 CR 当行尾的实现」之类的假想实现；按 RFC profile 衡量，它们都是 A 类（C11 根本不是偏差）。

## 和服务器侧偏差的对照

`diff/curl.py` 的 `servers` 语料把 nginx、HAProxy 文档里记录的响应方向见证直接发给 curl，以及按 `NgxFwd.v`、`HapFwd.v` 的转发结果构造它们转发后的字节。结论是实测得出的：

| 服务器侧偏差 | curl 收到后 | 与 RFC 客户端相比 |
| --- | --- | --- |
| nginx 原样转发带内容的 100（`ngx_fwd_dev_1xx_split`）：`100 Continue` 后面跟着上游写在 100 的「内容」里的一个完整响应，再后面才是上游真正的最终响应 | curl 按 RFC 忽略 1xx 的 Content-Length，读出 100，再把那段内容读成最终响应（示例里是 `200`、`Content-Length:0`）；真正的 `404` 成了多余字节，连接关闭。**用户看到的是 200** | 与 `rstream rstrict` 完全一致：这就是定理所说的「每个 RFC 客户端都读出一个额外的响应」，curl 没有、也不可能额外防御 |
| nginx 接受上游带 Content-Length 的 100（`ngx_resp_dev_1xx`），直接发给 curl | 读出 100 后把 `hi` 当状态行，“Invalid status line”，失败 | 与规范一致（拒绝） |
| nginx 转发 204 时带上游的 Content-Length（`ngx_fwd_dev_204_cl`） | 204 没有内容，后面的字节是多余字节，关闭连接 | 一致 |
| nginx 的 HTTP/0.9 回退、`HTTP/1.1 2 00`、重复状态行（`ngx_resp_dev_09`、`_sp_code`、`_iis`） | 都失败：默认不接受 0.9；`2 00` 不是三位数字；状态行重复没有冒号 | 一致（拒绝） |
| nginx 保留名字不合法的字段（`ngx_resp_dev_bad_name`） | 接受并保留 | 与 nginx 同一类宽松（C6），不改变边界 |
| HAProxy 接受响应前的 CRLF（`hap_resp_dev_lead_crlf`） | 失败 | curl 更严（L1） |
| HAProxy 接受原因短语里的 CTL（`hap_resp_dev_reason_ctl`） | 接受 | 与 HAProxy 同一类宽松（C6） |
| HAProxy 接受 `HTTP/2.0 200 OK`（`hap_resp_dev_v2`） | 接受，但读成 HTTP/1.0 200（C10）；换成 `HTTP/2.0 404` 也读成 200 | curl 比 HAProxy 更偏：HAProxy 保留状态码，curl 改成 200 |
| HAProxy 把 HTTP/1.0 的 chunked 上游原样以 1.0 转发并带 `keep-alive`（`hap_fwd_dev_version`） | 解 chunked，读出 `a`，**复用连接** | RFC 要求关闭（C3）；严格客户端拒绝。HAProxy 与 curl 这里都偏离 RFC，但两边都保持连接，所以它们之间不会错位 |

## 限制：profile 接受、curl 拒绝

限制不是偏差：curl 让传输失败，不会挪动边界。定理都是「curl 拒绝，而 `rstrict`（或 `curl_rprofile`）接受」。

| # | 行为 | 见证 | 定理 | 源码 |
| --- | --- | --- | --- | --- |
| L1 | 状态行：版本只认 `HTTP/1.0`、`HTTP/1.1`；版本与状态码之间恰好一个 SP 或 HTAB；不能有前导空白或前导空行；裸 CR 不算空白；状态码小于 100 失败 | `HTTP/1.1  200`、`HTTP/1.2 200`、`HTTP/1.1 099` 等 | `curl_lim_two_sp`、`_http12`、`_code_099` | H:4142–4228、H:3991、H:3701 |
| L2 | chunked、identity 以外的 transfer coding（包括 `gzip` 单独出现、`gzip, chunked`）失败；RFC 要求按「读到关闭」处理或解码 | `Transfer-Encoding: gzip` | `curl_lim_te_gzip`、`_te_gzip_chunked` | E:850–867、E:879–892 |
| L3 | chunk-size 至多 17 位十六进制数字（前导零也算） | `000000000000000002` | `curl_lim_ch_18` | C:142 |
| L4 | 状态行后第一行以空白开头又没有冒号：“Header without colon” | ` junk` | `curl_lim_ws_nocolon` | H:3713–3721 |

## 说明：与 RFC 一致、但值得记下的行为

| # | 行为 | 依据 |
| --- | --- | --- |
| N1 | chunked 内容之后，同一次读到的多余字节被丢弃，连接仍复用（不当作下一个响应）。Content-Length 内容之后的多余字节则让连接关闭（S:269–279） | C:456–461；RFC 9112 §9.2「不得当作有效响应」，两种处理都满足 |
| N2 | 1xx（101 以外）的 Content-Length 和 Transfer-Encoding 被忽略，1xx 之后接着读下一个状态行；HTTP/1.0 的 1xx 让连接在最终响应之后关闭 | H:3645、H:3095、H:3481 |
| N3 | `Connection` 按逗号分隔的 token 匹配 `close`（`closed` 不算） | H:1366–1423 |
| N4 | HTTP/1.1 响应既无 Content-Length 也无 chunked 时读到关闭并关闭连接 | H:4011–4017 |
| N5 | 收到 HTTP/1.0 响应后，curl 对同一主机的下一个请求改用 HTTP/1.0 | RFC 9110 §2.5 允许 |
| N6 | `chunked` 出现两次（`chunked, chunked` 或两行）只解一次；`identity, chunked` 跳过 identity。两者都与 `other_codings = true` 的 profile 读法相同（`curl_note_te_twice`、`curl_note_te_identity_chunked`）。PR #83 把前者记成偏差 C11 | E:879–901 |

## curl 发出的请求

响应实测期间服务器收到的 4851 个请求和 20 个选项探针（`REQ_PROBES`）都用 `spec strict` 解析，再用 `client_ok` 检查：

- curl 自己生成的请求（GET、HEAD、`-d`、`-T` 小文件、`-T` 大文件带 `Expect: 100-continue`、`OPTIONS *`、DELETE、Range、`--compressed`、`--tr-encoding` 的 `TE: gzip` 加 `Connection: TE`、自定义字段）全部被 `spec strict` 接受，HTTP/1.1 的全部满足 `client_ok`。HTTP/1.0 请求（N5 和 `--http1.0`）与 chunked 上传被 `spec strict` 接受，但 `ser_ok` 只覆盖用 Content-Length 定界的 HTTP/1.1 请求，`client_ok` 判不了它们（G8）。
- **调用者给的字符串原样上线。** `-H` 的值和 `-X` 的方法里的 CR、LF 不做检查：`-H $'X: a\r\nInjected: 1'` 发出两行字段；`-H $'X: a\nInjected: 1'` 发出一个裸 LF，`spec strict` 拒绝，而接受裸 LF 的服务器读出两个字段；`-X $'GET /x HTTP/1.1\r\nX:'` 改写了整条请求行。`-H 'Host:'` 去掉 Host，`spec strict` 回 400。这是 libcurl 的约定（`CURLOPT_HTTPHEADER`、`CURLOPT_CUSTOMREQUEST` 的文档都说由应用负责），不是 curl 的偏差，但意味着「curl 发出的请求合法」只对 curl 自己生成的部分成立。

## 实测

`diff/curl.py` 起一个本地服务器，每段响应各服务两次：

- `eof`：服务器写完字节就关闭，curl 取一个 URL，对照 `rstream curl_rprofile true`；
- `keep`：服务器写完字节后保持连接，curl 紧接着取第二个 URL：在同一连接上收到第二个请求就回 299，在新连接上回 298，对照 `rstream curl_rprofile false`（规范说保持且后面没有字节时应是 299，说关闭时应是 298，说还在等时 curl 应超时）。

比较 curl 的退出码、状态码序列（`-D` 的 1xx 加上 `%{http_code}`）、内容，以及第二个请求走的连接。curl 在规范会保持的连接上主动关闭不算差异（RFC 9112 §9.3）；连接没关闭时 curl 提前判定失败，只要同样的字节在连接关闭后规范也拒绝，也不算差异（`RAllowed` 允许）。

| 语料 | 来源 | 响应数 |
| --- | --- | --- |
| curl | `diff/curl.py` 的 `CURL`：每个决策点、每条偏差和限制各至少一个，`CurlRespDev.v` 的每条见证 | 118 |
| servers | nginx、HAProxy 响应方向偏差的见证（上一节的表） | 13 |
| gen | 随机生成的响应（状态码、版本、CL/chunked/关闭、trailer、1xx、多余字节），三分之二再做一到两次单字节变异，`--n 1500 --seed 7` | 1500 |

结果（`diff/results/curl/report.md`）：

| 语料 | 模式 | 一致 | 不一致 |
| --- | --- | --- | --- |
| curl | eof | 79 | 内容不同 1，curl 更宽 27，curl 更严 10，状态码不同 1 |
| curl | keep | 78（另有 curl 主动关闭 1） | 连接被复用 7，curl 更宽 21，curl 更严 11 |
| servers | eof | 9 | curl 更宽 3，curl 更严 1 |
| servers | keep | 8 | 连接被复用 1，curl 更宽 3，curl 更严 1 |
| gen | eof | 1307 | curl 更宽 180，curl 更严 10，状态码不同 3 |
| gen | keep | 1418（另有 curl 主动关闭 11） | 连接被复用 15，curl 更宽 44，curl 更严 12 |

1631 段响应、3262 次运行里的 351 处不一致全部由 `diff/curl.py` 的分诊规则解释（规则只看发出的字节和两边的结果，对应上面一张表的一行），没有 `unexplained`：

| 规则 | 次数 |
| --- | --- |
| C1/C2 chunk 行 | 18 |
| C3 该关闭时复用（HTTP/1.0 + TE 4，TE + CL 2，Connection 读法 3） | 9 |
| C4 状态码后不检查 | 19 |
| C5 冒号前空白 | 4 |
| C6 名字与原因短语不检查 | 108 |
| C7 Content-Length 溢出 | 5 |
| C8 coding 名字的尾部字节 | 4 |
| C9 未要求的 101 | 106 |
| C10 `HTTP/` 回退成 200 | 8 |
| C12 字段节中途关闭 | 11 |
| C13 chunked 之后另一行 identity | 2 |
| C14 空的 Transfer-Encoding | 1 |
| L1 状态行 | 28 |
| L2 transfer coding | 8 |
| L3 chunk-size 位数 | 2 |
| L4 空白开头无冒号 | 4 |
| N1 chunked 之后的多余字节 | 14 |

C6、C9 的次数大，是因为生成器常产生 101 和单字节变异出的坏名字；它们各自只是一条规则。

**这轮实测改正了读源码时的三个判断。** 读 H:4142 的状态行代码时以为 `HTTP/2.0 …` 会以 “Unsupported HTTP version” 失败，实测它被读成 200，回头才看到 H:4202 的别名回退（C10）；以为 trailer 里以空白开头的行总被当作续行接受，实测它在字段节只有一行字段时失败，原因是 `Curl_verify_header` 用的是字段节的行计数（G2）；没有想到连接在字段节中途关闭也算成功，是变异语料里一个以 `\r` 结尾的 304 暴露的（C12）。

**写模型又改正了四处。** 逐段对照源码写 `Curl_build_unencoding_stack` 时发现 `identity` 的检查只在同一行内看是否已有 chunked，于是有了 C13，C14 也是这一段里找到的；同一段说明 `chunked, chunked` 与 `other_codings = true` 的读法相同，原来的 C11 撤销；`Curl_compareheader` 在空 token 处停止扫描，于是有了 C3 的 `Connection: ,close`；`Curl_http_done` 冲掉半行时不调用 `Curl_verify_header`，于是有了 C12 的 NUL 见证。这些都回到真实的 curl 上复现了，并加进了 `CURL` 语料。

复现：

```sh
nix develop --command dune build                    # 抽取 spec，编出 fvh_resp
git clone --depth 1 --branch curl-8_24_0 https://github.com/curl/curl /tmp/curl
cmake -S /tmp/curl -B /tmp/curl/build -DCURL_ENABLE_SSL=OFF -DUSE_NGHTTP2=OFF \
  -DUSE_LIBIDN2=OFF -DCURL_USE_LIBPSL=OFF -DCURL_BROTLI=OFF -DCURL_ZSTD=OFF \
  -DCURL_USE_LIBSSH2=OFF -DCURL_DISABLE_LDAP=ON -DBUILD_TESTING=OFF
cmake --build /tmp/curl/build -j8
python3 diff/curl.py --curl /tmp/curl/build/src/curl --n 1500 --seed 7   # 约 1.5 分钟
```

## schema 表达不了的地方

| # | 缺口 | 现在怎么处理 | 可能的扩展 |
| --- | --- | --- | --- |
| G1 | `lenient_status_line` 是一个布尔。curl 只接受恰好一个 SP/HTAB，不接受前导空白和作为空白的裸 CR，却又不检查状态码之后的字节 | 取 `true`，多出来的部分记为限制 L1，少检查的部分记为偏差 C4 | 把状态行的 RFC 取值改成「分隔空白的字节类 × 个数 × 是否允许首尾空白」，与 Tomcat 的 G1（请求行）同一个扩展 |
| G2 | trailer 里以空白开头的行：字段节有两行以上字段时被接受为独立的一行，否则失败。行为取决于字段节的行数，不是 trailer 自己的选择 | 取「拒绝」，另一种情况在分诊里单列 | 不值得进 schema；更像 curl 的缺陷 |
| G3 | 状态行后第一行以空白开头：有冒号就保留，没有就失败。`consume_ws_lines` 只有「拒绝」和「丢弃」两种取值 | 取 `true`（边界与丢弃相同），没有冒号的情况记为限制 L4 | 同 G5 的「限制」层 |
| G4 | `ChunkDev.ext_skip` 只跳到 CRLF 的 CR；curl 跳到 LF，裸 CR 和裸 LF 都在其中（C1），数据之后的 CR 串（C2）也没有词汇 | 取 `ext_skip = true`，C1、C2 只在本文登记 | **已补**：`ChunkDev` 加了 `ext_to_lf`、`data_crs`，由 `Deviation.XChunkedL` 读（都关时等于 `XChunked`，`xchunkedl_off`），`curl_cdev` 两个都开 |
| G5 | 没有「限制」层（拒绝 RFC 允许的输入），与 Tomcat 的 G3 相同 | 写进限制表 | **已部分补上（#78）**：`theories/Schema.v` 加了限制层（`Limit`、`LimSite`、`limit_only_rejects`、`limit_keeps_agreement`、`lstream_prefix`），响应方向也有条目（`LStatusRange`、`LNoContentLength`）；curl 的取值也已列出：`Schema.curl_limits`（L1 记为 `LStatusVersion`、`LStatusLineWs`、`LStatusRange`，L2 `LTeNotChunked`，L3 `LChunkSizeDigits`，L4 `LWsLineNoColon`） |
| G6 | `HeaderDev` 对不合法的名字只有「拒绝」和「丢弃」（`ignore_bad_names`）；curl 是「保留」 | `curl_hdev = rfc_hdev`，C6 只在本文登记 | **已补**：`HeaderDev.keep_bad_names`，`curl_hdev` 打开它；只影响内容 |
| G7 | 交换层的三个选择不在 `RProfile` 里：未要求的 101 当最终响应（C9），无法解析的 `HTTP/` 行当 200（C10），字段节中途关闭当完整（C12）。`Exchange`、`interim_up` 和 `RAllowed` 对它们只有一种读法 | 只在本文登记 | 给 `RProfile` 加交换层的决策点：意外 101 的处理、不完整响应的处理 |
| G8 | 请求方向的 `ser_ok`/`client_ok` 只覆盖用 Content-Length 定界的 HTTP/1.1 请求，curl 的 HTTP/1.0 请求和 chunked 上传判不了 | 只用 `spec strict` 检查它们 | 让 `ser` 支持 chunked 与 HTTP/1.0 |
| G9 | 「多余字节」的处理取决于 TCP 怎样分段：chunked 之后同一次读到的字节被丢弃（N1），之后才到的字节会留在连接上；规范的 `rstream` 没有「读」的粒度 | 实测只覆盖同一次写出的情况 | 在流模型里加上读边界，或把「空闲连接上有数据就不复用」作为连接层的一条规则 |

## 配置会改变什么

默认选项下上面的结论成立。下列选项会改变 profile：

- `--http0.9`（`CURLOPT_HTTP09_ALLOWED`）：第一行不以 `HTTP/` 开头时整个响应当作内容（与 nginx 的 HTTP/0.9 回退同类），只在新连接的第一个响应上。
- `CURLOPT_HTTP200ALIASES`：别名开头的行读成 HTTP/1.0 200，C10 的回退正是这条路径。
- `--tr-encoding`（`CURLOPT_TRANSFER_ENCODING`）：发 `TE: gzip`，并解 `gzip`、`deflate` 等 transfer coding，L2 的一部分变成接受。
- `--raw`（`CURLOPT_HTTP_TRANSFER_DECODING` 为 0）：chunked 原样交给应用，但仍按 chunked 定界。
- `--ignore-content-length`（`CURLOPT_IGNORE_CONTENT_LENGTH`）：忽略 Content-Length，读到关闭。
- `-f`/`--fail`：只改变 4xx/5xx 的退出码；C10 让伪装成 200 的错误响应绕过它。

## 与 C 代码的对接（VST）

`implementations/curl/` 用 VST 2.17（CompCert 3.18 的 Clight 语义）把模型的几段和 curl 的 C 代码连起来：读数的 `str_num_base` 及其调用方、`http_header_c` 里读 Content-Length 值的循环、逐行检查的 `Curl_verify_header`，以及 chunk 解码器 `httpchunk_readwrite`。所有拷出的 C 代码都在一个文件 `implementations/curl/c/curl.c` 里，各段的出处写在文件头。

### `str_num_base`

| 项 | 内容 |
| --- | --- |
| C 代码 | `implementations/curl/c/curl.c`：`lib/curlx/strparse.c:161–216` 的 `str_num_base` 与 `curlx_hexasciitable`，逐字拷贝（与 tag 源码 diff 只差一个空行）；`DEBUGASSERT` 按发布构建展开成空语句，`curl_off_t` 取 64 位 |
| 规格 | `str_num_base_spec`：`base` 为 10 或 16，`base ≤ max ≤ 2^63 − 1`，`*linep` 指向以 NUL 结尾的字节串 `s`。函数返回 `res_code (model base max s)`，`*nump` 写成模型给出的数（出错时为 0），`*linep` 前进模型消耗的字节数（出错时不动），字节串和表不变 |
| 定理 | `body_str_num_base : semax_body Vprog Gprog f_str_num_base str_num_base_spec`（`implementations/curl/proofs/verif_strnum.v`），`Qed`，没有 `admit`；`Print Assumptions` 只列出 VST 自身用到的经典逻辑和外延性公理 |
| 模型侧 | `model base max s = CurlCore.str_num_base (Z.to_N base) (Z.to_N max) (map cb s)`，就是 `CurlResp` 读 Content-Length（`str_numblanks`）和 chunk 解码器读 chunk-size 时调用的同一个定义 |
| 构建 | `nix develop .#vst`，`implementations/curl/setup.sh`（下载并编译 CompCert 与 VST，约一小时），然后 `make -C vst`。CI 不跑这一步；`Makefile` 把 `theories/Bytes.v`、`CurlCore.v` 原样拷过去用 Rocq 9.2 重新编译，所以证明针对的是仓库里同一份模型源码 |

证明覆盖了 C 代码里所有分支：首字符不是数字时返回 `STRE_NO_NUM`；`max < base` 的特殊分支在前提下不可达（curl 的两个调用点都传 `CURL_OFF_T_MAX`）；主循环里 `num <= cutoff` 时直接累加，否则比较 `num > (max - n) / base`，成立就返回 `STRE_OVERFLOW`。溢出判定精确：返回 `STRE_OVERFLOW` 当且仅当数字串的值超过 `max`，并且循环中的 64 位乘加都不会回绕。这把 C7 的「超过 2^63 − 1 就当作无效 Content-Length」和 `size_limit = 2^63 − 1` 从实测结论变成了关于 C 代码的定理（在 Clight 语义和 CompCert 编译正确的前提下）。

`base = 8` 的路径 curl 读响应时不用，没有证。

### 读数的调用方（`implementations/curl/proofs/verif_strparse.v`）

`implementations/curl/c/curl.c` 里还逐字拷了 `lib/curlx/strparse.c` 中读 Content-Length 时经过的几个函数：`curlx_str_number`（220–223）、`curlx_str_hex`（228–231）、`curlx_str_numblanks`（245–249）、`curlx_str_single`（143–150）、`curlx_str_newline`（254–262）、`curlx_str_passblanks`（335–339），以及 `curl_ctype.h` 的 `ISBLANK`、`ISNEWLINE`。

| 函数 | 定理与规格 |
| --- | --- |
| `curlx_str_number`、`curlx_str_hex` | `body_str_number`、`body_str_hex`：就是 `str_num_base` 取 10 或 16 |
| `curlx_str_passblanks` | `body_str_passblanks`：指针前进 `nblank s`，即开头 SP/HTAB 的个数；`dropb_cb` 证明剩下的字节就是模型的 `CurlCore.drop_blanks` |
| `curlx_str_numblanks` | `body_str_numblanks`：返回码和写出的数由 `CurlCore.str_numblanks` 给出；成功时指针停在数字之后，出错时停在空白之后 |
| `curlx_str_single`、`curlx_str_newline` | `body_str_single`、`body_str_newline`：看第一个字节：是给定的字节（`single`）或 CR、LF（`newline`）就前进一格并返回 0，否则返回 `STRE_BYTE`（`STRE_NEWLINE`）且不动 |

### Content-Length 的值（`implementations/curl/proofs/verif_clength.v`）

| 项 | 内容 |
| --- | --- |
| C 代码 | `implementations/curl/c/curl.c` 里的 `http_header_c_cl`：`http_header_c` 的前两行（`lib/http.c:3086–3087`）和读 Content-Length 值的 `if(v) { do { ... } while(1); }`（3097–3133），逐字拷贝，放进一个从 `v` 指向 `Content-Length:` 之后开始的函数。周围补的：`struct Curl_easy` 等只留循环用到的字段（`req.size`、`req.maxdownload`、`set.max_filesize`、`conn->bits.close`）；`streamclose` 写成置 `conn->close`，这就是 `Curl_conncontrol(conn, CONNCTRL_STREAM_CLOSE)` 在不复用的 HTTP/1.1 连接上做的事；`failf`、`infof` 展开成空语句 |
| 规格 | `http_header_c_cl_spec`：`v` 指向以 NUL 结尾的字节串 `w`，`k->size` 和关闭位来自模型状态 `h`，`max_filesize` 取默认值 0。函数返回 0 当且仅当 `cl_res w h`（即 `CurlCore.cl_loop`）给出 `Some h'`，这时 `k->size` 与关闭位就是 `h'` 的；否则返回 8 |
| 定理 | `body_http_header_c_cl`，`Qed`，没有 `admit`；只用 VST 自身的公理。`cl_res_resp` 把它接到 `CurlResp` 里的调用 `cl_loop (length hd) (skipn 15 hd) h`（`cl_loop_fuel`：燃料多于值的长度后结果不变） |

循环的每一种走法都对上了模型：数字溢出时关闭连接并返回成功（C7）；没有数字时失败；数与先前记下的长度不同时失败；数后面跟着逗号时继续读下一个元素；跟着 CR 或 LF 时记下长度并结束；跟着别的字节（包括行在空白后就结束）时失败。为此把 `hst`、`set_size`、`set_close` 和 `cl_loop` 从 `CurlResp.v` 挪进了 `CurlCore.v`（定义原样不变），让 Rocq 9.2 下的 VST 也能编译它们。

`theories/CurlRespFull.v` 的 `cl_line`、`cl_value` 是在这个 `cl_loop` 上证的，所以 `curl_resp_agree` 里 Content-Length 这一段现在从 RFC 一直接到了 C 代码。

没有覆盖的：`http_header_c` 里找 `Content-Length:` 前缀的 `HD_VAL`、`http_bodyless`/`ignorecl` 的判断、`max_filesize` 非 0 的分支（命令行 `--max-filesize`）。chunk 解码器见下一节。

### `Curl_verify_header`

| 项 | 内容 |
| --- | --- |
| C 代码 | `implementations/curl/c/curl.c`：`lib/http.c:3697–3725` 的函数体逐字拷贝（http.c 的 sha256 记在文件头）。周围只补了它读到的东西：`struct Curl_easy` 里它只读 `req.headerline` 一个 `int` 字段（`lib/request.h:94` 的类型），`failf` 只写错误缓冲区和日志，这里展开成空语句；`memchr` 用一个按 C 标准含义写的循环代替库函数，它的正确性也在同一个文件里证明 |
| 规格 | `verify_header_spec`：`hd` 指向 `hdlen ≥ 1` 个字节 `cs`（curl 只对至少含一个 LF 的整行调用它），`headerline` 是任意 `int`。函数返回 0（`CURLE_OK`）当且仅当 `CurlCore.verify_header (map cb cs) (Z.to_nat headerline)` 为真，否则返回 8（`CURLE_WEIRD_SERVER_REPLY`）；两块内存都不变 |
| 定理 | `body_Curl_verify_header` 与 `body_memchr`，`Qed`，没有 `admit`；`Print Assumptions` 与 `str_num_base` 相同，只有 VST 自身的经典逻辑和外延性公理 |
| 中间步骤 | `cverify` 按 C 的顺序写出检查（先 CR，再 NUL，再 `headerline < 2`，再续行，最后冒号）；`cverify_ok` 证明它等于模型里按合取写的 `verify_header`。`size_t` 的 `hdlen - 2` 在 `hdlen = 1` 时回绕成 2^64 − 1，证明按 64 位无符号比较处理，对应模型里的 `hdlen <? 2` 分支 |

模型里写成合取的 `verify_header` 与 C 的检查顺序不同：C 只在 NUL 之前找 CR，模型在整行里找。证明说明两者给出同一个结果，因为有 NUL 时两边都返回失败。这一步原来只靠读源码和差分测试。

### chunk 解码器 `httpchunk_readwrite`（`implementations/curl/proofs/verif_chunk.v`）

| 项 | 内容 |
| --- | --- |
| C 代码 | `implementations/curl/c/curl.c`：`lib/http_chunks.c:108–375` 的 `httpchunk_readwrite`、`Curl_httpchunk_reset`（85–94）、`Curl_httpchunk_read`（398–404），`lib/curlx/dynbuf.c` 的 `curlx_dyn_reset`、`curlx_dyn_ptr`、`curlx_dyn_len`，`lib/curlx/warnless.c` 的 `curlx_sotouz`，都逐字拷贝；`struct Curl_chunker`、`struct dynbuf` 按 `http_chunks.h`、`dynbuf.h` 原样写出，位域写成 `unsigned char` |
| 规格 | `readwrite_spec`：从任意满足 `ch_rep` 的解码器状态、任意长度的输入 `bs` 出发，返回时解码器处在 `chunk_run` 给出的状态，下游 writer 收到的正是模型输出的数据字节和 trailer 行（`sink`），`*pconsumed` 是模型消耗的字节数；模型失败时返回非 0，否则返回 0 |
| 定理 | `body_httpchunk_readwrite`，以及 `body_reset`、`body_dyn_*`、`body_sotouz`，`Qed`，没有 `admit` |
| 中间步骤 | `chunk_steps.v`：C 循环的一次迭代可能不消耗字节（读完 chunk-size 后转到 `CHUNK_LF`、trailer 行结束等），`at_byte` 把同一字节上的若干次迭代对到模型的 `chunk_byte`；`run_data_piece` 把 C 一次写出的一段数据对到模型逐字节的 `ChData` |

证明覆盖的 C 行为：十六进制数字超过 17 位（`CHUNK_MAXNUM_LEN`）时失败；没有数字或 `curlx_str_hex` 报溢出（超过 2^63 − 1）时失败；chunk-size 之后到 LF 之间的字节一律跳过；数据按 `min(datasize, blen)` 成段写出；数据之后的 CR 跳过，其他字节失败；trailer 行逐字节追加到 dynbuf，超过 4096 字节（`DYN_H1_TRAILER`，含 CRLF 和 NUL）时失败；每个 trailer 行加上 CRLF 后经过 `Curl_verify_header`，再以 `CLIENTWRITE_HEADER | CLIENTWRITE_TRAILER`（`in_connect` 时加 `CLIENTWRITE_CONNECT`）写出；最后的空行之后 `CHUNK_STOP` 要求 LF，`CHUNK_DONE` 时 `datasize` 记下剩余的字节数。

规格里假定、没有证的：`curlx_dyn_addn` 不会内存不足（只在超过 4096 时失败）；下游 writer（`Curl_client_write`、`Curl_cwriter_write`）接受每一次写入；`Curl_bump_headersize` 不报超限；`--raw`（`http_te_skip`）和 `ignore_body` 关闭。

## 整个响应的一致定理（`theories/CurlRespFull.v`）

```coq
Corollary curl_resp_agree rp eof m x codes ver code ls b tr r cl trunc resp r' c' :
  unfold_obs_fold (rp_base rp) PFields = false -> consume_ws_lines (rp_base rp) = false ->
  ws_colon (rp_base rp) = false ->
  bare_cr_chunk (rp_base rp) = false -> bare_lf (rp_base rp) PTrailer = false ->
  bare_cr_trailer (rp_base rp) = false ->
  bytes_eqb m s_CONNECT = false -> (N.of_nat (length x) <= OFF_T_MAX)%N ->
  curl_resp eof m x = CAccept codes ver code ls b tr r cl trunc ->
  Resp rp eof m x resp r' c' -> 200 <= rsp_status resp ->
  te_chunked_last (field_values s_transfer_encoding (rsp_fields resp)) ->
  codes = [] /\ trunc = false /\ rsp_status resp = code /\ rsp_body resp = b /\ r' = r.
```

curl 接受一段字节，任何满足前提的 response profile 从同一段字节读出一个 2xx 及以上的响应时，两边的状态码、内容和停止位置都相同；curl 没有看到中间响应，字段节也没有被截断（C12 不会出现）。`curl_exchange_agree` 把它推广到 `Exchange`：前面有 1xx 中间响应时，curl 报告的中间状态码列表就是 RFC 读出的那些，最终响应同上。

前提与偏差的对应：

| 前提 | 排除的偏差 |
| --- | --- |
| `te_chunked_last`：Transfer-Encoding 里出现 chunked 时，最后一个元素是 chunked | C13（`te_chunked_last_c13`：C13 的见证正好违反它；`te_chunked_last_examples` 检查了常见写法） |
| 输入短于 2^63 字节 | C7（Content-Length 溢出时 curl 忽略这一行） |
| `ws_colon = false` | C5 |
| `unfold_obs_fold`、`consume_ws_lines` 为 false | curl 把空白开头的行折进上一行；选了这两项的 profile 另有读法 |
| chunk 相关的三个 profile 选项为 false | 与 `curl_cchunked_agree` 相同 |
| 不是 CONNECT；最终状态码 ≥ 200；`curl_exchange_agree` 里没有 101 | C9 与隧道 |

证明的几步：

- `clines_fields`：RFC 的字段节（`XFields`）上，curl 的行收集 `clines` 要么因为 `Curl_verify_header` 拒绝而失败，要么结束在同一个字节，交出的每一行就是对应字段的 `name ":" value`（可能带一个 CR）。
- `te_line`、`te_value`：一行 Transfer-Encoding 被 `te_loop` 接受时，curl 加上 chunked 解码器当且仅当这一行的某个列表元素的 coding 名是 chunked；接受的行里没有引号，所以 curl 按逗号切和 RFC 的 `split_list` 一致。
- `cl_line`、`cl_value`：一行 Content-Length 被 `cl_loop` 接受、RFC 的元素都是同一个数 n 且 n 不溢出时，curl 记下的长度就是 n；空元素（RFC 自 V10 起忽略）会让 curl 失败，所以不影响结论。
- `interp_main`、`interp_bodyless`：逐行累积，得到 curl 的分帧状态与 RFC 的 `field_values` 的对应。

## 下一步

- C10 和 C12 像是 curl 的缺陷而不是有意的宽松：C10 把 `HTTP/2.0 404` 报告成 200，C12 把截断的响应报告成成功。要不要向 curl 报告，由仓库主人决定；本仓库没有对外提交任何东西。
- `str_num_base` 及其调用方、Content-Length 值的循环、`Curl_verify_header` 和 chunk 解码器 `httpchunk_readwrite` 已经用 VST 对上了 C 代码。还没对上的是行收集与折行（`http_parse_headers`）和状态行。
- G4、G7 对 nginx、HAProxy 的响应 profile 也有用，适合在 schema 里一起补。
