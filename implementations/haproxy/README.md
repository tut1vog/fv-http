# implementations/haproxy：HAProxy chunked 与 Content-Length 解析 C 代码的 VST 证明

这里用 VST 证明 HAProxy v3.5.0（commit cf7df90c）的几个 C 解析函数实现了 `model/` 里的函数。`model/` 是 HAProxy 自己的实现语义，不加载 fv-http（[`docs/iv-hap-v1.md`](../../docs/iv-hap-v1.md)）；`theories/HapChunked.v` 的 chunked 模型和 `theories/HapHeaders.v` 的 `cl_parse` 与它相同，是 `bridge/HapCandFns.v` 与 `Verif/Bridge.v` 里的定理。

| 目录 | 内容 |
|---|---|
| `model/` | 实现语义与观察：字节类、两个证明接口、请求状态、阶段调用（dune 库 `HapFV`） |
| `theories/` | C 函数对 `model/` 的 VST 证明；只有 `Verif/Bridge.v` 加载 fv-http |
| `h1/` | `h1_headers_to_hdr_list` 的 Clight 执行证明，以及标签机读成 `model/` 的头部与 trailer 阶段；`h1/theories/` 除 `model/` 外不加载本仓库的其他文件，`h1/bridge/` 另外加载参考读法，把标签机与它比较（IV-VII-A） |
| `bridge/` | 候选适配：`model/` 与手写模型的关系（dune 库 `FvHapBridge`） |
| `layers.tsv`、`iv-baseline.tsv` | 每个文件的层；实现语义的版本基线 |

工具链：Rocq 9.1.1、VST 2.17、CompCert 3.18 的 clightgen（根目录 `flake.nix` 的 `.#haproxy`，CompCert 是非自由软件，需要 `NIXPKGS_ALLOW_UNFREE=1 nix develop --impure .#haproxy`）。

```
tools/build-semantics.sh core                                # model/ 单独编译与审计（默认 nix 环境）
NIXPKGS_ALLOW_UNFREE=1 nix develop --impure .#haproxy --command make -C implementations/haproxy   # 证明 + 公理检查；`make semantics` 只做不含 fv-http 的部分
sh scripts/difftest/run.sh 300000 1                          # 去 goto 副本的差分测试
sh scripts/difftest/run_clen.sh 300000 1                     # Content-Length 副本的差分测试
```

## 证明了什么

| 定理 | 文件 | 内容 |
|---|---|---|
| `cls_spht`、`cls_tok`、`cls_ctl` | `Verif/Classes.v` | C 的 `http_char_classes` 表（src/http.c）在全部 256 个字节上的 SPHT/TOKEN/CTL 位，与 `HapOct` 的 `hc_spht`、`hc_tok`、`hc_ctl` 相同 |
| `body_hex2i` | `Verif/Verif_hex2i.v` | `hex2i` 返回 `HapOct.hc_hexv` 的值，非十六进制字符返回 -1 |
| `body_ext` | `Verif/Verif_ext.v` | `h1_parse_chunk_ext(end, ridx)` 计算 `HapChunk.xscan (XTop false)`：遇到合法结尾的 CR 返回 CR 的位置，扩展不合法返回正数，数据不够返回 0 |
| `body_line` | `Verif/Verif_line.v` | `h1_parse_chunk_size` 的 size 行部分（十六进制、2^52 上限、空 size、扩展、CRLF）计算 `HapChunk.size_line`：返回 1 时给出的 size 和行尾位置与模型相同，0 对应 `SzWait`，-1 对应 `SzBad`。`line_post_ret` 把它写成接口 `SizeRet` |
| `c_line_ok`、`c_line_complete` | `Verif/Bridge.v` | 接上 fv-http 的 `chunk_line_back`/`chunk_line_fwd`：C 代码返回 1 当且仅当输入以规范关系 `CLine` 的一行开头（RFC 9112 chunk-size 与 chunk-ext、CRLF、size 小于 2^52），且报告的 size 与行尾一致 |
| `same_hex2i` | `Verif/SameAsOriginal.v` | `hex2i` 在原样抽取和去 goto 副本里的 Clight 完全相同 |
| `body_clen` | `Verif/Verif_clen.v` | `http_parse_cont_len_header`（src/http.c:788-878）计算 `HapClen.clen_call`：对长度至少 1 的值、`not_first` 为 0 或 1、任意 `*body_len`，返回 -1 当且仅当 `clen_call` 拒绝；否则返回 1，`*body_len` 是它的值，`*value` 指向原值里的那个数字串。`not_first = 1` 时总是拒绝（重复的 Content-Length），所以 C 代码返回 0 的分支在这个配置下走不到。`clen_post_ret` 把它写成接口 `ClenRet` |
| `body_crlf`、`body_parse_chunk_size` | `Verif/Verif_buf.v`、`Verif_size.v` | `h1_skip_chunk_crlf` 与整个 `h1_parse_chunk_size`，在可以回绕的环形缓冲区上（`Ring.v`） |
| `body_parse_chunk`、`body_parse_msg_chunks`、`body_parse_msg_data` | `Verif/Verif_chunk.v`、`Verif_chunks.v`、`Verif_data.v` | 正文的一次调用是实现语义的有限步 `HapBody.BodyRun`；规范与假设的被调函数在 `BodySpecs.v`。见 [`docs/iv-hap-v3.md`](../../docs/iv-hap-v3.md) |
| `data_pre`、`data_run`、`data_done`、`ends_*` | `Verif/BodyObs.v` | 上面的合同接到请求的运行；三种结束各一个实例 |
| `same_buf`、`same_body` | `Verif/SameAsOriginal.v` | 缓冲区函数、`h1_skip_chunk_crlf`、`h1_parse_msg_chunks`、`h1_parse_msg_data` 在两份代码里的 Clight 相同 |
| `c_ext_cand`、`c_clen_cand` | `Verif/Bridge.v` | 上面两个结果读成 `HapChunked.escan` 与 `HapHeaders.cl_parse` |

`cl_parse` 的循环带燃料，`HapClen` 是按 C 代码读取顺序的结构递归；两者相同是 `HapCandFns.clen_call_cand`。

`scripts/check-assumptions.sh`（`make` 最后一步）检查没有 `Admitted`，且主要定理（对 `model/` 的 24 条，在没有 fv-http 的加载路径上检查；适配的 4 条）只依赖 VST 自身用的公理（排中律、外延性、Dedekind 实数的两条）。

这些都是部分正确性（终止没有证明），针对 x86-64 LP64。

## 可信基（TCB）

1. **抽取**。`scripts/extract.py` 逐字复制 HAProxy 的函数（`hex2i`、`b_*` 缓冲区函数、`h1_skip_chunk_crlf`、`h1_parse_chunk_ext`、`h1_parse_chunk_size`、`h1_parse_chunk`、`h1_parse_msg_chunks`、`h1_parse_msg_data`、`http_char_classes`），先核对 `scripts/upstream.sha256` 里五个源文件的哈希。前置的 `scripts/prelude.h` 把 `likely`/`unlikely` 定义成恒等、`forceinline` 定义成 `inline`、`__builtin_constant_p` 定义成 0，并给出 `struct buffer`、`struct h1m`、`struct htx` 和 `HTTP_IS_*` 宏（`h1m` 的枚举状态写成 `unsigned char`，`htx` 省去末尾的块数组）；这些替换是信任的。`scripts/epilogue.h` 只加函数指针全局量，让 clightgen 保留 static 函数。
2. **去 goto**。VST 没有 goto 规则。`scripts/mk_nogoto.py` 生成 `c/hap_chunk_nogoto.c`：`h1_parse_chunk_ext` 的 4 个 `goto out` 换成 `return -ridx`（标签后面只有这一句）；`h1_parse_chunk_size` 里 `restart:` 到 `need_more:` 之间的代码移到辅助函数 `h1_chunk_size_line`（`scripts/nogoto_chunk_size.c`），三个出口变成返回 1/0/-1；`h1_parse_chunk` 的 `switch`、落入与 `goto new_chunk` 换成依次执行的 `if`（`scripts/nogoto_parse_chunk.c`）。改动见 `scripts/nogoto.diff`。两份代码的等价性靠差分测试而不是证明：`scripts/difftest` 在 ASan/UBSan 下用随机环形缓冲区（含跨越缓冲区末尾的行）比较原版与副本，种子 1 跑 30 万例、种子 2 跑 10 万例，0 差异；三个人为变异（去掉空名字检查、把 2^52 掩码改成 0xE…、去掉反斜杠转义）分别在第 24、148、214 例被抓到。`h1_parse_chunk` 从随机状态开始同样比较（返回值、`h1m` 的全部字段、HTX 计数、交付的字节、缓冲区），0 差异；三个人为变异（size 行之后不进入数据、数据之后不进入 CRLF、错误位置加一）分别在第 9、2、1 例被抓到。
3. **clightgen** 把 C 翻译成 Clight，以及 CompCert 的 C 语义本身。
4. **规范**。`Verif/Specs.v` 里的函数规范，特别是表的初值 `cls` 取自 clightgen 输出的 `gvar_init`。
5. **Content-Length 解析的抽取与改写**。`scripts/extract.py clen` 逐字复制 `http_char_classes` 和 `http_parse_cont_len_header` 到 `c/hap_clen.c`，前置 `scripts/prelude_clen.h`：`likely`/`unlikely`、`struct ist`（include/import/ist.h 的两个字段）、`<limits.h>` 的 `ULLONG_MAX`、`HTTP_IS_LWS`，以及把 `http_harden(flag)` 定义成 1。后者对应 fv-http 建模的 "untrusted" 加固配置：函数用到的 `HTTP_HRD_REJ_CL_LEAD_ZERO` 和 `HTTP_HRD_REJ_CL_DUP` 都在 `HTTP_HRD_UNTRUSTED_DEFAULT` 里（模型里 `rej_cl_lead_zero`、`rej_cl_dup` 为真），宏顺带更新的计数器只是统计。`scripts/mk_nogoto_clen.py` 生成 `c/hap_clen_nogoto.c`：7 个 `goto fail` 换成 `return -1`（`fail:` 后面只有这一句），结构体整体赋值 `*value = word` 写成两个字段的赋值（VST 不支持结构体整体赋值），改动见 `scripts/nogoto_clen.diff`。等价性同样靠差分测试：`scripts/difftest/run_clen.sh` 在 ASan/UBSan 下比较两份代码的返回值、`*body_len` 和 `*value`，种子 1 跑 30 万例、种子 2 跑 10 万例，0 差异；三个人为变异（去掉前导零检查、改动 `word.len`、去掉加法溢出检查）分别在第 10、12、25 例被抓到。规范要求值的长度至少为 1：HAProxy 只对非空的 Content-Length 值调用这个函数，空值的情形没有证明。

## 没有证明的部分

- 正文函数调用的六个函数，它们的规范是假设的：`h1_parse_full_contig_chunks`、`h1_copy_msg_data`、`htx_used_space`、`htx_set_eom`、`buf_room_for_htx_data`、`b_slow_realign_ofs`（H8k8）。
- `http_parse_cont_len_header` 在空值（`len = 0`）上的行为，以及终止。
- 请求行与头部字段的解析（`h1_headers_to_hdr_list`）不在 VST 证明里：它是一个上千行、以 goto 和宏展开的状态机为主体的函数，去 goto 后的形状与原函数差别很大。它在 `h1/` 里直接在 CompCert Clight 的小步语义上证明，不去 goto，见下一节。
- 读源码时注意到的一处：`h1_skip_chunk_crlf` 出错时用 `ptr - __b_peek(buf, stop)` 计算位置，没有经过环绕，`ptr` 已经绕回缓冲区开头时结果差一个缓冲区大小（而且是越界指针相减）。调用者 `h1_parse_chunk` 不用这个返回值的大小，只看正负，所以不影响解析结果。

## h1/：`h1_headers_to_hdr_list` 的 Clight 级证明（进行中）

`h1/` 不用 VST，直接在 CompCert 3.18 Clight 的小步语义（`step2`）上，对 clightgen 从逐字抽取的 C 代码（`c/hap_h1.c`，`scripts/extract_h1.py` 生成，`scripts/upstream_h1.sha256` 锁定上游文件）翻译出的函数做符号执行，goto 原样保留。

```
cd h1 && make     # 证明 + scripts/check-assumptions-h1.sh
```

做法：把函数看成一台**标签机**，每个状态是 C 函数里的一个 goto 标签，每次转移是从一个标签开始、到下一个 `goto`（或落入下一个标签）为止的一段 C 代码。对每个标签证明一条模拟引理：从该标签出发、内存和临时变量满足不变式（`REL`/`RELH`，用分离逻辑式的区域列表 `minv` 描述缓冲区、`h1m`、`http_hdng_chk`、`hdr` 表、局部结构体）的 Clight 状态，一定走到机器下一步给出的标签，并且不变式对新的机器状态成立。机器状态里的字段（`ptr`、`sol`、`col`、`sov`、`eol`、`hdr_count`、`h1m` 标志、加固计数等）与 C 的变量一一对应，转移函数按 C 代码逐句写成（有符号 char、字符类表、相对缓冲区起点的偏移）。

配置（profile）：请求方向、`h1m` 为 `h1m_init_req` 加 `H1_MF_NO_PHDR | H1_MF_CLEAN_CONN_HDR`（mux_h1.c 的前端设置），所以 `err_pos = -2`；加固规则为 `HTTP_HRD_UNTRUSTED_DEFAULT`。需要别的设置的路径在机器里走到 `Unsup`，证明对它不作断言。

| 内容 | 文件 |
|---|---|
| 小步执行、区域不变式与自动化（`step`、调用、结构体整体拷贝、goto/标签） | `Lib.v`、`Exec.v`、`Sep.v`、`Steps.v`、`Run.v`、`Tac.v`、`Lbl.v` |
| 被调函数：`ist2`、`isteq`、`isteqi`、`islower`、`isupper`、`http_harden`、`find_http_meth`，字符类表 | `Ist.v`、`Callee.v`、`Glob.v`、`HdBase.v` |
| 请求行标签机（`rqbefore` … `rqline_end`、`invalid_char`）与 14 条模拟引理 | `Mach.v`、`RqBase.v`、`RqA.v`、`RqB.v`、`RqC.v` |
| 请求行的组合：`run_ok`，从任一请求行标签出发，C 代码走到机器运行 `n` 步后的状态 | `RqRun.v` |
| 头部标签机（`hdr_first` … `hdr_l2_lws`）与 9 条模拟引理 | `MachH.v`、`HdBase.v`、`HdA.v` |
| `http_msg_complete_header` 整块：值两端去空白、表满出口、名字含 `_` 的检查（`istfind`）、Transfer-Encoding/Content-Length/Connection/Upgrade/Host 分支链、`http_set_hdr` 写表、块后的下一行判断；`step_complete` 对应 `MachC.hcomplete` | `MachC.v`、`Find.v`、`SetHdr.v`、`HdCBase.v`、`HdC.v`、`HdC2.v` |
| `http_msg_last_lf` 整块：行尾 LF 与表满检查、`H1_MF_XFER_LEN` 等标志、URI 形式（`*`、origin-form、absolute-form 与 CONNECT 的 authority）、scheme 与 authority 的解析（`http_uri_parser_init`、`http_parse_scheme`、`http_parse_authority`、`http_get_host_port`、`http_is_default_port`）、authority 与 Host 头的一致性（`h1_validate_connect_authority`、`h1_validate_mismatch_authority`）、没有 Host 头时按 authority 补一个（去掉默认端口），最后的 Transfer-Encoding/Content-Length 规则；`step_lastlf` 对应 `MachL.lstep`，补 Host 的一段是 `add_ok`，尾部是 `tail_ok` | `UriM.v`、`UriFn.v`、`UriFn2.v`、`MachL.v`、`LastBase.v`、`LastTac.v`、`LastHost.v`、`LastLf.v` |
| 头部段的组合：每个头部标签要求的机器不变式（`HINV`），`hstep` 与 `hcomplete` 都保持它（`hinv_step`、`hinv_complete`，后者用到被调函数的一条纯性质 `ccs_wf`：Content-Length 保留的值、Connection/Upgrade 改写后的长度都落在原值之内）；`run_ok`：从任一头部标签出发，C 代码走到头部机器运行 `n` 步后的状态（`complete_header` 可能改写缓冲区）；`hdrs_ok`：走到 `http_msg_last_lf` 时再接上 `step_lastlf` | `HdRunM.v`、`HdRun.v` |
| 请求行到头部的衔接：`INV2` 说明请求行机器停在 `http_msg_hdr_first`（或 HTTP/0.9 的 `http_msg_last_lf`）时 `hdr_count` 为 0、方法已识别、URI 在缓冲区内；`rq_hdrs_ok`：从任一请求行标签（例如 `http_msg_rqbefore`）出发，C 代码依次走过请求行、头部段和 `http_msg_last_lf`，停在三台机器组合给出的出口（`http_msg_ood`、`http_msg_invalid`、`http_output_full` 标签，或 `last_lf` 之后跳出 `switch` 的 `break`），每个出口处的变量与内存（`h1m` 标志、`hdr[]` 表）由模型给出 | `H1Run.v` |
| 出口处的局部变量：`locs bf R` 说明区域列表 `R` 里有 33 个局部变量（`__res__26`、`complete_header` 块、`last_lf` 块的）各自完整的 Freeable 区域；`last_lf` 的两个出口关系 `RELX`/`RELD` 现在保留调用者的帧 `Rk` 并带上 `locs`，`frees_in` 按任意顺序释放这些块并保留其余所有区域 | `Locs.v`、`LastBase.v`、`LastLf.v` |
| 四个出口的收尾：`epi_ood`、`epi_invalid`、`epi_full`（从对应标签）与 `epi_done`（`switch` 之后）：`slp` 非空时把 `sl` 拷到 `*slp`，写回 `h1m->state`/`h1m->next`（出错时还有 `err_state`/`err_pos`），返回 0、-1、-2 或 `h1m->next`，并释放全部 40 个局部变量；返回后调用者拿到写过的 `h1m`、拷过的 `*slp` 和所有非局部区域（`EPOST`） | `Epi.v` |
| 函数体：`body_ok`：从任一请求行标签出发，请求行、头部段、`http_msg_last_lf` 之后一直走到 `return`，返回状态满足 `FPOST (WRES …)`：`WRES` 是三台机器组合的结果（出错出口的返回值、状态、`ptr` 位置，或正常结束时的头部表），`FPOST` 把它对应到返回值与调用者内存。为此给各出口补了 `ptr` 在缓冲区内的事实（`INV2`、`HINV` 的出口情形，`lstep_pi`），`ccs_wf` 多了一条：Content-Length 解析出错时给出的位置在值内 | `H1Main.v`、`H1Run.v`、`HdRunM.v` |
| 标签机读成阶段（IV-III-B1）：结果只由消费的字节决定；`mach_ok` 满足 `HapState.StagesOk`，`mach_total`、`mach_fun` 说每个缓冲区恰好一个结果；`body_head` 把 C 代码接到阶段结果；运行的定理与见证。见 [`docs/iv-hap-v2.md`](../../docs/iv-hap-v2.md) | `MachExt.v`、`MachRun.v`、`MachSim.v`、`MachStage.v`、`MachObs.v`、`MachWit.v` |
| 等待与恢复（IV-III-C1）：`body_fields` 说返回时 C 内存里的起始行与字段就是阶段的；`mach_inc_ok` 把首次调用、等待、恢复与重新解析接到 `model/HapInc.v` 的增量语义；`mach_catchup` 等说没有改写时与一次调用一致；`mach_stops` 说仍在等待的调用没有越过第一个空行（IV-X-D2）；见证给出延迟的拒绝与不同的字段值。见 [`docs/iv-hap-v4.md`](../../docs/iv-hap-v4.md) | `MachBuf.v`、`MachCnt.v`、`MachInc.v`、`MachCatch.v`、`MachIncWit.v`、`h1/bridge/MachStop.v` |
| 调用者（IV-III-C2）：`model/HapDemux.v` 是 `h1_process_demux` 在自己状态上的语义，`HapDemuxSem.demux_sem` 说它的运行就是一个请求的运行；`MachDemux.v` 把它放在标签机上，并给出完整运行与各种结束的见证；`theories/Verif/DemuxObs.v` 从 C 合同导出正文步。见 [`docs/iv-hap-v5.md`](../../docs/iv-hap-v5.md) | `MachDemux.v` |
| 接口与闭合（IV-III-FINAL）：`model/HapFinal.v` 只用字节与请求陈述完成的运行；`MachFinal.v` 把它放在标签机上，并给出各种正文、拒绝与限制的见证。使用这部分语义时从 [`docs/iv-hap-final.md`](../../docs/iv-hap-final.md) 开始 | `MachFinal.v` |

`complete_header` 调用的 `h1_parse_xfer_enc_header`、`http_parse_cont_len_header`、`h1_parse_connection_header`、`h1_parse_upgrade_header`、`http_authority_has_forbidden_char` 目前以契约（`HdCBase.v` 的 `te_ok` 等，写进引理的前提，不是公理）出现：每个契约说明被调函数只改写哪些区域、返回值和改写结果由抽象函数 `te_c`/`cl_c`/… 给出。把契约落实到这些函数的实际证明（其中 Content-Length 与已有的 VST 证明 `body_clen` 对应）还没有做。

还没有做的：上述契约的落实；函数入口（局部变量分配、`try_again` 的初始化、`switch (state)` 跳到 `http_msg_rqbefore` 或保存的标签），也就是把 `body_ok` 包成一条从 `Callstate` 出发的函数规范；以及机器与 `theories/HapReqLine.v`、`theories/HapHeaders.v` 模型的对应。

TCB 除 CompCert 的 Clight 语义与 clightgen 外，是 `scripts/prelude_h1.h` 里替代 HAProxy/libc 头文件的定义（逐条注明出处）。全部是部分正确性，针对 x86-64 LP64。`scripts/check-assumptions-h1.sh` 检查没有 `Admitted`，主要引理只依赖 CompCert 自身的参数（外部调用语义）和经典逻辑公理。

## 许可

`c/hap_chunk.c`、`c/hap_chunk_nogoto.c`、`c/hap_clen.c` 与 `c/hap_clen_nogoto.c` 含有逐字复制的 HAProxy 代码，保留原许可：`include/haproxy/*.h` 的部分是 LGPL-2.1，`src/http.c` 的字符表和 `http_parse_cont_len_header` 是 GPL-2.0 或更高版本。`theories/Clight/` 是 clightgen 从这些文件生成的。
