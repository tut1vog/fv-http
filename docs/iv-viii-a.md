# IV-VIII-A：HAProxy 的转发决定 D 与写出 W（IV363–IV382）

IV-VIII 的主题是代理转发与跨实现语义对应，第一个对象是 HAProxy 3.5.0 到 nginx 1.31.10。本轮只做前两个环节：HAProxy 保存的请求如何形成要转发的 HTX 消息（D），HTX 消息如何写成 HTTP/1.1 字节（W）。

**得到的结论。**

```text
HapForward.forward
  ser_ok q，方法不是 CONNECT
  ∧ HAProxy 从以 ser q 开头的字节中读完一个请求，保存为 r      Completes
  ∧ r 的标志字与 q 的字段相符                                  FlagsOf（IV-O380）
  ∧ D(r) = DFwd h                                            执行域内，没有被拒绝
    ⟹ 存在 o 与 a：
       W φ h = o
       o = 请求行 ++ "名称: 值" 的有序字段 ++ 空行 ++ 正文
       严格 RFC 语法把 o ++ z 读成 a，剩余恰好是 z             任意 z
         （即 ReqOctets strict o a c，HapForward.forward_octets）
       ser_ok a
       FwdCorr q a
```

`φ` 任意：结论对连接模式的全部配置成立。`ser_ok a` 与 `FwdCorr q a` 是结论；D 与 W 的定义不提语法、序列化、长度正确或请求对应。

**没有得到的结论。** `o = H1Ser.ser a` **不成立**，并且不存在任何满足 `ser_ok` 的 `q'` 使 `ser q' = o`（`HapOutput.w_not_ser`）。原因是 `ser` 写 `名称:值`，HAProxy 写 `名称: 值`。这是 `ser` 的表达范围限制，见 [IV377](#iv377)。

**D 与 W 是函数模型**，由阅读固定版本的源码得到，与 C 代码的对应没有机器证明（[IV381](#iv381)）。

## 每轮三问

1. **消除了哪些尚未证明的假设？** 没有消除旧的前提。IV360 中“缺少语义”的 D 与 W 两个环节，现在有了定义与定理：输出的语法合法、长度正确、边界确定、与客户端请求对应，都由函数模型与 HAProxy 保存的记录推出，不再需要直接假设。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 新增 IV-O380 到 IV-O382 与 IV-O383a 到 IV-O383d，以及 IV-VII 的 H8k1、H8f 等旧前提，见 [IV381](#iv381)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 在函数模型上，HAProxy 作为发送方写出的请求符合 RFC 9112 §2 到 §5 的消息语法；`Content-Length` 至多出现一次，出现时等于实际写出的正文长度（RFC 9110 §8.6、RFC 9112 §6）；正好有一个 `Host`，值与收到的相同（RFC 9112 §3.2）；不含 `Transfer-Encoding`。这是单个消息的语法与边界，不是完整的代理符合性，三者的区分见 [IV-F112](#f112)。

<a id="gate"></a>
## 关口四问

**1. D 的输入真实性：能否直接使用 IV-VII 保存的实现记录？** 能。`HapForward.forward_held` 的 D 直接作用在 IV-VII 的多路分解器状态 `HapDemux.dst` 上（`rec_of w`），不经过抽象请求。状态中的 `body_len` 等于实际交出的正文长度，这一条由运行证明（`HapForward.record_held`），不是前提。唯一的缺口是标志字：D 读取的六个标志位的含义还是前提 IV-O380。

**2. W 的证明独立性：`ser_ok` 是推导出的结论吗？** 是。证明链为：

```text
ser_ok q（客户端请求）
  → HAProxy 保存的记录 = q 的字段经 index_all 的结果        client_record
  → 记录的性质 Good、Sound                                 client_good（用到 IV-O380）
  → W 写出的字节逐行给出                                   w_bytes
  → 严格语法读出 a，ser_ok a                               w_request
```

W 的定义不提 `ser`、`ser_ok`、严格语法与对应关系，由脚本检查。独立性还有两个反面见证：给 W 一条不良记录，它照样写出错误的输出。`length_lost` 丢掉正文；`line_end_written` 把字段值中的换行原样写出，输出多出一行。如果 W 隐含了正确性，这两个输出不可能出现。它们是直接写出的记录，不是 HAProxy 解析得到的状态，所以不是关于真实软件的发现。

**3. 可信基增量：新增哪些源码阅读假设，有没有隐含 HTTP 正确性？** 新增四类，逐条审查如下。

| 前提 | 陈述的内容 | 是否隐含输出的 HTTP 正确性 |
| --- | --- | --- |
| IV-O380 标志字 | 六个标志位等于 `index_all` 对 `q` 的字段的结果 | **不隐含输出的正确性，但它是输入侧的解析正确性。** 它把实现的状态与客户端的字段联系起来，不提长度数值、输出或 `ser_ok`。它是定理的显式前提，可以在标签机上证明后去掉 |
| IV-O381 D 的函数 | C 函数的结果等于 `HapHtx.D` | 否。只有列表与标志位的运算。域外的输入得到 `DOutside`，不是假设不会发生 |
| IV-O382 W 的函数 | 每次写入 `obuf` 等于 `HapEmit.wstep` 的一步 | 否。上面的两个反面见证说明不良记录会得到不良输出。包含错误分支 |
| IV-O383a–d 前端与后端之间 | 在 `φ` 下，前端交出的 HTX 与后端取到的 HTX 相同，并且只取一次 | **需要单独说明**，见下 |

**IV-O383 单独说明。** 它的陈述只比较两个 HTX 消息，不提 HTTP 语法、长度正确或请求对应，所以没有把 `ser_ok` 写进合同。但它承担的内容比其他三条多：

- 它不是 Coq 中的一条显式假设。`forward` 把 D 的结果直接交给 W，这个连接本身就是 IV-O383。IV-O381、IV-O382 同样在定理之外，三者都是登记的源码对应。
- “字段、次序与正文同客户端相同”（`FwdCorr`）在 D 与 W 之间完全依赖它。如果某个分析器增删字段，`FwdCorr` 就不成立。
- `ser_ok a` 对它的依赖较弱：只要改写后的消息仍然满足 `Good` 与 `Sound`，`w_request` 所用的论证仍然适用；但这一点没有对改写后的消息单独陈述。
- 它来自“相应功能关闭时，这些函数不写 HTX”的源码阅读，涉及函数最多，最可能遗漏分支。所以拆成四条，逐项登记在 [IV-O383](#o383)，每一项都写明由哪个配置条件排除。

**4. 组合可行性：距离直接调用 nginx 的双请求定理还缺什么？** 目标是 `NgxTwoSafe.ngx_two_safe_direct` 与 `NgxTwoSafe.ngx_two_safe`。

| # | 具体前提 | 现状 | 由谁补 |
| --- | --- | --- | --- |
| 1 | 输入是 `ser q1 ++ ser q2 ++ later`（`TwoExec`） | **不成立，不能直接调用。** 输出不在 `ser` 的像里 | 把 nginx 一侧从 `ser q` 推广到“严格语法读成 `a`，且停在末尾”的字节。`caller_refines` 本来就对任意字节成立，要改的是其上的双请求层 |
| 2 | `ser_ok a1`、`ser_ok a2`，以及各自的边界 | 已证（`w_request`，对任意后续字节） | 无 |
| 3 | 两个输出按次序、首尾相接地写在同一条后端连接上，中间没有其他字节 | 缺少 | R，包括 `h1_send` 从 `obuf` 到连接的部分 |
| 4 | `ReqPersists false a1`：第一个请求不说 `close`（经过 HF 的 `ngx_two_safe` 需要） | 可由 `fwd_connection` 在 `closes` 为假时推出，还没有写成定理 | R |
| 5 | `Client c k (arrived e)`：HAProxy 的写出是一条 HF 客户端运行（经过 HF 的 `ngx_two_safe` 需要） | 缺少。`ngx_two_safe_direct` 不需要它 | 先走直接路线；HF/HS 的对接留给后续阶段 |
| 6 | `Continuous`：第一个请求的正文在 nginx 进入正文阶段时已经全部在缓冲区中 | 执行域条件。HAProxy 可以分多次写出，所以不能由 W 推出 | 保留为条件 |
| 7 | nginx 自己的前提：`TwoExec`、`TwoRepr`、`Calls`、默认配置与总长度上限 `Short` | 沿用 IV-VI，与 HAProxy 无关 | 不变 |

补齐这些以后，得到的是第二跳的边界安全。要说明 nginx 读到的第 `i` 个请求来自客户端的第 `i` 个请求，还需要把 `FwdCorr` 与 nginx 的读取结论逐个请求连起来，这不能由两跳各自安全推出。

<a id="iv363"></a>
## IV363：版本、配置与执行域

HAProxy 3.5.0，提交 `cf7df90c`，与 IV-VII 相同。读到的文件：

| 文件 | SHA-256 |
| --- | --- |
| `src/h1_htx.c` | `012f76db9e15251993a089d6b82d7b2fe13a6d82279d5d001e3c6a559bc61ff3` |
| `src/mux_h1.c` | `3f41e55a7649ec0b1984586d1b57d599d41a310bf5e3f315be184b84ea413d48` |
| `src/http_ana.c` | `8e22f2aa400c32c2007688e1d51c9460cdbb7ee682ef1935e99a84ac6c06b89c` |
| `src/h1.c` | `1b3b873dc97051dac5377ae19fc45e9f4151911504200225b844c1dd4946299c` |
| `src/http.c` | `0b8f5570af47482ee3318f886873794716e019044462f32ac9a1318347a0c9af` |
| `include/haproxy/htx.h` | `21b045b207b9dbdd9fcaa012ed65e7a31161bf6fae7e88dbca90cf4e6b0cc3e7` |
| `include/haproxy/http.h` | `52660bf7b5be9bf03044d8820323be88adb938cb8240e3974ac4012aba8a8006` |

**配置 `φ`。** 连接模式的五个选项保留为参数，定理对它们任意（`HapEmit.phi`）：前端与后端的 `option http-server-close`、后端的 `option httpclose`、后端正在停止、`option http-pretend-keepalive`。其余固定为关闭：

- 改写请求的规则、重定向、统计页、过滤器、缓存、压缩、`monitor-uri`；
- `option forwardfor`、`option forwarded`、`unique-id-header`、cookie 插入、`send-name-header`、字段名大小写映射；
- 重试、连接池调度、零拷贝转发、限制字段名的选项；
- 等待请求正文的所有入口：`option http-buffer-request`、`http-request wait-for-body`、`balance url_param` 对 POST 正文的检查、FastCGI 后端；
- 后端连接上请求以外的字节：`send-proxy` 与 SOCKS4；
- 前端是明文连接，没有 TLS early data；
- `h1_postparse_req_hdrs` 中按方法或正文拒绝请求的加固选项（`reject-advanced-methods`、`reject-unexpected-request-payload`）。它们在 `untrusted` 与 `trusted` 两个默认配置档中就是关闭的，在 `basic-web` 中开启。其余加固选项沿用 IV-VII 的设定。

**执行域**（`HapHtx.in_dom`，是可计算的检查）：HTTP/1.1；目标以 `/` 或 `*` 开头；不是 CONNECT；没有 Transfer-Encoding；没有协议切换；没有正文，或定长正文已经完整。

absolute-form 目标不在域内：`http_scheme_based_normalize` 会改写目标与 `Host`，没有建模。这一收窄已经接受，登记为开放义务 **IV-O385**，涉及目标身份与转发授权时再处理。

**`in_dom` 是模型的检查，不是 HAProxy 的检查（IV-F110）。** 其中的 `body_whole_b` 比较 `body_len` 与正文的实际长度，HAProxy 没有执行这个比较，不能由它推出真实程序会拒绝长度不符的消息。它的作用只是让 D 对域外的记录不给出结论。对已经结束的运行，长度相等是另外证明的（`record_held`），与这个检查无关。

**保留的固有行为**，没有因为配置固定而省略：字段名改为小写；`Upgrade` 与 `Connection: upgrade` 的两处清理；第二次清理 `Connection`；`te` 的收缩；`content-length` 的第二次解析与缺失时的补写；正文长度为 0 时不补字段；连接模式与 `connection: close`；对 TRACE 与 `PRI` 的拒绝。

<a id="iv364"></a>
## IV364：已有记录能提供什么

D 的输入是 `HapHtx.hrec`，由 `HapDemux.dst` 直接取得（`rec_of`），不经过抽象 `request`：

| 输入 | 来源 | 状态 |
| --- | --- | --- |
| 方法、目标、版本 | `d_line` | 已有 |
| `hdr[]`，有序，含已改写的值 | `d_hdrs` | 已有。`HapMany.Holds` 不保留次序，所以 D 不从 `Holds` 出发 |
| 正文 | `d_data` | 已有 |
| `body_len` | `d_body` | 已有。它等于正文长度，已证：`record_held`。`in_dom` 中的同一比较只是模型的域检查 |
| 标志字 | `d_flags` | 字段已有，**含义有缺口**（下） |

**缺口（IV-O380，`HapForward.FlagsOf`）。** 已有的 `HeadFlags` 只说明三个标志（1.1、close、keep-alive）；`head_next` 把 `H1_MF_CLEN` 与正文阶段联系起来，但没有与字段联系。D 还读取 `H1_MF_CLEN`、`H1_MF_CHNK`、`H1_MF_XFER_ENC`、`H1_MF_CONN_UPG`、`H1_MF_UPG_HDR`。`FlagsOf q fl` 写明这几位等于参考读法 `index_all` 的对应结果。标签机中 `H1_MF_CLEN` 已有证明的片段（`HeadMain` 的 `fx_cl`），其余几位看起来可以同样证明，但还没有做。

<a id="iv365"></a>
## IV365、IV366：HTX 与初始消息

`HapHtx.htx` 是块的列表：起始行（方法、目标、版本、标志）、字段块、EOH、DATA，另有一个 EOM 标记。次序就是列表次序。

记录到客户端请求的联系是定理 `HapForward.client_record`：HAProxy 读完 `ser q` 后，方法、目标、正文与 `q` 相同，字段列表**恰好**是 `q` 的字段经过 `index_all` 的结果，次序包括在内。它比 `Holds` 强，由同一组前提推出。

`HapForward.record_held` 说明 HAProxy 完成一个请求时，`rec_of` 一定给出记录，并且就是 `client_record` 所说的那一份。`HapForward.forward_held` 把主定理直接陈述在这个状态上：D 对它要么拒绝，要么转发并得到上述全部结论。

**消息是完整的（IV-F108）。** D 给出的 HTX 含有全部正文，放在一个 DATA 块中，并且已经置位 EOM。W 可以把这个已有的块分多次写出，但这不是流式到达。模型没有给出：

- 写出过程中陆续加入新的 DATA 块；
- 正文还没有收完时就开始写出；
- EOM 在写出开始之后才置位；
- 多个 DATA 块的合并与重新切分。

所以本轮的结论冻结为：**对已具备完整逻辑消息的 HTX 函数模型，任意部分写出都是完整输出的前缀。** 真实的流式转发与这个模型给出相同的字节，是独立的开放义务 **IV-O384**。它可能影响的不只是到达次序：`h1_make_eoh` 根据 EOH 块是否带有 EOM 决定连接模式，见 `set_mode` 的参数 `last`。

<a id="iv367"></a>
## IV367–IV370：转发决定 D

`D : hrec → DFwd h | DRefuse | DOutside`，分三步，与源码的次序相同：

| 步骤 | 源码 | 模型 |
| --- | --- | --- |
| 清理 `Upgrade` 与 `Connection: upgrade` | `h1_postparse_req_hdrs`（`h1_htx.c` 175） | `post_hdrs` |
| 起始行的标志 | `h1m_htx_sl_flags`（`h1_htx.c` 139） | `sl_of` |
| 字段写入 HTX，名称改为小写，再加 EOH 与 EOM | `htx_add_all_headers`（`htx.h` 685） | `lower_hdr` |
| 拒绝带正文的 TRACE 与方法 `PRI` | `http_wait_for_request`（`http_ana.c` 83） | `refused` |

IV370 的结论：

- `HapOutput.d_message`：方法、目标、版本与正文原样进入 HTX。
- `HapOutput.d_keeps`：除 `connection` 与 `upgrade` 外，每个名称的值列表不变。
- `HapForward.kept_post`、`kept_lower`：保留的字段次序不变。
- `HapForward.decides`：在域内，除上面两种拒绝之外，D 一定给出转发。所以 D 的前提不是空的条件。

<a id="iv371"></a>
## IV371–IV376：写出 W

| 编号 | 源码（`src/mux_h1.c`） | 模型 |
| --- | --- | --- |
| IV371 | `h1_make_reqline` 2544、`h1_format_htx_reqline` | `make_reqline`、`fmt_reqline` |
| IV372 | `h1_make_headers` 2719、`h1_format_htx_hdr` | `make_hdr`、`fmt_hdr` |
| IV373 | `h1_make_headers` 的 `content-length` 分支，`h1_make_eoh` 的第一部分 | `make_hdr`、`eoh_len` |
| IV374 | `h1_make_eoh` 的 `Connection` 部分，`h1_set_srv_conn_mode` 1675，`h1_update_req_conn_value` 1733 | `set_mode`、`conn_value`、`eoh_conn` |
| IV375 | `h1_make_eoh` 2868 的结尾，`h1_make_data` 3115 | `make_eoh`、`make_data` |
| IV376 | `h1_process_mux` 3794 | `wrest`、`W`，单步关系 `wstep` |

需要分块编码、需要生成 websocket 密钥时，`W` 没有定义（`None`）；`http_parse_cont_len_header` 失败与正文超过公布的长度时，也没有定义，对应源码的处理错误。

**W 不假定输出正确。** `HapForwardWit.length_lost`：起始行说有长度而没有 `Content-Length` 字段时，`W` 按源码写出 `content-length: 0` 并丢掉正文。真实解析器不应产生这样的记录，但排除它的是前提 `Good`，不是 `W` 的定义。

<a id="iv374"></a>
**连接相关字段。** `HapForward.fwd_connection` 给出输出中 `Connection` 的全部值：各字段去掉 `close` 与 `keep-alive` 后的剩余部分，加上 HAProxy 自己的 `close`（按 `closes`）。`fwd_upgrade`：没有 `Upgrade`。

与此相关的两条是**待核实的符合性问题**，只在函数模型中看到，没有在真实软件中测试，也没有登记为结论：

| 现象 | 模型中的见证 | 相关条文 |
| --- | --- | --- |
| `Connection: close, X-Hop` 中的 `X-Hop` 与同名字段都被转发 | `HapForwardWit.many_forward` | RFC 9110 §7.6.1 要求中间方移除 `Connection` 列出的字段 |
| 客户端的 `TE` 以 `te: trailers` 转发，不检查 `Connection` 中是否有 `te` | 同上 | RFC 9110 §10.1.4 |

**与已有手写模型的差别。** `Pair.hap_fwd_req` 用于理论侧的成对结论，它删除 `Connection` 与 `te`，并总是写出 `content-length`。按本轮的读法，没有正文且没有该字段的请求不会得到 `content-length: 0`：`h1_make_reqline` 已经置位 `H1S_F_HAVE_CLEN`。本轮没有修改手写模型，差别留给后续对照。

<a id="iv377"></a>
## IV377：完整输出

`HapOutput.w_bytes`：

```text
W φ h = qw_bytes_sp (方法, 目标, fwd_fields φ r, 正文)
```

`fwd_fields` 是逐字段给出的有序列表。`qw_bytes_sp` 是 `ReqFwdSp` 中已有的 `名称: 值` 写法。

**`ser` 的表达范围限制。**

| 现象 | 影响 |
| --- | --- |
| 冒号后的空格 | 任何输出都不在 `ser` 的像里（`w_not_ser`）。空格由接收方作为 OWS 去掉，请求的值不变 |
| `Connection` 值末尾可能留有空格，如 `X-A , close` 改写后为 `X-A ` | `HapForwardWit.blank_left`。原始值不满足 `field_ok`，所以请求 `a` 的值取去掉两端空白后的结果 |

因此使用的结论不是“输出等于 `ser`”，而是更直接的一条：严格 RFC 语法把输出读成 `a`，并恰好停在输出的末尾。它对任意后续字节 `z` 成立。`HapForward.forward_octets` 用 HF 已有的定义 `HFOctets.ReqOctets strict` 陈述它，后续阶段直接使用这一形式；`ser_ok a` 另外给出，说明抽象请求在当前发送方的范围内。

<a id="iv378"></a>
## IV378：部分输出

`HapEmit.wstep` 每次写一段：请求行或一个字段整行写出，或者不写；`h1_make_eoh` 可以在任意一部分之后因空间不足停下，下次从头重入；已有的 DATA 块写出任意非空前段。

| 定理 | 内容 |
| --- | --- |
| `HapOutput.written_prefix` | 任何运行写出的字节都是 `W φ h` 的前缀 |
| `HapOutput.written_whole` | 块用完时，写出的恰好是 `W φ h` |
| `HapOutput.writes_all` | 存在写完全部内容的运行。只是存在性，不保证实际的发送会取得进展 |
| `HapOutput.no_error` | `W φ h` 有定义时，没有运行进入错误状态 |

重入的关键是连接模式的计算是幂等的（`set_mode_twice`）。

这里说的是写入 `h1c->obuf` 的字节。`h1_send` 把它发送到连接属于 R。

<a id="iv379"></a>
## IV379：输出的合法性

`HapOutput.w_request` 由两组关于**记录**的前提推出 `ser_ok a`：

| 前提 | 内容 | 从哪里得到 |
| --- | --- | --- |
| `Good` | 字段行合乎语法；版本标志与版本相符；有长度标志时恰好有一个 `Content-Length`，且解析结果等于 `body_len`；没有 `Upgrade` 标志时没有该字段 | `HapForward.client_good`，由 `ser_ok q` 与 `FlagsOf` 推出 |
| `Sound` | 方法、目标的语法；`Host` 恰好一个 | 同上，由 `ser_ok q` 推出 |

`FwdCorr q a`：方法、目标、版本、正文相同；除 `Connection`、`Upgrade`、`TE`、`Transfer-Encoding` 与含 `_` 的名称外，字段的名称（改为小写）、值与次序相同。`Host` 与 `Content-Length` 都在保留的范围内（`corr_values`）。含 `_` 的字段在读取时已被删除。

<a id="iv380"></a>
## IV380：见证

`implementations/lifecycle/HapForwardWit.v`。前三个从 `HapDemux` 的真实运行开始，满足 `forward` 的全部前提，并写出完整的输出字节：

| 见证 | 请求 |
| --- | --- |
| `get_forward` | 没有正文 |
| `post_forward` | 定长正文 |
| `many_forward` | 大小写混合的名称、重复的 `Accept`、`Connection` 列表、`TE` 列表、定长正文 |

边界情形：`length_lost`、`line_end_written`（前提 `Good` 是必要的）、`blank_left`、`close_added`（`option httpclose` 时多一行 `connection: close`）、`upgrade_cut`、`refuses`、`stays_outside`、`half_written`（停在头部中间的运行）。见证使用参考标志的函数阶段 `HapHFConn.CF`，不是 C 代码的执行。

<a id="iv381"></a>
## IV381：可信前提

**本轮新增四类。**

| 编号 | 函数与位置 | 需要成立的行为 | 适用条件 |
| --- | --- | --- | --- |
| **IV-O380** | `h1_headers_to_hdr_list`（`src/h1.c`） | 完成时标志字的 1.1、CLEN、CHNK、XFER_ENC、CONN_UPG、UPG_HDR 六位等于 `index_all` 的结果（`FlagsOf`） | 可以在标签机上证明；`HeadMain` 已有 CLEN 位 |
| **IV-O381** | `h1_postparse_req_hdrs`、`h1m_htx_sl_flags`、`htx_add_all_headers`、`http_remove_header_value`；`http_wait_for_request` 的两处拒绝 | 结果如 `HapHtx.D` | `in_dom`；HTX 有足够空间 |
| **IV-O382** | IV371–IV376 表中的函数，`h1c_bck_stream_new` 1056 的初值，`h1_parse_connection_header`（`h1.c` 230）、`h1_parse_upgrade_header`（`h1.c` 295）、`http_parse_cont_len_header`（`http.c` 788） | 每次写入 `obuf` 都是 `HapEmit.wstep` 的一步 | 新建的后端流；`φ` 中固定关闭的选项 |

<a id="o383"></a>
**IV-O383：前端交出的 HTX 就是后端取到的 HTX（IV-F106、IV-F107）。** 分为四条，都在配置 `φ` 下。它们由阅读源码得到，没有 C 证明。

**IV-O383a：规则与请求分析器不改变方法、目标与字段。** `process_stream` 依次调用的分析器（`stream.c` 2254 起）中，写 HTX 请求头的位置与排除条件：

| 位置（`src/http_ana.c`，另注除外） | 写入 | 排除条件 |
| --- | --- | --- |
| `http_wait_for_request` 234 | HTTP/1.0 时移除 `Expect` | 执行域只有 HTTP/1.1 |
| `http_process_req_common` 401：`http-request` 规则 | 任意改写 | 没有规则，包括 defaults 段 |
| 同上：`http_req_restrict_header_names` | 移除字段 | `option http-restrict-req-hdr-names` 未设置 |
| 同上 484：`Early-Data: 1` | 新增字段 | 要求连接带有 `CO_FL_EARLY_DATA`，只在 TLS 0-RTT 时置位。前端是明文连接 |
| 同上：统计页、重定向 | 由本地应答，不转发 | 没有 `stats`、`redirect` |
| `http_process_request` 697：cookie | 移除或改写 `Cookie` | `s->be->cookie_name` 与 `sess->fe->capture_name` 都未设置时，`http_manage_client_side_cookies` 不被调用 |
| 同上 739：`unique-id-header` | 新增字段 | 没有 `unique-id-format` |
| 同上：`http_handle_7239_header`、`http_handle_xff_header`、`http_handle_xot_header`（`http_ext.c` 735、783、860） | 新增 `Forwarded`、`X-Forwarded-For`、`X-Original-To` | `http_ext` 中对应的配置为空：没有 `option forwarded`、`option forwardfor`、`option originalto` |
| `flt_analyze_http_headers`、数据过滤器 | 任意改写 | 没有过滤器，包括压缩与缓存 |
| `process_switching_rules`、`process_server_rules`、`process_sticking_rules`、`tcp_inspect_request` | 不写 HTX，只选择后端与服务器 | 没有 `tcp-request content` 规则 |

`http-request capture`、日志与 `http_capture_headers` 只读取请求头。

**IV-O383b：没有本地处理或中间响应改变保留字段。** 主要是 `Expect`。`http_handle_expect_hdr`（5233）在 HTTP/1.1、有正文、`Expect: 100-continue` 时向客户端发送 100，并**移除 `Expect`**。`Expect` 属于 `FwdCorr` 的保留字段，所以这条路径可达时结论不成立。它只有两个调用者：

| 调用者 | 到达的条件 | 在 `φ` 下 |
| --- | --- | --- |
| `http_wait_for_msg_body` 4458 | 见下表 | 不可达 |
| `http_process_req_common` 520 | 目标是 applet（统计页等） | 不可达，没有 applet |

`http_wait_for_msg_body` 的入口：

| 入口 | 条件 | 在 `φ` 下 |
| --- | --- | --- |
| `http_wait_for_request` 335、`stream_set_backend`（`proxy.c` 4359） | `option http-buffer-request`（`PR_O_WREQ_BODY`），默认关闭 | 排除 |
| `http_process_request` 765 | POST，尚未选定服务器，且后端用 `balance url_param`（`BE_LB_ALGO_PH`） | 排除 |
| `http_act.c` 2722 | `http-request wait-for-body` 规则 | 排除 |
| `fcgi-app.c` 304 | FastCGI 后端 | 排除 |
| `http_ana.c` 4397 | 统计页的 POST | 排除 |

所以在 `φ` 下 `Expect` 原样转发，HAProxy 自己不产生 100。`http_request_forward_body` 的注释也说明，转发时由服务器决定如何回答 `Expect`。这几项配置是结论的条件：开启其中任何一项，`Expect` 都必须在 D 中另外建模。

**IV-O383c：HTX 的传递保持块的次序、正文的字节与消息归属。** 前端 `h1_process_demux` 写入请求通道的缓冲区，`sc_conn_send`（`stconn.c` 1450）把同一个缓冲区交给后端的 `h1_snd_buf`（`mux_h1.c` 5133）。`http_request_forward_body` 963 只推进已转发的计数（`c_adv`），不改写块。剩余的假设：HTX 的整理与重新对齐（`htx_defrag` 等）不改变逻辑内容；通道中只有这一个流的请求。排除条件：没有数据过滤器，没有零拷贝转发。

**IV-O383d：没有重试、重新分配、重复转发或额外的字节。**

| 路径 | 排除条件 |
| --- | --- |
| L7 重试：`do_l7_retry` 1220 把保存的请求重新送出 | `retry-on` 只含默认的 `conn-failure`，这时 `TX_L7_RETRY` 不会置位（`stream.c` 2551） |
| 连接失败后的重试与 `option redispatch` | 执行域只考虑已经建立的连接。连接建立之前 `h1_snd_buf` 不取数据 |
| `send-proxy`、SOCKS4 在请求之前写出的字节（`backend.c` 2132 起） | 没有这些服务器选项 |

这一条在 R 中由后端执行模型进一步缩小。

**沿用的前提。** `IncOk`、`QuietOk`、`HeadReads`（到 C 代码需要 H8k1、H8f），缓冲区不超过 `2^31 - 1` 字节，标签机的定理代入上层定理的跨构建对接，见 [IV353](iv-vii-final.md#iv353)。

检查脚本禁止 `HapHtx.v` 与 `HapEmit.v` 提到 `ser`、`ser_ok`、`Req` 与 HF 对应，防止目标性质进入函数模型。

<a id="iv382"></a>
## IV382：关口评估

| 验收问题 | 回答 | 判断 |
| --- | --- | --- |
| D 的输入来自哪里？ | `HapDemux.dst` 的五个字段，不经过抽象请求（`forward_held`）。新增缺口只有标志字的含义（IV-O380） | 达到 |
| W 是否独立于目标性质？ | 定义只引用解析函数的模型、HTX 与输出字节；脚本检查。`length_lost`、`line_end_written` 说明 `W` 会照样写出错误的内容 | 达到 |
| 输出合法性从哪里来？ | `ser_ok a` 是 `w_request` 与 `forward` 的结论，由记录的性质推出，后者又由 `ser_ok q` 推出 | 达到 |
| 新增了多少可信前提？ | 四类，各有函数、行为与适用条件。IV-O383 已拆成 a 到 d，逐项写明排除条件 | 达到 |
| 是否具备组合条件？ | 输出的读法与边界已有；与 nginx 接口的差距见[第 4 问](#gate) | 部分达到，差距已列明 |

**与 nginx 输入接口的差距**逐项列在[关口四问](#gate)的第 4 问。

**没有发现需要停下的情况。** D 与 W 没有通过假设输出正确来成立。

**裁决。** 用户已批准进入 IV-VIII-B：先推广写方接口（IV383–IV394），再建立后端连接排列 R（IV395–IV412）。IV-O380 可以同时在标签机上证明，不阻塞 R。absolute-form、分块编码与连接池仍不进入。

<a id="f112"></a>
**三类结论分开登记（IV-F112）。**

| 类别 | 状态 | 依据 |
| --- | --- | --- |
| 消息边界：输出恰好是一个请求，长度等于正文，边界与后续字节无关 | 函数模型上已证 | `forward_octets`、`w_request`、`fwd_length` |
| 字段保持：方法、目标、版本、正文与保留字段的值和次序 | 函数模型上已证，依赖 IV-O383a、IV-O383b | `FwdCorr`、`fwd_kept`、`corr_values` |
| 完整的代理协议符合性：`Via`、`Max-Forwards`、按 `Connection` 移除字段、`TE` 与 `Connection` 的配合、流式转发、响应方向 | 登记为 **IV-O386**；请求方向的逐字段部分已在 [IV-IX-B](iv-ix-b.md) 核对，其余**没有证明** | 见 [IV374](#iv374) 的待核实项 |

前两类不能推出第三类。`Connection` 列出的字段仍被转发，是函数模型与完整代理义务之间需要核对的差异，既不是对真实 HAProxy 的结论，也不能从中推出请求走私。

## 检查

| 检查 | 结果 |
| --- | --- |
| `scripts/check-iv-life.sh` | 465 条定理没有公理 |
| `scripts/check-iv-layers.py --impl haproxy` | 通过；新增两个文件属于适配层 |

没有修改冻结的 1.0 定义、HF、HS 与已有定理的陈述。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapForward.forward_held` | 从 HAProxy 保存的状态出发，经 D 与 W 的完整结论 |
| `HapForward.forward_octets` | 输出是 `ReqOctets strict` 意义下的请求文本，供后续组合使用 |
| `HapForward.forward` | 记录单独给出，并写出全部输出字节 |
| `HapForward.record_held` | 完成的状态给出记录，`body_len` 等于正文长度 |
| `HapForward.client_record`、`HapForward.client_good` | HAProxy 保存的记录由客户端请求确定，次序包括在内 |
| `HapForward.decides` | 域内 D 只有转发与拒绝两种结果 |
| `HapForward.corr_values`、`HapForward.fwd_connection`、`HapForward.fwd_upgrade` | 各字段的值 |
| `HapOutput.w_bytes`、`HapOutput.w_request`、`HapOutput.fwd_length` | 完整输出、它的读法与长度 |
| `HapOutput.written_prefix`、`HapOutput.written_whole`、`HapOutput.writes_all`、`HapOutput.no_error` | 部分输出 |
| `HapOutput.w_not_ser` | `ser` 的表达范围限制 |

引用时应注明：D 与 W 是函数模型（IV-O381、IV-O382），配置 `φ`（IV-O383a 到 IV-O383d），完整消息而不是流式转发（IV-O384），标志字的前提（IV-O380）。
