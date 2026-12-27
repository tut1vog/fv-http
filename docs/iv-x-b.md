# IV-X-B：同一次执行上的逐跳请求一致性（IV531–IV560）

> 在写明的执行域与可信前提下，对 HAProxy 到 nginx 的一次执行，**已完成读取**的请求满足两跳的读取一致性与转发一致性。包含未完成读取的请求通信历史成立，**当且仅当**两个未完成的读取满足相应的位置条件（`HapReqC.request_history`）。第一跳对**任意有限个**请求成立；第二跳中 nginx 完成的读取是两个，其余消息留在写方记录中。客户端在后面多写的请求允许存在。

唯一没有由执行给出的部分是**未完成的读取** `ip`。模型没有记录它，所以主定理把它留作参数，给出它必须满足的充要条件，没有默认它为 `None`。

新文件都在 `implementations/lifecycle/`：`ReqProj.v`（请求投影）、`HapReads.v`（B1）、`NgxReads.v`（B2）、`HapReqC.v`（两跳与合成）、`HapReqHop3.v`（SD-II-R-III 适配）、`HapFwdKeeps.v`（`FwdCorr` 的粒度）、`HapReqWit.v`（见证）。没有修改 HF、HS、SD-II 或已冻结的 IV 定义与陈述，没有新增可信前提。

**这不是** `HCC2` 成立的证明，不是关于 C 代码的端到端定理，也不涉及响应、多客户端连接池、重试、HTTP/2 与真实部署。

## 验收问题

1. **消除了哪些尚未证明的假设？** `HCC2` 中关于请求的部分不再需要作为假设：两跳的 `ReqHCCI` 与 `ReqFwdC` 由同一次执行推出，条件只剩未完成读取的位置。`Known2` 中两个读方已完成读取的区间次序也由定理给出。IV-O390 没有消除。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 与 `HapToNgx.Hops` 相同，见 [`iv-ix-final.md`](iv-ix-final.md) 的引用条件与 [IV529](iv-x-a.md#iv529)。第一跳单独引用时（`HapReqC.first_hop`）不需要 IV-O387、IV-O389、IV-O390 与 nginx 的任何前提。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新增的协议义务。所证的是 SD-II 的一致性条件，不是 RFC 条文。它用到的消息定界与内容对应（RFC 9112 §2 到 §6，RFC 9110 §7.7 的一部分）已在 IV-VII 到 IV-IX 证明。

## 主定理（IV553）

```text
  HapToNgx.Hops 的一次执行 t
  ∧ Sees j vs ds o e2                 e2 的五个请求字段都取自 t
  ∧ 2 ≤ j ≤ 已附着的消息数             by_kernel 总满足（HapReqC.kernel_cut）
  ⟹ ( ReqHCC2 Held Corresponds FwdCorr e2
        ⟺  两个未完成的读取（若有记录）各自位于下一个消息处 )
```

`ReqHCC2` 是现有 `HCC2` 的请求部分，没有另立一致性概念。它等价于每一跳的 `ReqHCCI` 与 `ReqFwdC` 同时成立（`ReqProj.req2_local`），也就是任务书中的目标形式。

| 字段（IV551、IV552） | 来源 | 编号 |
| --- | --- | --- |
| 客户端 `iw` | `HapReads.client_all`：客户端的请求，含 HAProxy 没有读到的后缀 | 客户端连接上的第 `n` 个 |
| HAProxy 的 `ir` | `HapReads.hap_ir`：由 HAProxy 的状态与缓冲区算出的位置和记录 | 同上 |
| 上游 `iw` | `HapFwdObs.up_w` 的前 `j` 项 | 后端连接上的第 `k` 个附着消息 |
| nginx 的 `ir` | `NgxReads.ngx_ir`：由 nginx 的状态算出的位置和它持有的请求 | 第 `k` 个接受的请求 |
| `fq` | `HapFwdRec.fwds` 的前 `j` 项 | 两种编号的对应 |
| 两个 `ip`、全部响应字段 | 任意，不作说明 | |

`HapReqC.sees_any`：无论 `ip` 与响应字段是什么，都有这样的观察。`HapReqWit.suffix_history` 是全部条件同时成立的见证：两个相同的 POST 已被两方读取，第三个 GET 由客户端写出而无人读取；同一次执行配上位置错误的 `ip` 则不一致，所以剩下的条件不是空的。

<a id="iv531"></a>
## B1：客户端到 HAProxy（IV531–IV540）

**IV531、IV532：请求投影。** `HCCI` 由 `ValidI`、`CompatWI`、`CompatRI` 组成。各条中只有下面三条谈到请求：

| 原定义中的条款 | 投影 |
| --- | --- |
| `CompatWI` 第一条：历史中的请求就是写方写出的 | `ReqProj.WroteReq` |
| `CompatRI` 第一条：每个完成的读取位于同序号请求处，内容满足 `ok` | `ReqProj.ReadReq` |
| `CompatRI` 第二条：未完成的读取从下一个请求的起点开始，不超过它的末端 | `ReqProj.ReadReq` |

| 定理 | 内容 |
| --- | --- |
| `ReqProj.hcci_req`、`ReqProj.hcc2_req` | 原定义蕴含投影 |
| `ReqProj.req_only` | 投影只取决于 `iw`、`ir`、`ip` |
| `ReqProj.hcci_split`、`ReqProj.hcc2_split` | 在 `ObsWF`、`Known` 下，原定义恰好等于投影加上响应条件（`LRespI`，两跳时另加 `RelayC`） |
| `ReqProj.not_the_whole` | 投影严格弱于原定义：请求一致而响应不一致的例子 |

**IV533、IV535：HAProxy 的读取记录。** `HapReads.hap_places` 从 HAProxy 收到的字节数与缓冲区剩余算出每个请求的起止；`HapReads.places_reads` 证明它就是 `HapSafe.readers` 所说的位置。值 `HapReads.held` 取自 HAProxy 自己的记录。两者的定义都不含客户端的请求列表。已读区间有序、不相交、不为空，因为它们等于客户端的写入区间，后者由 `HapReads.client_all_seq` 给出。

**IV536、IV537：对应。** `HapReads.hap_reads`：第 `n` 个读取恰好位于客户端第 `n` 个请求的区间，持有的内容满足 `HapReads.Held`，即方法、目标、版本、正文相同，`HapForward.kept` 选出的字段名称、值与次序相同。对 `Connection`、`Upgrade`、`TE`、`Transfer-Encoding` 与带下划线的名称，`Held` 不作判断；HAProxy 在读取时就会改写或丢弃它们。

**IV538：客户端后缀。** 合法的后缀可以保留，不需要 IV-F134 的窄观察。`us` 是 HAProxy 读完的请求之后客户端写出的任意有限段文本，条件是每段按严格语法是一个请求（`ConnSafe.TextsOf`）。它们可以完全没有到达、只到达一部分，或者已在缓冲区中而 HAProxy 尚未处理。

<a id="iv539"></a>
**IV534、IV539：`ip` 的审查。** `HapOrigin` 的执行在最后一个请求读完时结束，没有“HAProxy 开始读取下一个请求”的事件。模型中能看到的只有缓冲区里剩下的字节 `HapReads.waiting`，`HapReads.unread` 证明它们从客户端下一个请求的起点开始，是后续文本的一个前缀。

- 剩余字节不等于已经开始读取：HAProxy 可能只是收到而没有处理。所以没有把它定义为 `ip`，也没有定义 `ip = None`。
- **证据缺口 IV-O391**：HAProxy 的函数模型没有记录未完成的读取。补上它需要在执行中保留停在请求中间的 `HapDemux` 状态。
- `HapReqC.begun_client`：如果把这些剩余字节中属于下一个请求的部分当作未完成的读取，位置条件成立。这是条件性的结论，不说明这种解读正确。

**`Fits` 没有保证的内容（IV-F139）。** `HapReqC.Fits` 只要求未完成读取的起点等于下一个消息的起点，末端不超过它的末端。这正是 `CompatRI` 的要求，本轮保持不变。它没有要求：

- 区间非空，起点不大于终点（`HapReqC.fits_backwards`：末端小于起点的区间也满足它）；
- 末端不超过实际收到的字节；
- 已经发生对应的读取动作。

`ObsWF` 也不限制 `ip`。所以要区分**候选定义允许的区间**与**实现能够产生的读取区间**。这一观察良构性问题已登记给 SD-II。

**IV540：第一跳。** `HapReqC.first_hop`：对任意有限个请求，`ReqHCCI Held` 成立当且仅当 `ip` 位于客户端的下一个请求处。不使用任何服务器。

<a id="iv541"></a>
## B2：HAProxy 到 nginx（IV541–IV550）

**IV541：写方。** 使用 `HapFwdObs.up_w` 的前 `j` 项。默认取 `by_kernel`，定理对 2 到已附着消息数之间的每个 `j` 成立。

**IV542、IV543：nginx 的读取记录。** `NgxReads.ngx_places` 从 nginx 两次接受时的状态算出位置，`NgxReads.ngx_places_reads` 与 `NgxTwoSafe.readers` 相符。值是 `HapToNgx.Takes` 给出的请求，`NgxReads.takes_one` 新证明它是唯一的，所以“nginx 持有什么”由它的状态决定，而不是从对应关系中选出来的。

**IV544、IV545：对应。** `NgxReads.ngx_texts`：两个区间恰好是 HAProxy 自己记录中前两个消息的区间。`NgxReads.holds_values`：nginx 持有的任何这样的记录都满足 `NgxHF.Corresponds`，并与客户端请求满足 `HapToNgx.Same`。

**IV546–IV548：nginx 没有接受的消息。** `NgxReads.behind` 对第三个及以后的每个消息给出：

| 状态 | 判断依据 |
| --- | --- |
| 全部到达、部分到达、完全没有到达，三者之一 | 到达的字节与消息区间的比较（`HapFwdObs.Phase`） |
| 内核没有接受它的任何字节，则完全没有到达 | `HapFwdObs.by_kernel` |
| 它的区间不在 nginx 完成的读取中 | `NgxReads.ngx_places` |

两个请求之后到达的字节 `NgxReads.later` 从第三个消息的起点开始，是后续文本的一个前缀。这些消息留在写方记录与 `fq` 中，不影响一致性：SD-II 允许读方少读。

**IV549：nginx 模型缺少的观察。** 执行在第二次接受时结束。因此缺少：

- **证据缺口 IV-O392**：第二个请求之后，nginx 是否开始读取第三个消息，读到哪里。`NgxReads.later` 只说明到达，不说明读取。`HapReqC.begun_server` 与第一跳相同，只给出条件性的结论。
- 第三个及以后的完整读取。`Hops` 只有两次接受。
- 拒绝。nginx 拒绝的请求在 `iobs` 中没有对应的字段。

**IV550：第二跳。** `HapReqC.second_hop`：`ReqHCCI Corresponds` 成立当且仅当 `ip` 位于第三个消息处。

<a id="iv554"></a>
## B3：合成（IV551–IV559）

**IV554、IV555：来源与内容。** `HapReqC.chain` 对 nginx 完成的每个读取 `i` 给出唯一的客户端序号 `n`：`((0,n),i)` 在 `fq` 中，且是第 `i` 项的唯一来源，也是 `HapToNgx.Traced` 的来源。`chain` 只说明已有的 `Traced` 来源必然等于 `n`；`HapReqC.origin_chain` 是可以直接引用的完整形式，同时给出 `Traced` 来源的存在与唯一、`fq` 的绑定和四个请求值之间的对应（IV-F140）。序号来自附着记录，不来自内容比较。沿这个序号，内容逐段对应：

```text
客户端写出 q ─Held─ HAProxy 持有 v
           └─FwdCorr─ HAProxy 写出 a ─Corresponds─ nginx 持有 c      且 Same q c
```

允许的变换是 `kept` 之外的字段的增删、字段名改为小写，以及 nginx 丢弃它不接受的字段名。

<a id="iv556"></a>
**IV556、IV557：SD-II-R-III。** `RHop3` 把结论分为三类，对应如下：

| 类别 | `RHop3` 中的条件 | 本轮的结果 |
| --- | --- | --- |
| 观察良构 | `fqc = true` 时每个上游请求在 `fo` 或 `fq` 中 | `HapReqHop3.lift_forwarding`：取 `fqc = true`、`fo = []` 时成立，依赖 IV-O390 的 `XBack` |
| 观察完整 | 两个写方已知，`fqc` 与 `frc` 为真 | 两个写方已知；`fqc` 同上；`frc` 没有依据，不能置真 |
| 确定的一致 | `Cons3` | `HapReqHop3.lift_values` 给出转发值的条款；`HapReqHop3.lift_iff`：其余恰好是两跳的 `HCCIx` 与响应条款 |

因此不能对这次执行给出 `Safe3`。

**截取不一致时的判定。** `HapReqHop3.cuts`：以 `j` 截取写方，以 `j'` 截取 `fq`，并声称 `fqc = true`、`fo = []`。

- 值的条款对任何 `j`、`j'` 都成立，因为 `Cons3` 只判断双方的值都已知的项。
- 完整性条款成立当且仅当 `j ≤ j'`。

所以 `fq` **落后**于写方时判为 `Ill3`；`fq` **超前**于写方时，这两条都不会发现，与 R-II 的 `HapFwdC.cut_together` 不同。

**R-IV 的变化（IV-F143）。** 尚未合入的 R-IV（#758，读取的提交是 `71cd584`）在 `RHop4.WF4` 中要求 `fq` 引用的上游请求存在，`fq_dangling_up` 把超前的 `fq` 判为 `Ill4`。所以超前的情况在新接口上已有良构性限制。本轮没有对 R-IV 证明定理；新接口上的截取条件，以及它能恢复 `HapFwdC.cut_together` 的多少内容，由 IV-X-C1 证明。`HapReqC.whole_rest` 针对的是 SD-II-R-II 的 `HCC2`，不能直接用于 R-IV 或以后的候选。

<a id="iv558"></a>
**IV558：`FwdCorr` 的粒度。** 问题是：它保留的信息，是否足以支持当前执行域中已经建模的 HTTP 处理决定？

**回答：在客户端请求合法（`ser_ok`）的条件下，对下表中 `HapFwdKeeps.Decisions` 的各项足够；对持久连接，以及 `Upgrade`、`TE` 与带下划线的字段，信息不足。** 没有列在表中的决定，本轮不作判断。

| 决定 | 已有模型 | 结果 |
| --- | --- | --- |
| 正文长度，定界是否迫使关闭 | `Spec.ReqBody`、`Spec.Framing`，任何 profile | 保持 |
| 目标 URI 与权威 | `HFTargetUri.target_of`、`Spec.effective_authority` | 保持 |
| 下一跳的目标、经 `Via` 判断环路、`Max-Forwards` | `HFProxy.next_target`、`HFProxy.LoopOk`、`Proxy.mf_value` | 保持 |
| 是否期待 100 (Continue) | `HFProxy.expects` | 保持 |
| 是否保持连接 | `Spec.persistent` | 信息不足，`HapFwdKeeps.persistence_open`、`HapFwdKeeps.persistence_free` |
| `Upgrade`、`TE` 字段 | 字段值 | 没有约束，`HapFwdKeeps.upgrade_free`、`HapFwdKeeps.te_free` |
| 带下划线的字段 | 字段值 | 没有约束，`HapFwdKeeps.underscore_free` |

`HapFwdKeeps.decisions_kept` 是保持定理，`HapFwdKeeps.end_to_end` 把它延伸到 nginx 持有的请求。

**后三行的准确含义（IV-F141、IV-F142）。**

- `HapFwdKeeps.persistence_open` 是同一个输入的两个输出，都合法，都满足 `FwdCorr`，是否保持连接的决定不同。所以这个关系不能唯一决定持久性。`HapFwdKeeps.persistence_free` 只说明总有一个满足关系而不保持连接的输出，不说明任何输出都有一个决定相反的输出。
- `HapFwdKeeps.upgrade_free`、`HapFwdKeeps.te_free`、`HapFwdKeeps.underscore_free` 只说明关系允许输出带有任意的这类字段，即**关系本身没有约束它们**。它们没有证明这样的输出满足完整的 HTTP 合法性，没有证明 HAProxy 的函数模型能产生它们，也没有说明真实实现会有不同的处理行为。
- 模型实际受到的限制由下面的 `HapFwdKeeps.sent_more` 给出。持久连接与升级是逐跳的决定，不应要求它们在两跳上相同。

**更强的关系。** `HapFwdKeeps.FwdMore` 在 `FwdCorr` 之外说明：输出没有 `Upgrade`，没有带下划线的名称，`TE` 至多是 `trailers`，连接选项是客户端的选项去掉三个后至多再加一个 `close`。它的陈述中没有 HAProxy 的记录，HAProxy 的每个消息都满足它（`HapFwdKeeps.sent_more`），所以同一观察上 `ReqFwdC FwdMore` 也成立（`HapReqC.sees_more`）。在它之下，后端连接是否保持只取决于 HAProxy 有没有加 `close`（`HapFwdKeeps.more_persistence`），nginx 读出的决定与 HAProxy 写出的相同（`HapFwdKeeps.ngx_persistence`）。

**裁决：** `FwdCorr` 保留为内容对应关系，`FwdMore` 保留为当前 HAProxy 模型能够证明的更强关系，暂不把 `FwdMore` 提升为 SD-II 的通用转发定义。

**移交 SD-II：** `fwdok` 应当包含多少逐跳信息，由 SD-II 决定。带下划线的字段可以是端到端的，HAProxy 丢弃它而 `FwdCorr` 不反映这一点；若 SD-II 关心后端应用对这类字段的使用，需要更细的关系。本轮没有研究一般的语义充分性。

<a id="iv559"></a>
**IV559：完整 `HCC` 还缺什么。** `HapReqC.whole_rest`：在 `Known2` 与两个 `ip` 的位置条件下，`HCC2` 恰好等价于 `ReqProj.Answers`。

| 缺少的证据 | 状态 |
| --- | --- |
| 两跳的响应归属（`LRespI`）与响应转发（`RelayC`） | 没有模型 |
| `Known2` 中响应区间与编号的良构性 | 没有模型 |
| 未完成的读取 | IV-O391、IV-O392 |
| 流与后端连接的编号关联 | IV-O390，前提 |
| nginx 的第三次及以后的读取 | 执行域之外 |

<a id="iv560"></a>
## IV560：关口

| 问题 | 回答 |
| --- | --- |
| 两跳的请求读取与写入是否一致？ | 是，在主定理的条件下，剩余条件只涉及没有记录的 `ip` |
| 转发一致是否对同一次执行成立？ | 是，三个结论使用同一个观察 `e2` 与同一次 `Hops` 执行 |
| 是否依赖 nginx 的结果反推来源？ | 否。`fq` 来自附着记录；`scripts/check-iv-life.sh` 检查 HAProxy 的读取记录、转发记录与第一跳都不引用 nginx 的任何常量 |
| 是否形成了完整的 `HCC` 结论？ | 否，响应方向没有证据 |

**建议：请求方向到此闭合，批准 IV-X-C，建立最小响应归属模型。** 理由是 `HapReqC.whole_rest` 已把剩余部分归结为响应条款，继续扩大请求方向不会缩小它。模型只需要三种事件：后端连接上响应的开始与结束属于当前附着的消息；响应交给哪个流；流的响应写到客户端连接的哪个请求。适配应针对 SD-II-R-IV 按响应实例的记录，因此宜在 #758 合入之后固定接口。IV-O391、IV-O392 可以在需要未完成读取的安全事件时再处理。

**裁决（2026-12-27）：** 核心证明通过，请求方向阶段闭合，批准进入 IV-X-C（响应归属与回传语义），第一阶段为 IV-X-C1（IV561–IV590）。IV-O391、IV-O392 暂时保留。

## 评审整改（IV-F138–IV-F143）

| 编号 | 整改 |
| --- | --- |
| IV-F138 | 首段区分已完成的读取与包含未完成读取的历史 |
| IV-F139 | [IV539](#iv539) 之后写明 `Fits` 没有保证的内容，增加 `HapReqC.fits_backwards`，登记给 SD-II |
| IV-F140 | 增加 `HapReqC.origin_chain` |
| IV-F141 | [IV558](#iv558) 注明 `ser_ok` 条件与决定的范围，增加 `HapFwdKeeps.persistence_open` |
| IV-F142 | [IV558](#iv558) 把三个字段的结论限于关系没有约束它们 |
| IV-F143 | [IV556](#iv556) 登记 R-IV 的引用有效性 |

已有定理的陈述与前提没有修改。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapReqC.request_history` | 主定理：两跳请求一致与请求转发一致 |
| `HapReqC.first_hop`、`HapReqC.second_hop` | 每一跳的 `ReqHCCI` |
| `HapReqC.origin_chain`、`HapReqC.chain` | nginx 每个读取的唯一来源与逐段内容 |
| `HapReqC.whole_rest` | `HCC2` 的剩余条件 |
| `ReqProj.hcci_split`、`ReqProj.hcc2_split`、`ReqProj.req2_local` | 请求投影与原定义的关系，与实现无关 |
| `HapReads.hap_reads`、`HapReads.unread` | HAProxy 的读取记录，未读的字节 |
| `NgxReads.ngx_texts`、`NgxReads.holds_values`、`NgxReads.takes_one`、`NgxReads.behind` | nginx 的读取记录，后续消息 |
| `HapReqHop3.lift_iff`、`HapReqHop3.cuts` | SD-II-R-III 的适配 |
| `HapFwdKeeps.decisions_kept`、`HapFwdKeeps.end_to_end`、`HapFwdKeeps.sent_more` | `FwdCorr` 保持的决定，更强的关系 |

引用时必须注明：HAProxy 与 nginx 的函数模型；一条客户端连接与一条后端连接；nginx 接受两个请求；没有配置规则；HTTP/1.1，origin-form 或 `*` 目标，无正文或完整定长正文；请求方向；未完成的读取没有记录；编号层面的关联来自 IV-O390。
