# 执行语义 ES-R-I：HTTP/1.1 历史的反向可达性（ES81–ES90，义务 O-a′）

DA 分支的 `DAH1.H1Rep` 是“能由一个良构配置表示”的历史类，它是数学上的表示类。DA 已经证明了正方向：在读写方合同下，每次执行的配置都良构，所以它的历史在 `H1Rep` 中（`SDSynObs.exec_refexact` 与 `DAH1.ev_h1rep`）。反方向，即每个 `H1Rep` 历史是否都能由执行产生，DA 没有声称，记为义务 O-a′ 交给 ES。本轮回答它。

新文件是 `theories/ESReach.v`（一般定理与固定的读写实例）与 `theories/ESReachWitness.v`（反例与 RFC 参考模型）。SD v1.0、DA、ES01–ES80 的定义都没有改动，`H1Rep` 的定义保持原样，没有把可达性加进去。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| ES81 审计 | 已有正方向需要头部合同（`HeadFaithful`、`WHead`）。本轮的正方向只需要读方合同、`MsgFaithful` 与“不写空请求”，因为历史不含头部位置 | `ESReach.exec_exactrep`、`ESReach.exec_h1rep` |
| ES82 观察映射 | `ObserveExec h = ev (ends ws) (recf h) (recm h)`；它丢掉字节内容、取到的请求、交付数、关闭与中止、步骤交错、最后一个消费终点 | `ESReach.ObserveExec`、`ESReachWitness.obs_not_injective`、`DAH1.ev_loses_ce` |
| ES83 四个层级 | 配置层（`H1Rep`）、固定读写方层（`ReachE`）、合同层（`HContract`）、RFC 参考模型层 | `ESReach.h1rep_cfg`、`ESReach.ReachE`、`ESReach.HContract` |
| ES84 正方向 | 合同下每个观察都是 `ExactRep`（消息 j 恰好是写入 j），因而在 `H1Rep` 中，并且 `EvSafe` | `ESReach.exec_exactrep`、`ESReach.exec_h1rep`、`ESReach.exec_evsafe` |
| ES85 `H1Rep` 是否蕴含反向可达？ | 按层回答：对合同层，否（截断、跨两次写入、跳过一次写入，三个反例）；对一个固定的、无合同的读写方，是，并且所用执行的配置良构；对 RFC 参考模型，否 | `ESReachWitness.exact_strict`、`ESReach.h1rep_layer`、`ESReachWitness.rfc_strict` |
| ES86 `RefExact`、良构、范围 | 逐条的 `RefExact` 不够：三条消息都满足 `RefExact` 的历史仍不可由合同执行产生；对角形式（`i = j`）才对应合同层。良构与范围不是可达的推论：无合同时会出现空消息与越界消息；空写入使正方向失效 | `ESReachWitness.refexact_not_exact`、`ESReach.refexact_diag`、`ESReachWitness.any_empty`、`ESReachWitness.any_out_of_range`、`ESReachWitness.empty_write_not_h1rep` |
| ES87 带显式条件的反向定理 | `HContract E ↔ ExactRep E`，并且一个固定实例在合同下恰好到达 `ExactRep`；`H1Rep E ↔` 固定无合同实例的某个配置良构的执行观察到 `E` | `ESReach.contract_layer`、`ESReach.ulp_uniform`、`ESReach.h1rep_layer` |
| ES88 观察映射非单射 | 合同实例的两个不同执行观察相同；合同执行上配置的 K3 判决只依赖观察 | `ESReachWitness.obs_not_injective`、`ESReach.obs_verdict` |
| ES89 交换图与安全迁移 | 执行 → 配置 → 历史的方块按定义交换；沿着它 `EvSafe ↔ SmugglingFree`。性质在 DA 与 ES 之间恰好在 `ExactRep` 上双向迁移；DA 的不安全 `H1Rep` 历史只能由不满足合同的读写方产生 | `ESReach.obs_cfg`、`ESReach.es_da_safety`、`ESReach.da_to_es`、`ESReach.es_to_da`、`ESReach.es_to_da_h1`、`ESReachWitness.h1rep_unsafe` |
| ES90 总结 | 第 9 节 | — |

## 1. ES81：已有证明关系的审计

| 结论 | 方向 | 前提 | 说明 |
| --- | --- | --- | --- |
| `DAH1.ev_h1rep` | 配置 → 历史 | `UWF`、`DWF`、`InRange` | 良构配置的历史在 `H1Rep` 中。不涉及执行 |
| `DAH1.h1rep_of` | 历史 → 配置 | `H1Rep` | 由历史读出良构配置 `(cs_of, ce_of, me_of)`，`ev` 后回到原历史。也不涉及执行 |
| `SDSynObs.exec_refexact` | 执行 → 配置 | 读方合同、`MsgFaithful`、`HeadFaithful`、`WHead` | 每次执行的配置良构，并且每条消息 `RefExact`（`i = j`） |
| `SDSpec.exec_smuggling_free` | 执行 → 判决 | 读方合同、`MsgFaithful`、不写空请求 | 每次执行的配置满足 `SmugglingFree` |

所以 DA 与 SD 之间已经有“执行 ⇒ 配置良构 ⇒ `H1Rep`”，但：

1. 它经过头部合同。历史 `ev cs ce me` 不含头部位置 `hs`、`gs`，取 `hs := cs`、`gs := me` 就不需要头部合同。`ESReach.exec_facts` 直接从 `SDContract.exec_ends_nms` 与 `SDH1.runrec_inv` 得到消息与写入的对应；
2. 它是“执行 ⇒ `H1Rep`”的单向结论，`H1Rep` 是否被执行填满，以及填满需要什么读方，没有任何已有结论回答。`h1rep_of` 只回到配置，不回到执行。

## 2. ES82：`ObserveExec` 与它丢掉的信息

`ESReach.ObserveExec h`：对执行 `h = s :: t`，

    ObserveExec h = ev (ends (s_fwd s)) (recf h) (recm h)

即 DA 的 `ev` 作用在执行读出的配置上：写入边界来自前端提交的写入（`SDH1.ends`），第 j 条消息是区间 `[recf 的第 j-1 项, recm 的第 j 项)`。

保留的信息：写入数与每次写入的长度；读方提交的次数；每条消息的起点（即上一次消费终点）与终点。

丢掉的信息：

- 字节内容与读方取到的请求值（只保留位置）；
- 交付数 `s_dlv`、前端与读方的关闭标志、中止留下的残余字节；
- 步骤的交错次序（写、交付、读的先后）；
- 最后一次提交的消费终点（`ev` 只用 `ce` 的前缀，`DAH1.ev_loses_ce`）。

`ESReachWitness.obs_not_injective`：同一个合同实例的两个执行，一个只写入，一个写入后又交付了一个字节，它们不同、交付数不同，观察相同。

## 3. ES83：四个层级与集合

| 层级 | 集合 | Rocq 中的形式 | 量词 |
| --- | --- | --- | --- |
| 配置层（数学载体） | `H_rep` | `DAH1.H1Rep`；等价于“某个良构配置的 `ev`”（`ESReach.h1rep_cfg`） | 对配置存在量化 |
| 固定读写方 | `H_exec(I)` | `ESReach.ReachE A W Q' wbytes P mr me`：这个实例的某个执行观察到 `E` | 实例固定，对执行存在量化 |
| 满足合同的执行 | `H_contract` | `ESReach.HContract`：存在满足 `faithful_tr`、`accept_stable`、`MsgFaithful`、不写空请求的实例及其执行观察到 `E` | 对实例与执行都存在量化 |
| RFC 参考模型 | `H_RFC` | `H_exec(RFC)`：RFC 后端 `InstH1.spec_full_mr strict` 读 `ReqFwdSp.qw_bytes_sp` 写出的请求，消息终点 `SDTransRun.me_sp` | 实例固定 |

本轮严格区分两种量词次序：

- “存在一个实例，对所有历史”：一个读写方覆盖整个类。`ESReach.ulp_uniform` 与 `ESReach.h1rep_layer` 是这种形式；
- “对每个历史，存在一个实例”：每个历史各用一个读写方。`ESReach.HContract` 按定义是这种形式。

前者蕴含后者。本轮的两个反向定理都给出前者，所以两种次序下的集合相同。

三类对象也分开：配置层是数学载体；RFC 参考模型是仓库里按 RFC 写成的读方模型，仍是模型；真实实现不在本轮范围内，本文没有任何关于真实实现的结论。

## 4. ES84：正方向

合同（`ESReach` 的 `Forward` 一节）：`faithful_tr wbytes view R P mr`、`accept_stable mr`、`MsgFaithful ... me`、`∀ w, P w → wbytes w ≠ []`。

- `ESReach.exec_exactrep`：每个执行的观察都是 `ExactRep`。`ESReach.ExactRep E` 是历史上的条件：存在递增的结束列表 `cs` 与 `k ≤ |cs|`，使写入是 `cs` 的块，并且接收恰好是前 `k` 次写入，`recvs E = xrecvs cs k`，第 j 条接收就是区间 `[prev cs j, cs_j)`；
- `ESReach.exactrep_h1rep`：`ExactRep ⊆ H1Rep`；
- `ESReach.exec_h1rep`：所以每个观察在 `H1Rep` 中；
- `ESReach.exec_cfgwf`：执行读出的配置（`hs := cs`、`gs := me`）良构；
- `ESReach.exec_evsafe`：每个观察都 `EvSafe`。

## 5. ES85、ES87：逐层的反方向

### 5.1 合同层：`H_contract = ExactRep`

固定实例（`ESReach.umr`、`ESReach.ume`、`ESReach.uid`、`ESReach.PLp`）：一个字节是一对数 `(a, b)`；读方看它手里的第一个字节，消费 `a` 个字节，报告消息终点为起点加 `b`；写方原样写出。`PLp w`：写入的第一个字节是 `(n, n)`，`n` 是写入长度。`ESReach.ulp_contracts`：这个实例满足全部合同。

`ESReach.exactrep_reach_lp`：对 `ExactRep E`，构造执行：把第 i 次写入写成首字节为 `(len_i, len_i)` 的块，全部写出，一次交付全部字节，然后读 `k` 次。第 j 次读时读方站在 `prev cs j`，消费并报告到 `cs_j`。由此：

- `ESReach.contract_layer`：`HContract E ↔ ExactRep E`。`HContract` 对满足合同的实例存在量化，所以这是合同实例并集的刻画；对任意一个固定的合同实例 `I`，一般只有 `H_exec(I) ⊆ ExactRep`（`ESReach.exec_exactrep`），可以严格（RFC，第 5.3 节）。引用时须保留这个量词；
- `ESReach.ulp_uniform`：这一个实例满足合同，并且 `ReachE(ulp) E ↔ ExactRep E`。

`ESReachWitness.exact_strict` 给出三个在 `H1Rep` 中却不在 `H_contract` 中的历史：

| 反例 | 历史 | 为什么合同执行产生不了 |
| --- | --- | --- |
| `ESReachWitness.trunc_strict` | 写入长 2，消息只含第一个字节 | 合同读方的消息终点就是写入终点（`MsgFaithful`） |
| `ESReachWitness.span_strict` | 两次写入，一条消息覆盖两者 | 合同读方一次只取一个写入 |
| `ESReachWitness.gap_strict` | 三次写入，消息是写入 0 与写入 2 | 合同读方依次取写入，不能跳过 |

所以在合同层，`H1Rep` 不蕴含可达，`ExactRep ⊊ H1Rep`。

### 5.2 固定读写方、无合同：`H1Rep` 由一个固定实例到达

同一个读方 `umr`，写入不受限制（`ESReach.PAny`）。对 `H1Rep E`，用 `DAH1.h1rep_of` 读出良构配置 `(cs, ce, me)`，在每条消息起点 `ms_j` 放字节 `(ce_j − ms_j, me_j − ms_j)`（`ESReach.code_of`），按 `cs` 切成写入（`ESReach.chunks`），然后同样全部写出、全部交付、读 `|me|` 次（`ESReach.run_exec`）。

- `ESReach.h1rep_reach_any`：每个 `H1Rep` 历史都由这一个实例的某个执行产生，并且该执行的配置良构（`ESReach.CfgWF`）；
- `ESReach.h1rep_layer`：`H1Rep E ↔` 存在这个实例的执行，观察为 `E` 且配置良构。

这里的“良构”是条件，不是可达的推论：同一个实例不加这个条件时会到达 `H1Rep` 之外的历史（第 6 节）。所以 `H_rep ⊊ H_exec(umr, PAny)`。

### 5.3 RFC 参考模型：严格小于合同层

- `ESReachWitness.rfc_contracts`：RFC 实例满足全部合同（`SpFull.spec_full_tr_sp`、`InstH1.spec_full_stable`、`SDTransJointH.me_sp_faithful_ok`、`SDTransJointH.qw_bytes_sp_ne_ok`）；
- `ESReachWitness.rfc_exactrep`：所以 `H_RFC ⊆ ExactRep`；
- `ESReachWitness.rfc_strict`：只有一次长 1 字节写入的历史是 `ExactRep`，但 RFC 请求至少有两个字节（`ESReachWitness.rwb_len`），所以 `H_RFC ⊊ H_contract`。

`H_RFC` 的精确刻画（哪些写入长度序列能由合法的 RFC 请求实现）本轮没有给出，见第 10 节。

### 5.4 包含关系汇总

    H_RFC  ⊊  H_contract = ExactRep = H_exec(umr, PLp)  ⊊  H_rep = 配置层 = { 观察 | umr、PAny 的执行，配置良构 }  ⊊  H_exec(umr, PAny)

每个包含都分别证明：`⊆` 由正方向定理给出，`=` 由两个方向分别证明，`⊊` 由具体反例给出。这不是对所有实例的线性链：对一般的固定实例 `I`，若它满足合同，则 `H_exec(I) ⊆ ExactRep`，可能严格（RFC）；若它不满足合同，`H_exec(I)` 可以离开 `H_rep`。无合同实例的并集本轮没有刻画。

## 6. ES86：`RefExact`、良构与范围

**`RefExact` 是逐条消息的条件。** `ESReachWitness.refexact_not_exact`：配置 `cs = [1;2;3]`、`ce = [2;3]`、`me = [1;3]` 良构、在范围内，两条消息都 `RefExact`（分别对应写入 0 与写入 2），但它的历史不是 `ExactRep`，所以没有合同执行产生它。`RefExact` 只说每条消息恰好是某次写入，不说第 j 条消息是第 j 次写入。`ESReach.refexact_diag`：对角形式（每条消息 j 对应写入 j）蕴含 `ExactRep`。`SDSynObs.exec_refexact` 给出的正是对角形式。

**良构不是可达的推论。** 无合同的固定读方 `umr` 会到达：

- `ESReachWitness.any_empty`：一条空消息（读方消费 0 字节、报告终点为起点），不满足 `H1Rep` 的非空条件；
- `ESReachWitness.any_out_of_range`：消息终点超出已发送字节，不满足范围条件。

它们对应 `DWF` 与 `InRange` 不成立的配置。所以 `H1Rep` 的三个条件（非空、有序、在范围内）都是对执行的真实限制，靠合同或者显式的良构条件得到。

**范围。** 合同执行的观察自动在范围内（`ESReach.exec_cfgwf`）。`DAH1.k3_needs_inrange` 已说明 `SmugglingFree` 与 `EvSafe` 的对应需要 `InRange`；本轮的 `ESReach.es_da_safety` 在合同执行上使用这个对应，范围由执行给出，不是假设。

**空写入。** `ESReachWitness.empty_write_not_h1rep`：一个从不接受的读方满足三条读方合同，但允许空写入时，一步写入就使历史离开 `H1Rep`（发送列表 `[0]` 不递增）。正方向定理中“不写空请求”这一前提不能无条件删除。

## 7. ES88：一个历史，多次执行

观察映射不是单射（`ESReachWitness.obs_not_injective`，并且 `DAH1.ev_loses_ce`）。在多对一的情况下，保留的性质是只依赖观察的性质：

- `ESReach.obs_verdict`：两个合同执行观察相同时，它们配置的 `SmugglingFree` 判决相同；
- `ESReach.es_da_safety`：每个合同执行上，`EvSafe(观察) ↔ SmugglingFree(配置)`；
- `DAH1.ev_loss_harmless`：在配置层，丢掉的最后消费终点不影响 K3 判决。

不保留的性质是依赖被丢掉信息的性质：交付数、关闭与中止、字节内容、读方取到的请求值、步骤次序。本轮没有在历史上讨论它们，ES 中依赖这些信息的结论（重试、关闭、观察层级）仍在执行层陈述。

## 8. ES89：DA 历史层与 ES 执行层的交换图

    执行 h  ──(ends, recf, recm)──▶  配置 (cs, ce, me)
       │                                   │
   ObserveExec                             ev
       ▼                                   ▼
      历史 E  ═════════════════════════  历史 E

`ESReach.obs_cfg`：方块按定义交换。沿着方块：

- `ESReach.es_da_safety`：合同执行上 `EvSafe ↔ SmugglingFree`；
- `ESReach.exec_evsafe` 与 `ESReach.exactrep_evsafe`：执行侧与历史侧的安全结论一致（后者由前者经 `ESReach.es_to_da` 得到）。

迁移定理：

| 方向 | 定理 | 内容 |
| --- | --- | --- |
| DA → ES | `ESReach.da_to_es` | 在 `ExactRep` 上成立的历史性质，在每个合同执行的观察上成立 |
| ES → DA | `ESReach.es_to_da` | 在固定合同实例全部执行的观察上成立的性质，在每个 `ExactRep` 历史上成立 |
| ES → DA（`H1Rep`） | `ESReach.es_to_da_h1` | 在固定无合同实例的配置良构执行上成立的性质，在每个 `H1Rep` 历史上成立 |

`ESReachWitness.h1rep_unsafe`：一条消息跨两次写入的历史在 `H1Rep` 中，不 `EvSafe`，由无合同的固定读方到达，不在合同层。所以每个 `H1Rep` 历史（包括 DA 找到的不安全历史）都可由所构造的无合同抽象实例的一次模型执行产生，但该实例违反读方合同；在合同层中它们不出现。它们在指定 HTTP 实现上是否可达，仍需单独证明。

## 9. ES90：总结

**O-a′ 的解决程度。** 原问题“每个 `H1Rep` 历史是否都能由执行产生”按层级回答：

| 层级 | 每个 `H1Rep` 历史可达？ | 需要的条件 | 依据 |
| --- | --- | --- | --- |
| 配置层 | 是（等价） | 良构 | `ESReach.h1rep_cfg` |
| 固定读写方，无合同 | 是，一个读方到达全部 | 执行的配置良构（显式条件，不是可达） | `ESReach.h1rep_layer` |
| 满足合同的执行 | 否；可达的恰好是 `ExactRep` | 读方合同、`MsgFaithful`、不写空请求 | `ESReach.contract_layer`、`ESReachWitness.exact_strict` |
| RFC 参考模型 | 否；严格在 `ExactRep` 之内 | 同上 | `ESReachWitness.rfc_exactrep`、`ESReachWitness.rfc_strict` |

**需要的假设。** 正方向：读方合同 `faithful_tr`、`accept_stable`，消息终点合同 `MsgFaithful`，不写空请求；不需要头部合同。反方向：没有假设，构造的实例与它满足合同都是定理。

**仍开放的部分。**

1. `H_RFC` 的精确刻画：哪些写入长度序列能由合法的 RFC 请求实现；
2. 无合同实例并集的刻画（本轮只用一个固定实例给出 `H_rep` 的上界与达到性）；
3. 正方向前提的最弱形式：例如只要求可达执行中实际出现的写入非空；
4. 多连接、连接池、多路复用、重试下的历史（不在本轮范围内）。

**引用时的量词。** `H_contract = ExactRep` 是对合同实例并集的陈述；单个固定合同实例只满足 `H_exec(I) ⊆ ExactRep`。`ESReach.ulp_uniform` 的等号只对所构造的那个实例成立，它使用抽象载体，不能解释为现实 HTTP 实现具有同样的表达能力。

**与 DA 的接口。** DA 的历史结论有两种读法：在 `ExactRep` 上，它们与合同执行的结论完全一致（双向迁移）；在 `H1Rep \ ExactRep` 上，它们描述的是违反读方合同的抽象实例的模型执行。DA 的 `H1Rep` 定义不变；它对合同执行是过近似。

**与 PF 的接口。** 按 PF-RQ4 的说法，`H1Rep` 是合同执行历史的过近似：`H1Rep` 上的安全结论迁移到合同执行（`ESReach.da_to_es` 加 `ESReach.exactrep_h1rep`），`H1Rep` 上的违反不一定迁移（`ESReachWitness.h1rep_unsafe`）。`ExactRep` 对合同实例并集是精确的：其上普遍成立的性质迁移到每个合同执行，其上的违反迁移到某个合同实例（`ESReach.contract_layer`）；但某个合同实例上的违反不保证其他固定实例也有。

## 10. 限制与待办

1. 全部结论都在模型内：固定实例、RFC 参考模型都是 Rocq 中的模型，没有在任何真实实现或环境中运行。
2. 历史只来自一条 HTTP/1.1 连接上的一次执行；连接池、多路复用、重试都不在本轮。
3. `H_RFC` 的精确刻画开放；只证明了它严格在合同层之内。
4. ES82 中丢掉的信息只在执行层讨论；历史层上不能陈述依赖它们的性质。
5. 下一阶段按用户的安排是 ES-V（连接池）。（ES-V-A 已完成，见 [`execution-semantics-v10.md`](execution-semantics-v10.md)。）
