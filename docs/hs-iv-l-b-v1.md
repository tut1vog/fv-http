# HS-IV-L B 组：一个响应组在整条运行上的归属（HS232）

HS-IV-L A 组把「运行在一个已写出的响应组**前端**做不到什么」钉死了两条，但没有把它们接成一条沿运行的归纳；A 组报告第 6 节把缺口写成了一张零件表。本轮补上这条归纳，HS232 完成。

三句话的结论：

1. **客户端在一个响应组上记下的，就是这个组**：只要运行从该组的第一个字节开始、该请求名下还没有记录，那么沿任意一条 `HFClientConn.KRun`，客户端在该请求序号下的记录始终是这个组的一个**前缀**，逐条 `Response.rsp_sim`（HS232、`group_run`）。
2. **读完以后是全组**：一旦客户端走到下一条请求（`c_owner` 前进了一格），该序号下的记录就是整个组，逐条 `rsp_sim`，不多不少（`group_run_passed`）。这是 HS-O48b-1 在单条请求上的判定。
3. **中间状态没有附加前提**：读组期间可以有新字节到达、可以发出新的请求、可以写、可以转静默、可以获知输入结束、可以关闭——结论都不变。A 组报告里预告的「按每个中间状态量化 `c_sent`、`c_all` 不变」这两条前提，最终**没有**出现在定理里。

Rocq 改动：新增 `theories/HSTrack.v`（5 条结果）。HS 二十七个文件<!-- hs-count: HSAnswer HSBridge HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 701 -->共有 701 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动；本轮仍然没有碰 HF 的 HS-O44 分支，HS233–HS240 等 #681 完成 HF-F88–F90 并合入后再做。

## 1. 本轮任务与完成情况

| 编号 | 任务 | 完成情况 |
| --- | --- | --- |
| HS232 | 建立运行到响应组的对应，判定 HS-O48b-1 | **已完成**：`group_run`、`group_run_passed`、`group_run_exact`、`group_run_bound` |
| HS233 | 接入 HF-O44 的连接级响应定义 | 未开始，等 #681 |
| HS234–HS235 | 空闲输入与请求级拒绝的判定时刻 | 未开始，等 #681 |
| HS236 | 保持现有 `HSParse.StrictAttrib` 并对 `idle_crosses` 分类 | 未开始，等 #681 |
| HS237 | 定义并判定 `RequestAttrib` | 未开始，等 #681（预期 NO，见第 7 节） |
| HS238 | 定义并判定 `ExceptionAttrib` | 未开始，等 #681 |
| HS239–HS240 | 汇总对 SD 1.0 与 SD-II 的影响 | 未开始 |

评审允许「直接加强现有 `HFMulti` 不变量完成 HS232，无需强制经过 `Answers`」。本轮走的是后一条路：**没有**改 `HFMulti`，也没有经过 `HFAssoc.Answers`，而是直接对 `KRun` 归纳。`HFMulti` 和 HF 的其他文件一行未动。

## 2. 不变量 `GroupAt`

```coq
Definition GroupAt (k : cconn) (q : request) (ws : list response) (h : conn) (k2 : cconn) : Prop :=
  exists ws1 ws2, ws = ws1 ++ ws2 /\ Forall2 rsp_sim ws1 (got_of (c_owner k) (c_got k2)) /\
    ((ws2 = [] /\ c_owner k < c_owner k2) \/
     (exists w2 z2 os2, c_in k2 = w2 ++ z2 /\ Wrote (req_method q) (offers_upgrade q) ws2 w2 false h /\
        c_wait k2 = q :: os2 /\ c_owner k2 = c_owner k)).
```

组被切成两段：已经记下的 `ws1`（逐条 `rsp_sim`），和仍在客户端前方的 `ws2`。关键一点是**后一段本身也是一个 `HFDuplex.Wrote` 组**——`W_interim` 的递归前提恰好就是该组的尾巴，所以归纳假设能原样复用。

三个存在量词把「与这个组无关的东西」全放掉了：

- `z2`：组后面跟着什么字节，不限。新字节到达只是把 `z2` 变长（`c_in` 从尾部增长，`(w2 ++ z2) ++ y = w2 ++ (z2 ++ y)`）。
- `os2`：等待队列里这条请求后面还排着什么，不限。客户端发出新请求时 `c_sent` 与 `c_wait` 同时加一，`c_owner` 不动。
- `ws1`/`ws2` 的切分点：读到第几条，不限。

## 3. HS232 与三条判定

```coq
Theorem group_run c k k' q os ws w z h : KRun c cfresh k ->
  c_wait k = q :: os -> c_in k = w ++ z -> Wrote (req_method q) (offers_upgrade q) ws w false h ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' ->
  GroupAt k q ws h k'.
```

三条推论分别回答三个不同的问法：

| 推论 | 前提 | 结论 |
| --- | --- | --- |
| `group_run_bound` | 无额外前提 | `length (got_of (c_owner k) (c_got k')) <= length ws`：记录数永远不超过组里的响应数 |
| `group_run_passed` | `c_owner k < c_owner k'`（客户端已走到下一条请求） | `Forall2 rsp_sim ws (got_of (c_owner k) (c_got k'))` |
| `group_run_exact` | 记录条数等于组内响应条数 | 同上 |

`group_run_passed` 是三条里最该用的一条：它的前提是运行自身可观察的（`c_owner` 前进了），不需要先知道记录有几条。它说的是两件事合在一起——**该组的响应一条都没丢，不属于该组的东西一条都没被记到这个序号下**。

## 4. 十个 `KStep` 构造子

归纳里逐个构造子都要过一遍。分四类：

| 构造子 | 这一步怎么处理 |
| --- | --- |
| `HFClientConn.KStep` 的 `K_end`、`K_write`、`K_quiet`、`K_close` 构造子 | 不动 `c_in`、`c_wait`、`c_sent`、`c_got` 中与不变量相关的部分，不变量照抄 |
| 其 `K_arrive` 构造子 | 新字节接在 `c_in` 尾部，落进 `z2`，不变量照抄 |
| 其 `K_start` 构造子 | `c_sent` 与 `c_wait` 同时加一项，`c_owner` 不动；新请求落进 `os2` |
| 其 `K_interim` 构造子 | 唯一给非末条响应记账的一步：`HFDuplex.front_read` 给出「读到的与组里下一条 `rsp_sim`」，并把客户端挪到 `w0 ++ z2`；`got_of_snoc` 把新记录接到 `ws1` 后面 |
| 其 `K_final` 构造子 | 末条响应：同样由 `front_read` 对上，之后 `ws2` 空、`c_owner` 前进一格，转入不变量的第一支 |
| 其 `K_skip` 构造子 | 由 A 组的 `HSPipe.group_no_skip` 排除：已写出的响应组前端给不出 `CRefuse` |
| 其 `K_extra` 构造子 | 需要 `c_wait = []`，而不变量给出 `c_wait k2 = q :: os2`，排除 |

`c_owner` 的算术（`length (c_sent) - length (c_wait)`）需要「等待队列不长于已登记队列」。这一条由 `HFClientConn.KInv` 的 `ki_waits` 给出，前提是状态可达，所以定理里带着 `KRun c cfresh k`：它只是「这个状态是从一个新连接走出来的」，不是对运行形状的限制。

## 5. 前提与适用域

如实写清楚这条定理**不**说什么：

1. **起点**：运行必须从该组的第一个字节开始（`c_in k = w ++ z`，`w` 是整组的字节），且该请求序号下还没有记录（`got_of (c_owner k) (c_got k) = []`）。本轮**没有**证明「每个 `HSAnswer.RespSpan` 之前都存在这样一个起始状态」——这仍是 HS-F104 指出的那条适用域限制，没有解除。
2. **组本身**：`Wrote … ws w false h` 的 `d = false`，即服务器写这个组时没有以关闭收尾。`d = true` 的情形（`W_close`）要单独处理，本轮没做。
3. **强度**：结论是 `Forall2 rsp_sim`，即 HS-O48b-1；字面相等（HS-O48b-2）仍然 OPEN，按 HS-F105 的指示不让它阻塞边界安全。
4. **来源**：组是作为前提给进来的。把它接到服务器自己的日志上是 HS-O48a 的事（已证五项，见 HS-IV-K 报告第 7 节）；本轮没有新增任何「记录的唯一来源」结论，HS-F100 的措辞限制继续有效。
5. **多连接、代理改写、HTTP/2**：没有碰，按评审的要求仍不开工。

## 6. 对 HS-O48b-1 的回答

HS-O48b-1 原本的形式是「任意运行上 `Forall2 rsp_sim ws (got_of i (c_got k))`」。本轮给出的判定是：**在单条请求的粒度上成立**，前提只有第 5 节第 1、2 两条（起点与 `d = false`），没有任何按中间状态量化的前提。

还差的是把它沿流水线串起来：对 `c_sent` 里的每一条请求各用一次 `group_run_passed`，需要「第 i 条请求的组从第 i-1 条读完的那个状态起、以该组首字节为起点」这一条衔接。A 组的 `span_end_cases`（`CKeep` 留下 `c_in k' = z`）正是为这个准备的，但串接本身本轮没写。所以：

- **HS-O48b-1（单请求）**：已证。
- **HS-O48b-1（整条流水线）**：仍 OPEN，缺口是上面这一条衔接。
- **HS-O48b-2**：仍 OPEN（字面相等，次要）。
- **HS-O50**（运行 → `Answers` 方向）：`group_run` 没有经过 `Answers`，而是直接给出了 HS-O50 想要的那个结论在单请求上的版本。要把 HS-O50 本身关掉，还需要把 `GroupAt` 的第一支反向接回 `HFAssoc.Answers` 的派生。

## 7. 与 HF #681 的关系

HS233–HS240 等 #681 完成 HF-F88–F90 并合入。本轮重申已经核实并上报的那条事实，供下一轮直接用：在 #681 的 `idle_crosses` 那条运行上，`s_log = [Idled m]`、`s_said = [[r408]]`、`c_sent = [gq]`、`c_got = [(0, r408)]`，`HFMulti.Steady` 与 `Framings` 都成立；由于连接级 408 恰好占住日志位置 0，**现有 `HSParse.StrictAttrib` 在这条运行上仍然成立**。因此它不是 `StrictAttrib` 的反例。HS237 要判定的 `RequestAttrib` 需要在 `StrictAttrib` 之上再加一条「该序号的日志记录是请求级记录」，那条运行才成为它的反例——按评审的预期，`RequestAttrib` 的一般形式不成立。这一条本轮没有机证，是下一轮的事。

不允许的三条路（删除 408、重新标记来源、加强 `Steady`）本轮一条也没走。

## 8. 本轮没有做的事

- 没有改 `HFMulti` 或 HF 的任何定义、定理。
- 没有碰 SD 1.0、SD-II、HS-Proto v1.0 的冻结文本。
- 没有把任何未证条件挪进执行域定义。
- 没有开始代理改写、多连接或 HTTP/2。

## 9. 未决问题清单（HS-O 系列）

- **HS-O41a–c**、**HS-O42**、**HS-O43**：同前。
- **HS-O44a–c**（在 HF，#681 进行中）。
- **HS-O45**、**HS-O46**、**HS-O47**：同前。
- **HS-O48a**：已证（五项，见 HS-IV-K 报告第 7 节）。
- **HS-O48b-1**：单条请求上**已判定**（本轮）；整条流水线仍 OPEN，缺口见第 6 节。
- **HS-O48b-2**：仍 OPEN（次要）。
- **HS-O49**：与 SD-II 候选性质 `R1p_resp` 的对接。
- **HS-O50**：缺口缩小为「把 `GroupAt` 的第一支反向接回 `Answers` 派生」。

## 10. 复现

```
dune build theories/HSTrack.vo
bash scripts/check-hs.sh
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 11. RFC 条文

本轮没有引用规范条文：结论都是对 HF 既有定义与定理（`Wrote`、`front_read`、`KInv`、`got_of_snoc`）与 A 组结果（`group_no_skip`）的组合。**本会话没有独立抓取 RFC 原文**（网络白名单不含 RFC 条文站点）。
