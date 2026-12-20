# INV-VII：联合执行轨迹上的生命周期不变量（INV61–INV70）

INV-VI（[`inv-v6.md`](inv-v6.md)）在通用层给出义务的五个状态，并分别接入了 `ESClose`/`ESAbort` 的请求方向完成状态与 ES-V-H 的字节层生命周期，但两者不在同一次执行中。本轮在 ES-V-I（[`execution-semantics-v18.md`](execution-semantics-v18.md)）的联合轨迹上（同一条 `ESBytes.BStep` 执行，从请求与响应两个方向读）建立一个联合不变量，证明它在初态成立、在每类事件下保持，并在任意有限执行前缀上成立，最后接入 ES180。

新文件：`theories/INVJoint.v`（INV61 的通用部分，只依赖 `INVCore` 与 `INVOblig`，不提 HTTP）、`theories/INVJLife.v`（INV61–INV69，应用）。INV01–INV60 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV61 定义 | 两阶段义务：先在一个组件中排队，交给第二个组件后按 `INVOblig.lst` 推进；六个状态 `jst` 与顺序 `jadv`（排队只能离开到交出之后的状态，不能回到排队）；联合不变量 `JInv`：派发记录与提交一致；六状态分类；每个交付（中间或最终）恰有一个所有者，是收到交付的客户端发出的已派发提交；每个提交至多一个最终响应；排队的提交没有交付 | `INVJoint.jst`、`INVJoint.jadv`、`INVJoint.jclass`、`INVJoint.jadv_lift`、`INVJoint.jclass_adv`、`INVJoint.jpartition`、`INVJLife.JInv`、`INVJLife.Owner` |
| INV62 初态 | 初态满足 `JInv` | `INVJLife.jinv_init` |
| INV63 提交与派发 | 提交增加一个排队的提交，其他状态不变；派发把那个提交从排队变为等待，若该槽位的读方已经停止则直接变为终止，其他状态不变 | `INVJLife.jsubmit`、`INVJLife.jdispatch`、`INVJLife.jdispatch_stopped` |
| INV64 生成与读取 | 生成响应不改变状态；一次读取交付一个响应，恰有一个所有者；最终响应使所有者完成，中间响应使所有者处于部分或终止 | `INVJLife.jgen`、`INVJLife.jread` |
| INV65 中间响应的归属 | 中间响应恰有一个所有者；所有者已离开等待（部分、完成或终止） | `INVJLife.interim_owned` |
| INV66 最终响应唯一 | 最终响应恰有一个所有者，所有者完成；同一所有者的最终响应只有这一个 | `INVJLife.final_owned` |
| INV67 关闭与异常终止 | 请求方向关闭、回收与后端关闭保持 `JInv` 且不改变状态；清除槽位与使槽位停止的读取保持 `JInv`，并使派发到该槽位的请求处于终态，完成的保持完成 | `INVJLife.jclose`、`INVJLife.jwipe`、`INVJLife.jstop` |
| INV68 不可复活与跨代隔离 | 沿任何延续：终止保持终止、永不完成；完成保持完成；不回到排队或等待；重开后旧连接上的请求保持终态、不再收到交付 | `INVJLife.jno_revival`、`INVJoint.jadv_terminal`、`INVJoint.jadv_term_done`、`ESJoint.reopen_bidir` |
| INV69 有限前缀 | `JInv` 是不变量；任意有限历史中每一步都使每个提交的状态按 `jadv` 推进，每个状态都满足 `JInv` | `INVJLife.jinv`、`INVJLife.jprefix` |
| INV70 接入 ES180 | ES180 的第一项就是 `JInv` | `ESJointMain.es180_joint`、`ESJointMain.ht_joint_main` |

## 1. INV61：两阶段义务与联合不变量

通用部分（`INVJoint`）：

| 状态 | 含义 |
| --- | --- |
| `JNone` | 未产生（未提交） |
| `JQueued` | 已产生，未交给第二个组件（已提交、未派发） |
| `JWait`、`JPart`、`JDone`、`JTerm` | 交出之后，`INVOblig.lst` 的等待、部分、完成、终止 |

`jadv`：未产生 → 任何状态；排队 → 交出之后的任何状态；交出之后按 `INVOblig.ladv`。`jadv_no_queue`、`jadv_no_wait`：不回到排队、等待；`jadv_terminal`、`jadv_term_done`：完成与终止是终态且互不可达。`jclass_adv`：“已产生”单调、交出后保持交出、第二阶段按 `ladv` 推进时，状态按 `jadv` 推进。

联合不变量 `JInv b`（`INVJLife`）由五部分组成：

1. 派发记录中的提交互不相同，记录的请求就是提交的请求；
2. `jstat b g = JNone` 当且仅当 `g` 超出提交列表；派发的提交有连接记录，不是排队或未提交；
3. 每个交付恰有一个所有者（`Owner`：派发位置、对应关系、提交的客户端）；
4. 同一所有者的两个最终交付位置相同；
5. 排队的提交没有交付。

## 2. INV62–INV67：逐类事件

| 事件 | 状态变化 | 定理 |
| --- | --- | --- |
| 提交 | 新提交：未提交 → 排队；其余不变 | `jsubmit` |
| 派发 | 该提交：排队 → 等待（读方停止时 → 终止）；其余不变 | `jdispatch`、`jdispatch_stopped` |
| 生成 | 不变 | `jgen` |
| 读取 | 新交付的所有者：最终响应 → 完成；中间响应 → 部分或终止 | `jread` |
| 请求方向关闭、回收、后端关闭 | 不变 | `jclose` |
| 清除 | 派发到该槽位的：未完成 → 终止，完成保持；其余不变 | `jwipe` |
| 使槽位停止的读取 | 派发到该槽位的：完成或终止 | `jstop` |
| 打开（重开） | 旧连接上的：保持终态，之后不再收到交付 | `ESJoint.reopen_bidir` |

`jdispatch_stopped` 是本轮在模型中写出的一个现象：读方停止之后（例如读到 `Connection: close`），请求方向仍打开时，前端仍可把请求派发到同一连接，这个请求一出生就终止。完整 HTTP 实例见 `ESJointWitness.jt_run_stopped`。

`JInv` 在每个可达状态成立（`jinv`），各条“保持”由此得到；各条“状态变化”是逐类事件的直接计算。

## 3. INV68–INV69：不可复活与有限前缀

`jno_revival` 由 `ESJoint.jstat_run`（每一步 `jadv`）与 `INVJoint` 的序性质得到。`jprefix` 用 `INVCore.event_local`：任意有限历史中每一步满足“前后状态都满足 `JInv`，每个提交的状态按 `jadv` 推进”。

安全与活性的划分沿用 INV-VI 第 6 节：这里全部是有限前缀上的安全性质。“每个提交最终完成或终止”没有证明；ES-V-I 给出一条一直等待的无限执行（`ESJoint.idle_forever`），说明它在没有公平性与后端回答假设时不成立。

## 4. 依赖

| 结论 | 依赖 |
| --- | --- |
| `JInv` 第 1 部分 | `ESUnify.unify_dispatch`、`ESJoint.disp_sub_u`（请求方向归纳） |
| 第 2 部分 | `ESJoint.jstat_req`、`ESJoint.id_exists`、`ESJoint.dispatched_partition` |
| 第 3–5 部分 | `ESJoint.joint_owner`、`ESJoint.joint_final_unique`、`ESResp.vinv` |
| 逐类事件 | `ESLife.quiet_req`、`ESLife.quiet_bytes`、`ESGen.vstep_disp`、`ESGen.vstep_read`、`ESResp.resp_exchange_shape` |
| 有限前缀 | `INVCore.event_local`、`ESJoint.jstat_adv`（`ESLife.blife_adv`） |

## 5. 限制

- 联合不变量建立在已有的归纳不变量（`ESResp.VInv`、`ESBytes.BInv`、`ESUnify` 的不变量）之上，`JInv` 在可达状态上由它们推出，不是独立的归纳证明。
- 请求写到一半中止（`ESAbort`）不在联合模型中（见 v18 第 11 节）。
- 只有安全性；没有公平性与活性。
