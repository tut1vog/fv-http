# 跨协议转换安全规范（v13，SD101–SD110）

目标：输入、输出处在不同载体上时，转换要满足什么，才能把逐跳的 `StructIntegrity` 传下去。逐跳安全推出端到端安全是要证明的命题，不是前提。所有已冻结定义不变。

## 1. v12 声明审计（SD101）

| 问题 | 处理 |
| --- | --- |
| SD-R41 H2 的覆盖分量按定义成立 | v12 矩阵已标注：H2 的 `tg = avail` 两边都是 `dtags`，**定**。实质证明的是内容、顺序与无重复。H3 的标签来自另外维护的幽灵记录，所以覆盖分量是**证**。三个协议的 `ObsAdequate` 证据强度不同 |
| SD-R42 `transfer` 只是逻辑组合 | v12 已注明。承担证明责任的是 `ObsPreserved`；三条内容定理在第一次实际使用时再包装成实例 |
| SD-R43 H2 两套观察 | v12 矩阵已注明：结构保证用 `Enter`，内容保证用 `dtags`，二者是同一次执行（`h2_joint`）上的两条独立定理，前者不由后者推出。跨协议组合时必须分别引用 `h2_chain_si_timed` 和 `h2_commit_data` |

## 2. 已有转换性质审查（SD102）

| 已有结果 | 说的是什么 | 对应本轮接口 |
| --- | --- | --- |
| `CompSpec.IdPreserving`、`id_preserving_compose` | 身份映射单射，且可组合 | SD104 `TransInj`（`SDTransInst.trans_inj_of_id`） |
| `CrossId.h2_downgrade_id`、`h3x_downgrade_id` | 后端位置 → 前端流：定义域完整、单射 | SD104 `TransSource` + `TransInj` 的 H2/H3→H1 实例 |
| `CrossId.DowngradeOrder` | 第 i 次写出是第 i 个提交流的翻译（模型前提） | SD104 的 `src`；`DownOrder.h3xf_downgrade_order`、`h2f_downgrade_order` 对提交即转发的前端证明了它；`downgrade_order_not_free`、`qsched_pool_breaks` 说明它不是免费的 |
| `XSpec.h2_xsecure`、`h3_xsecure` | 每个后端提交都有一个前端请求，且不重复使用 | 请求层的 `TransSource` + `TransInj` + `SemPres`（关系 `H2Chain.R_h2`） |
| `NgxPolicy.ngx_fwd_policy` | nginx 转发时对请求的改写关系 | SD105 的内容改写策略；SD107 的 `Rel` |
| `DowngradeAgree.from_data_reads_one`、`trans_agree_h2` | 翻译后的字节在后端被读成恰好一个请求 | SD106 中 B 跳的 `HopSI` 与 `Exclusive` 的来源 |
| `H2Trans.ex_cl_verbatim_smuggles` | 原样复制 content-length 的翻译器让后端读出第二个请求 | B 跳 `HopSI` 失败的具体例子 |
| `H2Chain.h2_chain_corresp`、`H3Chain.h3_chain_corresp` | 后端已读提交与前端提交对应（要 `rt_ok`） | SD104 在后端已读部分上的实例 |
| `CompSpec.committed_ignores_provisional` | 性质只看已提交请求 | SD108：取消和重置只影响未提交的请求 |

结论：身份层（`IdPreserving`、`downgrade_id`、`XSecure`）已经比较完整；缺的是一个把两跳的结构完整性和身份连起来的组合定理，以及生命周期的形式化。

## 3. 转换接口（SD103–SD108，`theories/SDTrans.v`）

- **SD103 异构载体**：`hop U` 是同一载体上的一组写方和读方报文，`HopSI` 是它的结构完整性。输入载体 `UA` 与输出载体 `UB` 是无关的类型，足迹从不跨载体比较，跨过去的只有身份。
- **SD104 身份**：输入事件是 A 的读方报文（按位置命名），输出事件是 B 的写方报文（`w_id`）。`src` 把输出写出映射到它承载的输入提交。`TransSource`：每次输出写出都承载一个输入提交；`TransInj`：一个输入提交不被两次写出承载。
- **SD105 策略**：`pol i ∈ {转发, 拒绝, 待定}`，`TransPolicy`：只写出转发的提交（`e2e_policy`）。重试就是同一个提交被写两次，即 `TransInj` 失败（`retry_dup`）。所以合法重试必须另加条件：后端最多提交其中一次。
- **SD106 结构保持**：
  - `e2e_origin`：`HopSI A` ∧ `HopSI B` ∧ `TransSource` ⇒ `E2EOrigin`。每个最终读方报文由某次输出写出拥有；该写出承载一个输入提交；这个输入提交又由某个原始写方报文拥有。
  - `e2e_exclusive`：`TransInj` ∧ B 读方 `Exclusive` ⇒ `E2EExclusive`，即两个最终报文不会来自同一个输入提交。
  - 逐跳完整性本身不组合：`hops_si_not_e2e`（注入的写出，两跳各自完整）；`e2e_needs_inj`（同一提交写两次）；`e2e_needs_exclusive`（一次写出被读成两个报文，`StructIntegrity` 允许，见 `SDGeneric.si_not_exclusive`）。
- **SD107 语义保持**：`SemPres`：每次输出写出的内容与它承载的输入提交的内容满足声明的关系 `Rel`。它与结构保持互相独立：`origin_not_sem`、`sem_not_origin`。共享状态：`UnitLocal`（内容只由提交的单元决定）与 `SharedCtx`（由单元和共享上下文决定）；`shared_not_local`；`SDTransInst.h2_headers_not_unit_local`：H2 解码后的头部不是本流帧的函数。所以 H2/H3 的头部语义契约必须把 HPACK/QPACK 状态作为输入。
- **SD108 生命周期**：两跳事件在同一条轨迹上（`tev`）。`LifeSafe`：后端只提交其输入提交已在 A 上提交的写出。前提 `BReaderOK`：后端只提交写完且未中止的报文。
  - `sf_life`：存储转发（写出在提交之后开始）⇒ `LifeSafe`。
  - `stream_life`：流式转发，只要报文结尾在提交之后才写出，也 ⇒ `LifeSafe`。
  - `sf_stream`：存储转发是带门控流式的特例。
  - `stream_ungated`：没有门控的流式转发里，后端可能先提交，前端随后才取消。

## 4. 非空性与独立性（SD109）

`trans_nonvacuous`：一个正常转换场景。A 的载体是（流, 偏移），B 的载体是字节偏移，两条流转成两个后端请求，所有前提和两条端到端性质都成立。

| 由 ↓ 推出 → | 端到端来源 | 端到端唯一 | 语义保持 | 生命周期安全 |
| --- | --- | --- | --- | --- |
| 两跳 `HopSI` | 否（`hops_si_not_e2e`） | 否 | 否 | 无关 |
| + `TransSource` | **是**（`e2e_origin`） | 否（`e2e_needs_inj`） | 否（`origin_not_sem`） | 无关 |
| + `TransInj` + B `Exclusive` | 是 | **是**（`e2e_exclusive`） | 否 | 无关 |
| `SemPres` 单独 | 否（`sem_not_origin`） | — | 是 | 无关 |
| `BReaderOK` + 存储转发或带门控流式 | 无关 | 无关 | 无关 | **是**（`sf_life`、`stream_life`） |

## 5. v13 基线（SD110）

**冻结的转换接口**：`SDTrans.HopSI`、`TransSource`、`TransInj`、`TransPolicy`、`E2EOrigin`、`E2EExclusive`、`SemPres`、`LifeSafe`。旧哈希不变。

**H2/H3 → H1 实例化义务（SD111–SD120）**：

| 义务 | 已有材料 | 缺口 |
| --- | --- | --- |
| `HopSI A` | `h2_chain_si_timed`、`h3_chain_si` | 无（H2 头部来源是契约） |
| `HopSI B` | `h1_conservative`、`exec_smuggling_free`（K3） | 翻译器输出满足 `MsgFaithful`：由 `DowngradeAgree.from_data_reads_one` 一类结果提供 |
| `TransSource`、`TransInj` | `h2_downgrade_id`、`h3x_downgrade_id`、`trans_inj_of_id` | 把 CrossId 的映射写成 `src`，并对接 `SDGenericH1.h1_w` 的 `w_id` |
| B 读方 `Exclusive` | — | 要从 H1 读方报文端点的良构条件（`DWF`）推出，尚未证明 |
| `TransPolicy` | `ngx_fwd_policy` | 拒绝的流不写出 |
| `SemPres` | `XSpec.h2_xsecure`、`h3_xsecure`（关系 `R_h2`） | 头部关系要以 HPACK/QPACK 状态为输入 |
| `LifeSafe` | `DownOrder.h3xf_downgrade_order`（提交即转发） | 流式转发要另证报文结尾的门控（`StreamProfile`） |
