# 互操作语言 IL-IV-D2（IL111–IL120）：HTTP 语言的状态下界

源文件：`theories/ILResource.v`（导入 `ILResidual`、`ILDecode` 等，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

IL-IV-D1 构造的在线解码器缓存无界。本轮回答的问题是：任何正确的在线解码器至少需要多少个状态？工具是 IL-III-C 的剩余理论：两个前缀到达同一运行状态时，它们剩余等价（`ILResidual.same_state_req`）；因此两两不等价的活前缀必须到达两两不同的可达状态（`ILResidual.state_count_bound`）。

| 资源来源 | 模型 | 下界 | 定理 |
| --- | --- | --- | --- |
| 分帧 | 边界模型：任意观察，包括常量观察 | 正文长度为 `N` 时至少 `N` 个可达状态，即 `⌈log₂ N⌉` 比特；长度无上限时不存在有限状态解码器 | `ILResource.frame_states`、`ILResource.frame_bits`、`ILResource.frame_not_finite` |
| 观察 | 完整模型：`qw_view`，正文一次性提交 | 正文长度为 `n+1` 时至少 `256ⁿ` 个可达状态，即 `8n` 比特 | `ILResource.obs_states`、`ILResource.obs_bits` |

两类下界对以下五个语言都成立：

- `qw_ok`
- `Sat qw_ok`
- `ILp fam_spec`
- 接收树语言 `RValid`
- 规范树语言 `ILDecode.SendTree`

对应定理是 `ILResource.qw_ok_seps`、`ILResource.sat_seps`、`ILResource.ilp_seps`、`ILResource.recv_seps`、`ILResource.send_seps`。汇总定理：`ILResource.resource_closure`。

只证明了两个下界（`Ω(log N)` 与 `Ω(N)`），没有证明分帧模型的对数空间上界。因此**不宣称**两种资源需求之间有严格的复杂度分离。

## 1. IL111：资源模型

两个模型用同一组写出和同一个编码（`qw_bytes` 或 `ryield`），只是观察不同。

- **边界模型**：观察任意，下界不依赖观察。最典型的情形是常量观察 `fun _ => tt`，这时解码器只提交报文边界，不需要保存正文。这个模型不是空的：`ILResource.boundary_online` 证明常量观察下 `qw_ok` 在线可实现。
- **完整模型**：观察是 `qw_view`（方法、目标、完整正文），在最后一个字节处一次性提交。

**状态的含义。** `ILOnline.odec` 的状态是解码器在两个字节之间保留的全部内容：控制状态与工作存储合在一起，本轮不把两者分开。已提交的观察是输出，不计入状态。下界对任何实现 `OnlineRealizes` 的解码器都成立，不依赖它的缓存怎样实现。

**比特数的含义。** 「需要 `k` 比特」的形式化表述是：如果某个函数把可达状态单射到 `{0, …, 2ᵏ − 1}`，那么 `k` 不小于下界。

## 2. IL112：任意正文长度的写出族

`ILResource.wl b`：方法为 POST、目标为 `/`，字段为 `host: a` 和 `Content-Length: <length b>`，正文为 `b`。

- `ILResource.wl_ok`：对任意 `b`，`qw_ok (wl b)` 成立。Content-Length 的语法与数值来自 `H1Ser.dec_ok`，字段合法性来自 `Pair.cl_hdr_ok`。
- `ILResource.wl_bytes`：`qw_bytes (wl b) = hdr (length b) ++ b`。头部只依赖正文长度。

## 3. IL113–IL115：分帧

前缀 `ILResource.pfx_at N i` 是长度 `N` 的头部之后再读 `i` 个正文字节。

- `ILResource.frame_live`：当 `i < N` 时，它是活前缀。
- IL113 `ILResource.frame_sep`：当 `i < j ≤ N` 时，两个前缀不等价。论证：补上 `a^{N−i}` 能使第一个前缀成为码字；同样的后缀接在第二个前缀后，得到的是长度 `N` 的码字后面多出 `j − i` 个字节，这与**目标语言自身的**前缀性矛盾。这个论证不看观察，所以常量观察下同样成立。
- IL114 `ILResource.frame_distinct`、`ILResource.frame_states`：至少 `N` 个两两不同的可达运行状态。`ILResource.frame_bits` 把它换成比特数：`log2_up N ≤ k`。
- 有长度上限的实现由 `ILResource.frame_upto` 覆盖：只含正文不超过 `N` 字节的规范写出的语言 `ILResource.qw_upto N`，它的任意解码器已经需要 `N` 个状态。
- IL115 `ILResource.frame_not_finite`：只要每个 `N` 都有码字，就不存在有限状态解码器（`ILResidual.unbounded_not_finite`）。这是关于无界数学模型的结论；有实际长度限制的实现属于上一条。

## 4. IL116–IL118：完整观察

前缀是长度 `n+1` 的头部之后接一个长度为 `n` 的正文前缀 `c`。`c` 遍历 `ILResource.words` 枚举出的全部 `256ⁿ` 个字节串，字母表是 `ILResource.all_bytes`，256 个两两不同的字节（`ILResource.all_bytes_nodup`）。

- IL116 `ILResource.obs_sep`：`c ≠ c'` 时两个前缀不等价。论证：补上一个字节 `a`，第一个前缀给出观察 `c ++ [a]`；若第二个前缀加 `a` 也给出这个观察，则由**目标语言自身的**观察一致性，它必须等于 `c' ++ [a]`，所以 `c = c'`。
- IL117 `ILResource.obs_states`、`ILResource.obs_distinct`：至少 `256ⁿ` 个可达运行状态。
- IL118 `ILResource.obs_bits`：`8n ≤ k`。

| 正文长度 | 状态信息下界 |
| --- | --- |
| 1 KiB | 1,023 字节 |
| 1 MiB | 1,048,575 字节 |
| 10 MiB | 10,485,759 字节 |

这是模型中必需的状态信息，不包括控制逻辑、对象管理、内存分配等实际开销。它依赖「正文一次性提交」这一观察模型。若允许逐步输出正文，需要重新建立资源模型。

## 5. IL119：语言迁移

每个目标语言都直接重新证明分离性质，没有从子语言推出：

- `ILResource.FrameSep`：语言本身是前缀码，且对每个 `N` 都含有长度 `N` 的码字。
- `ILResource.ObsSep`：语言本身观察一致，且对每个正文都含有带完整观察的码字。

`ILResource.seps` 从两类事实推出这两个性质：一是语言的码性质（`ILDecode.recv_code_of` 的各个实例），二是 `wl b` 或它对应的树属于这个语言。树由 `ILRecv.tree_of_send` 得到。五个实例见第 0 节。`ILResource.frame_bound`、`ILResource.obs_bound` 给出一般形式。

## 6. IL120：闭合

`ILResource.resource_closure` 汇总以下内容：

- 五个语言的两类分离性质；
- 常量观察下 `qw_ok` 在线可实现；
- 常量观察与完整观察下，`qw_ok` 都不存在有限状态解码器；
- 完整观察下 `8n` 比特的下界。

| 问题 | 状态 |
| --- | --- |
| 分帧状态下界 `N`、`log₂ N` 比特 | 已证 |
| 无界分帧不可有限状态 | 已证（无界模型） |
| 完整观察下界 `256ⁿ`、`8n` 比特 | 已证 |
| 推广到 `qw_ok`、`Sat qw_ok`、`ILp fam_spec`、两个树语言 | 已证 |
| 分帧的对数空间上界 | **未证**，所以没有宣称严格分离 |
| 逐步输出正文的资源模型 | 未研究 |

## 7. 局限

- 状态把控制状态和工作存储合在一起计数，没有分别给出下界。
- 下界只用了 Content-Length 写出族。chunked 分帧的资源需求没有单独分析，但它也属于这些语言，不影响下界。
- 没有上界，所以没有复杂度分离结论。
- 观察仍是方法、目标、内容；没有修改 SD v1.0、具体实现或既有理论文件。
