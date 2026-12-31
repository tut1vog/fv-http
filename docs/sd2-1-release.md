# SD 2.1 发布记录

**状态：正式版本，2026-12-30 生效。** 用户同日批准发布；三项条件（GitHub 完整检查通过、依赖合入、最终提交锁定）都已满足，锁定的提交见第二节。

> SD 2.1 沿用 SD 2.0 的五项核心与独立失步定义，改变的是从执行中读出哪些事实：响应的生成来源、代理的取材与客户端的实际使用各自独立登记，不再由位置、流号或时序推定。

## 一、版本管理

| 项目 | 决定 |
| --- | --- |
| SD 2.0 | 保持冻结，提交 `4f51503e525283cc3dfd6dd337d8fc85eee083ea`，见 [`sd2-freeze.md`](sd2-freeze.md) |
| SD 2.1 | 正式版本，提交 `fd589bed5df0d08573284850f535944fbbb47ea3` |
| 五项核心 `TRCommon.Core` | 保持 |
| 独立失步定义 `TRUnits.Desync_u` | 保持 |
| SD 3.0 | 不启动 |
| `WholeSafe.whole_safe` | 继续登记为 SD 2.0 的裁决 |
| 新开展的实现验证 | 优先采用 SD 2.1 |
| 已有的 HS、IV、DELTA 裁决 | 不自动继承到 SD 2.1 |

两个版本的裁决独立登记。引用一条裁决时写明版本；SD 2.0 的裁决要成为 SD 2.1 的裁决，须逐条满足 `TRLinkOld.nine_old` 的条件，或直接在 SD 2.1 上重新证明。

## 二、锁定的内容

| 项目 | 值 |
| --- | --- |
| 锁定提交 | `fd589bed5df0d08573284850f535944fbbb47ea3`（PR 1047 合入后的 main） |
| 依据 | SD-2.1-A（PR 1022）、SD-2.1-B（PR 1036）、SD-2.1-C（PR 1047） |

| 文件 | 内容 | 内容标识 |
| --- | --- | --- |
| `theories/TRSpots.v` | 逐八位组的来源与使用 | `16d2f43713f78a39e4e2357f9721d4ae8bc3cde8` |
| `theories/TRRelay.v` | 代理的取材与来源链 | `627363f31d31b6cd2b9e56adce418cf403d50443` |
| `theories/TRMade1.v` | HTTP/1.1 的执行 | `6820e4418802607076753a796835b872307d1e5e` |
| `theories/TRMade2.v` | HTTP/2 的执行 | `a4b7fdd348d08954aa89e0f969fe82e2a184f36b` |
| `theories/TRMade3.v` | HTTP/3 的执行 | `bdf8188114b79132f54e134aa30e0812a1ab922b` |
| `theories/TRSides.v` | HTTP/2、HTTP/3 作为代理的一侧 | `db0c0626ba07b508358686ccf42d78a23f933894` |
| `theories/TRLink.v` | 统一接口、`Link_facts`、`Link_desync` | `e2fd0f3ded30c072bca55bbc332617419f6fe703` |
| `theories/TRLinks.v` | `pledge1` 与九种组合 | `6b35e6a738b1d5fe08df0af756ad873def20220f` |

SD 2.0 冻结的文件同时有效，标识见其冻结报告。锁定的是定义与下列定理的陈述，证明可以改进。

## 三、定理入口

| 结论 | 定理 |
| --- | --- |
| 核心成立 ⇔ 没有失步，九种组合 | `TRLinks.nine_exact` |
| 记录齐全且没有失步时，来源存在且归属正确 | `TRLinks.nine_source` |
| 失步一经出现，后续行为不能修复 | `TRLinks.nine_stays` |
| 与 SD 2.0 失步裁决相同的条件（核心等价另需 `dw_Good`、`uw_Good`），以及满足它的执行 | `TRLinkOld.nine_old`、`TRLinkOldEx.nine_met` |
| 五项核心缺一不可 | `TRLinkNeed.each_needed_on` |
| 实现方的义务 | `TRLinkDuty.duties_exact` |

HTTP/1.1 的 SD 2.1 结论通过 `TRLinks.pledge1`；响应尚未读完就实际使用其中内容时，通过正式扩展接口 `TRPart1.part_side` 与 `TRPart1.engine_part`（2026-12-31 批准，见 [`sd2-1-part.md`](sd2-1-part.md)）。扩展是锁定提交之后的附加，不改变锁定的定义。`TRSides.side1` 只保留为研究过程中的接口（SD21-F03）。

## 四、执行域

一个代理，一条客户端连接，任意多条上游连接；上下游各为三种版本之一。

任意多条客户端连接的执行域是锁定提交之后的附加，不改变锁定的定义，已于 2026-12-31 评审通过，见 [`sd2-1-many.md`](sd2-1-many.md)。

- **HTTP/1.1：** 读取规则须满足 `QABound.Solid`：取走一个请求时确实取走了八位组，读到请求头部时缓冲区不为空。
- **HTTP/1.1 与 HTTP/2：** 不再增加 `Goods` 层面的连接条件。
- **HTTP/3：** 每条连接满足 `TRDesyncPair.Good3`。

## 五、三层保证

| 保证 | 当前状态 |
| --- | --- |
| 来源可以独立表达 | 已证明 |
| 来源记录齐全时，可以推出归属正确 | 已证明，有相应前提 |
| 来源记录忠实反映真实程序行为 | 由 IV 负责，未证明 |

`TRLink.On_record` 只说明登记存在。`TRLink.JRun` 约束取用的上游内容已经到达，也约束请求来源登记的先后关系；它没有验证登记的取材就是程序实际发生的取材。

## 六、已知限制

- 五项核心的必要性在一个 HTTP/1.1 接 HTTP/1.1 的执行域上证明。这足以说明统一的核心不能删除任何一项，不能据此说每种组合都分别需要全部五项。
- 与 SD 2.0 一致的条件在九种组合上都可以满足（`TRLinkOldEx.nine_met`，SD21-F06），但每个具体应用仍须自己验证这些条件。
- nginx 接 nginx 的实例没有迁移（IV-O604）。这是应用验证的缺口，不影响定义发布。
- 其余边界见 [`sd2-1-c.md`](sd2-1-c.md) 第十二节。

## 七、之后的安排

| 优先级 | 事项 |
| --- | --- |
| P0 | IV-O604：nginx 接 nginx 迁移到 SD 2.1，验证来源真实性 |
| P1 | HS：重新评价依赖流号、读取次序推断来源的协议裁决，尤其是 HTTP/3 |
| P2 | 其余八种组合的逐项必要性，只在具体应用需要时补充 |

SD21-F06 已评审关闭，是锁定提交之后的补充证明，不改变锁定的提交。SD 分支进入维护阶段，暂停主动扩展定义，优先支持实际应用。
