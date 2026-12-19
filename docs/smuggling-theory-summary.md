# 请求走私的形式化定义：理论总结（SD176）

本文独立总结 SD 分支（SD01–SD176）的结果，可以不读历次报告。v1.0 的完整清单见 `smuggling-core-v1.md`。

## 1. 定义

一跳 H = (W, R)：W 是写方报文，R 是读方报文的序列。每个报文带一个锚点和一个足迹。读方报文 r 归属写方报文 w（`Owns`），当且仅当两者锚点相同，且 r 的足迹包含于 w 的足迹。

- 边界完整：`HopSI(H)` ≡ ∀ r ∈ R，∃ w ∈ W，`Owns(r, w)`。
- 边界排他：`Exclusive(R)` ≡ R 中不同位置的读方报文锚点不同。
- **一跳走私**：`BoundaryViolation(H)` ≡ ¬`HopSI(H)` ∨ ¬`Exclusive(R)`。
- **链级走私**：对有限链 H₀, …, Hₙ，`ChainSmuggling` ≡ ∃ k ≤ n，`BoundaryViolation(Hₖ)`。

自然语言：在给定的 HTTP 消息处理模型中，请求走私是指某一跳违反请求边界完整性，即读方提交的请求无法归属于写方消息，或者不同读方提交违反边界排他性。

这个定义不依赖具体的分帧机制，HTTP/1.1、H2、H3 的跳都用同一个定义。它是不是现实中所有被称为走私的现象的完整刻画，属于外部义务，本仓库没有证明。

## 2. 主要结论

1. **保守扩展**：在良构 HTTP/1.1 跳上（`UWF`、`DWF`、`InRange`），`MsgViolation` ⇔ `BoundaryViolation`（`h1_msg_boundary`）。新定义保留了冻结的 K3 定义的含义。在良构 H1 链上，链级走私等价于存在某一跳违反 K3（`h1_smuggling_chain`）。
2. **严格包含**：边界违反蕴含请求完整性违反（`boundary_not_integrity`）。反之不成立：存在边界、来源、排他全部成立，只有提交内容违反可满足策略的执行（`corruption_strict`）。所以请求走私是请求完整性违反的一个真子类。
3. **请求完整性的最小形式**：`RequestIntegrity` 等价于 `Exclusive` ∧ `E2EExclusive` ∧ `CommitSemIntegrity`（`ri_general`）。写方 `WellAnchored` 时，`Exclusive` 可以推出，只剩后两项（`ri_anchored`）。三项中的每一项都有反例说明不能省去。最小性只针对这组选定的性质。
4. **内容保持分三级**：原始、规范化、字段语义。原始推出另外两级。规范化与字段语义一般互不蕴含（`norm_not_sem`、`sem_not_norm`）。端到端结论处在规范化这一级。
5. **链级**：`ChainIntegrity3` 要求各跳边界完整、端到端 `RequestIntegrity`、`CommitOnce`、`CommitCover`。局部条件与端到端条件互不蕴含（`e2e_not_local`、`local_not_e2e`）。完整的生命周期保证要另外加上 `ChainLife3`（`ci3_not_life`、`life_not_ci3`）。
6. **具体执行**：任一可达的 H2→nginx→HTTP/1.1→中间节点→HTTP/1.1 联合执行都满足 `ChainIntegrityFull`，且没有链级走私（`h2_joint_full`、`h3_joint_full`）。两个具体运行给出非空实例。前提是读写契约，以及中间节点和后端的 `HopSpec`。

## 3. 理论结构

```mermaid
flowchart TD
    A["HTTP 规范形式化"] --> D["HTTP 执行语义"]
    B["实现 Profile"] --> D
    C["实现一致性证据"] --> B
    D --> E["消息与执行轨迹"]
    E --> F["边界完整性"]
    E --> G["来源与排他性"]
    E --> H["生命周期完整性"]
    E --> I["语义完整性"]
    F --> J["请求走私定义"]
    F --> K["请求完整性理论"]
    G --> K
    H --> K
    I --> K
```

## 4. 限制

- 执行模型只有一对一的立即转发，不含重试、扇出和异步转发。
- 内容保证只到规范化层级。
- 读方契约、前端解码、Profile 与实现的一致性、调度覆盖都是外部义务。清单见 `smuggling-core-v1.md` 第 5 节。

## 5. 可重复验证

环境：Nix，Rocq 9.3，dune。在仓库根目录执行：

```sh
nix develop --command dune build                        # 编译全部证明
nix develop --command bash scripts/check-sd.sh          # SD 分支：闭合性、签名审计、冻结哈希、依赖图、v1.0 清单
nix develop --command python3 scripts/sd-core.py --check docs/smuggling-core-v1.md   # 只查 v1.0 清单与指纹
nix develop --command python3 scripts/sd-freeze.py --check                          # 只查冻结哈希
```

`check-sd.sh` 会对 `theories/SD*.v` 中的每一条 Theorem、Lemma、Corollary 执行 `Print Assumptions`，要求不依赖任何公理或 Admitted。CI 在每个 PR 上运行同样的检查。全部检查（`check-assumptions`、`check-assurance`、`check-legacy`、`check-e2e` 等）用时约 20 分钟。

本项目只做形式化证明和模型内的见证，不在真实软件或真实环境中复现任何走私。
