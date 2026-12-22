# PC 实现符合性报告（自动生成）

<!-- 由 scripts/pc-report.py 从 implementations/*/pc-source/impl.json、docs/pc-compositions.json、docs/pc-evidence.tsv 与源码对应表生成；不要手改，改源文件后重新生成。 -->

本报告只读取证据等级，不设定证据等级。每条结论都可以追溯到证据表的行号、定理名、源码版本或显式前提。方法见 [`pc-method.md`](../../../docs/pc-method.md#pc-iv-b)。

## synthetic relay 0.1.0

- 角色：PC125 synthetic component (not an HTTP implementation)；语言：C；描述文件：`implementations/relay/pc-source/impl.json`
- 源码：examples/pc-synthetic/implementations/relay/src (in this repository)，`-`，提交 `d4235748caef1bf2c8bd2fa011bc617bc0d28fab`；获取：`none: the source is in the repository`；源码树变量 `PC_SYNTH_SRC`
- 构建：not built: the method reads the source only
- 配置：max <= RELAY_CAP: the run sees at most max bytes in total（S7）
- 输入域：every byte below 256（S6）
- 运行环境：none beyond the configuration（无行）
- 源码可信性：the source is read against PCSynth.SStep by hand（S8）
- 模型链：实现侧 `PCSynth.SStep` → 连接模型 `PCSynth.RStep` → Profile `PCSynth.RStep`；证据 `PCSynth.synth_evidence`，Profile 符合性 `PCSynth.synth_conforms`，非空见证 `PCSynth.synth_witness`

### 结论 `S10`：conditional

the C relay conforms to RStep（C -> RStep）。依赖的 10 行：

| 类别 | 行数 | 行 |
| --- | --- | --- |
| 机器证明 | 3 | G1 S5m S9 |
| 人工审查 | 5 | S1 S2 S3 S4 S8 |
| 前提 | 2 | S6 S7 |
| 合计 | 10 | |

**适用条件（前提）：**

- `S6`（relay，input domain）（docs/relay-audit.md）：every byte received is below 256
- `S7`（relay，configuration）（docs/relay-audit.md）：at most max bytes in total, max <= RELAY_CAP

**开放义务：**

- 无

**人工信任边界（人工审查与经验检查）：**

- `S1`（relay 0.1.0，C -> SStep）（docs/relay-audit.md）：relay_init gives SInit (implementations/relay/pc-source/source-map.tsv R01)
- `S2`（relay 0.1.0，C -> SStep）（docs/relay-audit.md）：relay_move is the internal step SSMove (R03); nothing else of the C program is internal
- `S3`（relay 0.1.0，C -> SStep）（docs/relay-audit.md）：relay_recv and relay_flush are SSRecv and SSFlush (R02, R04)
- `S4`（relay 0.1.0，C -> SStep）（docs/relay-audit.md）：the C program stays in SEnv (the environment closed backwards along C steps)
- `S8`（relay 0.1.0，source）（docs/relay-audit.md）：the source is the one fingerprinted (implementations/relay/pc-source/fingerprints.tsv), read by hand

**机器证明：**

- `G1`（closed）：`PCEvid.evidence_sufficient`
- `S5m`（closed）：`PCSynth.synth_evidence`
- `S9`（closed）：`PCSynth.synth_conforms` `PCSynth.synth_case_conforms`

**非空性证据（不计入依赖）：**

- `S9w`（relay，SStep (witness)）（PCSynth.synth_witness）：a reachable run in SEnv with two internal moves, observed as one receive and one flush

**辅助证据（不计入依赖）：**

- 无

**可信基与剩余假设（PC129）：**

| 层次 | 行 |
| --- | --- |
| 模型层（机器证明，对象是通用理论或手写模型） | G1 |
| 实现模型符合性（机器证明，对象是实现侧模型） | S5m S9 |
| 源码层机器证明（对象是固定版本的源码或其 Clight） | 无 |
| 源码对应（人工审查） | S1 S2 S3 S4 S8 |
| 经验检查（difftest，只作源码可信性） | 无 |
| 显式前提 | S6 S7 |
| 开放义务 | 无 |

机器证明依赖的公理：
- 无公理（Print Assumptions：Closed under the global context）：G1 S5m S9

源码层结论只在上表的人工审查、经验检查与显式前提成立时才是源码的结论；否则它是实现侧模型的结论。

**观察投影（PC128）：** 标签 `PCSynth.slab`，投影 `PCSynth.spi`；投影行 S5m，观察选择 无。slab sends receives and flushes to RStep labels and the move to None; spi is out ++ buf

**源码对应：** `implementations/relay/pc-source`，4 行源码（0 行 open），对到 `SStep` 的构造子与 `SInit`；审计文档 [`relay-audit.md`](relay-audit.md)；连接层行 S1 S2 S3 S4 不是机器证明。

## 成本（PC120）

| 实现 | Rocq 文件 | 行数 | 定理 | 任务 | 源码对应行 | 机器 | 审查 | 经验 | 前提 | open |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| synthetic relay 0.1.0 | 1 | 116 | 4 | 1 | 4 | 3 | 5 | 0 | 2 | 0 |

## 复现等级（PC-F28）

| 等级 | 含义 | 检查入口 | 状态 |
| --- | --- | --- | --- |
| R1 | 数据、证据图、报告与最终声明可以逐字节重新生成 | `scripts/pc-repro.py --check`（在 `scripts/pc-accept.sh` 中） | 检查 |
| R2 | 在固定的证明环境（`flake.lock`）中，Rocq 定理与公理审计可以重新通过 | `scripts/pc-accept.sh --with-proofs`（CI 的构建与 `check-assumptions.sh`） | 检查（由证明构建完成，复现清单只记录工具链与 Rocq 文件的哈希） |
| R3 | 固定的上游源码、抽取过程、工具链与完整证明从头复现 | 设置各描述文件的 `src_env` 后运行 `scripts/check-pc-source-map.py`（只核对哈希与行号） | 只登记（提交与指纹），源码树与抽取过程不由本方法提供 |

三个等级不能互相替代：R1 通过不说明证明可以重新检查，R2 通过不说明源码与抽取可以复现。

行数与定理数按描述文件 `evidence.rocq_files` 列出的文件计（定理为 Theorem、Lemma、Corollary）；任务数取描述文件的 `evidence.tasks`；证据行按结论依赖的行计。度量方法见 [`pc-method.md`](../../../docs/pc-method.md) 的 PC120 一节。
