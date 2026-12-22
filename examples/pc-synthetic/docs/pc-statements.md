# PC 最终条件性声明（自动生成，PC133–PC136）

<!-- 由 scripts/pc-report.py 从 docs/pc-evidence.tsv、描述文件与组合清单生成；不要手改。 -->

每条声明都是有条件的：只有下面列出的条件全部成立时，它才是关于源码的结论；否则它只是实现侧模型的结论（机器证明部分）。符合性指有限观察迹包含（`PCCore.ConformsOn`），不是等价，也不包括终止、活性或性能。

## `S10`：synthetic relay 0.1.0

**声明。** 在下列条件下，synthetic relay 0.1.0 the C relay conforms to RStep（C -> RStep，Profile `PCSynth.RStep`）。状态：conditional。

依赖 10 行：机器证明 3，人工审查 5，经验检查 0，显式前提 2，开放义务 0。

| 条件类别 | 行 |
| --- | --- |
| 配置 | S7 |
| 输入域 | S6 |
| 运行条件 | 无 |
| 观察语义限制 | 无 |
| 人工前提（函数模型与调用） | 无 |
| 源码可信性（经验检查） | 无 |
| 人工审查 | S1 S2 S3 S4 S8 |
| 开放义务 | 无 |

非空见证：S9w（`PCSynth.synth_witness`）。

## PC136：全部条件汇总

每一行列出它是哪些声明的条件。

### 配置

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `S7` | at most max bytes in total, max <= RELAY_CAP | S10 |

### 输入域

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `S6` | every byte received is below 256 | S10 |

### 人工审查

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `S1` | relay_init gives SInit (implementations/relay/pc-source/source-map.tsv R01) | S10 |
| `S2` | relay_move is the internal step SSMove (R03); nothing else of the C program is internal | S10 |
| `S3` | relay_recv and relay_flush are SSRecv and SSFlush (R02, R04) | S10 |
| `S4` | the C program stays in SEnv (the environment closed backwards along C steps) | S10 |
| `S8` | the source is the one fingerprinted (implementations/relay/pc-source/fingerprints.tsv), read by hand | S10 |
