# SD 2.0 的 HTTP/1.1 实例

**状态：整改 SD2-F06 至 F10 已完成，待评审。** 这是 SD 2.0 的第一个完整实例，不是 SD 2.0 的最终定义。SD 2.0 仍为候选，要经过 HTTP/2、HTTP/3 与跨版本组合的检验。

公开接口在 `theories/TRFace.v`，需要引用时先看那里。它把主要定理的陈述完整写出，并固定了必须保持判定的执行；定义或陈述改变时，这个文件会编译失败。

## 一、三种结论

对完整代理的任意一次执行：

| 结论 | 含义 | 定义 |
| --- | --- | --- |
| `Secure` | 没有失步，并且证据足够 | `TRWhole.Secure` |
| `Desync` | 至少一项条件不成立 | `TRWhole.Desync` |
| `Unsettled` | 没有发现失步，但证据不足 | `TRWhole.Unsettled` |

三者两两互斥，并且覆盖所有执行（`TRFace.face_three`；“覆盖”以双重否定陈述，因为 `SafeW` 一般不可判定）。**安全结论只能引用 `Secure`。** `SafeW` 只说没有失步，不说证据足够。

- `Desync` 之后的执行仍是 `Desync`；`Secure` 的执行，每个前缀既不是 `Desync` 也不是 `Unsettled`（`TRFace.face_stays`）。
- `Unsettled` 可能变成 `Desync`，不会再变成 `Secure`。

对不是由代理执行得到的一般叙述，同样有三种结论 `TRWhole.Settled`、`TRWhole.Wrong`、`TRWhole.Unknown`，分别对应 `Each` 与 `Covered` 的三种组合。

## 二、证据是否足够（SD2-F06、SD2-F07）

`TRFace.face_secure`：在代理执行上，`Secure` 等价于 `SafeW` 加两项只看执行的条件。

| 条件 | 含义 | 不成立时 |
| --- | --- | --- |
| `Read_whole` | 由收到的响应制成的响应，都是在原响应读完之后制成的 | 来源无法确定 |
| `Straight` | 客户端没有丢弃过不对应任何请求的内容 | 之后的归档位置无法对上 |

**`Each` 与 `Covered` 不需要另外检查。** 代理的叙述总是逐条写出，不论代理程序怎样选择响应（`TRWhole.tell_serial`），所以这两项由已有的条件推出（`TRWhole.tell_known`）。证据不足因此不会来自消息交错，只会来自上面两项。

**没有来源不再等于自产。** 满足 `Read_whole` 时，每个响应要么由代理声明为自产，要么来源已知（`TRWhole.source_known`）。不满足时，一定有一个由未读完的响应制成的响应（`TRWhole.source_gap`）。

这一条件是必要的：`TRWholeEx.early_unsettled` 中，代理把请求 1 尚未收完的响应转给了请求 0，`SafeW` 仍然成立。现在它的结论是 `Unsettled`，不是 `Secure`。

## 三、端到端归属（SD2-F08）

`TRFace.face_right`：执行为 `Secure` 时，客户端为请求 `i` 读取的每个位置 `p`，都有一个代理生成的响应 `x`，满足：

1. `x` 是为 `i` 生成的。客户端归档的编号就是写出的编号。
2. `p` 落在 `x` 的区间内，并且该位置写出的八位组就是 `x` 相应位置的八位组。
3. `x` 或者由代理声明为自产，或者由一条已读完的响应制成。
4. 在后一种情况下，那条响应所答的上行请求是为 `i` 发出的，并且响应的每个八位组都只依据为 `i` 发出的请求。

第 3 项没有第三种可能，所以第 4 项不会因为来源缺失而空真。这里的 `i` 是客户端自己的请求编号，`p` 是客户端连接上的真实位置（`TRWhole.place_told`），不是叙述中的位置。

更弱的旧陈述 `TRPairs.whole_right` 保留，不建议再引用。

## 四、适用域

| 能力 | 是否包含 |
| --- | --- |
| 单代理，一条下游与任意多条上游 HTTP/1.1 连接 | 是，以 `SafeW`、`Secure` 为准 |
| 任意代理程序与交错 | 是 |
| 替换请求读取规则，上下游分别替换 | 是，规则须满足 `QABound.Solid` |
| 请求边界、响应归属、交付生命周期、协议切换 | 是 |
| 完整写出后放弃 | 判定已修订；`QAPair.Pair` 的执行中没有放弃 |
| 跳过响应、多余内容 | 一般定理覆盖；下行出现非空的多余内容时为 `Unsettled` |
| 未读完即转发 | 结论为 `Unsettled` |
| 替换响应读取规则 | 否，见 QA-III |
| 以关闭定界的响应 | 否 |
| 缓存、共享获取、重试 | 否 |
| HTTP/2、HTTP/3 | 否 |

`SafeE` 与 `CoreD`（`TRMend.CoreN`）的等价只在单条上行连接上证明（`TRFace.face_core`）。多条连接直接使用事件形式的定理。

## 五、可信前提

1. 每条连接是 HF-X 的执行，只替换请求的读取规则。
2. 代理如实声明每个响应由什么制成。把转发的内容声明为自产，不在模型能发现的范围内。
3. 客户端按响应自己的八位组决定结尾；参数 `ref` 就是这个读法。
4. 归属正确按八位组的来源定义，不涉及内容是否合适。读到的请求内容是否等于发出的内容，也不在其中（`QAPairEx.read_otherwise`）。

对真实实现，第 1、2 项是单独的对应义务。这里没有对任何真实软件下结论。

## 六、固定的正反执行（SD2-F10）

| 执行 | 结论 | 依据 |
| --- | --- | --- |
| 还回正确的响应 | `Secure` | `TRFace.stays_secure` |
| 两条连接或一条连接，还回另一条响应 | `Desync` | `TRFace.stays_desync` |
| 只有代理对客户端请求的边界读错 | `Desync` | `TRFace.stays_misread` |
| 未读完就转给错误的请求 | `Unsettled` | `TRFace.stays_unsettled` |
| 完整写出后放弃 | 不是失步 | `TRMendEx.dropped_fine` |
| 多余内容、放弃后继续、次序颠倒 | 失步 | `TRMendEx.still_caught` |
| 上行多读一个八位组，其余全对 | 失步 | `TRForward.cut_through` |

## 七、仍缺的见证

含 `XcSkip`（跳过响应）的执行由一般定理覆盖，还没有给出具体执行。

## 八、与统一核心的关系

本实例中仍有一些条件可能只属于 HTTP/1.1，例如按连接内的次序编号、按字节区间划分消息。[SD-2.0-VI](sd2-vi.md) 逐项审计了它们，并发现本实例没有直接要求两端对响应边界一致（`TREndsEx.three_hold`、`TREndsEx.core_sees`）。
