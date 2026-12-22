# CO-11：单独的 LF 作为一个有独立来源的读方参数

2026-12-22。CO-10（[`jd-c-co10-v1.md`](jd-c-co10-v1.md)）给出了一个不依赖 nginx 解析器、在正常请求上与 nginx 模型一致的长度字段读方，但正常请求上本来没有分歧。本轮给这个读方加上第一个偏差参数：**单独的 LF 怎么处理**。要求是参数的每个取值都有独立来源，而不是为了造出分歧而设。结果只在模型内。

新增 `theories/JCLf.v`，不含公理。`theories/JCLen.v` 把头部之后的规则抽成 `JCLen.len_body`，`theories/JCLenNgx.v` 把 nginx 一侧的证明拆出 `JCLenNgx.ngx_from` 与 `JCLenNgx.ngx_rl_eol`，两者原有定理的陈述不变。标记同前：**[证明]**、**[观察]**、**[决策]**。

**状态（JD-C-IV 与 CO-10 交叉评审之后）。** CO-11 停在单独的 LF 这一部分，chunked 不做；后续设计在 JD-C-V 最终评审中正式转交 TD。本报告的结果登记为限定的模型内结果，**不改变 T₁ 或 DS-04 的准入状态**，也不改变 JDC40 五个问题的登记回答（第 5 节只记录这些结果与问题的关系）。

## 0. 结论

1. **参数的三个取值都出自 RFC。** 单独的 LF 可以当作行尾（RFC 9112 §2.2，MAY）；不当行尾时它是字段值里的 LF，接收方必须拒绝，或把它换成空格（RFC 9110 §5.5，MUST 二选一）。三个取值是 `LfEnd`、`LfReject`、`LfSp`，没有一个是本项目设定的。[决策，依据 RFC 原文]
2. **在 CO-10 的正常请求上，参数不起作用。** 三个取值的读方结果都与 CO-10 的读方相同（`JCLf.lf_normal`）。[证明]
3. **nginx 模型对应 `LfEnd`，而且一致的范围扩大了。** 请求的每一行都可以用 CRLF 或单独的 LF 结尾，在任意条这样的请求组成的流上，`lf_read LfEnd` 与 nginx 模型的读取记录相同，T₁ 的判定也相同（`JCLf.lf_agrees`、`JCLf.lf_t1`）。其他两个取值做不到这一点（`JCLf.lf_not_faithful`）。[证明]
4. **三个取值在同一个请求上切分不同，T₁ 能判出来。** 对一条第二行以单独的 LF 结尾的请求，`LfEnd` 读完整条，`LfReject` 不读，`LfSp` 在头部结束、把正文留作下一条（`JCLf.lf_modes`）。一个按 `LfEnd` 定界、原样转发字节的写方，配 `LfSp` 的读方违反 Q-END；配 `LfEnd` 或 `LfReject` 都不违反（`JCLf.lf_pair`）。[证明，模型内]
5. **描述仍然小。** 三个取值合在一起的读方（DS-05）依赖 <!-- jdc:desc.DS-05 -->34<!-- /jdc --> 个项目定义，没有 nginx 定义；nginx 解析模型的描述是 176 个。[观察]

**消除了哪一项假设。** CO-10 留下的「独立描述只覆盖没有分歧的输入」：现在独立描述能表达一种真实存在的读法差异，并在差异所在的输入上与 nginx 模型一致。这是 T₁ 第一次用两份都有独立来源的组件描述，在模型里判出一个违反。

**没有消除的。** 判出违反的组合要求一个读方取 `LfSp`、一个写方按 `LfEnd` 原样转发。本轮没有确认任何实现属于这两类：仓库里没有取 `LfSp` 的实现模型；nginx 作为前端会重新序列化请求，行尾都写成 CRLF（`ReqFwd.qw_bytes`），所以不是这样的写方。这个见证给出的是一条线索，即该检查哪些实现在单独的 LF 上取哪个值，不是一个已知的现实分歧。

## 1. 参数与来源（JDC25）

| 取值 | 读法 | 来源 | 仓库里取这个值的 |
| --- | --- | --- | --- |
| `LfEnd` | 单独的 LF 结束一行，紧挨着的一个 CR 去掉 | RFC 9112 §2.2：a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR | nginx 模型（本轮证明，见第 3 节）；`Spec` 关系在 `bare_lf_fields` 为真时 |
| `LfReject` | 头部里出现单独的 LF 就不读 | RFC 9110 §5.5：a recipient of CR, LF, or NUL within a field value MUST either reject the message or replace each such character with SP | `Spec` 关系在 `bare_lf_fields` 为假时（`Spec.next_line` 返回 `LBad`） |
| `LfSp` | 行仍以 CRLF 结束，行内的 LF 换成空格 | 同上，第二种做法 | 未知 |

登记为 PA-08。参数空间是 RFC 允许的全部做法，不是从某个分歧反推出来的。`LfEnd` 只去掉一个 CR，这是 RFC 的读法；nginx 会去掉任意多个 CR，这一差别不在本轮的请求类里。

## 2. 读方

`JCLf.lf_read m` 由两部分组成：按取值 `m` 把头部分成行（`JCLf.heads`），然后沿用 CO-10 的 `JCLen.len_body` 决定报文在哪里结束。它总是合法描述（`JCLf.lf_valid`）。

## 3. 一致性

`JCLf.LNormal`：CO-10 的正常请求，每一行（请求行、每个字段行、结尾的空行）各自以 CRLF 或单独的 LF 结尾。全部用 CRLF 时就是 CO-10 的请求。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCLf.lf_normal` | 三个取值在 CO-10 的正常请求上都在请求末尾结束 | `Normal` |
| `JCLf.lf_end_normal` | `LfEnd` 在每行任意行尾的正常请求末尾结束 | `LNormal` |
| `JCLf.ngx_lnormal` | nginx 模型接受这样的请求，并在同一处结束 | `LNormal` |
| `JCLf.lf_agrees`、`JCLf.lf_t1` | 流上两者记录相同，T₁ 的两个判定相同，写方分段任意 | 每条 `LNormal`，nginx 不提前应答并关闭 |
| `JCLf.lf_not_faithful` | `LfReject`、`LfSp` 与 nginx 模型不忠实 | 例子 |

nginx 一侧用的是已有的请求行与字段行完备性引理（它们本来就允许单独的 LF），没有新的 nginx 内部推理。

## 4. 见证

请求 `JCLenNgx.lone_lf`：`POST / HTTP/1.1` CRLF `Host: a` LF `Content-Length: 2` CRLF CRLF `xx`。它属于 `LNormal`（`JCLf.lone_normal`、`JCLf.lone_bytes`）。

| 读方 | 读取记录 | 原因 |
| --- | --- | --- |
| `LfEnd`（= nginx 模型） | 一条，到 `xx` 结束 | 看到 Content-Length: 2 |
| `LfReject` | 没有 | 头部里有单独的 LF |
| `LfSp` | 一条，在空行处结束，`xx` 留给下一条 | `Host` 的值变成 `a Content-Length: 2`，没有长度字段 |

`JCLf.fwd m`：按 `lf_read m` 定界、把每条报文的字节原样作为一段写出的写方。`fwd LfEnd lone_lf` 就是一段 `lone_lf`。

| 写方 | 读方 | Q-CROSS | Q-END |
| --- | --- | --- | --- |
| `fwd LfEnd` | `LfEnd` | 不违反 | 不违反 |
| `fwd LfEnd` | `LfReject` | 不违反 | 不违反 |
| `fwd LfEnd` | `LfSp` | — | **违反** |

## 5. 对 JDC40 五个问题的影响

| 问题 | CO-10 之后（登记的回答） | 本轮结果与它的关系（不改登记） |
| --- | --- | --- |
| 第 2 问：减少组件建模所需的信息 | 是，限正常请求 | 一致的范围扩大到每行任意行尾；参数化的读方 34 个定义 |
| 第 3 问：减少实现符合性证明成本 | 未决 | 未决：nginx 一侧仍经由完整解析模型，只是复用了已有引理 |
| 第 4 问：与完整实现语义解耦 | 是，限正常请求 | 同上范围 |

第 1、5 问不变。另外有一个新的正面结果，五个问题里没有对应项：独立描述能表达一种读法差异，T₁ 在两份独立描述上判出违反。

## 6. 下一步

CO-11 到此为止。[决策，研究负责人评审] 理由是避免逐项观察实现差异、再给简化读方加参数，最后又得到一个庞大的行为参数集合；参数是否来自独立机制事实、是否改善独立评价结果，应先有评审标准（JD-C-V 的候选评价契约）。chunked 不做。为 `LfSp` 与原样转发的写方找实现事实属于实现证据（IV）；候选扩展设计的归属待 JD 与 TD 确认。

## 7. 局限

- 只在模型内：与 nginx 的一致是与 nginx 模型的一致。
- 写方 `fwd` 是假设的组件，仓库里没有它对应的实现。
- `LfEnd` 只去掉一个 CR；多个 CR 后跟 LF 的输入不在请求类里。
- 只比较了一个实现。
