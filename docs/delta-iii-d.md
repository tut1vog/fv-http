# DELTA-III-D：客户端可以发送任意字节

安全问题：

> nginx 会接受并转发一些严格发送方写不出的请求。这些请求经过 nginx 代理到达 nginx 源站时，两端是否仍在同一处结束它？

此前 nginx + nginx 的定理要求客户端请求“能由严格的发送方写出”（DELTA-O14）。这个前提排除了 nginx 实际会转发的请求，而边界不一致最可能出现在这些请求上。本阶段去掉它。

## 一、结论

**会。** 在下述范围内，客户端发送任意字节，两端对每个请求的边界仍然一致，第一条上游连接也没有 SD 2.1 失步。

| 问题 | 回答 | 定理 |
| --- | --- | --- |
| nginx 会转发哪些请求 | 由 nginx 自己的解析代码推出一个明确的范围，对客户端没有要求 | `NgxPassed.Passable`、`WidePass.run_passed` |
| 这样的文本，nginx 源站怎样读 | 若接受，方法、目标、字段与正文都是写出的那些，剩余字节也相同 | `NgxPassed.text_read`、`ChunkReads.places` |
| 两端在同一处结束请求吗 | 是。源站读完的第 n 个请求，就是代理写出的第 n 个请求，首尾位置都相同 | `NgxAnyClient.same_ends` |
| 会不会失步 | 不会 | `NgxAnyClient.any_client_safe` |
| 这类执行真的存在吗 | 存在。模型中有一次执行，请求带四种不严格的写法，被原样转发并完整读入 | `LooseRun.loose_run`、`LooseRun.not_strict` |

成果类型：实现组合安全定理。

### 四个问题

| 问题 | 回答 |
| --- | --- |
| 新的安全知识 | nginx + nginx 的边界一致不依赖客户端守规矩。它来自两点：代理重新写出请求行与分帧字段，不照抄客户端的分帧；源站对其余字节的读法与代理相同 |
| 适用于哪些软件与配置 | nginx 1.31.10 作代理与源站，HTTP/1，默认配置，`proxy_pass` 不带 URI，代理默认的 `proxy_http_version` 与 `proxy_request_buffering`，第一条上游连接 |
| 哪些经过证明，哪些依赖源码审查 | 上表各项都是模型中的数学证明，没有公理。模型与 C 源码的对应、`Contracts` 列出的函数合同依赖源码审查 |
| 哪些未证明的假设可能改变结论 | 一是函数合同：若 nginx 的请求行或头部解析与模型不同，转发范围就不同。二是源站换成别的软件：第二条理由只对 nginx 源站成立 |

## 二、哪些请求会被转发

`NgxPassed.Passable` 是 nginx 写给上游的请求的范围：

| 部分 | 范围 | 严格文法不允许，但在范围内的例子 |
| --- | --- | --- |
| 方法 | 大写字母、`_`、`-`，非空，不是 `CONNECT` | 无 |
| 目标 | 以 `/` 开头，其后是空格与控制字符以外的任意字节 | `{`、`}`、`#`、0x80 以上的字节 |
| 字段名 | 字母、数字、`-` | 无 |
| 字段值 | NUL、CR、LF 以外的任意字节，首尾没有空格 | 控制字符。首尾的 HTAB 也会原样写出 |

`WidePass.run_passed` 证明：nginx 在任意执行中读完的每个请求都在这个范围内，不论客户端发送了什么。

范围外的请求由 nginx 拒绝，不产生上游请求，或者像非法字段名那样由 nginx 丢弃该字段。

**HTTP/0.9 形式的请求也在内。** 没有版本的请求，代理用 HTTP/1.1 写给上游，没有正文；它是客户端连接上的最后一个请求（`WidePass.nine_passed`）。DELTA-O38 说的联合对应在本执行域内由此得到。

## 三、去掉的条件与留下的条件

执行域 `BodyPair.BodyDomain` 的定义没有收窄。`WidePass.wide_domain` 证明，它现在等于“联合执行的可达状态”加一条长度条件：

| 条件 | 以前 | 现在 |
| --- | --- | --- |
| 送往上游的请求能由严格发送方写出（DELTA-O14） | 前提 | **去掉** |
| 送往上游的请求带版本（DELTA-O38） | 前提 | **去掉** |
| 由分块得到的正文，累计内容小于 $2^{63}$ 字节（DELTA-O41） | 前提 | 保留，`WidePass.ChunkSized`。这是模型与 `off_t` 的范围，2^63 字节在实际中达不到 |
| 上游主机名非空，并且能写进字段行（`ReqMade.HostOk`） | 隐含在第一条中 | 保留，只是对配置的要求 |
| 函数合同 `Contracts`、源站只在有 `Expect` 时等待 100（`Expecting`） | 前提 | 不变 |

以 `BodyDomain` 为执行域的定理，陈述没有改动，范围随之扩大。DELTA-III-C、III-C2 与 IV-B3 的结论因此都不再要求客户端严格。

`ChunkPass.body_kept` 说源站读到的正文就是客户端那条消息的内容。要说“客户端那条消息”，仍须客户端发出的是一串消息，但现在每条消息可以是严格的，也可以是 `Passable` 的。

## 四、见证

`LooseRun.loose_run` 是联合模型的一次可达执行。请求是 GET，没有正文，同时含有：

| 位置 | 内容 |
| --- | --- |
| 目标 | `{`、`}`，`#`，字节 0x80 |
| 一个字段的值 | 首尾是 HTAB，中间有控制字符 0x01 |

- 客户端的字节与代理写出的字节都不是任何严格请求（`LooseRun.not_strict`），所以以前的定理对这次执行没有结论。
- 源站完整读入，目标与字段值保持原样，结束位置是最后一个字节。
- 新定理适用于它（`NgxAnyClient.loose_client_safe`）。

它是边界一致的例子，不是漏洞。

## 五、模型的一处改正（DELTA-F61）

目标是绝对形式、路径为空、带查询时，例如 `http://a?x#y`，nginx 写给上游的是 `/?x`：补上 `/`，并在 `#` 处截断。原来的代理模型照抄 `?x#y`。现在由 `NgxProxy.up_uri` 表示。

以前的结论不受影响：旧的执行域排除了这种目标。依据是阅读源码，没有运行软件。

## 六、没有做的

| 编号 | 内容 | 会不会改变结论 |
| --- | --- | --- |
| DELTA-O61 | IV-XV 的安全定理（`PairSafe`、`WholeSafe`）同时谈客户端到代理的连接，仍要求客户端按严格文法发请求。本阶段只去掉代理到源站一侧的要求 | 可能。客户端连接上的边界由客户端与代理共同决定，要先说明不严格的客户端认为自己的请求在哪里结束 |
| DELTA-O62 | 源站不是 nginx 时，`Passable` 中不严格的字节怎样读 | 会。对每个源站都要另外判断。`Passable` 给出了需要考虑的全部输入 |
| DELTA-O63 | IV-XVIII、IV-XX、IV-XXIV 把每条连接写成 HF-X 的一个执行。HF-X 的客户端只按严格文法写请求，所以对代理到源站的连接，这些定理现在明写一个条件：代理写出的请求是严格的（`OverNgx.Writes`）。它以前隐含在执行域里，这些定理的范围没有缩小，也没有随本阶段扩大 | 不会改变上面的结论：`any_client_safe` 与整链的 `OneRegister.one_registers`（DELTA-IV-B4）都不用这个条件。缺的只是用 HF-X 的客户端表示写出不严格请求的 nginx |
| DELTA-O41 | 分块正文累计长度的上限 | 不会，实际中达不到 |
| DELTA-O9、O35 | 多条上游连接、连接池、多个客户端 | 见选题 A |

按 2026-12-31 的研究策略，只证明直接决定安全结论的部分。登记后暂缓的辅助证明：HTTP/0.9 请求的联合见证；`Passable` 的每个元素是否都有执行能够产生（范围是否恰好）。

### 登记（用户裁决，2026-12-31）

用户裁决 **A**，同意合入，以完整检查通过为条件。

| 编号 | 裁决 |
| --- | --- |
| DELTA-O14 | 代理到源站方向关闭 |
| DELTA-O38 | 当前执行域内关闭 |
| DELTA-O61、O62、O63 | 保留 |
| DELTA-F61 | 接受模型修正 |
| DELTA-F41 | 合并回归，见下 |

<a id="f41"></a>
### 合并回归（DELTA-F41）

在 IV-XXIV（PR #1081）、DELTA-IV-B4（PR #1084）与本阶段合并后的版本上，重新编译 `implementations/pair`、`implementations/conn` 与 `implementations/whole`，全部通过。三个定理的陈述与证明文字都没有改动，都没有公理；`both_registers` 所用的 `Kept_b` 现在明写了“严格”这一条，以前它隐含在执行域里。它们的前提如下，“严格”指代理写给源站的请求合于严格文法（`OverNgx.Writes`）：

| 定理 | 说什么 | 客户端 | 要求“严格”吗 | 其余前提 |
| --- | --- | --- | --- | --- |
| `NgxAnyClient.any_client_safe` | 第一条上游连接 | 任意字节 | 不要求 | `BodyDomain`、两份函数合同、`Expecting`、主机名非空 |
| `OneRegister.one_registers` | 整链，上游一侧用 nginx 自己的记录 | 严格 | 不要求。`Kept_down` 只谈客户端连接 | 整链历史在 `BDom` 中、`Kept_down`、两份函数合同、`Expecting`、主机名非空 |
| `RefuseTaken.both_registers` | 整链，上游一侧写成 HF-X 的执行 | 严格 | **要求**，含在 `Kept_b` 对上游连接的一半中 | 同上，但用 `Kept_b` 代替 `Kept_down` |

- 所以明写 `OverNgx.Writes` 没有破坏原有结论，它只留在 `both_registers` 这一类定理中。整链的无失步结论已由 `one_registers` 在没有这个条件时给出。
- **任意客户端的结论只到第一条上游连接。** 不能把 `any_client_safe` 与 `one_registers` 合起来说成“任意客户端的整链安全”：整链的历史 `FrontRun.front_hist` 里，客户端由 RFC 9112 的发送方规则生成，任意字节的客户端没有对应的历史（DELTA-O61）。
- `Reach`（含在 `BDom` 中）现在对主机名的要求是 `HostOk`，对客户端的字节没有要求。

## 七、证明在哪里

| 编号 | 内容 | 位置 |
| --- | --- | --- |
| DELTA101、102 | 转发范围；nginx 读回这种文本 | `theories/NgxPassed.v` |
| DELTA103 | 联合证明用的一条消息的字节：严格的，或 `Passable` 的 | `implementations/lifecycle/SentText.v` |
| DELTA104 | 解析代码给出的请求行在范围内 | `LineRead.line_shown_passed` |
| DELTA105–107 | 任意执行读完的请求都在范围内；执行域的新刻画 | `implementations/models/joint/WidePass.v` |
| DELTA108、109 | 没有版本的请求：一次读取的结果；它是连接上的最后一个 | `implementations/lifecycle/NineLife.v`、`ChunkReads.life_headless` |
| DELTA110、111 | 见证 | `implementations/models/joint/LooseRun.v` |
| DELTA112、113 | 边界一致与没有失步 | `implementations/conn/NgxAnyClient.v` |

DELTA114–125、DELTA-F62–F65、DELTA-O64、O65 未使用。复核：`bash scripts/check-delta-i.sh`、`bash scripts/check-iv-conn.sh`。
