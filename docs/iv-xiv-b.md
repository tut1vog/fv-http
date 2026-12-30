# IV-XIV-B：任意字节的客户端，HAProxy 接受或拒绝（IV1027–IV1042）

**结果（待用户评审）。** 在 HAProxy 3.5.0 与 nginx 1.31.10 的函数模型上，客户端可以在一条连接上按任意次序写出任意字节。HAProxy 接受其中的请求，或者拒绝并写出自己的错误响应。对这个执行域内的每条历史：

1. **HAProxy 到 nginx 这一跳，以及转发与回传的归属，没有 SD 2.0 失步**（`DeltaAnySafe.any_no_desync`）。
2. **客户端到 HAProxy 的请求方向，对任意客户端不作结论。** 客户端的意图没有定义，所以不登记它写出、提出或使用了什么。这个方向的结论仍只对合法客户端成立，由 IV-XIII 冻结的定理给出。

这两条须一起引用。只说“没有失步”是不准确的（COV-46，用户裁定丙）。

IV-XIII 的定理没有改动。仍然不能宣称默认配置的真实部署不存在请求走私。

<a id="domain"></a>
## 执行域

记 $\mathcal E_0$ 为 IV-XIII 的域 `DeltaFlowJoint.SDom`，$\mathcal E_1$ 为 `DeltaAnySafe.Wide`。`Wide h M` 说：`h 0` 是从程序初态可达的状态，每一步是 `DeltaAnyRefuse.wstep`，每个状态满足 `DeltaAnyState.Here`。它不提客户端写了什么、哪条消息属于谁，也不提任何安全性质。

客户端的写入策略 `Cl` 是参数，取 `Eager` 时没有约束。`B` 只是 HAProxy 第一次读到的字节，不是客户端写出的全部。

### 去掉的限制

编号见 [IV1017](iv-xiv-a.md#iv1017)。

| 编号 | 原来的限制 | 现在 |
| --- | --- | --- |
| COV-01 | 客户端写的是给定合法请求序列的前缀 | 任意字节 |
| COV-07、COV-08 | 目标不是 `*`；字段名受限 | 去掉 |
| COV-09（一部分） | HAProxy 没有拒绝 | 轮到的请求被解析器拒绝，或头部放不进缓冲区，都在域内 |
| COV-11（一部分） | HAProxy 不写自己的响应 | 拒绝时的响应在域内，内容是任意非空字节 |
| COV-22 | 转发的请求不带 `Connection: close` | 去掉 |
| COV-23、COV-24 | 不含 IV-O426、IV-O435 的行为；一步内部的状态也在域内 | 去掉：证明不再经过 HF-X 的执行 |
| COV-25、COV-26 | 历史从静止状态开始；当前请求处于三种形状之一，且客户端还有计划中的请求 | 去掉 |

### 留下的阶段性限制

它们不是最终的假设，都是没有完成的覆盖义务。

| 编号 | 限制 | 位置 | 归入 |
| --- | --- | --- | --- |
| COV-02 到 COV-06 | HAProxy 接受的 HTTP/1.0、分块、`CONNECT`、`Upgrade`、absolute-form 请求不转发：模型在这里没有步骤 | `HapFeed.head_dom` | D、F |
| COV-09（其余） | 解析之后的拒绝（带正文的 `TRACE`、方法 `PRI`；413、422），以及请求已开始转发之后的拒绝 | 没有步骤 | C |
| COV-10 | nginx 没有拒绝 | `Here` 的 `he_going` | C |
| COV-11（其余） | 除拒绝以外，HAProxy 不写自己的响应 | `he_own` | C |
| COV-12、COV-18 到 COV-21 | 304；408、504；重试与 503；502 | 没有步骤 | C、E |
| COV-27 到 COV-32 | 一条客户端连接，一条上游连接，没有连接池与 HTTP/2 | 没有步骤 | E、V |
| COV-41 | 消息总长度在 nginx 的数值范围内 | `he_short` | 前提 |
| **COV-51（新增）** | 转发的请求，目标与 `Host` 符合 RFC 9112 的语法。HAProxy 实际接受更多：不合语法的目标，以及没有 `Host` 的请求 | `he_fits` | C，与 COV-10 一起 |
| **COV-52（新增）** | 正文长度为零的请求，不在解析调用的中途建立流 | `he_settled` | PROOF |
| **COV-53（新增）** | HAProxy 头部解析器写下的标志位与头部段一致。旧域对合法请求也有同类前提（IV-O380），现在对任意头部段提出 | `DeltaAnyRead.HeadMarks` | BRIDGE，IV-O444 |

COV-51 值得注意：它排除的正是“HAProxy 接受、但写出去不是合法请求”的输入。本阶段对这些输入没有结论。

`DeltaAnyRefuse` 允许的执行多于真实的 HAProxy：错误响应的内容、关闭的时机都不受约束。所以这一处是放宽，不是限制。

<a id="acceptance"></a>
## 扩展的四项验收

| 要求 | 结果 | 定理 |
| --- | --- | --- |
| $\mathcal E_0\subseteq\mathcal E_1$ | 已证。旧历史去掉客户端读响应的记录之后就是新历史 | `DeltaAnyOld.old_wide` |
| 有可达的 $e\in\mathcal E_1\setminus\mathcal E_0$ | 已证，见下 | `DeltaAnyWit.refused_run`、`DeltaAnyWit.old_never` |
| 旧执行上观察一致 | 已证：事实、行为、消费与缺少来源的字节逐项等价，客户端自己的行为除外（按丙不登记） | `DeltaAnyOld.old_facts`、`old_deeds`、`old_took`、`old_unsent` |
| 安全性独立判断 | 已证。前提中没有消息边界一致、来源正确或安全性质 | `DeltaAnySafe.any_no_desync` |

对旧域的每条历史，新定理给出的结论也能对旧的行为陈述（`DeltaAnyOld.old_from_new`）。旧定理说得更多，因为它包括客户端的行为，所以两者都保留。

### 见证

一条连接上，客户端先写一个合法的 POST。nginx 在正文到齐之前就应答，HAProxy 转发了 100 与最终响应，nginx 随后读完并丢弃正文。客户端再写一个字段名与冒号之间有空格的请求。HAProxy 的解析器拒绝它，写出 400 并关闭连接。

- nginx 收到的恰好是第一个请求，没有收到坏请求的任何字节。
- 客户端收到两个响应，后面是 400。
- 400 登记为 HAProxy 自己的响应，不来自 nginx 的任何响应（`DeltaAnyWit.refused_deeds`）。

这是函数模型上的运行，没有向真实程序发送数据。

<a id="proof"></a>
## 证明的结构

| 编号 | 文件 | 内容 |
| --- | --- | --- |
| IV1027 | `DeltaAnyRead` | HAProxy 接受的请求由头部段的字节决定，不对客户端作假设 |
| IV1028 | `DeltaAnyText` | HAProxy 写给 nginx 的每条消息恰好是严格语法的一个请求，没有多余的字节 |
| IV1029 | `DeltaTable` | 每个时刻的表有序、后来的只在先前的上增加，就得到 `Laid` 的 18 个条款 |
| IV1030、IV1031 | `DeltaAnySpans`、`DeltaAnyLog` | HAProxy 读过的请求的位置，以及写出的消息，只增不改 |
| IV1032 | `DeltaAnyState` | 单个状态：读取一致，每个响应属于哪个请求 |
| IV1033、IV1034 | `DeltaAnyTab`、`DeltaAnyOn` | 每个状态的表有序；每一步只增不改 |
| IV1035 | `DeltaAnyHalf` | 只读到一部分的消息 |
| IV1036 | `DeltaAnyRefuse` | HAProxy 拒绝的步骤，以及拒绝之后的表 |
| IV1037 | `DeltaAnySafe` | 总定理 |
| IV1038 | `DeltaAnyAll` | 提取没有遗漏 |
| IV1039 | `DeltaAnyOld` | 与旧域的关系 |
| IV1040 | `DeltaAnyStage` | 满足全部前提的解析器实例 `CM` |
| IV1041、IV1042 | `DeltaAnyRun`、`DeltaAnyWit` | 见证 |

核心是 IV1028：HAProxy 写给 nginx 的消息，边界由 HAProxy 自己计的长度决定。客户端的字节不能在这条连接上变成另一条消息。

证明没有使用 HF-X 的联合执行，也没有使用 IV-XIII 的安全定理。从 `Laid` 到结论的一半沿用与实现无关的 `DeltaReuse.no_desync_any`，没有改动。

<a id="complete"></a>
## 提取的完整性

| 程序做的事 | 登记 | 定理 |
| --- | --- | --- |
| 写上线的每个字节（客户端的除外） | 属于一条登记的消息，请求有编号，响应有所答复的请求 | `all_octet` |
| nginx 读完的请求、HAProxy 读完的响应 | 登记为读完，逐字节登记消费 | `all_took`、`all_read` |
| 只读到一部分的消息 | 登记为开头部分 | `all_half`、`all_framed` |
| HAProxy 转发的请求 | 登记代表哪个客户端请求 | `all_behalf` |
| HAProxy 转发的响应 | 登记来自 nginx 的哪个响应、回答哪个请求 | `all_passed` |
| HAProxy 的每个响应 | 来自 nginx 的响应，或者是拒绝时自己写的（其他自产响应不在域内，见 COV-11） | `all_sources` |
| 拒绝时的响应 | 登记写出、写到哪里、为哪个请求生成；没有登记来源 | `all_own`、`own_apart` |

定理都在 `DeltaAnyAll` 中。

<a id="vacuous"></a>
### 没有安全内容的部分

- 前一跳的请求取自 HAProxy 的读取。“HAProxy 读到的就是写在那里的”由构造成立，不能算作结论。
- 前一跳的响应方向，客户端的读取没有登记，读取一侧的条款是空真。写出一侧（归属、来源）有内容。
- 被拒绝的请求没有自己的消息事实，因为它的边界没有定义。它的错误响应登记在它的编号与起始位置上（IV-O449）。

## 可信前提

函数模型与两个程序的对应同 IV-XIII（[IV1022](iv-xiv-a.md#iv1022)），新增的只有 COV-53。`DeltaAnyStage.cm_marks` 说明这些前提能同时成立，**没有**说明 HAProxy 的 C 代码满足 COV-53。拒绝的步骤 `WS_ref` 到 `WS_ceof` 由阅读 `mux_h1.c` 得到，没有 C 证明。

全部定理没有公理。

## 登记的事项

| 编号 | 内容 | 处理 |
| --- | --- | --- |
| IV-O444 | 头部解析器的标志位（COV-53）。模型实例已有，C 代码的证明没有 | G 阶段，或查明 `h1/bridge/HeadMain.v` 能否直接给出 |
| IV-O449（新增） | 被拒绝的请求没有消息事实 | 不影响本阶段结论；与 IV-O447 一起在 V 之前决定 |
| COV-49 | IV-F26 的三类部分读取见证 | **仍没有做** |

DELTA 线正在给出 nginx 拒绝请求、304 与 204 的模型（[PR 1005](https://github.com/tut1vog/fv-http/pull/1005)）。C 与 D 阶段使用它们，不另写一份。

## 建议的裁决与下一步

- 建议等级 **A**，限定在上面的执行域内。
- 下一阶段按已批准的次序是 D：分块与 HTTP/1.0。它之前须先解决 IV-O445（正在转发、总长未知的请求没有事实可以表示）。
