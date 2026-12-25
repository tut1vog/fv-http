# IV-VIII-B1：真实写出字节的接口推广（IV383–IV394）

IV-VIII-A 得到 HAProxy 写给服务器的字节 `o`，但 nginx 的多请求定理只接受 `ser q`，而 `o` 不是任何请求的 `ser`（`HapOutput.w_not_ser`）。本轮把 nginx 一侧的定理推广到任意合法的请求文本，使 `o` 可以原样作为 nginx 的输入。

**得到的结论。**

```text
HapNgx.hap_ngx_two
  HAProxy 读完 q1、q2，转发，写出 o1、o2                         Through
  ∧ nginx 的一次双请求执行，输入字节是 o1 ++ o2 ++ 任意后续        TwoExec、TwoRepr、Continuous
    ⟹ 第一个请求结束在 o1 之后，第二个结束在 o2 之后，
       第一个留下的字节正好是第二个开始读取的字节                  TextJoined
    ∧ nginx 保存的两个请求对应 a1、a2                            NgxHF.Corresponds
    ∧ a1 对应 q1，a2 对应 q2                                    HapForward.FwdCorr
    ∧ 以 o1、o2 为写方的这一跳没有链式走私
```

**IV394 的验收目标已达到：** `o1`、`o2` 没有经过规范化，直接就是 nginx 的输入文本。`HapNgxWit.hap_ngx_joined` 给出一次具体的、全部前提同时成立的情形。

**没有得到的结论。** “后端连接上的字节就是 `o1 ++ o2 ++ …`”是前提，由 IV-VIII-B2 的 R 处理。所以这还不是 HAProxy 到 nginx 的端到端定理。

## 每轮三问

1. **消除了哪些尚未证明的假设？** 消除了 nginx 多请求结论对写方格式的限制：客户端必须逐字节写出 `ser q`。现在只要求每段字节由严格语法恰好读成一个请求。前提只减少，没有新增。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV394](#iv394)。本轮没有新增可信前提。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 接收方的消息定界：在同一连接上，nginx 对任意两个连续的合法请求文本，第一个请求恰好消费它自己的字节，第二个请求从紧接着的字节开始（RFC 9112 §6.3 的正文长度与 §9.3.2 的流水线次序）。字段冒号后的空白不属于字段值（RFC 9112 §5），所以 HAProxy 的写法与 `ser` 的写法得到相同的字段内容。这不是 nginx 的完整接收方符合性。

## 设计

内容、线上字节与消费边界分别表示：

| 对象 | 表示 | 说明 |
| --- | --- | --- |
| 抽象请求 | `q`、`a` | 内容与发送域限制 `ser_ok a` |
| 线上字节 | `u`、`o` | 任意字节串，不要求等于某个标准写法 |
| 二者的联系 | `HFOctets.ReqOctets strict u q c` | `u` 不为空，并且对任意后续字节 `z`，严格语法从 `u ++ z` 读出 `q` 并停在 `z` |

`ReqOctets` 是 HF 已有的定义，没有新增序列化理论或 Profile，没有修改 `ser`。原来的定理保留原陈述，由新定理取 `u = ser q` 得到，用到的事实是 `ConnSafe.ser_octets`（IV385）。

`ReqOctets strict o a c` 与 `ser_ok a` 分别给出：前者用于读取与边界，后者用于发送域。nginx 一侧的新定理只用前者。

<a id="iv383"></a>
## IV383：nginx 证明中依赖 `ser` 的位置

| 文件 | 位置 | 依赖的内容 | 处理 |
| --- | --- | --- | --- |
| `NgxHF.v` | `request_same`、`plain_same`、`first_same` | 没有依赖，已经以 `Req strict` 为前提 | 不变 |
| `NgxEntry.v`、`NgxInit.v`、`NgxHand.v`、`NgxBody.v`、`NgxExit.v`、`NgxTwo.v` | 执行入口、缓冲区交接、双请求执行 | 没有依赖，只涉及字节与执行 | 不变 |
| `LifeHS.v` | `ngx_first`、`ngx_client` | `ser_roundtrip`：读法；`length (ser q)`：消费位置 | 推广 |
| `ConnHS.v` | `ngx_two`、`ngx_two_in` | 同上，两个请求 | 推广 |
| `NgxTwoHS.v` | `ngx_two_requests`、`ngx_two_requests_continuous` | 第二个请求开始处的字节 `ser q2 ++ later` | 推广 |
| `NgxTwoSafe.v` | `ngx_two_safe_direct` | 写方列表与读者位置 | 推广 |
| `ConnHS.v` | `ngx_two_new`、`ngx_two_kept`、`ngx_two_body` | 中间步骤的旧形式 | 保留在 `ser` 上，不在主路径 |
| `NgxTwoHF.v`、`NgxTwoSafe.ngx_two_safe` | 到 HF 服务器运行的对应 | HF 服务器的读取以 `lenient_req` 陈述，另有 `ReqPersists` | **未推广**，见 [IV394](#iv394) |

`NgxHF.Short`（总长度的上界）、`TwoExec`、`TwoRepr` 与 `Continuous` 都不涉及写方格式。

## IV384–IV392：推广后的定理

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| IV384 | `HapNgx.through_octets` | HAProxy 的输出满足 `ReqOctets strict`，请求满足 `ser_ok` 与 `FwdCorr` |
| IV385 | `ConnSafe.ser_octets` | `ser q` 是特例 |
| IV386、IV387 | `LifeHS.ngx_first_text` | nginx 接受时停在 `length u`，保存的内容对应 `q` |
| IV388 | `LifeHS.ngx_first_text`、`LifeHS.ngx_client_text` | 后续字节任意，剩余输入恰好是后续字节；对应 HS 的一次提交 |
| IV389 | `ConnHS.ngx_two_text`、`ConnHS.ngx_two_in_text` | 第二个请求从 `u1` 之后开始，可以位于缓冲区中间 |
| IV390 | `NgxTwoHS.ngx_two_texts`、`NgxTwoHS.ngx_two_texts_continuous` | 两个任意合法文本的连续读取 |
| IV391 | `NgxTwoSafe.text_safe_direct` | 直接边界安全，写方是 `u1`、`u2` 与任意其他写入 |
| IV392 | `ngx_first`、`ngx_client`、`ngx_two`、`ngx_two_in`、`ngx_two_requests`、`ngx_two_requests_continuous`、`ngx_two_safe_direct` | 原陈述不变，由上面的定理得到；`TwoWit`、`SafeWit`、`HFWit` 等见证与 HF 路线的文件没有改动，仍然通过 |

`HapNgx.through_not_ser` 说明推广是必要的：满足 `Through` 的 `o` 不等于任何 `ser q'`。

<a id="iv393"></a>
## IV393：跨实现接口的非空见证

`HapNgxWit.hap_ngx_joined`：

| 步骤 | 内容 |
| --- | --- |
| HAProxy | 读完 `HapForwardWit` 的 POST（正文 `hello`）与 GET，`HapEmit.W` 给出 `o1`（90 字节）与 `o2` |
| 第一次读取 | nginx 得到 `o1` 与 `o2` 的前 20 字节 |
| 第一个请求 | 接受，正文为 `hello`，停在第 90 字节 |
| 第二个请求 | 从同一缓冲区的第 90 字节开始，再读一次后接受 |

见证的范围：

- 两侧都是函数模型上的执行。HAProxy 一侧从多路分解器的运行到 `W`，nginx 一侧是调用者语义，被调用者取模型。
- 正文结束时两次 C 调用的记录 `HapNgxWit.o_kept` 是直接写出的，与 `SpecJoinWit.w_kept` 不同，没有对应的 C 函数执行。
- 见证没有说明 HAProxy 会把这两个请求先后写到同一个连接上（R）。
- 见证是正常行为，不是漏洞线索。

<a id="iv394"></a>
## IV394：仍然需要的前提

**接口已经接通。** 写方格式不再是缺失条件。剩余前提分为四类。

| 类别 | 前提 | 去向 |
| --- | --- | --- |
| 两侧之间 | 后端连接上的字节是 `o1 ++ o2 ++ 后续`，次序与转发决定的次序相同 | IV-VIII-B2（R） |
| HAProxy 输入 | 客户端请求满足 `ser_ok q`，不是 CONNECT；到达的字节以 `ser q` 开头。HAProxy **读取**一侧仍以 `ser` 陈述，本轮只推广了 nginx 一侧 | 保留 |
| HAProxy 执行 | `Completes`、`FlagsOf`（IV-O380）、`D = DFwd`；函数模型与配置（IV-O381、IV-O382、IV-O383a 到 IV-O383d）；`HeadReads` 等读取前提 | 保留 |
| nginx 配置 | `conf_default`；总字节数满足 `NgxHF.Short` | 保留 |
| nginx 执行 | `Calls`（被调用者的合同）；`TwoExec`：两个请求都被接受，且第一个之后保持连接；`TwoRepr`：初始字段、缓冲区交接与正文结束时的记录；`Continuous`：两次运行读取的是同一段字节 | 保留 |

三点需要注意：

- `TwoRepr` 使用的 `kept_in` 要求第一个请求的正文在头部解析结束时已经全部在缓冲区中。正文较大而需要再次读取时，结论不适用。这是 nginx 双请求定理原有的限制，不是本轮引入的。
- nginx 接受两个请求是前提，不是结论。HAProxy 的输出一定被 nginx 接受没有证明，例如 nginx 的虚拟主机检查与长度限制可能拒绝。
- 到 HF 服务器运行的路线（`NgxTwoHF`、`NgxTwoSafe.ngx_two_safe`）仍以 `ser` 陈述。直接边界安全不需要它。只有后续需要 HF 的连接符合性时才推广，推广时要把 `lenient_req` 的读法与 `ReqPersists` 对 `a` 的条件一并处理。

**结论：** 可以进入 IV-VIII-B2。R 需要给出的正是 `hap_ngx_two` 中输入字节的形式；`later` 是任意写入列表，所以未写完的第三个请求不影响前两个请求的结论。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapNgx.hap_ngx_two` | HAProxy 的两个输出原样由 nginx 读取：边界、内容对应与直接边界安全 |
| `HapNgx.through_octets`、`HapNgx.through_not_ser` | 输出是合法文本；它不是 `ser` 的像 |
| `NgxTwoHS.ngx_two_texts_continuous` | 与写方实现无关的双请求连续读取 |
| `NgxTwoSafe.text_safe_direct` | 与写方实现无关的直接边界安全 |
| `LifeHS.ngx_first_text` | 单个请求的读取、消费位置与剩余输入 |

引用 `hap_ngx_two` 时必须注明：输入字节的排列是前提（R），HAProxy 一侧是函数模型，nginx 一侧需要 [IV394](#iv394) 的执行前提。
