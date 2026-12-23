# TD-L2-II-B：已有局部理论能共享多少（TDL2-21–TDL2-30）

按 #600 交叉评审的安排，本轮整理和比较已有的四项机制解释（L2-1–L2-4，见 [`td-sigma-l2-r1.md`](td-sigma-l2-r1.md) 与 [`td-sigma-l2-ii-a.md`](td-sigma-l2-ii-a.md)）。不扩大历史案例集，不进入 TD-L2-III，不预设统一执行语言，不改 EVAL 材料与 JDC 1.2。

登记在 [`evidence/td-sigma/l2-ii-b.json`](../evidence/td-sigma/l2-ii-b.json)，由 `make check-td-sigma` 检查。新定理在 [`theories/TSL2B.v`](../theories/TSL2B.v)，不含公理。

**结论。** 观察层有了共同的定理形式：三种执行函数早已是 `CompStream.mstream` 的实例，四个见证都可以写成同一个数量陈述 `TSL2B.Excess`（mstream 读出的请求多于参考数量 n），有对照的三项同时写成 `TSL2B.Exact`。这是共同的观察抽象，分两层：执行结果 mstream 保留请求列表，谓词 Excess/Exact 只保留与 n 的关系（第 6 节）。n 在四项里都是参考数量，只有 L2-1、L2-4 进一步由形式化写方得到（第 6a 节）。从观察到 SD 的一步也有了一条一般结论 `TSL2B.excess_refutes`：在 ReqFwd 的写出与后端上，Excess 推出 `Refine.NoSmuggle` 不成立。共享到此为止：写方仍是三种按案例写的模型，没有共同的写方抽象，也没有从历史材料实例化 Profile 的规则。

**是否具备冻结条件（TDL2-30）：NO。** 冻结现在会冻结三个按案例写的写方模型，而且实例化规则不存在；独立评价能检验的只是这四个模型能否套到新案例上，而不是一套 Profile 的泛化能力。

## 任务

| 编号 | 工作 | 状态 | 登记 |
|---|---|---|---|
| TDL2-21 | 完成 F05–F09 | DONE | #600（b24f0ac、a73a03d） |
| TDL2-22 | 汇总四项主张实际使用的 Profile 定义与语义 | DONE | profiles |
| TDL2-23 | 区分组件行为、环境条件、案例输入和观察结果 | DONE | elements |
| TDL2-24 | 区分底层模型差异与解释接口差异 | DONE | interfaces、differences |
| TDL2-25 | 比较三种执行语义之间已有的语义对应关系 | DONE | correspondences |
| TDL2-26 | 审查四项解释中已有的共同抽象 | DONE | abstractions；TSL2B |
| TDL2-27 | 登记共同抽象保留和损失的数学信息 | DONE | information |
| TDL2-28 | 审查机制解释与 SD 1.0 的现有对应程度 | DONE | sd；TSL2B.excess_refutes、l21_sd、l24_shape |
| TDL2-29 | 重新评价候选理论的简洁性、复用性及专用程度 | DONE | evaluation |
| TDL2-30 | 决定当前 TD-Σ 是否具备冻结并接受泛化评价的条件 | DONE | freeze |

## 1. 四项主张实际使用的定义与语义（TDL2-22）

| 定义 | 类 | 用到的主张 | 说明 |
|---|---|---|---|
| `Spec.strict` | 读方的 HTTP/1.1 Profile | L2-1、L2-3 |  |
| `Spec.lenient` | 读方的 HTTP/1.1 Profile | L2-2 |  |
| `Exec.spec` | 单条请求的解析语义 | L2-1、L2-2、L2-3 | L2-4 的上游用 nginx 自己的解析 NgxReq.ngx_req |
| `NgxReq.ngx_req` | 单条请求的解析语义 | L2-1、L2-4 | L2-1 里是前端读客户端请求，L2-4 里还是上游读方 |
| `BodyDev.be_xspec` | 读方对 RFC 的偏差 | L2-1、L2-3 | 带内容偏差的读方；偏差由 BodyDev.bd_skip 给出 |
| `ReqFwd.be_spec` | 读方（后端）模型 | L2-1、L2-3 |  |
| `ReqFwd.be_ngx` | 读方（后端）模型 | L2-4 |  |
| `Pair.ngx_fwd` | 写方（前端）模型 | L2-1 | nginx 的转发模型，有 C 合同（v0.6 的 CX-1） |
| `H2Stream.front_progressive` | 写方（前端）模型 | L2-2 | 一般的逐步转发转换器，参数是 H2Msg.p_loose 与 H2Trans.t_base |
| `NgxUri.ngx_norm` | 写方（前端）模型 | L2-4 | 路径解码 |
| `NgxNgx.uri_write` | 写方（前端）模型 | L2-4 | 把解码结果放进请求行的写出，手写 |
| `ReqFwd.be_stream` | 连接上的执行函数 | L2-1、L2-3 |  |
| `Stream.stream` | 连接上的执行函数 | L2-2 |  |
| `NgxNgx.rd1` | 连接上的执行函数 | L2-4 | NgxNgx.ngx_rd 的一次读 |
| `CompStream.mstream` | 连接上的执行函数 | L2-1、L2-2、L2-3、L2-4 | TD-L2-II-B 起四项都在它上面陈述（TSL2B） |
| `Refine.NoSmuggle` | 安全性质 | L2-1、L2-4 | MPAIR、MDEV 成员的 SD；L2-4 只用到形状 |
| `TSCand.SD` | 安全性质 | L2-1 |  |

## 2. 组件行为、环境条件、案例输入与观察结果（TDL2-23）

条件按 v06 与 l2-ii-a 的条件逐条分类。四项共同的结构是：写方组件、读方组件（或读方偏差）、固定载荷、单条连接；观察都由执行算出，没有一项写成条件。

| 主张 | 组件行为 | 环境条件 | 案例输入 | 观察结果 |
|---|---|---|---|---|
| L2-1 | C-BACK、C-FRONT | C-INPUT、C-CONN | C-PAYLOAD | `TSL2B.l21_common`、`TSL2B.l21_excess` |
| L2-2 | C2-FRONT、C2-BACK | C2-CONN | C2-PAYLOAD | `TSL2B.l22_excess` |
| L2-3 | C3-PROXY、C3-SERVER | C3-SAME | C3-PAYLOAD | `TSL2B.l23_excess` |
| L2-4 | C4-READ、C4-NORM、C4-WRITE、C4-BACK | — | C4-PAYLOAD | `TSL2B.l24_common`、`TSL2B.l24_excess` |

- L2-3：观察是代理一跳读出两条，属于机制；主张的后果（响应与缓存）不在任何一类里。
- L2-4：C4-READ 是前端读客户端请求的组件行为；连接条件没有单列，是 rd1 一次读的固定设置。

## 3. 底层模型差异与解释接口差异（TDL2-24）

| 主张 | 底层模型 | 读方接口 | 视图 | 关闭标志 | 读调度 | 对照 |
|---|---|---|---|---|---|---|
| L2-1 | nginx 转发模型 Pair.ngx_fwd；带偏差 cl0_all 的 strict 读方 | `ReqFwd.be_mr` | (方法, 目标, 内容) | `DROPPED` | `ONE_STRING` | RFC 后端（BodyDev.rfc_bdev） |
| L2-2 | HTTP/2 逐步转发转换器 H2Stream.front_progressive；lenient 读方 | `CompInst.spec_view_mr` | (方法, 目标, 内容) | `KEPT` | `ONE_STRING` | 同一消息、cap = true |
| L2-3 | 带偏差 cl0_methods [GET] 的 strict 读方；strict 服务器 | `ReqFwd.be_mr` | (方法, 目标, 内容) | `DROPPED` | `ONE_STRING` | strict 服务器（be_spec） |
| L2-4 | nginx 路径解码与手写写出；默认配置的 nginx 上游 | `NgxNgx.ngx_mr` | (方法, 目标, 内容) | `KEPT` | `ONE_READ` | — |

- **DF-1**（`MODEL`）：写方各不相同：nginx 转发模型、HTTP/2 转换器、手写的解码写出。没有共享的写方抽象。
- **DF-2**（`MODEL`）：解析不同：L2-1–L2-3 用 Exec.spec，L2-4 的上游用 NgxReq.ngx_req。
- **DF-3**（`INTERFACE`）：be_mr 把关闭标志一律置为 false，spec_view_mr 与 ngx_mr 保留它：同一字节上 be_stream 可能比 Stream.stream 多读。
- **DF-4**（`INTERFACE`）：L2-4 原来用 ngx_rd 的读调度（rloop），其余用整串；在 rd1 的一次读上两者一致只在实例上证明（TSL2B.l24_common）。
- **DF-5**（`INTERFACE`）：原来的四个见证分别用 be_stream、Stream.stream、rd1 陈述；在 mstream 上可以统一（TSL2B），这是陈述方式的差异，不是模型差异。

## 4. 三种执行语义之间已有的对应（TDL2-25）

| 编号 | 从 | 到 | 定理 | 范围 | 说明 |
|---|---|---|---|---|---|
| SC-1 | `ReqFwd.be_stream` | `CompStream.mstream` | `ReqFwd.be_stream_mstream` | `GENERAL` |  |
| SC-2 | `Stream.stream_fuel` | `CompStream.mstream` | `CompInst.spec_view_mstream` | `GENERAL` | 只看 (方法, 目标, 内容) |
| SC-3 | `Stream.stream` | `CompStream.mstream` | `CompInst.stream_is_mstream` | `GENERAL` | 完整请求 |
| SC-4 | `NgxNgx.ngx_rd` | `CompSched.rloop` | `NgxNgx.ngx_rd_rloop` | `GENERAL` |  |
| SC-5 | `NgxNgx.rd1` | `CompStream.mstream` | `TSL2B.l24_common` | `FIXED_INSTANCE` | 只在 L2-4 的写出上 |

没有证明的对应：

- **SM-1**：rloop 在一次读、不提前关闭时等于 mstream 的一般陈述没有证明（SC-5 只是实例）。
- **SM-2**：be_mr 与 spec_view_mr 在没有关闭的请求上一致的一般陈述没有证明（DF-3）。
- **SM-3**：Exec.spec 与 NgxReq.ngx_req 在 L2-4 的字节上的关系没有证明（DF-2）。
- **SM-4**：ReqFwd.be_mr (ReqFwd.be_ngx lim) 与 NgxNgx.ngx_mr lim early 的一般对应没有证明：前者丢关闭标志，后者保留它与提前关闭（l24_excess 与 l24_shape 各自计算）。

## 5. 共同抽象（TDL2-26）

| 编号 | 抽象 | 定义与定理 | 用到的主张 | 状态 | 说明 |
|---|---|---|---|---|---|
| AB-1a | 共同执行结果 mstream | `CompStream.mreader`、`CompStream.mstream` | L2-1、L2-2、L2-3、L2-4 | `SHARED` | 三种执行函数都是它的实例（SC-1–SC-5）。返回值是读出的请求视图列表；四项里 L2-1（TSL2B.l21_common）与 L2-4（TSL2B.l24_common）在 mstream 上写出了整个列表，L2-2、L2-3 的列表内容由原来的执行函数陈述（H2Stream 的例子、TSL2X.get_iff_skip） |
| AB-1b | 数量观察谓词 Excess/Exact | `TSL2B.Excess`、`TSL2B.Exact` | L2-1、L2-2、L2-3、L2-4 | `SHARED` | 四个见证都写成 Excess mr fuel x n：mstream 读出的请求多于参考数量 n；有对照的三项另写成 Exact。只判断列表长度与 n 的关系。n 的来源见 counts |
| AB-2 | 内容偏差 BodyDev | `BodyDev.be_xspec`、`BodyDev.BodyDev` | L2-1、L2-3 | `PARTIAL` |  |
| AB-3 | 前缀性质 Refine.NoSmuggle | `Refine.NoSmuggle`、`TSL2B.excess_refutes` | L2-1、L2-4 | `PARTIAL` | 只对 ReqFwd 的写出与后端成立；L2-2 的写方不是 qwrite |
| AB-4 | HTTP/1.1 解析 Exec.spec | `Exec.spec` | L2-1、L2-2、L2-3 | `PARTIAL` |  |
| AB-5 | 写方抽象 | — | — | `MISSING` | 三种写方没有共同的定义；冻结时这是主要的缺口 |

`TSL2B` 中的陈述：`l21_common`、`l21_excess`（L2-1，对照为 RFC 后端），`l22_excess`（L2-2，对照为 cap = true），`l23_excess`（L2-3，对照为 strict 服务器），`l24_common`、`l24_excess`（L2-4，没有实例内对照）。

## 6. 共同抽象保留与损失的信息（TDL2-27）

| 编号 | 抽象 | 信息 | 状态 | 说明 |
|---|---|---|---|---|
| IN-1 | AB-1a | 读出的请求的确切条数与顺序 | `RETAINED` |  |
| IN-2 | AB-1a | 每条请求的方法、目标与内容 | `RETAINED` |  |
| IN-3 | AB-1a | 字段列表与完整请求 | `LOST` | 视图只有三项；SC-3 保留完整请求，但四项的共同陈述没有用它 |
| IN-4 | AB-1a | 连接关闭 | `LOST` | be_mr 置为 false（DF-3）；L2-1、L2-3 的字节上 strict 读第一条请求时不关闭，所以这两项没有因此多读（`TSL2B.l21_l23_open`） |
| IN-5 | AB-1a | 停止的原因（拒绝或等待更多字节） | `LOST` |  |
| IN-6 | AB-1a | 读调度（分几次读到） | `LOST` | L2-4 的 ngx_rd 有，共同陈述只取一次读 |
| IN-7 | AB-1b | 读出的请求的确切条数 | `LOST` | 只保留与 n 的关系（大于或等于） |
| IN-8 | AB-1b | 请求的顺序 | `LOST` |  |
| IN-9 | AB-1b | 每条请求的方法、目标与内容 | `LOST` | 例如 L2-1 第二条是 GET /evil，只在 AB-1a 的层次上（l21_common） |
| IN-10 | AB-1b | 参考数量 n 的来源 | `LOST` | 谓词本身不说 n 从哪里来；只有在 ReqFwd 的写出上，excess_refutes 用 length ws 把它接到写方。见 counts |
| IN-11 | AB-1b | 响应方向与缓存 | `LOST` | L2-3 的后果；TD 目前只对请求方向负解释责任 |
| IN-12 | AB-1b | 对系统的量化（所有写出、所有连接） | `LOST` | 每项是固定实例；量化在 NoSmuggle（AB-3）里 |

## 6a. 参考数量 n 的来源

来源：`REFERENCE_COUNT`（研究者给出的参考数量）；`WRITER_DERIVED`（由形式化写方的写出序列得到的数量（length ws））。四项共同成立的是参考数量的比较（REFERENCE_COUNT）；L2-1、L2-4 进一步由形式化写方得到 n（WRITER_DERIVED）。

| 主张 | n | 来源 | 依据 | 说明 |
|---|---|---|---|---|
| L2-1 | 1 | `WRITER_DERIVED` | `TSL2B.l21_sd` | n = length [TSL2.kw]：写出序列由 nginx 转发模型给出 |
| L2-2 | 1 | `REFERENCE_COUNT` | — | 固定的一条 HTTP/2 消息，参考数量是人给的；转换器的输出不是 qwrite 序列 |
| L2-3 | 1 | `REFERENCE_COUNT` | — | 比较的是两个读方对同一字节的读法；共同观察不含完整的代理转发执行，所以不是写方意图与读方观察的比较 |
| L2-4 | 1 | `WRITER_DERIVED` | `TSL2B.l24_shape` | 只在只含 uri_write 的写出集合上：n = length [uri_write] |

## 7. 机制解释与 SD 1.0 的对应（TDL2-28）

excess_refutes 是这一轮唯一的一般结论：在 ReqFwd 的写出与后端上，Excess 推出 NoSmuggle 不成立。所以观察到 SD 的一步，只要系统是这种形状就是机械的；L2-2 缺的是写方形状，L2-3 缺的是后果本身。

| 主张 | 状态 | 定理 | 经过 Excess | 说明 |
|---|---|---|---|---|
| L2-1 | `SAME_INSTANCE` | `TSL2R.skip_sd`、`TSL2B.l21_sd` | 是 |  |
| L2-2 | `OBSERVATION_ONLY` | — | 否 | Excess 成立（参考数量），但写方是 HTTP/2 转换器，不是 qwrite，excess_refutes 用不上；MH2 成员的 SD 用的是另一模型 |
| L2-3 | `NONE` | — | 否 | 没有对目标的推导；代理一跳的 Excess 是机制 |
| L2-4 | `SHAPE_ONLY` | `TSL2B.l24_shape` | 是 | 只含见证写出的类、nginx 后端：成员之外的系统。l24_shape 用的读方是 ReqFwd.be_ngx（经 be_mr），它单独计算了 Excess 前提，没有复用 l24_excess（用 NgxNgx.ngx_mr）的证明；两种读方表示的一般对应没有证明（SM-4） |

L2-4 的状态从 `OBSERVATION_ONLY` 改为 `SHAPE_ONLY`（`TSL2B.l24_shape`），l2-ii-a.json 里的登记同步改了。

交给 SC：`SM-1`、`SM-2`、`SM-3`、`SM-4`。按 #605 评审第七节，局部语义之间的对应与观察到 SD 的关系由 SC 分支推进，TD 不重复。

## 8. 简洁性、复用性与专用程度（TDL2-29）

- **EV-1 SIMPLICITY：`PARTIAL`。** 四项都可以用同一个数量陈述（Excess，有对照时加 Exact）表达；但写方需要三种模型，其中一个是手写的，参考数量只有两项由写方得到。
- **EV-2 REUSE：`PARTIAL`。** 比 TD-L2-II-A 提高：观察层有共同的定理形式，SD 的一步在 ReqFwd 形状上共享；写方尚无统一抽象，解析语义部分复用（Exec.spec 用于三项）。
- **EV-3 SPECIFICITY：`HIGH`。** BodyDev 是为 HC-05 加入的，H2Stream 是为候选见证写的，NgxNgx.uri_write 是为这一现象写的：写方与偏差仍是按案例造的。

## 9. 是否具备冻结条件（TDL2-30）

当前 TD-Σ 是否具备冻结并接受泛化评价的条件：`NO`。

| 编号 | 条件 | 状态 | 依据 | 说明 |
|---|---|---|---|---|
| FZ-1 | 观察层有共同的定理形式 | `MET` | `TSL2B.l21_excess`、`TSL2B.l22_excess`、`TSL2B.l23_excess`、`TSL2B.l24_excess` |  |
| FZ-2 | 从观察到 SD 的一步有共同的结论 | `PARTIAL` | `TSL2B.excess_refutes` | 只在 ReqFwd 的写出与后端上 |
| FZ-3 | 写方有共享的抽象，冻结的是定义而不是三个案例模型 | `UNMET` | — |  |
| FZ-4 | 从历史材料实例化 Profile 的参数规则已写出 | `UNMET` | — | 怎样从报告选写方、偏差、载荷，目前是每项手工决定 |
| FZ-5 | 解释责任的边界已明确（请求方向） | `PARTIAL` | — | IN-8 登记了边界，但还没有作为冻结规则写出 |

冻结现在会冻结三个按案例写的写方模型，而且实例化规则不存在；独立评价能检验的只是这四个模型能否套到新案例上，而不是一套 Profile 的泛化能力。

最小的下一步：写出写方的共同接口（写出字节与写方意图的请求数，ReqFwd.qwrite 是一个候选），把 H2Stream 与 NgxNgx.uri_write 的写出接到它上面，再写出实例化规则与请求方向的边界；这三项满足后再考虑冻结。

## #605 交叉评审的整改（TDL2-F10–F13）

| 编号 | 要求 | 状态 | 登记 |
|---|---|---|---|
| TDL2-F10 | 区分执行结果与观察谓词的信息保留能力 | DONE | abstractions AB-1a、AB-1b；information |
| TDL2-F11 | 明确参考数量 n 的证据来源 | DONE | count_sources、counts |
| TDL2-F12 | 修正 L2-4 证明关系与复用程度的措辞 | DONE | sd L2-4、SM-4、EV-2 |
| TDL2-F13 | 冻结检查拒绝空集合与缺项 | DONE | 检查器 l2-ii-b freeze 与回归测试 |

## 暂缓

TD-L2-III、扩大历史案例集、统一执行语言、大规模元理论、响应与缓存语义。
