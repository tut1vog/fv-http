<!-- entry results-main 2060 -->

- **HF 与 nginx 函数模型各自提取的安全事实相同（FS-V-B）。** 两边只共享连接上的八位组、读完的位置和是否关闭。请求与响应的边界、有效终点、来源与使用逐项相同，SD 2.2 的三种状态因此分别等价（`FactNgx.ngx_seen`、`FactNgx.ngx_states`），截断、中止的历史也在内。DELTA 的单位模型不区分中间响应与最终响应（DELTA-O50），这会改变 SD 2.2 的判断（`FactO50.lost`）；补上 `LineDuty.inter_ok` 即可（`FactO50.enough`）。见[报告](fs-v-b.md)。

<!-- entry theorems-lines 4560 -->
## HF 与 DELTA 的安全事实对应（FS-V-B）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FactRead.rows_once`、`FactRead.reads_requests`、`FactRead.reads_rows` | 同一段八位组的两次划分，在已写出的范围内相同；HF 自己的读取因此与程序的记录相同 | 每段文本符合 HF 的文法 |
| `FactConn.conn_seen`、`FactConn.conn_states` | 任意 HF 执行与程序记录逐项对应；三种状态分别等价 | 八位组相同（`Same_line`）；HF 的标签来自它自己的登记（`Own_tags`）；没有协议切换（`Plain`） |
| `FactNgx.ngx_seen`、`FactNgx.ngx_states`、`FactNgx.ngx_safe` | 同上，用于 nginx 接 nginx 的任意历史与任意截断时刻；两边都是 `Safe` | `Domain_w`；单个客户端；上游只含第一条连接，且请求符合严格文法 |
| `FactNgx.ngx_there`、`FactNgx.ngx_case` | 对应的 HF 执行存在；一段只读到一半的具体历史 | 前者另需持久连接与 `Keeps_part` |
| `FactSame.states_same` | 事实相同推出 SD 2.2 的三种状态相同，不假设安全 | `Seen22`、`Read_fair` |
| `FactBack.viol_case`、`FactBack.pending_case`、`FactBack.closed_head` | `Viol` 与 `Pending` 的例子；缺少请求方法一项事实时裁决相反 | 具体执行；登记由 HF 执行读出，不作独立性证据 |
| `FactO50.lost`、`FactO50.no_judge` | 读出相同而 SD 2.2 在响应方向的判断相反；没有只看读出的判断方法 | DELTA 的单位模型 |
| `FactO50.enough`、`FactO50.needed`、`FactO50.kept_none` | `inter_ok` 使两种判断等价，并且没有失步时必定成立；来源与请求方向不需要它 | 单位历史满足 `Sound` |
| `FactOut.odd_out`、`FactOut.odd_apart` | 严格文法之外的一段历史：HF 没有对应的执行，DELTA 的较宽接口仍判为没有失步 | 具体配置 |

<!-- entry limitations-scope 4240 -->
- **HF 与 DELTA 的事实对应（FS-V-B）**：只覆盖 nginx 接 nginx 的函数模型、单个客户端、第一条上游连接与严格文法的请求。两边的来源与使用都取自各自的登记，八位组不能证实它们；HF 的标签须与 HF 自己的登记一致（`FactConn.Own_tags`），这是前提。域内没有失步，`Viol` 与 `Pending` 只由从 HF 读出的记录演示。`FactO50` 中 SD 2.2 的失步写在 DELTA 的单位模型上，没有证明其中的历史能由某个真实代理产生。没有为 nginx 证明 `FSTake.Registers22`。见 [`fs-v-b.md`](fs-v-b.md)。

<!-- entry roadmap-done 2840 -->
| FS-V-B：HF 与 DELTA 提取的安全事实 | 待评审：共同执行域、逐项对应、三种状态的等价、DELTA-O50 的三个问题与最终差异清单 | [报告](fs-v-b.md) |

<!-- entry architecture-relations 7880 -->
| nginx 函数模型的事实 ↔ HF 执行的事实 | 已证：八位组相同时，SD 2.2 所用的事实逐项相同，三种状态分别等价 | `implementations/whole/FactConn.v`、`implementations/whole/FactSame.v`、`implementations/whole/FactNgx.v` | 来源与使用取自各自的登记；其他实现须自己证明 `PartConn.Seen_so` |

<!-- entry guide-paths 9290 -->
- 想知道 HF 与实现模型是否看到同样的安全事实，以及哪些信息会丢失：读 [`fs-v-b.md`](fs-v-b.md)，差异清单在第六节。代码先读 `implementations/whole/FactSame.v` 的 `Seen22`。
