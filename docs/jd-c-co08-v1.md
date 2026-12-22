# CO-08：把 IV 的 nginx 事实接进 T₁

2026-12-22。研究负责人批准在 JD-C-III 之后做 CO-08。任务：给 T₁ 的组件语言加上按长度字段读取的读方，再按忠实性条件（`JCReady.faithful_needed`）把 IV 的 nginx 事实接到 T₁ 的读方描述；接不上也要写清卡在哪里。

新增 `theories/JCNgx.v`，不含公理。IV 一侧的定理名由 IV 线程确认，见第 3 节。标记同前：**[证明]**、**[观察]**、**[决策]**。

## 0. 结论

1. **T₁ 的读方语言现在能表达 nginx。** 新的读方形式 `JCNgx.desc_of mr` 把项目已有的任何流式读者（`CompStream.mreader`：从输入前端取下一个请求，返回剩余字节与是否关闭）读成 T₁ 的描述，报文终点与消费终点都在剩余字节开始处。它总是合法的描述（`JCNgx.desc_valid`）。按 Content-Length 或 chunked 定界的读方都在其中，合成语言 `JCComp.rspec` 做不到。[证明]
2. **nginx 模型到 T₁ 的这一段已经接上，全部是机器证明。** nginx 的请求解析 `NgxReq.ngx_req` 接受时剩余字节总是输入的真后缀（`JCNgx.ngx_req_sfx`；IV 一侧的同一事实是 `ImplTiles.ngx_req_suffix`）。因此 T₁ 对 `desc_of (ngx_mr …)` 的读取，与 `CompStream.mstream` 对同一读者的读取在同一处切分，次数相同（`JCNgx.desc_cuts`、`JCNgx.ngx_cuts`）；T₁ 的两个判定对每个写方都等于在这个 nginx 模型上的判定（`JCNgx.ngx_t1`）。IV 的决策模型所精化到的读者 `NgxPolicy.ngx_full_mr_close` 给出同一个描述（`JCNgx.ngx_close_same`）。[证明]
3. **接不上的一步是 C 程序到 IStep 连接模型。** 从 IStep 到 `ngx_req` 的切分在 main 上有机器证明（第 3 节第 4、5 层），带 `LocalContracts` 与连接环境的前提。C 程序的调用循环、正文过滤器与 `recv` 到 IStep 的对应只有人工审查（证据表 N5、N6、N7、N13），没有机器定理。所以 T₁ 现在得到的 nginx 读方事实，等级是「到 IStep 为止的 G-IMPL，加上一层人工审查」，不是对 C 程序的证明。[观察，依据 IV 线程的确认]
4. **长度字段的字节必须进组合键。** 两个只在 Content-Length 的一个数字上不同的输入，对不含这两个数字的任何字节集合有相同的键，nginx 却在不同处切分（`JCNgx.ngx_needs_field`）。所以对 nginx 这样的读方，任何只记录定界字节位置的键都不能满足 `JCComp.KeyedBy`；组合时写方观察必须保留长度字段的字节。[证明] 这回答了 CO-06 在 nginx 上的一个实例：`rspec` 中充分的键，对真实读方不够。

**消除了哪一项假设。** 准入矩阵第一行与第三行的 T₁ 一格原来是「没有任何真实组件的描述」「推导只在合成语义中」。现在 T₁ 有了第一个真实组件的描述，它到 IStep 为止由机器证明支持（第 3 节）。这消除了「T₁ 的组件语言表达不了真实读方」这一假设（原 CO-08 的前半），也把「描述是否忠实于实现」这一假设缩小到 C 到 IStep 这一层人工审查。剩下的前提列在第 3 节，没有一条被本轮消除。

## 1. 新的读方形式（语言扩充）

| 形式 | 含义 | 能表达 |
| --- | --- | --- |
| `JCComp.rspec` 的四种 | 定长、定界字节、读到结束、读出一部分后关闭 | 合成读方 |
| `JCNgx.desc_of mr` | 任何流式读者：报文与消费都结束在剩余字节开始处 | 项目中所有 `CompStream.mreader`，包括按长度字段或 chunked 定界的读方 |

`desc_of` 把消费终点与报文终点取为同一处，这对 `mreader` 是准确的：`mreader` 只给出剩余字节，不另给报文终点。读方在报文之后丢弃字节再关闭的情形（报文终点早于消费终点）不在这个形式中；nginx 模型关闭时剩余字节被丢弃，T₁ 在关闭后不再读取，两者一致。

### 四类读方描述（JDC-F09）

| 类别 | 是什么 | 表达能力 | 计算代价 | 本轮的地位 |
| --- | --- | --- | --- | --- |
| `JCComp.rspec` | 有限描述语言，四种构造 | 定长、定界字节、读到结束、截断后关闭 | 线性，参数少 | 不能表达 nginx |
| `JCComp.rdesc` | 数学函数空间：字节到（报文长、消费长、是否关闭） | 一切读方，包括不可计算的 | 无界 | 只是语义类型，不是语言 |
| `JCNgx.desc_of` | 从已有解析语义生成描述的适配 | 项目中任何 `mreader` | 等于原解析器 | 本轮建立的就是这一类的可行性 |
| 有独立来源的组件描述 | 由组件自己的规范或代码事实给出，不经过完整解析器 | 未定 | 未定 | 不存在；属于 JD-C-IV |

CO-08 的成果属于第三类：它说明已有的完整 nginx 解析模型可以作为 T₁ 的读方，并且忠实。它没有说明有限描述语言可以独立承担同样的建模任务；描述 nginx 时，T₁ 仍然依赖完整的解析器语义。

## 2. 切分一致与忠实

| 定理 | 内容 |
| --- | --- |
| `JCNgx.desc_valid` | `desc_of mr` 总是合法的描述 |
| `JCNgx.desc_cuts`、`JCNgx.run_cuts` | 读者的剩余字节总是真后缀（`JCNgx.Shrinks`）时，T₁ 的读取逐条等于 `JCNgx.mcuts`：每个请求的起点与剩余字节的起点；条数等于 `CompStream.mstream` 取出的请求数 |
| `JCNgx.ngx_req_sfx`、`JCNgx.ngx_shrinks` | nginx 的请求解析满足 `Shrinks` |
| `JCNgx.ngx_cuts` | 因而对 `NgxNgx.ngx_mr` 成立；`NgxNgx.ngx_rd_rloop` 已说明 nginx 的读循环由它构成 |
| `JCNgx.ngx_t1` | T₁ 的两个判定对每个写方都等于在 nginx 模型上的判定（`JCReady.faithful_enough` 的实例） |
| `JCNgx.ngx_close_same` | `NgxPolicy.ngx_full_mr_close` 给出同一个描述 |

## 3. 从 C 程序到 T₁ 的链条（登记为 NGX-R）

由 IV 线程确认（10:57）。第 1–3 层在 theories/，第 4–6 层在 implementations/nginx/bridge/。

| 层 | 内容 | 依据 | 状态 |
| --- | --- | --- | --- |
| 1 | T₁ 判定 ⇐ `desc_of (ngx_mr …)` 忠实 | `JCNgx.ngx_t1` | 机器证明 |
| 2 | T₁ 的切分 = `mstream` 的切分 | `JCNgx.ngx_cuts` | 机器证明 |
| 3 | `ngx_mr` 与 `ngx_full_mr_close` 给出同一描述 | `JCNgx.ngx_close_same` | 机器证明 |
| 4 | IStep 的决策 `c_req` = `ngx_full_mr_close` | `ImplDecide.c_req_refines`（main） | 机器证明 |
| 5 | 调用者状态机的每个有输出的决策 = `c_req`；整条连接上每个转发步的边界与 `ngx_req` 逐条相同 | `PCNgxFinal.caller_classify`、`CallerCompose.callers_c_req`、`PCNgxConn.ngx_conn_evidence`（main） | 机器证明，前提 `LocalContracts`、`PCNgxConn.Env`（请求可转发，整条连接不超过 MAXOFF−9 字节） |
| 6 | 五个局部合同取自 VST 合同或 Clight 执行 | `PrhLink.local_contracts_all`（PR 531，未合并） | 机器证明，前提 `RunTable`；VST 合同读作关系（N8h）、头部处理入口的内存（N8f4）、处理函数之间的状态保持（N8i4、N8i6）为人工审查；环境失败（N8d3、N8f3）为假设 |
| 7 | C 程序的调用循环、正文过滤器、`recv` 对应 IStep | 证据表 N5、N6、N7、N13 | **人工审查，没有机器定理** |
| 8 | 二进制对应 C | — | 没有 |

第 7 层是卡住的地方。IV-II-C1 正在消除 N8f4、N8i4、N8i6 的主要部分，IV-II-C2 才处理调用循环。第 4–6 层都是安全性方向：它们说明有输出的决策与模型一致，不说明 C 程序一定会接受。

两点限定。第一，theories/ 不能引用 bridge/（后者依赖前者），所以第 3 层与第 4 层之间的连接是按名字对齐，没有一个单独的定理把两侧接成一条；`JCNgx.ngx_req_sfx` 在 theories/ 中重新证明了 bridge/ 的 `ImplTiles.ngx_req_suffix`。第二，第 5 层要求请求「可转发」，这是对写方输入的限制，T₁ 的写方没有这条限制，所以链条只覆盖 nginx 实际可转发的请求流。

### 证据的方向（JDC-F08）

第 1–4 层是等式或双向等价（exact）；第 5、6 层是 soundness：实现一侧有输出的决策都为模型所允许，不说明模型允许的行为实现都会产生。所以 T₁ 在 nginx 模型上的结论沿链条传递时不对称：

| T₁ 在模型上的回答 | 能否传到 IStep | 理由 |
| --- | --- | --- |
| 不能发生 | 能（条件同第 5、6 层） | soundness 下实现行为是模型行为的子集，性质保持（preservation） |
| 能发生 | 不能 | 链条中没有 completeness；模型上的违反不说明实现会产生它 |

登记在 `components[NGX-R].chain[*].directions` 与 `transfers`。

## 4. 组合键（CO-06 的一个实例）

`JCNgx.ngx_needs_field`：取 `POST` 请求，Content-Length 为 1 或 2，正文 `xx`。对任何不含字节 `1`、`2` 的集合 D，两个输入的键 `JCComp.key D` 相同；nginx 的切分不同；所以 nginx 不满足 `KeyedBy (key D)`。[证明] 对按长度字段定界的读方，组合所需的写方信息包括长度字段的字节值，不只是定界字节的位置。

## 5. 对准入矩阵的影响（CO-08 之后的增量）

| 维度 | T₁ 原状态 | 现状态 |
| --- | --- | --- |
| 组件描述有独立来源 | 只有合成语言 | nginx 读方：到 IStep 为 G-IMPL（条件），C 到 IStep 为人工审查 |
| 机制到观察的推导 | 只在合成语义中 | nginx 模型上机器证明（`JCNgx.ngx_t1`） |
| 组合所需事实可获得 | 需要全称的读方事实 | nginx 不满足定界字节键（`JCNgx.ngx_needs_field`）；写方须保留长度字段 |
| 具备独立评价资格 | 否 | 仍为否：写方一侧没有任何组件事实；独立评价材料（CO-04）未建 |

## 6. 剩余义务

| 编号 | 内容 |
| --- | --- |
| CO-08 | 语言扩充与模型层的接入完成；C 到 IStep（第 7 层）依赖 IV-II-C2 |
| CO-09（新增） | 写方一侧：至少一个真实写方（例如 nginx 作为转发方）的分段事实，接到 T₁ 的写方描述 |

CO-08（读方）与 CO-09（写方）都是 CO-01 的一部分（登记表 `part_of`）；CO-01 在两者都完成前保持未决。T₁ 当前的阻碍项是 CO-09、CO-04，以及 CO-08 剩下的 C 到 IStep 一层（JDC-F07）。

## 7. 局限

- `desc_of` 把报文终点与消费终点取为同一处；先结束报文、再丢弃字节的读方不在其中。
- 第 3 节第 4–8 层的状态来自 IV 线程的确认与 IV 文档，本轮没有重新检查 bridge/ 的证明。
- `ngx_needs_field` 用固定的 `lim = 100` 与不提前关闭的 `early`。
