# SD48：来源可追溯

每个类别的判定由下面这条链给出：文献中的描述 → 编码 → 标准配置 → 判定定理 → 所用的建模假设。本表把每一环写明，方便复核者逐环检查。

「引用」一栏只收录本轮实际读到的原文短语，读法见各文链接。没有短语的格子标为「待定位」：判定依据的是该文对这一技术的整体描述，具体段落还需要复核者定位（SD47 §2）。

| 类别 | 文献与引用 | 编码 a3 | 配置 | 判定定理 | 假设与归约规则 |
| --- | --- | --- | --- | --- | --- |
| C1 CL.CL | E0；E1 讲稿的检测页列出 CL.CL、TE.TE、TE.CL、CL.TE | E_b+L | `p_clte`、`p_0cl` | `ctl_p_clte`、`ctl_p_0cl` | S1 |
| C2 CL.TE、TE.CL | E0；E1 同上 | E_b+L | 同上 | 同上 | S1 |
| C3 TE.TE | E1「Forcing desync」页的 TE 头混淆写法 | E_b+L | 同上 | 同上 | S1、S4 |
| C4 H2.CL | E2，技术名「H2.CL desync」 | E_b+L | 同上 | 同上 | S2 |
| C5 H2.TE | E2，「H2.TE via request header injection」等 | E_b+E_h | `p_clte`、`p_split` | `ctl_p_clte`、`ctl_p_split` | S2、A1 |
| C6 H2.X | E2，「H2.X via request splitting」 | E_h | `p_split` | `ctl_p_split` | S2、**A1** |
| C7 请求隧道 | E2：「a widespread but overlooked request smuggling variant」 | E_b+L+E_h | 同 C4、C5 | 同上 | S2、S5 |
| C8 响应队列投毒 | E2 顺带提及；段落待定位 | E_0+X | `p_cl0` | `ctl_p_cl0` | S5；响应方向在模型外 |
| C9 CL.0 | E3：后端把正文当作 0，正文被读成下一条请求的开头，「CL.0 desync」 | E_0 | 由读取器算出 | `SDBridge.bridge_cl0`（L4） | S1；`cl0_all` 代表 CL.0 那一跳 |
| C10 client-side | E3：浏览器与前端之间的 desync | E_0 | `p_cl0` | `ctl_p_cl0` | S3 |
| C11 pause-based | E3：超时后保留连接，剩余部分被读成新请求 | E_0 | `p_cl0` | `ctl_p_cl0` | S4 |
| C12 first-request validation | E3：白名单只作用于连接上的第一个请求 | N | `n_pipe` | `ctl_n_pipe` | O10 |
| C13 first-request routing | E3：「not a vulnerability itself」 | N | `n_pipe` | `ctl_n_pipe` | O10 |
| C14 0.CL | E4：前端忽略 Content-Length，后端遵守；「usually result in an upstream connection deadlock」，需要早响应 gadget | L | 由读取器算出 | `SDBridge.bridge_0cl`（L4） | S1、S4；`cl0_all` 代表前端 |
| C15 Expect | E4：Expect 把请求分成两段，代理处理 100 Continue 出错，导致 0.CL 或 CL.0 | L+E_0 | `p_0cl`、`p_cl0` | `ctl_p_0cl`、`ctl_p_cl0` | S4 |
| C16 V-H、H-V | E4：Visible-Hidden 与 Hidden-Visible；「V-H 常可转为 CL.0」 | E_0+H+F | `p_cl0`、`p_head`；F 无配置 | `ctl_p_cl0`、`ctl_p_head`；F 由 `no_syn_definition_fine` | S1、A4 |

## 归约规则与假设的出处

| 记号 | 内容 | 定义在 |
| --- | --- | --- |
| S1–S5 | 分歧跳、降级跳、浏览器作写入方、效果优先、影响剥离 | [SD43](smuggling-scope.md) §2 |
| A1 | 写入意图可观察 | SD43 §3 |
| A4 | 二元语法 | SD43 §3 |
| O10 | 授权的有效期，不在结构定义内 | v4 §7 |

## 追溯方向

- **从定理到文献**：`theories/SDControls.v` 中每个正对照的注释写明它代表的类别；`SDBridge.v` 的注释写明它算出的是哪两类。
- **从文献到定理**：上表。
- **编码与定义的分离**：编码只用 a3 码。码到配置的对应（SD39 §5）在评估前固定，不随定义变化。判定由 `scripts/sd-review.py` 从 `ctl_*` 定理读出。
