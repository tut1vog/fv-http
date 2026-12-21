<!-- Profile 符合性（PC）：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-proved 1270 -->
- PC01–PC30：Profile 符合性定义为有限观察迹包含，并给出证明规则、组合、安全迁移与函数合同规则；联合 Profile 分解为 nginx 与后端两个组件（观察迹双向相等）；nginx 连接状态机单独符合 nginx 组件 Profile，后端可换成任何模拟后端 Profile 的实现；HAProxy 请求方向连接模型符合后端 Profile，与 nginx 组合后符合联合 Profile；

<!-- entry roadmap-done 1905 -->
| Profile 符合性 PC01–PC30 | 完成：PC-II-B 的 HAProxy 请求方向连接模型（字节流、内核队列、带删除的输入缓冲区、keep-alive、关闭、缓冲区满放弃）在自身域上符合后端 Profile；双侧带域的组件替换；nginx 与 HAProxy 两个连接模型组合符合联合 Profile，写入合法这一后端前提由 nginx 一侧消去；两请求可达见证。PC-II-A：PC-II-A 的跨实现证据矩阵与 `nginx_conforms` 适用条件登记；联合 Profile 按端口分解为 nginx 组件与参数化后端组件，观察迹双向相等；带域的组件替换定理；nginx 组件对自身 Profile 的符合性不依赖后端，任意后端替换与性质迁移（含 HAProxy 读者实例）。PC-I：审计 IC、RC、RI、SR、CL、UL、MC、SAT、EX 与符合性的关系；符合性定义为有限观察迹包含（带输入域），证明规则复用 `INVEvent.ObsFwdSim`，安全迁移即 PF 的覆盖；预序、同步并行组合、终止与发散不被观察、函数合同规则；nginx 的联合模型加事件标签，连接状态机在 `Fwdable` 域上符合它，只隐藏内核接收队列；事件顺序性质（关闭后不再读）迁移到实现；剩余假设逐段登记 | [`pc.md`](pc.md) |

<!-- entry limitations-scope 3150 -->
| Profile 符合性的对象 | `PCNginx.nginx_conforms` 的实现一侧是手写的连接状态机 `CStep`，不是 Clight 程序；C 调用方与事件循环到 `CStep` 没有证明，VST 结论只对请求行解析器的一次调用实例化到执行。联合模型已分解为组件（`PCComp`），nginx 与 HAProxy 有组件级符合性，对象都是手写连接模型；HAProxy 的结论要求请求头部放得进缓冲区（`h_gave = false`）；Node.js、Pingora、curl 没有连接模型；只做了请求方向，端口是单向的 | [`pc.md`](pc.md) 第 PC10 节 |

<!-- entry architecture-relations 6900 -->
| nginx 实现 → nginx Profile（PC） | 已证（有限观察迹包含，域为已提交请求 `Fwdable`；实现一侧是连接状态机 `CStep`；组件版不依赖后端） | `PCNginxComp.nginx_comp_conforms`、`PCNginxComp.nginx_any_backend`、`PCComp.chain_par_traces`、`PCComp.subst_both_on`、`PCCore.conforms_sim`、`PCCore.conforms_on_sim`、`PCCore.conforms_covers`、`PCCore.par_sim_l`、`PCCore.contract_conforms`、`PCChain.jstepl_iff`、`PCChain.model_frozen`、`PCNginx.csiml`、`PCNginx.nginx_conforms`、`PCNginx.nginx_frozen` | 只隐藏内核接收队列（`PCNginx.nginx_keeps`）；隐藏全部事件时符合性平凡（`PCCore.conforms_hide`）；终止与进展不迁移（`PCCore.conforms_not_live`）；见 [`pc.md`](pc.md) |
| HAProxy 连接模型 → 后端 Profile（PC） | 已证（有限观察迹包含，域为收到的写都 `qw_ok` 且未因缓冲区满放弃；实现一侧是手写连接模型 `HBStep`，决策步取 `hap_req`） | `PCHap.hap_backend_conforms`、`PCHap.hap_witness`、`PCComp.subst_both_on2`、`PCNginxHap.nginx_hap_conforms` | 只隐藏内核队列（`PCHap.hap_keeps`）；放弃没有 Profile 对应（`PCHap.hap_giveup_unmatched`）；见 [`pc.md`](pc.md) |

<!-- entry guide-concepts 6000 -->
| Profile 符合性 | `PCCore.FinTrace`、`PCCore.Conforms`、`PCCore.ConformsOn`、`PCCore.Keeps`、`PCChain.obs` | 实现的每条有限观察迹都是 Profile 的有限观察迹；观察映射可以把内部步投为空，但必须保留目标性质依赖的事件；带域的版本只看满足前提的运行 |
| 组件与端口 | `PCComp.PSync`、`PCComp.NStep`、`PCComp.BStep`、`PCComp.subst_both_on` | 组件之间只在端口上同步（发送与同一消息的接收）；一个组件的实现模拟它自己的 Profile，就能在任何组合里替换它 |

<!-- entry theorems-lines 3000 -->

## 32. Profile 符合性 PC（PC01–PC30）

见 [`pc.md`](pc.md)。不修改任何已有定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PCCore.conforms_sim`、`PCCore.conforms_on_sim` | 保持观察的前向模拟推出有限观察迹包含 | 带域时域在步上向回封闭 |
| `PCCore.conforms_hide` | 隐藏全部事件时任何实现都符合 | Profile 有初态 |
| `PCCore.conforms_trans_vis` | 符合性跨两个观察映射传递 | 中间系统事件全部可见 |
| `PCCore.par_sim_l`、`PCCore.par_sim_r` | 同步并行组合中一侧组件可换成符合它的实现 | Profile 事件全部可见；同步条件写在 Profile 事件上 |
| `PCCore.conforms_covers`、`PCCore.conforms_safe_pf` | 符合性就是 PF 的覆盖，安全性质迁移 | — |
| `PCCore.fintrace_prefix` | 有限观察迹前缀封闭 | — |
| `PCCore.conforms_not_live`、`PCCore.conforms_diverge` | 进展不迁移；内部发散不被观察 | — |
| `PCCore.contract_conforms`、`PCCore.contract_crash` | 部分正确合同推出调用方符合；被调方可崩溃时不成立 | 调用方步关系对结果单调 |
| `PCChain.jstepl_iff` | 带标签的联合步与 `JStep` 迁移相同 | — |
| `PCChain.model_frozen` | 联合模型的观察迹满足关闭后不再读 | — |
| `PCNginx.nginx_conforms` | nginx 连接状态机的观察迹是联合模型的观察迹 | 已提交请求 `Fwdable`；`hostv` 非空 |
| `PCNginx.nginx_frozen` | nginx 的运行里关闭后不再读 | 同上 |
| `PCComp.chain_par_traces` | 联合 Profile 与 nginx、后端两个组件的组合观察迹相同 | — |
| `PCComp.subst_both_on` | 两侧组件同时换成各自的实现，组合仍符合 | 左侧在向回封闭的域上模拟；Profile 事件全部可见 |
| `PCNginxComp.nginx_comp_conforms` | nginx 组件单独符合 nginx 组件 Profile | 已提交请求 `Fwdable`；`hostv` 非空；不依赖后端 |
| `PCNginxComp.nginx_any_backend` | nginx 与任何模拟后端 Profile 的实现组合后符合联合 Profile | 同上 |
| `PCNginxComp.nginx_conforms_via_comp` | 整机 `CStep` 的符合性可经组件重新得到 | 同上 |
| `PCComp.subst_both_on2` | 两侧组件各在自己的域上替换，组合在两个域上符合 | 两个域都在步上向回封闭 |
| `PCHap.hap_backend_conforms` | HAProxy 连接模型符合后端 Profile `BStep hap_full_mr` | 收到的写都 `qw_ok`；未因缓冲区满放弃 |
| `PCHap.hap_witness` | HAProxy 连接模型有一次收两个请求、都提交的可达运行 | — |
| `PCNginxHap.nginx_hap_conforms` | nginx 与 HAProxy 两个连接模型的组合符合联合 Profile | nginx 已提交请求 `Fwdable`；`hostv` 非空；HAProxy 未放弃 |
