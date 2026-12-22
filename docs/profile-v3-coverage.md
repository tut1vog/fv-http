# Profile 3.0 覆盖表（冻结版本）

本表汇总 Profile 3.0 冻结时覆盖了什么、没有覆盖什么。依据是 [`p3-v17.md`](p3-v17.md) 的审计；各项的定理见 p3-v1 至 p3-v17。标签含义见 [`p3-v17.md`](p3-v17.md)：PROVED、CONDITIONAL、DISPROVED、OPEN、NOT_COMPARABLE。

状态：**FROZEN**（[`p3-final.md`](p3-final.md)）。冻结清单：`docs/p3-v3-frozen.txt`（`scripts/check-p3-freeze.py`）。统一入口：`P3Final.p3_final`。

## 一、对象

| 对象 | 是否有 P3 定义 | HTTP 实例 | 实现证据 |
| --- | --- | --- | --- |
| 读取器（请求，HTTP/1.1） | 有（`of_parser`、增量语义） | 有（v1/v2 嵌入、`spec`） | 经 PC：nginx `IStep` |
| 写出方（请求） | 接口层；流式翻译器 | verbatim 配置 | 无 |
| 编码器 | 合成模型 | 无 HPACK/QPACK 编码器 | 无 |
| 解码器 | 有，含 HPACK 解码器 | HPACK 解码器 | 无 |
| 完整缓冲翻译器（H2→H1） | 有 | 有 | 无 |
| 流式翻译器、增量与最终验证器 | 有 | verbatim 配置 | 无 |
| 响应读取器、写出方、提前响应 | 有 | `ESBytesRFC` | 无 |
| 带观察的 PC 迁移系统 | 有（`lsp`） | nginx 前端、联合 profile | 经 PC（P3 不增加 C 层证据） |
| 链级组合（前端 ‖ 后端） | 有（`JProf`） | `IStep` ‖ RFC 参考后端 | 后端为参考模型的自反事实 |
| HTTP/2、HTTP/3 连接级 Profile | 无 | — | — |

## 二、观察域与关系

| 观察 | 定义 | 与其他观察的关系 |
| --- | --- | --- |
| 单次读取 `Obs1` | `P3Core` | P3 在其上不比无状态对象更强（`P3Core.first_obs_collapse`） |
| 连接观察 `Obs`（`cont` 驱动） | `P3Core` | `ObsLe`、`PObsLe`；与步观察族 NOT_COMPARABLE |
| 增量观察 `IObs`、`VObs` | `P3Inc` | 完整 ⇒ 增量 PROVED；反向 CONDITIONAL（`IStable`） |
| 步观察 `SObs` | `P3Core`、`P3Compose` | `StepSim ⇒ SObsLe` PROVED，反向 DISPROVED |
| 顺序观察 `OObs` | `P3Ord` | `SObsLe ⇒ OObsLe` PROVED（选项类型），反向 DISPROVED |
| 可见观察 `VObs`（P3ADec） | `P3ADec` | `OObsLe ⇒ VObsLe` PROVED，反向 DISPROVED，`OClosed` 下 CONDITIONAL |
| 环境域上的顺序观察 `OObsOn` | `P3PC` | 与 `ConformsOn` 在单射分类下等价 |

完整矩阵见 [`p3-v17.md`](p3-v17.md) P3-148。

## 三、组合

| 组合 | 保持的关系 | 前提 | 未覆盖 |
| --- | --- | --- | --- |
| 同步串行 `seq` | `SObsLe`、`StepSim`、`SObsLeBy`（需 `Resp`）、轨迹等价（同余） | 状态封装 | 停顿模拟；共享状态 |
| 系统分解 `SDecomp` | `KStep`、`KTrace`、`KBy` | 局部精化、分解、接口合同 | 混合种类（同步层） |
| 联合不变量 | 相对任意参考的精化 | `JointInv`、`JConf` | 多于两个组件 |
| 带缓冲组合 `aseq` | `KStep`、轨迹包含、`KBy`（需接口条件） | 异步联合不变量 | 反馈、一般拓扑 |
| 异步分解 `ADecomp` | `KStep`、可见观察、顺序观察（需 `OrdDec`） | 初始缓冲为空、每步至多一个可见输入与输出 | 一步多个可见事件；`KBy` 经隐藏 |
| PC 并行组合 | `OObsLeOn` | 两份 `Evidence`、观察一致 | 依赖历史的域；按步关系 |

## 四、性质方向

只覆盖安全方向（前缀、有限执行）。活性、可完成性、缓冲区读空、响应读取最终完成都未处理（P3-O8、P3-O18、P3-O29、P3-O33）。

## 五、开放义务计数

| 状态 | 数量 | 编号 |
| --- | --- | --- |
| 已解决 | 8 | O1、O2、O7、O16、O22、O25、O27、O40 |
| 部分 | 8 | O3、O5、O6、O10、O15、O19、O35、O44 |
| 开放 | 29 | 其余 |
| 阻塞冻结 | 0 | — |

冻结后的归属见 [`p3-final.md`](p3-final.md) P3-159。P3-O44、P3-O45 按 HAProxy 一侧的四层重新表述：PC 的实现模型证据已提供（`PCHapImpl.hap_stage_evidence`），P3 实例化与双实现模型联合见证仍开放，归属 PC 集成。
