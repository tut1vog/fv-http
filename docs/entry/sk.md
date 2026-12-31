<!-- entry results-main 1897 -->
- **[事务来源 SK-I-A](sk-i-a.md)**　在两次顺序调用的 HTTP/1.1 报文模型中，当前响应的目标请求可确定，生成尝试、内容原始生产请求与状态变化执行者分别不可观察。许可与完成两个布尔值配合本地记录足以判断服务契约。普通调用对照有相同限制。
<!-- entry roadmap-done 2701 -->
| SK-I-A 事务来源（P0） | L2a、L2b 不可观察，L2c 可确定，L3-Service 不可决定。L2d、L3-RFC、L3-Transaction 与 L4、L5 开放，组合安全定理顺延 | [研究裁决](sk-i-a.md) |
<!-- entry limitations-scope 4201 -->
- **[SK-I-A](sk-i-a.md)**　提前确认和撤权对照属于服务契约。任意计划均可对齐 HF 读方固定编号，未关联计划与报文内容，未证明完整连接可达或实现对应。
<!-- entry architecture-relations 7715 -->
| SK-I-A 服务执行与 HF 顺序关联 | 独立计算回调、生成与完成，给定 HF 读方推导后对齐槽号 | `theories/SKService.v`、`theories/SKAssociation.v` | 完整 HF 执行、程序对应、HTTP 特异性 |
<!-- entry guide-paths 9130 -->

### 事务来源 SK-I-A

从[对照表](sk-i-a.md)读起，沿 SKService 的 handle、worker、consume 检查 Q，再看 SKAssociation 的 HF 前提。
<!-- entry theorems-lines 4395 -->

## HTTP/1.1 事务来源 SK-I-A

`SKService.delivery_slot` 与 `SKService.use_observable` 给出关联和使用的正面结果。`SKService.l2`、`SKService.origin_hidden`、`SKService.l3` 分别检验处理尝试、结果来源和契约。`SKService.transfer` 比较普通调用，`SKService.bits_restore` 证明许可与完成两项联合充分。`SKAssociation.hf_slots` 在 HF 读方前提下对齐编号。见[研究范围](sk-i-a.md)。
