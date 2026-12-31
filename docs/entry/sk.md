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
<!-- entry results-main 1898 -->
- **[事务归属 SK-I-B](sk-i-b.md)**　两个不同目标的 GET 返回相同字节时，按完成顺序写出的模型可有同一 HF 历史和不同目标交付。按票号排序后所有调度都正确。
<!-- entry roadmap-done 2702 -->
| SK-I-B 事务归属 | 已对齐两次 GET 的完整 HF 历史与 SD 2.1 裁决。实际任务顺序的 RFC 解释待 FS 复核 | [证明范围](sk-i-b.md) |
<!-- entry limitations-scope 4202 -->
- **[SK-I-B](sk-i-b.md)**　直接写方的 L2d 和 L3-Transaction 不可决定，固定目录的 L3-Value 可决定。L3-RFC、L3-Security、L4、L5 开放。HF 可达没有证明交叉交付符合服务器发送义务。
<!-- entry architecture-relations 7716 -->
| SK-I-B 双请求交付与 SD 2.1 | 由实际取值任务和回调产生逐字节登记 | `theories/SKTransaction.v`、`theories/SKTransactionSD.v` | 单一主机、静态目标、无缓存 |
<!-- entry guide-paths 9131 -->

### 事务归属 SK-I-B

对照[两个调度](sk-i-b.md)，先看目录选择和写出顺序，再看完整 HF 历史与 SD 2.1 对应。
<!-- entry theorems-lines 4396 -->

## HTTP/1.1 事务归属 SK-I-B

`SKBoundary.same_messages_different_contract` 限定前一轮 Q 的解释。`SKTransaction.integrity_hidden` 与 `SKTransaction.ordered_domain` 区分两种执行域。`SKTransactionSD.complete_history` 和 `SKTransactionSD.transaction_sd` 给出 HF 可达性与 SD 双向对应。`SKTransaction.value_vs_target` 对照两种契约，`SKTransaction.ordered_settles` 与 `SKTransactionSD.sd_domain_boundary` 给出收紧执行域后的决定性。见[适用前提](sk-i-b.md)。
