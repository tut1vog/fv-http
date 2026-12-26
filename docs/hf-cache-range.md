# HF-M2 缓存片段与失效

本批把 [RFC 9111 §§3.1–3.4](https://www.rfc-editor.org/rfc/rfc9111.html#section-3.1)、[§4.4](https://www.rfc-editor.org/rfc/rfc9111.html#section-4.4) 和 [RFC 9110 §15.3.7.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.3.7.3) 接到现有的缓存、客户端范围请求、URI 和方法分类定义。下表按实现需要的输入组织。位置索引另见 [缓存追溯表](../evidence/hf/cache-links.tsv)。

| 模块 | 检查内容 |
| --- | --- |
| [HFCacheRangeHeaders](../theories/HFCacheRangeHeaders.v) | 字段存储、更新及例外，分离尾字段 |
| [HFCacheRange](../theories/HFCacheRange.v) | 未完成标志、范围单位、间断存储和应答条件 |
| [HFCacheRangeUnion](../theories/HFCacheRangeUnion.v) | 同一目标的任意多个片段、验证器、合并字段和结果形式 |
| [HFCacheRangeInvalidation](../theories/HFCacheRangeInvalidation.v) | 方法安全性、目标与同源限制、全部变体、重新验证 |
| [HFCacheRangeEx](../theories/HFCacheRangeEx.v) | 补全、拒绝、规范化匹配和失效示例 |

## 存储与更新

字段名称传给 field_policy 时须已转为小写。按字段名保留或排除全部实例，保留实例的相对顺序不变。store_headers 依据 storage_ok 执行筛选。策略必须来自实际缓存配置、字段定义及报文的缓存指令。

- 未识别的普通字段默认保留。Connection 及列名字段、其他转发前须去除的字段可以提前去除。特定代理的认证字段要求缓存键包含该代理身份，否则不得保存。directive_forbids 和 directive_omission 分别表示指令强制和允许的排除。例如共享缓存若采用带字段名的 private，须把该列表计入强制排除。现有 Cache.stored_fields 给出这类排除的一个实现。
- record_fields 允许保留独立的尾字段或丢弃。trailer_separation 证明头字段投影独立于尾字段。
- 新响应参与更新时，refresh 以同名字段组为单位替换，并添加原来没有的字段。Content-Length 不参与替换。缓存依赖已处理内容时可以例外跳过相关字段，通常应限于保持完整性所必需的字段。偏离建议须给出适用理由并理解后果。实现自动处理且移除的字段即使本次没处理，也能排除。没有按 Content- 前缀统一排除的规则。

## 局部内容的读取和补全

1. permitted 先检查其他准入规则、方法、状态、头部完整性、两种范围字段支持和实际使用的每个单位。普通准入是附加条件，不能把存储许可当成绕过 no-store 的理由。legacy_storage 连接旧的 CacheMore.may_store_incomplete，ordinary_no_store 给出和 Cache.may_store 一起使用时的禁止结论。旧 Cache.may_store 仅处理单一 Content-Range 的 206，不能据此排除对多部分 206 的支持。
2. storage_choice 允许根本不保存。选择保存时，在收到完整头部的 GET 未完成 200 或部分 206 上显式设置 incomplete。保留 received 以区分原始状态。对 206 复用 HFReceive.Holds206 的单范围或多部分解码。中断的单范围最多贡献已收到的字节。没有使用请求的范围值推断实际返回位置。
3. has_byte 依据表示中的绝对字节位置查询所有片段。间隙没有值。partial_use 要求部分请求至少有一个指定范围完整落在已保存的覆盖集里，且所有实际发出的内容均在覆盖集内。选择哪些范围、合并相邻范围或忽略不满足的范围仍要通过通常的响应生成规则。byte_answer 在已知总长度时对接 Range.range_decision。完整请求不能直接用未补全条目回答。partial_marked 要求明确发出 206。
4. merge 的输入是新响应和按收到头部的时间从新到旧排列的匹配条目。所有成员都须来自同一目标，且存在全体共有的强验证器。强实体标签不允许弱标记。采用修改时间时，本实例逐项要求 Date 至少晚一秒，并且有共同来源时钟或足够时间间隔的可信依据。不能从两个相等的时间戳本身推导时钟可信性。fill 还检查后续 Range 请求和成功的 206。
5. pool 取全部匹配片段，union_octet 给出双向的逐字节来源。若各片段确实来自同一表示，complete_exact 证明拼出的完整内容就是该表示。这里把表示一致性作为验证器提供方须保证的前提。HFValidator 的标签及修改时间证明可用于核对这项前提。
6. 分开计算客户端解释所用的字段来源和缓存里旧字段的更新。最新响应为 200 时以它为准。最新为 206 时若有旧 200，取最近一份 200。全是 206 时以最近的旧 206 为基础，用新响应的适用字段替换，排除 Content-Range。refreshed 对每份原存条目应用第 3.2 节更新，包括前面以旧 200 为字段来源的情形。
7. 若并集覆盖整个表示，whole_only 强制以完整 200 处理并重建 Content-Length。否则前缀可作为仍未完成的 200，也可以处理成多部分 206，或由多个各含一段且标明范围的 206 表示。结果关系要求字节并集相同。prefix_flag 防止用内部 200 状态消除未完成标志。

successful_fill 给出两次真实准入和合并的见证。第一次 200 声明长度 2，只收到第一个字节。第二次用相同强标签和单范围请求取得第二个字节。完整结果长度为 2，第一份条目的长度不被第二份的长度 1 覆盖。separated_not_whole 检查两个端点都在但中间缺字节的情况。

## 失效范围与后续验证

按照目标 URI 与同源规则，先取得 HFOrigin.ident。示例把主机大小写、默认端口的不同写法收敛到相同标识，路径和查询参与匹配，片段不参与。扩展方法由注册表给出安全性，未知方法按不安全处理。收到对不安全方法的 2xx 或 3xx 才触发这里的失效事件。安全的已知扩展与未知方法不同。

触发时目标 URI 的全部变体都要处理。Location 和 Content-Location 可经基准 URI 解析后加入额外候选，另外发现的 URI 也可选。任何跨源项都会被排除。invalidate 对匹配项允许删除或标记，every_variant 证明幸存的目标变体都带标记。sendable 的 validated 证据必须对应此份条目最近一次失效以后完成的成功验证。no_stale_bypass 证明没有这项证据时，通常的缓存命中条件不能解除限制。这里的动作仅发生在收到响应的缓存，不会同步改变其他缓存，也不排除独立的淘汰操作。

## 验证边界

这组关系操作解码后的数据。头部完整、传输中断、完整长度、解析后的目标身份、时钟可信度、实际缓存键和字段处理依赖都要由调用方提供真实证据。没有把任意扩展单位的切片、截断多部分报文的逐步恢复、缓存协商与验证的网络事件、全部表示变化历史统一为一个状态机。完整字节证明也没有消除验证器提供方的前提。各模型的适用范围不能用来拒绝其它合法实现。以上结果尚不足以单独验收 HF-L3。
