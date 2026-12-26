# HTTP 核心语义补证

[HFCoreAudit.v](../theories/HFCoreAudit.v) 对应 [RFC 9110 第 1 至 8 节的逐角色审核](../evidence/hf/review/9110-core.tsv)。表中的 checked 表示已核对该行所述协议关系。涉及外部组件的结论以相应输入契约成立为条件。

## URI 与安全通信

- `absolute_target` 先按 URI-reference 验证文本，再对有方案的基准解析引用，保留解析后的查询并去掉片段。`options_scope` 区分无路径无查询的服务器级 OPTIONS 和带路径的请求。`https_default` 覆盖无端口和空端口。
- `direct_http` 和 `direct_https` 给出直接访问的一种合法顺序。后者检查地址和端口、目标一致性、服务权威、证书策略与传输保护。`secure_both_ways` 证明在这个单通道模型中，HTTPS 请求一定在 TLS 就绪后发出，响应获准交付时接收方向也满足机密性与完整性。DNS、TLS 握手、实际加密与证书验证由调用方提供。
- `ip_match_exact` 在已解码的证书 iPAddress 列表上做字节匹配。结果成立当且仅当存在与目标 IP-ID 完全相同的地址，IPv4 长度为 4，IPv6 长度为 16。未实现证书解析或信任链构建。

## 字段处理与消息路由

`regroup_order` 允许对同一来源的列表字段进行不同的合法合并，证明所得成员次序相同。`list_sent` 将数量约束与分隔语法分开，`no_empty_member` 要求每个实际成员非空。`read_with_empty_slots` 使用理解引号的切分函数，在可接收语法及 Solid 成员条件下，空槽不超预算就还原成员，否则拒绝。这一步在切分后计数，未给出切分期间的峰值资源上界。

`downgrade_witness` 要求非常规降级能在同一对端的历史中找到先前的正常请求版本和响应，检测器只能使用响应状态及首部。`no_content_frames` 与 `connect_tunnel` 在实际响应体读取关系上验证无体和隧道情形。`best_date` 把日期字段回读值与发送者可得到的时间集合相比较。

`cache_route` 给出命中优先的可选策略。`regenerated_after` 使用处理入站字段后的状态检查重新生成的逐跳字段。`gateway_last` 将网关的 Via 义务落实到编辑后列表的最后一个合法成员。`hide_inside` 在未获披露许可时同时隐藏内部主机名和端口。升级前须发完请求的证据来自已有的 `HFSwitch.grun_inv` 和 `HFSwitch.GInv`。

## 表示与元数据

`metadata_only` 结合无体响应的分帧约束与所选表示的字段关系。HEAD 和 304 可以没有内容，实际传递的表示元数据仍描述所选表示。`multipart_boundary` 将字段声明的唯一边界参数与分隔实际各部分的字节串绑定。`registration_case` 在外部字符集登记谓词下验证大小写变体遵循同一登记判断。

`extra_only` 将媒体类型固有编码和后来施加的内容编码组合，只有后者进入 Content-Encoding。`coded_metadata` 证明默认元数据描述编码后的表示，按字段列出的编码解码只能回到媒体数据，继续解开固有编码后才回到原始数据。编码器须满足无损契约。

`original_reference` 从请求中的来源声明还原相对目标解析后的 URI。该声明不自动获得信任。`distinct_requires_owner` 表明信任其他资源的位置需要额外的所有权证据。`created_current` 和 `created_target` 检查 201 响应的 Location 与 Content-Location 使用相同的合法字段值，分别处理新位置与目标不等价和等价的情形。`early_tag` 证明预先可用的标签放在首部时满足生成约束，发送过程中才产生的标签可放在尾部。

## 范围

本次补证不提供完整的字段 URI 提取器、对所有字段的片段许可表、通用解析器资源上界、实际 TLS 实现或 gzip 算法。相应审核行保留 partial。建议性策略在 Should 等级或明确选定该策略的前提下核对。
