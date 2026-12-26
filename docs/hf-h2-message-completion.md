# HTTP/2 消息的组合证明

[HFH2MessageCompletion.v](../theories/HFH2MessageCompletion.v) 衔接 RFC 9113 §§8–11 和附录 A 的既有检查。运行 `dune build -j3 theories/HFH2MessageCompletion.vo`。

## 消息与推送

- `pending_more` 使用 HPACK 解码器，证明任意多个未置 END_HEADERS 的续帧仍然不交付事件。`finish_headers` 和 `promise_block` 用完整片段串的解码结果证明最终交付。未收齐时插入承诺会产生协议错误。
- `direct_data` 使用已有填充检查和禁止字段规则。`data_sequence` 对任意分段证明 DATA 承载的字节拼接就是所给内容。应用提供待发送的内容，事件层另行验证终结顺序。
- `full_independent` 比较完整响应的状态码、首部和全部事件，对未读请求余部不预设有效性。`after_answer` 从请求尚未结束的打开状态开始，按实际响应事件推进双方流状态。完整响应之后可发 NO_ERROR 重置，也可不发。
- `push_request_empty`、`no_promised_extra` 排除承诺请求随附 DATA 或尾部。`promised_lifecycle` 从已承诺流投影响应，在服务器和客户端分别运行流状态机。首部和 END_STREAM 同帧时半关闭与关闭在同一步完成。
- `continue_trailer` 给出 100、200、DATA 和终结尾部的组合实例。

## 请求目标与转发

`source_controls` 从直接或翻译后的目标提取方法与方案。`path_choice`、`web_query` 保留路径及可为空的查询。`options_versions` 并列记录发布文本与暂留勘误 EID 9175 的差异。生成规则采用后者。接收端的 `missing_request`、`classic_required` 对所有候选请求解释证明畸形，经典 CONNECT 的结论以未启用适用扩展为前提。

`authority_iff` 用实际 HTTP(S) 主机和端口规范化证明比较等价于同源。源站可另用本地规则。其他方案的语法和实体识别由方案处理器提供，`faithful` 要求比较键相等与该方案的实体等价关系双向一致。这里没有为外部方案逐一实现处理器。

`checked_uri` 使用无片段、无用户信息的合法 HTTP(S) 目标。`request_line` 与 `translated_length` 要求 HTTP/1 输出通过发送校验，并证明严格解析可回读请求且保留后缀。`request_hops`、`response_hops` 限于保持内容的正常两跳转发。无主体响应单独验证空内容。`removal` 在所有替换列表中排除要求删除的原字段。

## 连接与注册

`reuse_iff` 将复用时的主机和证书交给新建连接的同一检查清单，具体证书验证由 TLS 提供。`outcome` 对接连接作用域和注册错误值。`renegotiation` 区分保护凭据且前言尚未发送的例外。`appendix_suite` 保留命中禁止清单时的可选处理。`before_tcp` 仅对主动关闭且无例外理由的轨迹要求 GOAWAY 在先。

`registry_update` 在五类注册键上保留标识，替换原 RFC 7540 引用，只有 PRI 的节号随之改为 3.4。此更新函数描述 RFC 要求，未读取线上注册数据库。
