# HF 跨版本字段与消息分帧复核

初审只对照形式规约、`evidence/hf` 及本地 RFC XML 与勘误。下文的 `section-…` 为 XML 的 pn。各项记录初审时的判定和建议，后续修订另列。结论限于所列谓词，不能推及具体实现。

## 直接影响判定的差异

### 1. 204、304 仍可带尾部字段

RFC 9110 `section-15.3.5-5`、`section-15.4.5-6` 规定这两类响应在首部结束时终止，禁止内容和尾部。RFC 9113 `section-8.1.1-2` 和 RFC 9114 `section-4.1.2-3` 对无内容响应放宽了接收时的长度比较，未解除尾部限制。

以普通 GET 的 204 或条件 GET 的 304 为例，主首部仅含对应的 `:status`，随后一个尾部区段含合法普通字段，无 DATA。

- `HFH2Message.response` 可用 `Head false fs` 加 `Head true tr`。只要 `tr` 通过 `LastTrailer` 的校验，`match_content` 看到的字节串即为空。
- `HFH3Message.final_message` 允许 `pieces = []` 且 `tr = Some tr_fields`。`generated_final` 增加的 `generate_response` 也不检查尾部。
- `HFTranslateContent.h2_reply_as_h3` 单独要求输出尾部合法，可在输入没有尾部时选取上述尾部。它只保证内容投影。

建议在普通响应的完成条件中按状态禁止尾部，H2 排除尾部 HEADERS，H3 要求 `tr = None`。另测 200 允许合法尾部、304 允许正确的非零长度元数据、204 发送时禁带长度。成功 CONNECT 继续走专用分支。

**已修订。** [完整响应](hf-translation.md)和翻译队列现在检查状态与尾部区段，见 HFH2Message.forbidden_trailer 和 HFH3Message.no_final_trailer。

### 2. HTTP/3 成功 CONNECT 后仍可套用普通响应规则

RFC 9114 `section-4.1-8` 允许在普通响应前后或其间发送 PUSH_PROMISE。`section-4.4-8` 规定 CONNECT 完成后仅允许 DATA 及明确获准的扩展帧，收到其他已知帧须报连接错误 H3_FRAME_UNEXPECTED。两处在 `h3-links.tsv` 分别映射到 `promise_anywhere` 和 `tunnel_frame_rule` 等声明。

`HFH3Frames.step` 对所有 `Reply _` 忽略 `Promise`。因此在合法 CONNECT 的 200 HEADERS 后追加一个已通过独立校验的 PUSH_PROMISE，`HFH3Frames.accepted` 和 `HFH3Lifecycle.exchange` 的结果不变。若改为合法格式的尾部 HEADERS，扫描进入 `Ended`，`final_message` 拒绝尾部，`detected` 走 `StreamError MessageError`。这两条路径都没有经过独立的 `tunnel_data` 检查。

建议在识别成功响应首部时切换双向流的处理阶段，将剩余事件投影到同一流的 `tunnel_event`，保留未知帧和显式扩展许可。补测普通响应、CONNECT 失败响应与成功响应三种情况下相同后缀的判定。

**已修订。** [H3 隧道](hf-h3-tunnel.md)把成功 CONNECT 的切换直接接入扫描与双向事件判定，保留普通响应中的 PUSH_PROMISE。

### 3. HTTP/3 的星号形式限制被反向使用

RFC 9114 `section-4.3.1-2.12.1` 针对从 HTTP/1.1 方法专用形式转入 HTTP/3 的场景要求省略 `:authority`。原生 H3 客户端宜使用 `:authority`，转到 H1 时若缺 Host 则必须复制它。`section-4.3.1-4` 还要求两者同时出现时值相同。

`HFTranslateTarget.from_one` 与 `to_one` 共用 `projected`。当 `server_wide` 为真，`authority_for H3` 只接受无 `:authority` 且带 Host 的形式。因此原生 H3 的 OPTIONS、https、路径 `*`、仅含合法 `:authority` 的输入可以满足 `HFH3Fields.request_control`，却不能通过 `to_one` 生成对应 H1 请求。反过来，非星号分支只要有匹配的 `:authority` 就不再约束 Host，单独的 `projected` 无法保证二者一致。

建议把 H1 源请求目标形式的限制移到 `from_one`，在 `to_one` 组合 H3 输入校验和 Host 生成规则。用原生 H3 与 H1 转入两条路径分别验证星号形式。此处不依赖对空路径带查询的解释，勘误 7014 已核准，9175、9176 仍为留待文档更新。

**已修订。** `HFTranslateTarget.source_form` 只在 H1 转入时检查原始目标是否为星号形式。`authority_for` 在 H3 两字段并存时要求值相同，`h3_agreement` 证明该性质。`asterisk_directions` 验证原生 H3 仅携带 `:authority` 可生成 H1 星号请求，反向则以 Host 转入并排除保留 `:authority` 的结果。以上声明已在独立目录用 Rocq 9.3 编译通过。

## 组合证明仍需补足的边界

### 4. 长度接收、修复与实际输出之间缺少关联

RFC 9110 `section-8.6-12`、`section-8.6-13` 禁止转发已知错误或语法无效的长度值，允许对重复相同十进制值拒绝或改成单值。RFC 9112 `section-6.3-2.5` 另行规定 H1 无 Transfer-Encoding 时的分帧处理。

`HFLengthPolicy.forward_value` 及 `HFH3Message.length_action` 有独立的修复约束。`HFTranslateContent.h2_as_h3` 和 `h3_as_h2` 在两端共用同一份 `fs`，结论分别是接收谓词 `request_message` 与 `request`。例如长度字段值为 `2, 02`、内容两字节时，数值一致可满足两端接收条件，但这份字段不能满足 `generated_request` 的 `exact_if_present`。现有 `HFTranslateEx.recovery` 展示了单独修复。

建议增加区分输入、输出字段的转发关系，明确分支为拒绝、保留有效单值、修复或重新生成。证明实际发送的长度满足目标版本发送约束。不要把 H2 的 `check_length` 单独当作字段语法校验，无法得到 `Announces` 时其全称命题可空真。

**已修订。** [长度转发](hf-translate-length.md)给出未变换普通消息的输入和输出关系，包含拒绝、修复与重新生成。

### 5. H2 建立隧道未传递端口有效性

RFC 9110 `section-9.3.6-4` 要求服务器拒绝空或无效端口。RFC 9113 `section-8.5-3.3`、`section-8.5-5` 将 CONNECT 目标和建连操作关联。`switch-links.tsv` 指向 `HFDirectTunnel.target_check`、`bounded` 与 `HFMethod.connect_success`。

`HFH2Fields.classic` 使用的 `connect_authority` 要求数字串，但未限制数值。`HFH2Tunnel.established` 依赖外部 `tcp_open host`，没有约束它蕴含 `port_ok host = true`。因此仅从该关系无法推出 `HFDirectTunnel.bounded` 的范围。H3 的 `HFH3Fields.connect_endpoint` 已显式检查该条件。

建议在 H2 成功建连关系中复用 `HFDirectTunnel.destination` 或要求建连见证蕴含目标有效性。保留语法可解析但服务器拒绝的路径，避免把所有端口错误直接归为帧错误。

**已修订。** `HFH2Tunnel.established` 现直接要求 `port_ok host = true`。`established_port` 和 `reject_bad_port` 分别证明成功建连的端口范围及无效端口不能建连。两项已在独立目录用 Rocq 9.3 编译通过。字段语法和帧错误分类保持原样。

## 结论边界

五处修订分别约束上述路径。复核未发现理由取消 HEAD、304 的非零长度元数据许可，或把 H2 填充计入消息内容。可分别用 `HFH2Message.head_nonzero`、`HFH3Message.not_modified` 与 `HFH2Message.padded_length` 保留这些边界。
