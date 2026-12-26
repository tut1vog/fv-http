# HF-VIII 客户端独立预实验

仅从指定包的 .v 声明手工转写字节级子集。未读取其他实现，未连接网络，未运行证明或验证 Python 与形式模型等价。下述缺口指从所用声明到指定 API 仍需选择或省略的行为，不能据此断言整个规约缺失某项规则。

## 请求

- 依据 SenderRules.request_target 的 ToProxy 分支、target_uri、path_query 和 ua_cl，固定明文 http、绝对目标，空路径补 /，POST 即使空正文也发送长度。依据 H1Ser.ser、ser_field、ser_ok、cl_ok 与 ClientReq.client_ok，选择 Host 在前，内容逐字节等于 authority，冒号后不插空格。字段顺序与大小写是实现选择。
- 依据 HFClient.ClientReq、ContentOk、client_no_content 与 HFTarget.no_content_methods，选 Should 且 c_direct=false。只接受大写 GET、HEAD、POST，前两者正文必须为空。假设调用者已决定执行请求，未建模 MayPerform、重试、用户知情或应用副作用。
- Grammar.reg_name、pchar、pct_encoded、query 和 Spec.target_ok 给出较大语法。API 将路径与查询合为一个已编码的 bytes，非空路径以 / 开头，可单独传 ?查询。不编码、规范化或解析相对引用。仅接受非空 ASCII 字母数字、点、连字符组成的主机，可加 1 至 65535 的十进制端口。该端口范围为实验选择，Spec.port_ok 在 target_ok 中用于 CONNECT。未验证域名可解析性或地址有效性，未支持用户信息、括号地址、更广的注册名、片段。无附加字段、请求分块或尾字段。

## 响应

- 依据 Response.StatusLine、rfloor RoleUA、strict_ua 和 Spec.Fields、flush、Grammar.field_name、field_line_rest，要求 CRLF、状态码后空格、允许空原因短语，折叠续行按空白连接。仅接受 HTTP/1.1 与 HFStatus.sclass_of 有分类的 100 至 599。StatusLine 本身仅约束三位数字，recv_class 可回退，此处主动缩小范围。返回原状态码，不做 interpret。
- 依据 Response.Exchange、interim_up，未请求升级，取 up=false，故包括 101 在内的所有 1xx 均等待后续最终响应。只有 1xx 时失败。未实现升级、隧道或 HFStatus.Replies 的发送者约束检查。
- 依据 Response.no_body、RBody、rbody_exec，HEAD、1xx、204、304 在字段结束即停止，不检查长度与传输编码是否冲突。205 无特殊分帧。无两个长度相关字段时把缓冲区末尾视为正常 EOF，剩余全部作正文，无法辨别断线、尚未收完或后续消息。
- 依据 Spec.Body、cl_pieces、Chunked、Grammar.chunk_ext，拒绝重复或列表长度、需要正文时的双重定界，仅接受忽略空列表项后唯一的 chunked。支持分块扩展、引号转义、尾字段语法，丢弃扩展及尾字段。未支持 Response.TeClose、其他传输编码或内容解码。未检查字段专属语义、尾字段许可、表示完整性或状态特定要求。
- 相比 HFClientRead.ClientSays、ClientThen 和 Response.conn_exec，API 未区分等待、拒绝、不完整或连接处置。错误统一 ValueError，返回余字节并不保证连接可复用。没有流式读取、资源上限策略、超时、多请求关联、缓存、认证、重定向或网络 I/O。假定输入均为 bytes，依赖 Python 内存与整数转换能力。

## 自测

运行 `python3 -B experiments/hf-viii/client.py`。覆盖查询补斜杠、空及二进制 POST、GET、HEAD 余字节、临时响应、固定长度、正常 EOF、204/304、分块扩展与尾字段、截断及冲突定界。预期值由本角色手写，未做跨角色互操作测试。
