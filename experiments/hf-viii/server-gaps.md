# HF-VIII B 端独立预实验

仅据指定 theories 中的 .v 文件手写。未使用 HTTP 库，未运行证明器。以下是本切片遇到的选择点及限制，未对整个规约作完备性判断。

## 从声明到实现

- Grammar.v 的 tchar、field_line_rest、origin_form、pchar、query、host_value、chunk_size、zeros、chunk_ext、quoted_string 给出字节集合及结构。Spec.v 的 strict、next_line、Fields、ReqLine、Head、target_ok、host_ok、Req 决定请求边界。头名按 lower 合并成值列表，字段值去首尾 SP 和 HTAB。
- Spec.v 的 Body、Chunked、cl_pieces、list_elems、persistent 决定消费量。无定界字段消费零字节，单一十进制长度按字节取值，分块按十六进制逐块拼接，读完零块后的尾字段才返回剩余字节。拒绝重复长度（即使相同）、TE 与 CL 并存及多重传输编码。这是 strict 的选择，lenient_req 有其他可接受路径。
- Spec.v 的 Must400、InvalidCL、TeNotFinal、EmptyHost、ExpectOther、Allowed 和 HFServerRead.v 的 Only400、Refusal、ServerSays 提供错误分支。缺失或重复 Host、非法长度、末项非 chunked 等返回 400。其他 Expect 项选 417。完整内存输入按已终止处理，截断请求选 SS_incomplete 的 400。拒绝时选择关闭，丢弃余下输入。没有逐例证明 Refusal 的否定前提及错误优先级。
- HFProxy.v 的 expects、HFRequestFields.v 的 Owed、HA_continue、HA_read 以及 HFExpect.v 的 follows、XStep 指导 100 的选择。正长度或分块且带 100-continue 时先拼接 100，分块即使最终内容为空也有后续线上字节。正文解析出错可得到 100 后接 400。过大长度在首部阶段即拒绝。
- Response.v 的 no_body、RSer.v 的 rser、no_cl、rframe_ok、rser_ok、H1Ser.v 的 ser_field、Server.v 的 one_ok、server_ok 指导序列化。冒号后直接写值。100 无 CL，HEAD 无正文但报告对应 GET 长度。HFGenerate.v 的 OriginDate、stamp 采用 NoClock，省略 Date。

## 假设、缺口和未覆盖行为

1. Req 和 Allowed 描述可选关系，未唯一指定拒绝策略、输出原因短语、字段顺序、应用数据或错误后的 API 余量。选择空错误正文、英文短语和上述关闭策略。正常请求含 Connection close 时仍返回物理余量，调用方不可将其作为同连接下一请求。
2. 假定传入的非空普通注册名均指向本服务，不做配置匹配。仅支持 origin-form 和可选数字端口（port 允许空串）。不解析 IP 字面量、绝对 URI、其他目标形式、路由、规范化或跨 authority 行为。应用按题设对所有路径一致，GET 和 HEAD 也消费已定界的请求正文。
3. 只支持 HTTP/1.1 和三个指定方法。其他方法、版本、非斜线目标、方括号主机、带引号的列表字段及空输入或单个 CRLF 抛 ValueError。拒绝宽松换行、折行及前导空行。未建模连续空行的 SEnd、Should 级容错、开放流等待、超时、资源限额或 501 等可选拒绝。
4. 只解释 Host、Content-Length、Transfer-Encoding、Expect、Connection。其他字段只验通用语法。块扩展和尾字段只解析后丢弃，未检查尾字段语义。未实现认证、条件、范围、协商、缓存、升级、其他编码、日期时钟或完整角色约束。列表仅处理无引号的逗号分隔项，未作完整字段专用语义校验。
5. 单次返回拼接字节只能验证 100 在最终响应之前，无法观察客户端等待时服务器是否及时发送。未执行真实双工、连接复用状态机或后续流水线请求。无形式化精化证明。

## 本地验证

用 Python 3 内联断言检验三个方法与无正文、定长、分块的九种组合，含 NUL、带转义的扩展、尾字段、100 顺序及余量。另验缺失、空、非法及重复 Host，重复、负数、截断长度，冒号前空格，TE 与 CL 冲突，坏块扩展，其他 Expect 和 Connection close。均通过。

## 第二轮修复（覆盖上文第 2、3 项中的目标形式限制）

依据 Spec.v 的 target_ok、http_scheme、effective_authority，Grammar.v 的 http_rest false、host_ne、path_abempty 及 HFTargetUri.v 的 form_of、target_of，增加明文 http absolute-form。识别大小写混合的 scheme，首个斜线或问号前为 authority，可空路径。禁用 userinfo。仍验单一 Host 及其语法，但此时以目标内非空 authority 为准，Host 可空或不同。应用不区分资源，没有引入路由、HTTPS、IP 字面量或其他 scheme。其余 API 与假设不变。

第二轮内联断言对三种方法均比较 origin-form 与绝对目标的分块加 100 响应及尾部，包含空路径、直接查询、显式端口、转义、空或不同 Host，另验缺 Host、缺主机、userinfo、非法端口、片段和坏百分号均为 400。全部通过。
