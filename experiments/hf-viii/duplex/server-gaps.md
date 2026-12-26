# HF-VIII B 源站盲测记录

本实现只参考给定的 theories/*.v，未读取别的实现、测试或原文。下列是对关系规约的一种实现选择，未做形式化精化证明。每次 feed 将字节串视为依次到达的字节，最后才观察 end。一个对象只表示一条连接。

## 选择及依据

* 依据 Spec.v 的 ReqLine、Fields、Body、Chunked 和 Grammar.v 的 chunk_ext，采用单空格、CRLF、无折行、字段名与冒号间无空白。跳过完整前导空行。正文计数按字节，包括 GET 和 HEAD 所带正文。拒绝重复长度（即使相同）、逗号长度、长度与传输编码并存、1.0 传输编码、重复分块和带参数的最终分块编码。只解码单层 chunked。分块扩展只校验语法。尾部字段逐行校验后全部舍弃，绝不改变已选定的路由、长度或连接策略。
* Spec.v 的 host_ok、effective_authority 与 Grammar.v 的 http_rest 给出绝对形式和 Host 的区别。1.1 即使使用绝对形式仍检查唯一 Host，路由采用绝对形式中的 authority。按原字节保留大小写、端口、百分号编码及查询，空路径补 /，按问号之前的原始路径匹配 /reject。只实现明文 http 与普通 reg-name，不验证是否由 DNS 分配，未支持 IP 字面量括号、用户信息、其他方案或默认站点。未做 URI 等价归一化。
* HFIngressDecisionRun.v 的 indicates、HFRequestFields.v 的 Owed 与 HeadAct、HFIngressReview.v 的 due 以及 HFIngressExpect.v 的 allowed 支持按头结束瞬间决策。若为 1.1 以上的 1.x 且有 100-continue 和非零长度或分块，只发一次 100，即使同批字节已经含正文或零块。零长度、无正文标志和 1.0 不发。非空未知期望给 417。先检查头和支持范围，再执行 /reject。用 HFServerConn.v 的 W_early 选择立即 403 加 Connection: close，不排空，不产生 request 事件，也不为余下字节给第二个终答。
* HFServerConn.v 的 W_answer、W_write 与 HFPersist.v 的 Persists 允许串行执行。每个完成且交给应用的请求先报告 request，接着一次 send 发出完整响应，再处理后续字节。1.0 总关闭，1.1 及更高 1.x 默认持续，收到 close 即在本条完成后关闭。关闭后 feed 为空。HFGenerate.v 的 OriginDate 在 NoClock 下禁止生成 Date。HEAD 的长度为对应 GET 的长度，线体为空。错误响应和 403 表示长度为零。
* HFServerRead.v 的 ending、ServerSays、ServerThen 和 HFIngressDecision.v 的 decision 留有选择。空闲 fin 只关闭，未完成 fin 给错误和 400 后关闭。lost 在处理已到字节后报告连接丢失并关闭，不另发截断响应。若输入本身已触发关闭则不重复报告结束。检测到语法错误后停止，不扫描下一请求。错误原因字符串是本地诊断。501 用于不支持的方法及最终为 chunked 的未知前置编码，505 用于不支持的主版本，其余解析错误一般给 400。

## 可观察的疑问与局限

1. HFIngressReview.v 的 some_content 依赖实际内容前缀，HFExpect.v 的 Due 依赖 s_bare，HFIngressDecisionRun.v 的 indicates 又只看头。一次 feed 如何对应 Receive 的粒度未由这些关系唯一确定。采用逐字节调度使 100 的有无不随 feed 分割变化。HFIngressExpect.v 的 early_final 涉及意图与通知，接口没有独立的通知事件，关闭意图用响应头表达。
2. 初测疑问（补充规约已解释日志，见末节）。HFServerConn.v 的 Replied 为 Refused 规定单条响应，而 W_early 允许先写 100。发出 100 后正文损坏或截断时，如何把 100 加 400 作为同一个 Refused 条目入账不明确。此处在流上给 400 后关闭，未试图构造这种日志。W_write 与 W_end 的交错、传输写失败及半关闭也未直接映射到事件接口。send 表示本地提交发送，不能保证对端收妥。若同次 lost 中出现语法拒绝，省略拒绝响应，已经提交的正常响应或 100 不撤销。
3. 初测疑问（补充规约已解释空主机，见末节）。HFIngressDecision.v 的 missing_host 要求已有完整 FramedRequest。对空的有效主机，本实现会在头结束时直接给 400，在尚欠正文时此分支难以直接作为其见证。Spec.v 的 Allowed 和 HFIngressDecision.v 的 grounds 也没有为每一种站点范围限制、语义错误各给唯一处理方式，例如严格拒绝 Connection 的非 token 选项。HFIngressReview.v 的 recognized_bad 在完整头上优先，但若前缀已经拒绝，后面的异常头不会再读。
4. 未实现 Spec.v 的 HeadDead 等全部可延展性判定。例如带错误百分号的未结束目标仍可能等到空格。列表解析只处理支持范围内的简单逗号项，不是带引号参数的通用列表分析器，因而未知前置编码及畸形参数的 400 与 501 分类可能有差异。只实现指定的应用，未实现范围、协商、内容编码转换、升级、代理或隧道。
5. 按 HFServerRead.v 的 no_limits 处理，无超时、内存上限或限流，整数按任意精度累积。只适合本次内存实验。没有真实网络、写背压、独立排空或缓存。

自测用自编字节串运行。定长和含引号扩展、尾部字段的分块 POST 各接一个 GET，分别整批、每个单切点、逐字节输入并比较事件。另检查缺少或重复 Host、非法长度、冲突定界、坏块、fin、lost、提前拒绝、绝对目标 HEAD 和 close 后残留字节。

## 条件请求复查

首次实现漏掉当前表示虽没有标签仍能与星号匹配的情况。补充后假设每个正常路径已有表示，无 ETag、无修改时间。按 HFConditional.v 的 Prec 和 Conditional.v 的 eval_pre 顺序执行。If-Match 存在而不匹配即 412，优先于 If-None-Match。后者匹配时 GET、HEAD 给 304，POST 给 412。两种日期条件在没有修改时间时均不适用，If-Range 不启用范围功能。仅星号能匹配，按 etag_list 接受星号后仅有逗号和空白，按 im_field、inm_field 将畸形列表当作无匹配项，故无需逐个解释带引号标签。不假设此前有重复写入成功的证据。

/reject 在条件判断之前终答。其余请求先完成分帧和 100 处理，随后检查前提，失败或未修改时不向应用交付 request。此时正文已读完，可以按常规策略复用。304 不带长度字段或正文，412 的长度为零。独立自测三种方法各十组条件组合（含日期、重复项和畸形列表），均带 Expect、一个内容字节及后一条 GET，枚举所有单切点核对响应与复用，并检查 /reject 的优先级。

## 补充规约 HFServerInterim.v 复验

* old_refusal_single 确认旧 Replied 无法以一条 Refused 记录 [100,400]。refusal_after_continue、record_failure 和 accounted 以 s_pre 产生虚拟分组，vdone 加一，原 s_log 和 s_said 保持不变。拒绝只计一次，不交付应用。client_group 把两个响应关联到同一请求，recorded_history 不含 Processed。loss_after_hint 对丢失只保留已发的 100，不补 400。服务器事件顺序与这些选择一致，本地 error 仅是诊断。
* empty_before_completion 明确此时 missing_host 可以为假。deny_head 以头结束处的有效 authority 判定，deny_before_continue 和 early_history 允许写 400 并关闭，无需等待正文或先发 100。head_grounds 说明任一成功分帧的延长输入仍有拒绝依据。syntax_first 保留 Host 语法检查，absolute_wins 在绝对目标有效且主机非空时优先使用它。未覆盖 1.0 缺失 Host 的默认站点选择，empty_target 对 None 返回假。
* 实测定长 2 字节只到 1 字节后 fin、非法块长 G 后附 GET、100 后 lost、空 Host、仅 :80、绝对目标配空 Host、绝对目标配语法错误 Host 七种情形。各以新连接和前置正常 GET 的连接枚举所有单切点。分别得到 [100,400]、[100,400]、[100]、[400]、[400]、[100,200]、[400]。拒绝与丢失均无 request，关闭后再送 GET 无事件。无需更改服务器逻辑。
* 复验比对状态、分组与关闭行为，不是 Python 实现的逐字节证明。补充文件的 bad 固定为 HFAssoc.v 的 bare_answer 400，原因短语为空，本实现发送 Bad Request，不能直接套用其 rser bad 字节等式。事件接口也没有独立的虚拟日志字段。
