# HTTP/1.1 输入进展与响应义务复核

本次按 RFC 9112 XML 与勘误快照复核 [HFIngressTotal](../theories/HFIngressTotal.v)、[HFIngressDecision](../theories/HFIngressDecision.v) 和 [HFIngressDecisionRun](../theories/HFIngressDecisionRun.v)。Expect 与 505 的语义来自 RFC 9110。新增的 [HFIngressReview](../theories/HFIngressReview.v) 提供附加判定和义务，[HFIngressReviewEx](../theories/HFIngressReviewEx.v) 给出已编译的见证。旧入口保持不变。

## 进展证明能说明什么

progress 对每个输入、传输状态、限制和遵守层级给出至少一个 decision。证明中在已有响应选择时可以统一选 400，在完整读取时可以主动选择关闭。RFC 9112 §9.5 允许终止连接。该存在性结论没有排除其他许可，也不能保证任意 decision 都满足接收者的全部义务。特别是 §2.2 的 400 并关闭属于 SHOULD，语法错误、已支持但拒绝服务的版本、提前发出的错误和在等待中中断的输入应分别处理。

## 头部识别与状态码

* **已识别的 Host 错误。** §2.2 允许按单 LF 识别行。§3.2 对 HTTP/1.1 缺 Host、多行 Host 或值无效规定 400。raw_silent 证明单 LF 终止的无 Host 请求在 EFin 下可取得 SRefuse None。原因是旧 Must400 要求严格头部，并且 incomplete 仅排除严格完整读取。若接收方已选择接受这种行终止方式，则头部已经读完，不能按中途断开免去 400。对该策略使用 checked lenient_req。must_answer 证明同一输入仅能给出 400。严格策略不应因别的接收者能识别单 LF 就被强制承认这一行。
* **尚未读完头部。** not_yet_missing 只收到请求行，后续仍可能补齐 Host，因而允许继续等待，正常关闭时 §8 允许不发送错误。§5.1 已识别的字段名与冒号间空白仍须按 Only400 处理。§5.2 的 obs-fold 另有替换或拒绝选择。未识别完整头部时，checked 没有对每个已到字段行逐个建立诊断证明。
* **错误定界。** §6.3 第 4、5 项要求请求的传输编码非最终分块、或无传输编码且长度无效又无法按相同十进制值恢复时，回复 400 然后关闭。framing_error 对 disposition 同时证明状态码与 Ended。§6.1 同时出现两种长度指示仍允许拒绝或仅按传输编码处理，两条路都须在响应后关闭。HTTP/1.0 带传输编码也不能复用。
* **版本服务策略。** RFC 9110 §6.2、§15.6.6 允许服务器拒绝所用主版本，即便能解析它。UnsupportedVersion 仅识别主版本不等于 1，且 grounds 的 505 分支还要求无法补成严格请求。version_gap 证明完整严格请求无法在原 decision 直接选择 505。业务层另有响应自由。checked 的 Version 用显式的主版本拒绝策略补上这一许可，strict_choice 同时保留读取选择。505 的解释性响应体仍按 SHOULD 处理，不能只因次版本不同便推断主版本不受支持。

checked 的 p 由实际接收者选定，控制哪些已完整识别的头部须补充 400。该参数不替换底层 decision 的宽松读取规则。若接收者早已在更短前缀按本地限制回复，则应在那个前缀评价判定。checked_progress 额外需要对 recognized_bad 的判定，原 progress 仍无此条件。disposition 只检查相关错误的终止义务，不能独立授权连接转换。

## Expect 和复用

RFC 9110 §10.1.1 区分解析等待与响应时序。wait_gap 同时证明同一输入有 SWait、无 silent_wait。头部完整、已有 100-continue 且指示后续内容、尚未收到内容时，原服务器必须立即按头部确定最终响应或发 100。代理须立即给出最终响应或向上游转发请求行和头部。若认为上游仅支持 HTTP/1.0，可另外生成 100。proxy_choice 排除只发 100 就完成代理义务的读法。HTTP/1.0 请求中的该期望必须忽略。发过 100 并完成内容接收处理后，除非连接提前关闭，仍须发最终响应。提前发送最终响应时宜表明将关闭还是继续读完。

due 是足以触发时序要求的条件。some_content 要有 HFGiven.Gives 提供的非空数据前缀，不能以缓冲区有字节代替。若分块之外还有其他传输编码，仍需对应的解码器判断已收到的实际内容。前缀事件的时间顺序和已发响应需要连接调度器记录，避免重复发出 100。

RFC 9112 §§9.3、9.6 要求完整读取或关闭。reusable 检查双方持久性，neither_close、proxy_10_close 和 dangerous_no_reuse 排除收发 close、代理面对 HTTP/1.0 客户端及强制关闭的请求。kept_exchange 再给出完整请求与自定界、可保持的严格响应。实际使用须通过交换日志绑定响应，并检查该次业务决定允许继续。收到或发出 close 的服务器在相应响应之后必须发起关闭且不得处理后续请求。原 stays 参数本身没有给出响应证据。

## 勘误

RFC 9112 已核准的 EID 7744、8284 分别校正 obs-text 引用和绝对形式优先级的说明。EID 7214、7633、9284 均已被拒绝，不据此扩大分块行终止规则或撤销 Host 检查。绝对形式的路由优先级与 Host 字段是否合法分开判定。

## 组合入口

[HFIngressChecked](../theories/HFIngressChecked.v) 的 detect 直接用所选头部语法和燃料上限读取，numbers 核对非空的十进制数列表与相同数值。detects 在允许不同空白展开的等价头部上证明结果，total 去掉了 checked_progress 所需的外部判定。read 给出完整读取和 FramedRequest 的等价条件。首次在宽松接收端判断时，first_action 将 disposition、silent_wait 和 immediate 放在同一入口。mandatory 排除已识别错误后静默离开或按 Expect 继续。no_delay 检查尚未回答时不能以 SWait 代替应有的动作。

[示例](../theories/HFIngressCheckedEx.v)比较同一字节串在两种语法下的识别，验证首次动作的状态码与 100 响应选择。解析存在性不等于任意时序下完整交换的存在性，首次动作后仍需使用连接历史和回复规则。

## 后续组合

[字段行](hf-ingress-lines.md)、[Expect 实际事件](hf-ingress-expect.md)和[按位置核对复用](hf-ingress-reuse.md)分别补充上文的边界。[完整事务与响应归属](hf-ingress-transaction.md)说明何时可将它们组合，及如何核对无效响应长度后的停止、丢弃和 502。
