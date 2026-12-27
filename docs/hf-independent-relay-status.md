# 条件转发、206 与缓存失效的独立译规审查

审查基线为 `f3482e8afe4744a17b026dbca15809d05631bd66`。直接读取下列 XML 的段落及 `theories/` 中三个模块和它们调用的定义，按定义展开检查正反例。未以作者的说明或试验结果作为依据。本次由独立智能体做静态译规审查，未执行证明或服务测试。新增的 `HFRelayScope` 复核见末节。

| 本地规范文件 | SHA-256 |
| --- | --- |
| `/tmp/fv-hf-rfcs/rfc9110.xml` | `09ec9ad4d1664623adcb298577e3fb9cd5c285f1bbe6b24d8c715b29f218e721` |
| `/tmp/fv-hf-rfcs/rfc9111.xml` | `c45ce3a24ebebfcb5de7a8f0b5a647112641211ef1c215f7e54d99d637b2c09c` |

**结论**　三个模块的局部推论均有定义依据。若作为完整的转发合规判据，`relay` 不通过，既可接受违规出站选项，也会拒绝合法的字段合并。206 的必要条件和 §4.4 的失效投影在下述范围内通过。表中“环境”指调用方须另证的事实，“策略”指模型选取的行为子集。

| 模块 | 规范义务 | 策略或环境 |
| --- | --- | --- |
| `HFRelayConflict` | 清除入站逐跳字段，转发时保留条件，不自行求值。有时钟时为缺 Date 的转发响应补上接收时间 | 策略保留字段行列表。环境提供中继角色、时钟和接收时刻 |
| `HFRelayPartial` | 单段和多段的描述信息不同，客户端须据实际响应识别各段 | 策略只读字节范围，观察清除后的中间态。环境关联入站和出站正文 |
| `HFCacheStatusDelivery` | 本缓存收到触发状态时使目标的全部变体失效，禁止由此跨源失效 | 策略只投影失效。环境保证事件、方法分类、URI 标识和验证凭据可信 |

## 条件请求与 Date

RFC 9110 XML 段落 `section-7.6.1-5`、`-9` 和 `section-13.2.1-2` 分别约束接收清除、发送选项和条件处理。非源站且不能为目标充当缓存的服务器不得自行求值，若继续转发则必须传递条件。`Spec.conn_options` 按列表取项并转小写，`HFFieldPolicyRoute.Removed` 同时过滤头和尾。`removed_first` 正确覆盖这一步。`relay` 只合取 `HFProxy.HopOk` 和 `HFProcessing.FwdKeeps`，没有绑定这一步、尾字段、角色或求值轨迹。`unblocked` 给出从 `FwdReq` 出发的一组充分前提，不能反向使用。

**漏约束**　考虑 PUT 带有 `Connection: If-Match` 和 `If-Match: "v"`。取输出等于输入，无其他逐跳选项，令 `px_own` 对小写 if-match 为真，`px_gen` 给出相同的一行值。此时 `Own`、`HopOk`、`FwdKeeps` 均成立。发送方却又将应传到能评价条件的服务器的字段声明为本跳控制项。即使输入已经违规，输出仍受 §7.6.1 的发送禁令约束。更直接地，取该节明举的 `Connection: Cache-Control`，配上同样的生成配置，也可通过 `relay`。

`requires_own` 正确地推出配置和值的必要条件。`Own` 对这五个条件名都只能走“列在出站 Connection”分支。因此在禁止把这些端到端条件名用作出站选项的前提下，模型内冲突转发无解，即使开启 `px_own` 也一样。该分类须明列，§7.6.1 没有逐名列出五个条件。`no_silent_drop` 只覆盖关闭配置的情况。规范没有由此指定唯一的本地错误码。

**过约束**　§5.3 允许在语义不变时顺序合并，§13.1.1 定义了实体标签列表。两行 `If-Match: "a"`、`If-Match: "b"` 合成一行 `If-Match: "a", "b"` 合法。`SameFields` 比较 `field_values` 的逐行列表，长度从二变一即失败。冲突中直接丢掉全部条件与这种合法合并应分开判断。`FwdKeeps` 对未知单位的 Range 允许丢弃，符合 §14.2 第 5 段，不能据此丢弃 If-Range。

**Date**　§6.6.1 第 8 段适用于有时钟的接收者。`MissingDate t false true` 已要求记录接收时间并在中间头部末尾追加合法日期。`dated` 另假定最终 Date 列表与中间态相同，所以 `receipt_date` 可推出唯一值。其他字段随后可以改变。若调用方用发送时刻代替接收时刻，或最后清除了 Date，定理不会自行发现前者或保证后者满足前提。已有但无效的 Date 属第 9 段的可选替换，不在本结论中。

## 清除元数据后的 206

RFC 9110 §15.3.7 第 3 段及 §§15.3.7.1–2 要求据响应判断范围。单段须在顶层给出 Content-Range。多段须有带 boundary 的 multipart/byteranges 类型，顶层禁止 Content-Range，每段各自给出范围。请求多个范围时，合法的多段封装也可能只含一段。

`HFReceive.Holds206` 的单段分支通过 `placed`、`Client206.client_part` 和 `Range.parse_content_range` 检查唯一字节范围及数据长度。多段分支要求顶层范围为空，并检查封装、非空分段和逐段位置。`needs_description` 只抽取必要条件。例如仅有 `Content-Type: multipart/byteranges; boundary=b` 且正文为空，满足 `envelope`，却无法满足 `MultiBody`。单段分支也未记录客户端是否实际检查 Content-Type 或判断还要不要再请求。

`lost_single` 在清除了顶层范围且无封装时成立。`lost_multipart` 在清除了类型且没有顶层范围时成立。例如，原有 `Content-Range: bytes 0-0/2` 和一字节正文，清除范围后即便请求恰为 `bytes=0-0`，也不能用请求补证。两条引理都以 `Removed` 的直接输出为观察点，没有约束原始响应状态和正文，也未量化后续重写。它们不能推出所有后续转发都失败、必须返回某个错误码或已满足 206 的其他生成义务。

## 状态到达与失效

RFC 9111 §4.4 第 2–6 段的触发点是本缓存收到对不安全方法（含安全性未知的方法）的 2xx 或 3xx 状态码。`HFMethod.classify` 将未登记的扩展方法视为不安全。`HFCacheRangeInvalidation.fires` 精确使用半开区间 [200, 400)。`chosen` 必选目标，可选其他同源 URI，允许来源不限于 Location 和 Content-Location。`invalidate` 对每个匹配项删除或标记，未匹配项在此次操作中不动。对其他独立原因导致的淘汰不作限制。

例如 PUT 的下游先取消，本缓存随后收到 302，最后正文中断。`project` 删除两个非状态事件后仍保留 302，`received_status` 保证末态中目标的每个幸存项均已标记。单独收到 103、400 或仅发生取消都不会触发这次失效。缓存没有收到状态时，不能仅凭源站已写入推导失效。`cancelled_write` 不要求轨迹一定含取消，故也适用于没有取消的情况。

以下三个反例限定了向实现推广的范围。

1. 实际 PUT 指向 A，复用连接时把键误配到 B。定理只能保护 `route k` 给出的 B。若状态根本漏记，空轨迹也满足 `run`。须另证交换键不混用、状态接收记录完整和注册表正确。
2. 槽中 `s_uri` 为 A 而 `identity` 为 B。对 A 的失效可让该槽原样保留。`coherent_after` 能保持已有的一致性，不能建立初始一致性。还要保证复用匹配与 URI 规范化一致。
3. 取 `valid := fun _ _ => True`，只要键匹配，`permission_to_use` 就能通过验证分支。重复标记同一槽也不会改变其值。因而 `cancelled_write` 只推出调用方给出的谓词成立，须另证成功验证发生于最近一次失效之后并对应本次输出。插入、重新验证和恢复可用均未纳入 `run`，不能把标记在投影中的持续性解释为永久禁用 URI。

## 追加复核：HFRelayScope

**两个原例在新增关系中均已解决。** 对前述 PUT，`retains` 排除了丢弃非空条件的分支。`HopOk` 若要求 `Own`，五个条件名均不属于 Transfer-Encoding 例外，故出站 Connection 必须列名，与 `conditions` 矛盾。`no_conflicting_option` 据此排除了原反例，无须假设关闭 `px_own`。

对两个实体标签，`grouping` 用 `JoinValues` 逐组消费非空连续行，按序用逗号和可选空白拼接。`preserved` 只对 If-Match、If-None-Match 开放合并，并要求 `etag_list` 成功且前后结果相等。`join_two_tags` 覆盖了原例中省略逗号后空格的合法写法。若交换两个不同标签的顺序，则拼接和解析结果都不满足条件。

**适用范围**　`exact_suffices` 在出站选项不含条件名时把旧关系映射到新关系。反向不成立。直接使用 `FwdReq` 或 `FwdKeeps` 的路径仍受原逐行相等限制。新关系专管五种条件，不能据此排除 `Connection: Cache-Control` 等其他端到端字段，也没有增加执行轨迹上的求值检查。

另查 §7.6.1 第 9–10 段的边界。即便没有同名字段，发送选项本身也受限制。初版允许入站为空、出站只有 `Connection: If-Match`。复核修订版（Git blob `e32c7947a26f2d72cd41da31dced39089c3996df`）时，`conditions` 已无条件禁止在出站选项中列出五个条件名，该例也被排除。
