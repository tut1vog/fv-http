# HF-VIII 代理独立切片

仅查阅指定 theories 目录内的 .v 声明。proxy.py 不导入库。输入为完整 bytes，输出为同一连接中一个请求或一组响应的转发字节和未消费后缀。以下为实现取舍，不能当作规约额外要求。

## 声明与实现

- Grammar.v 的 token、field_line_rest、origin_form、absolute_form、pchar、query、chunk_size、chunk_ext 与 Spec.v 的 Head、Fields、Req、host_ok、conn_options、Body、ReqBody、Chunked 给出字节语法、切分与去分块依据。字段去两端 SP 和 HTAB，按小写名比较，保留其他字段的顺序和重复值。
- Proxy.v 的 host_rewrite、mf_applies、mf_step 和 LastHop.v 的 origin_target 决定直连转换。绝对目标以自身 authority 替换 Host，空路径补 /，保留查询串。本切片三种方法不触发 Max-Forwards 递减。
- HFProxy.v 的 FwdReq、FwdResp、HopOk、HopAuth、ViaOk、TrailersOk、FwdAll 约束转发，HFVia.v 的 ViaMember 给出本跳成员。结合 H1Ser.v 的 hop、via_value、fwd_fields、ser_field、ser 和 RSer.v 的 rfwd_fields、no_cl、rser，去逐跳字段，原 Via 未被 Connection 指名时保留，另加 Via:1.1 hf-proxy。去掉尾字段，保留解码后的主体，非空请求与普通响应重算长度，空请求省略长度。
- Response.v 的 statusline_exec、no_body、RBody、interim 决定消费边界。relay 处理所有临时响应直到一个最终响应。1xx 和 204 丢弃长度，HEAD 和 304 可保留原长度值，均不消费主体。101 不属于 interim，本实现拒绝切换。

## 参数、缺口与边界

- Profile、RProfile 和 proxy 需调用方定参。选严格 CRLF、单 SP 起始行、无前导空行或折行、仅 HTTP/1.1、仅 GET/HEAD/POST、状态码 100–599 中排除 101。拒绝任何重复或列表长度、长度与传输编码共存、非单项 chunked，即便无主体也先做这些检查。分块扩展按 Grammar.v 的 BWS、chunk_ext_val、quoted_string、qdtext 和 quoted_pair 扫描，支持无值、token 值和引号值，忽略已验证的扩展内容。引号中的分号和等号为数据，反斜杠转义后一个允许的字节。只检查尾字段通用语法，丢弃尾字段，普通 Trailer 声明按字段过滤规则处理。
- 仅明文 http 或以 / 起始的目标。Host 必须恰有一个且非空，普通主机仅字母数字点横杠，端口选 1–65535，未验证实际可路由性。排除 IP 字面量方括号、用户信息和更宽的 reg-name。绝对形式允许 Host 不同。Connection 指名 Host 时按 fq_host 重建绝对形式的 Host，原始路径形式则拒绝，因为 fq_host_gone 的结果与下一跳 host_ok 不兼容。
- 代理名自定为 hf-proxy，假设目标不是本机，无时钟，不转换内容，不主动请求 100，不合并 Via，不生成额外字段。HopAuth 允许多种处理，选择去请求代理凭证和响应代理认证字段。未校验旧 Via 内部语法，也未检查回环。无额外字段屏蔽。Connection 只接受 token 列表并忽略空项。
- API 没有 EOF 标志，普通响应缺少长度和传输编码时按 RB_eof 消费所有剩余字节，调用方必须确认 EOF。relay 要求完整最终响应，不能单独返回临时响应。没有实现 HFProxyRun.v 的 PStep、PRun、PDuty 等双连接时序、持久性和关闭状态、Expect 协商、提前最终响应、升级或隧道。没有实际网络、寻址、缓存、认证、本地错误响应或字段专属语义检查。合法性仅限上述子集，未证明与规约等价。
- 统一 ValueError，不区分截断、非法和不支持，未提供容量或超时策略，超长十进制数受 Python 整数转换限制。自测用 python3 -B 内联运行，8 个成功和 9 个拒绝样例通过，覆盖直连改写、逐跳删除、Via、分块及尾字段、长度与后缀、100 和 103 串联、HEAD、204、304、EOF、截断、重复 Host、冲突长度、异常字段、百分号编码及 101。未做穷举或跨实现验证。
- 扩展解析补测通过。分别检查单个原始字节和反斜杠后单个字节的全部 256 种取值，共 512 例，另测 11 个非法结构及请求、响应各一次完整转发，覆盖引号内分号、等号、转义引号、转义反斜杠、空串、末块扩展及剩余后缀。
- Transfer-Encoding 接收修正依据 Bytes.v 的 split_list、Spec.v 的 field_values、list_elems、Body 的 B_chunked 构造子、Response.v 的 RBody 和 H1Ser.v 的 te_plain。此前错误地要求整行恰为 chunked。现逐行取列表成员，去 SP、HTAB 和空项后要求仅有一个裸 chunked，大小写不限。此子集不接受任何引号，因此可直接按逗号切分。全空列表、重复编码、带参数编码、与长度并存仍拒绝。双向共 28 个补测通过，含首尾及连续空项、跨字段行空项和非法组合。
