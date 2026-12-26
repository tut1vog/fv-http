# HTTP 语义核心规则补充

[HFCoreCompletion.v](../theories/HFCoreCompletion.v) 在 [9110-core.tsv](../evidence/hf/review/9110-core.tsv) 的十个位置补充接收、发送与依赖边界。

## 输入与分帧

`fits` 在运行解析器前检查最多上限加一个列表构造子。`defensive_bound` 还要求规范允许拒绝超长输入。证明没有绕过某个元素强制规定的错误处理。`split_bound` 对任意引号及转义状态证明切分后各段长度与段数之和等于输入长度加一。`budgeted_members` 将总字节上限与空槽预算分别检查。物理内存、时延与具体执行器仍需另行验证。

`major_syntax` 将主版本对应到响应头、HTTP/2 帧或 HTTP/3 帧的实际读取入口，并证明兼容次版本不会改变入口。它只选择分帧层，完整消息有效性另查。`both_directions` 说明 HTTP 代理和 HTTP 网关的双向转发共同满足哪些逐跳和分帧条件。网关与非 HTTP 后端之间的行为不在这里定义。

`chunk_content` 使用 RFC 9112 的分块解码证明抽象消息内容排除了块大小、分隔和尾部。其他传输编码仍由既有传输解码关系处理。`stream_data` 和 `quic_data` 只将已提取的 DATA 内容拼入正文。普通错误响应和 205 的零长度内容分类分别由 `ordinary_error`、`empty_reset` 核对。

## 引用与身份

整值 URI 字段 Location、Content-Location 和 Referer 根据实际名称分派。只有 Location 允许片段。扩展字段需给出内部引用及其片段许可，`extension_occurrence` 依赖扩展提取器覆盖实际出现项。这项外部义务仍未普遍解决。

RFC 9110 §4.3.4 在这一版引用 [RFC 6125 §6](https://www.rfc-editor.org/rfc/rfc6125.html#section-6)。`verified_host` 和 `verified_address` 是对常规验证路径的条件证明。输入证书已解析，DNS 名已按 IDNA 处理成 ASCII 标签，SAN 类型已区分。这里选择大小写无关的精确匹配，或仅允许完整最左标签的单层通配。IP 地址只按二进制精确比较。证书链、信任锚、证书有效性、域名规范化和通配许可由外部验证器负责。这里没有实现完整的 PKIX 验证。

## gzip

[DEFLATE 的长度和距离](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.5) 约束 `expand` 中的回溯复制。复制逐字节进行，允许引用同一次复制刚生成的字节。`overlapping` 给出距离一的实例。输入符号来自外部块解码器，未验证位流和 Huffman 码表的转换。

[gzip 成员](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1) 的模型检查标识、压缩方法、解码后的 CRC32 和低 32 位长度，允许连续多个成员。`crc32` 使用[附录中的反射多项式](https://www.rfc-editor.org/rfc/rfc1952.html#section-8)，并计算常用测试串的校验值。成员头剩余字段和压缩块边界由外部读取器提供。`gzip_checked` 要求外部格式关系满足该契约，尚未证明任意具体 gzip 解码器与之等价。
