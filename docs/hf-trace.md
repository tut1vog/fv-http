# HF 规范索引与跨版本核对

[验收标准](hf-goals.md)要求逐项复核语义。这里的数字统计来源位置，不能当成合规率。原有阶段报告仍保留各自的结论。

## 从原文定位到声明

[来源清单](../evidence/hf/inventory.tsv)覆盖 [RFC 7541](https://www.rfc-editor.org/rfc/rfc7541.txt)、[9110](https://www.rfc-editor.org/rfc/rfc9110.xml)、[9111](https://www.rfc-editor.org/rfc/rfc9111.xml)、[9112](https://www.rfc-editor.org/rfc/rfc9112.xml)、[9113](https://www.rfc-editor.org/rfc/rfc9113.xml)、[9114](https://www.rfc-editor.org/rfc/rfc9114.xml)、[9204](https://www.rfc-editor.org/rfc/rfc9204.xml) 和 [RFC Editor 勘误快照](https://www.rfc-editor.org/errata.json)。在独立实现实验中，这些原文和链接只供规约维护者及评价方使用。

- XML 锚点是父元素的 pn，井号后为其中直接子元素 bcp14 的序号，从 1 开始。7541 使用节号、原始文本行号和行内序号，换页符不另起一行。
- 76 个术语表用例单列。其余 1305 个关键词位置可能包含引文、多个义务或同一要求的重复。787 个节位置供复核语法、表格、无关键词的约束、示例和附录。节和关键词可以重叠。
- 36 条勘误中有 13 条 Verified、6 条 Held for Document Update、1 条 Reported、16 条 Rejected。保留被拒条目以备追溯，不能直接把建议改文当成协议要求。
- [公共声明映射](../evidence/hf/links.tsv)与[切换](../evidence/hf/switch-links.tsv)、[缓存](../evidence/hf/cache-links.tsv)、[HTTP/2](../evidence/hf/h2-links.tsv)、[HTTP/3](../evidence/hf/h3-links.tsv)分表一起验证。每个来源键只能出现一次，同一条目关联的多个声明置于同一行。运行检查可查看已关联和未关联的位置总数。位置可能对应已有旧报告，关联并不表示通过审查。
- [角色复核](hf-review.md)按来源键拆出参与者、条件、时序、错误作用域及例外。仍需独立核对拆分的充分性和外部依赖。漏标的规范用语或跨行的文本关键词可能逃过扫描。离线检查仅验证清单摘要、键唯一、类别一致和声明存在。声明含义及适用范围由独立审查核实。

### 按来源检查

`python3 scripts/hf-trace.py --report` 分列关键词、勘误和各节的映射数与总数。`--pending` 按原文顺序列出待复核位置。45 个单列位置包括出版信息、目录、作者、致谢、索引、历史和组织说明、纯要求用语说明及 7541 参考文献。分类仅适用于明列的节，不能隐藏其中的任何关键词或勘误。位置总计仍包括这 45 节。HF 回归要求全部 1305 个关键词与 36 个勘误均有声明映射，使用 `--require erratum --require keyword`。同时用 `--require section` 检查其余 742 节。这些检查不评价声明是否充分，也不免除逐节阅读。

[通用合规与勘误](hf-conformance.md)说明已核准更正及保留原规则的理由。各协议补充入口见 [HTTP/1.1](hf-h1-coverage.md)、[HTTP/2](hf-h2-envelope.md)、[HTTP/3](hf-h3-session.md) 和[缓存策略](hf-cache-policy.md)。

回归会把 2083 个已关联位置所指向的声明去重，生成 Rocq Check 指令并与当前编译产物核对。由此可以发现仅在注释里出现的名字或不可用的限定名。章节入口提供阅读线索，尤其是历史变更、术语和安全建议。它们可能引用多处约束的一个代表，不能充当每句语义已翻译的证明。

[章节补表](../evidence/hf/overview-links.tsv)包括通用设计约束、安全建议、登记和变更说明。[HTTP/1.1 请求流](hf-ingress.md)记录了逐节审查发现的 CONNECT 定界差异。[HTTP/2 见证](hf-h2-detail.md)从连接前言进入实际报文。检查发现的问题仍须保留，不能因该节已有链接而关闭。

### 复现

运行 `python3 scripts/hf-trace.py` 可离线检查。用以下命令比对原始快照。任一 RFC 或相关勘误记录变动都会导致比对失败。该命令还会重新生成 HPACK 的静态数据，与 HpackTables 逐字节比较，并从 RFC 9204 附录 A 提取 99 项静态表，与 QpackStatic 的索引、名称和值逐项比较。先审阅差异，再用同一命令加 `--write` 更新清单和[摘要](../evidence/hf/sources.sha256)，逐项检查旧映射有无偏移。勘误摘要取排序键后的单条 JSON 记录，其他 RFC 的勘误变化不影响本检查。

```sh
sources=$(mktemp -d)
for name in rfc7541.txt rfc9110.xml rfc9111.xml rfc9112.xml rfc9113.xml rfc9114.xml rfc9204.xml
do
  curl -fsSL "https://www.rfc-editor.org/rfc/$name" -o "$sources/$name"
done
curl -fsSL https://www.rfc-editor.org/errata.json -o "$sources/errata.json"
python3 scripts/hf-trace.py --sources "$sources"
```

## 已接入的语义与前提

### 消息语义

[字段与表示](hf-field-policy.md)、[请求与协商](hf-request-policy.md)、[条件、范围与响应](hf-response-policy.md)分别补充 RFC 9110 §§5–8、9–12 和 13–15。映射覆盖只定位对应声明。例如旧日期接口仅有年份，处理 50 年的临界值须使用 HFFieldPolicyDate.ReadDate 的完整时间输入。

### 缓存

[HFCacheStorage](../theories/HFCacheStorage.v) 按[请求 no-store](https://www.rfc-editor.org/rfc/rfc9111.html#section-5.2.1.5)、[响应 no-store](https://www.rfc-editor.org/rfc/rfc9111.html#section-5.2.2.5) 和 [must-understand](https://www.rfc-editor.org/rfc/rfc9111.html#section-5.2.2.3)区分如下行为。

1. 两类缓存都要逐份检查当前请求和新响应的所有片段。请求指令不追溯清除已经用于命中的旧条目。生效的响应指令还排除用该响应满足其他请求。
2. 禁止有意写入非易失介质。转发后仍在内存中的每一份副本都要尽快尽力移除。环境须完整列举副本、转发时刻和实际尝试，给出当时资源调度下何时可尽快尝试。没有尝试会违反约束，无法从义务推出物理擦除成功。
3. 发送端建议成对给出两个响应指令。接收端实现 must-understand 且理解并遵守对应状态的缓存规则时，通常忽略响应 no-store。偏离建议须有适用理由并理解后果。请求指令独立生效。普通选择连接到 Cache.may_store，额外选择由 disposition 表达。缓存准入、命中、内存及 I/O 事件尚待接成完整运行。

### 请求与转换

[HFWebTarget](../theories/HFWebTarget.v) 对照 [HTTP/2 §8.3.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.3.1)、[HTTP/3 §4.3.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.3.1) 和 [EID 7014](https://www.rfc-editor.org/errata/eid7014)。普通 HTTP(S) 路径使用 absolute-path 加可选查询，允许连续斜线，校验百分号编码。无路径且无查询时 OPTIONS 使用星号，其余普通方法使用斜线。经典 CONNECT 单独检查省略字段。未处理其他方案、扩展 CONNECT、缺省路径带查询的生成。

归一化函数由调用者根据 URI 方案提供，源服务器有自己的比较选择。HTTP/2 的目标选择、服务器遇到冲突时的建议、代理保留 Host 的许可和重新生成时的替换义务分开检查。HTTP/3 对必需授权信息的方案校验字段存在性、非空及双字段同值。translated_target 在不改变目标且目标自身无 authority 的前提下证明 HTTP/1.1 目标检查及有效 authority。输入是已解码的字段投影，仍须接上完整字段顺序、重复检查、压缩和消息运行。

### HTTP/3 关闭

[HFGoaway](../theories/HFGoaway.v) 对照 [§5.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-5.2)、[§7.2.6](https://www.rfc-editor.org/rfc/rfc9114.html#section-7.2.6) 和 [EID 7780](https://www.rfc-editor.org/errata/eid7780)。两个接收角色都检查控制流位置。客户端检查请求流编号，服务器接收推送编号。每个方向分别维护最新上界，允许相等或下降，达到上界即拒绝。收到后停止新请求或新推送承诺。显式取消建议适用于当时及后续到达的被拒绝项。输入已完成 QUIC 整数解码，尚须把这些判断接到帧流、传输取消和连接终止事件。

### 列表空项

[HFSyntax](../theories/HFSyntax.v) 区分[发送语法和接收语法](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.1)。recv_reads 在元素满足相应语法前提下忽略空项。实际实现仍要给出合理的资源上限。HF-VIII 的[独立复验](../experiments/hf-viii/review.md)覆盖一个尾空项，不能据此确定任意数量空项的接收策略。

[跨版本复核](hf-review-translation.md)记录响应尾部、CONNECT 阶段、星号目标、长度修复和端口检查的差异及修订。

原始 XML 比对另扫描 bcp14 之外的大写规范用词，包括内联元素后的文本。七份来源中的六份 XML 只发现 RFC 9111 两段对 no-store 义务的重复引语，位置是 §5.2.1.5 第 1 段和 §5.2.2.5 第 2 段。仅限该位置的这段引语可以略过，段落内实际义务仍逐项核对。这项检查无法发现没有大写关键词的义务。

## 跨层复核

- [H1 接收](hf-ingress-review.md)检查识别头部后的拒绝、等待与复用。
- [H2 会话](hf-h2-audit.md)核对 END_STREAM 前的并发计数、流状态和消息归属。
- [H3 会话](hf-h3-audit.md)核对 QPACK 阻塞、字段承载流和事务唯一性。
- [条件请求](hf-conditional-date.md)与[缓存验证](hf-cache-validate-date.md)核对相同日期输入在多处处理的结果。

[按角色复核](hf-review.md)另行检查来源键下的条件、行为与例外，并保留尚未覆盖的情况。
