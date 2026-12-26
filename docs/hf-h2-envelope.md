# HF-M1-H2 帧、关闭与 TLS 接口

[新增来源映射](../evidence/hf/h2-envelope-links.tsv)包含 69 个关键词位置和一条待更新勘误。与[消息及 SETTINGS](hf-h2.md)、[流状态与错误](hf-h2-state.md)和公共表合看，RFC 9113 全部 302 个非术语关键词位置、两条索引勘误均有声明入口。有无关键词不能决定义务是否存在，实际语义仍需审查。此批三个 Rocq 模块含 47 条证明与示例。

## 二进制输入

[HFH2Envelope](../theories/HFH2Envelope.v) 按 [RFC 9113 §4](https://www.rfc-editor.org/rfc/rfc9113.html#section-4) 处理通用帧头。extract 在输入不足时保留 Incomplete，在成功时返回帧头、载荷和剩余字节。extracted 证明精确消费九字节帧头及声明长度。发送时保留位及未使用标志必须为零，接收时仅保留类型已定义的标志，流号按 31 位读取。有效上限取自接收方通告值。check 检查流号适用性、固定长度、最小长度和最大帧长度，区分连接与流上的 FRAME_SIZE_ERROR。遇到多个错误时，这里提供一种判定次序。

to_block 把通用帧还原为字段块、DATA、续帧或其他控制帧，剥去 HEADERS 的可选填充及五字节优先级，剥去 PUSH_PROMISE 的填充和承诺编号。padding_sent 保留零填充发送要求，接收端可选择是否核验实际填充值。decoded_wire 将帧解析结果送入连接级压缩状态。split_wire 验证一个带 END_STREAM 的 HEADERS 后仍有 CONTINUATION 的完整二进制例子。控制载荷仍需额外调用相应处理器。未知类型在未协商扩展时丢弃，但不能打断字段块。关联流及承诺编号还要通过 promise_id、HFH2Push 与流状态机。

## PING、GOAWAY 与错误码

[HFH2EnvelopeSignals](../theories/HFH2EnvelopeSignals.v) 实现 [§6.7](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.7) 的八字节 PING 回送以及 [§6.8](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.8) 的 GOAWAY 边界。两者仅允许连接流号零。非确认 PING 必须回送相同载荷并置 ACK，确认 PING 不再引发响应。接收 GOAWAY 后不能再开流。新通告的最后流号不得上升，等于该编号的流仍可能已处理。优雅关闭通常先发送 NO_ERROR 和最大编号，允许至少一个往返时间后再更新界限。未发通告即关闭时按最大编号处理。超界流仍需维护压缩表及连接流量账。调试字节没有协议语义，持久化时要保护其访问。错误表覆盖 [§7](https://www.rfc-editor.org/rfc/rfc9113.html#section-7) 的 14 个值，未支持的错误码可保留未知或按 INTERNAL_ERROR 处理。

## 建连与外部依赖

[HFH2EnvelopeTLS](../theories/HFH2EnvelopeTLS.v) 连接 [§9](https://www.rfc-editor.org/rfc/rfc9113.html#section-9) 的部署约束。对同一主机和端口，通常避免重复相同配置的连接。替换旧连接、不同 SNI 或不同客户端证书是不同情形。直连或隧道内复用要求对应源站权威性，明文需相同解析地址，HTTPS 必须通过与为新主机单独建连相同的证书检查。配置代理的连接标识单独约束。

TLS 版本至少为 1.2。支持 SNI，域名目标在没有其他主机指示机制时要发送 SNI。TLS 1.2 接口记录禁用压缩与常规重协商、前言前保护凭据的特例、密钥交换能力、必备套件与 P-256 支持。只因协商了不在禁用表的套件，不能报 INADEQUATE_SECURITY。TLS 1.3 不允许握手后请求客户端证书。早期请求要求满足 [RFC 8470](https://www.rfc-editor.org/rfc/rfc8470.html)，并假定使用初始 SETTINGS。证书验证、主机解析、TLS 能力证明、时钟、早期数据许可及偏离推荐的理由由外部平台提供。这里没有对 TLS 自身的实现作证明。

[附录 A](https://www.rfc-editor.org/rfc/rfc9113.html#appendix-A) 的 276 个名称按 [IANA TLS Cipher Suites 注册表](https://www.iana.org/assignments/tls-parameters/tls-parameters.xhtml#tls-parameters-4) 精确匹配到编号，合并为 24 个闭区间。复核所用 CSV 的 SHA-256 为 `949ed87e901bb77314a96ad5a7b78c0b4b38ec56d16425efa2057a2efbd1570f`。在仓库根目录按以下命令比较编号集合。注册表变动时应核对来源。

```sh
work=$(mktemp -d)
curl -fsSL https://www.rfc-editor.org/rfc/rfc9113.xml -o "$work/rfc9113.xml"
curl -fsSL https://www.iana.org/assignments/tls-parameters/tls-parameters-4.csv -o "$work/suites.csv"
python3 - "$work" <<'PY'
import csv, re, sys, xml.etree.ElementTree as ET
from pathlib import Path
root = Path(sys.argv[1])
names = {i.text.strip() for i in ET.parse(root / 'rfc9113.xml').iter('li')
         if i.get('pn', '').startswith('section-appendix.a-2.')}
with (root / 'suites.csv').open() as table:
    ids = {r['Description']: int(r['Value'].replace(',', '').replace('0x', ''), 16)
           for r in csv.DictReader(table) if r['Description'] in names}
source = Path('theories/HFH2EnvelopeTLS.v').read_text()
section = source.split('Definition appendix_a')[1].split('Definition prohibited')[0]
ranges = re.findall(r'\((\d+),(\d+)\)', section)
assert names == set(ids) and len(names) == 276
assert {i for a,b in ranges for i in range(int(a), int(b)+1)} == set(ids.values())
PY
```

[EID 9175](https://www.rfc-editor.org/errata/eid9175) 保留为待更新说明。HFTranslateTarget.path_for 按服务器级 OPTIONS 才生成星号，保留存在但为空的查询分隔符。HFWebTarget.pathless 仅用于无路径且无查询。两者的前提需要在生成与转换路径中分别核对。

后续需要对原始双向字节流、HPACK、SETTINGS、流状态和消息处置进行统一运行验证。各角色可以单独配置的选择及错误上升规则仍须保留。没有逐项独立审查及实现验证前不能关闭 HF-M1-H2。
