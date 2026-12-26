# RFC 9110 附录 A 一致性核对

[scripts/hf-abnf.py](../scripts/hf-abnf.py) 离线读取 RFC 9110 的 XML，先按 [sources.sha256](../evidence/hf/sources.sha256) 校验原始文件，再比对正文和附录 A。路径可替换为本地固定版本的源文件。

```sh
python3 scripts/hf-abnf.py /tmp/fv-hf-rfcs/rfc9110.xml
python3 scripts/hf-abnf.py /tmp/fv-hf-rfcs/rfc9110.xml --map > /tmp/hf-abnf-map.tsv
python3 scripts/test_hf_abnf.py
```

## 覆盖范围

正文 75 个 `abnf9110` 代码块与附录 A 的 `abnf` 块均定义 **142 条**产生式。规则名称集合和每个规则的规范化语法树均一致。没有按名称跳过差异的例外清单。脚本拒绝重复定义、未知引用、未识别语法和附录中未展开的列表。

| 核对对象 | 数量 | 判定方式 |
| --- | ---: | --- |
| 允许空列表的 `#` | 22 | 首项连同后续逗号分隔部分整体可选 |
| 至少一项的 `1#` | 2 | range-set 和 acceptable-ranges 都要求首项 |
| 外部引用产生式 | 12 | 核对正文和附录的规则、来源与节号 |
| 直接用到的 ABNF 核心规则 | 6 | ALPHA、DIGIT、DQUOTE、HTAB、SP、VCHAR |

每一项的后继分隔符都是 OWS、逗号、OWS。分组保留在重复和选择的作用域内。附录中的 `http://`、`https://`、媒体范围等相邻字面量可按字符比对。默认字符串只有 ASCII 字母忽略大小写，`%s` 字符串与十六进制字节按精确字节比对。引号内的分号属于字面量。单次重复等同于元素本身，显式零下界等同于省略的下界。脚本不排序选择项，不把外部引用展开成未提供的文法。

## 与 Rocq 的关系

`--map` 为每条产生式列出正文段落及其所属节已经登记的 Rocq 声明。脚本调用 [hf-trace.py](../scripts/hf-trace.py) 核实声明存在。该映射按节定位证据，不断言任意一个节级声明单独实现该节中的所有产生式。

- [HFEndCompletion.expand_list](../theories/HFEndCompletion.v) 证明允许空列表时的展开与发送关系等价。[HFCoreAudit.list_sent](../theories/HFCoreAudit.v) 另查数量上下界。两个非空列表的首项限制分别见 [HFResponsePolicyRange.specifier 和 unit_advertisement](../theories/HFResponsePolicyRange.v)。
- [HFSyntax.send_recv](../theories/HFSyntax.v) 从发送关系推出接收关系。接收端对空项的容忍与附录的生成语法分开判断。
- 外部引用涉及 URI、语言标签、语言范围和邮箱。这里只确认引用一致，未展开外部标准，也没有声称证明每个 Rocq 解析器和 ABNF 语言逐字节等价。

[test_hf_abnf.py](../scripts/test_hf_abnf.py) 覆盖可选和非空列表、分组、字面量、引用、规则集合、错误语法与文件校验。另一次在内存中逐条给每个附录产生式的右侧加上一个字面量，142 次均报告对应产生式不一致。源 XML 保持不变。
