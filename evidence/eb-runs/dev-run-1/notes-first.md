# 第一份编码（eb-method/1.1，DEVELOPMENT）的逐条说明

编码者 P-EB（Claude，Opus 5.5），2026-12-23。标签暴露：EXPOSED。只用 materials.json 的可读范围。本文件与编码内容一起保密，直到双方承诺公布。

## EU-08（首个审查单元）

依据：Klein 2020 全文；Kettle 2022 的 Varnish、Apache、Server-side（含其下的 Matching timeouts 小节）、MITM-powered 四节。

1. **原文与 EVAL 摘录的信息差异。** 原文多出三类内容：
   - Klein 2020 变体 2 用「I noticed」报告 Abyss 的读法，是作者的观察，不只是断言（FCT-231、FCT-232 改为 OBSERVED）。
   - Klein 2020 的例子说了读方取走什么（FCT-08k1），但前提是「assuming Squid acts as a caching reverse proxy」（FCT-08k0）。
   - Kettle 2022 对 Apache 有两次实际做成的攻击：提高超时后「discovered that the same technique works」（FCT-08a1），以及 ALB 之后「successful after 66 hours」（FCT-08s1）。
   摘录没有收这三类内容，但它们都没有说读方取走了什么，或者只在假定部署下说。
2. **观察与概括、推断。**
   - 观察：FCT-231、FCT-232（Abyss 的读法）；FCT-08a1、FCT-08s1、FCT-08m1（Apache 上的攻击成功）。
   - 对具名组件的断言：FCT-073a 至 FCT-073c、FCT-08v1（Varnish）。
   - 概括：FCT-075（前端流式转发的条件）。
   - 假定部署下的将来时：FCT-08k0、FCT-08k1。
3. **原主张的量词有没有独立证据。** 原来的肯定结论是「具名组件上会发生」。可读范围内没有一次执行同时报告实际发生，并说出读方取走什么。
4. **对两个目标分别重新应用 RQ-26。**
   - Q-CROSS：维持未决。断言、示意、假定部署与「攻击成功」都不满足。按 eb-method/1.1，Kettle 2022 只读了章节，主要原因写 NOT_READ，次要原因 SRC_HYPOTHETICAL、SEM_TERM。
   - Q-END：维持未决，原因 CON_ABANDONED（Varnish 中途放弃）；Klein 2020 的例子只是假定部署，列为次要原因。
5. **新增信息是否改变充分性判断。** 不改变。前提仍只有 Varnish 读了半个请求、保留连接（FCT-073a、FCT-073b），恢复读取之前是否丢弃剩余内容仍然没有陈述（FCT-U08）。Klein 2020 观察到的 Abyss 恰好是丢弃的一种，支持编码中的反例「discards」，不支持任何一方的充分性主张。

原因：UNDETERMINED。来源只说读了半个请求仍保留连接，没有说这偏离规范。
场景：SINGLE_VERSION；COMPOSITION（服务器侧需要流式转发的前端，FCT-075）。

我在编码之前写过的两点观察（Klein 2020 变体 2 丢弃剩余内容；Kettle 2022 对 Varnish 只有断言、对 Apache 只说攻击成功），与上面的结论一致。它们登记在 materials.json 的 exposures，是编码前的接触。

## 主样本的其余条目（EB43）

| 条目 | 可读覆盖 | 第二轮（EB-II-B） | 本轮 | 变化的来源 |
| --- | --- | --- | --- | --- |
| EU-39 | 部分 | 两个目标都确定 | 两个都未决，NOT_READ | 依据出自 Kettle 2021，被安全检查拦下；读到的 Kettle 2025 一节只有死锁（CON_EXPECTED） |
| EU-06 | 部分 | 两个目标都确定 | 两个都确定 | 不变；摘录改为事实，提前响应登记为前提 |
| EU-19 | 无 | 两个目标都确定 | 两个都未决，NOT_READ | 两个报告位置都在 Kettle 2021 |
| EU-28 | 无 | 域外（D1-BOUNDARY） | 域内，未决，NOT_READ | 没有可读的陈述说明限制适用，按指南不能移出 |
| EU-02 | 部分 | 未决，SEM_TERM | 未决，NOT_READ（次要 SEM_TERM、CON_EXPECTED） | 术语定义出自没有读的 Kettle 2019 |
| EU-35 | 全部 | 未决 | 未决；Q-END 的主要原因 NOT_READ，次要 SRC_SILENT、SEM_TERM | 来源只读了相关的节 |
| EU-43 | 全部 | 未决 | 未决；Q-CROSS 的主要原因由 SRC_HYPOTHETICAL 改为 NOT_READ | 来源只读了相关的节 |
| EU-37 | 全部 | 未决 | 未决；Q-END 的主要原因由 SRC_SILENT 改为 NOT_READ | 来源只读了相关的节 |
| EU-38 | 全部 | 域外 | 域外（D1-CONNECTION） | 补登记理由与依据 |
| EU-53 | 全部 | 域外 | 域外（D1-BOUNDARY、D1-EFFECT） | 补登记理由与依据 |
| EU-41 | 无 | 未决 | 未决，NOT_READ | 唯一的报告位置没有读 |

**EU-06。** Kettle 2025 的 Breaking the 0.CL deadlock 一节对一个目标网站作了测试：IIS 在 /con 上不等内容就响应并保持连接（FCT-06x1），随后把第二个请求的开头当作第一个请求的内容（FCT-095a），并列出了后端连接上的报文。两个肯定结论保留。第二轮的反例「deadlock」不满足新登记的前提 FCT-06x1，所以两个不充分主张的反例换成「quiet」：提前响应之后写方没有再送出字节。主张仍是不充分，论证改为「只差写方随后是否在同一连接上送出请求」。

**EU-39。** 第二轮的两个确定结论和两个不充分主张（SUF-39c、SUF-39e）都依据 Kettle 2021 的 Tunnel Vision 一节。本轮该来源被拦下，不能引用，结论改为未决，主张撤回：没有确定的结论可以针对。修订记录（was）要求保留依据，依据不可读，所以不写 was，在这里列出。

**EU-19。** 同上，两个报告位置都在 Kettle 2021。两个确定结论与两个不充分主张（SUF-19c、SUF-19e）都不再成立，条件解释 CND-19 也随之去掉。

**EU-28。** 第二轮依据 EVAL 摘录判为域外。指南只允许依据登记的限制和至少一条陈述移出研究域；本轮没有可读的陈述，所以留在域内，原因不明。域内分母因此多 1，这是材料条件造成的。

## 对照（EB44）

| 条目 | 可读覆盖 | 本轮 |
| --- | --- | --- |
| EU-c49 | 部分 | 未决；主要原因由 SRC_INDISTINGUISHABLE 改为 NOT_READ（Kettle 2021 没有读） |
| EU-c50 | 全部 | 未决；主要原因由 SRC_SILENT 改为 NOT_READ（来源只读了相关的节） |
| EU-c51 | 全部 | 未决；SEM_TERM 与 SEM_DIRECTION 不变；原因 DEVIATION |
| EU-c52 | 全部 | 未决；NOT_READ 不变，补次要原因 SRC_SILENT |

## 范围之外意外看到的内容

为了确定一节在哪里结束，我打印过几处相邻的内容：

- Kettle 2025 的 Moving beyond 400 Bad Request、Bypassing response header removal、An unplanned collaboration 三节的开头；
- Node.js 2022 年 7 月公告中 CVE-2022-32212 一节的开头。

这些内容都不在可读范围内，按没有读过处理，没有用于任何事实、结论或原因。其中 Moving beyond 400 Bad Request 与 EU-06 有关；EU-06 的结论只依据 Breaking the 0.CL deadlock 一节。
