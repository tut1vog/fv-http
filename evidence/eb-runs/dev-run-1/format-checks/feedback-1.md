# 保管者的格式检查（草稿 1）

只列格式问题，不评论内容。共 30 个格式错误，都出在来源的两个字段上，原因是模板没有填好，不是你的错。另有一处登记要求。

## 1. `sources[].published`（15 处）

必须是日期，可以写到年、月或日（如 2022、2022-07 或 2022-07-07）。下面是各来源登记的发表日期，属于书目信息，请照填：

| 来源 | 标题 | published |
| --- | --- | --- |
| SRC-01 | T-Reqs: HTTP Request Smuggling with Differential Fuzzing | 2021-11 |
| SRC-02 | HTTP Request Smuggling in 2020 - New Variants, New Defenses and New Challenges | 2020-08 |
| SRC-03 | July 7th 2022 Security Releases | 2022-07-07 |
| SRC-04 | The HTTP Garden: Discovering Parsing Vulnerabilities in HTTP/1.1 Implementations by Differential Fuzzing of Request Streams | 2024-05-28 |
| SRC-05 | The Silent Danger in HTTP: Identifying HTTP Desync Vulnerabilities with Gray-box Testing | 2025-08 |
| SRC-06 | HTTP Request Synchronization Defeats Discrepancy Attacks | 2025-10-11 |
| SRC-07 | Browser-Powered Desync Attacks: A New Frontier in HTTP Request Smuggling | 2022-08-10 |
| SRC-08 | CVE-2022-32215 record | 2022-07-14 |
| SRC-09 | HTTP/1.1 must die: the desync endgame | 2025-08-06 |
| SRC-10 | September 23rd 2022 Security Releases | 2022-09-23 |
| SRC-11 | HTTP/2: The Sequel is Always Worse | 2021-08-05 |
| SRC-12 | HTTP Desync Attacks: Request Smuggling Reborn | 2019-08-07 |
| SRC-13 | HTTP Request Smuggling | 2005-06 |
| SRC-14 | Attacking Websites: Detecting and Preventing HTTP Request Smuggling Attacks | 2022 |
| SRC-15 | CRLF-Powered Desync Attacks: Beheading HTTP Streams | 2026-08-05 |

## 2. `sources[].family`（15 处）

不能为空，必须是 `raw.families` 中某一条的 `id`。`families` 每条的格式是 `{"id": "FAM-…", "basis": "为什么这些来源算同一家族"}`。哪些来源归为同一家族，由你按来源的作者、机构与相互依赖自己判断（契约中关于来源独立性的规定）；互不相关的来源各自一个家族。

## 3. 没有取得的来源

TEXT-14 对应的来源在本环境没有取得，存档里没有散列。分析程序靠来源编号识别这种来源，所以请把它的来源编号改为 `SRC-HINDAWI2022`，文本条目的 `source` 也随之改。文本编号可以不变。这只是登记要求，与编码内容无关。

其余部分没有格式错误。读过的文本与可读范围符合登记。`history` 一栏会在下一稿通过格式检查后给出计算值。
