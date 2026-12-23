# 第二编码者登记（P-ENB）

## EB46 环境准备（2026-12-23 06:1x UTC，开始阅读存档文本之前）

**隔离方式。** 这里的隔离靠规则约束，不是技术隔离。本会话的文件系统能读到整个共享文件夹 `/mnt/project-files/`，会话的 GitHub 权限可以访问项目的三个仓库，项目工具可以读项目聊天、其他线程与产物列表，网络可以访问白名单中的主机（含若干材料原始出处的主机，如 portswigger.net、arxiv.org、www.usenix.org、swsprec.com、i.blackhat.com）。这些都没有被技术手段关闭，我按协调者转达的用户要求不去使用。

**能访问什么。** 见上：共享文件夹全部内容、三个代码仓库、项目聊天/线程/产物、受限网络。

**实际访问了什么（到写本节为止）。**
- `/mnt/project-files/eb-coder-b/` 中：README.md、commit.py、package-1.json、readable.json、template.json、spec/eb-coding-guide.md、spec/contract.json、spec/evidence-schema.json，以及该目录的文件列表（`ls -laR`）。尚未打开 texts/ 下的任何文本。
- 没有读共享文件夹的其他目录，没有解开 `eb-sealed.tar.enc`，没有克隆或打开仓库、PR、issue，没有读项目聊天、其他线程、线程列表、产物列表或记忆，没有联网。

**意外看到的内容（如实登记）。** 会话开始时系统给出的上下文里含有共享文件夹的文件名清单（只有路径与大小，没有内容），其中可见 `eb-texts/`（各文本的 .raw/.txt 存档名，如 treqs、klein、hd、top、k2019、k2021、k2022、k2025、cve、n07、n09、wf、crlf、g）、`eb-sealed.tar.enc`、`td-*`、`lr/`、`iv/`、`notes/pc*`、`jd-c-unmerged/`、`blog-material/h2-idle-data-defect.md` 等目录与文件名，以及项目指令（关于形式化证明与 PR 流程）。我没有打开其中任何文件。文件名本身不含编码结果、标签或统计。另：`eb-texts/` 中有一个 `wf` 与 `crlf`、`g` 文本，不在本包的十份文本之内，我不知道它们是什么，也没有去看。

**模型与版本。** 会话开始时环境说明我是 Claude Opus 5.6（`claude-opus-5-6`，知识截止 2026 年 10 月）；写完本节初稿后，系统消息改称当前模型为 Claude Opus 5.5（`claude-opus-5-5`，知识截止 2026 年 6 月），可能是会话中途切换了模型。以后者为准登记；后续若再变化，在此补记。在 Claude Code 远程容器中运行，作为项目线程会话。

**此前是否接触过这批材料的标签或结论。**
- 本项目对这批材料的已有标签、编码、统计或评审意见：在本会话中没有见过。本会话之外没有记忆（项目记忆关闭，本会话也没有读取任何记忆）。
- 但这十份来源都是公开材料，发表时间早于我的训练截止，我的训练数据很可能包含它们的原文或转述，也可能包含他人对这些漏洞的归类与讨论。因此对材料本身的接触登记为 `POSSIBLE`。我无法排除训练中见过本项目（若其公开）对这些材料的结论，但没有具体回忆。综合登记为 `POSSIBLE`。
- 编码时只依据存档文本的可读范围，不使用记忆中的内容。

## 阅读记录

（EB47 阅读，2026-12-23。用 grep 定位标题，再用 sed 读出行区间。）

- **TEXT-01**：读 5.2.2、5.2.3、5.3.1、5.3.2、5.3.3（第 955–1300 行附近）。pdftotext 双栏排版使章节交错，读这些行时也看到了范围外的内容：5.2.1 末尾「Mangled Method」一段、5.3 引言（Stage 3 的测试方法、Listing 12–14）、5.3.4「Reasoning about Discrepancies」的开头与「Header Mutations / Body Mutations」两段，以及表 7、表 8、图 3–5 的标签。这些按没有读过处理，不用于切分。另：5.3.3 的接续句「ATS ignored the message body part that follows the last chunk ... did not leave that part in the connection」排在图 5 之后，我按其上下文判断属于 5.3.3。
- **TEXT-02**：全文可读，已读全文。
- **TEXT-03**：只读 CVE-2022-32215 节（第 30–37 行）。定位时 grep 输出了其他各节的标题行（CVE-2022-32213、32214、32212、32223、32222、2097、2274 的标题），没有读其正文。
- **TEXT-04**：读 6.4（第 1083–1100 行附近）。读出的行区间里也有 6.2 末尾的列表片段、6.3「Field Line Parsing Attacks」开头、6.5 标题与第一句、图 8 标题，以及「Field Value Parsing Attacks」标题（按排版判断是 6.4 的标题）。范围外部分不用。
- **TEXT-05**：读 5.2.4、5.2.5、5.3.2、5.3.4。范围外内容没有读到正文，只看到 grep 列出的节号。
- **TEXT-06**：读 6.3.1（第 1503–1532 行）。该区间夹有一段「Security」（按排版属于另一节，不在范围内）。不用。
- **TEXT-07**：读 Detecting connection-locked CL.TE、Detect、Varnish、Apache、Server-side（含其下的 Matching timeouts）、MITM-powered。范围外看到的：定位时的 grep 输出了页面导航与开头若干短行（含 First-request validation / First-request routing 的示例行）；第 114–132 行的摘要与 Outline；第 196–300 行里的 CL.0 browser-compatible desync、H2.0 on amazon.com、Client-side desync、Methodology、Confirm 开头；第 440–520 行里上一节攻击脚本的末尾、Pause-based desync 引言、Conclusion / Further research 开头。范围外内容不用于切分。
- **TEXT-08**：读 containers.cna.descriptions（第 20–25 行）。也看到了 cna.providerMetadata、affected 开头，以及第 160–175 行的 references 末尾与一处 problemTypes（CWE-444）。不用。
- **TEXT-09**：读 The 0.CL deadlock、Breaking the 0.CL deadlock（含 Moving beyond 400 Bad Request）、Converting 0.CL into CL.0 with a double-desync、The Expect complexity bomb、0.CL desync via vanilla Expect - T-Mobile。范围外看到的：定位用的 grep 列出了全文的短行与标题（如 Mitigations that hide but don't fix、Hacking 20 million websites by accident、Detecting parser discrepancies、Exploiting H-V on IIS behind ALB、Bypassing response header removal 等标题与一些示例头部行）；第 475–530 行里还读到了 0.CL desync via obfuscated Expect - Gitlab 与 CL.0 desync via vanilla Expect - Netlify CDN 两节的大部分。不用于切分。
- **TEXT-10**：读两节（第 27–43 行）。定位时 grep 输出了其他各节标题行。

在阅读中没有见到本项目对这批材料的已有标签、编码、统计或评审意见。

## EB47 切分

`out/segmentation.json`：28 个现象，覆盖 package-1.json 的全部 28 个位置，没有用位置清单以外的位置。切分原则：同一系统、同一机制的多处报告合为一个现象；写方、读方或连接处理不同（包括同一机制落在不同系统上）分为不同现象。随机数在 `out/nonce-1`。

切分承诺摘要（eb-commit/2）：`e0de24c55cd529705d4709f86f66c6099d1b4e924d1d2192953b67f3f2b78a45`（同见 `out/commit-1.txt`）。公布后不修改 segmentation.json 与 nonce-1。

## EB48 开始前的补记（2026-12-23）

- 保管者说明：TEXT-09 的「Moving beyond 400 Bad Request」与「Breaking the 0.CL deadlock」同级，不在可读范围内。EB47 切分时我把它当作「Breaking」的下级小节读了（第 313–326 行）。它的内容按没有读过处理，EB48 编码不引用。切分承诺已公布，不改。
- 同理，`package-2.json` 的 ITEM-02 列出了 TEXT-09「0.CL desync via obfuscated Expect - Gitlab」，它不在我的可读范围内。EB47 时我意外读到了这一节的大部分（已登记），编码不引用，按 NOT_READ 处理。
- 已读 `package-2.json`（条目、位置与摘录）、更新后的 `readable.json` 与 `template.json`。摘录只用于定位。
- 编码规则的一个统一选择：可读的文本大多只开放部分章节，每个条目都至少有一个来源没有读完，所以凡是未决，主要原因都写 `NOT_READ`，看得出的具体原因（推测、类别名称、中途放弃、量词不足等）列为次要原因（指南第 6 节）。
- 编码时用 grep 核对引文字符，输出里意外出现了范围外的行：TEXT-04 第 869–886 行（6.1/6.2 中关于 Content-Length 前导 0 的几句）与 TEXT-05 第 152、1779 行。不用。

## EB48 草稿

- `out/drafts/second-draft-1.json`：16 个条目各一个现象、一个单元（SYSTEM 级）；41 条报告、20 个系统、101 条事实。引文全部按空白归一后与存档文本逐字核对过。只有 ITEM-02 的 Q-CROSS 给出确定结论，其余未决。没有作充分性主张或条件解释。
- 本机自查：字段与取值按 evidence-schema.json 核对，`family` 沿用模板的 null。
- 草稿 2（`out/drafts/second-draft-2.json`）按 `feedback-1.md` 修改：填入保管者给出的 `published`；新增 8 个家族（PortSwigger、Node.js 公告与 CVE 记录、Klein、其余各自一个）；SRC-14 改名为 `SRC-HINDAWI2022`。另外，登记的发表日期显示 SRC-15 晚于我的知识截止（2026-06），所以把我对 SRC-15 的接触改为 `ATTESTED_NONE`。编码内容没有改动。
- 草稿 3（`out/drafts/second-draft-3.json`）按 `feedback-2.md` 修改：EU-05 的 FCT-039、FCT-041 与 EU-13 的 FCT-073、FCT-077（都是只以条件句或假设场景陈述的跨界取走）列入 `background`，不作结论依据，结论不变；PHN-09–11 的 `key.legs` 写明各自的位置以便区分；`lifecycle.history` 照保管者给的三步写法填写；`history` 填入保管者给出的计算值。说明：`lifecycle` 中的 REVIEWED 是保管者要求的格式路径，我不知道它的具体含义；就我所知，我的编码没有经过任何复核。`lifecycle` 不计入承诺。
- 草稿 4（`out/drafts/second-draft-4.json`）按 `feedback-3.md` 修改：补登三个单元共 5 个目标的原因记录（EU-02 的 Q-CROSS 补登“有结论但前提不足”的原因；EU-12、EU-15 原有原因但没有指出依据，补上依据事实）。结论值没有变。
- 草稿 5（`out/drafts/second-draft-5.json`）按 `feedback-4.md`：EU-12、EU-15 是域外单元，四个目标的 `reason` 改回 null。保管者说明改后无格式错误、history 不需重算，因此以它为终稿 `out/second.json`（与草稿 5 逐字节相同）。

## EB48 承诺

编码承诺摘要（eb-commit/2）：`1650f5c02baa7d08ff3c23d29e2f93bf2cfd4443198abfbffd12c30ebaedb437`（同见 `out/commit-2.txt`），随机数在 `out/nonce-2`。此后不修改 second.json；发现错误另写 `out/corrections.md`。
