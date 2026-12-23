import json
P={
"schema":"eb-protocol/2","date":"2026-12-23",
"status":"EB-II-B 的复核规范，按 EB-F10–F14 修订，待复审。契约没有冻结；第二份编码没有开始",
"certainty":{   # EB21
 "DIRECT":{"what":"直接陈述：来源对一个具体的系统、组件或执行这样说","ground":["OBSERVED","DECLARED"]},
 "GENERALISED":{"what":"概括：来源对一类组件、多个系统或通常的情形这样说","ground":["OBSERVED","GENERAL"]},
 "CONJECTURE":{"what":"推测：来源自己标明没有确认","ground":["NONE"]},
 "INFERENCE":{"what":"推断：编码者由登记的事实得出，来源没有说","ground":["DERIVED"]},
 "UNKNOWN":{"what":"未知：来源没有回答的问题","ground":["NONE"]}},
"markers":{   # words in the quotation that need another certainty, or a note
 "CONJECTURE":["guess","suspect","probably","perhaps","maybe","might","seems?","appears? to","presumably"],
 "GENERALISED":["often","usually","typically","almost always","some servers","other servers","servers","systems","rarely","in general"]},
"hand":{"FIRST_HAND":"作者自己测试或分析","MAINTAINER":"实现的维护方","SECOND_HAND":"转述别人的结果","UNCLEAR":"看不出"},   # EB22, source
"ground":{   # EB22, fact
 "OBSERVED":"来源给出了具体的测试对象与看到的结果","DECLARED":"来源对具体对象断言，没有给出看到的结果",
 "GENERAL":"只有对一类对象的断言","DERIVED":"来自推断；可靠性不高于它所依据的事实","NONE":"没有依据"},
"inference":{  # EB22, inference
 "COMPUTED":"由列出的系统计算得到，程序可以重做","DEFINITIONAL":"按来源给出的术语定义得到","ARGUED":"编码者的论证，要由别人复核"},
"reason_groups":{"SOURCE":"原文缺失","EXCERPT":"摘录缺失","SEMANTIC":"语义不明确","CONTRACT":"契约限制","UNREAD":"未核对原文，还不能归类"},
"reasons":{  # EB23
 "SRC_SILENT":{"group":"SOURCE","what":"通读了报告该现象的全部来源，没有这项陈述","needs":"read"},
 "SRC_CONJECTURE":{"group":"SOURCE","what":"来源只作推测","needs":"read conjecture"},
 "SRC_HYPOTHETICAL":{"group":"SOURCE","what":"来源只说会发生或可以发生，没有报告它实际发生的系统或执行","needs":"read excerpt"},
 "SRC_INDISTINGUISHABLE":{"group":"SOURCE","what":"来源明说现有观察不能区分两种情形","needs":"read fact"},
 "EXC_STATED":{"group":"EXCERPT","what":"原文有这项陈述，EVAL 的摘录没有收","needs":"excerpt"},
 "SEM_TERM":{"group":"SEMANTIC","what":"只有类别名称，没有直接说出目标命题；按定义得到的推断另计","needs":"fact"},
 "SEM_DIRECTION":{"group":"SEMANTIC","what":"只说处理不正确，没有说偏向哪一边","needs":"fact"},
 "CON_DOUBLE_USE":{"group":"CONTRACT","what":"该内容只出现在陈述结论的句子里，同一陈述不能既作前提又作依据","needs":"fact rule"},
 "CON_INFERENCE":{"group":"CONTRACT","what":"结论可由来源的陈述推出，但契约要求来源直接陈述","needs":"fact rule"},
 "CON_ABANDONED":{"group":"CONTRACT","what":"读方中途放弃；放弃的位置不是它认为的报文结束","needs":"fact rule"},
 "CON_EXPECTED":{"group":"CONTRACT","what":"只有预期长度的分歧，没有取走报文","needs":"fact rule"},
 "NOT_READ":{"group":"UNREAD","what":"至少一个来源的原文没有得到，不能断定是原文缺失还是摘录缺失","needs":"unread"}},
"support":{"STATED":"前提中对本系统的直接陈述，或只由这样的陈述得出并登记了理由的推断","GENERAL_ONLY":"只有对一类组件的概括","NOT_STATED":"没有前提陈述"},
"duties":{   # EB26
 "SUFFICIENT":{"claim":"每个与 F 相容的系统都给出同一个答案","items":{
   "ASSUMPTIONS":"论证用到的每一条假设都已列出，并由对本系统的直接陈述支持","COVERAGE":"每个与 F 相容的系统都与列出的某个系统有相同答案",
   "FAITHFUL":"所列每条事实忠实于原文","NONEMPTY":"至少有一个真正满足全部前提的系统",
   "INFERENCES":"用来支持假设的每条推断，确由它所列的直接陈述推出；没有用到推断时写明没有",
   "INDEPENDENT":"每条前提的含义独立于结论，不是结论的改述；与结论说的是同一组件、版本、配置与范围（OQ-11 的同源准入条件）"}},
 "INSUFFICIENT":{"claim":"有两个与 F 相容的系统给出不同答案","items":{
   "PREMISES_1":"第一个系统满足每条前提，按前提的原意而不只按登记的真值","PREMISES_2":"第二个系统满足每条前提，同上",
   "DOMAIN_1":"第一个系统的执行在 D1 内，并能由该系统产生","DOMAIN_2":"第二个系统的执行在 D1 内，并能由该系统产生",
   "FAITHFUL":"所列每条事实忠实于原文","DIFFER":"两个系统对目标性质的答案确实不同"}}},
"findings":["HOLDS","FAILS","CANNOT_TELL"],
"claim_states":{"JUDGEMENT":"编码者的判断：没有完整有效的复核","REVIEWED":"至少一份完整有效的独立复核，每项都成立，并且没有复核认为某项不成立",
 "DISPUTED":"有效的复核中有一项被认为不成立","WITHDRAWN":"证据或主张已撤回"},
"conditions":{   # EB24, EB25
 "entailments":{"F=>Q":"无条件解释：每个满足 F 的系统都有该答案","F&C=>Q":"条件解释：每个满足 F 与 C 的系统都有该答案","F=>C":"条件成立的证据：每个满足 F 的系统都满足 C"},
 "states":{"YES":"非空，所列的相容系统都有确定并且符合要求的结果","NO":"有确定的反例","UNKNOWN":"没有确定的反例，但至少一个必要的判断未知，例如没有列全执行","EMPTY":"没有满足左侧的系统"},
 "requirements":{"SEMANTICS":{"what":"独立语义：不提目标结论也能说清 C","by":"person"},"GROUND":{"what":"独立依据：C 有登记的依据，且不是推测或未知","by":"program"},
  "NON_CIRCULAR":{"what":"非循环：C 的依据与结论的依据不相交，C 不是结果，并且有满足 C 而没有该答案的系统","by":"program and person"},
  "SATISFIABLE":{"what":"非空：有系统同时满足 F 与 C","by":"program"},"SCOPE":{"what":"量词透明：写明 C 限制的是系统、执行还是环境，并且只在 C 成立的执行上判断","by":"program and person"}},
 "changes":{"SYSTEMS":"限制所谈的系统","EXECUTIONS":"限制系统的执行","ENVIRONMENT":"限制两方之外的行为，如时机与客户端输入"},
 "original":"原主张本身带有该条件时，按原主张的量词与范围编码，不算后来补入的条件解释"},
"existence":{   # RQ-26: every positive conclusion, on either target
 "execution":{"OBSERVED":"来源报告了被测试的系统中实际发生的这一情形，并给出看到的结果","ASSERTED":"来源断言某系统会这样，没有报告它实际发生",
  "HYPOTHETICAL":"只在来源没有证实的前提下会发生","CATEGORY":"来源报告了实际执行，但只用类别名称或后果描述，没有说读方取走了什么"},
 "decision":{"COMPLETED":"读方实际完成了边界决定，取走了报文","EXPECTED":"只有双方对长度的预期","ABANDONED":"读方中途放弃","NOT_TAKEN":"没有取走报文","UNSTATED":"来源没有说明"},
 "scope":{"TESTED_SYSTEM":"被测试的一个系统中存在这样的执行","SINGLE_RUN":"只说一次执行","NAMED_SYSTEM":"具名的系统，没有说明测试","CLASS":"对一类系统的概括"},
 "rule":"系统的存在性主张只有 OBSERVED 才保留肯定结论，两个目标相同；证据不足时单元留在分母中，目标未决。Q-END 另外要求 COMPLETED；Q-CROSS 不登记边界决定，Q-END 未决不使它未决。原编码不改，变更逐项登记在层的 changes"},
"interval":{   # EB27
 "lower":"有独立结论、且「充分」主张已复核的单元数","upper":"有独立结论的单元数，减去「不充分」主张已复核的单元数",
 "events":{"REVIEW":"新的有效复核：下界可升，上界可降","DISAGREEMENT":"复核或编码出现分歧：下界可降，上界可升","WITHDRAWAL":"撤回证据或主张：同上，有独立结论的单元数可减","VERSION":"材料或契约版本变更：摘要不符的复核全部失效，两界按新版本重算"},
 "joint":"两份编码：下界只数两份都给出同一结论且都已复核为充分的单元；上界数任一份有结论、且并非每份有结论的编码都已复核为不充分的单元"},
"double_coding":{   # EB28
 "phases":[
  {"id":"P0","what":"冻结：契约、规范、编码指南与材料包的摘要公布","by":"CUSTODIAN"},
  {"id":"P1","what":"切分：每名编码者只见来源与位置，独立列出现象；提交摘要后冻结","by":"ENCODER_A, ENCODER_B"},
  {"id":"P2","what":"编码：发给统一的条目与摘录；独立登记事实、结论、充分性与未决原因；提交摘要后冻结","by":"ENCODER_A, ENCODER_B"},
  {"id":"P3","what":"揭盲：两份内容与摘要核对后，由保管者交换；计算一致性，原始两份不再修改","by":"CUSTODIAN, EVALUATOR"},
  {"id":"P4","what":"复核：没有参与编码的人按 duties 逐项复核主张","by":"REVIEWER"},
  {"id":"P5","what":"裁定：分歧逐条登记双方理由；裁定结果是第三份记录，不改前两份","by":"REVIEWER"}],
 "separation":["ENCODER_A 与 ENCODER_B 不是同一方，也没有共同的上下文","ENCODER_B 不能读取本仓库、项目聊天、EVAL 的转述与标签","REVIEWER 不担任编码者或整理者，与他们没有共同的上下文","CUSTODIAN 保管条目与现象的对照及随机盐，编码结束前不公开"],
 "withheld":["现象编号与标题","EVAL 的转述、标签与取值","第一份编码的事实划分、结论、充分性与原因","哪些条目是对照","样本的统计数字","选材分层"],
 "given":["来源的标题、地址与位置","来源的逐字摘录","docs/eb-coding-guide.md","evidence/eb/round-1/evidence-schema.json"],
 "exposure":["编码者开始前登记：读过哪些来源、是否见过本项目的结论、使用的模型","编码中意外看到结论：立即登记，该条目从一致性统计中分列，不删除","没有登记不等于没有接触"],
 "freeze":"提交物为该阶段的完整内容；先公布 sha256(随机数 + 内容)，双方都公布后才交换"},
"agreement":{   # EB29
 "levels":{"FACT":"事实：提取是否相同；对齐的事实上确定程度、所谈命题、肯定否定是否相同","UNIT":"单元：按共有的事实对齐，比较切分与是否在域内","CONCLUSION":"结论：共同单元上每个目标的三值结论",
  "SUFFICIENCY":"充分性：双方结论相同且已判定的单元上，主张充分还是不充分","ATTRIBUTION":"归因：双方都登记了未决原因的单元上，组别与细类是否相同"},
 "alignment":["事实只按来源与引文匹配：共有部分至少占较短引文的一半；相似度为共有长度除以较长引文的长度。单元只按共有的事实匹配。被比较的字段不参与匹配",
   "相似度高的先配；相似度相同时，只有双方都没有别的选择才配对","否则整组记为 AMBIGUOUS_ALIGNMENT，不进入主要数字，公布个数，并给出这些记录在每种最大匹配下一致率的最小值与最大值","结果不依赖记录的排列，也不依赖哪一份在前"],
  "rules":["每一级只在上一级一致的记录上计算，同时公布因上一级不一致而退出的个数","公布原始计数、一致率、95% 精确区间与 Cohen kappa；一方只用一个类别时 kappa 不定义，写 null","五级不合成一个数","一致不等于正确；两个共享上下文的 agent 一致不支持独立性","两个目标分开计算；同一单元的两个目标不是独立观察"]},
"gate_levels":{"CONTRACT":"方法契约冻结之前","CODING":"任何重复编码与第一份编码比较之前","EXPERIMENT":"正式独立编码之前；涉及具体的人与环境，不阻断契约冻结"},
"experiments":{
 "DEVELOPMENT":{"what":"开发性重复编码：检验规范是否稳定","party":"可以是同一模型的不同会话，登记局限","labels":"见过历史标签的，登记为暴露","RQ-13":False,"generalisation":False},
 "INDEPENDENT":{"what":"正式独立编码：建立独立评价证据","party":"满足 separation 的全部要求","labels":"编码者不得见过","RQ-13":"满足全部要求后可以","generalisation":"另须满足留出要求"}},
"gates":[   # EB30
 {"id":"G-01","for":"CONTRACT","what":"规范的每条检查都有合成缺陷，合成模型的结果与登记一致","by":"program","met":True},
 {"id":"G-02","for":"CONTRACT","what":"编码指南不含开发材料的编号、来源与结论","by":"program","met":True},
 {"id":"G-03","for":"CONTRACT","what":"材料包能够导出，并通过泄漏检查","by":"program","met":True},
 {"id":"G-04","for":"CONTRACT","what":"一致性计算在合成的编码对上得到登记的结果","by":"program","met":True},
 {"id":"G-05","for":"CONTRACT","what":"OQ-10 至 OQ-14 的裁决已进入 JD 与 EB 的登记（PR 555，随 PR 556 合并）","by":"person","met":True},
 {"id":"G-06","for":"CONTRACT","what":"研究负责人通过 EB-II-B 的交叉评审，并批准冻结契约","by":"person","met":False},
 {"id":"G-07","for":"CONTRACT","what":"本层的字段并入证据格式的下一版，与规范一起冻结","by":"person","met":False},
 {"id":"G-08","for":"CODING","what":"第一份编码按同一规范、同一材料条件（可读原文）重做并冻结。现有编码只用了 EVAL 的摘录，条件不同","by":"person","met":False},
 {"id":"G-09","for":"EXPERIMENT","what":"指定第二编码者：与第一编码者没有共同上下文，已登记暴露","by":"person","met":False},
 {"id":"G-10","for":"EXPERIMENT","what":"指定没有参与编码的复核者","by":"person","met":False},
 {"id":"G-11","for":"EXPERIMENT","what":"指定保管者，持有随机盐与条目对照","by":"person","met":False},
 {"id":"G-12","for":"CONTRACT","what":"事先登记分析计划：公布哪些数字、样本能支持的区间宽度","by":"person","met":False}],
"checks":[],
"errors_note":"程序查登记之间是否一致。引文是否忠实、假设是否列全、系统是否真的满足前提的原意，由人复核"}
C=[("LAYER","层与它所依据的编码不符：版本、摘要、字段或标识","EB21"),("CERTAINTY","事实没有确定程度，或与状态、来历、引文用词不符","EB21"),("CONJECTURE_USED","推测，或由推测推出的内容，用作前提、依据或条件的证据","EB21"),
("GROUND","事实的依据与确定程度不符，或来源没有分级","EB22"),("REASON","未决或未确认的目标没有恰好一个原因，或原因缺少它要求的证据","EB23"),("EXISTENCE","肯定结论没有执行证据的审计，结果与证据不符，或变更没有逐项登记","RQ-26"),
("TERM","按术语定义的推断没有定义、术语不在引文中，或混入直接结论","RV-4"),("CLAIM","充分性主张不满足程序能查的必要条件","EB26"),("DUTY","复核不完整：缺项、多项、事实清单不全","EB26"),
("REVIEWER","复核者未登记，或与编码者、整理者是同一方或有共同上下文","EB26"),("CONDITION","条件解释登记的准入结果高于程序查到的结果，字段与量词不符，系统或穷尽性依据无效，或覆盖声明没有依据","EB24、EB25"),
("INTERVAL","区间的登记与重算不符，或变动方向没有对应的事件","EB27"),("PACKAGE_LEAK","材料包含有不应给出的内容","EB28")]
P["checks"]=[{"code":a,"what":b,"task":c} for a,b,c in C]
open('evidence/eb/round-3/protocol.json','w').write(json.dumps(P,ensure_ascii=False,indent=1)+"\n")
