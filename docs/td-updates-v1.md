# TD 冻结后的登记更新

2026-12-23。TD-α v1.0 冻结之后，LR-III-A（[`lr-v4.md`](lr-v4.md) 第 8 节）回答了 TD 登记的几个问题，研究负责人逐条作了裁决。本文只登记状态变化，没有新的定义或定理；证明都在 `theories/LRAbs.v`。

**与冻结版本的关系。** 冻结清单、七个冻结文件与冻结报告 [`td-v1.0.md`](td-v1.0.md) 都不改。`evidence/td/alpha.json` 的主张状态保持冻结时的样子，与清单一致；之后的变化登记在 [`evidence/td/updates.json`](../evidence/td/updates.json)，当前状态以它为准。所以冻结报告里 CS-38 仍写作 OPEN，指的是冻结时。

## 1. 更新

| 编号 | 来源 | 对象 | 状态 | 内容 |
| --- | --- | --- | --- | --- |
| TU-01 | LE-01 | TO-05 | PARTIAL → DONE | 可续算的最粗观察是 LRAbs.obs：joint 加一条合并规则 |
| TU-02 | LE-02 | CS-38 | OPEN → PROVED | Parted 的完整元组（第几条、写方长度、读方认定长度）可由执行记录恢复 |
| TU-03 | LE-03 | TD-α 的覆盖 | NONE → PROVED | RFC 语言合同的写方条件不能再放宽：与全部合同读方都安全的写方，恰是只写 RFC 报文的写方 |
| TU-04 | LE-04 | TD-α 的定位 | NONE → POSITION | TD-α 定位为单向保证：给出保证则系统安全，未决不表示不安全；不要求为它证明完备 |
| TU-05 | LE-07 | TD 候选的 Grounded（RS-01 由 JD 登记） | NONE → METHOD | 逐步检查局部完备，是证明没有假告警的一种充分方法 |
| TU-06 | LE-08 | 积压没有上界时两个目标的判定性（T0-6、RS-05 由 JD 登记） | NONE → OPEN | 积压上界是目前已证明的充分条件；没有上界时 Q-CROSS、Q-END 的判定性未决 |

状态：DONE 与 PROVED 有定理；POSITION 是研究定位；METHOD 是可选的证明方法；OPEN 未决；NONE 表示原来没有登记。

## 2. 范围

**TU-01（TO-05）。** 范围：D1 上的合法执行；Q-CROSS 与 Q-END 合起来；续接包括读与写；观察要能给出剩余字节数（lr-v4.md 第 4 节的空间 C）。「最小」指信息序下最粗，不指存储或计算量最小。不包括：不是最小的 Profile。只比较双方都可用的续读时，最粗的观察不存在（LRAbs.no_coarsest）；只要求一个目标时的规范形没有计算；组件 Profile 的独立建立、跨组件转发的组合与历史机制的解释都没有解决。依据：`LRAbs.obs_exact`、`LRAbs.obs_coarsest`、`LRAbs.joint_not_coarsest`。

**TU-02（CS-38）。** 范围：写方没有空报文（WOk），读方 Valid 且 Tight；定理陈述的是无状态读方，带状态读方先由 TDAlphaDef.fix_input 化归。不包括：拒绝与关闭的区别、Q-CROSS 与报文来源仍不能由这个元组得到；v1.0 的定义、入口与输出不变。依据：`LRAbs.parted_tuple`、`TDAlphaDef.fix_input`。

**TU-03（TD-α 的覆盖）。** 范围：现有合同形式（一个报文集合）；读方遍历全部 Valid、Tight 且满足 Reads RfcMsg 的无状态读方；两个目标；写方 WOk，写出的总长不是 1 字节。一般语言 M 另需 Lang M、Code M 与可判定的成员关系。不包括：不排除其他合同形式：带状态条件的合同、相关约束、异构合同族。固定较小的读方集合时，写方条件可能更宽。依据：`LRAbs.rfc_maximal`、`LRAbs.writes_maximal`、`LRAbs.one_byte_free`。

**TU-04（TD-α 的定位）。** 范围：依据是可靠性本身不需要完备性。TD-α 的可靠性另由 TDAlphaEntry.decideAlpha_sound 证明，不依赖这一条。不包括：单向定位不增加覆盖，已登记的不完备性照旧。依据：`LRAbs.sound_enough`、`TDAlphaEntry.decideAlpha_sound`。

**TU-05（TD 候选的 Grounded（RS-01 由 JD 登记））。** 范围：目标由观察决定；沿系统的全部运行逐步检查。不包括：逆命题不成立：检查失败不能推出存在假告警。它不是 TD 候选的必要条件，也不是准入条件。TD-α 没有「不安全」一值，不用这一方法。依据：`LRAbs.local_propeq`、`LRAbs.alarm_blame`、`LRAbs.grounded_not_local`。

**TU-06（积压没有上界时两个目标的判定性（T0-6、RS-05 由 JD 登记））。** 范围：已证明的部分：控制有限、事件按长度给出、只看积压不超过 b 的执行；用到系统本身时，还须证明系统的积压从不超过 b。不包括：没有算法，也没有不可判定的证明；状态无限不等于不可判定。LR 原来「无界时不要寻找统一算法」的建议已撤回，TD 不以它限制候选。这与合同成立性的判定（CS-11）是两个问题。依据：`LRAbs.bounded_decides`、`LRAbs.sd_decides_all`、`LRAbs.obs_many`。

## 3. 归属

RS-01、RS-05 与 T0-6 是 JD-II-B 的编号（[`jd-ii-b-v1.md`](jd-ii-b-v1.md)），由 JD 更新。这里的 TU-05 与 TU-06 只记它们对 TD 的含义。

## 4. 检查

`make check-td` 核对：每项更新的对象与状态和原登记一致，冻结的主张在 `alpha.json` 中保持原状，写作 DONE 或 PROVED 的更新有定理，引用的定理都存在。
