# FS-S12　SD 2.2：多客户端的组合接口

**状态：用户评审通过（2027-01-01，评级 A），DELTA-O66-A 关闭。** 来自 [DELTA-D1-A](delta-d1-a.md#sd22) 的接口维护请求 DELTA-O66-A，登记为 [FS-S12](research-goals.md#fs-s12)。属于 [FS 最终交付第八节](fs-final.md#restart)“多客户端成为实际研究需求”的情形。SD 2.2 的冻结定义没有改动，不启动 SD 2.3，总裁决不变。

## 一、结论

**SD 2.2 可以承载多客户端的事实，办法是复用 SD 2.1 的多客户端扩展，不需要修改任何定义。** `FSFinal` 与 `FSTake` 的定义和定理对任意两种连接成立；`TRMany.many` 把任意多个客户端的连接合成一种连接。代入以后，`Registers22`、三种状态和它们的全部定理都适用于多客户端。

**只扩大“替谁发送”的取值不够。** 客户端一侧的消息、实际使用、取材也必须带客户端身份，否则接口会漏掉跨客户端的错配。反例见[第三节](#enough)。

| 评审要求核查的事项 | 结论 | 定理 |
| --- | --- | --- |
| 1. 复用 `TRMany` 的扩展机制 | 可行，不改定义 | `FSMany.manyF_lawful`、`FSMany.manyF_wider` |
| 2. 代发对象包含客户端身份与请求编号 | 可以表达，编码可逆，连类型都不必改变 | `TRMany.code_one`、`TRMany.who_code`、`FSMany.crosswise22_is` |
| 3. 共享上游连接的完整历史 | 保留。每个客户端的视角中也都有完整历史 | `FSManyNine.view_ends`、`FSManyEx.nine_shared` |
| 4. 各客户端自己的实际使用 | 保留，按客户端分别读出 | `FSMany.part_sides`、`FSManyNine.manyF_source` |
| 5. 单客户端时与 SD 2.2 一致 | 三种状态都相同 | `FSManyNine.manyF_alone`、`FSManyNine.manyF_all` |
| 6. `Registers22`、提前转交、未定边界的对应 | 仍然成立，并且可以按客户端分解 | `FSManyNine.many_reg_view`、`FSMany.early_views`、`FSManyNine.open_views` |

新增三个文件 `theories/FSMany.v`、`theories/FSManyNine.v`、`theories/FSManyEx.v`，全部证明不依赖公理，没有未完成的证明。结论对三种协议版本组成的九种代理组合都成立。

**本阶段没有证明的。** 没有为任何实现证明它的多客户端执行满足 `Registers22`，这是 DELTA-O66-B。DELTA-D1-A 的拒绝执行因此还没有 SD 2.2 的裁决。

## 二、逐项核查

### 1. 复用 `TRMany`

SD 2.2 与 SD 2.1 的差别只在读出：同一条连接上的事件，换一种方式读出边界、来源与使用。`TRMany.many` 是对连接的构造，不涉及读出。所以多客户端的 SD 2.2 读出就是逐个客户端使用 SD 2.2 的读出（`FSMany.sidesF`）。

`FSFinal` 对任意两种连接提出两组要求：读出满足 `Lawful`；新读出与旧读出之间有关系 `Wider`。多客户端的连接两项都满足（`FSMany.manyF_lawful`、`FSMany.manyF_wider`），`FSFinal` 与 `FSTake` 的定理由此直接可用：

| 内容 | 定理 |
| --- | --- |
| 核心成立 ⇔ 没有失步 | `FSManyNine.manyF_exact` |
| 失步不会撤销 | `FSManyNine.manyF_stays` |
| 三种状态两两互斥 | `FSManyNine.manyF_apart` |
| 没有失步且来源齐全时，每个客户端使用的字节来自替它的这个请求发出的上游请求 | `FSManyNine.manyF_source` |

失步的来源也可以列全（`FSMany.many22_is`）：某个客户端的连接自身失步；某条上游连接自身失步；取用了为另一个请求生成的内容，无论那个请求属于同一个客户端还是别的客户端；提前转交。

### 2. 客户端身份与请求编号

客户端 $k$ 的第 $i$ 个请求编码为一个自然数 `TRMany.code k i`，由 `TRMany.who` 还原。编码是一一对应的，不丢失信息。“替谁发送”仍然是“某个请求”或“代理自己”，其中“某个请求”现在可以指任意客户端的请求。取材错配的条件直接写成 $(k',i')\neq(k,i)$（`FSMany.Crosswise22`），两个客户端的同号请求不会混淆。

DELTA-D1-A 的最小例子中，一条上游连接先后借给 `(0, 0)` 与 `(1, 0)`。在这里它们是 `Sent_for … 0 0 0 0` 与 `Sent_for … 0 1 1 0`，都可以写出。

<a id="views"></a>
### 3. 共享上游连接的历史

联合执行中，每条上游连接只有一份历史，包含替所有客户端发出的请求。对每个客户端可以取它的**视角** `TRMany.view k`：保留它自己的连接和全部上游连接；替别的客户端发出的请求记作代理自己的请求。

- 视角是合格的单客户端 SD 2.2 执行，上游连接的历史与联合执行逐字相同（`FSManyNine.view_ends`）。
- **联合执行失步，当且仅当某个客户端的视角失步**（`FSManyNine.viol_views`）。`Safe`、`Pending`、消息边界安全和真实事务归属安全也都由全部视角决定（`safe_views`、`pending_views`、`bounds_views`、`attributed_views`）。

视角中“代理自己的请求”确实丢失了那个请求的身份。身份没有从接口中丢失，因为联合执行仍然保存它。视角用来搬运结论，不能单独当作完整的证据。

### 4. 各客户端的实际使用

客户端 $k$ 的使用、取材和未读完的字节都带着 $k$ 登记。从合在一起的程序记录中取出客户端 $k$ 的部分，得到的恰好是它自己的连接上的事实（`FSMany.part_sides`）。来源结论因此可以落到具体的客户端与请求（`FSManyNine.manyF_source`、`FSManyNine.many_reg_source`）。

### 5. 单客户端时的一致性

两个方向都已证明：

- 只有客户端 $k$ 有事件时，联合执行的违反、`Pending`、`Safe` 与 SD 2.2 对这个客户端的裁决分别相同（`FSManyNine.manyF_alone`）。
- SD 2.2 的每个执行都能写成只有一个客户端的联合执行，三种状态不变（`FSManyNine.manyF_all`）。

所以这是保守扩展：已有的 SD 2.2 裁决都不需要修改。

### 6. `Registers22`、提前转交与未定边界

| 接口中的事实 | 多客户端时 | 定理 |
| --- | --- | --- |
| 各项事实合在一起（`Registers22`） | 程序满足多客户端的 `Registers22`，则它对每个客户端的部分满足单客户端的 `Registers22`。九种组合的实例是 `FSManyNine.ManyRegisters` | `FSMany.registers_view`、`FSManyNine.many_reg_view` |
| 提前转交（`Early`、`r_soon`） | 联合执行中某个响应被提前转交，当且仅当某个客户端的视角中如此。逐项取材也对应 | `FSMany.early_views`、`FSMany.soon_view` |
| 响应边界未定（`r_open`） | 联合执行未定，当且仅当某个视角未定 | `FSManyNine.open_views` |
| 登记 `Safe` 推出程序实际没有失步，也没有未定边界 | 成立 | `FSManyNine.many_reg_safe` |

提前转交依赖转交与上游请求开始的先后。视角保留全部上游事件和本客户端的事件，次序不变，因此 [FS-V-C](fs-v-c.md#order) 对 HTTP/3 的时序要求原样适用。

<a id="oneway"></a>
**这个对应只有一个方向。** 已证的是：整体满足 `ManyRegisters`，并且 `r_soon` 与 `r_open` 按该客户端取值时，每个客户端的部分满足 `Registers22`。反方向没有证明：不能由“每个客户端分别满足 `Registers22`”推出整体的 `ManyRegisters`。各客户端的视角把别人的请求都记作代理自己的，合起来时须另外说明它们来自同一份带身份的记录。所以 DELTA-O66-B 要证明的是整体的 `ManyRegisters`。

这与[第二节第 3 项](#views)不同：裁决的分解是双向的，但它说的是同一个联合执行和从它取出的视角。

<a id="enough"></a>
## 三、为什么只扩大“替谁发送”不够

设想只保留一条客户端连接，把替别的客户端发出的请求如实写成（客户端，请求）。这样能说明上游连接上每个请求的归属，却看不到别的客户端收到了什么。

`FSManyEx.nine_cross22` 在九种组合上各给出一个执行：

| 观察 | 结果 |
| --- | --- |
| 每条客户端连接、每条上游连接单独看 | 都没有失步 |
| 联合执行 | 失步：客户端 0 使用的字节来自为客户端 1 的同号请求生成的响应 |
| 客户端 1 的视角 | `Safe`，来源齐全，上游连接的历史完整 |
| 客户端 0 的视角 | 失步 |

上游请求都是替客户端 1 发出的，所以在客户端 1 的视角中它们本来就记作它自己的请求，代发身份没有丢失，上游历史也完整，裁决仍然是 `Safe`。出错的是交给客户端 0 的响应，这件事只出现在客户端 0 的取材与使用里。**要得出“整体没有失步”，必须有每个客户端的取材与使用。**

所以完整的扩展包含三部分：代发对象带客户端身份；客户端一侧的消息与使用带客户端身份；取材记录带取得它的客户端身份。`TRMany.many` 一次提供三者。

## 四、对照 DELTA-D1-A 的最小例子

`FSManyEx.page_waiting` 是 HTTP/1.1 上的一个具体执行，形状与 `RefuseTwo.refused_by_origin` 相同：

- 一条上游连接，先替客户端 0 的第 0 个请求发送，再替客户端 1 的第 0 个请求发送；
- 客户端 0 已经取得并使用自己的响应；
- 源站已经为第二个请求生成并写出响应，代理还没有收到；
- 来源齐全，裁决为 `Safe`。

`FSManyEx.nine_shared` 是九种组合上的同类执行，同时给出客户端 1 的视角：上游历史相同，第一个请求记作代理自己的，第二个请求记作它自己的。

**这两个见证只说明接口能够容纳这种形状。** 它们没有声称响应是拒绝，也没有使用 DELTA 的函数模型。`RefuseTwo.refused_by_origin` 本身满足 `Registers22` 须由 DELTA-O66-B 证明。

## 五、交给 DELTA 的接口

| 用途 | 引用 |
| --- | --- |
| 要证明的对应关系 | `FSManyNine.ManyRegisters`，即以 `TRMany.many` 为客户端一侧的 `FSTake.Registers22` |
| 替谁发送 | `ClientRequest (TRMany.code k i)`；代理自己的请求仍为 `ProxyOwn` |
| 从登记的 `Safe` 得到程序的结论 | `FSManyNine.many_reg_safe`、`FSManyNine.many_reg_source` |
| 逐个客户端使用已有的单客户端结论 | `FSManyNine.many_reg_view`、`FSManyNine.safe_views` |
| 从 SD 2.1 的多客户端结论得到“没有失步” | `FSManyNine.manyF_kept` |

**SD 2.1 的结论可以部分继承。** 客户端一侧是 HTTP/1.1 或 HTTP/2 时，SD 2.1 的多客户端执行没有失步，则 SD 2.2 也没有失步（`FSManyNine.manyF_kept`）；要写成 `Safe`，还须排除未定的响应边界。客户端一侧是 HTTP/3 时须另外排除 `Newly_`（`FSManyNine.manyF_split`）。这与[单客户端的迁移条件](sd2-2.md)相同。DELTA 的多客户端结论使用自己的连接读出，引用前须先证明它的执行对应到这里的标准连接，本文没有证明这一步。

## 六、四个基本问题

- **新的 HTTP 安全知识。** 共享上游连接时，即使一个客户端的记录包含上游连接的完整历史，它的安全也不能说明整体安全；同时，所有客户端的记录合起来恰好足够，不需要额外的跨客户端条件。本阶段的新定理是接口维护，属于支撑工作。
- **适用范围。** 一个代理，任意多个客户端，任意多条上游连接，九种版本组合。不涉及具体软件、版本或配置。
- **证据性质。** 全部是数学证明，没有源码审查，也没有实验。前提与 SD 2.2 相同：HTTP/1.1 的读取规则满足 `Solid`，HTTP/3 的连接满足 `Good3`。
- **可能直接改变结论的假设。** “程序的实际取材与代发对象都已如实登记”。它不成立时，登记的 `Safe` 不能说明程序安全。证明它属于 DELTA-O66-B。

## 七、局限

- 所有客户端使用同一协议版本。同一代理上混用版本的客户端没有处理，登记为 DELTA-O69，随 D3 核对。
- `ManyRegisters` 到各客户端 `Registers22` 只证明了一个方向，见[第二节](#oneway)。
- 一个代理。代理串联、推送、隧道与缓存复用仍不在范围内。
- 每个客户端一条连接。同一用户的多条连接按多个客户端登记。
- 见证是接口层的构造，不是具体实现的执行，也不说明任何实现存在缺陷。
- 客户端一侧为 HTTP/3 时，SD 2.1 的多客户端结论不能自动继承。
