# SK-I-A　HTTP/1.1 事务来源与使用时的保证

SK 的 P0，组合安全定理顺延。交叉评审入口为 [SKService.v](../theories/SKService.v) 和 [SKAssociation.v](../theories/SKAssociation.v)。前者只引入标准库，后者单向引用前者与 HF。范围为一条连接上两次顺序调用，判断第二次使用。

**裁决**　问“为哪个请求发出”，本模型总能回答第二个。问“哪次处理尝试发出”或“结果首次由哪次调用产生”，相同报文和使用记录允许不同答案。即使把这两个答案也给客户端，仍不能判断使用时写入是否持久化。三个问题各有独立见证。

| 层级 | 本轮证据 | 边界 |
|---|---|---|
| L1 | HS690 保留 | 原连接投影及登记裁决 |
| L2a 生成尝试 | 不可观察，l2 | 同一槽重派 |
| L2b 原始内容生产请求 | 不可观察，origin_hidden | 限定的缓存复用 |
| L2c 当前响应目标请求 | 可确定，delivery_slot | 第二次发出槽固定为 1 |
| L2d HS690 的真实事务生成归属 | OPEN | 未建立与该连接执行的对应 |
| 状态变化的执行者 | 不可观察，equivalent_change | 同为成功，写入者可为当前请求或 Peer |
| L3-Service | 不可决定，l3、generation_insufficient | 持久性和权限是额外契约 |
| L3-RFC / L3-Transaction | OPEN | 未证明完整合规，也未证明归属本身造成独立安全影响 |
| L4 | OPEN | 未定义正常服务、可等待时间、主动询问或拒绝策略 |
| L5 | 同一服务的两种接口有双向等价定理 transfer | HTTP 特有的设计归因 OPEN |

## SK01　旧见证的自由度

按 [PR 1085 的 HSVers](https://github.com/tut1vog/fv-http/blob/86eadf1e9669604a44460e0d595e0ec7cb7d9f73/theories/HSVers.v)、[HSDSd21](https://github.com/tut1vog/fv-http/blob/86eadf1e9669604a44460e0d595e0ec7cb7d9f73/theories/HSDSd21.v#L90-L138) 和 [HSDH1](https://github.com/tut1vog/fv-http/blob/86eadf1e9669604a44460e0d595e0ec7cb7d9f73/theories/HSDH1.v) 审计。

* 固定读写策略与 head8z。客户端开始 HEAD 0、写出其字节、开始请求 1。服务器只到达前缀，按 0 拒绝并写出 408，客户端按 0 读。没有请求 1 的写出步骤。
* zt 的 src、j 各取 0 或 1。lift 给生成统一标上 Some src，末尾固定使用位置 0，目标为 j。z_ready 要求生成时相应请求已开始。RR_take 要求该位置已有归档且 j 已开始。归档号是 0，使用号可以与它不同。已开始不能推出服务器收到了请求 1。
* zt_conn 擦去两参数，zt_takes 只留下 (0,j)，zt_is 在四格上恰判 src 与 j 不同。固定 src=0 改 j 证明使用不由连接决定。固定 j=0 改 src 证明加使用仍不能决定裁决。两者都为 1 时裁决也可通过。
* 尚缺处理对象分配、实际生成步骤与 src 的对应、应用消费与 j 的对应、状态变化和权限证据。尤其不能据此声称处理了第二个请求。新模型独立检验这些问题，不主张重演这条 408。

## SK02–SK05　契约与执行

客户端主体 Caller 先 GET 一个固定公开值 7，再 GET 同一资源或对另一资源发条件 PUT，目标是把持久位从 0 设为 1。另一主体 Other 也能设置它。该位只升一次，v0、v1 为不同强标签。Q 要求第二条实际消费记录对应当前槽，主体在处理开始时有权取得结果，且结果履行契约。公开读要得到 7。成功写要求**到使用时**持久位已置位，允许等效变化。set_contract 给出写入分支的充要条件。契约不要求当前调用独占因果，也不检查生成者。公开读没有按用户隔离的内容。

身份分三类。principal 是授权主体，request_id 由所属主体和连接内槽号组成，attempt_id 是该请求内的尝试序号。两个槽都属于 Caller。ByRequest (RequestId Caller 1) 表示 Caller 的第二个请求，Peer 表示 Other 的等效操作。running_identity 和 completion_identity 将任意重派后的写入者关联回原请求及其主体。normal_identity 核对正常和等效写入的主体。

1. plan 仅含两段任意有限调度和第二个调用。dispatch 从已处理列表长度分配序号。第一轮从空缓存生成并存入 (0,7)。第二轮处理前，驱逐清空缓存，其他主体执行单调写，撤权从列表删除主体 Caller，中断废弃尚未执行方法的尝试并递增尝试号。start 和 running 对同一前缀分别折叠，调度不能指定编号。resume_slot 证明重派保持槽和操作。
2. handle 只运行最后存活的尝试。返回 output 即处理器结束和响应生成事件。generation 是发出实例 (槽,尝试)，origin 是结果生产请求号。命中复制先前结果，未命中现场取值。写入若仍在 v0 就入队，否则已满足目标，不再入队。处理器立即给成功结果，故允许错误的提前确认。它也不强制执行权限策略，便于独立检查。主见证不改变权限。
3. 飞行期间仅 Tick 驱动存储工作者，其他事件在此阶段无动作。取走待写项并首次置位是持久完成事件，writer 留下执行者，空队列不会再写。set_completion 对任意调度证明，起始未置位的写由本请求完成当且仅当飞行期间出现 Tick。没有 Tick 只说明使用时尚未完成。使用后不作推断。
4. consume 依次交付两个最终结果给队首回调，U 记录槽和值。P 为按顺序交错的 GET、条件 PUT、200（值和 Age）、204 抽象报文，固定资源、主体、条件与其余上下文。use_observable 对所有计划证明 P 决定 U。这里的客户端执行 FIFO 回调，未覆盖任意应用使用。P 不含时钟、存储事件、逐字节读写和分段；不能把 P 相等外推成更细投影相等。

按 [PR 1066 的 SO 义务](https://github.com/tut1vog/fv-http/blob/402d370d4dd9b6276cada68ed9ed13eeaab97387/docs/sd2-1-source.md) 对照，SO-1 以槽及重派次数区分实例，SO-2 从 handle 取发出者，SO-5 从 consume 取回调。SO-3 只保留缓存整值的生产请求，未做上游字节取材。SO-4 无代理发起。SO-6 由先生成后运行工作者的函数依赖固定本次输出，未证明任意延长的模拟。没有 SD 登记迁移或 DELTA 到程序的对应定理。

## SK06　HF 与规范边界

| 义务 | 证明与前提 |
|---|---|
| [RFC 9112 §9.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.2) | hf_slots 用 HFAssoc.owner_spec 证明，给定两个请求的 Answers 读出两项且首项为 200，两个编号与 U 一致，第二编号等于发出实例的槽。计划 p 可任取，只对齐固定编号，未将 p 与 HF 报文内容相连。未证明 P 的序列化、Answers 可达性、第二项内容匹配、服务器执行或完整 HF 合规 |
| [RFC 9110 §13.1.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-13.1.1) | 固定已存在的表示和 If-Match v0。Peer 已置为目标值时条件失败，不再执行方法，选择允许的成功分支。equivalent_change 证明无待写项。假定其他检查通过，未形式化标签解析、一般前置条件顺序或 412 选择 |
| [RFC 9111 §4](https://www.rfc-editor.org/rfc/rfc9111.html#section-4) | 读对照限定同 URI、同 GET、无 Vary、无认证头、允许存储和直接复用、明确新鲜、无失效、无禁止复用指令。假定两次读在当前年龄为零的时间窗内，统一输出 Age 0。未命中也经缓存层输出。legal_reuse 给出成对见证。read_contract 对所有读调度证明 Q 成立，且来源为 0 当且仅当初次结果仍在缓存。未证明 HF 缓存准入、年龄计算或所有头相等 |

### 204 的合规性仍待证明

[PUT 的成功语义](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.4)与 [204 的含义](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.3.5)要求检查请求是否已经履行。当前模型在入队后生成 204，只有持久位，没有单独表示对外可见的逻辑资源状态。因此 **normal 和 slow 两条执行都未证明在生成 204 时已履行 PUT**。normal 的工作者在生成后、使用前运行，只能证明满足本服务的使用时契约。若入队时逻辑更新尚未发生，这对见证可能被合规域排除。若逻辑更新已经发生，还需独立说明持久性由谁承诺。不能从 204 直接推出存储已持久化。

## SK07–SK09　可复核对照

每行两侧 P、U 均相同。前两行检验来源，后三行分别改变效果归属、完成、授权。

| 计划对 | 唯一调度差异 | 结果 |
|---|---|---|
| normal / restarted | 执行前一次中断 | 发出实例 (1,0) / (1,1)，Q 均真 |
| hit / miss | 第二次读前驱逐 | 结果来源 0 / 1，发出槽均为 1，Q 均真 |
| normal / equivalent | 另一主体先置位 | 当前请求 / Peer 完成，Q 均真 |
| normal / slow | 使用前工作者运行一次 / 零次 | 处理前状态、生成输出完全相同，Q 真 / 假 |
| normal / denied | 处理前撤权 | 完成者相同，Q 真 / 假 |

独立可信记录从处理开始的授权表和使用时的存储状态提取。restored 对所有计划证明加入两者足够判断 Q。allowed_completion 在已授权域只需 P 和完成记录。completion_alone 表明去掉授权限制会失败。audit_hides_origin 表明恢复 Q 后仍可不知道结果来源。记录可信、快照时间准确及与本事务绑定是部署前提，未提供传输机制。

### SK-F02　两项事实各自贡献什么

以 (P,U) 为共同观察。A 是处理开始时的授权表，B 是该表对当前主体和操作给出的许可布尔值，C 是使用时持久位已置位的布尔值（completed_spec），不区分执行者。

| 额外事实 | 能决定 Q 吗 | 证据 |
|---|---|---|
| A 或 B 单独 | 否 | grants_insufficient、permission_insufficient，用 normal / slow |
| C 单独 | 否 | completed_insufficient，用 normal / denied |
| A 与 C | 能 | grants_completed_restore |
| B 与 C | 能 | bits_restore |

因此只需两个布尔值，无需完整授权表、写入者身份或精确生成来源。必要性只针对上述信息分解逐项删除，不主张全局最小性。generation_insufficient 与 audit_hides_origin 分别说明，知道完整生成来源仍可能无法判断 Q，而能判断 Q 也未必能恢复原始生产请求。

## SK10　竞争解释

* **A** 能解释旧见证的部分自由度。新模型里使用和发出槽都可观察，原来的任意换号消失。中断和缓存仍能改变不同意义的来源。结果依赖观察粒度和可达调度，不能排除其他建模影响。
* **B** 获得合法复用及重派对照支持。来源不同与契约失败可以分开。等效变化还表明成功不要求当前处理者造成变化。
* **C** 本轮无支持。提前确认与未执行权限检查是服务选择，不能据此认定 HTTP 有缺陷。尚无两条完整合规且在 HF 连接上不可区分的执行。
* **D** 对本服务有直接支持。普通接口 RPC 保留有序调用与结果，same_interface 证明在固定字母表上编码成 P 前后相等关系相同。transfer 对任意性质双向迁移决定性。因此保留顺序关联也不能验证额外持久性承诺。HTTP 报文直接由 RPC 编码，在本字母表上可逆。这个对照共用执行机，无法排除更丰富的 HTTP 语义带来独立影响，未证明所有远程服务都有该局限。

下一项可证伪检验是在独立 HF 可达域内固定同一服务，改变关联规则或增加可核验事实，检验是否产生普通调用没有的差异。另需在 L4 明确何时必须服务和能否等待确认。

## 复核

在项目工具链下运行 `dune build theories/SKService.vo theories/SKAssociation.vo`。先读 set_completion、set_contract，再检查 delayed、transfer 和 restored，最后检查 hf_slots 的前提。
