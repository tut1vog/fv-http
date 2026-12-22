<!-- Profile–执行–走私对应 PES：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1150 -->
- **Profile、执行与走私定义的对应（PES）。** 研究在什么条件下可以从一个实现的 Profile 严格推出它参与的系统满足 SD 安全性质。PES-I（[`docs/pes-v1.md`](pes-v1.md)）审计了 Profile v1/v2、ES、SD、IL、IP 之间已有的对应，并在单跳 HTTP/1.1 模型中证明了第一条统一定理：后端实现满足 Profile v1 实现契约且良构、前端写出语言与 profile 上界相容（`PESH1.CompatB`）时，任意执行都满足 SD v1.0 的边界结论（`PESH1.pes09_h1`）；Profile v2 扩展契约的版本另需残差读取器在残差类上同读（`PESH1.pes09_ext`）。相容前提不能去掉（`PESH1.contract_not_compat`），结论只是安全性质（`PESH1.pes_vacuous`）。`ESE2E.E2EContracts` 的 16 项合同中只有 4 项能由 Profile 契约推出（`PESContracts.pes06_contracts`），其余 12 项属于组合、执行、环境或尚无对应，构成 Profile 3.0 的表达能力需求（这 12 项合同本身都有 HTTP 参考实例或一般定理，缺的只是从 Profile 推出的桥）。PES-II-A（[`docs/pes-v2.md`](pes-v2.md)）把前端也作为有契约的组件：前端实现的输出落在写出规范内、后端满足 Profile 契约、两个规范相容时，双组件执行 SD 安全，且每个提交都是前端在同一序号输入上的输出（`PESWriter.pes18`）；写出规范是发送方的 `qw_ok` 时相容条件对每个 profile 上界都成立而消失（`PESWriter.pes18_rfc`），Pingora 前端模型是实例（`PESWriter.pes19_pingora`）；两个组件各自满足契约并不保证相容（`PESWriter.compat_independent`）。PES-II-B（[`docs/pes-v3.md`](pes-v3.md)）让后端读取器带状态（P3-I 的状态机）：每个可达状态的读取器满足其参考 profile 的 Profile v1 契约、这些 profile 都在一个共享上界 `b` 之下且 `CompatB b L` 时，有状态执行满足同样的 SD 结论（`PESState.pes28`），前端换成有契约的写出方仍成立（`PESState.pes29_writer`）；合同写成归纳不变量形式，与“所有可达状态满足局部契约”等价（`PESState.scontract_iff`）；无状态情况恰好退回 PES09（`PESState.pes29`、`PESState.pes29_via_pes28`）；每条连接最多两个请求的读取器的一次执行不是任何固定读取器的执行（`PESState.pes21_not_h1`），跨状态的接受稳定性既不成立也不需要（`PESState.cross_state_unstable`）。PES-II-C（[`docs/pes-v4.md`](pes-v4.md)）证明有状态 ES 执行与 P3-II-B 的增量语义描述同一条单连接运行：每个执行都有一条以其交付字节块为输入的 P3 增量路径，读取器状态、缓冲区、已交付与已消费字节、提交顺序一一对应，执行前缀可以停在等待中而不补出输入结束（`PESInc.pes37`）；在同一执行上增量前缀观察与 SD 结论同时成立（`PESInc.pes39`）；反方向上，以 `L` 写出前缀为输入、不以输入结束收尾的增量路径都能由执行重放（`PESInc.pes38`）。有状态合同只给出每个状态内的输出稳定性，不给出后继状态的稳定性：`PESInc.pesf02_gap` 的读取器满足合同、每个执行 SD 安全，但两种分段给出不同的增量观察。PES-III-A（[`docs/pes-v5.md`](pes-v5.md)）让写出方也带状态（输入由环境提供的 P3 对象），与有状态读取器在同一条连接上一起运行，执行记录写出方的状态、输入历史与输出历史：写出方在可达状态上满足写出契约、读取方满足有状态合同、两者相容时，双端执行 SD 安全，并且每个提交都是写出方实际运行中同一序号那一步的输出（`PESJoint.pes48`）；PES18 的无状态前端只保留语言上界，归属退化为“某个可达状态可能写出”，两状态写出方的见证说明两者不同（`PESJoint.pes41_gap`）；PES18、PES28 是无状态特例（`PESJoint.pes49_18`、`PESJoint.pes49_28`）。PES-F04（[`docs/pes-f001-review.md`](pes-f001-review.md)）给出两端都有状态的合成实例：写出方的输出依赖历史，读取方状态也发生变化，执行中有两次不同的提交，PES48 的结论成立且归属非平凡（`PESJointInstance.pesf04`、`PESJointInstance.pesf04_history`）。同一报告按 F001 的四个反馈事项审查跨层对应（PES-R01–R07）：没有发现定义错误，也没有发现需要重新打开 ES 或 SD 的一般性问题；差距在表达范围（响应方向、翻译器、多连接）与实现、版本证据。PES-III-B（[`docs/pes-v6.md`](pes-v6.md)）为双端执行定义系统边界上的外部观察（写出方取得的输入、提交、两端关闭），证明投影恰好保留输入序列、提交序列与关闭标志（`PESObs.pes54`）；在系统契约下，每条执行的外部观察满足一个以这些信息为观察对象、相对于写出方模型陈述的保证：写出方在观察到的输入上有一次运行，其输出视图延伸观察到的提交，并且任何前缀中的提交数不超过输入数（`PESObs.pes55`）；外部观察不能唯一恢复内部执行，也不能唯一确定交付量（`PESObs.pes56_nonunique`；消费位置与读取器状态的非唯一性目前没有证明，PES-F07），写出方确定时可以恢复写出方的输出与状态（`PESObs.pes56_ident`）；系统契约逐状态迁移为 ES 读取器合同（`PESObs.pes58`）。这些都是单向的可靠性结论，外部观察一致不推出实现精化。PES-III-C1（[`docs/pes-v7.md`](pes-v7.md)）把 P3-III-C1 的协议转换组件接到 `E2EContracts` 上：编解码同步合同 `c_sy_init`、`c_sy_step` 由互不提及对方的编码器、解码器组件合同与两个局部初始事实推出（`PESCodec.pes63`、`PESCodec.pes64`），条件是编码器合同覆盖全部字段列表，否则组件合同都成立而原合同可以不成立（`PESCodec.pes64_domain`）；`c_info` 被分解为客户端判定 Profile 的投影、正确性与全性（`PESCross.pes65_info`），`c_ctx` 被分解为两个局部合同与一个独立的跨组件意图合同（`PESCross.pes67_ctx`、`PESCross.pes67_ctx_cross`），`c_hv` 只得到等价改写（`PESCross.pes67_hv`），这三项不计为假设的消除；由这些组件合同、Profile 前提与其余 7 项原样保留的 ES 字段恢复 ES-FINAL 的全部四项结论（`PESMigrate.pes69_final`）。观察精化保持编解码的可靠性方向，不保持往返所需的全性（`PESCodec.pes68_echo_lost`）。完整缓冲翻译器 Profile 与 ES 路径只在输入消息层与抽象请求层单向对应（`PESTrans.pes66`）；接受与拒绝行为不一致，ES 会派发翻译器 Profile 拒绝的请求（`PESTrans.pes66_gap`，模型对应范围的差异，不是安全反例），输出序列没有对应，所以不能宣称 ES 完整缓冲执行精化翻译器 Profile。PES-III-C1-B（[`docs/pes-v8.md`](pes-v8.md)）研究合同的适用域：受限域上的合同加上“执行可达的输入都在域内”给出可达域上的合同（`PESDomain.pes73`），但不给出原来的全称合同（`PESDomain.pes75_not_global`）；由归纳不变量证明、每步只在当步标签上使用合同的执行定理只需要可达标签上的合同（`PESDomain.pes74`）；ES 的响应成帧只在代理规划的字段块上使用编解码合同（`PESDomain.pes74_pframes`、`PESDomain.pes74_components`），ES350 与 ES-FINAL 本身仍需要全称合同；P3-III-C1-B 的联合不变量迁移编解码合同的安全部分，不迁移解码成功这一存在部分（`PESJointInv.pes78_jinv`、`PESJointInv.pes78_not_field`）；跨层对应在每一层都传递性质时才能复合（`PESDomain.pes77`）。PES-III-C2-A（[`docs/pes-v9.md`](pes-v9.md)）引用 P3-III-C2-A 的流式翻译器与验证器组件：`c_mono`、`c_fin`、`c_iv` 在原始全称范围上由组件对参考对象的观察包含加一个存在性前提推出（`PESStream.pes83`、`PESStream.pes85`、`PESStream.pes86`；翻译器进展、确认实现 `fin` 两个前提不能去掉），由此构造原始的 `E2EContracts` 并恢复 ES-FINAL 的四项结论（`PESStreamMigrate.pes89_final`），来源矩阵中 DERIVED 从 6 项增至 9 项；`c_prefix` 只在 `fin` 产生的合法请求上由组件推出（`PESStream.pes84`），合法域形式严格弱于全称形式（`PESStream.pes88_prefix_strict`），这一受限定理单独保留、不计入已消解的字段；`c_lim` 不由四个流式合同决定（`PESStream.pes87`），仍是执行策略。PES-III-C2-B（[`docs/pes-v10.md`](pes-v10.md)）引用 P3-III-C2-B 的响应读取器与提前响应组件：`c_online` 与 `c_ef` 在原始全称范围上由组件对参考对象的观察包含加实现前提推出（`PESResp.pes95_online`、`PESResp.pes96`），全称入口恢复 ES-FINAL 的四项结论，只剩 `PrefixC` 与 `LimC` 作为 ES 字段前提（`PESEntry.pes99_final`），来源矩阵中 DERIVED 增至 11 项、ASSUMED 只剩 `c_prefix`；ES-FINAL 证明链对 `PrefixC` 的每次直接调用都在已有合法性证据的请求上，但冻结证明以全称形式为假设，原实例上全称形式的必要性尚未确定；把同一冻结定理实例化在“合法请求”这一请求类型上，可以不用全称 `PrefixC` 得到 ES-FINAL 的四项结论（`PESEntry.pes99_legal_final`），这些结论属于该实例，与原实例执行的对应没有证明。PES-III-D1（[`docs/pes-v11.md`](pes-v11.md)）证明了这一对应：执行状态中请求类型只出现在已验证请求一处，原实例的每一步都由合法请求实例在同一事件上的一步模拟（`PESExec.zstep_sim`），原实例的每个可达状态都对应后者的某个可达状态（`PESExec.zr_sim`），`SafeS` 沿对应迁移（`PESExec.safes_rel`）；于是在原实例上，把 `PrefixC` 换成合法域形式后 ES-FINAL 的四项结论仍然成立（`PESExec.pes109`），从组件合同出发也成立（`PESExecEntry.pes109_components`），这些结论的前提中不再有 ASSUMED 字段，只剩执行策略 `c_lim`；`c_prefix` 字段本身仍不能由组件推出。PES-III-D2（[`pes-v12.md`](pes-v12.md)）把合同矩阵分成两层：原始字段矩阵不变，`c_prefix` 仍为 ASSUMED；ES-FINAL 结论的依赖矩阵中没有 ASSUMED 字段，`c_prefix` 以合法域条件代替。同一阶段把 P3 的系统精化接到 PES 的外部观察保证上：双端执行写成一个以输入与提交为观察的 P3 系统，它的顺序观察恰好是双端执行的外部观察去掉关闭事件（`PESSys.pes113`），系统契约下它在顺序观察上包含于写出方与理想视图读取器的异步组合（`PESSys.pes112`）；`Guar` 只读输入与提交序列，`Causal` 对单条观察依赖交错顺序，但对整个系统等价于可见观察上的计数界（`PESSys.pes116_iff`），两者都沿可见观察包含迁移；由 P3 的异步分解与局部精化、参考系统与双端执行的观察对应、系统契约推出实现系统每条观察满足这两项保证（`PESSysEntry.pes119`），加上顺序条件后任何顺序观察性质都迁移（`PESSysEntry.pes119_ord`），合成实例走通从组件实现到可观察安全的五层链（`PESSysEntry.pes119_instance`）；内部 SD 安全与归属不能由观察包含推出，只在状态对应下对对应的参考执行成立（`PESSysEntry.pes119_state`）。PES-IV-A（[`pes-v13.md`](pes-v13.md)）独立构造了这一对应：对参考形状 `aseq P1 P2`，写出方对前端 Profile 的步模拟 `WSim`、读取器对后端 Profile 所消费写出的接受 `RAcc`、后端 Profile 输出与写出视图一致 `P2View` 以及系统契约推出 `StateCorr`，从而推出 `OrdCorr`、`ObsCorr`（`PESCorr.pes125_state`、`PESCorr.pes125`）；证明对运行归纳，左步对应一次写出，右步对应一次交付加一次读取，不枚举执行；观察包含于这样的缓冲组合的参考系统也得到对应（`PESCorr.pes126_ord`、`PESCorr.pes126_obs`）；统一定理的对应假设由此换成局部义务（`PESCorrEntry.pes129`、`PESCorrEntry.pes129_state`），并可从 P3-IV-A 的终态域观察包含出发（`PESCorrEntry.pes130_on`）；合成实例对任意多个请求成立（`PESCorrEntry.pes128_instance`）；`RAcc` 的接受部分是 Profile 契约不给出的局部接受存在性条件（不是活性性质，PES-F12）；关闭事件不在顺序观察中，构造只覆盖两端未关闭的执行（`PESCorr.pes127_close`）。PES-IV-B（[`pes-v14.md`](pes-v14.md)）把主线 PC 的链级模型接到这一入口：链的第二跳就是 PES 的写出方与读取方，nginx 的转发是写出方的输入，后端读取新增的提交是输出，转发从不被当作提交（`PESChain.cstep_got`）；后端满足 `ChainTrace` 原有的读取器合同、读取关系保持视图、被转发的写出满足接受条件时，链在 PES 观察下包含于缓冲组合（`PESChain.chain_aseq`），经 `pes130_on` 满足 `GuarE`、`CausalE`（`PESChain.pes138`）；对链满足 PC 符合性的实现在其域上得到同样结论（`PESChain.pes140_impl`）；RFC 后端除接受条件 `KA_s`（参考解析器整个接受被转发的写出且不关闭）外的前提都已证明（`PESChainInst.pes139_rfc`），主线 `ChainRun` 的两请求运行是非空联合实例（`PESChainInst.pes139`）；同一阶段按 PES-F12 把 `RAcc` 的接受部分定为局部接受存在性条件，不是活性性质。PES-IV-B-FINAL（[`pes-v15.md`](pes-v15.md)）用 P3 的组合实现定理代替这一符合性前提：nginx 连接级实现模型 `PCNgxConn.IStep` 与任何对 RFC 参考后端有 PC 证据的后端组合，在 nginx 环境与后端环境内、被转发请求满足参考解析器条件 `KA_s` 时，第二跳的 PES 观察满足 `GuarE` 与 `CausalE`（`PESNgxChain.pes143`），前提只有 nginx 的局部合同、配置条件与后端证据；在 P3 的联合执行见证上（两次转发、两次后端提交）结论成立（`PESNgxRfc.pes144`）；`KA_s` 是参考解析器的性质，与链模型后端的不关闭等价（`PESChainInst.ka_model`），不推出真实后端保持连接（PES-F13）。PES-IV-C（[`pes-v16.md`](pes-v16.md)，覆盖范围见 [`pes-coverage.md`](pes-coverage.md)）为 PES 1.0 冻结做审计，不新增大规模证明：按 Rocq 的 `Print All Dependencies`，`pes143`、`pes144` 经 P3 桥接中的 PC 链级符合性（`P3NgxChain.conn_backend_conforms`）进入 PES，证明项不引用 P3 的一般系统精化定理（`P3ADec.async_system_refines` 等），也不引用任何 ES 模块，这些只是理论架构上的关系（`scripts/pes-deps.py`）；`GuarE`、`CausalE`、`AttrE`、`Attr`、`SDSafeSt`、`EndToEndSafe` 的关系矩阵中，同一条双端执行上 `SDSafeSt` 推出 `Attr`（`PESRel.rel_sd_attr`），`Attr` 推出其观察上的 `GuarE`（`PESRel.rel_attr_guar`），观察层三个性质两两互不蕴含都有 Rocq 反例（`PESRel.rel_guar_not_causal` 等，`GuarE` 到 `AttrE` 在写出方确定时成立），观察到内部性质的方向仍开放，`EndToEndSafe` 与其余性质之间没有对象间的投影；84 条候选主陈述集中在统一入口（今 `PESFinal`），PES-O1–PES-O50 都有最终状态与后续归属（PC、MT 或后续版本），没有阻塞冻结的项。**PES 1.0 已冻结**（PES-FINAL，[`pes-final.md`](pes-final.md)）：统一入口 `PESFinal` 的 84 条主陈述、26 个核心定义与 154 个 PES 内部定义按 `Check`/`Print` 文字哈希冻结在 [`pes-v1-frozen.txt`](pes-v1-frozen.txt)，外部依赖逐项分类（由 P3、ES、INV、IL、IP、SD、Profile v1/v2 的冻结清单管理的 210 项，固定并继续跟随的 266 项核心理论定义，只记一层的 58 项 PC 实例），删除、新增、重复与文字改动都使 CI 失败；PC 新给出的 HAProxy 实现模型证据（`PCHapImpl.hap_stage_evidence`、`PCNgxHapStage.nh_stage_profile`）使 PES-O50 拆为四项：PC 证据已提供，P3 的代入已由 `PCFinal.pcf_p3o45` 完成（P3-O45 关闭），双实现模型的非空联合见证已由 `PCNgxHapStageRun.nh_stage_witness` 给出（P3-O44 关闭，PES-F15），只有 PES 的性质传递（`R_hap` 的 `ViewAgree`、HAProxy 后端上的 `SysC`、`RAcc` 与接受域条件）仍开放，归属未来的 PES 实例集成；PES 不再安排扩展阶段。

<!-- entry results-proved 1250 -->
- PES-F14、PES-F15、PES156–PES160（PES-FINAL）：PES 1.0 正式冻结；跨分支义务状态修正（P3-O44、P3-O45、PES-O50-1 至 O50-3 已完成）；PES-O50 按 PC 新证据拆分并与 P3-O44、O45 对齐；核心定义、主陈述与依赖闭包复核；含外部依赖边界的冻结清单与失败规则；统一入口 `PESFinal` 的公理审计与实际依赖审计；最终性质关系矩阵（等价、充分、条件、反例、未知、不可比）；冻结后的逻辑区别与研究分工；
- PES146–PES155（PES-IV-C）：核心定理与跨模块依赖清单；ES-FINAL 两张矩阵的最终核对；完整缓冲、流式、响应、合法域迁移的覆盖审计；六个安全性质的关系矩阵（含两条无条件蕴含与五个反例）；`pes143`、`pes144` 的实际证明依赖与理论架构关系的区分；前提、假设、条件与投影损失汇总；PES-O1–PES-O50 的最终状态与归属；面向 MT 的对应与不蕴含说明；入口文档声明审查；统一基线入口 `PESPreFreeze` 与候选冻结清单；
- PES-F13、PES141–PES145（PES-IV-B-FINAL）：`KA_s` 的三个命题（参考解析器、链模型后端、真实后端）的区分；P3 组合实现定理与 `pes140_impl` 的接口表；nginx 实现模型与 RFC 后端的具名可观察安全定理；P3 联合执行见证上的非空实例；最终依赖矩阵与四级成果；
- PES-F12、PES131–PES140（PES-IV-B）：接受存在性、进展与活性的区分；PC 链、P3 顺序观察与 PES `JSys` 的观察范围审计与事件分类；链到 PES 观察的按状态投影及其输入、提交对应；链的参考组件义务与来源；链在接受域上包含于缓冲组合；接入 `pes130_on`；链轨迹与 PC 符合性形式的联合定理；RFC 后端与 `ChainRun` 上的非空联合实例；
- PES121–PES130（PES-IV-A）：三种对应合同的关系审计；可局部证明的义务与系统结构、观察投影、实现证据的区分；初始对应；由局部步构造有限双端执行；由局部义务构造 `StateCorr`、`OrdCorr`；经观察包含的充分条件；关闭事件的观察范围；不枚举执行的无界合成实例；接入统一定理与 P3-IV-A 终态域连接；
- PES-F11、PES111–PES120（PES-III-D2）：双层合同矩阵（原始字段与 ES-FINAL 结论依赖）；双端执行作为 P3 系统及其顺序观察；系统契约下到写出方与视图读取器异步组合的顺序观察包含；`Guar`、`Causal`、归属各自依赖的观察信息与迁移条件；三种执行对应合同；从 P3 系统精化到 PES 可观察安全的统一定理与合成实例；
- PES101–PES110（PES-III-D1）：执行状态中请求类型的出现位置审计；合法请求实例到原实例的遗忘映射与各层单步模拟；可达状态对应；`SafeS` 的迁移；原实例上以合法域前缀合同恢复 ES-FINAL 的四项结论（合同记录形式与组件形式）；PES-O32、PES-O36 的最终状态；
- PES91–PES100（PES-III-C2-B）：响应读取与提前响应合同的陈述审计与组件投影；`c_online`、`c_ef` 由 P3-III-C2-B 的组件推出；ES-FINAL 证明链中 `PrefixC` 使用位置的审计；以合法请求为请求类型的实例化与合法域入口；两个统一入口；更新的来源矩阵；
- PES01–PES10（PES-I）：Profile 实现契约到 SD 边界安全的单跳统一定理；
- PES81–PES90（PES-III-C2-A）：四个流式合同的量化范围与组件投影；`c_mono`、`c_fin`、`c_iv` 由 P3-III-C2-A 的翻译器、验证器组件推出，`c_prefix` 的合法域受限推导与严格性反例，`c_lim` 的独立性，扩展的合同入口 `pes89`、`pes89_final`，更新的来源矩阵；
- PES71–PES80（PES-III-C1-B）：Profile 到 ES 合同迁移中的量化范围审计，组件合法域、执行可达域与合同量化域的区分，受限域合同的迁移条件与 ES 响应成帧上的实例，联合状态不变量对编解码合同安全部分的支持，四层观察关系及其复合；
- PES61–PES70（PES-III-C1）：16 项 ES 合同与 P3 对象的重新审计；编解码同步合同由独立的编码器、解码器组件合同推出及其适用域边界；`c_info`、`c_ctx`、`c_hv` 的归属与推导；精化下的保持；由组件合同构造合同记录并恢复 ES-FINAL 结论；完整缓冲翻译器的请求层对应与模型差异；来源矩阵；
- PES51–PES60（PES-III-B）：双端执行的外部观察投影、投影保留的信息、内部执行到外部观察的可靠性、非唯一性与写出方可辨识条件、系统契约到 ES 读取器合同的逐状态迁移；
- PES-F04、PES-R01–R07：两端都有状态的 PES48 合成实例；F001 跨层语义充分性审查（G1–G4 的基线与当前评价）；
- PES41–PES50（PES-III-A）：有状态写出方与双端单连接执行，写出历史与实际写出记录一致，双端 SD 安全与按实际运行的归属；
- PES31–PES40（PES-II-C）：有状态 ES 执行与 P3 增量语义的双向模拟及同一执行上的增量观察与 SD 安全；
- PES21–PES30（PES-II-B）：有状态读取器合同（可达状态上的 Profile v1 局部契约）到单跳 SD 安全，无状态特例退回 PES09；

<!-- entry roadmap-done 1850 -->
| Profile–执行–走私对应 PES-I（PES01–PES10） | 完成：Profile、ES、SD 接口审计；已有桥接盘点；类型与投影对应表；`E2EContracts` 16 项合同的分类（PROFILE 2、MIXED 2、COMPOSITION 5、EXECUTION 1、ENVIRONMENT 1、UNKNOWN 5）；执行历史到 SD 观察的映射及其适用域；定理状态审计；单跳 HTTP/1.1 统一定理 `pes09_h1`、`pes09_ext` 及边界；P3 所需的最小表达能力清单。没有修改任何冻结定义 | [`pes-v1.md`](pes-v1.md) |

<!-- entry roadmap-done 1860 -->
| Profile–执行–走私对应 PES-II-A（PES11–PES20，PES-F01） | 完成：PES06 分成合同自身证明状态与 Profile 推导状态两个维度；写出方模型审计；写出方语言投影与带输入记录的双组件执行；写出方契约 = 语言上界（`oeq` 下）；规范层面的组合关系 `CompatB`；由组件条件推出相容，`qw_ok`、`RecvL` 规范下自动成立；缩小写出语言与接收方精化下的保持；双组件统一定理 `pes18`；Pingora 前端实例与相容独立性见证 | [`pes-v2.md`](pes-v2.md) |

<!-- entry roadmap-done 1870 -->
| Profile–执行–走私对应 PES-II-B（PES21–PES30） | 完成：PES09、PES18 对固定读取器的依赖审计与不可描述见证；有状态读取方合同（归纳不变量形式）与可达状态；状态到参考 profile 的映射与共享上界；不变量保持（与可达状态形式等价）；可达状态上的读取忠实性；状态内稳定、跨状态不稳定；有状态执行到 `CompTrace` 的逐步对应；单跳 SD 安全 `pes28` 与写出方版本 `pes29_writer`；无状态特例与 PES09 的等价对应 | [`pes-v3.md`](pes-v3.md) |

<!-- entry roadmap-done 1880 -->
| Profile–执行–走私对应 PES-II-C（PES31–PES40，PES-F02） | 完成：`P3Inc.IStep` 与 `SStep` 的事件、状态对照；增量缓冲区与 `avail` 的对应；到达与交付、接受与提交的单步模拟；等待、拒绝、关闭与输入结束的对应范围；对应关系不变量；执行到增量前缀观察的投影 `pes37`；反向模拟 `pes38` 及其限制；同一执行上的统一定理 `pes39`；局部读取稳定性与增量迁移稳定性的差距见证 `pesf02_gap` | [`pes-v4.md`](pes-v4.md) |

<!-- entry roadmap-done 1890 -->
| Profile–执行–走私对应 PES-III-A（PES41–PES50） | 完成：PES18 无状态写出方假设的审计（语言上界不变、归属变弱，见证 `ws2`）；有状态写出方作为 P3 对象及其运行；可达状态上的写出方契约；写出历史与实际写出记录的对应不变量；局部写出契约推出全局语言上界；写出方一侧最弱的相容条件；双端有状态执行及到 `SExec` 的投影；双端单连接 SD 安全 `pes48`；PES18、PES28 的无状态特例 | [`pes-v5.md`](pes-v5.md) |

<!-- entry roadmap-done 1895 -->
| Profile–执行–走私对应 PES-F04、PES-R01–R07 | 完成：历史依赖的合成写出方 `wh` 与有状态读取方 `two_req` 的双端执行，PES48 实例化及历史依赖的非平凡性（PES-O20 已解决）；P3 与 ES 的事件、缓冲、等待、拒绝、关闭、EOF 对应审计；迁移允许、满足合同、定理覆盖三类执行的区分；`es_final` 与 16 项合同的复核；ES 到 SD 的投影审计；证据类别与外部证据需求；F001-G1 至 G4 的基线与当前评价（无定义错误，不需重新打开 ES、SD） | [`pes-f001-review.md`](pes-f001-review.md) |

<!-- entry roadmap-done 1897 -->
| Profile–执行–走私对应 PES-III-B（PES51–PES60，PES-F05、PES-F06、PES-F07） | 完成：`JExec`、`SExec`、ES-FINAL 的系统边界与观察对象审计；内部、接口与外部事件的区分；有限前缀上的外部观察 `ohist`；投影保留与隐藏的信息；内部执行到外部观察的可靠性 `pes55`；非唯一性见证与确定写出方的可辨识性；执行策略假设与组件合同的分层；系统契约到 ES 读取器合同的逐状态迁移；统一入口 `pes59`。PES-F05 更正 `pes46` 的方向，PES-F06 区分已有反例与未建立的蕴含 | [`pes-v6.md`](pes-v6.md) |

<!-- entry roadmap-done 1898 -->
| Profile–执行–走私对应 PES-III-C1（PES61–PES70，PES-F08、PES-F09） | 完成：16 项 ES 合同与 P3 对象的重新审计；`c_sy_init`、`c_sy_step` 由 P3-III-C1 的编码器、解码器组件合同推出（全集合法性），真子集合法性的反例；`c_info`、`c_ctx` 分解为局部义务与组合义务，`c_hv` 等价改写（PES-F08 的 `derivation_kind`）；精化下的保持；统一合同迁移定理恢复 ES-FINAL 全部结论；完整缓冲翻译器四层对应的区分（PES-F09）与模型差异；来源矩阵 |

<!-- entry roadmap-done 1990 -->
| Profile–执行–走私对应 PES-FINAL（PES-F14、PES156–PES160） | 完成，**PES 1.0 — FROZEN**：`PESFinal` 统一入口；冻结清单 `pes-v1-frozen.txt`（含外部依赖边界）；PES-O50 拆为 PC 证据（已提供）、P3 代入（`pcf_p3o45`）与联合见证（`nh_stage_witness`）已完成、PES 传递（归属未来的 PES 实例集成）；PES-F15 修正跨分支义务状态；不再安排扩展阶段 | [`pes-final.md`](pes-final.md) |

<!-- entry roadmap-done 1980 -->
| Profile–执行–走私对应 PES-IV-C（PES146–PES155） | 完成：PES 1.0 安全结论与依赖审计；`pes143`、`pes144` 的实际依赖经 PC 链级符合性进入，不用 P3 一般系统精化与 ES-FINAL；性质关系矩阵（`PESRel`）；统一入口 `PESPreFreeze` 与候选冻结清单；审计脚本 `scripts/pes-audit.sh`；PES-O1–O50 的最终归属 | [`pes-v16.md`](pes-v16.md)、[`pes-coverage.md`](pes-coverage.md) |

<!-- entry roadmap-done 1970 -->
| Profile–执行–走私对应 PES-F13、PES-IV-B-FINAL（PES141–PES145） | 完成：`KA_s` 是参考解析器性质（`ka_b_iff`、`ka_model`），与真实后端保持连接分开；`conn_backend_conforms` 实例化 `pes140_impl` 的符合性前提（`conn_rfc_conforms`）；nginx 实现模型与 RFC 后端的具名定理 `pes143`、任意后端形式 `pes143_any`；P3-144 联合执行上的实例 `pes144`；最终依赖矩阵；PES-O45 解决 | [`pes-v15.md`](pes-v15.md) |

<!-- entry roadmap-done 1960 -->
| Profile–执行–走私对应 PES-F12、PES-IV-B（PES131–PES140） | 完成：`RAcc` 是局部接受存在性条件（PES-F12）；PC 链、P3、PES 三方观察范围与事件分类；链的 PES 投影 `CSys`（转发为输入，后端新增提交为输出）；输入、提交对应；参考组件 `P1c`、`P2c`、`Wc` 与义务来源表；链在接受域上包含于 `aseq`（`chain_aseq`）；接入 `pes130_on`（`pes138`）；轨迹与 `ConformsOn` 形式（`pes140_trace`、`pes140_impl`）；RFC 后端实例 `pes139_rfc` 与 `ChainRun` 上的非空实例 `pes139`；FE、FG 的评估；PES-O44 在 Profile 层解决 | [`pes-v14.md`](pes-v14.md) |

<!-- entry roadmap-done 1950 -->
| Profile–执行–走私对应 PES-IV-A（PES121–PES130） | 完成：`StateCorr`、`OrdCorr`、`ObsCorr` 的关系与已有证明来源审计；局部义务 `WSim`、`RAcc`、`P2View` 与系统结构、观察投影、实现证据的区分；初始对应 `crel_init`；左步、右步到有限双端运行；由局部义务构造 `StateCorr` 与 `OrdCorr`（`pes125`，归纳证明，不枚举）；`OObsLe`、`VObsLe` 到缓冲组合的充分条件；关闭的观察范围（PES-O38 审计）；无界合成实例 `pes128_instance`；接入统一定理 `pes129` 与 P3-IV-A 终态域连接 `pes130_on`；PES-O39 对 `aseq` 形状解决 | [`pes-v13.md`](pes-v13.md) |

<!-- entry roadmap-done 1940 -->
| Profile–执行–走私对应 PES-F11、PES-III-D2（PES111–PES120） | 完成：双层合同矩阵（字段层 ASSUMED 1，结论层 ASSUMED 0、LEGAL_DOMAIN 1）；P3 系统、异步分解与 `SysC`、`JExec` 的接口审计；`JSys` 与顺序观察 `pes113`；系统契约下 `JSys` 包含于 `aseq W Vview`（`pes112`）；`Guar`、`Causal`、归属的观察依赖与迁移（`Causal` 在系统层由可见观察决定）；`ObsCorr`、`OrdCorr`、`StateCorr` 三种对应合同；统一定理 `pes119`、`pes119_ord`、`pes119_attr`、`pes119_state` 与五层合成实例 | [`pes-v12.md`](pes-v12.md) |

<!-- entry roadmap-done 1930 -->
| Profile–执行–走私对应 PES-III-D1（PES101–PES110） | 完成：执行状态中 `R` 的出现位置审计；遗忘映射与各层状态对应；合法性证据；初始状态、单步模拟与可达状态对应；`SafeS` 迁移；交付计数结论的量化范围（任意起点，无需合同）；原实例上的合法域安全入口 `pes109`、`pes109_components`；PES-O32（结论层面）与 PES-O36 解决 | [`pes-v11.md`](pes-v11.md) |

<!-- entry roadmap-done 1920 -->
| Profile–执行–走私对应 PES-III-C2-B（PES91–PES100） | 完成：`RdOnline`、`c_online`、`c_ef` 的陈述与使用审计；响应组件到 ES 参数的投影；`c_online`（空输入、内容等价、剩余输入）与 `c_ef` 由组件合同推出；`PrefixC` 在 ES-FINAL 证明链中的全部使用位置审计（PES-O32）；合法请求类型上的实例化与受限域辅助定理；全称入口 `pes99_final` 与合法域入口 `pes99_legal_final`；来源矩阵 DERIVED 11、DECOMPOSED 2、EQUIVALENT 1、ASSUMED 1、POLICY 1 | [`pes-v10.md`](pes-v10.md) |

<!-- entry roadmap-done 1910 -->
| Profile–执行–走私对应 PES-III-C2-A（PES81–PES90） | 完成：四个流式合同的量化范围、语义所有者与依赖审计；P3 流式组件到 ES 参数的投影；`c_mono`、`c_fin`、`c_iv` 由组件合同推出（原始全称范围）；`c_prefix` 只在合法请求域上推出，合法域形式严格弱于全称形式；`c_lim` 独立于四个组件合同；合同入口 `pes89` 恢复原始 `E2EContracts` 与 ES-FINAL 结论；来源矩阵 DERIVED 9、DECOMPOSED 2、EQUIVALENT 1、ASSUMED 3、POLICY 1 | [`pes-v9.md`](pes-v9.md) |

<!-- entry roadmap-done 1906 -->
| Profile–执行–走私对应 PES-III-C1-B（PES71–PES80） | 完成：量化范围审计；三种输入域；受限域合同到可达域合同的迁移及其不能提升为全称合同；归纳不变量下只需可达标签上的合同，ES 响应成帧的受限域版本；联合状态不变量迁移编解码合同的安全部分；四层观察关系与复合条件；合成编解码器上的验证 |

<!-- entry roadmap-coverage 2550 -->
| Profile–执行–走私对应 PES-III-C 及以后 | 把 ES350 链改写为受限域版本（PES-O30）、编解码组件合同的适用域义务（PES-O25，已缩小到代理规划的块 `PlanOk`）、编码器选择的投影（PES-O26）、跨组件意图合同 `XIntent` 的来源（PES-O27）、翻译器 Profile 与 ES 路径的字节层对应（PES-O28）、`KBy` 下的合同保持（PES-O29）；`c_online` 的活性方向与 `kp`（PES-O37）、`iv` 投影前提的弱化（PES-O33）、流式与响应组件合同的实现证据（PES-O35）；关闭事件不在 P3 顺序观察中（PES-O38）、一般参考系统的执行对应（PES-O42，`aseq` 形状已由 PES-IV-A 构造）、`RAcc` 接受义务的实现证据与弱化（PES-O43）、参考解析器在一般转发后不要求关闭（PES-O46）、真实后端保持连接（PES-O49）、HAProxy 作为后端（PES-O50：PC 实现模型证据、P3 代入与联合见证已完成；PES 传递归属未来的 PES 实例集成）、第一跳或两跳合成的 PES 系统（PES-O47）、时序下界性质的迁移（PES-O48）、`pes112` 的反方向（PES-O40）、实现系统自身状态上的内部性质（PES-O41）；ES-FINAL 的外部观察投影（PES-O2）、读取器状态的可辨识条件（PES-O22）、有状态读取器接入 ES-FINAL 合同记录（PES-O23）、观察上的完整性方向（PES-O24）；写出方输出形状的扩展（不写、拆分、拒绝，PES-O19）、PES 结果登记到资产登记表（PES-O21）；输入结束的对应（PES-O16）、反向模拟的完整性（PES-O17）、刻画满足 `PFStable` 的合同实例（PES-O18 剩余部分）；非确定读取器状态（PES-O11）、Profile v2 逐状态契约（PES-O13）；P3 到 ES 的统一迁移；Profile → ES 合同迁移（PES06 中尚未建立的 12 项，依赖 P3）；偏差写方的相容（PES-O3 剩余部分）、写出方 Profile（PES-O8）、前端读取侧（PES-O9）、相容条件的最弱性（PES-O5、PES-O10 的读取方一侧）；连接池（PES-O1）与 ES350 的 SD 观察投影（PES-O2）放到后续阶段 | [`pes-v1.md`](pes-v1.md) PES10、[`pes-v2.md`](pes-v2.md) PES20、[`pes-v3.md`](pes-v3.md) PES30、[`pes-v4.md`](pes-v4.md) PES40、[`pes-v5.md`](pes-v5.md) PES50、[`pes-f001-review.md`](pes-f001-review.md)、[`pes-v6.md`](pes-v6.md) PES60 |

<!-- entry limitations-scope 2960 -->
| PES-I、PES-II-A、PES-II-B、PES-II-C、PES-III-A、PES-F04、PES-III-B、PES-III-C1、PES-III-C1-B、PES-III-C2-A、PES-III-C2-B、PES-III-D1、PES-III-D2、PES-IV-A、PES-IV-B、PES-IV-B-FINAL、PES-IV-C、PES-FINAL | 统一定理只在单跳 HTTP/1.1 请求方向（`CompTrace`）中成立：一个前端、一条连接、一个后端；有状态读取器要求每个状态的读取是确定的函数（`Graph`），等待更多输入时状态不变，读取器状态只属于一条连接；与 P3 增量语义的对应不包括输入结束（ES 中后端读不到 EOF），反向模拟只覆盖写出在前的执行；相容条件 `CompatB` 是两个规范之间的组合前提，只对 `qw_ok`、`RecvL` 写出规范证明了自动成立；写出方没有参数化的 Profile，写出方契约只是语言上界；有状态写出方每个输入恰好产生一个写出，不能不写、拆分或拒绝，输入类型是任意的，没有接到读取客户端请求的那一跳；两端都有状态的实例（`PESJointInstance.pesf04`）只用合成组件；F001 审查只按四个事项的标题评价理论覆盖范围，不含实验事实；外部观察只为双端执行定义（输入、提交、关闭），是模型中的系统边界，不是网络或日志观察，观察上的保证是单向的可靠性，不推出实现精化，ES-FINAL 没有外部观察投影；`E2EContracts` 中 12 项合同不能由现有 Profile 推出；流式字段中 `c_prefix` 只在合法请求域上由组件推出，全称入口 `pes99` 仍以全称 `PrefixC` 为前提，合法域入口 `pes99_legal_final` 的结论属于以合法请求为请求类型的实例，原实例上的合法域结论 `pes109` 依赖从原实例到该实例的单向模拟，`c_prefix` 字段本身仍是假设（结论层面以合法域条件代替），`c_lim` 是执行策略；P3 系统精化到 PES 可观察安全的统一定理中，参考系统与双端执行的对应只对缓冲组合形状 `aseq P1 P2` 由局部义务构造（前端每个消息恰好一次写出，后端每次读取恰好消费一次写出，读取器接受是独立的局部接受存在性条件），其他形状的参考系统仍以对应为假设，接到 PC 链时只处理第二跳（nginx 到后端），结论依赖后端读取器合同、读取关系保持视图与接受条件 `KA_s`（参考解析器的性质，只在 `ChainRun` 与 P3 联合执行见证上计算检查），实现层对 nginx 连接级实现模型由 P3 的组合实现定理给出 PC 符合性，后端证据仍是前提（RFC 参考后端上是自反的模型事实），`KA_s` 是参考解析器的性质，不是真实后端保持连接的证据，`GuarE`、`CausalE` 不是完整的 SD 安全定理（观察层性质不推出对应执行的 `Attr`、`SDSafeSt`，这一方向开放；`EndToEndSafe` 与它们之间没有投影），具名定理的证明不使用 P3 的一般系统精化与 ES-FINAL（“不使用”不表示不必要），PES 1.0 冻结的是这些带前提的陈述，不含 HAProxy 后端的实例（PES-O50 归属 PC 集成），`RAcc` 只是局部接受存在性条件，不给出活性，P3 顺序观察不含关闭事件，内部 SD 安全与归属只对对应的参考执行陈述，不对实现系统自身的状态陈述；响应合同只有安全方向，不保证响应被读出，也不约束 `kp`；ES350 路径没有到 SD 观察的投影；模型中的实现 `I` 与真实程序的一致性是外部义务（O9） | [`pes-v1.md`](pes-v1.md) PES08、PES10，[`pes-v3.md`](pes-v3.md) PES30，[`pes-v5.md`](pes-v5.md) PES50，[`pes-f001-review.md`](pes-f001-review.md)，[`pes-v6.md`](pes-v6.md) PES60 |

<!-- entry architecture-graph 2250 -->
    PES["Profile–执行–走私对应 PES<br/>接口与桥接审计、合同分类、单跳统一定理"] -->|已证：pes09_h1、pes09_ext、pes06_contracts（复用 ILSD、CompTrace、ESE2E）| H
    C -->|已证：Profile 契约是 pes09 的前提| PES
    P3 -->|已证：PC 链级符合性 conn_backend_conforms → pes143、pes144（nginx 第二跳的 GuarE、CausalE）| PES

<!-- entry architecture-relations 6850 -->
| Profile 实现契约 → ES 读取器合同 → SD 边界安全（单跳 HTTP/1.1） | 已证（条件：良构、相容条件 `CompatB`）；相容条件不能去掉 | `PESH1.pes09_h1`、`PESH1.pes09_ext`、`PESH1.pes_faithful`、`PESH1.pes_stable`、`PESH1.contract_not_compat` | PES-I：Profile v1/v2 的实现契约（可靠方向，实现可以拒绝或等待）在前端写出语言与 profile 上界相容时推出 `faithful_tr` 与 `NoDiscard`，良构性推出 `accept_stable`，再经 `ILSD.sd_safe_me` 得到 SD 结论，见 [`pes-v1.md`](pes-v1.md) PES09 |
| 写出方契约 + 读取方 Profile 契约 → SD 边界安全（双组件，单连接 HTTP/1.1） | 已证（条件：两个规范相容；`qw_ok`、`RecvL` 规范下无条件） | `PESWriter.pes18`、`PESWriter.pes18_rfc`、`PESWriter.compat_of_components`、`PESWriter.compat_independent` | PES-II-A：执行中的写出都是前端实现在已记录输入上的输出；结论包含每个提交来自同一序号输入上的前端输出，见 [`pes-v2.md`](pes-v2.md) |
| 有状态读取方合同 → SD 边界安全（单跳 HTTP/1.1） | 已证（条件：可达状态满足局部契约、共享上界 `b`、`CompatB b L`）；无状态特例与 PES09 等价 | `PESState.pes28`、`PESState.pes29_writer`、`PESState.scontract_iff`、`PESState.pes29`、`PESState.pes21_not_h1` | PES-II-B：读取器状态用 P3-I 的 `SP` 给出，每一步投影为当前状态读取器下的 `CompTrace.Step`，SD 结论在消费记录上，见 [`pes-v3.md`](pes-v3.md) |
| 有状态 ES 执行 ↔ P3 增量语义（单连接） | 已证：正向（每个执行有对应的增量路径）、反向（`L` 写出前缀上、不以输入结束收尾的增量路径可由执行重放）；不是等价 | `PESInc.pes37`、`PESInc.pes38`、`PESInc.pes39`、`PESInc.pesf02_gap` | PES-II-C：缓冲区即 `avail`，到达即交付，接受即提交；同一执行上增量前缀观察与 `SDSafeSt` 同时成立，见 [`pes-v4.md`](pes-v4.md) |
| 有状态写出方契约 + 有状态读取方合同 → SD 边界安全（双端，单连接 HTTP/1.1） | 已证（条件：写出方可达状态上的契约 `WSContract W Lw`、读取方 `SContract`、`CompatB b Lw`）；“存在与 `b` 相容的写出方契约”与 `CompatB b (WOut W)` 等价，写出方契约单独不推出相容（`PESJointInstance.pesf05_contract_not_compat`） | `PESJoint.pes48`、`PESJoint.pes44`、`PESJoint.pes46`、`PESJoint.pes41_gap`、`PESJoint.pes49_18`、`PESJoint.pes49_28`、`PESJointInstance.pesf04` | PES-III-A：双端执行记录写出方状态与输入、输出历史，已发送写出就是这些输出；第 `n` 个提交来自实际运行的第 `n` 步，见 [`pes-v5.md`](pes-v5.md) |
| 系统契约 + 双端执行 → 外部观察上的保证（单连接 HTTP/1.1） | 已证（单向可靠性；条件：`SysC`）；投影保留输入、提交与关闭，不确定内部执行 | `PESObs.pes54`、`PESObs.pes55`、`PESObs.pes56_nonunique`、`PESObs.pes56_ident`、`PESObs.pes58`、`PESObs.pes59` | PES-III-B：保证只引用观察中保留的信息；外部观察一致不推出实现精化，见 [`pes-v6.md`](pes-v6.md) |
| P3 异步系统精化 + 观察对应 + 系统契约 → 实现系统的外部观察保证（单连接 HTTP/1.1） | 已证（单向；条件：`ADecomp`、局部 `KStep` 精化、`AJointInv`、`AConf`、`ObsCorr`、`SysC`；顺序形式另需 `OrdDec`、`OrdCorr`）；`Causal` 在系统层由可见观察决定；内部性质只在状态对应下对参考执行成立 | `PESSys.pes113`、`PESSys.pes112`、`PESSys.pes116_iff`、`PESSysEntry.pes119`、`PESSysEntry.pes119_ord`、`PESSysEntry.pes119_state`、`PESSysEntry.pes119_instance` | PES-III-D2：见 [`pes-v12.md`](pes-v12.md) |
| 局部义务（`WSim`、`RAcc`、`P2View`）+ 系统契约 → 缓冲组合与双端执行的对应 → 实现系统的外部观察保证（单连接 HTTP/1.1） | 已证（单向；参考形状 `aseq P1 P2`；归纳构造，不枚举）；一般参考系统只有经观察包含的充分条件 | `PESCorr.pes125_state`、`PESCorr.pes125`、`PESCorr.pes126_obs`、`PESCorrEntry.pes129`、`PESCorrEntry.pes130_on`、`PESCorrEntry.pes128_instance` | PES-IV-A：PES-O39 对 `aseq` 形状解决，见 [`pes-v13.md`](pes-v13.md) |
| PC 链（nginx Profile ‖ 后端）的 PC 符合性 + 后端读取器合同 + 接受条件 → 第二跳上的 PES 可观察保证 | 已证（单向；Profile 层；实现层以 `ConformsOn` 为前提）；RFC 后端除接受条件 `KA_s` 外的前提已证 | `PESChain.chain_aseq`、`PESChain.pes138`、`PESChain.pes140_impl`、`PESChainInst.pes139_rfc`、`PESChainInst.pes139` | PES-IV-B：转发是写出方输入，提交只来自后端读取，见 [`pes-v14.md`](pes-v14.md) |
| nginx 实现模型 `IStep` ‖ 有 PC 证据的后端 → 第二跳上的 PES 可观察保证 | 已证（单向；前提：nginx 局部合同、配置、后端 `Evidence`、`KA` 域）；RFC 参考后端上有非空联合实例 | `PESNgxChain.pes143`、`PESNgxChain.pes143_any`、`PESNgxRfc.pes144` | PES-IV-B-FINAL：C 源码到 `IStep` 仍是人工审计，见 [`pes-v15.md`](pes-v15.md) |
| 双端执行上的 `SDSafeSt`、`Attr` ↔ 其顺序观察上的 `GuarE`、`CausalE`、`AttrE` | `SDSafeSt` ⇒ `Attr` ⇒ `GuarE` 已证（无条件）；观察层三者两两不蕴含（Rocq 反例；`GuarE` ⇒ `AttrE` 在 `WDet` 下成立）；观察到内部性质 OPEN；与 `EndToEndSafe` 无投影 | `PESRel.rel_sd_attr`、`PESRel.rel_attr_guar`、`PESRel.rel_sd_guar`、`PESRel.rel_guar_not_causal`、`PESRel.rel_causal_not_guar`、`PESRel.rel_attr_not_guar`、`PESRel.rel_attr_not_causal`、`PESRel.rel_causal_not_attr` | PES-IV-C PES149，见 [`pes-v16.md`](pes-v16.md) |
| 编码器、解码器组件合同 → ES 编解码同步合同 `c_sy_init`、`c_sy_step` | 已证（单向；条件：编码器合同覆盖全部字段列表、两端从参考初始表开始）；合法性为真子集时有反例 | `PESCodec.pes61_sy_seq`、`PESCodec.pes63`、`PESCodec.pes64`、`PESCodec.pes64_fields`、`PESCodec.pes64_domain`、`PESCodec.pes64_http` | PES-III-C1：两个组件合同互不提及对方；适用域义务 PES-O25，见 [`pes-v7.md`](pes-v7.md) |
| 组件合同 + Profile 前提 + 其余 7 项 ES 字段 → ES-FINAL 全部结论 | 已证（单向；`c_ctx` 另需跨组件意图合同 `XIntent`） | `PESMigrate.pes69`、`PESMigrate.pes69_final`、`PESCross.pes65_info`、`PESCross.pes67_ctx`、`PESCross.pes67_hv` | PES-III-C1：ES-FINAL 定义不变；有状态读取器未迁移（PES-O23） |
| 受限域合同 + 可达输入在域内 → 可达域上的合同；ES 响应成帧 | 已证（单向）；不推出全称合同；ES350、ES-FINAL 仍需要全称合同 | `PESDomain.pes73`、`PESDomain.pes74`、`PESDomain.pes74_pframes`、`PESDomain.pes74_components`、`PESDomain.pes75_not_global` | PES-III-C1-B：PES-O30，见 [`pes-v8.md`](pes-v8.md) |
| 编解码联合不变量（P3-III-C1-B）→ 编解码合同的安全部分 | 已证（单向）；不给出解码成功 | `PESJointInv.pes78_jinv`、`PESJointInv.pes78_reach`、`PESJointInv.pes78_not_field` | PES-III-C1-B：存在部分仍需解码器完整性 |
| 完整缓冲翻译器 Profile ↔ ES 完整缓冲路径 | 输入消息层、抽象请求层单向对应已证；接受与拒绝行为不一致；输出序列未对应 | `PESTrans.pes66`、`PESTrans.pes66_pos`、`PESTrans.pes66_gap` | PES-III-C1：模型差异，PES-O28 |
| Profile 实现契约 → ES350 合同记录 | 已证 4/16 项；其余 12 项为组合、执行、环境或 UNKNOWN | `PESContracts.pes06_contracts`、`PESH1.pes_faith`、`PESH1.pes_stab` | 后端请求读取器的四项合同由 Profile 推出，编解码、响应方向、流式翻译与验证的合同不能由现有 Profile 推出，见 [`pes-v1.md`](pes-v1.md) PES06 |

<!-- entry guide-concepts 5950 -->
| Profile 契约与写出语言相容 | `PESH1.PContract`、`PESH1.CompatB`、`PESH1.ReadSound`、`PESH1.impl_mr` | 实现的接受都按 `b` 之下某个 profile 的读法读（可靠方向）；`b` 之下的 profile 接受写出时读到的就是写出本身；`impl_mr` 把实现的解析结果投影为 ES 读取器 |

| 有状态读取方合同 | `PESState.SContract`、`PESState.LocalC`、`PESState.SExec`、`PESState.SDSafeSt` | 存在归纳不变量 `J`：初始成立、沿继续读取的步保持、蕴含该状态的读取器满足 `prof s` 的 `PContract` 且 `prof s ≤ b`；有状态执行在读取时做一次 P3 转移；SD 结论在消费记录上陈述 |

| 有状态执行与增量路径的对应 | `PESInc.Corr`、`PESInc.dch`、`PESInc.BInv`、`PESInc.LSuffix` | `dch` 是执行中后端打开期间交付的字节块；`Corr` 要求 P3 状态等于读取器状态、P3 缓冲区等于 `avail`、块拼起来等于已交付前缀、接受的请求序列等于提交序列、P3 不处于输入结束 |

| 有状态写出方与双端执行 | `PESJoint.WSContract`、`PESJoint.WOut`、`PESJoint.JExec`、`PESJoint.Hist`、`PESJoint.WHist`、`PESJoint.Attr` | 写出方是输入由环境提供的 P3 对象；契约要求可达状态的每个输出在 `oeq` 下属于 `Lw`；双端执行的写出与中止各是写出方的一次迁移，记录输入与输出；`Hist` 说已发送写出就是这些输出（或去掉被中止的最后一个），`WHist` 说写出方状态是在记录输入上实际运行到的状态 |

| 外部观察与系统契约 | `PESObs.xo`、`PESObs.ohist`、`PESObs.SysC`、`PESObs.Guar`、`PESObs.Causal` | 外部观察是写出方取得的输入、提交、两端关闭；`ohist` 由执行前后状态逐步计算；`SysC` 是写出方契约、读取方合同与相容条件；`Guar` 与 `Causal` 只引用观察中的输入与提交 |

| 编解码 Profile 与 ES 参数 | `PESCodec.ProjEnc`、`PESCodec.ProjDec`、`PESCodec.EncInit`、`PESCodec.DecInit`、`PESMigrate.CodecContracts`、`PESCross.XIntent`、`PESCross.HvRefines` | `ProjEnc`、`ProjDec` 把 Profile 的每一步映到 ES 函数的一步（只给出可靠性）；`EncInit`、`DecInit` 是两端各自从参考初始表开始；`CodecContracts` 是 P3-III-C1 的编码器、解码器组件合同加两个初始事实；`XIntent` 是派发方与读取方之间的跨组件意图合同；`HvRefines` 是前端验证器对首部解析的精化 |

<!-- entry guide-paths 7900 -->

### Profile–执行–走私对应

<!-- entry guide-paths 7910 -->

1. [`pes-v1.md`](pes-v1.md)：PES-I 阶段报告。PES06 是 `E2EContracts` 16 项合同的分类表，PES07 是执行到 SD 观察的映射表，PES09 是统一定理的陈述与证明链，PES10 是 P3 所需的表达能力清单与待证义务。

<!-- entry guide-paths 7920 -->
2. `theories/PESH1.v`：单跳 HTTP/1.1 统一定理 `pes09_h1`、`pes09_ext`，读取器合同的推导，非空性与边界见证。

<!-- entry guide-paths 7930 -->
3. `theories/PESContracts.v`：`E2EContracts` 中由 Profile 推出的四项与 `pes06_contracts`。

<!-- entry guide-paths 7940 -->
4. [`pes-v2.md`](pes-v2.md)：PES-II-A。PES13 是写出方契约，PES14、PES15 是规范层面的相容关系及其由组件条件推出，PES18 是双组件统一定理，PES19 是非空实例与前提审计。代码在 `theories/PESWriter.v`。

<!-- entry guide-paths 7950 -->
5. [`pes-v3.md`](pes-v3.md)：PES-II-B。PES22 是有状态合同，PES24、PES25 是可达状态上的契约与忠实性，PES27 是有状态执行与 `CompTrace` 的对应，PES28 是单跳 SD 安全，PES29 是无状态特例。代码在 `theories/PESState.v`。

<!-- entry guide-paths 7960 -->
6. [`pes-v4.md`](pes-v4.md)：PES-II-C。PES31 是事件与状态对照表，PES35 是对应范围，PES37、PES38 是两个方向的模拟，PES39 是同一执行上的统一定理，PES-F02 是稳定性差距。代码在 `theories/PESInc.v`。

<!-- entry guide-paths 7970 -->
7. [`pes-v5.md`](pes-v5.md)：PES-III-A。PES41 是对 PES18 无状态写出方假设的审计，PES43 是写出方契约，PES44 是写出历史与实际写出记录的对应，PES47 是双端执行，PES48 是双端 SD 安全与归属，PES49 是无状态特例。代码在 `theories/PESJoint.v`。

<!-- entry guide-paths 7980 -->
8. [`pes-f001-review.md`](pes-f001-review.md)：PES-F04 与 PES-R01–R07。第一部分是两端都有状态的 PES48 实例（代码在 `theories/PESJointInstance.v`），第二部分是 F001 跨层审查，PES-R07 是 G1–G4 的评价（字段由 `scripts/check-pes-review.py` 检查）。

<!-- entry guide-paths 7990 -->
9. [`pes-v6.md`](pes-v6.md)：PES-III-B。PES52 是内部、接口与外部事件的区分，PES54 是投影保留与隐藏的信息，PES55 是可靠性，PES56 是非唯一性与可辨识条件，PES57 是策略假设与组件合同的分层，PES59 是统一入口。代码在 `theories/PESObs.v`。

<!-- entry theorems-lines 2800 -->

## 26. Profile–执行–走私对应 PES-I（PES01–PES10）

见 [`pes-v1.md`](pes-v1.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESH1.pes_faithful`、`PESH1.pes_nodiscard` | 实现的读取器忠实于写出且不丢弃剩余字节（ES 的 `faithful_tr`） | `Contract all_inputs I b`、`CompatB b L` |
| `PESH1.pes_stable` | 实现的读取器接受稳定（ES 的 `accept_stable`） | `WellFormed I` |
| `PESH1.pes09_h1` | 单跳执行的提交是写出视图的前缀，SD 轨迹 `ProvFree P_h1`，`HopSI`、`Exclusive`、无 `BoundaryViolation`，消息记录等于消费记录 | `PContract I b`、`CompatB b L`、`ExecH1 I L` |
| `PESH1.pes09_ext` | 同上，Profile v2 扩展契约 | `PContractExt D S Mr I b`、`CompatB b L`、`ReadSoundOn (gamma D S) Mr L` |
| `PESH1.compatB_of_ilp`、`PESH1.compatB_ok` | IL 的持久语言 `ILp fam_spec`、发送方的 `qw_ok` 蕴含相容条件 | — |
| `PESH1.pes09_spec` | 非空：任意 RFC profile 与 `qw_ok` 写出是实例 | — |
| `PESH1.contract_not_compat` | 反例：`spec strict` 满足契约，对相容条件外的写出读出不同的请求 | — |
| `PESH1.pes_vacuous` | 拒绝一切的实现满足全部前提，从不提交（结论只是安全性质） | — |
| `PESH1.pes_faith`、`PESH1.pes_stab` | 流式后端合同 `Faith`、`Stab` | 同 `pes_faithful`，翻译的合法输出是 `L` 中的写出 |
| `PESContracts.pes06_contracts` | `E2EContracts` 由 Profile 前提与其余 12 项合同得到 | 同上 |
| `PESContracts.pes06_es_final` | 两条路径的每个可达状态 `EndToEndSafe`（`ESFinal.es_final`），后端读取器是实现 `I` | 同上 |

<!-- entry theorems-lines 2810 -->

## 27. Profile–执行–走私对应 PES-II-A（PES11–PES20）

见 [`pes-v2.md`](pes-v2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESWriter.exec_inputs` | 写出属于前端语言的执行都可以补上逐项输入记录 | — |
| `PESWriter.wcontract_iff` | 写出方契约恰是语言上界 `WLang F ⊆ Sat Lw` | — |
| `PESWriter.compatB_sat`、`PESWriter.compat_of_components` | 相容在 `oeq` 下闭合；写出方契约与规范相容推出实现语言相容 | — |
| `PESWriter.compat_rfc_writer`、`PESWriter.compat_recv_writer` | 写出规范为 `qw_ok` 或 `RecvL` 时与每个 profile 上界相容 | — |
| `PESWriter.compatB_antitone`、`PESWriter.compatB_below`、`PESWriter.compatB_lenient` | 缩小写出语言、收紧读取方上界都保持相容；在 `lenient` 相容即处处相容 | — |
| `PESWriter.pcontract_up`、`PESWriter.contract_refine` | 放宽上界、接受更少而读法相同的实现都保持读取方契约 | — |
| `PESWriter.pes18` | 双组件执行 `SDSafeH1`，每个提交是前端在同一序号输入上的输出的视图 | `WContract F Lw`、`PContract B b`、`CompatB b Lw` |
| `PESWriter.pes18_rfc` | 同上，无相容前提 | `WContract F qw_ok`、`PContract B b` |
| `PESWriter.pes19_pingora` | Pingora 前端模型与任意 RFC profile 后端 | — |
| `PESWriter.compat_independent` | 两个组件各自满足契约而不相容 | — |

<!-- entry theorems-lines 2910 -->

## 28. Profile–执行–走私对应 PES-II-B（PES21–PES30）

见 [`pes-v3.md`](pes-v3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESState.pes21_not_h1`、`PESState.pes21_not_fb` | `two_req strict` 的一次执行的投影对任何 `I`、`L'` 都不是 `ExecH1 I L'`，也不是任何 `ExecFB` | — |
| `PESState.scontract_live`、`PESState.scontract_iff` | 归纳形式的有状态合同等价于每个可达状态满足局部契约且在上界之下 | — |
| `PESState.tighten_below` | 继续读取不放宽 profile 时，共享上界化归到初始状态 | `Tighten prof` |
| `PESState.live_faithful`、`PESState.live_reads` | 可达状态的读取器忠实、稳定、不丢弃，接受写出时读出该写出 | `SContract P prof b`、`CompatB b L` |
| `PESState.live_accept_stable`、`PESState.cross_state_unstable` | 状态内接受稳定；`keep1 strict` 满足合同但跨状态不稳定 | `SContract P prof b` |
| `PESState.sexec_live`、`PESState.sstep_h1`、`PESState.pes27` | 执行中的读取器状态可达；每一步是当前状态读取器下的 `CompTrace.Step` | `SContract P prof b` |
| `PESState.pes28` | 有状态执行 `SDSafeSt`：前缀、`ProvFree P_h1`、`HopSI`、`Exclusive`、无 `BoundaryViolation` | `SContract P prof b`、`CompatB b L`、`SExec P L` |
| `PESState.pes28_two_req` | PES21 的执行是实例 | — |
| `PESState.pes29_writer` | 双组件版本，提交来自前端在同一序号输入上的输出 | `WContract F Lw`、`SContract P prof b`、`CompatB b Lw` |
| `PESState.stateless_exec`、`PESState.exec_stateless`、`PESState.pes29` | `of_parser I` 的有状态执行恰是 `ExecH1 I L`，有状态合同恰是 `PContract I b` | — |
| `PESState.pes29_sd`、`PESState.pes29_via_pes28` | `SDSafeH1` 蕴含 `SDSafeSt`；PES09 的安全结论经 `pes28` 得到 | `PContract I b`、`CompatB b L` |

<!-- entry theorems-lines 2920 -->

## 29. Profile–执行–走私对应 PES-II-C（PES31–PES40，PES-F02）

见 [`pes-v4.md`](pes-v4.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESInc.binv_step`、`PESInc.corr_consumed` | 位置、交付、线路长度的不变量；已交付前缀 = 已消费前缀 ++ P3 缓冲区 | — |
| `PESInc.deliver_facts`、`PESInc.consume_facts`、`PESInc.read_facts` | 交付把块接在 `avail` 后；接受后 `avail` 恰是剩余字节 | 读取消费前缀 |
| `PESInc.sim_step` | 一个 ES 步由到达与输出两个 P3 事件匹配，`Corr` 保持 | `LSuffix P` |
| `PESInc.pes37`、`PESInc.pes37_ipobs` | 每个有状态执行都有以其交付块为输入的增量路径与增量前缀观察，提交序列等于接受序列 | `LSuffix P` |
| `PESInc.pes38` | 以 `L` 写出前缀为输入、不以输入结束收尾的增量路径都能由执行重放 | `LSuffix P`、写出属于 `L` |
| `PESInc.pes39` | 同一执行上：增量路径、`Corr`、`IPObs`、`SDSafeSt` | `SContract P prof b`、`CompatB b L` |
| `PESInc.pes39_complete`、`PESInc.pes39_pf`、`PESInc.pes39_complete_via_pf`、`PESInc.pes39_simpl` | 观察也是已交付字节上的完整输入前缀观察 | 另加 `IStable P`、活状态 `PFStable` 或 `SImplContract P Q`，后端打开 |
| `PESInc.scontract_ostable`、`PESInc.pipe_not_fstable` | 合同推出活状态 `OStable`、`OutputDet`；`pipe strict` 的初始状态不 `FStable`、不 `PFStable` | `SContract P prof b` |
| `PESInc.scontract_outdet` | 活状态输出唯一 | `SContract P prof b` |
| `PESInc.pesf02_gap`、`PESInc.pipe_safe` | `pipe strict` 满足合同与相容、每个执行 SD 安全，但不 `IStable`，两种分段观察不同 | — |

<!-- entry theorems-lines 2930 -->

## 32. Profile–执行–走私对应 PES-III-A（PES41–PES50）

见 [`pes-v5.md`](pes-v5.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESJoint.pes41_bound`、`PESJoint.pes41_sound` | 写出方与其无状态影子 `WRel` 的语言上界相同；每次运行是影子的运行 | — |
| `PESJoint.pes41_gap` | 两状态写出方 `ws2` 的影子接受 `[w_short; w_short]`，但没有运行产生它 | — |
| `PESJoint.srun_wrun`、`PESJoint.sobs_wrun`、`PESJoint.wreach_iff`、`PESJoint.wrun_nth` | `WRun` 与 P3 的 `SRun`、`SObs`、可达状态一致；第 `n` 个输出来自前 `n` 个输入运行到的状态 | — |
| `PESJoint.wscontract_iff`、`PESJoint.wscontract_live` | 写出方契约 ⇔ `WOut W ⊆ Sat Lw` | — |
| `PESJoint.pes44`、`PESJoint.pes44_sobs`、`PESJoint.pes44_wire` | 双端执行中写出方状态是在记录输入上的实际运行终点，已发送写出是记录输出（或去掉被中止的最后一个），线路是输出字节的前缀 | — |
| `PESJoint.pes45`、`PESJoint.pes45_joint` | 运行与执行的全部输出、已发送写出都在 `Sat Lw` 中 | `WSContract W Lw` |
| `PESJoint.pes46` | `CompatB b (WOut W) ⇔ ∃ Lw. WSContract W Lw ∧ CompatB b Lw` | — |
| `PESJoint.pes47`、`PESJoint.pes47_sat` | 双端执行投影为读取方的 `SExec B (WOut W)`（契约下为 `Sat Lw`） | — |
| `PESJoint.pes48`、`PESJoint.pes48_wout` | `SDSafeSt`，且第 `n` 个提交是实际运行第 `n` 步在第 `n` 个记录输入上的输出 | `WSContract W Lw`、`SContract B prof b`、`CompatB b Lw` |
| `PESJoint.pes48_instance` | 有两个提交的双端执行实例 | — |
| `PESJoint.wscontract_of_rel`、`PESJoint.pes49_lift`、`PESJoint.pes49_fb`、`PESJoint.pes49_of_fb` | 无状态写出方下契约即 `WContract F`；双端执行与 `ExecFB F I` 在轨迹层面互相对应 | — |
| `PESJoint.pes49_18`、`PESJoint.pes49_28` | PES18、PES28 由 PES48 推出 | 与 PES18、PES28 相同 |

<!-- entry theorems-lines 2940 -->

## 33. Profile–执行–走私对应 PES-F04（两端有状态的实例）

见 [`pes-f001-review.md`](pes-f001-review.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESJointInstance.wh_not_stateless` | 合成写出方 `wh` 的观察不等于任何无状态写出方的观察 | — |
| `PESJointInstance.wh_contract`、`PESJointInstance.wh_wout` | `WSContract wh qw_ok`；`WOut wh` 恰是 `{w_ok, w_b}` | — |
| `PESJointInstance.jh_exec` | 写出方与 `two_req strict` 的六步双端执行，两端状态都变化，两次提交 | — |
| `PESJointInstance.pesf04` | 该执行上 `SDSafeSt`、`Attr`、`SObs wh [tt; tt] [w_ok; w_b]` | 经 `PESJoint.pes48` |
| `PESJointInstance.pesf05_contract_not_compat` | `ws2` 满足写出方契约（上界 `{w_ok, w_short}`），但 `CompatB strict (WOut ws2)` 不成立：写出方契约单独不推出相容 | — |
| `PESJointInstance.pesf04_history` | 两次提交不同；同一输入在两个状态下输出不同；第二次提交归属于第一个输入之后的状态 | — |

<!-- entry theorems-lines 2950 -->

## 34. Profile–执行–走私对应 PES-III-B（PES51–PES60）

见 [`pes-v6.md`](pes-v6.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESObs.jstep_shape`、`PESObs.xobs_counts` | 一步只增加输入或只增加提交；关闭标志单调 | — |
| `PESObs.pes54` | 外部观察保留输入序列、提交序列与两端关闭标志 | `JExec` |
| `PESObs.pes55` | 外部观察满足 `Guar`（写出方在观察到的输入上有运行，其输出视图延伸观察到的提交）与 `Causal`（任何前缀中提交数不超过输入数） | `SysC`、`JExec` |
| `PESObs.pes56_nonunique`、`PESObs.wh_det` | 两条执行外部观察相同、交付量不同；其写出方是确定的 | — |
| `PESObs.pes56_ident` | 写出方确定时，观察相同的执行有相同的写出方输出与状态 | `WDet` |
| `PESObs.pes58` | 系统契约逐状态迁移为 ES 读取器合同（`faithful_tr`、`accept_stable`、`NoDiscard`） | `SysC`、`JExec` |
| 流式翻译器、验证器组件合同 → `c_mono`、`c_fin`、`c_iv` → `E2EContracts`、ES-FINAL | 已证（全称范围；条件：对参考对象 `TrRef`、`VRef` 的观察包含，翻译器进展、确认实现 `fin`、`iv` 投影）；`c_prefix` 只在合法请求域上 | `PESStream.pes83`、`PESStream.pes85`、`PESStream.pes86`、`PESStream.pes84`、`PESStream.pes88_prefix_strict`、`PESStreamMigrate.pes89_final` | PES-III-C2-A：组件来自 P3-III-C2-A；受限域定理单独保留，不计入已消解的字段，见 [`pes-v9.md`](pes-v9.md) |
| 响应读取器、提前响应组件合同 → `c_online`、`c_ef` → `E2EContracts`、ES-FINAL | 已证（全称范围；条件：对参考对象 `RdRef`、`ERef` 的观察包含，`RdReal`、`EfReal`）；合法域入口在以合法请求为请求类型的实例上不需要全称 `PrefixC` | `PESResp.pes95_online`、`PESResp.pes96`、`PESEntry.pes99_final`、`PESEntry.pes99_legal_final`、`PESEntry.prefixc_RL` | PES-III-C2-B：组件来自 P3-III-C2-B；`PrefixC` 使用位置审计见 [`pes-v10.md`](pes-v10.md) PES97 |
| 合法请求实例 ↔ 原实例的执行对应 → 原实例上的 ES-FINAL（`PrefixC` 只在合法请求上） | 已证（单向模拟：原实例的每一步与可达状态都由合法请求实例对应；不含安全性质的对应关系） | `PESExec.zstep_sim`、`PESExec.zr_sim`、`PESExec.safes_rel`、`PESExec.pes109`、`PESExecEntry.pes109_components` | PES-III-D1：冻结定理在合法请求实例上使用，结论经对应搬回原实例，见 [`pes-v11.md`](pes-v11.md) |
| `PESObs.pes59` | 统一入口：内部 `SDSafeSt`、`Attr`；对应；可观察的 `Guar`、`Causal` | `SysC`、`JExec` |

<!-- entry guide-paths 7995 -->
10. [`pes-v7.md`](pes-v7.md)：PES-III-C1。PES61 是 16 项字段与 P3 对象的重新审计，PES63、PES64 是编解码同步合同由组件合同推出及其适用域，PES65、PES67 是 `c_info`、`c_ctx`、`c_hv` 的归属，PES66 是翻译器与 ES 路径的对应与差异，PES68 是精化下的保持，PES69 是统一合同迁移定理，PES70 是来源矩阵。代码在 `theories/PESCodec.v`、`theories/PESCross.v`、`theories/PESTrans.v`、`theories/PESMigrate.v`。

<!-- entry theorems-lines 2999 -->

## 35. Profile–执行–走私对应 PES-III-C1（PES61–PES70）

见 [`pes-v7.md`](pes-v7.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESCodec.pes61_sy_seq` | `c_sy_init ∧ c_sy_step` 等价于 P3 的 `SyncOn`（合法性取全集） | — |
| `PESCodec.pes61_echo`、`PESCodec.pes61_http` | `SyncOn` 时编解码组合回显每个有限序列；已有 HTTP 编解码实例 | `SyncOn` |
| `PESCodec.pes62_enc_sobs`、`PESCodec.pes62_dec_sobs` | 投影时 Profile 的每个有限观察是 ES 函数的计算结果 | `ProjEnc`、`ProjDec` |
| `PESCodec.pes62_vacuous`、`PESCodec.pes62_nondet` | 投影不给出全性；非函数的编码器 Profile 不投影 | — |
| `PESCodec.pes63` | 两端各自从参考初始表开始 ⇒ `c_sy_init` | `EncInit`、`DecInit` |
| `PESCodec.pes64`、`PESCodec.pes64_on` | 编码器、解码器组件合同 ⇒ `c_sy_step`（全集合法性）；真子集时只得到受限版本 | `EncContract`、`DecContract` |
| `PESCodec.pes64_fields`、`PESCodec.pes64_http` | 两项字段与编解码恒等；已有 HTTP 编解码实例 | 组件合同、初始事实 |
| `PESCodec.pes64_domain` | 合法性为真子集时组件合同都成立而 `c_sy_step` 失败 | — |
| `PESCodec.pes68_dec_trace`、`PESCodec.pes68_echo_lost` | 轨迹包含保持可靠性投影；轨迹包含与逐步模拟都不保持回显 | — |
| `PESCross.pes65_info`、`PESCross.pes65_info_total` | 判定 Profile 的投影、正确性与全性 ⇒ `c_info`；全性不能去掉 | `ProjInfo`、`InfoCorrect`、`TotalAt` |
| `PESCross.pes67_ctx`、`PESCross.pes67_ctx_cross` | 两个局部合同加跨组件意图合同 ⇒ `c_ctx`；只有局部合同不够 | `LCtxD`、`LCtxR`、`XIntent` |
| `PESCross.pes67_hv`、`PESCross.pes67_hv_not_local` | `c_hv` 等价于验证器对首部解析的精化；不是验证器单独的性质 | — |
| `PESTrans.pes66`、`PESTrans.pes66_pos` | ES 完整缓冲路径的每个派发对应翻译器 Profile 在来源消息上的一步观察；正实例 | 可达执行 |
| `PESTrans.pes66_gap` | 已有执行派发了翻译器 Profile 拒绝的请求 | — |
| `PESMigrate.pes69`、`PESMigrate.pes69_final` | 组件合同、Profile 前提与其余 7 项 ES 字段 ⇒ `E2EContracts` 与 ES-FINAL 的全部四项结论 | 见 PES69 |

<!-- entry guide-paths 8010 -->
11. [`pes-v8.md`](pes-v8.md)：PES-III-C1-B。PES71、PES72 是量化范围与三种输入域，PES73–PES75 是受限域合同的迁移及其与原合同的关系，PES74 含 ES 响应成帧的受限域版本，PES76、PES77 是四层观察与复合，PES78 是联合不变量，PES79 是合成验证。代码在 `theories/PESDomain.v`、`theories/PESJointInv.v`。

<!-- entry theorems-lines 3010 -->

## 37. Profile–执行–走私对应 PES-III-C1-B（PES71–PES80）

见 [`pes-v8.md`](pes-v8.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESDomain.pes73`、`PESDomain.pes75_not_global` | 受限域合同与“可达输入在域内”给出可达域上的合同；不给出全称合同 | — |
| `PESDomain.pes74`、`PESDomain.pes74_dom_needed` | 归纳不变量证明的执行定理只需要可达步骤标签上的合同；去掉可达性事实不成立 | `inv_init`、`inv_step` |
| `PESDomain.canon_rpc_on`、`PESDomain.pes74_pframes` | ES 响应成帧（`ESXSync.canon_rpc`、`ESXSync.pframes_rpc`）在编解码合同只对规划的块成立时仍成立 | `BlocksOk`、`PlanOk` |
| `PESDomain.pes74_components` | 由 P3-III-C1 的组件合同（合法域 `Ok`）得到上一条 | `EncContract`、`DecContract`、`PlanOk` |
| `PESDomain.pes79` | 合成编解码器：全称合同不成立，受限形式仍能成帧并重放 | — |
| `PESDomain.pes77`、`PESDomain.pes77_layer` | 每层都传递性质时复合对应传递性质；一层一致不推出另一层一致 | — |
| `PESJointInv.pes78_jinv`、`PESJointInv.pes78_jinv_contract`、`PESJointInv.pes78_reach` | `SyAbs` 是编码器、解码器组合的联合不变量，可达状态都同步 | 编码器合同、解码器可靠性或完整性、初始事实 |
| `PESJointInv.pes78_not_field` | 不解码的解码器：联合不变量与逐步精化恒等都成立，`c_sy_step` 不成立 | — |

<!-- entry guide-paths 8020 -->
12. [`pes-v9.md`](pes-v9.md)：PES-III-C2-A。PES81、PES82 是四个流式合同的量化范围与组件投影，PES83–PES86 是由组件推出的四个字段（`c_prefix` 只在合法域上），PES87 是 `c_lim` 的独立性，PES88 是合法域、可达域与全称合同的关系，PES89 是扩展的合同入口，PES90 是更新的来源矩阵。代码在 `theories/PESStream.v`、`theories/PESStreamMigrate.v`。

<!-- entry theorems-lines 3020 -->

## 39. Profile–执行–走私对应 PES-III-C2-A（PES81–PES90）

见 [`pes-v9.md`](pes-v9.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESStream.pes83`、`PESStream.pes83_hdet` | 翻译器观察包含于 `TrRef Tp` 且有进展 ⇒ `c_mono`（全称）；首部决定的翻译器满足前提 | `SObsLe`、`TProg` |
| `PESStream.pes84`、`PESStream.pes84_pp` | 翻译器部分、完整输出合同 ⇒ 合法请求上的 `PrefixC`（`PrefixL`）与 ES281 的结论 | `TFullSound`、`TFullProg`、`FinC` |
| `PESStream.pes84_all` | 每个请求都合法时得到全称 `PrefixC` | `∀q, Legal q` |
| `PESStream.pes85`、`PESStream.pes85_ref_iff` | 验证器观察包含于 `VRef` 且确认实现 `fin` ⇒ `c_fin`（全称）；参考验证器上二者等价 | `SObsLe`、`FinReal` |
| `PESStream.pes86` | 验证器观察包含于 `VRef`、`iv` 是验证器接受集的投影 ⇒ `c_iv`（全称） | `SObsLe`、`IvOf` |
| `PESStream.pes87` | 四个流式合同成立时 `LimC` 可成立也可不成立 | — |
| `PESStream.prefixc_l`、`PESStream.pp_pr_on`、`PESStream.pes88_prefix_strict` | 全称 ⇒ 合法域形式；合法域形式足以给出 ES281；反之不成立 | — |
| `PESStreamMigrate.pes89`、`PESStreamMigrate.pes89_final` | 原组件合同、流式组件合同与其余 4 项 ES 字段（含全称 `PrefixC`）⇒ `E2EContracts` 与 ES-FINAL 的全部四项结论 | 见 PES89 |

<!-- entry guide-paths 8030 -->
13. [`pes-v10.md`](pes-v10.md)：PES-III-C2-B。PES91、PES92 是响应合同的审计与组件投影，PES93–PES96 是 `c_online`、`c_ef` 的推导，PES97 是 `PrefixC` 使用位置的审计表，PES98 是合法请求类型上的实例化，PES99 是两个统一入口，PES100 是更新的来源矩阵。代码在 `theories/PESResp.v`、`theories/PESEntry.v`。

<!-- entry theorems-lines 3030 -->

## 40. Profile–执行–走私对应 PES-III-C2-B（PES91–PES100）

见 [`pes-v10.md`](pes-v10.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESResp.pes93`、`PESResp.pes94`、`PESResp.pes95` | 读取器观察包含于 `RdRef` 且实现 `rd` ⇒ 空输入无响应、内容等价、剩余输入保持 | `SObsLe`、`RdReal` |
| `PESResp.pes95_online`、`PESResp.pes95_ref_iff` | 同上 ⇒ `RdOnline`（`c_online`）；参考读取器上前提与 `RdOnline` 等价 | `RdSuffix`（等价） |
| `PESResp.pes96`、`PESResp.pes96_ref_iff` | 提前响应组件不在空输入上响应且实现 `ef` ⇒ `c_ef`；参考对象上等价 | `ENoEmpty`、`EfReal` |
| `PESEntry.prefixc_RL` | `R` 上的 `PrefixL` 等价于合法请求类型 `RL` 上的 `PrefixC` | — |
| `PESEntry.pes99`、`PESEntry.pes99_final` | 原组件合同、流式与响应组件合同、`PrefixC`、`LimC` ⇒ `E2EContracts` 与 ES-FINAL 的全部四项结论 | 见 PES99 |
| `PESEntry.pes99_legal`、`PESEntry.pes99_legal_final` | 同上，以翻译器完整输出合同代替 `PrefixC` ⇒ 请求类型为 `RL` 的实例上的 `E2EContracts` 与四项结论 | 见 PES99；与原实例的对应未证明 |

<!-- entry guide-paths 8040 -->
14. [`pes-v11.md`](pes-v11.md)：PES-III-D1。PES101 是执行状态中请求类型的出现位置，PES102–PES106 是遗忘映射、状态对应、单步模拟与可达状态，PES107 是 `SafeS` 的迁移，PES108 是交付计数结论的量化范围，PES109 是原实例上的合法域安全入口，PES110 是矩阵与未决义务的最终状态。代码在 `theories/PESExec.v`、`theories/PESExecEntry.v`。

<!-- entry theorems-lines 3060 -->

## 43. Profile–执行–走私对应 PES-III-D1（PES101–PES110）

见 [`pes-v11.md`](pes-v11.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESExec.lstep_sim`、`PESExec.rstep_sim`、`PESExec.sstep_sim`、`PESExec.zstep_sim` | 原实例的每一步由合法请求实例在同一事件上的一步模拟，对应保持 | 状态对应 |
| `PESExec.zr_sim` | 原实例的每个可达状态对应合法请求实例的某个可达状态 | — |
| `PESExec.safes_rel`、`PESExec.pes107` | `SafeS` 沿对应迁移；原实例每个可达状态满足 `SafeS` | `PrefixL` 与其余流式合同 |
| `PESExec.pes109`、`PESExec.contractsL_of` | 原实例上 ES-FINAL 的四项结论；原合同记录推出合法域记录 | `E2EContractsL` |
| `PESExecEntry.pes109_components` | 由组件合同得到原实例上 ES-FINAL 的四项结论，不假设全称 `PrefixC` | 组件合同、`LimC` |

<!-- entry guide-paths 8050 -->
15. [`pes-v12.md`](pes-v12.md)：PES-F11、PES-III-D2。PES-F11 是双层合同矩阵，PES111–PES112 是语义接口与 `JExec`、`aseq` 的对应，PES113 是双端执行的顺序观察，PES114 是各性质依赖的观察信息，PES115–PES117 是 `Guar`、`Causal`、归属的迁移，PES118 是执行对应合同，PES119 是统一定理与合成实例，PES120 是汇总。代码在 `theories/PESSys.v`、`theories/PESSysEntry.v`。

<!-- entry theorems-lines 3070 -->

## 44. Profile–执行–走私对应 PES-III-D2（PES111–PES120）

见 [`pes-v12.md`](pes-v12.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESSys.pes113` | `JSys` 的顺序观察恰好是双端执行的外部观察去掉关闭事件 | — |
| `PESSys.pes112` | `JSys` 在顺序观察上包含于 `aseq W Vview` | `SysC` |
| `PESSys.pes114_guar`、`PESSys.pes114_causal` | `Guar`、`Causal` 与顺序观察上的形式等价 | — |
| `PESSys.pes116_iff`、`PESSys.pes116` | 系统级 `Causal` 等价于可见观察上的计数界；沿 `VObsLe` 迁移 | — |
| `PESSys.pes115`、`PESSys.pes115_writer` | 系统级 `Guar` 沿 `VObsLe` 迁移；跨写出方模型需要 `SObsLe Wq Wp` | — |
| `PESSys.pes117_det`、`PESSys.pes117_transfer`、`PESSys.pes117_internal` | 确定写出方上 `Guar` 给出观察层归属；归属的迁移；状态对应下参考执行的 SD 安全与归属 | `WDet`；`StateCorr`、`SysC` |
| `PESSysEntry.pes119`、`PESSysEntry.pes119_ord` | 实现系统的每条顺序观察满足 `Guar`、`Causal`；顺序形式下 `JSys` 的任何顺序性质迁移 | P3 异步精化、`ObsCorr`（或 `OrdDec`、`OrdCorr`）、`SysC` |
| `PESSysEntry.pes119_instance` | 合成五层链：组件实现、局部精化、异步分解、系统精化、顺序观察对应到 PES 可观察安全 | — |

<!-- entry guide-paths 8060 -->
16. [`pes-v13.md`](pes-v13.md)：PES-IV-A。PES121–PES122 是对应合同的关系审计与前提来源，PES123–PES125 是由局部义务构造 `StateCorr`、`OrdCorr`，PES126 是经观察包含的充分条件，PES127 是关闭事件的观察范围，PES128 是不枚举的合成实例，PES129–PES130 是接入统一定理与 P3-IV-A。代码在 `theories/PESCorr.v`、`theories/PESCorrEntry.v`。

<!-- entry theorems-lines 3085 -->

## 46. Profile–执行–走私对应 PES-IV-A（PES121–PES130）

见 [`pes-v13.md`](pes-v13.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESCorr.crel_init`、`PESCorr.crel_left`、`PESCorr.crel_right` | 初始对应；缓冲组合的左步对应一次写出，右步对应一次交付加一次读取 | `WSim`、`RAcc`、`P2View`、`SysC` |
| `PESCorr.pes124` | 缓冲组合的每条有限运行有输入、提交相同的双端执行，SD 安全且有归属 | 同上 |
| `PESCorr.pes125_state`、`PESCorr.pes125` | `StateCorr (aseq P1 P2)`、`OrdCorr (aseq P1 P2)` | 同上 |
| `PESCorr.pes126_ord`、`PESCorr.pes126_obs` | 参考系统 `Q` 得到 `OrdCorr`、`ObsCorr` | 同上，以及 `OObsLe Q (aseq P1 P2)`（或 `VObsLe`） |
| `PESCorr.pes127_close` | 只有后端关闭的执行与初始状态有相同的顺序观察 | — |
| `PESCorrEntry.pes129`、`PESCorrEntry.pes129_vis`、`PESCorrEntry.pes129_state` | 实现系统的顺序观察满足 `Guar`、`Causal`，`JSys` 的顺序性质迁移；每条运行有对应的 SD 安全执行 | P3 异步精化、局部义务、`SysC`（顺序形式另需 `OrdDec`） |
| `PESCorrEntry.pes130_on` | 终态域 `D` 上包含于 `JSys`，并满足 `Guar`、`Causal` | `OObsLeOn I (aseq P1 P2) D`、局部义务、`SysC` |
| `PESCorrEntry.pes128_instance`、`PESCorrEntry.pes128_state` | 无界合成实例：对每个 `k`，`k` 个请求的观察存在并满足 PES 保证 | — |

<!-- entry guide-paths 8070 -->
17. [`pes-v14.md`](pes-v14.md)：PES-F12、PES-IV-B。PES-F12 区分接受存在性、进展与活性，PES131–PES132 是 PC 链、P3 与 PES 的观察范围与事件分类，PES133–PES134 是链的 PES 投影，PES135–PES137 是参考组件义务、来源与链到缓冲组合的包含，PES138 接入 `pes130_on`，PES139 是 RFC 后端与非空实例，PES140 是联合定理、依赖链与缺口。代码在 `theories/PESChain.v`、`theories/PESChainInst.v`。

<!-- entry theorems-lines 3100 -->

## 48. Profile–执行–走私对应 PES-F12、PES-IV-B（PES131–PES140）

见 [`pes-v14.md`](pes-v14.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESChain.cstep_fwd`、`PESChain.cstep_got`、`PESChain.crun_counts` | 链的 PES 投影：输入是转发，第二跳写出是其 `fwdf` 像；输出是后端新增提交的视图；转发不是提交 | — |
| `PESChain.chain_aseq` | 链在接受域 `DKA` 上顺序观察包含于 `aseq P1c P2c` | 后端 `faithful_tr`、`accept_stable`、`ViewAgree` |
| `PESChain.pes138` | 链在 `DKA` 上包含于 `JSys Wc B`，每条观察满足 `GuarE`、`CausalE` | 同上，以及 `RAcc`、`SysC` |
| `PESChain.pes140_trace`、`PESChain.pes140_impl` | 链轨迹、以及对链满足 PC 符合性的实现轨迹的 PES 投影满足 `GuarE`、`CausalE` | 同上，以及被转发请求满足 `KA`；实现层另需 `ConformsOn` |
| `PESChainInst.pes139_rfc` | RFC 后端与严格参考读取器上的链满足 PES138 的结论 | 接受条件 `KA_s`（域） |
| `PESChainInst.pes139` | `ChainRun` 的两请求运行：两个输入、两个输出，满足 `GuarE`、`CausalE` | — |

<!-- entry guide-paths 8095 -->
20. [`pes-final.md`](pes-final.md)：PES 1.0 正式版本（FROZEN）。PES-F14 是 PES-O50 按 PC 新证据的拆分，PES157 是冻结清单的外部依赖边界与版本变更规则，PES159 是最终性质关系矩阵，PES160 是冻结后必须保留的逻辑区别与研究分工。入口是 `implementations/nginx/bridge/PESFinal.v`，清单是 [`pes-v1-frozen.txt`](pes-v1-frozen.txt)，审计是 `scripts/pes-audit.sh`。

<!-- entry guide-paths 8090 -->
19. [`pes-v16.md`](pes-v16.md)：PES-IV-C，PES 1.0 冻结前的审计。PES146 是定理清单，PES147 是 ES-FINAL 矩阵核对，PES149 是性质关系矩阵（`theories/PESRel.v`），PES150 是 `pes143`、`pes144` 的实际证明依赖（`scripts/pes-deps.py`、`docs/pes-deps.txt`），PES152 是 PES-O1–O50 的归属，PES155 是统一入口 `implementations/nginx/bridge/PESPreFreeze.v` 与候选冻结清单（`scripts/pes-freeze.py`、`docs/pes-v1-candidate.txt`）；覆盖范围见 [`pes-coverage.md`](pes-coverage.md)；统一审计是 `scripts/pes-audit.sh`。

<!-- entry guide-paths 8080 -->
18. [`pes-v15.md`](pes-v15.md)：PES-F13、PES-IV-B-FINAL。PES-F13 区分 `KA_s` 的三个命题，PES141–PES142 是接口表与复用的 RFC 结论，PES143 是 nginx 实现模型与 RFC 后端的具名定理，PES144 是联合执行见证上的实例，PES145 是最终依赖矩阵与四级成果。代码在 `implementations/nginx/bridge/PESNgxChain.v`、`implementations/nginx/bridge/PESNgxRfc.v`。

<!-- entry theorems-lines 3156 -->

## 55. Profile–执行–走私对应 PES-F13、PES-IV-B-FINAL（PES141–PES145）

见 [`pes-v15.md`](pes-v15.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESChainInst.ka_b_iff`、`PESChainInst.ka_model` | `KA_s` 可判定；与链模型后端 `spec_full_mr strict` 单独读取转发时整个接受且不关闭等价 | — |
| `PESNgxChain.conn_rfc_conforms` | nginx 实现模型与有证据的后端组合对链（RFC 后端）满足 PC 符合性 | nginx 局部合同、配置、后端 `Evidence` |
| `PESNgxChain.pes143`、`PESNgxChain.pes143_any` | 组合的每条域内运行，被转发请求满足 `KA_s` 时，PES 观察满足 `GuarE`、`CausalE` | 同上；任意后端形式另需读取器合同、`ViewAgree`、`RAcc`、`SysC` |
| `PESNgxRfc.pes144` | P3 联合执行见证：nginx 环境内，两次转发、两次提交，`KA_s` 成立，`GuarE`、`CausalE` 成立 | — |

<!-- entry theorems-lines 3157 -->

## 56. Profile–执行–走私对应 PES-IV-C（PES146–PES155）

见 [`pes-v16.md`](pes-v16.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESRel.rel_sd_attr` | 同一条双端执行上，`SDSafeSt` 推出 `Attr` | `JExec` |
| `PESRel.rel_attr_guar`、`PESRel.rel_sd_guar` | 双端执行上的 `Attr`（从而 `SDSafeSt`）推出其顺序观察上的 `GuarE` | `JExec` |
| `PESRel.rel_guar_not_causal`、`PESRel.rel_causal_not_guar` | `GuarE`、`CausalE` 互不蕴含（反例） | — |
| `PESRel.rel_attr_not_guar`、`PESRel.rel_attr_not_causal`、`PESRel.rel_causal_not_attr` | `AttrE` 不推出 `GuarE`、`CausalE`，`CausalE` 不推出 `AttrE`（反例） | — |
| `PESPreFreeze`（今 `PESFinal`）的 84 个别名 | PES01–PES155 的候选主陈述，统一入口 | — |

<!-- entry theorems-lines 3160 -->

## 57. Profile–执行–走私对应 PES-FINAL（PES-F14、PES156–PES160）

见 [`pes-final.md`](pes-final.md)。本阶段没有新定理：冻结 `PESFinal` 的 84 条主陈述（PES01–PES155），清单为 [`pes-v1-frozen.txt`](pes-v1-frozen.txt)。

| 入口 | 内容 | 条件 |
| --- | --- | --- |
| `PESFinal` 的 84 个别名 | PES 1.0 冻结的主陈述，每个闭合 | 各自原定理的前提 |

