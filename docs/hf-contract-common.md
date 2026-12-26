# HF-L3 共用语义的外部依赖契约

适用于客户端、源站和代理，缓存条款适用于实际承担缓存职责的角色。下文的检查是接入验收要求。此次仅静态核对声明，未运行具体实现。实施方应固定库、策略、扩展定义的版本，提供同一次交换的原始字节、配置、事件和输出，使复核者能独立重放。涉及凭据时使用隔离的测试身份。

## 服务身份和源的权威性

- **输入**　[HFAuthority.world](../theories/HFAuthority.v) 的 `w_address : refid -> Addr -> Prop`、`w_future : bytes -> Addr -> Prop` 取自地址解释和解析结果，`w_alternative : origin -> Addr -> nat -> Prop` 需有该源的声明，`w_pinned : Cert -> origin -> Prop` 需有专门配置。保存实际通道的地址、端口、主机、共享状态和对端证书。解析结果、替代服务和固定信任分别取证。
- **验证器**　[HFExternal.interface](../theories/HFExternal.v) 要求对所有证书和参考身份有 `w_valid W cert ref <-> service cert ref`。提交非空锚集、包含证书有效性检查的 `chain : list Anchor -> Cert -> Prop`、只取有类型 SAN 的 `names : Cert -> list refid`，以及 `idna`、`verify_dns` 两个 `bytes -> bytes -> Prop` 关系。记录 IDNA 转换、信任策略与 RFC 6125 §6 的 DNS 匹配选项，绑定本次验证时刻和证书链。
- **HTTP 义务**　从请求源用 `HFAuthority.identity` 取参考身份。HTTPS 即使改连替代目的地也须对原始源检查 `Authoritative`。IP 只匹配同一组 4 或 16 个字节。禁用 CN 替代。按 `CertStep` 检查失败后的确认、报错、日志和自动客户端策略，用户确认本身不能证明 `Verified`。
- **验收与缺口**　用仅有 CN、DNS SAN 写成 IP、错误锚、多层通配、替代主机证书重放成功和失败路径。`HFExternal.secured` 依赖输入关系，无法检出恒真的链或 DNS 判断。[HFCoreCompletion.validation_contract](../theories/HFCoreCompletion.v) 另要求原参考名满足 `dns_match`。若 IDNA 改变字节，须证明参考名已规范化并核对通配策略，两个契约不能直接互推。

## 目标 URI 和字段内引用

- **输入**　[HFTargetUri.inbound](../theories/HFTargetUri.v) 接收可信配置或网关给出的 `in_fixed : option scheme`、实际 `in_secured : bool`、缺少 authority 时的 `in_default : option bytes`。提供配置来源、原请求目标、Host 行及相对引用的基准 URI。扩展作者给出 `syntax : bytes -> list HFExternal.part -> Prop` 和每个 `Link` 的片段许可。
- **HTTP 义务**　用 `form_of`、`form_rule` 和 `target_of` 重建目标，按 `SameTarget` 核对服务器级目标。对文法合法的引用用 [HFUri.resolve](../theories/HFUri.v)，分别检查 `redirect_to` 和 `created_at`。用 `HFCoreCompletion.refs` 检查内建及额外引用，Location 可带片段，Content-Location 与 Referer 不可。用 `HFExternal.generated` 核对生成值等于语法树拼接且每个引用满足 `entry_ok`。
- **验收与缺口**　覆盖绝对目标与 Host 冲突、相对路径、空片段、嵌套 URI 的用户信息。将第二个链接故意改标为 `Text`，字段文法必须拒绝。`exact_slot` 仅证明已标位置，宽松文法可把整值藏入 `Text`。须逐产生式核对引用枚举和 `additional : field -> list reference`，通用分解器 `parse_ref` 本身不作合法性判定。

## 表示编码和压缩格式

- **输入**　[HFRepr.coders](../theories/HFRepr.v) 提供 `cd_enc : bytes -> bytes -> bytes -> Prop` 和 `cd_dec : bytes -> bytes -> option bytes`。[HFFieldPolicyMeaning.StandardCodings](../theories/HFFieldPolicyMeaning.v) 将 compress 绑定 Unix LZW，deflate 绑定 RFC 1951 流和 RFC 1950 zlib 封装，gzip 绑定 RFC 1952 文件。须独立说明 `Formats` 各关系的格式依据，提供精确消费边界、输出和失败结果。
- **分工**　外部块读取器给出 `blocks : bytes -> list HFCoreCompletion.symbol -> Prop`，覆盖位流、码表、末块和字节边界。`HFExternal.format` 要求 `gzipFile f d w <-> members header blocks d w`。核对可选头字段、保留位、头校验、逐成员独立的 `expand`、CRC32、长度低 32 位和连续成员。HTTP 层按 `coding_name`、`EncodingSent`、`Applied` 检查名称、应用顺序和逆序解码，不能把裸压缩流当作标准 deflate 的发送格式。
- **验收与缺口**　用独立样本验证重叠复制、双成员、损坏校验、截断、非法距离和尾随垃圾，区分格式成功、兼容恢复与资源中止。`lossless` 和 `HFExternal.receive_gzip` 只保证有效编码能还原。对宣称严格成功的解码另核验 `cd_dec C n w = Some d -> cd_enc C n d w`。空格式关系或只测自产流均不足以证明覆盖。Unix LZW、zlib 封装和 DEFLATE 位流仍缺具体库与关系的一致性证据。

## 方法、字段和认证

- **应用输入**　[HFMethod.app](../theories/HFMethod.v) 与 `rules` 需要实际资源前后状态、目标映射、表示与验证器、已实现和当前允许的方法、写入约束、转换及副作用。核对 `AppOk`、`AppWire` 和 [HFContext.wf](../theories/HFContext.v)。提供无条件检查结果及本次变更已完成的依据，不能由期望的条件响应倒推 `x_pre` 或 `x_applied`。
- **方法分派**　扩展登记为 `bytes -> option HFMethod.props`，保留方法名大小写。用 `classify` 和 `standard_table` 固定标准属性，未知扩展三项均假。按 `HFConditional.Admit` 判断适用性。用 [HFCacheAdmission.registered_processing](../theories/HFCacheAdmission.v) 检查重复成功例外。测试安全扩展和未知方法在条件失败时均不能凭 `x_applied` 进入 `OAlready`。
- **字段**　[HFField.defs](../theories/HFField.v) 为小写名称提供 `option fdef`，包括重复类型、尾部许可和可选合并函数。对照 `std` 固定标准定义，扩展须提交语法和保义证据。核对 `LinesOk`、`CombineOk`、`Ignores` 各自前提，测试重复单值、含引号逗号和未知字段。接收者忽略未知语义不能授权代理删除字段，转发另查 `HFProxy.FwdReq`。登记记录本身不能证明合并保义。
- **认证**　[HFAccess.guard](../theories/HFAccess.v) 提供 `gd_judge : request -> verdict` 和 `gd_fits : request -> chal -> Prop`，`wallet` 和 `spaces` 提供支持的方案、排序、凭据、有效性与保护空间。外部方案负责凭据生成与验证。用 `HFAuth.Challenges`、`HFAccess.Challenged`、`Answered`、`SentAuth` 复核 401/407 的字段、选择和复用。测试跨源、跨 realm、代理与源站凭据混用。判决和授权范围仍需独立的方案测试。

## 时钟与日期

- **输入**　给出有效 UTC `civil`、时钟可用性、精度、误差依据和回拨记录。按 [HFCacheAge.times](../theories/HFCacheAge.v) 记录同一秒纪元的请求发送、响应到达、Date 和当前值，`ordered` 只要求发送不晚于到达、到达不晚于当前。按 `HFCacheAgeServe.dated` 对齐接收时间。对 `DeducedStrong` 的同钟、足够间隔或一秒内无二次变更分别提供证据。
- **HTTP 义务与检查**　按 [HFFieldPolicyDate.ReadDate](../theories/HFFieldPolicyDate.v)、`MissingDate`、`InvalidDate` 处理日期，测试旧式两位年份在未来五十年界点前后各一秒。按 `HFProcessingDate.ProcessingAt` 使用完整时刻，只有满足 `HFConditionalDate.compatible` 才能借 `compatible_processing` 复用旧入口。完整时刻的 `AT_already` 仍只检查 `state_changing` 等条件，须另加上述登记限制。
- **保留字段**　[HFCacheReceipt.entry](../theories/HFCacheReceipt.v) 的 `received : bytes -> civil` 按字段名保存接收时刻。用 `history`、`validation` 和 `update` 重放 304，检查保留的 Expires、Last-Modified 不随新 Date 改释。若沿用单时刻算法，逐字段证明 `same_reading` 等所需一致性。回拨后时间顺序或可信度无证据时不能声称已满足时钟前提。

## 缓存的存储、选择和交付

- **输入**　[HFCacheValidate.rules](../theories/HFCacheValidate.v) 需要配置、字段字典与保义比较、已解析目标等价、方法许可、扩展授权及履约、附加键和当前许可。提供完整候选快照、失效标记、偏好排序依据、原始请求响应、上游交换、实际交付和副本操作。按 `HFCachePolicyUse.observation` 记录环境、策略、时刻、估计器和偏好。断连、例外原因、扩展覆盖均要可核查。
- **存储和失效**　以 `HFCachePolicyStore.admission`、`HFCacheStorage.storage` 分别检查存储资格和实际保留，按 `HFCacheRangeInvalidation.event` 重放写操作后的变体失效。对磁盘、索引、快照和内存另查 [HFCacheDuties.retention 与 access](../theories/HFCacheDuties.v)。测试共享缓存的 Authorization、no-store、未知安全性方法成功后所有变体失效和跨用户读取。
- **选择和交付**　核验 `HFCacheValidate.select` 的 Vary、偏好和日期排序。将 `allowed_now : stored -> Prop` 落到同一条目、请求及输出的 `HFCachePolicyUse.permission_to_use`。标准策略可用 [HFCacheAudit.serve](../theories/HFCacheAudit.v) 将 `validated : slot -> list field -> Prop` 固定为 `confirmed`。无时钟、已失效或无参数 no-cache 时用 `actual_validation` 检查真实 304 命中和字段更新。直接命中检查 `HFCacheAgeServe.hit` 的 Age、陈旧许可和输出。
- **组合缺口**　`HFCacheAdmission.local_hit` 绑定选中条目和无条件状态，测试通配条件遇 301 应忽略、200 可判未修改。该入口仍取年份和外部许可。跨日期边界时另核对 `HFCacheValidateDate.decision_at`、逐字段接收历史与适用性。把 `validated` 设为恒真可绕过直接命中的时钟检查。遗漏较新的候选或在选择后并发失效也不能靠局部关系发现。验收须重放完整快照及交付前的变更，核对命中、条件求值、更新和实际交付使用同一版本。

## 审计后补充的组合检查

* [HFExternalChecks](../theories/HFExternalChecks.v) 的 verified_dns 直接保留 IDNA 输入、转换产物与外部 DNS 核验关系。仅当这条关系能推出原主机名上的 dns_match 时，core_check 才可接到旧的 validation_contract。部署者仍须交付信任链、标识提取和转换正确性的独立证据。
* 对严格解码器还需 strict_decoder。decode_exact 核对多层逆序解码与编码关系的双向等价。gzip_exact 与 unrecognized 在 format 成立时排除无成员解析的输入被严格接受。兼容恢复和资源中止须单独标识。外部格式关系本身仍须验证。
* [HFRegisteredDate.processing](../theories/HFRegisteredDate.v) 将完整民用时刻与方法登记放在同一判定中。safe 和 unknown 排除安全方法与未登记扩展的已执行例外，standard 保持标准方法的原语义，compatible_case 给出可退回年份接口的精确前提。

## 逐字段时钟的接入

[HFCacheReceiptDecision](../theories/HFCacheReceiptDecision.v) 的 choice 用各自 Date 的接收时间比较候选。rep_at 独立读取 Last-Modified，缺失时的 Date 回退不能成为强日期。hit 同时绑定所选条目、原本会得到的状态、请求条件的接收时刻和条件求值。single_instant 核对所有时刻相同时与原判定一致。

[HFCacheReceiptGenerate](../theories/HFCacheReceiptGenerate.v) 的 generating 用保存的字段时间解释日期，并按生成时刻核对发出的条件。仅有片段时可以选择不追加标签，不能以局部内容满足合并分支的完整响应义务。[HFCacheValidateRequest](../theories/HFCacheValidateRequest.v) 的 present_list 先判字段存在，再解析标签列表。

[HFCacheReceiptServe](../theories/HFCacheReceiptServe.v) 的 served 用于没有通过重新验证取得许可的直接复用。它要求相同的条目、未失效的槽位、逐字段寿命和实际输出的 Age。不能靠传入恒真的 validated 获得许可。same_clock_direct 给出可复用原接口的条件。304 更新另用 validation_result 检查接收历史。实际存储快照是否完整、应用是否使用已验证的正文和输出字段仍需用实现事件核对。见[独立复验](../experiments/hf-viii/cache/README.md)。
