<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSJoint HSJudge HSKeep HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStrong HSTail HSTimeout HSTrack HSTrip = 1228 -->

# HTTP 标准安全性 HS-IV-R（第六批）：三条反例都不在 DomKeep 与 DomShould 内

机证在 `theories/HSJudge.v`（HS381–HS385）。没有新增执行域。

冻结的三个域里，`HSFixed.DomFree` 已判 NO，`HSFixed.DomKeep` 与 `HSFixed.DomShould`
一直标着 OPEN。这一批不去猜那两个判定，而是去查**已知的反例分别在哪里**。
答案是：三条都不在 `DomKeep`（因而也不在 `DomShould`）里，而且**各自被域的一个不同条件挡住**。
注意 HS274 的那条**仍然属于 `DomFree`**——那正是 `DomFree` 判 NO 的根据。

| 已知反例 | 被哪个条件排除 |
| --- | --- |
| HS291 的 414 见证（`HSIdle.should_head_desync`） | `HFLimits.LimitsOk` |
| HS274 的客户端漂移见证（`HSIdle.head_known_not_attrib`） | `HSClose.NoDriftStep` |
| HS310a 的请求级 408 见证（`HSLimit.rfc_head_desync`） | `HFLimits.CloseOn408` |

## 1. 414 见证（HS381）

**这一条的前半不是新的。** `HSLimit.head_desync_excluded`（HS310a）已经证了
`HSIdle.srv_lim` 不满足 `HFLimits.LimitsOk`：那个服务器在读到两个字节时就以 414 拒绝，
而那两个字节是 "HE"，其时没有方法被定住（`HFLimits.he_unfixed`），
所以这个限制没有协议对象（`HFLimits.short_not_ok`）。本文的 `HSJudge.srv_lim_not_ok`
只是把它引过来。

新增的只是往冻结域走的那一步：三个域都把 `LimitsOk` 加在**配置**上，所以
`HSJudge.desync_not_free`、`desync_not_keep`、`desync_not_should`
对那个服务器的**任何**状态、**任何**路径成立；
`HSJudge.head_desync_outside` 把归属失败的那个状态单列出来。

## 2. 漂移见证，按任意路径（HS382、HS382a／HS-F173）

`HSFixed.dom_free_should_not_strict` 用的是 `HSIdle.cl_lax` 配 `HSRefuse.origin_late`，
后者的限制是 `HFServerRead.no_limits`，平凡成立（`HFLimits.no_limits_ok`）——
HS381 的理由对它不适用。挡住它的是客户端的**第一步**
（`HSJudge.drifts_km1_km2`、`km1_km2_not_nodrift`、`two_causes`）。

但 `DomKeep` 是对历史的存在量化，排除一条历史不等于排除那个**状态**。
`HSJudge.lax_not_keep` 直接排除状态，而且对**任意参数、任意路径**：
该状态满足体裁规则（`HSJudge.lax_head_known`），于是
`HSJudge.dom_keep_framings_strict` 会给出严格归属，而它在该状态上失败
（`HSJudge.lax_not_strict`）。

## 3. 请求级 408 见证（HS382b／HS-F174）

`HSLimit.rfc_head_desync` 是第三条，独立于前两条：双方 Should、无漂移、
HF-O51 修正后的拒绝路径都满足，限制也是合规的。
挡住它的是 `HFLimits.CloseOn408`——`HSLimit.rfc_gaps` 已经写出被破坏的那一步。
本文把它变成对**状态**的陈述，同样对任意路径：日志里有 408 就要求服务器停下
（`HSTimeout.dom_keep_408_terminal`），而那个服务器还在 `Passing`
（`HSJudge.rfc_desync_not_keep`、`rfc_desync_not_should`）。

这一条尤其要紧，因为 `CloseOn408` 是**额外的安全策略**，不是标准本身给的。

## 4. `DomKeep` 的客户端义务（HS383／HS-F175）

`DomKeep` 的路径就是一条从不漂移的运行（`HSJudge.dom_keep_jrund`），
所以不漂移归纳证过的一切在它上面都成立，两边都不用问级别
（`HSJudge.dom_keep_framings_strict`、`dom_should_framings_strict`、
`keep_client_step`、`keep_client_stays`）。

**但这不等于客户端侧没有义务了。** 三件事要分开说：

- 客户端的**合规等级**要求已经消除（HS375）。
- **无漂移**要求由执行域直接提供（本批）。
- **`HSMinv.IdleFramings` 仍然要**，执行域不提供它；它失败的那一类
  （HEAD 序号上的 `HFSeq.Idled` 记录）仍然开着。

服务器等级是否影响最终判定也仍然 **OPEN**：`DomShould` 在 `DomKeep` 之上就加了它，
本批没有任何结论说它是多余的。

## 5. 域内对方法视而不见的拒绝（HS384／HS-F176）

`HSAlign.path_refusal_method_400` 是更强的形式：它只要 `HSAlign.Seen400Step`，
比 `SeenRefusalStep` 少排除一种情形。所以本文把结论建立在
`HSAlign.DomKeep400` 上（`HSJudge.keep400_disagree_408`），
再用 `HSAlign.dom_keep_seen_400` 带回窄域（`HSJudge.keep_seen_disagree_408`）。

于是失步见证用的那套机制在该域上只可能出自 408，而 408 会结束连接。
**读侧结束之后的 400 不在覆盖范围内**：那正是 `Seen400Step` 留在外面的一种，仍然开着。

## 6. 判定（HS385）

`HSJudge.keep_judgement` 把这一批合成一条。**这不是对 `DomKeep` 或 `DomShould` 的判定。**

| 问题 | 状态 |
| --- | --- |
| `DomFree` 严格归属 | **NO**（既有） |
| `DomKeep` 严格归属 | **仍 OPEN** |
| `DomShould` 严格归属 | **仍 OPEN** |
| 414 见证是否在三域里 | **否**（`desync_not_free`，引 `HSLimit.head_desync_excluded`） |
| 漂移见证的终态是否在 `DomKeep` 里 | **否**（`lax_not_keep`，任意参数任意路径） |
| 408 见证的终态是否在 `DomKeep` 里 | **否**（`rfc_desync_not_keep`，任意路径） |
| 挡住这三条的是不是同一个条件 | **否**（三个不同条件） |
| `DomKeep` 上客户端等级 | **已消除** |
| `DomKeep` 上客户端无漂移 | **域直接提供** |
| `DomKeep` 上 `IdleFramings` | **仍要，失败情形仍开** |
| 服务器等级是否影响判定 | **OPEN** |
| 域内与方法不符的拒绝 | 只可能是 408（`keep400_disagree_408`，在 `DomKeep400` 上） |
| 读侧结束后的 400 | **未覆盖**，仍开 |

## 7. 这一批没有证明什么

- 没有证明 `DomKeep` 或 `DomShould` 上严格归属成立。**域内不存在反例这件事没有被证明**，
  本文只证了三条**已知**反例不在域内。已知反例被排除**不能**当作安全性证明。
- HS381 的「配置不合规」部分是既有结果（`HSLimit.head_desync_excluded`），本文只是引用。
- 读侧结束之后的 400 仍在 `HSAlign.Seen400Step` 之外。
- HS-O52 的服务器侧接口仍是假设（`HSTimeout.ServerStepLocal`）。

## 8. 检查

- `scripts/check-hs.sh`：48 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
