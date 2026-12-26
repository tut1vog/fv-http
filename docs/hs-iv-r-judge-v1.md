<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSJoint HSJudge HSKeep HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStrong HSTail HSTimeout HSTrack HSTrip = 1224 -->

# HTTP 标准安全性 HS-IV-R（第六批）：两个反例都不在冻结域里

机证在 `theories/HSJudge.v`（HS381–HS385）。没有新增执行域。

冻结的三个域里，`HSFixed.DomFree` 已判 NO，`HSFixed.DomKeep` 与 `HSFixed.DomShould`
一直标着 OPEN。这一批不去猜那两个判定，而是去查**已知的两个反例分别在哪里**。
答案是：两个都不在 `DomKeep` 里，而且**出局的原因彼此不同**。

## 1. 失步见证在三个域之外（HS381）

`HSIdle.should_head_desync` 是那个归属**真的失败**的运行：客户端守 Should，
服务器在读到 HEAD 请求行的头两个字节时就以 414 拒绝，客户端随后把 414 的正文
当成下一条响应。

那两个字节是 "HE"（`HSJudge.pre2_he`）。而「HE 已入」时请求行既可以是 HEAD 的，
也可以是别的方法的，所以没有任何方法被定住（`HFLimits.he_unfixed`），
414 这个限制也就没有依据（`HFLimits.Basis414`）。
`HFLimits.short_not_ok` 正是这个论证，于是：

- `HSJudge.lim_pre2_not_ok`、`HSJudge.srv_lim_not_ok`：那个服务器配置不满足
  `HFLimits.LimitsOk`；
- `HSJudge.desync_not_free`、`desync_not_keep`、`desync_not_should`：
  因此它的**任何**状态都不在三个域里——三个域都把 `LimitsOk` 加在配置上，
  而那是对配置本身的条件；
- `HSJudge.head_desync_outside`：对那个归属失败的状态本身写明这三件事。

## 2. `DomFree` 的反例是被步条件挡住的，不是被限制条件（HS382）

`HSFixed.dom_free_should_not_strict` 用的是 `HSIdle.cl_lax` 配
`HSRefuse.origin_late`，后者的限制是 `HFServerRead.no_limits`，平凡成立
（`HFLimits.no_limits_ok`）——HS381 的理由对它不适用。
挡住它的是客户端的**第一步**：在没有待答请求时扔掉非空输入，
正是 `HSIdle.Drifts` 描述的足迹（`HSJudge.drifts_km1_km2`、`km1_km2_not_nodrift`）。

`HSJudge.two_causes` 把两个原因并排写出来：那个服务器的限制是合规的，
而失步运行的客户端一步都不漂移。

## 3. `DomKeep` 的开放部分是什么做的（HS383）

`DomKeep` 的路径就是一条从不漂移的运行（`HSJudge.dom_keep_jrund`），
所以不漂移归纳证过的一切在它上面都成立，两边都不用问级别：

- `HSJudge.dom_keep_framings_strict`、`dom_should_framings_strict`：
  域内只要分帧条件成立，严格归属就成立；
- `HSJudge.keep_client_step`、`keep_client_stays`：
  `HSDrift.MixRunD` 对客户端步要的那个条件，正是 `DomKeep` 对自己的客户端步
  已经要的那个，所以客户端侧是**白给**的。

于是 `DomKeep` 上还开着的，只是那些运行用到的那几个序号上的分帧条件，
**不是级别，也不是漂移**。

## 4. 域内那个失败的机制被限制在 408 上（HS384）

`HSFixed.path_refusal_method` 说：在 `HSFixed.DomKeepSeen` 的路径上，
非 408 的拒绝记录必定写出该序号上请求的方法。
所以失步见证用的那套机制——一个对方法视而不见的拒绝，客户端再按自己的方法读它的分帧——
在域内只可能出自 408（`HSJudge.keep_seen_disagree_408`），
而 408 会结束连接（`HFLimits.CloseOn408`、`HSTimeout.dom_keep_408_terminal`）。

## 5. 判定（HS385）

`HSJudge.keep_judgement` 把这一批合成一条。**这不是对 `DomKeep` 或 `DomShould` 的判定。**
它说的是开放部分**不在哪里**。

| 问题 | 状态 |
| --- | --- |
| `DomFree` 严格归属 | **NO**（既有） |
| `DomKeep` 严格归属 | **仍 OPEN** |
| `DomShould` 严格归属 | **仍 OPEN** |
| 失步见证是否在三个域里 | **否**（`desync_not_free`，414 无依据） |
| `DomFree` 的反例是否在 `DomKeep` 里 | **否**（`drifts_km1_km2`，漂移） |
| 挡住这两个的是不是同一个条件 | **否**（`two_causes`） |
| `DomKeep` 上客户端步的条件 | **已给**（`keep_client_step`） |
| 域内对方法视而不见的拒绝 | 只可能是 408（`keep_seen_disagree_408`，在 `DomKeepSeen` 上） |
| 域内分帧条件失败的已知状态是否仍安全 | **是**（`HSFixed.but_not_enough` 的状态，由 `HSNeed.need_not_framings` 给出） |

也就是说：**域内每一个已知破坏充分条件的状态仍然满足安全性质，
而那个已知破坏安全性质的状态可证地在域外。** 这是一个定位，不是一个判定。

## 6. 这一批没有证明什么

- 没有证明 `DomKeep` 或 `DomShould` 上严格归属成立。域内不存在反例这件事**没有**被证明，
  本文只证了那两个**已知**反例不在域内。
- `HSJudge.keep_seen_disagree_408` 只在 `DomKeepSeen` 上成立，因为
  `HSFixed.path_refusal_method` 要 `HSFixed.SeenRefusalStep`；`DomKeep` 本身不带它。
- HS-O52 的服务器侧接口仍是假设（`HSTimeout.ServerStepLocal`），本文没有兑现它。

## 7. 检查

- `scripts/check-hs.sh`：48 个文件通过，本文的 `hs-count` 为 1224，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
