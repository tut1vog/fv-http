# HF-VIII 多版本流实验

## 输入与独立性

三名独立代理分别编写[客户端](client-notes.md)、[服务器](server-notes.md)和[反向代理](proxy-notes.md)。各自只获准使用[接口合同](INTERFACE.md)、去除说明的 Rocq 输入与自己的文件。未向实现方提供 RFC、其他实现、HTTP 库或评价用例。隔离依靠独立会话和阅读约束，未设置文件系统访问控制。评价方另用 RFC 和固定线格式进行[独立评价](assessment.md)。联调发现的问题只向实现方描述现象。

在仓库根目录运行 `bash experiments/hf-viii/streams/reproduce.sh` 可从[固定输入](../frozen/README.md)恢复 192 个 HF 模块与 36 个基础模块，校验文件清单并另写补充文件。原始清单的 SHA-256 为 `0b65ebc5fe6d6654b14c8af2a88ad0622787b28b99ffaebe89d169f601e3825b`。该快照已独立构建，后续新增规约未倒算为实验输入。

三方都指出 QUIC 流号的分配依据缺失。补发去除注释的 [HFH3Transport](../../../theories/HFH3Transport.v)，SHA-256 为 `ace88628636c9ca5120a074bb2bb3803580453520b3442f57581ca2cd047efcc`。三方重新核对发起端和方向，客户端增加编号范围检查。传输层仍负责可靠性、连接建立、流额度和对端身份。

## 结果与边界

在根目录运行 `bash scripts/check-hf-viii.sh`，分别测试早期 H1 实验和本目录。初期两组检查如下，后续复验另列。

* [联调](test_channels.py)覆盖三个版本的直连、九种代理组合、逆序响应、窗口更新和 Expect，共 5 个测试方法。
* [独立评价](test_independent.py)现包含 28 个测试方法，涵盖 95 个子用例。初次运行暴露了 TE 的连接声明、Transfer-Encoding 中空列表项、OPTIONS 目标与转发次数、设置确认后压缩表收缩、关闭连接时 FIN 单独到达等问题。修复后原用例全部通过。实现方自测另计。

应用限定在单个已认证来源上的 GET、HEAD 和 POST。未验证完整缓存、时钟、所有异常优先级、隧道、推送、任意流调度或生产传输。通过这些用例只支持本次输入与所测行为，不能据此验收 HF-L3。后续规约修订需要按版本重新提供给独立实现方并复测。

### HTTP/2 双向流量控制

三位实施者分别读取 a3ca129d 的 344 模块去注释包、角色接口和自己既有的代码及记录。运行 reproduce.sh 后，单独的 flow/spec 目录为此次输入。三方自行选择补额时机及排队策略。[独立评价](test_flow_review.py) 在四条发送路径检查负信用、流与连接上限、错误作用域，并复验大消息在六种通道中的并发传输。[评价记录](assessment.md#flow-control-follow-up)说明实验策略和未决边界。新补的 [HFH2FlowHistory](../../../theories/HFH2FlowHistory.v) 在实验输入冻结后编写。[负债历史复验](test_debt_review.py)按 RFC 9113 §6.9.2 的严格读法，用独立写成的判定器随机交错 SETTINGS、WINDOW_UPDATE 与 DATA，检查同样的四条发送路径，没有发现违规。

### 请求目标与 Host

实施者以 bd9fca9c 的 345 模块包为输入。复现实验的 authority/spec 保存共同输入，authority/supplement 依次提供固定网关来源、HTTP/2 接收投影及同源拼写变换。只有代理实施者接收了这三份补充。初始判断和补充复核分别见[代理记录](proxy-notes.md)。[独立评价](test_authority_review.py)用固定 HPACK、QPACK 字节和三方逐字节互通复核。范围仍为单一 HTTPS 来源。

[Clocked cache transactions](assessment.md#clocked-cache-transactions) join the three stream roles to a mutable origin and shared cache. Run `python3 -B -m unittest test_store_review` here. The repository's `scripts/check-hf-viii.sh` also runs the separate role self-tests.

### 跨版本尾部字段

[应用约定](TRAILERS.md)定义可重复、不可合并到头部的 Trace-Step 列表扩展。三方分别使用 reproduce.sh 生成的 civil/extended 和本角色代码。复验时代理另用 civil/relay。运行 `python3 -B -m unittest test_trail_review` 检查[跨版本互操作、保留承诺和列表处理](assessment.md#trailer-fields)。

### 同一持久连接上的多类事务

[组合会话](assessment.md#persistent-service)将以上角色各自集成。运行 `python3 -B -m unittest test_session_review`，在同一连接上穿插缓存、尾部、日期验证、条件写入与单字节范围。三方使用 civil/relay 版本，应用约定见 [SESSION.md](SESSION.md)。

### 两阶段关闭

[关闭复验](assessment.md#orderly-drain)按 [SHUTDOWN.md](SHUTDOWN.md) 在 HTTP/2 和 HTTP/3 上交错关闭通知和在途请求。运行 `python3 -B -m unittest test_drain_review`。三方沿用 civil/relay 版本。

### 二进制范围与条件请求

[范围实验](assessment.md#binary-ranges)在同一服务上切换完整、单段和多段响应。运行 `python3 -B -m unittest test_ranges_review` 可复查写入、验证器更新、逐字节传送、转发冲突和缺失 Date。三方输入为 civil/ranges，代理另收 civil/conflict。

### HTTP/3 请求取消

[两轮修订与独立评价](assessment.md#quic-cancellation)区分应用取消、对端拒绝和传输层关闭。运行 `python3 -B -m unittest test_cancel_review` 核对三方交互及实际输出的 QUIC 事件。

### 集成入口

运行 `python3 -B -m unittest test_service_review` 验证 [ServiceClient、ServiceServer 和 ServiceProxy](assessment.md#integrated-service)。入口同时保留持久连接、时钟、范围、缓存、尾部字段、多路复用关闭和 QUIC 取消处理。输入为 civil/stop，客户端和代理另收 civil/status。

### 独立评价与复现

[合规复审](assessment.md#independent-service-review)包含 9110 的通用行为、[共享缓存](accept-cache.md)、[HTTP/1.1](accept-h1.md)、[HTTP/2 与 HPACK](accept-h2.md)、[HTTP/3 与 QPACK](accept-h3.md)及[跨版本尾部检查](test_accept_translation.py)。角色自测、原始实验和对集成入口重放的 47 个测试方法分开执行。

在仓库根目录运行 `bash experiments/hf-viii/streams/reproduce.sh`，最后的 civil/reviewed 含 372 个去注释模块。清单 SHA-256 为 `e1dd4a987e95573766fe4ea8c84c306d53d44af2a3e7f618f3904da2f8ca11b8`。在该目录的独立副本中先执行 `shasum -a 256 -c SHA256SUMS`，再执行下列命令可验证每个模块的编译。此版本已在 Rocq 9.3.0 下独立构建。

```sh
dune build -j 6 $(for module in theories/*.v; do printf '%so\n' "$module"; done)
```
