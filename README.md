# fv-http

HTTP 报文分帧与请求走私的 Rocq 形式化。核心是 HTTP/1.1 报文分帧（RFC 9112，请求与响应两个方向）的主规范（master spec）和可执行的参考解析器；在它之上有：

- HTTP/2、HTTP/3（RFC 9113、7541、9114、9204）的线格式、帧层、流状态与报文层，以及 H2/H3 → H1 的降级翻译；
- 实现模型：nginx 1.31.10、HAProxy 3.5.0、Node.js 26.15.0（llhttp 9.5.0）、Pingora 0.9.1、curl 8.24.0 的函数模型，Envoy 1.40.2、Tomcat 11.0.30、Apache httpd 2.4.72、Go 1.27.5 net/http 的 profile 模型，浏览器（Chromium、Firefox）作客户端；
- 配对定理：前端写出、后端读入，后端按位置读出的请求序列是前端转发序列的前缀（不走私），统一在 `theories/Refine.v` 的组合定理下；H2/H3 客户端经 nginx、HAProxy、Envoy 降级到 H1 后端也有同样的定理；
- WAF（ModSecurity v2/v3、Coraza）作为检查器的不绕过定理，缓存（RFC 9111）与缓存键，PortSwigger（James Kettle）desync 工作的逐类映射；
- 模型中的走私与 bypass 见证（`*_smuggles`、`*_bypass`、`*_witness`）：在模型上可计算，说明某个前提一旦去掉结论就不成立；
- 代码层证明：nginx 解析器经 `implementations/nginx/proofs` 的 VST 证明桥接；HAProxy 的 chunk 与 Content-Length 解析有 VST 证明，主解析器 `h1_headers_to_hdr_list` 在 Clight 上已证到请求行、头部段与 `http_msg_last_lf` 的组合（`rq_hdrs_ok`），函数入口与收尾、与模型的对应还在做；curl 的数字解析、Content-Length 循环、`Curl_verify_header` 和 chunk 解码器 `httpchunk_readwrite` 有 VST 证明（`implementations/haproxy/`、`implementations/curl/`）；nginx 的上游请求写出器 `ngx_http_proxy_create_request`（默认配置）经 `implementations/nginx/proofs` 的 VST 证明桥接到 `Pair.ngx_fwd`（`implementations/nginx/bridge/BridgeProxyRequest.v`）；
- 独立来源的用例对照：h2spec、gRPC 官方文档与互通测试、RFC 9204 附录 B、RFC 9114 §4.2–§4.3，以及 H3 请求流经 QPACK 解码器连接的组合用例，交给抽取出的模型，不运行任何实现（`validation/xcheck/`，见下文「独立用例对照」）。

设计文档：<https://claude.ai/artifact/2d5Enbz1v9etTDz4sY9STV>

## 可信等级

**先读 [`docs/assurance.md`](docs/assurance.md)**（按结论列出依赖、精化方向、未验证假设和等级）。要点：

- **结论都在模型里证明。** `theories/` 不含 `Admitted`、不依赖公理；推到真实程序还要求模型与代码一致，这一步证据强弱不一。
- **等级**：L4 模型与 C 代码之间有机器证明；L3 对手写函数模型有全称精化；L2 profile 模型加有限实测；L1 只读源码。一条结论取所依赖部分的最低等级。配对（不走私）定理大多只到 L1，因为前端写出器多是读源码写的模型；nginx 默认配置作前端是例外（nginx→nginx L4，nginx→HAProxy L3）。
- **闭源 profile 推断的保证是有条件的**（`docs/impl-evidence.md` 第 20、21 节）：
  - 有源码并且有契约证明时，结论是机器证明的条件保证；
  - 闭源但有可信的厂商契约或其他实现证据时，结论是建立在外部证据上的条件保证；
  - 完全黑盒、只有有限观测时，只能得到候选 profile，无法无条件确认它覆盖实现（`consistency_not_coverage`）。
  - 整个研究分支（AA–BW）的结论、信任假设、正反例和证据等级汇总在 [`docs/profile-research-summary.md`](docs/profile-research-summary.md)。
- **不在真实环境复现。** 按项目决定，本仓库只做形式化证明和模型中的见证。
- **审计都在 CI 中**：公理检查、清单定理（`docs/assurance.md`）、端到端（`docs/assurance-e2e.md`）、旧证明迁移（`docs/legacy-proof-audit.md`）、SD 定义、实现精化依赖（`docs/assurance-closure.md`）。可信基见 [`docs/trusted-base.md`](docs/trusted-base.md)，前提可满足性见 `theories/NonVacuous.v`。

## 结构

| 目录 | 内容 |
| --- | --- |
| `theories/` | 主规范、H2/H3、各实现的函数模型与 profile、配对定理、走私定义（`SD*.v`） |
| `implementations/` | 各实现的代码层验证，组织原则见 [`implementations/README.md`](implementations/README.md) |
| `implementations/nginx/` | nginx 的纯模型（`model/`）、VST 证明（`proofs/`，2026-12 从 fv-nginx 移植，见 [`docs/nginx-port.md`](docs/nginx-port.md)）、桥接与实现精化（`bridge/`，`Impl*.v`） |
| `implementations/haproxy/`、`implementations/curl/` | HAProxy、curl 的 VST / Clight 代码证明 |
| `common/compcert/` | CompCert 3.18 的整数库副本（nginx 纯模型在 Rocq 9.3 下用） |
| `extraction/`、`tests/` | 抽取的可执行解析器与回归语料 |
| `validation/`、`diff/`、`garden/` | 规约验证、独立用例对照与早期差分实测工具（不进证明） |
| `scripts/` | CI 检查脚本 |
| `docs/` | 设计、审计与各 profile 文档 |

逐文件说明见 [`docs/structure.md`](docs/structure.md)，全部主定理见 [`docs/theorems.md`](docs/theorems.md)。

## 核心定理

```coq
(* ws_colon p = false：字段名与冒号之间有空白时拒绝而不是去掉空白
   （RFC 9112 §5.1 的 MUST）；关掉这个决策点的 profile 不在 Allowed 内 *)
Theorem spec_sound : forall p x, ws_colon p = false -> Allowed x (spec p x).
Theorem spec_complete : forall p x r rest close,
  Req p x r rest close ->
  exists r' close', spec p x = OAccept r' rest close' /\ req_sim r r'.
Theorem spec_prefix_accept : forall p x y r rest close,
  spec p x = OAccept r rest close -> spec p (x ++ y) = OAccept r (rest ++ y) close.
Theorem spec_prefix_reject : forall p x y s,
  spec p x = OReject s -> spec p (x ++ y) = OReject s.

(* 接受分支上，Allowed 恰好是所有 profile 的并 *)
Theorem allowed_accept_iff : forall x r rest close,
  Allowed x (OAccept r rest close) <->
  exists p, RfcProfile p /\ ws_colon p = false /\ Req p x r rest close.

(* 同一输入上，任何两个 profile 接受时切出的边界相同；请求只在字段值的
   SP 串长度上可能不同（obs-fold 换成几个 SP 由接收方选，RFC 9112 §5.2）。
   结论不含 c1 = c2：两个 profile 对「这条请求之后是否关连接」可以不同，
   连接生命周期一致不由这条定理给出（见 Stream.v 的前缀定理） *)
Theorem req_unique : forall p q x r1 rest1 c1 r2 rest2 c2,
  Req p x r1 rest1 c1 -> Req q x r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.

(* 拒绝的状态码只能是 RFC 为该情形给出的那些；403 之类不在其中 *)
Theorem reject_403_not_allowed : ~ Allowed [LF] (OReject 403).
(* 拒绝分支上 Allowed 仍严格更宽：上限类状态码 413、414、431 在任何输入上都被允许
   （实现自定上限，有意过度近似，Profile 里没有上限字段），但没有 profile 会产生；
   所以与 profile 并集相等的结论只对接受分支成立 *)
Theorem allowed_reject_not_complete :
  Allowed [LF] (OReject 431) /\ ~ exists p, RfcProfile p /\ spec p [LF] = OReject 431.
```

## 构建

```sh
nix develop                    # Rocq 9.3、stdlib、stdpp、dune、OCaml（版本由 flake.lock 固定）
dune build                     # 编译全部证明与抽取
dune test --force              # 回归语料
scripts/check-assumptions.sh   # 没有 Admitted / 公理；其余检查见 .github/workflows/ci.yml

# 代码层证明（各自的工具链；CompCert 是非自由软件，需要 NIXPKGS_ALLOW_UNFREE=1 --impure）
nix develop --impure .#nginx   --command make -C implementations/nginx -j3
nix develop --impure .#haproxy --command make -C implementations/haproxy
nix develop .#vst --command bash implementations/curl/setup.sh && nix develop .#vst --command make -C implementations/curl
```

CI 先构建一次，再把各项审计并行跑；三个实现的代码层证明各有一个任务（`nginx-vst`、`haproxy-vst`、`curl-vst`），从干净检出用各自的工具链构建，不依赖任何其他仓库（`implementations/README.md`）。

## 验证

- **独立用例对照**：h2spec、gRPC 官方文档、RFC 9204 附录 B、RFC 9114 的用例交给抽取出的模型（不运行任何实现），见 [`validation/xcheck/README.md`](validation/xcheck/README.md)。
- **规约验证**（ABNF 等价、RFC 示例、按文法生成）：[`docs/validation.md`](docs/validation.md)。
- **差分实测（M2，已停止扩充）**：早期工具在 `diff/`，结论见 [`docs/differential.md`](docs/differential.md)。
