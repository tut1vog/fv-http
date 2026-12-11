# M2 差分验证：规范 vs 真实实现

## 做法

- **规范这一侧**：`garden/fvh_explain` 对一个载荷枚举全部 512 个 Profile，用抽取出的 `spec p` 反复切分同一连接上的字节流，得到每个 Profile 下「依次分出的请求列表」（下称**流**）。
- **实现这一侧**：每个目标是一个 Garden 风格的回显服务器（每个请求回 200 和 JSON 回显，与 HTTP Garden 的 origin 格式一致）。`diff/run.py` 把载荷整段写进一条连接，收集所有响应，得到目标的流。
- **载荷**：`diff/payloads.py` 里 80 个，每个都是「被测请求 + 尾随的 `GET /2`」，这样能看出被测请求的边界划在哪里。
- **分类**：
  - **一致（✓）**：某个 Profile 的流与目标的流完全相同。
  - **提前停止（◐）**：目标的流是某个 Profile 流的真前缀。目标只是更早拒绝或关闭，没有按规范不允许的方式划分请求边界，对请求走私是安全的。
  - **分歧（✗）**：没有任何 Profile 产生这个流。要么是规范的 bug，要么是实现违反了 RFC，要么落在规范已知的近似里，每一例都要人工分诊。
- **Profile 推断**：对每个目标，找出能完全解释最多载荷的固定 Profile。

复现：`dune build && diff/start-targets.sh && diff/run.py`，结果写到 `diff/results/report.md`。

## 目标

| 目标 | 版本 | 端口 |
| --- | --- | --- |
| fvh-strict / fvh-lenient | 本仓库抽取，Profile 0 / 511 | 8001 / 8002 |
| nginx + php-fpm（Garden 的 index.php） | nginx 1.31.10（release-1.31.10 源码构建），PHP 8.3.6 | 8010 |
| Node `http` | v22.23.5 | 8011 |
| Go `net/http` | go1.24.7 | 8012 |
| hyper（底层 httparse） | hyper 1.13.1，httparse 1.10.1 | 8013 |
| gunicorn（gthread worker） | 27.0.1 | 8014 |

完整的 Docker 版 HTTP Garden 在这个容器里跑不了（没有 Docker daemon）。`garden/image/` 是把规范接进 Garden 的镜像目录，可以在有 Docker 的 Linux 机器上用。

## 总表

| 目标 | 一致 | 提前停止 | 分歧 | 最佳固定 Profile 解释的载荷数 |
| --- | --- | --- | --- | --- |
| fvh-strict | 80 | 0 | 0 | 80/80（Profile 0） |
| fvh-lenient | 80 | 0 | 0 | 80/80（Profile 511） |
| nginx 1.31.10 | 72 | 4 | 4 | 69/80 |
| Node | 71 | 8 | 1 | 69/80 |
| Go | 71 | 3 | 6 | 70/80 |
| hyper | 74 | 2 | 4 | 72/80 |
| gunicorn | 75 | 4 | 1 | 74/80 |

两个 fvh 服务器分别恰好被 Profile 0 和 511 解释，说明 harness 和抽取是一致的。没有一个真实实现能被**单个**固定 Profile 完全解释：它们在不同载荷上选择了不同的自由点组合，而且有若干行为超出了 RFC 给的自由度。

## 发现

### 规范自身的 bug（已修）

1. **`Content-Length: 3,` 被接受**。M1 把 CL 的值当列表处理，复用了 `list_elems`，后者按 RFC 9110 §5.6.1.2 丢弃空元素。但 CL 的 ABNF 是 `1*DIGIT`，§8.6 只额外允许「同值十进制数的列表」，没有允许空元素。所有实现都拒绝它。修复：新增 `Spec.cl_elems`（切分加 trim，不过滤空元素），Body、Exec 和三份证明都改用它，主定理照旧全部封闭。新增测试 `cl-trailing-comma`。
2. **抽取层溢出**（不是规范 bug）：M1 的抽取把 `nat` 映射为 OCaml `int`，`chunk-size-overflow` 被回绕成 3。改为 zarith `Z.t` 后与规范一致，新增测试 `cl-huge` 和 `chunk-size-huge`。

### 实现超出 RFC 的宽松（分歧）

| 载荷 | 目标 | 行为 | RFC 依据 | 风险 |
| --- | --- | --- | --- | --- |
| `chunk-size-sp`（`3 \r\n`） | nginx, Go, hyper | 接受 chunk-size 后的空格 | RFC 9112 §7.1：chunk-size 后只能接 chunk-ext 或 CRLF；chunk-ext 的 BWS 只在 `;` 前 | 前后端不一致时可导致走私 |
| `chunk-ext-no-name`（`3;\r\n`） | nginx, Go, hyper | 接受空的扩展名 | chunk-ext-name 是 token，至少一个字符 | 同上 |
| `te-cl` / `cl-te` | Go | 同时有 TE 和 CL 时按 TE 处理，但**保持连接** | RFC 9112 §6.3：不论拒绝还是按 TE 处理，服务器 MUST 在响应后关闭连接 | 违反 MUST，是经典走私的前置条件 |
| `te-http10` | Go | HTTP/1.0 带 `Transfer-Encoding: chunked` 时忽略 TE，把 body 当作下一个请求 | RFC 9112 §6.1：HTTP/1.0 中的 TE 应当按分帧有误处理（规范允许拒绝，或按 chunked 处理后关闭） | 与按 chunked 处理的前端组合即可走私 |
| `two-hosts` | Node, hyper | 两个 Host 也接受 | RFC 9112 §3.2：服务器 MUST 对多于一个 Host 的请求回 400 | 违反 MUST（不影响分帧） |
| `no-host-11` | hyper, gunicorn | HTTP/1.1 缺 Host 也接受 | 同上，缺 Host MUST 回 400 | 违反 MUST（不影响分帧） |
| `target-obs-text` | nginx, Go | request-target 里有 0xFF 也接受 | RFC 9112 §3.2 / RFC 3986：request-target 不含 obs-text | 轻微（不影响分帧） |

hyper 的两个 Host 问题可能是 echo 服务器层面的：hyper 把 Host 检查留给应用，这里的回显没有做。这对 hyper 作为库是合理设计，但对「用 hyper 搭的服务器」意味着要自己检查。

### RFC 允许、规范尚未覆盖（分歧，记为规范待扩展）

- **`vt-in-value`**：nginx 接受字段值里的 VT（0x0B）。RFC 9110 §5.5 说其他 CTL 也无效，但接收方 MAY 为健壮性保留。规范目前一律拒绝，已记入 `docs/traceability.md` 已知近似第 11 条，后续加一个 Profile 开关。

### 安全的提前停止

- **nginx**：`http10-keepalive`（HTTP/1.0 keep-alive 也关连接）、`method-weird`（`G!T` 是合法 token，但 nginx 只接受字母方法名）、`te-empty-elems`、`te-param`。
- **Node**：`connection-close`、`http10-close`、`http10-keepalive`。请求要求关闭连接后，同一连接上又到了字节，llhttp 立即回 400，**连第一个请求的响应也不发**。分帧上安全，但第一个请求被丢掉了。另有 `version-1.2`（拒绝 HTTP/1.2，RFC 9110 §2.5 是 SHOULD 按 1.1 处理）、`method-weird`、`te-param`、`chunk-ext-bws`、`chunk-trailer-cl`。
- **Go**：`te-empty-elems`、`te-param`、`chunk-ext-bws`。
- **hyper**：`version-1.2`、`te-param`。
- **gunicorn**：`te-gzip-chunked`（gunicorn 不支持 gzip 编码，直接拒绝）、`te-empty-elems`、`te-param`、`chunk-trailer-cl`。

## 推断出的 Profile

只计算完全一致的载荷，取能解释最多载荷的固定 Profile：

| 目标 | bare_lf | skip_leading_empty | lenient_request_line | consume_ws_lines | unfold_obs_fold | te_with_cl | cl_duplicates | te_in_http10 | other_codings |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| nginx | on | on | on | off | off | off | off | off | off |
| Node | off | on | off | off | off | off | off | on | 任意 |
| Go | on | off | off | off | on | 任意 | 任意 | 任意 | off |
| hyper | on | on | off | off | off | on | 任意 | off | on |
| gunicorn | off | 任意 | off | off | off | off | off | off | off |

「任意」表示该开关在这批载荷里无法区分（相关载荷要么两种取值都一致，要么落在分歧或提前停止里）。最佳 Profile 解释不了的「一致」载荷，说明实现在不同语境下对同一个自由点做了不同选择。例如 nginx 的请求行接受双空格却拒绝 HTAB 分隔；头部接受裸 LF，trailer 结尾的裸 LF 却拒绝；trailer 里接受 obs-fold，头部里却拒绝。规范目前每个自由点只有一个开关，要精确刻画这类实现，需要按位置拆分开关（M3 前再定）。完整列表见 `diff/results/report.md`。

## 对 M3（nginx 证明）的意义

- nginx 1.31.10 的分歧集中在 **chunk 行**（`3 `、`3;`）和**字段值 CTL**。M3 用 VST 证明 nginx 的 chunked 解析器时，要么证明的是「nginx 精化规范的一个扩展」（规范先加对应开关），要么把这两处作为已知偏差排除在定理之外。
- nginx 的请求行和头部解析与 Profile（bare_lf、skip_leading_empty、lenient_request_line 开启）一致，可以作为 M3 第一个定理的目标 Profile。

## 限制

- 只覆盖请求方向，单连接，无代理。
- 80 个载荷是手写的，覆盖面有限。接入 Garden 后可以用它的变异 fuzzer 扩大。
- 目标是本地构建的回显服务器，不是 Garden 的官方镜像。nginx 用的是 Garden 同款 PHP 回显，其他目标用的是本目录 `diff/targets/` 下的最小回显。
