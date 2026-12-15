# M2 差分验证：规范 vs 真实实现

## 做法

- **规范这一侧**：`garden/fvh_explain` 对一个载荷枚举全部 512 个 Profile，用抽取出的 `spec p` 反复切分同一连接上的字节流，得到每个 Profile 下「依次分出的请求列表」（下称**流**）。
- **实现这一侧**：每个目标是一个 Garden 风格的回显服务器（每个请求回 200 和 JSON 回显，与 HTTP Garden 的 origin 格式一致）。`diff/run.py` 把载荷整段写进一条连接，收集所有响应，得到目标的流。
- **载荷**：`diff/payloads.py` 里 84 个（M2 的 80 个，加上 Garden fuzz 提示的 `method-lowercase`、`host-empty`、`host-obs-text`、`bare-lf-trailer-end-pipelined`），每个都是「被测请求 + 尾随的 `GET /2`」，这样能看出被测请求的边界划在哪里。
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
| nginx + php-fpm（自写的 PHP JSON 回显） | nginx 1.31.10（release-1.31.10 源码构建），PHP 8.3.6 | 8010 |
| Node `http` | v22.23.5 | 8011 |
| Go `net/http` | go1.24.7 | 8012 |
| hyper（底层 httparse） | hyper 1.13.1，httparse 1.10.1 | 8013 |
| gunicorn（gthread worker） | 27.0.1 | 8014 |

完整的 Docker 版 HTTP Garden 在这个容器里跑不了（没有 Docker daemon）。`garden/image/` 是把规范接进 Garden 的镜像目录，可以在有 Docker 的 Linux 机器上用。

## 总表

| 目标 | 一致 | 提前停止 | 分歧 | 最佳固定 Profile 解释的载荷数 |
| --- | --- | --- | --- | --- |
| fvh-strict | 84 | 0 | 0 | 84/84（Profile 0） |
| fvh-lenient | 84 | 0 | 0 | 84/84（Profile 511） |
| nginx 1.31.10 | 73 | 7 | 4 | 69/84 |
| Node | 74 | 9 | 1 | 72/84 |
| Go | 74 | 4 | 6 | 73/84 |
| hyper | 78 | 2 | 4 | 75/84 |
| gunicorn | 78 | 5 | 1 | 77/84 |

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

- **nginx**：`method-lowercase`、`host-obs-text`、`host-empty`（空 Host 合法，RFC 9112 §3.2 规定权威部分未定义时客户端 MUST 发送空值 Host）、`http10-keepalive`（HTTP/1.0 keep-alive 也关连接）、`method-weird`（`G!T` 是合法 token，但 nginx 只接受字母方法名）、`te-empty-elems`、`te-param`。
- **Node**：`connection-close`、`http10-close`、`http10-keepalive`。请求要求关闭连接后，同一连接上又到了字节，llhttp 立即回 400，**连第一个请求的响应也不发**。分帧上安全，但第一个请求被丢掉了。另有 `method-lowercase`、`version-1.2`（拒绝 HTTP/1.2，RFC 9110 §2.5 是 SHOULD 按 1.1 处理）、`method-weird`、`te-param`、`chunk-ext-bws`、`chunk-trailer-cl`。
- **Go**：`host-obs-text`、`te-empty-elems`、`te-param`、`chunk-ext-bws`。
- **hyper**：`version-1.2`、`te-param`。
- **gunicorn**：`method-lowercase`、`te-gzip-chunked`（gunicorn 不支持 gzip 编码，直接拒绝）、`te-empty-elems`、`te-param`、`chunk-trailer-cl`。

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

## M3 更新：决策点按位置拆分

自 M3 起 `Profile` 有 12 个按位置索引的决策点（见 `docs/traceability.md`），枚举空间由 512 变为 4096。上面所有表格是用 9 个全局开关跑出来的，结论方向不变，但「推断出的 Profile」那张表需要重跑一次才能填上按位置的取值；正是这次拆分让 nginx 的「头部接受裸 LF、trailer 结尾拒绝」和「trailer 接受 obs-fold、头部拒绝」可以由单个固定 profile 解释。

抽取层的一条新证据，用于 `theories/Ambiguity.v` 里记录的等待分支宽松性：对输入 `GET / HTTP/1.1\nHost: a\n\n`，4096 个 profile 中有 1024 个接受（请求行与字段节都认裸 LF 的那些），3072 个回 400，**没有一个返回 `ONeedMore`**；而 `Allowed` 允许 `ONeedMore`，因为这段输入里没有严格合法的完整请求。这就是已知近似第 7 条（`ONeedMore` 没有活性要求）在片段内可观察到的后果。V6 之后等待分支在头部收齐后要求头部被最宽的请求 profile 接受；这段输入的头部按裸 LF 读是有效的，所以这里仍允许等待，这条证据照旧成立。

## M3 更新：request-target 按 RFC 3986 收紧

前两轮 fuzz 里「`GET 1`、`GET a` 被规范接受」的签名来自已知近似第 1 条（`1*VCHAR`）。M3 把 request-target 展开为 RFC 9112 §3.2 的四种形式，这两例现在被拒绝（回归用例 `target-bare-digit`、`target-bare-word`），与 nginx、Go、gunicorn 一致，hyper 仍然接受。差分表本身没有重跑。

## M3 更新：Host 值语法

`host_ok` 现在检查 `Host = uri-host [ ":" port ]`（RFC 9110 §7.2），消除已知近似第 5 条。上面三处独立证据（Garden 的 nginx、Go，以及 Proven-Commons/http）指出的 `host-obs-text` 现在被规范拒绝（回归用例同名）。空 Host 仍然接受，这是 RFC 9112 §3.2 明确要求的。

## 对 M3（nginx 证明）的意义

- nginx 1.31.10 的分歧集中在 **chunk 行**（`3 `、`3;`）和**字段值 CTL**。M3 用 VST 证明 nginx 的 chunked 解析器时，要么证明的是「nginx 精化规范的一个扩展」（规范先加对应开关），要么把这两处作为已知偏差排除在定理之外。
- nginx 的请求行和头部解析与 Profile（bare_lf、skip_leading_empty、lenient_request_line 开启）一致，可以作为 M3 第一个定理的目标 Profile。

## 限制

- 只覆盖请求方向，单连接，无代理。
- 84 个载荷是手写的，覆盖面有限；Garden 的变异 fuzz 是对它的补充（见下节）。
- 目标是本地构建的回显服务器，不是 Garden 的官方镜像。nginx 用的是 Garden 同款 PHP 回显，其他目标用的是本目录 `diff/targets/` 下的最小回显。

## HTTP Garden 运行（bountybench 主机）

在一台有 Docker 的 Linux 主机上，按 `garden/image/README.md` 把规范作为 `fvh_strict`、`fvh_lenient` 两个 origin 接入 HTTP Garden（commit b417e806），与 Garden 官方镜像的 nginx、go_stdlib、hyper、gunicorn 对比。node_stdlib 镜像从源码编译 Node（约 2.5 小时），之后补跑了全部 7 个目标。

- **抽取一致**：镜像里的 fvh 在 80 个载荷上与本地 `diff/` 的 fvh 逐格相同。
- **载荷**：真实服务器有 10 格与本地 `diff/` 不同，原因是 Garden 用的版本和配置不同。例如 Garden 的 gunicorn 用 gevent worker，接受了 `two-hosts` 和 `chunk-ext-no-name`；Garden 的 hyper 在 TE+CL 时不关连接。结论方向与上面一致：分歧集中在 chunk 行（`3 `、`3;`）、TE 列表（`,chunked`、`chunked;a=b`）和 request-target。
- **变异 fuzz（前两轮）**：两轮共 6000 次，以 fvh 为参照，最小化后得到 15 个分歧签名。**全部是「一方接受、一方拒绝」**，没有一例是同一段字节被 fvh 和真实服务器切成不同请求。分类如下：
  - 裸 LF 作行结束（strict 拒绝、lenient 接受）：已由 `bare-lf-*` 覆盖。
  - request-target 用 `1*VCHAR` 近似，`GET 1`、`GET a` 也被接受：已知近似第 1 条。hyper 同样接受，nginx、Go、gunicorn 拒绝。这条是收紧 request-target 文法（区分 origin-form 等四种形式）的直接依据。
  - 空值 `Host:`：只有 nginx 拒绝。空 Host 是合法的，规范接受是对的。新增载荷 `host-empty`。
  - 小写方法：nginx、gunicorn 拒绝。方法名区分大小写，任何 token 都合法，规范接受是对的。新增载荷 `method-lowercase`。
  - 其余（`3;`、`gzip,chunked`、`3 `、target 中的 obs-text、请求行多一个空格）都已有对应载荷。
- **Node**：Garden 的 node_stdlib 与本地 Node 在 80 个载荷上逐格相同。前两轮的 15 个 fuzz 签名放到 7 个目标上复核，分类不变。
- **变异 fuzz（第 3 轮，7 个目标，3000 次）**：最小化后 27 个签名，24 个是接受和拒绝之分。值得记录的三个：
  - **hyper 把流水线里的请求吞成 trailer**，这是 Garden 判定的唯一一条切分分歧。输入是 chunked 请求，以 `0\r\n\n` 结尾，后面紧跟两个流水线请求。lenient（裸 LF 结束 trailer 节）切出 `/1`、`/2`、`/3`，strict 回 400。Garden 的 hyper（master `cad38b7`，2026-05-22）看到的第二个请求却是第三个，也就是说 `/2` 被当作 trailer 行吞掉了。这正是请求走私的形状。上游已在 hyper PR #4282（`refactor(http1): reject bare LF in trailers`）修复。本地的 hyper 1.13.1 对同一输入（新增载荷 `bare-lf-trailer-end-pipelined`）直接拒绝，与修复一致，无需另行报告。Garden 固定的 hyper 版本早于这个修复。
  - nginx 把 `Host: a:` 改写为 `a`：属于语义层，与分帧无关。
  - trailer 里有 obs-fold 时，Garden 的 hyper 不回应就断开连接：属于提前停止，是安全的。
- **Host 值语法**：Host 里有 0xAE 这样的 obs-text，规范接受，nginx、Go 拒绝（新增载荷 `host-obs-text`）。这就是已知近似第 5 条（`host_ok` 只数行数，不检查 `uri-host [":" port]`），而且有实现差异作证，应当收紧。
- **超大长度**：对于 `cl-huge` 和 `chunk-size-overflow`，fvh 正确解析出 10^23 字节，然后一直等 body；nginx 和 Go 直接回 400。规范允许这两种行为（`ONeedMore` 没有活性要求，见已知近似第 7 条）。设不设上限是部署策略，不属于分帧规范。

## 对照：Proven-Commons/http（Lean 4）

[Proven-Commons/http](https://github.com/Proven-Commons/http)（main `5a3f280`，2026-11-20）用 Lean 4 写了 RFC 9112 请求头解析和分帧，并带有证明。按宪章它只作参考，fv-http 不依赖它的任何定义或证明。这里只把它的可执行程序 `httphead` 当作又一个差分目标。

- **构建**：用 nixpkgs 的 `lean4` 4.35.0（与它的 `lean-toolchain` 一致）和 nixpkgs 的 gcc 运行 `lake build httphead`。
- **接入**：`diff/lean_pc.py` 是离线目标，用 `run.py --lean-pc <httphead>` 启用。它把 `httphead serve` 的 `head`、`chunk` 两个问答拼成请求流。持久连接规则（RFC 9112 §9.3）由适配器补上，因为那个库只管分帧。适配器是测试代码，不在任何证明里。
- **结果（84 个载荷）**：82 个一致，2 个提前停止，**0 个分歧**。能解释它的最佳固定 Profile 只开了 `skip_leading_empty`，其余开关全关。这与它 README 里「凡是 RFC 允许修复的地方一律拒绝」的说法一致。它接受请求行之前的空行，这是 RFC 9112 §2.2 的 SHOULD。
- **两处提前停止**，都是它比我们的 strict 更严：
  - `host-obs-text`：它按 `uri-host [":" port]` 检查 Host 的值，我们不检查（已知近似第 5 条）。这是第三个独立证据，说明近似第 5 条应当收紧。
  - `te-param`（`chunked;a=b`）：它拒绝，我们接受。RFC 9112 §7 的 transfer-coding 文法允许参数，但 chunked 没有定义任何参数，所以拒绝也在 RFC 允许的范围内。可以考虑加一个 Profile 开关，或者在 strict 下直接拒绝。
- **另外两种独立写法给出相同的结论**：`target-obs-text` 两边都拒绝，`host-empty` 两边都接受。对超大的 Content-Length 和 chunk-size，它直接停止；我们的规范在等更多输入。两者都被 `Allowed` 允许。
