# implementations：各实现的代码层验证

`theories/` 里是各实现的函数模型与 profile、配对定理和安全定理，用 dune（Rocq 9.3）构建。这里放把这些模型接到真实 C 代码的证明：每个实现一个目录，按实际做到的验证深度设子目录，不要求每个实现都有代码层证明。新增实现时，在这里加一个目录，在根目录 `flake.nix` 加它的工具链，在 CI 加一个构建任务。

## 组织原则

| 角色 | 含义 | nginx | HAProxy | curl |
| --- | --- | --- | --- | --- |
| C 输入 | 生成 Clight 的 C（逐字抽取或手写结构调整副本），以及抽取脚本 | `clight/<单元>/` | `c/`、`scripts/extract*.py` | `c/` |
| Clight AST | clightgen 在构建时生成，不提交 | `_build/<单元>/theories/*.v` | `theories/Clight/`、`h1/Clight/` | `c/curl.v` |
| 代码层纯模型 | C 函数的纯函数模型（与 C 同形） | `model/`（Rocq 9.3 下也编译，供 `bridge/` 用） | `model/`（`HapFV`，Rocq 9.3 下也编译）、`theories/Model/` | 直接用 `theories/CurlCore.v` |
| 合同与证明 | VST 函数规范与 `semax_body`，或 Clight 小步语义上的证明 | `proofs/<单元>/`、`proofs/_shared/` | `theories/Verif/`、`h1/theories/` | `proofs/` |
| 桥接 | 代码层模型与 fv-http 协议层模型的等价、实现精化 | `bridge/`（`FvNgxBridge`） | `bridge/`（`FvHapBridge`）、`theories/Verif/Bridge.v` | 证明直接针对 `CurlCore` |
| 等价证据 | 手写副本与原函数的差分测试（不进 CI） | `difftest/` | `scripts/difftest/` | — |
| 审计 | 无 `Admitted`、公理白名单 | `tools/audit.py`、`tools/check-audit.py` | `scripts/check-assumptions*.sh` | — |
| 来源 | 上游版本、源码哈希、移植记录 | `units.tsv`、`NOTICE`、`docs/nginx-port.md` | `scripts/upstream*.sha256` | `c/curl.c` 文件头 |
| 工具链 | 根目录 `flake.nix` | `.#nginx`：Rocq 9.1.1、VST 2.17、CompCert 3.18（arm64-macosx） | `.#haproxy`：Rocq 9.1.1、VST 2.17、CompCert 3.18（x86_64-linux） | `.#vst` + `setup.sh`：Rocq 9.2、VST 2.17、CompCert 3.18 |

`interfaces/` 不是实现：它放同时使用几份实现语义的例子（[`docs/iv-iv.md`](../docs/iv-iv.md)），由 `scripts/check-iv-clients.sh` 编译。

HAProxy 与 curl 的目录在这次整理中只是整体搬动（原 `haproxy-c/`、`vst/`），内部结构未改，所以子目录名与 nginx 不同；上表给出对应关系。

## 构建隔离

- `dune build`：核心理论、各实现的协议层模型、nginx 与 HAProxy 的纯模型 `implementations/<实现>/model` 与桥接 `implementations/<实现>/bridge`。不需要 VST，修改 HTTP 理论只重编这些。
- `make -C implementations/nginx [U=<单元>]`、`make -C implementations/haproxy`、`make -C implementations/haproxy/h1`、`make -C implementations/curl`：各实现的代码层证明，各用自己的工具链，互不依赖。
- CI：`build` 与审计任务跑 dune 部分；`nginx-vst`、`haproxy-vst`、`curl-vst` 汇总各实现的代码层证明，工具链按 `flake.nix` 与 `flake.lock` 缓存。代码层证明按目标（nginx 的每个单元、`haproxy/main`、`haproxy/h1`、`curl/main`）增量构建，每个目标在全新检出上从头构建；输入与 main 上一次可信运行逐字节相同的目标复用其结果（`docs/ci.md`）。
