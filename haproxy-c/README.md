# haproxy-c：HAProxy chunked 解析 C 代码的 VST 证明

`theories/HapChunked.v` 里的 HAProxy chunked 模型是按 C 代码手写的；这里用 VST 证明 HAProxy v3.5.0（commit cf7df90c）的 C 代码确实实现了这个模型，把"手写模型忠实于 C"这一假设换成机器检查的定理。工具链：Rocq 9.1.1、VST 2.17、CompCert 3.18 的 clightgen（`flake.nix`，CompCert 是非自由软件，需要 `NIXPKGS_ALLOW_UNFREE=1 nix develop --impure`）。

```
NIXPKGS_ALLOW_UNFREE=1 nix develop --impure --command make   # 证明 + 公理检查
sh scripts/difftest/run.sh 300000 1                          # 去 goto 副本的差分测试
```

## 证明了什么

| 定理 | 文件 | 内容 |
|---|---|---|
| `cls_spht`、`cls_tok`、`cls_ctl` | `Verif/Classes.v` | C 的 `http_char_classes` 表（src/http.c）在全部 256 个字节上的 SPHT/TOKEN/CTL 位，与模型的 `hap_spht`、`hap_tok`、`hap_ctl` 相同 |
| `body_hex2i` | `Verif/Verif_hex2i.v` | `hex2i` 返回模型 `hexval` 的值，非十六进制字符返回 -1 |
| `body_ext` | `Verif/Verif_ext.v` | `h1_parse_chunk_ext(end, ridx)` 精化 `escan (ETop false)`：遇到合法结尾的 CR 返回 CR 的位置，扩展不合法返回正数，数据不够返回 0 |
| `body_line` | `Verif/Verif_line.v` | `h1_parse_chunk_size` 的 size 行部分（十六进制、2^52 上限、空 size、扩展、CRLF）精化 `chunk_line`：返回 1 时给出的 size 和行尾位置与模型相同，0 对应 `LnMore`，-1 对应 `LnErr` |
| `c_line_ok`、`c_line_complete` | `Verif/Bridge.v` | 接上 fv-http 的 `chunk_line_back`/`chunk_line_fwd`：C 代码返回 1 当且仅当输入以规范关系 `CLine` 的一行开头（RFC 9112 chunk-size 与 chunk-ext、CRLF、size 小于 2^52），且报告的 size 与行尾一致 |
| `same_hex2i` | `Verif/SameAsOriginal.v` | `hex2i` 在原样抽取和去 goto 副本里的 Clight 完全相同 |

`scripts/check-assumptions.sh`（`make` 最后一步）检查没有 `Admitted`，且这些定理只依赖 VST 自身用的公理（排中律、外延性、Dedekind 实数的两条）。

这些都是部分正确性（终止没有证明），针对 x86-64 LP64。

## 可信基（TCB）

1. **抽取**。`scripts/extract.py` 逐字复制 HAProxy 的函数（`hex2i`、`b_*` 缓冲区函数、`h1_skip_chunk_crlf`、`h1_parse_chunk_ext`、`h1_parse_chunk_size`、`http_char_classes`），先核对 `scripts/upstream.sha256` 里四个源文件的哈希。前置的 `scripts/prelude.h` 把 `likely`/`unlikely` 定义成恒等、`forceinline` 定义成 `inline`、`__builtin_constant_p` 定义成 0，并给出 `struct buffer` 和 `HTTP_IS_*` 宏；这些替换是信任的。`scripts/epilogue.h` 只加函数指针全局量，让 clightgen 保留 static 函数。
2. **去 goto**。VST 没有 goto 规则。`scripts/mk_nogoto.py` 生成 `c/hap_chunk_nogoto.c`：`h1_parse_chunk_ext` 的 4 个 `goto out` 换成 `return -ridx`（标签后面只有这一句）；`h1_parse_chunk_size` 里 `restart:` 到 `need_more:` 之间的代码移到辅助函数 `h1_chunk_size_line`（`scripts/nogoto_chunk_size.c`），三个出口变成返回 1/0/-1。改动见 `scripts/nogoto.diff`。两份代码的等价性靠差分测试而不是证明：`scripts/difftest` 在 ASan/UBSan 下用随机环形缓冲区（含跨越缓冲区末尾的行）比较原版与副本，种子 1 跑 30 万例、种子 2 跑 10 万例，0 差异；三个人为变异（去掉空名字检查、把 2^52 掩码改成 0xE…、去掉反斜杠转义）分别在第 24、148、214 例被抓到。
3. **clightgen** 把 C 翻译成 Clight，以及 CompCert 的 C 语义本身。
4. **规范**。`Verif/Specs.v` 里的函数规范，特别是表的初值 `cls` 取自 clightgen 输出的 `gvar_init`。

## 没有证明的部分

- `h1_parse_chunk_size` 本身（环形缓冲区上的外层循环：跨越末尾时调用 `b_slow_realign_ofs` 重新对齐再重试）。它只是在连续内存上调用已证明的 `h1_chunk_size_line`；对齐函数会改写 `trash` 和缓冲区，需要为它写假设规范。`theories/Model/Prefix.v` 已经证明了需要的模型引理：数据不够时多给字节不改变已经得出的结论（`chunk_line_app_ok`、`chunk_line_app_err`）。
- `h1_skip_chunk_crlf`（chunk 数据后的 CRLF）和 `b_peek` 等缓冲区函数。
- 读源码时注意到的一处：`h1_skip_chunk_crlf` 出错时用 `ptr - __b_peek(buf, stop)` 计算位置，没有经过环绕，`ptr` 已经绕回缓冲区开头时结果差一个缓冲区大小（而且是越界指针相减）。调用者 `h1_parse_chunk` 不用这个返回值的大小，只看正负，所以不影响解析结果。

## 许可

`c/hap_chunk.c` 与 `c/hap_chunk_nogoto.c` 含有逐字复制的 HAProxy 代码，保留原许可：`include/haproxy/*.h` 的部分是 LGPL-2.1，`src/http.c` 的字符表是 GPL-2.0 或更高版本。`theories/Clight/` 是 clightgen 从这两个文件生成的。
