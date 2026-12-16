# 规约验证（spec validation）

这里的工具检查 Rocq 规约有没有**如实说出 RFC 9112/9110/9111 的意思**，不找实现的 bug。它们都不属于规约本身，也不进任何证明。结论与待处理的缺陷见 `docs/validation.md`。

| 方法 | 目录 | 做什么 | 结果 |
| --- | --- | --- | --- |
| (a) ABNF 逐条比对 | `abnf/` | 从 RFC 源文件机械抽出 Collected ABNF（`fetch.sh`、`extract_abnf.py`），把 `Grammar.v`/`Response.v` 里抽取出的 `rule` 项（`GrammarDump.v` → `dump.exe`）与同名 RFC 规则做**语言等价判定**（Brzozowski 导数 + 对偶 BFS，给出最短反例；与 `Abnf.matchb` 不共享代码）。`--selftest` 对每条规则逐个尝试单字节变异，确认比较器能分辨出至少一个 | `results/abnf.md` |
| (a') 按文法生成报文 | `gen/gen.py` | 从 RFC 文法随机生成请求、响应、chunked 内容，要求 `spec strict` 接受且读出相同内容（查“过窄”）；再做单字节变异，若 strict 接受了 RFC 文法之外的头部或 chunked 内容就报告（查“过宽”）。`--lenient` 是对 harness 本身的检查：lenient profile 必须被报成过宽 | `results/gen.md` |
| (b) RFC 示例回归 | `examples/` | RFC 9110/9111/9112 的全部 72 个 `http-message` 示例（`rfc-examples.json`，由 `examples.py --extract` 生成），逐个跑抽取出的解析器，日期和实体标签另用独立实现（Python datetime、RFC 9110 §8.8.3 文法）对照 | `results/examples.md` |
| (c) 独立对抗式评审 | — | 两个评审者只读 RFC 原文和**去掉注释的** `.v` 文件（不读 docs、README、设计稿），分请求方向、响应方向列出不一致，见证用 oracle 复核 | `docs/validation.md` |
| (d) 外部对照 | `gen/lean_cross.py` | 把 (a') 的生成请求及其变异同时交给规约（strict/lenient）和 Proven-Commons/http 的 `httphead`，按 lean-in-range / lean-wider / lean-narrower / boundary 分类，再人工分诊为规约过窄、规约过宽或实现偏差 | `results/lean-pc.txt` |
| (e) 字段解析器差分 | `fields/` | 抽取 `http_date`、`etag_list`、Range、Content-Range、Cache-Control、delta-seconds（`FieldsDump.v` → `fields.exe`），与按 RFC 文法写的 Python 参照实现比对，输入由文法生成再变异 | `results/fields.md` |
| (f) 真实 server 实测对照 | `garden/` | HTTP Garden 在 nginx、Go、Node、hyper、gunicorn 上的实测请求流（`garden/data/`，80 个载荷 + 27 个模糊发现）与当前规约 strict/lenient/4096 个分帧 profile 的请求流比对，每处不一致人工分诊（`compare.py` 里的 `TRIAGE`） | `results/garden.md` |
| (g) 独立来源的用例 | `xcheck/` | h2spec 的 147 条服务器用例、gRPC 官方协议文档与互通测试、RFC 9204 附录 B、RFC 9114 §4.2–§4.3，转成输入和期望结论，交给抽取出的 H2/H3/gRPC/QPACK 模型（`XcheckDump.v` → `xcheck.exe`）；驱动只负责逐帧串起各层，边界见 `xcheck/README.md` | `results/xcheck-*.txt` |
| 需求表审计 | — | 逐条核对 `docs/rfc-requirements.md` 中标为「已形式化」的 189 条（RFC 9112 全部，RFC 9110 的报文、连接相关小节）是否真有定义体现 | `results/requirements-audit.md` |

## 运行

```sh
nix develop --command dune build
./_build/default/validation/abnf/dump.exe > /tmp/hand.tsv
python3 validation/abnf/abnf_check.py /tmp/hand.tsv --selftest
python3 validation/examples/examples.py _build/default/validation/gen/oracle.exe
python3 validation/gen/gen.py _build/default/validation/gen/oracle.exe --n 2000 --seed 1
python3 validation/fields/fields_check.py _build/default/validation/fields/fields.exe --seed 1
python3 validation/garden/compare.py --markdown validation/results/garden.md   # 约 4.5 分钟
# 需要 Proven-Commons/http 的 httphead（lake build httphead）
python3 validation/gen/lean_cross.py _build/default/validation/gen/oracle.exe path/to/httphead
```

`gen/oracle.exe` 是抽取出的规约的逐行驱动（`REQ`/`REQL`/`RESP`/`RESPL`/`DATE`/`ETAG`），协议写在 `gen/oracle.ml` 开头。

CI 跑 (a) 和 (b)（不一致即失败），以及一轮小规模的 (a')（只报告）。

## 来源

- RFC 9110/9111/9112：httpwg/http-core 仓库的编辑稿 XML（与 `scripts/rfc-reqs` 同源），`abnf/fetch.sh` 重新抽取。
- RFC 5234 附录 B.1：照原文录入（`abnf/rfc/rfc5234-core.abnf`）。
- RFC 3986 附录 A：取自 PyPI 包 `abnf` 2.9.1 的转写（rfc-editor.org 在这个沙箱里访问不到），更新时应与 RFC 原文核对。
- ABNF 规则名不区分大小写，所以每份文档有自己的命名空间：RFC 9110 的 `Host` 字段与 RFC 3986 的 `host` 是两条规则；`<x, see [DOC] …>` 这样的散文值解析为 DOC 中的规则 x。
