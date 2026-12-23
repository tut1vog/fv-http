# EB-II-B 的生成脚本（原样归档）

这三个脚本写出 `evidence/eb/round-3/` 中的 `protocol.json`、`models.json` 与 `layer-main.json`、`layer-controls.json`。放在这里而不是 `evidence/eb/round-3/`，因为那里的每个文件都要由 `scripts/check-eb.py` 登记。它们原先放在保管者的存档目录里，EB-II-C2 开始时随第一份编码一起封存，**揭盲之后才公开**。这里原样保留，没有改动，包括其中的容器内路径。

- `proto.py` → `protocol.json`
- `models.py` → `models.json`
- `layers.py` → `layer-main.json`、`layer-controls.json`

这些输出由 `scripts/check-eb.py` 与 `scripts/eb_freeze.py` 核对，脚本本身不参与检查。
