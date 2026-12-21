# 仓库根目录的便捷入口；完整的检查列表见 .github/workflows/ci.yml。

.PHONY: check-ev check-ar

# EV（独立评价）证据文件的一致性检查与检查脚本的回归测试，见 docs/ev-protocol.md 第 7 节
check-ev:
	python3 scripts/check-ev.py
	python3 scripts/test_check_ev.py

# 统一证明资产登记（AR）：登记表一致性、覆盖率报告与校验器的回归测试，见 docs/asset-registry.md
check-ar:
	python3 scripts/ar-check.py --report
	python3 scripts/test_ar_check.py
	python3 scripts/ar-graph.py check
	python3 scripts/test_ar_graph.py
	python3 scripts/ar-evidence.py check
	python3 scripts/test_ar_evidence.py
	python3 scripts/ar-delta.py check
	python3 scripts/test_ar_delta.py
	python3 scripts/ar-final.py check
	python3 scripts/test_ar_final.py
