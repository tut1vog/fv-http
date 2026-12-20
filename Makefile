# 仓库根目录的便捷入口；完整的检查列表见 .github/workflows/ci.yml。

.PHONY: check-ev

# EV（独立评价）证据文件的一致性检查与检查脚本的回归测试，见 docs/ev-protocol.md 第 7 节
check-ev:
	python3 scripts/check-ev.py
	python3 scripts/test_check_ev.py
