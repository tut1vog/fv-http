# 仓库根目录的便捷入口；完整的检查列表见 .github/workflows/ci.yml。

.PHONY: check-sd-ii check-sd-ii-b check-sd-ii-c check-sd-ii-d check-sd-ii-e check-sd-ii-f check-sd-ii-g check-sd-ii-h check-sd-ii-i check-sd-ii-j check-sd-ii-k check-sd-ii-l check-sd-ii-m check-sd-ii-n check-sd-ii-n2 check-sd-ii-n3 check-sd-ii-o check-ev check-eval check-jd check-jdc check-td check-td-sigma check-td-measure check-lr check-eb check-ar

# EV（独立评价）证据文件的一致性检查与检查脚本的回归测试，见 docs/ev-protocol.md 第 7 节
check-ev:
	python3 scripts/check-ev.py
	python3 scripts/test_check_ev.py

# EVAL（理论解释能力的评价）协议与基准的检查和回归测试，见 docs/eval-protocol.md、docs/eval-protocol-v2.md
check-eval:
	python3 scripts/check-eval.py
	python3 scripts/test_check_eval.py

# JD（第二阶段：解释能力的要求与评价程序）的登记检查与程序测试，见 docs/jd-v1.md、docs/phase-2.md
check-jd:
	python3 scripts/check-jd.py
	python3 scripts/test_jd_eval.py
	python3 scripts/jd_c1.py
	python3 scripts/test_jd_c1.py

# JD-C（候选理论的登记与比较），见 docs/jd-c-v1.md
check-jdc:
	python3 scripts/check-jdc.py
	python3 scripts/test_check_jdc.py

# TD（设计章程、受限上下文与联合观察、组件描述的分离）的登记检查，见 docs/td-v1.md、docs/td-ii-a-v1.md、docs/td-ii-b-v1.md
check-td:
	python3 scripts/check-td.py
	python3 scripts/test_check_td.py

# TD-Σ（异构理论族）的登记一致性与引用检查，见 docs/td-sigma-v1.md；不读 evidence/eb/
check-td-sigma:
	python3 scripts/check-td-sigma.py --report
	python3 scripts/test_check_td_sigma.py

# EB（独立评价基准）的契约、合成案例与基准版本的检查，见 docs/eb-v1.md
check-eb:
	python3 scripts/check-eb.py
	python3 scripts/test_check_eb.py
	python3 scripts/eb_pilot.py
	python3 scripts/test_eb_pilot.py
	python3 scripts/eb_protocol.py
	python3 scripts/test_eb_protocol.py
	python3 scripts/eb_freeze.py
	python3 scripts/test_eb_freeze.py

# 联合观察与合同的定义闭包（docs/td-ii-a-v1.md 第 9 节、docs/td-ii-b-v1.md 第 8、9 节）；在 nix develop 中运行，先编译 theories
check-td-measure:
	python3 scripts/check-td.py --measure

# LR（文献与理论定位审计）的登记检查，见 docs/lr-v1.md、docs/lr-v2.md、docs/lr-v3.md、docs/lr-v4.md、docs/lr-v5.md、docs/lr-v6.md、docs/lr-v7.md、docs/lr-v8.md
check-lr:
	python3 scripts/check_lr.py
	python3 scripts/test_check_lr.py

# 统一证明资产登记（AR）：登记表一致性、覆盖率报告与校验器的回归测试，见 docs/asset-registry.md
# 先按登记表重新生成 AR 报告的派生区域与入口文档（docs/entry/README.md）；生成结果不要提交，
# main 合并后会重新生成，提交了可用 python3 scripts/entry-docs.py reset --base origin/main 恢复。
check-ar:
	python3 scripts/entry-docs.py generate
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

# SD-II-A（HTTP 语义完整性的历史覆盖审查）的登记检查与回归测试，见 docs/sd-ii-a-v1.md
check-sd-ii:
	python3 scripts/check-sd-ii.py --report
	python3 scripts/test_check_sd_ii.py

# SD-II-B（R3 与 R7 的候选规约）的登记检查与回归测试，见 docs/sd-ii-b-v1.md
check-sd-ii-b:
	python3 scripts/check-sd-ii-b.py
	python3 scripts/test_check_sd_ii_b.py

# SD-II-C（R3 与 R7 作用于 HTTP 消息）的重新评价登记检查与回归测试，见 docs/sd-ii-c-v1.md
check-sd-ii-c:
	python3 scripts/check-sd-ii-c.py
	python3 scripts/test_check_sd_ii_c.py

# SD-II-D（HTTP/1.1 请求响应联合安全性质）的登记检查与回归测试，见 docs/sd-ii-d-v1.md
check-sd-ii-d:
	python3 scripts/check-sd-ii-d.py
	python3 scripts/test_check_sd_ii_d.py

# SD-II-E（SD 1.0 违反的独立安全意义）的登记检查与回归测试，见 docs/sd-ii-e-v1.md
check-sd-ii-e:
	python3 scripts/check-sd-ii-e.py
	python3 scripts/test_check_sd_ii_e.py

# SD-II-F（请求来源与处理授权的语义可靠性）的登记检查与回归测试，见 docs/sd-ii-f-v1.md
check-sd-ii-f:
	python3 scripts/check-sd-ii-f.py
	python3 scripts/test_check_sd_ii_f.py

# SD-II-G（R3 违反的可靠性）的登记检查与回归测试，见 docs/sd-ii-g-v1.md
check-sd-ii-g:
	python3 scripts/check-sd-ii-g.py
	python3 scripts/test_check_sd_ii_g.py

# SD-II-H（授权违反的语义可靠性）的登记检查与回归测试，见 docs/sd-ii-h-v1.md
check-sd-ii-h:
	python3 scripts/check-sd-ii-h.py
	python3 scripts/test_check_sd_ii_h.py

# SD-II-I（授权结果与检查义务）的登记检查与回归测试，见 docs/sd-ii-i-v1.md
check-sd-ii-i:
	python3 scripts/check-sd-ii-i.py
	python3 scripts/test_check_sd_ii_i.py

# SD-II-J（HTTP/1.1 联合安全性质收敛）的登记检查与回归测试，见 docs/sd-ii-j-v1.md
check-sd-ii-j:
	python3 scripts/check-sd-ii-j.py
	python3 scripts/test_check_sd_ii_j.py

# SD-II-K（历史安全语义对应）的登记检查与回归测试，见 docs/sd-ii-k-v1.md
check-sd-ii-k:
	python3 scripts/check-sd-ii-k.py
	python3 scripts/test_check_sd_ii_k.py

# SD-II-L（历史安全事实与 DCore 的严格对应）的登记检查与回归测试，见 docs/sd-ii-l-v1.md
check-sd-ii-l:
	python3 scripts/check-sd-ii-l.py
	python3 scripts/test_check_sd_ii_l.py

# SD-II-M（DCore 违反的独立安全意义）的登记检查与回归测试，见 docs/sd-ii-m-v1.md
check-sd-ii-m:
	python3 scripts/check-sd-ii-m.py
	python3 scripts/test_check_sd_ii_m.py

# SD-II-N（R3keep 的独立安全语义，第一轮：请求目标）的登记检查与回归测试，见 docs/sd-ii-n-v1.md
check-sd-ii-n:
	python3 scripts/check-sd-ii-n.py
	python3 scripts/test_check_sd_ii_n.py

# SD-II-N 第二轮（字段与消息内容的安全语义）的登记检查与回归测试，见 docs/sd-ii-n-v2.md
check-sd-ii-n2:
	python3 scripts/check-sd-ii-n2.py
	python3 scripts/test_check_sd_ii_n2.py

# SD-II-N 第三轮（消息来源、提前终止与响应归属）的登记检查与回归测试，见 docs/sd-ii-n-v3.md
check-sd-ii-n3:
	python3 scripts/check-sd-ii-n3.py
	python3 scripts/test_check_sd_ii_n3.py

check-sd-ii-o:
	python3 scripts/check-sd-ii-o.py
	python3 scripts/test_check_sd_ii_o.py
