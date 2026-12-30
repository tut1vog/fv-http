# 流、关停与设置前缀

基线 a7e180907a1039f09eb8198729e8e82bb03a570f。接续 #1032 的 8f502bebb4cb45cdce2b121db34acc4d4f96a471。[累计验收](hf-y.md)。

- RFC 9000 §3.2。HYLane.four_stages 在 HYDirect3 请求的四个前缀区分尚未创建、高流 4 到达后隐式创建流 0、流 0 已到达十字节、已读但尚未解码。旧 XStep 在首个位置也能写，send_iff 对接创建门以及发送侧存活、FIN 和 reset。只检查请求流生命周期，不检查流控额度。
- RFC 9113 §6.8。HYBye.receiving 从 URun 得到读侧 Descends。HFXH2FreeEx.last_goes_up 已反驳发送侧的无条件命题。separation 明确读侧仍成立，sending 和 necessary 把逐次发送检查与输出表对应，next_read 恢复 can_read 的该项前提。proper 让第二条 1 在途，接收侧仍见 3。equality 对照 RFC 9114 §5.2，H2 的等号不保证未处理，H3 的等号在拒绝范围。
- RFC 9113 §8.7 和 RFC 9114 §4.1.1。HYRetry 对每个连接、流及尝试记录进度、发信和收信。at_issue 复用 truthful 和 reject_only_before_work。known 还要求作出明确拒绝后停止对该尝试登记工作，属于严格子域。rejected 检验两版拒绝，unresolved 证明单向 STOP 同时容许已上交与未上交，in_transit 区分发送与送达。retry_identity 只针对有未处理保证的跨连接重试。尚无多流复用或底层复位与日志的逐步对应。
- RFC 9114 §7.2.4.2。HYSettings.during 对每一前缀检查 In_、未协商时的 Out 及指定控制流收到设置后的采纳与 Out。固定控制流编号，解码上限取本端配置。finish 单独登记最终条件。restore 恢复 H3Budgeted，未更改旧域。stages 与 frontiers 在 HFXBudgetEx.good_t 第 4、7、10 步复核双方未收、单方和双方采纳。abort_live 证明双方离开前不欠未发生步骤的检查，abort 排除完成。remembered 让同一 late_t 在默认和记忆预算下得到相反判断，采用相同记忆与新配置。restarted 验证拒绝后另起连接的重试契约，实际安全级别和握手拒绝来自外部。未将所有步骤和级别绑定到同一 QUIC 重启执行。

Rocq 9.3.0 下运行 `dune build theories/HYBye.vo theories/HYLane.vo theories/HYSettings.vo`，含 HYRetry，28 项 Print Assumptions 均闭合。HF 模块未变。上游 #1030 的 check-iv-xi 已通过 1779 项，#1031 的 check-delta-i 已通过 780 项。
