# HF-VIII 早期数据决策实验

三个独立实施者分别取得[接口](INTERFACE.md)与去除注释的 353 模块规约包。每人只编写自己的代码和测试，未向实施者提供 RFC、其他角色实现或评价夹具。隔离依赖任务指令，未使用独立操作系统沙箱。运行 `bash experiments/hf-viii/early/reproduce.sh` 可从 093c76c1 恢复并验证输入。运行 `bash scripts/check-hf-viii.sh` 复验。

* [客户端](client-notes.md)实现方法选择、逐帧定位 HTTP/2 早期请求、HTTP/3 恢复设置和重试决策。普通请求收到 425 时不自动重试。TLS 拒绝后的 restart 要求重建连接状态，实验没有实际发起连接。
* [反向网关](proxy-notes.md)在未知源站支持时选择等待，保留原始标记证据，发出时规范为一个值。入站请求带有标记时转交 425。前一跳使用过早期数据的证据在 H2 与 H3 采用相同解释。
* [源站](server-notes.md)将整批 TLS 处置与逐请求 HTTP 处置分开。配置许可和实例间一致性、请求处理安全性由环境提供。各项证据冲突时采用保守策略。

[独立评价](test_independent.py)依据 [RFC 8470](https://www.rfc-editor.org/rfc/rfc8470.html)、[RFC 9113 §9.2.3](https://www.rfc-editor.org/rfc/rfc9113.html#section-9.2.3)、[RFC 9114 §7.2.4.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-7.2.4.2) 和 [RFC 9204 §3.2.3](https://www.rfc-editor.org/rfc/rfc9204.html#section-3.2.3) 构造。六组测试包括 HTTP/2 每个切分点、标准及未知方法、设置变更、源站处理、256 组网关输入和跨角色 425 传递。各实验实现的优先选择只对本实验断言。表容量与字段段限额的检查采用 HFH3BaseResume 的禁止降低声明限额读法，QPACK 与 HTTP/3 可同时产生诊断。

该轮没有模拟 TLS 或 QUIC 密钥、真实握手、动态表恢复、重试调度、过期和资源上限。不能据此判定完整网络实现或其他部署策略合规。
