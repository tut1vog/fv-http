# HTTP/1.1 双向增量独立实验

本轮补测首轮预实验未区分的正常 EOF、传输丢失、等待 100、提前终答及连接复用。三个实施方均使用新上下文，限读同一份去注释规约包和各自的文件。实现只用 Python 3 基础操作，不用 HTTP 库、已有实验或原始 RFC。文件系统仍然共享，隔离依靠任务约束。另设独立评价方，允许核对原始规范，禁止查看集成测试和形式化源码。

## 输入与重放

[恢复脚本](restore.sh)核对原始清单及补充包中每个去注释模块的摘要。初始包共 336 个模块，清单 SHA-256 为 `e42117f7ed7b84369f455a660ff8183ec751438ae9f7cc34c882407d16c1d006`。从提交 `8e79c6c8` 提取闭包，恢复提交时清掉的三处文件末尾空行。补充材料另按 [SHA-256 清单](supplement.sha256) 验证，保留冻结时 HFServerInterim 文件末尾的空行。A 收到 HFClientStream，B 收到 HFServerInterim，C 收到全部补充模块并以同名文件覆盖原定义。重放脚本仅向临时目录写入。将八个补充模块覆盖到该输入后，独立目录的全部 HF 模块已用 Rocq 9.3.0 和 Stdlib 9.2.0 编译。

```sh
bash experiments/hf-viii/duplex/restore.sh
cd experiments/hf-viii/duplex
python3 -B -m unittest -v test_exchange test_review
```

## 共同接口

一条连接对应一个对象。客户端 [A](client-gaps.md) 提交 GET、HEAD 或 POST，服务器 [B](server-gaps.md) 按原始授权组件、空格与路径含查询构造 GET 表示，POST 回显输入。路径 /reject 在头部立即决定 403。代理 [C](proxy-gaps.md) 在两个独立的明文连接间中继。无可用日历时钟。三方以字节串表示本地写入，以 open、fin、lost 表示输入状态。tick 表示客户端的等待期限已到。测试中的 close 表示本地生命周期结束，不能据此证明对端已收到最后一段字节。

[集成测试](test_exchange.py)分别以整段、逐字节和七字节片段交付，贯穿直连与代理两条路径。覆盖等待及超时、连续信息响应、提前拒绝、定长与分块、复用及截断。[独立测试](test_review.py)与[审核报告](review.md)保留初测发现，区分协议强制项、建议和实现策略。

## 规约问题和复验

- A 发现定长序列化器排除 Transfer-Encoding，原来的 CompliantXRun 无法直接表达分块与 Expect 同用。补发 [HFClientStream](../../../theories/HFClientStream.v)。`fixed` 分离定长限制，`plan` 把流式写入接入 Expect，`held` 保留正文等待条件。A 已凭补发材料独立复验。已知长度时强制选择单一分块按 Must 级评价，须预先知道下一跳支持 HTTP/1.1。
- A 收到旧版响应时，定界规则与连接是否可复用必须分别检查。C 对 426 既须剥离上游控制选项也须满足下游发送条件。[HFH1DuplexPolicy](../../../theories/HFH1DuplexPolicy.v)将两组原有条件分别组合，禁止仅凭无正文或成功剥离就判为合规。
- B 提出的 100 后拒绝、空目标主机早拒绝问题涉及日志与线上顺序。[HFServerInterim](../../../docs/hf-server-interim.md) 保持 100 和 400 归属同一位置，未完成请求不交给应用。B 复验了新连接与复用连接的七种输入。示例的原因短语与实验实现不同。

## 结果

集成测试 10 项、独立评价 14 项均通过，无跳过或预期失败。初评时旧版本传输编码、条件请求以及 426 处理出现偏差。实施方依据原包修正，独立评价方复验。条件请求限于实验中每条路径有当前表示、无实体标签、无修改时间的应用。代理在补发后保留其显式提名 Transfer-Encoding 的选择，`HFH1DuplexPolicy.streamed` 还给出不提名的生成见证。两种选择都须先处理入站控制选项。

本轮没有覆盖所有 HTTP 方法、内容编码、缓存、真实传输或完整的协议组合。跨版本独立实验见[多版本流](../streams/README.md)。受限实现通过抽样不能推出 HF-L3。
