# HF-VIII 独立实现实验

HF-VIII 以独立实现检验规约能否支撑客户端、服务器和代理互操作。首轮仅覆盖 HTTP/1.1 的部分内存接口。后续各轮分别扩展多版本流、共享缓存、字段压缩、协议切换和早期数据。各轮范围与输入不同，不能合计为完整 [HF-L3](../../docs/hf-goals.md) 验收。这里的 Python 实现只用于实验。

本轮三方集成和独立评价的判定见[技术验收记录](../../docs/hf-acceptance.md)。下文按实验轮次保留各自的输入和边界。

## 回归入口

在仓库根目录运行 `bash scripts/check-hf-viii.sh`。PR 检查的 lines-2 组会执行同一脚本并报告失败。各组用独立 Python 进程运行，避免相同模块名互相影响。该脚本执行角色自测与独立评价用例，不重建历史输入。复现盲测包需按各目录的复现脚本另行核对。

| 复验 | 核对重点 | 范围限制 |
| --- | --- | --- |
| [时钟与可变资源](streams/assessment.md#clocked-cache-transactions) | 三种直连与九种代理路径、验证和失效 | 固定源、单变体、串行事务 |
| [修改日期](streams/assessment.md#civil-clock-follow-up)和[缓存](cache/assessment.md#civil-comparisons) | 日期生成、闰秒、304、HEAD 与 Age | 完整民用时刻由调用方提供，未验证外部时钟 |
| [尾部字段](streams/assessment.md#trailer-fields) | 空列表成员、逐跳清除、保留承诺与完成时机 | 一种已知列表扩展，串行应用接口 |
| [三方集成入口](streams/assessment.md#integrated-service) | 同一会话中的范围、缓存、取消、关闭及写入失效 | 已建立通道、一个来源、串行写入 |

以下材料与隔离说明首先描述首轮 HTTP/1.1 实验。后续实验索引见文末。

## 材料与隔离

实施方分别使用不继承维护者对话的上下文，只允许阅读规约包中的 .v 文件及自己的工作，使用 Python 3 基础字节操作，不得查原始 RFC、其他实现、评价方材料、网络或 HTTP 库。三方共享 API 约定和应用行为。评价方可查原始标准。隔离依赖任务指令和独立上下文，工作区仍然共享，未做文件系统级隔离，也无法排除模型已有的协议知识。

从提交 `8271475f` 复现实验输入。打包程序沿 HF 的导入闭包复制 95 个 HF 模块和 34 个依赖模块，去掉注释以排除内嵌原文、参考链接和实现说明，保留形式定义、证明和例子。包内另有构建配置和 SHA256SUMS。对两个新目录分别生成的清单 SHA-256 均为 `33898c38cdc6a32bfdc5be2a3fda00caf852c3ee940ed441782694a0a64740d9`。实际在独立目录用 Rocq 9.3.0、Stdlib 9.2.0 编译了全部 129 个模块。核对须在构建前执行，因为它也拒绝额外文件。

```sh
work=$(mktemp -d)
python3 scripts/hf-bundle.py "$work/spec"
python3 scripts/hf-bundle.py --verify "$work/spec"
(
  cd "$work/spec" || exit 1
  dune build --root . $(for f in theories/HF*.v; do echo "${f%.v}.vo"; done)
)
```

## 角色和可观察结果

| 角色 | 输入和输出 | 实施记录 |
| --- | --- | --- |
| A [客户端](client.py) | 生成发给代理的请求，从响应序列返回最终状态、内容及剩余字节 | [客户端记录](client-gaps.md) |
| B [源服务器](server.py) | 读取一个请求，GET 的表示为 ok，HEAD 与之对应，POST 回显内容 | [服务器记录](server-gaps.md) |
| C [代理](proxy.py) | 分别转发请求和响应，每次返回已重写的消息及输入余量 | [代理记录](proxy-gaps.md) |

实验限明文 http、普通主机、完整内存输入、GET、HEAD 和 POST。两个转发方向都检查消息余量。应用对所有路径返回相同结果，因此互操作成功不能证明路由选择正确。服务器与代理均假定没有可用日历时钟。计时、TCP、TLS、流量控制及持久连接调度不在本轮接口内。

在仓库根目录运行以下命令。角色自测与跨角色测试分开执行。

```sh
python3 -B experiments/hf-viii/client.py
python3 -B experiments/hf-viii/test_interop.py -v
python3 -B experiments/hf-viii/test_review.py -v
```

[集成测试](test_interop.py)共 10 组。依据 [RFC 9112 §3.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-3.2)、[§6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3)、[§7.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-7.1)、[RFC 9110 §7.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.6) 和 [§15.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.2)设计。另有应用约定和具体实现选择，例如完整输入时本服务器选择发送 100。测试不能把这种选择强加给所有实现。

另设独立评价方，只读三方实现与实施记录，查阅原始 RFC，独立编写[审核用例](test_review.py)，不读取集成测试。[审核报告](review.md)保留初测和复验结果。最终 10 组集成测试与 6 组独立审核测试均通过。

## 发现与复验

| 观察 | 归类 | 处理 |
| --- | --- | --- |
| 初版服务器对合法明文绝对目标抛出 ValueError | 实现遗漏。包中已有 Spec.target_ok 和 HFTargetUri | B 仅凭原包扩大处理范围，test_absolute_at_origin 通过 |
| 初版代理拒绝带引号且含分号的块扩展 | 实现遗漏。包中已有块扩展语法 | C 仅凭原包修复，test_quoted_extension 在两个方向通过 |
| 代理在两个方向均拒绝 Transfer-Encoding 的单个尾空项 | 实现遗漏。[接收列表规则](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.1.2)在 HFSyntax.Recv、list_elems 中已有对应声明 | C 使用同一规约包修复，独立评价方复验 test_receive_single_empty_list_member 通过 |
| 客户端和代理都把未定长普通响应的输入结束视为 EOF | 实验接口缺少传输状态 | 必须区分尚可读取、正常 EOF、异常中断，并把结果与 HFClientRead 的判定核对 |
| 完整缓冲区可见 100 的顺序，无法判断发送是否及时 | 实验接口缺少双工事件 | 需要分步投递请求头、正文、响应与时钟，核对 HFProxyExpect 的触发点及发送证据 |
| 代理遇到源形式的 Host 被 Connection 指名时选择拒绝 | 已区分角色 | FwdReq 下没有合法输出，固定反向网关可用配置重建。见[目标来源与字段清理](../../docs/hf-role-composition.md#目标来源与字段清理) |

前三项复验保留在回归套件中。迄今没有要求实施方查 RFC 来补代码。其余各角色记录的限制仍须逐一核对。若只有评价方查阅原文才能澄清某个语义，须将它登记为规约缺口、修正规约、重新打包并由独立实施方复验。没有验证的行为不计为通过。

[多版本流实验](streams/README.md)另以三份独立实现检查 H1、H2、H3 及九种代理组合。

[共享缓存复验](cache/README.md)记录两位年份日期判定的规约冲突与修订。

[经典 CONNECT 实验](handoff/README.md)分别验证成功切换、拒绝时继续 HTTP 处理与隧道双向传送。

[QPACK 双端实验](qpack/README.md)覆盖独立的动态编码、解码、分片反馈与重排。

[HPACK 双端实验](hpack/README.md)复验动态表容量变化，并与 QPACK 进行逐字段转码。

[双向增量实验](duplex/README.md)另以独立三方检验等待、定界、提前响应、错误后关闭及连接复用。

[早期数据复验](early/README.md)覆盖 HTTP/2 请求字节归属、HTTP/3 设置恢复、转发标记及 425 处置。
