# 参考读取器替换的逻辑边界（IV-F02）

> **部分退役。** 报告中的双实现 PES 结论（`IVHapPES`、`IVNgxHap`、`IVNgx*PES`、`nh_pes*`）已移出 HEAD，由[固定提交](history.md)保存。组合到联合 Profile 的结论保留在 `IVNgxHapStage.nh_stage_i`。

`IVNgxHap.nh_pes` 的证明里有两个后端读取器。结论关于 HAProxy 的实现模型，证明中的参考系统用的是严格 RFC 读取器。本文说明两者的关系，以及结论保留和不保留哪些性质。

**`nh_pes` 不说明 HAProxy 与严格 RFC 读取器等价。** 两者在一般输入上不等价，这一点已有反例（见第 3 节）。

## 1. 实际实现模型中的后端读取器

组合系统是 `ParImpl … IStep … (IStepH hfull)`。HAProxy 一侧的步骤由 `PCHapImpl.IStepH` 给出，请求解析是链参数 `mr2 := HapFull.hap_full_mr`。被观察的提交都来自它。换掉参考读取器不会改变这个系统，也不会改变它的观察。

## 2. PES 性质证明使用的参考读取器

`PESSys.JSys Wc B` 是用来比较的参考双端系统：`Wc` 是写出方，`B` 是参考读取器。这里取 `B := PESChainInst.B_s`，即 Profile `strict` 下的 RFC 读取器。它只出现在参考系统和 `SysC` 中，不描述 HAProxy 的行为。

不能取 HAProxy 自己的解析器 `B_hap`：`SysC` 要求参考读取器的每次接受都是某个 Profile 的接受，而 HAProxy 接受含双引号的 request-target，没有 Profile 接受它。所以 `SysC` 对 `B_hap` 恒为假（`IVHapPES.sysc_hap_false`）。实现满足某项安全性质，不要求它满足推导该性质的每一个充分合同，也不要求它与参考语义等价。

## 3. 两者之间的观察对应

| 环节 | 内容 | 依据 |
| --- | --- | --- |
| 实现模型 → 链 | 组合的每条有限运行，其观察都是链 `JStepL`（后端为 `hap_full_mr`）的观察 | `PCNgxHapStage.nh_stage_profile_dis` |
| 忠实性 | 在 nginx 写出的字节上，HAProxy 提交的请求与 nginx 转发的请求逐个对应，method、target、content 相同（`R_hap`） | `HapTrace.hap_full_tr_sp`、`IVHapPES.view_hap` |
| 链 → 参考系统 | 每个合法转发都被 `B_s` 接受为同一个请求，且不关闭连接；链的第二跳观察因此是 `JSys Wc B_s` 的顺序观察 | `IVHapPES.ka_fwd`、`PESChainInst.racc_rfc`、`PESChain.pes138` |

对应是单向的，并且只对 nginx 写出的字节成立。两个反例说明它不能加强为等价：

- `IVHapPES.ka_h_not_all`：有合法转发被 `B_s` 接受，而被 HAProxy 拒绝（absolute-form 的主机名与 Host 不一致）。所以参考系统有 HAProxy 不会产生的提交。
- `HapReq.hap_dev_target`：有输入被 HAProxy 接受，而没有任何 Profile 接受。nginx 不会写出这样的字节，所以它不影响 `nh_pes`；换一个写出方就需要重新证明忠实性。

## 4. 最终结论保留与未保留的性质

| 性质 | 是否由 `nh_pes` 给出 |
| --- | --- |
| `GuarE`：后端提交的 (method, target, content) 序列是转发序列的前缀 | 是 |
| `CausalE`：任何时刻的提交数不超过转发数 | 是 |
| 第二跳观察属于 `JSys Wc B_s` 的顺序观察 | 是 |
| 每个被转发的请求最终被提交 | 否；HAProxy 可以拒绝 |
| 拒绝、等待、关闭的时刻与 `B_s` 相同 | 否；PES 视图不含这些事件 |
| 其余字段（头部、版本）与 `B_s` 的解释相同 | 否；PES 视图只有 method、target、content |
| HAProxy 在任意写出方的字节上安全 | 否；忠实性只在 nginx 的写出上证明 |
| 内部归属（`Attr`、`SDSafeSt`）、第一跳与响应方向 | 否 |
| HAProxy C 程序具有上述性质 | 否；C 源码到 `IStepH` 仍有未完成的义务 |

`GuarE` 与 `CausalE` 的陈述都不提到参考读取器，所以选 `B_s` 不会把严格读取器的性质加到 HAProxy 上，也不会削弱这两条结论。
