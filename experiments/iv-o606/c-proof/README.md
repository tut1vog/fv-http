# C 输出链证明

从 nginx 1.31.10 发布源码逐字提取 `ngx_chain_update_sent`、`ngx_chain_update_chains`、所需结构和宏，核对三个源文件的 SHA256，再生成保留原始位域的 Clight。基础类型声明采用 arm64 macOS ABI；匿名 pool-data 结构增加稳定的标签，与仓库已有提取方法一致。

| 定理 | 已证明的内容 | 仍需建立的前提或连接 |
| --- | --- | --- |
| `ChainFrame.chain_call_prefix` | 从真实函数调用入口开始，任意 Clight `step2` 有限前缀均保持保护区间；允许多节点链，节点可位于同一内存块 | 初始节点图、链指针字段受保护、`pos/file_pos` 与保护区间不重叠；尚未证明游标推进量及返回指针 |
| `RecycleFrame.recycle_prefix` | 原版回收函数体的任意有限前缀保持保护区间 | 初始指针槽类型、槽分离及布局；尚未证明活动链覆盖尚未发送的字节，也未区分其他请求遗留的空闲节点 |
| `SmallEffects.call_prefix` | 无局部内存变量、具有结构证书的函数，可把参数绑定后的不变量提升到调用入口的执行前缀 | 证书目前不支持函数调用、switch 或 goto，不能直接覆盖整个 writer |

`Effects`、`SmallEffects` 给出通用语义证明，`PointerSlots`、`TypedEffects` 验证槽写入、指针读取和保护区间的保持。实际函数的每个赋值均须通过证书，不能只按函数名假设其正确。`ChainFrame.chain_frame` 另给出终止的 big-step 版本。

这些结论没有预设发送字节的正确来源，但也没有证明来源：保护区间由调用者选定，描述符的类型集合允许多个请求的对象。只有进一步证明实际待发数据与保护区间、活动请求之间的关系，才能用于关闭 IV-O606。

使用 nginx 专用工具链运行：

```sh
NGINX_SRC=/path/to/nginx-1.31.10 bash experiments/iv-o606/c-proof/check.sh
```

脚本检查 Clight 的目标 ABI 和未规范化标志，编译全部证明，并用仓库现行 `tools/audit.py` 检查所有新增定理的假设。临时目录保留生成的 C、Clight、编译产物及 `audit.out`。`RunTo`、`ReqMem`、`ClightDet` 从仓库已有证明复制，不另维护副本。

本地核验使用 Rocq 9.1.1、aarch64 apple 目标。另从公开 `v3.18` 标签的固定提交 [`14d616046360a0b2611ebdfc2f98368af402e1f7`](https://github.com/AbsInt/CompCert/tree/14d616046360a0b2611ebdfc2f98368af402e1f7) 独立构建 CompCert，并显式使用其 Rocq 库重新编译、审计了全部 51 项输出链定理及 41 项请求创建定理。该提交的 `VERSION` 文件及生成器仍自报 `3.17`；故这里用提交标识核验对象，不把版本字符串当作源代码差异。这不是整个 Nix 构建环境的复现。假设审计保留 CompCert 已有的经典逻辑、函数外延性、实数判定和外部调用语义假设，没有新增来源正确公理。不能把这些 C 结论称为与仅依赖 Stdlib 的 Loan 相同的无公理证明。
