# C 输出链证明

从 nginx 1.31.10 发布源码逐字提取 `ngx_chain_update_sent`、`ngx_chain_update_chains`、所需结构和宏，核对三个源文件的 SHA256，再生成保留原始位域的 Clight。基础类型声明采用 arm64 macOS ABI；匿名 pool-data 结构增加稳定的标签，与仓库已有提取方法一致。

| 定理 | 已证明的内容 | 仍需建立的前提或连接 |
| --- | --- | --- |
| `ChainFrame.chain_call_prefix` | 从真实函数调用入口开始，任意 Clight `step2` 有限前缀均保持保护区间；允许多节点链，节点可位于同一内存块 | 初始节点图、链指针字段受保护、`pos/file_pos` 与保护区间不重叠；尚未证明游标推进量及返回指针 |
| `RecycleFrame.recycle_call_prefix` | 从真实函数调用入口开始，回收函数的任意有限前缀保持保护区间；`recycle_prefix` 是从函数体入口开始的版本 | 初始指针槽类型、槽分离及布局，保护区间在各槽之外；局部变量 `cl` 在入口处没有值，所以链指针的类须包含 `Vundef`；尚未证明活动链覆盖尚未发送的字节，也未区分其他请求遗留的空闲节点 |
| `SmallEffects.call_prefix` | 无局部内存变量、具有结构证书的函数，可把参数绑定后的不变量提升到调用入口的执行前缀 | 证书目前不支持函数调用、switch 或 goto，不能直接覆盖整个 writer |

`Effects`、`SmallEffects` 给出通用语义证明，`PointerSlots`、`TypedEffects` 验证槽写入、指针读取和保护区间的保持。实际函数的每个赋值均须通过证书，不能只按函数名假设其正确。`ChainFrame.chain_frame` 另给出终止的 big-step 版本。

两个调用入口定理都是带前提的，没有给出满足全部前提的具体 C 内存作为见证。

这些结论没有预设发送字节的正确来源，但也没有证明来源：保护区间由调用者选定，描述符的类型集合允许多个请求的对象。只有进一步证明实际待发数据与保护区间、活动请求之间的关系，才能用于关闭 IV-O606。

这个目录不在 CI 中，改动后须使用 nginx 专用工具链手动运行：

```sh
NGINX_SRC=/path/to/nginx-1.31.10 bash experiments/iv-o606/c-proof/check.sh
```

脚本检查 Clight 的目标 ABI 和未规范化标志，编译全部证明，并用仓库现行 `tools/audit.py` 检查所有新增定理的假设。临时目录保留生成的 C、Clight、编译产物及 `audit.out`。`RunTo`、`ReqMem`、`ClightDet` 从仓库已有证明复制，不另维护副本。

核验使用 Rocq 9.1.1 与 CompCert 3.18（目标 aarch64 apple），做过两次：一次在 macOS 上，CompCert 从公开 `v3.18` 标签的提交 [`14d616046360a0b2611ebdfc2f98368af402e1f7`](https://github.com/AbsInt/CompCert/tree/14d616046360a0b2611ebdfc2f98368af402e1f7) 独立构建（该提交的 `VERSION` 文件仍写 `3.17`，所以按提交标识核对）；一次在 x86_64 Linux 上，用 `flake.nix` 固定的 nginx 工具链配置，其中 CompCert 的版本号补丁改取仓库内的副本 `implementations/haproxy/compcert-8135de0.patch`，没有构建这里用不到的 VST。后一次包括 `recycle_call_prefix`，输出链 52 项、请求创建单元 41 项定理全部通过审计。假设审计保留 CompCert 已有的经典逻辑、函数外延性、实数判定和外部调用语义假设，没有新增来源正确公理。不能把这些 C 结论称为与仅依赖 Stdlib 的 Loan 相同的无公理证明。
