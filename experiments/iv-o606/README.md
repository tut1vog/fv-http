# IV-O606 研究笔记

**状态：** IV-O606 保留 OPEN，优先级 P2，暂停全面推进（[`research-goals.md`](../../docs/research-goals.md)）。这里收存已有的局部证明与恢复时的验收标准。已证与未证的对照见 [`iv-xvi.md`](../../docs/iv-xvi.md#o606) 第十节。

对象为 fv-http [#1054 的 20e4a019](https://github.com/tut1vog/fv-http/tree/20e4a019b96c1224809bb72f6aedcbb58c2c1732) 与 nginx 1.31.10。这里没有修改 SD、主定理或可信前提清单。

## 一项可以从现有模型排除的情况

[Forward.v](../../implementations/pair/Forward.v) 的 `domain_nonempty` 说，在满足 `Domain`、两个函数合同、Host 非空及 Expecting 的状态上做一次代理步骤，如果步骤后来源登记为 `(i, Some (k,m))`，且响应 i 的局部偏移 q 在这一步首次存在，那么 `drawn p p' <> []`。没有假设登记非空。这里的“首次”用前一状态中同一响应的文本长度定义。定理是代理步骤局部的，尚未另写从联合历史 `Rec_of` 回推这一步的包装定理。

1. 新响应直接用 `ConnDrawn.head_taken`。这覆盖新增的整个响应头，因为同一步共享列表。
2. 旧响应的文本发生变化时，`PassOn.flowing` 定位活动记录，`all_passed` 和 `pa_stands` 给出 `FLen`，排除 `PEof`。因此 `PData` 只能用 `EatLen`，消费非空片段，旧的 `u_used` 就是取材见证。截断只改完成状态，其他追加响应的步骤保留旧文本。
3. 结合 `ConnDrawn.step_drawn`，可以分别得到非空和列表内元素所属的响应。不能推到列表外的依赖，也不能把结论推广到任意 `prun`。例如一般模型的 `PEof` 可以生成分块结束符。

`NgxProxy.down_head` 自己拼接 HTTP 版本字面量和 Connection 字段，`drawn` 却给它们和上游状态行同一个非空列表。相反，后续正文长度受先前的头控制，当前列表不再含头。因而即使没有空列表问题，整步取材也不等于逐字节直接复制关系或控制依赖闭包。更强的例子是 `relayed` 允许字段来自上游，或是满足条件的本地字段。同文件的 `relayed_overlap` 用 `Server: A` 证明两分支可同时为真。它说明字段关系缺少选择信息，没有构造两条可达的 C 执行。

## C 层实验

[short.c](short.c) 直接使用发布版非缓冲复制过滤器、写过滤器、链回收与发送游标更新函数。通过 ngx_http_create_request 和 ngx_http_upstream_create 为两条连接各创建一个请求及上游对象，各提供四个相同的正文字节，跳过其余过滤器，以每次接收两个字节的回调替代 socket。第一次写后确认不同链节点共享同一个缓冲描述符，第二次传入 NULL。没有启动服务器。

| 执行 | 首次发送 | 第二次新增输入 | 最终输出 |
| --- | --- | --- | --- |
| 常规短写 | AB | 0 | ABCD |
| 人工覆写未发送区间 | AB | 0 | ABXY |
| 人工把 A 的待发描述符改指 B 的同值区域 | AB | 0 | ABCD |

后两行是负对照，主动破坏内存保留或指针稳定条件，不能据此推断 nginx 会自行覆写或改指。第三行在回调中核对当前连接仍绑定请求 A，第二段地址确实来自 B。第一行足以说明把每次底层发送当作一次新的 `PData` 会错。它不反驳在入队处登记的模型。

源码锚点均相对于 nginx 1.31.10 的 src 目录。

- `http/modules/ngx_http_proxy_module.c:920,958,2405–2465` 设置模块 tag、回调上下文，生成指向接收区间的视图。模块 tag 在不同请求间共享，不能充当事务身份。
- `http/ngx_http_write_filter_module.c:67–71,142,299,339–349` 保存旧链，引用原 buf，发送后保留剩余链。`core/ngx_buf.c:272` 更新发送位置。
- `http/ngx_http_upstream.c:3972–4038` 在有待发数据时继续调用输出过滤器，更新 busy 链，在 busy 为空时才复位缓冲，否则从 last 追加。`core/ngx_buf.c:185–221` 跳过外来 tag，在第一个同 tag 的非空区间停下。
- `http/ngx_http_request.c:527,595,646,3422–3448,4071` 涉及创建、主请求、销毁与流水线切换。已有 `CreateRun.create_request_init` 的成功分支给出初始化后置条件。跨调用仍要保存分配实例及其存活性。
- `http/ngx_http_upstream.c:516–538,1324–1350,1652–1661` 把 u 交给 r，绑定上游连接的 data，事件回调再由 data 取 r、由 r 取 u。应证明回调仍对应原来的 attempt，尤其在重试或连接复用时。

## 可以单独验证的传输引理

[Loan.v](Loan.v) 以字节地址队列表示借用，入队时逻辑流记录值和来源，发送时从当前内存重新读取。允许任意短写、零进度、重复地址和多次追加。

- `delivered` 对任意合法有限轨迹证明已发送的每个位置与逻辑流同位置的值和来源相等。合法性只约束 Store 不能写仍挂起的地址。该条件充分，可能偏强。
- `Busy.recv_legal` 把这个条件对 recv 的证明归结到一条覆盖不变量。待发地址须在相应 tag 的视图内，视图终点不超过 last。回收后链空或从 last 以后写均安全。真实 C 保持覆盖、描述符不被重定向、内存不被提前释放仍需证明。
- `erasure` 验证单步擦除标签与无标签字节机器相容，`run_erasure` 将它扩展到任意事件列表，包括不满足借用条件的列表。因此标签本身不会限制抽象机器的执行。`roots_delivered` 把逻辑位置上已经独立证明的来源条件传递到实际发送位置。这些均未证明 C 级对应。`identical_wire_different_root` 在故意越过合法性条件时用相同字节、不同来源破坏一致性。

## 新增的真实 C 结论

`InitRun.alloc_runs_identity` 在原有分配器合同及 `Src` 前提下，从原版 `ngx_http_alloc_request` 的调用证明：成功返回的请求同时保存 `connection = c`、`main = r`、`pool = p` 以及原有初始化与 header-in 事实。旧定理 `alloc_runs` 作为它的推论保留，前提不变。新增事实进入该单元的 `result.json` 假设审计。`CreateRun.create_runs_identity` 继续证明这些字段经过外层创建函数仍被保留，`create_request_identity` 给出返回后三个真实 C 字段读取的结果及原有 `ReqInit`。其中 `p` 在 `alloc_runs_identity` 里满足分配器合同的 `pool`（一个在用的内存池），在外层两个定理里只是一个存在量化的值；三者都没有说请求是从 `p` 分配的。这些只是创建返回时刻的事实，尚未传递到回调和输出时刻，也没有证明分配代次唯一性。

[c-proof](c-proof/README.md) 直接证明原版 `ngx_chain_update_sent` 和 `ngx_chain_update_chains` 的内存保持性质。两者都从函数调用入口覆盖任意有限前缀。这些都尚未推出 `Loan.legal` 对真实接收操作成立。

## IV-O606 的验收标准

恢复推进时，先固定一条明确路径，例如 HTTP/1.1、定长、非缓冲、无缓存、无子请求、内存输出、无 TLS。此切片仍小于 IV-XVI。要求对每个符合配置和外部调用合同的 C 执行前缀构造可延长的模型前缀及对应关系，不能每次回看结果重选事务。以下各项应当是模拟不变量的结论。

1. 成功创建时以连接实例与分配代次产生不可混淆的身份，主请求、上游 attempt、回调及输出链分别携带引用。建立与模型请求编号的部分单射。释放、重试、连接复用要证明旧引用不能再次用于输出。请求指针相等或当前 handler 相同单独都不够。
2. 接收成功区间标注连接代次与流偏移。请求归属由解析、发送尝试及响应边界另证。复制携带区间，别名携带只读借用，字段生成标记模板与实际读取的值，控制依赖另外记录。上游数据的身份不能从当前请求反填。跨事务同值替换应使证明失败。
3. 在逻辑输出承诺点扩展模型文本，同时维护“已交付前缀 + 待发后缀 = 已承诺流”，等号包括来源。实际发送只推进前缀。错误和关闭可放弃后缀，不能把放弃部分记为已交付。若模型观察点要求已上网的字节，需增加队列层并对客户端可见性另证投影，不能直接把入队等同发送。
4. 对每个被客户端使用的位置，证明每个真实上游取材根都通向同一客户端事务。若用保守集合，需证明包含真实根且集合内全部同属该事务。只有证明集合为空才能用空集合断言无此类来源。要保持 SD 的精确取材语义，还要另证投影精度，不能把保守集合直接宣称为真实清单。源站应用为何选择某内容需要应用层合同。
5. 补齐默认缓冲路径中的 preread、event pipe、shadow、临时文件及重发，或证明配置确实排除它们。另需覆盖头生成、源站写出、异步清理和中止。仅有非缓冲路径结果不能关闭整个 IV-O606。IV-O605 的接口一致性是独立问题。

## 复核

运行 `dune build implementations/pair/Forward.vo experiments/iv-o606/Loan.vo`，并运行 `scripts/check-iv-loans.sh` 检查借用模型的全部定理无公理。Forward 由既有的 `scripts/check-iv-pair.sh` 检查。

C 实验在 macOS 用项目固定的 nginx.org 发布包，SHA256 为 `a9b690957fca84abdae8a9b52d66b1bb459282d7f01fe4b94b498ed8e977bdb3`。将 short.c 复制到全新解包的源码根目录后运行以下命令，保留断言。

```sh
./configure --without-http_rewrite_module --without-http_gzip_module
make -j6
cc -I. -Isrc/core -Isrc/event -Isrc/event/modules -Isrc/event/quic \
  -Isrc/os/unix -Iobjs -Isrc/http -Isrc/http/modules short.c \
  $(find objs -name '*.o' ! -name nginx.o ! -name ngx_http_proxy_module.o) -o short
./short
./short inject
./short foreign
```
