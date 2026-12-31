# 多客户端执行：SD 2.1 能否直接适用

**状态：证明完成，待用户评审。** 本文说明 `theories/TRMany.v` 与 `theories/TRManyEx.v`，对应选题 A 的 A1（联合执行语义）与 A2（与 SD 2.1 一致）。代理的机制条件（A3）不在本文内，见 [`iv-xxii.md`](iv-xxii.md)（待评审）。

## 一、结论

1. **五项核心与失步定义不需要修改。** 它们和 `TRRelay.Fair` 只比较请求编号是否相同，没有用到编号的次序或连续性。把请求身份从 `i` 换成 (客户端连接, 请求) 就能适用。
2. **多客户端没有失步，当且仅当每个客户端各自的视角没有失步**（`TRMany.many_views`）。在客户端 `k` 的视角里，为别的客户端发出的请求算作代理自己发出的请求；每个视角都是一个 SD 2.1 的执行。
3. **只有一个客户端时，裁决与 SD 2.1 相同**，而且 SD 2.1 的每个执行都是这样得到的（`TRMany.alone_same`、`TRMany.alone_all`）。
4. **客户端必须是请求身份的一部分。** 只记请求编号、不记是哪个客户端的登记，在九种版本组合上都会漏判（`TRManyEx.nine_cross`）。

没有启动 SD 2.2 的理由。

## 二、联合执行

`TRMany.many a` 把任意多条客户端连接合成一种连接，再用 `TRLink.JRun (many a) b` 作为联合执行。

| 项目 | 含义 |
| --- | --- |
| 事件 | `(k, e)`：客户端连接 `k` 上发生 `e`；上游事件不变 |
| 请求身份 | `(k, i)`，编码为一个编号 `code k i`；编码是单射，可由 `who` 读回（`TRMany.code_one`、`TRMany.who_code`） |
| 可达 | 每条客户端连接各自的事件构成原来的执行；各连接之间任意交错 |
| 上游连接 | 所有客户端共享，数目不限 |
| 发出登记 | 上游请求为 `(k, i)` 发出（`TRMany.Sent_for`）、为代理自己发出，或未知；客户端 `k` 那时须已发出请求 `i` |

连接编号不复用：关闭后新建的连接取新的编号，所以编号就是连接实例。连接池的槽位、独占与归还是代理的机制，不属于这个执行域。

`TRMany.many_lawful` 证明 `many a` 满足 `TRLink.Lawful`，前提是 `a` 满足它，并且连接事件只增不改（`TRMany.Steady`）。三种版本和 `TRPart1.engine_part` 都满足 `Steady`（`TRManyEx.steady_of`、`TRManyEx.steady_part`）。因此 `TRLink` 的定理全部可用。

## 三、已证明的

| 内容 | 定理 |
| --- | --- |
| 核心成立当且仅当没有失步；失步出现后不能修复 | `TRMany.many_exact`、`TRMany.many_stays` |
| 失步只有三种：某条客户端连接自己的失步，某条上游连接自己的失步，或取材错误 | `TRMany.many_is`、`TRMany.crosswise_is` |
| 取材错误：`(k, i)` 得到的八位组，取自没有来源的内容，或为代理自己、为另一个 `(k', i')` 发出的请求所生成的内容 | `TRMany.Crosswise` |
| 代理的充分条件：每项取材都来自为同一个 `(k, i)` 发出的请求，且各连接自己没有失步 | `TRMany.many_links`（前提 `TRMany.Sourced`） |
| 记录齐全且没有失步时，客户端 `k` 用于请求 `i` 的每个八位组，取材都来自为 `(k, i)` 发出的请求 | `TRMany.many_source` |
| 按视角分解：执行、失步、核心、记录齐全 | `TRMany.view_run`、`TRMany.many_views`、`TRMany.many_core`、`TRMany.many_recorded` |
| 只有一个客户端时与 SD 2.1 相同 | `TRMany.alone_same`、`TRMany.alone_all` |

全部定理不依赖公理。

`many_links` 是充分条件。它的每一项都不能据此说成所有安全实现的必要条件。

## 四、见证：只看请求编号会漏判

取任意一个记录齐全、没有失步、并且客户端用到了上游内容的 SD 2.1 执行 `t`。`TRManyEx.crossed t` 是一个有两个客户端的执行：

- 客户端 0 与客户端 1 各自做 `t` 中客户端做过的事，请求编号也相同。
- 上游连接的事件、客户端 0 的取材登记与 `t` 相同。
- 上游请求改为替客户端 1 的同号请求发出。

这个执行记录齐全，每条连接单独看都没有失步，整体却有失步（`TRManyEx.cross_seen`）。发出登记与 `t` 只差是哪个客户端（`TRManyEx.cross_numbers`），所以去掉客户端之后，它与没有失步的 `t` 分不开。`TRManyEx.nine_cross` 给出九种版本组合上的具体执行。

这是模型中的执行，不涉及具体软件。

## 五、对各线的用处

- **IV（A3）：** 可以直接证明 `Sourced`；也可以对每个 `k` 证明它的视角没有失步，再用 `many_views` 合起来。后一种做法能否复用已有的单客户端证明，取决于那份证明是否允许上游连接上有代理自己的请求。IV-XXII（[`iv-xxii.md`](iv-xxii.md)，待评审）采用前一种做法：由代理的账目推出 `Sourced`（`PoolRight.ledger_sourced`）。
- **DELTA（B）：** 上游连接没有失步是 `many_links` 的独立前提，与有多少客户端无关。

## 六、限制

- 一个代理。没有多级代理、推送与隧道。
- 所有客户端连接是同一种连接；HTTP/1.1 与 HTTP/2 客户端混用没有写出。
- 请求合并与缓存须给出授权 `May`，不在这组定理内。
- 登记是否就是程序真实的来源，义务与 [`sd2-1-source.md`](sd2-1-source.md) 相同；`TRLinkReal.Registers` 可用于 `many a`，但没有实现满足它。
- HTTP/1.1 的读取规则与 HTTP/3 的连接条件，与 SD 2.1 的执行域相同。
