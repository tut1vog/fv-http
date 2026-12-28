# HFX-O4（REF 逐事件投影）：暂缓时的设计笔记

状态：**暂缓**（2026-12-28 用户决定，等下游确实需要时再启动）。这里只有阅读结论和
证明设计，**没有任何已证明的定理，也没有新增 `.v` 文件**。本分支叠在 PR #887 的
`aa41c186` 上，没有开 PR。

## 目标

把 `RefH3Twin.deep3` 的每次执行逐事件投影为 `HFXH3Free.XRun`，两端都满足
`HFXH3Plays.Out` 与 `In_`，并且不引用 `HFXH3Joint.count_window`，由 REF 自己的联合
不变式推出 `CountWindow`，另证 `HFXH3Joint.Final`。

## 三层设计

1. **轨迹层（拟名 `HXH3Flow.v`，与程序无关）。** 对一个写方向 `w`，读方 `v`：
   - 在途指令 `x` 是写方编码器流上已说未听单元的字节，在途反馈 `fb` 是读方已说、
     写方未听的反馈接上 `i_owe`。两者都是轨迹的函数，不用存在量词；
   - 主不变式是 `RefH3Joint.joined m b (o_enc o) x fb (i_dec i) due`；
   - 每条请求流方向上 HEADERS 至多一个，且是首单元。记下它的段 `s`、字段 `F`，
     写方当时重建出的计数等于 `ric s`；读方未读且未放弃时 `due sid = [(s,F)]`；
   - `fb` 中有 `Cancel sid` 则该流已放弃；
   - `CountWindow` 与 `Final` 对轨迹尾部归纳。读 HEADERS 时由 `HXH3Ref.ref_window`
     得出窗口。
   - 微事件各用一条已有引理：写指令 `joined_updates`，写 HEADERS `joined_emits` 或
     `joined_wasted`，听反馈 `joined_hears`，读指令 `joined_reads`，读 HEADERS
     `joined_begun`，交付 `joined_delivers`，放弃 `joined_ceases`，计数
     `joined_counts`。写反馈时 `fb` 不变。
2. **程序层。** 沿 `instruct`、`chew`、`sweep`、`counted`、`hear`、`press`、`writes`
   各循环产生微事件。每步前后都有 `RefH3Twin.twin`，由它得知程序不会中途认错，
   写出的都是完整消息，流结束或放弃之后不再写。`Out` 用 `lim` 读自己的单元、用
   `unlimited` 读反馈，与程序一致。
3. **对应关系。** 每个执行步对应一段事件，`Forall2` 相连：段内所写字节等于该步的
   `sent`，到达字节等于该步的 `H3Came`，结束、放弃、停读、离开与动作一一对应。
   合法性由 `RefH3Wide.carries` 给出。

## 已发现的模型差异

- `XStep` 在 `XReset` 之后不允许再有 `XArrive`，而 `carries` 允许重置之前写出的
  字节在 `H3Drop` 之后、对端见到重置之前到达。投影需要把在途字节的 `XArrive` 提前
  到 `XReset` 之前，只影响到达记录，不影响读取的时刻。
- 控制流在 SETTINGS 之后由控制器解析（GOAWAY），动态表层只转交字节，投影需要自己
  按整帧切分。
- `twin` 与 `link` 把 `joined` 的各分量藏在存在量词里，而且只在步的边界成立，所以
  不能直接从 `tables_meet` 或 `twin` 读出步内各次读取时的窗口。

## 不变量的初步归类（来自阅读，未形式化）

| REF 用到的事实 | 归类 |
|---|---|
| 只驱逐已确认且未被在途段引用的条目（`jn_kept`、`evictableb`） | RFC 9204 §2.1.1 义务 |
| 受阻流数不超过对端宣布的上限 | RFC 9204 §2.1.2 义务 |
| Increment 不超过实际插入数（`jn_lag`） | 指令语义（§4.4.3、§2.1.4） |
| 放弃之后不再读该流（`l_quit` 时 `chew1` 返回 `Still`），即 `Final` | 从 §2.2.2.2 的操作语义得出 |
| 每次都追平到实际插入数，且处理后立即发送 | 实现策略 |
| 插入齐全后立即交付，一条流上至多一个等待段 | 实现策略 |
| 容量为零时也总是发送 Cancel | 实现策略（§2.2.2.2 允许省略） |
| 每条流方向只有一个 HEADERS，先于全部 DATA | 实现策略 |
| Base 等于 Required Insert Count，只用 Base 前的索引和字面量 | 实现策略 |
| 对端已放弃的流上只用静态表 | 实现策略 |

## 恢复时从哪里开始

先写轨迹层。它只依赖 `RefH3Joint`、`HXH3Ref` 和 `HFXH3Plays` 的定义，可以单独编译。
