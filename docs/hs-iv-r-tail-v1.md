<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTail HSTimeout HSTrack HSTrip = 1182 -->

# HTTP 标准安全性 HS-IV-R（第二批）：正常前缀与末尾那一条分开

机证在 `theories/HSTail.v`（9 条，HS372–HS374）。没有新增执行域。

第一批把问题缩到两点：性质只需要 `HFMulti.GotInv`（HS370），
而且只有归档步骤与答复步骤能破坏它（HS371）。
`GotInv` 本来就是**逐序号**陈述的，所以 HS372 要的分离是现成的。

## 1. 按一个序号拆开（HS372）

- `HSTail.GotAt i k s`：`HFMulti.GI` 在单个序号 `i` 上的那一条；
- `HSTail.GotInvBut n k s`：除 `n` 以外所有序号上的那些条的合取。

于是 `HSTail.gotinv_at`、`gotinv_but`、`gotinv_tail`、`gotinv_of_but`，
以及合起来的 `gotinv_split_roundtrip`：

> `GotInv k s ↔ GotInvBut n k s ∧ (n 上有记录或 n < c_owner → GotAt n k s)`。

这是**同一个谓词的重写**，不是减弱。它的用处是：一旦归纳被重建，
末尾那个序号上可以换成更弱的条款，而其余序号不动。

## 2. 末尾那一条什么时候根本不需要条款（HS373）

`HSTail.gotinv_of_but_quiet`：如果客户端在序号 `n` 上**没有归档任何记录**，
并且 `c_owner k <= n`（客户端还没走过那个序号），那么 `n` 上的那一条是空的，
整个 `GotInv` 由前缀部分给出——**对那个序号的响应组、它的分帧、它的方法没有任何要求**。
`HSTail.gotinv_tail_free` 是同一句话的「没有任何 `(n, r)` 在 `c_got` 里」形式。

这正是 HS-IV-Q 里那些超时项的形状：连接自己的 408 落在客户端序号的当下或之后，
那里没有归档任何记录。`HSNeed.idle_head_minvc` 的第一项之所以按定义就算得出来，原因就是这个。

## 3. 超时项确实是这个形状（HS374）

`HSTail.idle_head_gotinv_split` 与 `idle_head_but`：
在空转-HEAD 状态上，对**每一个** `n` 都有 `GotInvBut n`，
所以那里的 `GotInv` 不依赖任何响应组。
写成经过分离的形式，是为了下一轮能在运行上用，而不是只在这一个状态上用。

## 4. 判定表

| 问题 | 状态 |
| --- | --- |
| `GotInv` 能否按一个序号拆开再合回 | **能**（`gotinv_split_roundtrip`） |
| 末尾序号上没有记录且未被走过时是否还需要条款 | **不需要**（`gotinv_of_but_quiet`） |
| 超时项是否正是这个形状 | **是**（`idle_head_gotinv_split`、`idle_head_but`） |
| 步骤能否只保持分离后的前缀 | **未判定**；`HSIdle` 的步骤仍取完整 `HSIdle.MInvC` |
| 运行上 `GotInv` 是否蕴涵 `MInvC` | **未判定**（`HSNeed.GotInvKept` 的前提，与第一批相同） |

## 5. 这些结论说了什么、没说什么

- 第 1 节是重写，**不是**减弱：没有任何一步因此少要条件。
- 第 2 节的条件有两项，`c_owner k <= n` 不能省：
  客户端一旦走过那个序号，`GI` 还要求该组的记录数与组长度相等。
- 本批**没有**把分离带进归纳。`HSIdle` 的客户端步骤与服务器步骤仍然取完整不变量，
  这是 HS375 以后的工作。

## 6. 检查

- `scripts/check-hs.sh`：44 个文件通过，本文的 `hs-count` 为 1182，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
