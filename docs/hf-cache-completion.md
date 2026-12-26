# RFC 9111 缓存规则组合证明

[HFCacheCompletion.v](../theories/HFCacheCompletion.v) 接续[缓存规则复核](hf-cache-audit.md)。证明针对给定输入和行为记录，审核状态见 [9111-cache.tsv](../evidence/hf/review/9111-cache.tsv)。

## 导入语法与列表

`directive_equiv` 将 token、等号和可选的 token 或 quoted-string 参数与保留解码结果的指令关系对应。空白采用 OWS，字段名采用 token，Age 的 delta-seconds 与 Content-Length 同为一位以上十进制数字。Expires 按给定当前时间调用 HTTP 日期读取规则，日期有效性沿用该规则。

附录 A 展开的是发送语法。`expanded_list` 对每个列表和线上的字节串给出双向证明，`expanded_received` 证明接收方都能读这些列表。反向关系不适用于接收方容忍的多余空元素。

## 扩展与存储

`exception_evidence` 检查行为扩展何以覆盖一项不成立的基本义务。目录须列出实际出现且已识别的触发指令、原指令、义务和适用条件。`release_required` 从真实存储分支取得 no-store 覆盖证据。`extra_basis` 单独检查只提供存储依据的扩展。目录和允许条件来自扩展规范，需要审核者核实。

`saved_restrictions` 的保守路径始终删去受限字段。`named_policy` 的可选覆盖路径按每次指令出现逐一判断，`waiver` 要求豁免对应实际限制的指令和义务。private 用 Private，no-cache 用 Validation。`standard_fields` 排除无扩展情况下的此类豁免。

EID 9166 的状态是留待文档更新。`field_key` 独立展示其他字段也可以切换比较规则，未修改现行标准路径。`other_field` 中的字节串仅用于展示比较算法差异，实际 URI 归一化必须依照适用的扩展定义。

## 部分响应与合并请求

`coalesced_coverage` 按解码后每个实际输出区间检查缓存字节来源与完整覆盖。合并区间从一个真实请求的起点开始，重叠或小于分段开销的间隔允许合并。间隔内字节也必须存在。输入为求值后的字节区间，调用者提供真实分段开销。

`dispatch` 对每个事务号记录实际请求、复用观测和结果。同一个缓存槽可以服务多个请求，但每个命中均须使用该事务自己的复用判定。`dispatched_valid` 从返回记录得到同一槽和输出首部。`waiting_client` 说明无复用许可时必须按原请求转发，遵守 only-if-cached 的路径则返回 504。这里假定事务集合完整、仍在等待且没有其他中断原因。

`alternatives` 先导出选择条件，再区分同一条目的 304 更新和普通命中。后者须通过 age、freshness 和 stale permission 检查，且每个 no-cache 都提供非空字段名列表并移除所有列名。`unqualified_hit` 证明即使无参数指令出现在后面，也只能走成功验证路径。时钟、真实网络交换与目标身份由环境提供。

## 指令组合与清除

`duties` 组合普通存储准入、受限字段处理、命中和内容转换检查。`new_no_transform` 还检查更新响应新增的禁止转换指令。未命中路径上的 `blocked_copy` 和 `offline_miss` 分别约束副本处理及断连错误。尚未统一任意行为扩展与全部动作序列，因此指令总要求保留部分覆盖。

`user_control` 对任意来源选择和任意渠道证明保留项恰好为未选中项。`clear_all`、`hidden_after_clear` 和 `private_after_clear` 分别证明全部删除、删除后不可见和其他用户无法查看。来源分类、完整的渠道集合及访问策略由部署提供。证明没有检查物理介质、备份清点或共享缓存的整体安全。
