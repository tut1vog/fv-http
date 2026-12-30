# HF-Y-I 直连的同步应用交接

基于 #1039 的 `2d1b394665b2dd008661aa1e089037a1bc697d3d`，开工基线 `a7e180907a1039f09eb8198729e8e82bb03a570f`。复查主线到 `1260b60c77897e979eee8cc27ef13e8312ccd15c`，#1021 改动 IV-XV 的代理正文计数条件与检查，未作为本证明依赖。以下名称属于 `HYHandoff`。

## 双端事件与旧域

* `reached` 对任意字节 x 构造 HFXRun.XRun。沿用 HXFinalEx.ge 和 post_reads，把客户端的写拆开。事件 0 开始，1 只发头，2 到达，3 解出 POST 头，4 生成 200，5 写出，6 到达，7 读方实际接受并归给请求 0，8 才写正文 a、x。此时服务器 s_done 仍为 0。原 HXFinalEx.early_run 在事件 1 一次写完，二者的中间写位置有别。
* 旧 XcStart、XsHead 和 Bodying 要求完整请求，故 projected x 只用作每个完成后缀的存在性投影。换 x 改变旧日志的请求参数。新发送前缀使用 HFYUpload.counted 和空事件表，服务器决定只用头部、序号与环境。没有声称两份旧日志逐事件相等。
* H2 沿用 HFYWire2.late，客户端的 HEADERS 经四步发送和读取，在流 1 回调，随后生成响应字段。任意 x 的实际交付和策略正文由 `two_callback` 关联。独立性及原 RFC 9113 §8.1 入口沿用 HFYWire2.suffix2、early2。

## 独立检查

`invoke` 插入一次同步 Call，`erase_call` 保持底层事件，`unique_call` 固定回调位置与参数。`sync` 检查每次交接左侧的解码信息，允许没有回调的前缀。`decide1`、`decide2` 再检查紧随其后的实际生成。H1 的底层组号绑定请求位置，策略中的来源仍可不同。H2 读取端在 WRead 同步解码，没有给这一原子步骤虚构异步时刻。

对任意满足相应关系的执行，`local_one` 恢复最后一个 XsHead 的请求头及完整策略结果，`local_two` 从擦除前缀恢复流上已解码的首个字段段及完整决定。`premature` 把两端回调都提前一步，保留相同后续和底层执行却无法通过交接检查。与 RFC 9110 §5.3 的资源处理条件分开，此检查是应用采用的同步契约。

`fork_one` 对任意两个后缀和固定 src 得到相同的决定。分别固定 ForRequest 0 和 Connection Shutdown 时，同一内容和读取归属可有不同来源。固定前一个策略再把生成值替换为 ForRequest 1 不能通过。错误策略来自宽执行，并无连接关停确实发生的断言。这些事实未改变 SD 安全判定。多组 H2 响应和异步应用调度仍未接入。

## 复现

```sh
dune build theories/HYHandoff.vo
{
  echo 'From FvHttp Require HYHandoff.'
  awk '/^(Theorem|Lemma) / {print "Print Assumptions HYHandoff."$2"."}' theories/HYHandoff.v
} >/tmp/CheckHandoff.v
rocq c -R _build/default/theories FvHttp /tmp/CheckHandoff.v
```

Rocq 9.3.0 本地 13 项闭合。新增文件在桥接层，未修改 HF 闭包。见[累计表](hf-y.md)。
