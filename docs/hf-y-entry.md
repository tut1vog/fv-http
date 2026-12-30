# HF-Y-V 角色入口与联合见证

`HYJoint.slice` 的索引给出版本、角色、强度、解释和同一份记录。`both` 只合取同一记录的直连两端。没有构造子的组合尚无判定。Must 和 Should 标识本次检查的入口，不能提升为完整的 RFC 合规证明。

|入口|从执行恢复|固定输入、范围与缺口|
|---|---|---|
|H1 Direct 双端 Must|任意准入记录的首个响应记给 0，有唯一请求来源且追加保持（`direct1_input`）|G4 的 cl2、origin2 和首个位置。未限制来源等于 0，未接入全部字段义务|
|H2 Direct 双端 Must|同一 WRun 的 POST、流 1 前八步、决定、实际交付及 200 格式（`direct2_input`）|固定 env1 和策略，未接入应用回调及通用流调度|
|H3 Direct 双端 Must|任意 Make 从此前本地历史恢复策略值，流 0、4 各有双端 exchange（`direct3_input`）|固定环境与 GET，控制流协商未接入。资源交接另由 `local_instances` 检查|
|H1 Timeout 源站 Should|修订记录的两个解释开关都为假时且仅此时通过（`timeout_choice`）|见 [408 契约](hf-y-408.md)，此项包含客户端使用证据，不是单端生成策略|
|H1 Forward 代理 Should|任意准入状态上游已写非空且正文发完时推出严格请求字节（`proxy_output`）|复用 HFProxyRunEx.compliant_e 与固定两跳配置，无版本转换|
|H2 至 H1 Translate 网关 Must|HFXH2PairEx.either_run 和 either_there 给出同一 story 的两跳运行及回程交付|固定转换器与客户端，未接入全部转换规则。直连入口不适用转发义务|

`witnesses` 同时给出三种直连正例、代理正例以及两个网关分支。`equal_content` 用 HXOrderEx.no_look 区分相同内容在两个偏移的发生，且同一 plain 允许首个来源不同。`normal_two` 排除借用流 3 或长度 7 的前缀。`local_instances` 检查两次交接与解码，交换本地位置 8、9 即失败。`two_sources` 保留流 0 来自 4 和网关 story 1 不满足 Right2 的对照。因而这些检查仍不能替代 SD 的归属判定。跨跳配置与时钟的一般有效期尚未证明。

## 基线与复核

实际开工 main 为 `a7e180907a1039f09eb8198729e8e82bb03a570f`（含 #1013）。复查到 `d9d95947afeaacd2a61c7030998e5a5f15f6b14b`，#1014 的 HSH3Why.mix_answers_zero/four 涉及归属，#1016 的 DeltaPendWit.unknown_reached 涉及未知长度转发并扩展 IV 检查，#1017 限定 DELTA O23 的适用域。本系列仍按开工基线构建，未引入这些后续提交或开放场景 PR 作为代码依赖。各行依次以前一行为基底。

|PR|验收提交|GitHub 检查通过范围|
|---|---|---|
|[#1023](https://github.com/tut1vog/fv-http/pull/1023)|`c842a0761f0b5c7eccaa2c3a4d36324f28e5a80b`|[完整 PR](https://github.com/tut1vog/fv-http/actions/runs/52698646223)|
|[#1025](https://github.com/tut1vog/fv-http/pull/1025)|`c40138ebe81389e162e302e64366af03744d1ae9`|[fast](https://github.com/tut1vog/fv-http/actions/runs/52698670785)|
|[#1026](https://github.com/tut1vog/fv-http/pull/1026)|`9326734cb22d30c5b59436b32985dbea2e6f6429`|[fast](https://github.com/tut1vog/fv-http/actions/runs/52698671106)|
|[#1030](https://github.com/tut1vog/fv-http/pull/1030)|`d1bf4a0f941988c9d9897a070b91d3cc8b43c72e`|[fast](https://github.com/tut1vog/fv-http/actions/runs/52701138810)|
|[#1031](https://github.com/tut1vog/fv-http/pull/1031)|`5232632d3425abcfffabc88777d114807764a51a`|[fast](https://github.com/tut1vog/fv-http/actions/runs/52701147715)|
|[#1032](https://github.com/tut1vog/fv-http/pull/1032)|`8f502bebb4cb45cdce2b121db34acc4d4f96a471`|[fast](https://github.com/tut1vog/fv-http/actions/runs/52702009578)|
|[#1033](https://github.com/tut1vog/fv-http/pull/1033)|`aa413fa8383d52a107582485384df08b11141e87`|[fast](https://github.com/tut1vog/fv-http/actions/runs/52703155841)|
|[#1035](https://github.com/tut1vog/fv-http/pull/1035)|`2b0cbe4dc344ee1be15bd6e10ba79f7ebb54ed6f`|[fast](https://github.com/tut1vog/fv-http/actions/runs/52703507220)|
|[#1037](https://github.com/tut1vog/fv-http/pull/1037)|`cac989a1783e47f28fa8f86b1fe602c434cde1d9`|[fast](https://github.com/tut1vog/fv-http/actions/runs/52704235022)|

本入口的 SHA 与 CI 见所在 PR。Rocq 9.3.0 本地分阶段通过 HF 7376、SD 765、SD2-XA、HS 3040、IV 1779、DELTA 780。累计检查 196 个理论声明与 14 个实现桥接声明均闭合，含复核已有定理。复现时在仓库工具链下运行以下命令。

```sh
dune build theories/HYJoint.vo implementations/delta/HYFork.vo implementations/models/joint/EarlyRun.vo
python3 scripts/check-sd2-xa.py
for check in hf sd hs iv-xi delta-i; do
  bash scripts/check-$check.sh || exit 1
done
{
  echo 'From FvHttp Require HYJoint.'
  awk '/^(Theorem|Lemma) / {print "Print Assumptions HYJoint."$2"."}' theories/HYJoint.v
} > /tmp/CheckJoint.v
rocq c -R _build/default/theories FvHttp /tmp/CheckJoint.v
```

[累计验收](hf-y.md) 记录分项限制。草稿的完整 PR 检查、land 与合入后的实现层检查均未运行。

## 生成时重新取证

`HYIdleStep.at_generation` 消去 `HYIdle.before_answer` 的 quiet 前提。任意 XRun 中 Idled 到同号 XsAnswer 的间隔，生成前输入恰为标记前未读输入拼上间隔内各次到达。`halted_event` 从步骤规则推出 Halted 保持，且 XsPass 只能零消费。`halted_gap` 将单步结论推广到整个间隔。`nonquiet` 给出确实带有这种 Pass 的联合执行，所以原 quiet 前提严格收窄适用域。`in_flight` 在修订 408 上恢复请求首字节和本次 Answers。是否准许此时答复仍由超时解释决定。

补充复现用 `dune build theories/HYIdleStep.vo`，再将上面检查命令的 HYJoint 换成 HYIdleStep。
