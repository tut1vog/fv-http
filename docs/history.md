# 已退役成果的历史复核

退役的研究成果不再留在 HEAD。它们的报告、登记、证明和检查都在下面的锁定提交中，可以在那里完整复核。

> 锁定提交：[`f4c29c61d087354218a584bbc4d657cba691f0ff`](https://github.com/tut1vog/fv-http/tree/f4c29c61d087354218a584bbc4d657cba691f0ff)

```bash
git worktree add ../fv-http-history f4c29c61d087354218a584bbc4d657cba691f0ff
cd ../fv-http-history && nix develop
```

HEAD 的证明注释、冻结的评价协议和早期报告里若出现已经不在 HEAD 的文件或定理，指的都是锁定提交中的内容。

EVAL 评价的候选 T0 就是 Profile v3 与 SD v1.0。`scripts/check-eval.py` 从锁定提交读取这个候选的陈述与冻结清单，评价数据和检查规则没有改动。

## 已退役

| 成果 | 退役内容 | 接替者 | 在锁定提交中的入口 |
| --- | --- | --- | --- |
| SD-II 历史候选（DCore、HCC v1、HCC-X v0.1 与 v0.2） | 全部阶段报告、登记、检查与测试 | SD 2.0 与 SD 2.1 | [入口条目](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/entry/sdii.md)、[SD-II-VI 报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/sd-ii-vi.md) |
| 21 项历史违反的旧回归 | `UBaseline21.v` 固定的 35 个定理类型、登记与检查 | 47 项历史评价 [`sd2-x-a.md`](sd2-x-a.md) | [登记](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/evidence/sd-ii-vi/baseline21.json)、[定理类型](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/theories/UBaseline21.v) |
| Profile v1、v2 | 五项与七项基线定理，以及 PF 与 Profile v1 的接口（`ProfileAssure`，PF41–PF49） | Profile 关系的工具文件与 PC 的组件 Profile 继续使用 | [研究总览](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-research-summary.md) |
| Profile v3（P3） | 全部证明、报告与冻结清单 | 无；EVAL 从锁定提交读取它 | [最终报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/p3-final.md) |
| PES | PES 证明，以及 IV 中依赖它的双实现 PES 结论 | `IVNgxHapStage.nh_stage_i`（组合符合联合 Profile） | [最终报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/pes-final.md) |
| 元理论（MT） | 全部证明与报告 | 无 | [最终报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/mt-final.md) |
| 联合设计（JD、JD-C） | 全部证明、报告与登记 | SD 2.x | [最终报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/jdc-final-v1.md) |
| 理论设计（TD）与 TD-Σ | 全部证明、报告、登记与检查 | SD 2.x | [TD 最终报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/td-final.md)、[TD-Σ 报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/td-sigma-v1.md) |
| 既有结果重建（LR） | 全部证明、报告与登记 | 无 | [LR-VIII 报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/lr-v8.md) |
| 外部基准（EB） | 报告、登记与检查 | 47 项历史评价 | [EB-I 报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/eb-v1.md) |
| SC、SFOrigin、SSOrigin、H1Exact | 全部证明 | SD 2.1 | [入口条目](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/entry/sc.md) |
| SD-II 独有的理论文件 | HCC v0.x 候选、旧变换与旧终判的证明 | SD 2.0 的证明 | [SD-II-VI 报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/sd-ii-vi.md) |

规范、SD 2.x、nginx、HAProxy 与参考实现的证明仍然使用的旧理论文件留在 `theories/`。

## 两代历史回归不等价

47 项历史评价接替现行的历史评价职责，但它没有重现旧回归的全部裁决。旧回归的 21 项在现行评价中的结果是：

| 现行评价 | 数量 | 单元 |
| --- | ---: | --- |
| 确认失步，模型也判违反 | 14 | PH-01、02、03、05、06、08、19、20、21、23、32、33、39、40 |
| 历史事实不足，模型判未违反 | 4 | PH-10、25、26、30 |
| 历史事实和模型裁决都未决 | 2 | PH-28、29 |
| 确认不属于失步 | 1 | PH-24 |

PH-24 在旧定义下是违反，在现行评价中只是两端对内容的解释不同。这个变化说明了研究怎样逐渐把内容解释差异与事务失步分开。
