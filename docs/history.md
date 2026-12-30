# 已退役成果的历史复核

退役的研究成果不再留在 HEAD。它们的报告、登记、证明和检查都在下面的锁定提交中，可以在那里完整复核。

> 锁定提交：[`f4c29c61d087354218a584bbc4d657cba691f0ff`](https://github.com/tut1vog/fv-http/tree/f4c29c61d087354218a584bbc4d657cba691f0ff)

```bash
git worktree add ../fv-http-history f4c29c61d087354218a584bbc4d657cba691f0ff
cd ../fv-http-history && nix develop
```

HEAD 的证明注释里若出现 `docs/sd-ii-*.md`、`evidence/sd-ii*/` 或 `scripts/check-sd-ii*.py`，指的都是锁定提交中的文件。

## 已退役

| 成果 | 退役内容 | 接替者 | 在锁定提交中的入口 |
| --- | --- | --- | --- |
| SD-II 历史候选（DCore、HCC v1、HCC-X v0.1 与 v0.2） | 全部阶段报告、登记、检查与测试 | SD 2.0 与 SD 2.1 | [入口条目](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/entry/sdii.md)、[SD-II-VI 报告](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/sd-ii-vi.md) |
| 21 项历史违反的旧回归 | `UBaseline21.v` 固定的 35 个定理类型、登记与检查 | 47 项历史评价 [`sd2-x-a.md`](sd2-x-a.md) | [登记](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/evidence/sd-ii-vi/baseline21.json)、[定理类型](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/theories/UBaseline21.v) |

规范、SD 2.x、nginx、HAProxy 与参考实现的证明仍然使用的 SD-II 理论文件留在 `theories/`。

## 两代历史回归不等价

47 项历史评价接替现行的历史评价职责，但它没有重现旧回归的全部裁决。旧回归的 21 项在现行评价中的结果是：

| 现行评价 | 数量 | 单元 |
| --- | ---: | --- |
| 确认失步，模型也判违反 | 14 | PH-01、02、03、05、06、08、19、20、21、23、32、33、39、40 |
| 历史事实不足，模型判未违反 | 4 | PH-10、25、26、30 |
| 历史事实和模型裁决都未决 | 2 | PH-28、29 |
| 确认不属于失步 | 1 | PH-24 |

PH-24 在旧定义下是违反，在现行评价中只是两端对内容的解释不同。这个变化说明了研究怎样逐渐把内容解释差异与事务失步分开。
