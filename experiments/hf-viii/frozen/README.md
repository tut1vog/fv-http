# 固定的实验输入

`inputs.tar.xz` 保存各轮独立实现实验所用的 Rocq 输入，共 10 份快照，每个不同的文件只存一次。快照名、来源提交见 `freeze.py` 中的 `COMMITS`，其中 `accepted` 是最终验收所用的版本 `99dac0b6f946cbaf7f8c4e0920f0e74f518e7177`。归档自身的 SHA-256 记在 `inputs.sha256`，各文件的摘要在归档内的清单里。

重建只读取这里的文件，不需要 Git 历史，也不读取当前的 `theories/`，因此规约后来的修改不会改变实验输入。

```sh
bash experiments/hf-viii/reproduce-all.sh          # 重建并核对全部输入，KEEP=1 保留结果
python3 -B experiments/hf-viii/frozen/freeze.py verify
python3 -B experiments/hf-viii/frozen/freeze.py compare   # 仅在保留了原提交的仓库中可用
```

`compare` 逐个字节比较归档与原提交，建立归档时已全部一致。`build` 只在建立归档时使用，不应再运行。
