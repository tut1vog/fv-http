# 早答后关闭或丢弃

基线为 main 的 a7e180907a1039f09eb8198729e8e82bb03a570f，接续部分消费分支 d1bf4a0f941988c9d9897a070b91d3cc8b43c72e。见[累计表](hf-y.md)。

原 DELTA46 的 DMJoint.EarlyRun.early_answer 量化三状态及其可达性，隐藏了分叉的首步。early_split 保留同一构造，并使原定理成为直接推论。up_half 的原陈述也保留。没有改变联合执行或模型转移。

- 共同状态中，代理已完成，源站已回应但尚未调用正文处理器。接收缓冲有全部上游字节，源站长度计数还剩 2。
- first_actions 中两个 jo_step 都直接从该状态出发。NShut 关闭，NCall 进入 Inside Discarded 并保持打开。后者满足已移交、尚未调用和响应位为真三个前提。后续从该中间状态到读完，而关闭分支放弃。代理状态和已写响应在所列状态相同。
- replay_fork 把该次 s_got 对齐到 HFYConsume 的实际到达串，按严格头与长度 2 重放。预读队列中是 hi，两个后续分别终止、消费后丢弃并提交。因而代理已完成不足以推出源站已读尽或一定会读尽。未证明所有 nginx 步的双向模拟，也未推断关闭策略的外部原因。

用 Rocq 9.3.0 运行 `dune build implementations/models/joint/EarlyRun.vo` 及 `bash scripts/check-delta-i.sh`。
