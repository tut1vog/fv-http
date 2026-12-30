# HTTP/1.1 发送字节与严格接收

基线 a7e180907a1039f09eb8198729e8e82bb03a570f，承接 #1033 的 aa413fa8383d52a107582485384df08b11141e87。见[累计表](hf-y.md)。

HYSend.character 用 spec_accept、spec_complete 和 req_octets 给出任意字节串满足 K_start 的 ReqOctets 前提的充要条件。start 在持久客户端初态恢复实际步骤，未推广到关闭或存在待写数据的状态。

|输入|Rocq 结果|解释|
|---|---|---|
|HSSend.xw_ok 域|ows 由 xw_roundtrip 给出严格字节成立|覆盖 w_ows 的空格和水平制表符|
|xw_chk|cases 严格接受，same_chunks 在任意后缀下保留边界|含 002、;x=y 和尾字段|
|xw_ext|子块仍由 xchunks_roundtrip 接受，外层 strict 拒绝 501，p_tc 对任意后缀读回|gzip, chunked 是接收实现选择产生差异的例子|

RfcSends 在此只判分帧。framing_only 证明原 ab 不具备 RFC 1952 §2.3.1 的两个标识字节，不能充当实际压缩成功的见证。未实现 deflate 或校验和。下游仍沿用 HSSend.hs_h1v2_no 的域，不能将 strict 的拒绝当作接受。

Rocq 9.3.0，运行 `dune build theories/HYSend.vo` 与 `bash scripts/check-hs.sh`。本模块 7 项 Print Assumptions 闭合。
