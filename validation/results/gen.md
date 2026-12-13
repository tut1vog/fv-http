种子 2，每个方向 8000 条生成报文。

| 检查 | 次数 |
| --- | --- |
| req_pos | 8000 |
| req_neg | 10605 |
| rsp_pos | 8000 |
| rsp_neg | 24000 |
| chunk_neg | 4440 |

发现 1 类：

- **too narrow (response)**：different reason: got b'' want b'\t'  
  最短见证：`b'HTTP/1.1 074 \t\r\n\r\n'`
