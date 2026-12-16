"""Builds docs/h2-requirements.md from the requirement lists that
extract3.py pulls out of the RFC 9113 and RFC 7541 XML sources.

Same shape as classify.py, which does this for HTTP/1.1.  Two
conventions are worth stating because they decide the denominator:

- a sentence that binds both the recipient and the sender counts as done
  only when both halves are formalized.  RFC 9113 has many of those
  ("MUST be ignored on receipt and MUST be left unset when sending"), and
  the current development models recipients only, so such a row sits in
  the sender stage (H2-S7) even where the receiving half is proved;
- "范围外" is for clauses that cannot move a message boundary or change
  what a recipient accepts: TLS configuration, connection reuse policy,
  scheduling, logging, multi-tenancy.  They are excluded from the
  denominator, exactly as in the HTTP/1.1 table."""
import json, re, sys, collections

F = '已形式化'
LIM = '实现上限（profile 上限字段）'
def T(s): return f'待做（{s}）'
def GS(s): return f'生成侧（{s} 发送方模型）'
def A(s): return f'有意近似（{s}）'
# A clause that conflicts with another when read on its own, and agrees
# with it only through a third.  It counts as formalized: the joint reading
# and its evidence are in the file the comment names, and the doc lists
# every such row in its own section.
def JOINT(s): return f'已形式化（条款合读：{s}）'
# A permanent approximation: the clause names something outside this
# development's objects (a QUIC action, a deployment fact, a time window,
# an unspecified signal), so no theorem about the model could state it.
def PERM(s): return f'有意近似（永久：{s}）'
def X(r): return f'范围外：{r}'
REG = X('注册表与编辑性条款')

S7 = 'H2-S7'
X_ALPN = X('ALPN 与 TLS 协商')
X_EXT = X('扩展协商属于部署与扩展文档')
X_AUTH = X('权威性判定属于部署与 TLS 身份')
X_OPS = X('资源限制与运维策略')
X_CLOSE = X('连接关闭与错误上报策略')

# Section prefix -> default status, longest prefix first.
h2_default = [
    ('2.', REG),
    ('3.', T('H2-S1')),
    ('4.', T('H2-S1')),
    ('5.1', T('H2-S2')),
    ('5.2', T('H2-S3')),
    ('5.3', X('优先级调度不改变报文边界')),
    ('5.4', T('H2-S2')),
    ('5.5', X_EXT),
    ('6.1', T('H2-S1')),
    ('6.2', T('H2-S1')),
    ('6.3', T('H2-S1')),
    ('6.4', T('H2-S2')),
    ('6.5', T('H2-S4')),
    ('6.6', T('H2-S6')),
    ('6.7', T('H2-S4')),
    ('6.8', T('H2-S2')),
    ('6.9', T('H2-S3')),
    ('6.10', T('H2-S1')),
    ('7', T('H2-S1')),
    ('8.1', T('H2-S5')),
    ('8.2', T('H2-S5')),
    ('8.3', T('H2-S5')),
    ('8.4', T('H2-S6')),
    ('8.5', T('H2-S5')),
    ('8.7', T('H2-S2')),
    ('9.', X('TLS 配置与连接复用')),
    ('10.', X('安全考虑与运维策略')),
]

# 逐条状态，按条目号排序。早先这张表按阶段分块手写，重复的键会被后来的
# 条目静默覆盖，已经咬过几次，所以现在一行一条、键唯一，并由
# _check_duplicate_rows 在生成时核对；每一阶段做了哪些条款写在下面的
# PLAN 里，不再靠这张表的排版表达。
h2_rows = {
    0: REG,
    1: X_ALPN,
    2: F,
    3: X_ALPN,
    4: F,
    5: F,
    6: F,
    7: F,
    8: F,
    9: X_CLOSE,
    10: F,
    11: F,
    12: F,
    13: F,
    14: LIM,
    15: F,
    16: F,
    17: F,
    18: F,
    19: F,
    20: F,
    21: F,
    22: F,
    23: F,
    24: F,
    25: F,
    26: F,
    27: F,
    28: F,
    29: F,
    30: F,
    31: F,
    32: F,
    33: F,     # the signal is an input; the clause only rejects -- H2ClosedSignal.recv_sig_only_rejects, recv_sig_off
    34: X('实现机制建议：不以定时器判断对端已收到关闭信号'),
    35: F,
    36: F,
    37: F,
    38: F,
    39: F,
    40: F,
    41: F,
    42: F,
    43: X('连接管理策略（读取时机），不改变报文边界'),
    46: F,
    47: X_CLOSE,
    48: X_CLOSE,
    49: X('同时出现多个错误时报哪一个，不改变接受集与报文边界'),
    50: F,
    51: X('错误码的泛化选择不改变接受集与报文边界'),
    52: X_CLOSE,
    53: X_CLOSE,
    54: F,
    55: X_CLOSE,
    56: F,
    57: X_CLOSE,
    58: X_CLOSE,
    59: F,
    60: F,
    61: F,
    62: F,
    66: F,
    67: F,
    68: F,
    69: F,
    70: F,
    71: JOINT('§6.1 单独读与 §5.1 在 idle 与两个 reserved 状态上冲突；'
              '按 §5.4（流错误可升级为连接错误、可用通用错误码代替具体错误码）合读，'
              '唯一答案是连接错误 PROTOCOL_ERROR，即 §5.1 的答案。RFC 7540 的 §5.4 没有通用错误码一句，'
              '冲突在那里成立。见 theories/H2Errata.v'),
    72: F,
    73: F,
    74: F,
    75: F,
    76: F,
    77: F,
    78: F,
    79: F,
    80: F,
    81: F,
    82: F,
    83: F,
    84: F,
    85: F,
    86: F,
    87: F,
    88: F,
    89: F,
    90: F,
    91: F,
    92: F,
    93: F,
    94: F,
    95: F,
    96: F,
    97: F,
    98: F,
    99: F,
    100: F,
    101: F,
    102: F,
    103: F,
    104: X('部署策略：并发上限取零的时长'),
    105: F,
    106: F,
    107: F,
    108: LIM,
    109: F,
    110: F,
    111: F,
    112: F,
    113: F,
    114: X('超时策略'),
    115: F,
    116: F,
    117: F,
    118: F,
    119: F,
    120: F,
    121: F,
    122: F,
    123: F,
    124: F,
    125: F,
    126: F,
    127: F,
    128: F,
    129: F,
    130: F,
    131: X('调度：PING 响应的优先级'),
    132: F,
    133: F,
    134: F,
    135: F,
    136: F,
    137: X_CLOSE,
    138: X_CLOSE,
    139: F,
    140: F,
    141: F,
    142: X_CLOSE,
    143: X_CLOSE,
    144: F,
    145: F,
    146: X('运维与日志：调试数据的存储安全'),
    147: F,
    148: F,
    149: F,
    150: F,
    151: F,
    152: F,
    153: F,
    154: F,
    155: F,
    156: F,
    157: F,
    158: F,
    159: F,
    160: F,
    161: F,
    162: F,
    163: F,
    164: F,
    165: F,
    166: F,
    167: F,
    168: F,
    169: F,
    170: F,
    171: F,
    172: F,
    173: F,
    174: F,
    175: F,
    176: F,
    177: F,
    178: F,
    179: F,
    180: F,
    181: F,  # EarlyResponse.response_then_reset_is_allowed, an_error_response_survives_the_reset
    182: F,
    183: F,  # EarlyResponse.early_final_response_is_allowed, early_answer_is_the_late_answer
    184: F,
    185: F,
    186: F,
    187: F,
    188: F,
    189: F,
    190: F,
    191: F,
    192: F,
    193: X_CLOSE,
    194: F,
    195: F,
    196: F,
    197: F,
    198: F,
    199: F,
    200: F,
    201: F,
    202: F,
    203: F,
    204: F,
    205: F,
    206: F,
    207: F,
    208: F,
    209: F,
    210: F,
    211: F,  # H2Msg.auth_norm, host_agrees_n, auth_norm_cases
    212: F,  # Translate.translated_authority
    213: F,
    214: F,
    215: F,  # H2Enc.emitted_authority_has_no_userinfo
    216: F,  # H2Enc.emitted_path_is_not_empty
    217: F,
    218: F,
    219: F,
    220: F,
    221: F,
    222: F,  # PushCache.uncacheable_pushed_not_stored
    223: X('应用层接口'),
    224: X_AUTH,
    225: X_AUTH,
    226: F,
    227: F,
    228: F,
    229: F,
    230: X('推送顺序策略'),
    231: F,
    232: F,
    233: X('客户端调度策略'),
    234: X_AUTH,
    235: F,
    236: F,
    237: X('传输层行为：TCP RST'),
    238: X('客户端重试策略'),
    239: F,
    240: F,
    266: F,
    267: F,
    268: X('多租户与权威性'),
    269: X('多租户与权威性'),
    270: X_OPS,
    271: X_OPS,
    272: X_OPS,
    273: LIM,
    274: F,
    275: X('压缩与机密性（TLS 层）'),
    276: X('压缩与机密性（TLS 层）'),
    277: X('压缩与机密性（TLS 层）'),
    278: X('H2 到 H2 转发的填充策略'),
}

# RFC 7541.  theories/Hpack.v covers the decoder; the encoder rules and
# the never-indexed forwarding obligation wait for H2-S7.
# RFC 7541，同上。
hp_rows = {
    0: REG,
    1: F,
    2: F,
    3: F,
    4: F,
    5: F,
    6: F,
    7: F,
    8: F,
    9: F,
    10: F,
    11: F,
    12: F,
    13: F,
    14: F,
    15: F,
    16: F,
    17: F,
    18: F,
    19: F,
    20: F,
}


def _check_duplicate_rows():
    """A repeated key in a dict literal wins silently and quietly undoes
    an earlier classification, which has happened often enough to be
    worth a check at generation time."""
    text = open(__file__, encoding='utf-8').read()
    for name in ('h2_rows', 'hp_rows'):
        start = text.index(name + ' = {')
        end = text.index('\n}\n', start)
        keys = re.findall(r'(?m)^\s*(\d+):', text[start:end])
        dup = sorted({k for k in keys if keys.count(k) > 1}, key=int)
        if dup:
            sys.exit('%s: duplicate rows %s' % (name, ', '.join(dup)))


_check_duplicate_rows()

STAGES = ['H2-S1', 'H2-S2', 'H2-S3', 'H2-S4', 'H2-S5', 'H2-S6', 'H2-S7']

PLAN = '''## 阶段计划

顺序由依赖决定，不由条目数决定：帧层是其余一切的输入，流状态机要用到帧层的
分类，流控要用到流状态，SETTINGS 要同时改帧层上限和流控窗口。

- **H2-S1 帧层全集。已完成**，见 `theories/H2Frame.v`。现有
  `theories/H2Wire.v` 只认 DATA、HEADERS、CONTINUATION 三种帧，且不区分
  错误类型。S1 保留它的帧解码（边界由长度前缀定下，这一点不变），补上
  §7 的错误码、十种帧各自的流号与长度校验、§4.2 的错误分级（携带字段块的
  帧、SETTINGS、流号为 0 的帧判连接错误，其余判流错误）、§4.3 的字段块
  连续性（对扩展帧同样适用，§5.5）、§3.4 的连接前导。核心命题
  `accepted_known` 与 `scan_mono`：上层只会见到本文档定义的帧类型，且帧长
  上限只能让接收方失败，不能让两个合规接收方对帧序列有分歧。
  `ex_noise_is_transparent` 把它算在一条夹着 SETTINGS、PING、PRIORITY、
  WINDOW_UPDATE 和一个未注册类型帧的连接上。
- **H2-S2 流状态机。已完成**，见 `theories/H2State.v`。§5.1 的七个状态、
  收与发两个方向的转移（§5.1 的 MUST NOT 都是对发送方说的）、§5.1.1 的流号
  奇偶与单调、§5.1.2 的并发上限、§6.4 的 RST_STREAM、§6.8 的 GOAWAY。
  §5.1 「closed」的 MAY 和 §5.4.1「把流错误当连接错误」的 MAY 都写成 profile
  字段，并证明它们只能拒绝（`closed_strict_only_rejects`）。
  这一阶段还撞到一处 **单独读会冲突的条款**：idle 既不是 open 也不是
  half-closed (local)，所以 idle 状态收到 DATA 同时落在 §5.1（判连接错误
  PROTOCOL_ERROR）和 §6.1（判流错误 STREAM_CLOSED）两条 MUST 下（两个
  reserved 状态同理）。两句单独读不可兼得；RFC 9113 §5.4 允许把流错误升级为
  连接错误、并用通用错误码代替具体错误码，合读后唯一答案是 §5.1 的连接错误
  PROTOCOL_ERROR。RFC 7540 的 §5.4 没有通用错误码一句，冲突在那里成立。
  见 `theories/H2Errata.v` 与下面「需要合读的条款」一节。
  最后两条是「拒收之后还欠连接什么」：§8.1.1 的畸形报文判流错误
  PROTOCOL_ERROR（`malformed_is_stream_error`，并证明畸形报文自身永远不会
  判连接错误），§10.5.1 的字段块即便因尺寸被拒也必须先解码
  （`size_limit_keeps_state`：尺寸上限只改判决，不改 HPACK 动态表与已用
  尺寸；`size_limit_only_rejects`：上限放宽只能让判决从拒绝变成接受）。
- **H2-S3 流控。已完成**，见 `theories/H2Flow.v`。窗口用 Z 而不是 nat：
  §6.9.2 要求「MUST track the negative flow-control window」、§6.9.3 要求
  接收方「MUST be prepared to receive data that exceeds this window
  size」，nat 窗口只能在零处截断，恰好丢掉 RFC 花两节讲的那个情形；顺带
  2^31-1 也成了 vm_compute 算得动的字面量（一元 nat 下算不动）。
  §5.2.1 的初始窗口、§6.9 的「无法接受时可判 FLOW_CONTROL_ERROR」、
  §6.9.3 的「继续处理」与「发 RST_STREAM」都写成 profile 字段。
  核心命题 `flow_delivers_everything` 与 `flow_profile_free`：流控只能
  拒绝，交给上层的帧序列与任何窗口状态无关，所以它不能移动报文边界——
  这正是设计稿 §13 那些走私结论在语义补全过程中继续成立的理由。
  另外 §6.9 的「WINDOW_UPDATE 落在 half-closed (remote) 或 closed 上
  MUST NOT 判错」给 S2 里 §5.1 closed 的那个 MAY 划了界，见
  `window_update_after_close_ok`。
- **H2-S4 SETTINGS 与 PING。已完成**，见 `theories/H2Settings.v`。§6.5 的
  取值校验（ENABLE_PUSH 只能是 0 或 1、MAX_FRAME_SIZE 必须落在 16384 与
  2^24-1 之间、INITIAL_WINDOW_SIZE 不得超过 2^31-1）、§6.5.3 的按序生效与
  ACK、§6.7 的 PING 应答（`ping_does_not_loop`：应答本身永不被应答）、
  §4.3.1 的「缩表确认后首个字段块必须以 Dynamic Table Size Update 开头」，
  以及 §5.1 closed 与 §6.8 GOAWAY 之后的「最小处理后丢弃」——后者到这一阶段
  才说得出来，因为它要同时动 HPACK 动态表（S0 已有）和连接流控窗口（S3）。
  取值用 Z，理由同 S3：一元 nat 下 16,777,215 不是算得动的字面量。
  `settings_never_stream_error` 是不依赖读法的那一条：SETTINGS 无论怎么失败
  都是连接错误。这里顺带记一处 RFC 内部重叠：payload 长度不是 6 的倍数时，
  §6.5 的帧布局规则说判 FRAME_SIZE_ERROR，同节的通则说「badly formed or
  incomplete」判 PROTOCOL_ERROR，两条都是 MUST 且错误码不同。模型取专门规则，
  并证明两种读法的接受集相同、只差错误码——这与 S2 撞到的 §5.1/§6.1 冲突不同，
  后者会改变死的是一条流还是整个连接。
- **H2-S5 报文语义补全。已完成**，见 `theories/H2Resp.v`
  （`theories/H2Msg.v` 未改动：它是请求方向，翻译层依赖它，所以新材料叠在
  它上面而不是改它）。§8.3.2 的响应方向（`:status` 是唯一的响应伪头，三位
  数字，缺失或重复即畸形）、§8.3 的「请求伪头不得出现在响应里」、§8.1 的
  中间响应（`interim_responses_unbounded`：阶段不计数，所以 1xx 没有上限；
  带 END_STREAM 的 1xx 畸形，`interim_end_stream_is_malformed`；§8.6 不支持
  101，`switching_protocols_rejected`）
  与「终响应之后不带 END_STREAM 的 HEADERS 即畸形」、§8.1.1 的
  「无内容的响应可以带非零 content-length」（RFC 9110 §6.4.1 的集合：1xx、
  204、304、HEAD 的响应、CONNECT 的 2xx；`accept_resp` 因此带请求方法参数，
  `head_response_cl_exempt`、`method_matters_for_content_length`）、§8.5 的
  CONNECT（必须省略 `:scheme` 与 `:path`，连接流上只许 DATA 与三种流管理帧）、
  §8.3.1 的 OPTIONS `*` 例外、§8.2.3 的 cookie 拼接
  （`join_delim_app`：分隔符只出现在字段之间，顺序就是字段顺序）。
  §8.1 的「客户端不得因为 RST_STREAM 丢弃已收到的响应」要求模型记住已交付
  的内容，所以这一层带一个小的事件折叠，`rst_no_error_keeps_response` 与
  `rst_keeps_complete` 是那条 MUST NOT（只保护以 END_STREAM 结束的完整响应），
  `rst_before_response_loses_it`、`rst_before_end_stream_loses_it` 是它的边界：
  终响应之前、以及终响应头已到但流未结束时的复位都丢消息（2026-12 按外部评审
  F04 修订：此前把「收到终响应头」当成「收到完整响应」）。
- **H2-S6 服务器推送。已完成**，见 `theories/H2Push.v`。§6.6 的 PUSH_PROMISE
  接收规则、§6.5.2 与之配套的 SETTINGS_ENABLE_PUSH（`enable_push_verdict`
  依赖角色，所以放在这里而不是 S4：S4 是 §6.5 与角色无关的内核，这是客户端
  额外的限制）、§8.4 与 §8.4.1 对被承诺请求的要求。
  这一阶段结清了 §6.6 两处看起来像矛盾、实际上不是的读法：
  （一）发送方一侧写 half-closed (remote)、接收方一侧写 half-closed
  (local)，这是同一条流的两端，模型只留接收方那一个条件；
  （二）「关联流既不是 open 也不是 half-closed (local) 就判连接错误」与
  「已发出 RST_STREAM 的一方 MUST 处理此前就已生成的 PUSH_PROMISE」并存，
  §5.1 把后者写得更具体（「即便 PUSH_PROMISE 收在一条 closed 流上，被承诺
  的流也要进入 reserved (remote)」），所以专门规则优先，closed 是那一对状态
  之外唯一不判错的状态——与 S3 里 §6.9 WINDOW_UPDATE 对 §5.1 closed 的 MAY
  划界是同一个形状。
  错误分级也有一条结论：帧的位置是连接层面的事（`push_verdict` 全是连接
  错误），被承诺请求的内容是流层面的事
  （`promised_request_never_connection_error`），所以一个被推送的 POST 只
  花掉一条流，不会掀掉连接。
- **H2-S7 发送方模型与 HPACK 编码器。已完成**，分两个文件，与 HTTP/1.1 的
  `theories/H1Ser.v`、`theories/SenderRules.v` 对应。
  前半 `theories/H2Send.v` 是帧层：§4.1 的未用标志位与长度上限、
  §6.1/§6.2/§6.6 的填充必须为零、§5.2.1 与 §6.9.1 的流控（含空 DATA 的
  例外）、§5.1.2 的并发上限、§6.4 与 §5.4.2 的 RST_STREAM 规则、§6.6 与
  §8.4.1 的推送发送条件、§6.5.2 的「服务器不得把 ENABLE_PUSH 设成 1」、
  §6.8 的「GOAWAY 里的最后流号不得增大」、§3.2/§3.3/§3.4 的连接前导。
  核心命题 `send_check_accepted` 与 `send_check_run_clean`：允许发出的帧，
  接收方一定接受；允许发出的帧序列，接收方整串接受。
  后半 `theories/H2Enc.v` 是报文层与 HPACK 编码器：§8.2 的字段名小写
  （`name_ok_is_lower`：接收方接受的名字本来就等于它自己的小写，所以两边
  在同一点相遇）、§8.2.2 的连接专用字段、§8.3 的伪头生成、§8.3.1 的
  `:authority` 与 Host、§8.4.1 的被承诺请求、§8.7 的 REFUSED_STREAM
  前提，核心命题 `emitted_request_accepted`：合规发送方的请求被本开发
  建模的**最严** profile 接受，因此被所有 profile 接受，两个选择不同的
  接收方不可能把它读成两样。
  HPACK 编码器用最简单的合规写法（§6.2.2 的「不索引、新名字」，带标记的
  字段用 §6.2.3 的「永不索引」），`hencode_roundtrip` 证明
  `hdecode p_std (hencode nev fs) = Some fs`——这正是 §2.1 的顺序要求；
  `never_indexed_not_observable` 说明永不索引这一位解码方看不见，所以
  §7.1.3 的转发义务只能由中间方自己的记账承担。§4.2 的动态表尺寸更新由
  `emit_block` 给出，`emit_block_update_first` 接上 S4 的 `dts_first`：
  编码器发在块首的那一字节，正是 §4.3.1 的接收方要找的那一字节。

'''

STAGE_TITLES = {
    'H2-S1': '帧层全集：连接前导、全部帧类型的布局与长度校验、错误码（已完成）',
    'H2-S2': '流状态机、RST_STREAM、GOAWAY 与错误处理（已完成）',
    'H2-S3': '流控：窗口、WINDOW_UPDATE、初始窗口变更（已完成）',
    'H2-S4': 'SETTINGS 与 PING：取值校验、确认、生效顺序（已完成）',
    'H2-S5': '报文语义补全：响应方向、中间响应、CONNECT、cookie 拼接（已完成）',
    'H2-S6': '服务器推送：PUSH_PROMISE 与 §8.4（已完成）',
    'H2-S7': '发送方模型与 HPACK 编码器（已完成）',
}


def by_prefix(table, sec):
    best = None
    for p, st in table:
        if sec == p.rstrip('.') or sec.startswith(p):
            if best is None or len(p) > len(best[0]):
                best = (p, st)
    return best[1] if best else None


def main(h2json, hpjson, out):
    h2 = json.load(open(h2json))
    hp = json.load(open(hpjson))
    rfcs = []
    rows = []
    for i, e in enumerate(h2):
        st = h2_rows.get(i) or by_prefix(h2_default, e['sec'])
        assert st, (i, e['sec'])
        rows.append((e, st))
    rfcs.append(('RFC 9113', rows))
    rows = []
    for i, e in enumerate(hp):
        st = hp_rows.get(i)
        assert st, (i, e['sec'])
        rows.append((e, st))
    rfcs.append(('RFC 7541', rows))

    def bucket(st):
        if st == F or st.startswith('已形式化'): return '已形式化'
        if st.startswith('有意近似'): return '有意近似'
        if st.startswith('待做') or st.startswith('生成侧'): return '待做'
        if st == LIM: return '实现上限'
        return '范围外'
    order = ['已形式化', '有意近似', '待做', '实现上限', '范围外']
    o = []
    o.append('# HTTP/2 条款基线（H2-S0）\n')
    o.append('本表逐条列出 RFC 9113 与 RFC 7541 中带 BCP 14 关键词的句子，并标注当前状态。'
             '「100%」的分母是除「范围外」与「实现上限」之外的全部条目，与 '
             '`docs/rfc-requirements.md` 对 HTTP/1.1 的算法一致。\n')
    o.append('条目由 `scripts/rfc-reqs/extract3.py` 从 httpwg/http2-spec 仓库的 XML 源文件抽取'
             '（`draft-ietf-httpbis-http2bis.xml` 即 RFC 9113，`draft-ietf-httpbis-header-compression.xml`'
             ' 即 RFC 7541；2026-12-13 读取），状态由 `scripts/rfc-reqs/classify-h2.py` 给出。\n')
    o.append('两条约定决定了分母：\n')
    o.append('- **同时约束接收方与发送方的句子，要两边都形式化才算完成。** RFC 9113 里这类句子很多'
             '（「接收时 MUST 忽略，发送时 MUST 置零」），当前开发只建了接收方模型，'
             '所以即使接收那一半已经证明，这类条目仍记在发送方阶段 H2-S7。\n')
    o.append('- **「有意近似（永久）」是这个模型陈述不了的条款**：它说的是 QUIC 的动作、部署事实、'
             'RFC 没有给出的时间窗口或信号，任何关于模型的定理都表达不了。它们留在分母里，'
             '所以百分比到不了 100%，理由逐条写在状态列。\n')
    o.append('- **「范围外」只给那些既不能移动报文边界、也不改变接收方接受集的条款**：'
             'TLS 配置、连接复用策略、调度、日志、多租户。它们不进分母，与 HTTP/1.1 表同一处理。\n')
    o.append('- **单独读会互相冲突、要借第三条才能对上的条款，按合读后的意思形式化，并计为已形式化。** '
             '合读的依据与冲突本身的定理写在对应的理论文件里，下面「需要合读的条款」一节逐条列出。\n')
    o.append('## 汇总\n')
    o.append('| RFC | ' + ' | '.join(order) + ' | 合计 |')
    o.append('| --- |' + ' --- |' * (len(order) + 1))
    tot = collections.Counter()
    for name, rows in rfcs:
        c = collections.Counter(bucket(st) for _, st in rows)
        tot += c
        o.append(f'| {name} | ' + ' | '.join(str(c[k]) for k in order) + f' | {len(rows)} |')
    o.append('| 合计 | ' + ' | '.join(str(tot[k]) for k in order) + f' | {sum(tot.values())} |')
    inscope = sum(tot[k] for k in order if k not in ('范围外', '实现上限'))
    done = tot['已形式化']
    o.append(f'\n范围内（不含范围外与实现上限）共 {inscope} 条，已形式化 {done} 条，'
             f'约 {round(100 * done / inscope)}%。\n')
    o.append('## 按阶段的待做条目\n')
    st_c = collections.Counter()
    for _, rows in rfcs:
        for _, st in rows:
            for s in STAGES:
                if f'（{s}' in st:
                    st_c[s] += 1
                    break
    o.append('| 阶段 | 内容 | 条目数 |\n| --- | --- | --- |')
    for s in STAGES:
        o.append(f'| {s} | {STAGE_TITLES[s]} | {st_c[s]} |')
    o.append('')
    fixes = [(name, i, e, st) for name, rows in rfcs
             for i, (e, st) in enumerate(rows)
             if st.startswith('已形式化（条款合读')]
    o.append('## 需要合读的条款\n')
    o.append('单独读时互相冲突、没有任何实现能同时满足，要借另一条才能对上的条款。表中按合读后的意思计入已形式化；'
             '冲突与合读后的唯一答案都有定理证明（不是模型的取舍）。\n')
    o.append('| RFC | 条目 | 节 | 合读 |\n| --- | --- | --- | --- |')
    for name, i, e, st in fixes:
        o.append(f"| {name} | {i} | {e['sec']} | {st[len('已形式化（条款合读：'):-1]} |")
    o.append('')
    o.append(PLAN)
    for name, rows in rfcs:
        o.append(f'\n## {name}\n')
        o.append('| # | § | 关键词 | 状态 | 原文 |\n| --- | --- | --- | --- | --- |')
        for i, (e, st) in enumerate(rows):
            t = e['text'].replace('|', '\\|')
            o.append(f"| {i} | {e['sec']} | {e['kw']} | {st} | {t} |")
    open(out, 'w').write('\n'.join(o) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])
