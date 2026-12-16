"""Builds docs/h3-requirements.md from the requirement lists that
extract-html.py pulls out of RFC 9114 and RFC 9204.

Same shape and same two conventions as classify-h2.py:

- a sentence that binds both the recipient and the sender counts as done
  only when both halves are formalized, so such a row sits in the sender
  stage (H3-S8) even where the receiving half is proved;
- "范围外" is for clauses that cannot move a message boundary or change
  what a recipient accepts.  For HTTP/3 that also covers everything the
  QUIC transport owns: idle timeouts, keep-alive, connection migration,
  0-RTT replay, and the choice of when to close a connection.

One entry per line in the override tables, sorted by row number, keys
unique: duplicate keys would silently override each other, which has
already cost this development a wrong percentage once."""
import json, re, sys, collections

F = '已形式化'
LIM = '实现上限（profile 上限字段）'
def T(s): return f'待做（{s}）'
def GS(s): return f'生成侧（{s} 发送方模型）'
def A(s): return f'有意近似（{s}）'
# A permanent approximation: the clause names something outside this
# development's objects (a QUIC action, a deployment fact, a time window,
# an unspecified signal), so no theorem about the model could state it.
def PERM(s): return f'有意近似（永久：{s}）'

def X(r): return f'范围外：{r}'
REG = X('注册表与编辑性条款')

S8 = 'H3-S8'
X_QUIC = X('QUIC 传输层负责，本开发信任 QUIC')
X_DISC = X('端点发现与 Alt-Svc')
X_ALPN = X('QUIC 版本与 ALPN 协商')
X_REUSE = X('连接复用策略')
X_CLOSE = X('连接关闭与错误上报策略')
X_OPS = X('资源限制与运维策略')
X_SEC = X('压缩与机密性属于安全考虑')
X_TP = X('QUIC 传输参数与资源配额')
X_EXT = X('扩展协商属于部署与扩展文档')
X_TUNNEL = X('CONNECT 隧道与 TCP 侧行为')
X_INCR = X('增量处理策略')
X_RETRY = X('重试与幂等性策略')
X_FLOW = X('流量控制死锁的规避属于 QUIC 流量控制，本开发信任 QUIC')
X_CACHE = F  # PushCache.uncacheable_pushed_not_stored

STAGES = ['H3-S1', 'H3-S2', 'H3-S3', 'H3-S4', 'H3-S5', 'H3-S6', 'H3-S7', 'H3-S8']
STAGE_TITLES = {
    'H3-S1': '帧层全集：变长整数、帧布局、长度自洽与截断',
    'H3-S2': '流层：双向流、单向流、控制流与流类型',
    'H3-S3': '报文语义：成帧、字段、伪头与 CONNECT',
    'H3-S4': 'SETTINGS、初始化顺序与扩展协商',
    'H3-S5': '取消、拒绝与错误码',
    'H3-S6': '服务器推送',
    'H3-S7': 'QPACK（RFC 9204）：静态表、动态表、编码器/解码器流与阻塞',
    'H3-S8': '发送方模型与 QPACK 编码器',
}

# Section prefix -> default status, longest prefix first.
h3_default = [
    ('2.', REG),
    ('3.1', X_DISC),
    ('3.2', X_ALPN),
    ('3.3', X_REUSE),
    ('4.1.1', T('H3-S5')),
    ('4.1.2', T('H3-S3')),
    ('4.1', T('H3-S3')),
    ('4.2.1', T('H3-S7')),
    ('4.2.2', T('H3-S4')),
    ('4.2', T('H3-S3')),
    ('4.3', T('H3-S3')),
    ('4.4', T('H3-S3')),
    ('4.6', T('H3-S6')),
    ('5.1', X_QUIC),
    ('5.2', X_CLOSE),
    ('5.3', X_CLOSE),
    ('5.4', X_CLOSE),
    ('6.', T('H3-S2')),
    ('7.1', T('H3-S1')),
    ('7.2.1', T('H3-S1')),
    ('7.2.2', T('H3-S1')),
    ('7.2.3', T('H3-S5')),
    ('7.2.4', T('H3-S4')),
    ('7.2.5', T('H3-S6')),
    ('7.2.6', T('H3-S1')),
    ('7.2.7', T('H3-S6')),
    ('7.2.8', T('H3-S1')),
    ('8', T('H3-S5')),
    ('9', T('H3-S4')),
    ('10.3', T('H3-S3')),
    ('10.4', T('H3-S6')),
    ('10.5.1', T('H3-S4')),
    ('10.5', X_OPS),
    ('10.6', X_SEC),
    ('10.8', T('H3-S1')),
    ('10.9', X_QUIC),
    ('11.', REG),
]

qp_default = [
    ('1.', REG),
    ('2.', T('H3-S7')),
    ('3.', T('H3-S7')),
    ('4.', T('H3-S7')),
    ('5.', T('H3-S7')),
    ('7.1', T('H3-S7')),
    ('7.1.3', T('H3-S7')),
    ('7.4', LIM),
]

# Rows the existing development already settles, each with the result that
# settles it.  H3Wire.v is the HTTP/3 wire layer; the message layer is
# shared with HTTP/2 (H2Msg, H2Resp, H2Enc), which is the point of
# H3Wire.mp_h3_conforming.
h3_rows = {
    20: F,     # single request per stream -- H3Wire.h3_at_most_one_request
    21: F,     # multiple requests malformed -- H3Wire.h3_second_message_rejected (the error obligation; h3_one_request_per_stream is only the output shape), h3_nothing_after_final
    22: F,     # invalid frame sequence -- H3Wire.h3_assemble (DATA first, frame after trailers)
    23: F,     # promises may be interleaved -- H3Send.promises_and_grease_may_be_interleaved
    24: F,     # PUSH_PROMISE on a push stream -- H3Frame.push_promise_on_push_stream_is_frame_unexpected
    25: F,     # unknown and reserved types anywhere -- H3Send.greased_frames_are_accepted_anywhere
    26: F,  # H3Msg.transfer_encoding_is_malformed
    27: F,     # interim responses then one final -- H3Msg.h3_interim_chain_unbounded
    28: F,     # a sent request closes the stream -- H3Send.a_sent_request_closes_the_stream
    29: F,     # closure does not read the response -- H3Send.closing_does_not_wait_for_the_response
    30: F,     # a final response closes the stream -- H3Send.a_final_response_closes_the_stream
    31: X_INCR,
    32: X_CLOSE,
    33: X_CLOSE,
    34: X_CLOSE,
    35: F,     # a reset does not discard a complete response -- H3Msg.h3_reset_keeps_complete_response
    36: X_CLOSE,
    37: F,     # either endpoint may cancel -- H3Cancel.either_endpoint_may_cancel
    38: X_CLOSE,
    39: F,     # the directions to abort, as requests to QUIC -- H3Abort.cancel_covers_open, cancel_only_open
    40: F,     # the rejection code -- H3Send.the_recommended_codes_are_permitted
    41: F,     # H3_REQUEST_REJECTED needs no processing -- H3Cancel.processed_request_cannot_be_rejected
    42: F,     # the cancellation code -- H3Send.the_recommended_codes_are_permitted
    43: F,     # a client cancelling -- H3Send.the_client_cannot_reject_on_its_own
    44: F,     # a server may reject an unprocessed request -- H3Cancel.server_may_reject_after_client_cancel
    45: F,     # a client needs the server to ask -- H3Cancel.client_rejected_needs_the_server_to_ask
    46: F,     # keeping a complete response is a choice -- H3Cancel.use_after_cancel_is_a_choice
    47: F,     # a partial response is never kept -- H3Cancel.partial_response_never_kept
    48: X_RETRY,
    49: F,     # nothing malformed is forwarded -- H3Msg.malformed_yields_no_message
    50: F,     # malformed is a stream error -- H3Msg.h3_malformed_is_stream_error
    51: F,  # EarlyResponse.an_error_response_survives_the_reset
    52: F,     # a client accepts no malformed response -- H3Msg.malformed_yields_no_message
    53: F,     # lowercase field names -- H2Msg.name_ok at VFull
    54: F,     # uppercase is malformed -- same
    55: F,     # connection-specific fields -- H2Msg.conn_specific
    56: F,     # TE: trailers only -- H2Msg.field_ok
    57: F,  # Translate.translated_fields_allowed
    58: F,     # splitting Cookie into separate field lines -- H2Resp.cookie_join rejoins them
    59: F,     # cookie concatenation with "; " -- H2Resp.cookie_join
    60: F,     # an optional field-section limit -- H3Settings.section_ok, no_limit_accepts_everything
    61: F,     # staying inside the advertised limit -- H3Send.staying_inside_the_limit_is_never_refused
    62: F,     # undefined pseudo-header -- H3Msg.undefined_pseudo_is_malformed
    63: F,     # :status in a request -- H3Msg.status_in_request_is_malformed
    64: F,     # pseudo-header in trailers -- H3Msg.pseudo_in_trailers_is_malformed
    65: F,     # undefined or invalid pseudo-header -- same, with pseudo_checks
    66: F,     # pseudo-headers come first -- H3Msg.pseudo_after_regular_is_malformed
    67: F,     # one after a regular field -- same
    68: F,     # no userinfo in the authority -- H3Msg.userinfo_in_authority_is_malformed
    69: F,  # Translate.asterisk_has_no_authority
    70: F,     # :authority rather than Host -- H3Send.emitted_requests_carry_an_authority
    71: F,  # Translate.downgrade_host_is_authority
    72: F,     # :path must not be empty -- H3Msg.empty_path_is_malformed
    73: F,     # exactly one :method/:scheme/:path -- H3Msg.missing_pseudo_is_malformed, repeated_pseudo_is_malformed
    74: F,     # a mandatory-authority scheme needs one -- H3Msg.authority_required_for_http
    75: F,     # neither may be empty -- H3Msg.empty_authority_is_malformed
    76: F,     # Host must match :authority -- H3Msg.host_must_match_authority
    77: F,  # Translate.no_authority_no_host
    78: F,     # :status in every response -- H3Msg.response_needs_status
    79: F,     # CONNECT's shape -- H3Msg.h3_connect_rejects_scheme/path/needs_authority
    80: X_EXT,
    81: F,     # any other known frame on a CONNECT stream -- H3Msg.connect_allows_only_data
    82: X_TUNNEL,
    83: X_TUNNEL,
    84: X_TUNNEL,
    85: X_TUNNEL,
    86: X_TUNNEL,
    87: X_OPS,
    88: F,     # sequential push IDs -- H3Send.push_ids_are_sequential
    89: F,     # a push stream needs MAX_PUSH_ID and a promise -- H3Push.push_stream_before_max_push_id_is_id_error
    90: F,     # repeated promises must match -- H3Push.mismatched_repeat_is_general_protocol_error
    91: F,     # what may be pushed -- H3Push.pushable
    92: PERM('服务器对某个 origin 是否权威是部署事实，不是协议行为；模型只建了检查的位置'),
    93: X_DISC,
    94: X_DISC,
    95: F,     # an unpushable promise -- H3Push.unpushable_response_not_usable
    96: F,     # its response is not usable -- same
    97: X_OPS,
    98: F,     # promise before the push stream -- H3Send.promising_first_makes_the_push_stream_acceptable
    99: X_OPS,
    100: X_CACHE,
    101: X_OPS,
    108: F,    # nothing new after a GOAWAY -- H3Send.nothing_new_after_a_goaway
    112: F,    # a non-increasing GOAWAY sequence -- H3Send.a_non_increasing_goaway_sequence_is_accepted
    113: F,     # a growing GOAWAY identifier -- H3Stream2.goaway_must_not_grow
    119: X_TP,
    120: X_TP,
    121: F,     # server-initiated bidi at a client -- H3Stream2.client_rejects_server_bidi
    122: X_TP,
    123: X_TP,
    124: F,    # control stream first -- H3Send.the_plan_opens_the_control_stream_first
    125: F,     # unknown stream type -- H3Stream2.unknown_stream_never_connection_error
    126: F,  # Schema.abort_read_code_reads_as / reserved_reset_code_reads_as_no_error
    127: F,     # never a connection error -- same, with crun_profile_free
    128: F,  # H3Stream2.discarding_before_the_type_misses_an_error
    129: F,    # types sent before support is known -- H3Send.greased_stream_types_are_safe_to_send_early
    130: F,    # only types that change nothing -- H3Send.safe_before_support
    131: F,     # closed before the type arrived -- H3Stream2.headerless_uni_tolerated
    132: F,    # one control stream, SETTINGS first -- H3Send.the_prologue_is_accepted
    133: F,     # first control frame -- H3Stream2.settings_must_be_the_first_control_frame
    134: F,     # a second control stream -- H3Stream2.second_control_stream_is_creation_error
    135: F,    # the control stream is never closed -- H3Send.the_control_stream_is_never_closed
    136: F,     # a closed control stream -- H3Stream2.control_close_is_critical
    137: X_TP,
    138: F,     # client-initiated push stream -- H3Stream2.server_rejects_client_push_stream
    139: F,  # H3Stream2.aborting_before_the_push_header_misses_reuse
    140: F,     # each push ID once -- H3Stream2.push_id_used_twice
    141: F,     # a repeated push ID is H3_ID_ERROR -- H3Stream2.duplicate_push_id_is_id_error
    142: F,    # reserved streams at any time -- H3Send.a_reserved_stream_type_is_never_an_error
    143: F,    # reserved stream types have no meaning -- H3Wire h3_frames reject
    144: F,    # either ending of a reserved stream -- H3Send.either_ending_of_a_reserved_stream_is_tolerated
    145: F,  # Schema.abort_read_code_reads_as / reserved_reset_code_reads_as_no_error
    146: F,    # exactly the declared fields -- H3Frame.single_field_payload_exact
    147: F,    # extra or missing bytes -- H3Frame.frame_verdict (H3_FRAME_ERROR)
    148: F,    # redundant lengths self-consistent -- same check
    149: F,    # truncated last frame on a clean close -- H3Frame.truncated_clean_close_is_frame_error
    150: F,    # DATA belongs to a message -- H3Frame.message_types_only_on_message_streams
    151: F,    # DATA on a control stream -- H3Frame.data_on_control_is_frame_unexpected
    152: F,    # HEADERS on a control stream -- H3Frame.headers_on_control_is_frame_unexpected
    153: F,    # no more of the resource after CANCEL_PUSH -- H3Abort.cancel_push_final
    154: F,    # an open push stream is reset -- H3Abort.cancel_push_open, cancel_push_actions
    155: F,    # after the stream ended either action is accepted -- H3Send.cancelling_late_is_just_as_acceptable
    156: F,    # cancelling an unfulfilled promise -- H3Send.a_promised_push_may_be_cancelled
    157: F,    # cancelling late is unobservable -- H3Send.cancelling_late_is_just_as_acceptable
    158: F,    # the abort code -- H3Send.the_recommended_codes_are_permitted
    159: F,    # CANCEL_PUSH off the control stream -- H3Cancel.cancel_push_off_control_is_frame_unexpected
    160: F,    # a push ID above the limit -- H3Cancel.cancel_push_above_the_limit_is_id_error
    161: F,    # a server needs a promise first -- H3Cancel.server_needs_a_promise_first
    162: F,    # SETTINGS first and only once -- H3Send.the_prologue_satisfies_the_first_frame_rule
    163: F,    # a second SETTINGS frame -- H3Settings.second_settings_is_frame_unexpected
    164: F,    # SETTINGS only on the control stream -- H3Send.settings_belong_to_the_control_stream
    165: F,    # SETTINGS off the control stream -- H3Settings.settings_off_control_is_frame_unexpected
    166: F,    # no identifier twice -- H3Send.emitted_settings_are_read_back at g_error
    167: F,    # the duplicate reading is the decision point -- H3Settings.duplicate_choice_is_observable
    168: F,    # an unknown identifier is ignored -- H3Settings.unknown_setting_ignored
    169: F,    # at least one greasing setting -- H3Send.greased_types_are_not_known
    170: F,    # a reserved identifier carries no meaning -- H3Settings.grease_setting_has_no_meaning
    171: F,    # the reserved identifiers are never sent -- H3Send.emitted_settings_avoid_the_reserved_identifiers
    172: F,    # nothing invalid under the peer's settings -- H3Send.staying_inside_the_limit_is_never_refused
    173: F,    # the defaults are the initial state -- H3Settings.defaults_before_settings
    174: F,    # SETTINGS waits for nothing -- H3Send.the_prologue_does_not_wait_for_the_peer
    175: X_INCR,
    176: PERM('记不记住服务器设置是存储策略，RFC 本身允许不存；模型只建了「记住了什么」这一侧'),
    177: F,    # complying with stored settings -- H3Send.repeating_the_remembered_settings_is_accepted
    178: F,    # complying with new settings -- H3Send.staying_inside_the_limit_is_never_refused
    179: X_QUIC,
    180: F,    # 0-RTT may be followed by compatible settings -- H3Settings.zero_rtt_may_change_compatibly
    181: F,    # 0-RTT must not reduce a limit -- H3Send.reducing_a_remembered_limit_is_rejected
    182: F,    # all settings that differ from the default -- H3Send.emitted_settings_are_read_back
    183: F,    # incompatible settings after 0-RTT -- H3Settings.zero_rtt_reduced_limit_is_settings_error
    184: F,    # an omitted understood setting -- H3Settings.zero_rtt_omitted_setting_is_settings_error
    185: F,    # push IDs within MAX_PUSH_ID -- H3Send.emitted_push_ids_are_allowed
    186: F,    # a promise above the advertised limit -- H3Push.promise_above_the_limit_is_id_error
    187: F,    # the same push ID twice is allowed -- H3Push.repeated_promise_with_equal_sections_ok
    188: F,    # the sections must be identical -- H3Push.mismatched_repeat_is_general_protocol_error
    189: F,    # whether the client compares is the decision point -- H3Push.comparison_is_a_decision_point
    190: F,    # a detected mismatch -- H3Push.mismatched_repeat_is_general_protocol_error
    191: F,    # matching sections are associated -- H3Push.repeated_promise_with_equal_sections_ok
    192: PERM('「长时间内不复用 push ID」：RFC 没有给出时间窗口，没有可证明的内容'),
    193: F,    # PUSH_PROMISE on the control stream -- H3Push.promise_off_request_stream_is_frame_unexpected
    194: F,    # a client never promises -- H3Send.a_client_never_promises
    195: F,    # a server receiving PUSH_PROMISE -- H3Push.server_rejects_promise
    196: F,    # GOAWAY stream ID of the wrong type -- H3Frame.client_rejects_wrong_goaway_id
    197: F,    # GOAWAY off the control stream -- H3Frame.goaway_off_control_is_frame_unexpected
    198: F,    # MAX_PUSH_ID off the control stream -- H3Push.max_push_id_off_control_is_frame_unexpected
    199: F,    # a server never raises the limit -- H3Send.a_server_never_raises_the_push_limit
    200: F,    # a client receiving MAX_PUSH_ID -- H3Push.client_rejects_max_push_id
    201: F,    # MAX_PUSH_ID cannot shrink -- H3Push.max_push_id_cannot_shrink
    202: F,    # reserved frames on any stream -- H3Send.greased_frames_are_accepted_anywhere
    203: F,    # reserved frame types have no meaning -- H3Wire.h3_assemble ignores unknown
    204: F,    # the HTTP/2 types are never sent -- H3Send.greasing_never_produces_an_h2_type
    205: F,    # escalating a stream error -- H3Cancel.escalation_is_lossy
    206: F,    # an unknown error code reads as H3_NO_ERROR -- H3Cancel.unknown_code_is_no_error
    207: F,    # greased error codes read as H3_NO_ERROR -- H3Send.a_code_outside_the_space_is_a_clean_close
    208: F,    # unknown values ignored -- H3Settings.unknown_setting_ignored, H3Frame.unknown_type_accepted
    209: F,    # unknown unidirectional stream types -- H3Stream2.unknown_stream_never_connection_error
    210: F,    # an unknown type does not satisfy a required location -- H3Settings.unknown_first_control_frame_is_missing_settings
    211: X_EXT,
    212: X_EXT,
    213: F,    # invalid field names -- H3Msg.invalid_field_rejected at VFull
    214: F,    # a character not permitted in a field value -- same
    215: X_OPS,
    219: F,    # the limit is advisory -- H3Settings.oversized_section_is_a_stream_error
    222: F,    # §10.8: the frame length matches the fields -- H3Frame.payload_ok
}

qp_rows = {
    1: F,        # any entry may be inserted -- H3Send.insertions_need_not_come_from_the_field_section
    2: F,        # representations in input order -- H3Send.qencode_roundtrip
    3: F,        # no eviction of unevictable entries -- H3Send.an_acknowledging_encoder_can_always_insert
    4: F,        # the blocked-stream limit -- H3Send.the_literal_encoder_never_blocks
    5: F,        # 超出承诺的阻塞流数 -- Qpack.too_many_blocked_streams
    6: X_FLOW,
    7: F,        # 解码器必须按表示顺序发出字段行 -- Qpack.decode_section_is_pointwise
    8: X_FLOW,
    9: F,        # Required Insert Count 偏小 -- Qpack.smaller_insert_count_is_always_an_error
    10: F,       # 偏大是观察点（能处理时：报错 / 正常解码；阻塞另看 Insert Count） -- Qpack.larger_insert_count_is_a_decision_point, ric_block_profile_free
    11: F,       # the Section Acknowledgment -- H3Send.acknowledging_an_outstanding_section_is_accepted
    12: F,       # at zero capacity an ack would be an error -- H3Send.at_zero_capacity_an_ack_would_be_an_error
    13: F,       # 字段行里引用已驱逐项或 abs >= RIC（post-base 合法） -- Qpack.evicted_reference_in_a_field_line, reference_at_or_above_ric_is_an_error, post_base_reference_ok
    14: F,       # 编码器流上引用已驱逐项 -- Qpack.evicted_reference_on_the_encoder_stream
    15: F,       # 字段行里的非法静态索引 -- Qpack.bad_static_index_in_a_field_line
    16: F,       # 编码器流上的非法静态索引 -- Qpack.bad_static_index_on_the_encoder_stream
    17: F,       # 重复项不得视为错误 -- Qpack.duplicate_entries_allowed
    18: F,       # the same eviction rule -- H3Send.an_acknowledging_encoder_can_always_insert
    19: F,       # 超过容量的条目 -- Qpack.oversized_entry_is_encoder_stream_error
    20: F,       # the chosen capacity -- H3Send.the_chosen_capacity_is_accepted
    21: F,       # 记住的值为零时可提高 -- Qpack.zero_remembered_capacity_may_be_raised
    22: F,       # 记住的非零值必须原样重发 -- Qpack.remembered_capacity_must_be_repeated
    23: F,       # nothing inserted at zero capacity -- H3Send.at_zero_capacity_nothing_may_be_inserted
    24: F,       # 前缀整数不被截断 -- Qpack.qpack_integers_are_not_truncated（模型用 nat，无 62 位上限）
    25: F,       # one encoder and one decoder stream -- H3Send.the_qpack_plan_is_accepted
    26: F,       # 第二条同类流 -- Qpack.second_encoder_stream_is_creation_error
    27: F,       # neither stream is closed -- H3Send.the_qpack_plan_closes_nothing
    28: F,       # 关闭任一流是关键流关闭 -- Qpack.closing_either_qpack_stream_is_critical
    29: F,       # 可以不建编码器流 -- Qpack.skipping_the_encoder_stream_is_allowed
    30: F,       # 可以不建解码器流 -- Qpack.skipping_the_decoder_stream_is_allowed
    31: F,       # 必须允许对端建立两条流 -- Qpack.both_qpack_streams_always_allowed
    32: F,       # the new capacity within the limit -- H3Send.exceeding_the_maximum_is_rejected
    33: F,       # 超过上限的容量 -- Qpack.capacity_above_the_maximum_is_encoder_stream_error
    34: F,       # no eviction of unevictable entries -- H3Send.an_acknowledging_encoder_can_always_insert
    35: F,       # 多余的 Section Acknowledgment -- Qpack.unexpected_section_ack_is_decoder_stream_error
    36: F,       # Increment 为零或越界 -- Qpack.zero_increment_is_decoder_stream_error
    37: F,       # 不可能产生的 EncodedInsertCount -- Qpack.unproducible_insert_count_is_an_error
    38: F,       # the Base is never negative -- H3Send.the_encoder_emits_a_valid_base
    39: F,       # Sign 位为 1 且 RIC <= Delta Base -- Qpack.negative_base_is_invalid
    40: F,       # N 位置位必须用字面表示 -- Qpack.never_implies_literal
    41: F,       # 转发时必须沿用字面表示 -- Qpack.reencode_stays_literal
    42: F,       # 中间件不得改用会索引的表示 -- Qpack.reencode_stays_literal
    43: F,       # 用 QPACK 重编码时必须置 N 位 -- Qpack.reencode_keeps_the_never_bit
    44: F,       # 用 HPACK 重编码时必须用 never-indexed -- H2Enc.never_indexed_octet
}


def _check_duplicate_rows():
    text = open(__file__, encoding='utf-8').read()
    for name in ('h3_rows', 'qp_rows'):
        start = text.index(name + ' = {')
        end = text.find('\n}\n', start)
        if end < 0:            # written on one line, so it holds no rows
            continue
        keys = re.findall(r'(?m)^\s*(\d+):', text[start:end])
        dup = sorted({k for k in keys if keys.count(k) > 1}, key=int)
        if dup:
            sys.exit('%s: duplicate rows %s' % (name, ', '.join(dup)))


_check_duplicate_rows()

PLAN = """## 阶段划分

HTTP/3 分八个阶段补齐，顺序与 HTTP/2 那条线一致：先把帧层与流层做成
全集，再补报文语义，然后是 SETTINGS、取消与推送，最后才是 QPACK 与
发送方模型。QPACK 之所以排在倒数第二，是因为它比 HPACK 多了编码器流、
解码器流与阻塞流三套状态，依赖前面的流层模型。

| 阶段 | 内容 | 依赖 |
| --- | --- | --- |
| H3-S1 | 帧层全集 | 已有 `theories/H3Wire.v` 的变长整数与请求流扫描 |
| H3-S2 | 流层 | H3-S1 |
| H3-S3 | 报文语义 | H3-S2，报文层复用 `H2Msg`/`H2Resp` |
| H3-S4 | SETTINGS 与扩展协商 | H3-S2 |
| H3-S5 | 取消、拒绝与错误码 | H3-S2 |
| H3-S6 | 服务器推送 | H3-S4、H3-S5 |
| H3-S7 | QPACK | H3-S2 |
| H3-S8 | 发送方模型与 QPACK 编码器 | 以上全部 |

与 HTTP/2 不同的两点已经在 `theories/H3Wire.v` 里证过，不随补全而变：
一条流只承载一个请求（`h3_at_most_one_request`），所以 H3 这一侧没有
请求序列可供分歧；RFC 9114 在两个校验点上比 RFC 9113 更严
（`h3_conformance_stronger`），所以 H2 那个 RFC 内部的路由见证在 H3 上
不存在。
"""


def by_prefix(table, sec):
    best = None
    for p, st in table:
        if sec == p.rstrip('.') or sec.startswith(p):
            if best is None or len(p) > len(best[0]):
                best = (p, st)
    return best[1] if best else None


def main(h3json, qpjson, out):
    h3 = json.load(open(h3json))
    qp = json.load(open(qpjson))
    rfcs = []
    rows = []
    for i, e in enumerate(h3):
        st = h3_rows.get(i) or by_prefix(h3_default, e['sec'])
        assert st, (i, e['sec'])
        rows.append((e, st))
    rfcs.append(('RFC 9114', rows))
    rows = []
    for i, e in enumerate(qp):
        st = qp_rows.get(i) or by_prefix(qp_default, e['sec'])
        assert st, (i, e['sec'])
        rows.append((e, st))
    rfcs.append(('RFC 9204', rows))

    def bucket(st):
        if st == F: return '已形式化'
        if st.startswith('有意近似'): return '有意近似'
        if st.startswith('待做') or st.startswith('生成侧'): return '待做'
        if st == LIM: return '实现上限'
        return '范围外'
    order = ['已形式化', '有意近似', '待做', '实现上限', '范围外']
    o = []
    o.append('# HTTP/3 条款基线（H3-S0）\n')
    o.append('本表逐条列出 RFC 9114 与 RFC 9204 中带 BCP 14 关键词的句子，并标注当前状态。'
             '「100%」的分母是除「范围外」与「实现上限」之外的全部条目，与 '
             '`docs/rfc-requirements.md`、`docs/h2-requirements.md` 的算法一致。\n')
    o.append('条目由 `scripts/rfc-reqs/extract-html.py` 从 quicwg/base-drafts 仓库 gh-pages 分支上的'
             '已发布 HTML（`rfc9114.html`、`rfc9204.html`；2026-12-13 读取）抽取，'
             '状态由 `scripts/rfc-reqs/classify-h3.py` 给出。'
             'RFC 9114 与 RFC 9204 的 xml2rfc 源文件在本环境能访问的主机上已不存在'
             '（发布后 quicwg/base-drafts 删掉了草案源），所以这一条线读的是渲染后的 HTML，'
             '关键词由 `<span class="bcp14">` 标出。\n')
    o.append('两条约定决定了分母：\n')
    o.append('- **同时约束接收方与发送方的句子，要两边都形式化才算完成**，所以即使接收那一半'
             '已经证明，这类条目仍记在发送方阶段 H3-S8。\n')
    o.append('- **「有意近似（永久）」是这个模型陈述不了的条款**：它说的是 QUIC 的动作、部署事实、'
             'RFC 没有给出的时间窗口或信号，任何关于模型的定理都表达不了。它们留在分母里，'
             '所以百分比到不了 100%，理由逐条写在状态列。\n')
    o.append('- **「范围外」只给那些既不能移动报文边界、也不改变接收方接受集的条款**：'
             '端点发现、ALPN 与版本协商、连接复用、连接关闭策略、运维限制，'
             '以及 QUIC 传输层自己负责的部分（空闲超时、0-RTT 重放）——'
             '本开发信任 QUIC，见 `docs/h2-h3-design.md` §1。\n')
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
