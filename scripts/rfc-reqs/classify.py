"""Builds docs/rfc-requirements.md from the requirement lists that
extract.py pulls out of the RFC 9110/9111/9112 XML sources.

RFC 9112 rows are classified one by one.  RFC 9110 and 9111 rows are
classified by section in S0; each stage refines the rows it touches."""
import json, sys, collections

F = '已形式化'
G0 = '生成侧（由严格文法体现）'
def A(s): return f'有意近似（{s} 收紧）'
def AP(s): return f'有意近似（{s}）'
def T(s): return f'待做（{s}）'
def GS(s): return f'生成侧（{s} 发送方模型）'
LIM = '实现上限（有意过度近似：Allowed 对任意输入允许 413/414/431，Profile 无上限字段）'
def X(r): return f'范围外：{r}'
REG = X('注册表与编辑性条款')

# RFC 9112, by row index of extract.py's output.
m_rows = {
 0: REG, 1: F, 2: F, 3: G0, 4: F, 5: GS('S4'), 6: GS('S4'), 7: F, 8: G0, 9: F, 10: F,
 11: T('S4'), 12: GS('S4'), 13: GS('S4'), 14: F, 15: LIM, 16: LIM, 17: LIM, 18: F, 19: F,
 20: GS('S4'), 21: GS('S4'), 22: GS('S4'), 23: F, 24: G0, 25: G0, 26: G0, 27: GS('S4'),
 28: T('S4'), 29: T('S4'), 30: F, 31: F, 32: F, 33: F, 34: T('S4'), 35: X('服务器从连接上下文推断 authority 属于部署配置'),
 36: F, 37: F, 38: F, 39: G0, 40: F, 41: T('S4'), 42: G0, 43: F,
 44: T('S4'), 45: F, 46: F, 47: GS('S4'), 48: GS('S4'), 49: GS('S4'), 50: T('S4'),
 51: F, 52: GS('S4'), 53: GS('S4'), 54: F, 55: GS('S4'), 56: GS('S4'), 57: F, 58: T('S3'),
 59: F, 60: G0, 61: F, 62: T('S4'), 63: F, 64: F, 65: F, 66: T('S4'), 67: F,
 68: F, 69: GS('S4'), 70: F, 71: GS('S4'), 72: GS('S4'), 73: GS('S4'), 74: T('S3'),
 75: T('S3'), 76: F, 77: F, 78: F, 79: F, 80: F, 81: T('S4'), 82: T('S4'), 83: T('S4'), 84: F,
 85: REG, 86: REG, 87: REG, 88: REG, 89: T('S3'), 90: T('S3'), 91: T('S3'),
 132: X('message/http 媒体类型只在报文被当作内容封装时适用，不涉及连接上的分帧'),
 # S4c: proxy Host rewrite (Proxy.v).
 28: F, 29: F,
 # S4b: the response serializer and forwarding (RSer.v).
 41: F, 44: F, 49: F, 52: F, 53: F, 56: F, 66: F, 69: F,
 # S4a: the request serializer and forwarding (H1Ser.v).
 5: F,
 6: F,
 11: F,
 20: F,
 27: F,
 47: F,
 50: F,
 55: F,
 62: F,
 71: F,
 72: F,
 73: F,
 81: F,
 82: F,
 83: F,
 # S3a: connections (response streams, close).
 58: F,
 74: F,
 75: F,
 89: GS('S4'),
 90: GS('S4'),
 91: GS('S4'),
 93: F,
 94: F,
 95: F,
 96: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 97: GS('S4'),
 98: GS('S4'),
 99: GS('S4'),
 100: F,
 101: F,
 102: T('S4'),
 103: GS('S4'),
 104: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 105: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 106: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 107: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 108: T('S4'),
 109: T('S4'),
 110: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 111: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 112: F,
 113: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 114: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 115: X('连接管理策略（超时、重试、并行处理），不改变报文边界'),
 116: GS('S4'),
 117: GS('S4'),
 118: F,
 119: GS('S4'),
 120: F,
 121: GS('S4'),
 122: F,
 123: F,
 124: X('TLS 层的关闭流程'),
 125: X('TLS 层的关闭流程'),
 126: X('TLS 层的关闭流程'),
 127: X('TLS 层的关闭流程'),
 128: X('TLS 层的关闭流程'),
 129: X('TLS 层的关闭流程'),
 130: X('TLS 层的关闭流程'),
 131: X('TLS 层的关闭流程'),
 22: F,  # Client206.host_field
 # S4d: the client sender model (Client.v); later keys win.
 12: X('协议降级的触发条件属于部署选择'), 13: X('协议降级的触发条件属于部署选择'),
 21: F, 48: F, 89: F, 90: F, 91: F, 99: F, 103: F, 117: F,
 # S4e: last hop and close agreement (LastHop.v, RSer.rser_roundtrip, Client.pipeline_roundtrip).
 34: F, 102: F, 97: F, 98: F, 116: F, 119: F, 121: F,
 92: X('超时与取消时是否先回错误属于实现策略，不改变报文边界'),
 108: X('中间方的转发调度策略'), 109: X('中间方的重试策略'),
 # Validation audit: sender persistence rules and request-target form
 # selection were claimed above without a definition that carries them.
 97: T('S4 发送方'), 98: T('S4 发送方'), 116: T('S4 发送方'), 119: T('S4 发送方'),
 121: T('S4 发送方'), 122: T('S4 发送方'), 123: T('S4 发送方'), 99: T('S4 发送方'),
 24: T('S4 发送方'), 26: T('S4 发送方'),
 # SenderRules.v: client_prep, client_may_send, serve, request_target.
 97: F, 98: F, 99: F, 116: F, 119: F, 121: F, 122: F, 123: F, 24: F, 26: F,
}
# Audit 3 (validation/results/requirements-audit-3.md): rows the second
# audit left PARTIAL or NOT CAPTURED that are still open, or misclassified.
m_rows.update({
 44: T('S4 代理向下游回 502'), 66: T('S4 代理向下游回 502'),
 117: T('S4 客户端读完最终响应后关闭'),
 90: X('TE 的 q 值排序：模型里的服务器从不施加传输编码，排序没有作用'),
})

def m_default(sec):
    top = sec.split('.')[0]
    if top in ('8', '9'): return T('S3')
    return None

# RFC 9110, by section prefix (longest match wins).
s_map = {
 '2.2': REG, '2.3': LIM, '2.4': F, '3.3': T('S3'), '3.8': T('S4b'),
 '4.1': T('S1'), '4.2.1': T('S1'), '4.2.2': T('S1'), '4.2.3': T('S4b'), '4.2.4': T('S1'),
 '4.3': X('源的信任与 TLS 证书校验，不属于报文语法、分帧或连接行为'),
 '5.1': F, '5.3': T('S4'), '5.4': LIM, '5.5': T('S1'), '5.6.1': F, '5.6.3': F, '5.6.4': F,
 '5.6.7': T('S4b'),
 '6': F, '6.2': T('S2'), '6.5': T('S4'), '6.6.1': T('S4b'), '6.6.2': T('S4'),
 '7.1': T('S1'), '7.2': F, '7.4': X('421 只是路由层的拒绝方式，不改变分帧'), '7.5': T('S3'),
 '7.6': T('S4'), '7.6.1': T('S3'), '7.6.2': T('S4'), '7.6.3': T('S4'), '7.7': T('S4'), '7.8': T('S3'),
 '8': X('内容元数据（类型、编码、语言、位置），不影响报文边界与缓存键之外的行为'),
 '8.6': F, '8.8': T('S4b'),
 '9.1': T('S1'), '9.2': T('S3'), '9.3.1': T('S1'), '9.3.2': T('S2'),
 '9.3.3': X('方法的应用语义'), '9.3.4': X('方法的应用语义'), '9.3.5': X('方法的应用语义'),
 '9.3.6': T('S3'), '9.3.7': T('S1'), '9.3.8': T('S4'),
 '10.1.1': T('S3'), '10.1.2': X('信息性请求字段'), '10.1.3': X('信息性请求字段'),
 '10.1.4': T('S3'), '10.1.5': X('信息性请求字段'), '10.2': X('信息性响应字段'),
 '11': X('认证：按计划不做'), '12': X('内容协商：按计划不做'), '12.5.5': T('S4b'),
 '13': T('S4b'), '14': T('S4b'),
 '15': T('S2'), '15.2': T('S2'), '15.2.2': T('S3'), '15.3.1': X('状态码的应用语义'),
 '15.3.6': T('S2'), '15.3.7': T('S4b'), '15.4': X('重定向的用户代理语义'), '15.4.5': T('S2'),
 '15.5': X('状态码的应用语义'), '15.5.9': T('S3'), '15.5.12': T('S1'), '15.5.14': LIM,
 '15.5.17': T('S4b'), '15.5.22': T('S3'), '15.6': X('状态码的应用语义'), '15.6.6': T('S1'),
 '16': REG,
}
# RFC 9110 rows refined row by row, by row index (wins over s_map).
s_rows = {
 # S1a: §5.5 field values (OWS excluded, obs-text opaque, NUL/CR replaced
 # by SP or rejected, other CTLs retained or rejected).
 37: F, 38: REG, 39: F, 40: F, 41: F,
 # S1c: request target (§4.1, §4.2, §7.1) and methods (§9.1, §9.3).
 10: LIM, 11: G0, 12: F, 13: G0, 14: F,
 15: X('TLS 安全通道的建立不属于报文语法、分帧或连接行为'),
 18: G0, 19: F, 77: F,
 156: X('方法的应用语义'), 157: X('方法的应用语义'), 158: X('方法的应用语义'),
 159: X('方法的应用语义'), 165: X('方法的应用语义'), 166: X('方法的应用语义'),
 167: T('S4b'), 194: X('方法的应用语义'), 195: X('方法的应用语义'), 196: T('S4'),
 197: X('内容元数据'), 385: X('客户端重试策略'), 395: X('状态码的应用语义'),
 # S2a: responses (version, status classes, HEAD).
 64: F, 321: F, 322: F,
 169: X('HEAD 响应头字段的应用语义'), 170: X('HEAD 响应头字段的应用语义'),
 171: X('方法的应用语义'), 172: X('方法的应用语义'), 173: T('S4b'),
 # S2c: interim responses; sender-side rules go to the S4 sender model.
 324: F, 325: F, 59: GS('S4'), 60: GS('S4'), 61: GS('S4'), 62: GS('S4'), 63: GS('S4'),
 168: GS('S4'), 323: GS('S4'), 326: T('S4'), 329: GS('S4'),
 8: X('连接与用户身份的关系属于应用语义'), 193: F, 192: GS('S4'), 383: X('客户端重试策略'),
 # S3b: CONNECT port; Expect/Upgrade/Connection need the S4 server and intermediary model.
 82: T('S4'),
 85: T('S4'),
 86: T('S4'),
 87: T('S4'),
 88: T('S4'),
 110: T('S4'),
 111: T('S4'),
 112: T('S4'),
 113: T('S4'),
 114: T('S4'),
 115: T('S4'),
 116: T('S4'),
 117: T('S4'),
 118: T('S4'),
 119: T('S4'),
 120: T('S4'),
 121: T('S4'),
 160: X('客户端重试与界面策略'),
 161: X('客户端重试与界面策略'),
 162: X('客户端重试与界面策略'),
 163: X('客户端重试与界面策略'),
 164: X('客户端重试与界面策略'),
 187: G0,
 188: F,
 189: X('是否实现 CONNECT 属于部署选择'),
 190: T('S4'),
 191: X('代理的端口策略属于部署配置'),
 202: T('S4'),
 203: T('S4'),
 204: T('S4'),
 205: T('S4'),
 206: T('S4'),
 207: T('S4'),
 208: T('S4'),
 209: T('S4'),
 210: T('S4'),
 211: T('S4'),
 212: T('S4'),
 213: T('S4'),
 214: T('S4'),
 215: T('S4'),
 225: T('S4'),
 327: T('S4'),
 391: T('S4'),

 # Later stages (later keys win over the S3b defaults above).
 # S4c: what a server sends back (Server.v).
 111: F, 113: F, 114: F, 115: F, 116: F, 117: F, 119: F, 120: F, 121: F,
 208: F, 210: F, 323: F, 327: F, 329: F,
 # S4c: Max-Forwards (Proxy.v).
 89: F, 90: F, 91: F, 92: F, 196: F,
 # S4b: the response serializer and forwarding (RSer.v).
 62: F, 63: F, 94: F, 168: F, 192: F,
 # S4a: forwarding (H1Ser.v).
 60: F, 66: F, 83: F, 86: F, 87: F, 93: F, 95: F,
 # S4d: client sender model, end-to-end forwarding (Client.v).
 225: F, 201: F, 203: F, 32: F, 104: F, 105: F, 106: F, 107: F, 108: F, 109: F,
 110: F, 112: F, 391: F, 326: F, 59: F, 61: F, 65: F, 67: F, 69: F, 76: F, 31: F, 34: F,
 97: F, 98: F, 101: F, 102: F, 103: F, 202: F, 212: F,
 68: X('字段定义规则，约束的是字段规范的作者'), 82: X('客户端发送请求的时机'),
 84: X('环路保护属于部署配置'), 96: X('Via 的接收端解释'),
 99: X('防火墙部署策略'), 100: X('防火墙部署策略'), 118: X('协议切换的应用语义'),
 198: X('TRACE 回显内容属于应用语义'), 199: X('客户端数据的敏感性'), 200: X('TRACE 回显内容属于应用语义'),
 204: X('Expect 的等待时机与重试策略，不改变报文边界'), 205: X('Expect 的等待时机与重试策略，不改变报文边界'),
 206: X('Expect 的等待时机与重试策略，不改变报文边界'), 207: X('Expect 的等待时机与重试策略，不改变报文边界'),
 209: X('Expect 的等待时机与重试策略，不改变报文边界'), 211: X('Expect 的等待时机与重试策略，不改变报文边界'),
 213: X('Expect 的等待时机与重试策略，不改变报文边界'), 215: X('Expect 的等待时机与重试策略，不改变报文边界'),
 # S4b-1: dates and preconditions (Conditional.v).
 54: F, 57: F, 258: F, 259: F, 260: F, 261: F, 262: F, 263: F, 264: F, 265: F, 267: F, 268: F, 269: F, 270: F, 271: F, 272: F, 273: F, 274: F, 275: F, 276: F, 277: F, 278: F, 279: F, 280: F, 281: F, 282: F, 283: F, 284: F, 286: F, 290: F, 291: F, 292: F, 293: F, 294: F, 295: F, 296: F, 297: F,
 # S4b-2: range requests (Range.v).
 298: F, 299: F, 300: F, 301: F, 302: F, 303: F, 304: F, 306: F, 308: F, 309: F, 310: F, 317: F, 319: F, 388: F, 339: F, 341: F, 343: F,
 311: X('客户端对 Accept-Ranges 的推断'),
 362: T('S4b'), 363: T('S4b'), 364: T('S4b'),
 # S4b-4 (Origin.v; caching rows via Cache.v / CacheMore.v)
 9: F, 55: F, 56: F, 71: F, 72: F, 73: F, 74: F, 75: F, 148: F, 150: F, 151: F, 152: F, 153: F,
 154: F, 155: F, 167: F, 173: F, 255: F, 256: F, 266: F, 285: F, 287: F, 288: F, 289: F, 312: F,
 313: F, 314: F, 316: F, 318: F, 320: F, 331: F, 332: F, 333: F, 334: F, 335: F, 336: F, 337: F,
 338: F, 340: F, 362: F, 363: F,
 70: X('时钟精度'), 147: X('资源何时变化属于应用语义'), 149: X('取值时机属于实现'),
 257: X('源服务器的缓存策略'),
 # S4 leftovers and client range generation (Sender.v)
 16: F, 33: F, 85: F, 88: F, 190: F, 214: F, 305: F, 307: F, 315: F, 342: F, 364: F,
 17: X('服务器如何命名资源'),
 # Client206.v
 330: F, 344: F, 345: F, 346: F, 347: F, 348: F,
 # Validation audit.
 6: X('一般性的一致性声明，不能单独检查'),
 61: X('协议降级的触发条件属于部署选择'),
 42: T('S4 发送方'), 52: T('S4 发送方'), 53: T('S4 发送方'), 79: T('S4 发送方'), 134: T('S4 发送方'),
 # Via names the received version (H1Ser.via_value); an invalid
 # Content-Length is not forwarded (RSer.cl_fwd_ok); Upgrade needs the
 # connection option (ClientReq.client_ok).
 93: F, 94: F, 119: F, 135: F, 136: F, 142: F,
 # SenderRules.v: join_list, quote_string/quote_comment, host_first, ua_cl.
 42: F, 52: F, 53: F, 79: F, 134: F,
 # Audit 3 (validation/results/requirements-audit-3.md).
 # Closed: cache vs tunnel (AuditFixes.tunnel_not_stored); 416 carries
 # Content-Range (AuditFixes.range_416_content_range); If-Range checked on
 # the message (ClientReq.if_range_ok); empty list elements (H1Ser.sender_lists_ok).
 9: F, 319: F, 388: F, 285: F, 288: F, 42: F,
 # A permission the functional model does not take (a fixed, permitted choice).
 104: AP('代理不补全主机名'), 154: AP('发送方不写 trailer'), 313: AP('发送方不写 trailer'),
 303: AP('代理原样转发 Range'), 304: AP('无效 Range 一律忽略'),
 339: AP('服务器不合并范围'), 341: AP('单个范围不用 multipart'),
 47: AP('只把 SP 串视为等价'), 97: AP('Via 原样保留'), 98: AP('Via 原样保留'), 101: AP('Via 原样保留'),
 # Misclassified.
 108: X('内容变换'), 262: X('方法的应用语义'), 282: X('方法的应用语义'),
 # Still open.
 148: T('S4 源服务器发送 Last-Modified'), 155: T('S4 源服务器发送 ETag'),
 289: T('S4 If-Range 日期须是强验证器'), 330: T('S4b 客户端按 Content-Type 读 multipart'),
 344: T('S4b 客户端按 Content-Type 读 multipart'), 45: T('S4 列表与参数内的 OWS'),
 113: T('S4 Upgrade 的层次顺序'), 135: T('S4 HEAD 的 Content-Length 取值'),
 136: T('S4 304 的 Content-Length 取值'), 326: T('S4 代理转发 1xx'),
}

def by_prefix(mp, sec):
    best = None
    for k in mp:
        if sec == k or sec.startswith(k + '.'):
            if best is None or len(k) > len(best): best = k
    return mp[best] if best else None

def c_status(sec):
    return REG if sec.startswith('1.1') else T('S4b')

# RFC 9111 rows, S4b-3 (Cache.v).
c_rows = {i: F for i in [0, 2, 4, 5, 11, 16, 22, 23, 24, 25, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39,
                         40, 53, 56, 57, 58, 59, 60, 61, 67, 69, 70, 72, 73, 74, 77, 80, 83, 84,
                         87, 88, 89, 91, 93, 94, 95]}
c_rows.update({78: F, 85: F, 31: F,  # k_qualified, k_date_ci
               3: REG, 63: REG, 92: REG,
               6: X('实现选择：何时删除字段'), 7: X('实现选择：何时删除字段'),
               8: X('代理身份与缓存键'), 9: X('trailer 的存储表示'), 10: X('trailer 的存储表示'),
               12: X('实现选择：省略更新的字段'), 13: X('实现选择：省略更新的字段'),
               29: X('偏好排序的实现选择'), 68: X('存储介质'), 81: X('存储介质'),
               82: X('内容变换')})
# S4b-3b (CacheMore.v).
for i in [14, 15, 16, 18, 19, 26, 30, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
          62, 64, 65, 66, 71, 75, 79, 86, 90, 96]:
    c_rows[i] = F
c_rows.update({17: F, 20: F, 21: F, 76: F})  # 76: k_mu  # 17/20/21: Client206.combine, combined_fields
# Audit 3 (validation/results/requirements-audit-3.md).
c_rows.update({0: F,  # AuditFixes.tunnel_not_stored
               32: X('时钟精度'),
               38: AP('corrected_initial_age 固定取两者的较大值'),
               30: T('S4b 选择存储响应时优先有效 Vary'),
               41: T('S4b 同时验证多份存储响应'),
               48: T('S4b 存储响应的完整性标记'),
               50: T('S4b 验证请求得到完整响应时用它回答'),
               75: T('S4 源服务器 must-understand 时带 no-store'),
               96: T('S4b 无时钟源服务器的 Expires 例外')})

def load(p): return json.load(open(p))

def main(mjson, sjson, cjson, out):
    rfcs = []
    m = load(mjson)
    rows = []
    for i, e in enumerate(m):
        st = m_rows.get(i) or m_default(e['sec'])
        assert st, (i, e['sec'])
        rows.append((e, st))
    rfcs.append(('RFC 9112', rows))
    rows = []
    for i, e in enumerate(load(sjson)):
        st = s_rows.get(i) or by_prefix(s_map, e['sec']); assert st, e['sec']; rows.append((e, st))
    rfcs.append(('RFC 9110', rows))
    rows = [(e, c_rows.get(i) or c_status(e['sec'])) for i, e in enumerate(load(cjson))]
    rfcs.append(('RFC 9111', rows))

    def bucket(st):
        if st == F: return '已形式化'
        if st.startswith('生成侧（由'): return '已形式化（生成侧）'
        if st.startswith('有意近似'): return '有意近似'
        if st.startswith('待做') or st.startswith('生成侧（S'): return '待做'
        if st == LIM: return '实现上限'
        return '范围外'
    order = ['已形式化', '已形式化（生成侧）', '有意近似', '待做', '实现上限', '范围外']
    o = []
    o.append('# RFC 条款基线（S0）\n')
    o.append('本表逐条列出 RFC 9112、RFC 9110、RFC 9111 中带 BCP 14 关键词的句子，并标注当前状态。'
             '「100%」的分母是除「范围外」之外的全部条目：它们都变成「已形式化」时，HTTP/1.1 语义即补全。\n')
    o.append('条目由 `scripts/rfc-reqs/extract.py` 从 httpwg/http-core 仓库的 XML 源文件抽取，'
             '状态由 `scripts/rfc-reqs/classify.py` 给出。RFC 9112 逐条分类；RFC 9110、9111 在 S0 按小节分类，'
             '每个阶段开始时细化它涉及的条目。「实现上限」是实现自定的长度、大小上限：H1 的 Profile 没有上限字段，`Spec.Allowed` 的拒绝分支对任意输入都允许 413、414、431（`Ambiguity.allowed_reject_not_complete`，traceability 近似 8），所以这些条款是有意过度近似，不是精确建模；依赖它们的结论只在接受分支上成立。不进分母。\n')
    o.append('## 汇总\n')
    o.append('| RFC | ' + ' | '.join(order) + ' | 合计 |')
    o.append('| --- |' + ' --- |' * (len(order) + 1))
    tot = collections.Counter()
    for name, rows in rfcs:
        c = collections.Counter(bucket(st) for _, st in rows); tot += c
        o.append(f'| {name} | ' + ' | '.join(str(c[k]) for k in order) + f' | {len(rows)} |')
    o.append('| 合计 | ' + ' | '.join(str(tot[k]) for k in order) + f' | {sum(tot.values())} |')
    inscope = sum(tot[k] for k in order if k not in ('范围外', '实现上限'))
    done = tot['已形式化'] + tot['已形式化（生成侧）']
    o.append(f'\n范围内（不含范围外与实现上限）共 {inscope} 条，已形式化 {done} 条，约 {round(100*done/inscope)}%。\n')
    o.append('## 按阶段的待做条目\n')
    st_c = collections.Counter()
    for _, rows in rfcs:
        for _, st in rows:
            for s in ('S1', 'S2', 'S3', 'S4b', 'S4'):
                if f'（{s}' in st and not st.startswith('有意近似（') or st.startswith(f'有意近似（{s} '):
                    st_c[s] += 1; break
    o.append('| 阶段 | 条目数 |\n| --- | --- |')
    for s in ('S1', 'S2', 'S3', 'S4', 'S4b'): o.append(f'| {s} | {st_c[s]} |')
    for name, rows in rfcs:
        o.append(f'\n## {name}\n')
        o.append('| # | § | 关键词 | 状态 | 原文 |\n| --- | --- | --- | --- | --- |')
        for i, (e, st) in enumerate(rows):
            t = e['text'].replace('|', '\\|')
            o.append(f"| {i} | {e['sec']} | {e['kw']} | {st} | {t} |")
    open(out, 'w').write('\n'.join(o) + '\n')

if __name__ == '__main__':
    main(*sys.argv[1:])
