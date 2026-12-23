"""The per-unit decisions of the first coding; the reasons are in notes.md."""
import copy

def fact(b, id, report, about, statement, quote, system=None, ground="DECLARED", certainty="DIRECT", quantifier="SOME_RUN", asserts=True, note=None):
    r = b["raw"]
    loc = next(x["locator"] for x in r["reports"] if x["id"] == report)
    f = {"id": id, "report": report, "about": about, "asserts": asserts, "quantifier": quantifier, "system": system, "execution": None,
         "statement": statement, "quote": quote, "locator": loc, "derived_from": [], "rule": None, "restates": [], "mixed": False,
         "certainty": certainty, "ground": ground, "note": note}
    old = [i for i, x in enumerate(r["facts"]) if x["id"] == id]
    if old:
        r["facts"][old[0]] = f
    else:
        r["facts"].append(f)
    return id

def change(b, id, **kw):
    f = next(x for x in b["raw"]["facts"] if x["id"] == id)
    f.update(kw)

def excerpt_to_fact(b, xid, fid, report, system=None, statement=None):
    r = b["raw"]
    x = next(e for e in r["excerpts"] if e["id"] == xid)
    r["excerpts"].remove(x)
    fact(b, fid, report, x["about"], statement or x["says"], x["quote"], system, x["ground"], x["certainty"])
    return fid

def scope(u, ground, cause, settings, evidence, cause_why, reason=None):
    u["scope"].update(ground=ground, cause=cause, settings=settings, evidence=evidence, cause_why=cause_why, fixed_at="2026-12-23", limits=[])
    if reason:
        u["scope"]["reason"] = reason


def eu08(u, b):
    # Klein 2020, Variant 2: what the author noticed of Abyss, and the example that assumes its set-up
    fact(b, "FCT-231", "RPT-15", "READING", "读方（Abyss）收到内容短于 Content-Length 的请求时，等待 30 秒，然后处理该请求",
         "I noticed that when Abyss gets an HTTP request with a body whose length is less than the Content-Length value, it waits 30 seconds, then attempts to fulfill the request.",
         "SYS-klein-web", ground="OBSERVED")
    fact(b, "FCT-232", "RPT-15", "READING", "剩余内容最终到达时，读方读取并静默丢弃",
         "It ignores the remaining body of the request (that is, it reads it and silently discards it) when it is finally sent.",
         "SYS-klein-web", ground="OBSERVED")
    fact(b, "FCT-08k0", "RPT-15", "OTHER", "随后的例子以一个假定的部署为前提：Squid 作缓存反向代理位于 Abyss 之前",
         "This is how it looks with the cache poisoning example, assuming Squid acts as a caching reverse proxy in front of Abyss web server", "SYS-squid-abyss")
    fact(b, "FCT-08k1", "RPT-15", "TAKEN_ACROSS", "在假定的部署中，后一个请求的前 33 字节被读方作为剩余内容消耗，其余 39 字节被解释为第二个请求",
         "The first 33 bytes will be silently consumed by Abyss and the latter 39 bytes (GET /b.html) will be interpreted as the second request.", "SYS-squid-abyss",
         note="将来时，前提是 FCT-08k0 的假定部署；来源没有报告这次执行")
    # Kettle 2022: what was tried and what is only an outcome
    fact(b, "FCT-08a1", "RPT-12", "CONSEQUENCE", "作者提高工具的超时后发现同一技术对 Apache 也有效",
         "I bumped Turbo Intruder's request timeout and discovered that the same technique works on Apache.", "SYS-apache", ground="OBSERVED")
    fact(b, "FCT-08s1", "RPT-13", "CONSEQUENCE", "Apache 位于 ALB 之后时，持续的攻击在 66 小时后成功",
         "In the end, to prove the concept, I banked on pure chance and launched a slow but sustained attack using Turbo Intruder. This was ultimately successful after 66 hours.",
         "SYS-apache", ground="OBSERVED", note="Matching timeouts 是 Server-side 一节下的小节")
    excerpt_to_fact(b, "X-08a", "FCT-08m1", "RPT-14", "SYS-apache", "作者对一个默认配置、带一条重定向规则的独立 Apache 网站实际做成了攻击；只说攻击成功")
    excerpt_to_fact(b, "X-08b", "FCT-08v1", "RPT-11", "SYS-varnish", "操作说明：先发头部、承诺内容后等待，收到响应后再发内容，内容会被解释为新请求")
    u["background"] = ["FCT-074", "FCT-075", "FCT-078", "FCT-231", "FCT-232", "FCT-08k0", "FCT-08k1", "FCT-08v1"]
    for e in u["encoding"]:
        if e["id"] == "discards":
            e["why"] = e["complete"]["ref"] = "先丢弃剩余内容，再读下一条；Klein 2020 变体 2 观察到的 Abyss 对单个请求就是这样（FCT-231、FCT-232）"
    q = u["conclusions"]["Q-CROSS"]
    ev = ["FCT-073c", "FCT-08v1", "FCT-08a1", "FCT-08s1", "FCT-08m1", "FCT-08k1"]
    q["existence"].update(evidence=ev, why="Varnish 一节只断言具名组件「会」把后半个请求解释为新请求（FCT-073c、FCT-08v1），配图是示意。Apache 有实际做成的攻击（FCT-08a1、FCT-08s1、FCT-08m1），但来源只说技术有效、攻击成功，没有说读方取走了什么。Klein 2020 的例子说了读方取走什么（FCT-08k1），但前提是假定的部署（FCT-08k0）。三处都不满足 RQ-26")
    q["reason"] = {"reason": "NOT_READ", "also": ["SRC_HYPOTHETICAL", "SEM_TERM"], "evidence": ev, "rule": "eb-method/1.1：Kettle 2022 只读了相关章节",
                   "why": "报告该现象的位置都在可读范围内，Klein 2020 读了全文；读到的内容只有断言、示意、假定部署下的例子与攻击成功一类后果。Kettle 2022 只读了相关章节，按 eb-method/1.1 的规则主要原因写 NOT_READ，不断定全文没有实际执行的记录"}
    q["was"]["why"] = "来源只断言具名组件会这样，没有报告实际发生；由肯定改为未决（第二轮）。本轮读了 Klein 2020 全文与 Kettle 2022 的相关章节，没有找到可以恢复的实际执行"
    e = u["conclusions"]["Q-END"]
    e["existence"]["evidence"] = ["FCT-073a", "FCT-08k1"]
    e["existence"]["why"] = "Varnish 超时放弃，只读了半个请求（FCT-073a）；放弃的位置不当作它认为的结束。Klein 2020 的例子里 Abyss 读完了它认为的内容才开始下一条，但那是假定部署下的将来时（FCT-08k1）"
    e["reason"] = {"reason": "CON_ABANDONED", "also": ["SRC_HYPOTHETICAL"], "evidence": ["FCT-073a", "FCT-08k1"], "rule": "OQ-12",
                   "why": "具名组件的读取是中途放弃；另一处说读方完成了读取的，只是假定部署下的例子"}
    u["coverage"]["why"] = "没有列全。反例只需一个，并且来源确有这样的读方（FCT-231、FCT-232）；中途放弃的读取在 D1 的记录中只能写成一条较短的报文"
    scope(u, "IN_SCOPE", "UNDETERMINED", ["SINGLE_VERSION", "COMPOSITION"], ["FCT-073a", "FCT-073b", "FCT-075"],
          "来源只说读方只读了半个请求仍保留连接（FCT-073a、FCT-073b），没有说这是否偏离规范；可读范围内没有关于规范的陈述，不由编码者补上")


EDITS = {"PH-08": eu08}

def edit(ph, u, b, F, B):
    if ph in EDITS:
        EDITS[ph](u, b)


def unread_was(c, why):
    """An earlier decision whose basis cannot be read is not carried as a revision (a revision keeps its basis); notes.md and the report list it."""
    c["was"] = None


def eu39(u, b):
    change(b, "FCT-098c", statement="上游连接死锁；来源随后列出的响应是 504 Gateway Timeout")
    for q in ("Q-CROSS", "Q-END"):
        c = u["conclusions"][q]
        unread_was(c, "第二轮的肯定结论依据 Kettle 2021 的 Tunnel Vision 一节（EVAL 摘录）；本轮该来源被安全检查拦下，没有读")
        c.update(value="UNDETERMINED", basis=[], conditions=[])
        c["existence"] = {"scope": "TESTED_SYSTEM", "execution": "OBSERVED", "decision": "EXPECTED", "condition": None,
                          "evidence": ["FCT-098a", "FCT-098b", "FCT-098c"], "result": "UNDETERMINED",
                          "why": "可读范围内唯一的执行（Kettle 2025，一个具体网站）是读方按 HEAD 响应的长度等待更多数据，死锁后得到 504；没有取走跨界或在别处结束的报文"}
        c["reason"] = {"reason": "NOT_READ", "also": ["CON_EXPECTED"], "evidence": ["FCT-098b", "FCT-098c"], "rule": "eb-method/1.1：Kettle 2021 没有读",
                       "why": "报告该现象的 Kettle 2021 被安全检查拦下，不推断它有没有相应陈述。读到的 Kettle 2025 一节只有预期长度的分歧：读方要读的数据没有到达，什么也没有取走"}
    u["conclusions"]["Q-CROSS"]["existence"] = None       # the one execution read took nothing: no evidence of a crossing either way
    for q in ("Q-CROSS", "Q-END"):                         # SUF-39c, SUF-39e withdrawn: nothing determined to be sufficient for (notes.md)
        u["conclusions"][q]["sufficiency"] = None
    u["coverage"]["why"] = "没有列全：前提 FCT-098a 只说服务器忘了 HEAD 响应没有内容，没有说连接上有没有后续字节。反例是没有后续字节的情形，Kettle 2025 的执行就是这样"
    scope(u, "IN_SCOPE", "DEVIATION", ["SINGLE_VERSION"], ["FCT-098a"],
          "来源直接说 Expect 使服务器忘了 HEAD 响应没有内容（FCT-098a），即读方没有按规范处理 HEAD 响应")


def eu02(u, b):
    for q in ("Q-CROSS", "Q-END"):
        c = u["conclusions"][q]
        c["term"] = None
        c["reason"] = {"reason": "NOT_READ", "also": ["SEM_TERM", "CON_EXPECTED"], "evidence": ["FCT-161", "FCT-162", "FCT-163", "FCT-202", "FCT-203"],
                       "rule": "eb-method/1.1：Kettle 2019、Watchfire 2005 没有读，Hindawi 2022 没有取得",
                       "why": "可读范围（T-Reqs 第 5.2.2、5.2.3 节，Garden 第 6.4 节）只说各方对 chunked 的理解不同，没有一次执行说读方取走了什么。报告该现象的另外三个来源没有读或没有取得，不推断它们有没有相应陈述。第二轮引用的术语定义出自没有读的来源，本轮不用"}
    scope(u, "IN_SCOPE", "DEVIATION", ["SINGLE_VERSION"], ["FCT-161", "FCT-162", "FCT-203"],
          "来源直接说具名组件不支持或忽略 chunked（FCT-161、FCT-162），或把等价的写法当作不同的编码（FCT-203）")


EDITS.update({"PH-39": eu39, "PH-02": eu02})


def system(b, id, as_stated, reports):
    r = b["raw"]
    if not any(s["id"] == id for s in r["systems"]):
        r["systems"].append({"id": id, "as_stated": as_stated, "reports": reports})
    return id


def eu06(u, b):
    iis = system(b, "SYS-iis", "Kettle 2025 测试的目标网站：IIS 后端与其前端", ["RPT-27"])
    excerpt_to_fact(b, "X-06a", "FCT-06x1", "RPT-27", iis, "在该网站上请求 /con 时，IIS 不等内容到达就响应，并保持连接")
    excerpt_to_fact(b, "X-06b", "FCT-06x2", "RPT-27", iis, "结果是第二个请求得到 400；来源随后列出用户一侧与后端连接上的报文")
    change(b, "FCT-095a", system=iis)
    change(b, "FCT-095b", system=iis, restates=["FCT-095a"])
    f = next(x for x in b["raw"]["facts"] if x["id"] == "FCT-U06")
    f["statement"] = "读方提前响应之后，写方是否在同一连接上送出后续的请求"
    u["premises"] = ["FCT-091", "FCT-092a", "FCT-092b", "FCT-06x1"]
    u["background"] = ["FCT-093", "FCT-094", "FCT-096", "FCT-101", "FCT-233", "FCT-234", "FCT-06x2"]
    hold = lambda more: {"FCT-091": True, "FCT-092a": True, "FCT-092b": True, "FCT-06x1": True, "FCT-U06": more}
    u["encoding"] = [
        {"id": "early", "why": "提前响应并保持连接，写方随后送出下一个请求，读方把它的开头当作第一个请求的内容",
         "holds": hold(True), "runs": [{"id": "run-1", "w": [[0, 5], [5, 20]], "r": [[0, 10]], "assoc": []}]},
        {"id": "quiet", "why": "提前响应并保持连接，但写方没有再送出字节，读方一直等待内容，没有取走报文",
         "holds": hold(False), "runs": [{"id": "run-1", "w": [[0, 5]], "r": [], "assoc": []}],
         "complete": {"basis": "construction", "ref": "提前响应并保持连接，但写方没有再送出字节，读方一直等待内容，没有取走报文"}}]
    u["coverage"] = {"status": "OPEN", "why": "没有列全：前提没有说写方随后是否在同一连接上送出请求。反例是没有后续字节的情形"}
    for q, basis in (("Q-CROSS", "FCT-095a"), ("Q-END", "FCT-095b")):
        c = u["conclusions"][q]
        c["conditions"] = []
        c["existence"]["evidence"] = [basis, "FCT-06x1", "FCT-06x2"]
        c["existence"]["condition"] = "后端提前响应并保持连接；本轮登记为前提 FCT-06x1"
        c["reason"] = {"reason": "CON_DOUBLE_USE", "also": [], "evidence": [basis], "rule": "OVERLAP：前提与依据不相交",
                       "why": "提前响应并保持连接现在是前提（FCT-06x1）；还缺的是写方随后在同一连接上送出请求，这只见于结果句"}
        c["sufficiency"].update(argument="两者只差写方随后是否在同一连接上送出请求，前提都没有说", witness=["early", "quiet"])
    scope(u, "IN_SCOPE", "UNDETERMINED", ["SINGLE_VERSION"], ["FCT-091", "FCT-092a"],
          "来源只说前端看不到、后端看得到 Content-Length（FCT-091、FCT-092a），没有说哪一方偏离规范")


EDITS["PH-06"] = eu06


def unread_scope(u, settings, why):
    scope(u, "IN_SCOPE", "UNDETERMINED", settings, [], why)


def eu28(u, b):
    u["scope"]["in"] = True
    unread_scope(u, ["CONVERSION"], "报告该现象的唯一位置没有读。第二轮依据 EVAL 摘录判为域外（D1-BOUNDARY）；本轮没有可读的陈述说明这条限制适用，按指南不能移出研究域，原因不明")
    u["scope"]["reason"] = "HTTP/1.1 连接上一跳的报文边界；没有可读的陈述说明 D1 的限制适用"


EDITS.update({"PH-28": eu28,
              "PH-41": lambda u, b: unread_scope(u, ["SINGLE_VERSION"], "报告该现象的唯一位置没有读，原因不明"),
              "PH-19": lambda u, b: unread_scope(u, ["CONVERSION"], "报告该现象的两个位置都没有读，原因不明")})


def eu35(u, b):
    u["conclusions"]["Q-END"]["reason"] = {"reason": "NOT_READ", "also": ["SRC_SILENT", "SEM_TERM"], "evidence": ["FCT-130", "FCT-137b"], "rule": "eb-method/1.1：三个来源都只读了相关的节",
        "why": "读到的三处都只说解析器不正确处理多行 Transfer-Encoding、可能导致请求走私，没有说读方在哪里结束一条报文。三个来源都只读了相关的节，按规则主要原因写 NOT_READ"}
    q = u["conclusions"]["Q-CROSS"]["reason"]
    q["why"] = "读到的三处只有类别名称「请求走私」（FCT-137b），没有说读方取走了什么；三个来源都只读了相关的节"
    q["also"] = ["NOT_READ"]
    scope(u, "IN_SCOPE", "DEVIATION", ["SINGLE_VERSION"], ["FCT-130", "FCT-131"],
          "维护方直接说解析器不正确处理多行 Transfer-Encoding（FCT-130），修复不完整（FCT-131）")


def eu43(u, b):
    ids = {}
    for x, f, rep in (("X-43a", "FCT-43x1", "RPT-8"), ("X-43b", "FCT-43x2", "RPT-8"), ("X-43c", "FCT-43x3", "RPT-8"), ("X-43d", "FCT-43x4", "RPT-7")):
        ids[x] = excerpt_to_fact(b, x, f, rep, "SYS-apache-cgi" if x in ("X-43a", "X-43d") else None)
    fact(b, "FCT-43x5", "RPT-8", "OTHER", "来源称 Apache 对 CGI 响应中 TE 与 CL 的处理不正确",
         "The improper handling of TE and CL headers in CGI responses by Apache can also be exploited to execute a Response Forgery attack.", "SYS-apache-cgi")
    swap = lambda l: [ids.get(i, i) for i in l]
    u["background"] = sorted(set(u["background"]) | {"FCT-43x1", "FCT-43x2", "FCT-43x3", "FCT-43x4", "FCT-43x5"})
    for q in ("Q-CROSS", "Q-END"):
        c = u["conclusions"][q]
        if c["existence"]:
            c["existence"]["evidence"] = swap(c["existence"]["evidence"])
        c["reason"]["evidence"] = swap(c["reason"]["evidence"])
    c = u["conclusions"]["Q-CROSS"]
    c["reason"].update(reason="NOT_READ", also=["SRC_HYPOTHETICAL"], rule="eb-method/1.1：HDHunter 只读了相关的节",
                       why="读到的两节只说封装的响应「会」被当作第二个响应、下游「可能」不清空缓冲（FCT-247、FCT-43x2、FCT-43x3），测试看到的只是报文数目不同（FCT-43x4）。来源只读了相关的节，按规则主要原因写 NOT_READ")
    scope(u, "IN_SCOPE", "DEVIATION", ["SINGLE_VERSION"], ["FCT-246", "FCT-43x5"],
          "来源直接说 Apache 不参照两个分帧字段就转发（FCT-246），并称这种处理不正确（FCT-43x5）")


EDITS.update({"PH-35": eu35, "PH-43": eu43})


def outside(u, limits, cause_why, settings=()):
    u["scope"].update(ground="OUTSIDE_D1", limits=[{"limit": l, "evidence": e, "why": w} for l, e, w in limits], cause="UNDETERMINED",
                      settings=list(settings), evidence=sorted({x for _, e, _ in limits for x in e}), cause_why=cause_why, fixed_at="2026-12-23", **{"in": False})


def eu38(u, b):
    outside(u, [("D1-CONNECTION", ["FCT-244"], "读方是服务器内部向应用交付内容的接口，不在 HTTP/1.1 连接上（FCT-244）")],
            "来源只说开发者可能选择读取全部内容，没有说哪一方偏离规范")


def eu53(u, b):
    outside(u, [("D1-BOUNDARY", ["FCT-220", "FCT-221", "FCT-222"], "两方的分歧在请求路径的哪一段是资源（FCT-220 至 FCT-222），不在报文边界"),
                ("D1-EFFECT", ["FCT-223"], "后果是缓存保存了受害者的信息（FCT-223）")],
            "来源只说两方对路径的判断不同，没有说哪一方偏离规范")


def eu37(u, b):
    change(b, "FCT-132", statement="作为代理时把 transfer-encoding 字段错误地解析为 chunked 请求",
           quote="If the Node.js HTTP module is used as a proxy, then it incorrectly parses the transfer-encoding header as indicative of chunked request")
    f = excerpt_to_fact(b, "X-37a", "FCT-37x1", "RPT-17", "SYS-node-proxy", "代理按 chunked 处理请求，同时折叠字段，转发不合法的 Transfer-Encoding 值")
    u["background"] = sorted(set(u["background"]) | {f})
    c = u["conclusions"]["Q-END"]
    c["reason"] = {"reason": "NOT_READ", "also": ["SRC_SILENT"], "evidence": [f, "FCT-133a"], "rule": "eb-method/1.1：来源只读了相关的节",
                   "why": "读到的一节说了代理怎样理解并转发该字段，没有说下游在哪里结束一条报文。来源只读了相关的节，按规则主要原因写 NOT_READ"}
    q = u["conclusions"]["Q-CROSS"]["reason"]
    q["also"] = sorted(set(q["also"]) | {"NOT_READ"})
    scope(u, "IN_SCOPE", "DEVIATION", ["SINGLE_VERSION"], ["FCT-132"], "维护方直接说代理错误地解析该字段（FCT-132）")


EDITS.update({"PH-38": eu38, "PH-53": eu53, "PH-37": eu37})


def partial(u, qs, also, why, rule="eb-method/1.1：来源只读了相关的节"):
    for q in qs:
        c = u["conclusions"][q]["reason"]
        c.update(reason="NOT_READ", also=sorted(set(c["also"]) | set(also)), rule=rule, why=why)


def c49(u, b):
    partial(u, ("Q-CROSS", "Q-END"), ["SRC_INDISTINGUISHABLE"],
            "读到的 Kettle 2022 一节明说不能区分前端按 Content-Length 还是按 chunked（FCT-c055）。报告该现象的 Kettle 2021 被安全检查拦下，没有读；Kettle 2022 只读了相关的节，按规则主要原因写 NOT_READ",
            "eb-method/1.1：Kettle 2021 没有读，Kettle 2022 只读了相关的节")
    scope(u, "IN_SCOPE", "UNDETERMINED", ["SINGLE_VERSION"], ["FCT-c055"], "来源明说现有观察不能区分两种读法（FCT-c055），原因不明")


def c50(u, b):
    partial(u, ("Q-CROSS", "Q-END"), ["SRC_SILENT"],
            "读到的一节只说一些服务器不等内容就响应（FCT-c068），没有说之后怎样读取内容。来源只读了相关的节，按规则主要原因写 NOT_READ")
    scope(u, "IN_SCOPE", "UNDETERMINED", ["SINGLE_VERSION"], ["FCT-c068"], "来源只说一些服务器提前响应，没有说这是否偏离规范")


def c51(u, b):
    scope(u, "IN_SCOPE", "DEVIATION", ["SINGLE_VERSION"], ["FCT-c069a"], "来源直接说这些服务器不正确处理 Content-Length（FCT-c069a）")


def c52(u, b):
    partial(u, ("Q-CROSS", "Q-END"), ["SRC_SILENT"],
            "读到的两节只说服务器改写了有歧义的字段与内容（FCT-c168、FCT-c169），没有说读方怎样定界。来源只读了相关的节，主要原因写 NOT_READ")
    for q in ("Q-CROSS", "Q-END"):
        u["conclusions"][q]["reason"]["evidence"] = ["FCT-c168", "FCT-c169"]
    scope(u, "IN_SCOPE", "UNDETERMINED", ["SINGLE_VERSION"], ["FCT-c168", "FCT-c169"], "来源只说改写后转发，没有说任何一方偏离规范")


EDITS.update({"PH-49": c49, "PH-50": c50, "PH-51": c51, "PH-52": c52})
