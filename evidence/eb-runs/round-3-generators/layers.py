import json,re,sys,hashlib
sys.path.insert(0,'/home/user/fv-http/scripts')
import eb_protocol as E, jd_eval as J
R='/home/user/fv-http/evidence/eb/round-3/'
TXT={'SRC-K2019':'k2019','SRC-K2021':'k2021','SRC-K2022':'k2022','SRC-K2025':'k2025','SRC-CRLF2026':'crlf','SRC-HDHUNTER':'hd','SRC-NODE-2022-07':'n07','SRC-NODE-2022-09':'n09','SRC-GARDEN':'g'}
HAND={'SRC-NODE-2022-07':'MAINTAINER','SRC-NODE-2022-09':'MAINTAINER','SRC-CVE-2022-32215':'MAINTAINER'}
txt={k:open(f'/tmp/src/{v}.txt').read() for k,v in TXT.items()}
norm=lambda s:re.sub(r'[^a-z0-9]','',s.lower())
D,O,G,C='DIRECT','OBSERVED','GENERALISED','CONJECTURE'
def tab(s,c,g): return {f'FCT-{x}':(c,g) for x in s.split()}
F={**tab('033a 033b 033c 098a 098b 098c 095a 095b 018a 018b 018c 202 203 246 161 162 163 156 154 155 017 166a 166b 167 055',D,O),
 **tab('096 102 103 121 019 020 073a 073b 073c 074 078 231 232 130 131 137a 137b 132 133a 133b 220 221 222 223 233 234 256 169',D,'DECLARED'),
 **tab('000 005a 005b 008 009 032 041 042 075 244 245 247 091 092a 092b 093 094 015a 015b 031 054 068 069a 069b 069c',G,'GENERAL'),
 **tab('168',G,O),**tab('101 114 115 116',C,'NONE')}
NOTE={'FCT-101':'原文该句以「I believe this is caused by」开头，EVAL 的引文没有收','FCT-116':'由前面的推测得出；原文说「We still don’t know for certain why this worked」',
 'FCT-103':'原句描述该案例中看到的响应归属','FCT-202':'具名的两个组件','FCT-203':'具名的三个组件'}
X=[('X-39a','SRC-K2021','Tunnel Vision','HEAD /images/tiny.png HTTP/1.1 ... POST / HTTP/1.1','客户端在同一连接上送出了第二个请求','INPUT',D,O,None),
('X-39b','SRC-K2021','Tunnel Vision','HTTP/1.1 200 OK ... Content-Length: 7 ... HTTP/1.1 403','展示的结果：第一个响应的内容里出现第二个响应的开头，读取已经完成','OTHER',D,O,None),
('X-06a','SRC-K2025','Breaking the 0.CL deadlock','if I hit /con on the target website, IIS would respond without waiting for the body to arrive, and helpfully leave the connection open','被测试的后端在该路径上提前响应，并保持连接','CONNECTION',D,O,None),
('X-06b','SRC-K2025','Breaking the 0.CL deadlock',"triggering a 400 Bad Request response. Here's the view from the user's perspective",'来源展示了双方看到的报文：第二个请求得到 400，读方已经取走第一个请求的内容','OTHER',D,O,None),
('X-19a','SRC-K2021','H2.CL Desync on Netflix','After the front-end downgraded this request to HTTP/1.1, it hit the back-end looking something like','随后列出的 HTTP/1.1 请求带有客户端给出的较短 Content-Length，其后是全部内容','INPUT',D,'DECLARED','「something like」指省略了无关字段；长度一行与正文论证一致'),
('X-43a','SRC-HDHUNTER','5.3.4 Response Forgery','a misleading CL header whose value is 0 as the header and a deceptive response as the message body','响应带有值为 0 的 Content-Length，内容是另一个响应','INPUT',D,O,None),
('X-43b','SRC-HDHUNTER','5.3.4 Response Forgery','the downstream may not clear the receiving buffer after processing a response','下游处理完一个响应后可能不清空缓冲；没有说哪个下游','READING',G,'GENERAL',None),
('X-43c','SRC-HDHUNTER','5.3.4 Response Forgery','any residual payload in the buffer is mistakenly interpreted as its response','缓冲里剩下的内容被当作下一个响应','TAKEN_ACROSS',G,'GENERAL',None),
('X-02a','SRC-K2021','Tunnelling Exploitation: Leaking Internal Headers','Classic desync attacks rely on making the two servers disagree about where the body of a request ends','「desync」的说明：使两方对请求内容的结束位置看法不同','END_DIFFERS',G,'GENERAL',None),
('X-02b','SRC-K2019','Core concepts','Each of these has been successfully used to exploit at least one system during this research','所列的每种写法都至少在一个系统上成功过；没有逐一说明双方怎样读','OTHER',G,O,'「system」在这里指被测试的系统'),
('X-37a','SRC-NODE-2022-09','CVE-2022-32213 bypass via obs-fold mechanic','chunked request, while folding the headers and hence forwarding Transfer-Encoding: chunked abc which is not a valid','代理当作 chunked 请求，转发折叠后的字段','READING',D,'DECLARED',None),
('X-43d','SRC-HDHUNTER','5.2.5','By specifying a smaller CL or constructing a chunked message body, inconsistent number of messages occurs between Apache and the downstream client','测试看到的是网关与下游的报文数目不同；没有说下游取走了什么','COUNT_DIFFERS',D,O,None),
('X-08a','SRC-K2022','MITM-powered','I was able to successfully perform this attack against a standalone Apache-based website with the default configuration','对另一个服务器实际做成了攻击；只说攻击成功，没有说读方怎样取走字节','CONSEQUENCE',D,O,None),
('X-08b','SRC-K2022','Varnish',"when you finally send your request body, it'll be interpreted as a new request",'操作步骤的说明；随后的图用 example.com 作示意，不是一次执行的记录','TAKEN_ACROSS',D,'DECLARED',None),
('X-41a','SRC-CRLF2026','EVAL 所引推测的上一句','We still don’t know for certain why this worked','作者说明原因没有确认','OTHER',C,'NONE',None)]
for x in X:
  t=norm(txt[x[1]])
  for p in x[3].split('...'): assert norm(p) in t,x
r_=lambda u,q,reason,ev,why,rule=None,also=(): {'unit':u,'target':q,'reason':reason,'also':list(also),'evidence':ev,'rule':rule,'why':why}
Q,N='Q-CROSS','Q-END'
def both(u,*a,**k): return [r_(u,Q,*a,**k),r_(u,N,*a,**k)]
REASONS={'main':
 both('EU-39','EXC_STATED',['X-39a'],'缺的前提是连接上有第二条报文；原文列出了随后的第二个请求',also=['CON_DOUBLE_USE'])
 +[r_('EU-35',Q,'SEM_TERM',['FCT-137b'],'公告只说可能导致请求走私'),r_('EU-35',N,'NOT_READ',[],'两份公告没有说明；CVE 记录引用的报告原文没有得到')]
 +[r_('EU-43',Q,'SRC_HYPOTHETICAL',['X-43b','X-43c','X-43d'],'原文说下游「可能」不清空缓冲，没有给出实际这样做的下游'),r_('EU-43',N,'CON_INFERENCE',['FCT-247'],'「封装在内容里的响应被当作第二个响应」蕴含下游提前结束，但来源没有直接说结束位置',rule='BASIS：结论要由来源直接陈述',also=['SRC_HYPOTHETICAL'])]
 +[r_('EU-08',Q,'NOT_READ',['FCT-073c','X-08a','X-08b'],'读到的来源只说随后送出后半部分时会这样，没有报告实际发生；对另一个服务器只说攻击成功。报告同一现象的 Klein 2020 原文没有得到，所以不能断定是原文缺失',also=['SRC_HYPOTHETICAL','SEM_TERM']),r_('EU-08',N,'CON_ABANDONED',['FCT-073a'],'读方超时放弃，只读了半个请求；放弃的位置不当作它认为的结束',rule='OQ-12')]
 +[r_('EU-37',Q,'SEM_TERM',['FCT-133b'],'公告只说可能导致请求走私；补录的摘录说明了代理的读法，没有说下游'),r_('EU-37',N,'SRC_SILENT',['X-37a'],'全文没有说下游认为内容在哪里结束')]
 +[r_('EU-02',Q,'SEM_TERM',['FCT-005b'],'来源用「失去同步」概括，没有说剩余内容怎样被取走'),r_('EU-02',N,'SEM_TERM',['FCT-005b','X-02b'],'来源用「失去同步」概括；按定义得到的推断见 TRM-1')]
 +both('EU-41','SRC_CONJECTURE',['FCT-114','X-41a'],'作者说明原因没有确认，机制只是推测')
 +both('EU-06','EXC_STATED',['X-06a'],'缺的前提是读方提前响应并保持连接；原文对被测试的系统直接说明了',also=['CON_DOUBLE_USE'])
 +[r_('EU-19',Q,'CON_DOUBLE_USE',['FCT-018b'],'读方结束后继续在同一连接上读，只见于结果句',rule='OVERLAP：前提与依据不相交',also=['EXC_STATED']),
   r_('EU-19',N,'EXC_STATED',['X-19a'],'写方沿用较短的长度，原文列出的请求可见，摘录没有收；补上后仍缺读方按它完成读取的独立陈述',also=['CON_DOUBLE_USE'])],
 'controls':both('EU-49','SRC_INDISTINGUISHABLE',['FCT-031','FCT-055'],'来源说的正是现有观察不能区分两种情形')
 +both('EU-50','SRC_SILENT',['FCT-068'],'全文只说有些服务器会提前响应，没有说边界')
 +[r_('EU-51',Q,'SEM_TERM',['FCT-069c','FCT-166b'],'「不可利用」「阻止走私」说的是后果或类别'),r_('EU-51',N,'SEM_DIRECTION',['FCT-069a'],'只说不正确处理 Content-Length，没有说偏向哪一边')]
 +both('EU-52','NOT_READ',[],'论文的原文没有得到，只有 EVAL 收录的引文')}
def B(u,q,ex,s_,c,ev,why,d=None):
  keep=ex=='OBSERVED' and (q!=N or d=='COMPLETED')
  return {'unit':u,'target':q,'scope':s_,'execution':ex,'decision':d,'condition':c,'evidence':ev,'result':'KEEP' if keep else 'UNDETERMINED','why':why}
TS='TESTED_SYSTEM'; c39='请求方法是 HEAD，并且连接上随后有第二条报文；原主张自带'; c06='后端提前响应并保持连接；原主张自带，不是后来补入的'
BOUND={'main':[
 B('EU-39',Q,'OBSERVED',TS,c39,['FCT-033c','X-39b'],'来源对一个具体网站做了测试，展示了第一个响应的内容里出现第二个响应的开头'),
 B('EU-39',N,'OBSERVED',TS,c39,['FCT-033b','X-39b'],'依据的是实际完成的读取，不是预期长度。它说的是被测试的系统中存在这样的执行。EVAL 同一现象的另一案例（F-098）是死锁，只有预期长度，已列为背景，不作依据','COMPLETED'),
 B('EU-43',Q,'HYPOTHETICAL','CLASS','下游保持连接并启用流水线，或处理完响应后不清空缓冲；来源没有给出这样做的下游',['FCT-247','X-43b','X-43c','X-43d'],'来源测试了网关，看到两侧报文数目不同；下游把剩余内容当作第二个响应，是在「如果下游……」之下的推论，没有报告哪个下游实际这样做过。数目不同不能代替 Q-CROSS'),
 B('EU-08',Q,'ASSERTED','NAMED_SYSTEM','客户端随后送出后半个请求',['FCT-073c','X-08a','X-08b'],'依据是「如果客户端随后送出后半部分，它会被当作新请求」：断言具名组件会这样，配图是示意，没有报告实际发生。同一现象下另一个服务器确有实际做成的攻击，但来源只说攻击成功，没有说读方取走了什么'),
 B('EU-08',N,'ASSERTED','NAMED_SYSTEM','写方中途停止发送',['FCT-073a'],'读方超时放弃，只读了半个请求；放弃的位置不当作它认为的结束。这一项原来就是未决，与上一项的理由无关','ABANDONED'),
 B('EU-06',Q,'OBSERVED',TS,c06,['FCT-095a','X-06a','X-06b'],'来源对一个目标网站做了测试，展示了双方看到的报文：第二个请求得到 400，后端连接上第二个请求的开头接在第一个之后'),
 B('EU-06',N,'OBSERVED',TS,c06,['FCT-095b','X-06a','X-06b'],'通常的 0.CL 是死锁，只有预期长度，不支持 Q-END。保留的结论只指来源测试的这个系统：它提前响应之后，把第二个请求的开头当作第一个的内容取走','COMPLETED'),
 B('EU-19',Q,'OBSERVED',TS,None,['FCT-018b'],'来源对具名网站做了测试，剩余内容成为另一个请求的开头，并展示了由此得到的响应'),
 B('EU-19',N,'OBSERVED',TS,None,['FCT-018a'],'后端提前结束了该请求，读取已经完成','COMPLETED')],'controls':[]}
CHG={'main':[{'unit':'EU-43','target':Q,'rule':'RQ-26','why':'缺少下游实际取走剩余内容的执行证据，由肯定改为未决；单元留在分母中'},
 {'unit':'EU-08','target':Q,'rule':'RQ-26','why':'来源只断言具名组件会这样，没有报告实际发生；由肯定改为未决。若来源的其他材料记录了该组件的一次实际执行，可以恢复'}],'controls':[]}
run=lambda i,w,r,**k:{'id':i,'w':w,'r':r,'assoc':[],**k}
def sysm(i,why,holds,runs,complete=False,**k):
  return {'id':i,'why':why,'holds':holds,**k,**({'complete':{'basis':'construction'}} if complete else {}),'runs':runs}
T=lambda ps,**k:{p:k.get(p.replace('FCT-','f'),True) for p in ps}
p39=['FCT-032','FCT-033a','FCT-098a'];p06=['FCT-091','FCT-092a','FCT-092b'];p19=['FCT-015a','FCT-015b','FCT-017'];p43=['FCT-246'];p08=['FCT-073a','FCT-073b']
ok=lambda w:{'ok':True,'why':w}; no=lambda w:{'ok':False,'why':w}
def cnd(i,u,q,c,about,ch,orig,ev,systems,j): return {'id':i,'unit':u,'target':q,'condition':c,'about':about,'changes':ch,'in_original':orig,'evidence':ev,'coverage':'OPEN','argument':None,'assumptions':[],'systems':systems,'judged':dict(zip(['SEMANTICS','GROUND','NON_CIRCULAR','SATISFIABLE','SCOPE'],j))}
CONDS={'main':[
 cnd('CND-39','EU-39',N,'第一个响应之后，同一连接上还有可读的字节','CONNECTION','EXECUTIONS',True,['X-39a'],[
  sysm('over','按 Content-Length 读；执行分两种',T(p39),[run('more',[[0,5],[5,20]],[[0,15]],c=True),run('nothing',[[0,5]],[],c=False)],True),
  sysm('silent','读法相同，但后端从不在其后再写',T(p39),[run('nothing',[[0,5]],[],c=False)],True),
  sysm('headers','知道 HEAD 的响应没有内容，不满足前提 FCT-032',T(p39,f032=False),[run('more',[[0,5],[5,20]],[[0,5],[5,20]],c=True)],True)],
  [ok('只说连接上有没有字节'),ok('来源列出的第二个请求'),ok('有字节而读法正确的系统没有分歧'),ok('over 的第一种执行'),ok('限制的是执行：只在随后有字节的执行上判断')]),
 cnd('CND-06','EU-06',N,'读方不等内容到达就响应，并保持连接','CONNECTION','SYSTEMS',True,['X-06a'],[
  sysm('early','提前响应，随后仍把到达的字节算作第一个请求的内容',T(p06),[run('r',[[0,5],[5,20]],[[0,10],],)],c=True),
  sysm('deadlock','双方互相等待',T(p06),[run('r',[[0,5]],[])],True,c=False),
  sysm('fresh','提前响应，并且不再等内容；不满足前提 FCT-092a',T(p06,f092a=False),[run('r',[[0,5],[5,20]],[[0,5],[5,20]])],True,c=True)],
  [ok('只说响应的时机与连接'),ok('来源对被测试系统的直接陈述'),ok('提前响应而不再等内容的系统没有分歧'),ok('early'),ok('限制的是系统：能够提前响应的后端')]),
 cnd('CND-19','EU-19',N,'写方把客户端给出的较短长度原样写入 HTTP/1.1 请求','INPUT','SYSTEMS',False,['X-19a'],[
  sysm('reuse','读方按较短长度结束后继续读',T(p19),[run('r',[[0,10],[10,20]],[[0,4],[4,10],[10,20]])],c=True),
  sysm('rejects','读方发现其后的字节不合格式，不接受任何报文',T(p19),[run('r',[[0,10],[10,20]],[])],True,c=True),
  sysm('rewrites','写方重新给出长度',T(p19),[run('r',[[0,10],[10,20]],[[0,10],[10,20]])],True,c=False)],
  [ok('只说写方写了什么'),ok('来源列出的降级后请求'),ok('长度较短而读方拒收的系统没有取走报文'),ok('reuse'),ok('限制的是系统：沿用该长度的写方')]),
],'controls':[]}
TERMS={'main':[{'id':'TRM-1','unit':'EU-02','target':N,'term':'desynchronize','fact':'FCT-005b','definition':'X-02a','why':'同一作者后来的论文说明了这个词：两方对请求内容的结束位置看法不同。推断单列，不进入 D'}],'controls':[]}
GR={'SRC-WATCHFIRE2005':'FIRST_HAND'}
for part,f in E.PARTS.items():
  b=E.load(f); raw=b['raw']; facts={}
  for x in raw['facts']:
    c,g=('UNKNOWN','NONE') if x['status']=='UNKNOWN' else F[x['id']]
    facts[x['id']]={'certainty':c,'ground':g,'note':NOTE.get(x['id'])}
  srcs=[s['id'] for s in raw['sources']]
  l={'schema':'eb-layer/2','bundle':b['version'],'material':E.digest(raw),'coder':'P-EB',
   'read':{s:{'at':'2026-12-23','text_sha256':hashlib.sha256(txt[s].encode()).hexdigest()} for s in srcs if s in txt},
   'hands':{s:HAND.get(s,'FIRST_HAND') for s in srcs},'facts':facts,
   'excerpts':[dict(zip(['id','source','locator','quote','says','about','certainty','ground','note'],x)) for x in X] if part=='main' else [],
   'terms':TERMS[part],'existence':BOUND[part],'changes':CHG[part],'reasons':REASONS[part],'claims':[],'conditions':CONDS[part],'history':[]}
  c=E.Coding(b,l)
  WHY={'EU-39':'两者只差连接上有没有后续字节，前提都没有说','EU-43':'两者只差下一跳怎样定界，前提只说了网关','EU-08':'两者只差放弃之后是否丢弃剩余内容，前提只说停在一半并保持连接','EU-06':'两者只差读方是否提前响应，前提没有排除死锁'}
  for u in c.units.values():
    for q in E.eb.TARGETS:
      if c.concluded(u,q) is None: continue
      tr={i:J.truth(s,J.QUESTIONS[q]) for i,s in c.fits(u).items()}
      yes=next(i for i,v in tr.items() if v is True)
      nos=[i for i,v in tr.items() if v is False]; w=[yes,'rewrites' if 'rewrites' in nos else nos[0]]
      arg=WHY.get(u['id']) or '两者只差写方是否重新给出长度，三条前提都没有说'
      l['claims'].append({'id':f"SUF-{u['id'][3:]}{'c' if q==Q else 'e'}",'unit':u['id'],'target':q,'claim':'INSUFFICIENT','argument':arg,'assumptions':[],'witness':w,'withdrawn':None,'reviews':[]})
  now=E.bounds(c)
  l['history']=[{'at':'2026-12-23','event':'VERSION','bounds':{Q:[0,5,5],N:[0,3,3]} if part=='main' else now,'why':'起点：EB-II-A 的结论，EU-39、EU-06 的 Q-END 按 OQ-12、OQ-13 复核后不变；没有独立复核'}]
  if part=='main': l['history'].append({'at':'2026-12-23','event':'VERSION','bounds':now,'why':'研究负责人裁决 RQ-26 的执行证据要求同样适用于 Q-CROSS（EB-F14）：EU-43、EU-08 改为未决，分母不变'})
  open(R+f'layer-{part}.json','w').write(json.dumps(l,ensure_ascii=False,indent=1)+'\n')
  print(part,now,E.check_layer(E.load(E.DIR+'protocol.json'),E.Coding(b,l)), E.shape(l,E.LAYER))
  for x in l['conditions']: print(E.conditional(c,x))
