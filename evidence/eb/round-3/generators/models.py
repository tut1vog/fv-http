import json,sys,copy
sys.path.insert(0,'/home/user/fv-http/scripts')
import eb_protocol as E
P=E.PROTOCOL; BASE='evidence/eb/round-1/fixtures/valid.json'
b=E.load(BASE); raw=b['raw']; Q,N='Q-CROSS','Q-END'
facts={}
for f in raw['facts']:
  facts[f['id']]={'certainty':'UNKNOWN' if f['status']=='UNKNOWN' else 'DIRECT','ground':'NONE' if f['status']=='UNKNOWN' else 'OBSERVED' if f['about'] in E.eb.OUTCOMES else 'DECLARED','note':None}
srcs=[s['id'] for s in raw['sources']]
r_=lambda u,q,x,ev,rule=None:{'unit':u,'target':q,'reason':x,'also':[],'evidence':ev,'rule':rule,'why':'合成'}
bd=lambda u,f,q=N,**k:{'unit':u,'target':q,'scope':'TESTED_SYSTEM','execution':'OBSERVED','decision':'COMPLETED' if q==N else None,'condition':None,'evidence':[f],'result':'KEEP','why':'合成',**k}
asm=lambda i,fs:{'id':i,'assumes':'合成假设','support':'STATED','facts':fs,'otherwise':None}
clm=lambda i,u,q,k,a,w:{'id':i,'unit':u,'target':q,'claim':k,'argument':'合成','assumptions':a,'witness':w,'withdrawn':None,'reviews':[]}
run=lambda i,w,r,**k:{'id':i,'w':w,'r':r,'assoc':[],**k}
def s(i,h,runs,comp=False,**k): return {'id':i,'why':'合成','holds':h,**k,**({'complete':{'basis':'construction'}} if comp else {}),'runs':runs}
CROSS=[[0,4],[4,10],[10,20]]; W=[[0,10],[10,20]]; SAME=[[0,10],[10,20]]
good={k:{'ok':True,'why':'合成'} for k in P['conditions']['requirements']}
cond={'id':'CND-1','unit':'EU-4','target':Q,'condition':'读方之后继续使用连接','about':'CONNECTION','changes':'SYSTEMS','in_original':False,'evidence':['XC-1'],'coverage':'ARGUED','argument':'合成','assumptions':[asm('B-1',['FCT-12'])],'judged':good,
 'systems':[s('reuse',{'FCT-12':True},[run('r',W,CROSS)],c=True),s('close',{'FCT-12':True},[run('r',W,[[0,4]])],True,c=False),s('plain',{'FCT-12':False},[run('r',W,SAME)],True,c=True)]}
L={'schema':'eb-layer/2','bundle':b['version'],'material':E.digest(raw),'coder':'P-ENA','read':{x:{'at':'2026-01-02','text_sha256':'0'*64} for x in srcs},'hands':{x:'FIRST_HAND' for x in srcs},'facts':facts,
 'excerpts':[{'id':'XC-1','source':'SRC-5','locator':'第 2 节','quote':'读方在该配置下继续使用连接','says':'条件成立的例子','about':'CONNECTION','certainty':'DIRECT','ground':'OBSERVED','note':None}],
 'terms':[],'existence':[bd('EU-1','FCT-2'),bd('EU-2','FCT-9'),bd('EU-1','FCT-1',Q),bd('EU-4','FCT-13',Q)],'changes':[],
 'reasons':[r_('EU-3',Q,'SRC_SILENT',[]),r_('EU-3',N,'SRC_SILENT',[]),r_('EU-4',Q,'SRC_SILENT',[]),r_('EU-4',N,'CON_INFERENCE',['FCT-13'],'BASIS')],
 'claims':[clm('SUF-1','EU-1',Q,'SUFFICIENT',[asm('A-1',['FCT-4']),asm('A-2',['FCT-5'])],[]),clm('SUF-2','EU-4',Q,'INSUFFICIENT',[],['reuse','close'])],
 'conditions':[cond],'history':[{'at':'2026-01-10','event':'VERSION','bounds':{},'why':'起点'}]}
c=E.Coding(b,L); L['history'][0]['bounds']=E.bounds(c); assert E.check_layer(P,c)==[],E.check_layer(P,c)
D0=L['history'][0]['bounds']; print(D0)
def rev(kind,party='P-REV',**f):
  return {'party':party,'at':'2026-01-11','against':'$NOW','facts':'$ALL','items':{k:{'finding':f.get(k,'HOLDS'),'why':'合成'} for k in P['duties'][kind]['items']}}
RS,RI=rev('SUFFICIENT'),rev('INSUFFICIENT')
A=lambda i,r:['claims',i,'reviews','+'] and [['claims',i,'reviews','+'],r]
def bb(q,n,l,h,d=None): 
  return {q:[l,h,n if d is None else d]}
H=lambda ev,**k:[['history','+'],{'at':'2026-01-12','event':ev,'why':'合成','bounds':{Q:k.get('c',D0[Q]),N:k.get('e',D0[N])}}]
M=[]
def lay(i,what,task,edits,**k): M.append({'id':i,'task':task,'kind':'layer','what':what,'edits':edits,**k})
lay('base','没有复核：两个主张都只是编码者的判断，区间是平凡的','EB26',[])
lay('both-reviewed','充分与不充分各有一份完整的独立复核：区间从两边收窄','EB26',[A(0,RS),A(1,RI),H('REVIEW',c=[1,D0[Q][1]-1,D0[Q][2]])])
lay('cannot-tell','复核者有一项不能判断：主张仍只是判断','EB26',[A(0,rev('SUFFICIENT',COVERAGE='CANNOT_TELL')),A(1,rev('INSUFFICIENT',PREMISES_2='CANNOT_TELL'))])
lay('disputed','两名复核者意见相反：有争议，不进入任何一界','EB27',[A(0,RS),A(0,rev('SUFFICIENT','P-EVA',COVERAGE='FAILS'))])
lay('dispute-after-review','先复核成立，后出现异议：下界退回','EB27',[A(0,RS),A(0,rev('SUFFICIENT','P-EVA',ASSUMPTIONS='FAILS')),H('REVIEW',c=[1,*D0[Q][1:]]),[['history','+'],{'at':'2026-01-13','event':'DISAGREEMENT','why':'合成','bounds':D0}]])
lay('withdrawn','主张撤回：即使复核过也不再收窄区间','EB27',[A(1,RI),[['claims',1,'withdrawn'],{'at':'2026-01-13','why':'合成'}],H('REVIEW',c=[0,D0[Q][1]-1,D0[Q][2]]),[['history','+'],{'at':'2026-01-13','event':'WITHDRAWAL','why':'合成','bounds':D0}]])
lay('stale-claim','论证改动后，针对旧版本的复核失效','EB27',[A(0,dict(RS,against='0'*64,facts=[]))])
v2=[['raw','facts',11,'statement'],'读方按规则丙定界，比写方早结束（更正后的转写）']
lay('stale-fact','事实在新版本里更正：与之无关的复核仍有效，有关的失效','EB27',[A(0,RS),A(1,RI),H('VERSION',c=[1,*D0[Q][1:]])],bundle_after=[v2],rebind=True)
lay('condition-run','条件限制执行：只在条件成立的执行上判断，违反只见于其他执行时不算','EB25',[[['conditions',0,'changes'],'EXECUTIONS'],[['conditions',0,'systems'],[
  s('mixed',{'FCT-12':True},[run('a',W,CROSS,c=False),run('b',W,[[0,4]],c=True)],True),s('reader',{'FCT-12':True},[run('a',W,CROSS,c=True)])]]])
lay('condition-original','原主张自带的条件不算条件解释','EB24',[[['conditions',0,'in_original'],True]])
lay('condition-open','条件解释没有覆盖论证，不计入','EB24',[[['conditions',0,'coverage'],'OPEN'],[['conditions',0,'argument'],None],[['conditions',0,'assumptions'],[]]])
lay('condition-same-family','条件的证据与结论同源：计入 E_cond，不计入 E_cond_apart','EB24',[[['conditions',0,'evidence'],['FCT-7']]])
lay('condition-apart','前提、条件与结论来自不同的来源家族：计入 E_cond_apart','EB24',[],bundle=[[['raw','facts',11,'report'],'RPT-3']],rebind=True)
lay('fact-inference','由直接陈述得出的推断可以作前提，仍标为推断','EB21',[[['facts','FCT-5'],{'certainty':'INFERENCE','ground':'DERIVED','note':None}]],bundle=[[['raw','facts',4,'origin'],'INFERENCE'],[['raw','facts',4,'derived_from'],['FCT-15']],[['raw','facts',4,'rule'],'合成']],rebind=True)
bad=lambda i,w,t,e,**k:lay('x-'+i,w,t,e,**k)
bad('version','层写给另一个版本','EB27',[[['material'],'0'*64]])
bad('certainty-missing','未知的事实标为直接陈述','EB21',[[['facts','FCT-14','certainty'],'DIRECT']])
bad('certainty-words','引文用词是概括，却标为直接陈述，没有说明','EB21',[[['excerpts',0,'quote'],'servers often reuse the connection']])
bad('conjecture-premise','推测用作前提','EB21',[[['facts','FCT-4'],{'certainty':'CONJECTURE','ground':'NONE','note':None}],[['claims'],[]]])
bad('conjecture-derived','由推测推出的内容用作前提','EB21',[[['facts','FCT-15'],{'certainty':'CONJECTURE','ground':'NONE','note':None}],[['facts','FCT-5'],{'certainty':'INFERENCE','ground':'DERIVED','note':None}],[['claims'],[]]],bundle=[[['raw','facts',4,'origin'],'INFERENCE'],[['raw','facts',4,'derived_from'],['FCT-15']],[['raw','facts',4,'rule'],'合成']],rebind=True)
bad('ground','可靠的来源不能抬高推测的依据','EB22',[[['facts','FCT-18'],{'certainty':'CONJECTURE','ground':'OBSERVED','note':None}]])
bad('hand','来源没有分级','EB22',[[['hands'],{}]])
bad('reason-silent','没有读原文就说原文缺失','EB23',[[['read'],{'SRC-5':L['read']['SRC-5']}]])
bad('reason-excerpt','说摘录缺失，却没有给出原文的位置与引文','EB23',[[['reasons',0,'reason'],'EXC_STATED']])
bad('reason-missing','一个未决目标没有原因','EB23',[[['reasons'],L['reasons'][:3]]])
bad('reason-unread','原文都读过，却说没有核对','EB23',[[['reasons',0,'reason'],'NOT_READ']])
upd=[A(1,RI),H('REVIEW',c=[0,D0[Q][1]-1,D0[Q][2]])]
def dig(n):
  b2=E.eb.edited(b,[[['raw','sources',n,'version'],'zz']]); return E.against(E.Coding(b2,L),L['claims'][1])
UNREL=[n for n in range(len(raw['sources'])) if dig(n)==dig(0) and E.against(c,L['claims'][1])==dig(n)] or [n for n in range(len(raw['sources'])) if E.against(c,L['claims'][1])==dig(n)]; print('unrelated',UNREL,[raw['sources'][n]['id'] for n in UNREL]); assert UNREL
back=[['history','+'],{'at':'2026-01-13','event':'VERSION','why':'合成','bounds':D0}]
src=lambda n,k,v:[['raw','sources',n,k],v]
lay('review-stands','复核后材料没有变化：上界收窄','EB-F10',upd)
lay('review-source','复核后，事实的来源换了版本与文本：复核失效，上界退回','EB-F10',upd,after=[back],bundle_after=[src(3,'version','2'),src(3,'text_sha256','1'*64)],rebind=True)
lay('review-locator','复核后，报告的位置更正：复核失效','EB-F10',upd,after=[back],bundle_after=[[['raw','reports',5,'locator'],'第 3 节']],rebind=True)
lay('review-reading','复核后，重新取得的原文不同：复核失效','EB-F10',upd,after=[back,[['read','SRC-4','text_sha256'],'1'*64]])
lay('review-certainty','复核后，事实的可靠性改判：复核失效','EB-F10',upd,after=[back,[['facts','FCT-12','ground'],'OBSERVED']])
lay('review-excerpt','复核后，该目标所用的补录摘录改动：复核失效','EB-F10',upd,after=[back,[['excerpts',0,'quote'],'读方在该配置下总是继续使用连接']])
lay('review-unrelated','复核后，无关来源换了版本：复核仍有效','EB-F10',upd,bundle_after=[src(n,'version','2') for n in UNREL],rebind=True)
bad('review-source-silent','来源变化而区间没有重算','EB-F10',upd,bundle_after=[src(3,'version','2')],rebind=True)
ex=lambda i,**k:[[['existence',i,a],v] for a,v in k.items()]
bad('existence-expected','只有预期长度，却保留 Q-END','RQ-26',ex(0,decision='EXPECTED'))
bad('existence-abandoned','中途放弃，却保留 Q-END','RQ-26',ex(0,decision='ABANDONED'))
bad('existence-asserted','没有执行证据，却保留 Q-CROSS','RQ-26',ex(2,execution='ASSERTED'))
bad('existence-hypothetical','只在未证实的前提下发生，却保留 Q-END','RQ-26',ex(0,execution='HYPOTHETICAL'))
bad('existence-decision','用 Q-END 的边界决定审计 Q-CROSS','RQ-26',ex(2,decision='ABANDONED'))
bad('existence-missing','一个肯定结论没有审计','RQ-26',[[['existence'],L['existence'][:3]]])
bad('existence-evidence','说观察到了，证据里却没有观察','RQ-26',ex(0,evidence=['FCT-4']))
bad('existence-silent','结论改为未决，却没有登记变更','RQ-26',ex(3,execution='ASSERTED',result='UNDETERMINED')+[[['claims'],L['claims'][:1]],[['conditions'],[]]])
lay('existence-apart','Q-END 因缺少执行证据改为未决，同一单元的 Q-CROSS 不受影响','RQ-26',ex(0,execution='ASSERTED',result='UNDETERMINED')+[[['changes'],[{'unit':'EU-1','target':N,'rule':'RQ-26','why':'合成'}]],[['reasons','+'],r_('EU-1',N,'SEM_TERM',['FCT-2'])],H('VERSION',e=[0,D0[N][1]-1,D0[N][2]-1])])
bad('term','术语没有另一条陈述作定义','RV-4',[[['terms','+'],{'id':'TRM-1','unit':'EU-3','target':N,'term':'数目','fact':'FCT-10','definition':'FCT-10','why':'合成'}]])
bad('claim-general','假设只有概括支持，不能主张充分','EB26',[[['facts','FCT-5'],{'certainty':'GENERALISED','ground':'GENERAL','note':None}]])
bad('claim-unstated','必要假设没有前提陈述，不能主张充分','EB26',[[['claims',0,'assumptions','+'],{'id':'A-3','assumes':'读方不拒收','support':'NOT_STATED','facts':[],'otherwise':'拒收'}]])
bad('claim-witness','两个系统答案相同，不能主张不充分','EB26',[[['claims',1,'witness'],['reuse','reuse']]])
bad('claim-coverage','没有覆盖论证，不能主张充分','EB26',[],bundle=[[['raw','units',0,'coverage','status'],'OPEN']],rebind=True)
bad('duty','复核漏了一项','EB26',[A(1,dict(RI,items={k:v for k,v in RI['items'].items() if k!='PREMISES_2'}))])
bad('duty-facts','复核没有逐条核对事实','EB26',[A(0,dict(RS,facts=['FCT-4']))])
bad('reviewer-self','编码者复核自己','EB26',[A(0,dict(RS,party='P-ENA'))])
bad('reviewer-context','复核者与编码者共享上下文','EB26',[A(0,RS)],bundle=[[['parties',7,'contexts'],['ctx-P-ENA']]])
bad('condition-circular','条件单独就给出结论：没有满足条件而不违反的系统','EB25',[[['conditions',0,'systems'],cond['systems'][:2]]])
bad('condition-leak','条件的证据就是结论的依据','EB25',[[['conditions',0,'evidence'],['FCT-13']]])
bad('condition-quote','条件的证据另取自同一句引文','EB25',[[['excerpts',0,'quote'],'剩余字节可以成为报文，因为读方继续使用连接']])
bad('condition-empty','没有系统同时满足前提与条件','EB25',[[['conditions',0,'systems'],[s('close',{'FCT-12':True},[run('r',W,[[0,4]])],True,c=False),cond['systems'][2]]]])
bad('condition-ground','条件没有依据','EB25',[[['conditions',0,'evidence'],[]]])
bad('condition-scope','说限制执行，却按系统给出条件','EB25',[[['conditions',0,'changes'],'EXECUTIONS']])
for i,(w,pth) in enumerate([('条件值写成字符串 "false"',['conditions',0,'systems',0,'c']),('前提的真值写成字符串',['conditions',0,'systems',0,'holds','FCT-12']),('准入判断写成字符串',['conditions',0,'judged','GROUND','ok']),('「原主张自带」写成字符串',['conditions',0,'in_original'])]):
  bad(f'type-{i+1}',w,'EB-F13',[[pth,'false']])
bad('type-int','准入判断写成 1','EB-F13',[[['conditions',0,'judged','GROUND','ok'],1]])
bad('condition-ids','两个系统同名','EB-F13',[[['conditions',0,'systems',1,'id'],'reuse']])
bad('condition-basis','说执行已列全，却没有有效的依据','EB-F13',[[['conditions',0,'systems',1,'complete'],{'basis':'claimed'}]])
bad('condition-run-domain','执行记录不在 D1 内','EB-F13',[[['conditions',0,'systems',0,'runs',0,'r'],[[5,2]]]])
bad('condition-coverage','说条件解释已覆盖，却没有列出假设','EB-F13',[[['conditions',0,'assumptions'],[]]])
bad('condition-coverage-general','条件解释的覆盖假设只有概括支持','EB-F13',[[['facts','FCT-12'],{'certainty':'GENERALISED','ground':'GENERAL','note':None}]])
inf=[[['raw','facts',4,'origin'],'INFERENCE'],[['raw','facts',4,'derived_from'],['FCT-15']],[['raw','facts',4,'rule'],'合成']]; I5=[['facts','FCT-5'],{'certainty':'INFERENCE','ground':'DERIVED','note':None}]
bad('inference-general','用概括推出的内容支持覆盖假设','EB-F13',[I5,[['facts','FCT-15'],{'certainty':'GENERALISED','ground':'GENERAL','note':None}]],bundle=inf,rebind=True)
bad('interval-event','没有新的复核，区间却收窄','EB27',[H('REVIEW',c=[1,*D0[Q][1:]])])
bad('interval-silent-widen','下界降低，却登记为复核','EB27',[A(0,RS),H('REVIEW',c=[1,*D0[Q][1:]]),H('REVIEW')])
def ent(i,what,sy,t=Q,w=True,by=False): M.append({'id':i,'task':'EB24','kind':'entailment','what':what,'premises':['F'],'want':w,'target':t,'by_run':by,'systems':sy})
a1=s('a',{'F':True},[run('r',W,CROSS)],c=True); a2=s('b',{'F':True},[run('r',W,SAME)],True,c=False); a3=s('d',{'F':True},[run('r',W,SAME)],True,c=True)
ent('ent-conditional','条件解释成立，无条件解释与条件成立的证据都不成立',[a1,a2])
ent('ent-all','三者都成立：条件由前提推出时，条件解释就是无条件解释',[a1])
ent('ent-implied-not-sufficient','条件由前提推出，但仍不决定结论',[a1,a3])
ent('ent-unconditional-only','无条件解释成立，条件却不由前提推出：条件是多余的',[a1,dict(a1,id='e',c=False)])
ent('ent-empty-condition','条件与前提矛盾：条件解释为空，不是成立',[a2])
op=s('open',{'F':True},[run('r',W,SAME)],c=True); mixed=s('m',{'F':True},[run('a',W,CROSS,c=False),run('b',W,SAME,c=True)]); 
ent('ent-unknown','没有列全执行，也没有看到违反：未知，不是否定',[op])
ent('ent-unknown-negative','目标为「否」时，同一系统也是未知',[op],w=False)
ent('ent-refuted','一个系统未知，另一个确是反例：否定',[op,dict(a2,c=True)])
ent('ent-refuted-negative','目标为「否」，看到违反就是反例，不论执行是否列全',[op,dict(a1,id='v')],w=False)
ent('ent-run-unknown','限制执行：条件成立的执行没有列全',[mixed],by=True)
ent('ent-run-member','限制执行：没有列出条件成立的执行，也没有说已列全，不能说为空',[s('n',{'F':True},[run('a',W,SAME,c=False)])],by=True)
ent('ent-run-complete','限制执行：执行已列全，条件从不成立，为空',[s('n',{'F':True},[run('a',W,SAME,c=False)],True)],by=True)
ent('ent-empty','没有相容系统：三者都为空',[dict(a1,holds={'F':False})])
def leg(i,what,e,x,y): M.append({'id':i,'task':'EB27','kind':'interval','what':what,'event':e,'before':x,'after':y})
leg('int-narrow','复核使区间从两边收窄','REVIEW',[0,5,5],[1,3,5]);leg('int-review-widens','复核不能使区间变宽','REVIEW',[1,3,5],[0,3,5])
leg('int-disagree','分歧使区间变宽','DISAGREEMENT',[1,3,5],[0,4,5]);leg('int-disagree-narrows','分歧不能使区间收窄','DISAGREEMENT',[0,4,5],[1,4,5])
leg('int-withdraw','撤回一个结论：分母与上界同减','WITHDRAWAL',[1,4,5],[1,3,4]);leg('int-withdraw-upper','撤回一个结论，上界不能多减','WITHDRAWAL',[1,4,5],[1,2,4])
leg('int-order','上界不能低于下界','VERSION',[0,5,5],[3,2,5])
def jn(i,what,rows): M.append({'id':i,'task':'EB27','kind':'joint','what':what,'rows':rows})
SR,IR,J1,UN=[True,'SUFFICIENT','REVIEWED'],[True,'INSUFFICIENT','REVIEWED'],[True,'SUFFICIENT','JUDGEMENT'],[None,'NONE',None]
jn('joint-agree','两份都复核为充分：进入下界',[[SR,SR]]);jn('joint-one','只有一份复核：不进入下界，留在上界',[[SR,J1]])
jn('joint-opposed','一份复核为充分，一份复核为不充分：两界都不收窄',[[SR,IR]]);jn('joint-insufficient','两份都复核为不充分：退出上界',[[IR,IR]])
jn('joint-value','两份的结论相反：都不进入下界',[[SR,[False,'SUFFICIENT','REVIEWED']]]);jn('joint-undetermined','一份未决：只计入「任一份」',[[SR,UN],[UN,UN]])
def pk(i,what,st,e): M.append({'id':i,'task':'EB28','kind':'package','stage':st,'what':what,'edits':e})
pk('pack-1','切分阶段的材料包',1,[]);pk('pack-2','编码阶段的材料包',2,[])
pk('x-pack-control','材料包标出对照',2,[[['items',0,'control'],True]]);pk('x-pack-id','材料包带有现象编号',2,[[['items',0,'id'],'PH-06']])
pk('x-pack-statement','材料包带有 EVAL 的转述',2,[[['items',0,'places',0,'locator'],E.pilot.material()['PH-06']['pool'][0]['statement']]])
pk('x-pack-grouping','切分阶段给出了条目的划分',1,[[['items'],[]]])
M.append({'id':'agree-same','task':'EB29','kind':'agreement','what':'同一份编码与自己比较：每级一致，没有退出','edits':[],'bundle':[]})
M.append({'id':'agree-differ','task':'EB29','kind':'agreement','what':'两份各有一条对方没有的事实，一处确定程度、一处结论、一处原因、一处主张不同；下级按上级一致的记录计算','bundle':[
 [['raw','facts',17,'quote'],'另一句完全不同的话'],[['raw','units',1,'conclusions',Q],{'value':'UNDETERMINED','why':'NO_STATEMENT','basis':[],'exhaustive':None,'support':{'sources':0,'families':0}}]],
 'edits':[[['facts','FCT-10','certainty'],'GENERALISED'],[['reasons',0,'reason'],'SEM_TERM'],[['reasons','+'],r_('EU-2',Q,'SRC_SILENT',[])],[['claims'],[L['claims'][1]]]]})
M.append({'id':'agree-ambiguous','task':'EB-F12','kind':'agreement','what':'同一来源的两条事实引文相同而判断不同：不能唯一匹配，单列并给出范围，不进入主要数字','edits':[],'bundle':[[['raw','facts',4,'quote'],raw['facts'][3]['quote']]],'both':True})
out={'schema':'eb-models/2','what':'合成的编码层、有限系统、区间与编码对，只检验规则，不含现实案例','base':BASE,'layer':{k:v for k,v in L.items()},'models':M}
for m in M: m['expect']=json.loads(json.dumps(E.model(P,m,(b,L))))
open('/home/user/fv-http/'+E.DIR+'models.json','w').write(json.dumps(out,ensure_ascii=False,indent=1)+'\n')
for m in M: print(m['id'],'|',m['what'],'|',json.dumps(m['expect'],ensure_ascii=False)[:420 if m['kind']!='agreement' else 1800])
