# Extracts every sentence with a BCP 14 keyword from an xml2rfc source,
# with its section number.  Usage: extract.py <rfc.xml> <out.json>
import re,sys,json
src=open(sys.argv[1]).read()
src=src.split(']>',1)[1]
kw=['MUST-NOT','SHOULD-NOT','SHALL-NOT','NOT-RECOMMENDED','MUST','SHOULD','MAY','REQUIRED','RECOMMENDED','OPTIONAL','SHALL']
for k in kw: src=src.replace('&'+k+';','\x01'+k.replace('-',' ')+'\x02')
# walk tokens
tok=re.compile(r'<section\b([^>]*)>|</section>|<t\b[^>]*>(.*?)</t>|<li\b[^>]*>(.*?)</li>',re.S)
stack=[];counters=[0];out=[]
inback=False
for m in tok.finditer(src):
    s=m.group(0)
    if s.startswith('<section'):
        attrs=m.group(1)
        t=re.search(r'title="([^"]*)"',attrs); a=re.search(r'anchor="([^"]*)"',attrs)
        counters[-1]+=1
        stack.append((counters[-1],t.group(1) if t else '',a.group(1) if a else ''))
        counters.append(0)
    elif s=='</section>':
        stack.pop();counters.pop()
    else:
        txt=m.group(2) or m.group(3) or ''
        if '\x01' not in txt: continue
        clean=re.sub(r'<[^>]+>','',txt); clean=re.sub(r'\s+',' ',clean).strip()
        for sent in re.split(r'(?<=[.;:])\s+(?=[A-Z\x01])',clean):
            for k in re.findall(r'\x01([A-Z ]+)\x02',sent):
                num='.'.join(str(c[0]) for c in stack)
                out.append({'sec':num,'title':stack[-1][1] if stack else '','kw':k,'text':sent.replace('\x01','').replace('\x02','')})
                break
json.dump(out,open(sys.argv[2],'w'),ensure_ascii=False,indent=0)
print(len(out))
