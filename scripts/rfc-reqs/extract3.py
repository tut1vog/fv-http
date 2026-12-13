# Extracts every sentence with a BCP 14 keyword from an xml2rfc v3 source,
# with its section number.  Usage: extract3.py <rfc.xml> <out.json>
#
# The v2 sources of RFC 9110/9111/9112 spell the keywords as entities and
# carry section titles in attributes; the v3 sources of RFC 9113 and
# RFC 7541 use <bcp14> elements and a <name> child, so they need their own
# reader.  Everything downstream (classify.py's table) is shared.
import re, sys, json

src = open(sys.argv[1], encoding='utf-8').read()
src = src.split('<middle>', 1)[1].split('</middle>', 1)[0]
if '<bcp14>' in src:
    src = re.sub(r'<bcp14>([A-Z ]+)</bcp14>',
                 lambda m: '\x01' + m.group(1) + '\x02', src)
else:
    # RFC 7541's source spells the keywords in plain text.
    KW = ['MUST NOT', 'SHOULD NOT', 'SHALL NOT', 'NOT RECOMMENDED',
          'MUST', 'SHOULD', 'MAY', 'REQUIRED', 'RECOMMENDED', 'OPTIONAL',
          'SHALL']
    src = re.sub('|'.join(r'\b' + k.replace(' ', r'\s+') + r'\b' for k in KW),
                 lambda m: '\x01' + re.sub(r'\s+', ' ', m.group(0)) + '\x02', src)

tok = re.compile(
    r'<section\b([^>]*)>|</section>|<name>(.*?)</name>'
    r'|<t\b[^>]*>(.*?)</t>|<li\b[^>]*>(.*?)</li>|<dd\b[^>]*>(.*?)</dd>', re.S)

stack = []          # (ordinal, title)
counters = [0]
out = []
for m in tok.finditer(src):
    s = m.group(0)
    if s.startswith('<section'):
        counters[-1] += 1
        stack.append([counters[-1], ''])
        counters.append(0)
    elif s == '</section>':
        if stack:
            stack.pop()
            counters.pop()
    elif s.startswith('<name>'):
        if stack:
            stack[-1][1] = re.sub(r'<[^>]+>', '', m.group(2)).strip()
    else:
        txt = m.group(3) or m.group(4) or m.group(5) or ''
        if '\x01' not in txt:
            continue
        clean = re.sub(r'<[^>]+>', '', txt)
        clean = clean.replace('&#xa0;', ' ').replace('&nbsp;', ' ')
        clean = (clean.replace('&amp;', '&').replace('&lt;', '<')
                      .replace('&gt;', '>').replace('&quot;', '"'))
        clean = re.sub(r'\s+', ' ', clean).strip()
        for sent in re.split(r'(?<=[.;:])\s+(?=[A-Z\x01])', clean):
            for k in re.findall(r'\x01([A-Z ]+)\x02', sent):
                num = '.'.join(str(c[0]) for c in stack)
                out.append({'sec': num,
                            'title': stack[-1][1] if stack else '',
                            'kw': k,
                            'text': sent.replace('\x01', '').replace('\x02', '')})
                break

json.dump(out, open(sys.argv[2], 'w'), ensure_ascii=False, indent=0)
print(len(out))
