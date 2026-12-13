# Extracts every sentence with a BCP 14 keyword from an rfc-editor HTML
# rendering, with its section number.  Usage: extract-html.py <rfc.html> <out.json>
#
# RFC 9114 and RFC 9204 have no xml2rfc source in a host this environment can
# reach (quicwg/base-drafts dropped the drafts when they were published), but
# the same repository's gh-pages branch carries the published HTML, which marks
# the keywords with <span class="bcp14"> and gives every block an id of the form
# section-<sec>-<n>.  Output schema matches extract3.py so that the classifier
# and the table generator are shared.
import re, sys, json

src = open(sys.argv[1], encoding='utf-8').read()

# Section titles: <section id="section-4.1"> … class="section-name selfRef">Title</a>
titles = {}
for m in re.finditer(r'<section id="section-([^"]+)">(.{0,600}?)'
                     r'class="section-name selfRef">(.*?)</a>', src, re.S):
    titles[m.group(1)] = re.sub(r'<[^>]+>', '', m.group(3)).strip()

src = re.sub(r'<span class="bcp14">([A-Z ]+)</span>',
             lambda m: '\x01' + m.group(1) + '\x02', src)

BLOCK = re.compile(r'<(p|li|dd|dt)\b[^>]*\bid="([^"]+)"[^>]*>(.*?)</\1>', re.S)

out = []
for m in BLOCK.finditer(src):
    bid, txt = m.group(2), m.group(3)
    if '\x01' not in txt or not bid.startswith('section-'):
        continue
    sec = bid[len('section-'):].rsplit('-', 1)[0]
    clean = re.sub(r'<[^>]+>', '', txt)
    clean = clean.replace('&#xa0;', ' ').replace('&nbsp;', ' ').replace('¶', '')
    clean = (clean.replace('&amp;', '&').replace('&lt;', '<')
                  .replace('&gt;', '>').replace('&quot;', '"'))
    clean = re.sub(r'\s+', ' ', clean).strip()
    for sent in re.split(r'(?<=[.;:])\s+(?=[A-Z\x01])', clean):
        for k in re.findall(r'\x01([A-Z ]+)\x02', sent):
            out.append({'sec': sec,
                        'title': titles.get(sec, ''),
                        'kw': k,
                        'text': sent.replace('\x01', '').replace('\x02', '')})
            break

json.dump(out, open(sys.argv[2], 'w'), ensure_ascii=False, indent=0)
print(len(out))
