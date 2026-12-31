#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
: "${NGINX_SRC:?Set NGINX_SRC to the checked nginx 1.31.10 release}"
work=$(mktemp -d)
mkdir "$work/c" "$work/theories"
python3 "$here/extract.py" "$NGINX_SRC" "$work/c/Chain.c"
cp "$here"/*.v "$work/theories/"
cp "$root/implementations/nginx/proofs/ngx_http_create_request-proof/RunTo.v" "$work/theories/"
cp "$root/implementations/nginx/proofs/ngx_http_create_request-proof/ReqMem.v" "$work/theories/"
cp "$root/implementations/nginx/proofs/ngx_http_handler-proof/ClightDet.v" "$work/theories/"
cd "$work"
clightgen -o theories/ChainRaw.v c/Chain.c
clightgen -o theories/Recycle.v c/Recycle.c
python3 - "$here" <<'PY'
import json, re, sys
from pathlib import Path
for name in ('ChainRaw', 'Recycle'):
    ast = Path('theories', name + '.v').read_text()
    for field, value in [('arch', '"aarch64"'), ('abi', '"apple"'),
                         ('bitsize', '64'), ('normalized', 'false')]:
        if f'Definition {field} := {value}.' not in ast:
            raise SystemExit(f'{name}: unexpected Clight target or normalization ({field})')
statements = []
for f in sorted(Path(sys.argv[1]).glob('*.v')):
    src = f.read_text()
    if re.search(r'\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b', src):
        raise SystemExit(f'{f.name}: unfinished proof or axiom declaration')
    for name in re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)', src, re.M):
        statements.append({'file': f'theories/{f.name}', 'name': f'{f.stem}.{name}'})
Path('result.json').write_text(json.dumps({'id': 'iv-o606/output-chain',
    'type': 'contract', 'statements': statements}, indent=2) + '\n')
PY
for module in ChainRaw Recycle RunTo ReqMem ClightDet Effects SmallEffects PointerSlots TypedEffects ChainFrame RecycleFrame; do
  rocq compile -Q theories NginxFV "theories/$module.v"
done
python3 "$root/implementations/nginx/tools/audit.py" "$work"
printf 'Clight proof artifacts and assumption audit in %s\n' "$work"
