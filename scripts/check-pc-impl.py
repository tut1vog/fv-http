#!/usr/bin/env python3
"""PC112: check the implementation descriptors and the composition list.

Every implementation brought to a profile has
implementations/<id>/pc-source/impl.json (format pc-impl/1) and every
composition is in docs/pc-compositions.json.  Checks:

- the descriptor has every field (scripts/pcimpl.py REQUIRED), its id is
  its directory, the upstream commit is 40 hex digits, and the source
  audit's fingerprints.tsv names the same version and commit;
- config, input_domain, runtime and trust each give a text and the rows
  of docs/pc-evidence.tsv that carry them; each row exists, names the
  implementation, and carries a tag of its category (config: config;
  input_domain: domain or writes; runtime: runcond or domain; trust:
  trust, and is a difftest, review or assumption row);
- the claim is a claim row naming the implementation, and rests on every
  row the descriptor lists (deps and trust, transitively);
- the source audit's directory, document and model exist, the step
  relation is an Inductive of the model, and the connection rows exist
  and are not machine;
- the evidence theorems are Theorems or Lemmas of their modules, the
  implementation model and the connection model are Inductives, and the
  Rocq files counted for cost exist;
- a composition names known implementations, a composed claim, existing
  theorems, and discharging rows that discharge something;
- every claim of docs/pc-evidence.tsv is some descriptor's or
  composition's claim;
- PC-F26: the descriptor gives the tags its claims need
  (evidence.required_tags, each carried by some row about it), the
  premise names its theorems use (evidence.premise_names) and its version
  series (version_series: a row about a version names the version or the
  series);
- PC-F24: the descriptor's evidence and profile theorems are theorems of
  rows the claim rests on, its witness a theorem of one of the claim's
  witness rows; a composition's theorem is a theorem of a composed
  machine row on the claim's logical path, its witness a theorem of a
  composed witness row of the claim, and its discharging rows are
  exactly the discharging rows on the claim's logical path (the report
  shows these, so what it shows is what the list rests on);
- PC128: the observation (label and projection Definitions of the
  implementation model's module), the projection rows (machine rows the
  claim rests on or names as auxiliary) and the observation-choice rows
  (assumption rows tagged obs the claim rests on).

The descriptors only describe: no evidence level is read from them.

--src is where the Rocq sources are (default --root; PC125).

usage: check-pc-impl.py [--root DIR] [--src DIR]
"""
import argparse, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pcimpl  # noqa: E402


def check(root, impls=None, comps=None, ev=None, src=None):
    src = src or root
    impls = pcimpl.load_impls(root) if impls is None else impls
    comps = pcimpl.load_compositions(root) if comps is None else comps
    ev = pcimpl.load_evidence(root) if ev is None else ev
    errs = []
    if not impls:
        errs.append('no implementations/*/pc-source/impl.json')
    claims = set()
    for i, d in impls.items():
        miss = [k for k in pcimpl.REQUIRED if k not in d]
        if miss:
            errs.append(f'{i}: missing ' + ', '.join(miss))
            continue
        if d['format'] != 'pc-impl/1':
            errs.append(f'{i}: format must be pc-impl/1')
        if d.get('_dir') and d['id'] != d['_dir']:
            errs.append(f'{i}: id differs from its directory {d["_dir"]}')
        up = d['upstream']
        if not re.fullmatch(r'[0-9a-f]{40}', up.get('commit', '')):
            errs.append(f'{i}: upstream commit must be 40 hex digits')
        if not up.get('src_env'):
            errs.append(f'{i}: upstream src_env missing')
        sa = d['source_audit']
        fp = os.path.join(root, sa.get('dir', ''), 'fingerprints.tsv')
        if os.path.exists(fp):
            txt = open(fp).read()
            if d['version'] not in txt or up.get('commit', '-') not in txt:
                errs.append(f'{i}: fingerprints.tsv does not name version {d["version"]} and commit {up.get("commit")}')
        else:
            errs.append(f'{i}: {fp} missing')
        key = d['evidence'].get('impl_key', '')
        listed = set()
        for cat, tags in pcimpl.CATS.items():
            c = d[cat]
            if not isinstance(c, dict) or not c.get('text'):
                errs.append(f'{i}: {cat} needs a text')
                continue
            for r in c.get('rows', []):
                listed.add(r)
                if r not in ev:
                    errs.append(f'{i}: {cat} row {r} not in docs/pc-evidence.tsv')
                    continue
                if key not in ev[r]['impl']:
                    errs.append(f'{i}: {cat} row {r} is about {ev[r]["impl"]}, not {key}')
                if not set(pcimpl.lst(ev[r]['tags'])) & tags:
                    errs.append(f'{i}: {cat} row {r} carries none of the tags {sorted(tags)}')
                if cat == 'trust' and ev[r]['kind'] not in ('difftest', 'review', 'assumption'):
                    errs.append(f'{i}: trust row {r} is a {ev[r]["kind"]} row')
        if not d['config'].get('rows'):
            errs.append(f'{i}: no configuration row')
        for x in ('text',):
            if not d['build'].get(x):
                errs.append(f'{i}: build needs a text')
        for x in ('dir', 'doc', 'model'):
            if not os.path.exists(os.path.join(src if x == 'model' else root, sa.get(x, '\0'))):
                errs.append(f'{i}: source_audit {x} {sa.get(x)} does not exist')
        mp = os.path.join(src, sa.get('model', '\0'))
        if os.path.exists(mp) and not re.search(r'^\s*Inductive\s+' + re.escape(sa.get('step', '\0')) + r'\b',
                                                open(mp).read(), re.M):
            errs.append(f'{i}: {sa.get("step")} is not an Inductive of {sa["model"]}')
        for r in sa.get('conn_rows', []):
            if r not in ev:
                errs.append(f'{i}: connection row {r} not in docs/pc-evidence.tsv')
            elif ev[r]['kind'] == 'machine':
                errs.append(f'{i}: connection row {r} is machine: a source audit is review at most')
        for b in sa.get('body_evidence', []):
            if b.get('kind') == 'table':
                if not os.path.exists(os.path.join(root, b.get('file', '\0'))) or not b.get('prefix'):
                    errs.append(f'{i}: body_evidence table needs an existing file and a prefix')
            elif b.get('kind') != 'evidence':
                errs.append(f'{i}: body_evidence kind must be table or evidence')
        e = d['evidence']
        cl = e.get('claim')
        claims.add(cl)
        if cl not in ev or ev[cl]['kind'] != 'claim':
            errs.append(f'{i}: claim {cl} is not a claim row')
        else:
            if key not in ev[cl]['impl']:
                errs.append(f'{i}: claim {cl} is about {ev[cl]["impl"]}')
            below = pcimpl.claim_closure(ev, cl)['full']
            for r in sorted(listed):
                if r in ev and r not in below:
                    errs.append(f'{i}: claim {cl} does not rest on {r}, which the descriptor lists')
            wit = pcimpl.lst(ev[cl].get('witnesses', '-'))
            aux = pcimpl.lst(ev[cl].get('aux', '-'))
            for x in ('evidence_theorem', 'profile_theorem'):
                rs = pcimpl.row_of_theorem(ev, e.get(x, ''))
                if not any(r in below for r in rs):
                    errs.append(f'{i}: {x} {e.get(x)} is a theorem of no row claim {cl} rests on')
            if not any(r in wit for r in pcimpl.row_of_theorem(ev, e.get('witness', ''))):
                errs.append(f'{i}: witness {e.get("witness")} is a theorem of no witness row of {cl}')
            t = pcimpl.rocq_theorem(src, e.get('witness', ''))
            step = e.get('impl_model', '.').split('.')[-1]
            if t is None or not pcimpl.mentions(t[1], step):
                errs.append(f'{i}: the statement of witness {e.get("witness")} does not run {step} (PC128)')
            ob = d.get('observation')
            if not isinstance(ob, dict) or not ob.get('text'):
                errs.append(f'{i}: observation needs a text (PC128)')
            else:
                mod = e.get('impl_model', '.').split('.')[0]
                for x in ('label', 'projection'):
                    ref = ob.get(x, '')
                    if not ref.startswith(mod + '.') or not pcimpl.find_definition(src, ref):
                        errs.append(f'{i}: observation {x} {ref} is not a Definition of {mod}')
                if not ob.get('projection_rows'):
                    errs.append(f'{i}: no projection row (PC128)')
                for r in ob.get('projection_rows', []):
                    if r not in ev or ev[r]['kind'] != 'machine' or key not in pcimpl.families(ev[r]['impl'], {key}):
                        errs.append(f'{i}: projection row {r} is not a machine row about {key}')
                    elif r not in below and r not in aux:
                        errs.append(f'{i}: claim {cl} neither rests on nor names the projection row {r}')
                for r in ob.get('choice_rows', []):
                    if r not in ev or ev[r]['kind'] != 'assumption' or 'obs' not in pcimpl.lst(ev[r]['tags']):
                        errs.append(f'{i}: observation choice {r} is not an assumption row tagged obs')
                    elif r not in below:
                        errs.append(f'{i}: claim {cl} does not rest on the observation choice {r}')
        for au in e.get('audits', []):
            if not au.get('id') or not au.get('text') or not (('file' in au and '{ref}' in au.get('pattern', ''))
                                                              or ('baseline' in au and au['id'].endswith(':*'))):
                errs.append(f'{i}: audit {au.get("id")} needs id, text, and file with a {{ref}} pattern or a baseline (PC-F26)')
            elif not os.path.exists(os.path.join(src, au.get('file') or au.get('baseline'))):
                errs.append(f'{i}: audit {au["id"]}: {au.get("file") or au.get("baseline")} does not exist')
        rt = e.get('required_tags')
        if not isinstance(rt, list) or not rt:
            errs.append(f'{i}: evidence.required_tags must list the tags its claims need (PC-F26)')
        else:
            for t in rt:
                if not any(t in pcimpl.lst(r['tags']) and key in pcimpl.families(r['impl'], {key}) for r in ev.values()):
                    errs.append(f'{i}: required tag {t} is carried by no row about {key}')
        if not isinstance(e.get('premise_names'), list):
            errs.append(f'{i}: evidence.premise_names must be a list (PC122)')
        ser = d.get('version_series', '')
        if not ser.endswith('.x') or not d['version'].startswith(ser[:-1]):
            errs.append(f'{i}: version_series {ser!r} is not a series of version {d["version"]}')
        for r, row in ev.items():
            toks = re.split(r'[\s+]+', row['impl'])
            for n, t in enumerate(toks[:-1]):
                if t == key and re.match(r'\d', toks[n + 1]) and toks[n + 1] not in (d['version'], ser):
                    errs.append(f'{r}: names {key} {toks[n + 1]}, the descriptor pins {d["version"]} ({ser})')
        for x in ('evidence_theorem', 'profile_theorem', 'witness'):
            if not pcimpl.find_def(src, e.get(x, '')):
                errs.append(f'{i}: {x} {e.get(x)} is not a Theorem or Lemma')
        for x in ('impl_model', 'conn_model', 'profile'):
            if not pcimpl.find_ctor(src, e.get(x, '')):
                errs.append(f'{i}: {x} {e.get(x)} is not an Inductive')
        for f in e.get('rocq_files', []):
            if not os.path.exists(os.path.join(src, f)):
                errs.append(f'{i}: rocq file {f} does not exist')
        if not isinstance(e.get('tasks'), int) or e['tasks'] <= 0:
            errs.append(f'{i}: evidence.tasks must be a positive count')
    for c in comps:
        cid = c.get('id', '?')
        for p in c.get('parts', []):
            if p not in impls:
                errs.append(f'composition {cid}: unknown implementation {p}')
        if len(c.get('parts', [])) < 2:
            errs.append(f'composition {cid}: needs two parts')
        cl = c.get('claim')
        claims.add(cl)
        if cl not in ev or ev[cl]['kind'] != 'claim' or ev[cl]['scope'] != 'composed':
            errs.append(f'composition {cid}: claim {cl} is not a composed claim')
        for x in ('theorem', 'witness'):
            if not pcimpl.find_def(src, c.get(x, '')):
                errs.append(f'composition {cid}: {x} {c.get(x)} is not a Theorem or Lemma')
        if not pcimpl.find_ctor(src, c.get('profile', '')):
            errs.append(f'composition {cid}: profile {c.get("profile")} is not an Inductive')
        for r in c.get('discharging_rows', []):
            if r not in ev or not pcimpl.lst(ev[r].get('discharges', '-')):
                errs.append(f'composition {cid}: {r} discharges nothing')
        if cl in ev and ev[cl]['kind'] == 'claim':
            cc = pcimpl.claim_closure(ev, cl)
            rs = pcimpl.row_of_theorem(ev, c.get('theorem', ''))
            if not any(r in cc['logic'] and ev[r]['kind'] == 'machine' and ev[r]['scope'] == 'composed' for r in rs):
                errs.append(f'composition {cid}: theorem {c.get("theorem")} is a theorem of no composed machine row '
                            f'on the logical path of {cl}')
            wit = pcimpl.lst(ev[cl].get('witnesses', '-'))
            if not any(r in wit and ev[r]['scope'] == 'composed' for r in pcimpl.row_of_theorem(ev, c.get('witness', ''))):
                errs.append(f'composition {cid}: witness {c.get("witness")} is a theorem of no composed witness row of {cl}')
            t = pcimpl.rocq_theorem(src, c.get('witness', ''))
            for p in c.get('parts', []):
                step = impls.get(p, {}).get('evidence', {}).get('impl_model', '.').split('.')[-1]
                if p in impls and (t is None or not pcimpl.mentions(t[1], step)):
                    errs.append(f'composition {cid}: the statement of witness {c.get("witness")} does not run {step} (PC128)')
            on_path = pcimpl.dischargers(ev, cc['logic'])
            if set(c.get('discharging_rows', [])) != on_path:
                errs.append(f'composition {cid}: discharging_rows {" ".join(c.get("discharging_rows", []))}, '
                            f'the logical path of {cl} has {" ".join(sorted(on_path)) or "none"}')
            fam = pcimpl.families(ev[cl]['impl'], pcimpl.keys(impls))
            if fam != {impls[p]['evidence']['impl_key'] for p in c.get('parts', []) if p in impls}:
                errs.append(f'composition {cid}: claim {cl} is about {ev[cl]["impl"]}, not the parts')
    for r, d in ev.items():
        if d['kind'] == 'claim' and r not in claims:
            errs.append(f'claim {r} ({d["impl"]}) has no descriptor or composition')
    return errs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--src')
    a = ap.parse_args()
    errs = check(a.root, src=a.src)
    for e in errs:
        print('error: ' + e, file=sys.stderr)
    if errs:
        return 1
    impls = pcimpl.load_impls(a.root)
    print(f'pc-impl: {len(impls)} implementations ({", ".join(sorted(impls))}), '
          f'{len(pcimpl.load_compositions(a.root))} compositions')
    return 0


if __name__ == '__main__':
    sys.exit(main())
