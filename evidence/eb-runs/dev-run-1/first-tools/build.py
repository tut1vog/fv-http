"""EB42-EB44: the first coding under eb-method/1.1, built from the migrated round-2
coding and then edited unit by unit against the archived originals (edits.py).
Private: the content stays with the custodian until both commitments are public."""
import copy, json, os, sys
REPO = sys.argv[1] if len(sys.argv) > 1 else "/home/user/fv-http"
sys.path.insert(0, os.path.join(REPO, "scripts"))
os.chdir(REPO)
import eb_bundle as B, eb_freeze as F
HERE = os.path.dirname(os.path.abspath(__file__))
SALT = open(os.path.join(HERE, "salt"), "rb").read()

def load(f):
    return json.load(open(F.DIR + f))

main, ctl = load("trial-main.json"), F.renamed(load("trial-controls.json"), "c")
b = copy.deepcopy(main)
r, c = b["raw"], ctl["raw"]
for k in ("families", "sources", "texts"):                     # the same sources: keep one entry each
    have = {x["id"] for x in r[k]}
    r[k] += [x for x in c[k] if x["id"] not in have]
for k in ("reports", "systems", "executions", "facts", "excerpts", "phenomena", "units"):
    r[k] += c[k]
for k in ("parties", "assignments"):
    if isinstance(b.get(k), list):
        have = {json.dumps(x, sort_keys=True) for x in b[k]}
        b[k] += [x for x in ctl.get(k, []) if json.dumps(x, sort_keys=True) not in have]

# the archived originals, one text per source, with the range of materials.json
reg = {t["source"]: t for t in F.load(F.DIR + "texts.json")["texts"]}
m = F.materials()
want = {"FULL": "FULL", "SECTIONS": "PART"}
keep = []
for t in r["texts"]:
    if t["id"].endswith("-R"):
        continue
    g = reg[t["source"]]
    t.update(version=g["sha256"], retrieved=g["retrieved"], reading=g["reading"], sha256=g["sha256"], extraction=g["extraction"], range=want.get(m[t["source"]]["state"], "NONE"))
    keep.append(t)
r["texts"] = keep
text = {t["id"]: t["source"] for t in r["texts"]}
by_source = {t["source"]: t["id"] for t in r["texts"]}
for x in r["excerpts"]:                                         # the excerpts point at the original now
    x["text"] = x["text"][:-2] if x["text"].endswith("-R") else x["text"]

b["coding"] = {"coder": "P-EB", "grade": "DEVELOPMENT", "access": "ORIGINALS",
               "read": sorted(t["id"] for t in r["texts"] if t["range"] in ("FULL", "PART")),
               "labels": "EXPOSED", "labels_why": "第一编码者：编写过第二轮的编码与本轮的方法，见过 EVAL 的历史标签与已有结论；EU-08 的两点观察在编码之前写进了项目线程，登记在 materials.json 的 exposures"}
b["synthetic"], b["dataset"], b["claims_asserted"] = False, "EB-DEV", []
for p in b["parties"]:
    if p["id"] == "P-EB":
        p.update(model="Claude Opus 5.5（claude-opus-5-5）", note="EB 线程：契约作者、选材者、保管者与第一编码者。开发性重复编码，不满足 RQ-13")

items = {p: i for i, p in F.numbered(SALT).items()}
for p in r["phenomena"]:
    p["item"] = items[p["dev_overlap"][0]]

sys.path.insert(0, HERE)
import edits
b = edits.apply(b, F, B)
b = F.recount(b, "2026-12-23", "VERSION", "第一编码者按 eb-method/1.1 的可读范围重做")
out = os.path.join(HERE, "first.json")
with open(out, "w", encoding="utf-8") as f:
    f.write(json.dumps(b, ensure_ascii=False, indent=1) + "\n")
c_, errs = B.check(b)
for e in errs:
    print(*e)
print(len(errs), "errors;", "refused:" , F.ranges(b))
