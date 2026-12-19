#!/usr/bin/env python3
"""Compare the audits of the ported units with fv-nginx's recorded audits.

The baseline (audit-baseline.tsv) is fv-nginx's build-status.tsv at the ported
commit: per unit the build status, the audit verdict and the undeclared axioms
it reported.  Every unit must build, and its audit line from tools/audit.py
must give the same verdict and the same extra axioms; a unit fv-nginx never
recorded must audit `ok`.
usage: tools/check-audit.py _build/SUMMARY.tsv"""
import csv, os, sys

here = os.path.dirname(os.path.abspath(__file__))
base = {}
for row in csv.reader(open(os.path.join(here, "..", "audit-baseline.tsv")), delimiter="\t"):
    if row and not row[0].startswith("#") and row[0] != "id":
        base[row[0]] = (row[2], row[4], row[5] if len(row) > 5 else "")
bad = 0
for row in csv.reader(open(sys.argv[1]), delimiter="\t"):
    unit, status = row[0], row[1]
    audit = row[3:]  # nginx/<id>, verdict, n stmts, n closed, extra axioms
    verdict = audit[1] if len(audit) > 1 else "missing"
    extra = audit[4] if len(audit) > 4 else ""
    want = base.get(unit, ("pass", "ok", ""))
    got = (status, verdict, extra)
    note = "" if unit in base else " (no fv-nginx record: must be ok)"
    if got != want:
        bad += 1
        print(f"MISMATCH {unit}: got {got}, fv-nginx {want}{note}")
    else:
        print(f"same     {unit}: {status} {verdict} {extra}{note}")
sys.exit(1 if bad else 0)
