#!/bin/sh
# Fails unless every proof is closed and the main theorems rest only on the
# axioms VST itself uses (classical logic, extensionality, Dedekind reals).
set -e
cd "$(dirname "$0")/.."
if grep -rnE '\b(Admitted|admit|Axiom|Parameter)\b' theories --include=*.v | grep -v '^theories/Clight/'; then
  echo "check-assumptions: unfinished proof or axiom found" >&2; exit 1
fi
OUT=$(rocq top -q -Q _fvhttp FvHttp -Q theories FvHap -w -notation-overridden <<'V' 2>&1
Require FvHap.Verif.Verif_hex2i FvHap.Verif.Verif_ext FvHap.Verif.Verif_line FvHap.Verif.SameAsOriginal FvHap.Verif.Bridge FvHap.Verif.Verif_clen.
Print Assumptions FvHap.Verif.Verif_hex2i.body_hex2i.
Print Assumptions FvHap.Verif.Verif_ext.body_ext.
Print Assumptions FvHap.Verif.Verif_line.body_line.
Print Assumptions FvHap.Verif.SameAsOriginal.same_hex2i.
Print Assumptions FvHap.Verif.Bridge.c_line_ok.
Print Assumptions FvHap.Verif.Bridge.c_line_complete.
Print Assumptions FvHap.Verif.Verif_clen.body_clen.
V
)
ALLOWED='ClassicalDedekindReals.sig_not_dec|ClassicalDedekindReals.sig_forall_dec|Axioms.prop_ext|FunctionalExtensionality.functional_extensionality_dep|Classical_Prop.classic|Ensembles.Extensionality_Ensembles'
BAD=$(printf '%s\n' "$OUT" | grep -E '^[A-Za-z_][A-Za-z0-9_.]* :' | grep -vE "^($ALLOWED) :" || true)
if [ -n "$BAD" ] || printf '%s\n' "$OUT" | grep -q Error; then
  printf '%s\n' "$OUT" >&2; echo "check-assumptions: unexpected axioms" >&2; exit 1
fi
echo "check-assumptions: OK (7 theorems, VST's standard axioms only)"
