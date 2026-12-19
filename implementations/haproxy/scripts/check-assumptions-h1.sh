#!/bin/sh
# Fails unless every proof under h1/theories is closed and the main lemmas
# rest only on CompCert's own parameters (external call semantics) and the
# standard classical axioms its library uses.
set -e
cd "$(dirname "$0")/../h1"
if grep -rnE '\b(Admitted|admit|Axiom|Parameter)\b' theories --include=*.v | grep -vE '^theories/(Scratch|Dbg)\.v'; then
  echo "check-assumptions-h1: unfinished proof or axiom found" >&2; exit 1
fi
OUT=$(rocq top -q -Q Clight FvH1.Clight -Q theories FvH1 -w -notation-overridden,-deprecated <<'V' 2>&1
Require FvH1.RqRun FvH1.HdA FvH1.Find FvH1.SetHdr FvH1.HdC FvH1.HdC2 FvH1.LastBase FvH1.LastLf FvH1.HdRunM FvH1.HdRun FvH1.H1Run FvH1.Epi FvH1.H1Main.
Print Assumptions FvH1.RqRun.run_ok.
Print Assumptions FvH1.HdA.step_hdrfirst.
Print Assumptions FvH1.HdA.step_hdrname.
Print Assumptions FvH1.HdA.step_hdrl1sp.
Print Assumptions FvH1.HdA.step_hdrl1lf.
Print Assumptions FvH1.HdA.step_hdrl1lws.
Print Assumptions FvH1.HdA.step_hdrval.
Print Assumptions FvH1.HdA.step_hdrval2.
Print Assumptions FvH1.HdA.step_hdrl2lf.
Print Assumptions FvH1.HdA.step_hdrl2lws.
Print Assumptions FvH1.Find.istfind_spec.
Print Assumptions FvH1.SetHdr.set_hdr_spec.
Print Assumptions FvH1.HdC.chain_ok.
Print Assumptions FvH1.HdC2.step_complete.
Print Assumptions FvH1.LastBase.tail_ok.
Print Assumptions FvH1.LastLf.add_ok.
Print Assumptions FvH1.LastLf.step_lastlf.
Print Assumptions FvH1.HdRunM.hinv_complete.
Print Assumptions FvH1.HdRun.run_ok.
Print Assumptions FvH1.HdRun.hdrs_ok.
Print Assumptions FvH1.H1Run.rq_hdrs_ok.
Print Assumptions FvH1.Epi.epi_ood.
Print Assumptions FvH1.Epi.epi_invalid.
Print Assumptions FvH1.Epi.epi_full.
Print Assumptions FvH1.Epi.epi_done.
Print Assumptions FvH1.H1Main.body_ok.
V
)
ALLOWED='ClassicalDedekindReals.sig_not_dec|ClassicalDedekindReals.sig_forall_dec|FunctionalExtensionality.functional_extensionality_dep|Classical_Prop.classic|Events.inline_assembly_sem|Events.external_functions_sem'
BAD=$(printf '%s\n' "$OUT" | grep -E '^[A-Za-z_][A-Za-z0-9_.]* :' | grep -vE "^($ALLOWED) :" || true)
if [ -n "$BAD" ] || printf '%s\n' "$OUT" | grep -q Error; then
  printf '%s\n' "$OUT" >&2; echo "check-assumptions-h1: unexpected axioms" >&2; exit 1
fi
echo "check-assumptions-h1: OK (26 lemmas, CompCert parameters and classical axioms only)"
