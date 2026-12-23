#!/bin/sh
# Fails unless every proof is closed and the main theorems rest only on the
# axioms VST itself uses (classical logic, extensionality, Dedekind reals).
# check-assumptions.sh semantics: the proofs about the C code alone, with
# neither fv-http nor the candidate adapter on the load path.
set -e
cd "$(dirname "$0")/.."
if grep -rnE '\b(Admitted|admit|Axiom|Parameter)\b' theories model bridge --include=*.v | grep -v '^theories/Clight/'; then
  echo "check-assumptions: unfinished proof or axiom found" >&2; exit 1
fi
ALLOWED='ClassicalDedekindReals.sig_not_dec|ClassicalDedekindReals.sig_forall_dec|Axioms.prop_ext|FunctionalExtensionality.functional_extensionality_dep|Classical_Prop.classic|Ensembles.Extensionality_Ensembles'
judge() { # what, output
  BAD=$(printf '%s\n' "$2" | grep -E '^[A-Za-z_][A-Za-z0-9_.]* :' | grep -vE "^($ALLOWED) :" || true)
  if [ -n "$BAD" ] || printf '%s\n' "$2" | grep -q Error; then
    printf '%s\n' "$2" >&2; echo "check-assumptions: unexpected axioms" >&2; exit 1
  fi
  echo "check-assumptions: OK ($1, VST's standard axioms only)"
}
if [ "${1:-}" = semantics ]; then
OUT=$(rocq top -q -Q _model HapFV -Q theories FvHap -w -notation-overridden <<'V' 2>&1
Require FvHap.Verif.Verif_hex2i FvHap.Verif.Verif_ext FvHap.Verif.Verif_line FvHap.Verif.SameAsOriginal FvHap.Verif.Verif_clen.
Require HapFV.HapBody HapFV.HapBodyObs FvHap.Verif.Verif_buf FvHap.Verif.Verif_size FvHap.Verif.Verif_chunk FvHap.Verif.Verif_chunks FvHap.Verif.Verif_data FvHap.Verif.BodyObs FvHap.Verif.DemuxObs.
Print Assumptions FvHap.Verif.Verif_hex2i.body_hex2i.
Print Assumptions FvHap.Verif.Verif_ext.body_ext.
Print Assumptions FvHap.Verif.Verif_line.body_line.
Print Assumptions FvHap.Verif.Verif_line.line_post_ret.
Print Assumptions FvHap.Verif.SameAsOriginal.same_hex2i.
Print Assumptions FvHap.Verif.Verif_clen.body_clen.
Print Assumptions FvHap.Verif.Verif_clen.clen_post_ret.
Print Assumptions FvHap.Verif.SameAsOriginal.same_buf.
Print Assumptions FvHap.Verif.SameAsOriginal.same_body.
Print Assumptions FvHap.Verif.Verif_buf.body_crlf.
Print Assumptions FvHap.Verif.Verif_size.body_parse_chunk_size.
Print Assumptions FvHap.Verif.Verif_chunk.body_parse_chunk.
Print Assumptions FvHap.Verif.Verif_chunks.body_parse_msg_chunks.
Print Assumptions FvHap.Verif.Verif_data.body_parse_msg_data.
Print Assumptions HapFV.HapBodyObs.run_ready.
Print Assumptions HapFV.HapBodyObs.run_fits.
Print Assumptions HapFV.HapBodyObs.call_extends.
Print Assumptions HapFV.HapBodyObs.wit_call.
Print Assumptions FvHap.Verif.BodyObs.data_pre.
Print Assumptions FvHap.Verif.BodyObs.data_run.
Print Assumptions FvHap.Verif.BodyObs.data_done.
Print Assumptions FvHap.Verif.BodyObs.ends_ok.
Print Assumptions FvHap.Verif.BodyObs.ends_err.
Print Assumptions FvHap.Verif.BodyObs.ends_limit.
Print Assumptions FvHap.Verif.DemuxObs.demux_body_pre.
Print Assumptions FvHap.Verif.DemuxObs.body_call.
Print Assumptions FvHap.Verif.DemuxObs.demux_body_step.
V
)
judge "the C code against model/, without fv-http: 27 theorems" "$OUT"; exit 0
fi
OUT=$(rocq top -q -Q _model HapFV -Q _fvhttp FvHttp -Q _bridge FvHapBridge -Q theories FvHap -w -notation-overridden <<'V' 2>&1
Require FvHap.Verif.Bridge.
Print Assumptions FvHap.Verif.Bridge.c_line_ok.
Print Assumptions FvHap.Verif.Bridge.c_line_complete.
Print Assumptions FvHap.Verif.Bridge.c_ext_cand.
Print Assumptions FvHap.Verif.Bridge.c_clen_cand.
V
)
judge "the candidate adapter: 4 theorems" "$OUT"
