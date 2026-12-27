#!/bin/sh
# Fails unless every proof under h1/theories and h1/bridge is closed and the main lemmas
# rest only on CompCert's own parameters (external call semantics) and the
# standard classical axioms its library uses.
set -e
cd "$(dirname "$0")/../h1"
if grep -rnE '\b(Admitted|admit|Axiom|Parameter)\b' theories bridge --include=*.v | grep -vE '^theories/(Scratch|Dbg)\.v'; then
  echo "check-assumptions-h1: unfinished proof or axiom found" >&2; exit 1
fi
OUT=$(rocq top -q -Q Clight FvH1.Clight -Q theories FvH1 -Q _model HapFV -Q _fvhttp FvHttp -Q _bridge FvHapBridge -Q bridge FvH1B -w -notation-overridden,-deprecated <<'V' 2>&1
Require FvH1.RqRun FvH1.HdA FvH1.Find FvH1.SetHdr FvH1.HdC FvH1.HdC2 FvH1.LastBase FvH1.LastLf FvH1.HdRunM FvH1.HdRun FvH1.H1Run FvH1.Epi FvH1.H1Main FvH1.MachExt FvH1.MachRun FvH1.MachSim FvH1.MachStage FvH1.MachObs FvH1.MachWit FvH1.MachBuf FvH1.MachCnt FvH1.MachInc FvH1.MachCatch FvH1.MachIncWit FvH1.MachDemux FvH1.MachFinal.
Require FvH1B.HeadMain FvH1B.HeadWit FvH1B.HeadCon FvH1B.MachStop FvH1B.HeadInc FvH1B.HeadTwo.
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
Print Assumptions FvH1.MachExt.mrun_ext.
Print Assumptions FvH1.MachExt.hcomplete_ext.
Print Assumptions FvH1.MachRun.lstep_ext.
Print Assumptions FvH1.MachSim.hrun_ext.
Print Assumptions FvH1.MachSim.hrun_bits.
Print Assumptions FvH1.MachSim.hrun_total.
Print Assumptions FvH1.MachStage.HW_good.
Print Assumptions FvH1.MachStage.HW_own.
Print Assumptions FvH1.MachStage.TW_own.
Print Assumptions FvH1.MachStage.mach_ok.
Print Assumptions FvH1.MachStage.mach_fun.
Print Assumptions FvH1.MachStage.mach_total.
Print Assumptions FvH1.MachStage.body_head.
Print Assumptions FvH1.MachObs.mach_result.
Print Assumptions FvH1.MachObs.mach_finished.
Print Assumptions FvH1.MachObs.mach_streamed.
Print Assumptions FvH1.MachObs.mach_progress.
Print Assumptions FvH1.MachObs.mach_fit.
Print Assumptions FvH1.MachObs.mach_ready.
Print Assumptions FvH1.MachWit.wit_cfg.
Print Assumptions FvH1.MachWit.mach_head_ex.
Print Assumptions FvH1.MachWit.mach_live.
Print Assumptions FvH1.MachWit.mach_run.
Print Assumptions FvH1.MachBuf.HW_table.
Print Assumptions FvH1.MachBuf.fpost_buffer.
Print Assumptions FvH1.MachBuf.fields_read.
Print Assumptions FvH1.MachBuf.body_fields.
Print Assumptions FvH1.MachBuf.head_return.
Print Assumptions FvH1.MachCnt.HW_cnt.
Print Assumptions FvH1.MachInc.mcall_cases.
Print Assumptions FvH1.MachInc.mach_inc_ok.
Print Assumptions FvH1.MachCatch.mach_quiet_ok.
Print Assumptions FvH1.MachCatch.mach_catchup.
Print Assumptions FvH1.MachCatch.mcall_total.
Print Assumptions FvH1.MachCatch.mcall_fun.
Print Assumptions FvH1.MachCatch.mach_wait_not_done.
Print Assumptions FvH1.MachCatch.mcall_cnt.
Print Assumptions FvH1B.MachStop.mach_stops.
Print Assumptions FvH1.MachIncWit.conn_cfg.
Print Assumptions FvH1.MachIncWit.conn_twice.
Print Assumptions FvH1.MachIncWit.resumed.
Print Assumptions FvH1.MachIncWit.cut_in_line.
Print Assumptions FvH1.MachIncWit.delayed.
Print Assumptions FvH1.MachIncWit.not_prompt.
Print Assumptions FvH1.MachIncWit.wit_cnt.
Print Assumptions FvH1.MachIncWit.rewritten.
Print Assumptions FvH1.MachDemux.mach_demux.
Print Assumptions FvH1.MachDemux.mach_comes_back.
Print Assumptions FvH1.MachDemux.mach_demux_done.
Print Assumptions FvH1.MachDemux.mach_demux_same.
Print Assumptions FvH1.MachDemux.call_fresh.
Print Assumptions FvH1.MachDemux.run_ok.
Print Assumptions FvH1.MachDemux.run_ok_recvd.
Print Assumptions FvH1.MachDemux.run_refused.
Print Assumptions FvH1.MachDemux.run_limited.
Print Assumptions FvH1.MachDemux.run_cut.
Print Assumptions FvH1.MachDemux.run_no_stream.
Print Assumptions FvH1.MachDemux.run_undone.
Print Assumptions FvH1.MachDemux.room_choice.
Print Assumptions FvH1.MachFinal.mach_reports.
Print Assumptions FvH1.MachFinal.mach_history.
Print Assumptions FvH1.MachFinal.mach_returned.
Print Assumptions FvH1.MachFinal.mach_quiet_exact.
Print Assumptions FvH1.MachFinal.mach_quiet_same.
Print Assumptions FvH1.MachFinal.in_one.
Print Assumptions FvH1.MachFinal.in_pieces.
Print Assumptions FvH1.MachFinal.counted.
Print Assumptions FvH1.MachFinal.no_body.
Print Assumptions FvH1.MachFinal.reported_not_returned.
Print Assumptions FvH1.MachFinal.body_refused.
Print Assumptions FvH1.MachFinal.trailer_refused.
Print Assumptions FvH1.MachFinal.body_limited.
Print Assumptions FvH1B.HeadMain.mach_reads.
Print Assumptions FvH1B.HeadMain.mach_flags.
Print Assumptions FvH1B.HeadWit.ref_read.
Print Assumptions FvH1B.HeadWit.ref_post.
Print Assumptions FvH1B.HeadWit.ref_reads.
Print Assumptions FvH1B.HeadWit.ref_flags.
Print Assumptions FvH1B.HeadWit.ref_done.
Print Assumptions FvH1B.HeadCon.connect_differs.
Print Assumptions FvH1B.HeadInc.mach_inc_reads.
Print Assumptions FvH1B.HeadInc.mach_inc_flags.
Print Assumptions FvH1B.HeadInc.mach_init.
Print Assumptions FvH1B.HeadInc.mach_inc_stops.
Print Assumptions FvH1B.HeadInc.mach_premises.
Print Assumptions FvH1B.HeadTwo.two_on_machine.
V
)
ALLOWED='ClassicalDedekindReals.sig_not_dec|ClassicalDedekindReals.sig_forall_dec|FunctionalExtensionality.functional_extensionality_dep|Classical_Prop.classic|Events.inline_assembly_sem|Events.external_functions_sem'
BAD=$(printf '%s\n' "$OUT" | grep -E '^[A-Za-z_][A-Za-z0-9_.]* :' | grep -vE "^($ALLOWED) :" || true)
if [ -n "$BAD" ] || printf '%s\n' "$OUT" | grep -q Error; then
  printf '%s\n' "$OUT" >&2; echo "check-assumptions-h1: unexpected axioms" >&2; exit 1
fi
echo "check-assumptions-h1: OK (112 lemmas, CompCert parameters and classical axioms only)"
