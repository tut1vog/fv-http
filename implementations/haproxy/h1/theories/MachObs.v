(** * IV109: the theorems on runs, for the label machine's stages

    [HapObs] is about any stages that meet [StagesOk]; these are its
    theorems for [mach_stages], with the premise removed by [mach_ok].
    [mach_result] compares two runs that have both finished: it does not
    say that a run finishes, for any input or arrival. *)
From Stdlib Require Import List.
From FvH1 Require Import MachStage.
From HapFV Require Import HapState HapObs.
Import ListNotations.

Section OBS.
Variables (g : mcfg) (P : mpost).
Hypothesis OK : mcfg_ok g.
Local Notation mach_stages := (mach_stages g P).

Theorem mach_result b1 h1 q1 b2 h2 q2 z1 z2 :
  HapRun mach_stages (hapreq0 b1) h1 q1 -> q_state q1 = MDone -> HapRun mach_stages (hapreq0 b2) h2 q2 -> q_state q2 = MDone ->
  b1 ++ h_recvd h1 ++ z1 = b2 ++ h_recvd h2 ++ z2 ->
  h_used h1 = h_used h2 /\ q_line q1 = q_line q2 /\ q_hdrs q1 = q_hdrs q2 /\ q_flags q1 = q_flags q2 /\
  q_data q1 = q_data q2 /\ q_tlrs q1 = q_tlrs q2.
Proof. exact (hrun_result mach_stages (mach_ok g P OK) b1 h1 q1 b2 h2 q2 z1 z2). Qed.

Theorem mach_finished b h q : HapRun mach_stages (hapreq0 b) h q -> q_state q = MDone ->
  exists c w st len l, HHead mach_stages c st (q_flags q) len l (q_hdrs q) /\ q_line q = Some l /\
    h_used h = c ++ w /\ b ++ h_recvd h = c ++ w ++ q_buf q /\ HBody mach_stages (q_flags q) len st w (q_data q) (q_tlrs q).
Proof. exact (hrun_done mach_stages (mach_ok g P OK) b h q). Qed.

Theorem mach_progress b h q : HapRun mach_stages (hapreq0 b) h q -> q_err q = None -> q_state q <> MDone ->
  exists e q', HStage mach_stages q e q' /\ hev_call e = true.
Proof. exact (hstage_progress mach_stages b h q (mach_ok g P OK) (mach_total g P OK)). Qed.

Theorem mach_streamed b h q : HapRun mach_stages (hapreq0 b) h q ->
  q_data q <> [] \/ (forall k, q_state q <> MHdr k) -> q_line q <> None.
Proof. exact (hrun_streamed mach_stages (mach_ok g P OK) b h q). Qed.
End OBS.
