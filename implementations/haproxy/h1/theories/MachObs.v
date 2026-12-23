(** * IV109: the theorems on runs, for the label machine's stages

    [HapObs] is about any stages that meet [StagesOk]; these are its
    theorems for [mach_stages], with the premise removed by [mach_ok].
    [mach_result] compares two runs that have both finished: it does not
    say that a run finishes, for any input or arrival. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From compcert Require Import Integers.
From FvH1 Require Import Mach Mach MachC MachStage.
From HapFV Require Import HapState HapObs HapBody HapBodyObs.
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

(** IV119: what the header stage leaves fits the C fields, and it never
    leaves both H1_MF_CHNK and H1_MF_CLEN: with a Transfer-Encoding the
    parser refuses a Content-Length ([ltail]), and the checks that go on
    without a body clear both.  So the premise that the body contracts have
    of the header stage holds for the C program's label machine. *)
Theorem mach_fit : HeadFit mach_stages.
Proof.
  intros x n st fl len l fs H. cbn [st_head MachStage.mach_stages] in H. destruct x as [|a x]; [discriminate H|].
  apply mach_head_ne in H; [|discriminate]. destruct H as (n1 & n2 & H).
  assert (Px : (0 < nb (map o2b (a :: x)))%Z) by (rewrite nb_map; cbn [length]; lia).
  pose proof (HW_good g OK _ n1 n2 Px) as G. destruct (HW g _ n1 n2) as [rv zst p f cl bl err sl0|zst p f cl bl k tbl sl0|];
    cbn [proj_head] in H; [destruct err; discriminate| |discriminate].
  cbn [fgood] in G. destruct G as (_ & _ & Gs). injection H as E.
  assert (F32 : (n_fl f < 2 ^ 32)%N) by (unfold n_fl; pose proof (Int.unsigned_range f) as U; change Int.modulus with (2 ^ 32)%Z in U; lia).
  assert (L64 : (n_len cl < 2 ^ 64)%N) by (unfold n_len; pose proof (Int64.unsigned_range cl) as U; change Int64.modulus with (2 ^ 64)%Z in U; lia).
  destruct (p_head P _ _ _ _); [| |discriminate]; injection E as _ _ <- <- _ _.
  - split; [exact F32|]. split; [exact L64|]. rewrite !hflag_iand by reflexivity.
    destruct Gs as [(_ & _ & G & _)|(_ & G & _)]; intros C; [exact G|]. change (Z.of_N F_CHNK) with 2%Z in C. congruence.
  - split; [|split; [reflexivity|]].
    + eapply N.le_lt_trans; [|exact F32]. apply N.ldiff_le. apply N.bits_inj. intros i. rewrite !N.ldiff_spec, N.bits_0. destruct (N.testbit (n_fl f) i), (N.testbit 3 i); reflexivity.
    + intros C. exfalso. unfold hflag in C. apply negb_true_iff, N.eqb_neq in C. apply C. apply N.bits_inj. intros i.
      rewrite N.land_spec, N.ldiff_spec, N.bits_0. destruct i as [|[p0|p0|]]; cbn [N.testbit Pos.testbit]; rewrite ?andb_false_r; reflexivity.
Qed.

(** So in the body of a request that these stages began, the request is one
    the contract of [h1_parse_msg_data] is about. *)
Theorem mach_ready b h q : HapRun mach_stages (hapreq0 b) h q -> in_body (q_state q) ->
  BReady q /\ (q_flags q < 2 ^ 32)%N /\ (q_curr q < 2 ^ 64)%N.
Proof.
  intros R B. split; [exact (run_ready mach_stages (mach_ok g P OK) mach_fit b h q R B)|exact (run_fits mach_stages mach_fit b h q R)].
Qed.
End OBS.
