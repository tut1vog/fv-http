(** * Two joint runs, computed (support for SD140 in [SDTransJointH])

    Hop 2 of a joint run after [SDTransJoint.lift]: every forwarded
    request written and delivered ([hop2_s1]), then two reads by the RFC
    back end ([rd3], [hop2_fin]).  [h2_joint_run], [h3_joint_run]: on
    the runs of [H2Run] and [H3Run], with nginx as the intermediary
    ([ChainTrace.fwd_of]), the configuration holds ([rt_ok]), nginx
    accepts both requests ([ok_of]), every hop has 2 commits, and the
    back end reads both forwarded requests.  Evaluated by [vm_compute];
    kept out of the SD files so that the signature audit does not print
    the evaluated states. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec ReqFwd CompStream CompTrace InstH1 ChainTrace H2Chain H3Chain H2Run H3Run.
From FvHttp Require ReqFwdSp.
Import ListNotations.

Local Abbreviation avail3 := (avail byte qwrite request ReqFwdSp.qw_bytes_sp).

(** The back end of hop 2: one read, computed. *)
Definition rd3 (s : CompTrace.st byte qwrite request) : option (CompTrace.st byte qwrite request) :=
  if s_bclosed _ _ _ s then None else
  match spec_full_mr strict (avail3 s) with
  | MAcc q r c => Some (CompTrace.St _ _ _ (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) (s_dlv _ _ _ s)
                          (s_got _ _ _ s ++ [q]) (s_pos _ _ _ s + (length (avail3 s) - length r)) c)
  | _ => None
  end.


(** Hop 2 after the lift: every forwarded request delivered, then two reads. *)
Definition hop2_s0 (got : list request) (fw : request -> qwrite) : CompTrace.st byte qwrite request :=
  CompTrace.St _ _ _ (map fw got) [] false 0 [] 0 false.
Definition hop2_s1 (got : list request) (fw : request -> qwrite) : CompTrace.st byte qwrite request :=
  CompTrace.St _ _ _ (map fw got) [] false (length (wire _ _ _ ReqFwdSp.qw_bytes_sp (hop2_s0 got fw))) [] 0 false.
Definition hop2_fin (got : list request) (fw : request -> qwrite) : option (CompTrace.st byte qwrite request) :=
  match rd3 (hop2_s1 got fw) with Some s => rd3 s | None => None end.


Lemma h2_joint_run : exists S s3, run_d = Some S /\ rt_ok (h_ws S) /\
  forallb (ChainTrace.ok_of hostv_h2) (s_got _ _ _ (h_s2 S)) = true /\
  length (h_cm S) = 2 /\ length (s_got _ _ _ (h_s2 S)) = 2 /\
  hop2_fin (s_got _ _ _ (h_s2 S)) (fwd_of hostv_h2 true part_h2) = Some s3 /\ length (s_got _ _ _ s3) = 2.
Proof.
  destruct run_d_some as [S HS].
  assert (Rt : rt_ok (h_ws S)) by (vm_compute in HS; injection HS as <-; repeat constructor).
  assert (B : forallb (ChainTrace.ok_of hostv_h2) (s_got _ _ _ (h_s2 S)) && Nat.eqb (length (h_cm S)) 2 &&
              Nat.eqb (length (s_got _ _ _ (h_s2 S))) 2 &&
              match hop2_fin (s_got _ _ _ (h_s2 S)) (fwd_of hostv_h2 true part_h2) with
              | Some s3 => Nat.eqb (length (s_got _ _ _ s3)) 2 | None => false end = true)
    by (vm_compute in HS; injection HS as <-; vm_compute; reflexivity).
  destruct (hop2_fin (s_got _ _ _ (h_s2 S)) (fwd_of hostv_h2 true part_h2)) as [s3|] eqn:F; [|rewrite andb_false_r in B; discriminate B].
  apply andb_true_iff in B as [B L3]. apply andb_true_iff in B as [B L1]. apply andb_true_iff in B as [Ok L0].
  apply Nat.eqb_eq in L0, L1, L3. exists S, s3. auto 10.
Qed.

Lemma h3_joint_run : exists S s3, run3 = Some S /\ rt_ok (t_ws (j_h3 S)) /\
  forallb (ChainTrace.ok_of hostv3) (s_got _ _ _ (j_s2 S)) = true /\
  length (t_cm (j_h3 S)) = 2 /\ length (s_got _ _ _ (j_s2 S)) = 2 /\
  hop2_fin (s_got _ _ _ (j_s2 S)) (fwd_of hostv3 true part3) = Some s3 /\ length (s_got _ _ _ s3) = 2.
Proof.
  destruct run3_some as [S HS].
  assert (Rt : rt_ok (t_ws (j_h3 S))) by (vm_compute in HS; injection HS as <-; repeat constructor).
  assert (B : forallb (ChainTrace.ok_of hostv3) (s_got _ _ _ (j_s2 S)) && Nat.eqb (length (t_cm (j_h3 S))) 2 &&
              Nat.eqb (length (s_got _ _ _ (j_s2 S))) 2 &&
              match hop2_fin (s_got _ _ _ (j_s2 S)) (fwd_of hostv3 true part3) with
              | Some s3 => Nat.eqb (length (s_got _ _ _ s3)) 2 | None => false end = true)
    by (vm_compute in HS; injection HS as <-; vm_compute; reflexivity).
  destruct (hop2_fin (s_got _ _ _ (j_s2 S)) (fwd_of hostv3 true part3)) as [s3|] eqn:F; [|rewrite andb_false_r in B; discriminate B].
  apply andb_true_iff in B as [B L3]. apply andb_true_iff in B as [B L1]. apply andb_true_iff in B as [Ok L0].
  apply Nat.eqb_eq in L0, L1, L3. exists S, s3. auto 10.
Qed.
