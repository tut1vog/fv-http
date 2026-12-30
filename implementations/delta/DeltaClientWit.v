(** * IV1076 (file DeltaClientWit): the premises of [DeltaClientRow] hold
      somewhere

    - [cm_tlr]: the stage functions [CM], whose trailer stage is the
      reference's own, satisfy [TlrReads];
    - [hello_row]: a client that wrote a chunked POST in two parts and then a
      GET wrote a [Row] of two messages;
    - [client_read]: in the run of [DeltaSeqWitHap.two_ways] on that client,
      HAProxy recorded the ends of the two messages where they are, and the
      request that it holds at the end says what the client's second says.
    A run of function models: no octet was sent to a real program.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReq HFOctets.
From FvHttp Require Import Exec.
From FvHttp Require Sound.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import IVHapCand HeadSpec HapNext.
From IVHF Require Import HapHF.
From Stdlib Require String.
From DMHaproxy Require Import HapProxy.
From IVDelta Require Import DeltaAnyStage DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqCut DeltaClientChunk DeltaClientRow.
From IVDelta Require DeltaPendWit DeltaSeqWitHap DeltaSeqJoint.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module HW := DeltaSeqWitHap.
Local Abbreviation p_one := DeltaPendWit.p_one.
Local Abbreviation e_now := DeltaPendWit.e_now.
Local Abbreviation top := IVHF.HapHFWitness.top.
Local Abbreviation kf := IVLife.HapServerWit.kf.

Lemma cm_tlr : TlrReads (whole0 unit CM).
Proof. intros t x ts H y. exact (cand_tlr_at t x ts H y). Qed.

(** ** The client's messages *)
Definition hello : bytes := Eval vm_compute in String.list_byte_of_string "hello".
Definition q_hello : request := let q := DeltaPendWit.q_chunked in mkRequest (req_method q) (req_target q) (req_version q) (req_fields q) hello [].
Definition u_hello : bytes := p_one ++ e_now.
Lemma spelled u q cl : exec_fuel strict (S (length u)) u = Ok (q, cl) [] -> ReqOctets strict u q cl.
Proof. intros H. apply Sound.exec_fuel_sound in H. apply req_octets in H as (u' & E & O). rewrite app_nil_r in E. subst u'. exact O. Qed.
Theorem hello_row : Row (u_hello ++ HW.p_two) [u_hello; HW.p_two] [q_hello; HW.q_two].
Proof.
  split; [|exists []; cbn [concat]; rewrite !app_nil_r; reflexivity].
  repeat constructor; try (eexists; eapply spelled; vm_compute; reflexivity); try (eexists; vm_compute; reflexivity); vm_compute; discriminate.
Qed.
Lemma goes_run x y : HW.Goes x y -> seq_run unit top CM kf 1024 p_one x -> seq_run unit top CM kf 1024 p_one y.
Proof. intros G R. induction G as [|y z _ IH S (D & _)]; [exact R|exact (SRS _ _ _ _ _ _ _ _ IH S D)]. Qed.

(** ** What HAProxy read of them *)
Theorem client_read : exists x1 x, seq_run unit top CM kf 1024 p_one x1 /\ HW.Goes x1 x /\ seq_run unit top CM kf 1024 p_one x /\
  c_had (h_c (hx_b unit x1)) = p_one /\ c_had (h_c (hx_b unit x)) = u_hello ++ HW.p_two /\
  ends unit x = [length u_hello; length (u_hello ++ HW.p_two)] /\ Holds_all unit HW.q_two (snd (c_at (h_c (hx_b unit x)))) /\ req_body q_hello = hello.
Proof.
  destruct HW.two_ways as (x1 & x2 & x3 & x & _ & _ & (G1 & V1 & _) & G2 & _ & G3 & _ & G4 & V4 & (_ & (Rn & Rd & Ru & _)) & _).
  assert (R1 : seq_run unit top CM kf 1024 p_one x1) by (exact (goes_run _ _ G1 (SR0 _ _ _ _ _ _))). pose proof (HW.goes_app _ _ _ (HW.goes_app _ _ _ G2 G3) G4) as G.
  pose proof (goes_run _ _ G R1) as R. exists x1, x. split; [exact R1|]. split; [exact G|]. split; [exact R|]. split; [exact (HW.sh_had _ _ _ _ _ _ _ _ V1)|]. pose proof (HW.sh_had _ _ _ _ _ _ _ _ V4) as Eh. split; [exact Eh|].
  split; [exact Ru|]. split; [|reflexivity].
  edestruct (row_says unit top top CM kf cm_ok cm_quiet cm_init cm_reads cm_tlr 1024 ltac:(vm_compute; discriminate) p_one ltac:(apply Nat.leb_le; vm_compute; reflexivity) _ _ _ hello_row x HW.p_two HW.q_two R) as (_ & H);
    [exists []; rewrite app_nil_r; exact Eh|rewrite Rn; reflexivity|rewrite Rn; reflexivity|exact Rd|exact H].
Qed.
