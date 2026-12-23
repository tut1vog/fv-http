(** * HS81-HS90 (file HSProto): which formal protocol is the theorem about?

    The H1-v1 to H1-v8 domains were each defined by a list of conditions,
    and some of those conditions were safety assumptions in disguise.  This
    file asks the prior question: *what is the formal protocol*, stated
    without reference to the property to be proved, and what does the
    safety theorem look like on it.

    - [ProtoRecv], [ProtoExec] (HS83): the frozen protocol execution
      domain.  Its definition mentions **no safety condition at all**: the
      sender writes normative requests ([HSSpec.SpecSends], proved covered
      by the grammar-level sender [HSSend.RfcSends] in HS-II-B), the
      recipient is a member of the formalised RFC recipient family
      ([Spec.Profile] read through [ReqFwd.be_spec], with the
      whitespace-before-colon switch off), and the execution is H1-v8's
      ([HSCons.CStep]: writing, delivery, physical reading with arbitrary
      read-ahead, framing-driven commits, abort, close).
    - [proto_framing] (HS86, HS87): both recipient-side premises of H1-v8
      are *theorems* on this domain - [HSRecv.BoundaryOn] from
      HS-II-C's [HSRecv.be_spec_frames] and [HSRecv.frames_on_iff],
      [HSLife.RestStable] from HS-III-A's [HSExec.be_spec_prefix_stable].
      Nothing is assumed about the recipient beyond membership of the
      family.
    - [hs_proto_no] (HS89): the safety theorem on that domain, with no
      additional safety assumption.  This is as close to the original
      question as the present formalisation gets: it is a statement about
      the frozen formal protocol, not about every RFC-compliant execution.
    - [proto_model_permits_violation] (HS84): the execution model does not
      presuppose the conclusion.  Put a framing function outside the family
      in the same model - one that cuts every five bytes - and a reachable
      state has an observation without structural integrity.  So the
      conclusion comes from the framing obligation that the family
      satisfies, not from the shape of [CStep].
    - What is *not* settled is listed in the report (HS88): whether the
      family covers every protocol-allowed recipient (HS-O9), whether
      framing-driven consumption covers every compliant execution
      (HS-O15), the lifecycle still missing from the execution model
      (HS-O3, HS-O12), the faithfulness of the observation map (HS-O5),
      the grammar's correspondence to the ABNF (HS-O6), and the remaining
      tolerance switches (HS-O13).  The whitespace-before-colon switch is
      an instance condition of this domain, not a theorem. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn HSCons.
Import ListNotations.

(** ** HS83: the frozen protocol domain

    [ProtoRecv] is membership of the formalised RFC recipient family; the
    tolerance choices are free except for the whitespace-before-colon
    switch, which RFC 9112 5.1 forbids a server to accept. *)
Definition ProtoRecv (be : backend) : Prop :=
  exists q, ws_colon q = false /\ be = be_spec q.

Definition ProtoExec (t : cexec) : Prop :=
  forall k, k <= ce_n t ->
    Forall SpecSends (ce_ws t k) /\ ProtoRecv (ce_be t k) /\
    CReach (ce_ws t k) (ce_be t k) (ce_st t k).

Lemma proto_recv_lenient : ProtoRecv (be_spec lenient_req).
Proof. exists lenient_req. split; reflexivity. Qed.

(** ** HS86, HS87: the recipient premises of H1-v8 are theorems here *)
Theorem proto_framing be :
  ProtoRecv be -> BoundaryOn SpecSends be /\ RestStable be.
Proof.
  intros (q & Hw & ->). exact (be_spec_h1v8 q Hw).
Qed.

Theorem proto_in_h1v8 t : ProtoExec t -> H1v8 t.
Proof.
  intros C k Lk. destruct (C k Lk) as (Hws & Hr & HR).
  destruct (proto_framing (ce_be t k) Hr) as (Hbd & Hrs).
  split; [exact Hws|]. split; [exact Hbd|]. split; [exact Hrs|exact HR].
Qed.

(** ** HS89: the safety theorem on the frozen protocol domain

    No safety assumption appears in [ProtoExec]. *)
Theorem hs_proto_no : HSNo ProtoExec ce_n cobs.
Proof.
  intros t C. exact (hs_h1v8_no t (proto_in_h1v8 t C)).
Qed.

Corollary hs_proto_not_yes : ~ HSYes ProtoExec ce_n cobs.
Proof. apply hs_no_iff. exact hs_proto_no. Qed.

Theorem hs_proto_nonvacuous :
  ProtoExec t_v8 /\ (forall k, k <= ce_n t_v8 -> length (hr (cobs t_v8 k)) = 2) /\
  ~ ChainSmuggling (cobs t_v8) (ce_n t_v8).
Proof.
  assert (C : ProtoExec t_v8).
  { intros k _. cbn [ce_ws ce_be ce_st t_v8].
    split; [exact ws0_sends|]. split; [exact proto_recv_lenient|exact cs_full_reach]. }
  split; [exact C|]. destruct hs_h1v8_nonvacuous as (_ & Hlen & Hns).
  split; [exact Hlen|exact Hns].
Qed.

(** ** HS84: the execution model does not presuppose the conclusion

    [be_half] cuts the stream every five bytes.  It is a framing function
    like any other, so it fits [CStep]; it is not in the family, and it
    violates the framing obligation. *)
Theorem be_half_not_boundary : ~ BoundaryOn SpecSends be_half.
Proof.
  intros [_ Hbd].
  assert (He : be_half (msg_get ++ msg_get) = Some ([], [], [], skipn 5 (msg_get ++ msg_get)))
    by (unfold be_half; replace (5 <=? length (msg_get ++ msg_get)) with true
         by (symmetry; apply Nat.leb_le; vm_compute; lia); reflexivity).
  pose proof (Hbd msg_get msg_get [] [] [] _ msg_get_sends He) as Er.
  apply (f_equal (@length byte)) in Er. rewrite length_skipn, length_app in Er.
  revert Er. vm_compute. lia.
Qed.

Definition ch0 : cst :=
  CS (length (xs ws1)) (length (xs ws1)) (length (xs ws1)) 0 [] true.
Definition ch1 : cst :=
  CS (length (xs ws1)) (length (xs ws1)) (length (xs ws1)) 5 [5] true.
Definition cs_half : cst :=
  CS (length (xs ws1)) (length (xs ws1)) (length (xs ws1)) 10 [5; 10] true.

Lemma cs_half_reach : CReach ws1 be_half cs_half.
Proof.
  pose proof ws1_len as LN.
  assert (Eb1 : cbuf ws1 ch0 = xs ws1)
    by (unfold cbuf, ch0; cbn [c_pos c_read]; rewrite firstn_all; reflexivity).
  assert (Eb2 : cbuf ws1 ch1 = skipn 5 (xs ws1))
    by (unfold cbuf, ch1; cbn [c_pos c_read]; rewrite firstn_all; reflexivity).
  assert (R1 : CReach ws1 be_half (CS (length (xs ws1)) 0 0 0 [] true)).
  { eapply RNext; [apply RInit; reflexivity|].
    exact (CS_write ws1 be_half (CS 0 0 0 0 [] true) (length (xs ws1))
             eq_refl ltac:(cbn [c_sent]; lia)). }
  assert (R2 : CReach ws1 be_half (CS (length (xs ws1)) (length (xs ws1)) 0 0 [] true)).
  { eapply RNext; [exact R1|].
    exact (CS_deliver ws1 be_half (CS (length (xs ws1)) 0 0 0 [] true)
             (length (xs ws1)) eq_refl ltac:(cbn [c_deliv c_sent]; lia)). }
  assert (R3 : CReach ws1 be_half ch0).
  { eapply RNext; [exact R2|]. unfold ch0.
    exact (CS_read ws1 be_half (CS (length (xs ws1)) (length (xs ws1)) 0 0 [] true)
             (length (xs ws1)) eq_refl ltac:(cbn [c_read c_deliv]; lia)). }
  assert (R4 : CReach ws1 be_half ch1).
  { eapply RNext; [exact R3|].
    assert (E1 : ch1 = CS (c_sent ch0) (c_deliv ch0) (c_read ch0)
                   (c_pos ch0 + (length (cbuf ws1 ch0) - length (skipn 5 (cbuf ws1 ch0))))
                   (c_ends ch0
                      ++ [c_pos ch0
                          + (length (cbuf ws1 ch0) - length (skipn 5 (cbuf ws1 ch0)))])
                   true).
    { rewrite Eb1. unfold ch0, ch1. cbn [c_sent c_deliv c_read c_pos c_ends app].
      rewrite length_skipn.
      replace (0 + (length (xs ws1) - (length (xs ws1) - 5))) with 5 by lia. reflexivity. }
    rewrite E1.
    apply (CS_commit ws1 be_half ch0 [] [] [] (skipn 5 (cbuf ws1 ch0))); [reflexivity|].
    rewrite Eb1. unfold be_half.
    replace (5 <=? length (xs ws1)) with true by (symmetry; apply Nat.leb_le; lia).
    reflexivity. }
  eapply RNext; [exact R4|].
  assert (E2 : cs_half = CS (c_sent ch1) (c_deliv ch1) (c_read ch1)
                 (c_pos ch1 + (length (cbuf ws1 ch1) - length (skipn 5 (cbuf ws1 ch1))))
                 (c_ends ch1
                    ++ [c_pos ch1
                        + (length (cbuf ws1 ch1) - length (skipn 5 (cbuf ws1 ch1)))])
                 true).
  { rewrite Eb2. unfold ch1, cs_half. cbn [c_sent c_deliv c_read c_pos c_ends app].
    rewrite !length_skipn.
    replace (5 + (length (xs ws1) - 5 - (length (xs ws1) - 5 - 5))) with 10 by lia.
    reflexivity. }
  rewrite E2.
  apply (CS_commit ws1 be_half ch1 [] [] [] (skipn 5 (cbuf ws1 ch1))); [reflexivity|].
  rewrite Eb2. unfold be_half. rewrite length_skipn.
  replace (5 <=? length (xs ws1) - 5) with true by (symmetry; apply Nat.leb_le; lia).
  reflexivity.
Qed.

Lemma cpi_cs_half : cpi ws1 cs_half = xpi ws1 s_half.
Proof. reflexivity. Qed.

Theorem proto_model_permits_violation :
  Forall SpecSends ws1 /\ CReach ws1 be_half cs_half /\
  ~ BoundaryOn SpecSends be_half /\ ~ HopSI (cpi ws1 cs_half).
Proof.
  split; [exact ws1_sends|]. split; [exact cs_half_reach|].
  split; [exact be_half_not_boundary|].
  rewrite cpi_cs_half. exact (proj2 (proj2 xpi_can_violate)).
Qed.
