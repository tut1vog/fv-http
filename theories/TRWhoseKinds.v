(** * SD-2.0: grounds for whose a response is, by version (SD2-F38)

    What stands before a server and speaks HTTP/1.1 takes the [n]th response
    for the [n]th request ([Takes1]); in HTTP/2 and HTTP/3 it takes a
    response for the request on its stream ([Takes_]).
    - [takes1_ok], [takes2_ok], [takes3_ok]: these are such rules as
      [TRWhose] asks for.
    - [first1], [first2]: in every execution over HTTP/1.1 or HTTP/2 a
      response is in sight only where its request had been sent.  So whose
      it is, by the intermediary's own records, is settled before it can be
      given.  Over HTTP/3 this is not so ([not_first3]).
    - [true2], [told2]; [true3], [told3]: on HTTP/2 the rule is what the
      connection says; on HTTP/3 it is where both ends read alike. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXBack HFXBackH1 HFXBackH2 HFXBackH3 HFXH3Free HFXH3Life TRSafe TRCommon TROrigin TRStreams TRVia2 TRConn3 TRCross TRTalk TRBack TRBackKinds TRWhose.
From FvHttp Require HFHpack HFXBackEx.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition Takes1 (l : list qinst) (r : rsp1) (a : qinst) : Prop := nth_error l (r1_for r) = Some a.
Definition Takes_ (l : list request2) (r : response2) (a : request2) : Prop := In a l /\ q2_stream a = p2_stream r.

Lemma qinsts_len : forall qs us i a, length qs = length us -> length (qinsts i a qs us) = length qs.
Proof. induction qs as [|q qs IH]; intros [|u us] i a L; try discriminate L; [reflexivity|]. cbn [qinsts length]. f_equal. apply IH. now injection L. Qed.
Section One.
Variables (cu : ccfg) (su : scfg).
Theorem takes1_ok : Takes_ok (h1_back cu su) Takes1.
Proof. constructor; [intros l l' r a N; exact (HFXProxy.nth_kept _ _ _ _ N)|unfold Takes1; intros; congruence]. Qed.
Theorem first1 : Asked_first (h1_back cu su) Takes1.
Proof.
  intros l [k s] r C (N & _). apply conn_h1 in C. rewrite asks_h1. destruct (begun_sent _ _ _ _ _ C) as (us & L & E & _).
  assert (Lt : r1_for r < length (begun l)) by (rewrite E, qinsts_len by exact L; apply nth_error_Some; cbn [fst] in N; congruence).
  destruct (nth_error (begun l) (r1_for r)) as [a|] eqn:Na; [|apply nth_error_None in Na; lia]. exists a. split; [exact (nth_error_In _ _ Na)|exact Na].
Qed.
End One.
Section Two.
Variables (F : front) (d0 : f_st F) (pol : HFHpack.policy) (limit : Z).
Local Abbreviation B := (h2_back pol limit).
Variable G : plan F B.
Theorem takes2_ok : Takes_ok B Takes_.
Proof. constructor; [intros l l' r a [I E]; split; [apply in_or_app; auto|exact E]|]. intros l s r a a' _ [_ E] [_ E']. cbn. congruence. Qed.
Theorem first2 : Asked_first B Takes_.
Proof. intros l s r C S. destruct (shown2_asked _ _ _ _ _ C S) as (a & I & E). exists a. split; [exact I|split; [exact I|exact E]]. Qed.
Lemma rec2 t s h o : BRun G d0 t s -> (Whose F B Takes_ t h o <-> SentB F B (req_at : _ -> @spot line2) t (tk_conn h) (req_at (p2_stream (tk_rs h), 0)) o).
Proof.
  intros R. split.
  - intros (x & I & C & [_ E] & O). exists x. split; [exact I|]. split; [exact C|]. split; [cbn; now rewrite E|exact O].
  - intros (x & I & C & E & O). exists x. split; [exact I|]. split; [exact C|]. split; [|exact O]. split; [|unfold req_at in E; cbn in E; congruence]. rewrite <- (sends_asked _ _ _ _ _ _ _ R). apply in_map, filter_In. split; [exact I|now apply Nat.eqb_eq].
Qed.
Theorem true2 t s : BRun G d0 t s -> True_to F B Takes_ Conn2 req_at rsp_at t.
Proof. intros R k h o N W. exact (proj2 (for_two _ _ _ _ _ _ _ _ _ _ R N) (proj1 (rec2 _ _ _ _ R) W)). Qed.
Theorem told2 t s : BRun G d0 t s -> Told_by F B Takes_ Conn2 req_at rsp_at t.
Proof. intros R k h o N W. exact (proj2 (rec2 _ _ _ _ R) (proj1 (for_two _ _ _ _ _ _ _ _ _ _ R N) W)). Qed.
End Two.
Section Three.
Variables (F : front) (d0 : f_st F).
Local Abbreviation B := h3_back.
Variable G : plan F B.
Theorem takes3_ok : Takes_ok B Takes_.
Proof. constructor; [intros l l' r a [I E]; split; [apply in_or_app; auto|exact E]|]. intros l s r a a' _ [_ E] [_ E']. cbn. congruence. Qed.
Theorem not_first3 : ~ Asked_first B Takes_.
Proof. intros A. destruct HFXBackEx.unasked as (s & C & S & E). destruct (A _ _ _ C S) as (a & I & _). rewrite E in I. destruct I. Qed.
Lemma rec3 t s h o : BRun G d0 t s -> (Whose F B Takes_ t h o <-> SentB F B (req_at : _ -> @spot line3) t (tk_conn h) (req_at (p2_stream (tk_rs h), 0)) o).
Proof.
  intros R. split.
  - intros (x & I & C & [_ E] & O). exists x. split; [exact I|]. split; [exact C|]. split; [cbn; now rewrite E|exact O].
  - intros (x & I & C & E & O). exists x. split; [exact I|]. split; [exact C|]. split; [|exact O]. split; [|unfold req_at in E; cbn in E; congruence]. rewrite <- (sends_asked _ _ _ _ _ _ _ R). apply in_map, filter_In. split; [exact I|now apply Nat.eqb_eq].
Qed.
Definition Alike_up (t : list (bev F B)) : Prop := forall c w, Sound3 w (ups_b c t).
Theorem true3 t s : BRun G d0 t s -> Alike_up t -> True_to F B Takes_ Up3_ req_at rsp_at t.
Proof. intros R Sd k h o N W. exact (proj2 (for_three _ _ _ _ _ _ _ _ R N (Sd _)) (proj1 (rec3 _ _ _ _ R) W)). Qed.
Theorem told3 t s : BRun G d0 t s -> Alike_up t -> Told_by F B Takes_ Up3_ req_at rsp_at t.
Proof. intros R Sd k h o N W. exact (proj2 (rec3 _ _ _ _ R) (proj1 (for_three _ _ _ _ _ _ _ _ R N (Sd _)) W)). Qed.
End Three.
