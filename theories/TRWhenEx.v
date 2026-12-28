(** * SD-TR: the candidate and the definition in force, side by side

    Constructed histories, not executions of a system.

    - [unseen_yet]: the origin wrote its responses in the wrong order and
      nobody was given one yet.  [Sync] accepts, [Sync2] does not.
      [either_way]: once they are handed on, both refuse, however it is
      done.
    - [unsent_apart], [better_apart]: a wrong kind settled on and never
      told, or put right before anything was sent.  [Sync] refuses,
      [Sync2] does not.
    - [parts_and_twice]: one response in two pieces is accepted by both;
      a whole response sent twice only by [Sync].
    - [record_only]: why [TRFacts.step_needed] has the condition on the
      record. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets HFXOctetsEx
  XOneView TREnd TREndEx TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJointEx TRSync TRSyncMake TRApart TRWhen TRFacts.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation n5 := (len ta).

(** ** To compute *)
Definition crossb (l : list fact) (h : hist) (k : nat) : bool := match nth_error (reads_in (wire 0 h)) k with
  | Some y => match owner (gather l) 0 k, nth_error (sent_ids 0 l) (rd_owner y) with Some e, Some i => negb (e =? i) | _, _ => false end | None => false end.
Lemma hop_by h : forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) h = true ->
  match log_of h with Some l => forallb (fun k => negb (crossb l h k)) (seq 0 (len (reads_in (wire 0 h)))) | None => false end = true -> HopLinked h.
Proof.
  intros W. unfold log_of. destruct (account h) as [s|] eqn:E; [|discriminate]. cbn [option_map]. intros F. exists s. split; [exact E|]. intros c k (y & e & i & N & O & S & D). destruct (Nat.eq_dec c 0) as [->|C].
  - rewrite forallb_forall in F. assert (Lt : k < len (reads_in (wire 0 h))) by (apply nth_error_Some; now rewrite N). specialize (F k (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) Lt))). unfold crossb in F. rewrite N, O, S, (proj2 (Nat.eqb_neq _ _) D) in F. discriminate F.
  - rewrite (off_wire _ _ W C) in N. destruct k; discriminate N.
Qed.
Lemma not_hop h k : match log_of h with Some l => crossb l h k | None => false end = true -> ~ HopLinked h /\ exists s, account h = Some s /\ Crossing (st_log s) h 0 k.
Proof.
  unfold log_of. destruct (account h) as [s|] eqn:E; [|discriminate]. cbn [option_map]. unfold crossb. destruct (nth_error _ k) as [y|] eqn:N; [|discriminate]. destruct (owner _ 0 k) as [e|] eqn:O; [|discriminate]. destruct (nth_error (sent_ids _ _) _) as [i|] eqn:S; [|discriminate]. intros D. apply negb_true_iff, Nat.eqb_neq in D.
  assert (C : Crossing (st_log s) h 0 k) by (exists y, e, i; auto). split; [|exists s; auto]. intros (s' & E' & H). rewrite E in E'. injection E' as <-. exact (H _ _ C).
Qed.
Definition copies (e : list act) : list (nat * (nat * (nat * nat))) := flat_map (fun x => match x with Copy i c x n => [(i, (c, (x, n)))] | _ => [] end) e.
Fixpoint oncel (l : list (nat * (nat * (nat * nat)))) : bool := match l with [] => true
  | (i, (c, (x, n))) :: l => forallb (fun q => negb ((fst q =? i) && (fst (snd q) =? c) && (x <? fst (snd (snd q)) + snd (snd (snd q))) && (fst (snd (snd q)) <? x + n))) l && oncel l end.
Lemma once_by h : oncel (copies (deeds h)) = true -> OnceGiven h.
Proof.
  intros O (e1 & e2 & e3 & i & c & x & n & x' & n' & E & L1 & L2). rewrite E in O. unfold copies in O. rewrite flat_map_app in O. cbn [flat_map app] in O. rewrite flat_map_app in O. cbn [flat_map app] in O.
  revert O. generalize (flat_map (fun x => match x with Copy i c x n => [(i, (c, (x, n)))] | _ => [] end) e1). intros l. induction l as [|(i0 & c0 & x0 & n0) l IH]; cbn [app oncel]; intros O; apply andb_true_iff in O as [O1 O2]; [|exact (IH O2)].
  rewrite forallb_forall in O1. specialize (O1 _ (in_elt _ _ _)). cbn [fst snd] in O1. rewrite !Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) L1), (proj2 (Nat.ltb_lt _ _) L2) in O1. discriminate O1.
Qed.
Ltac parts := first [apply ok_boundary; vm_compute; reflexivity|apply ok_judged; vm_compute; reflexivity].

(** ** Out of step before anybody was told (TR77, TR78) *)
(** The origin has written its responses in the wrong order, the gateway
    has read them, and nobody was given anything. *)
Definition undelivered : hist := two_asked 1 0.
Theorem unseen_yet : Real undelivered /\ Sync undelivered /\ ~ Sync2 undelivered /\ exists s, account undelivered = Some s /\ Crossing (st_log s) undelivered 0 0 /\ Crossing (st_log s) undelivered 0 1.
Proof.
  assert (R : Real undelivered) by (apply real_all; unfold undelivered, two_asked; cbn [app]; fit). split; [exact R|]. split; [|split].
  - constructor; [parts|parts|apply state_by; [intros v []|apply closes_free; [exact R|intros v []]|reflexivity|no_switch]| |unfold undelivered; rewrite <- (app_nil_r (two_asked 1 0)); now apply two_grounded].
    destruct (account undelivered) as [s|] eqn:E; [|vm_compute in E; discriminate E]. exists s. split; [exact E|intros v []].
  - intros S. exact (proj1 (not_hop undelivered 0 ltac:(vm_compute; reflexivity)) (s2_hop _ S)).
  - destruct (not_hop undelivered 0 ltac:(vm_compute; reflexivity)) as (_ & s & E & C). destruct (not_hop undelivered 1 ltac:(vm_compute; reflexivity)) as (_ & s' & E' & C'). exists s. split; [exact E|]. split; [exact C|]. congruence.
Qed.
(** Handed on by what they answer, or by the order: wrong by both
    definitions, for different reasons under the one in force. *)
Theorem either_way : ~ Sync swapped /\ ~ Sync by_order /\ ~ Sync2 swapped /\ ~ Sync2 by_order.
Proof.
  destruct link_alone as (_ & _ & _ & _ & L & _). destruct attribution_alone as (_ & _ & A & _). split; [intros S; exact (L (sy_link _ S))|]. split; [intros S; exact (A (sy_attribution _ S))|]. split; [|intros S; exact (A (s2_attribution _ S))].
  intros S. exact (proj1 (not_hop swapped 0 ltac:(vm_compute; reflexivity)) (s2_hop _ S)).
Qed.
(** Worked on in the other order, written in the right one: no error.
    What the origin began and ended first is not asked. *)

(** ** Settled on, and not told (TR79, TR-F01) *)
(** The gateway has made an interim answer of the final response, and
    sends nothing: it gives the exchange up. *)
Definition meant (out : response) : turn := Turn [Pick 0 0 0] [] [Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp out)].
Definition unsent : hist := two_asked 0 1 ++ [meant go_on_r; Turn [Stop] [] []].
(** Or it thinks better of it, and sends the right one. *)
Definition thought_better : hist := two_asked 0 1 ++ [meant go_on_r; Turn [Copy 0 0 0 n5] [] [Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra)]].
(** Neither end leaves HTTP. *)
Lemma two_level l : forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) (two_asked 0 1 ++ l) = true -> flat_map tn_wire l = [] -> forall c, ~ BadSwitch (wire c (two_asked 0 1 ++ l)).
Proof.
  intros W E c. destruct (Nat.eq_dec c 0) as [->|N]; [|rewrite (off_wire _ _ W N); apply stay_no; constructor].
  assert (Z : wire 0 l = []) by (rewrite wire_flat, E; reflexivity).
  assert (N0 : ~ BadSwitch (wire 0 (two_asked 0 1))).
  { change (wire 0 (two_asked 0 1)) with ((both_read ++ [got_a]) ++ [got_b]). apply stay_no. unfold both_read. cbn [app]. repeat (apply Forall_cons; [|]). all: try apply Forall_nil. all: split; [discriminate|]. all: intros ? [(? & ? & ? & I_)|(? & ? & ? & I_)]; discriminate I_. }
  rewrite wire_app, Z, app_nil_r. exact N0.
Qed.
Lemma two_two l : Real (two_asked 0 1 ++ l) -> flat_map tn_wire l = [] ->
  match account (two_asked 0 1 ++ l) with Some s => judgeb s && negb (misreadb (deeds (two_asked 0 1 ++ l))) | None => false end = true -> oncel (copies (deeds (two_asked 0 1 ++ l))) = true ->
  match log_of (two_asked 0 1 ++ l) with Some g => forallb (fun k => negb (crossb g (two_asked 0 1 ++ l) k)) (seq 0 (len (reads_in (wire 0 (two_asked 0 1 ++ l))))) | None => false end = true -> KindTold (two_asked 0 1 ++ l) -> Sync2 (two_asked 0 1 ++ l).
Proof.
  intros R E H O C K. destruct (good_both _ H) as [B J].
  assert (W : forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) (two_asked 0 1 ++ l) = true).
  { rewrite forallb_app. apply andb_true_iff. split; [reflexivity|]. clear -E. induction l as [|x l IH]; [reflexivity|]. cbn [flat_map] in E. apply app_eq_nil in E as [E1 E2]. cbn [forallb]. rewrite E1, (IH E2). reflexivity. }
  constructor; [exact B|exact J|now apply once_by|exact K| |now apply hop_by|now apply two_grounded].
  now apply two_level.
Qed.
(** A split of a history that is a list of known turns. *)
Lemma split_known {A} (l : list A) h1 h2 : l = h1 ++ h2 -> h1 = firstn (len h1) l /\ len h1 <= len l.
Proof. intros ->. rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r, length_app. split; [reflexivity|lia]. Qed.
Theorem unsent_apart : Real unsent /\ ~ Sync unsent /\ Sync2 unsent.
Proof.
  assert (R : Real unsent) by (apply real_all; unfold unsent, two_asked, meant; cbn [app]; fit; apply src_a; vm_compute; reflexivity). split; [exact R|]. split.
  - intros S. pose proof (ps_phase _ (sy_state _ S) _ (or_introl eq_refl)) as K. vm_compute in K. discriminate K.
  - apply two_two; [exact R|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|]. intros v (h1 & h2 & l1 & l2 & s & E & Ev & _ & A & P). exfalso.
    destruct R as (s' & R). assert (Pf : Actual (h1 ++ h2) s') by (now rewrite <- E). destruct (actual_prefix _ _ _ Pf) as (s1 & A1 & P1). rewrite (actual_account _ _ A1) in A. injection A as <-. destruct (play_grows _ _ _ _ P1) as ((z & Z) & _).
    assert (I : In (Place (cv_to v)) (st_log s')) by (rewrite Z; apply in_or_app; now left).
    assert (Lg : st_log s' = match log_of unsent with Some l => l | None => [] end) by (unfold log_of; now rewrite (actual_account _ _ R)). rewrite Lg in I. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
Qed.
Theorem better_apart : Real thought_better /\ ~ Sync thought_better /\ Sync2 thought_better.
Proof.
  assert (R : Real thought_better) by (apply real_all; unfold thought_better, two_asked, meant; cbn [app]; fit; apply src_a; vm_compute; reflexivity). split; [exact R|]. split.
  - intros S. pose proof (ps_phase _ (sy_state _ S) _ (or_introl eq_refl)) as K. vm_compute in K. discriminate K.
  - apply two_two; [exact R|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|]. intros v (h1 & h2 & l1 & l2 & s & E & Ev & N & A & P). destruct (split_known _ _ _ E) as [E1 L1]. assert (L9 : len h1 <= 9) by exact L1. clear L1.
    remember (len h1) as m eqn:Em. clear Em. destruct (Nat.eq_dec m 9) as [->|D].
    + rewrite E1 in Ev. cbv [firstn thought_better two_asked meant app] in Ev. cbn [convs flat_map tn_convs app] in Ev. destruct l1 as [|v1 [|v2 l1]]; cbn [app] in Ev.
      * injection Ev as <- <-. exfalso. exact (N _ (or_introl eq_refl) eq_refl).
      * injection Ev as _ <- _. reflexivity.
      * destruct l1; discriminate Ev.
    + exfalso. assert (Q : In (Place (cv_to v)) (match log_of h1 with Some l => l | None => [] end)) by (unfold log_of; now rewrite A). rewrite E1 in Q. clear -Q D L9. do 9 (destruct m as [|m]; [vm_compute in Q; repeat (destruct Q as [Q|Q]; [discriminate Q|]); exact Q|]). lia.
Qed.

(** ** One response, in parts and twice (TR-F02) *)
Definition in_parts : hist := two_asked 0 1 ++ [Turn [Pick 0 0 0; Copy 0 0 0 3] [] [Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra)]; Turn [Copy 0 0 3 (n5 - 3)] [] []].
Definition twice : hist := two_asked 0 1 ++ [onto 0 0 ra ra; Turn [Copy 0 0 0 n5] [] []].
(** The definition in force takes both; in the second the whole final
    response was put on the stream two times. *)
Theorem parts_and_twice : Real in_parts /\ Sync in_parts /\ Sync2 in_parts /\ Real twice /\ Sync twice /\ ~ OnceGiven twice /\ ~ Sync2 twice.
Proof.
  assert (R : Real in_parts) by (apply real_all; unfold in_parts, two_asked; cbn [app]; fit; apply src_a; vm_compute; reflexivity). assert (R' : Real twice) by (apply real_all; unfold twice, two_asked, onto; cbn [app]; fit; apply src_a; vm_compute; reflexivity).
  assert (N : ~ OnceGiven twice).
  { intros O. apply O. unfold twice. rewrite deeds_app. cbn [deeds flat_map tn_acts onto app Nat.mul]. exists (deeds (two_asked 0 1) ++ [Pick 0 0 0]), [], [], 0, 0, 0, n5, 0, n5. split; [rewrite <- app_assoc; reflexivity|vm_compute; lia]. }
  split; [exact R|]. split; [|split; [|split; [exact R'|split; [|split; [exact N|intros S; exact (N (s2_once _ S))]]]]].
  - constructor; [parts|parts|in_state R|link|now apply two_grounded].
  - apply two_two; [exact R|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|]. apply phase_told. kinds.
  - constructor; [parts|parts|in_state R'|link|now apply two_grounded].
Qed.

(** ** The record and nothing else (TR76) *)
(** The gateway records for the second request the response to the first,
    and sends content of its own. *)
Definition own_words : hist := two_asked 0 1 ++ [Turn [Pick 1 0 0; Fresh 1 n5] [] []].
Lemma own_real : Real own_words.
Proof. apply real_all. unfold own_words, two_asked. cbn [app]. fit. Qed.
Lemma own_wire : forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) own_words = true.
Proof. reflexivity. Qed.
Lemma own_bound : ~ Misread (deeds own_words).
Proof. intros M. apply misreadb_ok in M. assert (Z : misreadb (deeds own_words) = false) by (vm_compute; reflexivity). rewrite Z in M. discriminate M. Qed.
Lemma own_right : option_map rightb (account own_words) = Some true.
Proof. vm_compute. reflexivity. Qed.
Lemma own_once : OnceGiven own_words.
Proof. apply once_by. vm_compute. reflexivity. Qed.
Lemma own_hop : HopLinked own_words.
Proof. apply hop_by; [exact own_wire|vm_compute; reflexivity]. Qed.
Lemma own_not : ~ Attribution own_words.
Proof. apply not_judged. vm_compute. reflexivity. Qed.
Lemma own_level c : ~ BadSwitch (wire c own_words).
Proof. exact (two_level _ own_wire eq_refl c). Qed.
Lemma own_ends : EndGrounded own_words.
Proof. unfold own_words. now apply two_grounded. Qed.
Theorem record_only : Real own_words /\ ~ Attribution own_words /\ exists s, Actual own_words s /\ ~ OutOfStep own_words s.
Proof.
  split; [exact own_real|]. split; [exact own_not|]. destruct own_real as (s & A). exists s. split; [exact A|]. pose proof (actual_account _ _ A) as Q.
  destruct own_hop as (s1 & Q1 & Hp). rewrite Q in Q1. injection Q1 as <-. pose proof own_right as Z. rewrite Q in Z. injection Z as Z. apply rightb_ok in Z.
  intros [F|F|F|v F _|c F|c k F|c F].
  - exact (own_bound F).
  - exact (F Z).
  - exact (own_once F).
  - apply committed_in in F. destruct F.
  - exact (own_level c F).
  - exact (Hp _ _ F).
  - exact (own_ends c F).
Qed.
