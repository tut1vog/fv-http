(** * SD-2.0-V: the event-only conditions and the adopted core agree
      (SD2-41, SD2-44)

    On the executions of [TRLine], where no response is passed over, the
    octet machine gives every history a state, and both readings exist:
    [CoreN] of the story, and [SafeE] of the events.

    - [line_safe]: those executions are among [TRSafe]'s.
    - [safe_core]: on them [SafeE] and [CoreN] are the same. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXHops XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe TRServeStay TRReader TRStory TRMend QARead QAKeep TRLine TREnds TRBook TRSafe.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma does_ids s x s' c : does s x = Some s' -> sent_ids c (st_log s') = sent_ids c (st_log s) ++ wrote_for c x.
Proof.
  destruct s as [f o l g]. assert (App : forall z, sent_ids c (l ++ z) = sent_ids c l ++ sent_ids c z) by (intros z; apply flat_map_app).
  assert (Pl : forall i, sent_ids c (place_ i (St f o l g)) = []) by (intros i; unfold place_; now destruct (started i _)).
  destruct x; cbn [does]; intros D;
    repeat match type of D with (if ?q then _ else _) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end;
    injection D as <-; cbn [st_log wrote_for]; rewrite ?App, ?Pl; cbn [sent_ids flat_map app]; rewrite ?app_nil_r; reflexivity.
Qed.
Lemma play_ids c e : forall s s', play false s e = Some s' -> sent_ids c (st_log s') = sent_ids c (st_log s) ++ flat_map (wrote_for c) e.
Proof.
  induction e as [|x e IH]; intros s s' P; cbn [play negb orb] in P; [injection P as <-; symmetry; apply app_nil_r|]. destruct (does s x) as [s1|] eqn:D; [|discriminate P]. rewrite (IH _ _ P), (does_ids _ _ _ _ D). cbn [flat_map]. now rewrite app_assoc.
Qed.
Theorem laid_ids h s c : Laid h s -> sent_ids c (st_log s) = asked_on c h.
Proof. intros L. pose proof (laid_state _ _ L) as E. unfold laid in E. rewrite (play_ids c _ _ _ E). reflexivity. Qed.
Definition at0 (a : act) : bool := match a with Write _ 0 _ | Pass 0 _ | Begin 0 _ | More 0 _ | End 0 | Say 0 _ _ | Blurt 0 _ | Hear 0 _ => true | _ => false end.
Lemma does_at0 s x s' k : at0 x = true -> does s x = Some s' -> k <> 0 -> st_pipe s' k = st_pipe s k.
Proof.
  destruct s as [f o l g]. intros A D N. destruct x; cbn [at0] in A; try discriminate A; destruct c; try discriminate A; cbn [does] in D;
    repeat match type of D with (if ?q then _ else _) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end;
    injection D as <-; cbn [st_pipe]; try reflexivity; now apply set_other.
Qed.
Lemma play_at0 k e : k <> 0 -> forall s s', forallb at0 e = true -> play false s e = Some s' -> st_pipe s' k = st_pipe s k.
Proof.
  intros N. induction e as [|x e IH]; intros s s' A P; cbn [play negb orb] in P; [now injection P as <-|]. cbn [forallb] in A. apply andb_true_iff in A as [A1 A2]. destruct (does s x) as [s1|] eqn:D; [|discriminate P]. rewrite (IH _ _ A2 P). exact (does_at0 _ _ _ _ A1 D N).
Qed.
Lemma acts_at0 s L e : forallb at0 (acts_of s L e) = true.
Proof.
  assert (S : forall i gs, forallb at0 (says_ L i gs) = true) by (intros i gs; unfold says_; induction gs as [|g gs IH]; [reflexivity|]; cbn; rewrite IH; now destruct (nth i _ None)).
  destruct e; cbn [acts_of]; try reflexivity; try apply S; unfold ends_; repeat match goal with |- context [if ?q then _ else _] => destruct q end; reflexivity.
Qed.

Section Same.
Context {B : Type}.
Variables (parse ref : nat -> list B -> option (bool * nat)) (r : rule) (c : ccfg) (d : scfg).
Hypothesis Or : Orderly r.
Local Abbreviation ev := (@ev B).
Local Abbreviation LRun := (URun l0 (lstep r c d)).
Lemma line_acts u h : LRun u h -> forallb at0 (deeds h) = true.
Proof. induction 1 as [|u h x u' _ IH (e & _ & _ & -> & _)]; [reflexivity|]. rewrite deeds_app, deeds_one, forallb_app, IH. apply acts_at0. Qed.
Lemma line_wires u h : LRun u h -> forall k, exists b, QARead.Run r c d (wire k h) b.
Proof.
  intros U k. destruct (Nat.eq_dec k 0) as [->|N]; [exists (fst u); exact (proj1 (line_runs _ _ _ _ _ U))|]. rewrite (wire_else r c d _ _ U _ N). exists jfresh. apply Run_here.
Qed.
Lemma line_asks u h : LRun u h -> forall k, len (asked_on k h) = len (begun (wire k h)).
Proof.
  intros U k. destruct (follow r c d Or _ _ U) as (s & L & V). rewrite <- (laid_ids _ _ k L). destruct (Nat.eq_dec k 0) as [->|N].
  - rewrite ids_len, (i_sent _ _ _ _ V). unfold begun_spans. apply length_map.
  - rewrite (wire_else r c d _ _ U _ N). pose proof (proj1 (i_else _ _ _ _ V _ N)) as E. revert E. unfold sent_ids, sent_at. induction (st_log s) as [|x l IH]; [reflexivity|]. cbn [flat_map]. intros E. apply app_eq_nil in E as [E1 E2]. rewrite length_app, (IH E2). destruct x as [i k' a b| | | | | | | | |]; try reflexivity. destruct (k' =? k); [discriminate E1|reflexivity].
Qed.
Lemma reach_at t b : QARead.Run r c d t b -> reach t = kpos (fst b).
Proof.
  induction 1 as [|t b e b' R IH (_ & -> & Fa)]; [reflexivity|]. pose proof (proj2 (QAKeep.in_kept _ _ _ _ _ R)) as Kp. unfold reach in *. rewrite fold_left_app. cbn [fold_left]. destruct b as [k v]. cbn [xapply fst snd] in *.
  destruct e; cbn [kapply with_mode] in *; unfold kpos in *; cbn [c_all c_in] in *; try exact IH; try (cbn in Fa; unfold kpos in Fa; rewrite ?length_app, ?length_skipn; lia).
Qed.
Lemma others_empty u h s : LRun u h -> Laid h s -> forall k, k <> 0 -> st_pipe s k = st_pipe start k.
Proof. intros U L k N. exact (play_at0 k _ N _ _ (line_acts _ _ U) (laid_state _ _ L)). Qed.
Lemma laid_same h s s' : Laid h s -> Laid h s' -> s = s'.
Proof. intros L L'. pose proof (laid_state _ _ L) as E. rewrite (laid_state _ _ L') in E. now injection E as <-. Qed.
Lemma line_held u h o n : LRun u h -> 0 < n -> Held h o n -> HeldE h o n.
Proof.
  intros U N H. destruct o as [k x|]; [|exact Logic.I]. cbn in *. destruct H as (s & E & Le). destruct (follow r c d Or _ _ U) as (s1 & L & V). pose proof (laid_state _ _ L) as E1. unfold laid in *. rewrite E in E1. injection E1 as ->. destruct (Nat.eq_dec k 0) as [->|Nk].
  - rewrite (i_hpos _ _ _ _ V) in Le. rewrite (reach_at _ _ (proj1 (line_runs _ _ _ _ _ U))). exact Le.
  - rewrite (others_empty _ _ _ U L _ Nk) in Le. cbn in Le. lia.
Qed.
(** The client files what its [parse] says, next in order. *)
Definition by_parse (t : list ev) (j : nat) (f : bool) (n : nat) : Prop := j = asked (files t) /\ parse j (skipn (gone (files t)) (bytes_of t)) = Some (f, n).
Theorem line_safe t u : Exec parse l0 (lstep r c d) t u -> Run_ by_parse l0 (lstep r c d) t u.
Proof.
  induction 1 as [|t u x u' X IH St|t u s X IH|t u i o bs vs X IH N H V|t u f n X IH P].
  - constructor.
  - econstructor; eassumption.
  - now constructor.
  - constructor; try assumption. apply (line_held u); [exact (exec_up _ _ _ _ _ X)| |exact H]. destruct bs; [now destruct N|cbn; lia].
  - constructor; [exact IH|now split].
Qed.
(** Whose octets of the way back are, both ways. *)
Lemma rests_same u h s : LRun u h -> Laid h s -> forall k p i, p < len (bk_back (book_of (wire k h))) -> (RestsFor h k p i <-> forall A, nth_error (p_back (st_pipe s k)) p = Some A -> Own_ A i).
Proof.
  intros U L k p i Lp. destruct (Nat.eq_dec k 0) as [->|N]; [|rewrite (wire_else r c d _ _ U _ N) in Lp; cbn in Lp; lia].
  destruct (book_follows r c d Or _ _ U) as (s1 & L1 & V & Sm). rewrite (laid_same _ _ _ L1 L) in *. clear L1 s1. pose proof (proj1 (line_runs _ _ _ _ _ U)) as R. pose proof (sm_back _ _ _ Sm) as Bk_. pose proof (sm_up _ _ _ Sm) as Up.
  assert (Ids : forall q j, nth_error (p_up (st_pipe s 0)) q = Some j <-> exists n, Of_req (wire 0 h) q n /\ nth_error (asked_on 0 h) n = Some j).
  { assert (As : forall n y, nth_error (begun (wire 0 h)) n = Some y -> nth_error (asked_on 0 h) n = Some n).
    { intros n y Y. rewrite <- (laid_ids _ _ 0 L). assert (Ln : n < len (sent_ids 0 (st_log s))). { rewrite ids_len, (i_sent _ _ _ _ V). unfold begun_spans. rewrite length_map. apply nth_error_Some. congruence. }
      destruct (nth_error (sent_ids 0 (st_log s)) n) as [j|] eqn:E; [|apply nth_error_None in E; lia]. f_equal. pose proof (laid_ids _ _ 0 L) as Q. rewrite Q in E. clear -E U.
      assert (G : asked_on 0 h = seq 0 (len (asked_on 0 h))).
      { assert (G1 : asked_on 0 h = map qi_num (begun (wire 0 h))).
        { clear E. induction U as [|u h x u' U IH (e & S & K & -> & E)]; [reflexivity|]. rewrite asked_app, IH, wire_app, begun_app, map_app. f_equal. unfold asked_on. rewrite deeds_one, wire_one. cbn [tn_acts on_wire tn_wire flat_map fst snd Nat.eqb app]. pose proof (acts_at0 (snd (fst u)) (snd u) e) as _.
          assert (Z : forall w, flat_map (wrote_for 0) (says_ (snd u) w []) = []) by reflexivity. assert (Z' : forall i gs, flat_map (wrote_for 0) (says_ (snd u) i gs) = []) by (intros i gs; unfold says_; induction gs as [|g gs IHg]; [reflexivity|]; cbn; rewrite IHg; now destruct (nth i _ None)).
          destruct e; cbn [acts_of]; try reflexivity; try apply Z'; unfold ends_; repeat match goal with |- context [if ?q then _ else _] => destruct q end; reflexivity. }
        rewrite G1, length_map. exact (proj2 (QAKeep.begun_num _ _ _ _ _ (proj1 (line_runs _ _ _ _ _ U)))). }
      rewrite G in E. assert (Lj : n < len (asked_on 0 h)) by (rewrite <- (length_seq (len (asked_on 0 h)) 0); apply nth_error_Some; congruence). rewrite (nth_error_nth' _ 0) in E by (rewrite length_seq; exact Lj). rewrite seq_nth in E by exact Lj. now injection E as <-. }
    intros q j. rewrite Up, (whole_req _ _ _ _ _ _ _ R). split.
    - intros Q. exists j. split; [exact Q|]. destruct Q as (y & Y & _). exact (As _ _ Y).
    - intros (n & Q & E). pose proof Q as (y & Y & _). rewrite (As _ _ Y) in E. injection E as <-. exact Q. }
  unfold RestsFor. destruct (nth_error (bk_back (book_of (wire 0 h))) p) as [o|] eqn:Eo; [|apply nth_error_None in Eo; lia]. rewrite Bk_, nth_error_map, Eo. cbn [option_map]. split.
  - intros (a & n & [= ->] & Al) A [= <-]. pose proof (sm_far _ _ _ Sm _ _ (nth_error_In _ _ Eo)) as Lf. cbn [lab]. split.
    + intros Z. apply (f_equal (@List.length _)) in Z. rewrite slice_len in Z by exact Lf. change (Nat.max 1 n = 0) in Z. lia.
    + intros j J. apply in_slice in J as (q & Lq & J). destruct (Al _ Lq) as (m & Q & E). apply Ids in J as (m' & Q' & E'). rewrite (of_one _ _ _ _ _ _ _ _ R Q Q') in E. congruence.
  - intros H. destruct (H _ eq_refl) as [Ne Al]. destruct o as [[a n]|]; [|now destruct Ne]. exists a, n. split; [reflexivity|]. intros q Lq. pose proof (sm_far _ _ _ Sm _ _ (nth_error_In _ _ Eo)) as Lf. destruct (nth_error (p_up (st_pipe s 0)) q) as [j|] eqn:Ej; [|apply nth_error_None in Ej; lia].
    assert (j = i) as -> by (apply Al; cbn [lab]; apply in_slice; eauto). now apply Ids.
Qed.
Lemma up_same u h s : LRun u h -> Laid h s -> (UpRight s h <-> UpE h).
Proof.
  intros U L. assert (Nil : forall k, k <> 0 -> wire k h = []) by (intros k N; exact (wire_else r c d _ _ U _ N)). destruct (line_wires _ _ U 0) as (b & R). split.
  - intros [H1 H2 H3 H4]. constructor; intros k; (destruct (Nat.eq_dec k 0) as [->|N]; [|rewrite (Nil _ N)]).
    + exact (proj1 (book_boundary r c d Or _ _ _ U L) H1).
    + intros a n f [].
    + exact (proj1 (book_hop r c d Or _ _ _ U L) H2).
    + intros i a z p [].
    + exact (proj1 (level_exact _ _ _ _ _ R) (H3 0)).
    + apply (level_exact r c d [] jfresh (Run_here _ _ _)). rewrite <- (Nil _ N). apply H3.
  - intros [H1 H2 H3]. constructor.
    + exact (proj2 (book_boundary r c d Or _ _ _ U L) (H1 0)).
    + exact (proj2 (book_hop r c d Or _ _ _ U L) (H2 0)).
    + intros k. destruct (line_wires _ _ U k) as (b' & R'). exact (proj2 (level_exact _ _ _ _ _ R') (H3 k)).
    + intros k. destruct (line_wires _ _ U k) as (b' & R'). exact (run_no_bad _ _ _ _ _ R').
Qed.
Theorem safe_core t u : Exec parse l0 (lstep r c d) t u -> (SafeE ref t <-> CoreN ref (story_of t)).
Proof.
  intros X. pose proof (exec_up _ _ _ _ _ X) as U. destruct (follow r c d Or _ _ U) as (s & L & _). unfold CoreN. rewrite thin_story, (serve_core parse _ _ (line_happened r c d Or) (line_quiet r c d) _ _ _ X L), (up_same _ _ _ U L).
  assert (P : PutsE t <-> PutsRight s t).
  { pose proof (put_far by_parse ref _ _ _ _ _ line_wires (o_head _ Or) _ _ (line_safe _ _ X)) as F. unfold PutsE, PutsRight. split.
    - intros H i k x bs vs I p A Lp. exact (proj1 (rests_same _ _ _ U L k p i ltac:(specialize (F _ _ _ _ _ I); lia)) (H _ _ _ _ _ I _ Lp) A).
    - intros H i k x bs vs I p Lp. apply (rests_same _ _ _ U L k p i ltac:(specialize (F _ _ _ _ _ I); lia)). intros A. exact (H _ _ _ _ _ I p A Lp). }
  assert (M : MadeE t <-> MadeRight s t) by (unfold MadeE, MadeRight; split; intros H i o bs vs v I J; specialize (H _ _ _ _ _ I J); rewrite (laid_ids _ _ _ L) in *; exact H).
  assert (N : NamedE t <-> NamedRight s t) by (unfold NamedE, NamedRight, Made; split; intros H i l k n I; specialize (H _ _ _ _ I); rewrite (laid_ids _ _ _ L) in *; exact H).
  rewrite <- P, <- M, <- N. split; [intros [H1 H2 H3 H4 H5 H6]; tauto|intros ((H1 & H2 & H3 & H4 & H5) & H6); now constructor].
Qed.
End Same.
