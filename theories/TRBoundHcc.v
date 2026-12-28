(** * SD-TR and SD-II: [BoundaryOK] on HCC-X's observation of a hop

    [UBoundOK.HBoundOK] speaks of the spans of an HTTP/1.1 observation,
    [TRBound.BoundaryOK] of what an origin counts in and declares over.

    - [Ended s c o]: [o] shows the requests written on connection [c]; of
      each request that the origin declared over, where it begins and where
      it was said to end ([br]); of one that it has begun and not declared
      over, where it begins and how far it is counted in now ([bp]).  The
      octets thrown away before the declaration are inside the first span,
      so [TRConsumeHcc.Seen] is another observation when there are any.
    - [ends_seen]: [HEndOK] is [EndCorrect], with no condition.
    - [bound_seen]: [HBoundOK] on every connection is [BoundaryOK], for an
      origin that counts nothing in for a request that it has declared over
      ([Tidy]).
    - [ended_seen]: there is such an observation when at most the last
      request of a connection is open.
    - [two_seen]: a rest thrown away to its end is seen to be right; and a
      request can be exceeded after its span was fixed, which the
      observation does not show: [Tidy] is needed.
    - [rt_bound]: RT's executions satisfy [HBoundOK] at every moment. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import XOne XOneH1B RTSys RTObs RTGen RTHops RTAbort RTAbortObs RTSettled TRMach TRRun TREarly TRGround TRConsume TRBound UConsume UBoundOK TRConsumeHcc.
Import ListNotations.
Local Abbreviation len := List.length.
Local Abbreviation eps s c := (p_eps (st_pipe s c)).

Record Ended (s : state) (c : nat) (o : hobs) : Prop := {
  en_sent : forall a b, (exists y, In y (bw (hq o)) /\ bsp y = (a, b)) <-> exists i, In (Sent i c a b) (st_log s);
  en_done : forall a b, (exists x, In x (br (hq o)) /\ bsp x = (a, b)) <-> exists j m, nth_error (eps s c) j = Some (a, m) /\ In (Consumed c j b) (st_log s);
  en_open : forall a b, (exists x, bp (hq o) = Some x /\ bsp x = (a, b)) <-> exists j m, nth_error (eps s c) j = Some (a, m) /\ b = a + m /\ forall x, ~ In (Consumed c j x) (st_log s) }.
(** Nothing is counted in for a request that was declared over. *)
Definition Tidy (s : state) : Prop := forall c j a m x, nth_error (eps s c) j = Some (a, m) -> In (Consumed c j x) (st_log s) -> a + m <= x.

Lemma over_or_not c j l : (exists x, In (Consumed c j x) l) \/ forall x, ~ In (Consumed c j x) l.
Proof.
  induction l as [|e l [(x & I)|N]]; [right; intros x []|left; exists x; now right|].
  assert (D : (exists x, e = Consumed c j x) \/ forall x, e <> Consumed c j x).
  { destruct e as [| |c' j' x| | | | | | |]; try (right; discriminate). destruct (Nat.eq_dec c' c) as [->|Nc]; [|right; congruence]. destruct (Nat.eq_dec j' j) as [->|Nj]; [left; eauto|right; congruence]. }
  destruct D as [(x & ->)|D]; [left; exists x; now left|right; intros x [E|I]; [exact (D x E)|exact (N x I)]].
Qed.
Lemma in_taken o x : In x (taken (hq o)) <-> In x (br (hq o)) \/ bp (hq o) = Some x.
Proof. unfold taken. rewrite in_app_iff. destruct (bp (hq o)); cbn; split; intros [H|H]; auto; [destruct H as [->|[]]; auto|injection H as ->; auto|destruct H|discriminate H]. Qed.

Section One.
Variables (s : state) (c : nat) (o : hobs).
Hypothesis S : Ended s c o.
Definition ends_on : Prop := forall j x a m i a' b, In (Consumed c j x) (st_log s) -> nth_error (eps s c) j = Some (a, m) -> In (Sent i c a' b) (st_log s) -> a' <= a < b -> x = b.
Theorem ends_one : HEndOK o <-> ends_on.
Proof.
  split.
  - intros H j x a m i a' b I E Q L. destruct (proj2 (en_done _ _ _ S a x)) as (v & Iv & Ev); [eauto|]. destruct (proj2 (en_sent _ _ _ S a' b)) as (y & J & Ey); [eauto|]. specialize (H _ _ Iv J). rewrite Ev, Ey in H. exact (H L).
  - intros H v y I J L. destruct (bsp v) as [a x] eqn:B, (bsp y) as [a' b] eqn:B'. destruct (proj1 (en_done _ _ _ S a x)) as (j & m & E & C); [eauto|]. destruct (proj1 (en_sent _ _ _ S a' b)) as (i & Q); [eauto|]. exact (H _ _ _ _ _ _ _ C E Q L).
Qed.
Lemma starts_on : HStarts o <-> forall j a m, nth_error (eps s c) j = Some (a, m) -> exists i b, In (Sent i c a b) (st_log s).
Proof.
  split.
  - intros H j a m E. assert (T : exists v b, In v (taken (hq o)) /\ bsp v = (a, b)).
    { destruct (over_or_not c j (st_log s)) as [(x & C)|N].
      - destruct (proj2 (en_done _ _ _ S a x)) as (v & I & Ev); [eauto|]. exists v, x. split; [apply in_taken; now left|exact Ev].
      - destruct (proj2 (en_open _ _ _ S a (a + m))) as (v & I & Ev); [eauto|]. exists v, (a + m). split; [apply in_taken; now right|exact Ev]. }
    destruct T as (v & x & I & Ev). destruct (H _ I) as (y & J & Ey). destruct (bsp y) as [a' b] eqn:B. rewrite Ev in Ey. cbn in Ey. subst a'. destruct (proj1 (en_sent _ _ _ S a b)) as (i & Q); [eauto|]. eauto.
  - intros H v I. destruct (bsp v) as [a x] eqn:B. assert (E : exists j m, nth_error (eps s c) j = Some (a, m)).
    { apply in_taken in I as [I|I]; [destruct (proj1 (en_done _ _ _ S a x)) as (j & m & E & _)|destruct (proj1 (en_open _ _ _ S a x)) as (j & m & E & _)]; eauto. }
    destruct E as (j & m & E). destruct (H _ _ _ E) as (i & b & Q). destruct (proj2 (en_sent _ _ _ S a b)) as (y & J & Ey); [eauto|]. exists y. split; [exact J|]. now rewrite Ey.
Qed.
End One.

Section All.
Variables (s : state) (o : nat -> hobs).
Hypothesis S : forall c, Ended s c (o c).
Theorem ends_seen : EndCorrect s <-> forall c, HEndOK (o c).
Proof. split; [intros H c; apply (ends_one _ _ _ (S c)); exact (H c)|intros H c; exact (proj1 (ends_one _ _ _ (S c)) (H c))]. Qed.
Theorem bound_seen : Tidy s -> (BoundaryOK s <-> forall c, HBoundOK (o c)).
Proof.
  intros Ti. split.
  - intros (H1 & H2 & H3) c. split; [split|exact (proj1 ends_seen H3 c)].
    + apply (starts_on _ _ _ (S c)). exact (H1 c).
    + intros v y I J L. destruct (bsp v) as [a x] eqn:B, (bsp y) as [a' b] eqn:B'. destruct (proj1 (en_sent _ _ _ (S c) a' b)) as (i & Q); [eauto|]. apply in_taken in I as [I|I].
      * destruct (proj1 (en_done _ _ _ (S c) a x)) as (j & m & E & C); [eauto|]. cbn [fst snd] in *. rewrite (H3 _ _ _ _ _ _ _ _ C E Q L). lia.
      * destruct (proj1 (en_open _ _ _ (S c) a x)) as (j & m & E & -> & _); [eauto|]. exact (H2 _ _ _ _ _ _ _ E Q L).
  - intros H. split; [|split; [|apply ends_seen; intros c; exact (proj2 (H c))]].
    + intros c. exact (proj1 (starts_on _ _ _ (S c)) (proj1 (proj1 (H c)))).
    + intros c j a m i a' b E Q L. destruct (H c) as [[_ W] _]. destruct (proj2 (en_sent _ _ _ (S c) a' b)) as (y & J & Ey); [eauto|]. destruct (over_or_not c j (st_log s)) as [(x & C)|N].
      * destruct (proj2 (en_done _ _ _ (S c) a x)) as (v & I & Ev); [eauto|]. specialize (W v y (proj2 (in_taken _ _) (or_introl I)) J). rewrite Ev, Ey in W. specialize (W L). cbn in W. pose proof (Ti _ _ _ _ _ E C). lia.
      * destruct (proj2 (en_open _ _ _ (S c) a (a + m))) as (v & I & Ev); [eauto|]. specialize (W v y (proj2 (in_taken _ _) (or_intror I)) J). rewrite Ev, Ey in W. exact (W L).
Qed.
End All.

(** ** There is such an observation *)
(** when the origin leaves at most its last request of a connection open:
    a hop's observation has room for one message under way. *)
Definition is_over c j (x : fact) := match x with Consumed c' j' _ => (c' =? c) && (j' =? j) | _ => false end.
Definition LastOpen (s : state) : Prop := forall c j a m, nth_error (eps s c) j = Some (a, m) -> (forall x, ~ In (Consumed c j x) (st_log s)) -> len (eps s c) = S j.
Definition written_on s c : list span := flat_map (fun x => match x with Sent _ c' a b => if c' =? c then [(a, b)] else [] | _ => [] end) (st_log s).
Definition over_on s c : list span := flat_map (fun x => match x with Consumed c' j b => if c' =? c then match nth_error (eps s c) j with Some (a, _) => [(a, b)] | None => [] end else [] | _ => [] end) (st_log s).
Definition open_on s c : option span := match rev (eps s c) with (a, m) :: e => if existsb (is_over c (len e)) (st_log s) then None else Some (a, a + m) | [] => None end.
Definition ended_of (s : state) (c : nat) : hobs :=
  HObs (BDir (map msg_at (written_on s c)) (map msg_at (over_on s c)) (option_map msg_at (open_on s c)) true true) (BDir [] [] None true true) [] [] [] [] [] External External false.
Lemma at_msg l u : (exists y, In y (map msg_at l) /\ bsp y = u) <-> In u l.
Proof. split; [intros (y & I & E); apply in_map_iff in I as (v & <- & I); cbn in E; now subst v|intros I; exists (msg_at u); split; [now apply in_map|reflexivity]]. Qed.
Lemma is_over_ok c j l : existsb (is_over c j) l = true <-> exists x, In (Consumed c j x) l.
Proof.
  rewrite existsb_exists. split.
  - intros (e & I & E). destruct e; try discriminate E. cbn in E. apply andb_true_iff in E as [E1 E2]. apply Nat.eqb_eq in E1, E2. subst. eauto.
  - intros (x & I). exists (Consumed c j x). split; [exact I|]. cbn. now rewrite !Nat.eqb_refl.
Qed.
Theorem ended_seen s c : LastOpen s -> Ended s c (ended_of s c).
Proof.
  intros La. constructor; intros a b; cbn [ended_of hq bw br bp].
  - rewrite at_msg. unfold written_on. rewrite in_flat_map. split.
    + intros (x & I & J). destruct x as [i c' a' b'| | | | | | | | |]; try contradiction. destruct (Nat.eqb_spec c' c) as [->|]; [|contradiction]. destruct J as [J|[]]. injection J as -> ->. eauto.
    + intros (i & I). exists (Sent i c a b). split; [exact I|]. rewrite Nat.eqb_refl. now left.
  - rewrite at_msg. unfold over_on. rewrite in_flat_map. split.
    + intros (x & I & J). destruct x as [| |c' j b'| | | | | | |]; try contradiction. destruct (Nat.eqb_spec c' c) as [->|]; [|contradiction]. destruct (nth_error (eps s c) j) as [[a' m]|] eqn:E; [|contradiction]. destruct J as [J|[]]. injection J as -> ->. eauto.
    + intros (j & m & E & I). exists (Consumed c j b). split; [exact I|]. rewrite Nat.eqb_refl, E. now left.
  - assert (Q : (exists x, option_map msg_at (open_on s c) = Some x /\ bsp x = (a, b)) <-> open_on s c = Some (a, b)).
    { destruct (open_on s c) as [v|]; cbn; split; [intros (x & [= <-] & E); cbn in E; now subst v|intros [= ->]; eexists; split; reflexivity|intros (x & [=] & _)|discriminate]. }
    rewrite Q. clear Q. unfold open_on. destruct (rev (eps s c)) as [|[a0 m0] e] eqn:Er.
    + split; [discriminate|]. intros (j & m & E & _). apply (f_equal (@rev _)) in Er. rewrite rev_involutive in Er. cbn in Er. rewrite Er in E. destruct j; discriminate E.
    + assert (Ee : eps s c = rev e ++ [(a0, m0)]) by (rewrite <- (rev_involutive (eps s c)), Er; reflexivity).
      assert (N : nth_error (eps s c) (len e) = Some (a0, m0)) by (rewrite Ee, nth_error_app2; rewrite length_rev; [now rewrite Nat.sub_diag|lia]).
      assert (Ln : len (eps s c) = S (len e)) by (rewrite Ee, length_app, length_rev; cbn; lia).
      split.
      * destruct (existsb _ _) eqn:Ov; [discriminate|]. intros [= <- <-]. exists (len e), m0. split; [exact N|]. split; [reflexivity|]. intros x I. rewrite (proj2 (is_over_ok _ _ _)) in Ov by eauto. discriminate Ov.
      * intros (j & m & E & -> & Op). pose proof (La _ _ _ _ E Op) as Lj. rewrite Ln in Lj. injection Lj as <-. rewrite N in E. injection E as <- <-. destruct (existsb _ _) eqn:Ov; [|reflexivity]. apply is_over_ok in Ov as (x & I). destruct (Op x I).
Qed.
Theorem bound_shown s : LastOpen s -> Tidy s -> (BoundaryOK s <-> forall c, HBoundOK (ended_of s c)).
Proof. intros La Ti. apply bound_seen; [|exact Ti]. intros c. now apply ended_seen. Qed.

(** ** Two runs *)
Definition late_more := two ++ [Begin 0 10; End 0; More 0 3].
Definition seen_at (e : list act) := match play true start e with Some s => Some (map bsp (br (hq (ended_of s 0))), hboundb (ended_of s 0)) | None => None end.
(** The rest thrown away to its end: the span is the request's.  Then: more
    counted in after the end was declared. *)
Theorem two_seen : seen_at rest_thrown = Some ([(0, 10); (10, 20)], true) /\ seen_at late_more = Some ([(0, 10)], true) /\ Misread late_more /\ ~ Misread rest_thrown.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [apply misreadb_ok; vm_compute; reflexivity|]. intros M. apply misreadb_ok in M. vm_compute in M. discriminate M. Qed.

(** ** RT's executions *)
Theorem rt_ends jobs t x : Reach jobs t (x_core x) -> HEndOK (hopB_cut t x).
Proof.
  intros X v w' I J L. set (y := x_core x) in *. pose proof (RTHops.sent_on _ _ _ X) as On1. pose proof (RTHops.took_on _ _ _ X) as On2. destruct (lv_q _ _ (same_places _ _ _ X)) as (z & Z).
  change (hq (hopB_cut t x)) with (hq (hopB t y)) in *. cbn [hopB hq br bw] in I, J. apply In_nth_error in I as (n & E). destruct (on_nth _ _ _ _ _ On2 E) as (_ & M & _).
  assert (M' : nth_error (fwds t) n = Some (n, bsp v)) by (rewrite Z, nth_error_app1; [exact M|apply nth_error_Some; intros Q; pose proof (eq_trans (eq_sym M) Q) as Q'; discriminate Q']).
  apply In_nth_error in J as (n' & N'). destruct (on_nth _ _ _ _ _ On1 N') as (_ & W & _). destruct (on_chain _ _ _ On1) as (q & C).
  destruct (bsp v) as [a b] eqn:B, (bsp w') as [a' b'] eqn:B'. cbn [fst snd] in *. pose proof (on_full _ _ _ On1 _ _ _ (nth_error_In _ _ M')) as F1. destruct (Nat.lt_trichotomy n n') as [Q|[Q|Q]].
  - pose proof (chain_apart _ _ _ C _ _ _ _ Q M' W) as K. cbn in K. lia.
  - subst n'. pose proof (eq_trans (eq_sym M') W) as K. now injection K.
  - pose proof (chain_apart _ _ _ C _ _ _ _ Q W M') as K. cbn in K. lia.
Qed.
Theorem rt_bound jobs t x : Reach jobs t (x_core x) -> HBoundOK (hopB_cut t x).
Proof. intros X. split; [exact (rt_intact _ _ _ X)|exact (rt_ends _ _ _ X)]. Qed.
