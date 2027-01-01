(** * FS-II-A, FS33: HTTP/2 executions with sources, over the domain in
      which both ends conform

    [FSH2Dom] has the correspondence of [HFXH2Wire.WRun] with the
    conforming part of [HFXH2Free.IRun].  Here it is carried to
    [TRMade2.RRun], which registers a source for each response and the
    uses of the client, and which SD 2.1 judges:

    - [drop_run], [drop_same]: refusals can be left out of an [RRun] too,
      and which response an octet is of, what the client uses it for, and
      whether a use is astray, stay as they were;
    - [source_exact]: an [RRun] has both ends conforming if and only if
      its connection is that of a [WRun];
    - [every_source]: a [WRun] carries every source;
    - [move_domain], [move_astray], [move_plus]: a property that does not
      look at refusals holds of all [RRun]s with conforming ends if and
      only if it holds of all [RRun]s over a [WRun]; so with SD 2.1's
      [Astray] and [Desync_plus].

    Nothing here says that sources are right: they are not settled by the
    connection ([HSH2Made.astray_not_on_use2]).  No axiom, and no
    definition of SD is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into TRFreeTwo TRFreeRun TRUnits TRUnits2 TRMade2 FSH2Dom.
From FvHttp Require HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Refusals left out *)
Definition unref (e : rev2) : bool := match e with RSay _ e | ROf e => no_refusal e | _ => true end.
Definition drop_ (t : list rev2) : list rev2 := filter unref t.
Lemma drop_app a b : drop_ (a ++ b) = drop_ a ++ drop_ b. Proof. apply filter_app. Qed.
Lemma drop_conn t : conn (drop_ t) = filter no_refusal (conn t).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite drop_app, !conn_app, filter_app, IH. f_equal.
  destruct e as [src|k e|e|p n]; try reflexivity; cbn [drop_ filter unref conn flat_map wire1 app]; destruct (no_refusal e) eqn:N; cbn; rewrite ?N; reflexivity.
Qed.
Lemma drop_makes t : makes (drop_ t) = makes t.
Proof. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite drop_app, !makes_app, IH. f_equal. destruct e as [src|k e|e|p n]; try reflexivity; cbn; destruct (no_refusal e); reflexivity. Qed.
Lemma iread_kept who t : iread who (filter no_refusal t) = iread who t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold iread in *. destruct e; cbn; rewrite ?IH; reflexivity. Qed.
Lemma wrote_kept c up : wrote2 (filter no_refusal c) up = wrote2 c up. Proof. unfold wrote2. now rewrite isaid_kept. Qed.
Lemma took_kept c up : took2 (filter no_refusal c) up = took2 c up. Proof. unfold took2. now rewrite iread_kept. Qed.
Lemma begun_kept j c : Begun2 j (filter no_refusal c) <-> Begun2 j c.
Proof. unfold Begun2, asked2. now rewrite wrote_kept. Qed.
Lemma at2_kept c : at2 (filter no_refusal c) = at2 c. Proof. unfold at2. now rewrite isaid_kept. Qed.
Theorem drop_run t s : RRun t s -> exists s', RRun (drop_ t) s' /\ Hears_more s s'.
Proof.
  induction 1 as [|t s src R (s' & R' & M) P|t s k e s1 R (s' & R' & M) S C Lk|t s e s1 R (s' & R' & M) S C|t s p n R (s' & R' & M) Lv H B].
  - exists ist0. split; [constructor|constructor; auto].
  - exists s'. rewrite drop_app. split; [|exact M]. constructor; [exact R'|]. rewrite (hm_says _ _ M). exact P.
  - assert (N : no_refusal e = true) by (destruct e; try discriminate C; reflexivity). destruct (more_step _ _ _ _ S N M) as (s1' & S' & M'). exists s1'. rewrite drop_app. cbn [drop_ filter unref]. rewrite N. split; [|exact M']. econstructor; [exact R'|exact S'|exact C|]. change (filter unref t) with (drop_ t). now rewrite drop_makes.
  - rewrite drop_app. cbn [drop_ filter unref]. destruct (no_refusal e) eqn:N.
    + destruct (more_step _ _ _ _ S N M) as (s1' & S' & M'). exists s1'. split; [econstructor; [exact R'|exact S'|exact C]|exact M'].
    + exists s'. rewrite app_nil_r. split; [exact R'|]. destruct S; try discriminate N. destruct M as [A1 A2 A3 A4 A5 A6 A7]. constructor; cbn; auto. intros a. unfold at_end. destruct (is_end a who); [discriminate|auto].
  - exists s'. rewrite drop_app. split; [|exact M]. constructor; [exact R'| | |].
    + unfold live2 in *. rewrite (hm_says _ _ M). destruct Lv as [Lv|Lv]; [auto|right; exact (hm_hears _ _ M _ Lv)].
    + change (filter unref t) with (drop_ t). rewrite drop_conn, took_kept. exact H.
    + change (filter unref t) with (drop_ t). rewrite drop_conn. now apply begun_kept.
Qed.
Lemma filter_there {A : Type} (f : A -> bool) x b t : forall a, filter f t = a ++ x :: b -> exists a' b', t = a' ++ x :: b' /\ filter f a' = a /\ filter f b' = b.
Proof.
  induction t as [|y t IH]; intros a E; [destruct a; discriminate E|]. cbn [filter] in E. destruct (f y) eqn:F.
  - destruct a as [|z a]; injection E as <- E; [exists [], t; auto|]. destruct (IH _ E) as (a' & b' & -> & <- & Eb). exists (y :: a'), b'. split; [reflexivity|]. split; [cbn; now rewrite F|exact Eb].
  - destruct (IH _ E) as (a' & b' & -> & <- & Eb). exists (y :: a'), b'. split; [reflexivity|]. split; [cbn; now rewrite F|exact Eb].
Qed.
Lemma takes_kept t p n : Takes (drop_ t) p n <-> Takes t p n.
Proof. unfold Takes, drop_. rewrite filter_In. cbn. tauto. Qed.
Lemma spoken_kept t p k i : Spoken (drop_ t) p k i <-> Spoken t p k i.
Proof.
  split; intros (a & txt & x & b & kd & E & K & L).
  - apply filter_there in E as (a' & b' & -> & <- & _). change (filter unref a') with (drop_ a') in L. rewrite drop_conn, at2_kept in L. exists a', txt, x, b', kd. auto.
  - subst t. exists (drop_ a), txt, x, (drop_ b), kd. rewrite drop_app, drop_conn, at2_kept. auto.
Qed.
Lemma octet_kept t p k : Octet (drop_ t) p k <-> Octet t p k.
Proof. unfold Octet. split; intros (i & O); exists i; now apply spoken_kept. Qed.
Lemma right_kept t k n : Right (drop_ t) k n <-> Right t k n.
Proof.
  split; intros (t0 & (t3 & E & L) & B).
  - apply filter_there in E as (a' & b' & -> & <- & _). change (filter unref a') with (drop_ a') in *. rewrite drop_makes in L. rewrite drop_conn, begun_kept in B. exists a'. split; [now exists b'|exact B].
  - subst t. exists (drop_ t0). rewrite drop_conn, begun_kept. split; [|exact B]. exists (drop_ t3). rewrite drop_app, drop_makes. auto.
Qed.
Theorem drop_same t : (forall p n, Takes (drop_ t) p n <-> Takes t p n) /\ (forall p k i, Spoken (drop_ t) p k i <-> Spoken t p k i) /\ (forall k n, Right (drop_ t) k n <-> Right t k n) /\ (Astray (drop_ t) <-> Astray t).
Proof.
  split; [intros; apply takes_kept|]. split; [intros; apply spoken_kept|]. split; [intros; apply right_kept|].
  unfold Astray. split; intros (p & n & k & T & O & N); exists p, n, k; rewrite takes_kept, octet_kept, right_kept in *; auto.
Qed.

Theorem source_exact pol limit t s : RRun t s -> (Both (fun _ => pol) (fun _ => limit) (conn t) <-> Wired pol limit (conn t)).
Proof. intros R. exact (exact_own _ _ _ _ (rrun_i _ _ R)). Qed.
Corollary source_any t s : RRun t s -> (Conforming (conn t) <-> OnWire (conn t)).
Proof. intros R. exact (exact_any _ _ (rrun_i _ _ R)). Qed.
Theorem every_source pol limit h w src : WRun pol limit h w -> exists t s, RRun t s /\ conn t = map shape h /\ Seen_ w s /\ forall k, k < carried (map shape h) -> nth_error (makes t) k = Some src.
Proof.
  intros R. destruct (wire_lines _ _ _ _ R) as (s & I & Se). destruct (lift_run src _ _ I) as (R2 & E). exists (lift src (map shape h)), s. split; [exact R2|]. split; [exact E|]. split; [exact Se|].
  intros k L. unfold lift. rewrite lifts_makes. now apply nth_error_repeat.
Qed.

(** *** A property moves from one domain to the other *)
Definition Unmoved (Q : list rev2 -> Prop) : Prop := forall t s, RRun t s -> Conforming (conn t) -> (Q (drop_ t) <-> Q t).
Theorem move_domain Q : Unmoved Q ->
  ((forall t s, RRun t s -> Conforming (conn t) -> Q t) <-> (forall pol limit h w t s, WRun pol limit h w -> Forall (fun e => sized (choice_of e)) h -> RRun t s -> conn t = map shape h -> Q t)).
Proof.
  intros U. split; intros H.
  - intros pol limit h w t s W Sz R E. apply (H t s R). apply (source_any _ _ R). exists pol, limit, h, w. rewrite E, shape_kept. auto.
  - intros t s R C. pose proof C as (pol & limit & h & w & W & Sz & E)%(source_any _ _ R). destruct (drop_run _ _ R) as (s' & R' & _). apply (U t s R C). apply (H pol limit h w _ s' W Sz R'). rewrite drop_conn. now rewrite E.
Qed.
Theorem move_astray : Unmoved Astray /\ Unmoved (fun t => ~ Astray t).
Proof. split; intros t s _ _; rewrite (proj2 (proj2 (proj2 (drop_same t)))); reflexivity. Qed.
Theorem move_plus : Unmoved Desync_plus /\ Unmoved (fun t => ~ Desync_plus t).
Proof.
  assert (U : Unmoved Desync_plus).
  { intros t s R C. destruct (drop_run _ _ R) as (s' & R' & _). rewrite (sound_desync _ _ R (conforming_consistent _ _ (rrun_i _ _ R) C)).
    rewrite (sound_desync _ _ R'); [exact (proj1 move_astray t s R C)|]. apply (conforming_consistent _ _ (rrun_i _ _ R')). rewrite drop_conn. now apply conforming_kept. }
  split; [exact U|]. intros t s R C. now rewrite (U t s R C).
Qed.
