(** * DELTA-IV-C (file HcRow): a client connection, and a link of the two

    [ConnEngine.conn_engine] asks of the writer of requests that each one
    begins in its turn: [orderly].  A client that sends requests one behind
    another does not wait.  What SD 2.1 asks of a kind of connection does not
    need it:
    - [wide], [wide_lawful]: the kind of connection where the requests are a
      row and nothing else is asked, of either end;
    - [told_as], [tale_run]: what is known at one moment of a connection is
      the end of an execution of that kind;
    - [two], [two_run], [two_rec], [two_sent]: an execution of the client
      connection and one of the connection behind, as one of the link: first
      the requests, then all that is behind, then the responses.  It is one
      order in which each thing comes after what it needs, and is not said to
      be the order in which it was.
    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlyExact.
From FvHttp Require Import TRCommon TROrigin TRDesync TRBreach TRUnits TRSpots TRRelay TRLink.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe ConnEngine ConnBook ConnReal.
Import ListNotations.
Set Default Goal Selector "!".

(** ** A kind of connection *)
Definition in_row : proxy := fun h => row (puts h).
Definition any_end : source := fun _ => True.
Local Abbreviation wrun := (crun in_row any_end).
Theorem wide_sound t : wrun t -> Sound (px t) (sc t).
Proof.
  induction 1 as [|t p R IH H L|t i k R IH H N|t j k R IH H N|t R IH H|t p q R IH H N W|t i R IH H L|t R IH H]; [repeat split; try apply Row0; cbn; auto; now exists []|..]; destruct IH as [A B C D (z & E)]; rewrite px_app, sc_app; cbn [px sc flat_map app]; rewrite ?app_nil_r;
    constructor; rewrite ?puts_app, ?takes_app, ?comes_app, ?emits_app, ?gots_app; cbn [puts takes comes emits gots flat_map app]; rewrite ?app_nil_r, ?length_app; cbn [length]; auto; try lia; try (now exists z).
  - unfold in_row in H. now rewrite puts_app in H.
  - pose proof (nth_low _ _ _ N). lia.
  - exists (z ++ [k]). now rewrite E, app_assoc.
  - rewrite E in N |- *. rewrite nth_error_app2, Nat.sub_diag in N by lia. destruct z as [|k' z]; [discriminate N|]. injection N as ->. exists z. now rewrite <- app_assoc.
  - pose proof (nth_low _ _ _ N). lia.
Qed.
Definition wide : engine := conn_engine in_row any_end.
Lemma wide_root t m a : wrun t -> nth_error (roots [] (sc t)) m = Some (Some a) -> a < length (put_marks (px t)).
Proof. intros R N. pose proof (wide_sound _ R) as So. destruct (root_place _ _ _ (so_takes _ _ So) N) as (i & j & _ & _ & L & _). pose proof (so_read _ _ So). unfold put_marks, lasts. rewrite length_map. lia. Qed.
Lemma wide_grows t t' : wrun (t ++ t') -> Grows (side_of t) (side_of (t ++ t')).
Proof.
  intros R. constructor; cbn [side_of conn_side s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - exact (facts_more _ _ _ _ R).
  - intros q j. exact (deeds_more _ _ _ _ R _).
  - intros x p n T. unfold used_for in *. rewrite px_app, claims_app. now apply nth_app.
  - intros x p q (E & N & A). split; [exact E|]. rewrite px_app, sc_app, roots_app. split; [now apply nth_app|]. now apply asks_more.
  - intros x p [N|(a & N & A)]; rewrite px_app, sc_app; unfold made_none; rewrite roots_app; [left; now apply nth_app|right]. exists a. split; [now apply nth_app|]. pose proof (wide_root _ _ _ (crun_front _ _ _ _ R) N) as L. intros [Op _]. apply A. split; [|exact L].
    unfold put_marks in *. rewrite puts_app, lasts_app in Op. refine (opens_back _ _ _ _ Op). lia.
  - intros l p n [].
  - intros l p [].
Qed.
Theorem wide_lawful : Lawful wide.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run conn_engine wide].
  - constructor.
  - intros j (q & Q). apply asked_is in Q as (a & _ & [_ L] & _). cbn in L. lia.
  - intros x p M. apply (made_is in_row any_end [] x p (C0 _ _)) in M. cbn in M. lia.
  - exact (crun_front _ _).
  - auto.
  - intros t R _. pose proof (wide_sound _ R) as H. apply conn_fair; [now apply sound_marks|now apply sound_used].
  - exact wide_grows.
  - intros t j _. apply asked_dec.
  - intros t x p R. rewrite (made_is in_row any_end _ x p R). destruct (Nat.lt_ge_cases p (length (emits (sc t)))); [now left|right; lia].
  - intros t x p R _ _ C. apply (made_is in_row any_end _ _ _ R). pose proof (so_come _ _ (wide_sound _ R)). lia.
  - intros t t' _ p _ L. rewrite px_app, comes_app, length_app. lia.
  - intros t t' R _. exact (conn_stays _ _ _ _ R).
  - auto.
  - reflexivity.
  - intros t e _ R. exists [e]. auto.
Qed.

(** ** What is known at one moment, as an execution *)
Fixpoint gets (a l : list kind) : list pev := match l with [] => [] | k :: l => EarlyConn.Got (fins a) k :: gets (a ++ [k]) l end.
Definition asks_ev (g : snap) : list ev := @map piece ev (fun p => inl (EarlyConn.Put p)) (n_put g) ++ if n_left g then [inl Leave] else [].
Definition serves (g : snap) : list ev := @map piece ev (fun p => inr (Take p)) (n_take g) ++ @map item ev (fun i => inr (Emit i)) (n_emit g) ++ if n_shut g then [inr Shut] else [].
Definition uses (g : snap) : list ev := @map kind ev (fun k => inl (Come k)) (n_got g) ++ map inl (gets [] (n_got g)).
Definition told_as (g : snap) : list ev := asks_ev g ++ serves g ++ uses g.
Lemma px_inl l : px (map inl l) = l. Proof. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma sc_inl l : sc (map inl l) = []. Proof. induction l as [|e l IH]; [reflexivity|exact IH]. Qed.
Lemma px_inr l : px (map inr l) = []. Proof. induction l as [|e l IH]; [reflexivity|exact IH]. Qed.
Lemma sc_inr l : sc (map inr l) = l. Proof. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma puts_put l : puts (map EarlyConn.Put l) = l. Proof. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma takes_take l : takes (map Take l) = l. Proof. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma emits_emit l : emits (map Emit l) = l. Proof. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma comes_come l : comes (map Come l) = l. Proof. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma no_puts l : puts (map Come l) = [] /\ gots (map Come l) = [] /\ claims (map Come l) = []. Proof. induction l as [|e l IH]; [auto|exact IH]. Qed.
Lemma no_gots l : gots (map EarlyConn.Put l) = [] /\ comes (map EarlyConn.Put l) = [] /\ claims (map EarlyConn.Put l) = [] /\ ~ In Leave (map EarlyConn.Put l). Proof. induction l as [|e l (A & B & C & D)]; [cbn; auto|]. repeat split; [exact A|exact B|exact C|]. intros [X|X]; [discriminate X|exact (D X)]. Qed.
Lemma no_emits l : emits (map Take l) = [] /\ ~ In Shut (map Take l). Proof. induction l as [|e l (A & B)]; [cbn; auto|]. split; [exact A|]. intros [X|X]; [discriminate X|exact (B X)]. Qed.
Lemma no_takes l : takes (map Emit l) = [] /\ ~ In Shut (map Emit l). Proof. induction l as [|e l (A & B)]; [cbn; auto|]. split; [exact A|]. intros [X|X]; [discriminate X|exact (B X)]. Qed.
Lemma gets_is a l : gots (gets a l) = l /\ puts (gets a l) = [] /\ comes (gets a l) = [] /\ ~ In Leave (gets a l) /\ forall m, m < length l -> nth_error (claims (gets a l)) m = Some (fins (a ++ firstn m l)).
Proof.
  revert a. induction l as [|k l IH]; intros a; [cbn; repeat split; auto; intros; lia|]. destruct (IH (a ++ [k])) as (A & B & C & D & E). cbn [gets]. repeat split; [cbn; now f_equal|exact B|exact C|intros [X|X]; [discriminate X|exact (D X)]|].
  intros [|m] L; [cbn; now rewrite app_nil_r|]. cbn [claims flat_map app nth_error firstn]. cbn in L. etransitivity; [exact (E m ltac:(lia))|]. now rewrite <- app_assoc.
Qed.
Lemma asks_as g : asks_ev g = map inl (map EarlyConn.Put (n_put g) ++ if n_left g then [Leave] else []).
Proof. unfold asks_ev. rewrite map_app, map_map. now destruct (n_left g). Qed.
Lemma serves_as g : serves g = map inr (map Take (n_take g) ++ map Emit (n_emit g) ++ if n_shut g then [Shut] else []).
Proof. unfold serves. rewrite !map_app, !map_map. now destruct (n_shut g). Qed.
Lemma uses_as g : uses g = map inl (map Come (n_got g) ++ gets [] (n_got g)).
Proof. unfold uses. now rewrite map_app, map_map. Qed.
Lemma told_px g : px (told_as g) = (map EarlyConn.Put (n_put g) ++ if n_left g then [Leave] else []) ++ map Come (n_got g) ++ gets [] (n_got g).
Proof. unfold told_as. now rewrite !px_app, asks_as, serves_as, uses_as, !px_inl, px_inr. Qed.
Lemma told_sc g : sc (told_as g) = map Take (n_take g) ++ map Emit (n_emit g) ++ if n_shut g then [Shut] else [].
Proof. unfold told_as. rewrite !sc_app, asks_as, serves_as, uses_as, !sc_inl, sc_inr. cbn [app]. apply app_nil_r. Qed.
Record Told_is (g : snap) : Prop := mkTold {
  td_put : puts (px (told_as g)) = n_put g; td_take : takes (sc (told_as g)) = n_take g; td_emit : emits (sc (told_as g)) = n_emit g; td_got : gots (px (told_as g)) = n_got g;
  td_left : In Leave (px (told_as g)) <-> n_left g = true; td_shut : In Shut (sc (told_as g)) <-> n_shut g = true;
  td_who : forall m, m < length (n_got g) -> nth_error (claims (px (told_as g))) m = Some (fins (firstn m (n_got g))) }.
Theorem told_is g : Told_is g.
Proof.
  pose proof (gets_is [] (n_got g)) as (G1 & G2 & G3 & G4 & G5). pose proof (no_puts (n_got g)) as (C1 & C2 & C3). pose proof (no_gots (n_put g)) as (P1 & P2 & P3 & P4). pose proof (no_emits (n_take g)) as (T1 & T2). pose proof (no_takes (n_emit g)) as (E1 & E2).
  assert (L : forall b : bool, puts (if b then [Leave] else []) = [] /\ gots (if b then [Leave] else []) = [] /\ claims (if b then [Leave] else []) = []) by (intros []; auto). destruct (L (n_left g)) as (L1 & L2 & L3).
  assert (Sh : forall b : bool, takes (if b then [Shut] else []) = [] /\ emits (if b then [Shut] else []) = []) by (intros []; auto). destruct (Sh (n_shut g)) as (S1 & S2).
  constructor; rewrite ?told_px, ?told_sc.
  - rewrite !puts_app, puts_put, L1, C1, G2. now rewrite !app_nil_r.
  - rewrite !takes_app, takes_take, E1, S1. now rewrite !app_nil_r.
  - rewrite !emits_app, emits_emit, T1, S2. cbn. now rewrite app_nil_r.
  - rewrite !gots_app, P1, L2, C2, G1. reflexivity.
  - rewrite !in_app_iff. destruct (n_left g); [cbn; tauto|]. split; [|discriminate]. intros [[X|[]]|[X|X]]; [destruct (P4 X)| |destruct (G4 X)]. apply in_map_iff in X as (? & X & _). discriminate X.
  - rewrite !in_app_iff. destruct (n_shut g); [cbn; tauto|]. split; [|discriminate]. intros [X|[X|[]]]; [destruct (T2 X)|destruct (E2 X)].
  - intros m Lm. rewrite !claims_app, P3, L3, C3. exact (G5 m Lm).
Qed.
Record Fair_g (g : snap) : Prop := mkFairG { fg_put : row (n_put g); fg_take : row (n_take g); fg_read : length (n_take g) <= length (n_put g); fg_used : length (n_got g) <= length (n_emit g) }.
Section TALE.
Variable g : snap.
Hypothesis F : Fair_g g.
Lemma asks_run : wrun (asks_ev g).
Proof.
  assert (A : forall l z, n_put g = l ++ z -> wrun (@map piece ev (fun p => inl (EarlyConn.Put p)) l)).
  { induction l as [|p l IH] using rev_ind; intros z E; [constructor|]. rewrite map_app. cbn [map]. assert (Q : px (@map piece ev (fun p0 => inl (EarlyConn.Put p0)) l) = map EarlyConn.Put l) by (rewrite <- (@map_map _ _ ev EarlyConn.Put inl); apply px_inl).
    apply CPut; [apply (IH (p :: z)); rewrite E, <- app_assoc; reflexivity| |rewrite Q; exact (proj2 (proj2 (proj2 (no_gots l))))]. unfold in_row. rewrite Q. change [EarlyConn.Put p] with (map EarlyConn.Put [p]). rewrite <- map_app, puts_put. apply (row_front _ z). rewrite <- E. exact (fg_put g F). }
  unfold asks_ev. pose proof (A (n_put g) [] (eq_sym (app_nil_r _))) as R. destruct (n_left g); [|now rewrite app_nil_r]. apply CLeave; [exact R|]. unfold in_row. rewrite <- (@map_map _ _ ev EarlyConn.Put inl), px_inl, puts_app, puts_put. cbn. rewrite app_nil_r. exact (fg_put g F).
Qed.
Lemma asks_px : puts (px (asks_ev g)) = n_put g /\ sc (asks_ev g) = [] /\ comes (px (asks_ev g)) = [] /\ gots (px (asks_ev g)) = [].
Proof.
  rewrite asks_as, px_inl, sc_inl, puts_app, comes_app, gots_app, puts_put. destruct (no_gots (n_put g)) as (-> & -> & _). destruct (n_left g); cbn; rewrite app_nil_r; auto.
Qed.
Lemma serves_run : wrun (asks_ev g ++ serves g).
Proof.
  destruct asks_px as (P1 & P2 & _ & _).
  assert (A : forall l z, n_take g = l ++ z -> wrun (asks_ev g ++ @map piece ev (fun p => inr (Take p)) l)).
  { induction l as [|p l IH] using rev_ind; intros z E; [cbn; rewrite app_nil_r; exact asks_run|]. rewrite map_app, app_assoc. cbn [map].
    assert (Q : takes (sc (asks_ev g ++ @map piece ev (fun p0 => inr (Take p0)) l)) = l) by (rewrite sc_app, P2, <- (@map_map _ _ ev Take inr), sc_inr; apply takes_take). assert (Lp : length l < length (n_put g)) by (pose proof (fg_read g F) as X; rewrite E, !length_app in X; cbn in X; lia). destruct (nth_in _ _ Lp) as (p0 & N).
    apply (CTake _ _ _ p0); [apply (IH (p :: z)); rewrite E, <- app_assoc; reflexivity|exact I| |].
    - rewrite Q, px_app, puts_app, P1, <- (@map_map _ _ ev Take inr), px_inr. cbn. now rewrite app_nil_r.
    - rewrite Q. apply (row_front _ z). rewrite <- E. exact (fg_take g F). }
  pose proof (A (n_take g) [] (eq_sym (app_nil_r _))) as R0. unfold serves. rewrite app_assoc.
  assert (D : forall l z, n_emit g = l ++ z -> wrun ((asks_ev g ++ @map piece ev (fun p => inr (Take p)) (n_take g)) ++ @map item ev (fun i => inr (Emit i)) l)).
  { induction l as [|i l IH] using rev_ind; intros z E; [cbn; rewrite app_nil_r; exact R0|]. rewrite map_app, (app_assoc _ (map _ l)). cbn [map]. apply CEmit; [apply (IH (i :: z)); rewrite E, <- app_assoc; reflexivity|exact I|].
    rewrite !sc_app, P2, <- (@map_map _ _ ev Take inr), <- (@map_map _ _ ev Emit inr), !sc_inr. cbn [app]. rewrite in_app_iff. intros [X|X]; [exact (proj2 (no_emits _) X)|exact (proj2 (no_takes _) X)]. }
  pose proof (D (n_emit g) [] (eq_sym (app_nil_r _))) as R1. destruct (n_shut g); [|now rewrite app_nil_r]. rewrite app_assoc. apply CShut; [exact R1|exact I].
Qed.
Lemma more_inl t l : puts l = [] -> in_row (px t) -> in_row (px t ++ l). Proof. unfold in_row. intros E R. now rewrite puts_app, E, app_nil_r. Qed.
Theorem tale_run : wrun (told_as g).
Proof.
  destruct asks_px as (P1 & P2 & P3 & P4). set (t0 := asks_ev g ++ serves g). assert (E0 : px t0 = px (asks_ev g)) by (unfold t0; rewrite px_app, serves_as, px_inr; apply app_nil_r).
  assert (Em : emits (sc t0) = n_emit g) by (unfold t0; rewrite sc_app, P2, serves_as, sc_inr; cbn [app]; rewrite !emits_app, emits_emit, (proj1 (no_emits _)); destruct (n_shut g); cbn; apply app_nil_r).
  assert (Rw : in_row (px t0)) by (unfold in_row; rewrite E0, P1; exact (fg_put g F)).
  assert (A : forall l z, n_got g = l ++ z -> wrun (t0 ++ @map kind ev (fun k => inl (Come k)) l)).
  { induction l as [|k l IH] using rev_ind; intros z E; [cbn; rewrite app_nil_r; exact serves_run|]. rewrite map_app, app_assoc. cbn [map]. assert (Lk : length l < length (n_emit g)) by (pose proof (fg_used g F) as X; rewrite E, !length_app in X; cbn in X; lia). destruct (nth_in _ _ Lk) as (i & N).
    assert (Q : px (t0 ++ @map kind ev (fun k0 => inl (Come k0)) l) = px t0 ++ map Come l) by (rewrite px_app; f_equal; rewrite <- (@map_map _ _ ev Come inl); apply px_inl).
    apply (CCome _ _ _ i); [apply (IH (k :: z)); rewrite E, <- app_assoc; reflexivity| |].
    - rewrite Q, <- app_assoc. apply more_inl; [|exact Rw]. rewrite puts_app, (proj1 (no_puts l)). reflexivity.
    - rewrite Q, sc_app, emits_app, Em, comes_app, E0, P3, comes_come, <- (@map_map _ _ ev Come inl), sc_inl. cbn. now rewrite app_nil_r. }
  pose proof (A (n_got g) [] (eq_sym (app_nil_r _))) as R1. unfold told_as, uses. rewrite !app_assoc. fold t0. set (t1 := t0 ++ @map kind ev (fun k => inl (Come k)) (n_got g)) in *.
  assert (E1 : px t1 = px t0 ++ map Come (n_got g)) by (unfold t1; rewrite px_app; f_equal; rewrite <- (@map_map _ _ ev Come inl); apply px_inl).
  assert (D : forall l a z, n_got g = a ++ l ++ z -> forall t, wrun t -> comes (px t) = n_got g -> gots (px t) = a -> puts (px t) = n_put g -> wrun (t ++ map inl (gets a l))).
  { induction l as [|k l IH]; intros a z E t R C G P; [cbn; now rewrite app_nil_r|]. cbn [gets map]. match goal with |- wrun (?u ++ ?x :: ?v) => replace (u ++ x :: v) with ((u ++ [x]) ++ v) by (now rewrite <- app_assoc) end. apply (IH (a ++ [k]) z).
    - now rewrite E, <- app_assoc.
    - apply CGot; [exact R| |].
      + unfold in_row. rewrite puts_app, P. cbn. rewrite app_nil_r. exact (fg_put g F).
      + rewrite C, G, E, nth_error_app2, Nat.sub_diag by lia. reflexivity.
    - rewrite px_app, comes_app, C. cbn. apply app_nil_r.
    - rewrite px_app, gots_app, G. reflexivity.
    - rewrite px_app, puts_app, P. cbn. apply app_nil_r. }
  apply (D (n_got g) [] []); [now rewrite app_nil_r|exact R1| | |].
  - rewrite E1, comes_app, E0, P3, comes_come. reflexivity.
  - rewrite E1, gots_app, E0, P4. exact (proj1 (proj2 (no_puts _))).
  - rewrite E1, puts_app, E0, P1, (proj1 (no_puts _)). apply app_nil_r.
Qed.
End TALE.
