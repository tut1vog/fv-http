(** * DELTA-IV (B3): from the states of an implementation to a history

    An implementation has states; [ConnRun.crun] has histories.  A [snap] is
    what a state shows of one connection: the units that the proxy has
    written, those that the source has taken, each with the marks of its own
    end, the items made and those used, and who has closed.

    - [Good]: the duties of one state.  [Move]: the duties of one step, which
      is of one of the two ends;
    - [book_step], [book_run] (B3-04): a run in which each state is [Good]
      and each step a [Move] has a history in [crun], unit by unit, that
      shows at the end what the state shows;
    - [turned], [made_once]: the proxy and the source of that history.  They
      are the largest that keep the rules of [EarlyConn], so nothing of an
      implementation is in them: what it has to keep is in [Good] and [Move];
    - [book_safe] (B3-09): with the cuts of the two lines beside it, there is
      no desync in SD 2.1.  [same_cuts]: the cuts are right where the reader
      has a front part of what was written, with the same marks.
    One connection only, and a source that gives one final response for a
    request.  Nothing is said of several connections or clients. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe.
Import ListNotations.
Set Default Goal Selector "!".

Record snap := Snap { n_put : list piece; n_take : list piece; n_emit : list item; n_got : list kind; n_left : bool; n_shut : bool }.
Definition snap0 : snap := Snap [] [] [] [] false false.
Record Good (s : snap) : Prop := mkGood {
  gd_put : row (n_put s); gd_take : row (n_take s);
  gd_read : length (n_take s) <= length (n_put s); gd_used : length (n_got s) <= length (n_emit s);
  gd_turn : forall p, In p (n_put s) -> p_no p <= fins (n_got s);
  gd_placed : placed 0 (n_emit s) = true;
  gd_begun : forall i, In i (n_emit s) -> exists p, In p (n_take s) /\ i_cause i = Some (p_no p) }.
(** What is used is for a request that was begun before the step. *)
Definition awaited (l : list piece) (g : list kind) : Prop := forall m, m < length g -> exists p, In p l /\ p_no p = fins (firstn m g).
Inductive Move (s s' : snap) : Prop :=
| MvProxy a b : n_put s' = n_put s ++ a -> n_got s' = n_got s ++ b -> (n_left s = true -> a = [] /\ n_left s' = true) -> awaited (n_put s) (n_got s') ->
    n_take s' = n_take s -> n_emit s' = n_emit s -> n_shut s' = n_shut s -> Move s s'
| MvSource a b : n_take s' = n_take s ++ a -> n_emit s' = n_emit s ++ b -> (n_shut s = true -> b = [] /\ n_shut s' = true) ->
    n_put s' = n_put s -> n_got s' = n_got s -> n_left s' = n_left s -> Move s s'.

(** ** The largest proxy and source that keep the rules *)
Definition turned : proxy := fun h => row (puts h) /\ (forall a p b, h = a ++ Put p :: b -> p_no p <= fins (gots a)) /\
  forall a j k b, h = a ++ Got j k :: b -> j = fins (gots a) /\ exists p, In p (puts a) /\ p_no p = j.
Definition made_once : source := fun h => forall a i b, h = a ++ Emit i :: b -> begun a i /\ once a i.
Lemma snoc_front {T} (h a b : list T) e x : h = a ++ x :: b -> h ++ [e] = a ++ x :: (b ++ [e]). Proof. intros ->. now rewrite <- app_assoc. Qed.
Theorem turned_orderly : orderly turned.
Proof.
  constructor.
  - intros h e (R & A & B). right. split; [rewrite puts_app in R; exact (row_front _ _ R)|]. split; [intros a p b E; exact (A _ _ _ (snoc_front _ _ _ e _ E))|intros a j k b E; exact (B _ _ _ _ (snoc_front _ _ _ e _ E))].
  - intros h (R & _). exact R.
  - intros h p (_ & A & _). exact (A h p [] eq_refl).
  - intros h j k (_ & _ & B). exact (proj1 (B h j k [] eq_refl)).
  - intros h j k (_ & _ & B). exact (proj2 (B h j k [] eq_refl)).
Qed.
Theorem made_begun : gives begun made_once. Proof. intros h i H _. exact (proj1 (H h i [] eq_refl)). Qed.
Theorem made_gives_once : gives once made_once. Proof. intros h i H _. exact (proj2 (H h i [] eq_refl)). Qed.
(** Every orderly proxy is one of these. *)
Theorem turned_all P : orderly P -> forall h, P h -> turned h.
Proof.
  intros O h H. split; [exact (or_row _ O _ H)|]. assert (Fr : forall a b, P (a ++ b) -> a = [] \/ P a).
  { intros a b. induction b as [|e b IH] using rev_ind; [rewrite app_nil_r; auto|]. rewrite app_assoc. intros X. destruct (or_cut _ O _ _ X) as [E|Y]; [apply app_eq_nil in E; tauto|exact (IH Y)]. }
  assert (Fc : forall a e b, h = a ++ e :: b -> P (a ++ [e])).
  { intros a e b ->. change (e :: b) with ([e] ++ b) in H. rewrite app_assoc in H. destruct (Fr _ _ H) as [E|Y]; [destruct a; discriminate E|exact Y]. }
  split; [intros a p b E; exact (or_turn _ O _ _ (Fc _ _ _ E))|]. intros a j k b E. split; [exact (or_order _ O _ _ _ (Fc _ _ _ E))|exact (or_wait _ O _ _ _ (Fc _ _ _ E))].
Qed.

(** ** The history of a run *)
Record shows (t : list ev) (s : snap) : Prop := mkShows {
  sh_put : puts (px t) = n_put s; sh_take : takes (sc t) = n_take s; sh_emit : emits (sc t) = n_emit s;
  sh_got : gots (px t) = n_got s; sh_come : comes (px t) = n_got s;
  sh_left : In Leave (px t) <-> n_left s = true; sh_shut : In Shut (sc t) <-> n_shut s = true }.
Local Abbreviation run := (crun turned made_once).
Lemma run_turned t : run t -> turned (px t).
Proof. intros R. destruct (proj1 (crun_said _ _ _ R)) as [E|H]; [rewrite E|exact H]. split; [constructor|]. split; intros a; intros; destruct a; discriminate. Qed.
Lemma run_made t : run t -> made_once (sc t).
Proof. intros R. destruct (proj2 (crun_said _ _ _ R)) as [E|H]; [rewrite E|exact H]. intros a i b E'. destruct a; discriminate E'. Qed.
Lemma turned_other h e : turned h -> puts [e] = [] -> gots [e] = [] -> turned (h ++ [e]).
Proof.
  intros (R & A & B) Ep Eg. split; [rewrite puts_app, Ep, app_nil_r; exact R|]. split; [intros a p b E|intros a j k b E]; apply snoc_split in E as [(-> & -> & E)|(b' & -> & E)]; try (subst e; discriminate); eauto.
Qed.
Lemma made_other h e : made_once h -> emits [e] = [] -> made_once (h ++ [e]).
Proof. intros A Ee a i b E. apply snoc_split in E as [(-> & -> & E)|(b' & -> & E)]; [subst e; discriminate|eauto]. Qed.
Ltac parts := rewrite ?px_app, ?sc_app; cbn [px sc flat_map app]; rewrite ?app_nil_r, ?puts_app, ?gots_app, ?comes_app, ?takes_app, ?emits_app; cbn [puts gots comes takes emits flat_map app]; rewrite ?app_nil_r.
Lemma in_snoc_other {T} (l : list T) e x : e <> x -> (In x (l ++ [e]) <-> In x l).
Proof. intros N. rewrite in_app_iff. cbn. intuition congruence. Qed.
Lemma book_gots b : forall t g, run t -> gots (px t) = g -> comes (px t) = g -> length (g ++ b) <= length (emits (sc t)) -> awaited (puts (px t)) (g ++ b) ->
  exists x, run (t ++ x) /\ gots (px (t ++ x)) = g ++ b /\ comes (px (t ++ x)) = g ++ b /\ puts (px (t ++ x)) = puts (px t) /\ sc (t ++ x) = sc t /\ (In Leave (px (t ++ x)) <-> In Leave (px t)).
Proof.
  induction b as [|k b IH]; intros t g R G C L W; [exists []; rewrite !app_nil_r; tauto|]. rewrite length_app in L. cbn [length] in L.
  destruct (nth_in (emits (sc t)) (length (comes (px t)))) as [i N]; [rewrite C; lia|].
  assert (R1 : run (t ++ [inl (Come k)])) by (apply (CCome _ _ _ i); [exact R|apply turned_other; [exact (run_turned _ R)|reflexivity|reflexivity]|exact N]).
  destruct (W (length g)) as (p & Ip & Ep); [rewrite length_app; cbn; lia|]. rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r in Ep.
  assert (R2 : run ((t ++ [inl (Come k)]) ++ [inl (Got (fins g) k)])).
  { apply CGot; [exact R1| |].
    - pose proof (run_turned _ R1) as (Rw & A & B). split; [rewrite puts_app; cbn; rewrite app_nil_r; exact Rw|]. split; [intros a q c E|intros a j k' c E]; apply snoc_split in E as [(-> & -> & E)|(c' & -> & E)]; try discriminate E; try (eapply A; eassumption); try (eapply B; eassumption).
      injection E; intros; subst j k'. split; [parts; now rewrite G|]. exists p. split; [parts; exact Ip|exact Ep].
    - parts. rewrite C, G. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  rewrite <- app_assoc in R2. cbn [app] in R2. destruct (IH _ (g ++ [k]) R2) as (x & Rx & Gx & Cx & Px & Sx & Lx).
  - parts. now rewrite G.
  - parts. now rewrite C.
  - parts. rewrite <- app_assoc, length_app. cbn. lia.
  - parts. rewrite <- app_assoc. exact W.
  - exists ([inl (Come k); inl (Got (fins g) k)] ++ x). rewrite app_assoc. rewrite <- (app_assoc g [k] b) in Gx, Cx. split; [exact Rx|]. split; [exact Gx|]. split; [exact Cx|]. split; [etransitivity; [exact Px|parts; reflexivity]|]. split; [etransitivity; [exact Sx|parts; reflexivity]|].
    refine (iff_trans Lx _). rewrite px_app. cbn. rewrite in_app_iff. cbn. intuition discriminate.
Qed.
Lemma book_puts a : forall t, run t -> row (puts (px t) ++ a) -> (forall p, In p a -> p_no p <= fins (gots (px t))) -> (a <> [] -> ~ In Leave (px t)) ->
  exists x, run (t ++ x) /\ puts (px (t ++ x)) = puts (px t) ++ a /\ gots (px (t ++ x)) = gots (px t) /\ comes (px (t ++ x)) = comes (px t) /\ sc (t ++ x) = sc t /\ (In Leave (px (t ++ x)) <-> In Leave (px t)).
Proof.
  induction a as [|p a IH]; intros t R Rw T L; [exists []; rewrite !app_nil_r; tauto|]. assert (Rw' : row ((puts (px t) ++ [p]) ++ a)) by (now rewrite <- app_assoc).
  assert (R1 : run (t ++ [inl (Put p)])).
  { apply CPut; [exact R| |apply L; discriminate]. pose proof (run_turned _ R) as (_ & A & B). split; [rewrite puts_app; exact (row_front _ _ Rw')|].
    split; [intros c q d E|intros c j k' d E]; apply snoc_split in E as [(-> & -> & E)|(d' & -> & E)]; try discriminate E; try (eapply A; eassumption); try (eapply B; eassumption). injection E as <-. apply T. now left. }
  destruct (IH _ R1) as (x & Rx & Px & Gx & Cx & Sx & Lx).
  - parts. exact Rw'.
  - intros q I. parts. apply T. now right.
  - intros _. rewrite px_app. cbn. rewrite in_snoc_other by discriminate. apply L. discriminate.
  - exists ([inl (Put p)] ++ x). rewrite app_assoc. split; [exact Rx|]. split; [etransitivity; [exact Px|parts; now rewrite <- app_assoc]|]. split; [etransitivity; [exact Gx|parts; reflexivity]|]. split; [etransitivity; [exact Cx|parts; reflexivity]|]. split; [etransitivity; [exact Sx|parts; reflexivity]|].
    refine (iff_trans Lx _). rewrite px_app. cbn. apply in_snoc_other. discriminate.
Qed.
Lemma book_takes a : forall t, run t -> row (takes (sc t) ++ a) -> length (takes (sc t) ++ a) <= length (puts (px t)) ->
  exists x, run (t ++ x) /\ takes (sc (t ++ x)) = takes (sc t) ++ a /\ emits (sc (t ++ x)) = emits (sc t) /\ px (t ++ x) = px t /\ (In Shut (sc (t ++ x)) <-> In Shut (sc t)).
Proof.
  induction a as [|p a IH]; intros t R Rw L; [exists []; rewrite !app_nil_r; tauto|]. assert (Rw' : row ((takes (sc t) ++ [p]) ++ a)) by (now rewrite <- app_assoc). rewrite length_app in L. cbn in L.
  destruct (nth_in (puts (px t)) (length (takes (sc t)))) as [q N]; [lia|].
  assert (R1 : run (t ++ [inr (Take p)])) by (apply (CTake _ _ _ q); [exact R|apply made_other; [exact (run_made _ R)|reflexivity]|exact N|exact (row_front _ _ Rw')]).
  destruct (IH _ R1) as (x & Rx & Tx & Ex & Px & Sx).
  - parts. exact Rw'.
  - parts. rewrite !length_app. cbn. lia.
  - exists ([inr (Take p)] ++ x). rewrite app_assoc. split; [exact Rx|]. split; [etransitivity; [exact Tx|parts; now rewrite <- app_assoc]|]. split; [etransitivity; [exact Ex|parts; reflexivity]|]. split; [etransitivity; [exact Px|parts; reflexivity]|].
    refine (iff_trans Sx _). rewrite sc_app. cbn. apply in_snoc_other. discriminate.
Qed.
Lemma book_emits b : forall t, run t -> placed 0 (emits (sc t) ++ b) = true -> (forall i, In i b -> exists p, In p (takes (sc t)) /\ i_cause i = Some (p_no p)) -> (b <> [] -> ~ In Shut (sc t)) ->
  exists x, run (t ++ x) /\ emits (sc (t ++ x)) = emits (sc t) ++ b /\ takes (sc (t ++ x)) = takes (sc t) /\ px (t ++ x) = px t /\ (In Shut (sc (t ++ x)) <-> In Shut (sc t)).
Proof.
  induction b as [|i b IH]; intros t R Pl B L; [exists []; rewrite !app_nil_r; tauto|]. assert (Pl' : placed 0 ((emits (sc t) ++ [i]) ++ b) = true) by (now rewrite <- app_assoc).
  pose proof (placed_front _ _ _ Pl') as P1. apply placed_snoc in P1 as [P0 Ci].
  assert (R1 : run (t ++ [inr (Emit i)])).
  { apply CEmit; [exact R| |apply L; discriminate]. intros a i' d E. apply snoc_split in E as [(-> & -> & E)|(d' & -> & E)]; [injection E as E; subst i'|exact (run_made _ R _ _ _ E)]. split; [exact (B i (or_introl eq_refl))|].
    intros n C En. unfold ended in En. apply (placed_fin _ P0) in En. rewrite Ci in C. injection C as C. lia. }
  destruct (IH _ R1) as (x & Rx & Ex & Tx & Px & Sx).
  - parts. exact Pl'.
  - intros i' I. parts. apply B. now right.
  - intros _. rewrite sc_app. cbn. rewrite in_snoc_other by discriminate. apply L. discriminate.
  - exists ([inr (Emit i)] ++ x). rewrite app_assoc. split; [exact Rx|]. split; [etransitivity; [exact Ex|parts; now rewrite <- app_assoc]|]. split; [etransitivity; [exact Tx|parts; reflexivity]|]. split; [etransitivity; [exact Px|parts; reflexivity]|].
    refine (iff_trans Sx _). rewrite sc_app. cbn. apply in_snoc_other. discriminate.
Qed.
Lemma book_leave t s : run t -> shows t s -> exists x, run (t ++ x) /\ shows (t ++ x) (Snap (n_put s) (n_take s) (n_emit s) (n_got s) true (n_shut s)).
Proof.
  intros R [H1 H2 H3 H4 H5 H6 H7]. exists [inl Leave]. split; [apply CLeave; [exact R|apply turned_other; [exact (run_turned _ R)|reflexivity|reflexivity]]|].
  constructor; cbn [n_put n_take n_emit n_got n_left n_shut]; parts; auto. rewrite in_app_iff. cbn. tauto.
Qed.
Lemma book_shut t s : run t -> shows t s -> exists x, run (t ++ x) /\ shows (t ++ x) (Snap (n_put s) (n_take s) (n_emit s) (n_got s) (n_left s) true).
Proof.
  intros R [H1 H2 H3 H4 H5 H6 H7]. exists [inr Shut]. split; [apply CShut; [exact R|apply made_other; [exact (run_made _ R)|reflexivity]]|].
  constructor; cbn [n_put n_take n_emit n_got n_left n_shut]; parts; auto. rewrite in_app_iff. cbn. tauto.
Qed.
Theorem book_step t s s' : run t -> shows t s -> Good s' -> Move s s' -> exists x, run (t ++ x) /\ shows (t ++ x) s'.
Proof.
  intros R [H1 H2 H3 H4 H5 H6 H7] [G1 G2 G3 G4 G5 G6 G7] M. destruct s as [pu ta em go le sh], s' as [pu' ta' em' go' le' sh']. cbn [n_put n_take n_emit n_got n_left n_shut] in *.
  destruct M as [a b E1 E2 L W E3 E4 E5|a b E1 E2 L E3 E4 E5]; cbn [n_put n_take n_emit n_got n_left n_shut] in *; subst.
  - destruct (book_gots b t _ R eq_refl H5) as (x & Rx & Gx & Cx & Px & Sx & Lx); [exact G4|exact W|].
    destruct (book_puts a (t ++ x) Rx) as (y & Ry & Py & Gy & Cy & Sy & Ly).
    + rewrite Px. exact G1.
    + intros p I. rewrite Gx. apply G5. apply in_or_app. now right.
    + intros Na I. rewrite Lx, H6 in I. destruct (L I) as [A _]. now apply Na.
    + rewrite <- app_assoc in Ry, Py, Gy, Cy, Sy, Ly. assert (Sh : shows (t ++ x ++ y) (Snap (puts (px t) ++ a) (takes (sc t)) (emits (sc t)) (gots (px t) ++ b) le sh)).
      { constructor; cbn [n_put n_take n_emit n_got n_left n_shut]; try congruence; try (rewrite Ly, Lx; exact H6); try (rewrite Sy, Sx; exact H7). }
      destruct le' eqn:Lf; [|destruct le; [destruct (L eq_refl) as [_ X]; discriminate X|exists (x ++ y); auto]].
      destruct (book_leave _ _ Ry Sh) as (z & Rz & Sz). exists ((x ++ y) ++ z). rewrite app_assoc. auto.
  - destruct (book_takes a t R) as (x & Rx & Tx & Ex & Px & Sx); [exact G2|exact G3|].
    destruct (book_emits b (t ++ x) Rx) as (y & Ry & Ey & Ty & Py & Sy).
    + rewrite Ex. exact G6.
    + intros i I. rewrite Tx. apply G7. apply in_or_app. now right.
    + intros Nb I. rewrite Sx, H7 in I. destruct (L I) as [A _]. now apply Nb.
    + rewrite <- app_assoc in Ry, Ey, Ty, Py, Sy. assert (Sh : shows (t ++ x ++ y) (Snap (puts (px t)) (takes (sc t) ++ a) (emits (sc t) ++ b) (gots (px t)) le sh)).
      { constructor; cbn [n_put n_take n_emit n_got n_left n_shut]; try congruence; try (rewrite Py, Px; exact H6); try (rewrite Sy, Sx; exact H7). }
      destruct sh' eqn:Lf; [|destruct sh; [destruct (L eq_refl) as [_ X]; discriminate X|exists (x ++ y); auto]].
      destruct (book_shut _ _ Ry Sh) as (z & Rz & Sz). exists ((x ++ y) ++ z). rewrite app_assoc. auto.
Qed.
Lemma shows0 : shows [] snap0. Proof. constructor; cbn; try reflexivity; split; try tauto; discriminate. Qed.

(** ** A system with states *)
Section SYSTEM.
Variables (St : Type) (reach : St -> Prop) (step : St -> St -> Prop) (view : St -> snap -> Prop).
Inductive runs : St -> Prop := RS0 j : reach j -> view j snap0 -> runs j | RSS j j' : runs j -> step j j' -> reach j' -> runs j'.
(** The duties of the implementation. *)
Hypothesis keeps : forall j j' s, reach j -> view j s -> step j j' -> reach j' -> view j' s \/ exists s', view j' s' /\ Good s' /\ Move s s'.
Theorem book_run j : runs j -> exists t s, run t /\ shows t s /\ view j s.
Proof.
  assert (X : runs j -> reach j /\ exists t s, run t /\ shows t s /\ view j s); [|intros R; exact (proj2 (X R))].
  induction 1 as [j H V|j j' _ (H & t & s & R & Sh & V) S H']; (split; [assumption|]); [exists [], snap0; split; [constructor|split; [exact shows0|exact V]]|].
  destruct (keeps _ _ _ H V S H') as [V'|(s' & V' & G & M)]; [exists t, s; auto|]. destruct (book_step _ _ _ R Sh G M) as (x & Rx & Sx). exists (t ++ x), s'. auto.
Qed.
End SYSTEM.

(** ** The cuts, and what follows *)
Definition cuts_ok (s : snap) : Prop := Fit (lasts (n_put s)) (lasts (n_take s)) (n_left s = true) /\ Fit (finals (map i_kind (n_emit s))) (finals (n_got s)) (n_shut s = true).
Theorem same_cuts s j k : n_take s = firstn j (n_put s) -> n_got s = firstn k (map i_kind (n_emit s)) -> cuts_ok s.
Proof.
  assert (F : forall (l : list bool) n q, Fit l (firstn n l) q).
  { intros l n q. apply fit_same_marks. intros m b N. rewrite <- (firstn_skipn n l). now apply nth_app. }
  intros A B. unfold cuts_ok. rewrite A, B. unfold lasts, finals. rewrite <- !firstn_map. split; apply F.
Qed.
Lemma fit_when w r (q q' : Prop) : (q <-> q') -> Fit w r q -> Fit w r q'.
Proof. intros Q F m L. destruct (F m L) as [A B]. split; [|exact B]. intros N [X|X]; apply A; auto. right. now apply Q. Qed.
Lemma shows_lines t s : shows t s -> cuts_ok s -> forall l, line_ok (px t) (sc t) l.
Proof.
  intros [H1 H2 H3 H4 _ H6 H7] [A B] l. unfold line_ok. destruct l; cbn [wrote read gone]; unfold put_marks, read_marks, made_marks, used_marks; rewrite ?H1, ?H2, ?H3, ?H4; [revert A|revert B]; apply fit_when; symmetry; assumption.
Qed.
Theorem book_safe t s : run t -> shows t s -> cuts_ok s -> attributed (px t) (sc t) /\ ~ Conn_desync (px t) (sc t).
Proof.
  intros R Sh C. pose proof (shows_lines _ _ Sh C) as K. pose proof (once_safe _ _ turned_orderly made_begun made_gives_once t R K) as A. split; [exact A|].
  apply (safe_is _ _ (crun_sound _ _ turned_orderly _ R)). split; [exact (K true)|]. split; [exact (K false)|exact A].
Qed.
