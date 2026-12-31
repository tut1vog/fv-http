(** * DELTA-IV (B3): the side of SD 2.1 that a state shows

    SD 2.1 has a [side] for a connection: the messages, for which request an
    octet is used, and for which it was made ([s_for]).  [ConnSide] reads it
    off a history of [ConnRun]; an implementation has no such history.
    - [snap_side]: the side by what a state shows ([ConnBook.snap]) alone;
    - [shows_side]: it is, in both directions, the side of each history of
      [crun] that shows this state, if the request line has no wrong cut;
    - [side_from]: so an implementation has to say of its own records only
      where the messages are, for which request it used a unit, and for the
      request beginning at which unit it was made.  That is [rg_up] of
      [TRLinkReal.Registers] for this connection ([ConnDuty.impl_registers]).
    [made_for] is not a choice of the history then: it is what the state has
    on record.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRDesync TRRelay TRLinkReal.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe ConnBook.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Two histories with the same marks *)
Section Same.
Variables (ph ph' : list pev) (sh sh' : list sev).
Hypotheses (W : forall l, wrote ph' sh' l = wrote ph sh l) (Rd : forall l, read ph' sh' l = read ph sh l) (Gn : forall l, gone ph sh l -> gone ph' sh' l).
Lemma deeds_same d : CDeeds ph sh d -> CDeeds ph' sh' d.
Proof.
  intros H. destruct H as [l a z e H|l a z v H|a H].
  - apply CD_put. rewrite W, Rd. inversion H; subst; constructor; auto.
  - apply CD_got. rewrite W, Rd. inversion H; subst; constructor; auto.
  - pose proof (W true) as E. cbn [wrote] in E. unfold number. rewrite <- E. apply CD_ask. unfold asks in *. rewrite E. exact H.
Qed.
Lemma facts_same f : CFacts ph sh f -> CFacts ph' sh' f.
Proof.
  intros H. destruct H as [l a z e H|a H].
  - apply CF_say. rewrite W, Rd. inversion H; subst; solve [eapply LS_out; eauto|eapply LS_over; eauto|eapply LS_cut; eauto|eapply LS_some; eauto|eapply LS_all; eauto].
  - pose proof (W true) as E. cbn [wrote] in E. unfold number. rewrite <- E. apply CF_who. unfold asks in *. rewrite E. exact H.
Qed.
End Same.

(** ** The side of a state *)
Definition ph_of (g : snap) : list pev := map Put (n_put g) ++ map (Got 0) (n_got g) ++ if n_left g then [Leave] else [].
Definition sh_of (g : snap) : list sev := map Take (n_take g) ++ map Emit (n_emit g) ++ if n_shut g then [Shut] else [].
(** Request [j] begins at unit [a]. *)
Definition begins (g : snap) (j a : nat) : Prop := asks (ph_of g) a /\ number (ph_of g) a = j.
Definition used_at (g : snap) (_ : unit) (m n : nat) : Prop := m < length (n_got g) /\ n = fins (firstn m (n_got g)).
Definition made_at (g : snap) (_ : unit) (m : nat) (q : bool * nat) : Prop := fst q = true /\ exists i j, nth_error (n_emit g) m = Some i /\ i_cause i = Some j /\ begins g j (snd q).
Definition snap_side (g : snap) : side bool unit :=
  Side _ _ (CFacts (ph_of g) (sh_of g)) (CDeeds (ph_of g) (sh_of g)) (used_at g) (made_at g) (fun _ _ => False) (fun _ _ _ => False) (fun _ _ => False).
Lemma of_puts g : puts (ph_of g) = n_put g.
Proof.
  unfold ph_of. rewrite !puts_app. assert (A : forall l, puts (map Put l) = l) by (induction l as [|x l IH]; [reflexivity|cbn; now f_equal]). assert (B : forall l, puts (map (Got 0) l) = []) by (induction l as [|x l IH]; [reflexivity|exact IH]). rewrite A, B. destruct (n_left g); cbn; now rewrite app_nil_r.
Qed.
Lemma of_gots g : gots (ph_of g) = n_got g.
Proof.
  unfold ph_of. rewrite !gots_app. assert (A : forall l, gots (map Put l) = []) by (induction l as [|x l IH]; [reflexivity|exact IH]). assert (B : forall l, gots (map (Got 0) l) = l) by (induction l as [|x l IH]; [reflexivity|cbn; now f_equal]). rewrite A, B. destruct (n_left g); cbn; now rewrite app_nil_r.
Qed.
Lemma of_takes g : takes (sh_of g) = n_take g.
Proof.
  unfold sh_of. rewrite !takes_app. assert (A : forall l, takes (map Take l) = l) by (induction l as [|x l IH]; [reflexivity|cbn; now f_equal]). assert (B : forall l, takes (map Emit l) = []) by (induction l as [|x l IH]; [reflexivity|exact IH]). rewrite A, B. destruct (n_shut g); cbn; now rewrite app_nil_r.
Qed.
Lemma of_emits g : emits (sh_of g) = n_emit g.
Proof.
  unfold sh_of. rewrite !emits_app. assert (A : forall l, emits (map Take l) = []) by (induction l as [|x l IH]; [reflexivity|exact IH]). assert (B : forall l, emits (map Emit l) = l) by (induction l as [|x l IH]; [reflexivity|cbn; now f_equal]). rewrite A, B. destruct (n_shut g); cbn; now rewrite app_nil_r.
Qed.
Lemma of_leave g : In Leave (ph_of g) <-> n_left g = true.
Proof. unfold ph_of. rewrite !in_app_iff, !in_map_iff. destruct (n_left g); cbn; split; auto; try discriminate; intros [(x & E & _)|[(x & E & _)|[]]]; discriminate E. Qed.
Lemma of_shut g : In Shut (sh_of g) <-> n_shut g = true.
Proof. unfold sh_of. rewrite !in_app_iff, !in_map_iff. destruct (n_shut g); cbn; split; auto; try discriminate; intros [(x & E & _)|[(x & E & _)|[]]]; discriminate E. Qed.

(** ** It is the side of the history *)
Lemma begins_place g j a : row (n_put g) -> a < length (n_put g) -> opens (lasts (n_put g)) a -> (exists x, nth_error (n_put g) a = Some x /\ p_no x = j) -> begins g j a.
Proof.
  intros R L O (x & N & E). unfold begins, asks, number, put_marks. rewrite of_puts. split; [split; [exact O|unfold lasts; now rewrite length_map]|]. rewrite <- E. exact (row_number _ R _ _ N).
Qed.
Theorem shows_side t g : crun turned made_once t -> shows t g -> line_ok (px t) (sc t) true -> Same_side (snap_side g) (conn_side (px t) (sc t)).
Proof.
  intros R Sh K. pose proof (crun_sound _ _ turned_orderly _ R) as Sd. pose proof (sound_marks _ _ Sd) as [Lq _]. pose proof (run_made _ R) as Md. destruct Sh as [H1 H2 H3 H4 _ H6 H7].
  assert (W : forall l, wrote (px t) (sc t) l = wrote (ph_of g) (sh_of g) l) by (intros []; cbn [wrote]; unfold put_marks, made_marks; [now rewrite H1, of_puts|now rewrite H3, of_emits]).
  assert (Rd : forall l, read (px t) (sc t) l = read (ph_of g) (sh_of g) l) by (intros []; cbn [read]; unfold read_marks, used_marks; [now rewrite H2, of_takes|now rewrite H4, of_gots]).
  assert (Gn : forall l, gone (px t) (sc t) l <-> gone (ph_of g) (sh_of g) l) by (intros []; cbn [gone]; [now rewrite H6, of_leave|now rewrite H7, of_shut]).
  assert (Bg : all_begun (sc t)) by (intros a i b E; exact (proj1 (Md a i b E))).
  assert (Mk : put_marks (px t) = put_marks (ph_of g)) by (pose proof (W true) as X; exact X).
  assert (Ro : forall m a, nth_error (roots [] (sc t)) m = Some (Some a) -> exists i, nth_error (n_emit g) m = Some i /\ i_cause i = Some (number (ph_of g) a) /\ asks (ph_of g) a).
  { intros m a N. destruct (root_place _ _ _ (so_takes _ _ Sd) N) as (i & j & E & C & L & Op & T). assert (La : a < length (read_marks (sc t))) by (unfold read_marks, lasts; now rewrite length_map). exists i. rewrite <- H3. split; [exact E|]. unfold number, asks. rewrite <- Mk. split.
    - rewrite C, <- T. do 2 f_equal. symmetry. exact (fit_firstn _ _ _ _ Lq K La).
    - split; [exact (proj2 (fit_opens _ _ _ Lq _ K La) Op)|lia]. }
  assert (Fo : forall m a, made_for (px t) (sc t) tt m (true, a) <-> made_at g tt m (true, a)).
  { intros m a. unfold made_for, made_at. cbn [fst snd]. split.
    - intros (_ & N & _). split; [reflexivity|]. destruct (Ro _ _ N) as (i & E & C & As). exists i, (number (ph_of g) a). split; [exact E|]. split; [exact C|split; [exact As|reflexivity]].
    - intros (_ & i & j & E & C & As & Nu). split; [reflexivity|]. destruct (nth_in (roots [] (sc t)) m) as [[b|] N]; [rewrite roots_len, H3; exact (nth_low _ _ _ E)| |].
      + destruct (Ro _ _ N) as (i' & E' & C' & As'). rewrite E in E'. injection E' as <-. rewrite C in C'. injection C' as C'. assert (b = a) as -> by (apply (number_one _ _ _ As' As); congruence). split; [exact N|]. unfold asks in *. now rewrite Mk.
      + exfalso. destruct (roots_at _ _ _ N) as (x & i' & b & E' & _ & _ & Q). exact (begun_root _ _ (Bg _ _ _ E') (eq_sym Q)). }
  assert (Us : forall m n, used_for (px t) tt m n <-> used_at g tt m n).
  { intros m n. unfold used_for, used_at. rewrite <- H4. split.
    - intros C. pose proof (nth_low _ _ _ C) as L. rewrite claims_len in L. split; [exact L|]. exact (proj1 (claim_order _ turned_orderly _ (proj1 (crun_said _ _ _ R)) _ _ C)).
    - intros (L & ->). destruct (nth_in (claims (px t)) m) as [n N]; [now rewrite claims_len|]. rewrite N. f_equal. exact (proj1 (claim_order _ turned_orderly _ (proj1 (crun_said _ _ _ R)) _ _ N)). }
  assert (Nn : forall m, ~ made_none (px t) (sc t) tt m).
  { intros m [N|(a & N & Na)].
    - destruct (roots_at _ _ _ N) as (x & i & b & E & _ & _ & Q). exact (begun_root _ _ (Bg _ _ _ E) (eq_sym Q)).
    - destruct (Ro _ _ N) as (_ & _ & _ & As). apply Na. unfold asks in *. now rewrite Mk. }
  split; constructor; cbn [snap_side conn_side s_facts s_deeds s_takes s_for s_none s_took s_unsent]; try (intros; contradiction).
  - apply facts_same; [exact W|exact Rd|intros l; apply Gn].
  - apply deeds_same; [exact W|exact Rd|intros l; apply Gn].
  - intros [] m n. apply Us.
  - intros [] m [l a] H. pose proof H as (E & _). cbn in E. subst l. now apply Fo.
  - apply facts_same; [intros l; symmetry; apply W|intros l; symmetry; apply Rd|intros l; apply Gn].
  - apply deeds_same; [intros l; symmetry; apply W|intros l; symmetry; apply Rd|intros l; apply Gn].
  - intros [] m n. apply Us.
  - intros [] m [l a] H. pose proof H as (E & _). cbn in E. subst l. now apply Fo.
  - intros [] m H. exact (Nn m H).
Qed.

(** ** The records of an implementation *)
Section Own.
Variables (g : snap) (takes_ : unit -> nat -> nat -> Prop) (for_ : unit -> nat -> bool * nat -> Prop) (none_ : unit -> nat -> Prop).
Hypotheses (Ht : forall m n, takes_ tt m n <-> used_at g tt m n) (Hf : forall m q, for_ tt m q <-> made_at g tt m q) (Hn : forall m, ~ none_ tt m).
(** The messages as the state shows them; the rest from its own records. *)
Definition own_side : side bool unit := Side _ _ (CFacts (ph_of g) (sh_of g)) (CDeeds (ph_of g) (sh_of g)) takes_ for_ none_ (fun _ _ _ => False) (fun _ _ => False).
Theorem side_from t : crun turned made_once t -> shows t g -> line_ok (px t) (sc t) true -> Same_side own_side (conn_side (px t) (sc t)).
Proof.
  intros R Sh K. refine (same_trans _ _ _ _ (shows_side t g R Sh K)). split; constructor; cbn [own_side snap_side s_facts s_deeds s_takes s_for s_none s_took s_unsent]; auto; try (intros; contradiction).
  - intros [] m n. apply Ht.
  - intros [] m q. apply Hf.
  - intros [] m H. exact (Hn m H).
  - intros [] m n. apply Ht.
  - intros [] m q. apply Hf.
Qed.
End Own.
