(** * DELTA-IV (B2): the messages on one line, as each end cuts it

    Units go one way.  Each end says of a unit if a message ends there: the
    writer in [w], the reader in [r], which has no more units than were
    written.  [q]: the writer has given up, and will write no more.

    - [LDeeds], [LSays]: what SD 2.0 and SD 2.1 have as the deeds of the two
      ends and as their claims ([TRDesync], [TRCommon]) for such a line;
    - [line_exact]: the claims contradict each other exactly where there is
      a desync of a message;
    - [fit_is]: that is exactly where the cuts do not [Fit].  An end that the
      reader finds at the last unit that was written is not judged yet,
      unless the writer has given up: nothing on the line tells it from an
      end that is to be;
    - [ldeeds_more]: what was a desync stays one. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRDesync.
Import ListNotations.
Set Default Goal Selector "!".

Definition trues (l : list bool) : nat := length (filter (fun b => b) l).
Lemma trues_app a b : trues (a ++ b) = trues a + trues b.
Proof. unfold trues. now rewrite filter_app, length_app. Qed.
Lemma nth_app {T} (l z : list T) m x : nth_error l m = Some x -> nth_error (l ++ z) m = Some x.
Proof. intros N. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.
Lemma nth_in {T} (l : list T) m : m < length l -> exists x, nth_error l m = Some x.
Proof. intros L. destruct (nth_error l m) as [x|] eqn:N; [now exists x|]. apply nth_error_None in N. lia. Qed.
Lemma nth_low {T} (l : list T) m x : nth_error l m = Some x -> m < length l.
Proof. intros N. apply nth_error_Some. congruence. Qed.

(** ** Where a message begins, and the units that it has *)
Definition opens (l : list bool) (a : nat) : Prop := match a with 0 => True | S m => nth_error l m = Some true end.
Record block (l : list bool) (a z : nat) : Prop := mkBlock {
  bl_open : opens l a; bl_some : a < z; bl_in : z <= length l;
  bl_one : forall m, a <= m -> S m < z -> nth_error l m = Some false }.
Lemma opens_more l l' a : opens l a -> opens (l ++ l') a.
Proof. destruct a; cbn; [auto|apply nth_app]. Qed.
Lemma opens_back l l' a : a <= length l -> opens (l ++ l') a -> opens l a.
Proof. destruct a; cbn; [auto|]. intros L. now rewrite nth_error_app1 by lia. Qed.
Lemma opens_dec l a : opens l a \/ ~ opens l a.
Proof. destruct a; cbn; [now left|]. destruct (nth_error l a) as [[|]|]; [now left|right; discriminate|right; discriminate]. Qed.
Lemma block_more l l' a z : block l a z -> block (l ++ l') a z.
Proof. intros [O A I N]. constructor; [now apply opens_more|exact A|rewrite length_app; lia|]. intros m L1 L2. apply nth_app. auto. Qed.
(** Two that share a unit begin at the same place. *)
Lemma block_one l a z a' z' : block l a z -> block l a' z' -> Nat.max a a' < Nat.min z z' -> a = a'.
Proof.
  intros [O A I N] [O' A' I' N'] M. destruct (Nat.lt_trichotomy a a') as [L|[L|L]]; [|exact L|]; exfalso.
  - destruct a' as [|m]; [lia|]. cbn in O'. rewrite N in O' by lia. discriminate O'.
  - destruct a as [|m]; [lia|]. cbn in O. rewrite N' in O by lia. discriminate O.
Qed.
(** Every unit is in one. *)
Lemma block_at l : forall m, m < length l -> exists a, a <= m /\ block l a (S m).
Proof.
  induction m as [|m IH]; intros L; [exists 0; split; [lia|constructor; cbn; auto; intros; lia]|]. destruct (nth_in l m ltac:(lia)) as [[|] N].
  - exists (S m). split; [lia|]. constructor; [exact N|lia|lia|]. intros; lia.
  - destruct (IH ltac:(lia)) as (a & La & [O A I F]). exists a. split; [lia|]. constructor; [exact O|lia|lia|]. intros k L1 L2. destruct (Nat.eq_dec k m) as [->|Ne]; [exact N|apply F; lia].
Qed.
Lemma block_short l a z z' : block l a z -> a < z' <= z -> block l a z'.
Proof. intros [O A I N] L. constructor; [exact O|lia|lia|]. intros m L1 L2. apply N; lia. Qed.

(** ** The two ends *)
Section Line.
Variables (w r : list bool) (q : Prop).
Inductive LDeeds : deed unit -> Prop :=
| LP_out a z : block w a z -> LDeeds (Put tt a z Open_)
| LP_over a z : block w a (S z) -> nth_error w z = Some true -> LDeeds (Put tt a (S z) Over)
| LP_cut a z : block w a (S z) -> nth_error w z = Some false -> S z = length w -> q -> LDeeds (Put tt a (S z) Cut)
| LG_some a z : block r a z -> LDeeds (Got tt a z false)
| LG_all a z : block r a (S z) -> nth_error r z = Some true -> LDeeds (Got tt a (S z) true).
(** The claims: from, to, and how far. *)
Inductive LSays : nat -> nat -> ext -> Prop :=
| LS_out a z : block w a z -> LSays a z Part
| LS_over a z : block w a (S z) -> nth_error w z = Some true -> LSays a (S z) Whole
| LS_cut a z : block w a (S z) -> nth_error w z = Some false -> S z = length w -> q -> LSays a (S z) Broken
| LS_some a z : block r a z -> LSays a z Part
| LS_all a z : block r a (S z) -> nth_error r z = Some true -> LSays a (S z) Whole.
Definition Fit : Prop := forall m, m < length r ->
  (nth_error r m = Some true -> S m < length w \/ q -> nth_error w m = Some true) /\
  (nth_error w m = Some true -> S m < length r -> nth_error r m = Some true).
Hypothesis Le : length r <= length w.

(** Cuts that fit are the same as far as the reader has come. *)
Lemma fit_opens a : Fit -> a < length r -> (opens w a <-> opens r a).
Proof. intros F L. destruct a as [|m]; [reflexivity|]. destruct (F m ltac:(lia)) as [A B]. cbn. split; intros H; [apply B; [exact H|lia]|apply A; [exact H|left; lia]]. Qed.
Lemma fit_none a z a' z' : Fit -> block w a z -> block r a' z' -> Nat.max a a' < Nat.min z z' -> a = a'.
Proof.
  intros F [O A I N] [O' A' I' N'] M. destruct (Nat.lt_trichotomy a a') as [L|[L|L]]; [|exact L|]; exfalso.
  - apply (fit_opens a' F ltac:(lia)) in O'. destruct a' as [|m]; [lia|]. cbn in O'. rewrite N in O' by lia. discriminate O'.
  - apply (fit_opens a F ltac:(lia)) in O. destruct a as [|m]; [lia|]. cbn in O. rewrite N' in O by lia. discriminate O.
Qed.
Lemma fit_no : Fit -> ~ D_message LDeeds.
Proof.
  intros F D. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M].
  - assert (Bo : block w a z) by (inversion O; subst; assumption). assert (Bg : block r a' z') by (inversion G; subst; assumption). pose proof (bl_some _ _ _ Bg). pose proof (fit_none _ _ _ _ F Bo Bg ltac:(lia)). lia.
  - assert (Bo : block w a z) by (inversion O; subst; assumption). assert (Bg : block r a' z') by (inversion G; subst; assumption). pose proof (fit_none _ _ _ _ F Bo Bg ltac:(lia)). lia.
  - assert (Bo : block w a z) by (inversion O; subst; assumption). inversion G as [| | | |a0 z0 Bg N]; subst. pose proof (bl_in _ _ _ Bo). pose proof (bl_some _ _ _ Bg). pose proof (nth_low _ _ _ N). destruct (F z0 ltac:(lia)) as [A _]. specialize (A N ltac:(left; lia)). rewrite (bl_one _ _ _ Bo z0) in A by lia. discriminate A.
  - inversion O as [|a0 z0 Bo N| | |]; subst. assert (Bg : block r a z') by (inversion G; subst; assumption). pose proof (bl_in _ _ _ Bg). pose proof (bl_some _ _ _ Bo). destruct (F z0 ltac:(lia)) as [_ B]. specialize (B N ltac:(lia)). rewrite (bl_one _ _ _ Bg z0) in B by lia. discriminate B.
  - inversion O as [| |a0 z0 Bo N E Q| |]; subst. inversion G as [| | | |a1 z1 Bg N1]; subst. pose proof (nth_low _ _ _ N1). pose proof (bl_some _ _ _ Bg). destruct (F z1 ltac:(lia)) as [A _]. specialize (A N1 (or_intror Q)). destruct (Nat.eq_dec z1 z0) as [->|Ne]; [congruence|]. rewrite (bl_one _ _ _ Bo z1) in A by lia. discriminate A.
Qed.
Lemma no_fit : ~ D_message LDeeds -> Fit.
Proof.
  intros N m. induction m as [m IH] using lt_wf_ind. intros L. destruct (block_at w m ltac:(lia)) as (a & La & B). destruct (block_at r m L) as (a' & La' & B').
  assert (E : a = a').
  { destruct (Nat.lt_trichotomy a a') as [Q|[Q|Q]]; [|exact Q|]; exfalso; apply N.
    - refine (DM_inside _ _ _ _ _ _ _ _ (LP_out _ _ B) (LG_some _ _ B') _); lia.
    - refine (DM_across _ _ _ _ _ _ _ _ (LP_out _ _ B) (LG_some _ _ B') _ _); lia. }
  subst a'. destruct (nth_in w m ltac:(lia)) as [b Nb]. destruct (nth_in r m L) as [b' Nb']. split.
  - intros T K. destruct b; [exact Nb|]. exfalso. apply N. destruct (Nat.eq_dec (S m) (length w)) as [E|Ne].
    + destruct K as [K|K]; [lia|]. refine (DM_cut _ _ _ _ _ (LP_cut _ _ B Nb E K) (LG_all _ _ B' T) _); lia.
    + assert (B2 : block w a (S (S m))) by (destruct B as [O A I F]; constructor; [exact O|lia|lia|]; intros k L1 L2; destruct (Nat.eq_dec k m) as [->|X]; [exact Nb|apply F; lia]).
      refine (DM_short _ _ _ _ _ _ (LP_out _ _ B2) (LG_all _ _ B' T) _); lia.
  - intros T K. destruct b'; [exact Nb'|]. exfalso. apply N.
    assert (B2 : block r a (S (S m))) by (destruct B' as [O A I F]; constructor; [exact O|lia|lia|]; intros k L1 L2; destruct (Nat.eq_dec k m) as [->|X]; [exact Nb'|apply F; lia]).
    refine (DM_long _ _ _ _ _ _ (LP_over _ _ B T) (LG_some _ _ B2) _); lia.
Qed.
(** One or the other, and it can be told which. *)
Lemma fit_at m : q \/ ~ q -> m < length r -> ((nth_error r m = Some true -> S m < length w \/ q -> nth_error w m = Some true) /\ (nth_error w m = Some true -> S m < length r -> nth_error r m = Some true)) \/ D_message LDeeds.
Proof.
  intros Dq L. destruct (block_at w m ltac:(lia)) as (a & La & B). destruct (block_at r m L) as (a' & La' & B').
  destruct (Nat.lt_trichotomy a a') as [Q|[<-|Q]]; [right; refine (DM_inside _ _ _ _ _ _ _ _ (LP_out _ _ B) (LG_some _ _ B') _); lia| |right; refine (DM_across _ _ _ _ _ _ _ _ (LP_out _ _ B) (LG_some _ _ B') _ _); lia].
  destruct (nth_in w m ltac:(lia)) as [b Nb]. destruct (nth_in r m L) as [b' Nb'].
  assert (Up : forall l, block l a (S m) -> nth_error l m = Some false -> S m < length l -> block l a (S (S m))) by (intros l [O A I F] N K; constructor; [exact O|lia|lia|]; intros k L1 L2; destruct (Nat.eq_dec k m) as [->|X]; [exact N|apply F; lia]).
  destruct b, b'; [left; auto| |  |left; split; congruence].
  - destruct (Nat.eq_dec (S m) (length r)) as [E|Ne]; [left; split; [congruence|lia]|right]. refine (DM_long _ _ _ _ _ _ (LP_over _ _ B Nb) (LG_some _ _ (Up _ B' Nb' ltac:(lia))) _). lia.
  - destruct (Nat.eq_dec (S m) (length w)) as [E|Ne].
    + destruct Dq as [K|K]; [right|left; split; [intros _ [X|X]; [lia|now destruct K]|congruence]]. refine (DM_cut _ _ _ _ _ (LP_cut _ _ B Nb E K) (LG_all _ _ B' Nb') _). lia.
    + right. refine (DM_short _ _ _ _ _ _ (LP_out _ _ (Up _ B Nb ltac:(lia))) (LG_all _ _ B' Nb') _). lia.
Qed.
Theorem fit_or : q \/ ~ q -> Fit \/ D_message LDeeds.
Proof.
  intros Dq. assert (G : forall k, k <= length r -> (forall m, m < k -> (nth_error r m = Some true -> S m < length w \/ q -> nth_error w m = Some true) /\ (nth_error w m = Some true -> S m < length r -> nth_error r m = Some true)) \/ D_message LDeeds).
  { induction k as [|k IH]; intros L; [left; intros; lia|]. destruct (IH ltac:(lia)) as [H|H]; [|now right]. destruct (fit_at k Dq ltac:(lia)) as [H'|H']; [left|now right]. intros m Lm. destruct (Nat.eq_dec m k) as [->|Ne]; [exact H'|apply H; lia]. }
  destruct (G (length r) (Nat.le_refl _)) as [H|H]; [left; exact H|now right].
Qed.
Theorem fit_is : Fit <-> ~ D_message LDeeds.
Proof. split; [exact fit_no|exact no_fit]. Qed.

(** *** The claims *)
Lemma says_block a z e : LSays a z e -> (block w a z \/ block r a z) /\ match e with Part => True | Whole => exists k, z = S k /\ (block w a z /\ nth_error w k = Some true \/ block r a z /\ nth_error r k = Some true) | Broken => q /\ z = length w /\ exists k, z = S k /\ block w a z /\ nth_error w k = Some false end.
Proof. intros H. inversion H; subst; split; eauto 8. Qed.
Lemma deeds_put a z : block w a z -> LDeeds (Put tt a z Open_). Proof. exact (LP_out a z). Qed.
(** Two claims on a unit: from the same place, and none is whole short of the other, or given up. *)
Definition Says_same : Prop := forall a z e a' z' e', LSays a z e -> LSays a' z' e' -> Nat.max a a' < Nat.min z z' -> a = a' /\ (e = Whole -> z' <= z /\ e' <> Broken) /\ (e' = Whole -> z <= z' /\ e <> Broken).
Lemma whole_over a z a' z' e' : Fit -> a = a' -> LSays a z Whole -> LSays a' z' e' -> z' <= z /\ e' <> Broken.
Proof.
  intros F <- H H'. apply says_block in H as [_ (k & -> & Hk)]. apply says_block in H' as [B' He].
  assert (Lk : z' <= S k).
  { destruct (Nat.le_gt_cases z' (S k)) as [L|L]; [exact L|exfalso]. destruct Hk as [[B N]|[B N]], B' as [B'|B']; pose proof (bl_some _ _ _ B) as So; pose proof (bl_in _ _ _ B'); pose proof (bl_one _ _ _ B' k ltac:(lia) L) as N'; try congruence.
    - destruct (F k ltac:(lia)) as [_ X]. rewrite X in N' by (auto; lia). discriminate N'.
    - pose proof (nth_low _ _ _ N). destruct (F k ltac:(lia)) as [X _]. rewrite X in N' by (auto; left; lia). discriminate N'. }
  split; [exact Lk|]. intros ->. destruct He as (Q & E & k' & E' & B2 & N2). destruct Hk as [[B N]|[B N]].
  - pose proof (bl_in _ _ _ B). assert (k = k') by lia. congruence.
  - pose proof (nth_low _ _ _ N). destruct (F k ltac:(lia)) as [X _]. specialize (X N (or_intror Q)). assert (k = k') by lia. congruence.
Qed.
Theorem fit_same : Fit -> Says_same.
Proof.
  intros F a z e a' z' e' H H' M. assert (E : a = a').
  { apply says_block in H as [[B|B] _], H' as [[B'|B'] _].
    - exact (block_one _ _ _ _ _ B B' M).
    - exact (fit_none _ _ _ _ F B B' M).
    - symmetry. apply (fit_none _ _ _ _ F B' B). lia.
    - exact (block_one _ _ _ _ _ B B' M). }
  split; [exact E|]. split; intros ->; [exact (whole_over _ _ _ _ _ F E H H')|exact (whole_over _ _ _ _ _ F (eq_sym E) H' H)].
Qed.
Definition ext_of (e : extent) : ext := match e with Open_ => Part | Over => Whole | Cut => Broken end.
Lemma put_says l a z e : LDeeds (Put l a z e) -> LSays a z (ext_of e).
Proof. intros H. inversion H; subst; cbn; [now apply LS_out|now apply LS_over|now apply LS_cut]. Qed.
Lemma got_says l a z v : LDeeds (Got l a z v) -> LSays a z (if v then Whole else Part).
Proof. intros H. inversion H; subst; cbn; [now apply LS_some|now apply LS_all]. Qed.
Lemma says_wide a z e : LSays a z e -> a < z. Proof. intros H. apply says_block in H as [[B|B] _]; exact (bl_some _ _ _ B). Qed.
Theorem line_exact : Says_same <-> ~ D_message LDeeds.
Proof.
  split; [|intros N; apply fit_same, fit_is, N]. intros S D. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply put_says in O; apply got_says in G; pose proof (says_wide _ _ _ O); pose proof (says_wide _ _ _ G).
  - destruct (S _ _ _ _ _ _ O G ltac:(lia)) as [E _]. lia.
  - destruct (S _ _ _ _ _ _ O G ltac:(lia)) as [E _]. lia.
  - destruct (S _ _ _ _ _ _ O G ltac:(lia)) as (_ & _ & E). destruct (E eq_refl). lia.
  - destruct (S _ _ _ _ _ _ O G ltac:(lia)) as (_ & E & _). destruct (E eq_refl). lia.
  - destruct (S _ _ _ _ _ _ O G ltac:(lia)) as (_ & _ & E). destruct (E eq_refl) as [_ E2]. now apply E2.
Qed.
End Line.

(** ** More of it *)
Lemma ldeeds_more w w' r r' (q q' : Prop) : (q -> w' = [] /\ q') -> forall d, LDeeds w r q d -> LDeeds (w ++ w') (r ++ r') q' d.
Proof.
  intros Q d H. inversion H as [a z B|a z B N|a z B N E K|a z B|a z B N]; subst.
  - apply LP_out. now apply block_more.
  - apply LP_over; [now apply block_more|now apply nth_app].
  - destruct (Q K) as [-> K']. rewrite app_nil_r. now apply LP_cut.
  - apply LG_some. now apply block_more.
  - apply LG_all; [now apply block_more|now apply nth_app].
Qed.
Lemma lsays_more w w' r r' (q q' : Prop) : (q -> w' = [] /\ q') -> forall a z e, LSays w r q a z e -> LSays (w ++ w') (r ++ r') q' a z e.
Proof.
  intros Q a z e H. inversion H as [? ? B|? z0 B N|? z0 B N E K|? ? B|? z0 B N]; subst.
  - apply LS_out. now apply block_more.
  - apply LS_over; [now apply block_more|now apply nth_app].
  - destruct (Q K) as [-> K']. rewrite app_nil_r. now apply LS_cut.
  - apply LS_some. now apply block_more.
  - apply LS_all; [now apply block_more|now apply nth_app].
Qed.
(** Cuts that fit now did fit before. *)
Lemma fit_front w w' r r' (q q' : Prop) : length r <= length w -> (q -> w' = [] /\ q') -> Fit (w ++ w') (r ++ r') q' -> Fit w r q.
Proof.
  intros L Q F m Lm. destruct (F m ltac:(rewrite length_app; lia)) as [A B]. rewrite !nth_error_app1 in A, B by lia. rewrite !length_app in A, B. split.
  - intros H K. apply A; [exact H|]. destruct K as [K|K]; [left; lia|right; now apply Q].
  - intros H K. apply B; [exact H|lia].
Qed.
(** As far as the reader has come, the count is the same. *)
Lemma fit_firstn w r q a : length r <= length w -> Fit w r q -> a < length r -> firstn a w = firstn a r.
Proof.
  intros L F. induction a as [|a IH]; intros La; [reflexivity|]. destruct (nth_in w a ltac:(lia)) as [x X]. destruct (nth_in r a ltac:(lia)) as [y Y].
  assert (S1 : forall (l : list bool) k b, nth_error l k = Some b -> firstn (S k) l = firstn k l ++ [b]).
  { clear. induction l as [|c l IH]; intros [|k] b N; try discriminate N; [now injection N as ->|]. cbn in N. cbn [firstn app]. f_equal. now apply IH. }
  rewrite (S1 _ _ _ X), (S1 _ _ _ Y), IH by lia. f_equal. f_equal. destruct (F a ltac:(lia)) as [A B]. destruct x, y; try reflexivity; [rewrite B in Y by (auto; lia); discriminate Y|rewrite A in X by (auto; left; lia); discriminate X].
Qed.
Lemma count_next (l : list bool) k b : nth_error l k = Some b -> trues (firstn (S k) l) = trues (firstn k l) + if b then 1 else 0.
Proof.
  revert k. induction l as [|c l IH]; intros [|k] N; try discriminate N; [injection N as ->; now destruct b|]. cbn in N. specialize (IH _ N). rewrite !firstn_cons. unfold trues in *. cbn [filter]. destruct c; cbn [length]; now rewrite IH.
Qed.
(** The same, said with the numbers: each unit that was read is in the
    message with the same number, and an end that was read is one, as far as
    that is settled. *)
Theorem fit_counts w r q : length r <= length w -> (Fit w r q <-> forall m, m < length r -> trues (firstn m w) = trues (firstn m r) /\ (nth_error r m = Some true -> S m < length w \/ q -> nth_error w m = Some true)).
Proof.
  intros L. split.
  - intros F m Lm. split; [now rewrite (fit_firstn _ _ _ _ L F Lm)|apply (F m Lm)].
  - intros H m Lm. split; [apply (H m Lm)|]. intros W Ls. destruct (nth_in r m Lm) as [b B]. destruct (H _ Ls) as [E _]. rewrite (count_next _ _ _ W), (count_next _ _ _ B) in E. destruct (H _ Lm) as [E0 _]. destruct b; [exact B|lia].
Qed.
Lemma fit_same_marks w r q : (forall m b, nth_error r m = Some b -> nth_error w m = Some b) -> Fit w r q.
Proof. intros H m L. destruct (nth_in r m L) as [b N]. pose proof (H _ _ N) as N'. split; congruence. Qed.
