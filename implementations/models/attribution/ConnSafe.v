(** * DELTA-IV (B2): from [right] to the attribution of SD 2.1

    - [attributed_right] (B2-03): where the cuts of the requests fit, the
      attribution of SD 2.1 is [right] and one thing more, [grounded]: the
      source had read something of that request when it wrote the item.
      [right] has only the number that the item is labelled with;
    - [joint_desync]: in a run of [joint] both lines fit, so that SD 2.1 has
      a desync of the connection exactly where [right] or [grounded] fails;
    - [request_line], [response_line] (B2-06): what DELTA-O43 and DELTA-O44
      ask, in the words of the two histories;
    - [once_safe], [once_exact] (B2-07): a source that responds to requests
      it has begun to read, and that writes nothing after a final response
      for the same: there is a desync exactly where one of the two lines has
      one, of a message.  What is asked beside the rules of each side is
      that alone, and it is what SD 2.1 asks (B2-06);
    - [late_safe]: a source that may write more while it has not read the
      body, and a proxy that puts nothing after a request with a body.  Here
      [Same_words] is asked, which is more: also the end of a head;
    - [late_exact]: that rule is the exact line for SD 2.1 too, for the class
      of all such sources;
    - [part_taken], [cut_not_whole] (B2-04): what was used before a response
      was whole, or before one end gave up, is judged as all the rest is;
    - [unused_free]: what was not used is not judged. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRDesync TRSpots.
From FvHttp Require Import TRRelay.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyStops.
From DMAttr Require Import LineCuts ConnRun ConnSide.
Import ListNotations.
Set Default Goal Selector "!".

Definition Conn_desync (ph : list pev) (sh : list sev) : Prop := Desync_on (conn_side ph sh).
Definition line_desync (ph : list pev) (sh : list sev) (l : bool) : Prop := TRDesync.D_message (LDeeds (wrote ph sh l) (read ph sh l) (gone ph sh l)).
(** Each item that was used is for a request of which the source had read something. *)
Definition grounded (ph : list pev) (sh : list sev) : Prop := forall m j, nth_error (claims ph) m = Some j -> nth_error (roots [] sh) m <> Some None.
Lemma ok_line ph sh l : Sound ph sh -> (line_ok ph sh l <-> ~ line_desync ph sh l).
Proof. intros So. pose proof (sound_marks _ _ So) as [A B]. unfold line_ok, line_desync. apply fit_is. destruct l; assumption. Qed.
Lemma in_leave ph : In Leave ph \/ ~ In Leave ph.
Proof. induction ph as [|e h [IH|IH]]; [now right|left; now right|]. destruct e; try (right; intros [X|X]; [discriminate X|auto]). left. now left. Qed.
Lemma in_shut sh : In Shut sh \/ ~ In Shut sh.
Proof. induction sh as [|e h [IH|IH]]; [now right|left; now right|]. destruct e; try (right; intros [X|X]; [discriminate X|auto]). left. now left. Qed.
Lemma ok_or ph sh l : Sound ph sh -> line_ok ph sh l \/ line_desync ph sh l.
Proof.
  intros So. pose proof (sound_marks _ _ So) as [A B]. apply fit_or; [destruct l; assumption|]. destruct l; cbn [gone].
  - apply in_leave.
  - apply in_shut.
Qed.
Lemma safe_is ph sh : Sound ph sh -> (~ Conn_desync ph sh <-> line_ok ph sh true /\ line_ok ph sh false /\ attributed ph sh).
Proof. intros So. apply conn_safe_is; [now apply sound_marks|now apply sound_used]. Qed.
Lemma desync_is ph sh : Sound ph sh -> (Conn_desync ph sh <-> line_desync ph sh true \/ line_desync ph sh false \/ sourceless ph sh \/ misgiven ph sh).
Proof. intros So. apply conn_desync; [now apply sound_marks|now apply sound_used]. Qed.
Lemma attributed_dec ph sh : Sound ph sh -> attributed ph sh \/ sourceless ph sh \/ misgiven ph sh.
Proof.
  intros So. pose proof (sound_used _ _ So) as Lu.
  assert (G : forall k, (forall p n, p < k -> used_for ph tt p n -> exists a, made_for ph sh tt p (true, a) /\ number ph a = n) \/ sourceless ph sh \/ misgiven ph sh).
  { induction k as [|k [IH|IH]]; [left; intros; lia| |now right]. destruct (nth_error (claims ph) k) as [n|] eqn:C; [|left; intros p n L U; destruct (Nat.eq_dec p k) as [->|Ne]; [unfold used_for in U; congruence|apply IH; [lia|exact U]]].
    pose proof (nth_low _ _ _ C) as L. destruct (nth_in (roots [] sh) k) as [[a|] N]; [rewrite roots_len; lia| |right; left; exists k, n; split; [exact C|now left]].
    destruct (asks_dec ph a) as [A|A]; [|right; left; exists k, n; split; [exact C|right; now exists a]]. destruct (Nat.eq_dec (number ph a) n) as [E|E]; [|right; right; exists k, n, a; split; [exact C|]; split; [exact (conj eq_refl (conj N A))|exact E]].
    left. intros p n' Lp U. destruct (Nat.eq_dec p k) as [->|Ne]; [|apply IH; [lia|exact U]]. unfold used_for in U. exists a. split; [exact (conj eq_refl (conj N A))|congruence]. }
  destruct (G (length (claims ph))) as [H|H]; [left|now right]. intros p n U. exact (H p n (nth_low _ _ _ U) U).
Qed.

(** ** What has to agree (B2-06) *)
(** For requests (DELTA-O43): each piece that the source has read is of the
    request that the proxy counts it to, and where the source has found an
    end the proxy has one, unless that piece is the last so far and more may come. *)
Theorem request_line ph sh : Sound ph sh -> (line_ok ph sh true <-> forall m p q, nth_error (puts ph) m = Some p -> nth_error (takes sh) m = Some q ->
  p_no p = p_no q /\ (p_at q = Last -> S m < length (puts ph) \/ In Leave ph -> p_at p = Last)).
Proof.
  intros So. pose proof (sound_marks _ _ So) as [L _]. unfold line_ok. cbn [wrote read gone]. rewrite (fit_counts _ _ _ L).
  assert (M : forall l m, nth_error (lasts l) m = Some true <-> exists p, nth_error l m = Some p /\ p_at p = Last) by (intros l m; unfold lasts; rewrite nth_error_map; destruct (nth_error l m) as [p|]; cbn; [|split; [discriminate|intros (p & Q & _); discriminate Q]]; split; [intros [= Q]; exists p; split; [reflexivity|now destruct (p_at p)]|intros (p' & [= <-] & ->); reflexivity]).
  unfold put_marks, read_marks. split.
  - intros H m p q Np Nq. destruct (H m) as [E X]; [unfold lasts; rewrite length_map; exact (nth_low _ _ _ Nq)|]. rewrite (row_number _ (so_puts _ _ So) _ _ Np), (row_number _ (so_takes _ _ So) _ _ Nq) in E. split; [exact E|]. intros Q K. destruct (proj1 (M _ _) (X (proj2 (M _ _) (ex_intro _ q (conj Nq Q))) ltac:(unfold lasts; rewrite length_map; exact K))) as (p' & Np' & Ep). congruence.
  - intros H m Lm. unfold lasts in Lm. rewrite length_map in Lm. destruct (nth_in _ _ Lm) as [q Nq]. destruct (nth_in (puts ph) m) as [p Np]; [pose proof (so_read _ _ So); lia|]. destruct (H _ _ _ Np Nq) as [E X].
    rewrite (row_number _ (so_puts _ _ So) _ _ Np), (row_number _ (so_takes _ _ So) _ _ Nq). split; [exact E|]. intros T K. apply M in T as (q' & Nq' & Eq). unfold lasts in K. rewrite length_map in K. apply M. exists p. split; [exact Np|]. apply X; [congruence|exact K].
Qed.
(** For responses (DELTA-O44): the same, with the ends of final responses. *)
Theorem response_line ph sh : Sound ph sh -> (line_ok ph sh false <-> forall m, m < length (gots ph) ->
  fins (firstn m (map i_kind (emits sh))) = fins (firstn m (gots ph)) /\ (nth_error (gots ph) m = Some Fin -> S m < length (emits sh) \/ In Shut sh -> exists i, nth_error (emits sh) m = Some i /\ i_kind i = Fin)).
Proof.
  intros So. pose proof (sound_marks _ _ So) as [_ L]. unfold line_ok. cbn [wrote read gone]. rewrite (fit_counts _ _ _ L). unfold used_marks, made_marks.
  assert (M : forall l m, nth_error (finals l) m = Some true <-> nth_error l m = Some Fin) by (intros l m; unfold finals; rewrite nth_error_map; destruct (nth_error l m) as [[]|]; cbn; split; congruence).
  assert (F : forall m l, trues (firstn m (finals l)) = fins (firstn m l)) by (intros m l; rewrite <- trues_fins; unfold finals; now rewrite firstn_map).
  assert (E : length (finals (gots ph)) = length (gots ph) /\ length (finals (map i_kind (emits sh))) = length (emits sh)) by (unfold finals; now rewrite !length_map). destruct E as [E1 E2]. rewrite E1, E2.
  split; intros H m Lm; destruct (H m Lm) as [A B]; rewrite !F in *; (split; [exact A|]); intros G K.
  - specialize (B (proj2 (M _ _) G) K). apply M in B. rewrite nth_error_map in B. destruct (nth_error (emits sh) m) as [i|]; [|discriminate B]. exists i. split; [reflexivity|]. cbn in B. congruence.
  - apply M in G. destruct (B G K) as (i & N & Q). apply M. rewrite nth_error_map, N. cbn. now rewrite Q.
Qed.

(** ** [right] and the attribution of SD 2.1 *)
Theorem attributed_right ph sh : Sound ph sh -> line_ok ph sh true -> (attributed ph sh <-> right ph sh /\ grounded ph sh).
Proof.
  intros So F. pose proof (sound_marks _ _ So) as [Lq _].
  assert (R : forall m a, nth_error (roots [] sh) m = Some (Some a) -> exists i, nth_error (emits sh) m = Some i /\ i_cause i = Some (number ph a) /\ asks ph a).
  { intros m a N. destruct (root_place _ _ _ (so_takes _ _ So) N) as (i & j & E & C & L & Op & T). assert (La : a < length (read_marks sh)) by (unfold read_marks, lasts; now rewrite length_map). exists i. split; [exact E|]. split.
    - rewrite C, <- T. f_equal. unfold number. f_equal. symmetry. exact (fit_firstn _ _ _ _ Lq F La).
    - split; [exact (proj2 (fit_opens _ _ _ Lq _ F La) Op)|lia]. }
  split.
  - intros A. split; [|intros m j C N; destruct (A _ _ C) as (a & (_ & N' & _) & _); cbn in N'; congruence]. intros m j C. destruct (A _ _ C) as (a & (_ & N & _) & E). cbn in N; destruct (R _ _ N) as (i & Ni & Ci & _). exists i. split; [exact Ni|congruence].
  - intros [Rt G] m j C. destruct (Rt _ _ C) as (i & Ni & Ci). destruct (nth_in (roots [] sh) m) as [[a|] N]; [rewrite roots_len; exact (nth_low _ _ _ Ni)| |destruct (G _ _ C N)]. destruct (R _ _ N) as (i' & Ni' & Ci' & As). exists a. split; [exact (conj eq_refl (conj N As))|congruence].
Qed.
(** The two ways to go wrong, in the words of the two histories. *)
Theorem sourceless_is ph sh : Sound ph sh -> line_ok ph sh true -> (sourceless ph sh <-> exists m j, nth_error (claims ph) m = Some j /\ nth_error (roots [] sh) m = Some None).
Proof.
  intros So F. pose proof (sound_marks _ _ So) as [Lq _]. split; [|intros (m & j & C & N); exists m, j; split; [exact C|now left]]. intros (m & j & C & [N|(a & N & A)]); [now exists m, j|exfalso]. apply A.
  destruct (root_place _ _ _ (so_takes _ _ So) N) as (i & j' & _ & _ & L & Op & _). assert (La : a < length (read_marks sh)) by (unfold read_marks, lasts; now rewrite length_map). split; [exact (proj2 (fit_opens _ _ _ Lq _ F La) Op)|lia].
Qed.
Theorem misgiven_is ph sh : Sound ph sh -> line_ok ph sh true -> (misgiven ph sh <-> exists m j i j', nth_error (claims ph) m = Some j /\ nth_error (emits sh) m = Some i /\ i_cause i = Some j' /\ j' <> j /\ nth_error (roots [] sh) m <> Some None).
Proof.
  intros So F. pose proof (sound_marks _ _ So) as [Lq _].
  assert (R : forall m a, nth_error (roots [] sh) m = Some (Some a) -> exists i, nth_error (emits sh) m = Some i /\ i_cause i = Some (number ph a) /\ asks ph a).
  { intros m a N. destruct (root_place _ _ _ (so_takes _ _ So) N) as (i & j & E & C & L & Op & T). assert (La : a < length (read_marks sh)) by (unfold read_marks, lasts; now rewrite length_map). exists i. split; [exact E|]. split.
    - rewrite C, <- T. f_equal. unfold number. f_equal. symmetry. exact (fit_firstn _ _ _ _ Lq F La).
    - split; [exact (proj2 (fit_opens _ _ _ Lq _ F La) Op)|lia]. }
  split.
  - intros (m & j & a & C & (_ & N & _) & Ne). cbn in N. destruct (R _ _ N) as (i & Ni & Ci & _). exists m, j, i, (number ph a). repeat split; auto. congruence.
  - intros (m & j & i & j' & C & Ni & Ci & Ne & G). destruct (nth_in (roots [] sh) m) as [[a|] N]; [rewrite roots_len; exact (nth_low _ _ _ Ni)| |now destruct G]. destruct (R _ _ N) as (i' & Ni' & Ci' & As). exists m, j, a. split; [exact C|]. split; [exact (conj eq_refl (conj N As))|congruence].
Qed.

(** ** Runs of [joint] *)
Lemma same_ok ph sh : Sound ph sh -> Same_words ph sh -> forall l, line_ok ph sh l.
Proof.
  intros So [A B] l. pose proof So as [_ _ L1 L2 (z & Z)]. apply fit_same_marks. intros m b N. destruct l; cbn [read wrote] in *.
  - unfold read_marks, put_marks, lasts in *. rewrite nth_error_map in *. destruct (nth_error (takes sh) m) as [q|] eqn:Q; [|discriminate N]. destruct (nth_in (puts ph) m) as [p E]; [pose proof (nth_low _ _ _ Q); lia|]. rewrite E. rewrite <- (A _ _ _ E Q) in N. exact N.
  - unfold used_marks, made_marks, finals in *. rewrite !nth_error_map in *. destruct (nth_error (gots ph) m) as [k|] eqn:Q; [|discriminate N]. assert (C : nth_error (comes ph) m = Some k) by (rewrite Z; now apply nth_app). destruct (nth_in (emits sh) m) as [i E]; [pose proof (nth_low _ _ _ C); lia|]. rewrite E. cbn. rewrite (B _ _ _ E C). exact N.
Qed.
Section Joint.
Variables (P : proxy) (S : source).
Hypothesis O : orderly P.
Lemma joint_sound ph sh : joint P S ph sh -> Sound ph sh.
Proof.
  intros J. pose proof (joint_wire _ _ _ _ J) as W. pose proof (or_all _ _ O (proj1 (joint_said _ _ _ _ J))) as R. pose proof W as [(z & A) (z' & B) (z2 & C) _]. constructor; [exact R| | | |now exists z2].
  - rewrite A in R. exact (row_front _ _ R).
  - rewrite A, length_app. lia.
  - apply (f_equal (@length _)) in B. rewrite length_map, length_app in B. lia.
Qed.
Theorem joint_safe ph sh : joint P S ph sh -> (~ Conn_desync ph sh <-> right ph sh /\ grounded ph sh).
Proof.
  intros J. pose proof (joint_sound _ _ J) as So. pose proof (same_ok _ _ So (joint_same _ _ _ _ J)) as K. rewrite (safe_is _ _ So), (attributed_right _ _ So (K true)). pose proof (K true). pose proof (K false). tauto.
Qed.
Theorem joint_desync ph sh : joint P S ph sh -> (Conn_desync ph sh <-> ~ (right ph sh /\ grounded ph sh)).
Proof.
  intros J. pose proof (joint_safe _ _ J) as E. split; [intros D H; now apply E in H|]. intros N. pose proof (joint_sound _ _ J) as So. pose proof (same_ok _ _ So (joint_same _ _ _ _ J)) as K. apply (desync_is _ _ So).
  destruct (attributed_dec _ _ So) as [A|A]; [|auto]. destruct N. now apply attributed_right.
Qed.
(** An item that was begun is grounded. *)
Definition all_begun (sh : list sev) : Prop := forall a i b, sh = a ++ Emit i :: b -> begun a i.
Lemma begun_root a i : begun a i -> root (takes a) (i_cause i) <> None.
Proof. intros (p & I & ->) N. cbn in N. exact (proj1 (spot_none _ _) N p I eq_refl). Qed.
Lemma begun_grounded ph sh : all_begun sh -> grounded ph sh.
Proof. intros B m j _ N. destruct (roots_at _ _ _ N) as (a & i & b & E & _ & _ & Q). exact (begun_root _ _ (B _ _ _ E) (eq_sym Q)). Qed.
Lemma begun_more sh e : all_begun sh -> (forall i, e = Emit i -> begun sh i) -> all_begun (sh ++ [e]).
Proof. intros B H a i b E. apply snoc_split in E as [(_ & -> & E)|(b' & _ & E)]; [apply H; auto|exact (B _ _ _ E)]. Qed.
Lemma joint_begun : gives begun S -> (forall ph sh, joint P S ph sh -> spaced sh) -> forall ph sh, joint P S ph sh -> all_begun sh.
Proof.
  intros Sb Sp. induction 1 as [|ph sh p J IH _|ph sh i J IH _ _|ph sh j k J IH _ _|ph sh J IH _|ph sh p J IH _ _|ph sh i J IH H|ph sh J IH _]; auto; try (apply begun_more; [exact IH|]; intros i0 [=]).
  - intros a i b E. destruct a; discriminate E.
  - subst i0. exact (Sb _ _ H (Sp _ _ J)).
Qed.
End Joint.

(** ** The strong source: SD 2.1's own agreement of the lines is enough *)
Section Once.
Variables (P : proxy) (S : source).
Hypothesis O : orderly P.
Hypotheses (Sb : gives begun S) (So : gives once S).
Lemma ok_front t t' : crun P S (t ++ t') -> (forall l, line_ok (px (t ++ t')) (sc (t ++ t')) l) -> forall l, line_ok (px t) (sc t) l.
Proof.
  intros R K l. pose proof (crun_sound _ _ O _ (crun_front _ _ _ _ R)) as So0. pose proof (sound_marks _ _ So0) as [L1 L2]. destruct (crun_quit _ _ _ _ R) as [Q1 Q2]. specialize (K l). unfold line_ok in *. rewrite px_app, sc_app in K.
  destruct l; cbn [wrote read gone] in *; unfold put_marks, read_marks, made_marks, used_marks in *.
  - rewrite puts_app, takes_app, !lasts_app in K. refine (fit_front _ _ _ _ _ _ L1 _ K). intros I. rewrite (Q1 I). split; [reflexivity|apply in_or_app; now left].
  - rewrite emits_app, gots_app, map_app, !finals_app in K. refine (fit_front _ _ _ _ _ _ L2 _ K). intros I. rewrite (Q2 I). split; [reflexivity|apply in_or_app; now left].
Qed.
(** The proxy has found an end where the source has none, at the last item so far. *)
Definition ahead (ph : list pev) (sh : list sev) : Prop := fins (map i_kind (emits sh)) < fins (gots ph).
Lemma once_kept t : crun P S t -> (forall l, line_ok (px t) (sc t) l) -> placed 0 (emits (sc t)) = true /\ all_begun (sc t) /\ (ahead (px t) (sc t) \/ spaced (sc t)).
Proof.
  intros R. induction R as [|t p R IH H L|t i k R IH H N|t j k R IH H N|t R IH H|t p q R IH H N W|t i R IH H L|t R IH H]; intros K.
  - split; [reflexivity|]. split; [intros a i b E; destruct a; discriminate E|right; exact spaced_nil].
  - destruct (IH (ok_front _ _ (CPut _ _ _ _ R H L) K)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. split; [exact G|]. split; [exact B|]. unfold ahead in *. rewrite gots_app, fins_app. destruct D; [left; lia|now right].
  - destruct (IH (ok_front _ _ (CCome _ _ _ _ _ R H N) K)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. split; [exact G|]. split; [exact B|]. unfold ahead in *. rewrite gots_app, fins_app. destruct D; [left; lia|now right].
  - destruct (IH (ok_front _ _ (CGot _ _ _ _ _ R H N) K)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. split; [exact G|]. split; [exact B|]. unfold ahead in *. rewrite gots_app, fins_app. destruct D; [left; lia|now right].
  - destruct (IH (ok_front _ _ (CLeave _ _ _ R H) K)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. split; [exact G|]. split; [exact B|]. unfold ahead in *. rewrite gots_app, fins_app. destruct D; [left; lia|now right].
  - pose proof (CTake _ _ _ _ _ R H N W) as R'. destruct (IH (ok_front _ _ R' K)) as (G & B & D). pose proof (crun_sound _ _ O _ R') as Sd. pose proof (sound_marks _ _ Sd) as [Lq _]. specialize (K true).
    rewrite px_app, sc_app in *. cbn [px sc flat_map app] in *. rewrite app_nil_r in *. rewrite emits_app. cbn [emits flat_map]. rewrite app_nil_r. split; [exact G|]. split; [apply begun_more; [exact B|discriminate]|].
    destruct (Nat.lt_ge_cases (fins (map i_kind (emits (sc t)))) (fins (gots (px t)))) as [A|A]; [left; unfold ahead; rewrite emits_app; cbn [emits flat_map]; now rewrite app_nil_r|]. destruct D as [D|D]; [unfold ahead in D; lia|right].
    apply spaced_take; [exact D|exact W|]. intros n Lt. apply (placed_fin _ G). assert (E : p_no q = p_no p).
    { assert (Lm : length (takes (sc t)) < length (read_marks (sc t ++ [Take q]))) by (unfold read_marks, lasts; rewrite length_map, takes_app, length_app; cbn; lia). pose proof (fit_firstn _ _ _ _ Lq K Lm) as E. rewrite <- (row_number _ (so_puts _ _ Sd) _ _ N). rewrite <- (row_number _ W (length (takes (sc t))) q); [|rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity].
      f_equal. unfold read_marks, put_marks in E. rewrite takes_app in E. symmetry. exact E. }
    pose proof (put_turn _ _ _ O (proj1 (crun_said _ _ _ R)) (nth_error_In _ _ N)). lia.
  - pose proof (CEmit _ _ _ _ R H L) as R'. destruct (IH (ok_front _ _ R' K)) as (G & B & D). pose proof (crun_sound _ _ O _ R) as Sd. specialize (K false). rewrite px_app, sc_app in *. cbn [px sc flat_map app] in *. rewrite app_nil_r in *.
    destruct D as [D|D].
    { exfalso. unfold ahead in D. pose proof (sound_marks _ _ Sd) as [_ Ls]. unfold line_ok in K. cbn [wrote read gone] in K. unfold made_marks in K. rewrite emits_app, map_app, finals_app in K. fold (made_marks (sc t)) in K.
      assert (Q : Fit (made_marks (sc t) ++ finals (map i_kind (emits [Emit i]))) (used_marks (px t)) False) by (intros m Lm; destruct (K m Lm) as [X Y]; split; [intros U [V|[]]; apply X; auto|exact Y]).
      assert (T : forall m, m < length (used_marks (px t)) -> nth_error (used_marks (px t)) m = Some true -> nth_error (made_marks (sc t)) m = Some true).
      { intros m Lm U. destruct (Q m Lm) as [X _]. specialize (X U ltac:(left; rewrite length_app; cbn; lia)). rewrite nth_error_app1 in X by lia. exact X. }
      rewrite <- !trues_fins in D. change (finals (gots (px t))) with (used_marks (px t)) in D. change (finals (map i_kind (emits (sc t)))) with (made_marks (sc t)) in D. revert D Ls T. generalize (used_marks (px t)) (made_marks (sc t)). clear.
      intros r. induction r as [|b r IH]; intros [|c w] D Ls T; cbn in D, Ls; try lia. assert (IH' : trues r <= trues w) by (destruct (Nat.le_gt_cases (trues r) (trues w)) as [|X]; [assumption|exfalso; apply (IH w X); [lia|]; intros m Lm U; exact (T (Datatypes.S m) ltac:(cbn; lia) U)]).
      unfold trues in *. cbn [filter] in D. destruct b; [pose proof (T 0 ltac:(cbn; lia) eq_refl) as [= ->]; cbn in D; lia|destruct c; cbn in D; lia]. }
    pose proof (Sb _ _ H D) as Bg. rewrite emits_app. cbn [emits flat_map app]. split; [|split; [apply begun_more; [exact B|now intros ? [= <-]]|right; apply spaced_other; auto]]. apply placed_snoc. split; [exact G|]. destruct Bg as (p & I & C). rewrite C. f_equal.
    pose proof (So _ _ H D _ C) as No. unfold ended in No. rewrite (placed_fin _ G) in No. destruct (p_no p) as [|c] eqn:E; [lia|]. assert (A : ended (sc t) c) by (apply (spaced_low _ _ _ D I); lia). apply (placed_fin _ G) in A. lia.
  - destruct (IH (ok_front _ _ (CShut _ _ _ R H) K)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. rewrite emits_app. cbn [emits flat_map]. rewrite app_nil_r. split; [exact G|]. split; [apply begun_more; [exact B|discriminate]|].
    destruct D as [D|D]; [left; unfold ahead; rewrite emits_app; cbn [emits flat_map]; now rewrite app_nil_r|right; apply spaced_other; auto].
Qed.
Theorem once_safe t : crun P S t -> (forall l, line_ok (px t) (sc t) l) -> attributed (px t) (sc t).
Proof.
  intros R K. destruct (once_kept _ R K) as (G & B & _). pose proof (crun_sound _ _ O _ R) as Sd. pose proof (sound_marks _ _ Sd) as [_ Ls]. apply (attributed_right _ _ Sd (K true)). split; [|now apply begun_grounded].
  intros m j C. destruct (claim_order _ O _ (proj1 (crun_said _ _ _ R)) _ _ C) as (-> & _). pose proof (nth_low _ _ _ C) as L. destruct (nth_in (emits (sc t)) m) as [i N]; [pose proof (sound_used _ _ Sd); lia|]. exists i. split; [exact N|]. rewrite (placed_nth _ _ _ G N). f_equal.
  assert (Lm : m < length (used_marks (px t))) by (unfold used_marks, finals; rewrite length_map, <- claims_len; exact L). pose proof (fit_firstn _ _ _ _ Ls (K false) Lm) as E. rewrite <- !trues_fins. f_equal. unfold finals. rewrite <- !firstn_map. symmetry in E. symmetry. exact E || exact (eq_sym E).
Qed.
Theorem once_exact t : crun P S t -> (Conn_desync (px t) (sc t) <-> line_desync (px t) (sc t) true \/ line_desync (px t) (sc t) false).
Proof.
  intros R. pose proof (crun_sound _ _ O _ R) as Sd. rewrite (desync_is _ _ Sd). split; [|tauto]. intros D.
  destruct (ok_or _ _ true Sd) as [A|A]; [|now left]. destruct (ok_or _ _ false Sd) as [B|B]; [|now right]. exfalso. assert (At : attributed (px t) (sc t)) by (apply once_safe; [exact R|now intros []]).
  apply (attributed_is _ _ (sound_marks _ _ Sd) (sound_used _ _ Sd)) in At. pose proof (proj1 (ok_line _ _ true Sd) A). pose proof (proj1 (ok_line _ _ false Sd) B). tauto.
Qed.
End Once.

(** ** One connection by itself (B2-09) *)
Section Single.
Variables (P : proxy) (S : source).
Hypothesis O : orderly P.
Hypothesis Sb : gives begun S.
Lemma right_back ph sh ph' sh' : joint P S ph sh -> right (ph ++ ph') (sh ++ sh') -> right ph sh.
Proof.
  intros J R m j C. destruct (R m j) as (i & N & Ci); [rewrite claims_app; now apply nth_app|]. rewrite emits_app in N. exists i. split; [|exact Ci]. rewrite nth_error_app1 in N; [exact N|]. pose proof (sound_used _ _ (joint_sound _ _ O _ _ J)). pose proof (nth_low _ _ _ C). lia.
Qed.
(** Where this run is right, the requests came to the source in turn, and
    each item was made for one that it had begun to read. *)
Lemma right_begun ph sh : joint P S ph sh -> right ph sh -> spaced sh /\ all_begun sh.
Proof.
  induction 1 as [|ph sh p J IH X|ph sh i J IH X N|ph sh j k J IH X N|ph sh J IH X|ph sh p J IH X N|ph sh i J IH X|ph sh J IH X]; intros R; [split; [exact spaced_nil|intros a i b E; destruct a; discriminate E]|..].
  all: match type of R with right (?p ++ ?x) ?s => assert (R0 : right p s) by (apply (right_back p s x [] J); rewrite app_nil_r; exact R) | right ?p (?s ++ ?x) => assert (R0 : right p s) by (apply (right_back p s [] x J); rewrite app_nil_r; exact R) end.
  all: try exact (IH R0).
  all: destruct (IH R0) as [Sp B].
  - split; [|apply begun_more; [exact B|discriminate]]. pose proof (proj1 (joint_said _ _ _ _ J)) as H. pose proof (joint_wire _ _ _ _ J) as W. destruct (take_row _ O _ _ _ H W N) as (Rw & I). apply spaced_take; auto. intros n Lt. pose proof (put_turn _ _ _ O H I) as T.
    destruct (fin_at (gots ph) n ltac:(lia)) as (m & A & Q). destruct (nth_in (claims ph) m) as [j C]; [rewrite claims_len; exact (nth_low _ _ _ A)|]. destruct (claim_order _ O _ H _ _ C) as (E & _). rewrite Q in E. subst j. destruct (R0 _ _ C) as (i & Ni & Ci). destruct (gots_front _ _ W) as (z & Z).
    assert (K : i_kind i = Fin) by (apply (map_nth_error i_kind) in Ni; rewrite Z, nth_error_app1 in Ni by exact (nth_low _ _ _ A); congruence). unfold ended. apply nth_error_In in Ni. destruct i as [c k]. cbn in Ci, K. subst c k. exact Ni.
  - split; [apply spaced_other; auto|]. apply begun_more; [exact B|]. intros i0 [= <-]. exact (Sb _ _ X Sp).
  - split; [apply spaced_other; auto|]. apply begun_more; [exact B|discriminate].
Qed.
(** The question of topic A, "is each connection right by itself", is that
    of SD 2.1, "is there no desync on it", for every source that responds to
    requests that it has begun to read. *)
Theorem single_safe ph sh : joint P S ph sh -> (~ Conn_desync ph sh <-> right ph sh).
Proof. intros J. rewrite (joint_safe _ _ O _ _ J). split; [tauto|]. intros R. split; [exact R|]. apply begun_grounded, (right_begun _ _ J R). Qed.
Theorem single_exact ph sh : joint P S ph sh -> (Conn_desync ph sh <-> ~ right ph sh).
Proof. intros J. rewrite (joint_desync _ _ O _ _ J). split; [|tauto]. intros N R. apply N. split; [exact R|]. apply begun_grounded, (right_begun _ _ J R). Qed.
Corollary single_once ph sh : gives once S -> joint P S ph sh -> ~ Conn_desync ph sh.
Proof. intros So J. apply (single_safe _ _ J). exact (right_once _ _ O Sb So _ _ J). Qed.
Corollary single_late ph sh : gives late S -> (forall ph sh, joint P S ph sh -> bare_on ph) -> joint P S ph sh -> ~ Conn_desync ph sh.
Proof. intros Sl B J. apply (single_safe _ _ J). exact (right_late _ _ O Sb Sl B _ _ J). Qed.
End Single.

(** ** The weak source: the cuts of the messages are not enough

    [Same_words] is enough.  Less is enough too ([WeakReads.reads_safe], with
    a condition on what the source has read), and the end of the head beside
    the cuts is not ([WeakCases.end_apart]).  The weakest is not known. *)
Definition quit_p (P : proxy) : proxy := fun h => P h /\ forall a p b, h = a ++ Put p :: b -> ~ In Leave a.
Definition quit_s (S : source) : source := fun h => S h /\ forall a i b, h = a ++ Emit i :: b -> ~ In Shut a.
Lemma quit_orderly P : orderly P -> orderly (quit_p P).
Proof.
  intros [A B C D E]. constructor.
  - intros h e [H Q]. destruct (A _ _ H) as [X|X]; [now left|right]. split; [exact X|]. intros a p b ->. apply (Q a p (b ++ [e])). now rewrite <- app_assoc.
  - intros h [H _]. exact (B _ H).
  - intros h p [H _]. exact (C _ _ H).
  - intros h j k [H _]. exact (D _ _ _ H).
  - intros h j k [H _]. exact (E _ _ _ H).
Qed.
Lemma quit_eager P : eager P -> eager (quit_p P).
Proof.
  assert (X : forall h e, (forall p, e <> Put p) -> (forall a p b, h = a ++ Put p :: b -> ~ In Leave a) -> forall a p b, h ++ [e] = a ++ Put p :: b -> ~ In Leave a) by (intros h e N Q a p b E; apply snoc_split in E as [(_ & _ & E)|(b' & _ & E)]; [now destruct (N p)|exact (Q _ _ _ E)]).
  intros [A B]. constructor.
  - intros h p k [H Q]. split; [exact (A _ _ _ H)|]. apply X; [discriminate|exact Q].
  - intros h p r k [H Q] R E N. split; [exact (B _ _ _ _ H R E N)|]. apply X; [discriminate|exact Q].
Qed.
Lemma quit_weak S : weak S -> weak (quit_s S).
Proof. intros [A B]. split; intros h i [H _]; auto. Qed.
Lemma crun_quits P S t : crun P S t -> crun (quit_p P) (quit_s S) t.
Proof.
  intros R. assert (G : crun (quit_p P) (quit_s S) t /\ ceases (px t) (sc t)); [|apply G]. induction R as [|t p R [IH K] H L|t i k R [IH K] H N|t j k R [IH K] H N|t R [IH K] H|t p q R [IH K] H N W|t i R [IH K] H L|t R [IH K] H]; [split; [constructor|split; intros a x b E; destruct a; discriminate E]|..].
  all: rewrite px_app, sc_app; cbn [px sc flat_map app]; rewrite ?app_nil_r; destruct K as [K1 K2].
  - assert (Q : forall a p0 b, px t ++ [Put p] = a ++ Put p0 :: b -> ~ In Leave a) by (intros a p0 b E; apply snoc_split in E as [(_ & -> & _)|(b' & _ & E)]; [exact L|exact (K1 _ _ _ E)]). split; [apply CPut; [exact IH|split; assumption|exact L]|split; assumption].
  - assert (Q : forall a p0 b, px t ++ [Come k] = a ++ Put p0 :: b -> ~ In Leave a) by (intros a p0 b E; apply snoc_split in E as [(_ & _ & E)|(b' & _ & E)]; [discriminate E|exact (K1 _ _ _ E)]). split; [apply (CCome _ _ _ i); [exact IH|split; assumption|exact N]|split; assumption].
  - assert (Q : forall a p0 b, px t ++ [Got j k] = a ++ Put p0 :: b -> ~ In Leave a) by (intros a p0 b E; apply snoc_split in E as [(_ & _ & E)|(b' & _ & E)]; [discriminate E|exact (K1 _ _ _ E)]). split; [apply CGot; [exact IH|split; assumption|exact N]|split; assumption].
  - assert (Q : forall a p0 b, px t ++ [Leave] = a ++ Put p0 :: b -> ~ In Leave a) by (intros a p0 b E; apply snoc_split in E as [(_ & _ & E)|(b' & _ & E)]; [discriminate E|exact (K1 _ _ _ E)]). split; [apply CLeave; [exact IH|split; assumption]|split; assumption].
  - assert (Q : forall a p0 b, sc t ++ [Take q] = a ++ Emit p0 :: b -> ~ In Shut a) by (intros a p0 b E; apply snoc_split in E as [(_ & _ & E)|(b' & _ & E)]; [discriminate E|exact (K2 _ _ _ E)]). split; [apply (CTake _ _ _ p); [exact IH|split; assumption|exact N|exact W]|split; assumption].
  - assert (Q : forall a p0 b, sc t ++ [Emit i] = a ++ Emit p0 :: b -> ~ In Shut a) by (intros a p0 b E; apply snoc_split in E as [(_ & -> & _)|(b' & _ & E)]; [exact L|exact (K2 _ _ _ E)]). split; [apply CEmit; [exact IH|split; assumption|exact L]|split; assumption].
  - assert (Q : forall a p0 b, sc t ++ [Shut] = a ++ Emit p0 :: b -> ~ In Shut a) by (intros a p0 b E; apply snoc_split in E as [(_ & _ & E)|(b' & _ & E)]; [discriminate E|exact (K2 _ _ _ E)]). split; [apply CShut; [exact IH|split; assumption]|split; assumption].
Qed.
Lemma crun_less (P P' : proxy) (S S' : source) t : (forall h, P h -> P' h) -> (forall h, S h -> S' h) -> crun P S t -> crun P' S' t.
Proof. intros HP HS. induction 1; econstructor; eauto. Qed.
Lemma quit_ceases P S ph sh : joint (quit_p P) (quit_s S) ph sh -> ceases ph sh.
Proof.
  intros J. destruct (joint_said _ _ _ _ J) as [A B]. split; [destruct A as [->|[_ A]]|destruct B as [->|[_ B]]]; auto; intros a x b E; destruct a; discriminate E.
Qed.
Lemma quit_run P S ph sh : orderly P -> joint (quit_p P) (quit_s S) ph sh -> exists t, crun P S t /\ px t = ph /\ sc t = sh.
Proof.
  intros O J. destruct (joint_crun _ _ (quit_orderly _ O) _ _ J (quit_ceases _ _ _ _ J)) as (t & R & E). exists t. split; [|exact E]. exact (crun_less _ _ _ _ _ (fun h H => proj1 H) (fun h H => proj1 H) R).
Qed.
Section Late.
Variable P : proxy.
Hypothesis O : orderly P.
Theorem late_safe S : weak S -> (forall t, crun P S t -> Same_words (px t) (sc t) -> bare_on (px t)) -> forall t, crun P S t -> Same_words (px t) (sc t) -> ~ Conn_desync (px t) (sc t).
Proof.
  intros W B t R K. pose proof (crun_joint _ _ _ (crun_quits _ _ _ R) K) as J. destruct (quit_weak _ W) as [Sb Sl]. refine (single_late _ _ (quit_orderly _ O) Sb _ _ Sl _ J).
  intros ph sh J'. destruct (quit_run _ _ _ _ O J') as (t' & R' & <- & <-). exact (B _ R' (joint_same _ _ _ _ J')).
Qed.
(** For the class of all sources of this form, and for no single one. *)
Theorem late_exact : eager P ->
  ((forall S, weak S -> forall t, crun P S t -> Same_words (px t) (sc t) -> ~ Conn_desync (px t) (sc t)) <->
   (forall S, weak S -> forall t, crun P S t -> Same_words (px t) (sc t) -> bare_on (px t))).
Proof.
  intros E. split; [|intros B S W; exact (late_safe S W (B S W))]. intros Safe S W t R K. pose proof (quit_orderly _ O) as O'.
  assert (Rt : forall S0, weak S0 -> forall ph sh, joint (quit_p P) (quit_s S0) ph sh -> right ph sh).
  { intros S0 W0 ph sh J. destruct (quit_run _ _ _ _ O J) as (t0 & R0 & <- & <-). exact (proj1 (single_safe _ _ O' (proj1 (quit_weak _ W0)) _ _ J) (Safe _ W0 _ R0 (joint_same _ _ _ _ J))). }
  apply (reuse_halts _ false O' (quit_eager _ E)) with (sh := sc t).
  - intros ph sh J. apply (Rt _ (halt_weak _ (wrun_weak false))). apply (joint_less _ _ _ _ _ _ (fun a b _ H => H)) with (2 := J). intros a b _ [H L]. split; [split; assumption|]. intros x i y -> I. apply in_split in I as (u & v & ->). specialize (L u (v ++ Emit i :: y) ltac:(now rewrite <- app_assoc)). destruct v; discriminate L.
  - exact (weak_wrun _ _ O' (quit_weak _ W) (Rt _ W) _ _ (crun_joint _ _ _ (crun_quits _ _ _ R) K)).
Qed.
End Late.

(** ** What was used before the end (B2-04) *)
Section Before.
Variables (ph : list pev) (sh : list sev).
Hypothesis So : Sound ph sh.
Hypothesis N : ~ Conn_desync ph sh.
(** Of any kind, in a response that is over, is not, or never will be: it
    was made for the request that it was used for. *)
Theorem part_taken m j : nth_error (claims ph) m = Some j -> exists i a p, nth_error (emits sh) m = Some i /\ i_cause i = Some j /\ nth_error (roots [] sh) m = Some (Some a) /\ nth_error (puts ph) a = Some p /\ p_no p = j.
Proof.
  intros C. apply (safe_is _ _ So) in N as (Fq & _ & A). destruct (proj1 (attributed_right _ _ So Fq) A) as [R _]. destruct (R _ _ C) as (i & Ni & Ci). destruct (A _ _ C) as (a & (_ & Na & As) & E). cbn in Na, As.
  destruct (number_is _ _ (so_puts _ _ So) As) as (p & Np & Ep). exists i, a, p. repeat split; auto. congruence.
Qed.
(** A response that the source has given up is not taken for a whole one. *)
Theorem cut_not_whole m i : In Shut sh -> nth_error (emits sh) m = Some i -> i_kind i <> Fin -> nth_error (gots ph) m <> Some Fin.
Proof.
  intros I Ni K G. apply (safe_is _ _ So) in N as (_ & Fs & _). assert (L : m < length (used_marks ph)) by (unfold used_marks, finals; rewrite length_map; exact (nth_low _ _ _ G)). destruct (Fs m L) as [X _]. cbn [read wrote gone] in X. unfold used_marks, made_marks, finals in X. rewrite !nth_error_map, G, Ni in X. specialize (X eq_refl (or_intror I)). injection X as X. destruct (i_kind i); try discriminate X. now apply K.
Qed.
End Before.
(** What has come and was not used does not matter: the judgement is the
    same whatever came after the items that were used. *)
Theorem unused_free ph sh ph' sh' : Sound ph sh -> Sound (ph ++ ph') (sh ++ sh') -> claims ph' = [] -> (forall l, line_ok (ph ++ ph') (sh ++ sh') l) -> attributed ph sh -> ~ Conn_desync (ph ++ ph') (sh ++ sh').
Proof.
  intros So So' E K A. apply (safe_is _ _ So'). split; [apply K|]. split; [apply K|]. intros m j C. unfold used_for in C. rewrite claims_app, E, app_nil_r in C. destruct (A _ _ C) as (a & (_ & N & [Op L]) & Q). exists a. cbn [snd] in *. unfold made_for, asks, number, put_marks in *. cbn [fst snd]. rewrite roots_app, puts_app, lasts_app.
  split; [split; [reflexivity|]; split; [now apply nth_app|]; split; [now apply opens_more|rewrite length_app; lia]|]. rewrite firstn_app. replace (a - length (lasts (puts ph))) with 0 by lia. cbn. now rewrite app_nil_r.
Qed.
