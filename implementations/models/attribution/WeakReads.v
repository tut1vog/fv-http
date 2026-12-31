(** * DELTA-IV (B3): how much of [Same_words] a weak source needs

    [ConnSafe.late_safe] has two conditions on a source that may have
    something more for a request after its final response ([weak]): the words
    are the same at both ends, and the proxy sends no request behind one with
    a body.  Here it is shown that less is enough.

    - [bare_read]: behind a request that the source has read as one with a
      body no other is sent.  It speaks of the reading of the source, where
      [bare_on] speaks of what the proxy has written;
    - [reads_safe] (B3-05): with the cuts of the two lines as SD 2.1 has
      them, this is enough.  Nothing is asked of where a head ends for the
      proxy, of interim responses, or of the last unit;
    - [same_bare], [head_bare]: it follows from [Same_words] with [bare_on],
      and from the cuts, [LineDuty.req_head] and [bare_on];
    - [WeakCases.less_enough]: and it is less; [WeakCases.end_apart]: the end
      of the head beside the cuts is not enough, [end_now] is needed there.
    That [bare_read] is needed is not shown. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRDesync TRRelay.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe LineDuty.
Import ListNotations.
Set Default Goal Selector "!".

Definition bare_read (ph : list pev) (sh : list sev) : Prop := forall n p, In p (puts ph) -> p_no p = S n -> ~ In (Piece n Headed) (takes sh).
Theorem same_bare ph sh : Sound ph sh -> Same_words ph sh -> bare_on ph -> bare_read ph sh.
Proof.
  intros So [K _] B n p I E J. apply (B n p I E). apply In_nth_error in J as (m & N). destruct (nth_in (puts ph) m) as [q Q]; [pose proof (nth_low _ _ _ N); pose proof (so_read _ _ So); lia|].
  rewrite <- (K _ _ _ Q N). exact (nth_error_In _ _ Q).
Qed.
(** An end that the proxy has made, and behind which it goes on, is found by
    the source as soon as it has that unit.  SD 2.1 asks for this only when
    the source has read a unit more ([Kept]). *)
Definition end_now (ph : list pev) (sh : list sev) : Prop := forall m, nth_error (put_marks ph) m = Some true -> S m < length (puts ph) -> m < length (takes sh) -> nth_error (read_marks sh) m = Some true.
Theorem head_bare ph sh : Sound ph sh -> line_ok ph sh true -> end_now ph sh -> req_head ph sh -> bare_on ph -> bare_read ph sh.
Proof.
  intros So F W H B n p I E J. pose proof F as D. apply (request_duties _ _ So) in D as (K & R & _). apply In_nth_error in J as (m & N). pose proof (nth_low _ _ _ N) as L. destruct (nth_in (puts ph) m) as [q Q]; [pose proof (so_read _ _ So); lia|].
  pose proof (proj2 (request_starts _ _ So K R m L) _ _ Q N) as En. pose proof (H _ _ _ Q N) as Eh. destruct q as [n' g]. cbn [p_no p_at] in *. subst n'. destruct g.
  - destruct Eh as [Eh _]. discriminate (Eh eq_refl).
  - exact (B n p I E (nth_error_In _ _ Q)).
  - assert (Lm : S m < length (puts ph)).
    { destruct (Nat.eq_dec (S m) (length (puts ph))) as [X|X]; [exfalso|pose proof (nth_low _ _ _ Q); lia].
      destruct (exists_last (l := puts ph)) as (l & z & Z); [intros Z; rewrite Z in X; discriminate X|]. pose proof (so_puts _ _ So) as Rw. rewrite Z in Rw, Q, X, I. rewrite length_app in X. cbn in X. rewrite nth_error_app2 in Q by lia. replace (m - length l) with 0 in Q by lia. injection Q as ->.
      apply in_app_iff in I as [I|[<-|[]]]; [pose proof (proj1 (row_last _ _ Rw) _ I) as Y; cbn in Y; lia|cbn in E; lia]. }
    pose proof (W m (mark_at _ _ _ Q) Lm L) as M. unfold read_marks in M. rewrite (mark_at _ _ _ N) in M. discriminate M.
Qed.

(** ** The weak source *)
Section Weak.
Variables (P : proxy) (S : source).
Hypothesis O : orderly P.
Hypothesis W : weak S.
Definition loose (sh : list sev) : Prop := exists good ext, emits sh = good ++ ext /\ placed 0 good = true /\ (ext = [] \/ exists c, Datatypes.S c = fins (map i_kind good) /\ In (Piece c Headed) (takes sh)).
Lemma put_low ph sh c : Sound ph sh -> bare_read ph sh -> In (Piece c Headed) (takes sh) -> forall p, In p (puts ph) -> p_no p <= c.
Proof.
  intros So B I p J. destruct (Nat.le_gt_cases (p_no p) c) as [|G]; [assumption|exfalso]. destruct (row_has _ p (Datatypes.S c) (so_puts _ _ So) J G) as (q & Iq & Eq). exact (B c q Iq Eq I).
Qed.
Lemma bare_front ph ph' sh sh' : bare_read (ph ++ ph') (sh ++ sh') -> bare_read ph sh.
Proof. intros B n p I E J. apply (B n p); [rewrite puts_app; apply in_or_app; now left|exact E|rewrite takes_app; apply in_or_app; now left]. Qed.
Lemma ahead_quiet ph sh i : length (used_marks ph) <= length (made_marks sh) -> line_ok ph (sh ++ [Emit i]) false -> ~ In Shut sh -> ~ ahead ph sh.
Proof.
  intros Ls K H D. unfold ahead in D. unfold line_ok in K. cbn [wrote read gone] in K. unfold made_marks in K. rewrite emits_app, map_app in K. unfold finals in K. rewrite map_app in K. fold (finals (map i_kind (emits sh))) in K. fold (made_marks sh) in K.
  assert (T : forall m, m < length (used_marks ph) -> nth_error (used_marks ph) m = Some true -> nth_error (made_marks sh) m = Some true).
  { intros m Lm U. destruct (K m Lm) as [X _]. specialize (X U ltac:(left; rewrite length_app; cbn; lia)). rewrite nth_error_app1 in X by lia. exact X. }
  rewrite <- !trues_fins in D. change (finals (gots ph)) with (used_marks ph) in D. change (finals (map i_kind (emits sh))) with (made_marks sh) in D. revert D Ls T. generalize (used_marks ph) (made_marks sh). clear.
  intros r. induction r as [|b r IH]; intros [|c w] D Ls T; cbn in D, Ls; try lia. assert (IH' : trues r <= trues w) by (destruct (Nat.le_gt_cases (trues r) (trues w)) as [|X]; [assumption|exfalso; apply (IH w X); [lia|]; intros m Lm U; exact (T (Datatypes.S m) ltac:(cbn; lia) U)]).
  unfold trues in *. cbn [filter] in D. destruct b; [pose proof (T 0 ltac:(cbn; lia) eq_refl) as [= ->]; cbn in D; lia|destruct c; cbn in D; lia].
Qed.
Lemma ended_good sh good ext n : emits sh = good ++ ext -> placed 0 good = true -> n < fins (map i_kind good) -> ended sh n.
Proof. intros E G L. unfold ended. rewrite E. apply in_or_app. left. now apply (placed_fin _ G). Qed.
Lemma loose_same sh e : emits [e] = [] -> loose sh -> loose (sh ++ [e]).
Proof.
  intros E (good & ext & Em & G & D). exists good, ext. rewrite emits_app, E, app_nil_r. split; [exact Em|]. split; [exact G|]. destruct D as [D|(c & D & I)]; [now left|right; exists c; split; [exact D|]]. rewrite takes_app. apply in_or_app. now left.
Qed.
Lemma reads_kept t : crun P S t -> (forall l, line_ok (px t) (sc t) l) -> bare_read (px t) (sc t) -> loose (sc t) /\ all_begun (sc t) /\ (ahead (px t) (sc t) \/ spaced (sc t)).
Proof.
  intros R. induction R as [|t p R IH H L|t i k R IH H N|t j k R IH H N|t R IH H|t p q R IH H N Rw|t i R IH H L|t R IH H]; intros K Br.
  - split; [exists [], []; auto|]. split; [intros a i b E; destruct a; discriminate E|right; exact spaced_nil].
  - assert (R' := CPut _ _ _ _ R H L). rewrite px_app, sc_app in Br. destruct (IH (ok_front P S O _ _ R' K) (bare_front _ _ _ _ Br)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. split; [exact G|]. split; [exact B|]. unfold ahead in *. rewrite gots_app, fins_app. destruct D; [left; lia|now right].
  - assert (R' := CCome _ _ _ _ _ R H N). rewrite px_app, sc_app in Br. destruct (IH (ok_front P S O _ _ R' K) (bare_front _ _ _ _ Br)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. split; [exact G|]. split; [exact B|]. unfold ahead in *. rewrite gots_app, fins_app. destruct D; [left; lia|now right].
  - assert (R' := CGot _ _ _ _ _ R H N). rewrite px_app, sc_app in Br. destruct (IH (ok_front P S O _ _ R' K) (bare_front _ _ _ _ Br)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. split; [exact G|]. split; [exact B|]. unfold ahead in *. rewrite gots_app, fins_app. destruct D; [left; lia|now right].
  - assert (R' := CLeave _ _ _ R H). rewrite px_app, sc_app in Br. destruct (IH (ok_front P S O _ _ R' K) (bare_front _ _ _ _ Br)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. split; [exact G|]. split; [exact B|]. unfold ahead in *. rewrite gots_app, fins_app. destruct D; [left; lia|now right].
  - assert (R' := CTake _ _ _ _ _ R H N Rw). rewrite px_app, sc_app in Br. pose proof (bare_front _ _ _ _ Br) as Br0. destruct (IH (ok_front P S O _ _ R' K) Br0) as (G & B & D). pose proof (crun_sound _ _ O _ R') as Sd. pose proof (crun_sound _ _ O _ R) as Sd0. pose proof (sound_marks _ _ Sd) as [Lq _]. specialize (K true).
    rewrite px_app, sc_app in *. cbn [px sc flat_map app] in *. rewrite app_nil_r in *. split; [now apply loose_same|]. split; [apply begun_more; [exact B|discriminate]|].
    destruct (Nat.lt_ge_cases (fins (map i_kind (emits (sc t)))) (fins (gots (px t)))) as [A|A]; [left; unfold ahead; rewrite emits_app; cbn [emits flat_map]; now rewrite app_nil_r|]. destruct D as [D|D]; [unfold ahead in D; lia|right].
    assert (E : p_no q = p_no p).
    { assert (Lm : length (takes (sc t)) < length (read_marks (sc t ++ [Take q]))) by (unfold read_marks, lasts; rewrite length_map, takes_app, length_app; cbn; lia). pose proof (fit_firstn _ _ _ _ Lq K Lm) as E. rewrite <- (row_number _ (so_puts _ _ Sd) _ _ N). rewrite <- (row_number _ Rw (length (takes (sc t))) q); [|rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity].
      f_equal. unfold read_marks, put_marks in E. rewrite takes_app in E. symmetry. exact E. }
    pose proof (put_turn _ _ _ O (proj1 (crun_said _ _ _ R)) (nth_error_In _ _ N)) as T. destruct G as (good & ext & Em & G & X). apply spaced_take; [exact D|exact Rw|]. intros n Lt. apply (ended_good _ _ _ _ Em G). destruct X as [->|(c & X & I)].
    + rewrite app_nil_r in Em. rewrite Em in A. lia.
    + pose proof (put_low _ _ _ Sd0 Br0 I _ (nth_error_In _ _ N)). lia.
  - pose proof (CEmit _ _ _ _ R H L) as R'. rewrite px_app, sc_app in Br. destruct (IH (ok_front P S O _ _ R' K) (bare_front _ _ _ _ Br)) as (G & B & D). pose proof (crun_sound _ _ O _ R) as Sd. specialize (K false). rewrite px_app, sc_app in *. cbn [px sc flat_map app] in *. rewrite app_nil_r in *.
    destruct D as [D|D]; [destruct (ahead_quiet _ _ _ (proj2 (sound_marks _ _ Sd)) K L D)|]. destruct W as [Sb Sl]. pose proof (Sb _ _ H D) as Bg. pose proof (Sl _ _ H D) as La.
    split; [|split; [apply begun_more; [exact B|now intros ? [= <-]]|right; apply spaced_other; auto]]. destruct G as (good & ext & Em & G & X). unfold loose. rewrite emits_app, takes_app. cbn [emits takes flat_map app]. rewrite app_nil_r.
    destruct X as [->|(c & X & I)]; [|exists good, (ext ++ [i]); rewrite Em, app_assoc; split; [reflexivity|]; split; [exact G|right; now exists c]]. rewrite app_nil_r in Em. rewrite Em.
    destruct Bg as (p & I & C). assert (Up : p_no p <= fins (map i_kind good)).
    { destruct (p_no p) as [|n] eqn:Ep; [lia|]. assert (A : ended (sc t) n) by (apply (spaced_low _ _ _ D I); lia). unfold ended in A. rewrite Em in A. apply (placed_fin _ G) in A. lia. }
    destruct (Nat.eq_dec (p_no p) (fins (map i_kind good))) as [Eq|Ne].
    + exists (good ++ [i]), []. rewrite app_nil_r. split; [reflexivity|]. split; [apply placed_snoc; split; [exact G|congruence]|now left].
    + assert (Lw : p_no p < fins (map i_kind good)) by lia. assert (En : ended (sc t) (p_no p)) by (unfold ended; rewrite Em; now apply (placed_fin _ G)). destruct (La _ C En) as [Ih Nl]. exists good, [i]. split; [reflexivity|]. split; [exact G|]. right. exists (p_no p). split; [|exact Ih].
      destruct (Nat.eq_dec (Datatypes.S (p_no p)) (fins (map i_kind good))) as [|Y]; [assumption|exfalso]. assert (Z : In (Item (Some (Datatypes.S (p_no p))) Fin) (emits (sc t))) by (rewrite Em; apply (placed_fin _ G); lia). apply in_split in Z as (u & v & Z).
      assert (Bz : exists h h', sc t = h ++ Emit (Item (Some (Datatypes.S (p_no p))) Fin) :: h').
      { clear - Z. assert (J : In (Item (Some (Datatypes.S (p_no p))) Fin) (emits (sc t))) by (rewrite Z; apply in_or_app; right; now left). unfold emits in J. apply in_flat_map in J as (e & Ie & J). destruct e as [q|i|]; cbn in J; try tauto. destruct J as [->|[]]. apply in_split in Ie as (h & h' & ->). now exists h, h'. }
      destruct Bz as (h & h' & Eh). destruct (B _ _ _ Eh) as (q & Iq & Cq). injection Cq as Cq. apply Nl. apply (row_done _ q); [exact (so_takes _ _ Sd)|rewrite Eh, takes_app; apply in_or_app; now left|lia].
  - assert (R' := CShut _ _ _ R H). rewrite px_app, sc_app in Br. destruct (IH (ok_front P S O _ _ R' K) (bare_front _ _ _ _ Br)) as (G & B & D). rewrite px_app, sc_app. cbn [px sc flat_map app]. rewrite app_nil_r. split; [now apply loose_same|]. split; [apply begun_more; [exact B|discriminate]|].
    destruct D as [D|D]; [left; unfold ahead; rewrite emits_app; cbn [emits flat_map]; now rewrite app_nil_r|right; apply spaced_other; auto].
Qed.
Theorem reads_attributed t : crun P S t -> (forall l, line_ok (px t) (sc t) l) -> bare_read (px t) (sc t) -> attributed (px t) (sc t).
Proof.
  intros R K Br. destruct (reads_kept _ R K Br) as ((good & ext & Em & G & X) & B & _). pose proof (crun_sound _ _ O _ R) as Sd. pose proof (sound_marks _ _ Sd) as [_ Ls]. apply (attributed_right _ _ Sd (K true)). split; [|now apply begun_grounded].
  intros m j C. destruct (claim_order _ O _ (proj1 (crun_said _ _ _ R)) _ _ C) as (Ej & p & Ip & Ep). pose proof (nth_low _ _ _ C) as L. destruct (nth_in (emits (sc t)) m) as [i N]; [pose proof (sound_used _ _ Sd); lia|]. exists i. split; [exact N|].
  assert (Lm : m < length (used_marks (px t))) by (unfold used_marks, finals; rewrite length_map, <- claims_len; exact L). pose proof (fit_firstn _ _ _ _ Ls (K false) Lm) as E. unfold made_marks, used_marks, finals in E. rewrite !firstn_map in E. apply (f_equal trues) in E. rewrite !trues_fins in E.
  assert (Lg : m < length good).
  { destruct X as [->|(c & X & I)]; [rewrite app_nil_r in Em; rewrite <- Em; exact (nth_low _ _ _ N)|]. destruct (Nat.lt_ge_cases m (length good)) as [|Ge]; [assumption|exfalso]. pose proof (put_low _ _ _ Sd Br I _ Ip) as Low.
    rewrite Em, firstn_app, map_app, fins_app, (firstn_all2 (n := m) good) in E by lia. lia. }
  rewrite Em in N, E. rewrite nth_error_app1 in N by exact Lg. rewrite (placed_nth _ _ _ G N), Ej. f_equal. rewrite firstn_app in E. replace (m - length good) with 0 in E by lia. rewrite app_nil_r in E. rewrite firstn_map. exact E.
Qed.
(** B3-05: the cuts as SD 2.1 has them, and the source goes on with a body
    only where nothing was sent behind it. *)
Theorem reads_safe t : crun P S t -> (forall l, line_ok (px t) (sc t) l) -> bare_read (px t) (sc t) -> ~ Conn_desync (px t) (sc t).
Proof. intros R K B. apply (safe_is _ _ (crun_sound _ _ O _ R)). split; [apply K|]. split; [apply K|]. now apply reads_attributed. Qed.
Corollary heads_safe t : crun P S t -> (forall l, line_ok (px t) (sc t) l) -> end_now (px t) (sc t) -> req_head (px t) (sc t) -> bare_on (px t) -> ~ Conn_desync (px t) (sc t).
Proof. intros R K E H B. apply reads_safe; [exact R|exact K|]. exact (head_bare _ _ (crun_sound _ _ O _ R) (K true) E H B). Qed.
End Weak.
