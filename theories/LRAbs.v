(** * LR31-LR40 (file LRAbs): abstract interpretation put to use

    The mechanised part of docs/lr-v4.md.  Existing theory applied to open
    questions of TD and JD; no candidate is defined and none is changed.
    The domain is that of JDDomain: executions as positions.

    - TO-05.  [obs], from [TDJoint.joint]: after a wrong end, with a crossing
      made or certain, only the number of bytes left is kept.  [obs_exact]:
      equal exactly when no enabled continuation, of reads and writes,
      tells the two executions apart; [obs_coarsest]: anything else that can
      be continued and tells what is left is finer; [obs_continues]: it can
      be updated.  [normr_exact]: the same for reads alone.
      [joint_not_coarsest], [joint_coarsest]: [joint] is that observation
      as long as no end was wrong, and not after.
    - LR-F17: what is compared.  Reads alone, on what both allow: no coarsest
      observation, for either target or both ([no_coarsest],
      [no_coarsest_end], [no_coarsest_both]).  Reads and writes, on what both
      allow: there is one, [obsc] ([obsc_exact], [obsc_coarsest]), but it does
      not tell which reads are enabled ([obsc_not_enabled]).
    - Size.  [obs_many]: [2 ^ k] values at least with [S k] bytes left;
      [states_all]: with a bound they are a list.  [search_ok],
      [bounded_decides], [bounded_targets]: for finite control, whether some
      run within the bound meets a target is decided.  LR-F16: [runs_all]:
      these are all the runs when the bound holds of the system, and
      [fits_decides]: whether it does is decided too.  [bound_hides]: if it
      does not, the answer is not about the system.
    - No false alarm.  [local_iff]: a step is exact on every legal set exactly
      when the observation tells if it is enabled and where it goes.
      [chain_exact], [local_exact], [local_propeq]: exact along the runs is
      enough for [JDLift.PropEq]; [alarm_blame].  LR-F18:
      [grounded_not_local]: not needed.  [obs_no_alarm]: so for [obs], for all
      enabled events; [control_no_alarm]: and for one system with its control;
      [answers_alarm]: not for the two answers.  [sound_enough]: "no
      violation" needs none of it.
    - The joint proposition.  [sd_adequate], [sd_decides], [sd_decides_all]:
      the first three of its four parts hold together for [obs] on this
      domain; [sd_decides_safe], [sd_decides_unsafe]: a system of each kind.
    - One way.  [dom_both], [dom_top], [dom_strict]: the order "violates
      whenever" is strictly weaker than the equivalence.
    - Two targets.  [targets_apart], [both_not_from_each].
    - Contracts.  [writes_maximal]: a decidable language [M] with [Code M]
      has all the writers that are safe with all its readers of this form,
      but for streams of one byte ([one_byte_free]); [rfc_maximal].
    - CS-38.  [parted_tuple]: the record gives the tuple of a parting.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes MTSystem MTSufficiency PSRealize JDDomain JDProfile JDSystem JDLift JCOrder JCLocal JCComp TDContext TDJoint TDLayer.
From FvHttp Require Import Spec Prefix ILCode TDContract TDAlpha TDAlphaDef LRCorr.
Import ListNotations.

(** ** One event: the reader takes a message, or the writer writes one *)
Inductive ev := Rd (m c : nat) | Wr (n : nat).
Definition stepv (s : jst) (x : ev) : jst :=
  match x with Rd m c => step s (m, c) | Wr n => (fst s, snd s ++ [(true, n)]) end.
Definition runv (s : jst) (xs : list ev) : jst := fold_left stepv xs s.
Definition grow (e : exec) (x : ev) : exec := match x with Rd m c => ext e (m, c) | Wr n => extw e n end.
Definition grows (e : exec) (xs : list ev) : exec := fold_left grow xs e.

(** Enabled with [t] bytes not consumed, and what is left then. *)
Definition ok1 (t : nat) (x : ev) : Prop := match x with Rd m c => 0 < m /\ m <= c /\ c <= t | Wr n => 0 < n end.
Definition aft (t : nat) (x : ev) : nat := match x with Rd _ c => t - c | Wr n => t + n end.
Fixpoint ok (t : nat) (xs : list ev) : Prop := match xs with [] => True | x :: xs => ok1 t x /\ ok (aft t x) xs end.
Fixpoint okr (t : nat) (xs : list (nat * nat)) : Prop :=
  match xs with [] => True | (m, c) :: xs => (0 < m /\ m <= c /\ c <= t) /\ okr (t - c) xs end.

(** Lengths are positive, and only the first message can be begun. *)
Definition Wf (l : rest) : Prop := match l with [] => True | (_, n) :: l => 0 < n /\ Fresh l end.

Lemma total_app l l' : total (l ++ l') = total l + total l'.
Proof. induction l as [|(f, n) l IH]; [reflexivity|]. cbn [app total]. rewrite IH. lia. Qed.
Lemma fresh_wf l : Fresh l -> Wf l.
Proof. intros F. destruct F as [|(f, n) l (_ & P) F]; [exact I|split; assumption]. Qed.
Lemma wf_fresh n l : Wf ((true, n) :: l) -> Fresh ((true, n) :: l).
Proof. intros (P & F). constructor; [split; [reflexivity|exact P]|exact F]. Qed.
Lemma wf_drop l : forall c, Wf l -> Wf (drop c l) /\ total (drop c l) = total l - c.
Proof.
  induction l as [|(f, n) l IH]; intros c W; [split; [exact I|reflexivity]|]. destruct W as (P & F). cbn [drop].
  destruct (Nat.eqb_spec c 0) as [->|N]; [split; [split; assumption|lia]|]. destruct (Nat.ltb_spec c n).
  - split; [split; [lia|exact F]|cbn; lia].
  - destruct (IH (c - n) (fresh_wf l F)) as (A & B). split; [exact A|]. rewrite B. cbn. lia.
Qed.
Lemma wf_step s x : Wf (snd s) -> ok1 (total (snd s)) x -> Wf (snd (stepv s x)) /\ total (snd (stepv s x)) = aft (total (snd s)) x.
Proof.
  destruct s as ((vc, ve), l), x as [m c|n]; cbn [snd stepv step ok1 aft]; intros W K; [exact (wf_drop l c W)|].
  split; [|rewrite total_app; cbn; lia]. destruct l as [|(f, k) l]; [split; [exact K|constructor]|]. destruct W as (P & F).
  split; [exact P|]. apply Forall_app. split; [exact F|]. repeat constructor. exact K.
Qed.

Lemma wf_left w : forall p q, WChain q w -> q <= p -> Wf (left p w).
Proof.
  induction w as [|(a, b) w IH]; intros p q W L; [exact I|]. destruct W as (-> & Lb & W). cbn [left]. destruct (Nat.ltb_spec p b) as [Lp|Lp].
  - split; [lia|]. rewrite (left_low p b w W ltac:(lia)). exact (lens_fresh b w W).
  - exact (IH p b W Lp).
Qed.
Lemma joint_wf e : Legal e -> Wf (snd (joint e)) /\ rend (rd e) + total (snd (joint e)) = wend (wr e).
Proof.
  intros L. rewrite (joint_spec e L). cbn [snd]. pose proof L as (W & _). split; [exact (wf_left _ _ 0 W ltac:(lia))|].
  exact (left_total _ _ 0 W ltac:(lia) (rend_le e L)).
Qed.

(** The events are the continuations of executions. *)
Theorem grow_joint e x : Legal e -> ok1 (total (snd (joint e))) x -> Legal (grow e x) /\ joint (grow e x) = stepv (joint e) x.
Proof.
  intros L K. pose proof (joint_wf e L) as (_ & T). destruct x as [m c|n]; cbn [grow stepv ok1] in *.
  - split; [apply ext_legal; [exact L|lia|lia|lia]|apply joint_ext].
  - exact (joint_write e n L K).
Qed.
Theorem grows_joint xs : forall e, Legal e -> ok (total (snd (joint e))) xs -> Legal (grows e xs) /\ joint (grows e xs) = runv (joint e) xs.
Proof.
  induction xs as [|x xs IH]; intros e L K; [split; [exact L|reflexivity]|]. destruct K as (K & Ks). destruct (grow_joint e x L K) as (L' & E).
  destruct (wf_step _ x (proj1 (joint_wf e L)) K) as (_ & T). cbn [grows runv fold_left]. rewrite <- E. apply (IH _ L'). rewrite E, T. exact Ks.
Qed.

(** Reads only: the legal continuations are those enabled. *)
Lemma rchain_last r : forall p x, RChain p (r ++ [x]) -> fst (fst x) < snd (fst x) /\ snd (fst x) <= snd x.
Proof. induction r as [|((s, m), c) r IH]; intros p x C; [destruct x as ((s, m), c); cbn in *; tauto|]. exact (IH c x (proj2 (proj2 (proj2 C)))). Qed.
Lemma rchain_pre r : forall p x, RChain p (r ++ x) -> RChain p r.
Proof. induction r as [|((s, m), c) r IH]; intros p x C; [exact I|]. destruct C as (A & B & D & C). repeat split; auto. exact (IH c x C). Qed.
Lemma exts_parts xs : forall e, wr (exts e xs) = wr e /\ exists r, rd (exts e xs) = rd e ++ r.
Proof.
  induction xs as [|x xs IH]; intros e; [split; [reflexivity|exists []; symmetry; apply app_nil_r]|]. destruct (IH (ext e x)) as (A & r & B).
  split; [exact A|]. cbn [rd ext] in B. rewrite <- app_assoc in B. eexists. exact B.
Qed.
Theorem exts_ok xs : forall e, Legal e -> (Legal (exts e xs) <-> okr (total (snd (joint e))) xs).
Proof.
  induction xs as [|(m, c) xs IH]; intros e L; [split; [intros _; exact I|intros _; exact L]|]. pose proof (joint_wf e L) as (_ & T).
  change (exts e ((m, c) :: xs)) with (exts (ext e (m, c)) xs). split.
  - intros M. destruct (exts_parts xs (ext e (m, c))) as (A & r & B). pose proof M as (_ & C & U). rewrite B in C, U. rewrite A in U. pose proof (rchain_pre _ _ _ C) as C1.
    pose proof (rchain_last (rd e) 0 _ C1) as (X & Y). cbn [fst snd] in X, Y.
    specialize (U (rend (rd e)) (rend (rd e) + m) (rend (rd e) + c) ltac:(apply in_or_app; left; apply in_or_app; right; left; reflexivity)). cbn [wr ext fst snd] in U.
    assert (K : ok1 (total (snd (joint e))) (Rd m c)) by (cbn; lia). destruct (grow_joint e _ L K) as (L' & E). cbn [grow] in L', E.
    split; [exact K|]. apply (IH _ L') in M. rewrite E in M. destruct (wf_step _ _ (proj1 (joint_wf e L)) K) as (_ & T'). rewrite T' in M. exact M.
  - intros (K & Ks). destruct (grow_joint e (Rd m c) L K) as (L' & E). cbn [grow] in L', E. apply (IH _ L'). rewrite E.
    destruct (wf_step _ (Rd m c) (proj1 (joint_wf e L)) K) as (_ & T'). rewrite T'. exact Ks.
Qed.

(** ** LR32, LR34: the coarsest observation that can be continued *)
(** Same bytes left, and the same answers after every enabled continuation. *)
Definition simr (s s' : jst) : Prop := total (snd s) = total (snd s') /\
  forall xs, okr (total (snd s)) xs -> fst (fold_left step xs s) = fst (fold_left step xs s').
Definition simv (s s' : jst) : Prop := total (snd s) = total (snd s') /\
  forall xs, ok (total (snd s)) xs -> fst (runv s xs) = fst (runv s' xs).

Definition lump (t : nat) : rest := match t with 0 => [] | _ => [(false, t)] end.
Definition begun (l : rest) : bool := match l with (false, _) :: _ => true | _ => false end.
(** After a wrong end, with a crossing made or certain, only the number of
    bytes is left. *)
Definition normv (s : jst) : jst :=
  let '((vc, ve), l) := s in ((vc, ve), if ve && (vc || begun l) then lump (total l) else l).
Definition trim (l : rest) : rest := match l with [(true, 1)] => [(false, 1)] | [(false, n); (true, 1)] => [(false, S n)] | _ => l end.
(** Reads only: also, a last message of one byte cannot be read wrongly. *)
Definition normr (s : jst) : jst :=
  let '((vc, ve), l) := s in
  ((vc, ve), if ve && (vc || begun l) then lump (total l) else
     if vc || begun l then trim l else l).

Lemma total_lump t : total (lump t) = t.
Proof. destruct t; cbn; lia. Qed.
Lemma normv_total s : total (snd (normv s)) = total (snd s).
Proof. destruct s as ((vc, ve), l). cbn. destruct (ve && _); [apply total_lump|reflexivity]. Qed.

Lemma simr_sym s s' : simr s s' -> simr s' s.
Proof. intros (T & H). split; [auto|]. intros xs K. symmetry. apply H. rewrite T. exact K. Qed.
Lemma simr_step s s' m c : Wf (snd s) -> Wf (snd s') -> simr s s' -> 0 < m -> m <= c -> c <= total (snd s) -> simr (step s (m, c)) (step s' (m, c)).
Proof.
  intros W W' (T & H) A B C. assert (K : ok1 (total (snd s)) (Rd m c)) by (cbn; lia).
  destruct (wf_step s (Rd m c) W K) as (_ & E). rewrite T in K. destruct (wf_step s' (Rd m c) W' K) as (_ & E'). cbn [stepv aft] in E, E'.
  split; [rewrite E, E'; lia|]. rewrite E. intros xs Ks. apply (H ((m, c) :: xs)). split; [lia|exact Ks].
Qed.
Lemma simr_flags s s' : simr s s' -> fst s = fst s'.
Proof. intros (_ & H). exact (H [] I). Qed.

Lemma drop_all n f l : 0 < n -> drop n ((f, n) :: l) = l.
Proof. intros P. cbn [drop]. replace (n =? 0) with false by (symmetry; apply Nat.eqb_neq; lia). rewrite Nat.ltb_irrefl, Nat.sub_diag. apply drop0. Qed.

(** Two states at the start of a message. *)
Lemma sim_fresh vc ve : vc && ve = false -> forall l l', Fresh l -> Fresh l' -> simr ((vc, ve), l) ((vc, ve), l') -> l = l'.
Proof.
  intros V. assert (Lt : forall n t n' t', Fresh ((true, n) :: t) -> Fresh ((true, n') :: t') -> simr ((vc, ve), (true, n) :: t) ((vc, ve), (true, n') :: t') -> n < n' -> False).
  { intros n t n' t' F F' S Lt. pose proof S as (T & H). cbn [snd total] in T, H.
    specialize (H [(n', n')]). cbn [okr fold_left step fits off fst snd total] in H. specialize (H ltac:(lia)).
    rewrite Nat.leb_refl, Nat.eqb_refl in H. replace (n' <=? n) with false in H by (symmetry; apply Nat.leb_gt; lia).
    replace (n' =? n) with false in H by (symmetry; apply Nat.eqb_neq; lia). destruct vc, ve; discriminate. }
  induction l as [|(f, n) l IH]; intros l' F F' S.
  - destruct l' as [|(f', n') l']; [reflexivity|]. inversion F' as [|? ? (_ & P) _]; subst. destruct S as (T & _). cbn in T, P. lia.
  - inversion F as [|? ? (Ef & P) Fl]; subst. cbn in Ef, P. subst f. destruct l' as [|(f', n') l']; [destruct S as (T & _); cbn in T; lia|].
    inversion F' as [|? ? (Ef & P') Fl']; subst. cbn in Ef, P'. subst f'.
    destruct (lt_eq_lt_dec n n') as [[X|<-]|X]; [destruct (Lt _ _ _ _ F F' S X)| |destruct (Lt _ _ _ _ F' F (simr_sym _ _ S) X)].
    f_equal. apply (IH l' Fl Fl'). pose proof (simr_step ((vc, ve), (true, n) :: l) ((vc, ve), (true, n) :: l') n n (fresh_wf _ F) (fresh_wf _ F') S P (le_n _) ltac:(cbn; lia)) as K. cbn [step fits off] in K.
    rewrite !Nat.leb_refl, !Nat.eqb_refl, !drop_all in K by assumption. cbn [negb] in K. rewrite !orb_false_r in K. exact K.
Qed.

(** One at a start and one inside a message. *)
Lemma sim_mixed vc ve n l n' l' : vc && ve = false -> Wf ((true, n) :: l) -> Wf ((false, n') :: l') ->
  simr ((vc, ve), (true, n) :: l) ((vc, ve), (false, n') :: l') -> vc = true /\ ve = false /\ (n, l) = (1, []) /\ (n', l') = (1, []).
Proof.
  intros V (P & F) (P' & F') (T & H). cbn [snd total] in T, H. destruct vc.
  - destruct ve; [discriminate|]. destruct (le_lt_dec (n + total l) 1) as [X|X].
    + assert (Z : forall k, Fresh k -> total k = 0 -> k = []) by (intros [|(g, y) k] Fk Tk; [reflexivity|inversion Fk as [|? ? (_ & Q) _]; subst; cbn in *; lia]).
      rewrite (Z l F ltac:(lia)), (Z l' F' ltac:(lia)). repeat split; f_equal; lia.
    + exfalso. set (m := if n =? 1 then 2 else 1). assert (Q : m <> n /\ 0 < m <= 2) by (unfold m; destruct (Nat.eqb_spec n 1); lia).
      specialize (H [(m, m)]). cbn [okr fold_left step fits off fst snd] in H. specialize (H ltac:(lia)).
      replace (m =? n) with false in H by (symmetry; apply Nat.eqb_neq; lia). discriminate.
  - exfalso. specialize (H [(1, 1)]). cbn [okr fold_left step fits off fst snd] in H. specialize (H ltac:(lia)).
    replace (1 <=? n) with true in H by (symmetry; apply Nat.leb_le; lia). discriminate.
Qed.

(** Both inside a message, no wrong end so far. *)
Lemma sim_begun vc n l n' l' : Wf ((false, n) :: l) -> Wf ((false, n') :: l') -> simr ((vc, false), (false, n) :: l) ((vc, false), (false, n') :: l') -> n <= n' ->
  (n, l) = (n', l') \/ (l = [(true, 1)] /\ n' = S n /\ l' = []).
Proof.
  intros W W' S L. pose proof W as (P & F). pose proof W' as (P' & F'). pose proof S as (T & _). cbn [snd total] in T.
  pose proof (simr_step ((vc, false), (false, n) :: l) ((vc, false), (false, n') :: l') 1 n W W' S (le_n _) P ltac:(cbn; lia)) as K. cbn [step fits off] in K. rewrite drop_all in K by assumption. cbn [negb] in K. rewrite !orb_true_r in K. change (false || false) with false in K.
  destruct (Nat.eq_dec n n') as [<-|N]; [left; rewrite drop_all in K by assumption; f_equal; exact (sim_fresh true false eq_refl _ _ F F' K)|right].
  cbn [drop] in K. replace (n =? 0) with false in K by (symmetry; apply Nat.eqb_neq; lia). replace (n <? n') with true in K by (symmetry; apply Nat.ltb_lt; lia).
  destruct l as [|(f, k) l]; [cbn in T; lia|]. inversion F as [|? ? (Ef & Pk) Fl]; subst. cbn in Ef, Pk. subst f.
  assert (Wd : Wf ((false, n' - n) :: l')) by (split; [lia|exact F']).
  destruct (sim_mixed true false k l (n' - n) l' eq_refl (conj Pk Fl) Wd K) as (_ & _ & A & B).
  injection A as -> ->. injection B as B ->. repeat split. lia.
Qed.

Theorem normr_needed s s' : Wf (snd s) -> Wf (snd s') -> simr s s' -> normr s = normr s'.
Proof.
  intros W W' S. pose proof (simr_flags _ _ S) as E. destruct s as (v, l), s' as (v', l'). cbn [fst snd] in *. subst v'. destruct v as (vc, ve).
  pose proof S as (T & _). cbn [snd] in T. cbn [normr]. f_equal.
  destruct (vc && ve) eqn:V; [apply andb_true_iff in V as (-> & ->); cbn; rewrite T; reflexivity|].
  destruct l as [|(f, n) l], l' as [|(f', n') l'].
  - reflexivity.
  - destruct W' as (P & _). cbn in T. lia.
  - destruct W as (P & _). cbn in T. lia.
  - destruct f, f'.
    + pose proof (sim_fresh vc ve V _ _ (wf_fresh _ _ W) (wf_fresh _ _ W') S) as Q. injection Q as -> ->. reflexivity.
    + destruct (sim_mixed _ _ _ _ _ _ V W W' S) as (-> & -> & A & B). injection A as -> ->. injection B as -> ->. reflexivity.
    + destruct (sim_mixed _ _ _ _ _ _ V W' W (simr_sym _ _ S)) as (-> & -> & A & B). injection A as -> ->. injection B as -> ->. reflexivity.
    + cbn [begun]. rewrite !orb_true_r. destruct ve; [cbn [andb]; rewrite T; reflexivity|]. cbn [andb].
      destruct (le_ge_dec n n') as [X|X].
      * destruct (sim_begun _ _ _ _ _ W W' S X) as [Q|(-> & -> & ->)]; [injection Q as -> ->|]; reflexivity.
      * destruct (sim_begun _ _ _ _ _ W' W (simr_sym _ _ S) X) as [Q|(-> & -> & ->)]; [injection Q as -> ->|]; reflexivity.
Qed.

(** Nothing more is lost. *)
Lemma const_r xs : forall l, fst (fold_left step xs ((true, true), l)) = (true, true).
Proof. induction xs as [|(m, c) xs IH]; intros l; [reflexivity|]. exact (IH _). Qed.
Lemma doomed vc l l' : vc || begun l = true -> vc || begun l' = true -> forall xs, fst (fold_left step xs ((vc, true), l)) = fst (fold_left step xs ((vc, true), l')).
Proof.
  intros B B' [|(m, c) xs]; [reflexivity|]. cbn [fold_left step]. rewrite !orb_true_l.
  assert (H : forall l, vc || begun l = true -> vc || negb (fits m l) = true) by (destruct vc; [reflexivity|]; intros [|([|], n) k] X; cbn in *; congruence).
  rewrite (H l B), (H l' B'), !const_r. reflexivity.
Qed.
Definition tip (k : nat) : rest := match k with 0 => [(true, 1)] | _ => [(false, k); (true, 1)] end.
Lemma tip_off k m c : 0 < m -> m <= c -> c <= S k -> off m (tip k) = false.
Proof. destruct k; [intros; cbn; replace m with 1 by lia; reflexivity|reflexivity]. Qed.
Lemma tip_drop k c : 0 < c -> c <= S k -> (drop c (tip k) = [] /\ drop c [(false, S k)] = []) \/ (drop c (tip k) = tip (k - c) /\ drop c [(false, S k)] = [(false, S (k - c))] /\ c <= k).
Proof.
  intros P L. destruct (Nat.eq_dec c (S k)) as [->|N]; [left; split; [|apply (drop_all (S k) false []); lia]|right].
  - destruct k as [|k]; [reflexivity|]. cbn [drop tip]. replace (S (S k) =? 0) with false by reflexivity.
    replace (S (S k) <? S k) with false by (symmetry; apply Nat.ltb_ge; lia). replace (S (S k) - S k) with 1 by lia. reflexivity.
  - destruct k as [|k]; [lia|]. cbn [drop tip]. replace (c =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (c <? S (S k)) with true by (symmetry; apply Nat.ltb_lt; lia). split; [|split; [do 2 f_equal; lia|lia]].
    destruct (Nat.ltb_spec c (S k)); [replace (S k - c) with (S (k - c)) by lia; reflexivity|]. replace (S k - c) with 0 by lia. replace (c - S k) with 0 by lia. reflexivity.
Qed.
Lemma tiny xs : forall k, okr (S k) xs -> fst (fold_left step xs ((true, false), tip k)) = fst (fold_left step xs ((true, false), [(false, S k)])).
Proof.
  induction xs as [|(m, c) xs IH]; intros k K; [reflexivity|]. destruct K as ((A & B & C) & K). cbn [fold_left step].
  rewrite (tip_off k m c A B C). cbn [off]. rewrite !orb_true_l. destruct (tip_drop k c ltac:(lia) C) as [(-> & ->)|(-> & -> & L)]; [reflexivity|].
  apply IH. replace (S (k - c)) with (S k - c) by lia. exact K.
Qed.

Lemma normr_sound s : Wf (snd s) -> simr s (normr s).
Proof.
  destruct s as ((vc, ve), l). intros W. cbn [snd] in W. unfold normr, simr. cbn [snd]. destruct (ve && (vc || begun l)) eqn:D.
  - apply andb_true_iff in D as (-> & D). split; [rewrite total_lump; reflexivity|]. intros xs K.
    destruct (total l) as [|t] eqn:T; [|apply doomed; [exact D|cbn; apply orb_true_r]].
    destruct l as [|(f, n) l]; [reflexivity|]. destruct W. cbn in T. lia.
  - destruct (vc || begun l) eqn:B; [|split; reflexivity]. rewrite andb_true_r in D. subst ve.
    assert (Tw : forall k, (forall xs, okr (S k) xs -> fst (fold_left step xs ((vc, false), tip k)) = fst (fold_left step xs ((vc, false), [(false, S k)]))) \/ (vc = false /\ k = 0)).
    { intros k. destruct vc; [left; intros xs; apply tiny|]. destruct k as [|k]; [auto|left]. intros [|(m, c) xs] K; [reflexivity|]. pose proof (tiny ((m, c) :: xs) (S k) K) as X. exact X. }
    destruct l as [|([|], n) l]; [split; reflexivity| |].
    + destruct l as [|p l]; [|destruct n as [|[|n]]; split; reflexivity]. destruct n as [|[|n]]; [split; reflexivity| |split; reflexivity].
      split; [reflexivity|]. destruct (Tw 0) as [X|(-> & _)]; [exact X|discriminate B].
    + destruct l as [|([|], k) l]; [split; reflexivity| |split; reflexivity]. destruct l as [|p l]; [|destruct k as [|[|k]]; split; reflexivity].
      destruct k as [|[|k]]; [split; reflexivity| |split; reflexivity]. destruct W as (P & _). destruct n as [|n]; [lia|]. cbn [total].
      replace (S n + (1 + 0)) with (S (S n)) by lia. split; [cbn; lia|]. destruct (Tw (S n)) as [X|(_ & X)]; [exact X|discriminate X].
Qed.

Lemma simr_trans a b c : simr a b -> simr b c -> simr a c.
Proof. intros (T & H) (T' & H'). split; [congruence|]. intros xs K. rewrite (H xs K). apply H'. rewrite <- T. exact K. Qed.

Theorem normr_exact s s' : Wf (snd s) -> Wf (snd s') -> (simr s s' <-> normr s = normr s').
Proof.
  intros W W'. split; [apply normr_needed; assumption|]. intros E. apply (simr_trans _ (normr s)); [apply normr_sound, W|]. rewrite E. apply simr_sym, normr_sound, W'.
Qed.

(** With writes as well. *)
Lemma runv_reads xs : forall s, runv s (map (fun x => Rd (fst x) (snd x)) xs) = fold_left step xs s.
Proof. induction xs as [|(m, c) xs IH]; intros s; [reflexivity|]. exact (IH _). Qed.
Lemma ok_reads xs : forall t, ok t (map (fun x => Rd (fst x) (snd x)) xs) <-> okr t xs.
Proof. induction xs as [|(m, c) xs IH]; intros t; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma simv_simr s s' : simv s s' -> simr s s'.
Proof. intros (T & H). split; [exact T|]. intros xs K. rewrite <- !runv_reads. apply H, ok_reads, K. Qed.

Lemma app_last (l l' : rest) x : l ++ [x] = l' ++ [x] -> l = l'.
Proof. intros E. exact (proj1 (app_inj_tail _ _ _ _ E)). Qed.

Lemma trim_app k : trim (k ++ [(true, 2)]) = k ++ [(true, 2)].
Proof.
  destruct k as [|(f, n) k]; [reflexivity|]. destruct k as [|(g, m) k].
  - destruct f; [destruct n as [|[|n]]; reflexivity|reflexivity].
  - destruct f; [destruct n as [|[|n]]; reflexivity|]. destruct g; [|reflexivity]. destruct m as [|[|m]]; [reflexivity| |reflexivity]. destruct k; reflexivity.
Qed.

Theorem normv_needed s s' : Wf (snd s) -> Wf (snd s') -> simv s s' -> normv s = normv s'.
Proof.
  intros W W' Sm. pose proof (simr_flags _ _ (simv_simr _ _ Sm)) as E. pose proof Sm as (T & H). clear Sm. 
  assert (A : simv (stepv s (Wr 2)) (stepv s' (Wr 2))).
  { split; [cbn [stepv snd]; rewrite !total_app, T; reflexivity|]. intros xs K. apply (H (Wr 2 :: xs)). split; [cbn; lia|]. cbn [stepv snd] in K. rewrite total_app in K. exact K. }
  apply simv_simr, normr_needed in A; [|apply wf_step; [assumption|cbn; lia]|apply wf_step; [assumption|cbn; lia]].
  destruct s as (v, l), s' as (v', l'). cbn [fst snd] in *. subst v'. destruct v as (vc, ve). cbn [stepv fst snd] in A. cbn [normv normr] in *. apply (f_equal snd) in A. cbn [snd] in A. f_equal.
  assert (Bg : forall k : rest, k <> [] -> begun (k ++ [(true, 2)]) = begun k) by (intros [|p k] N; [congruence|reflexivity]).
  assert (Nil : forall k : rest, Wf k -> total k = 0 -> k = []) by (intros [|(f, n) k] Q Z; [reflexivity|destruct Q; cbn in Z; lia]).
  destruct (total l) as [|t] eqn:Tl; [rewrite (Nil l W Tl), (Nil l' W' (eq_sym T)); reflexivity|].
  assert (N : l <> []) by (intros ->; discriminate Tl). assert (N' : l' <> []) by (intros ->; discriminate T).
  rewrite (Bg l N), (Bg l' N') in A. rewrite !trim_app in A.
  assert (If : forall (b : bool) (u : rest), (if b then u else u) = u) by (intros [|]; reflexivity). rewrite !If in A.
  assert (Q : forall k u, lump (total (k ++ [(true, 2)])) = u ++ [(true, 2)] -> False).
  { intros k u X. destruct (total (k ++ _)) as [|y]; [destruct u; discriminate X|]. cbn in X. destruct u as [|p [|q u]]; discriminate X. }
  destruct (ve && (vc || begun l)), (ve && (vc || begun l')); [rewrite <- T; reflexivity|destruct (Q _ _ A)|destruct (Q _ _ (eq_sym A))|exact (app_last _ _ _ A)].
Qed.

Lemma doomed_v xs : forall vc l l', total l = total l' -> Wf l -> Wf l' -> (l = l' \/ (vc || begun l = true /\ vc || begun l' = true)) -> ok (total l) xs ->
  fst (runv ((vc, true), l) xs) = fst (runv ((vc, true), l') xs).
Proof.
  induction xs as [|x xs IH]; intros vc l l' T W W' D K; [reflexivity|]. destruct D as [->|(B & B')]; [reflexivity|]. destruct K as (K & Ks).
  destruct (wf_step ((vc, true), l) x W K) as (W1 & T1). pose proof K as K'. rewrite T in K'. destruct (wf_step ((vc, true), l') x W' K') as (W1' & T1'). cbn [snd] in *.
  unfold runv in *. cbn [fold_left]. destruct x as [m c|n]; cbn [stepv step fst snd aft] in *.
  - assert (F : forall l, vc || begun l = true -> vc || negb (fits m l) = true) by (destruct vc; [reflexivity|]; intros [|([|], n) k] X; cbn in *; congruence).
    rewrite (F l B), (F l' B') in *. apply IH; [congruence|exact W1|exact W1'|right; split; reflexivity|rewrite T1; exact Ks].
  - apply IH; [rewrite T1, T1'; congruence|exact W1|exact W1'| |rewrite T1; exact Ks]. right.
    split; [destruct l|destruct l']; cbn [begun app] in *; destruct vc; try reflexivity; try discriminate; assumption.
Qed.

Theorem normv_exact s s' : Wf (snd s) -> Wf (snd s') -> (simv s s' <-> normv s = normv s').
Proof.
  intros W W'. split; [apply normv_needed; assumption|]. intros E.
  assert (T : total (snd s) = total (snd s')) by (rewrite <- (normv_total s), <- (normv_total s'), E; reflexivity). split; [exact T|]. intros xs K.
  destruct s as ((vc, ve), l), s' as ((vc', ve'), l'). cbn [normv snd] in *. injection E as <- <- E.
  destruct ve; [|cbn in E; subst l'; reflexivity]. cbn [andb] in E. apply doomed_v; auto.
  destruct (vc || begun l) eqn:B, (vc || begun l') eqn:B'; [right; auto| | |left; exact E]; left.
  - destruct vc; [discriminate|]. cbn in B, B'. destruct l as [|p l]; [discriminate|]. destruct (total (p :: l)) eqn:Z; cbn in E; subst l'; [|discriminate].
    destruct p. destruct W. cbn in Z. lia.
  - destruct vc; [discriminate|]. cbn in B, B'. destruct l' as [|p l']; [discriminate|]. destruct (total (p :: l')) eqn:Z; cbn in E; subst l; [|discriminate].
    destruct p. destruct W'. cbn in Z. lia.
Qed.

(** It can be updated: it is an abstract domain with its own steps. *)
Theorem normv_step s x : Wf (snd s) -> ok1 (total (snd s)) x -> normv (stepv s x) = normv (stepv (normv s) x).
Proof.
  intros W K. assert (Wn : Wf (snd (normv s))).
  { destruct s as ((vc, ve), l). cbn in *. destruct (ve && _); [|exact W]. destruct (total l) eqn:T; [exact I|split; [lia|constructor]]. }
  assert (Kn : ok1 (total (snd (normv s))) x) by (rewrite normv_total; exact K).
  assert (S : simv s (normv s)).
  { apply normv_exact; [exact W|exact Wn|]. destruct s as ((vc, ve), l). cbn [normv]. f_equal. destruct (ve && (vc || begun l)) eqn:D; [|rewrite D; reflexivity].
    rewrite total_lump. destruct (total l) as [|t]; [cbn; match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity|]. cbn [begun lump]. rewrite orb_true_r. apply andb_true_iff in D as (-> & _). reflexivity. }
  destruct (wf_step s x W K) as (W1 & T1). destruct (wf_step _ x Wn Kn) as (W2 & T2). apply normv_exact; [exact W1|exact W2|]. rewrite normv_total in T2.
  split; [congruence|]. rewrite T1. intros xs Ks. exact (proj2 S (x :: xs) (conj K Ks)).
Qed.

(** *** On executions *)
Definition obs (e : exec) : jst := normv (joint e).
Definition left_of (e : exec) : nat := total (snd (joint e)).
Definition Cont (e e' : exec) : Prop := left_of e = left_of e' /\ forall xs, ok (left_of e) xs ->
  (QCross (grows e xs) <-> QCross (grows e' xs)) /\ (QEnd (grows e xs) <-> QEnd (grows e' xs)).

Lemma left_of_spec e : Legal e -> left_of e = wend (wr e) - rend (rd e).
Proof. intros L. unfold left_of. pose proof (joint_wf e L). lia. Qed.
Lemma flags_spec e : Legal e -> fst (joint e) = (qcrossb e, qendb e).
Proof. intros L. rewrite (joint_spec e L). reflexivity. Qed.
Lemma flags_iff e e' : Legal e -> Legal e' -> (fst (joint e) = fst (joint e') <-> (QCross e <-> QCross e') /\ (QEnd e <-> QEnd e')).
Proof.
  intros L L'. rewrite !flags_spec, <- !qcrossb_spec, <- !qendb_spec by assumption. split; [intros E; injection E as -> ->; tauto|].
  intros (A & B). f_equal; apply eq_true_iff_eq; assumption.
Qed.

Theorem obs_exact e e' : Legal e -> Legal e' -> (obs e = obs e' <-> Cont e e').
Proof.
  intros L L'. unfold obs. rewrite <- normv_exact by (apply joint_wf; assumption). unfold simv, Cont, left_of. split; intros (T & H); (split; [exact T|]); intros xs K;
    destruct (grows_joint xs e L K) as (M & E); pose proof K as K'; rewrite T in K'; destruct (grows_joint xs e' L' K') as (M' & E'); specialize (H xs K).
  - rewrite <- E, <- E' in H. exact (proj1 (flags_iff _ _ M M') H).
  - rewrite <- E, <- E'. exact (proj2 (flags_iff _ _ M M') H).
Qed.

(** Any observation that can be continued, and tells what is left, is finer. *)
Corollary obs_coarsest {O} (o : exec -> O) : (forall e e', Legal e -> Legal e' -> o e = o e' -> Cont e e') -> Finer Legal o obs.
Proof. intros H e e' L L' E. apply (obs_exact e e' L L'), H; assumption. Qed.
Corollary obs_continues : forall e e' x, Legal e -> Legal e' -> ok1 (left_of e) x -> obs e = obs e' -> obs (grow e x) = obs (grow e' x).
Proof.
  intros e e' x L L' K E. pose proof (proj1 (proj1 (obs_exact e e' L L') E)) as T. pose proof K as K'. rewrite T in K'. unfold obs in *.
  rewrite (proj2 (grow_joint e x L K)), (proj2 (grow_joint e' x L' K')).
  rewrite (normv_step _ x (proj1 (joint_wf e L)) K), (normv_step _ x (proj1 (joint_wf e' L')) K'), E. reflexivity.
Qed.

Theorem joint_not_coarsest : exists e e', Legal e /\ Legal e' /\ obs e = obs e' /\ joint e <> joint e'.
Proof. exists (Ex [(0, 3); (3, 4)] [(0, 1, 1)]), (Ex [(0, 4)] [(0, 1, 1)]). split; [legal|]. split; [legal|]. split; [reflexivity|discriminate]. Qed.
Theorem joint_coarsest : Finer (fun e => Legal e /\ ~ QEnd e) obs joint.
Proof.
  intros e e' (L & N) (L' & N') E. assert (Z : forall e, Legal e -> ~ QEnd e -> obs e = joint e); [|rewrite <- (Z e L N), <- (Z e' L' N'); exact E].
  clear. intros e L N. unfold obs. pose proof (flags_spec e L) as F. destruct (joint e) as ((vc, ve), l). injection F as -> ->.
  cbn [normv]. destruct (qendb e) eqn:Q; [apply qendb_spec in Q; contradiction|reflexivity].
Qed.

(** *** LR36: operations that are not always enabled *)
(** Without the number of bytes left, there is no coarsest one. *)
Definition exec_dec (e e' : exec) : {e = e'} + {e <> e'}.
Proof. repeat decide equality. Defined.
(** One execution with nothing read, taken for the empty one. *)
Definition merge (e x : exec) : exec := if exec_dec x e then Ex [] [] else x.
Lemma merge_same e : merge e e = merge e (Ex [] []).
Proof. unfold merge. destruct (exec_dec e e) as [_|N]; [|congruence]. destruct (exec_dec (Ex [] []) e) as [_|_]; reflexivity. Qed.
Lemma merge_suff (Q : exec -> Prop) e : rd e = [] -> ~ Q e -> ~ Q (Ex [] []) -> ExtSuff (merge e) Q.
Proof.
  intros R Ne Nz x y xs _ _ A B E. set (z := Ex [] []) in *.
  assert (Z : Legal (exts z xs) -> xs = []).
  { destruct xs as [|(m, c) xs]; [reflexivity|]. intros K. apply (exts_ok _ z ltac:(legal)) in K. cbn in K. lia. }
  assert (P : forall u v, (u = e \/ u = z) -> (v = e \/ v = z) -> Legal (exts u xs) -> Legal (exts v xs) -> u = v \/ (xs = [] /\ ~ Q u /\ ~ Q v)).
  { intros u v [-> | ->] [-> | ->] Lu Lv; auto; right; auto. }
  assert (D : x = y \/ (xs = [] /\ ~ Q x /\ ~ Q y)).
  { unfold merge in E. destruct (exec_dec x e) as [->|Nx], (exec_dec y e) as [->|Ny]; [auto|apply P; auto|apply P; auto|auto]. }
  destruct D as [->|(-> & X & Y)]; [reflexivity|]. cbn [exts fold_left]. tauto.
Qed.
Lemma none_read (e : exec) : rd e = [] -> ~ QCross e /\ ~ QEnd e.
Proof. intros R. split; [intros (s & m & c & I & _)|intros (s & m & c & b & I & _)]; rewrite R in I; destruct I. Qed.

Definition e_two : exec := Ex [(0, 2)] [].
Definition e_ones : exec := Ex [(0, 1); (1, 2)] [].
Lemma no_coarsest_gen (Q : exec -> Prop) (O : Type) (o : exec -> O) : ExtSuff o Q -> ~ (Q (exts e_two [(2, 2)]) <-> Q (exts e_ones [(2, 2)])) ->
  ~ (forall e, rd e = [] -> Finer Legal (merge e) o).
Proof.
  intros S N H. apply N. apply (S e_two e_ones [(2, 2)]); try legal.
  exact (eq_trans (H e_two eq_refl e_two (Ex [] []) ltac:(legal) ltac:(legal) (merge_same _)) (eq_sym (H e_ones eq_refl e_ones (Ex [] []) ltac:(legal) ltac:(legal) (merge_same _)))).
Qed.
Theorem no_coarsest : ~ exists (O : Type) (o : exec -> O), ExtSuff o QCross /\
  forall o' : exec -> exec, ExtSuff o' QCross -> Finer Legal o' o.
Proof.
  intros [O [o (S & H)]]. apply (no_coarsest_gen QCross O o S); [rewrite <- !qcrossb_spec; intros X; discriminate (proj2 X eq_refl)|].
  intros e R. apply H, merge_suff; [exact R|apply none_read, R|apply none_read; reflexivity].
Qed.
Theorem no_coarsest_end : ~ exists (O : Type) (o : exec -> O), ExtSuff o QEnd /\
  forall o' : exec -> exec, ExtSuff o' QEnd -> Finer Legal o' o.
Proof.
  intros [O [o (S & H)]]. apply (no_coarsest_gen QEnd O o S); [rewrite <- !qendb_spec; intros X; discriminate (proj2 X eq_refl)|].
  intros e R. apply H, merge_suff; [exact R|apply none_read, R|apply none_read; reflexivity].
Qed.
Theorem no_coarsest_both : ~ exists (O : Type) (o : exec -> O), (ExtSuff o QCross /\ ExtSuff o QEnd) /\
  forall o' : exec -> exec, ExtSuff o' QCross -> ExtSuff o' QEnd -> Finer Legal o' o.
Proof.
  intros [O [o ((S & _) & H)]]. apply (no_coarsest_gen QCross O o S); [rewrite <- !qcrossb_spec; intros X; discriminate (proj2 X eq_refl)|].
  intros e R. apply H; (apply merge_suff; [exact R|apply none_read, R|apply none_read; reflexivity]).
Qed.

(** *** With writes as well, it is there without the bytes left *)
(** Compared on what both allow, reads and writes. *)
Definition simc (s s' : jst) : Prop := forall xs, ok (total (snd s)) xs -> ok (total (snd s')) xs -> fst (runv s xs) = fst (runv s' xs).
Definition lost (s : jst) : bool := snd (fst s) && (fst (fst s) || begun (snd s)).
Definition normc (s : jst) : jst := (fst s, if lost s then (if fst (fst s) then [] else [(false, 1)]) else snd s).

Lemma simc_sym s s' : simc s s' -> simc s' s.
Proof. intros H xs K K'. symmetry. apply H; assumption. Qed.

Lemma lost_run xs : forall vc l l', Wf l -> Wf l' -> vc || begun l = true -> vc || begun l' = true -> ok (total l) xs -> ok (total l') xs ->
  fst (runv ((vc, true), l) xs) = fst (runv ((vc, true), l') xs).
Proof.
  induction xs as [|x xs IH]; intros vc l l' W W' B B' K K'; [reflexivity|]. destruct K as (K & Ks), K' as (K' & Ks').
  destruct (wf_step ((vc, true), l) x W K) as (W1 & T1). destruct (wf_step ((vc, true), l') x W' K') as (W1' & T1'). cbn [snd] in *.
  unfold runv in *. cbn [fold_left]. destruct x as [m c|n]; cbn [stepv step fst snd aft] in *.
  - assert (F : forall l, vc || begun l = true -> vc || negb (fits m l) = true) by (destruct vc; [reflexivity|]; intros [|([|], n) k] X; cbn in *; congruence).
    rewrite (F l B), (F l' B') in *. apply IH; [exact W1|exact W1'|reflexivity|reflexivity|rewrite T1; exact Ks|rewrite T1'; exact Ks'].
  - apply IH; [exact W1|exact W1'| | |rewrite T1; exact Ks|rewrite T1'; exact Ks']; [destruct l|destruct l']; cbn [begun app] in *; destruct vc; try reflexivity; try discriminate; assumption.
Qed.

Lemma drop_app c : forall l k, c <= total l -> drop c (l ++ k) = drop c l ++ k.
Proof.
  intros l. revert c. induction l as [|(f, n) l IH]; intros c k L; [cbn in L; replace c with 0 by lia; destruct k as [|(g, y) k]; reflexivity|].
  cbn [app drop]. destruct (c =? 0); [reflexivity|]. destruct (Nat.ltb_spec c n); [reflexivity|]. apply IH. cbn in L. lia.
Qed.
Lemma drop_total l : Wf l -> drop (total l) l = [].
Proof.
  intros W. destruct (wf_drop l (total l) W) as (W1 & T). rewrite Nat.sub_diag in T. destruct (drop (total l) l) as [|(f, n) k]; [reflexivity|]. destruct W1. cbn in T. lia.
Qed.

(** One message against something longer. *)
Lemma simc_tail v e k g n r : v && e = false -> n < k -> Wf ((g, n) :: r) -> ~ simc ((v, e), [(true, k)]) ((v, e), (g, n) :: r ++ [(true, k)]).
Proof.
  intros V L (P & _) H. set (m := if g then k else 1). assert (Q : 0 < m <= k) by (unfold m; destruct g; lia).
  specialize (H [Rd m m]). cbn [ok ok1 snd total aft] in H. rewrite total_app in H. cbn [total] in H. specialize (H ltac:(lia) ltac:(lia)).
  unfold runv in H. cbn [fold_left stepv step fits off fst snd] in H. replace (m <=? k) with true in H by (symmetry; apply Nat.leb_le; lia).
  unfold m in H. destruct g; cbn [fits off] in H.
  - rewrite Nat.eqb_refl in H. replace (k <=? n) with false in H by (symmetry; apply Nat.leb_gt; lia). replace (k =? n) with false in H by (symmetry; apply Nat.eqb_neq; lia).
    destruct v, e; discriminate.
  - replace (1 =? k) with false in H by (symmetry; apply Nat.eqb_neq; lia). destruct v, e; discriminate.
Qed.

Lemma simc_more v e l l' : lost ((v, e), l) = false -> Wf l -> Wf l' -> total l < total l' -> ~ simc ((v, e), l) ((v, e), l').
Proof.
  intros D W W' L H. unfold lost in D. cbn [fst snd] in D. destruct (wf_drop l' (total l) W') as (Wd & Td).
  destruct (drop (total l) l') as [|(g, n) r] eqn:Dr; [cbn in Td; lia|]. set (k := S n).
  assert (App : drop (total l) (l' ++ [(true, k)]) = (g, n) :: r ++ [(true, k)]) by (rewrite drop_app, Dr by lia; reflexivity).
  destruct l as [|(f, y) l].
  - assert (V : v && e = false) by (cbn [begun] in D; rewrite orb_false_r, andb_comm in D; exact D). cbn [total] in App, Dr. rewrite drop0 in App, Dr. subst l'.
    apply (simc_tail v e k g n r V ltac:(unfold k; lia) Wd). intros xs K K'. apply (H (Wr k :: xs)); (split; [cbn; unfold k; lia|]); cbn [aft snd] in *; [cbn [total] in *; rewrite Nat.add_0_r in K; exact K|].
    replace (total ((g, n) :: r) + k) with (total ((g, n) :: r ++ [(true, k)])) by (change ((g, n) :: r ++ [(true, k)]) with (((g, n) :: r) ++ [(true, k)]); rewrite total_app; cbn; lia). exact K'.
  - destruct W as (P & F). set (t := total ((f, y) :: l)) in *. assert (Ly : y <= t) by (unfold t; cbn; lia). set (m := if f then y else 1). assert (Q : 0 < m <= t) by (unfold m; destruct f; lia).
    assert (E1 : drop t (((f, y) :: l) ++ [(true, k)]) = [(true, k)]) by (rewrite drop_app by (unfold t; lia); unfold t; rewrite drop_total by (split; assumption); reflexivity).
    set (v1 := v || negb (fits m ((f, y) :: l ++ [(true, k)]))). set (e1 := e || off m ((f, y) :: l ++ [(true, k)])).
    assert (V1 : v1 && e1 = false).
    { unfold v1, e1, m. destruct f; cbn [fits off begun] in *; [rewrite Nat.leb_refl, Nat.eqb_refl; cbn; rewrite !orb_false_r in *; rewrite andb_comm; exact D|].
      rewrite !orb_true_r in D. rewrite andb_true_r in D. subst e. apply andb_false_r. }
    set (v2 := v || negb (fits m (l' ++ [(true, k)]))). set (e2 := e || off m (l' ++ [(true, k)])).
    assert (Fl : (v1, e1) = (v2, e2)).
    { specialize (H [Wr k; Rd m t]). cbn [ok ok1 aft snd] in H. fold t in H. exact (H ltac:(unfold k; lia) ltac:(unfold k; lia)). }
    injection Fl as E2 E3. apply (simc_tail v1 e1 k g n r V1 ltac:(unfold k; lia) Wd). intros xs K K'.
    specialize (H (Wr k :: Rd m t :: xs)). cbn [ok ok1 aft snd] in H. fold t in H.
    replace (t + k - t) with (total [(true, k)]) in H by (cbn; lia). replace (total l' + k - t) with (total ((g, n) :: r ++ [(true, k)])) in H by (change ((g, n) :: r ++ [(true, k)]) with (((g, n) :: r) ++ [(true, k)]); rewrite total_app; cbn [total] in *; lia).
    specialize (H ltac:(repeat split; try lia; try exact K; unfold k; lia) ltac:(repeat split; try lia; try exact K'; unfold k; lia)).
    unfold runv in *. cbn [fold_left stepv step fst snd] in H. rewrite E1, App in H. fold v2 e2 in H. rewrite <- E2, <- E3 in H. exact H.
Qed.

Lemma lost_flags s s' : fst s = fst s' -> lost s = true -> lost s' = true -> normc s = normc s'.
Proof. intros E A B. unfold normc. rewrite A, B, E. reflexivity. Qed.

Theorem normc_exact s s' : Wf (snd s) -> Wf (snd s') -> (simc s s' <-> normc s = normc s').
Proof.
  intros W W'. split.
  - intros H. pose proof (H [] I I) as E. cbn in E. destruct (lost s) eqn:A, (lost s') eqn:B.
    + exact (lost_flags _ _ E A B).
    + exfalso. destruct s as ((vc, ve), l), s' as (v', l'). cbn [fst snd] in *. subst v'. unfold lost in A, B. cbn [fst snd] in A, B. apply andb_true_iff in A as (-> & A). destruct vc; [discriminate|]. cbn [orb andb] in A, B.
      destruct l as [|([|], n) l]; try discriminate. specialize (H [Wr 1; Rd 1 1]). cbn [ok ok1 aft snd] in H. specialize (H ltac:(lia) ltac:(lia)). unfold runv in H. cbn [fold_left stepv step fst snd app fits off] in H.
      destruct l' as [|([|], y) l']; cbn [app fits off begun] in *; [discriminate| |discriminate]. destruct W' as (P & _). replace (1 <=? y) with true in H by (symmetry; apply Nat.leb_le; lia). discriminate.
    + exfalso. apply simc_sym in H. destruct s as ((vc, ve), l), s' as (v', l'). cbn [fst snd] in *. subst v'. unfold lost in A, B. cbn [fst snd] in A, B. apply andb_true_iff in B as (-> & B). destruct vc; [discriminate|]. cbn [orb andb] in A, B.
      destruct l' as [|([|], n) l']; try discriminate. specialize (H [Wr 1; Rd 1 1]). cbn [ok ok1 aft snd] in H. specialize (H ltac:(lia) ltac:(lia)). unfold runv in H. cbn [fold_left stepv step fst snd app fits off] in H.
      destruct l as [|([|], y) l]; cbn [app fits off begun] in *; [discriminate| |discriminate]. destruct W as (P & _). replace (1 <=? y) with true in H by (symmetry; apply Nat.leb_le; lia). discriminate.
    + destruct s as (v, l), s' as (v', l'). cbn [fst snd] in *. subst v'. destruct v as (vc, ve). destruct (lt_eq_lt_dec (total l) (total l')) as [[L|L]|L].
      * destruct (simc_more vc ve l l' A W W' L H).
      * assert (S : normv ((vc, ve), l) = normv ((vc, ve), l')) by (apply normv_needed; [exact W|exact W'|split; [exact L|intros xs K; apply H; [exact K|cbn [snd] in *; rewrite <- L; exact K]]]).
        unfold normc. rewrite A, B. cbn [normv] in S. unfold lost in A, B. cbn [fst snd] in A, B. rewrite A, B in S. exact S.
      * destruct (simc_more vc ve l' l B W' W L (simc_sym _ _ H)).
  - intros E xs K K'. pose proof (f_equal fst E) as F. cbn [normc fst] in F. destruct s as ((vc, ve), l), s' as (v', l'). cbn [fst snd] in *. subst v'.
    apply (f_equal snd) in E. unfold normc in E. cbn [fst snd] in E. destruct (lost ((vc, ve), l)) eqn:A, (lost ((vc, ve), l')) eqn:B; unfold lost in A, B; cbn [fst snd] in A, B.
    + apply andb_true_iff in A as (-> & A), B as (_ & B). apply lost_run; assumption.
    + exfalso. apply andb_true_iff in A as (-> & A). destruct vc; [discriminate|]. subst l'. discriminate.
    + exfalso. apply andb_true_iff in B as (-> & B). destruct vc; [discriminate|]. subst l. discriminate.
    + subst l'. reflexivity.
Qed.

Definition obsc (e : exec) : jst := normc (joint e).
Definition Contc (e e' : exec) : Prop := forall xs, ok (left_of e) xs -> ok (left_of e') xs ->
  (QCross (grows e xs) <-> QCross (grows e' xs)) /\ (QEnd (grows e xs) <-> QEnd (grows e' xs)).
Theorem obsc_exact e e' : Legal e -> Legal e' -> (obsc e = obsc e' <-> Contc e e').
Proof.
  intros L L'. unfold obsc. rewrite <- normc_exact by (apply joint_wf; assumption). unfold simc, Contc, left_of. split; intros H xs K K';
    destruct (grows_joint xs e L K) as (M & E); destruct (grows_joint xs e' L' K') as (M' & E'); specialize (H xs K K').
  - rewrite <- E, <- E' in H. exact (proj1 (flags_iff _ _ M M') H).
  - rewrite <- E, <- E'. exact (proj2 (flags_iff _ _ M M') H).
Qed.
Corollary obsc_coarsest {O} (o : exec -> O) : (forall e e', Legal e -> Legal e' -> o e = o e' -> Contc e e') -> Finer Legal o obsc.
Proof. intros H e e' L L' E. apply (obsc_exact e e' L L'), H; assumption. Qed.
(** It does not tell which reads are enabled; [obs] does. *)
Theorem obsc_not_enabled : exists e e', Legal e /\ Legal e' /\ obsc e = obsc e' /\ obs e <> obs e' /\ ok1 (left_of e) (Rd 1 1) /\ ~ ok1 (left_of e') (Rd 1 1).
Proof.
  exists (Ex [(0, 1); (1, 2); (2, 3)] [(0, 2, 2)]), (Ex [(0, 1); (1, 2)] [(0, 2, 2)]). split; [legal|]. split; [legal|]. split; [reflexivity|]. split; [discriminate|]. cbn. lia.
Qed.

(** ** LR35, LR38: how large it is *)
Definition inc (l : rest) : rest := match l with [] => [] | (f, n) :: l => (f, S n) :: l end.
(** All ways to cut [S k] bytes into messages. *)
Fixpoint cuts (k : nat) : list rest :=
  match k with 0 => [[(true, 1)]] | S k => map (cons (true, 1)) (cuts k) ++ map inc (cuts k) end.

Lemma cuts_in k : forall l, In l (cuts k) <-> Fresh l /\ total l = S k.
Proof.
  assert (Z : forall l, Fresh l -> total l = 0 -> l = []) by (intros [|(g, y) l] Fk Tk; [reflexivity|inversion Fk as [|? ? (_ & Q) _]; subst; cbn in *; lia]).
  induction k as [|k IH]; intros l; cbn [cuts].
  - split; [intros [<-|[]]; split; [repeat constructor|reflexivity]|]. intros (F & T). destruct l as [|(f, n) l]; [discriminate T|].
    inversion F as [|? ? (E & P) Fl]; subst. cbn in E, P, T. subst f. rewrite (Z l Fl ltac:(lia)). left. repeat f_equal. lia.
  - rewrite in_app_iff, !in_map_iff. split.
    + intros [(t & <- & I)|(t & <- & I)]; apply IH in I as (F & T).
      * split; [constructor; [split; [reflexivity|cbn; lia]|exact F]|cbn; lia].
      * destruct t as [|(f, n) t]; [discriminate T|]. inversion F as [|? ? (E & P) Fl]; subst. cbn in E, P, T. subst f. split; [constructor; [split; [reflexivity|cbn; lia]|exact Fl]|cbn; lia].
    + intros (F & T). destruct l as [|(f, n) l]; [discriminate T|]. inversion F as [|? ? (E & P) Fl]; subst. cbn in E, P, T. subst f.
      destruct n as [|[|n]]; [lia|left; exists l|right; exists ((true, S n) :: l)]; (split; [reflexivity|]); apply IH.
      * cbn in T. split; [exact Fl|lia].
      * split; [constructor; [split; [reflexivity|cbn; lia]|exact Fl]|cbn in *; lia].
Qed.
Lemma cuts_count k : length (cuts k) = 2 ^ k /\ NoDup (cuts k).
Proof.
  induction k as [|k (IL & IN)]; [split; [reflexivity|repeat constructor; intros []]|]. cbn [cuts]. split; [unfold rest in *; rewrite length_app, !length_map, IL, Nat.pow_succ_r'; lia|].
  assert (Hd : forall l, In l (cuts k) -> exists n t, l = (true, S n) :: t).
  { intros l I. apply cuts_in in I as (F & T). destruct l as [|(f, n) l]; [discriminate T|]. inversion F as [|? ? (E & P) _]; subst. cbn in E, P. subst f. destruct n; [lia|eauto]. }
  apply NoDup_app.
  - apply Finite.Injective_map_NoDup; [intros a b E; congruence|exact IN].
  - apply Finite.Injective_map_NoDup_in; [|exact IN]. intros a b Ia Ib E. destruct (Hd a Ia) as (n & t & ->), (Hd b Ib) as (n' & t' & ->). cbn in E. congruence.
  - intros l I J. apply in_map_iff in I as (t & <- & _), J as (u & E & J). destruct (Hd u J) as (n & v & ->). discriminate E.
Qed.

(** With [S k] bytes left there are at least [2 ^ k] observations. *)
Theorem obs_many k : exists es, length es = 2 ^ k /\ NoDup (map obs es) /\ forall e, In e es -> Legal e /\ rd e = [] /\ wend (wr e) = S k.
Proof.
  exists (map (fun l => Ex (mk 0 l) []) (cuts k)). destruct (cuts_count k) as (CL & CN). split; [rewrite length_map; exact CL|].
  assert (J : forall l, In l (cuts k) -> obs (Ex (mk 0 l) []) = ((false, false), l)).
  { intros l I. apply cuts_in in I as (F & _). unfold obs, joint. cbn [rd wr map fold_left]. rewrite (proj1 (proj2 (mk_lens l 0 F))). reflexivity. }
  split.
  - rewrite map_map. apply Finite.Injective_map_NoDup_in; [|exact CN]. intros a b Ia Ib E. rewrite (J a Ia), (J b Ib) in E. congruence.
  - intros e I. apply in_map_iff in I as (l & <- & I). apply cuts_in in I as (F & T). destruct (mk_lens l 0 F) as (W & _ & T'). split; [|split; [reflexivity|unfold wend; cbn [wr]; rewrite T', T; reflexivity]].
    split; [exact W|]. split; [exact I|]. intros ? ? ? [].
Qed.

(** With at most [b] bytes left they are a list. *)
Definition begin1 (l : rest) : rest := match l with [] => [] | (_, n) :: l => (false, n) :: l end.
Definition rests (b : nat) : list rest := [] :: flat_map (fun k => cuts k ++ map begin1 (cuts k)) (List.seq 0 b).
Lemma rests_all b l : Wf l -> total l <= b -> In l (rests b).
Proof.
  intros W L. destruct l as [|(f, n) l]; [left; reflexivity|right]. destruct W as (P & F). cbn in L.
  assert (C : In ((true, n) :: l) (cuts (n + total l - 1))) by (apply cuts_in; split; [constructor; [split; [reflexivity|exact P]|exact F]|cbn; lia]).
  apply in_flat_map. exists (n + total l - 1). split; [apply in_seq; lia|]. apply in_app_iff. destruct f; [left; exact C|right]. apply in_map_iff. exists ((true, n) :: l). auto.
Qed.
Definition flags : list (bool * bool) := [(false, false); (false, true); (true, false); (true, true)].
Theorem states_all b s : Wf (snd s) -> total (snd s) <= b -> In s (list_prod flags (rests b)).
Proof.
  destruct s as ((vc, ve), l). intros W L. apply in_prod; [|apply rests_all; assumption]. destruct vc, ve; cbn; tauto.
Qed.

(** *** Bounded backlog: a finite search decides *)
Lemma last_next {A} (p : list A) : forall t s, last (t :: p) s = last p t.
Proof. induction p as [|x p IH]; intros t s; [reflexivity|]. change (last (t :: x :: p) s) with (last (x :: p) s). rewrite !IH. reflexivity. Qed.

Section Search.
  Variables (S : Type) (eq_dec : forall x y : S, {x = y} + {x <> y}) (next : S -> list S) (all : list S) (bad : S -> bool).
  Hypothesis closed : forall s, In s all -> forall t, In t (next s) -> In t all.
  Fixpoint path (s : S) (p : list S) : Prop := match p with [] => True | t :: p => In t (next s) /\ path t p end.
  Fixpoint within (n : nat) (s : S) : bool := bad s || match n with 0 => false | Datatypes.S n => existsb (within n) (next s) end.

  Lemma within_ok n : forall s, within n s = true <-> exists p, path s p /\ length p <= n /\ bad (last p s) = true.
  Proof.
    induction n as [|n IH]; intros s; cbn [within]; rewrite orb_true_iff.
    - split; [intros [B|B]; [exists []; repeat split; auto|discriminate]|]. intros ([|t p] & _ & L & B); [auto|cbn in L; lia].
    - rewrite existsb_exists. split.
      + intros [B|(t & I & B)]; [exists []; repeat split; auto; cbn; lia|]. apply IH in B as (p & P & L & B). exists (t :: p). split; [split; assumption|]. split; [cbn; lia|]. rewrite last_next. exact B.
      + intros ([|t p] & P & L & B); [auto|right]. destruct P as (I & P). exists t. split; [exact I|]. apply IH. exists p. split; [exact P|]. split; [cbn in L; lia|]. rewrite last_next in B. exact B.
  Qed.

  Lemma path_cut s p : path s p -> forall x, In x (s :: p) -> exists q, path x q /\ last q x = last p s /\ incl q p /\ (NoDup (s :: p) -> NoDup (x :: q)).
  Proof.
    revert s. induction p as [|t p IH]; intros s P x I.
    - destruct I as [<-|[]]. exists []. repeat split; auto. apply incl_refl.
    - destruct (eq_dec s x) as [->|N]; [exists (t :: p); repeat split; try apply P; auto; apply incl_refl|]. destruct I as [E|I]; [congruence|]. destruct P as (_ & P).
      destruct (IH t P x I) as (q & A & B & C & D). exists q. split; [exact A|]. split; [rewrite last_next; exact B|]. split; [apply incl_tl, C|]. intros H. inversion H. auto.
  Qed.
  Lemma path_short p : forall s, path s p -> exists q, path s q /\ last q s = last p s /\ NoDup (s :: q).
  Proof.
    induction p as [|t p IH]; intros s P; [exists []; repeat split; repeat constructor; intros []|]. destruct P as (I & P).
    destruct (IH t P) as (q & A & B & C). destruct (in_dec eq_dec s (t :: q)) as [J|J].
    - destruct (path_cut t q A s J) as (u & A' & B' & _ & D). exists u. split; [exact A'|]. split; [rewrite last_next; congruence|exact (D C)].
    - exists (t :: q). split; [split; assumption|]. split; [rewrite !last_next; exact B|constructor; assumption].
  Qed.
  Lemma path_in p : forall s, In s all -> path s p -> incl (s :: p) all.
  Proof.
    induction p as [|t p IH]; intros s I P; [intros x [<-|[]]; exact I|]. destruct P as (J & P). intros x [<-|K]; [exact I|]. exact (IH t (closed s I t J) P x K).
  Qed.
  Theorem search_ok s : In s all -> (within (length all) s = true <-> exists p, path s p /\ bad (last p s) = true).
  Proof.
    intros I. rewrite within_ok. split; [intros (p & P & _ & B); eauto|]. intros (p & P & B). destruct (path_short p s P) as (q & A & E & N).
    exists q. split; [exact A|]. split; [|rewrite E; exact B]. pose proof (NoDup_incl_length N (path_in q s I A)) as L. cbn in L. lia.
  Qed.
End Search.

(** Two components with finite control, and at most [b] bytes in between.
    [tr q]: what can happen in [q]. *)
Section Bounded.
  Variables (Q : Type) (q_dec : forall x y : Q, {x = y} + {x <> y}) (qs : list Q) (tr : Q -> list (ev * Q)) (b : nat).
  Hypothesis (qs_all : forall q, In q qs).

  Fixpoint okb (t : nat) (xs : list ev) : Prop := match xs with [] => True | x :: xs => (ok1 t x /\ aft t x <= b) /\ okb (aft t x) xs end.
  Inductive goes : Q -> list ev -> Q -> Prop :=
  | goes_nil q : goes q [] q
  | goes_cons q x q1 xs q2 : In (x, q1) (tr q) -> goes q1 xs q2 -> goes q (x :: xs) q2.

  Definition ok1b (t : nat) (x : ev) : bool :=
    match x with Rd m c => (0 <? m) && (m <=? c) && (c <=? t) | Wr n => 0 <? n end && (aft t x <=? b).
  Lemma ok1b_ok t x : ok1b t x = true <-> ok1 t x /\ aft t x <= b.
  Proof. unfold ok1b. rewrite andb_true_iff, Nat.leb_le. destruct x; cbn [ok1 aft]; rewrite ?andb_true_iff, ?Nat.leb_le, ?Nat.ltb_lt; tauto. Qed.

  Definition st : Type := Q * jst.
  Definition st_dec (x y : st) : {x = y} + {x <> y}.
  Proof. destruct x as (q, s), y as (q', s'). destruct (q_dec q q') as [->|N]; [|right; congruence]. assert (D : {s = s'} + {s <> s'}) by repeat decide equality. destruct D as [->|N]; [left; reflexivity|right; congruence]. Defined.
  Definition nexts (x : st) : list st := map (fun y => (snd y, stepv (snd x) (fst y))) (filter (fun y => ok1b (total (snd (snd x))) (fst y)) (tr (fst x))).
  Definition sts : list st := filter (fun x => match snd (snd x) with [] => true | (_, n) :: l => (0 <? n) && forallb (fun y => fst y && (0 <? snd y)) l end && (total (snd (snd x)) <=? b))
    (list_prod qs (list_prod flags (rests b))).

  Lemma sts_in x : In x sts <-> Wf (snd (snd x)) /\ total (snd (snd x)) <= b.
  Proof.
    unfold sts. rewrite filter_In, andb_true_iff, Nat.leb_le. assert (F : (match snd (snd x) with [] => true | (_, n) :: l => (0 <? n) && forallb (fun y => fst y && (0 <? snd y)) l end = true) <-> Wf (snd (snd x))).
    { destruct (snd (snd x)) as [|(f, n) l]; [cbn; tauto|]. rewrite andb_true_iff, Nat.ltb_lt, forallb_forall. unfold Wf, Fresh. rewrite Forall_forall.
      split; intros (P & H); (split; [exact P|]); intros y I; specialize (H y I); [apply andb_true_iff in H as (A & B); apply Nat.ltb_lt in B; auto|]. destruct H as (A & B). rewrite A. apply Nat.ltb_lt in B. rewrite B. reflexivity. }
    rewrite F. split; [tauto|]. intros (W & L). split; [|auto]. destruct x as (q, s). apply in_prod; [apply qs_all|apply states_all; assumption].
  Qed.
  Lemma sts_closed x : In x sts -> forall y, In y (nexts x) -> In y sts.
  Proof.
    rewrite sts_in. intros (W & _) y I. apply in_map_iff in I as ((e, q) & <- & I). apply filter_In in I as (_ & K). cbn [fst snd] in *. apply ok1b_ok in K as (K & L).
    destruct (wf_step _ e W K) as (A & B). apply sts_in. cbn [snd]. rewrite B. auto.
  Qed.

  Lemma goes_path xs : forall q s q', goes q xs q' -> okb (total (snd s)) xs -> Wf (snd s) -> exists p, path st nexts (q, s) p /\ last p (q, s) = (q', runv s xs).
  Proof.
    induction xs as [|x xs IH]; intros q s q' G K W; inversion G as [|? ? q1 ? ? I G']; subst; [exists []; split; [exact Logic.I|reflexivity]|]. destruct K as (K & Ks).
    destruct (wf_step s x W (proj1 K)) as (A & B). rewrite <- B in Ks. destruct (IH q1 _ q' G' Ks A) as (p & P & E). exists ((q1, stepv s x) :: p).
    split; [split; [|exact P]|rewrite last_next; exact E]. apply in_map_iff. exists (x, q1). split; [reflexivity|]. apply filter_In. split; [exact I|]. apply ok1b_ok, K.
  Qed.
  Lemma path_goes p : forall q s, path st nexts (q, s) p -> Wf (snd s) -> exists xs, goes q xs (fst (last p (q, s))) /\ okb (total (snd s)) xs /\ snd (last p (q, s)) = runv s xs.
  Proof.
    induction p as [|(q1, s1) p IH]; intros q s P W; [exists []; split; [constructor|split; [exact Logic.I|reflexivity]]|]. destruct P as (I & P).
    apply in_map_iff in I as ((x, q2) & E & I). cbn [fst snd] in E. injection E as -> <-. apply filter_In in I as (I & K). cbn [fst snd] in I, K. apply ok1b_ok in K.
    destruct (wf_step s x W (proj1 K)) as (A & B). destruct (IH q1 _ P A) as (xs & G & Ks & E). exists (x :: xs). rewrite last_next.
    split; [econstructor; eassumption|]. split; [split; [exact K|rewrite <- B; exact Ks]|exact E].
  Qed.
  Lemma okb_ok xs : forall t, okb t xs -> ok t xs.
  Proof. induction xs as [|x xs IH]; intros t K; [exact I|]. split; [apply K|apply IH, K]. Qed.

  Definition Runs (q : Q) (e : exec) : Prop := exists xs q', goes q xs q' /\ okb 0 xs /\ e = grows (Ex [] []) xs.
  (** A Boolean on the states, for a target that the flags give. *)
  Theorem bounded_decides (T : exec -> Prop) (f : bool * bool -> bool) : (forall e, Legal e -> (T e <-> f (fst (joint e)) = true)) ->
    forall q, {Can T (Runs q)} + {~ Can T (Runs q)}.
  Proof.
    intros HT q. set (s0 := ((false, false), []) : jst). set (bad := fun x : st => f (fst (snd x))). assert (Lz : Legal (Ex [] [])) by legal.
    assert (E : within st nexts bad (length sts) (q, s0) = true <-> Can T (Runs q)).
    { rewrite (search_ok st st_dec nexts sts bad sts_closed) by (apply sts_in; split; [exact I|cbn; lia]). split.
      - intros (p & P & B). destruct (path_goes p q s0 P I) as (xs & G & K & R). exists (grows (Ex [] []) xs). split; [exists xs; eauto|].
        destruct (grows_joint xs _ Lz (okb_ok _ _ K)) as (M & J). apply (HT _ M). rewrite J. unfold bad in B. rewrite R in B. exact B.
      - intros (e & (xs & q' & G & K & ->) & B). destruct (goes_path xs q s0 q' G K I) as (p & P & R). exists p. split; [exact P|].
        destruct (grows_joint xs _ Lz (okb_ok _ _ K)) as (M & J). apply (HT _ M) in B. rewrite J in B. exact (eq_trans (f_equal bad R) B). }
    destruct (within st nexts bad (length sts) (q, s0)); [left; apply E; reflexivity|right; intros C; apply E in C; discriminate].
  Defined.
  Corollary bounded_targets q : ({Can QCross (Runs q)} + {~ Can QCross (Runs q)}) * ({Can QEnd (Runs q)} + {~ Can QEnd (Runs q)}).
  Proof.
    split; [apply (bounded_decides QCross fst)|apply (bounded_decides QEnd snd)]; intros e L; rewrite (flags_spec e L); [rewrite <- qcrossb_spec|rewrite <- qendb_spec]; reflexivity.
  Qed.

  (** The system itself, with no bound on what is enabled. *)
  Definition RunsAll (q : Q) (e : exec) : Prop := exists xs q', goes q xs q' /\ ok 0 xs /\ e = grows (Ex [] []) xs.
  (** The bound is a fact about it, not a restriction. *)
  Definition Fits_b (q : Q) : Prop := forall xs q', goes q xs q' -> ok 0 xs -> okb 0 xs.
  Theorem runs_all q : Fits_b q -> forall e, Runs q e <-> RunsAll q e.
  Proof.
    intros F e. split; intros (xs & q' & G & K & E); exists xs, q'; (split; [exact G|]); (split; [|exact E]); [exact (okb_ok _ _ K)|exact (F xs q' G K)].
  Qed.

  (** One more event is enabled and passes the bound. *)
  Definition spill1 (t : nat) (x : ev) : bool :=
    match x with Rd m c => (0 <? m) && (m <=? c) && (c <=? t) | Wr n => 0 <? n end && negb (aft t x <=? b).
  Lemma spill1_ok t x : spill1 t x = true <-> ok1 t x /\ ~ aft t x <= b.
  Proof. unfold spill1. rewrite andb_true_iff, negb_true_iff, Nat.leb_gt, <- Nat.nle_gt. destruct x; cbn [ok1 aft]; rewrite ?andb_true_iff, ?Nat.leb_le, ?Nat.ltb_lt; tauto. Qed.
  Lemma total_run xs : forall s, Wf (snd s) -> ok (total (snd s)) xs -> Wf (snd (runv s xs)).
  Proof. induction xs as [|x xs IH]; intros s W K; [exact W|]. destruct K as (K & Ks). destruct (wf_step s x W K) as (A & B). apply IH; [exact A|rewrite B; exact Ks]. Qed.
  Lemma goes_app xs : forall q q1, goes q xs q1 -> forall x q2, In (x, q2) (tr q1) -> goes q (xs ++ [x]) q2.
  Proof. induction xs as [|y xs IH]; intros q q1 G x q2 I; inversion G; subst; [econstructor; [exact I|constructor]|]. cbn. econstructor; [eassumption|]. eapply IH; eassumption. Qed.
  Lemma ok_app xs x : forall s, Wf (snd s) -> (ok (total (snd s)) (xs ++ [x]) <-> ok (total (snd s)) xs /\ ok1 (total (snd (runv s xs))) x).
  Proof.
    induction xs as [|y xs IH]; intros s W; [cbn; tauto|]. cbn [app ok]. split.
    - intros (K & Ks). destruct (wf_step s y W K) as (A & B). rewrite <- B in *. apply (IH _ A) in Ks. tauto.
    - intros ((K & Ks) & L). destruct (wf_step s y W K) as (A & B). split; [exact K|]. rewrite <- B in *. apply (IH _ A). tauto.
  Qed.
  Lemma okb_app xs x : forall s, Wf (snd s) -> okb (total (snd s)) (xs ++ [x]) -> ok1 (total (snd (runv s xs))) x /\ aft (total (snd (runv s xs))) x <= b.
  Proof.
    induction xs as [|y xs IH]; intros s W K; [exact (proj1 K)|]. destruct K as (K & Ks). destruct (wf_step s y W (proj1 K)) as (A & B). rewrite <- B in Ks. exact (IH _ A Ks).
  Qed.
  Lemma first_spill xs : forall s q q', goes q xs q' -> Wf (snd s) -> ok (total (snd s)) xs ->
    okb (total (snd s)) xs \/ exists ys q1 x q2, goes q ys q1 /\ okb (total (snd s)) ys /\ In (x, q2) (tr q1) /\ spill1 (total (snd (runv s ys))) x = true.
  Proof.
    induction xs as [|x xs IH]; intros s q q' G W K; [left; exact I|]. inversion G as [|? ? q1 ? ? J G']; subst. destruct K as (K & Ks). destruct (wf_step s x W K) as (A & B).
    destruct (le_lt_dec (aft (total (snd s)) x) b) as [L|L].
    - rewrite <- B in Ks. destruct (IH _ q1 q' G' A Ks) as [Z|(ys & q2 & y & q3 & Gy & Ky & Jy & Sy)].
      + left. split; [split; [exact K|exact L]|]. rewrite <- B. exact Z.
      + right. exists (x :: ys), q2, y, q3. split; [econstructor; eassumption|]. split; [split; [split; [exact K|exact L]|rewrite <- B; exact Ky]|]. split; [exact Jy|exact Sy].
    - right. exists [], q, x, q1. split; [constructor|]. split; [exact I|]. split; [exact J|]. apply spill1_ok. split; [exact K|cbn [runv fold_left]; lia].
  Qed.

  (** Whether the bound holds of the system is itself decided. *)
  Theorem fits_decides q : {Fits_b q} + {exists xs q', goes q xs q' /\ ok 0 xs /\ ~ okb 0 xs}.
  Proof.
    set (s0 := ((false, false), []) : jst). set (bad := fun x : st => existsb (fun y => spill1 (total (snd (snd x))) (fst y)) (tr (fst x))).
    assert (E := search_ok st st_dec nexts sts bad sts_closed (q, s0) (proj2 (sts_in (q, s0)) (conj I (Nat.le_0_l b)))).
    destruct (within st nexts bad (length sts) (q, s0)) eqn:B.
    - right. destruct (proj1 E eq_refl) as (p & P & X). destruct (path_goes p q s0 P I) as (xs & G & K & R). unfold bad in X. apply existsb_exists in X as ((x, q2) & J & X). cbn [fst] in X.
      rewrite R in X. exists (xs ++ [x]), q2. split; [exact (goes_app xs q _ G x q2 J)|]. apply spill1_ok in X as (X1 & X2). split; [apply (ok_app xs x s0 I); split; [exact (okb_ok _ _ K)|exact X1]|].
      intros Z. apply X2. exact (proj2 (okb_app xs x s0 I Z)).
    - left. intros xs q' G K. destruct (first_spill xs s0 q q' G I K) as [Z|(ys & q1 & x & q2 & Gy & Ky & J & X)]; [exact Z|exfalso].
      assert (Y : false = true); [|discriminate Y]. apply E. destruct (goes_path ys q s0 q1 Gy Ky I) as (p & P & R). exists p. split; [exact P|]. refine (eq_trans (f_equal bad R) _). apply existsb_exists. exists (x, q2). auto.
  Defined.
End Bounded.

(** ** LR33, LR34, LR38: when an abstract system raises no false alarm *)
Section Exact.
  Variables (T O K : Type) (W : T -> Prop) (alpha : T -> O) (op : K -> T -> T) (G : K -> T -> Prop).
  Hypothesis closed_op : forall k x, W x -> G k x -> W (op k x).

  Definition cpost (k : K) (U : T -> Prop) (y : T) : Prop := exists x, U x /\ G k x /\ y = op k x.
  (** Best abstract transformer: abstract, one step, concretise. *)
  Definition apost (k : K) (S : O -> Prop) (o : O) : Prop := exists x, W x /\ G k x /\ S (alpha x) /\ o = alpha (op k x).
  Definition cposts (ks : list K) (U : T -> Prop) : T -> Prop := fold_left (fun U k => cpost k U) ks U.
  Definition aposts (ks : list K) (S : O -> Prop) : O -> Prop := fold_left (fun S k => apost k S) ks S.
  (** Local completeness of step [k] on [U]. *)
  Definition LocalAt (k : K) (U : T -> Prop) : Prop := forall o, apost k (image alpha U) o -> image alpha (cpost k U) o.

  Lemma cpost_in k U : (forall x, U x -> W x) -> forall x, cpost k U x -> W x.
  Proof. intros H x (y & Uy & Gy & ->). apply closed_op; auto. Qed.
  Lemma apost_ext k S S' : (forall o, S o -> S' o) -> forall o, apost k S o -> apost k S' o.
  Proof. intros H o (x & Wx & Gx & Sx & ->). exists x. auto. Qed.
  Theorem apost_sound k U : (forall x, U x -> W x) -> forall o, image alpha (cpost k U) o -> apost k (image alpha U) o.
  Proof. intros H o (y & (x & Ux & Gx & ->) & <-). exists x. split; [auto|]. split; [exact Gx|]. split; [exists x; auto|reflexivity]. Qed.

  (** Exact on every set exactly when the observation tells whether the
      step is enabled, and where it goes. *)
  Theorem local_iff k : (forall U : T -> Prop, (forall x, U x -> W x) -> LocalAt k U) <->
    forall x y, W x -> W y -> alpha x = alpha y -> G k x -> G k y /\ alpha (op k x) = alpha (op k y).
  Proof.
    split.
    - intros H x y Wx Wy E Gx. destruct (H (eq y) ltac:(intros z <-; exact Wy) (alpha (op k x))) as (z & (u & <- & Gy & ->) & F); [|auto].
      exists x. split; [exact Wx|]. split; [exact Gx|]. split; [exists y; auto|reflexivity].
    - intros H U HU o (x & Wx & Gx & (y & Uy & E) & ->). destruct (H x y Wx (HU y Uy) (eq_sym E) Gx) as (Gy & F).
      exists (op k y). split; [exists y; auto|]. symmetry. exact F.
  Qed.

  Theorem chain_exact ks : forall (U : T -> Prop) (S : O -> Prop), (forall x, U x -> W x) -> (forall o, S o <-> image alpha U o) ->
    (forall ks1 k ks2, ks = ks1 ++ k :: ks2 -> LocalAt k (cposts ks1 U)) -> forall o, aposts ks S o <-> image alpha (cposts ks U) o.
  Proof.
    induction ks as [|k ks IH]; intros U S HU HS L; [exact HS|]. cbn [aposts cposts fold_left]. apply IH.
    - exact (cpost_in k U HU).
    - intros o. split.
      + intros A. apply (L [] k ks eq_refl). exact (apost_ext k _ _ (fun o => proj1 (HS o)) o A).
      + intros A. apply (apost_ext k (image alpha U)); [intros o'; apply HS|]. exact (apost_sound k U HU o A).
    - intros ks1 k' ks2 E. apply (L (k :: ks1) k' ks2). rewrite E. reflexivity.
  Qed.

  Variables (U : T -> Prop) (Q : T -> Prop) (QO : O -> Prop).
  Hypotheses (HU : forall x, U x -> W x) (HQ : forall x, W x -> (Q x <-> QO (alpha x))).
  Definition CReach (x : T) : Prop := exists ks, cposts ks U x.
  Definition AReach (o : O) : Prop := exists ks, aposts ks (image alpha U) o.
  Lemma creach_in x : CReach x -> W x.
  Proof. intros (ks & H). revert x H. assert (G0 : forall ks V, (forall x, V x -> W x) -> forall x, cposts ks V x -> W x); [|exact (G0 ks U HU)].
    clear - closed_op. induction ks as [|k ks IH]; intros V HV; [exact HV|]. exact (IH _ (cpost_in k V HV)). Qed.

  (** Local completeness along the runs is enough for the answer. *)
  Theorem local_exact : (forall ks k, LocalAt k (cposts ks U)) -> BehEq T O alpha CReach AReach.
  Proof.
    intros L o. split.
    - intros (ks & A). apply (chain_exact ks U (image alpha U) HU (fun o => iff_refl _) (fun ks1 k _ _ => L ks1 k)) in A as (x & H & E). exists x. split; [exists ks; exact H|exact E].
    - intros (x & (ks & H) & E). exists ks. apply (chain_exact ks U (image alpha U) HU (fun o => iff_refl _) (fun ks1 k _ _ => L ks1 k)). exists x. auto.
  Qed.
  Corollary local_propeq : (forall ks k, LocalAt k (cposts ks U)) -> PropEq T O Q QO CReach AReach.
  Proof. intros L. exact (beheq_propeq T O W alpha Q QO HQ CReach creach_in AReach (local_exact L)). Qed.
  (** So a false alarm comes from a step that is not locally complete. *)
  Corollary alarm_blame : ~ Grounded T O Q QO CReach AReach -> ~ forall ks k, LocalAt k (cposts ks U).
  Proof. intros N L. apply N, (propeq_iff T O Q QO CReach AReach), local_propeq, L. Qed.

  (** "No violation" needs none of this. *)
  Theorem sound_enough (S : O -> Prop) : (forall x, U x -> S (alpha x)) -> (forall k o, apost k S o -> S o) -> ~ Can QO S -> ~ Can Q CReach.
  Proof.
    intros I C N (x & (ks & H) & Qx). apply N. exists (alpha x). split; [|apply HQ; [apply creach_in; exists ks; exact H|exact Qx]].
    revert x H Qx. assert (G0 : forall ks V, (forall x, V x -> W x) -> (forall x, V x -> S (alpha x)) -> forall x, cposts ks V x -> S (alpha x)); [|intros x H _; exact (G0 ks U HU I x H)].
    clear - C closed_op. induction ks as [|k ks IH]; intros V HV HS; [exact HS|]. apply (IH _ (cpost_in k V HV)). intros x (y & Vy & Gy & ->).
    apply (C k). exists y. auto.
  Qed.
End Exact.

(** *** On HTTP: [obs] raises none, the two answers alone do *)
Definition enabled (x : ev) (e : exec) : Prop := ok1 (left_of e) x.
Theorem obs_local x U : (forall e, U e -> Legal e) -> LocalAt exec jst ev Legal obs (fun x e => grow e x) enabled x U.
Proof.
  revert U. apply local_iff. intros e e' L L' E K. pose proof (proj1 (proj1 (obs_exact e e' L L') E)) as T.
  split; [unfold enabled in *; rewrite <- T; exact K|exact (obs_continues e e' x L L' K E)].
Qed.
Lemma grow_legal x e : Legal e -> enabled x e -> Legal (grow e x).
Proof. intros L K. exact (proj1 (grow_joint e x L K)). Qed.
Lemma obs_flags e : fst (obs e) = fst (joint e).
Proof. unfold obs. destruct (joint e) as ((vc, ve), l). reflexivity. Qed.
Theorem obs_no_alarm (U : exec -> Prop) : (forall e, U e -> Legal e) ->
  let C := CReach exec ev (fun x e => grow e x) enabled U in let A := AReach exec jst ev Legal obs (fun x e => grow e x) enabled U in
  PropEq exec jst QCross (fun o => fst (fst o) = true) C A /\ PropEq exec jst QEnd (fun o => snd (fst o) = true) C A.
Proof.
  intros HU C A. assert (L : forall ks k, LocalAt exec jst ev Legal obs (fun x e => grow e x) enabled k (cposts exec ev (fun x e => grow e x) enabled ks U)).
  { intros ks k. apply obs_local. intros e H. apply (creach_in exec ev Legal (fun x e => grow e x) enabled grow_legal U HU). exists ks. exact H. }
  split; apply (local_propeq exec jst ev Legal obs (fun x e => grow e x) enabled grow_legal U); auto; intros e Le; rewrite obs_flags, (flags_spec e Le); cbn [fst snd];
    symmetry; [apply qcrossb_spec|apply qendb_spec].
Qed.

Theorem answers_alarm : let al := fun e => fst (joint e) in
  let C := cpost exec ev (fun x e => grow e x) enabled (Rd 2 2) (eq ea) in
  let A := apost exec (bool * bool) ev Legal al (fun x e => grow e x) enabled (Rd 2 2) (image al (eq ea)) in
  ~ Can QCross C /\ Can (fun o => fst o = true) A /\ ~ Grounded exec (bool * bool) QCross (fun o => fst o = true) C A.
Proof.
  cbn zeta. destruct answers_not_ext as (La & Lb & _ & Ma & Mb & Na & Yb).
  assert (N : ~ Can QCross (cpost exec ev (fun x e => grow e x) enabled (Rd 2 2) (eq ea))) by (intros (e & (x & <- & _ & ->) & H); exact (Na H)).
  assert (Y : Can (fun o : bool * bool => fst o = true) (apost exec (bool * bool) ev Legal (fun e => fst (joint e)) (fun x e => grow e x) enabled (Rd 2 2) (image (fun e => fst (joint e)) (eq ea)))).
  { exists (fst (joint (grow eb (Rd 2 2)))). split; [|reflexivity]. exists eb. split; [exact Lb|]. split; [cbv; lia|]. split; [exists ea; auto|reflexivity]. }
  split; [exact N|]. split; [exact Y|]. intros H. exact (N (H Y)).
Qed.

(** The answer can be right with a step that is not locally complete. *)
Theorem grounded_not_local : let al := fun e => fst (joint e) in let op := fun x e => grow e x in let U := fun e => e = ea \/ e = Ex [(0, 1); (1, 3)] [(0, 1, 2); (2, 3, 3)] in
  PropEq exec (bool * bool) QCross (fun o => fst o = true) (CReach exec ev op enabled U) (AReach exec (bool * bool) ev Legal al op enabled U) /\
  ~ LocalAt exec (bool * bool) ev Legal al op enabled (Rd 2 2) U.
Proof.
  cbn zeta. set (v := Ex [(0, 1); (1, 3)] [(0, 1, 2); (2, 3, 3)]). split.
  - assert (Qv : QCross v) by (rewrite <- qcrossb_spec; reflexivity).
    split; intros _; [exists (true, false)|exists v]; (split; [|first [reflexivity|exact Qv]]); exists []; [exists v; split; [right; reflexivity|reflexivity]|right; reflexivity].
  - intros H. destruct answers_not_ext as (La & Lb & _ & Ma & Mb & Na & Yb). destruct (H (fst (joint (grow eb (Rd 2 2))))) as (y & (x & [-> | ->] & K & ->) & E).
    + exists eb. split; [exact Lb|]. split; [cbv; lia|]. split; [exists ea; split; [left; reflexivity|reflexivity]|reflexivity].
    + discriminate E.
    + cbv in K. lia.
Qed.

(** With the control of one system: the state is kept beside [obs]. *)
Theorem control_no_alarm (Q : Type) (tr : Q -> list (ev * Q)) (U : Q * exec -> Prop) : (forall p, U p -> Legal (snd p)) ->
  let op := fun (k : ev * Q) (p : Q * exec) => (snd k, grow (snd p) (fst k)) in
  let G := fun (k : ev * Q) (p : Q * exec) => In k (tr (fst p)) /\ enabled (fst k) (snd p) in
  let al := fun p : Q * exec => (fst p, obs (snd p)) in let W := fun p : Q * exec => Legal (snd p) in
  let C := CReach (Q * exec) (ev * Q) op G U in let A := AReach (Q * exec) (Q * jst) (ev * Q) W al op G U in
  PropEq _ _ (fun p => QCross (snd p)) (fun o => fst (fst (snd o)) = true) C A /\ PropEq _ _ (fun p => QEnd (snd p)) (fun o => snd (fst (snd o)) = true) C A.
Proof.
  intros HU op G al W C A. assert (Cl : forall k p, W p -> G k p -> W (op k p)) by (intros k p L (_ & K); exact (grow_legal (fst k) (snd p) L K)).
  assert (L : forall ks k, LocalAt (Q * exec) (Q * jst) (ev * Q) W al op G k (cposts (Q * exec) (ev * Q) op G ks U)).
  { intros ks k. assert (Lk := proj2 (local_iff (Q * exec) (Q * jst) (ev * Q) W al op G k)). apply Lk.
    - intros (q, e) (q', e') Le Le' E (J & K). unfold al in E. cbn [fst snd] in *. injection E as <- E. pose proof (proj1 (proj1 (obs_exact e e' Le Le') E)) as T.
      split; [split; [exact J|exact (eq_ind _ (fun t => ok1 t (fst k)) K _ T)]|]. unfold al, op. cbn [fst snd]. f_equal. exact (obs_continues e e' (fst k) Le Le' K E).
    - intros p H. apply (creach_in (Q * exec) (ev * Q) W op G Cl U HU). exists ks. exact H. }
  split; apply (local_propeq (Q * exec) (Q * jst) (ev * Q) W al op G Cl U); auto; intros (q, e) Le; unfold al; cbn [fst snd]; rewrite obs_flags, (flags_spec e Le); cbn [fst snd];
    symmetry; [apply qcrossb_spec|apply qendb_spec].
Qed.

(** *** The first three parts of the joint proposition, on this domain *)
(** docs/research-goals.md: the observation decides each target, the
    abstract verdict is the standard, and one procedure decides the systems
    of a class.  The fourth, explaining past cases, is not mathematical. *)
Definition sdsafe (o : jst) : bool := negb (fst (fst o)) && negb (snd (fst o)).
Theorem sd_adequate : ObsSufficient exec jst Legal obs QCross /\ ObsSufficient exec jst Legal obs QEnd /\
  forall e, Legal e -> (~ QCross e /\ ~ QEnd e <-> sdsafe (obs e) = true).
Proof.
  split; [exists (fun o => fst (fst o) = true); intros e L; rewrite obs_flags, (flags_spec e L); symmetry; apply qcrossb_spec|].
  split; [exists (fun o => snd (fst o) = true); intros e L; rewrite obs_flags, (flags_spec e L); symmetry; apply qendb_spec|].
  intros e L. unfold sdsafe. rewrite obs_flags, (flags_spec e L), andb_true_iff, !negb_true_iff, <- qcrossb_spec, <- qendb_spec, !not_true_iff_false. reflexivity.
Qed.
Theorem sd_decides (Q : Type) (q_dec : forall x y : Q, {x = y} + {x <> y}) (qs : list Q) (tr : Q -> list (ev * Q)) (b : nat) : (forall q, In q qs) ->
  forall q, {forall e, Runs Q tr b q e -> sdsafe (obs e) = true} + {exists e, Runs Q tr b q e /\ sdsafe (obs e) = false}.
Proof.
  intros A q. destruct (bounded_decides Q q_dec qs tr b A (fun e => sdsafe (obs e) = false) (fun v => negb (negb (fst v) && negb (snd v)))) with (q := q) as [C|N].
  - intros e _. unfold sdsafe. rewrite obs_flags, negb_true_iff. reflexivity.
  - right. exact C.
  - left. intros e R. destruct (sdsafe (obs e)) eqn:E; [reflexivity|]. destruct N. exists e. auto.
Defined.
(** For the system itself, once the bound is known to hold of it. *)
Corollary sd_decides_all (Q : Type) (q_dec : forall x y : Q, {x = y} + {x <> y}) (qs : list Q) (tr : Q -> list (ev * Q)) (b : nat) : (forall q, In q qs) ->
  forall q, Fits_b Q tr b q -> {forall e, RunsAll Q tr q e -> sdsafe (obs e) = true} + {exists e, RunsAll Q tr q e /\ sdsafe (obs e) = false}.
Proof.
  intros A q F. destruct (sd_decides Q q_dec qs tr b A q) as [S|N]; [left|right].
  - intros e R. apply S, (runs_all Q tr b q F), R.
  - destruct N as (e & R & E). exists e. split; [apply (runs_all Q tr b q F), R|exact E].
Defined.

(** *** Two systems of the class: a type of control states that is a list *)
Inductive ctl := C0 | C1 | C2 | C3 | C4.
Definition ctl_dec (x y : ctl) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition ctls : list ctl := [C0; C1; C2; C3; C4].
Lemma ctls_all q : In q ctls.
Proof. destruct q; cbn; tauto. Qed.
(** Two messages of one byte are written; they are read one by one. *)
Definition tr_good (q : ctl) : list (ev * ctl) := match q with C0 => [(Wr 1, C1)] | C1 => [(Wr 1, C2)] | C2 => [(Rd 1 1, C3)] | C3 => [(Rd 1 1, C4)] | C4 => [] end.
(** Or, by another choice, as one. *)
Definition tr_bad (q : ctl) : list (ev * ctl) := match q with C2 => [(Rd 1 1, C3); (Rd 2 2, C4)] | _ => tr_good q end.
Definition is_left {A B : Prop} (d : {A} + {B}) : bool := if d then true else false.

Lemma good_fits : Fits_b ctl tr_good 2 C0 /\ Fits_b ctl tr_bad 2 C0.
Proof.
  split; [pose (d := fits_decides ctl ctl_dec ctls tr_good 2 ctls_all C0)|pose (d := fits_decides ctl ctl_dec ctls tr_bad 2 ctls_all C0)];
    assert (E : is_left d = true) by (vm_compute; reflexivity); destruct d as [F|F]; [exact F|discriminate E|exact F|discriminate E].
Qed.
(** The decision, computed, on one safe system and one that is not. *)
Theorem sd_decides_safe : is_left (sd_decides ctl ctl_dec ctls tr_good 2 ctls_all C0) = true /\ (exists e, RunsAll ctl tr_good C0 e /\ rd e <> []) /\
  forall e, RunsAll ctl tr_good C0 e -> sdsafe (obs e) = true.
Proof.
  assert (E : is_left (sd_decides ctl ctl_dec ctls tr_good 2 ctls_all C0) = true) by (vm_compute; reflexivity). split; [exact E|]. split.
  - exists (grows (Ex [] []) [Wr 1; Wr 1; Rd 1 1]). split; [|discriminate]. exists [Wr 1; Wr 1; Rd 1 1], C3. split; [repeat (econstructor; [left; reflexivity|]); constructor|]. split; [cbn; lia|reflexivity].
  - intros e R. destruct (sd_decides ctl ctl_dec ctls tr_good 2 ctls_all C0) as [S|N]; [|discriminate E]. apply S, (runs_all ctl tr_good 2 C0 (proj1 good_fits)), R.
Qed.
Theorem sd_decides_unsafe : is_left (sd_decides ctl ctl_dec ctls tr_bad 2 ctls_all C0) = false /\ exists e, RunsAll ctl tr_bad C0 e /\ sdsafe (obs e) = false.
Proof.
  assert (E : is_left (sd_decides ctl ctl_dec ctls tr_bad 2 ctls_all C0) = false) by (vm_compute; reflexivity). split; [exact E|].
  destruct (sd_decides ctl ctl_dec ctls tr_bad 2 ctls_all C0) as [S|(e & R & N)]; [discriminate E|]. exists e. split; [apply (runs_all ctl tr_bad 2 C0 (proj2 good_fits)), R|exact N].
Qed.
(** With a bound that the system passes, the answer is not about it. *)
Theorem bound_hides : (forall e, Runs ctl tr_bad 1 C0 e -> sdsafe (obs e) = true) /\ (exists e, RunsAll ctl tr_bad C0 e /\ sdsafe (obs e) = false) /\ ~ Fits_b ctl tr_bad 1 C0.
Proof.
  assert (A : forall e, Runs ctl tr_bad 1 C0 e -> sdsafe (obs e) = true).
  { assert (E : is_left (sd_decides ctl ctl_dec ctls tr_bad 1 ctls_all C0) = true) by (vm_compute; reflexivity).
    destruct (sd_decides ctl ctl_dec ctls tr_bad 1 ctls_all C0) as [S|N]; [exact S|discriminate E]. }
  destruct sd_decides_unsafe as (_ & e & R & N). split; [exact A|]. split; [exists e; auto|]. intros F.
  apply (runs_all ctl tr_bad 1 C0 F) in R. rewrite (A e R) in N. discriminate N.
Qed.

(** ** LR35: one-way guarantees need an order, not a partition *)
Definition leb2 (a b : bool * bool) : Prop := (fst a = true -> fst b = true) /\ (snd a = true -> snd b = true).
(** [s'] violates whenever [s] does. *)
Definition dom (s s' : jst) : Prop := total (snd s) = total (snd s') /\ forall xs, ok (total (snd s)) xs -> leb2 (fst (runv s xs)) (fst (runv s' xs)).
Theorem dom_both s s' : dom s s' /\ dom s' s <-> simv s s'.
Proof.
  unfold dom, simv, leb2. split.
  - intros ((T & A) & (_ & B)). split; [exact T|]. intros xs K. specialize (A xs K). rewrite <- T in B. specialize (B xs K).
    destruct (fst (runv s xs)) as ([|], [|]), (fst (runv s' xs)) as ([|], [|]); cbn in *; intuition congruence.
  - intros (T & H). split; (split; [congruence|]); intros xs K; [rewrite (H xs K)|rewrite <- T in K; rewrite (H xs K)]; tauto.
Qed.
Lemma const_v xs : forall l, fst (runv ((true, true), l) xs) = (true, true).
Proof. induction xs as [|[m c|n] xs IH]; intros l; [reflexivity|exact (IH _)|exact (IH _)]. Qed.
Theorem dom_top s : dom s ((true, true), lump (total (snd s))).
Proof. split; [symmetry; apply total_lump|]. intros xs _. rewrite const_v. split; reflexivity. Qed.
Theorem dom_strict : exists s s', Wf (snd s) /\ Wf (snd s') /\ dom s s' /\ ~ dom s' s.
Proof.
  exists ((false, false), [(true, 1)]), ((true, true), [(false, 1)]). split; [repeat split; constructor|]. split; [repeat split; constructor|].
  split; [exact (dom_top ((false, false), [(true, 1)]))|]. intros (_ & H). destruct (H [] I) as (A & _). discriminate (A eq_refl).
Qed.

(** ** Two targets: together at one execution, apart at the system *)
Theorem targets_apart s s' : simv s s' <-> total (snd s) = total (snd s') /\
  (forall xs, ok (total (snd s)) xs -> fst (fst (runv s xs)) = fst (fst (runv s' xs))) /\ (forall xs, ok (total (snd s)) xs -> snd (fst (runv s xs)) = snd (fst (runv s' xs))).
Proof.
  split; [intros (T & H); repeat split; auto; intros xs K; rewrite (H xs K); reflexivity|]. intros (T & A & B). split; [exact T|]. intros xs K.
  specialize (A xs K). specialize (B xs K). destruct (fst (runv s xs)), (fst (runv s' xs)). cbn in *. congruence.
Qed.
Definition x_cross : exec := Ex [(0, 1); (1, 3)] [(0, 1, 2); (2, 3, 3)].
Definition x_end : exec := Ex [(0, 2)] [(0, 1, 1)].
Definition x_both : exec := Ex [(0, 1); (1, 2)] [(0, 2, 2)].
Theorem both_not_from_each : let U := fun e => e = x_cross \/ e = x_end in let V := eq x_both in
  (forall e, U e \/ V e -> Legal e) /\ Can QCross U /\ Can QEnd U /\ Can QCross V /\ Can QEnd V /\
  ~ Can (fun e => QCross e /\ QEnd e) U /\ Can (fun e => QCross e /\ QEnd e) V.
Proof.
  cbn zeta. split; [intros e [[-> | ->]|<-]; legal|].
  assert (A : QCross x_cross /\ ~ QEnd x_cross /\ ~ QCross x_end /\ QEnd x_end /\ QCross x_both /\ QEnd x_both)
    by (rewrite <- !qcrossb_spec, <- !qendb_spec; vm_compute; repeat split; congruence).
  destruct A as (A1 & A2 & A3 & A4 & A5 & A6). repeat split; [exists x_cross; auto|exists x_end; auto|exists x_both; auto|exists x_both; auto| |exists x_both; auto].
  intros (e & [-> | ->] & X & Y); auto.
Qed.

(** ** Contracts: the writers and the readers of a language bound each other *)
Section Maximal.
  Variables (M : bytes -> Prop) (mb : bytes -> bool).
  Hypotheses (mb_ok : forall x, mb x = true <-> M x) (L : Lang M) (CM : Code M).
  (** Serves [M], and takes [m0] bytes of anything else. *)
  Definition stray (m0 : nat) : rdesc := fun s => match whole mb s with Some x => Some x | None => if m0 <=? length s then Some (m0, m0, false) else None end.

  Lemma whole_some s n c k : whole mb s = Some (n, c, k) -> c = n /\ k = false /\ M (firstn n s) /\ exists ts, Forall M ts /\ concat ts = skipn n s.
  Proof.
    unfold whole. destruct (least _ _ _) as [n'|] eqn:E; [|discriminate]. intros H. injection H as <- <- <-. apply least_some in E as (_ & B & _).
    apply andb_true_iff in B as (A & B). repeat split; [apply mb_ok, A|]. apply (split_ok M mb mb_ok L) in B; [exact B|rewrite length_skipn; lia].
  Qed.
  Lemma stray_ok m0 : 0 < m0 -> Valid (stray m0) /\ Tight (stray m0) /\ Reads M (stray m0).
  Proof.
    intros P. destruct (whole_valid mb) as (V & T). repeat split.
    - unfold stray in H. destruct (whole mb s) as [((n, d), j)|] eqn:E; [injection H as -> -> ->; apply (V _ _ _ _ E)|]. destruct (m0 <=? length s); [injection H as <- <- <-; exact P|discriminate].
    - unfold stray in H. destruct (whole mb s) as [((n, d), j)|] eqn:E; [injection H as -> -> ->; apply (V _ _ _ _ E)|]. destruct (m0 <=? length s); [injection H as <- <- <-; lia|discriminate].
    - unfold stray in H. destruct (whole mb s) as [((n, d), j)|] eqn:E; [injection H as -> -> ->; apply (V _ _ _ _ E)|]. destruct (Nat.leb_spec m0 (length s)); [injection H as <- <- <-; assumption|discriminate].
    - intros s m c k E K. unfold stray in E. destruct (whole mb s) as [((n, d), j)|] eqn:H; [injection E as -> -> ->; exact (T _ _ _ _ H K)|]. destruct (m0 <=? length s); [congruence|discriminate].
    - intros x ts Mx F. unfold stray. destruct (whole_serves M mb mb_ok L CM x ts Mx F) as (c & k & ->). reflexivity.
  Qed.

  Lemma stray_walk w : WOk w -> forallb mb w = false -> 2 <= length (concat w) -> exists m0, 0 < m0 /\ walk (stray m0) w = true.
  Proof.
    induction w as [|x t IH]; intros O F Len; [discriminate|]. inversion O as [|? ? Ox Ot]; subst. assert (Lx : 0 < length x) by (destruct x; [congruence|cbn; lia]).
    destruct (whole mb (concat (x :: t))) as [((n, c), k)|] eqn:E.
    - pose proof (whole_some _ _ _ _ E) as (-> & -> & Mn & ts & Fs & Es). destruct (Nat.eqb_spec n (length x)) as [->|N].
      + cbn [concat] in Mn, Es. rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in Mn. rewrite skipn_app, skipn_all, Nat.sub_diag in Es. cbn [app skipn] in Es.
        cbn [forallb] in F. rewrite (proj2 (mb_ok x) Mn) in F. cbn [andb] in F.
        assert (Go : forall m0, walk (stray m0) t = true -> walk (stray m0) (x :: t) = true).
        { intros m0 H. cbn [walk]. unfold stray at 1. rewrite E, Nat.eqb_refl, H. reflexivity. }
        destruct (le_lt_dec 2 (length (concat t))) as [G|G]; [destruct (IH Ot F G) as (m0 & P & H); exists m0; auto|exfalso].
        destruct t as [|y t]; [discriminate F|]. inversion Ot as [|? ? Oy Ot']; subst. cbn [concat] in G. rewrite length_app in G. assert (Ly : 0 < length y) by (destruct y; [congruence|cbn; lia]).
        destruct t as [|z t]; [|inversion Ot' as [|? ? Oz _]; subst; cbn [concat] in G; rewrite length_app in G; destruct z; [congruence|cbn in G; lia]].
        cbn [concat] in Es, G. rewrite app_nil_r in Es. destruct ts as [|u ts]; [destruct y; [congruence|discriminate Es]|]. inversion_clear Fs as [|? ? Mu Fs'].
        assert (Lu : 0 < length u) by (pose proof (L u Mu); destruct u; [congruence|cbn; lia]).
        assert (Lc : length u + length (concat ts) = length y) by (rewrite <- length_app; exact (f_equal (@length byte) Es)).
        destruct (concat ts) as [|b r] eqn:Et; [|cbn in Lc, G; lia]. cbn [concat] in Es. rewrite Et, app_nil_r in Es. subst y. cbn [forallb] in F. rewrite (proj2 (mb_ok u) Mu) in F. discriminate F.
      + exists 1. split; [lia|]. cbn [walk]. unfold stray at 1. rewrite E. replace (n =? length x) with false by (symmetry; apply Nat.eqb_neq; exact N). reflexivity.
    - set (m0 := if length x =? 1 then 2 else 1). assert (P : 0 < m0 <= 2 /\ m0 <> length x) by (unfold m0; destruct (Nat.eqb_spec (length x) 1); lia).
      exists m0. split; [lia|]. cbn [walk]. unfold stray at 1. rewrite E. replace (m0 <=? length (concat (x :: t))) with true by (symmetry; apply Nat.leb_le; lia).
      replace (m0 =? length x) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
  Qed.

  (** With [TDContract.contract_exact]: neither side can be enlarged. *)
  Theorem writes_maximal w : WOk w -> length (concat w) <> 1 -> (Writes M w <-> forall r, Valid r -> Tight r -> Reads M r -> Safe w r).
  Proof.
    intros O N. split; [intros W r V T R; exact (contract_sound M w r L V T W R)|]. intros H. destruct (forallb mb w) eqn:F.
    - apply Forall_forall. intros x I. apply mb_ok. rewrite forallb_forall in F. exact (F x I).
    - exfalso. assert (G : 2 <= length (concat w)).
      { destruct (concat w) as [|b [|b' u]] eqn:E; [|cbn in N; lia|cbn; lia]. destruct w as [|x w]; [discriminate F|]. inversion O; subst. destruct x; [congruence|discriminate E]. }
      destruct (stray_walk w O F G) as (m0 & P & X). destruct (stray_ok m0 P) as (V & T & R). apply (walk_safe w _ O V T) in H; auto. congruence.
  Qed.
End Maximal.

Theorem rfc_maximal w : WOk w -> length (concat w) <> 1 -> (Writes RfcMsg w <-> forall r, Valid r -> Tight r -> Reads RfcMsg r -> Safe w r).
Proof. exact (writes_maximal RfcMsg rfc_msgb rfc_dec rfc_lang (prefix_code RfcMsg rfc_prefix_free) w). Qed.

(** The bound on the length is needed: a single byte cannot be cut. *)
Theorem one_byte_free x r : length x = 1 -> Valid r -> Tight r -> Safe [x] r.
Proof.
  intros E V T. assert (O : WOk [x]) by (constructor; [intros ->; discriminate E|constructor]). apply (walk_safe _ r O V T). cbn [walk].
  destruct (r (concat [x])) as [((m, c), k)|] eqn:R; [|reflexivity]. destruct (V _ _ _ _ R) as (A & B & C). cbn [concat] in C. rewrite app_nil_r in C.
  replace m with (length x) by lia. rewrite Nat.eqb_refl, andb_false_r. reflexivity.
Qed.

(** ** CS-38: the tuple of a parting is in the record *)
Fixpoint parting (i : nat) (ws : list (nat * nat)) (rs : list (nat * nat * nat)) : option (nat * nat * nat) :=
  match ws, rs with
  | (a, b) :: ws, (s, m, _) :: rs => if m - s =? b - a then parting (S i) ws rs else Some (i, b - a, m - s)
  | _, _ => None
  end.
Lemma parting_go r : Valid r -> Tight r -> forall w f p i j n m, WOk w -> length (concat w) <= f ->
  (explain i r w = Parted j n m <-> parting i (wmsgs p w) (go f r p (concat w)) = Some (j, n, m)).
Proof.
  intros V T w. induction w as [|x t IH]; intros f p i j n m O Len; [split; discriminate|].
  inversion O as [|? ? Ox Ot]; subst. assert (Lx : 0 < length x) by (destruct x; [congruence|cbn; lia]).
  assert (Lc : length (concat (x :: t)) = length x + length (concat t)) by (cbn; apply length_app).
  destruct f as [|f]; [lia|]. cbn [explain wmsgs go]. destruct (r (concat (x :: t))) as [((m', c), k)|] eqn:E; [|split; discriminate]. cbn [parting].
  replace (p + m' - p) with m' by lia. replace (p + length x - p) with (length x) by lia. destruct (Nat.eqb_spec m' (length x)) as [->|N].
  - destruct k; [destruct t; split; discriminate|]. pose proof (T _ _ _ _ E eq_refl) as ->.
    replace (skipn (length x) (concat (x :: t))) with (concat t) by (cbn; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity). apply IH; [exact Ot|lia].
  - split; intros H; injection H as <- <- <-; reflexivity.
Qed.
Theorem parted_tuple w r j n m : WOk w -> Valid r -> Tight r -> (explain 0 r w = Parted j n m <-> parting 0 (wr (sys w r)) (rd (sys w r)) = Some (j, n, m)).
Proof. intros O V T. exact (parting_go r V T w _ 0 0 j n m O (le_n _)). Qed.
