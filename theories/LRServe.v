(** * LR-F01, LR-F03, LR-F04, LR11-LR19 (file LRServe): domains, service, delay

    The mechanised part of docs/lr-v2.md.  TD-alpha is used as it stands;
    every definition here is one of the literature review.

    - LR-F01.  A family of sets closed under intersection ([Moore]) against
      the sets saturated for an equivalence ([Sat]).  [shell]: the least
      Moore family with the given answers in it; [shell_char]: its members.
      [shell_part]: it lies inside the partition; [shell_not_part]: strictly,
      on three elements.  [union_shell]: closing under union as well gives
      the up-sets of the answers' preorder; [agree_iff]: these are the
      saturated sets exactly when the preorder is symmetric; [shell_agree]:
      when the shell itself is the partition.  [op_shell]: the same with
      operations, against [LRCorr.Nerode].
    - LR-F03, LR13, LR14.  [LRCorr.Serves] is the service of the first
      message.  [GoesOn]: no close while messages remain.  [Full]: every
      stream is read to its end.  [full_iff]: [Full] is the two together;
      [first_not_full]: the first service gives no more.
      [full_iff_code], [stream_full_iff_prefix]: both existence theorems of
      LRCorr hold for [Full].  [hfull_code]: state adds no language.
    - LR-F04, LR12, LR15.  [WDelay d]: delay counted in codewords;
      [BDelay n]: in bytes; [PDelay]: a bound for each sequence; [Persist]: a
      return that does not use the end of the input.  [CDelay]: a bound for
      each codeword.  [bdelay_wdelay], [wdelay_cdelay], [cdelay_pdelay],
      [pdelay_code]; none of the four can be turned round
      ([longs_no_byte_delay], [graded_delay], [staged_delay], [abb_no_delay]).
      [persist_prefix]: without the end of the input every delay is lost.
      [look_iff]: the bytes a serving reader needs for the declared end are
      the byte delay; [look_end_only]: not those for consuming or closing.
      [stream_online]: for finite languages, [Stream] and full service is
      the online decoder of ILOnline.
    - LR16.  [over_read]: the outcome of TD-alpha does not see consumption
      over the declared end; [full_record]: under [Tight] it does not need to.
    - LR17, LR18, LR-F07.  [hfull_reads]: a reader whose declared ends serve
      every stream in full satisfies [HReads].  This says nothing of where
      it gets to ([hfull_not_reached]); with [Valid] and [Tight] a read
      starts at every boundary ([hfull_record], [hfull_reached]).
    - LR19.  [conj_not_mixed]: the contracts of two languages do not give
      that of their union.
    - LR-F06.  [neg_dir], [neg_finite].

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Prefix.
From FvHttp Require Import ILCode ILOnline LRCorr.
From FvHttp Require Import MTSufficiency JDDomain JDProfile JCLocal JCComp TDContext TDJoint TDLayer TDContract TDAlpha TDAlphaDef.
Import ListNotations.

Local Lemma firstn_app_len (u v : bytes) : firstn (length u) (u ++ v) = u.
Proof. induction u as [|a u IH]; [destruct v; reflexivity|cbn; f_equal; exact IH]. Qed.
Local Lemma skipn_app_len (u v : bytes) : skipn (length u) (u ++ v) = v.
Proof. induction u as [|a u IH]; [reflexivity|exact IH]. Qed.

(** ** LR-F01: domains closed under intersection, and partitions *)
Section Domains.
  Variable T : Type.
  Definition fam : Type := (T -> Prop) -> Prop.

  Definition Ext (D : fam) : Prop := forall S S', (forall x, S x <-> S' x) -> D S -> D S'.
  Definition Moore (D : fam) : Prop := Ext D /\
    forall P : fam, (forall S, P S -> D S) -> D (fun x => forall S, P S -> S x).
  Definition Unions (D : fam) : Prop := forall P : fam, (forall S, P S -> D S) -> D (fun x => exists S, P S /\ S x).
  Definition Compl (D : fam) : Prop := forall S, D S -> D (fun x => ~ S x).

  Variables (J : Type) (Q : J -> T -> Prop).

  (** The least domain with the answers in it: the complete shell, for the
      constants [Q j], of the trivial domain. *)
  Definition shell : fam := fun S => forall D, Moore D -> (forall j, D (Q j)) -> D S.
  Definition ushell : fam := fun S => forall D, Moore D -> Unions D -> (forall j, D (Q j)) -> D S.

  Definition pre (x y : T) : Prop := forall j, Q j x -> Q j y.
  Definition same (x y : T) : Prop := forall j, Q j x <-> Q j y.
  Definition Sat : fam := fun S => forall x y, same x y -> S x -> S y.
  Definition Up : fam := fun S => forall x y, pre x y -> S x -> S y.

  Theorem shell_moore : Moore shell /\ forall j, shell (Q j).
  Proof.
    split; [split|].
    - intros S S' E H D M A. exact (proj1 M S S' E (H D M A)).
    - intros P H D M A. apply (proj2 M). intros S PS. exact (H S PS D M A).
    - intros j D _ A. exact (A j).
  Qed.

  Theorem shell_char S : shell S <-> forall x, S x <-> forall j, (forall y, S y -> Q j y) -> Q j x.
  Proof.
    split.
    - intros H. apply H.
      + split.
        * intros A B E K x. rewrite <- E, (K x). split; intros G j Hj; apply G; intros y; [rewrite E|rewrite <- E]; apply Hj.
        * intros P HP x. split.
          -- intros A j Hj. apply Hj. exact A.
          -- intros A S0 P0. apply (HP S0 P0). intros j Hj. apply A. intros y Hy. exact (Hj y (Hy S0 P0)).
      + intros j x. split; [intros A i Hi; exact (Hi x A)|intros A; apply (A j); auto].
    - intros H D M A. apply (proj1 M (fun x => forall S', (exists j, (forall y, S y -> Q j y) /\ S' = Q j) -> S' x)).
      + intros x. rewrite (H x). split; [intros K j Hj; apply (K (Q j)); eauto|intros K S' (j & Hj & ->); exact (K j Hj)].
      + apply (proj2 M). intros S' (j & _ & ->). exact (A j).
  Qed.

  Theorem sat_domain : Moore Sat /\ Unions Sat /\ Compl Sat /\ forall j, Sat (Q j).
  Proof.
    split; [split|split; [|split]].
    - intros S S' E H x y R A. apply E. apply E in A. exact (H x y R A).
    - intros P H x y R A S PS. exact (H S PS x y R (A S PS)).
    - intros P H x y R (S & PS & A). exists S. split; [exact PS|exact (H S PS x y R A)].
    - intros S H x y R A B. apply A. refine (H y x _ B). intros j. symmetry. apply R.
    - intros j x y R. apply R.
  Qed.

  Theorem shell_part S : shell S -> Sat S.
  Proof. intros H. exact (H Sat (proj1 sat_domain) (proj2 (proj2 (proj2 sat_domain)))). Qed.

  Lemma up_domain : Moore Up /\ Unions Up /\ forall j, Up (Q j).
  Proof.
    split; [split|split].
    - intros S S' E H x y R A. apply E. apply E in A. exact (H x y R A).
    - intros P H x y R A S PS. exact (H S PS x y R (A S PS)).
    - intros P H x y R (S & PS & A). exists S. split; [exact PS|exact (H S PS x y R A)].
    - intros j x y R. apply R.
  Qed.

  Theorem union_shell S : ushell S <-> Up S.
  Proof.
    split.
    - intros H. exact (H Up (proj1 up_domain) (proj1 (proj2 up_domain)) (proj2 (proj2 up_domain))).
    - intros U D M N A.
      apply (proj1 M (fun y => exists S', (exists x, S x /\ S' = pre x) /\ S' y)).
      + intros y. split.
        * intros (S' & (x & Sx & ->) & R). exact (U x y R Sx).
        * intros Sy. exists (pre y). split; [eauto|]. intros j. auto.
      + apply N. intros S' (x & _ & ->).
        apply (proj1 M (fun y => forall S', (exists j, Q j x /\ S' = Q j) -> S' y)).
        * intros y. split; [intros K j Hj; apply (K (Q j)); eauto|intros K S' (j & Hj & ->); exact (K j Hj)].
        * apply (proj2 M). intros S' (j & _ & ->). exact (A j).
  Qed.

  Theorem agree_iff : (forall S, Sat S <-> ushell S) <-> forall x y, pre x y -> pre y x.
  Proof.
    split.
    - intros H x y R. assert (K : Sat (same x)) by (intros u v E A j; rewrite (A j); apply E).
      pose proof (proj1 (union_shell _) (proj1 (H _) K) x y R (fun j => iff_refl _)) as X. intros j. apply X.
    - intros Sy S. rewrite union_shell. split; intros H x y R.
      + apply H. intros j. split; [apply R|apply (Sy x y R)].
      + apply H. intros j. apply R.
  Qed.

  Theorem shell_agree : (forall S, Sat S <-> shell S) <-> Unions shell /\ forall x y, pre x y -> pre y x.
  Proof.
    split.
    - intros H. split.
      + intros P K. apply H. apply (proj1 (proj2 sat_domain)). intros S PS. apply H, K, PS.
      + intros x y R. assert (K : Sat (same x)) by (intros u v E A j; rewrite (A j); apply E).
        apply H in K.
      pose proof (K Up (proj1 up_domain) (proj2 (proj2 up_domain)) x y R (fun j => iff_refl _)) as X. intros j. apply X.
    - intros (U & Sy) S. split; [|apply shell_part]. intros K.
      pose proof (proj1 (proj2 agree_iff Sy S) K) as X. apply X; [exact (proj1 shell_moore)|exact U|exact (proj2 shell_moore)].
  Qed.

  (** Answers closed under negation: a sufficient condition. *)
  Theorem compl_agree : (forall j, exists i, forall x, Q i x <-> ~ Q j x) -> (forall j x, ~ ~ Q j x -> Q j x) ->
    forall S, Sat S <-> ushell S.
  Proof.
    intros C D. apply agree_iff. intros x y R j Hj. apply D. intros N.
    destruct (C j) as (i & E). exact (proj1 (E y) (R i (proj2 (E x) N)) Hj).
  Qed.
End Domains.

(** The answers "in {0}" and "never", on three elements: {1, 2} is a block
    of the partition and not in the shell. *)
Inductive three := T0 | T1 | T2.
Definition zero_ans (b : bool) (x : three) : Prop := if b then x = T0 else False.

Theorem shell_not_part :
  let S := fun x => x <> T0 in
  Sat three bool zero_ans S /\ ~ shell three bool zero_ans S /\ ~ ushell three bool zero_ans S /\
  shell three bool zero_ans (fun x => x = T0) /\ shell three bool zero_ans (fun _ => False) /\ shell three bool zero_ans (fun _ => True) /\
  ~ Compl three (shell three bool zero_ans).
Proof.
  cbn zeta. assert (N : ~ ushell three bool zero_ans (fun x => x <> T0)).
  { intros H. apply union_shell in H. apply (H T1 T0); [|discriminate|reflexivity]. intros [|]; cbn; [discriminate|auto]. }
  assert (N' : ~ shell three bool zero_ans (fun x => x <> T0)) by (intros H; apply N; intros D M _; exact (H D M)).
  destruct (shell_moore three bool zero_ans) as (_ & A).
  split; [|split; [exact N'|split; [exact N|split; [exact (A true)|split; [exact (A false)|split]]]]].
  - intros x y R Hx ->. apply Hx. exact (proj2 (R true) eq_refl).
  - apply shell_char. intros x. split; [|auto]. intros _ j H. specialize (H T1 I). destruct j; [discriminate H|exact H].
  - intros C. exact (N' (C _ (A true))).
Qed.

(** With operations: closing the answers under them first. *)
Section Operations.
  Variables (T K J : Type) (op : K -> T -> T) (Q : J -> T -> Prop).
  Definition PreClosed (D : fam T) : Prop := forall k S, D S -> D (fun x => S (op k x)).
  Definition words (p : list K * J) (x : T) : Prop := Q (snd p) (ops T K op (fst p) x).

  Theorem op_shell :
    PreClosed (shell T _ words) /\ (forall j, shell T _ words (Q j)) /\
    (forall D, Moore T D -> PreClosed D -> (forall j, D (Q j)) -> forall S, shell T _ words S -> D S) /\
    (forall x y, same T _ words x y <-> Nerode T K op J Q x y).
  Proof.
    destruct (shell_moore T _ words) as (_ & A). split; [|split; [|split]].
    - intros k S H D M B. apply (H (fun S' => D (fun x => S' (op k x)))).
      + split.
        * intros U V E. apply (proj1 M). intros x. apply E.
        * intros P HP. apply (proj1 M (fun x => forall S', (exists S0, P S0 /\ S' = fun z => S0 (op k z)) -> S' x)).
          -- intros x. split; [intros G S0 P0; apply (G (fun z => S0 (op k z))); eauto|intros G S' (S0 & P0 & ->); exact (G S0 P0)].
          -- apply (proj2 M). intros S' (S0 & P0 & ->). exact (HP S0 P0).
      + intros (ks, j). exact (B (k :: ks, j)).
    - intros j. exact (A ([], j)).
    - intros D M C B S H. apply (H D M). intros (ks, j). unfold words. cbn [fst snd].
      induction ks as [|k ks IH]; [exact (B j)|]. exact (C k _ IH).
    - intros x y. split; [intros H ks j; exact (H (ks, j))|intros H (ks, j); exact (H ks j)].
  Qed.
End Operations.

(** ** LR-F03, LR13: layers of service *)
Definition GoesOn (M : bytes -> Prop) (r : rdesc) : Prop :=
  forall x ts m c k, M x -> Forall M ts -> ts <> [] -> r (concat (x :: ts)) = Some (m, c, k) -> k = false.
Definition Full (M : bytes -> Prop) (r : rdesc) : Prop := forall w, Forall M w -> explain 0 r w = Finished.

Lemma explain_fin r w : forall i j, explain i r w = Finished -> explain j r w = Finished.
Proof.
  induction w as [|x t IH]; intros i j H; [reflexivity|]. cbn [explain] in *.
  destruct (r (concat (x :: t))) as [((m, c), k)|]; [|discriminate]. destruct (m =? length x); [|discriminate].
  destruct k; [destruct t; [reflexivity|discriminate]|exact (IH _ _ H)].
Qed.

Theorem full_iff M r : Full M r <-> Serves M r /\ GoesOn M r.
Proof.
  split.
  - intros H. split.
    + intros x ts Mx Mt. specialize (H (x :: ts) (Forall_cons _ Mx Mt)). cbn [explain] in H.
      destruct (r (concat (x :: ts))) as [((m, c), k)|]; [|discriminate]. destruct (m =? length x) eqn:E; [|discriminate].
      apply Nat.eqb_eq in E. subst. eauto.
    + intros x ts m c k Mx Mt N E. specialize (H (x :: ts) (Forall_cons _ Mx Mt)). cbn [explain] in H. rewrite E in H.
      destruct (m =? length x); [|discriminate]. destruct k; [|reflexivity]. destruct ts; [congruence|discriminate].
  - intros (S & G) w. induction w as [|x t IH]; intros F; [reflexivity|]. inversion_clear F as [|? ? Mx Mt].
    destruct (S x t Mx Mt) as (c & k & E). cbn [explain]. rewrite E, Nat.eqb_refl.
    destruct t as [|y t]; [destruct k; reflexivity|]. rewrite (G x (y :: t) _ _ _ Mx Mt ltac:(discriminate) E).
    apply (explain_fin r (y :: t) 0), IH, Mt.
Qed.

(** The same reader, closing after its first message. *)
Definition shut (r : rdesc) : rdesc := fun s => match r s with Some (m, c, _) => Some (m, c, true) | None => None end.

Theorem first_not_full M r x : Valid r -> Serves M r -> M x ->
  Valid (shut r) /\ Tight (shut r) /\ Serves M (shut r) /\ explain 0 (shut r) [x; x] = Closed 1 /\ ~ Full M (shut r).
Proof.
  intros V S Mx. assert (S' : forall y ts, M y -> Forall M ts -> exists c, shut r (concat (y :: ts)) = Some (length y, c, true)).
  { intros y ts My Mt. destruct (S y ts My Mt) as (c & k & E). exists c. unfold shut. rewrite E. reflexivity. }
  assert (E : explain 0 (shut r) [x; x] = Closed 1).
  { destruct (S' x [x] Mx (Forall_cons _ Mx (Forall_nil _))) as (c & E). cbn [explain]. rewrite E, Nat.eqb_refl. reflexivity. }
  split; [|split; [|split; [|split; [exact E|]]]].
  - intros s m c k H. unfold shut in H. destruct (r s) as [((m', c'), k')|] eqn:R; [|discriminate]. injection H as <- <- _. exact (V _ _ _ _ R).
  - intros s m c k H K. unfold shut in H. destruct (r s) as [((m', c'), k')|]; congruence.
  - intros y ts My Mt. destruct (S' y ts My Mt) as (c & H). eauto.
  - intros F. rewrite (F [x; x]) in E by auto. discriminate.
Qed.

(** Not closing early is met by a reader that refuses everything. *)
Theorem goes_not_first M x : M x -> GoesOn M silent /\ ~ Serves M silent.
Proof.
  intros Mx. split; [intros ? ? ? ? ? _ _ _ E; discriminate E|]. intros S. destruct (S x [] Mx (Forall_nil _)) as (c & k & E). discriminate E.
Qed.

(** ** LR14: the existence theorems, for full service *)
(** From a reader of first messages, one of whole streams. *)
Definition reopen (r : rdesc) : rdesc := fun s => match r s with Some (m, _, _) => Some (m, m, false) | None => None end.

Theorem reopen_full M r : Valid r -> Serves M r -> Valid (reopen r) /\ Tight (reopen r) /\ Full M (reopen r).
Proof.
  intros V S. split; [|split].
  - intros s m c k H. unfold reopen in H. destruct (r s) as [((m', c'), k')|] eqn:R; [|discriminate]. injection H as <- <- _.
    destruct (V _ _ _ _ R). lia.
  - intros s m c k H _. unfold reopen in H. destruct (r s) as [((m', c'), k')|]; congruence.
  - apply full_iff. split.
    + intros x ts Mx Mt. destruct (S x ts Mx Mt) as (c & k & E). unfold reopen. rewrite E. eauto.
    + intros x ts m c k _ _ _ H. unfold reopen in H. destruct (r _) as [((m', c'), k')|]; congruence.
Qed.

Section Exist.
  Variables (M : bytes -> Prop) (mb : bytes -> bool).
  Hypothesis (mb_ok : forall x, mb x = true <-> M x) (L : Lang M).

  Theorem full_iff_code : (exists r, Valid r /\ Tight r /\ Full M r) <-> Code M.
  Proof.
    split.
    - intros (r & _ & _ & F). apply full_iff in F. exact (serves_code M r (proj1 F)).
    - intros C. apply (serves_iff_code M mb mb_ok L) in C. destruct C as (r & V & _ & S). exists (reopen r). exact (reopen_full M r V S).
  Qed.

  Lemma front_full : BPrefixFree M -> Full M (front mb).
  Proof.
    intros P. apply full_iff. split; [exact (front_serves M mb mb_ok L P)|].
    intros x ts m c k _ _ _ E. unfold front in E. destruct (least _ _ _); congruence.
  Qed.

  Theorem stream_full_iff_prefix : (exists r, Stream r /\ Full M r) <-> BPrefixFree M.
  Proof.
    split.
    - intros (r & S & F). apply full_iff in F. exact (stream_prefix M r S (proj1 F)).
    - intros P. exists (front mb). split; [exact (front_stream mb)|exact (front_full P)].
  Qed.
End Exist.

(** Readers with state. *)
Definition HFull (M : bytes -> Prop) (hr : hdesc) : Prop := forall w, Forall M w -> explain 0 (fix_input hr (concat w)) w = Finished.

Lemma explain_at r : forall w i x ts hs, w = hs ++ x :: ts -> explain i r w = Finished ->
  exists c k, r (concat (x :: ts)) = Some (length x, c, k) /\ (ts <> [] -> k = false).
Proof.
  induction w as [|y t IH]; intros i x ts hs E H; [destruct hs; discriminate E|]. cbn [explain] in H.
  destruct (r (concat (y :: t))) as [((m, c), k)|] eqn:R; [|discriminate]. destruct (m =? length y) eqn:B; [|discriminate].
  apply Nat.eqb_eq in B. destruct hs as [|h hs]; cbn [app] in E.
  - injection E as <- <-. subst m. exists c, k. split; [exact R|]. intros N. destruct k; [|reflexivity]. destruct t; [congruence|discriminate].
  - injection E as <- E. destruct k; [destruct t; [destruct hs; discriminate E|discriminate]|]. exact (IH _ x ts hs E H).
Qed.

Lemma hfull_at M hr hs x ts : HFull M hr -> Forall M hs -> M x -> Forall M ts ->
  exists c k, hr (concat hs) (concat (x :: ts)) = Some (length x, c, k) /\ (ts <> [] -> k = false).
Proof.
  intros F Fh Mx Ft. assert (W : Forall M (hs ++ x :: ts)) by (apply Forall_app; auto).
  destruct (explain_at _ _ _ x ts hs eq_refl (F _ W)) as (c & k & E & N). exists c, k. split; [|exact N].
  rewrite concat_app in E. unfold fix_input in E. rewrite firstn_concat in E. exact E.
Qed.

(** LR17, LR18: where every stream is served by the declared ends, the demand
    holds at every history. *)
Theorem hfull_reads M hr : HFull M hr -> HReads M hr.
Proof. intros F hs x ts Fh Mx Ft. destruct (hfull_at M hr hs x ts F Fh Mx Ft) as (c & k & -> & _). reflexivity. Qed.

Theorem hfull_code M hr : HFull M hr -> Code M.
Proof.
  intros F. apply (serves_code M (hr [])). intros x ts Mx Ft.
  destruct (hfull_at M hr [] x ts F (Forall_nil _) Mx Ft) as (c & k & E & _). exists c, k. exact E.
Qed.

(** ** LR-F04, LR12: delay *)
(** Delay in codewords, as in Capocelli and in Staiger: [x y u] in [x' M*],
    with [y] of [d] codewords, gives [x = x']. *)
Definition WDelay (M : bytes -> Prop) (d : nat) : Prop := forall x x' ys zs u, M x -> M x' -> Forall M ys -> Forall M zs ->
  length ys = d -> concat (x :: ys) ++ u = concat (x' :: zs) -> x = x'.
Definition BDelay (M : bytes -> Prop) (n : nat) : Prop := forall x x' ys zs, M x -> M x' -> Forall M ys -> Forall M zs ->
  n <= length (concat ys) -> firstn (length x + n) (concat (x :: ys)) = firstn (length x + n) (concat (x' :: zs)) -> x = x'.
(** A bound for each codeword (finite decoding delay, Staiger 1986). *)
Definition CDelay (M : bytes -> Prop) : Prop := forall x, M x -> exists d, forall x' ys zs u, M x' -> Forall M ys -> Forall M zs ->
  length ys = d -> concat (x :: ys) ++ u = concat (x' :: zs) -> x = x'.
(** A bound for each infinite sequence of codewords. *)
Definition PDelay (M : bytes -> Prop) : Prop := forall x (y : nat -> bytes), M x -> (forall i, M (y i)) ->
  exists d, forall x' zs u, M x' -> Forall M zs -> concat (x :: map y (List.seq 0 d)) ++ u = concat (x' :: zs) -> x = x'.

Theorem wdelay0 M : WDelay M 0 <-> BPrefixFree M.
Proof.
  split.
  - intros H x y s Mx My E. assert (x = y) as <-.
    { apply (H x y [] [] s); auto. cbn. rewrite !app_nil_r. exact E. }
    apply (app_inv_head x). rewrite app_nil_r. exact E.
  - intros P x x' ys zs u Mx Mx' _ _ _ E. cbn [concat] in E. rewrite <- app_assoc in E.
    exact (proj2 (first_prefix_free M) P x x' _ _ Mx Mx' E).
Qed.

Lemma concat_len (M : bytes -> Prop) ys : Lang M -> Forall M ys -> length ys <= length (concat ys).
Proof.
  intros L F. induction F as [|y ys My _ IH]; [auto|]. cbn [concat length]. rewrite length_app.
  destruct y; [destruct (L _ My eq_refl)|cbn [length]; lia].
Qed.

Theorem bdelay_wdelay M n : Lang M -> BDelay M n -> WDelay M n.
Proof.
  intros L H x x' ys zs u Mx Mx' Fy Fz Ly E. pose proof (concat_len M ys L Fy) as K.
  apply (H x x' ys zs); auto; [lia|]. rewrite <- E, firstn_app.
  replace (length x + n - length (concat (x :: ys))) with 0 by (cbn [concat]; rewrite length_app; lia).
  cbn [firstn]. symmetry. apply app_nil_r.
Qed.

Theorem wdelay_cdelay M d : WDelay M d -> CDelay M.
Proof. intros H x Mx. exists d. intros x' ys zs u. exact (H x x' ys zs u Mx). Qed.

Theorem cdelay_pdelay M : CDelay M -> PDelay M.
Proof.
  intros H0 x y Mx My. destruct (H0 x Mx) as (d & H). exists d. intros x' zs u Mx' Fz E. apply (H x' (map y (List.seq 0 d)) zs u); auto.
  - apply Forall_forall. intros z I. apply in_map_iff in I as (i & <- & _). apply My.
  - rewrite length_map. apply length_seq.
Qed.

Lemma seq_split (ys : list bytes) (x : bytes) : forall d, length ys <= d ->
  map (fun i => nth i ys x) (List.seq 0 d) = ys ++ repeat x (d - length ys).
Proof.
  induction ys as [|a ys IH]; intros d H.
  - rewrite Nat.sub_0_r. cbn [app length]. generalize 0 at 1. induction d as [|d IHd]; intros i; [reflexivity|]. cbn.
    f_equal; [destruct i; reflexivity|apply IHd; cbn; lia].
  - destruct d as [|d]; [cbn in H; lia|]. cbn [List.seq map nth app length]. f_equal.
    rewrite <- seq_shift, map_map. cbn [nth]. apply IH. cbn in H. lia.
Qed.

Theorem pdelay_code M : PDelay M -> Code M.
Proof.
  intros H x x' ts us Mx Mx' Ft Fu E.
  destruct (H x (fun i => nth i ts x) Mx) as (d & D).
  { intros i. destruct (lt_dec i (length ts)) as [I|I]; [exact (proj1 (Forall_forall M ts) Ft _ (nth_In _ _ I))|rewrite nth_overflow; [exact Mx|lia]]. }
  assert (R : forall k, Forall M (repeat x k)) by (intros k; apply Forall_forall; intros z I; apply repeat_spec in I; subst; exact Mx).
  destruct (le_lt_dec (length ts) d) as [Le|Lt].
  - apply (D x' (us ++ repeat x (d - length ts)) []); [exact Mx'|apply Forall_app; auto|].
    rewrite (seq_split ts x d Le), app_nil_r.
    transitivity (concat (x :: ts) ++ concat (repeat x (d - length ts))); [exact (concat_app (x :: ts) _)|].
    rewrite E. exact (eq_sym (concat_app (x' :: us) _)).
  - apply (D x' us (concat (skipn d ts))); auto. rewrite <- E.
    assert (Z : map (fun i => nth i ts x) (List.seq 0 d) = firstn d ts).
    { clear - Lt. revert d Lt. induction ts as [|a ts IH]; intros d Lt; [cbn in Lt; lia|]. destruct d as [|d]; [reflexivity|].
      cbn [List.seq map nth firstn]. f_equal. rewrite <- seq_shift, map_map. cbn [nth]. apply IH. cbn in Lt. lia. }
    rewrite Z. replace (concat (x :: ts)) with (concat (x :: firstn d ts ++ skipn d ts)) by (rewrite firstn_skipn; reflexivity).
    exact (eq_sym (concat_app (x :: firstn d ts) _)).
Qed.

(** {a, ab} has byte delay 1 and is not a prefix code. *)
Theorem two_delay : BDelay LRCorr.two 1 /\ ~ WDelay LRCorr.two 0.
Proof.
  split.
  - intros x x' ys zs Mx Mx' Fy Fz N E. destruct ys as [|y ys]; [cbn in N; lia|]. inversion_clear Fy as [|? ? My _].
    assert (Z : zs = [] \/ exists z zs', zs = (ax :: z) :: zs').
    { destruct zs as [|z zs]; [auto|right]. inversion_clear Fz as [|? ? [->| ->] _]; eauto. }
    destruct Mx as [->| ->], Mx' as [->| ->]; try reflexivity; exfalso;
      destruct My as [->| ->]; destruct Z as [->|(z & zs' & ->)]; cbn in E; discriminate E.
  - rewrite wdelay0. intros P. specialize (P [ax] [ax; dx] [dx] (or_introl eq_refl) (or_intror eq_refl) eq_refl). discriminate P.
Qed.

(** {a, ab, bb}: a code whose ambiguity can last for ever. *)
Definition abb (x : bytes) : Prop := x = [ax] \/ x = [ax; dx] \/ x = [dx; dx].
Fixpoint evenb (s : bytes) : bool := match s with b :: s => if Byte.eqb b dx then negb (evenb s) else true | [] => true end.

Lemma abb_even w : Forall abb w -> evenb (concat w) = true.
Proof. induction 1 as [|x w [->|[->| ->]] _ IH]; [reflexivity..|]. cbn. rewrite IH. reflexivity. Qed.

Theorem abb_code : Code abb.
Proof.
  intros x y ts us Mx My Ft Fu E. apply abb_even in Ft, Fu.
  destruct Mx as [->|[->| ->]], My as [->|[->| ->]]; try reflexivity; try discriminate E; exfalso; cbn in E;
    injection E as E; [rewrite E in Ft; cbn in Ft; rewrite Fu in Ft|rewrite <- E in Fu; cbn in Fu; rewrite Ft in Fu]; discriminate.
Qed.

Lemma abb_run d : concat ([ax] :: map (fun _ => [dx; dx]) (List.seq 0 d)) ++ [dx] = concat ([ax; dx] :: repeat [dx; dx] d).
Proof.
  cbn. f_equal. generalize 0. induction d as [|d IH]; intros i; [reflexivity|]. cbn. f_equal.
  rewrite (IH (S i)). reflexivity.
Qed.

Theorem abb_no_delay : ~ PDelay abb.
Proof.
  intros H. destruct (H [ax] (fun _ => [dx; dx]) (or_introl eq_refl) (fun _ => or_intror (or_intror eq_refl))) as (d & D).
  specialize (D [ax; dx] (repeat [dx; dx] d) [dx] (or_intror (or_introl eq_refl))). discriminate D; [|apply abb_run].
  apply Forall_forall. intros z I. apply repeat_spec in I. subst. right. right. reflexivity.
Qed.

(** One codeword settles it, no number of bytes does:
    {a} + {b^n one} + {a b^n CR}. *)
Definition longs (x : bytes) : Prop := x = [ax] \/ (exists n, x = repeat dx n ++ [one]) \/ (exists n, x = ax :: repeat dx n ++ [CR]).

Lemma run_eq (b c c' : byte) : c <> b -> c' <> b -> forall n n' s s', repeat b n ++ c :: s = repeat b n' ++ c' :: s' -> n = n' /\ c = c' /\ s = s'.
Proof.
  intros A B. induction n as [|n IH]; intros [|n'] s s' E; cbn in E; [injection E; auto|injection E as X _; congruence|injection E as X _; congruence|].
  injection E as E. destruct (IH _ _ _ E) as (-> & X). auto.
Qed.

Theorem longs_word_delay : WDelay longs 1.
Proof.
  assert (K : forall ys zs u n, Forall longs ys -> length ys = 1 -> concat ([ax] :: ys) ++ u = concat ((ax :: repeat dx n ++ [CR]) :: zs) -> False).
  { intros [|y [|? ?]] zs u n F Ly E; try discriminate Ly. inversion_clear F as [|? ? My _]. cbn [concat app] in E. injection E as E.
    rewrite app_nil_r, <- !app_assoc in E. destruct My as [->|[(k & ->)|(k & ->)]].
    - destruct n; discriminate E.
    - rewrite <- app_assoc in E. cbn [app] in E. apply run_eq in E as (_ & X & _); discriminate.
    - destruct n; discriminate E. }
  intros x x' ys zs u Mx Mx' Fy Fz Ly E.
  destruct Mx as [->|[(n & ->)|(n & ->)]], Mx' as [->|[(n' & ->)|(n' & ->)]]; try reflexivity.
  - destruct n'; discriminate E.
  - destruct (K ys zs u n' Fy Ly E).
  - destruct n; discriminate E.
  - cbn [concat] in E. rewrite <- !app_assoc in E. cbn [app] in E. apply run_eq in E as (-> & _); [reflexivity|discriminate|discriminate].
  - destruct n; discriminate E.
  - exfalso. cbn [concat app] in E. injection E as E. rewrite <- !app_assoc in E. destruct zs as [|z zs]; [destruct n; discriminate E|].
    inversion_clear Fz as [|? ? Mz _]. cbn [concat] in E. destruct Mz as [->|[(k & ->)|(k & ->)]].
    + destruct n; discriminate E.
    + rewrite <- app_assoc in E. cbn [app] in E. apply run_eq in E as (_ & X & _); discriminate.
    + destruct n; discriminate E.
  - destruct n'; discriminate E.
  - cbn [concat app] in E. injection E as E. rewrite <- !app_assoc in E. cbn [app] in E. apply run_eq in E as (-> & _); [reflexivity|discriminate|discriminate].
Qed.

Theorem longs_no_byte_delay n : ~ BDelay longs n.
Proof.
  intros H. specialize (H [ax] (ax :: repeat dx n ++ [CR]) [repeat dx n ++ [one]] []).
  enough (X : [ax] = ax :: repeat dx n ++ [CR]) by (destruct n; discriminate X). apply H.
  - left. reflexivity.
  - right. right. eauto.
  - constructor; [right; left; eauto|constructor].
  - constructor.
  - cbn [concat]. rewrite app_nil_r, length_app, repeat_length. lia.
  - cbn [concat length app Nat.add firstn]. f_equal. rewrite !app_nil_r, !firstn_app, repeat_length, Nat.sub_diag. reflexivity.
Qed.

(** No codeword starts with CR, and the one that starts with b is b. *)
Definition Slow (M : bytes -> Prop) : Prop := forall y, M y -> exists c s, y = c :: s /\ c <> CR /\ (c = dx -> s = []).

Lemma slow_run M n : Slow M -> forall ys u v, Forall M ys -> length ys = S n -> concat ys ++ u <> repeat dx n ++ CR :: v.
Proof.
  intros B. induction n as [|n IH]; intros [|y ys] u v F Ly E; try discriminate Ly; inversion_clear F as [|? ? My Fy];
    destruct (B y My) as (c & s & -> & N & D); cbn [concat repeat app] in E; injection E as -> E; [congruence|].
  rewrite (D eq_refl) in E. injection Ly as Ly. exact (IH ys u v Fy Ly E).
Qed.

(** {b} + {one^(n+1) LF} + {one^(n+1) LF b^n CR}: a bound for each codeword,
    none for all. *)
Definition num (n : nat) : bytes := repeat one (S n) ++ [LF].
Arguments num : simpl never.
Definition graded (x : bytes) : Prop := x = [dx] \/ (exists n, x = num n) \/ (exists n, x = num n ++ repeat dx n ++ [CR]).

Lemma num_eq n n' s s' : num n ++ s = num n' ++ s' -> n = n' /\ s = s'.
Proof.
  unfold num. rewrite <- !app_assoc. intros E. apply run_eq in E as (E & _ & X); [|discriminate|discriminate]. split; [lia|exact X].
Qed.

Lemma graded_slow : Slow graded.
Proof.
  intros y [->|[(n & ->)|(n & ->)]]; unfold num; cbn; do 2 eexists; (split; [reflexivity|split; [discriminate|]]); [reflexivity|discriminate|discriminate].
Qed.

Lemma cr_not_first M zs s : Slow M -> Forall M zs -> concat zs <> CR :: s.
Proof.
  intros B F E. destruct F as [|z zs Mz _]; [discriminate E|]. destruct (B z Mz) as (c & t & -> & N & _). injection E as E _. congruence.
Qed.

(** The converse reading: [b^n CR] is not the start of a sequence. *)
Lemma slow_run_seq M n s : Slow M -> forall zs, Forall M zs -> concat zs <> repeat dx n ++ CR :: s.
Proof.
  intros B. induction n as [|n IH]; intros zs F E; [exact (cr_not_first M zs s B F E)|].
  destruct F as [|z zs Mz F]; [discriminate E|]. destruct (B z Mz) as (c & t & -> & N & D).
  cbn [concat repeat app] in E. injection E as -> E. rewrite (D eq_refl) in E. exact (IH zs F E).
Qed.

Theorem graded_delay : CDelay graded /\ forall d, ~ WDelay graded d.
Proof.
  split.
  - intros x [->|[(n & ->)|(n & ->)]].
    + exists 0. intros x' ys zs u [->|[(k & ->)|(k & ->)]] _ _ _ E; [reflexivity|discriminate E|discriminate E].
    + exists (S n). intros x' ys zs u [->|[(k & ->)|(k & ->)]] Fy Fz Ly E; cbn [concat] in E; rewrite <- ?app_assoc in E; [discriminate E| |].
      * apply num_eq in E as (-> & _). reflexivity.
      * apply num_eq in E as (<- & E). destruct (slow_run graded n graded_slow ys u _ Fy Ly E).
    + exists 0. intros x' ys zs u [->|[(k & ->)|(k & ->)]] Fy Fz Ly E; cbn [concat] in E; rewrite <- ?app_assoc in E; [discriminate E| |].
      * apply num_eq in E as (-> & E). symmetry in E. destruct (slow_run_seq graded k _ graded_slow zs Fz E).
      * apply num_eq in E as (-> & _). reflexivity.
  - intros d H. specialize (H (num d) (num d ++ repeat dx d ++ [CR]) (repeat [dx] d) [] [CR]).
    assert (X : num d = num d ++ repeat dx d ++ [CR]).
    { apply H; [right; left; eauto|right; right; eauto| |constructor|apply repeat_length|].
      - apply Forall_forall. intros z I. apply repeat_spec in I. subst. left. reflexivity.
      - cbn [concat]. rewrite app_nil_r, <- app_assoc. do 2 f_equal. clear. induction d as [|d IH]; [reflexivity|]. cbn. f_equal. exact IH. }
    apply (f_equal (@length byte)) in X. rewrite !length_app in X. cbn in X. lia.
Qed.

(** {a, b} + {one^(n+1) LF} + {a one^(n+1) LF b^n CR}: a bound for each
    sequence, none for the codeword a. *)
Definition staged (x : bytes) : Prop := x = [ax] \/ x = [dx] \/ (exists n, x = num n) \/ (exists n, x = ax :: num n ++ repeat dx n ++ [CR]).

Lemma staged_slow : Slow staged.
Proof.
  intros y [->|[->|[(n & ->)|(n & ->)]]]; unfold num; cbn; do 2 eexists; (split; [reflexivity|split; [discriminate|]]);
    [reflexivity|reflexivity|discriminate|discriminate].
Qed.

(** [d] codewords after [a] settle it, once the first of them is known. *)
Lemma staged_ax y n ys zs u k : staged y -> (forall i, y = num i -> i = n) -> Forall staged ys -> length ys = S n ->
  concat ([ax] :: y :: ys) ++ u <> concat ((ax :: num k ++ repeat dx k ++ [CR]) :: zs).
Proof.
  intros My Hn Fy Ly E. cbn [concat app] in E. apply (f_equal (@tl byte)) in E. cbn [tl] in E. rewrite <- !app_assoc in E.
  destruct My as [->|[->|[(i & ->)|(i & ->)]]]; [discriminate E|discriminate E| |discriminate E].
  apply num_eq in E as (-> & E). rewrite (Hn k eq_refl) in E. exact (slow_run staged n staged_slow ys u _ Fy Ly E).
Qed.

Theorem staged_delay : PDelay staged /\ ~ CDelay staged.
Proof.
  split.
  - intros x y Mx My. destruct Mx as [->|[->|[(n & ->)|(n & ->)]]].
    + assert (N : exists n, forall i, y 0 = num i -> i = n).
      { destruct (My 0) as [->|[->|[(n & ->)|(n & ->)]]]; [exists 0; discriminate|exists 0; discriminate| |exists 0; discriminate].
        exists n. intros i E. rewrite <- (app_nil_r (num n)), <- (app_nil_r (num i)) in E. apply num_eq in E. symmetry. apply E. }
      destruct N as (n & N). exists (S (S n)). intros x' zs u [->|[->|[(k & ->)|(k & ->)]]] Fz E; [reflexivity|discriminate E|discriminate E|].
      exfalso. cbn [List.seq map] in E. refine (staged_ax (y 0) n (y 1 :: map y (List.seq 2 n)) zs u k (My 0) N _ _ E).
      * constructor; [apply My|]. apply Forall_forall. intros z I. apply in_map_iff in I as (i & <- & _). apply My.
      * cbn. rewrite length_map, length_seq. reflexivity.
    + exists 0. intros x' zs u [->|[->|[(k & ->)|(k & ->)]]] Fz E; [discriminate E|reflexivity|discriminate E|discriminate E].
    + exists 0. intros x' zs u [->|[->|[(k & ->)|(k & ->)]]] Fz E; [discriminate E|discriminate E| |discriminate E].
      cbn [concat List.seq map] in E. rewrite <- app_assoc in E. apply num_eq in E as (-> & _). reflexivity.
    + exists 0. intros x' zs u [->|[->|[(k & ->)|(k & ->)]]] Fz E; [|discriminate E|discriminate E|]; cbn [concat List.seq map app] in E;
        apply (f_equal (@tl byte)) in E; cbn [tl] in E; rewrite <- !app_assoc in E.
      * exfalso. destruct Fz as [|z zs Mz Fz]; [discriminate E|]. cbn [concat] in E.
        destruct Mz as [->|[->|[(k & ->)|(k & ->)]]]; [discriminate E|discriminate E| |discriminate E].
        apply num_eq in E as (-> & E). symmetry in E. exact (slow_run_seq staged k _ staged_slow zs Fz E).
      * apply num_eq in E as (-> & _). reflexivity.
  - intros H. destruct (H [ax] (or_introl eq_refl)) as (d & D).
    assert (R' : Forall staged (num d :: repeat [dx] d)) by (constructor; [right; right; left; eauto|apply Forall_forall; intros z I; apply repeat_spec in I; subst; right; left; reflexivity]).
    assert (C' : concat (repeat [dx] d) = repeat dx d) by (clear; induction d as [|d IH]; [reflexivity|cbn; f_equal; exact IH]).
    specialize (D (ax :: num d ++ repeat dx d ++ [CR]) (firstn d (num d :: repeat [dx] d)) [] (concat (skipn d (num d :: repeat [dx] d)) ++ [CR])).
    enough (X : [ax] = ax :: num d ++ repeat dx d ++ [CR]) by discriminate X. apply D.
    + right. right. right. eauto.
    + rewrite <- (firstn_skipn d (num d :: repeat [dx] d)) in R'. apply Forall_app in R'. apply R'.
    + constructor.
    + rewrite length_firstn. cbn. rewrite repeat_length. lia.
    + cbn [concat]. rewrite app_nil_r, <- app_assoc, (app_assoc (concat _) (concat _)), <- concat_app, firstn_skipn.
      cbn [concat app]. rewrite C', <- app_assoc. reflexivity.
Qed.

(** ** LR15: readers, the end of the input, and lookahead *)
(** What is returned on an input is returned on every longer one: the end
    of the input was not used.  Any finite lookahead is allowed. *)
Definition Persist (r : rdesc) : Prop := forall s t v, r s = Some v -> r (s ++ t) = Some v.

Theorem stream_persist r : Stream r -> Persist r.
Proof.
  intros (V & S) s t ((m, c), k) E. destruct (V _ _ _ _ E) as (_ & _ & L). destruct (S _ _ _ _ E) as (_ & X).
  apply X; [|rewrite length_app; lia]. rewrite firstn_app, (proj2 (Nat.sub_0_le c (length s)) L). apply app_nil_r.
Qed.

Theorem persist_prefix M r : Persist r -> Serves M r -> BPrefixFree M.
Proof.
  intros P H x y s Mx My E.
  destruct (H x [] Mx (Forall_nil _)) as (c & k & A). destruct (H y [] My (Forall_nil _)) as (c' & k' & B).
  cbn [concat] in A, B. rewrite app_nil_r in A, B. pose proof (P x s _ A) as C. rewrite E, B in C. injection C as C _ _.
  rewrite <- E, length_app in C. destruct s; [reflexivity|cbn in C; lia].
Qed.

(** A reader may wait for more than it consumes, and still persist. *)
Theorem persist_not_stream : let r := fun s : bytes => match s with b :: _ :: _ => Some (1, 1, false) | _ => None end in
  Valid r /\ Tight r /\ Persist r /\ ~ Stream r.
Proof.
  cbn zeta. split; [|split; [|split]].
  - intros [|b [|b' s]] m c k E; try discriminate E. injection E as <- <- <-. cbn. lia.
  - intros [|b [|b' s]] m c k E _; try discriminate E. congruence.
  - intros [|b [|b' s]] t v E; try discriminate E. exact E.
  - intros (_ & S). destruct (S [ax; ax] 1 1 false eq_refl) as (_ & X). discriminate (X [ax] eq_refl (le_n 1)).
Qed.

(** On the streams of [M], the answer is settled by the declared message
    and [n] bytes more, or by the whole input where it is shorter. *)
Definition LookOn (M : bytes -> Prop) (n : nat) (r : rdesc) : Prop := forall x ts x' ts' m c k m' c' k',
  M x -> Forall M ts -> M x' -> Forall M ts' -> r (concat (x :: ts)) = Some (m, c, k) -> r (concat (x' :: ts')) = Some (m', c', k') ->
  firstn (m + n) (concat (x :: ts)) = firstn (m + n) (concat (x' :: ts')) -> m = m'.

Theorem look_iff M n r : Serves M r -> (LookOn M n r <-> BDelay M n).
Proof.
  intros S. split.
  - intros H x x' ys zs Mx Mx' Fy Fz _ E. destruct (S x ys Mx Fy) as (c & k & A). destruct (S x' zs Mx' Fz) as (c' & k' & B).
    pose proof (H _ _ _ _ _ _ _ _ _ _ Mx Fy Mx' Fz A B E) as X.
    apply (f_equal (firstn (length x))) in E. rewrite !firstn_firstn, Nat.min_l in E by lia. cbn [concat] in E.
    rewrite firstn_app_len, X, firstn_app_len in E. exact E.
  - intros H x ys x' zs m c k m' c' k' Mx Fy Mx' Fz A B E.
    destruct (S x ys Mx Fy) as (c1 & k1 & A1). destruct (S x' zs Mx' Fz) as (c2 & k2 & B1).
    rewrite A in A1. injection A1 as -> _ _. rewrite B in B1. injection B1 as -> _ _. f_equal.
    destruct (le_lt_dec n (length (concat ys))) as [Le|Lt]; [exact (H x x' ys zs Mx Mx' Fy Fz Le E)|].
    apply (serves_code M r S x x' ys zs Mx Mx' Fy Fz).
    assert (Lx : length (concat (x :: ys)) < length x + n) by (cbn [concat]; rewrite length_app; lia).
    pose proof (f_equal (@length byte) E) as Y. rewrite !length_firstn in Y. rewrite !firstn_all2 in E by lia. exact E.
Qed.

(** [LookOn] speaks of the declared end only.  Here no byte after the message
    matters to it, and consumption and closing depend on the length of the
    whole input, whatever number of bytes is looked at. *)
Definition parity : rdesc := fun s =>
  match s with [] => None | _ => if Nat.even (length s) then Some (1, length s, true) else Some (1, 1, false) end.

Theorem look_end_only : let M := fun x => x = [ax] in
  Valid parity /\ Tight parity /\ Serves M parity /\ (forall n, LookOn M n parity) /\
  forall n, exists ts ts' c c', Forall M ts /\ Forall M ts' /\
    firstn (1 + n) (concat ([ax] :: ts)) = firstn (1 + n) (concat ([ax] :: ts')) /\
    parity (concat ([ax] :: ts)) = Some (1, c, true) /\ parity (concat ([ax] :: ts')) = Some (1, c', false) /\ c <> c'.
Proof.
  cbn zeta. assert (E : forall s m c k, parity s = Some (m, c, k) -> m = 1 /\ (k = false -> c = 1) /\ 1 <= c <= length s).
  { intros [|a s] m c k E; [discriminate E|]. unfold parity in E. destruct (Nat.even _); injection E as <- <- <-; cbn [length]; repeat split; (discriminate || lia). }
  assert (R : forall n, Forall (fun x => x = [ax]) (repeat [ax] n)) by (intros n; apply Forall_forall; intros z I; exact (repeat_spec _ _ _ I)).
  assert (C : forall n, concat (repeat [ax] n) = repeat ax n) by (induction n as [|n IH]; [reflexivity|cbn; f_equal; exact IH]).
  split; [|split; [|split; [|split]]].
  - intros s m c k H. destruct (E _ _ _ _ H) as (-> & _ & B). lia.
  - intros s m c k H K. destruct (E _ _ _ _ H) as (-> & A & _). exact (A K).
  - intros x ts -> _. cbn [concat app length]. unfold parity. destruct (Nat.even _); eauto.
  - intros n x ts x' ts' m c k m' c' k' _ _ _ _ A B _. destruct (E _ _ _ _ A) as (-> & _). destruct (E _ _ _ _ B) as (-> & _). reflexivity.
  - intros n. exists (repeat [ax] (S (2 * n))), (repeat [ax] (2 * n)), (S (S (2 * n))), 1.
    split; [apply R|split; [apply R|]].
    assert (P : forall k, concat ([ax] :: repeat [ax] k) = repeat ax (S k)) by (intros k; cbn [concat app repeat]; f_equal; apply C).
    rewrite !P. split; [|split; [|split; [|lia]]].
    + assert (Q : forall k, 1 + n <= k -> firstn (1 + n) (repeat ax k) = repeat ax (1 + n)).
      { intros k K. replace k with (1 + n + (k - (1 + n))) by lia. rewrite repeat_app, firstn_app, repeat_length, Nat.sub_diag, firstn_O, app_nil_r.
        apply firstn_all2. rewrite repeat_length. lia. }
      rewrite !Q by lia. reflexivity.
    + unfold parity. cbn [repeat]. change (ax :: ax :: repeat ax (2 * n)) with (repeat ax (S (S (2 * n)))). rewrite repeat_length.
      replace (S (S (2 * n))) with (2 * S n) by lia. rewrite Nat.even_mul. cbn [Nat.even orb]. reflexivity.
    + unfold parity. cbn [repeat]. change (ax :: repeat ax (2 * n)) with (repeat ax (S (2 * n))). rewrite repeat_length.
      rewrite Nat.even_succ, <- Nat.negb_even, Nat.even_mul. reflexivity.
Qed.

(** No number of bytes is enough for {a, ab, bb}: every reader that serves
    it needs the end of the input, or an unbounded part of it. *)
Theorem abb_no_look r n : Serves abb r -> ~ LookOn abb n r.
Proof.
  intros S H. apply (look_iff abb n r S) in H. apply abb_no_delay, cdelay_pdelay, (wdelay_cdelay abb n), bdelay_wdelay; [|exact H].
  intros x [->|[->| ->]]; discriminate.
Qed.

(** For finite languages: the readers that decide on what they take and
    serve every stream are the online decoders of ILOnline. *)
Lemma byte_dec (x y : byte) : {x = y} + {x <> y}.
Proof. destruct (Byte.eqb x y) eqn:E; [left; apply Byte.byte_dec_bl, E|right; intros ->; rewrite (Byte.byte_dec_lb eq_refl) in E; discriminate]. Qed.

Theorem stream_online (ws : list bytes) : let M := fun x => In x ws in Lang M ->
  (exists r, Stream r /\ Full M r) <-> (exists D, OnlineRealizes byte bytes bytes (fun x => x) (fun x => x) D M).
Proof.
  cbn zeta. intros L. set (mb := fun x => if in_dec (list_eq_dec byte_dec) x ws then true else false).
  assert (O : forall x, mb x = true <-> In x ws) by (intros x; unfold mb; destruct (in_dec _ x ws); split; auto; discriminate).
  rewrite (stream_full_iff_prefix _ mb O L).
  pose proof (finite_online_char byte bytes bytes (fun x => x) (fun x => x) byte_dec ws) as K. cbn zeta in K. rewrite K. split.
  - intros P. split; [|split].
    + exact L.
    + exact P.
    + intros x y Mx My E. exact E.
  - intros (_ & P & _). exact P.
Qed.

(** ** LR16: declared end, consumption, continuation *)
(** The reader announces every message right, takes one byte too many and
    goes on; the outcome of TD-alpha is [Finished], the record is wrong. *)
Theorem over_read : exists r, Valid r /\ ~ Tight r /\ explain 0 r [[one; ax]; [one; ax]] = Finished /\
  rd (sys [[one; ax]; [one; ax]] r) = [(0, 2, 3)].
Proof.
  exists (fun s => match length s with 4 => Some (2, 3, false) | 2 => Some (2, 2, false) | _ => None end).
  split; [|split; [|split; vm_compute; reflexivity]].
  - intros s m c k E. destruct (length s) as [|[|[|[|[|?]]]]]; try discriminate E; injection E as <- <- _; lia.
  - intros T. specialize (T [one; ax; one; ax] 2 3 false eq_refl eq_refl). discriminate T.
Qed.

(** Under [Valid] and [Tight] the outcome [Finished] is the record of exactly
    the messages written. *)
Lemma finished_reads r : Valid r -> Tight r -> forall w i f p, WOk w -> length (concat w) <= f -> explain i r w = Finished ->
  map fst (go f r p (concat w)) = wmsgs p w.
Proof.
  intros V T. induction w as [|x t IH]; intros i f p O Lf H.
  - destruct f as [|f]; [reflexivity|]. cbn [go concat]. destruct (r []) as [((m, c), k)|] eqn:E; [|reflexivity].
    destruct (V _ _ _ _ E) as (A & B & C). cbn in C. lia.
  - inversion_clear O as [|? ? Nx Ot]. assert (Lx : 0 < length x) by (destruct x; [congruence|cbn; lia]).
    cbn [explain] in H. destruct (r (concat (x :: t))) as [((m, c), k)|] eqn:E; [|discriminate].
    destruct (m =? length x) eqn:Q; [|discriminate]. apply Nat.eqb_eq in Q. subst m.
    cbn [concat] in Lf. rewrite length_app in Lf. destruct f as [|f]; [lia|]. cbn [go]. rewrite E. cbn [map fst wmsgs]. f_equal.
    destruct k; [destruct t; [reflexivity|discriminate]|].
    rewrite (T _ _ _ _ E eq_refl). cbn [concat]. rewrite skipn_app_len. apply (IH (S i)); [exact Ot|lia|exact H].
Qed.

Theorem full_record M r : Lang M -> Valid r -> Tight r -> Full M r -> forall w, Forall M w ->
  map fst (rd (sys w r)) = wmsgs 0 w.
Proof. intros L V T F w Fw. exact (finished_reads r V T w 0 _ 0 (writes_ok M w L Fw) (le_n _) (F w Fw)). Qed.

(** ** LR-F07: what is declared and where the reader gets to *)
(** For readers with state in the scope of TD-alpha, full service is the
    record of exactly the messages written, so a read starts at every
    message boundary. *)
Theorem hfull_record M hr : Lang M -> (forall h, Valid (hr h) /\ Tight (hr h)) -> HFull M hr -> forall w, Forall M w ->
  map fst (rd (hsys w hr)) = wmsgs 0 w.
Proof.
  intros L S F w Fw. destruct (fix_scope hr (concat w) S) as (V & T).
  exact (finished_reads _ V T w 0 _ 0 (writes_ok M w L Fw) (le_n _) (F w Fw)).
Qed.

Lemma wmsgs_at hs x ts : forall p, In (p + length (concat hs), p + length (concat hs) + length x) (wmsgs p (hs ++ x :: ts)).
Proof.
  induction hs as [|h hs IH]; intros p; cbn [app concat wmsgs].
  - left. cbn [length]. f_equal; lia.
  - right. rewrite length_app. replace (p + (length h + length (concat hs))) with (p + length h + length (concat hs)) by lia. apply IH.
Qed.

Theorem hfull_reached M hr : Lang M -> (forall h, Valid (hr h) /\ Tight (hr h)) -> HFull M hr ->
  forall hs x ts, Forall M hs -> M x -> Forall M ts ->
  exists c, In (length (concat hs), length (concat hs) + length x, c) (rd (hsys (hs ++ x :: ts) hr)).
Proof.
  intros L S F hs x ts Fh Mx Ft. assert (W : Forall M (hs ++ x :: ts)) by (apply Forall_app; auto).
  pose proof (wmsgs_at hs x ts 0) as I. apply (eq_ind_r (fun l => In _ l)) with (2 := hfull_record M hr L S F _ W) in I. apply in_map_iff in I as (((a, b), c) & E & I).
  exists c. injection E as -> ->. exact I.
Qed.

(** Without [Tight]: one-byte messages, each declared right, two bytes
    taken.  Full service and [HReads] hold, and the second message is never
    the start of a read. *)
Definition strider : hdesc := fun _ s => match s with [] => None | [_] => Some (1, 1, false) | _ => Some (1, 2, false) end.

Theorem hfull_not_reached : let M := fun x => x = [ax] in
  (forall h, Valid (strider h)) /\ HFull M strider /\ HReads M strider /\
  rd (hsys [[ax]; [ax]; [ax]] strider) = [(0, 1, 2); (2, 3, 3)] /\ ~ Tight (strider []).
Proof.
  cbn zeta. assert (F : HFull (fun x => x = [ax]) strider).
  { intros w. generalize (concat w) at 1. intros s F. generalize 0. induction F as [|x t -> F IH]; intros i; [reflexivity|].
    destruct F as [|y t -> F]; exact (IH (S i)). }
  split; [|split; [exact F|split; [exact (hfull_reads _ _ F)|split; [reflexivity|]]]].
  - intros h [|a [|b s]] m c k E; try discriminate E; injection E as <- <- _; cbn; lia.
  - intros T. specialize (T [ax; ax] 1 2 false eq_refl eq_refl). discriminate T.
Qed.

(** ** LR19: two languages *)
(** The contracts of {a} and of {ab, bb} hold together, each on its own
    streams; on mixed streams the reader is wrong.  The union is a code,
    so another reader serves it. *)
Definition left_l (x : bytes) : Prop := x = [ax].
Definition right_l (x : bytes) : Prop := x = [ax; dx] \/ x = [dx; dx].
Definition two_way : rdesc := fun s =>
  match s with
  | b :: c :: _ => if Byte.eqb c dx then Some (2, 2, false) else if Byte.eqb b ax then Some (1, 1, false) else None
  | b :: _ => if Byte.eqb b ax then Some (1, 1, false) else None
  | [] => None
  end.

Theorem conj_not_mixed :
  Valid two_way /\ Tight two_way /\ Full left_l two_way /\ Full right_l two_way /\
  (forall x, abb x <-> left_l x \/ right_l x) /\ ~ Reads abb two_way /\ explain 0 two_way [[ax]; [dx; dx]] = Parted 0 1 2 /\
  exists r, Valid r /\ Tight r /\ Full abb r.
Proof.
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - intros [|b [|c s]] m c' k E; cbn in E; [discriminate| |].
    + destruct (Byte.eqb b ax); [injection E as <- <- _; cbn; lia|discriminate].
    + destruct (Byte.eqb c dx); [injection E as <- <- _; cbn; lia|]. destruct (Byte.eqb b ax); [injection E as <- <- _; cbn; lia|discriminate].
  - intros [|b [|c s]] m c' k E _; cbn in E; [discriminate| |].
    + destruct (Byte.eqb b ax); congruence.
    + destruct (Byte.eqb c dx); [congruence|]. destruct (Byte.eqb b ax); congruence.
  - apply full_iff. split.
    + intros x ts -> F. exists 1, false. destruct F as [|y ts -> _]; reflexivity.
    + intros x ts m c k -> F _ E. destruct F as [|y ts -> _]; cbn in E; congruence.
  - apply full_iff. split.
    + intros x ts [->| ->] _; exists 2, false; reflexivity.
    + intros x ts m c k [->| ->] _ _ E; cbn in E; congruence.
  - intros x. unfold abb, left_l, right_l. tauto.
  - intros H. specialize (H [ax] [[dx; dx]] (or_introl eq_refl) (Forall_cons _ (or_intror (or_intror eq_refl)) (Forall_nil _))). discriminate H.
  - reflexivity.
  - set (mb := fun x => if in_dec (list_eq_dec byte_dec) x [[ax]; [ax; dx]; [dx; dx]] then true else false).
    apply (full_iff_code abb mb).
    + intros x. unfold mb, abb. destruct (in_dec (list_eq_dec byte_dec) x _) as [I|I]; cbn in I; split; intros H; try reflexivity; try discriminate.
      * destruct I as [<-|[<-|[<-|[]]]]; auto.
      * destruct I. destruct H as [->|[->| ->]]; auto.
    + intros x [->|[->| ->]]; discriminate.
    + exact abb_code.
Qed.

(** ** LR-F06: the two readings of a refuted universal *)
Theorem neg_dir (A : Type) (Q : A -> Prop) : (exists a, ~ Q a) -> ~ forall a, Q a.
Proof. intros (a & N) H. exact (N (H a)). Qed.

Theorem neg_finite (A : Type) (Q : A -> Prop) (l : list A) : (forall a, Q a \/ ~ Q a) -> (forall a, In a l) ->
  ((exists a, ~ Q a) <-> ~ forall a, Q a).
Proof.
  intros D C. split; [apply neg_dir|]. intros N.
  assert (K : forall l, (forall a, In a l -> Q a) \/ exists a, ~ Q a).
  { clear l C. induction l as [|a l [IH|IH]]; [left; intros a []| |right; exact IH].
    destruct (D a) as [Y|Z]; [left; intros b [<-|I]; auto|right; eauto]. }
  destruct (K l) as [H|H]; [destruct N; auto|exact H].
Qed.
