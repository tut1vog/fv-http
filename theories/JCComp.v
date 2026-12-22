(** * JDC13–JDC18 (file JCComp): from component descriptions to the observation of T1

    A component description says what one side does, never what the
    system does.
    - A writer is a list of nonempty chunks ([WOk]).
    - A reader is an [rdesc]: given the bytes still unread, the length of the
      next message, how much it consumes and whether it then closes
      ([Valid]: 0 < message <= consumed <= what is there).  It receives
      bytes only, so it cannot see the writer's chunks.
    - [run] reads a stream; [sys w r] is the execution of D1 the two give.

    JDC15, which parts of T1's observation are derived.
    - [sys_legal]: every pair gives an execution of D1; [t1_derived]: T1's
      observation is a function of the two descriptions.
    - [consumption_not_enough]: from what a reader consumes, without its
      message ends, neither target follows: the descriptions [Cut 1] and
      [Whole] consume alike on every input.  This is RO-01 at the level of
      components.

    JDC16, JDC17, what composition needs.  [CompSuff aw ar Q]: whenever two
    writers look alike to [aw] and two readers to [ar], the systems agree on
    [Q].
    - [comp_writer_bound]: for [QCross], [aw] tells apart any two writers
      with at least two messages, also when they differ only in bytes.  This
      is a requirement on what the observation distinguishes (it is
      injective there), not on how it is stored: any injective encoding
      meets it, and no cost model is defined.
    - [comp_reader_bound]: for [QEnd], [ar] determines the starts and message
      ends of the reader ([rmarks]) on every input where no message ends at
      the last byte ([Short]).  A message that ends where the input ends is
      never off any writer's boundary, so that case is exempt.
    - [all_keyed]: the writer itself and [rmarks] suffice, so both bounds are
      attained.
    - [comp_gap]: on one execution the writer's boundaries suffice
      ([JCLocal.t1_exact]); for composition no observation of the writer
      that keeps only its boundaries does.  The gap is in what must be
      distinguished: writers that differ only in their bytes.
    - [keyed_comp]: over a class of readers whose runs depend on the input
      only through a key, the key and the boundaries suffice.

    JDC14, a finite description language [rspec]: fixed length, up to a
    delimiter, the whole input, a prefix then close.  [dsl_valid],
    [dsl_keyed]: its runs depend only on the length and on where the
    delimiter bytes are ([key]).  [dsl_needs_delims]: the boundaries alone
    are not enough even here.

    JDC13 [answer_not_rect]: the systems that violate a target are not
    the pairs that satisfy one fact about the writer and one about the
    reader.  This rules out one way of encoding the answer, a conjunction
    of two one-sided facts; it says nothing about where the facts or their
    parameters come from (JDC-F01).

    JDC18 [insufficient_unsound]: over an observation that merges a
    violating and a safe execution, no rule of T2's shape ([Says] for some
    [QO]) is sound; [open_rule_sound], [merged_open]: other sound rules
    exist (always [Open]), and every sound rule is [Open] on the merged
    observation;
    [t2_if2_unsound]: so for IF-2 on the whole interface;
    [t2_t0_exact]: on [Exact] it is.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes PSRealize MTSufficiency MTSystem JDDomain JDProfile JDSystem JCOrder JCLocal JCBound JCCompare.
Import ListNotations.

Definition rdesc : Type := bytes -> option (nat * nat * bool).
Definition Valid (r : rdesc) : Prop := forall s m c k, r s = Some (m, c, k) -> 0 < m /\ m <= c /\ c <= length s.
Definition WOk (w : list bytes) : Prop := Forall (fun x => x <> []) w.

Fixpoint go (f : nat) (r : rdesc) (p : nat) (s : bytes) : list (nat * nat * nat) :=
  match f with
  | 0 => []
  | S f => match r s with
           | Some (m, c, k) => (p, p + m, p + c) :: (if k then [] else go f r (p + c) (skipn c s))
           | None => []
           end
  end.
Definition run (r : rdesc) (s : bytes) : list (nat * nat * nat) := go (length s) r 0 s.
Definition sys (w : list bytes) (r : rdesc) : exec := Ex (wmsgs 0 w) (run r (concat w)).
Definition rmarks (r : rdesc) : bytes -> list (nat * nat) := fun s => marks (run r s).

Lemma go_chain r : Valid r -> forall f p s, RChain p (go f r p s) /\ Upto (p + length s) (go f r p s).
Proof.
  intros V f. induction f as [|f IH]; intros p s; [split; [exact I|intros ? ? ? []]|]. cbn [go].
  destruct (r s) as [((m, c), k)|] eqn:E; [|split; [exact I|intros ? ? ? []]].
  destruct (V _ _ _ _ E) as (L1 & L2 & L3).
  assert (T : RChain (p + c) (if k then [] else go f r (p + c) (skipn c s)) /\
              Upto (p + length s) (if k then [] else go f r (p + c) (skipn c s))).
  { destruct k; [split; [exact I|intros ? ? ? []]|]. destruct (IH (p + c) (skipn c s)) as (C & U). split; [exact C|].
    rewrite length_skipn in U. intros a b d I. specialize (U a b d I). lia. }
  destruct T as (C & U). split; [split; [reflexivity|split; [lia|split; [lia|exact C]]]|].
  intros a b d [X|I]; [injection X as <- <- <-; lia|exact (U a b d I)].
Qed.

Lemma run_chain r s : Valid r -> RChain 0 (run r s) /\ Upto (length s) (run r s).
Proof. intros V. exact (go_chain r V (length s) 0 s). Qed.

Theorem sys_legal w r : WOk w -> Valid r -> Legal (sys w r).
Proof.
  intros F V. destruct (run_chain r (concat w) V) as (C & U). split; [exact (wmsgs_chain 0 w F)|]. split; [exact C|].
  intros a b d I. specialize (U a b d I). unfold sys in *. cbn [wr rd] in *.
  destruct w as [|x w]; [cbn in U |- *; lia|]. rewrite (wmsgs_end 0 (x :: w) ltac:(discriminate)). exact U.
Qed.

Theorem t1_derived w r : t1_obs (sys w r) = (wmsgs 0 w, rmarks r (concat w)).
Proof. reflexivity. Qed.

Lemma run_one (r : rdesc) s m c : r s = Some (m, c, true) -> 0 < length s -> run r s = [(0, m, c)].
Proof. intros E L. unfold run. destruct (length s) as [|n]; [lia|]. cbn [go]. rewrite E. reflexivity. Qed.

(** ** Any record of a reader is the run of a description *)
Definition replay (L : nat) (rl : list (nat * nat * nat)) : rdesc := fun s =>
  match find (fun x => fst (fst x) =? L - length s) rl with Some (a, m, c) => Some (m - a, c - a, false) | None => None end.

Lemma replay_valid L rl : RChain 0 rl -> Upto L rl -> Valid (replay L rl).
Proof.
  intros C U s m c k E. unfold replay in E. destruct (find _ rl) as [((a, m0), c0)|] eqn:F; [|discriminate].
  injection E as <- <- _. apply find_some in F as (I & X). cbn in X. apply Nat.eqb_eq in X.
  destruct (rchain_low _ _ _ _ _ C I) as (_ & L1 & L2). specialize (U _ _ _ I). lia.
Qed.

Lemma find_skip (pre l : list (nat * nat * nat)) p : (forall x, In x pre -> fst (fst x) < p) ->
  find (fun x => fst (fst x) =? p) (pre ++ l) = find (fun x => fst (fst x) =? p) l.
Proof.
  induction pre as [|x pre IH]; intros H; [reflexivity|]. cbn [app find].
  assert (N : (fst (fst x) =? p) = false) by (apply Nat.eqb_neq; specialize (H x (or_introl eq_refl)); lia).
  rewrite N. apply IH. intros y I. apply H. right. exact I.
Qed.

Lemma rchain_count p l n : RChain p l -> Upto n l -> p <= n -> p + length l <= n.
Proof.
  revert p. induction l as [|((s, m), c) l IH]; intros p C U L; cbn [length]; [lia|]. destruct C as (-> & Ls & Lm & C).
  pose proof (U p m c (or_introl eq_refl)). assert (c + length l <= n) by (apply (IH c C); [intros ? ? ? I; exact (U _ _ _ (or_intror I))|lia]). lia.
Qed.

Lemma replay_go L rl : forall l p pre f s, rl = pre ++ l -> RChain p l -> Upto L l -> (forall x, In x pre -> fst (fst x) < p) ->
  p <= L -> length s = L - p -> length l <= f -> go f (replay L rl) p s = l.
Proof.
  induction l as [|((a, m), c) l IH]; intros p pre f s E C U H Lp Ls Lf.
  - destruct f as [|f]; [reflexivity|]. assert (R : replay L rl s = None).
    { unfold replay. replace (L - length s) with p by lia. rewrite E, (find_skip pre [] p H). reflexivity. }
    cbn [go]. rewrite R. reflexivity.
  - destruct C as (Ea & Lm & Lc & C). subst p. destruct f as [|f]; [cbn in Lf; lia|]. pose proof (U a m c (or_introl eq_refl)) as Uc.
    assert (R : replay L rl s = Some (m - a, c - a, false)).
    { unfold replay. replace (L - length s) with a by lia. rewrite E, (find_skip pre _ a H). cbn. rewrite Nat.eqb_refl. reflexivity. }
    cbn [go]. rewrite R. assert (Em : a + (m - a) = m) by lia. assert (Ec : a + (c - a) = c) by lia. rewrite Em, Ec. f_equal.
    apply (IH c (pre ++ [(a, m, c)])).
    + rewrite E, <- app_assoc. reflexivity.
    + exact C.
    + intros ? ? ? I. exact (U _ _ _ (or_intror I)).
    + intros x I. apply in_app_or in I as [I|[<-|[]]]; [specialize (H x I); lia|cbn; lia].
    + exact Uc.
    + rewrite length_skipn. lia.
    + cbn in Lf. lia.
Qed.

Theorem replay_run L rl s : RChain 0 rl -> Upto L rl -> length s = L -> run (replay L rl) s = rl.
Proof.
  intros C U Ls. unfold run. apply (replay_go L rl rl 0 []).
  - reflexivity.
  - exact C.
  - exact U.
  - intros ? [].
  - lia.
  - lia.
  - pose proof (rchain_count 0 rl L C U ltac:(lia)). lia.
Qed.

(** ** Writers from intervals *)
Fixpoint chunk (s : bytes) (w : list (nat * nat)) : list bytes :=
  match w with [] => [] | (a, b) :: w => firstn (b - a) (skipn a s) :: chunk s w end.

Lemma chunk_spec s : forall w p, WChain p w -> last (map snd w) p = length s ->
  concat (chunk s w) = skipn p s /\ wmsgs p (chunk s w) = w /\ WOk (chunk s w).
Proof.
  induction w as [|(a, b) w IH]; intros p W E.
  - cbn in E |- *. subst p. rewrite skipn_all. split; [reflexivity|split; [reflexivity|constructor]].
  - destruct W as (Ea & L & W). subst p. rewrite last_cons in E. pose proof (last_ge _ _ W) as Lb. rewrite E in Lb.
    destruct (IH b W E) as (C & M & F).
    assert (Lx : length (firstn (b - a) (skipn a s)) = b - a) by (rewrite length_firstn, length_skipn; lia).
    cbn [chunk concat wmsgs]. split; [|split].
    + rewrite C. replace (skipn b s) with (skipn (b - a) (skipn a s)) by (rewrite skipn_skipn; f_equal; lia). apply firstn_skipn.
    + rewrite Lx. replace (a + (b - a)) with b by lia. rewrite M. reflexivity.
    + constructor; [|exact F]. intros X. apply (f_equal (@length _)) in X. rewrite Lx in X. cbn in X. lia.
Qed.

Lemma sys_chunk s w r : WChain 0 w -> last (map snd w) 0 = length s -> sys (chunk s w) r = Ex w (run r s) /\ WOk (chunk s w).
Proof. intros W E. destruct (chunk_spec s w 0 W E) as (C & M & F). unfold sys. rewrite C, M. split; [reflexivity|exact F]. Qed.

(** ** Readers apart, when consumption may reach the end *)
Lemma follow_le r : forall p q n, q <= p -> q <= n -> RChain p r -> Upto n r ->
  exists w, WChain q w /\ last (map snd w) q = n /\ (r <> [] -> w <> []) /\ ~ Off w r.
Proof.
  induction r as [|((s, m), c) r IH]; intros p q n Lq Ln C B.
  - destruct (Nat.eq_dec q n) as [<-|Ne].
    + exists []. split; [exact I|]. split; [reflexivity|]. split; [intros X; exfalso; exact (X eq_refl)|]. intros (? & ? & ? & ? & [] & _).
    + exists [(q, n)]. split; [split; [reflexivity|split; [lia|exact I]]|]. split; [reflexivity|].
      split; [intros X; exfalso; exact (X eq_refl)|]. intros (? & ? & ? & ? & [] & _).
  - destruct C as (-> & Ls & Lm & C). pose proof (B p m c (or_introl eq_refl)).
    destruct (IH c m n Lm ltac:(lia) C (fun x y z I => B x y z (or_intror I))) as (w & W & E & _ & F).
    exists (gap q p ++ (p, m) :: w). split; [apply gap_chain; [exact Lq|split; [reflexivity|split; assumption]]|].
    split; [rewrite (gap_last _ _ _ _ 0 (cons_ne _ _)), last_cons; exact E|].
    split; [intros _; destruct (gap q p); discriminate|].
    rewrite (off_step q p m c w r Lq Ls Lm W C). exact F.
Qed.

Definition Short (n : nat) (r : list (nat * nat * nat)) : Prop := forall s m c, In (s, m, c) r -> m < n.

Lemma readers_apart_le r1 : forall r2 p1 p2 q n, q <= p1 -> q <= p2 -> RChain p1 r1 -> RChain p2 r2 -> Upto n r1 -> Upto n r2 ->
  Short n r1 -> Short n r2 -> marks r1 <> marks r2 ->
  exists w, WChain q w /\ last (map snd w) q = n /\ ((Off w r1 /\ ~ Off w r2) \/ (~ Off w r1 /\ Off w r2)).
Proof.
  assert (One : forall s m c r r' q n, q <= s -> RChain s ((s, m, c) :: r) -> Upto n ((s, m, c) :: r) -> Short n ((s, m, c) :: r) ->
    (r' = [] \/ exists p, s < p /\ RChain p r') ->
    exists w, WChain q w /\ last (map snd w) q = n /\ Off w ((s, m, c) :: r) /\ ~ Off w r').
  { intros s m c r r' q n Lq (_ & Ls & Lm & C) B Sh H. pose proof (B s m c (or_introl eq_refl)). pose proof (Sh s m c (or_introl eq_refl)). exists (gap q s ++ [(s, n)]).
    split; [apply gap_chain; [exact Lq|split; [reflexivity|split; [lia|exact I]]]|].
    split; [rewrite (gap_last _ _ _ _ 0 (cons_ne _ _)); reflexivity|]. split; [apply off_last_yes; lia|].
    destruct H as [->|(p & Lp & C')]; [intros (? & ? & ? & ? & [] & _)|exact (off_last_no q s n p r' Lq Lp C')]. }
  induction r1 as [|((s1, m1), c1) r1 IH]; intros [|((s2, m2), c2) r2] p1 p2 q n L1 L2 C1 C2 B1 B2 S1 S2 N; [congruence| | |].
  - pose proof C2 as (-> & _). destruct (One p2 m2 c2 r2 [] q n L2 C2 B2 S2 (or_introl eq_refl)) as (w & ? & ? & ? & ?). exists w. auto 6.
  - pose proof C1 as (-> & _). destruct (One p1 m1 c1 r1 [] q n L1 C1 B1 S1 (or_introl eq_refl)) as (w & ? & ? & ? & ?). exists w. auto 6.
  - pose proof C1 as (-> & Ls1 & Lm1 & D1). pose proof C2 as (-> & Ls2 & Lm2 & D2).
    destruct (lt_eq_lt_dec p1 p2) as [[L|<-]|L].
    + destruct (One p1 m1 c1 r1 _ q n L1 C1 B1 S1 (or_intror (ex_intro _ p2 (conj L C2)))) as (w & ? & ? & ? & ?). exists w. auto 6.
    + destruct (Nat.eq_dec m1 m2) as [<-|Nm].
      * destruct (IH r2 c1 c2 m1 n Lm1 Lm2 D1 D2 (fun x y z I => B1 x y z (or_intror I)) (fun x y z I => B2 x y z (or_intror I))
          (fun x y z I => S1 x y z (or_intror I)) (fun x y z I => S2 x y z (or_intror I)) ltac:(intros E; apply N; unfold marks in *; cbn; rewrite E; reflexivity)) as (w & W & E & D).
        exists (gap q p1 ++ (p1, m1) :: w). split; [apply gap_chain; [exact L1|split; [reflexivity|split; assumption]]|].
        split; [rewrite (gap_last _ _ _ _ 0 (cons_ne _ _)), last_cons; exact E|].
        rewrite (off_step q p1 m1 c1 w r1 L1 Ls1 Lm1 W D1), (off_step q p1 m1 c2 w r2 L1 Ls1 Lm2 W D2). exact D.
      * pose proof (B1 _ _ _ (or_introl eq_refl)).
        destruct (follow_le ((p1, m1, c1) :: r1) p1 p1 n (le_n _) ltac:(lia) C1 B1) as (w & W & E & Nw & F).
        specialize (Nw (cons_ne _ _)).
        exists (gap q p1 ++ w). split; [exact (gap_chain q p1 w L1 W)|]. split; [rewrite (gap_last _ _ _ _ p1 Nw); exact E|].
        right. split.
        -- intros (x & y & z & b & I & Iw & Ne). apply F. exists x, y, z, b. split; [exact I|]. split; [|exact Ne].
           apply gap_in in Iw as [(-> & Lt)|Iw]; [|exact Iw]. destruct (rchain_low _ _ _ _ _ C1 I). lia.
        -- destruct w as [|(a, b) w]; [congruence|]. pose proof W as (-> & Lb & _). exists p1, m2, c2, b.
           split; [left; reflexivity|]. split; [apply in_or_app; right; left; reflexivity|]. intros <-. apply F. exists p1, m1, c1, m2.
           split; [left; reflexivity|]. split; [left; reflexivity|exact Nm].
    + destruct (One p2 m2 c2 r2 _ q n L2 C2 B2 S2 (or_intror (ex_intro _ p1 (conj L C1)))) as (w & ? & ? & ? & ?). exists w. auto 6.
Qed.

(** ** JDC16, JDC17: what composition needs *)
Definition CompSuff {A B} (aw : list bytes -> A) (ar : rdesc -> B) (Q : exec -> Prop) : Prop :=
  forall w w' r r', WOk w -> WOk w' -> Valid r -> Valid r' -> aw w = aw w' -> ar r = ar r' -> (Q (sys w r) <-> Q (sys w' r')).

Theorem comp_reader_bound {A B} (aw : _ -> A) (ar : _ -> B) : CompSuff aw ar QEnd ->
  forall r r', Valid r -> Valid r' -> ar r = ar r' ->
  forall s, Short (length s) (run r s) -> Short (length s) (run r' s) -> rmarks r s = rmarks r' s.
Proof.
  intros S r r' V V' E s Sh Sh'. unfold rmarks. destruct (list_eq_dec two_dec (marks (run r s)) (marks (run r' s))) as [H|N]; [exact H|exfalso].
  destruct (run_chain r s V) as (C & U). destruct (run_chain r' s V') as (C' & U').
  destruct (readers_apart_le _ _ 0 0 0 (length s) (le_n _) (le_n _) C C' U U' Sh Sh' N) as (w & W & L & D).
  destruct (sys_chunk s w r W L) as (X & F). destruct (sys_chunk s w r' W L) as (X' & _).
  pose proof (S _ _ r r' F F V V' eq_refl E) as K. rewrite X, X' in K. unfold QEnd in K. cbn [wr rd] in K. unfold Off in D. tauto.
Qed.

Lemma app_same_len {X} (a b c d : list X) : length a = length b -> a ++ c = b ++ d -> a = b /\ c = d.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] L E; cbn in *; try discriminate L; [auto|].
  injection E as -> E. destruct (IH b ltac:(lia) E) as (-> & ->). auto.
Qed.

Lemma chunks_eq w : forall w' p, wmsgs p w = wmsgs p w' -> concat w = concat w' -> w = w'.
Proof.
  induction w as [|x w IH]; intros [|x' w'] p M C; [reflexivity|discriminate M|discriminate M|].
  cbn [wmsgs concat] in M, C. injection M as Lx M. destruct (app_same_len x x' _ _ ltac:(lia) C) as (<- & C').
  f_equal. exact (IH w' _ M C').
Qed.

Lemma concat_pos w : WOk w -> w <> [] -> 0 < length (concat w).
Proof. intros F N. destruct w as [|x w]; [congruence|]. inversion F as [|? ? X _]; subst. cbn. rewrite length_app. destruct x; [congruence|cbn; lia]. Qed.

Definition first_len (w : list bytes) : option nat := match w with [] => None | x :: _ => Some (length x) end.
Definition rsep (S0 S1 : bytes) (b : option nat) : rdesc := fun s =>
  if list_eq_dec Byte.byte_eq_dec s S0 then Some (length S0, length S0, true)
  else if list_eq_dec Byte.byte_eq_dec s S1 then match b with Some n => Some (n, n, true) | None => None end else None.

Theorem comp_writer_bound {A B} (aw : _ -> A) (ar : _ -> B) : CompSuff aw ar QCross ->
  forall w w', WOk w -> WOk w' -> 2 <= length w -> aw w = aw w' -> w = w'.
Proof.
  intros S w w' F F' Lw E. assert (Nw : w <> []) by (intros ->; cbn in Lw; lia).
  assert (Cc : concat w = concat w').
  { destruct (list_eq_dec Byte.byte_eq_dec (concat w) (concat w')) as [H|N]; [exact H|exfalso].
    destruct w as [|x1 [|x2 w]]; [cbn in Lw; lia|cbn in Lw; lia|].
    inversion F as [|? ? N1 F1]; subst. inversion F1 as [|? ? N2 F2]; subst.
    set (S0 := concat (x1 :: x2 :: w)) in *. set (r := rsep S0 (concat w') (first_len w')).
    assert (P0 : length S0 = length x1 + length x2 + length (concat w)) by (unfold S0; cbn; rewrite !length_app; lia).
    assert (P1 : 0 < length x1) by (destruct x1; [congruence|cbn; lia]). assert (P2 : 0 < length x2) by (destruct x2; [congruence|cbn; lia]).
    assert (V : Valid r).
    { intros s m c k X. unfold r, rsep in X. destruct (list_eq_dec _ s S0) as [->|_]; [injection X as <- <- _; lia|].
      destruct (list_eq_dec _ s (concat w')) as [->|_]; [|discriminate]. destruct w' as [|y w'']; [discriminate|].
      cbn in X. injection X as <- <- _. inversion F' as [|? ? Ny _]; subst. destruct y; [congruence|]. cbn. rewrite length_app. cbn. lia. }
    assert (Y : QCross (sys (x1 :: x2 :: w) r)).
    { unfold sys. fold S0. rewrite (run_one r S0 (length S0) (length S0)); [|unfold r, rsep; destruct (list_eq_dec _ S0 S0); [reflexivity|congruence]|lia].
      exists 0, (length S0), (length S0). split; [left; reflexivity|]. intros a b I (-> & Lb). cbn [wr wmsgs] in I. destruct I as [X|I].
      - injection X as <-. lia.
      - pose proof (wchain_low _ _ _ _ (wmsgs_chain (0 + length x1) (x2 :: w) F1) I). lia. }
    apply (S _ _ r r F F' V V E eq_refl) in Y. unfold sys in Y. cbn [wr rd] in Y.
    destruct w' as [|y w'']; [cbn in Y; destruct Y as (? & ? & ? & [] & _)|].
    inversion F' as [|? ? Ny _]; subst. assert (Py : 0 < length y) by (destruct y; [congruence|cbn; lia]).
    rewrite (run_one r (concat (y :: w'')) (length y) (length y)) in Y.
    + destruct Y as (s & m & c & [X|[]] & H). injection X as <- <- _. apply (H 0 (0 + length y)); [left; reflexivity|split; [reflexivity|cbn; lia]].
    + unfold r, rsep. destruct (list_eq_dec _ (concat (y :: w'')) S0) as [X|_]; [congruence|].
      destruct (list_eq_dec _ (concat (y :: w'')) (concat (y :: w''))); [reflexivity|congruence].
    + cbn. rewrite length_app. lia. }
  assert (Cw : wmsgs 0 w = wmsgs 0 w').
  { destruct (list_eq_dec two_dec (wmsgs 0 w) (wmsgs 0 w')) as [H|N]; [exact H|exfalso].
    assert (Nw' : w' <> []) by (intros ->; pose proof (concat_pos w F Nw) as P; rewrite Cc in P; cbn in P; lia).
    pose proof (wmsgs_chain 0 w F) as W. pose proof (wmsgs_chain 0 w' F') as W'.
    assert (El : last (map snd (wmsgs 0 w)) 0 = last (map snd (wmsgs 0 w')) 0).
    { change (wend (wmsgs 0 w) = wend (wmsgs 0 w')). rewrite (wmsgs_end 0 w Nw), (wmsgs_end 0 w' Nw'), Cc. reflexivity. }
    destruct (writers_apart _ 0 _ W W' El N) as (rl & C & U & D).
    assert (U' : Upto (length (concat w)) rl).
    { replace (length (concat w)) with (wend (wmsgs 0 w)) by (rewrite (wmsgs_end 0 w Nw); reflexivity). exact U. }
    set (r := replay (length (concat w)) rl). pose proof (replay_valid _ _ C U') as V.
    pose proof (S _ _ r r F F' V V E eq_refl) as K. unfold sys in K.
    pose proof (replay_run _ rl (concat w) C U' eq_refl) as Rr. fold r in Rr. rewrite <- Cc, Rr in K.
    rewrite !inside_cross in D. tauto. }
  exact (chunks_eq w w' 0 Cw Cc).
Qed.

Definition KeyedBy {K} (R : rdesc -> Prop) (key : bytes -> K) : Prop := forall r s s', R r -> key s = key s' -> run r s = run r s'.

Definition CompSuffIn {A B} (R : rdesc -> Prop) (aw : list bytes -> A) (ar : rdesc -> B) (Q : exec -> Prop) : Prop :=
  forall w w' r r', WOk w -> WOk w' -> R r -> R r' -> aw w = aw w' -> ar r = ar r' -> (Q (sys w r) <-> Q (sys w' r')).

Theorem keyed_comp {K} R (key : bytes -> K) : KeyedBy R key ->
  CompSuffIn R (fun w => (key (concat w), wmsgs 0 w)) rmarks QCross /\ CompSuffIn R (fun w => (key (concat w), wmsgs 0 w)) rmarks QEnd.
Proof.
  intros H. assert (T : forall w w' r r', R r -> (key (concat w), wmsgs 0 w) = (key (concat w'), wmsgs 0 w') -> rmarks r = rmarks r' ->
    t1_obs (sys w r) = t1_obs (sys w' r')).
  { intros w w' r r' Rr E M. injection E as Ek Ew. rewrite !t1_derived, Ew, <- M. unfold rmarks. rewrite (H r _ _ Rr Ek). reflexivity. }
  split; intros w w' r r' _ _ Rr _ E M.
  - rewrite <- (proj1 (t1_exact (sys w r))), <- (proj1 (t1_exact (sys w' r'))), (T w w' r r' Rr E M). reflexivity.
  - rewrite <- (proj2 (t1_exact (sys w r))), <- (proj2 (t1_exact (sys w' r'))), (T w w' r r' Rr E M). reflexivity.
Qed.

Corollary all_keyed : CompSuffIn Valid (fun w => (concat w, wmsgs 0 w)) rmarks QCross /\ CompSuffIn Valid (fun w => (concat w, wmsgs 0 w)) rmarks QEnd.
Proof. apply (keyed_comp Valid (fun s => s)). intros r s s' _ ->. reflexivity. Qed.

Definition ax : byte := Byte.x61.
Definition bx : byte := Byte.x62.
Definition dx : byte := Byte.x0a.

Lemma ok_ab : WOk [[ax]; [ax]] /\ WOk [[bx]; [bx]].
Proof. split; repeat constructor; discriminate. Qed.

Theorem comp_gap :
  (forall w r, (t1_cross (t1_obs (sys w r)) = true <-> QCross (sys w r)) /\ (t1_end (t1_obs (sys w r)) = true <-> QEnd (sys w r))) /\
  (forall B (ar : rdesc -> B), ~ CompSuff (fun w => wmsgs 0 w) ar QCross) /\
  (forall B (ar : rdesc -> B), ~ CompSuff (fun w => (length (concat w), wmsgs 0 w)) ar QCross).
Proof.
  split; [intros w r; apply t1_exact|]. destruct ok_ab as (A & B').
  split; intros B ar S; discriminate (comp_writer_bound _ ar S [[ax]; [ax]] [[bx]; [bx]] A B' (le_n 2) eq_refl).
Qed.

(** ** JDC14: a finite description language *)
Inductive rspec := Fixed (n : nat) | Delim (b : byte) | Whole | Cut (n : nat).

Fixpoint idx (b : byte) (s : bytes) : option nat :=
  match s with [] => None | x :: s => if Byte.eqb x b then Some 0 else option_map S (idx b s) end.

Definition interp (sp : rspec) : rdesc := fun s =>
  match sp with
  | Fixed n => if (0 <? n) && (n <=? length s) then Some (n, n, false) else None
  | Delim b => match idx b s with Some i => Some (S i, S i, false) | None => None end
  | Whole => match s with [] => None | _ => Some (length s, length s, true) end
  | Cut n => if (0 <? n) && (n <=? length s) then Some (n, length s, true) else None
  end.

Lemma idx_lt b s i : idx b s = Some i -> i < length s.
Proof.
  revert i. induction s as [|x s IH]; intros i E; [discriminate|]. cbn in E |- *. destruct (Byte.eqb x b); [injection E as <-; lia|].
  destruct (idx b s) as [j|] eqn:X; [|discriminate]. injection E as <-. specialize (IH j eq_refl). lia.
Qed.

Theorem dsl_valid sp : Valid (interp sp).
Proof.
  intros s m c k E. destruct sp as [n|b| |n]; unfold interp in E.
  - destruct ((0 <? n) && (n <=? length s)) eqn:X; [|discriminate]. apply andb_true_iff in X as (X1 & X2).
    apply Nat.ltb_lt in X1. apply Nat.leb_le in X2. injection E as <- <- _. lia.
  - destruct (idx b s) as [i|] eqn:X; [|discriminate]. injection E as <- <- _. pose proof (idx_lt b s i X). lia.
  - destruct s as [|x s]; [discriminate|]. injection E as <- <- _. cbn. lia.
  - destruct ((0 <? n) && (n <=? length s)) eqn:X; [|discriminate]. apply andb_true_iff in X as (X1 & X2).
    apply Nat.ltb_lt in X1. apply Nat.leb_le in X2. injection E as <- <- _. lia.
Qed.

Definition mask (D : list byte) (x : byte) : option byte := if existsb (Byte.eqb x) D then Some x else None.
Definition key (D : list byte) (s : bytes) : list (option byte) := map (mask D) s.
Definition SpecIn (D : list byte) (sp : rspec) : Prop := match sp with Delim b => In b D | _ => True end.

Lemma eqb_iff x y : Byte.eqb x y = true <-> x = y.
Proof. split; [apply Byte.byte_dec_bl|apply Byte.byte_dec_lb]. Qed.

Lemma mask_b D b x x' : In b D -> mask D x = mask D x' -> (Byte.eqb x b = Byte.eqb x' b).
Proof.
  intros I E. assert (Mb : existsb (Byte.eqb b) D = true) by (apply existsb_exists; exists b; split; [exact I|apply eqb_iff; reflexivity]).
  unfold mask in E. destruct (Byte.eqb x b) eqn:X, (Byte.eqb x' b) eqn:X'; try reflexivity; exfalso.
  - apply eqb_iff in X. subst x. rewrite Mb in E. destruct (existsb (Byte.eqb x') D); [|discriminate]. injection E as <-.
    rewrite (proj2 (eqb_iff b b) eq_refl) in X'. discriminate.
  - apply eqb_iff in X'. subst x'. rewrite Mb in E. destruct (existsb (Byte.eqb x) D); [|discriminate]. injection E as ->.
    rewrite (proj2 (eqb_iff b b) eq_refl) in X. discriminate.
Qed.

Lemma idx_key D b s s' : In b D -> key D s = key D s' -> idx b s = idx b s'.
Proof.
  intros I. revert s'. induction s as [|x s IH]; intros [|x' s'] E; try discriminate E; [reflexivity|].
  injection E as Ex E. cbn. rewrite (mask_b D b x x' I Ex). destruct (Byte.eqb x' b); [reflexivity|]. rewrite (IH s' E). reflexivity.
Qed.

Lemma key_length D s s' : key D s = key D s' -> length s = length s'.
Proof. intros E. apply (f_equal (@length _)) in E. unfold key in E. rewrite !length_map in E. exact E. Qed.

Lemma interp_keyed D sp s s' : SpecIn D sp -> key D s = key D s' -> interp sp s = interp sp s'.
Proof.
  intros I E. pose proof (key_length D s s' E) as L. destruct sp as [n|b| |n]; cbn.
  - rewrite L. reflexivity.
  - rewrite (idx_key D b s s' I E). reflexivity.
  - destruct s, s'; try discriminate L; [reflexivity|]. rewrite L. reflexivity.
  - rewrite L. reflexivity.
Qed.

Lemma go_keyed D sp : SpecIn D sp -> forall f p s s', key D s = key D s' -> go f (interp sp) p s = go f (interp sp) p s'.
Proof.
  intros I f. induction f as [|f IH]; intros p s s' E; [reflexivity|]. cbn [go]. rewrite (interp_keyed D sp s s' I E).
  destruct (interp sp s') as [((m, c), k)|]; [|reflexivity]. destruct k; [reflexivity|]. f_equal. apply IH.
  unfold key in *. rewrite <- !skipn_map, E. reflexivity.
Qed.

Definition InDSL (D : list byte) (r : rdesc) : Prop := exists sp, SpecIn D sp /\ r = interp sp.

Theorem dsl_keyed D : KeyedBy (InDSL D) (key D).
Proof.
  intros r s s' (sp & I & ->) E. unfold run. rewrite (key_length D s s' E). exact (go_keyed D sp I _ 0 s s' E).
Qed.

Corollary dsl_comp D :
  CompSuffIn (InDSL D) (fun w => (key D (concat w), wmsgs 0 w)) rmarks QCross /\ CompSuffIn (InDSL D) (fun w => (key D (concat w), wmsgs 0 w)) rmarks QEnd.
Proof. exact (keyed_comp _ _ (dsl_keyed D)). Qed.

Ltac byb := rewrite <- ?qcrossb_spec, <- ?qendb_spec; vm_compute; try discriminate; try reflexivity.

Theorem dsl_needs_delims :
  wmsgs 0 [[ax]; [dx]] = wmsgs 0 [[ax]; [ax]] /\ InDSL [dx] (interp (Delim dx)) /\
  QCross (sys [[ax]; [dx]] (interp (Delim dx))) /\ ~ QCross (sys [[ax]; [ax]] (interp (Delim dx))) /\
  forall B (ar : rdesc -> B), ~ CompSuffIn (InDSL [dx]) (fun w => wmsgs 0 w) ar QCross.
Proof.
  assert (Y : QCross (sys [[ax]; [dx]] (interp (Delim dx)))) by byb.
  assert (N : ~ QCross (sys [[ax]; [ax]] (interp (Delim dx)))) by byb.
  assert (I : InDSL [dx] (interp (Delim dx))) by (exists (Delim dx); split; [left; reflexivity|reflexivity]).
  split; [reflexivity|split; [exact I|split; [exact Y|split; [exact N|]]]].
  intros B ar S. apply N. apply (S [[ax]; [dx]] [[ax]; [ax]] _ _ ltac:(repeat constructor; discriminate) ltac:(repeat constructor; discriminate) I I eq_refl eq_refl). exact Y.
Qed.

(** ** JDC15: consumption without message ends *)
Definition cons_only (r : rdesc) (s : bytes) : option (nat * bool) := option_map (fun x => let '(m, c, k) := x in (c, k)) (r s).

Theorem consumption_not_enough :
  (forall s, cons_only (interp (Cut 1)) s = cons_only (interp Whole) s) /\
  QEnd (sys [[ax; ax]] (interp (Cut 1))) /\ ~ QEnd (sys [[ax; ax]] (interp Whole)) /\
  QCross (sys [[ax]; [ax]] (interp Whole)) /\ ~ QCross (sys [[ax]; [ax]] (interp (Cut 1))).
Proof. split; [intros [|x s]; reflexivity|]. repeat split; byb. Qed.

(** ** JDC13: facts about one component *)
Theorem answer_not_rect :
  (~ exists (Fw : list bytes -> Prop) (Fr : rdesc -> Prop), forall w r, WOk w -> Valid r -> (Fw w /\ Fr r <-> QCross (sys w r))) /\
  (~ exists (Fw : list bytes -> Prop) (Fr : rdesc -> Prop), forall w r, WOk w -> Valid r -> (Fw w /\ Fr r <-> QEnd (sys w r))).
Proof.
  assert (Ok : forall w : list bytes, Forall (fun x => x <> []) w -> WOk w) by (intros; assumption).
  split; intros (Fw & Fr & H).
  - assert (A : Fw [[ax]; [dx]] /\ Fr (interp (Delim dx))) by (apply H; [repeat constructor; discriminate|apply dsl_valid|byb]).
    assert (B : Fw [[ax; ax]] /\ Fr (interp (Fixed 1))) by (apply H; [repeat constructor; discriminate|apply dsl_valid|byb]).
    assert (C : QCross (sys [[ax]; [dx]] (interp (Fixed 1)))) by (apply H; [repeat constructor; discriminate|apply dsl_valid|tauto]).
    revert C. byb.
  - assert (A : Fw [[ax; ax]] /\ Fr (interp (Cut 1))) by (apply H; [repeat constructor; discriminate|apply dsl_valid|byb]).
    assert (B : Fw [[ax]; [ax]] /\ Fr (interp Whole)) by (apply H; [repeat constructor; discriminate|apply dsl_valid|byb]).
    assert (C : QEnd (sys [[ax; ax]] (interp Whole))) by (apply H; [repeat constructor; discriminate|apply dsl_valid|tauto]).
    revert C. byb.
Qed.

(** ** JDC18: bounds over an observation that is not sufficient *)
Section Unsound.
  Context {T O : Type} (W : T -> Prop) (alpha : T -> O) (Q : T -> Prop).

  Definition SoundRule (QO : O -> Prop) : Prop := forall lo hi U v, Fits W alpha lo hi U -> Says QO lo hi v -> True_of Q v U.

  Theorem insufficient_unsound : (exists x y, W x /\ W y /\ alpha x = alpha y /\ Q x /\ ~ Q y) -> forall QO, ~ SoundRule QO.
  Proof.
    intros (x & y & Wx & Wy & E & Qx & Ny) QO S.
    assert (N : ~ QO (alpha x)).
    { intros Qo. apply Ny. destruct (S (fun o => o = alpha x) (fun o => o = alpha x) (fun t => t = y) Yes) as (z & -> & Qz).
      - split; [intros t ->; exact Wy|]. split; [intros o ->; exists y; split; [reflexivity|exact (eq_sym E)]|intros o (t & -> & <-); exact (eq_sym E)].
      - exists (alpha x). split; [reflexivity|exact Qo].
      - exact Qz. }
    apply (S (fun _ => False) (fun o => o = alpha x) (fun t => t = x) No).
    - split; [intros t ->; exact Wx|]. split; [intros o []|intros o (t & -> & <-); reflexivity].
    - intros (o & -> & Qo). exact (N Qo).
    - exists x. split; [reflexivity|exact Qx].
  Qed.

  (** JDC-F02: any rule from bounds to a verdict.  Always answering [Open]
      is sound; where the observation merges a violating and a safe
      execution, every sound rule answers [Open]. *)
  Definition Rule : Type := (O -> Prop) -> (O -> Prop) -> ans.
  Definition RuleSound (R : Rule) : Prop := forall lo hi U, Fits W alpha lo hi U -> True_of Q (R lo hi) U.

  Theorem open_rule_sound : RuleSound (fun _ _ => Open).
  Proof. intros lo hi U _. exact I. Qed.

  Theorem merged_open x y : W x -> W y -> alpha x = alpha y -> Q x -> ~ Q y ->
    forall R, RuleSound R -> R (fun o => o = alpha x) (fun o => o = alpha x) = Open.
  Proof.
    intros Wx Wy E Qx Ny R S.
    destruct (R (fun o => o = alpha x) (fun o => o = alpha x)) eqn:V; [exfalso|exfalso|reflexivity].
    - pose proof (S (fun o => o = alpha x) (fun o => o = alpha x) (fun t => t = y)) as K. rewrite V in K.
      destruct K as (z & -> & Qz); [|exact (Ny Qz)].
      split; [intros t ->; exact Wy|]. split; [intros o ->; exists y; split; [reflexivity|exact (eq_sym E)]|intros o (t & -> & <-); exact (eq_sym E)].
    - pose proof (S (fun o => o = alpha x) (fun o => o = alpha x) (fun t => t = x)) as K. rewrite V in K. apply K.
      + split; [intros t ->; exact Wx|]. split; [intros o ->; exists x; split; reflexivity|intros o (t & -> & <-); reflexivity].
      + exists x. split; [reflexivity|exact Qx].
  Qed.
End Unsound.

Theorem t2_if2_unsound QO : ~ SoundRule CReach obs_pair (fun x => QCross (conn_exec x)) QO.
Proof.
  apply insufficient_unsound. exists takes_both, stops_at_1.
  split; [apply reach_close; legal|]. split; [apply reach_close; legal|]. split; [reflexivity|]. split; byb.
Qed.

Corollary if2_open R : RuleSound CReach obs_pair (fun x => QCross (conn_exec x)) R ->
  R (fun o => o = obs_pair takes_both) (fun o => o = obs_pair takes_both) = Open.
Proof.
  apply merged_open with stops_at_1; [apply reach_close; legal|apply reach_close; legal|reflexivity|byb|byb].
Qed.

Corollary t2_t0_exact lo hi U v : Fits CExact obs_pair lo hi U -> Says (fun o => qcrossb (pair_exec o) = true) lo hi v ->
  True_of (fun x => QCross (conn_exec x)) v U.
Proof.
  intros F S. refine (t2_sound _ _ _ _ _ lo hi U v F S). intros x (_ & E). symmetry. exact (proj1 (split_decider x E)).
Qed.
