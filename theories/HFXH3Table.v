(** * HF-X-VI, HFX55 (file HFXH3Table): two dynamic tables built from the
      same encoder instructions
    The encoder's table is built from the instructions it writes, the
    decoder's from those it reads, each from an empty table with a largest
    capacity of its own ([Built]).  The two never see one another.
    - [built_alike]: after the same instructions the two tables are the
      same but for their largest capacity, which decides only whether an
      instruction is taken;
    - [same_entry]: an entry that two tables built from the start of one
      list of instructions both have at an absolute index is the same
      entry, however far apart the two are ([Logged]: every table has the
      list of all entries ever inserted behind it);
    - [count_back]: the encoded Required Insert Count is read back as what
      it was, if the reader's count of insertions is in a window around it
      and the largest capacity is the same ([Window]);
    - [same_section]: a field section that the encoder holds to mean [fs]
      is parsed by the decoder as the same section, and if it is decoded,
      it is decoded to [fs]. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec QpackStatic HFHpackWire HFQpackTable HFQpackSection HFQpackWire HFXH3Units.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The same but for the largest capacity *)
Definition alike (t u : table) := capacity t = capacity u /\ dropped t = dropped u /\ entries t = entries u.

Lemma alike_lookup t u i : alike t u -> lookup t i = lookup u i.
Proof. intros [_ [D E]]. unfold lookup. rewrite D, E. reflexivity. Qed.
Lemma alike_inserted t u : alike t u -> inserted t = inserted u.
Proof. intros [_ [D E]]. unfold inserted. rewrite D, E. reflexivity. Qed.
Lemma alike_ref t u i : alike t u -> encoder_ref t i = encoder_ref u i.
Proof. intros A. unfold encoder_ref. rewrite (alike_inserted _ _ A). destruct (relative _ _); [apply alike_lookup, A|reflexivity]. Qed.
Lemma alike_shrink t u cap av : alike t u -> alike (shrink t cap av) (shrink u cap av).
Proof. intros [C [D E]]. unfold shrink, alike. cbn. rewrite D, E. auto. Qed.

Theorem alike_apply t u c t' u' : alike t u -> apply_instruction t c = Some t' -> apply_instruction u c = Some u' -> alike t' u'.
Proof.
  intros A. pose proof A as [C [D E]]. destruct c as [n|f|st i v|i]; cbn [apply_instruction resolve].
  - destruct (n <=? maximum t); [|discriminate]. destruct (n <=? maximum u); [|discriminate].
    intros H1 H2. injection H1 as <-. injection H2 as <-. apply alike_shrink, A.
  - rewrite C. destruct (cost f <=? capacity u); [|discriminate]. intros H1 H2. injection H1 as <-. injection H2 as <-.
    unfold append. pose proof (alike_shrink _ _ (capacity t) (capacity t - cost f) A) as [_ [D' E']].
    unfold alike. cbn [dropped entries capacity]. rewrite <- C, D', E'. auto.
  - rewrite (alike_ref _ _ _ A). destruct (option_map _ _) as [g|]; [|discriminate]. rewrite C.
    destruct (cost g <=? capacity u); [|discriminate]. intros H1 H2. injection H1 as <-. injection H2 as <-.
    unfold append. pose proof (alike_shrink _ _ (capacity t) (capacity t - cost g) A) as [_ [D' E']].
    unfold alike. cbn [dropped entries capacity]. rewrite <- C, D', E'. auto.
  - rewrite (alike_ref _ _ _ A). destruct (encoder_ref u i) as [g|]; [|discriminate]. rewrite C.
    destruct (cost g <=? capacity u); [|discriminate]. intros H1 H2. injection H1 as <-. injection H2 as <-.
    unfold append. pose proof (alike_shrink _ _ (capacity t) (capacity t - cost g) A) as [_ [D' E']].
    unfold alike. cbn [dropped entries capacity]. rewrite <- C, D', E'. auto.
Qed.

(** ** Built from instructions *)
Inductive Built (t0 : table) : list instruction -> table -> Prop :=
| Bu_none : Built t0 [] t0
| Bu_one cs t c t' : Built t0 cs t -> apply_instruction t c = Some t' -> Built t0 (cs ++ [c]) t'.

Lemma built_last t0 cs c t' : Built t0 (cs ++ [c]) t' -> exists t, Built t0 cs t /\ apply_instruction t c = Some t'.
Proof.
  intros B. inversion B as [E|cs0 t c0 t1 B0 A0 E1 E2].
  - destruct cs; discriminate.
  - apply app_inj_tail in E1 as [<- <-]. eauto.
Qed.
Lemma built_det t0 cs t1 t2 : Built t0 cs t1 -> Built t0 cs t2 -> t1 = t2.
Proof.
  intros A. revert t2. induction A as [|cs t c t' B IH Ap]; intros t2 B2.
  - inversion B2; [reflexivity|]. destruct cs; discriminate.
  - destruct (built_last _ _ _ _ B2) as [u [Bu Au]]. rewrite <- (IH _ Bu) in Au. congruence.
Qed.

Theorem built_alike m1 m2 cs t1 t2 : Built (start m1) cs t1 -> Built (start m2) cs t2 -> alike t1 t2.
Proof.
  intros A. revert t2. induction A as [|cs t c t' B IH Ap]; intros t2 B2.
  - inversion B2 as [|cs0 t c t' B0 A0 E]; [split; auto|]. destruct cs0; discriminate.
  - destruct (built_last _ _ _ _ B2) as [u [Bu Au]]. exact (alike_apply _ _ _ _ _ (IH _ Bu) Ap Au).
Qed.

Lemma built_maximum t0 cs t : Built t0 cs t -> maximum t = maximum t0.
Proof.
  induction 1 as [|cs t c t' B IH Ap]; [reflexivity|]. rewrite <- IH.
  destruct c; cbn [apply_instruction] in Ap.
  - destruct (n <=? maximum t); [|discriminate]. injection Ap as <-. reflexivity.
  - destruct (resolve t (Insert f)) as [g|]; [|discriminate]. destruct (cost g <=? capacity t); [|discriminate]. injection Ap as <-. reflexivity.
  - destruct (resolve t _) as [g|]; [|discriminate]. destruct (cost g <=? capacity t); [|discriminate]. injection Ap as <-. reflexivity.
  - destruct (resolve t _) as [g|]; [|discriminate]. destruct (cost g <=? capacity t); [|discriminate]. injection Ap as <-. reflexivity.
Qed.

(** ** Every entry ever inserted *)
Definition Logged (l : list field) (t : table) := entries t = skipn (dropped t) l /\ dropped t <= length l.

Lemma logged_lookup l t i f : Logged l t -> lookup t i = Some f -> nth_error l i = Some f.
Proof.
  intros [E D]. unfold lookup. destruct (i <? dropped t) eqn:L; [discriminate|]. apply Nat.ltb_ge in L.
  rewrite E, nth_error_skipn. replace (dropped t + (i - dropped t)) with i by lia. auto.
Qed.
Lemma logged_inserted l t : Logged l t -> inserted t = length l.
Proof. intros [E D]. unfold inserted. rewrite E, length_skipn. lia. Qed.
Lemma logged_shrink l t cap av : Logged l t -> Logged l (shrink t cap av).
Proof.
  intros [E D]. unfold shrink, Logged. cbn [entries dropped]. pose proof (minimal_discard av (entries t)) as [N _].
  rewrite E in *. rewrite skipn_skipn. rewrite length_skipn in N. split; [f_equal; lia|lia].
Qed.
Lemma logged_append l t f : Logged l t -> Logged (l ++ [f]) (append t f).
Proof.
  intros G. pose proof (logged_shrink _ _ (capacity t) (capacity t - cost f) G) as [E D].
  unfold append, Logged. cbn [entries dropped]. rewrite E, skipn_app. replace (dropped _ - length l) with 0 by lia.
  rewrite length_app. split; [reflexivity|lia].
Qed.
Lemma logged_apply l t c t' : Logged l t -> apply_instruction t c = Some t' -> exists z, Logged (l ++ z) t'.
Proof.
  intros G. destruct c; cbn [apply_instruction].
  - destruct (n <=? maximum t); [|discriminate]. intros H. injection H as <-. exists []. rewrite app_nil_r. apply logged_shrink, G.
  - destruct (resolve t _) as [g|]; [|discriminate]. destruct (cost g <=? capacity t); [|discriminate]. intros H. injection H as <-. eauto using logged_append.
  - destruct (resolve t _) as [g|]; [|discriminate]. destruct (cost g <=? capacity t); [|discriminate]. intros H. injection H as <-. eauto using logged_append.
  - destruct (resolve t _) as [g|]; [|discriminate]. destruct (cost g <=? capacity t); [|discriminate]. intros H. injection H as <-. eauto using logged_append.
Qed.
Lemma logged_alike l t u : alike t u -> Logged l t -> Logged l u.
Proof. intros [_ [D E]] [E' D']. split; congruence. Qed.

Lemma built_logged m cs t : Built (start m) cs t -> exists l, Logged l t.
Proof.
  induction 1 as [|cs t c t' B IH Ap].
  - exists []. split; reflexivity.
  - destruct IH as [l G]. destruct (logged_apply _ _ _ _ G Ap) as [z G']. eauto.
Qed.
Lemma built_more l t0 cs t ds t' : Logged l t -> Built t0 cs t -> Built t0 (cs ++ ds) t' -> exists z, Logged (l ++ z) t'.
Proof.
  intros G B. revert t'. induction ds as [|d ds IH] using rev_ind; intros t' B'.
  - rewrite app_nil_r in B'. rewrite (built_det _ _ _ _ B' B). exists []. rewrite app_nil_r. exact G.
  - rewrite app_assoc in B'. destruct (built_last _ _ _ _ B') as [u [Bu Au]]. destruct (IH _ Bu) as [z Gz].
    destruct (logged_apply _ _ _ _ Gz Au) as [z' G']. exists (z ++ z'). rewrite app_assoc. exact G'.
Qed.

(** Two tables of two ends, the one built from the start of the
    instructions the other is built from. *)
Theorem same_entry m1 m2 cs ds t u i f g : Built (start m1) cs t -> Built (start m2) (cs ++ ds) u ->
  lookup t i = Some f -> lookup u i = Some g -> f = g.
Proof.
  intros B1 B2 L1 L2. destruct (built_logged _ _ _ B1) as [l G].
  assert (B2' : exists v, Built (start m2) cs v) by (clear -B2; revert B2; generalize u; induction ds as [|d ds IH] using rev_ind; intros w B;
    [rewrite app_nil_r in B; eauto|rewrite app_assoc in B; destruct (built_last _ _ _ _ B) as [v [Bv _]]; exact (IH _ Bv)]).
  destruct B2' as [v Bv]. pose proof (logged_alike _ _ _ (built_alike _ _ _ _ _ B1 Bv) G) as Gv.
  destruct (built_more _ _ _ _ _ _ Gv Bv B2) as [z Gu].
  apply (logged_lookup _ _ _ _ G) in L1. apply (logged_lookup _ _ _ _ Gu) in L2.
  rewrite (nth_error_app1 _ _ (proj1 (nth_error_Some l i) ltac:(congruence))) in L2. congruence.
Qed.

Corollary same_entry_either m1 m2 a b t u i f g : Built (start m1) a t -> Built (start m2) b u ->
  (exists ds, b = a ++ ds) \/ (exists ds, a = b ++ ds) -> lookup t i = Some f -> lookup u i = Some g -> f = g.
Proof.
  intros B1 B2 [[ds ->]|[ds ->]] L1 L2.
  - exact (same_entry _ _ _ _ _ _ _ _ _ B1 B2 L1 L2).
  - symmetry. exact (same_entry _ _ _ _ _ _ _ _ _ B2 B1 L2 L1).
Qed.

(** ** The Required Insert Count read back *)
Definition Window (m total r : nat) := r = 0 \/ (32 <= m /\ total < r + m / 32 /\ r <= total + m / 32).

Lemma encode_back m total r : 32 <= m -> 0 < r -> total < r + m / 32 -> r <= total + m / 32 ->
  reconstruct m total (encode_required m r) = Some r.
Proof.
  intros M R W1 W2. set (k := m / 32) in *. assert (K : 1 <= k) by (subst k; apply (Nat.div_le_lower_bound m 32 1); lia).
  unfold encode_required, reconstruct. fold k. replace (r =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  set (P := 2 * k). assert (PP : 0 < P) by lia.
  pose proof (Nat.mod_upper_bound r P ltac:(lia)) as Rm.
  replace (r mod P <? P) with true by (symmetry; apply Nat.ltb_lt; lia).
  pose proof (Nat.div_mod r P ltac:(lia)) as Dr. pose proof (Nat.div_mod (total + k) P ltac:(lia)) as Db.
  pose proof (Nat.mod_upper_bound (total + k) P ltac:(lia)) as Bm.
  set (q := r / P) in *. set (B := (total + k) / P) in *. set (res := r mod P) in *. set (b0 := (total + k) mod P) in *.
  assert (Q : q = B \/ S q = B).
  { assert (L1 : q * P < (B + 1) * P) by nia. assert (L2 : (B - 1) * P < (q + 1) * P) by nia.
    apply Nat.mul_lt_mono_pos_r in L1; [|lia]. apply Nat.mul_lt_mono_pos_r in L2; [|lia]. lia. }

  destruct Q as [<-|<-].
  - replace (total + k <? q * P + res) with false by (symmetry; apply Nat.ltb_ge; lia).
    replace (q * P + res =? 0) with false by (symmetry; apply Nat.eqb_neq; lia). f_equal. lia.
  - replace (total + k <? S q * P + res) with true by (symmetry; apply Nat.ltb_lt; nia).
    replace (S q * P + res - P =? 0) with false by (symmetry; apply Nat.eqb_neq; nia). f_equal. nia.
Qed.

(** What one end reads back of the count is the count. *)
Lemma reconstruct_code m total e r : reconstruct m total e = Some r -> e = encode_required m r.
Proof.
  unfold reconstruct, encode_required. destruct e as [|res]; [intros H; injection H as <-; reflexivity|].
  set (k := m / 32). set (P := 2 * k). destruct (res <? P) eqn:L; [|discriminate]. apply Nat.ltb_lt in L.
  set (cand := (total + k) / P * P + res).
  intros H. destruct ((if total + k <? cand then cand - P else cand) =? 0) eqn:Z; [discriminate|]. injection H as <-.
  apply Nat.eqb_neq in Z. replace (_ =? 0) with false by (symmetry; apply Nat.eqb_neq; exact Z). f_equal.
  assert (C : (total + k) / P * P = P * ((total + k) / P)) by lia.
  destruct (total + k <? cand) eqn:T.
  - apply Nat.ltb_lt in T. subst cand. assert (1 <= (total + k) / P).
    { destruct ((total + k) / P) eqn:Q; [|lia]. lia. }
    replace ((total + k) / P * P + res - P) with (res + ((total + k) / P - 1) * P) by nia.
    rewrite Nat.Div0.mod_add. symmetry. apply Nat.mod_small. exact L.
  - subst cand. rewrite Nat.add_comm, Nat.Div0.mod_add. symmetry. apply Nat.mod_small. exact L.
Qed.

Lemma window_back m1 m2 t1 t2 e r : reconstruct m1 t1 e = Some r -> (m1 = m2 /\ Window m2 t2 r) -> reconstruct m2 t2 e = Some r.
Proof.
  intros A [<- W]. destruct r as [|r].
  - apply (proj1 (zero_code _ _ _)) in A. rewrite A. reflexivity.
  - destruct W as [W|[M [W1 W2]]]; [discriminate|].
    rewrite (reconstruct_code _ _ _ _ A). apply encode_back; lia.
Qed.

(** ** One section, two ends *)
Lemma lines_free p k x ls : read_lines p k x = Some ls -> read_lines unlimited k x = Some ls.
Proof.
  revert x ls. induction k as [|k IH]; intros x ls; destruct x as [|b xs]; cbn [read_lines]; try congruence.
  intros H. destruct (read_line p (b :: xs)) as [[l rest]|] eqn:E; [|discriminate].
  assert (E' : read_line unlimited (b :: xs) = Some (l, rest)).
  { revert E. unfold read_line. destruct (flag b 7); [|destruct (flag b 6); [|destruct (flag b 5); [|destruct (flag b 4)]]];
      unfold index_line, name_line, literal_line.
    - destruct (number p 6 _) as [z|] eqn:N; [|discriminate]. rewrite (number_free _ _ _ _ N). auto.
    - destruct (number p 4 _) as [[i mid]|] eqn:N; [|discriminate]. rewrite (number_free _ _ _ _ N).
      destruct (literal p 7 mid) as [z|] eqn:L; [|discriminate]. rewrite (literal_free _ _ _ _ L). auto.
    - destruct (literal p 3 _) as [[n mid]|] eqn:L; [|discriminate]. rewrite (literal_free _ _ _ _ L).
      destruct (literal p 7 mid) as [z|] eqn:L2; [|discriminate]. rewrite (literal_free _ _ _ _ L2). auto.
    - destruct (number p 4 _) as [z|] eqn:N; [|discriminate]. rewrite (number_free _ _ _ _ N). auto.
    - destruct (number p 3 _) as [[i mid]|] eqn:N; [|discriminate]. rewrite (number_free _ _ _ _ N).
      destruct (literal p 7 mid) as [z|] eqn:L; [|discriminate]. rewrite (literal_free _ _ _ _ L). auto. }
  rewrite E'. destruct (read_lines p k rest) as [ls'|] eqn:R; [|discriminate]. rewrite (IH _ _ R). exact H.
Qed.

Lemma parse_free p t id x s : parse_section p t id x = Some s -> parse_section unlimited t id x = Some s.
Proof.
  unfold parse_section. destruct (number p 8 x) as [[e [|b tail]]|] eqn:N; try discriminate.
  rewrite (number_free _ _ _ _ N). destruct (reconstruct _ _ _) as [c|]; [|discriminate].
  destruct (number p 7 (b :: tail)) as [[d rest]|] eqn:N2; [|discriminate]. rewrite (number_free _ _ _ _ N2).
  destruct (section_base _ _ _) as [b'|]; [|discriminate]. destruct (read_lines p _ rest) as [ls|] eqn:L; [|discriminate].
  rewrite (lines_free _ _ _ _ L). auto.
Qed.

(** The decoder parses the encoder's octets to the encoder's section, as
    long as it reads the count back. *)
Theorem same_parse p1 p2 t u id x s s' : parse_section p1 t id x = Some s -> parse_section p2 u id x = Some s' ->
  maximum t = maximum u /\ Window (maximum u) (inserted u) (ric s) -> s' = s.
Proof.
  intros A B W. apply parse_free in A, B. revert A B. unfold parse_section.
  destruct (number unlimited 8 x) as [[e [|b tail]]|]; try discriminate.
  destruct (reconstruct (maximum t) (inserted t) e) as [c|] eqn:R1; [|discriminate].
  destruct (number unlimited 7 (b :: tail)) as [[d rest]|]; [|discriminate].
  destruct (section_base c _ _) as [b'|] eqn:SB; [|discriminate]. destruct (read_lines _ _ rest) as [ls|]; [|discriminate].
  intros H. injection H as <-. cbn [ric] in W. rewrite (window_back _ _ _ _ _ _ R1 W). rewrite SB.
  intros H. injection H as <-. reflexivity.
Qed.

Lemma same_expand t u b ls fs fs' : (forall i f g, lookup t i = Some f -> lookup u i = Some g -> f = g) ->
  expand t b ls = Some fs -> expand u b ls = Some fs' -> fs' = fs.
Proof.
  intros S. revert fs fs'. induction ls as [|l ls IH]; intros fs fs'; cbn [expand].
  - congruence.
  - destruct (materialize t b l) as [f|] eqn:M1; [|discriminate]. destruct (expand t b ls) as [r1|] eqn:E1; [|discriminate].
    destruct (materialize u b l) as [g|] eqn:M2; [|discriminate]. destruct (expand u b ls) as [r2|] eqn:E2; [|discriminate].
    intros H1 H2. injection H1 as <-. injection H2 as <-. f_equal; [|exact (IH _ _ eq_refl eq_refl)].
    destruct l as [r|nv r v|nv f0]; cbn [materialize] in M1, M2.
    + destruct r as [i|i|i]; cbn [fetch] in M1, M2; try congruence.
      all: destruct (dynamic_index b _) as [a|]; [|discriminate]; exact (eq_sym (S _ _ _ M1 M2)).
    + destruct (fetch t b r) as [f1|] eqn:F1; [|discriminate]. destruct (fetch u b r) as [g1|] eqn:F2; [|discriminate].
      cbn in M1, M2. injection M1 as <-. injection M2 as <-.
      assert (f1 = g1); [|subst; reflexivity].
      destruct r as [i|i|i]; cbn [fetch] in F1, F2; try congruence.
      all: destruct (dynamic_index b _) as [a|]; [|discriminate]; exact (S _ _ _ F1 F2).
    + congruence.
Qed.

(** A decoded section is decoded to what the encoder meant. *)
Theorem same_fields t u policy s fs fs' : (forall i f g, lookup t i = Some f -> lookup u i = Some g -> f = g) ->
  expand t (base s) (lines s) = Some fs -> decode_section u policy s = Decoded fs' -> fs' = fs.
Proof.
  intros S E D. unfold decode_section in D.
  destruct (inserted u <? ric s); [discriminate|]. destruct (_ || _); [discriminate|].
  destruct (expand u (base s) (lines s)) as [r|] eqn:E2; [|discriminate]. injection D as <-.
  exact (same_expand _ _ _ _ _ _ S E E2).
Qed.
