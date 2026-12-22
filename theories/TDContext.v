(** * TD12-TD17 (file TDContext): contextual equivalence and restricted contexts

    Which writers may one observation identify, once the readers it must
    serve are fixed?  docs/td-ii-a-v1.md.  No candidate is defined and no
    frozen definition is changed.

    - TD12, TD13, abstract section [Context]: objects, contexts, a family of
      questions.  [Eqv R F]: no context of [R] tells two objects apart by a
      question of [F].  [eqv_mono]: more contexts or questions, a finer
      relation; [eqv_union].  Systems (sets of objects): [sys_single],
      [sys_pointwise]; the converse fails ([sys_not_pointwise]).
    - TD14.  [quot_least]: every sufficient pair of observations refines the
      two equivalences; [quot_suff]: any pair that refines them is
      sufficient.  [finite_rep]: for a finite list of contexts and decidable
      questions the quotient has a computable representation.
      [ctx_dec_wlem]: deciding the relation for every class of readers gives
      weak excluded middle.
    - TD15, the synthetic language.  [dsl_merges], [dsl_not_coarsest]: for
      every set of delimiters, the known sufficient observation (key and
      boundaries) is strictly finer than the quotient.  [dsl_dec]: the
      quotient relation is decidable.
    - TD16, TD17.  [len_merges], [len_forgets]: with a length-field reader
      added the quotient still merges boundaries, and bytes that are neither
      delimiters nor length bytes.  [Stream]: readers whose decision depends
      only on the bytes they take, and that skip nothing.  [stream_merges]:
      the quotient is not the identity, so [TDAudit.comp_ctx] does not hold
      for this class.  [probes_bytes], [stream_bytes]: it still keeps every
      byte of a writer of two messages; the only premise is that the class
      contains a reader that takes exactly a given string ([Probes]).
      [keyed_ctx]: readers that see the bytes through a key forget the rest.
      [one_reader]: no merge survives the addition of every valid reader.
    - TD-F01.  [cuts_not_bytes]: in the Node.js model the number of
      messages is not a function of the bytes.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes MTSufficiency JDDomain JDProfile JCLocal JCComp TDAudit NodeReq.
Import ListNotations.

(** ** Objects and contexts *)
Section Context.
  Context {W R I : Type} (ans : I -> W -> R -> Prop).

  Definition Eqv (C : R -> Prop) (F : I -> Prop) (w w' : W) : Prop := forall i r, F i -> C r -> (ans i w r <-> ans i w' r).
  Definition EqvR (D : W -> Prop) (F : I -> Prop) (r r' : R) : Prop := forall i w, F i -> D w -> (ans i w r <-> ans i w r').

  Theorem eqv_equiv C F : (forall w, Eqv C F w w) /\ (forall w w', Eqv C F w w' -> Eqv C F w' w) /\
    (forall w w' w'', Eqv C F w w' -> Eqv C F w' w'' -> Eqv C F w w'').
  Proof.
    split; [intros w i r _ _; reflexivity|]. split; [intros w w' H i r Fi Cr; symmetry; exact (H i r Fi Cr)|].
    intros w w' w'' H K i r Fi Cr. rewrite (H i r Fi Cr). exact (K i r Fi Cr).
  Qed.

  (** TD13 *)
  Theorem eqv_mono (C C' : R -> Prop) (F F' : I -> Prop) w w' : (forall r, C r -> C' r) -> (forall i, F i -> F' i) ->
    Eqv C' F' w w' -> Eqv C F w w'.
  Proof. intros HC HF H i r Fi Cr. exact (H i r (HF i Fi) (HC r Cr)). Qed.

  Theorem eqv_union (C C' : R -> Prop) F w w' : Eqv (fun r => C r \/ C' r) F w w' <-> Eqv C F w w' /\ Eqv C' F w w'.
  Proof.
    split; [intros H; split; intros i r Fi Cr; apply (H i r Fi); auto|]. intros (H & K) i r Fi [Cr|Cr]; [exact (H i r Fi Cr)|exact (K i r Fi Cr)].
  Qed.

  (** TD14: existence.  The relations are the least information, up to
      refinement, whatever the observations are. *)
  Definition Suff2 {A B} (D : W -> Prop) (C : R -> Prop) (F : I -> Prop) (aw : W -> A) (ar : R -> B) : Prop :=
    forall i w w' r r', F i -> D w -> D w' -> C r -> C r' -> aw w = aw w' -> ar r = ar r' -> (ans i w r <-> ans i w' r').

  Theorem quot_least {A B} D C F (aw : W -> A) (ar : R -> B) : Suff2 D C F aw ar ->
    (forall w w', D w -> D w' -> aw w = aw w' -> Eqv C F w w') /\ (forall r r', C r -> C r' -> ar r = ar r' -> EqvR D F r r').
  Proof. intros S. split; [intros w w' Dw Dw' E i r Fi Cr|intros r r' Cr Cr' E i w Fi Dw]; apply S; auto. Qed.

  Theorem quot_suff {A B} (D : W -> Prop) (C : R -> Prop) F (aw : W -> A) (ar : R -> B) :
    (forall w w', D w -> D w' -> aw w = aw w' -> Eqv C F w w') -> (forall r r', C r -> C r' -> ar r = ar r' -> EqvR D F r r') ->
    Suff2 D C F aw ar.
  Proof. intros Hw Hr i w w' r r' Fi Dw Dw' Cr Cr' Ew Er. rewrite (Hw w w' Dw Dw' Ew i r Fi Cr). exact (Hr r r' Cr Cr' Er i w' Fi Dw'). Qed.

  (** TD14: a representation, when contexts and questions are listed. *)
  Theorem finite_rep (dec : I -> W -> R -> bool) (rs : list R) (qs : list I) :
    (forall i w r, dec i w r = true <-> ans i w r) ->
    forall w w', map (fun i => map (dec i w) rs) qs = map (fun i => map (dec i w') rs) qs <-> Eqv (fun r => In r rs) (fun i => In i qs) w w'.
  Proof.
    intros Hd w w'. rewrite map_ext_in_iff. split.
    - intros H i r Fi Cr. pose proof (proj1 map_ext_in_iff (H i Fi) r Cr) as E. rewrite <- !Hd, E. reflexivity.
    - intros H i Fi. apply map_ext_in. intros r Cr. specialize (H i r Fi Cr). rewrite <- !Hd in H.
      destruct (dec i w r), (dec i w' r); try reflexivity; [symmetry; apply H; reflexivity|apply H; reflexivity].
  Qed.

  (** TD12: systems. *)
  Definition SysEqv (C : R -> Prop) (F : I -> Prop) (U U' : W -> Prop) : Prop :=
    forall i r, F i -> C r -> ((exists w, U w /\ ans i w r) <-> (exists w, U' w /\ ans i w r)).

  Theorem sys_single C F w w' : SysEqv C F (eq w) (eq w') <-> Eqv C F w w'.
  Proof.
    split; intros H i r Fi Cr; specialize (H i r Fi Cr).
    - split; intros A; [destruct (proj1 H (ex_intro _ w (conj eq_refl A))) as (x & -> & B)|destruct (proj2 H (ex_intro _ w' (conj eq_refl A))) as (x & -> & B)]; exact B.
    - split; intros (x & <- & A); [exists w'|exists w]; (split; [reflexivity|]); apply H, A.
  Qed.

  Theorem sys_pointwise C F (U U' : W -> Prop) : (forall w, U w -> exists w', U' w' /\ Eqv C F w w') -> (forall w', U' w' -> exists w, U w /\ Eqv C F w w') ->
    SysEqv C F U U'.
  Proof.
    intros H K i r Fi Cr. split; intros (x & Ux & A).
    - destruct (H x Ux) as (y & Uy & E). exists y. split; [exact Uy|apply (E i r Fi Cr), A].
    - destruct (K x Ux) as (y & Uy & E). exists y. split; [exact Uy|apply (E i r Fi Cr), A].
  Qed.
End Context.

(** ** Components of D1 *)
Inductive goal := GCross | GEnd.
Definition gans (q : goal) (w : list bytes) (r : rdesc) : Prop := match q with GCross => QCross (sys w r) | GEnd => QEnd (sys w r) end.
Definition gdec (q : goal) (w : list bytes) (r : rdesc) : bool := match q with GCross => qcrossb (sys w r) | GEnd => qendb (sys w r) end.
Definition both : goal -> Prop := fun _ => True.
Definition CtxW (C : rdesc -> Prop) : list bytes -> list bytes -> Prop := Eqv gans C both.

Lemma gdec_spec q w r : gdec q w r = true <-> gans q w r.
Proof. destruct q; [apply qcrossb_spec|apply qendb_spec]. Qed.

Lemma ctx_bool C w w' : (forall r, C r -> qcrossb (sys w r) = qcrossb (sys w' r) /\ qendb (sys w r) = qendb (sys w' r)) -> CtxW C w w'.
Proof. intros H i r _ Cr. destruct (H r Cr) as (A & B). rewrite <- !gdec_spec. destruct i; cbn [gdec]; [rewrite A|rewrite B]; reflexivity. Qed.

(** [comp_ctx] in these terms: all valid readers, the identity. *)
Corollary valid_identity w w' : WOk w -> WOk w' -> 2 <= length w -> CtxW Valid w w' -> w = w'.
Proof. intros O O' L H. apply comp_ctx; auto. intros r V. exact (H GCross r I V). Qed.

(** No merge survives the addition of every valid reader, one at a time. *)
Corollary one_reader (C : rdesc -> Prop) w w' : WOk w -> WOk w' -> 2 <= length w -> w <> w' ->
  ~ (forall r0, Valid r0 -> CtxW (fun r => C r \/ r = r0) w w').
Proof. intros O O' L N H. apply N, (valid_identity w w' O O' L). intros i r Fi V. exact (H r V i r Fi (or_intror eq_refl)). Qed.

(** The execution level is coarser: the same boundaries, told apart by a component. *)
Theorem exec_not_comp : wmsgs 0 [[ax]; [dx]] = wmsgs 0 [[ax]; [ax]] /\ ~ CtxW Valid [[ax]; [dx]] [[ax]; [ax]].
Proof.
  split; [reflexivity|]. intros H. assert (E : [[ax]; [dx]] = [[ax]; [ax]]); [|discriminate E].
  apply valid_identity; [repeat constructor; discriminate|repeat constructor; discriminate|cbn; lia|exact H].
Qed.

(** Equal answers of two systems do not match their members. *)
Theorem sys_not_pointwise : let U := fun w => w = [[ax]; [ax]] \/ w = [[ax; ax]] in let U' := fun w => w = [[ax]; [ax]] in
  let C := fun r => r = interp Whole in
  SysEqv gans C (fun q => q = GCross) U U' /\ ~ (forall w, U w -> exists w', U' w' /\ Eqv gans C (fun q => q = GCross) w w').
Proof.
  cbn. assert (Y : QCross (sys [[ax]; [ax]] (interp Whole))) by (apply qcrossb_spec; reflexivity).
  assert (N : ~ QCross (sys [[ax; ax]] (interp Whole))) by (rewrite <- qcrossb_spec; discriminate). split.
  - intros i r -> ->. split; intros _; exists [[ax]; [ax]]; auto.
  - intros H. destruct (H _ (or_intror eq_refl)) as (w' & -> & E). apply N, (E GCross _ eq_refl eq_refl), Y.
Qed.

(** Deciding the relation for an arbitrary class of readers. *)
Theorem ctx_dec_wlem : (forall C : rdesc -> Prop, (forall r, C r -> Valid r) -> forall w w', CtxW C w w' \/ ~ CtxW C w w') ->
  forall P : Prop, ~ P \/ ~ ~ P.
Proof.
  intros D P. destruct (D (fun r => P /\ r = interp Whole) ltac:(intros r (_ & ->); apply dsl_valid) [[ax]; [ax]] [[ax; ax]]) as [Y|N].
  - left. intros p. pose proof (proj1 (Y GCross _ I (conj p eq_refl))) as K. cbn in K. rewrite <- !qcrossb_spec in K. discriminate (K eq_refl).
  - right. intros Np. apply N. intros i r _ (p & _). destruct (Np p).
Qed.

(** ** TD15: the synthetic language *)
Definition u3 : list bytes := [[ax; ax]; [ax; ax]; [ax; ax; ax; ax]].
Definition v3 : list bytes := [[ax; ax]; [ax; ax; ax; ax]; [ax; ax]].
Lemma uv_facts : WOk u3 /\ WOk v3 /\ concat u3 = concat v3 /\ wmsgs 0 u3 <> wmsgs 0 v3 /\ u3 <> v3 /\ 2 <= length u3.
Proof. repeat split; try (repeat constructor; discriminate); try discriminate; cbn; lia. Qed.

Theorem dsl_merges D : CtxW (InDSL D) u3 v3.
Proof.
  apply ctx_bool. intros r (sp & _ & ->). destruct sp as [n|b| |n].
  - do 9 (destruct n as [|n]; [split; reflexivity|]). split; reflexivity.
  - destruct b; split; reflexivity.
  - split; reflexivity.
  - do 9 (destruct n as [|n]; [split; reflexivity|]). split; reflexivity.
Qed.

(** The sufficient observation of [JCComp.dsl_comp] is not the coarsest. *)
Theorem dsl_not_coarsest D :
  Suff2 gans WOk (InDSL D) both (fun w => (key D (concat w), wmsgs 0 w)) rmarks /\
  exists w w', WOk w /\ WOk w' /\ CtxW (InDSL D) w w' /\ (key D (concat w), wmsgs 0 w) <> (key D (concat w'), wmsgs 0 w').
Proof.
  split.
  - intros i w w' r r' _ O O' Cr Cr' Ew Er. destruct (dsl_comp D) as (A & B). destruct i; [apply A|apply B]; auto.
  - destruct uv_facts as (O & O' & _ & N & _). exists u3, v3. split; [exact O|]. split; [exact O'|]. split; [apply dsl_merges|].
    intros E. apply N. exact (f_equal snd E).
Qed.

(** Specifications beyond the length of the input read nothing. *)
Definition specs (D : list byte) (N : nat) : list rspec := Whole :: map Delim D ++ map Fixed (List.seq 0 (S N)) ++ map Cut (List.seq 0 (S N)).

Lemma run_none r s : r s = None -> run r s = [].
Proof. intros E. unfold run. destruct (length s); [reflexivity|]. cbn [go]. rewrite E. reflexivity. Qed.

Lemma specs_enough D N sp : SpecIn D sp -> exists sp', In sp' (specs D N) /\ SpecIn D sp' /\
  forall s, length s <= N -> run (interp sp) s = run (interp sp') s.
Proof.
  intros H. unfold specs.
  assert (Seq : forall n, n <= N -> In n (List.seq 0 (S N))) by (intros n L; apply in_seq; lia).
  assert (Big : forall n (s : bytes), N < n -> length s <= N -> (0 <? n) && (n <=? length s) = false).
  { intros n s L Ls. apply andb_false_iff. right. apply Nat.leb_gt. lia. }
  destruct sp as [n|b| |n].
  - destruct (le_lt_dec n N) as [L|L].
    + exists (Fixed n). split; [right; apply in_or_app; right; apply in_or_app; left; apply in_map, Seq, L|]. auto.
    + exists (Fixed 0). split; [right; apply in_or_app; right; apply in_or_app; left; apply in_map, Seq; lia|]. split; [exact I|].
      intros s Ls. rewrite !run_none; [reflexivity|reflexivity|]. unfold interp. rewrite (Big n s L Ls). reflexivity.
  - exists (Delim b). split; [right; apply in_or_app; left; apply in_map, H|]. auto.
  - exists Whole. split; [left; reflexivity|]. auto.
  - destruct (le_lt_dec n N) as [L|L].
    + exists (Cut n). split; [right; apply in_or_app; right; apply in_or_app; right; apply in_map, Seq, L|]. auto.
    + exists (Cut 0). split; [right; apply in_or_app; right; apply in_or_app; right; apply in_map, Seq; lia|]. split; [exact I|].
      intros s Ls. rewrite !run_none; [reflexivity|reflexivity|]. unfold interp. rewrite (Big n s L Ls). reflexivity.
Qed.

Definition same_on (w w' : list bytes) (sp : rspec) : bool :=
  Bool.eqb (qcrossb (sys w (interp sp))) (qcrossb (sys w' (interp sp))) && Bool.eqb (qendb (sys w (interp sp))) (qendb (sys w' (interp sp))).

Theorem dsl_check D w w' : forallb (same_on w w') (specs D (max (length (concat w)) (length (concat w')))) = true <-> CtxW (InDSL D) w w'.
Proof.
  rewrite forallb_forall. split.
  - intros H. apply ctx_bool. intros r (sp & Sp & ->).
    destruct (specs_enough D (max (length (concat w)) (length (concat w'))) sp Sp) as (sp' & I' & _ & E).
    specialize (H sp' I'). apply andb_true_iff in H as (A & B). apply eqb_prop in A, B. unfold sys in *. rewrite !E by lia. auto.
  - intros H sp Isp. assert (Sp : SpecIn D sp).
    { unfold specs in Isp. destruct Isp as [<-|X]; [exact I|]. apply in_app_or in X as [X|X].
      - apply in_map_iff in X as (b & <- & Ib). exact Ib.
      - apply in_app_or in X as [X|X]; apply in_map_iff in X as (n & <- & _); exact I. }
    pose proof (fun q => H q (interp sp) I (ex_intro _ sp (conj Sp eq_refl))) as K. pose proof (K GCross) as A. pose proof (K GEnd) as B.
    cbn in A, B. rewrite <- !qcrossb_spec in A. rewrite <- !qendb_spec in B. unfold same_on.
    apply andb_true_iff. split; apply eqb_true_iff.
    + destruct (qcrossb (sys w _)), (qcrossb (sys w' _)); try reflexivity; [symmetry; apply A; reflexivity|apply A; reflexivity].
    + destruct (qendb (sys w _)), (qendb (sys w' _)); try reflexivity; [symmetry; apply B; reflexivity|apply B; reflexivity].
Qed.

Corollary dsl_dec D w w' : { CtxW (InDSL D) w w' } + { ~ CtxW (InDSL D) w w' }.
Proof.
  destruct (forallb (same_on w w') (specs D (max (length (concat w)) (length (concat w'))))) eqn:E; [left; apply dsl_check, E|right].
  intros H. apply dsl_check in H. congruence.
Qed.

(** A larger class, a strictly finer relation (TD13). *)
Theorem mono_strict : CtxW (InDSL []) [[ax]; [dx]] [[ax]; [ax]] /\ ~ CtxW (InDSL [dx]) [[ax]; [dx]] [[ax]; [ax]] /\
  forall r, InDSL [] r -> InDSL [dx] r.
Proof.
  split; [apply dsl_check; vm_compute; reflexivity|]. split; [intros H; apply dsl_check in H; vm_compute in H; discriminate H|].
  intros r (sp & Sp & ->). exists sp. split; [|reflexivity]. destruct sp; try exact I. destruct Sp.
Qed.

(** ** TD16, TD17: a length field *)
(** The first byte counts the bytes that follow it. *)
Definition lenb : rdesc := fun s =>
  match s with
  | [] => None
  | x :: _ => let n := S (N.to_nat (Byte.to_N x)) in if n <=? length s then Some (n, n, false) else None
  end.
Definition WithLen (D : list byte) (r : rdesc) : Prop := InDSL D r \/ r = lenb.

Lemma lenb_valid : Valid lenb.
Proof.
  intros s m c k E. unfold lenb in E. destruct s as [|x s]; [discriminate|].
  destruct (S (N.to_nat (Byte.to_N x)) <=? length (x :: s)) eqn:L; [|discriminate]. apply Nat.leb_le in L. injection E as <- <- _. lia.
Qed.

Theorem len_merges D : CtxW (WithLen D) u3 v3.
Proof. apply eqv_union. split; [apply dsl_merges|]. apply ctx_bool. intros r ->. split; vm_compute; reflexivity. Qed.

Definition one : byte := Byte.x01.
Theorem len_forgets D a b : ~ In a D -> ~ In b D -> CtxW (WithLen D) [[one; a]; [one; a]] [[one; b]; [one; b]].
Proof.
  intros Na Nb. assert (M : forall x, ~ In x D -> mask D x = None).
  { intros x N. unfold mask. destruct (existsb (Byte.eqb x) D) eqn:E; [|reflexivity]. apply existsb_exists in E as (y & I' & E').
    apply eqb_iff in E'. subst y. contradiction. }
  apply eqv_union. split.
  - intros i r _ Cr. destruct (dsl_comp D) as (A & B).
    assert (O : forall x, WOk [[one; x]; [one; x]]) by (intros x; repeat constructor; discriminate).
    assert (E : (key D (concat [[one; a]; [one; a]]), wmsgs 0 [[one; a]; [one; a]]) = (key D (concat [[one; b]; [one; b]]), wmsgs 0 [[one; b]; [one; b]])).
    { cbn. rewrite (M a Na), (M b Nb). reflexivity. }
    destruct i; [apply A|apply B]; auto.
  - apply ctx_bool. intros r ->. split; reflexivity.
Qed.

(** ** TD16, TD17: readers that decide on what they take *)
Definition Stream (r : rdesc) : Prop := Valid r /\ forall s m c k, r s = Some (m, c, k) ->
  (k = false -> c = m) /\ forall s', firstn c s' = firstn c s -> c <= length s' -> r s' = Some (m, c, k).

Fixpoint an (n : nat) : bytes := match n with 0 => [] | S n => ax :: an n end.
Lemma an_length n : length (an n) = n. Proof. induction n; cbn; auto. Qed.
Lemma an_firstn c n : c <= n -> firstn c (an n) = an c.
Proof. revert n. induction c as [|c IH]; intros [|n] L; cbn; try reflexivity; [lia|]. rewrite IH by lia. reflexivity. Qed.
Lemma an_skipn c n : skipn c (an n) = an (n - c).
Proof. revert n. induction c as [|c IH]; intros [|n]; cbn; try reflexivity. apply IH. Qed.

Lemma go_an (r r' : rdesc) n : (forall j, j <= n -> r (an j) = r' (an j)) -> forall f p q, q <= n -> go f r p (an q) = go f r' p (an q).
Proof.
  intros A. induction f as [|f IH]; intros p q L; [reflexivity|]. cbn [go]. rewrite (A q L).
  destruct (r' (an q)) as [((m, c), k)|]; [|reflexivity]. destruct k; [reflexivity|]. f_equal. rewrite an_skipn. apply IH. lia.
Qed.

(** On one repeated byte such a reader takes blocks of one length, or one block. *)
Lemma stream_unary r n : Stream r -> run r (an n) = [] \/
  (exists m c, 0 < m /\ m <= c /\ c <= n /\ run r (an n) = [(0, m, c)]) \/
  (exists m, 0 < m /\ run r (an n) = run (interp (Fixed m)) (an n)).
Proof.
  intros (V & H). destruct (r (an n)) as [((m, c), k)|] eqn:E; [|left; apply run_none, E]. right.
  destruct (V _ _ _ _ E) as (L1 & L2 & L3). rewrite an_length in L3. destruct (H _ _ _ _ E) as (G & P). destruct k.
  - left. exists m, c. repeat split; auto. apply run_one; [exact E|rewrite an_length; lia].
  - right. exists m. split; [exact L1|]. specialize (G eq_refl). subst c.
    assert (A : forall j, j <= n -> r (an j) = interp (Fixed m) (an j)).
    { intros j Lj. unfold interp. rewrite an_length. replace (0 <? m) with true by (symmetry; apply Nat.ltb_lt; exact L1). cbn [andb].
      destruct (Nat.leb_spec m j) as [Lm|Lm].
      - apply P; [rewrite !an_firstn by lia; reflexivity|rewrite an_length; exact Lm].
      - destruct (r (an j)) as [((m', c'), k')|] eqn:Ej; [|reflexivity]. exfalso. destruct (V _ _ _ _ Ej) as (M1 & M2 & M3). rewrite an_length in M3.
        destruct (H _ _ _ _ Ej) as (_ & P'). specialize (P' (an n)). rewrite !an_firstn, an_length in P' by lia. rewrite (P' eq_refl ltac:(lia)) in E.
        injection E as -> -> _. lia. }
    unfold run. rewrite an_length. exact (go_an r _ n A n 0 n (le_n _)).
Qed.

Theorem stream_merges : CtxW Stream u3 v3.
Proof.
  apply ctx_bool. intros r Sr. unfold sys. replace (concat u3) with (an 8) by reflexivity. replace (concat v3) with (an 8) by reflexivity.
  destruct (stream_unary r 8 Sr) as [-> |[(m & c & L1 & L2 & L3 & ->)|(m & L & ->)]].
  - split; reflexivity.
  - do 9 (destruct m as [|m]; [split; reflexivity|]). lia.
  - do 9 (destruct m as [|m]; [split; reflexivity|]). split; reflexivity.
Qed.

(** Takes [x] when the input starts with it, and closes. *)
Definition probe (x : bytes) : rdesc := fun s =>
  if list_eq_dec Byte.byte_eq_dec (firstn (length x) s) x then match x with [] => None | _ => Some (length x, length x, true) end else None.
Definition Probes (C : rdesc -> Prop) : Prop := forall x, C (probe x).

Lemma probe_run x s : run (probe x) s <> [] -> firstn (length x) s = x /\ 0 < length x /\ run (probe x) s = [(0, length x, length x)].
Proof.
  intros H. destruct (probe x s) as [((m, c), k)|] eqn:E; [|rewrite run_none in H by exact E; congruence]. pose proof E as E0. unfold probe in E.
  destruct (list_eq_dec _ _ x) as [P|]; [|discriminate]. destruct x as [|y x]; [discriminate|]. injection E as <- <- <-.
  split; [exact P|]. split; [cbn; lia|]. apply run_one; [exact E0|]. destruct s; [discriminate P|cbn; lia].
Qed.

Lemma probe_stream x : Stream (probe x).
Proof.
  split.
  - intros s m c k E. unfold probe in E. destruct (list_eq_dec _ _ x) as [P|]; [|discriminate]. destruct x as [|y x]; [discriminate|].
    injection E as <- <- _. split; [cbn; lia|]. split; [lia|]. apply (f_equal (@length _)) in P. rewrite length_firstn in P. cbn [length] in *. lia.
  - intros s m c k E. pose proof E as E0. unfold probe in E. destruct (list_eq_dec _ _ x) as [P|]; [|discriminate]. destruct x as [|y x]; [discriminate|].
    injection E as <- <- <-. split; [discriminate|]. intros s' Es _. unfold probe. cbn [length] in *. rewrite Es, P. destruct (list_eq_dec _ (y :: x) (y :: x)); [reflexivity|congruence].
Qed.

Lemma probe_whole w : WOk w -> 2 <= length w -> QCross (sys w (probe (concat w))).
Proof.
  intros O L. destruct w as [|x [|y w]]; [cbn in L; lia|cbn in L; lia|]. inversion O as [|? ? Nx O1]; subst. inversion O1 as [|? ? Ny _]; subst.
  assert (Px : 0 < length x) by (destruct x; [congruence|cbn; lia]). assert (Py : 0 < length y) by (destruct y; [congruence|cbn; lia]).
  set (s := concat (x :: y :: w)). assert (Ls : length x < length s) by (unfold s; cbn; rewrite !length_app; lia).
  assert (R : run (probe s) s = [(0, length s, length s)]).
  { apply run_one; [|lia]. unfold probe. rewrite firstn_all. destruct (list_eq_dec _ s s); [|congruence]. destruct s; [cbn in Ls; lia|reflexivity]. }
  unfold sys. fold s. rewrite R. exists 0, (length s), (length s). split; [left; reflexivity|]. intros a b [E|I'] (Ea & Lb).
  - injection E as <- <-. lia.
  - pose proof (wchain_low _ _ _ _ (wmsgs_chain (0 + length x) (y :: w) O1) I'). lia.
Qed.

(** A class that contains the probes keeps every byte. *)
Theorem probes_bytes C w w' : Probes C -> WOk w -> WOk w' -> 2 <= length w -> Eqv gans C (fun q => q = GCross) w w' -> concat w = concat w'.
Proof.
  intros P O O' L H. assert (K : forall r, C r -> (QCross (sys w r) <-> QCross (sys w' r))) by (intros r Cr; exact (H GCross r eq_refl Cr)).
  pose proof (proj1 (K _ (P (concat w))) (probe_whole w O L)) as Y.
  assert (F : forall x v, QCross (sys v (probe x)) -> firstn (length x) (concat v) = x /\ (length x <= length (concat v))).
  { intros x v (s & m & c & I' & _). cbn [rd sys] in I'. destruct (probe_run x (concat v)) as (E & _); [intros E; rewrite E in I'; destruct I'|].
    split; [exact E|]. apply (f_equal (@length _)) in E. rewrite length_firstn in E. lia. }
  destruct (F _ _ Y) as (E1 & L1). assert (L' : 2 <= length w').
  { destruct w' as [|y [|z w']]; [| |cbn; lia]; exfalso.
    - cbn in L1. pose proof (probe_whole w O L) as (s & m & c & I' & _). cbn [rd sys] in I'. destruct (concat w); [destruct I'|cbn in L1; lia].
    - destruct Y as (s & m & c & I' & N). cbn [rd wr sys] in I', N. destruct (probe_run (concat w) (concat [y])) as (_ & _ & R); [intros E; rewrite E in I'; destruct I'|].
      rewrite R in I'. destruct I' as [E|[]]. injection E as <- <- <-. apply (N 0 (0 + length y)); [left; reflexivity|]. split; [reflexivity|].
      cbn in L1 |- *. rewrite app_nil_r in L1. exact L1. }
  pose proof (proj2 (K _ (P (concat w'))) (probe_whole w' O' L')) as Y'. destruct (F _ _ Y') as (_ & L2).
  rewrite firstn_all2 in E1 by lia. symmetry. exact E1.
Qed.

Corollary stream_bytes {A B} (aw : list bytes -> A) (ar : rdesc -> B) : CompSuffIn Stream aw ar QCross ->
  forall w w', WOk w -> WOk w' -> 2 <= length w -> aw w = aw w' -> concat w = concat w'.
Proof.
  intros S w w' O O' L E. apply (probes_bytes Stream); auto; [exact probe_stream|]. intros q r -> Cr. exact (S w w' r r O O' Cr Cr E eq_refl).
Qed.

(** Readers that see the bytes through a key. *)
Theorem keyed_ctx {K} C (k : bytes -> K) w w' : KeyedBy C k -> WOk w -> WOk w' -> k (concat w) = k (concat w') -> wmsgs 0 w = wmsgs 0 w' -> CtxW C w w'.
Proof.
  intros H O O' Ek Ew i r _ Cr. destruct (keyed_comp C k H) as (A & B). destruct i; [apply A|apply B]; auto; rewrite Ek, Ew; reflexivity.
Qed.

(** ** TD-F01 *)
Theorem cuts_not_bytes : ~ exists f : bytes -> nat, forall reads, length (node_msgs false reads) = f (concat reads).
Proof.
  intros (f & H). destruct node_dev_upgrade_split as (A & B & _). pose proof (H [w_upg ++ w_next]) as X. pose proof (H [w_upg; w_next]) as Y.
  rewrite A in X. rewrite B in Y. cbn [concat] in X, Y. rewrite app_nil_r in X, Y. congruence.
Qed.
