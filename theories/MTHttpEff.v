(** * MT-F10 (file MTHttpEff): the effective representation boundary of the HTTP research universe

    Four questions are kept apart:
    1. whether the semantic universe has expressive value (MT31–MT40,
       [MTHttpCompose]);
    2. whether its raw objects have an effective representation
       ([MTEffective.RawRep]: list-nat codes decoding exactly to the
       legal compositions);
    3. whether its observational equivalence classes have one;
    4. whether a safety question on an effectively represented universe
       is decidable ([MTEffective.EffectiveCQ]; not addressed here).

    Results.
    - [h1_no_rawrep]: for every criterion, [H1 Q] has no [RawRep].  A raw
      representation must reach every legal context, and the front-end
      parameter [f_early : bytes -> bytes -> bool] ranges over all
      boolean functions; [cantor_retract] diagonalises over the codes
      through the retraction [dec (enc r) = r] of [list nat] into
      [bytes].  Constructive: no excluded middle, no choice, no
      cardinality library.  The obstruction is in the contexts, before
      any implementation, any profile or any criterion.
    - [h1_no_class_code]: no function from [list nat] to components
      reaches every [ICE] class of the domain.  The family [cfam P]
      (a component whose alone port traces end with [BClose] after the
      deliveries [map BDlv r] exactly when [P r]) has one class per
      predicate on [list nat]; the diagonal predicate is negation
      ([iff_not]).  Passing to the quotient does not remove the
      obstruction: level 3 fails as well as level 2.
    - [H1E rf ff Q]: an effective HTTP universe: the buffered back ends
      [MTHttpBuf.bufC] with readers from a code-indexed family [rf], alone
      or behind front ends from a code-indexed family [ff].
      [h1e_rawrep] constructs its [RawRep]; [h1e_legal_embed] and
      [h1e_obs_embed]: its legal compositions are legal in [H1 Q] with
      the same observations, so [H1E] is a sub-universe of [H1] (the
      embedding is the identity on components and contexts).
      [h1e_exact]: every component of [H1E] is security equivalent in
      [H1 Q] to its reader.

    So the HTTP universe splits as the review asks: [H1] (the semantic
    universe: general executions, expressiveness, composition) and
    effective sub-universes such as [H1E] (codes, uniform decision
    procedures), related by an observation-preserving embedding.  [H1]
    itself is not restricted.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd INVCore INVEvent PCCore PCComp
  MTUniverse MTSemantics MTContext MTExpressiveness MTEquivalence MTEffective MTPortTrace MTHttp MTHttpCompose MTHttpBuf.
Import ListNotations.

(** ** Cantor through a retraction *)
Lemma cantor_retract (A B : Type) (enc : A -> B) (dec : B -> A) (g : A -> B -> bool) :
  (forall a, dec (enc a) = a) -> ~ (forall h : B -> bool, exists a, forall x, g a x = h x).
Proof.
  intros DE S. destruct (S (fun x => negb (g (dec x) x))) as (a & H).
  specialize (H (enc a)). rewrite DE in H. destruct (g a (enc a)); discriminate H.
Qed.

Fixpoint enc (l : list nat) : bytes := match l with [] => [] | n :: l => repeat x00 n ++ x01 :: enc l end.
Fixpoint dec (b : bytes) : list nat :=
  match b with
  | [] => []
  | x :: b' => if Byte.eqb x x01 then 0 :: dec b' else match dec b' with [] => [] | n :: l => S n :: l end
  end.

Lemma dec_enc l : dec (enc l) = l.
Proof.
  induction l as [|n l IH]; [reflexivity|]. cbn.
  assert (G : forall k, dec (repeat x00 k ++ x01 :: enc l) = k :: l).
  { induction k as [|k IHk]; [cbn; rewrite IH; reflexivity|cbn; rewrite IHk; reflexivity]. }
  apply G.
Qed.

(** ** Level 2: no raw representation of [H1] *)
Definition early_of (C : hctx) : bytes -> bytes -> bool :=
  match C with CAlone => fun _ _ => false | CFront f => f_early f end.

Theorem h1_no_rawrep (Q : hobs -> Prop) : ~ inhabited (RawRep (H1 Q)).
Proof.
  intros [R]. apply (cantor_retract (list nat) bytes enc dec (fun r x => early_of (rctx R r) x []) dec_enc).
  intros h. set (fd := FP 0 (fun x _ => h x) [] false (fun _ => [])).
  assert (L : @LegalI (H1 Q) (CFront fd) [cdlv] tt) by (apply h1_legal; exists cdlv; split; [reflexivity|exact cdlv_dom]).
  destruct (r_complete R _ _ _ L) as (r & _ & Er & _ & _). exists r. intros x. rewrite Er. reflexivity.
Qed.

(** ** Level 3: no code reaches every [ICE] class *)
Definition cfam (P : list nat -> Prop) : HComp :=
  HC (list nat * bool) bev (fun s => s = ([], false))
    (fun s e s' => match e with
                   | BDlv n => snd s = false /\ s' = (fst s ++ [n], false)
                   | BClose => snd s = false /\ P (fst s) /\ s' = (fst s, true)
                   | _ => False
                   end) (@Some bev) (fun _ => True).

Definition word (r : list nat) : list bev := map BDlv r ++ [BClose].

Lemma cfam_dom P : HDom (cfam P).
Proof. intros s e s' _ _. exact Logic.I. Qed.

Lemma cfam_run P r : forall l, VRun _ _ _ (hstepE (cfam P)) (@Some bev) (l, false) (map BDlv r) (l ++ r, false).
Proof.
  induction r as [|n r IH]; intros l; [rewrite app_nil_r; apply VNil|].
  refine (VVis (l, false) (BDlv n) (BDlv n) (l ++ [n], false) _ _ (conj (conj eq_refl eq_refl) Logic.I) eq_refl _).
  replace (l ++ n :: r) with ((l ++ [n]) ++ r) by (rewrite <- app_assoc; reflexivity). exact (IH (l ++ [n])).
Qed.

Lemma cfam_inv P r : forall l s, VRun _ _ _ (hstepE (cfam P)) (@Some bev) (l, false) (word r) s -> P (l ++ r).
Proof.
  unfold word. induction r as [|n r IH]; intros l s R; cbn in R.
  - destruct (vis_cons _ _ _ _ _ _ _ R) as ([l' b] & ((_ & Pl & _) & _) & _). rewrite app_nil_r. exact Pl.
  - destruct (vis_cons _ _ _ _ _ _ _ R) as ([l' b] & ((_ & E) & _) & R'). injection E as -> ->.
    replace (l ++ n :: r) with ((l ++ [n]) ++ r) by (rewrite <- app_assoc; reflexivity). exact (IH (l ++ [n]) s R').
Qed.

Lemma cfam_word P r : AloneTr (cfam P) (word r) <-> P r.
Proof.
  unfold AloneTr. rewrite fintrace_vrun. split.
  - intros (s0 & s & I0 & R). cbn in I0. subst s0. exact (cfam_inv P r [] s R).
  - intros Pr. exists ([], false), (r, true). split; [reflexivity|]. unfold word.
    apply (vrun_app _ _ _ _ _ _ _ (r, false)); [exact (cfam_run P r [])|].
    exact (VVis (r, false) BClose BClose (r, true) [] (r, true) (conj (conj eq_refl (conj Pr eq_refl)) Logic.I) eq_refl (VNil _)).
Qed.

Lemma iff_not (A : Prop) : ~ (A <-> ~ A).
Proof. intros H. assert (N : ~ A) by (intros a; exact (proj1 H a a)). exact (N (proj2 H N)). Qed.

Theorem h1_no_class_code (Q : hobs -> Prop) :
  ~ exists d : list nat -> HComp, forall c, HDom c -> exists r, ICE (U := H1 Q) (d r) c.
Proof.
  intros (d & S). set (P := fun r => ~ AloneTr (d r) (word r)).
  destruct (S (cfam P) (cfam_dom P)) as (r & I). apply ice_iff_traceeq in I as (_ & _ & T).
  apply (iff_not (AloneTr (d r) (word r))). exact (iff_trans (T (word r)) (cfam_word P r)).
Qed.

(** ** An effective sub-universe *)
Section Eff.
  Variables (rf : nat -> rdr) (ff : nat -> FrontPar) (Q : hobs -> Prop).

  Definition H1E : Universe := {|
    Impl := HComp; InDom := fun c => exists n, c = bufC (rf n); Env := unit; EnvOK := fun _ => True;
    Ctx := hctx; arity := fun _ => 1; LegalCtx := fun C => match C with CAlone => True | CFront f => exists m, f = ff m end;
    ITr := hobs; IExec := fun C cs _ t => match cs with [c] => ctrace c C t | _ => False end;
    Ob := hobs; obsI := fun t => t; Crit := Q |}.

  Definition e_valid (r : list nat) : bool := match r with [k; _; _] => Nat.leb k 1 | _ => false end.
  Definition e_ctx (r : list nat) : hctx := match r with [0; _; _] => CAlone | [_; m; _] => CFront (ff m) | _ => CAlone end.
  Definition e_impl (r : list nat) : list HComp := match r with [_; _; n] => [bufC (rf n)] | _ => [] end.

  Lemma e_sound r : e_valid r = true -> @LegalI H1E (e_ctx r) (e_impl r) tt.
  Proof.
    intros V. destruct r as [|k [|m [|n [|x r]]]]; try discriminate V.
    refine (conj _ (conj (le_n 1) (conj eq_refl (conj _ Logic.I)))).
    - destruct k as [|k]; [exact Logic.I|]. destruct k as [|k]; [exists m; reflexivity|discriminate V].
    - constructor; [exists n; reflexivity|constructor].
  Qed.

  Lemma e_complete C cs e : @LegalI H1E C cs e -> exists r, e_valid r = true /\ e_ctx r = C /\ e_impl r = cs /\ tt = e.
  Proof.
    intros (LC & _ & Len & D & _). destruct cs as [|c [|c' cs]]; try discriminate Len.
    inversion D as [|? ? (n & ->) _]; subst. destruct e.
    destruct C as [|f].
    - exists [0; 0; n]. auto.
    - destruct LC as (m & ->). exists [1; m; n]. auto.
  Qed.

  Definition h1e_rawrep : RawRep H1E := Build_RawRep H1E e_valid e_ctx e_impl (fun _ => tt) e_sound e_complete.

  Theorem h1e_legal_embed C cs e : @LegalI H1E C cs e -> @LegalI (H1 Q) C cs e.
  Proof.
    intros (_ & A & Len & D & Ev). refine (conj Logic.I (conj A (conj Len (conj _ Ev)))).
    clear -D. induction D as [|c cs (n & ->) _ IH]; constructor; [exact (buf_dom (rf n))|exact IH].
  Qed.

  Theorem h1e_obs_embed C cs e o : IObs (U := H1E) C cs e o <-> IObs (U := H1 Q) C cs e o.
  Proof. reflexivity. Qed.

  Theorem h1e_exact c : InDom H1E c -> exists mr, SecEq (U := H1 Q) (PS := P3B Q) c mr.
  Proof. intros (n & ->). exists (rf n). exact (buf_seceq (rf n) Q). Qed.
End Eff.

(** The raw representation of [H1E] is data: [h1e_rawrep] is closed. *)
Example h1e_code_decodes rf ff : e_impl rf [1; 4; 2] = [bufC (rf 2)] /\ e_ctx ff [1; 4; 2] = CFront (ff 4).
Proof. split; reflexivity. Qed.

(** ** MT-F12: indexed, raw-representable, effectively presented

    Four levels, weakest first:
    - [IndexedL U]: some function from codes reaches every domain
      implementation (a mathematical function, no computation asked);
    - [inhabited (RawRep U)]: codes with a boolean validity decode
      exactly to the legal compositions (contexts and environments
      included);
    - effectively presented: a [RawRep] given as a closed, axiom-free
      term whose decoders compute (checked by [vm_compute] examples and
      [Print Assumptions]); this is a property of how the term is
      written, metatheoretic like MT08's decision procedures;
    - decidable: a uniform decision procedure on the codes (MT-IV).

    [rawrep_indexed]: RawRep gives IndexedL when every domain
    implementation sits in some legal one-slot composition.
    [indexed_not_raw]: the converse fails: [H1I rf] (buffered back ends
    from a family, behind every front end) is indexed and has no
    [RawRep], by the diagonal of [h1_no_rawrep] on its contexts.
    [h1e_rawrep] is parametric in [rf] and [ff]: its strength is
    "codes exist for whatever families are given"; the families may be
    arbitrary functions.  [h1c_rawrep] is the instance on the closed
    families [crf] (reject once [n] bytes are in hand, wait before) and
    [cff] (nginx front end with limit [m], no early rejection, no host,
    unbuffered, single part); its decoders run ([h1c_decodes]).
    [h1e_expressive]: on [H1E] the profile space [P3BE] (readers of the
    family) is exactly expressive, with the functional relation that
    sends [bufC (rf n)] to [rf n]. *)
Definition IndexedL (U : Universe) : Prop :=
  exists ix : list nat -> Impl U, forall i, InDom U i -> exists r, ix r = i.

Theorem rawrep_indexed (U : Universe) (R : RawRep U) (i0 : Impl U) :
  (forall i, InDom U i -> exists C e, LegalI (U := U) C [i] e) -> IndexedL U.
Proof.
  intros H. exists (fun r => match rimpl R r with c :: _ => c | [] => i0 end). intros i D.
  destruct (H i D) as (C & e & L). destruct (r_complete R C [i] e L) as (r & _ & _ & Ei & _).
  exists r. rewrite Ei. reflexivity.
Qed.

Section Indexed.
  Variables (rf : nat -> rdr) (Q : hobs -> Prop).

  Definition H1I : Universe := restrict (H1 Q) (fun c => exists n, c = bufC (rf n)).

  Theorem h1i_indexed : IndexedL H1I.
  Proof.
    exists (fun r => bufC (rf (hd 0 r))). intros c (_ & (n & ->)). exists [n]. reflexivity.
  Qed.

  Theorem indexed_not_raw : IndexedL H1I /\ ~ inhabited (RawRep H1I).
  Proof.
    split; [exact h1i_indexed|]. intros [R].
    apply (cantor_retract (list nat) bytes enc dec (fun r x => early_of (rctx R r) x []) dec_enc).
    intros h. set (fd := FP 0 (fun x _ => h x) [] false (fun _ => [])).
    assert (L : @LegalI H1I (CFront fd) [bufC (rf 0)] tt).
    { refine (conj Logic.I (conj (le_n 1) (conj eq_refl (conj _ Logic.I)))).
      constructor; [split; [exact (buf_dom (rf 0))|exists 0; reflexivity]|constructor]. }
    destruct (r_complete R _ _ _ L) as (r & _ & Er & _ & _). exists r. intros x. rewrite Er. reflexivity.
  Qed.
End Indexed.

(** Closed families. *)
Definition crf (n : nat) : rdr := fun x => if Nat.leb n (length x) then MRej else MMore.
Definition cff (m : nat) : FrontPar := FP m (fun _ _ => false) [] false (fun b => [b]).

Definition h1c_rawrep (Q : hobs -> Prop) : RawRep (H1E crf cff Q) := h1e_rawrep crf cff Q.

Definition e_rdr (r : list nat) : rdr := crf (nth 2 r 0).

Example h1c_decodes :
  e_valid [1; 3; 2] = true /\ e_valid [2; 3; 2] = false /\ e_ctx cff [1; 3; 2] = CFront (cff 3) /\
  e_impl crf [1; 3; 2] = [bufC (e_rdr [1; 3; 2])] /\
  e_rdr [1; 3; 2] [x00; x00] = MRej /\ e_rdr [1; 3; 2] [x00] = MMore.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The profile space of [H1E] and its expressiveness. *)
Section EffExpr.
  Variables (rf : nat -> rdr) (ff : nat -> FrontPar) (Q : hobs -> Prop).

  Definition P3BE : ProfileSpace (H1E rf ff Q) :=
    Build_ProfileSpace (H1E rf ff Q) rdr (fun p => exists n, p = rf n) hobs
      (fun C ps _ t => match ps with [p] => ptrace p C t | _ => False end) (fun t => t).

  Definition RE (c : HComp) (p : rdr) : Prop := exists n, c = bufC (rf n) /\ p = rf n.

  Theorem h1e_expressive : Expressive (U := H1E rf ff Q) (PS := P3BE).
  Proof.
    exists RE. split; [intros c (n & ->); exists (rf n), n; auto|split].
    - intros c p (n & _ & ->) _. exists n. reflexivity.
    - intros C cs ps e L F o. destruct L as (_ & _ & Len & _). cbn in Len.
      destruct cs as [|c [|c' cs]]; try discriminate Len.
      inversion F as [|? p ? ps' (n & -> & ->) Fr]; subst. inversion Fr; subst. destruct e. cbn.
      split; intros (t & T & <-); exists t; (split; [|reflexivity]);
        [exact (proj1 (buf_ctx (rf n) C t) T)|exact (proj2 (buf_ctx (rf n) C t) T)].
  Qed.
End EffExpr.
