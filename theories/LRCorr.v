(** * LR05, LR06, LR08, LR09 (file LRCorr): correspondences with known theory

    docs/lr-v1.md.  Small checked statements behind the correspondence
    records of evidence/lr/round-1/correspondence.json.  They relate
    definitions of this repository to textbook notions; none is claimed as
    new mathematics, and no frozen definition is changed.

    - Abstract interpretation.  [Cl a X]: the executions of [W] with the
      same observation as one of [X], the closure of the partition induced
      by [a] ([cl_closure]).  [suff_forward]: observation sufficiency is
      "the property is a fixed point of the closure" (completeness for a
      constant); [suff_backward]: it is also backward completeness of
      [fun X => X /\ Q].  [shell_family]: for a family of properties and no
      operation, the coarsest sufficient kernel is agreement on the
      answers, so completeness alone selects nothing beyond the answers.
      With operations: [stable_forward], stability of the kernel is forward
      completeness for every preimage; [nerode_coarsest], the coarsest
      stable sufficient relation is agreement after every sequence of
      operations.  [suff_not_stable]: in the synthetic system sufficiency
      holds and stability fails.
    - Codes.  [first_prefix_free]: the form of [TDAlpha.rfc_code] is the
      prefix property; [rfc_prefix_free].  [Code]: the first message is
      unique among streams of the language; [code_factorisation]: unique
      decodability.  [Serves]: a reader that meets [Reads] and refuses no
      stream of the language.  [silent_reads]: with refusal, [Reads] puts
      no condition on the language; [serves_iff_code]: without, exactly
      unique decodability; [stream_iff_prefix]: for readers that decide on
      what they take, exactly the prefix property.  [code_no_stream]: the
      last two differ.  [rfc_served]: the RFC language has such a reader.
    - Contracts.  [writes_adjoint]: a set of writers meets a language iff
      the messages it uses are in it, so a contract sees a writer only
      through those messages.  [covered_set]: some contract covers the
      writers and a reader iff the reader is safe with every sequence of
      the messages they use ([TDContract.covered_iff] for a set).
    - Explanations.  [strong_iff], [weak_iff]: [MTJoint.Strong] is a known
      conclusion, a non-empty set of interpretations, and a certain
      verdict; [MTJoint.Weak] a possible one.  [empty_certain],
      [certain_consistent]: what non-emptiness rules out.
      [certain_shrink], [possible_grow]: more facts keep certainty and may
      lose possibility.
    - Profiles.  [v1_moore]: the languages of Profile v1 are closed under
      finite intersection, relative to the largest one.  [v3_galois]: the
      machines of Profile v3 ordered by trace inclusion have a best
      abstraction [gen] of every set of traces; [v3_gen]: it adds exactly
      the prefixes, so the domain of all machines approximates nothing but
      prefix closure.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec PSRealize MTSufficiency MTPropExpr ILCode JCLocal JCComp TDContext TDJoint TDLayer
  TDContract TDAlpha TDAlphaDef JDDomain H1Infer BehaviourOrder Approximation MeetClosure.
From FvHttp Require MTJoint P3Core P3Compose.
Import ListNotations.

Local Lemma firstn_app_len (u v : bytes) : firstn (length u) (u ++ v) = u.
Proof. rewrite firstn_app, Nat.sub_diag, firstn_all. apply app_nil_r. Qed.
Local Lemma skipn_app_len (u v : bytes) : skipn (length u) (u ++ v) = v.
Proof. rewrite skipn_app, Nat.sub_diag, skipn_all. reflexivity. Qed.

(** ** Abstract interpretation *)
Section Closure.
  Variables (T O : Type) (W : T -> Prop) (a : T -> O).

  Definition Cl (X : T -> Prop) (x : T) : Prop := W x /\ DiaW W a X (a x).

  Theorem cl_closure :
    (forall X x, W x -> X x -> Cl X x) /\
    (forall X Y, (forall x, X x -> Y x) -> forall x, Cl X x -> Cl Y x) /\
    (forall X x, Cl (Cl X) x <-> Cl X x).
  Proof.
    split; [|split].
    - intros X x Wx Xx. split; [exact Wx|]. exists x. auto.
    - intros X Y H x (Wx & y & Wy & E & Xy). split; [exact Wx|]. exists y. auto.
    - intros X x. split.
      + intros (Wx & y & _ & E & _ & z & Wz & E' & Xz). split; [exact Wx|]. exists z.
        repeat split; [exact Wz| |exact Xz]. congruence.
      + intros (Wx & y & Wy & E & Xy). split; [exact Wx|]. exists y. repeat split; auto. exists y. auto.
  Qed.

  Theorem suff_forward Q : ObsSufficient T O W a Q <-> forall x, W x -> (Cl Q x <-> Q x).
  Proof.
    rewrite obs_sufficient_iff. split.
    - intros H x Wx. split.
      + intros (_ & y & Wy & E & Qy). exact (proj1 (H y x Wy Wx E) Qy).
      + intros Qx. exact (proj1 cl_closure Q x Wx Qx).
    - intros H. assert (K : forall u v, W u -> W v -> a u = a v -> Q u -> Q v).
      { intros u v Wu Wv E Qu. apply (H v Wv). split; [exact Wv|]. exists u. auto. }
      intros u v Wu Wv E. split; apply K; auto.
  Qed.

  (** The outer closure only sees elements of [W], so [X] is taken inside
      [W]. *)
  Theorem suff_backward Q :
    ObsSufficient T O W a Q <->
    forall X x, (forall y, X y -> W y) ->
      (Cl (fun y => X y /\ Q y) x <-> Cl (fun y => Cl X y /\ Q y) x).
  Proof.
    rewrite obs_sufficient_iff. split.
    - intros H X x XW. split.
      + apply (proj1 (proj2 cl_closure)). intros y (Xy & Qy). split; [|exact Qy].
        apply (proj1 cl_closure); auto.
      + intros (Wx & y & Wy & E & (_ & z & Wz & E' & Xz) & Qy). split; [exact Wx|].
        exists z. repeat split; [exact Wz|congruence|exact Xz|]. exact (proj2 (H z y Wz Wy E') Qy).
    - intros H. assert (K : forall u v, W u -> W v -> a u = a v -> Q u -> Q v).
      { intros u v Wu Wv E Qu.
        assert (C : Cl (fun y => Cl (eq v) y /\ Q y) v).
        { split; [exact Wv|]. exists u. repeat split; auto. exists v. auto. }
        apply H in C; [|intros y <-; exact Wv]. destruct C as (_ & z & _ & _ & <- & Qv). exact Qv. }
      intros u v Wu Wv E. split; apply K; auto.
  Qed.

  (** A family of properties and no operation: the answers are enough, and
      every sufficient observation refines them. *)
  Theorem shell_family (J : Type) (Qf : J -> T -> Prop) :
    (forall j, ObsSufficient T O W a (Qf j)) <->
    (forall x y, W x -> W y -> a x = a y -> forall j, Qf j x <-> Qf j y).
  Proof.
    split.
    - intros H x y Wx Wy E j. exact (proj1 (obs_sufficient_iff _ _ _ _ _) (H j) x y Wx Wy E).
    - intros H j. apply obs_sufficient_iff. intros x y Wx Wy E. exact (H x y Wx Wy E j).
  Qed.

  (** Operations on executions. *)
  Variables (K : Type) (op : K -> T -> T).

  Definition Stable (R : T -> T -> Prop) : Prop :=
    forall k x y, W x -> W y -> W (op k x) -> W (op k y) -> R x y -> R (op k x) (op k y).

  Definition Closed (X : T -> Prop) : Prop := forall x, W x -> Cl X x -> X x.

  Theorem stable_forward : (forall k x, W x -> W (op k x)) ->
    (Stable (fun x y => a x = a y) <-> forall k X, Closed X -> Closed (fun x => X (op k x))).
  Proof.
    intros WO. split.
    - intros S k X CX x Wx (_ & y & Wy & E & Xy). apply CX; [auto|]. split; [auto|].
      exists (op k y). split; [auto|]. split; [|exact Xy]. exact (S k y x Wy Wx (WO k y Wy) (WO k x Wx) E).
    - intros H k x y Wx Wy _ _ E. symmetry.
      apply (H k (fun z => a z = a (op k x))) with (x := y).
      + intros z _ (_ & u & _ & E' & Eu). congruence.
      + exact Wy.
      + split; [exact Wy|]. exists x. auto.
  Qed.

  Definition ops (ks : list K) (x : T) : T := fold_left (fun t k => op k t) ks x.

  Definition Nerode (J : Type) (Qf : J -> T -> Prop) (x y : T) : Prop :=
    forall ks j, Qf j (ops ks x) <-> Qf j (ops ks y).

  Theorem nerode_coarsest (J : Type) (Qf : J -> T -> Prop) : (forall k x, W x -> W (op k x)) ->
    Stable (Nerode J Qf) /\
    (forall x y, Nerode J Qf x y -> forall j, Qf j x <-> Qf j y) /\
    (forall R, Stable R -> (forall x y, W x -> W y -> R x y -> forall j, Qf j x <-> Qf j y) ->
       forall x y, W x -> W y -> R x y -> Nerode J Qf x y).
  Proof.
    intros WO. split; [|split].
    - intros k x y _ _ _ _ H ks. exact (H (k :: ks)).
    - intros x y H. exact (H []).
    - intros R S RQ x y Wx Wy Rxy ks. revert x y Wx Wy Rxy.
      induction ks as [|k ks IH]; intros x y Wx Wy Rxy; [exact (RQ x y Wx Wy Rxy)|].
      apply (IH (op k x) (op k y)); auto.
  Qed.
End Closure.

(** Sufficiency without stability, on the executions of JD-Core. *)
Theorem suff_not_stable :
  let ans := fun e => (qcrossb e, qendb e) in
  ObsSufficient exec (bool * bool) Legal ans QCross /\ ObsSufficient exec (bool * bool) Legal ans QEnd /\
  ~ Stable exec Legal (nat * nat) (fun x e => ext e x) (fun e e' => ans e = ans e').
Proof.
  cbn zeta. split; [|split].
  - exists (fun o => fst o = true). intros e _. cbn [fst]. symmetry. apply qcrossb_spec.
  - exists (fun o => snd o = true). intros e _. cbn [snd]. symmetry. apply qendb_spec.
  - intros S. destruct answers_not_ext as (La & Lb & E & La' & Lb' & Na & Yb).
    pose proof (S (2, 2) ea eb La Lb La' Lb' E) as X. cbv beta in X. injection X as X _.
    apply Na, qcrossb_spec. rewrite X. apply qcrossb_spec. exact Yb.
Qed.

(** ** Codes *)
Definition FirstUnique (M : bytes -> Prop) : Prop :=
  forall x y ts us, M x -> M y -> x ++ ts = y ++ us -> x = y.

Theorem first_prefix_free M : FirstUnique M <-> BPrefixFree M.
Proof.
  split.
  - intros H x y s Mx My E. assert (x = y) as <-.
    { apply (H x y s []); auto. rewrite app_nil_r. exact E. }
    apply (app_inv_head x). rewrite app_nil_r. exact E.
  - intros H x y ts us Mx My E. destruct (app_eq_app _ _ _ _ E) as (l & [(A & _)|(A & _)]).
    + assert (l = []) as -> by (apply (H y x l); auto). rewrite A. apply app_nil_r.
    + assert (l = []) as -> by (apply (H x y l); auto). rewrite A. symmetry. apply app_nil_r.
Qed.

Corollary rfc_prefix_free : BPrefixFree RfcMsg.
Proof. apply first_prefix_free. exact rfc_code. Qed.

Definition Code (M : bytes -> Prop) : Prop :=
  forall x y ts us, M x -> M y -> Forall M ts -> Forall M us -> concat (x :: ts) = concat (y :: us) -> x = y.

Theorem prefix_code M : BPrefixFree M -> Code M.
Proof. intros H x y ts us Mx My _ _ E. exact (proj2 (first_prefix_free M) H x y _ _ Mx My E). Qed.

Theorem code_factorisation M : Lang M ->
  (Code M <-> forall ws ws', Forall M ws -> Forall M ws' -> concat ws = concat ws' -> ws = ws').
Proof.
  intros L. split.
  - intros H ws. induction ws as [|x ws IH]; intros [|y ws'] F F' E.
    + reflexivity.
    + inversion_clear F' as [|? ? My _]. destruct y; [destruct (L _ My eq_refl)|discriminate E].
    + inversion_clear F as [|? ? Mx _]. destruct x; [destruct (L _ Mx eq_refl)|discriminate E].
    + inversion_clear F as [|? ? Mx Fs]. inversion_clear F' as [|? ? My Fs'].
      pose proof (H x y ws ws' Mx My Fs Fs' E) as <-. f_equal. apply IH; auto.
      cbn [concat] in E. exact (app_inv_head x _ _ E).
  - intros H x y ts us Mx My Fs Fu E.
    assert (X : x :: ts = y :: us) by (apply H; auto). injection X. auto.
Qed.

(** [Reads], and no stream of the language refused. *)
Definition Serves (M : bytes -> Prop) (r : rdesc) : Prop :=
  forall x ts, M x -> Forall M ts -> exists c k, r (concat (x :: ts)) = Some (length x, c, k).

Theorem serves_reads M r :
  Serves M r <-> Reads M r /\ forall x ts, M x -> Forall M ts -> r (concat (x :: ts)) <> None.
Proof.
  split.
  - intros H. split; intros x ts Mx F; destruct (H x ts Mx F) as (c & k & ->); [reflexivity|discriminate].
  - intros (H & N) x ts Mx F. specialize (H x ts Mx F). specialize (N x ts Mx F).
    destruct (r (concat (x :: ts))) as [[[m c] k]|]; [|congruence]. subst m. eauto.
Qed.

Theorem silent_reads M : Reads M silent.
Proof. intros x ts _ _. exact I. Qed.

Theorem serves_code M r : Serves M r -> Code M.
Proof.
  intros H x y ts us Mx My Ft Fu E.
  destruct (H x ts Mx Ft) as (c & k & A). destruct (H y us My Fu) as (c' & k' & B).
  rewrite E, B in A. injection A as A _ _. cbn [concat] in E.
  apply (f_equal (firstn (length x))) in E. rewrite firstn_app_len in E. rewrite <- A in E.
  rewrite firstn_app_len in E. exact E.
Qed.

Theorem stream_prefix M r : Stream r -> Serves M r -> BPrefixFree M.
Proof.
  intros (V & S) H x y s Mx My E.
  destruct (H x [] Mx (Forall_nil _)) as (c & k & A). destruct (H y [] My (Forall_nil _)) as (c' & k' & B).
  cbn [concat] in A, B. rewrite app_nil_r in A, B.
  destruct (V _ _ _ _ A) as (_ & L1 & L2). assert (c = length x) as -> by lia.
  destruct (S _ _ _ _ A) as (_ & X). assert (C : r y = Some (length x, length x, k)).
  { apply X; [|rewrite <- E, length_app; lia]. rewrite <- E, firstn_app_len, firstn_all. reflexivity. }
  rewrite C in B. injection B as B _ _. rewrite <- E, length_app in B. destruct s; [reflexivity|cbn in B; lia].
Qed.

(** The converses, for a language with a Boolean membership test. *)
Section Readers.
  Variables (M : bytes -> Prop) (mb : bytes -> bool).
  Hypothesis (mb_ok : forall x, mb x = true <-> M x) (L : Lang M).

  (** Smallest [n] in [i, i + f) that [t] accepts. *)
  Fixpoint least (t : nat -> bool) (f i : nat) : option nat :=
    match f with 0 => None | S f => if t i then Some i else least t f (S i) end.

  Lemma least_some t f : forall i n, least t f i = Some n ->
    i <= n < i + f /\ t n = true /\ forall j, i <= j < n -> t j = false.
  Proof.
    induction f as [|f IH]; intros i n H; [discriminate|]. cbn [least] in H. destruct (t i) eqn:E.
    - injection H as <-. repeat split; [lia|lia|exact E|lia].
    - apply IH in H. destruct H as (A & B & C). repeat split; [lia|lia|exact B|].
      intros j Hj. destruct (Nat.eq_dec j i) as [->|]; [exact E|]. apply C. lia.
  Qed.

  Lemma least_none t f : forall i, least t f i = None -> forall j, i <= j < i + f -> t j = false.
  Proof.
    induction f as [|f IH]; intros i H j Hj; [lia|]. cbn [least] in H. destruct (t i) eqn:E; [discriminate|].
    destruct (Nat.eq_dec j i) as [->|]; [exact E|]. apply (IH (S i) H). lia.
  Qed.

  Lemma least_intro t f i n : i <= n < i + f -> t n = true -> (forall j, i <= j < n -> t j = false) ->
    least t f i = Some n.
  Proof.
    intros R T F. destruct (least t f i) as [n'|] eqn:E.
    - apply least_some in E. destruct E as (A & B & C). f_equal.
      destruct (lt_eq_lt_dec n n') as [[X|X]|X]; [|lia|].
      + rewrite C in T by lia. discriminate.
      + rewrite F in B by lia. discriminate.
    - rewrite (least_none _ _ _ E n R) in T. discriminate.
  Qed.

  (** Shortest message at the front. *)
  Definition front : rdesc := fun s =>
    match least (fun n => mb (firstn n s)) (length s) 1 with Some n => Some (n, n, false) | None => None end.

  (** Is [s] a sequence of messages? *)
  Fixpoint split (f : nat) (s : bytes) : bool :=
    match s with
    | [] => true
    | _ => match f with
           | 0 => false
           | S f => existsb (fun n => mb (firstn n s) && split f (skipn n s)) (List.seq 1 (length s))
           end
    end.

  Lemma split_ok f : forall s, length s <= f -> (split f s = true <-> exists ts, Forall M ts /\ concat ts = s).
  Proof.
    induction f as [|f IH]; intros s Hs.
    - destruct s; [|cbn in Hs; lia]. split; [exists []; auto|reflexivity].
    - destruct s as [|b s']; [split; [exists []; auto|reflexivity]|]. set (s := b :: s') in *.
      change (split (S f) s) with
        (existsb (fun n => mb (firstn n s) && split f (skipn n s)) (List.seq 1 (length s))).
      rewrite existsb_exists. split.
      + intros (n & In & H). apply in_seq in In. apply andb_true_iff in H. destruct H as (A & B).
        apply IH in B; [|rewrite length_skipn; lia]. destruct B as (ts & F & E).
        exists (firstn n s :: ts). split; [constructor; [apply mb_ok, A|exact F]|].
        cbn [concat]. rewrite E. apply firstn_skipn.
      + intros ([|x ts] & F & E); [discriminate E|]. inversion_clear F as [|? ? Mx Ft]. cbn [concat] in E.
        assert (Lx : 0 < length x) by (destruct x; [destruct (L _ Mx eq_refl)|cbn; lia]).
        assert (Ls : length s = length x + length (concat ts)) by (rewrite <- E; apply length_app).
        exists (length x). split; [apply in_seq; lia|]. rewrite <- E, firstn_app_len, skipn_app_len.
        apply andb_true_iff. split; [apply mb_ok, Mx|]. apply IH; [lia|]. eauto.
  Qed.

  Definition whole : rdesc := fun s =>
    match least (fun n => mb (firstn n s) && split (length s) (skipn n s)) (length s) 1 with
    | Some n => Some (n, n, false) | None => None
    end.

  Lemma front_valid : Valid front /\ Tight front.
  Proof.
    split.
    - intros s m c k E. unfold front in E. destruct (least _ _ _) as [n|] eqn:H; [|discriminate].
      injection E as <- <- <-. apply least_some in H. lia.
    - intros s m c k E _. unfold front in E. destruct (least _ _ _); [|discriminate]. congruence.
  Qed.

  Lemma front_stream : Stream front.
  Proof.
    split; [apply front_valid|]. intros s m c k E. split; [exact (proj2 front_valid s m c k E)|].
    intros s' F Ls. unfold front in *. destruct (least _ (length s) _) as [n|] eqn:H; [|discriminate].
    injection E as <- <- <-. apply least_some in H. destruct H as (A & B & C).
    assert (P : forall j, j <= n -> firstn j s' = firstn j s).
    { intros j Hj. rewrite <- (Nat.min_l j n) by exact Hj. rewrite <- !firstn_firstn. f_equal. exact F. }
    rewrite (least_intro _ (length s') 1 n); [reflexivity|lia| |].
    - rewrite P by lia. exact B.
    - intros j Hj. rewrite P by lia. apply C. exact Hj.
  Qed.

  Theorem front_serves : BPrefixFree M -> Serves M front.
  Proof.
    intros PF x ts Mx _. exists (length x), false. unfold front. cbn [concat].
    assert (Lx : 0 < length x) by (destruct x; [destruct (L _ Mx eq_refl)|cbn; lia]).
    rewrite (least_intro _ _ 1 (length x)); [reflexivity|rewrite length_app; lia| |].
    - rewrite firstn_app_len. apply mb_ok, Mx.
    - intros j Hj. destruct (mb (firstn j (x ++ concat ts))) eqn:E; [|reflexivity]. apply mb_ok in E.
      rewrite firstn_app, (proj2 (Nat.sub_0_le j (length x))), app_nil_r in E by lia.
      pose proof (PF _ x (skipn j x) E Mx (firstn_skipn j x)) as X.
      apply (f_equal (@length byte)) in X. rewrite length_skipn in X. cbn in X. lia.
  Qed.

  Lemma whole_valid : Valid whole /\ Tight whole.
  Proof.
    split.
    - intros s m c k E. unfold whole in E. destruct (least _ _ _) as [n|] eqn:H; [|discriminate].
      injection E as <- <- <-. apply least_some in H. lia.
    - intros s m c k E _. unfold whole in E. destruct (least _ _ _); [|discriminate]. congruence.
  Qed.

  Theorem whole_serves : Code M -> Serves M whole.
  Proof.
    intros CM x ts Mx Ft. exists (length x), false. unfold whole. set (s := concat (x :: ts)).
    assert (Lx : 0 < length x) by (destruct x; [destruct (L _ Mx eq_refl)|cbn; lia]).
    assert (Ls : length s = length x + length (concat ts)) by (unfold s; cbn [concat]; apply length_app).
    assert (Sx : firstn (length x) s = x) by (unfold s; cbn [concat]; apply firstn_app_len).
    assert (Rx : skipn (length x) s = concat ts) by (unfold s; cbn [concat]; apply skipn_app_len).
    rewrite (least_intro _ _ 1 (length x)); [reflexivity|lia| |].
    - rewrite Sx, Rx. apply andb_true_iff. split; [apply mb_ok, Mx|]. apply split_ok; [lia|]. eauto.
    - intros j Hj. match goal with |- ?b = false => destruct b eqn:E end; [|reflexivity].
      apply andb_true_iff in E. destruct E as (A & B). apply mb_ok in A.
      apply split_ok in B; [|rewrite length_skipn; lia]. destruct B as (us & Fu & Eu).
      assert (X : x = firstn j s).
      { apply (CM x (firstn j s) ts us Mx A Ft Fu). fold s. cbn [concat]. rewrite Eu. symmetry. apply firstn_skipn. }
      apply (f_equal (@length byte)) in X. rewrite length_firstn in X. lia.
  Qed.

  Theorem serves_iff_code : (exists r, Valid r /\ Tight r /\ Serves M r) <-> Code M.
  Proof.
    split.
    - intros (r & _ & _ & H). exact (serves_code M r H).
    - intros H. exists whole. split; [apply whole_valid|]. split; [apply whole_valid|]. apply whole_serves, H.
  Qed.

  Theorem stream_iff_prefix : (exists r, Stream r /\ Serves M r) <-> BPrefixFree M.
  Proof.
    split.
    - intros (r & S & H). exact (stream_prefix M r S H).
    - intros H. exists front. split; [apply front_stream|apply front_serves, H].
  Qed.
End Readers.

(** The RFC language: some reader that decides on what it takes serves
    every stream of it. *)
Theorem rfc_served : exists r, Stream r /\ Serves RfcMsg r.
Proof.
  apply (stream_iff_prefix RfcMsg rfc_msgb rfc_dec); [exact rfc_lang|exact rfc_prefix_free].
Qed.

(** {a, ab}: uniquely decodable, not a prefix code. *)
Definition two (x : bytes) : Prop := x = [ax] \/ x = [ax; dx].
Definition twob (x : bytes) : bool :=
  match x with
  | [b] => Byte.eqb b ax
  | [b; c] => Byte.eqb b ax && Byte.eqb c dx
  | _ => false
  end.

Lemma two_ok x : twob x = true <-> two x.
Proof.
  unfold two. destruct x as [|b [|c [|d x]]]; cbn [twob].
  - split; [discriminate|intros [H|H]; discriminate H].
  - split; [intros H; apply Byte.byte_dec_bl in H; subst; auto|intros [H|H]; [injection H as ->; reflexivity|discriminate H]].
  - rewrite andb_true_iff. split.
    + intros (A & B). apply Byte.byte_dec_bl in A, B. subst. auto.
    + intros [H|H]; [discriminate H|]. injection H as -> ->. auto.
  - split; [discriminate|intros [H|H]; discriminate H].
Qed.

Lemma two_lang : Lang two.
Proof. intros x [->| ->]; discriminate. Qed.

Lemma two_code : Code two.
Proof.
  assert (H : forall ts us, Forall two us -> concat ([ax] :: ts) = concat ([ax; dx] :: us) -> Forall two ts -> False).
  { intros ts us _ E Ft. cbn [concat app] in E. injection E as E. destruct ts as [|t ts]; [discriminate E|].
    inversion_clear Ft as [|? ? Ht _]. destruct Ht as [->| ->]; discriminate E. }
  intros x y ts us [->| ->] [->| ->] Ft Fu E; auto; exfalso; [exact (H ts us Fu E Ft)|].
  exact (H us ts Ft (eq_sym E) Fu).
Qed.

Theorem code_no_stream :
  Code two /\ ~ BPrefixFree two /\
  (exists r, Valid r /\ Tight r /\ Serves two r) /\ ~ exists r, Stream r /\ Serves two r.
Proof.
  assert (N : ~ BPrefixFree two).
  { intros H. specialize (H [ax] [ax; dx] [dx] (or_introl eq_refl) (or_intror eq_refl) eq_refl). discriminate H. }
  split; [exact two_code|]. split; [exact N|]. split.
  - apply (serves_iff_code two twob two_ok two_lang). exact two_code.
  - intros H. apply N, (stream_iff_prefix two twob two_ok two_lang), H.
Qed.

(** ** Contracts *)
Definition Used (W : list bytes -> Prop) (x : bytes) : Prop := exists w, W w /\ In x w.

Theorem writes_adjoint M W : WritesAll M W <-> forall x, Used W x -> M x.
Proof.
  split.
  - intros H x (w & Ww & I). exact (proj1 (Forall_forall _ _) (H w Ww) x I).
  - intros H w Ww. apply Forall_forall. intros x I. apply H. exists w. auto.
Qed.

Theorem covered_set W r : (forall w, W w -> WOk w) -> Valid r -> Tight r ->
  ((exists M, Lang M /\ WritesAll M W /\ Reads M r) <-> forall w, Forall (Used W) w -> Safe w r).
Proof.
  intros O V T. split.
  - intros (M & L & A & B) w F. apply (proj1 (contract_exact M r L V T) B).
    apply (Forall_impl _ (proj1 (writes_adjoint M W) A) F).
  - intros H. exists (Used W). assert (L : Lang (Used W)).
    { intros x (w & Ww & I). exact (proj1 (Forall_forall _ _) (O w Ww) x I). }
    split; [exact L|]. split; [apply writes_adjoint; auto|]. apply (contract_exact _ r L V T). exact H.
Qed.

(** ** Explanations *)
Section Explain.
  Variable A : Type.
  Definition Certain (E V : A -> Prop) : Prop := forall a, E a -> V a.
  Definition Possible (E V : A -> Prop) : Prop := exists a, E a /\ V a.

  Theorem empty_certain E : (forall a, ~ E a) -> forall V, Certain E V /\ Certain E (fun a => ~ V a).
  Proof. intros N V. split; intros a Ea; destruct (N a Ea). Qed.

  Theorem certain_consistent E V : (exists a, E a) -> ~ (Certain E V /\ Certain E (fun a => ~ V a)).
  Proof. intros (a & Ea) (H & H'). exact (H' a Ea (H a Ea)). Qed.

  Theorem certain_shrink (E E' V : A -> Prop) : (forall a, E' a -> E a) -> Certain E V -> Certain E' V.
  Proof. intros S H a Ea. exact (H a (S a Ea)). Qed.

  Theorem possible_grow (E E' V : A -> Prop) : (forall a, E' a -> E a) -> Possible E' V -> Possible E V.
  Proof. intros S (a & Ea & Va). exists a. auto. Qed.
End Explain.

Theorem possible_lost : exists E E' V : bool -> Prop,
  (forall a, E' a -> E a) /\ (exists a, E' a) /\ Possible bool E V /\ ~ Possible bool E' V.
Proof.
  exists (fun _ => True), (fun b => b = false), (fun b => b = true). split; [auto|]. split; [eauto|].
  split; [exists true; auto|]. intros (a & -> & H). discriminate H.
Qed.

Theorem strong_iff X (c : MTJoint.Candidate X) h :
  MTJoint.Strong c h <->
  MTJoint.Known X h /\ (exists a, MTJoint.read c (MTJoint.facts X h) a) /\
  Certain _ (MTJoint.read c (MTJoint.facts X h)) (fun a => MTJoint.Verdict c a (MTJoint.answer X h)).
Proof. reflexivity. Qed.

Theorem weak_iff X (c : MTJoint.Candidate X) h :
  MTJoint.Weak c h <->
  MTJoint.Known X h /\
  Possible _ (MTJoint.read c (MTJoint.facts X h)) (fun a => MTJoint.Verdict c a (MTJoint.answer X h)).
Proof. reflexivity. Qed.

(** ** Profile v1: a finite Moore family of languages *)
Theorem v1_moore (ps : list Profile) :
  exists p, forall x, facc p x = facc top x && forallb (fun q => facc q x) ps.
Proof.
  induction ps as [|q ps (p & IH)].
  - exists top. intros x. cbn. symmetry. apply andb_true_r.
  - exists (meet q p). intros x. rewrite meet_is_intersection, IH. cbn [forallb].
    destruct (facc top x), (facc q x); reflexivity.
Qed.

(** ** Profile v3: all machines, ordered by trace inclusion *)
Section Machines.
  Import P3Core P3Compose.
  Context {In Out : Type}.
  Implicit Types (L : list (In * Out) -> Prop) (P : @SP In Out).

  Definition gam P (l : list (In * Out)) : Prop := SObs P (map fst l) (map snd l).
  Definition gen L : SP := mkSP (list (In * Out)) L (fun s x o s' => s = (x, o) :: s').

  Lemma gen_run L l : forall s, SRun (gen L) s (map fst l) (map snd l) <-> exists t, s = l ++ t.
  Proof.
    induction l as [|(x, o) l IH]; intros s; cbn [map fst snd app].
    - split; [intros _; exists s; reflexivity|intros _; constructor].
    - split.
      + intros H. inversion H as [|? ? ? s' ? ? St R]; subst. cbn in St. subst s.
        apply IH in R. destruct R as (t & ->). exists t. reflexivity.
      + intros (t & ->). apply (SCons (gen L) ((x, o) :: l ++ t) x o (l ++ t)); [reflexivity|]. apply IH. eauto.
  Qed.

  Theorem v3_gen L l : gam (gen L) l <-> exists t, L (l ++ t).
  Proof.
    unfold gam, SObs. split.
    - intros (s & I & R). apply gen_run in R. destruct R as (t & ->). exists t. exact I.
    - intros (t & I). exists (l ++ t). split; [exact I|]. apply gen_run. eauto.
  Qed.

  Lemma srun_app P l t : forall s, SRun P s (map fst (l ++ t)) (map snd (l ++ t)) -> SRun P s (map fst l) (map snd l).
  Proof.
    induction l as [|(x, o) l IH]; intros s H; [constructor|]. cbn [map fst snd app] in *.
    inversion H; subst. econstructor; eauto.
  Qed.

  Lemma srun_len P : forall xs s os, SRun P s xs os -> length xs = length os.
  Proof. induction xs as [|x xs IH]; intros s os H; inversion H; subst; cbn; [reflexivity|]. f_equal. eauto. Qed.

  Theorem v3_galois L P : SObsLe (gen L) P <-> forall l, L l -> gam P l.
  Proof.
    split.
    - intros H l Ll. apply H. apply v3_gen. exists []. rewrite app_nil_r. exact Ll.
    - intros H xs os S.
      assert (E : length xs = length os) by (destruct S as (s & _ & R); exact (srun_len _ _ _ _ R)).
      assert (X : exists l, map fst l = xs /\ map snd l = os).
      { clear S. revert os E. induction xs as [|x xs IH]; intros [|o os] E; try discriminate E; [exists []; auto|].
        destruct (IH os) as (l & <- & <-); [now injection E|]. exists ((x, o) :: l). auto. }
      destruct X as (l & <- & <-). apply v3_gen in S. destruct S as (t & Ll).
      destruct (H _ Ll) as (s & I & R). exists s. split; [exact I|]. exact (srun_app P l t s R).
  Qed.
End Machines.
