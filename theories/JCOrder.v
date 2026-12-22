(** * JDC01, JDC04–JDC06, JDC08 (file JCOrder): what a candidate is, and how two are compared

    A research domain is a type [T] of executions with the legal ones [W]
    and a family [Qf] of target properties, fixed before any candidate.

    - JDC01 [Cand]: a candidate supplies an observation type, an
      observation of every execution and one verdict per target.  [Right]:
      its verdict on a target is the target.  Nothing in the record says how
      it was made; [Local] below and the audit of docs/jd-c-v1.md do.
    - JDC04, information: [PSRealize.Finer] is reused.  [InfoEq], [InfoLt],
      [InfoInc]: the same partition, a strictly coarser one, neither.
    - JDC05, properties: [PropLe Qf a b]: every target that [a] suffices for,
      [b] suffices for.  [info_prop]: more information keeps every family;
      [prop_all_info]: for the family of all properties the converse holds;
      [prop_not_info]: for a fixed family it does not.
    - JDC06: the comparison depends on the domain: [info_sub] (a smaller
      domain keeps it) and [domain_flips] (two incomparable observations
      become comparable).  [right_suff]: a right verdict needs a
      sufficient observation; [right_unique]: two right candidates give
      one verdict on every legal execution, so the verdicts of right
      candidates do not rank them.
    - JDC08, degenerate candidates: [store_top] (the whole execution is the
      finest observation), [blind_bottom] (a constant is the coarsest),
      [answer_least] (the answer itself is the coarsest sufficient
      observation of a target: no comparison of information can beat it).
      So information order alone rewards answer coding, and a structural
      condition is needed.
    - [Local]: the execution has two sides and the observation is a pair of
      one observation of each.  [local_rect]: then its classes are
      rectangles: replacing one side by the same side of an equivalent
      execution stays in the class.  [answer_not_local]: a target that is
      constant on [(a, b)] and [(a', b')] and changes on [(a, b')] is no
      local observation, whatever the encoding.

    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import PSRealize MTSufficiency.

Section Order.
  Context {T : Type}.

  Definition InfoEq {A B} (W : T -> Prop) (a : T -> A) (b : T -> B) : Prop := Finer W a b /\ Finer W b a.
  (** [a] keeps strictly less than [b]. *)
  Definition InfoLt {A B} (W : T -> Prop) (a : T -> A) (b : T -> B) : Prop := Finer W b a /\ ~ Finer W a b.
  Definition InfoInc {A B} (W : T -> Prop) (a : T -> A) (b : T -> B) : Prop := ~ Finer W a b /\ ~ Finer W b a.

  Definition PropLe {A B} (W : T -> Prop) (Qf : (T -> Prop) -> Prop) (a : T -> A) (b : T -> B) : Prop :=
    forall Q, Qf Q -> ObsSufficient T A W a Q -> ObsSufficient T B W b Q.

  Theorem info_prop {A B} W Qf (a : T -> A) (b : T -> B) : Finer W b a -> PropLe W Qf a b.
  Proof. intros F Q _. apply refine_sufficient. exact F. Qed.

  Theorem prop_all_info {A B} W (a : T -> A) (b : T -> B) : PropLe W (fun _ => True) a b -> Finer W b a.
  Proof.
    intros H x y Wx Wy E.
    assert (S : ObsSufficient T A W a (fun t => a t = a x)) by (exists (fun o => o = a x); reflexivity).
    specialize (H _ I S). apply obs_sufficient_iff in H. symmetry. exact (proj1 (H x y Wx Wy E) eq_refl).
  Qed.

  Theorem info_sub {A B} (W V : T -> Prop) (a : T -> A) (b : T -> B) : (forall x, V x -> W x) -> Finer W a b -> Finer V a b.
  Proof. intros I F x y Vx Vy. apply F; auto. Qed.

  (** ** JDC08: the ends of the order *)
  Theorem store_top {A} W (a : T -> A) : Finer W (fun x => x) a.
  Proof. intros x y _ _ ->. reflexivity. Qed.

  Theorem blind_bottom {A} W (a : T -> A) : Finer W a (fun _ => tt).
  Proof. intros x y _ _ _. reflexivity. Qed.

  Theorem answer_least {A} W (a : T -> A) (q : T -> bool) :
    ObsSufficient T bool W q (fun x => q x = true) /\ (ObsSufficient T A W a (fun x => q x = true) -> Finer W a q).
  Proof.
    split; [exists (fun b => b = true); reflexivity|]. intros S x y Wx Wy E. apply obs_sufficient_iff in S.
    pose proof (S x y Wx Wy E) as (H & K). destruct (q x), (q y); try reflexivity; [symmetry; exact (H eq_refl)|exact (K eq_refl)].
  Qed.

  (** ** JDC01: candidates *)
  (** [Tg] names the targets; a verdict is one answer per target. *)
  Record Cand (Tg : Type) := { c_obs : Type; c_see : T -> c_obs; c_says : Tg -> c_obs -> Prop }.

  Definition Right {Tg} (W : T -> Prop) (Q : Tg -> T -> Prop) (c : Cand Tg) (q : Tg) : Prop :=
    forall x, W x -> (Q q x <-> c_says _ c q (c_see _ c x)).

  Theorem right_suff {Tg} W Q (c : Cand Tg) q : Right W Q c q -> ObsSufficient T (c_obs _ c) W (c_see _ c) (Q q).
  Proof. intros R. exists (c_says _ c q). exact R. Qed.

  Theorem right_unique {Tg} W Q (c d : Cand Tg) q : Right W Q c q -> Right W Q d q ->
    forall x, W x -> (c_says _ c q (c_see _ c x) <-> c_says _ d q (c_see _ d x)).
  Proof. intros R S x Wx. rewrite <- (R x Wx). exact (S x Wx). Qed.
End Order.

(** Same property for a family, different information. *)
Theorem prop_not_info :
  PropLe (fun _ : bool * bool => True) (fun Q => Q = fun x => fst x = true) (fun x => x) fst /\
  ~ Finer (fun _ : bool * bool => True) fst (fun x => x).
Proof.
  split.
  - intros Q -> _. exists (fun b => b = true). reflexivity.
  - intros F. discriminate (F (true, true) (true, false) I I eq_refl).
Qed.

(** Incomparable on the whole domain, comparable on a part. *)
Theorem domain_flips :
  InfoInc (fun _ : bool * bool => True) fst snd /\ InfoEq (fun x : bool * bool => fst x = snd x) fst snd.
Proof.
  split; [split; intros F|split].
  - discriminate (F (true, true) (true, false) I I eq_refl).
  - discriminate (F (true, true) (false, true) I I eq_refl).
  - intros (a, b) (c, d) E1 E2 E. cbn in *. congruence.
  - intros (a, b) (c, d) E1 E2 E. cbn in *. congruence.
Qed.

(** ** Local observations *)
Section Local.
  Context {T L R : Type} (left : T -> L) (right : T -> R) (W : T -> Prop).

  (** [o] carries what a pair of one-sided observations carries. *)
  Definition Local {O} (o : T -> O) : Prop :=
    exists (A B : Type) (a : L -> A) (b : R -> B), InfoEq W o (fun x => (a (left x), b (right x))).

  Theorem local_rect {O} (o : T -> O) : Local o ->
    forall x y z, W x -> W y -> W z -> left z = left x -> right z = right y -> o x = o y -> o z = o x.
  Proof.
    intros (A & B & a & b & F & G) x y z Wx Wy Wz El Er E. apply (G z x Wz Wx). pose proof (F x y Wx Wy E) as P.
    injection P as Pa Pb. rewrite El, Er, Pb. reflexivity.
  Qed.

  Theorem answer_not_local {O} (o : T -> O) (q : T -> Prop) : (forall x y, W x -> W y -> (o x = o y <-> (q x <-> q y))) ->
    (exists x y z, W x /\ W y /\ W z /\ left z = left x /\ right z = right y /\ (q x <-> q y) /\ ~ (q z <-> q x)) -> ~ Local o.
  Proof.
    intros H (x & y & z & Wx & Wy & Wz & El & Er & E & N) Lo. apply N, (H z x Wz Wx), (local_rect o Lo x y z); auto.
    apply (H x y Wx Wy), E.
  Qed.
End Local.
