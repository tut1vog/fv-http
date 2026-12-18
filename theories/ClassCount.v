(** * The number of behaviour classes and the least number of probes (BB06, BB07).

    - BB06: [nf_list] lists the normal forms of [ProfileEquiv.norm]: the
      profiles with [bare_cr_start] cleared when [lenient_request_line]
      holds and [comp_params] cleared when [other_codings] does not.
      [nf_list_nodup], [nf_list_length] (3 · 3 · 2^20), [nf_list_count]
      (9,437,184, computed in binary), [nf_list_iff] (exactly the fixed
      points of [norm]), and [classes_count]: every profile is
      acceptance-equivalent to exactly one element of the list.  So the
      acceptance classes (equivalently framing, stream, close-aware and
      trace classes, ProfileEquiv.v and CloseCoverage.v) number exactly
      9,437,184.
    - BB07: a lower bound for any boolean questions about the profile,
      not only black-box probes.  [fixed_lower_bound]: [k] fixed boolean
      questions whose answers determine the acceptance class number at
      least 24.  [adaptive_lower_bound]: a decision tree that asks one
      boolean question per node and whose leaf determines the class has
      depth at least 24.  Reason: 2^23 = 8,388,608 < 9,437,184.
      [probes_optimal]: the 24 probes of H1Infer.v reach the bound. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Spec Exec Main H1Infer ProfileEquiv.
Import ListNotations.

(** ** Boolean vectors *)

Fixpoint vecs (n : nat) : list (list bool) :=
  match n with
  | 0 => [[]]
  | S m => map (cons false) (vecs m) ++ map (cons true) (vecs m)
  end.

Lemma vecs_length n : length (vecs n) = 2 ^ n.
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [vecs]. rewrite length_app, !length_map, IH, Nat.pow_succ_r'. lia.
Qed.

Lemma vecs_in n v : In v (vecs n) <-> length v = n.
Proof.
  revert v. induction n as [|n IH]; intros v.
  - cbn. split; [intros [<-|[]]; reflexivity|destruct v; [auto|discriminate]].
  - cbn [vecs]. rewrite in_app_iff, !in_map_iff. split.
    + intros [(w & <- & Hw)|(w & <- & Hw)]; cbn; f_equal; apply IH, Hw.
    + destruct v as [|b w]; [discriminate|]. intros [= Hl]. apply IH in Hl.
      destruct b; [right|left]; exists w; auto.
Qed.

Lemma nodup_map_on {A B} (f : A -> B) l :
  (forall a b, In a l -> In b l -> f a = f b -> a = b) -> NoDup l -> NoDup (map f l).
Proof.
  induction l as [|a l IH]; intros Hi Hn; cbn; [constructor|]. inversion Hn as [|? ? Ha Hl]; subst.
  constructor.
  - intros Hm. apply in_map_iff in Hm as (b & Hb & Hin). apply Ha.
    rewrite (Hi a b (or_introl eq_refl) (or_intror Hin) (eq_sym Hb)). exact Hin.
  - apply IH; [|exact Hl]. intros x y Hx Hy. apply Hi; right; assumption.
Qed.

Lemma vecs_nodup n : NoDup (vecs n).
Proof.
  induction n as [|n IH]; cbn [vecs]; [repeat constructor; intros []|].
  apply NoDup_app.
  - apply nodup_map_on; [intros a b _ _ [= ->]; reflexivity|exact IH].
  - apply nodup_map_on; [intros a b _ _ [= ->]; reflexivity|exact IH].
  - intros v H1 H2. apply in_map_iff in H1 as (a & <- & _). apply in_map_iff in H2 as (b & E & _). discriminate.
Qed.

Lemma nodup_prod {A B} (l1 : list A) (l2 : list B) : NoDup l1 -> NoDup l2 -> NoDup (list_prod l1 l2).
Proof.
  induction l1 as [|a l1 IH]; intros H1 H2; cbn; [constructor|]. inversion H1 as [|? ? Ha Hl]; subst.
  apply NoDup_app.
  - apply nodup_map_on; [intros x y _ _ [= ->]; reflexivity|exact H2].
  - apply IH; assumption.
  - intros [x y] Hm Hp. apply in_map_iff in Hm as (z & [= <- <-] & _). apply in_prod_iff in Hp as [Hx _].
    exact (Ha Hx).
Qed.

(** ** BB06: the normal forms *)

Definition mk (lb oc : bool * bool) (v : list bool) : Profile :=
  let g i := nth i v false in
  mkProfile (g 0) (g 1) (g 2) (g 3) (fst lb) (g 4) (g 5) (g 6) (g 7) (g 8) (g 9) (fst oc) (snd lb)
    (g 10) (g 11) (g 12) (g 13) (g 14) (g 15) (g 16) (g 17) (g 18) (g 19) (snd oc).

(** ([lenient_request_line], [bare_cr_start]) and ([other_codings],
    [comp_params]) of a normal form. *)
Definition pairs_lb : list (bool * bool) := [(false, false); (false, true); (true, false)].
Definition pairs_oc : list (bool * bool) := [(false, false); (true, false); (true, true)].

Definition nf_list : list Profile :=
  map (fun '(lb, oc, v) => mk lb oc v) (list_prod (list_prod pairs_lb pairs_oc) (vecs 20)).

Theorem nf_list_length : length nf_list = 3 * 3 * 2 ^ 20.
Proof. unfold nf_list. rewrite length_map, !length_prod, vecs_length. reflexivity. Qed.

Theorem nf_list_count : N.of_nat (length nf_list) = 9437184%N.
Proof. rewrite nf_list_length, !Nat2N.inj_mul, Nat2N.inj_pow. reflexivity. Qed.

Lemma vec20 v : length v = 20 ->
  v = [nth 0 v false; nth 1 v false; nth 2 v false; nth 3 v false; nth 4 v false;
       nth 5 v false; nth 6 v false; nth 7 v false; nth 8 v false; nth 9 v false;
       nth 10 v false; nth 11 v false; nth 12 v false; nth 13 v false; nth 14 v false;
       nth 15 v false; nth 16 v false; nth 17 v false; nth 18 v false; nth 19 v false].
Proof.
  intros H. do 20 (destruct v as [|? v]; [discriminate|]). destruct v; [reflexivity|discriminate].
Qed.

Definition idx (j : nat) : nat := if j <? 4 then j else if j <? 10 then S j else j + 3.

Lemma mk_nth lb oc v j : j < 20 -> fld (idx j) (mk lb oc v) = nth j v false.
Proof. intros H. do 20 (destruct j as [|j]; [reflexivity|]). lia. Qed.

Lemma mk_inj lb oc v lb' oc' v' :
  length v = 20 -> length v' = 20 -> mk lb oc v = mk lb' oc' v' -> lb = lb' /\ oc = oc' /\ v = v'.
Proof.
  intros Hv Hv' E. destruct lb as [l b], oc as [o c], lb' as [l' b'], oc' as [o' c'].
  pose proof (f_equal lenient_request_line E) as El. pose proof (f_equal bare_cr_start E) as Eb.
  pose proof (f_equal other_codings E) as Eo. pose proof (f_equal comp_params E) as Ec.
  cbn in El, Eb, Eo, Ec. subst l' b' o' c'. split; [reflexivity|split; [reflexivity|]].
  apply (nth_ext _ _ false false); [congruence|]. intros j Hj. rewrite Hv in Hj.
  rewrite <- (mk_nth (l, b) (o, c) v j Hj), <- (mk_nth (l, b) (o, c) v' j Hj), E. reflexivity.
Qed.

Theorem nf_list_nodup : NoDup nf_list.
Proof.
  unfold nf_list. apply nodup_map_on.
  - intros [[lb oc] v] [[lb' oc'] v'] H1 H2 E.
    apply in_prod_iff in H1 as [_ H1]. apply in_prod_iff in H2 as [_ H2].
    apply vecs_in in H1, H2. destruct (mk_inj _ _ _ _ _ _ H1 H2 E) as (-> & -> & ->). reflexivity.
  - apply nodup_prod; [apply nodup_prod|apply vecs_nodup];
      repeat constructor; cbn; intuition discriminate.
Qed.

Theorem nf_list_iff p : In p nf_list <-> norm p = p.
Proof.
  rewrite norm_fixed. unfold nf_list. rewrite in_map_iff. split.
  - intros ([[lb oc] v] & <- & Hin). apply in_prod_iff in Hin as [Hin _]. apply in_prod_iff in Hin as [Hl Ho].
    unfold mk; cbn [lenient_request_line bare_cr_start other_codings comp_params].
    cbn in Hl, Ho. split.
    + destruct Hl as [<-|[<-|[<-|[]]]]; cbn; congruence.
    + destruct Ho as [<-|[<-|[<-|[]]]]; cbn; congruence.
  - intros [H1 H2]. destruct p as [a0 a1 a2 a3 l a5 a6 a7 a8 a9 a10 o b a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 c].
    cbn in H1, H2.
    exists ((l, b), (o, c), [a0; a1; a2; a3; a5; a6; a7; a8; a9; a10; a13; a14; a15; a16; a17; a18; a19; a20; a21; a22]).
    split; [reflexivity|]. apply in_prod_iff. split; [apply in_prod_iff; split|apply vecs_in; reflexivity].
    + destruct l, b; cbn; auto. discriminate (H1 eq_refl).
    + destruct o, c; cbn; auto. discriminate (H2 eq_refl).
Qed.

(** Every profile is equivalent to exactly one listed normal form. *)
Theorem classes_count :
  NoDup nf_list /\ N.of_nat (length nf_list) = 9437184%N /\
  (forall p, exists q, In q nf_list /\ acc_equiv p q) /\
  (forall q1 q2, In q1 nf_list -> In q2 nf_list -> acc_equiv q1 q2 -> q1 = q2).
Proof.
  split; [exact nf_list_nodup|]. split; [exact nf_list_count|]. split.
  - intros p. exists (norm p). split; [apply nf_list_iff, norm_idem|apply norm_equiv].
  - intros q1 q2 H1 H2 He. apply nf_list_iff in H1, H2. apply equiv_iff_norm in He. congruence.
Qed.

(** ** BB07: no fewer than 24 boolean questions *)

Lemma pow23_lt : 2 ^ 23 < 3 * 3 * 2 ^ 20.
Proof.
  rewrite (Nat.pow_add_r 2 3 20 : 2 ^ 23 = 2 ^ 3 * 2 ^ 20).
  apply Nat.mul_lt_mono_pos_r; [apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate|cbn; lia].
Qed.

(** If an injection takes the normal forms into a list of size [2^k],
    then [k >= 24]. *)
Lemma bound_of_injection {B} (g : Profile -> B) (L : list B) k :
  (forall q1 q2, In q1 nf_list -> In q2 nf_list -> g q1 = g q2 -> q1 = q2) ->
  (forall p, In (g p) L) -> length L <= 2 ^ k -> 24 <= k.
Proof.
  intros Hi Hl Hk. assert (Hn : length nf_list <= length L).
  { rewrite <- (length_map g). apply NoDup_incl_length.
    - apply nodup_map_on; [exact Hi|exact nf_list_nodup].
    - intros b Hb. apply in_map_iff in Hb as (p & <- & _). apply Hl. }
  rewrite nf_list_length in Hn. destruct (Nat.le_gt_cases 24 k) as [|Hlt]; [assumption|exfalso].
  assert (2 ^ k <= 2 ^ 23) by (apply Nat.pow_le_mono_r; [discriminate|lia]).
  pose proof pow23_lt. lia.
Qed.

Theorem fixed_lower_bound k (obs : nat -> Profile -> bool) :
  (forall p q, (forall i, i < k -> obs i p = obs i q) -> acc_equiv p q) -> 24 <= k.
Proof.
  intros Hs. apply (bound_of_injection (fun p => map (fun i => obs i p) (seq 0 k)) (vecs k) k).
  - intros q1 q2 H1 H2 E. apply (proj2 (proj2 (proj2 classes_count)) q1 q2 H1 H2).
    apply Hs. intros i Hi. apply (proj1 map_ext_in_iff E i), in_seq. lia.
  - intros p. apply vecs_in. rewrite length_map, length_seq. reflexivity.
  - rewrite vecs_length. reflexivity.
Qed.

(** Adaptive questions: each answer may choose the next question. *)
Inductive dtree := Leaf (n : nat) | Ask (qf : Profile -> bool) (t f : dtree).

Fixpoint eval (T : dtree) (p : Profile) : nat :=
  match T with Leaf n => n | Ask qf t f => if qf p then eval t p else eval f p end.

Fixpoint depth (T : dtree) : nat :=
  match T with Leaf _ => 0 | Ask _ t f => S (Nat.max (depth t) (depth f)) end.

Fixpoint leaves (T : dtree) : list nat :=
  match T with Leaf n => [n] | Ask _ t f => leaves t ++ leaves f end.

Lemma eval_leaves T p : In (eval T p) (leaves T).
Proof.
  induction T as [n|qf t IHt f IHf]; cbn; [auto|]. apply in_app_iff. destruct (qf p); auto.
Qed.

Lemma leaves_length T : length (leaves T) <= 2 ^ depth T.
Proof.
  induction T as [n|qf t IHt f IHf]; cbn [leaves depth length]; [cbn; lia|].
  rewrite length_app, Nat.pow_succ_r'.
  assert (2 ^ depth t <= 2 ^ Nat.max (depth t) (depth f)) by (apply Nat.pow_le_mono_r; lia).
  assert (2 ^ depth f <= 2 ^ Nat.max (depth t) (depth f)) by (apply Nat.pow_le_mono_r; lia).
  lia.
Qed.

Theorem adaptive_lower_bound T :
  (forall p q, eval T p = eval T q -> acc_equiv p q) -> 24 <= depth T.
Proof.
  intros Hs. apply (bound_of_injection (eval T) (leaves T) (depth T)).
  - intros q1 q2 H1 H2 E. exact (proj2 (proj2 (proj2 classes_count)) q1 q2 H1 H2 (Hs _ _ E)).
  - apply eval_leaves.
  - apply leaves_length.
Qed.

(** The 24 probes reach the bound. *)
Theorem probes_optimal :
  (forall p q, (forall i, i < 24 -> facc p (probe_at i) = facc q (probe_at i)) -> acc_equiv p q) /\
  (forall k (obs : nat -> Profile -> bool),
     (forall p q, (forall i, i < k -> obs i p = obs i q) -> acc_equiv p q) -> 24 <= k) /\
  (forall T, (forall p q, eval T p = eval T q -> acc_equiv p q) -> 24 <= depth T).
Proof.
  split; [intros p q; apply probes_separate|]. split; [exact fixed_lower_bound|exact adaptive_lower_bound].
Qed.
