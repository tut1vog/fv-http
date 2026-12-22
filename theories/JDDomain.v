(** * JD11, JD14, JD15 (file JDDomain): the research domain D1 and the two targets

    D1 is fixed by the research lead (docs/jd-ii-a-v1.md): one HTTP/1.1
    connection, the messages its writer wrote and the messages its reader
    took, as positions in the byte stream.  Nothing here mentions a
    Profile or an SD notion; [JDProfile] relates it to both.

    - JD11 [exec], [Legal]: the writer's messages are consecutive and
      nonempty; a reader message has a start, a message end and a
      consumption end; the next one starts where consumption stopped;
      the reader takes nothing that was not written.  It may take fewer
      messages, take a part of one, or take none.
    - JD14 [QCross]: some reader message is not the beginning (or all) of
      one written message.  JD15 [QEnd]: some reader message starts where
      a written one starts and ends elsewhere.  [qcrossb], [qendb] decide
      them ([qcrossb_spec], [qendb_spec]).
    - JD15, the conventions: [none_read]: a reader that takes nothing
      violates neither; [early_close]: a reader that takes the first part
      of a message and stops violates [QEnd] only.
    - [cross_end]: when consumption ends at message ends, except perhaps
      for the last message ([GapLast]), [QCross] implies [QEnd];
      [cross_not_end]: not in general.  [end_split]: then [QEnd] is
      exactly [QCross], or the last message taken stops inside the
      written message it starts ([Short]).
    - JD15 [declared_hidden]: what the reader took does not say whether
      the reader believed that the message ended there.  Two executions
      with the same record, one where it did and one where it did not:
      [QEnd] counts both.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import MTSufficiency.
Import ListNotations.

(** ** JD11 *)
(** Writer messages [(a, b)]; reader messages [((s, m), c)]. *)
Record exec := Ex { wr : list (nat * nat); rd : list (nat * nat * nat) }.

Fixpoint WChain (p : nat) (l : list (nat * nat)) : Prop :=
  match l with [] => True | (a, b) :: l => a = p /\ a < b /\ WChain b l end.

Fixpoint RChain (p : nat) (l : list (nat * nat * nat)) : Prop :=
  match l with [] => True | (s, m, c) :: l => s = p /\ s < m /\ m <= c /\ RChain c l end.

Definition wend (l : list (nat * nat)) : nat := last (map snd l) 0.

Definition Legal (e : exec) : Prop :=
  WChain 0 (wr e) /\ RChain 0 (rd e) /\ forall s m c, In (s, m, c) (rd e) -> c <= wend (wr e).

(** ** JD14, JD15 *)
Definition QCross (e : exec) : Prop :=
  exists s m c, In (s, m, c) (rd e) /\ forall a b, In (a, b) (wr e) -> ~ (a = s /\ m <= b).
Definition QEnd (e : exec) : Prop :=
  exists s m c b, In (s, m, c) (rd e) /\ In (s, b) (wr e) /\ m <> b.

Definition qcrossb (e : exec) : bool :=
  existsb (fun x => let '(s, m, _) := x in negb (existsb (fun w => (fst w =? s) && (m <=? snd w)) (wr e))) (rd e).
Definition qendb (e : exec) : bool :=
  existsb (fun x => let '(s, m, _) := x in existsb (fun w => (fst w =? s) && negb (m =? snd w)) (wr e)) (rd e).

Theorem qcrossb_spec e : qcrossb e = true <-> QCross e.
Proof.
  unfold qcrossb, QCross. rewrite existsb_exists. split.
  - intros (((s, m), c) & I & H). exists s, m, c. split; [exact I|]. intros a b Iw (-> & L).
    apply negb_true_iff in H. enough (existsb (fun w => (fst w =? s) && (m <=? snd w)) (wr e) = true) by congruence.
    apply existsb_exists. exists (s, b). split; [exact Iw|]. cbn. rewrite Nat.eqb_refl. apply Nat.leb_le, L.
  - intros (s & m & c & I & H). exists (s, m, c). split; [exact I|]. apply negb_true_iff.
    destruct (existsb _ (wr e)) eqn:E; [|reflexivity]. apply existsb_exists in E as ((a, b) & Iw & X). cbn in X.
    apply andb_true_iff in X as (A & L). apply Nat.eqb_eq in A. apply Nat.leb_le in L. destruct (H a b Iw (conj A L)).
Qed.

Theorem qendb_spec e : qendb e = true <-> QEnd e.
Proof.
  unfold qendb, QEnd. rewrite existsb_exists. split.
  - intros (((s, m), c) & I & H). apply existsb_exists in H as ((a, b) & Iw & X). cbn in X.
    apply andb_true_iff in X as (A & N). apply Nat.eqb_eq in A. subst a. apply negb_true_iff, Nat.eqb_neq in N.
    exists s, m, c, b. auto.
  - intros (s & m & c & b & I & Iw & N). exists (s, m, c). split; [exact I|]. apply existsb_exists. exists (s, b).
    split; [exact Iw|]. cbn. rewrite Nat.eqb_refl. cbn. apply negb_true_iff, Nat.eqb_neq, N.
Qed.

Corollary qcross_dec e : { QCross e } + { ~ QCross e }.
Proof. destruct (qcrossb e) eqn:E; [left|right]; rewrite <- qcrossb_spec; congruence. Qed.
Corollary qend_dec e : { QEnd e } + { ~ QEnd e }.
Proof. destruct (qendb e) eqn:E; [left|right]; rewrite <- qendb_spec; congruence. Qed.

Theorem none_read w : ~ QCross (Ex w []) /\ ~ QEnd (Ex w []).
Proof. split; [intros (s & m & c & [] & _)|intros (s & m & c & b & [] & _)]. Qed.

(** JDC-F04: an execution with no writer message is in D1; it reads nothing, so it is
    exactly [Ex [] []], and neither target holds of it ([none_read]). This is one execution
    with no message, not a system with no execution. *)
Theorem no_writes e : Legal e -> wr e = [] -> e = Ex [] [].
Proof.
  destruct e as [w [|((s, m), c) r]]; cbn; intros (_ & R & B) ->; [reflexivity|].
  destruct R as (-> & L & M & _). specialize (B 0 m c (or_introl eq_refl)). cbn in B. lia.
Qed.

(** ** Chains *)
Lemma wchain_low p l a b : WChain p l -> In (a, b) l -> p <= a /\ a < b.
Proof.
  revert p. induction l as [|(a', b') l IH]; intros p; [intros _ []|]. intros (-> & L & W) [E|I].
  - injection E as <- <-. split; [reflexivity|exact L].
  - destruct (IH b' W I). lia.
Qed.

(** No written message starts strictly inside another. *)
Lemma wchain_apart p l a b a' b' : WChain p l -> In (a, b) l -> In (a', b') l -> a <= a' < b -> a = a' /\ b = b'.
Proof.
  revert p. induction l as [|(x, y) l IH]; intros p; [intros _ []|]. intros (-> & L & W) [E|I] [E'|I'] R.
  - split; congruence.
  - injection E as <- <-. destruct (wchain_low _ _ _ _ W I'). lia.
  - injection E' as <- <-. destruct (wchain_low _ _ _ _ W I). lia.
  - exact (IH _ W I I' R).
Qed.

Lemma rchain_low p l s m c : RChain p l -> In (s, m, c) l -> p <= s /\ s < m /\ m <= c.
Proof.
  revert p. induction l as [|((s', m'), c') l IH]; intros p; [intros _ []|]. intros (-> & L & K & W) [E|I].
  - injection E as <- <- <-. auto.
  - destruct (IH c' W I) as (? & ?). lia.
Qed.

(** ** [QCross] and [QEnd] *)
(** Consumption ends at the message end, except perhaps for the last message:
    a reader that closes may discard what follows. *)
Fixpoint GapLast (l : list (nat * nat * nat)) : Prop :=
  match l with [] => True | [_] => True | (_, m, c) :: l => m = c /\ GapLast l end.

(** The last message taken is a proper beginning of a written one. *)
Definition Short (e : exec) : Prop :=
  exists l s m c b, rd e = l ++ [(s, m, c)] /\ In (s, b) (wr e) /\ m < b.

Lemma cross_end_aux w p l : WChain 0 w -> RChain p l -> GapLast l -> (l <> [] -> exists b, In (p, b) w) ->
  (forall s m c, In (s, m, c) l -> c <= wend w) ->
  (exists s m c, In (s, m, c) l /\ forall a b, In (a, b) w -> ~ (a = s /\ m <= b)) ->
  exists s m c b, In (s, m, c) l /\ In (s, b) w /\ m <> b.
Proof.
  intros Ww. revert p. induction l as [|((s, m), c) l IH]; intros p; [intros _ _ _ _ (? & ? & ? & [] & _)|].
  intros (-> & L & K & W) G St Rg (s' & m' & c' & I & N). destruct (St ltac:(discriminate)) as (b & Ib).
  destruct (Nat.eq_dec m b) as [->|Ne]; [|exists p, m, c, b; split; [left; reflexivity|split; assumption]].
  destruct I as [E|I]; [injection E as <- <- <-; destruct (N p b Ib (conj eq_refl (le_n b)))|].
  destruct l as [|((s1, m1), c1) l]; [destruct I|]. destruct G as (<- & G).
  assert (X : exists b', In (b, b') w).
  { assert (Lb : b < wend w).
    { pose proof (rchain_low _ _ _ _ _ W (or_introl eq_refl)) as (? & ? & ?).
      pose proof (Rg s1 m1 c1 (or_intror (or_introl eq_refl))). lia. }
    clear - Ww Ib Lb. unfold wend in Lb. revert Ww Ib Lb. generalize 0 at 1 as q.
    induction w as [|(x, y) w IH]; intros q; [intros _ []|]. intros (-> & L & W) [E|I] Lb.
    - injection E as <- <-. destruct w as [|(x', y') w]; [cbn in Lb; lia|]. destruct W as (-> & _). exists y'. right. left. reflexivity.
    - destruct w as [|v w]; [destruct I|]. destruct (IH y W I Lb) as (b' & I'). exists b'. right. exact I'. }
  destruct (IH b W G (fun _ => X) (fun s0 m0 c0 I0 => Rg s0 m0 c0 (or_intror I0)) (ex_intro _ s' (ex_intro _ m' (ex_intro _ c' (conj I N)))))
    as (s0 & m0 & c0 & b0 & I0 & Iw & Ne). exists s0, m0, c0, b0. split; [right; exact I0|split; assumption].
Qed.

Lemma first_start e : Legal e -> rd e <> [] -> exists b, In (0, b) (wr e).
Proof.
  intros (Ww & Wr & Rg) N. destruct (rd e) as [|((s, m), c) l] eqn:E; [congruence|]. destruct Wr as (-> & L & K & _).
  pose proof (Rg 0 m c (or_introl eq_refl)) as B. destruct (wr e) as [|(a, b) w]; [cbn in B; lia|].
  destruct Ww as (-> & _). exists b. left. reflexivity.
Qed.

Theorem cross_end e : Legal e -> GapLast (rd e) -> QCross e -> QEnd e.
Proof.
  intros Lg G Q. pose proof Lg as (Ww & Wr & Rg). exact (cross_end_aux _ _ _ Ww Wr G (first_start e Lg) Rg Q).
Qed.

Theorem end_split e : Legal e -> GapLast (rd e) -> (QEnd e <-> QCross e \/ Short e).
Proof.
  intros Lg G. split.
  - intros (s & m & c & b & I & Iw & N). destruct (qcross_dec e) as [Q|NQ]; [left; exact Q|right].
    pose proof Lg as (Ww & Wr & Rg).
    assert (Lm : m < b).
    { destruct (le_lt_dec m b); [lia|]. exfalso. apply NQ. exists s, m, c. split; [exact I|].
      intros a b' Iw' (-> & Lb). destruct (wchain_low _ _ _ _ Ww Iw).
      destruct (wchain_apart _ _ _ _ _ _ Ww Iw Iw' ltac:(lia)). lia. }
    destruct (in_split _ _ I) as (l & r & E). destruct r as [|((s', m'), c') r]; [exists l, s, m, c, b; auto|].
    exfalso. apply NQ. unfold QCross. rewrite E in Wr, G |- *. exists s', m', c'. split; [apply in_or_app; right; right; left; reflexivity|].
    assert (H : m = c /\ s' = c).
    { clear - Wr G. revert Wr G. generalize 0 as p. induction l as [|((x, y), z) l IH]; intros p.
      - intros (_ & _ & _ & -> & _) (-> & _). auto.
      - intros (_ & _ & _ & W) G. apply (IH z W). destruct l as [|v l]; exact (proj2 G). }
    destruct H as (<- & ->). intros a b' Iw' (-> & _).
    assert (Is : In (s, m, m) (l ++ (s, m, m) :: (m, m', c') :: r)) by (apply in_or_app; right; left; reflexivity).
    destruct (rchain_low _ _ _ _ _ Wr Is) as (_ & Ls & _).
    destruct (wchain_apart _ _ _ _ _ _ Ww Iw Iw' ltac:(lia)). lia.
  - intros [Q|(l & s & m & c & b & E & Iw & L)]; [exact (cross_end e Lg G Q)|].
    exists s, m, c, b. split; [rewrite E; apply in_or_app; right; left; reflexivity|]. split; [exact Iw|lia].
Qed.

(** ** Examples *)
Ltac legal := repeat split; cbn; try lia; intros ? ? ? H; repeat (destruct H as [H|H]; [injection H as <- <- <-; cbn; lia|]); destruct H.

Definition two : list (nat * nat) := [(0, 10); (10, 20)].
Definition agree : exec := Ex two [(0, 10, 10); (10, 20, 20)].
Definition close4 : exec := Ex two [(0, 4, 4)].                       (* takes four bytes, answers, closes *)
Definition split4 : exec := Ex two [(0, 4, 4); (4, 10, 10); (10, 20, 20)].
Definition skip2 : exec := Ex two [(0, 10, 12); (12, 20, 20)].        (* two bytes disappear between messages *)

Theorem ex_legal : Legal agree /\ Legal close4 /\ Legal split4 /\ Legal skip2.
Proof. split; [legal|split; [legal|split; legal]]. Qed.

Ltac byb := rewrite <- ?qcrossb_spec, <- ?qendb_spec; vm_compute; try discriminate; try reflexivity.

Theorem agree_free : ~ QCross agree /\ ~ QEnd agree.
Proof. split; byb. Qed.
Theorem early_close : ~ QCross close4 /\ QEnd close4.
Proof. split; byb. Qed.
Theorem split_both : QCross split4 /\ QEnd split4.
Proof. split; byb. Qed.
Theorem cross_not_end : Legal skip2 /\ QCross skip2 /\ ~ QEnd skip2.
Proof. split; [exact (proj2 (proj2 (proj2 ex_legal)))|]. split; byb. Qed.

(** ** JD15: the end the reader took and the end it believed *)
(** [dec] is the end the reader gives the message it took last: the end of
    its own framing, which it may not have reached. *)
Definition LegalD (x : exec * nat) : Prop :=
  Legal (fst x) /\ exists l s m c, rd (fst x) = l ++ [(s, m, c)] /\ m <= snd x.
Definition QDecl (x : exec * nat) : Prop :=
  exists l s m c b, rd (fst x) = l ++ [(s, m, c)] /\ In (s, b) (wr (fst x)) /\ snd x <> b.

Theorem declared_hidden :
  LegalD (close4, 10) /\ LegalD (close4, 4) /\ ~ QDecl (close4, 10) /\ QDecl (close4, 4) /\
  ~ ObsSufficient (exec * nat) exec LegalD fst QDecl.
Proof.
  assert (A : LegalD (close4, 10)) by (split; [exact (proj1 (proj2 ex_legal))|exists [], 0, 4, 4; split; [reflexivity|cbn; lia]]).
  assert (B : LegalD (close4, 4)) by (split; [exact (proj1 (proj2 ex_legal))|exists [], 0, 4, 4; split; [reflexivity|cbn; lia]]).
  assert (N : ~ QDecl (close4, 10)).
  { intros (l & s & m & c & b & E & I & N). cbn in E, I, N. destruct l as [|v [|v' l]]; [|discriminate E|discriminate E].
    injection E as <- <- <-. destruct I as [I|[I|[]]]; injection I as ?; try discriminate; congruence. }
  assert (Y : QDecl (close4, 4)).
  { exists [], 0, 4, 4, 10. split; [reflexivity|]. split; [left; reflexivity|discriminate]. }
  repeat (split; [assumption|]). apply obs_insufficient. exists (close4, 4), (close4, 10). auto.
Qed.
