(** * SD-II-T-II: decision procedures for HCC-X1's well-formedness and completeness

    Boolean checks with their soundness lemmas, so that runs extracted
    from HF are judged by computation: [wfb_ok], [completeb_ok].  The
    conflict half is not decided here: a safe verdict uses
    [XOne.noconf_dir] (delivery as written), a violation exhibits its
    conflict. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne.
Import ListNotations.

Fixpoint nodupb (l : list nat) : bool :=
  match l with [] => true | x :: t => negb (existsb (Nat.eqb x) t) && nodupb t end.

Lemma existsb_in x l : existsb (Nat.eqb x) l = false -> ~ In x l.
Proof. intros E I. assert (existsb (Nat.eqb x) l = true) by (apply existsb_exists; exists x; split; [exact I|apply Nat.eqb_refl]). congruence. Qed.

Lemma nodupb_ok l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|x t IH]; cbn; [constructor|]. intros H. apply andb_true_iff in H as (A & B). apply negb_true_iff in A.
  constructor; [exact (existsb_in _ _ A)|exact (IH B)].
Qed.

Lemma memb_in k l : existsb (Nat.eqb k) l = true -> In k l.
Proof. intros H. apply existsb_exists in H as (x & I & E). apply Nat.eqb_eq in E. subst. exact I. Qed.

Definition st_eqb (a b : st) : bool := match a, b with Going, Going | Ended, Ended | Aborted, Aborted => true | _, _ => false end.
Lemma st_eqb_ok a b : st_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.

Definition origin_mirrored (o : origin) : bool := match o with Mirrored => true | _ => false end.

Section Dec.
  Context {V : Type} (ok : V -> V -> Prop) (full : V -> Prop) (final : V -> bool) (fullb : V -> bool)
    (fullb_ok : forall v, fullb v = true -> full v).

  Definition stwfb (l : list (nat * st)) (keys : list nat) : bool :=
    nodupb (map fst l) && forallb (fun k => existsb (Nat.eqb k) keys) (map fst l).

  Lemma stwfb_ok l keys : stwfb l keys = true -> StWF l keys.
  Proof.
    unfold stwfb. intros H. apply andb_true_iff in H as (A & B). split; [exact (nodupb_ok _ A)|].
    intros k K. rewrite forallb_forall in B. exact (memb_in _ _ (B k K)).
  Qed.

  Definition finals (o : @obs V) := filter (fun x => final (snd x)) (r (rsp o)).

  Lemma onefinal_of (o : @obs V) : NoDup (map rkey (finals o)) -> OneFinal final o.
  Proof.
    unfold finals, OneFinal. generalize (r (rsp o)) as l. intros l D a b A B E Fa Fb.
    assert (A' : In a (filter (fun x => final (snd x)) l)) by (apply filter_In; auto).
    assert (B' : In b (filter (fun x => final (snd x)) l)) by (apply filter_In; auto).
    revert D A' B'. generalize (filter (fun x => final (snd x)) l) as m. intros m. induction m as [|x m IH]; [intros _ []|].
    intros D X Y. cbn in D. apply NoDup_cons_iff in D as (N & D). destruct X as [<-|X], Y as [<-|Y]; [reflexivity| | |exact (IH D X Y)]; exfalso; apply N.
    - rewrite E. exact (in_map rkey _ _ Y).
    - rewrite <- E. exact (in_map rkey _ _ X).
  Qed.

  Definition wfb (o : @obs V) : bool :=
    nodupb (map wid (w (rqs o))) && nodupb (map wid (w (rsp o))) && nodupb (map rkey (finals o)) &&
    stwfb (cq o) (map wkey (w (rqs o))) && stwfb (cr o) (map wkey (w (rqs o))) &&
    stwfb (sq o) (map rkey (r (rqs o))) && stwfb (sr o) (map rkey (r (rqs o))).

  Lemma wfb_ok o : wfb o = true -> WF final o.
  Proof.
    unfold wfb. intros H. rewrite !andb_true_iff in H. destruct H as ((((((A1 & A2) & A3) & A4) & A5) & A6) & A7).
    split; [exact (nodupb_ok _ A1)|split; [exact (nodupb_ok _ A2)|split; [exact (onefinal_of _ (nodupb_ok _ A3))|]]].
    split; [exact (stwfb_ok _ _ A4)|split; [exact (stwfb_ok _ _ A5)|split; [exact (stwfb_ok _ _ A6)|exact (stwfb_ok _ _ A7)]]].
  Qed.

  Definition sourcedb (l : list (nat * option nat * V)) : bool := forallb (fun x => match snd (fst x) with Some _ => true | None => false end) l.
  Lemma sourcedb_ok d : sourcedb (r d) = true -> Sourced d.
  Proof. unfold sourcedb. rewrite forallb_forall. intros H x I E. specialize (H x I). rewrite E in H. discriminate H. Qed.

  Definition fullsb (d : @dir V) : bool := forallb (fun x => fullb (snd x)) (w d) && forallb (fun x => fullb (snd x)) (r d).
  Lemma fullsb_ok d : fullsb d = true -> Full full d.
  Proof.
    unfold fullsb. intros H. apply andb_true_iff in H as (A & B). rewrite forallb_forall in A, B.
    split; intros x I; apply fullb_ok; [exact (A x I)|exact (B x I)].
  Qed.

  Definition evb (o : @obs V) : bool :=
    negb (origin_mirrored (pc o)) && negb (origin_mirrored (ps o)) && sourcedb (r (rqs o)) && sourcedb (r (rsp o)) && fullsb (rqs o) && fullsb (rsp o).

  Lemma evb_ok o : evb o = true -> Evidence full o.
  Proof.
    unfold evb. intros H. rewrite !andb_true_iff in H. destruct H as (((((A1 & A2) & A3) & A4) & A5) & A6).
    split; [split|split; [exact (sourcedb_ok _ A3)|split; [exact (sourcedb_ok _ A4)|split; [exact (fullsb_ok _ A5)|exact (fullsb_ok _ A6)]]]].
    - destruct (pc o); cbn in A1; congruence.
    - destruct (ps o); cbn in A2; congruence.
  Qed.

  Definition closedb (l : list (nat * st)) (keys : list nat) : bool :=
    forallb (fun k => match lookup l k with Some s => closed s | None => false end) keys.
  Lemma closedb_ok l keys : closedb l keys = true -> Closed l keys.
  Proof.
    unfold closedb. rewrite forallb_forall. intros H k K. specialize (H k K). destruct (lookup l k) as [s|]; [|discriminate]. exists s. auto.
  Qed.

  Definition finb (o : @obs V) : bool :=
    let ks := map wkey (w (rqs o)) in
    closedb (cq o) ks && closedb (cr o) ks && closedb (sq o) ks && closedb (sr o) ks &&
    forallb (fun k => existsb (Nat.eqb k) (map rkey (r (rqs o))) || match lookup (sq o) k with Some s => st_eqb s Aborted | None => false end) ks &&
    forallb (fun k => match lookup (cr o) k with Some Ended => existsb (fun x => Nat.eqb (rkey x) k && final (snd x)) (r (rsp o)) | _ => true end) (map fst (cr o)).

  Lemma lookup_key (l : list (nat * st)) k s : lookup l k = Some s -> In k (map fst l).
  Proof. intros L. apply lookup_in in L. exact (in_map fst _ _ L). Qed.

  Lemma finb_ok o : finb o = true -> Finished final o.
  Proof.
    unfold finb, Finished. cbv zeta. intros H. rewrite !andb_true_iff in H. destruct H as (((((A1 & A2) & A3) & A4) & R1) & R2).
    split; [exact (closedb_ok _ _ A1)|split; [exact (closedb_ok _ _ A2)|split; [exact (closedb_ok _ _ A3)|split; [exact (closedb_ok _ _ A4)|split]]]].
    - rewrite forallb_forall in R1. intros k K. specialize (R1 k K). apply orb_true_iff in R1 as [R|R]; [left; exact (memb_in _ _ R)|right].
      destruct (lookup (sq o) k) as [s|]; [|discriminate]. rewrite (st_eqb_ok _ _ R). reflexivity.
    - rewrite forallb_forall in R2. intros k L. specialize (R2 k (lookup_key _ _ _ L)). rewrite L in R2.
      apply existsb_exists in R2 as (x & I & E). apply andb_true_iff in E as (E & F). apply Nat.eqb_eq in E. exists x. auto.
  Qed.

  Definition completeb (o : @obs V) : bool := evb o && finb o.
  Lemma completeb_ok o : completeb o = true -> Complete full final o.
  Proof. unfold completeb. intros H. apply andb_true_iff in H as (A & B). split; [exact (evb_ok _ A)|exact (finb_ok _ B)]. Qed.

  (** A run judged safe: well-formed and complete by computation, each
      direction delivered as written, no reader seeing an end the writer
      did not make. *)
  Theorem safe_run (ok_refl : forall v, ok v v) o : wfb o = true -> completeb o = true ->
    r (rqs o) = delivered (w (rqs o)) -> r (rsp o) = delivered (w (rsp o)) ->
    (forall k, lookup (sq o) k = Some Ended -> lookup (cq o) k = Some Ended) ->
    (forall k, lookup (cr o) k = Some Ended -> lookup (sr o) k = Some Ended) ->
    Safe ok full final o.
  Proof.
    intros W C Q R Eq Er. split; [exact (wfb_ok _ W)|split; [|exact (completeb_ok _ C)]].
    pose proof (wfb_ok _ W) as (D1 & D2 & _).
    intros [X|[X|[X|X]]].
    - apply (noconf_dir ok ok_refl _ D1); [|exact X]. rewrite Q. apply delivered_ok.
    - apply (noconf_dir ok ok_refl _ D2); [|exact X]. rewrite R. apply delivered_ok.
    - exact (noend _ _ Eq X).
    - exact (noend _ _ Er X).
  Qed.

  (** The same, short of completeness: a safe prefix. *)
  Theorem prefix_run (ok_refl : forall v, ok v v) o : wfb o = true -> evb o = true ->
    r (rqs o) = delivered (w (rqs o)) -> r (rsp o) = delivered (w (rsp o)) ->
    (forall k, lookup (sq o) k = Some Ended -> lookup (cq o) k = Some Ended) ->
    (forall k, lookup (cr o) k = Some Ended -> lookup (sr o) k = Some Ended) ->
    PrefixOK ok full final o.
  Proof.
    intros W C Q R Eq Er. split; [exact (wfb_ok _ W)|split; [|exact (evb_ok _ C)]].
    pose proof (wfb_ok _ W) as (D1 & D2 & _).
    intros [X|[X|[X|X]]].
    - apply (noconf_dir ok ok_refl _ D1); [|exact X]. rewrite Q. apply delivered_ok.
    - apply (noconf_dir ok ok_refl _ D2); [|exact X]. rewrite R. apply delivered_ok.
    - exact (noend _ _ Eq X).
    - exact (noend _ _ Er X).
  Qed.
End Dec.
