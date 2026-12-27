(** * SD-II-T-II: decision procedures for HCC-X1

    Boolean checks with their soundness lemmas, so that runs extracted
    from HF are judged by computation: [wfb_ok], [completeb_ok],
    [orphanb_ok], [finalsb_ok], [onceb_ok].  The view comparison is not
    decided here: a consistent run gives, for each take, the instance
    and the agreeing view ([XOne.Fine]; [XOne.delivered_noconf] for
    delivery as written), a violation exhibits its conflict.  The check
    of final responses is the specification's [XOne.ExtraFinal], read
    by computation: the keys of final takes have no duplicates (F216 A). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne.
Import ListNotations.

Definition iid_eqb (a b : iid) : bool := Nat.eqb (fst a) (fst b) && Nat.eqb (snd a) (snd b).
Lemma iid_eqb_ok a b : iid_eqb a b = true <-> a = b.
Proof.
  destruct a as [a1 a2], b as [b1 b2]. unfold iid_eqb. cbn. rewrite andb_true_iff, !Nat.eqb_eq. split; [intros (-> & ->); reflexivity|intros E; injection E as -> ->; auto].
Qed.

Section NoDupB2.
  Context {A : Type} (eqb : A -> A -> bool) (eqb_ok : forall a b, eqb a b = true <-> a = b).

  Fixpoint nodupb (l : list A) : bool :=
    match l with [] => true | x :: t => negb (existsb (eqb x) t) && nodupb t end.

  Lemma memb_in x l : existsb (eqb x) l = true <-> In x l.
  Proof.
    rewrite existsb_exists. split; [intros (y & I & E); apply eqb_ok in E; subst; exact I|intros I; exists x; split; [exact I|apply eqb_ok; reflexivity]].
  Qed.

  Lemma nodupb_ok l : nodupb l = true -> NoDup l.
  Proof.
    induction l as [|x t IH]; cbn; [constructor|]. intros H. apply andb_true_iff in H as (A1 & B). apply negb_true_iff in A1.
    constructor; [|exact (IH B)]. intros I. apply memb_in in I. congruence.
  Qed.
End NoDupB2.

Lemma nat_eqb_ok a b : Nat.eqb a b = true <-> a = b. Proof. apply Nat.eqb_eq. Qed.

Definition nnodup := nodupb Nat.eqb.
Definition inodup := nodupb iid_eqb.
Definition nmem k l := existsb (Nat.eqb k) l.
Lemma nmem_in k l : nmem k l = true <-> In k l. Proof. apply (memb_in Nat.eqb nat_eqb_ok). Qed.
Lemma nnodup_ok l : nnodup l = true -> NoDup l. Proof. apply (nodupb_ok Nat.eqb nat_eqb_ok). Qed.
Lemma inodup_ok l : inodup l = true -> NoDup l. Proof. apply (nodupb_ok iid_eqb iid_eqb_ok). Qed.

Definition is_aborted (s : option st) : bool := match s with Some Aborted => true | _ => false end.
Definition is_closed (s : option st) : bool := match s with Some s => closed s | None => false end.
Definition is_ended (s : option st) : bool := match s with Some Ended => true | _ => false end.
Definition origin_mirrored (o : origin) : bool := match o with Mirrored => true | _ => false end.
Definition is_some {A} (x : option A) : bool := match x with Some _ => true | None => false end.

Lemma is_aborted_ok s : is_aborted s = true -> s = Some Aborted.
Proof. destruct s as [[]|]; cbn; congruence. Qed.

Section Dec.
  Context {V : Type} (ok : V -> V -> Prop) (full : V -> Prop) (final : V -> bool) (fullb : V -> bool)
    (fullb_ok : forall v, fullb v = true -> full v).

  Definition stwfb (l : list (nat * st)) (keys : list nat) : bool :=
    nnodup (map fst l) && forallb (fun k => nmem k keys) (map fst l).

  Lemma stwfb_ok l keys : stwfb l keys = true -> StWF l keys.
  Proof.
    unfold stwfb. intros H. apply andb_true_iff in H as (A & B). split; [exact (nnodup_ok _ A)|].
    intros k K. rewrite forallb_forall in B. exact (proj1 (nmem_in _ _) (B k K)).
  Qed.

  Definition keyedb (d : @dir V) : bool := forallb (fun y => is_some (wk y)) (w d) && forallb (fun x => is_some (rk x)) (r d).
  Lemma keyedb_ok d : keyedb d = true -> Keyed d.
  Proof.
    unfold keyedb. intros H. apply andb_true_iff in H as (A & B). rewrite forallb_forall in A, B.
    split; [intros y I E; specialize (A y I)|intros x I E; specialize (B x I)]; rewrite E in *; discriminate.
  Qed.

  Definition wfb (o : @obs V) : bool :=
    inodup (map wi (w (rqs o))) && nnodup (map rp (r (rqs o))) && inodup (map wi (w (rsp o))) && nnodup (map rp (r (rsp o))) &&
    keyedb (rqs o) &&
    stwfb (cq o) (wkeys (rqs o)) && stwfb (cr o) (wkeys (rqs o)) && stwfb (sq o) (rkeys (rqs o)) && stwfb (sr o) (rkeys (rqs o)).

  Lemma wfb_ok o : wfb o = true -> WF o.
  Proof.
    unfold wfb. intros H. rewrite !andb_true_iff in H. destruct H as ((((((((A1 & A2) & A3) & A4) & K) & S1) & S2) & S3) & S4).
    split; [split; [exact (inodup_ok _ A1)|exact (nnodup_ok _ A2)]|].
    split; [split; [exact (inodup_ok _ A3)|exact (nnodup_ok _ A4)]|].
    split; [exact (keyedb_ok _ K)|].
    split; [exact (stwfb_ok _ _ S1)|split; [exact (stwfb_ok _ _ S2)|split; [exact (stwfb_ok _ _ S3)|exact (stwfb_ok _ _ S4)]]].
  Qed.

  (** ** Conflict facts decided by computation *)
  Definition orphanb (o : @obs V) : bool :=
    (negb (rc (rqs o)) || forallb (fun k => nmem k (rkeys (rqs o))) (wkeys (rsp o))) &&
    (negb (wc (rqs o)) || forallb (fun k => nmem k (wkeys (rqs o))) (rkeys (rsp o))).
  Lemma orphanb_ok o : orphanb o = true -> ~ Orphan o.
  Proof.
    unfold orphanb. intros H. apply andb_true_iff in H as (A & B).
    intros [(R & k & K & N)|(R & k & K & N)]; apply N; apply nmem_in.
    - rewrite R in A. cbn in A. rewrite forallb_forall in A. exact (A k K).
    - rewrite R in B. cbn in B. rewrite forallb_forall in B. exact (B k K).
  Qed.

  Definition finkey (x : @rrec V) : list nat := if final (rv x) then match rk x with Some k => [k] | None => [] end else [].
  Definition finalsb (o : @obs V) : bool := nnodup (flat_map finkey (r (rsp o))).
  Lemma finalsb_ok o : finalsb o = true -> ~ ExtraFinal final o.
  Proof.
    unfold finalsb. intros H (x & y & k & X & Y & P & Kx & Ky & Fx & Fy). apply nnodup_ok in H.
    assert (E : x = y).
    { apply (flat_nodup finkey _ x y k H X Y); unfold finkey; [rewrite Fx, Kx|rewrite Fy, Ky]; left; reflexivity. }
    subst y. exact (P eq_refl).
  Qed.

  Definition srcs (x : @rrec V) : list iid := match rs x with Some i => [i] | None => [] end.
  Definition onceb (d : @dir V) : bool := inodup (flat_map srcs (r d)).
  Lemma onceb_ok d : onceb d = true -> SrcOnce d.
  Proof.
    unfold onceb. intros H x y i X Y Sx Sy. apply inodup_ok in H.
    assert (E : x = y) by (apply (flat_nodup srcs _ x y i H X Y); unfold srcs; [rewrite Sx|rewrite Sy]; left; reflexivity).
    subst y. reflexivity.
  Qed.

  Definition endsb (wl rl : list (nat * st)) : bool :=
    forallb (fun k => negb (is_ended (lookup rl k)) || match lookup wl k with Some s => is_ended (Some s) | None => true end) (map fst rl).
  Lemma endsb_ok wl rl : endsb wl rl = true -> ~ EndConflict wl rl.
  Proof.
    unfold endsb. rewrite forallb_forall. intros H (k & s & R & W & N). specialize (H k (lookup_key _ _ _ R)).
    rewrite R, W in H. cbn in H. destruct s; cbn in H; congruence.
  Qed.

  (** No conflict: each direction fine take by take, each instance taken
      once, and the computed facts. *)
  Theorem noconf_run o : WF o -> SrcOnce (rqs o) -> SrcOnce (rsp o) ->
    (forall x, In x (r (rqs o)) -> Fine ok (rqs o) x) -> (forall x, In x (r (rsp o)) -> Fine ok (rsp o) x) ->
    orphanb o = true -> finalsb o = true -> endsb (cq o) (sq o) = true -> endsb (sr o) (cr o) = true -> ~ Conflict ok final o.
  Proof.
    intros ((D1 & _) & (D2 & _) & _) U1 U2 F1 F2 Or Fi E1 E2 [X|[X|[X|[X|[X|X]]]]].
    - exact (noconf_dir ok _ D1 U1 F1 X).
    - exact (noconf_dir ok _ D2 U2 F2 X).
    - exact (orphanb_ok _ Or X).
    - exact (finalsb_ok _ Fi X).
    - exact (endsb_ok _ _ E1 X).
    - exact (endsb_ok _ _ E2 X).
  Qed.

  (** ** Completeness *)
  Definition sourcedb (d : @dir V) : bool := forallb (fun x => is_some (rs x)) (r d).
  Lemma sourcedb_ok d : sourcedb d = true -> Sourced d.
  Proof. unfold sourcedb. rewrite forallb_forall. intros H x I E. specialize (H x I). rewrite E in H. discriminate H. Qed.

  Definition tracedb (d : @dir V) : bool :=
    forallb (fun x => match rs x with Some i => existsb (iid_eqb i) (map wi (w d)) | None => true end) (r d).
  Lemma tracedb_ok d : tracedb d = true -> Traced d.
  Proof.
    unfold tracedb. rewrite forallb_forall. intros H x i I E. specialize (H x I). rewrite E in H.
    exact (proj1 (memb_in iid_eqb iid_eqb_ok _ _) H).
  Qed.

  Definition fullsb (d : @dir V) : bool := forallb (fun y => fullb (wv y)) (w d) && forallb (fun x => fullb (rv x)) (r d).
  Lemma fullsb_ok d : fullsb d = true -> Full full d.
  Proof.
    unfold fullsb. intros H. apply andb_true_iff in H as (A & B). rewrite forallb_forall in A, B.
    split; [intros y I|intros x I]; apply fullb_ok; [exact (A y I)|exact (B x I)].
  Qed.

  Definition recb (d : @dir V) : bool := wc d && rc d.

  Definition evb (o : @obs V) : bool :=
    negb (origin_mirrored (pc o)) && negb (origin_mirrored (ps o)) && recb (rqs o) && recb (rsp o) &&
    sourcedb (rqs o) && sourcedb (rsp o) && tracedb (rqs o) && tracedb (rsp o) && fullsb (rqs o) && fullsb (rsp o).

  Lemma evb_ok o : evb o = true -> Evidence full o.
  Proof.
    unfold evb, recb. intros H. rewrite !andb_true_iff in H.
    destruct H as (((((((((A1 & A2) & (R1 & R2)) & (R3 & R4)) & S1) & S2) & T1) & T2) & F1) & F2).
    split; [split|]; [destruct (pc o); cbn in A1; congruence|destruct (ps o); cbn in A2; congruence|].
    split; [split; assumption|split; [split; assumption|]].
    split; [exact (sourcedb_ok _ S1)|split; [exact (sourcedb_ok _ S2)|split; [exact (tracedb_ok _ T1)|split; [exact (tracedb_ok _ T2)|]]]].
    split; [exact (fullsb_ok _ F1)|exact (fullsb_ok _ F2)].
  Qed.

  Definition closedb (l : list (nat * st)) (keys : list nat) : bool := forallb (fun k => is_closed (lookup l k)) keys.
  Lemma closedb_ok l keys : closedb l keys = true -> Closed l keys.
  Proof.
    unfold closedb. rewrite forallb_forall. intros H k K. specialize (H k K). destruct (lookup l k) as [s|]; [|discriminate]. exists s. auto.
  Qed.

  Definition takenb (d : @dir V) (wl rl : list (nat * st)) : bool :=
    forallb (fun y => existsb (fun x => match rs x with Some i => iid_eqb i (wi y) | None => false end) (r d) ||
      match wk y with Some k => is_aborted (lookup wl k) || is_aborted (lookup rl k) | None => false end) (w d).
  Lemma takenb_ok d wl rl : takenb d wl rl = true -> Taken d wl rl.
  Proof.
    unfold takenb. rewrite forallb_forall. intros H y Y. specialize (H y Y). apply orb_true_iff in H as [H|H].
    - left. apply existsb_exists in H as (x & X & E). exists x. split; [exact X|]. destruct (rs x) as [i|]; [|discriminate E].
      apply iid_eqb_ok in E. rewrite E. reflexivity.
    - right. destruct (wk y) as [k|]; [|discriminate H]. exists k. split; [reflexivity|].
      apply orb_true_iff in H as [H|H]; [left|right]; exact (is_aborted_ok _ H).
  Qed.

  Definition finb (o : @obs V) : bool :=
    let ks := wkeys (rqs o) in let rd := rkeys (rqs o) in
    closedb (cq o) ks && closedb (cr o) ks &&
    forallb (fun k => (nmem k rd && is_closed (lookup (sq o) k) && is_closed (lookup (sr o) k)) || (negb (nmem k rd) && is_aborted (lookup (cq o) k))) ks &&
    takenb (rqs o) (cq o) (sq o) && takenb (rsp o) (sr o) (cr o) &&
    forallb (fun k => negb (is_ended (lookup (cr o) k)) || existsb (fun x => match rk x with Some j => Nat.eqb j k && final (rv x) | None => false end) (r (rsp o))) (map fst (cr o)).

  Lemma finb_ok o : finb o = true -> Finished final o.
  Proof.
    unfold finb, Finished. cbv zeta. intros H. rewrite !andb_true_iff in H. destruct H as (((((A1 & A2) & R) & T1) & T2) & E).
    split; [exact (closedb_ok _ _ A1)|split; [exact (closedb_ok _ _ A2)|split; [|split; [exact (takenb_ok _ _ _ T1)|split; [exact (takenb_ok _ _ _ T2)|]]]]].
    - rewrite forallb_forall in R. intros k K. specialize (R k K). apply orb_true_iff in R as [R|R]; rewrite !andb_true_iff in R.
      + destruct R as ((M & C1) & C2). left. split; [exact (proj1 (nmem_in _ _) M)|].
        split; intros j [<-|[]]; [destruct (lookup (sq o) k) as [s|]|destruct (lookup (sr o) k) as [s|]]; try discriminate; exists s; auto.
      + destruct R as (M & Ab). right. split; [|exact (is_aborted_ok _ Ab)]. intros I. apply (proj2 (nmem_in _ _)) in I. rewrite I in M. discriminate M.
    - rewrite forallb_forall in E. intros k L. specialize (E k (lookup_key _ _ _ L)). rewrite L in E. cbn in E.
      apply existsb_exists in E as (x & I & F). destruct (rk x) as [j|] eqn:K; [|discriminate F]. apply andb_true_iff in F as (J & F).
      apply Nat.eqb_eq in J. subst j. exists x. auto.
  Qed.

  Definition completeb (o : @obs V) : bool := evb o && finb o.
  Lemma completeb_ok o : completeb o = true -> Complete full final o.
  Proof. unfold completeb. intros H. apply andb_true_iff in H as (A & B). split; [exact (evb_ok _ A)|exact (finb_ok _ B)]. Qed.

  (** A run judged safe: well-formed, complete and free of the computed
      conflicts by computation, each direction delivered as written. *)
  Theorem safe_run (ok_refl : forall v, ok v v) o : wfb o = true -> completeb o = true -> orphanb o = true -> finalsb o = true ->
    endsb (cq o) (sq o) = true -> endsb (sr o) (cr o) = true ->
    r (rqs o) = delivered (w (rqs o)) -> r (rsp o) = delivered (w (rsp o)) -> Safe ok full final o.
  Proof.
    intros W C Or Fi E1 E2 Q R. pose proof (wfb_ok _ W) as Wf. split; [exact Wf|split; [|exact (completeb_ok _ C)]].
    destruct Wf as ((D1 & _) & (D2 & _) & _).
    apply (noconf_run o (wfb_ok _ W)); try assumption.
    - destruct (rqs o) as [a b c d]. cbn in Q |- *. subst b. apply delivered_once, D1.
    - destruct (rsp o) as [a b c d]. cbn in R |- *. subst b. apply delivered_once, D2.
    - destruct (rqs o) as [a b c d]. cbn in Q |- *. subst b. apply delivered_fine, ok_refl.
    - destruct (rsp o) as [a b c d]. cbn in R |- *. subst b. apply delivered_fine, ok_refl.
  Qed.

  (** No conflict for delivery as written. *)
  Theorem noconf_delivered (ok_refl : forall v, ok v v) o : wfb o = true -> orphanb o = true -> finalsb o = true ->
    endsb (cq o) (sq o) = true -> endsb (sr o) (cr o) = true ->
    r (rqs o) = delivered (w (rqs o)) -> r (rsp o) = delivered (w (rsp o)) -> ~ Conflict ok final o.
  Proof.
    intros W Or Fi E1 E2 Q R. pose proof (wfb_ok _ W) as ((D1 & _) & (D2 & _) & _).
    apply (noconf_run o (wfb_ok _ W)); try assumption.
    - destruct (rqs o) as [a b c d]. cbn in Q |- *. subst b. apply delivered_once, D1.
    - destruct (rsp o) as [a b c d]. cbn in R |- *. subst b. apply delivered_once, D2.
    - destruct (rqs o) as [a b c d]. cbn in Q |- *. subst b. apply delivered_fine, ok_refl.
    - destruct (rsp o) as [a b c d]. cbn in R |- *. subst b. apply delivered_fine, ok_refl.
  Qed.

  (** Safe, take by take. *)
  Theorem safe_check o : wfb o = true -> completeb o = true -> orphanb o = true -> finalsb o = true ->
    endsb (cq o) (sq o) = true -> endsb (sr o) (cr o) = true -> onceb (rqs o) = true -> onceb (rsp o) = true ->
    (forall x, In x (r (rqs o)) -> Fine ok (rqs o) x) -> (forall x, In x (r (rsp o)) -> Fine ok (rsp o) x) -> Safe ok full final o.
  Proof.
    intros W C Or Fi E1 E2 U1 U2 F1 F2. split; [exact (wfb_ok _ W)|split; [|exact (completeb_ok _ C)]].
    apply (noconf_run o (wfb_ok _ W)); try assumption; apply onceb_ok; assumption.
  Qed.

  (** The same, short of completeness: a safe prefix. *)
  Theorem prefix_run (ok_refl : forall v, ok v v) o : wfb o = true -> evb o = true -> orphanb o = true -> finalsb o = true ->
    endsb (cq o) (sq o) = true -> endsb (sr o) (cr o) = true ->
    r (rqs o) = delivered (w (rqs o)) -> r (rsp o) = delivered (w (rsp o)) -> PrefixOK ok full final o.
  Proof.
    intros W C Or Fi E1 E2 Q R. pose proof (wfb_ok _ W) as Wf. split; [exact Wf|split; [|exact (evb_ok _ C)]].
    destruct Wf as ((D1 & _) & (D2 & _) & _).
    apply (noconf_run o (wfb_ok _ W)); try assumption.
    - destruct (rqs o) as [a b c d]. cbn in Q |- *. subst b. apply delivered_once, D1.
    - destruct (rsp o) as [a b c d]. cbn in R |- *. subst b. apply delivered_once, D2.
    - destruct (rqs o) as [a b c d]. cbn in Q |- *. subst b. apply delivered_fine, ok_refl.
    - destruct (rsp o) as [a b c d]. cbn in R |- *. subst b. apply delivered_fine, ok_refl.
  Qed.

End Dec.
