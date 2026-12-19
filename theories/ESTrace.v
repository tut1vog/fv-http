(** * ES12-ES17 (file ESTrace): the global trace of an asynchronous run

    ES12.  A run with its history ([ARunH]: every state with the labels
    of the step leaving it).  Five counters ([lv]): the front's commits
    ([ncm]), the intermediary's commits on hop 1, enqueues, writes on hop
    2, the back end's commits on hop 2.  The global trace is built from
    the blocks of these counters ([ESBlocks]):
    - front commit [c]: [GCommit 0 c (o c); GStart 1 c c; GFin 1 c]
      (as in [ktrace]);
    - hop-1 commit [g]: [GCommit 1 g g];
    - enqueue of commit [i]: [AEnq i] (only in [atrace]);
    - write [j] on hop 2: [GStart 2 j j; GFin 2 j];
    - back-end commit [g]: [GCommit 2 g g].
    [atrace] keeps the enqueues ([aev]); [gtrace] is its projection to
    SD's event type [gev] ([gtrace_atrace]), on which every SD trace
    property ([LifeSafe], [CommitOnce], [CommitCover], [GlobalCoherence],
    [Back]) is defined.  Unlike [ktrace], a hop-1 commit and the write
    of its forward are separate events, with any number of events between
    them.

    ES13 [es_front_proj]: the history's front states are a run of
    [StpX] ([fhist]), and the trace's segment-0 projection is
    [SDTransChain.ctrace] of that run: the object SD's front-level
    theorems are about, for the actual front run.

    ES14 [es_back_proj]: the history's hop-2 states give an [Exec] of
    hop 2 ([bhist]), and the hop-2 part of the trace's segment-1
    projection is the block trace of that execution ([h2trace]).

    ES15-ES16 [es_status], [es_causal], [es_fifo], [es_unique]: every
    hop-1 commit [i] is in exactly one of three states -- committed and
    not enqueued, enqueued and not written (at queue position [i - |W|]),
    written (its write's content is [fwd] of it) -- read off the trace;
    its events come in the order commit, enqueue, write, back-end commit;
    enqueues and writes are in commit order; every event occurs once.

    ES17 [es_async_integrity]: [AsyncIntegrity] -- lifecycle safety of
    both segments ([LifeSafe]), [CommitOnce], provenance of every write,
    and pending consistency (the pending requests are exactly
    [Q ++ skipn n C], none of them has a write event) -- holds for every
    finite asynchronous run, with pending requests present.  Premises:
    hop 2's reader contract ([faithful_tr], [accept_stable], as for
    [joint_trace]) and, at every state of the history, the front's
    commits bound the intermediary's ([Bd], as for [joint_trace]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompTrace SDMsg SDObsJoint SDTrans SDTransChain SDTransMulti SDTransH23
  SDTransJoint ESAsync ESBlocks.
Import ListNotations.

(** ** ES12: events *)
Inductive aev := AG (g : gev) | AEnq (i : nat).

Definition evA (o : nat -> nat) (b : nat * nat) : list aev :=
  match b with
  | (0, c) => [AG (GCommit 0 c (o c)); AG (GStart 1 c c); AG (GFin 1 c)]
  | (1, g) => [AG (GCommit 1 g g)]
  | (2, i) => [AEnq i]
  | (3, j) => [AG (GStart 2 j j); AG (GFin 2 j)]
  | (4, g) => [AG (GCommit 2 g g)]
  | _ => []
  end.

Definition gof (e : aev) : list gev := match e with AG g => [g] | AEnq _ => [] end.
Definition evG (o : nat -> nat) (b : nat * nat) : list gev := flat_map gof (evA o b).

Lemma evG_inv o b r g : nth_error (evG o b) r = Some g ->
  match g with
  | GCommit 0 c j => b = (0, c) /\ r = 0 /\ j = o c
  | GStart 1 j i => b = (0, j) /\ r = 1 /\ i = j
  | GFin 1 j => b = (0, j) /\ r = 2
  | GCommit 1 p j => b = (1, p) /\ r = 0 /\ j = p
  | GStart 2 j i => b = (3, j) /\ r = 0 /\ i = j
  | GFin 2 j => b = (3, j) /\ r = 1
  | GCommit 2 p j => b = (4, p) /\ r = 0 /\ j = p
  | _ => False
  end.
Proof.
  destruct b as [k j]. intros E.
  destruct k as [|[|[|[|[|k]]]]]; destruct r as [|[|[|r]]]; cbn in E; try discriminate E;
    first [injection E as <-; cbn; auto | destruct r; discriminate E].
Qed.

Lemma evA_enq o b r i : nth_error (evA o b) r = Some (AEnq i) -> b = (2, i) /\ r = 0.
Proof.
  destruct b as [k j]. intros E.
  destruct k as [|[|[|[|[|k]]]]]; destruct r as [|[|[|r]]]; cbn in E; try discriminate E;
    first [injection E as <-; auto | destruct r; discriminate E].
Qed.

Lemma evA_ag o b r g : nth_error (evA o b) r = Some (AG g) -> exists r', nth_error (evG o b) r' = Some g.
Proof.
  destruct b as [k j]. intros E.
  destruct k as [|[|[|[|[|k]]]]]; destruct r as [|[|[|r]]]; cbn in E; try discriminate E;
    first [injection E as <-; first [exists 0; reflexivity|exists 1; reflexivity|exists 2; reflexivity] | destruct r; discriminate E].
Qed.

Lemma ag_evA o b r g : nth_error (evG o b) r = Some g -> nth_error (evA o b) r = Some (AG g).
Proof.
  destruct b as [k j]. intros E.
  destruct k as [|[|[|[|[|k]]]]]; destruct r as [|[|[|r]]]; cbn in E |- *; try discriminate E;
    first [injection E as <-; reflexivity | destruct r; discriminate E].
Qed.

Lemma local0_evG o b : local 0 (evG o b) =
  match b with (0, c) => [ACommit c; BStart c c; BFin c] | (1, g) => [BCommit g] | _ => [] end.
Proof. destruct b as [k j]. destruct k as [|[|[|[|[|k]]]]]; reflexivity. Qed.

Lemma local1_evG o b : local 1 (evG o b) =
  match b with (1, g) => [ACommit g] | (3, j) => [BStart j j; BFin j] | (4, g) => [BCommit g] | _ => [] end.
Proof. destruct b as [k j]. destruct k as [|[|[|[|[|k]]]]]; reflexivity. Qed.

Lemma flat_map_map' {A B C} (f : B -> list C) (g : A -> B) l : flat_map f (map g l) = flat_map (fun x => f (g x)) l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma flat_map_ext' {A B} (f g : A -> list B) l : (forall x, f x = g x) -> flat_map f l = flat_map g l.
Proof. intros E. induction l as [|a l IH]; [reflexivity|]. cbn. rewrite E, IH. reflexivity. Qed.

Section ATrace.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].
  Variable ncm : X -> nat.
  Hypothesis FInit : ncm x0 = 0.
  Hypothesis NMono : forall x x', StpX x x' -> ncm x <= ncm x'.
  Variable o : nat -> nat.

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation ast := (ast X).
  Local Abbreviation obs := (obs X).
  Local Abbreviation AStep := (AStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation ARun := (ARun X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation a0 := (a0 X x0).
  Local Abbreviation ax := (ax X).
  Local Abbreviation aq := (aq X).
  Local Abbreviation an := (an X).
  Local Abbreviation ab := (ab X).

  (** ** ES12: runs with their history *)
  Inductive ARunH : ast -> list (ast * list obs) -> Prop :=
  | ARH0 : ARunH a0 []
  | ARHS a a' hs l : ARunH a hs -> AStep a l a' -> ARunH a' (hs ++ [(a, l)]).

  Definition labels (hs : list (ast * list obs)) : list obs := flat_map snd hs.

  Lemma arunh_arun a hs : ARunH a hs -> ARun a (labels hs).
  Proof.
    induction 1 as [|a a' hs l H IH St]; [constructor|]. unfold labels in *. rewrite flat_map_app. cbn. rewrite app_nil_r.
    eapply ARS; eassumption.
  Qed.

  Lemma arun_arunh a t : ARun a t -> exists hs, ARunH a hs /\ labels hs = t.
  Proof.
    induction 1 as [|a a' t l H (hs & Hh & E) St]; [exists []; split; [constructor|reflexivity]|].
    exists (hs ++ [(a, l)]). split; [econstructor; eassumption|]. unfold labels in *. rewrite flat_map_app, E. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  (** The counters. *)
  Definition lv (k : nat) (a : ast) : nat :=
    match k with
    | 0 => ncm (ax a)
    | 1 => length (got (s1 (ax a)))
    | 2 => an a
    | 3 => length (fwds (ab a))
    | 4 => length (got (ab a))
    | _ => 0
    end.

  Definition ablk (hs : list (ast * list obs)) (a : ast) : list (nat * nat) := blk ast 5 lv (map fst hs ++ [a]).
  Definition atrace (hs : list (ast * list obs)) (a : ast) : list aev := flat_map (evA o) (ablk hs a).
  Definition gtrace (hs : list (ast * list obs)) (a : ast) : list gev := flat_map (evG o) (ablk hs a).

  Theorem gtrace_atrace hs a : gtrace hs a = flat_map gof (atrace hs a).
  Proof. unfold gtrace, atrace, evG. induction (ablk hs a) as [|b l IH]; [reflexivity|]. cbn. rewrite flat_map_app, IH. reflexivity. Qed.

  (** The bound of [joint_trace]: the front commits at least as much as the intermediary. *)
  Definition Bd (hs : list (ast * list obs)) (a : ast) : Prop :=
    forall Y, In Y (map fst hs ++ [a]) -> length (got (s1 (ax Y))) <= ncm (ax Y).

  Lemma bd_prefix hs a l a' : Bd (hs ++ [(a, l)]) a' -> Bd hs a.
  Proof.
    intros B Y I. apply B. rewrite map_app. cbn. rewrite <- app_assoc. apply in_app_or in I as [I|I]; apply in_or_app; [left; exact I|].
    right. destruct I as [<-|[]]. left. reflexivity.
  Qed.

  Lemma write_got s w s' : Step3 s (EWrite qwrite w) s' -> got s' = got s.
  Proof. intros St. inversion St; subst. reflexivity. Qed.

  Lemma chn_of a t : ARun a t -> length (got (s1 (ax a))) <= ncm (ax a) -> Chn ast 5 lv a.
  Proof.
    intros H B. destruct (es_source_map _ _ _ _ _ _ _ _ _ _ H) as (Ln & L & _).
    destruct (proj2 (es_qinv _ _ _ _ _ _ _ _ _ _ H)) as (R & _).
    pose proof (trace_safe _ _ _ _ wb3 view3 R3 P3 mr3 Hf3 Hs3 _ R) as (_ & P & _).
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
    intros k Lk. destruct k as [|[|[|[|k]]]]; cbn [lv]; lia.
  Qed.

  Lemma lv_mono a l a' : AStep a l a' -> forall k, lv k a <= lv k a'.
  Proof.
    intros St k. destruct St as [x x' q n s Sx G|x x' q n s r Sx G|x q n s r Er|x r q n s s' W|x q n s s' e B W];
      destruct k as [|[|[|[|[|k]]]]]; cbn [lv ESAsync.ax ESAsync.an ESAsync.ab]; try lia.
    - exact (NMono _ _ Sx).
    - rewrite G. lia.
    - exact (NMono _ _ Sx).
    - rewrite G, length_app. lia.
    - rewrite (proj1 (write_fwds _ _ _ _ _ _ W)), length_app. lia.
    - rewrite (write_got _ _ _ W). lia.
    - rewrite (proj1 (bev_fwds _ _ _ _ _ _ B W)). lia.
    - exact (step_got_mono _ _ _ _ _ _ W).
  Qed.

  Theorem arunh_lrun a hs : ARunH a hs -> Bd hs a -> LRun ast 5 lv (map fst hs) a.
  Proof.
    induction 1 as [|a a' hs l H IH St]; intros B.
    - apply LR0.
      + intros k. destruct k as [|[|[|[|[|k]]]]]; cbn; rewrite ?FInit, ?X0; reflexivity.
      + intros k Lk. destruct k as [|[|[|[|k]]]]; cbn; rewrite ?FInit, ?X0; cbn; lia.
    - rewrite map_app. cbn. apply LRS; [exact (IH (bd_prefix _ _ _ _ B))|exact (lv_mono _ _ _ St)|].
      apply (chn_of _ (labels (hs ++ [(a, l)]))); [exact (arunh_arun _ _ (ARHS _ _ _ _ H St))|].
      apply B. apply in_or_app. right. left. reflexivity.
  Qed.

  (** ** ES17 (first part): the trace properties of [joint_trace], for asynchronous runs *)
  Lemma prod_local0 b r j : nth_error (local 0 (evG o b)) r = Some (BCommit j) -> b = (1, j).
  Proof.
    rewrite local0_evG. destruct b as [k jj]. destruct k as [|[|[|[|[|k]]]]]; destruct r as [|[|[|r]]]; cbn; intros E;
      try discriminate E; first [injection E as ->; reflexivity | destruct r; discriminate E].
  Qed.

  Lemma prod_local1 b r j : nth_error (local 1 (evG o b)) r = Some (BCommit j) -> b = (4, j).
  Proof.
    rewrite local1_evG. destruct b as [k jj]. destruct k as [|[|[|[|[|k]]]]]; destruct r as [|[|[|r]]]; cbn; intros E;
      try discriminate E; first [injection E as ->; reflexivity | destruct r; discriminate E].
  Qed.

  Lemma in_split_in {T} (B p s : list T) x : B = p ++ x :: s -> In x B.
  Proof. intros ->. apply in_or_app. right. left. reflexivity. Qed.

  Section Props.
    Variables (a : ast) (hs : list (ast * list obs)).
    Hypothesis H : ARunH a hs.
    Hypothesis B : Bd hs a.
    Let LR := arunh_lrun a hs H B.
    Let Bk := ablk hs a.
    Let ND : NoDup Bk := blk_nodup _ _ _ _ _ LR.

    Lemma bk_in k j : In (k, j) Bk <-> k < 5 /\ j < lv k a.
    Proof. exact (blk_in _ _ _ _ _ LR k j). Qed.

    Lemma bk_before k k' j : k' < k -> In (k, j) Bk -> Before Bk (k', j) (k, j).
    Proof. exact (blk_before _ _ _ _ _ LR k k' j). Qed.

    Lemma tr_g t g : nth_error (gtrace hs a) t = Some g -> exists b r, In b Bk /\ nth_error (evG o b) r = Some g.
    Proof. intros E. destruct (tr_inv _ _ (evG o) Bk t g E) as (p & b & s & r & Eb & _ & Er). exists b, r. split; [exact (in_split_in _ _ _ _ Eb)|exact Er]. Qed.

    Theorem es_life0 : LifeSafe (local 0 (gtrace hs a)).
    Proof.
      unfold gtrace. rewrite local_flat_map. intros p j A. unfold At in A.
      assert (P : forall x r, nth_error (local 0 (evG o x)) r = Some (BCommit j) -> x = (1, j)) by (intros x r; apply prod_local1 || apply prod_local0).
      destruct (tr_inv _ _ _ Bk p _ A) as (pp & x & s & r & Eb & _ & Ex). pose proof (P _ _ Ex) as ->.
      pose proof (bk_before 1 0 j ltac:(lia) (in_split_in _ _ _ _ Eb)) as Bf.
      destruct (tr_before _ _ _ Bk p _ (1, j) (0, j) 1 (BStart j j) ND A P Bf ltac:(reflexivity)) as (q & Lq & Eq).
      destruct (tr_before _ _ _ Bk p _ (1, j) (0, j) 0 (ACommit j) ND A P Bf ltac:(reflexivity)) as (q' & Lq' & Eq').
      exists j, q, q'. unfold At. auto.
    Qed.

    Theorem es_life1 : LifeSafe (local 1 (gtrace hs a)).
    Proof.
      unfold gtrace. rewrite local_flat_map. intros p j A. unfold At in A.
      assert (P : forall x r, nth_error (local 1 (evG o x)) r = Some (BCommit j) -> x = (4, j)) by (intros x r; apply prod_local1).
      destruct (tr_inv _ _ _ Bk p _ A) as (pp & x & s & r & Eb & _ & Ex). pose proof (P _ _ Ex) as ->.
      pose proof (in_split_in _ _ _ _ Eb) as I4.
      destruct (tr_before _ _ _ Bk p _ (4, j) (3, j) 0 (BStart j j) ND A P (bk_before 4 3 j ltac:(lia) I4)
                  ltac:(reflexivity)) as (q & Lq & Eq).
      destruct (tr_before _ _ _ Bk p _ (4, j) (1, j) 0 (ACommit j) ND A P (bk_before 4 1 j ltac:(lia) I4)
                  ltac:(reflexivity)) as (q' & Lq' & Eq').
      exists j, q, q'. unfold At. auto.
    Qed.

    Definition cprod (k p : nat) : nat * nat := match k with 0 => (0, p) | 1 => (1, p) | _ => (4, p) end.

    Theorem es_commit_once : CommitOnce (gtrace hs a).
    Proof.
      intros t t' k p j j' E E'.
      assert (P : forall jj x r, nth_error (evG o x) r = Some (GCommit k p jj) -> x = cprod k p /\ r = 0).
      { intros jj x r Ex. pose proof (evG_inv _ _ _ _ Ex) as I. destruct k as [|[|[|k]]]; cbn; try tauto; destruct I as (-> & -> & _); auto. }
      exact (tr_unique _ _ _ Bk t t' _ _ (cprod k p) 0 ND E E' (P j) (P j')).
    Qed.

    Theorem es_shapes :
      (forall t c j, nth_error (gtrace hs a) t = Some (GCommit 0 c j) -> c < lv 0 a /\ j = o c) /\
      (forall t g j, nth_error (gtrace hs a) t = Some (GCommit 1 g j) -> g < lv 1 a /\ j = g) /\
      (forall t g j, nth_error (gtrace hs a) t = Some (GCommit 2 g j) -> g < lv 4 a /\ j = g) /\
      (forall t k p j, nth_error (gtrace hs a) t = Some (GCommit k p j) -> k <= 2) /\
      (forall t k j i, nth_error (gtrace hs a) t = Some (GStart (S k) j i) ->
         i = j /\ ((k = 0 /\ j < lv 0 a) \/ (k = 1 /\ j < lv 3 a))).
    Proof.
      split; [|split; [|split; [|split]]].
      - intros t c j E. destruct (tr_g t _ E) as (b & r & Ib & Eb). apply evG_inv in Eb as (-> & _ & ->).
        apply bk_in in Ib. split; [lia|reflexivity].
      - intros t g j E. destruct (tr_g t _ E) as (b & r & Ib & Eb). apply evG_inv in Eb as (-> & _ & ->).
        apply bk_in in Ib. split; [lia|reflexivity].
      - intros t g j E. destruct (tr_g t _ E) as (b & r & Ib & Eb). apply evG_inv in Eb as (-> & _ & ->).
        apply bk_in in Ib. split; [lia|reflexivity].
      - intros t k p j E. destruct (tr_g t _ E) as (b & r & Ib & Eb). apply evG_inv in Eb. destruct k as [|[|[|k]]]; [lia|lia|lia|contradiction].
      - intros t k j i E. destruct (tr_g t _ E) as (b & r & Ib & Eb). apply evG_inv in Eb.
        destruct k as [|[|k]]; [| |contradiction]; destruct Eb as (-> & _ & ->); apply bk_in in Ib; split; auto; [left|right]; split; lia.
    Qed.

    Theorem es_cover :
      (forall c, c < lv 0 a -> exists t, nth_error (gtrace hs a) t = Some (GCommit 0 c (o c))) /\
      (forall g, g < lv 1 a -> exists t, nth_error (gtrace hs a) t = Some (GCommit 1 g g)) /\
      (forall j, j < lv 3 a -> exists t, nth_error (gtrace hs a) t = Some (GStart 2 j j)) /\
      (forall g, g < lv 4 a -> exists t, nth_error (gtrace hs a) t = Some (GCommit 2 g g)).
    Proof.
      split; [|split; [|split]]; intros c Lc;
        [apply (tr_in _ _ _ Bk (0, c) 0)|apply (tr_in _ _ _ Bk (1, c) 0)|apply (tr_in _ _ _ Bk (3, c) 0)|apply (tr_in _ _ _ Bk (4, c) 0)];
        try reflexivity; apply bk_in; split; lia.
    Qed.

    (** ** ES15-ES16: the stages of a request, read off [atrace] *)
    Definition HasA (e : aev) : Prop := exists t, nth_error (atrace hs a) t = Some e.

    Lemma tr_a t e : nth_error (atrace hs a) t = Some e -> exists b r, In b Bk /\ nth_error (evA o b) r = Some e.
    Proof. intros E. destruct (tr_inv _ _ (evA o) Bk t e E) as (p & b & s & r & Eb & _ & Er). exists b, r. split; [exact (in_split_in _ _ _ _ Eb)|exact Er]. Qed.

    Lemma hasA_g g : HasA (AG g) -> exists b r, In b Bk /\ nth_error (evG o b) r = Some g.
    Proof. intros (t & E). destruct (tr_a t _ E) as (b & r & Ib & Eb). destruct (evA_ag _ _ _ _ Eb) as (r' & E'). eauto. Qed.

    Theorem es_stage i :
      (HasA (AG (GCommit 1 i i)) <-> i < lv 1 a) /\
      (HasA (AEnq i) <-> i < lv 2 a) /\
      ((exists j, HasA (AG (GStart 2 i j))) <-> i < lv 3 a) /\
      ((exists j, HasA (AG (GCommit 2 i j))) <-> i < lv 4 a).
    Proof.
      split; [|split; [|split]]; split.
      - intros Hh. destruct (hasA_g _ Hh) as (b & r & Ib & Eb). apply evG_inv in Eb as (-> & _). apply bk_in in Ib. lia.
      - intros L. apply (tr_in _ _ _ Bk (1, i) 0); [apply bk_in; split; lia|reflexivity].
      - intros (t & E). destruct (tr_a t _ E) as (b & r & Ib & Eb). apply evA_enq in Eb as (-> & _). apply bk_in in Ib. lia.
      - intros L. apply (tr_in _ _ _ Bk (2, i) 0); [apply bk_in; split; lia|reflexivity].
      - intros (j & Hh). destruct (hasA_g _ Hh) as (b & r & Ib & Eb). apply evG_inv in Eb as (-> & _). apply bk_in in Ib. lia.
      - intros L. exists i. apply (tr_in _ _ _ Bk (3, i) 0); [apply bk_in; split; lia|reflexivity].
      - intros (j & Hh). destruct (hasA_g _ Hh) as (b & r & Ib & Eb). apply evG_inv in Eb as (-> & _). apply bk_in in Ib. lia.
      - intros L. exists i. apply (tr_in _ _ _ Bk (4, i) 0); [apply bk_in; split; lia|reflexivity].
    Qed.

    (** The producers of the stage events in [atrace]. *)
    Lemma prodA k i x r e : e = AG (GCommit 1 i i) /\ k = 1 \/ e = AEnq i /\ k = 2 \/ e = AG (GStart 2 i i) /\ k = 3 \/
      e = AG (GCommit 2 i i) /\ k = 4 -> nth_error (evA o x) r = Some e -> x = (k, i).
    Proof.
      intros C Ex. destruct C as [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
      - destruct (evA_ag _ _ _ _ Ex) as (r' & E'). apply evG_inv in E' as (-> & _). reflexivity.
      - apply evA_enq in Ex as (-> & _). reflexivity.
      - destruct (evA_ag _ _ _ _ Ex) as (r' & E'). apply evG_inv in E' as (-> & _). reflexivity.
      - destruct (evA_ag _ _ _ _ Ex) as (r' & E'). apply evG_inv in E' as (-> & _). reflexivity.
    Qed.

    (** Causality: commit, then enqueue, then write, then back-end commit. *)
    Theorem es_causal i :
      (forall t, nth_error (atrace hs a) t = Some (AEnq i) ->
         exists t', t' < t /\ nth_error (atrace hs a) t' = Some (AG (GCommit 1 i i))) /\
      (forall t, nth_error (atrace hs a) t = Some (AG (GStart 2 i i)) ->
         exists t', t' < t /\ nth_error (atrace hs a) t' = Some (AEnq i)) /\
      (forall t, nth_error (atrace hs a) t = Some (AG (GCommit 2 i i)) ->
         exists t', t' < t /\ nth_error (atrace hs a) t' = Some (AG (GFin 2 i))).
    Proof.
      split; [|split]; intros t E; destruct (tr_inv _ _ _ Bk t _ E) as (pp & x & s & r & Eb & _ & Ex).
      - pose proof (prodA 2 i x r _ ltac:(tauto) Ex) as ->.
        exact (tr_before _ _ _ Bk t _ (2, i) (1, i) 0 _ ND E (fun x r => prodA 2 i x r _ ltac:(tauto))
                 (bk_before 2 1 i ltac:(lia) (in_split_in _ _ _ _ Eb)) eq_refl).
      - pose proof (prodA 3 i x r _ ltac:(tauto) Ex) as ->.
        exact (tr_before _ _ _ Bk t _ (3, i) (2, i) 0 _ ND E (fun x r => prodA 3 i x r _ ltac:(tauto))
                 (bk_before 3 2 i ltac:(lia) (in_split_in _ _ _ _ Eb)) eq_refl).
      - pose proof (prodA 4 i x r _ ltac:(tauto) Ex) as ->.
        exact (tr_before _ _ _ Bk t _ (4, i) (3, i) 1 _ ND E (fun x r => prodA 4 i x r _ ltac:(tauto))
                 (bk_before 4 3 i ltac:(lia) (in_split_in _ _ _ _ Eb)) eq_refl).
    Qed.

    (** FIFO: enqueues and writes come in commit order. *)
    Theorem es_fifo i i' : i < i' ->
      (forall t', nth_error (atrace hs a) t' = Some (AEnq i') ->
         exists t, t < t' /\ nth_error (atrace hs a) t = Some (AEnq i)) /\
      (forall t', nth_error (atrace hs a) t' = Some (AG (GStart 2 i' i')) ->
         exists t, t < t' /\ nth_error (atrace hs a) t = Some (AG (GStart 2 i i))).
    Proof.
      intros Li. split; intros t' E; destruct (tr_inv _ _ _ Bk t' _ E) as (pp & x & s & r & Eb & _ & Ex).
      - pose proof (prodA 2 i' x r _ ltac:(tauto) Ex) as ->.
        exact (tr_before _ _ _ Bk t' _ (2, i') (2, i) 0 _ ND E (fun x r => prodA 2 i' x r _ ltac:(tauto))
                 (blk_fifo _ _ _ _ _ LR 2 i i' Li (in_split_in _ _ _ _ Eb)) eq_refl).
      - pose proof (prodA 3 i' x r _ ltac:(tauto) Ex) as ->.
        exact (tr_before _ _ _ Bk t' _ (3, i') (3, i) 0 _ ND E (fun x r => prodA 3 i' x r _ ltac:(tauto))
                 (blk_fifo _ _ _ _ _ LR 3 i i' Li (in_split_in _ _ _ _ Eb)) eq_refl).
    Qed.

    (** Uniqueness: every event of [atrace] occurs once. *)
    Theorem es_unique t t' e : nth_error (atrace hs a) t = Some e -> nth_error (atrace hs a) t' = Some e -> t = t'.
    Proof.
      intros E E'. destruct (tr_inv _ _ _ Bk t e E) as (p & x & s & r & Eb & -> & Ex).
      destruct (tr_inv _ _ _ Bk t' e E') as (p' & x' & s' & r' & Eb' & -> & Ex').
      assert (Ux : x = x' /\ r = r').
      { destruct e as [g|i].
        - destruct (evA_ag _ _ _ _ Ex) as (q & Eq). destruct (evA_ag _ _ _ _ Ex') as (q' & Eq').
          pose proof (evG_inv _ _ _ _ Eq) as I. pose proof (evG_inv _ _ _ _ Eq') as I'.
          assert (Ex2 := ag_evA _ _ _ _ Eq). assert (Ex2' := ag_evA _ _ _ _ Eq').
          assert (Ebx : x = x').
          { destruct g as [[|[|[|k]]] p0 j|k p0|[|[|[|k]]] j i|[|[|[|k]]] j|k j]; try contradiction;
              destruct I as (-> & _); destruct I' as (-> & _); reflexivity. }
          subst x'. split; [reflexivity|].
          destruct x as [kk jj]. destruct kk as [|[|[|[|[|kk]]]]]; destruct r as [|[|[|r]]]; destruct r' as [|[|[|r']]];
            cbn in Ex, Ex'; try discriminate; try reflexivity;
            try (destruct r; discriminate); try (destruct r'; discriminate); congruence.
        - apply evA_enq in Ex as (-> & ->). apply evA_enq in Ex' as (-> & ->). auto. }
      destruct Ux as (<- & <-). rewrite (split_unique _ Bk p p' s s' x ND Eb Eb'). reflexivity.
    Qed.

    (** ES15: the three stages of a hop-1 commit, with the queue and the writes. *)
    Theorem es_status i : i < lv 1 a ->
      (lv 2 a <= i /\ ~ HasA (AEnq i) /\ (forall j, ~ HasA (AG (GStart 2 i j)))) \/
      (lv 3 a <= i < lv 2 a /\ HasA (AEnq i) /\ (forall j, ~ HasA (AG (GStart 2 i j))) /\
         nth_error (aq a) (i - lv 3 a) = nth_error (got (s1 (ax a))) i) \/
      (i < lv 3 a /\ HasA (AEnq i) /\ HasA (AG (GStart 2 i i)) /\
         exists r, nth_error (got (s1 (ax a))) i = Some r /\ nth_error (fwds (ab a)) i = Some (fwd r)).
    Proof.
      intros Li. pose proof (arunh_arun _ _ H) as Hr. destruct (es_source_map _ _ _ _ _ _ _ _ _ _ Hr) as (Ln & Lc & F).
      destruct (es_stage i) as (_ & S2 & S3 & _). cbn [lv] in *.
      destruct (Nat.lt_ge_cases i (an a)) as [Le|Ge].
      - destruct (F i Le) as (r & Er & Fw & Fq). destruct (Nat.lt_ge_cases i (length (fwds (ab a)))) as [Lw|Gw].
        + right. right. split; [exact Lw|]. split; [apply S2; exact Le|]. split; [|exists r; auto].
          destruct (proj2 S3 Lw) as (j & t & Et). destruct (hasA_g _ (ex_intro _ t Et)) as (b & r' & _ & Eb).
          apply evG_inv in Eb as (_ & _ & ->). exists t. exact Et.
        + right. left. split; [lia|]. split; [apply S2; exact Le|]. split.
          * intros j Hj. assert (i < length (fwds (ab a))) by (apply S3; eauto). lia.
          * rewrite Er. exact (Fq Gw).
      - left. split; [exact Ge|]. split; [intros Hj; apply S2 in Hj; lia|]. intros j Hj. assert (i < length (fwds (ab a))) by (apply S3; eauto). lia.
    Qed.
  End Props.

  (** ** ES17: integrity of a finite asynchronous execution, pending requests included *)
  Definition AsyncIntegrity (hs : list (ast * list obs)) (a : ast) : Prop :=
    let tr := gtrace hs a in
    (* lifecycle safety of both segments *)
    LifeSafe (local 0 tr) /\ LifeSafe (local 1 tr) /\
    (* uniqueness *)
    CommitOnce tr /\ (forall t t' e, nth_error (atrace hs a) t = Some e -> nth_error (atrace hs a) t' = Some e -> t = t') /\
    (* provenance: every write on hop 2 is of the commit with its index, enqueued before, with the forwarded content *)
    (forall t j i, nth_error tr t = Some (GStart 2 j i) -> i = j /\ j < lv 3 a /\
       exists r, nth_error (got (s1 (ax a))) j = Some r /\ nth_error (fwds (ab a)) j = Some (fwd r)) /\
    (forall i t, nth_error (atrace hs a) t = Some (AG (GStart 2 i i)) ->
       exists t', t' < t /\ nth_error (atrace hs a) t' = Some (AEnq i)) /\
    (forall i t, nth_error (atrace hs a) t = Some (AEnq i) ->
       exists t', t' < t /\ nth_error (atrace hs a) t' = Some (AG (GCommit 1 i i))) /\
    (* pending consistency: the requests committed and not written are the queue and the unenqueued rest, in order,
       and none of them has a write event *)
    fwds (ab a) ++ map fwd (aq a ++ skipn (an a) (got (s1 (ax a)))) = map fwd (got (s1 (ax a))) /\
    (forall i, lv 3 a <= i < lv 1 a -> forall j, ~ HasA a hs (AG (GStart 2 i j))) /\
    (forall i, i < lv 1 a -> HasA a hs (AG (GCommit 1 i i))).

  Theorem es_async_integrity a hs : ARunH a hs -> Bd hs a -> AsyncIntegrity hs a.
  Proof.
    intros H B. pose proof (arunh_arun _ _ H) as Hr. unfold AsyncIntegrity.
    split; [exact (es_life0 a hs H B)|]. split; [exact (es_life1 a hs H B)|].
    split; [exact (es_commit_once a hs H B)|]. split; [exact (es_unique a hs H B)|].
    split.
    { intros t j i E. destruct (proj2 (proj2 (proj2 (proj2 (es_shapes a hs H B)))) t 1 j i E) as (-> & [(D & _)|(_ & Lj)]); [discriminate D|].
      split; [reflexivity|]. split; [exact Lj|].
      destruct (es_source_map _ _ _ _ _ _ _ _ _ _ Hr) as (Ln & _ & F). cbn [lv] in Lj.
      destruct (F j ltac:(lia)) as (r & Er & Fw & _). exists r. auto. }
    split; [intros i t E; exact (proj1 (proj2 (es_causal a hs H B i)) t E)|].
    split; [intros i t E; exact (proj1 (es_causal a hs H B i) t E)|].
    split; [exact (es_conserve_all _ _ _ _ _ _ _ _ _ _ Hr)|].
    split.
    - intros i Li j Hj. destruct (hasA_g a hs _ Hj) as (b & r & Ib & Eb). apply evG_inv in Eb as (-> & _).
      apply (bk_in a hs H B) in Ib. lia.
    - intros i Li. apply (es_stage a hs H B i). exact Li.
  Qed.

  (** ** ES13: the front projection is the chain trace of the actual front run *)
  Definition isF (l : list obs) : bool := match l with [OF _ _] => true | _ => false end.
  Definition fhist (hs : list (ast * list obs)) : list X := map (fun p => ax (fst p)) (filter (fun p => isF (snd p)) hs).
  Definition ngot (x : X) : nat := length (got (s1 x)).

  Lemma flat_map_nil' {A B} (l : list A) : flat_map (fun _ => @nil B) l = [].
  Proof. induction l; [reflexivity|exact IHl]. Qed.

  Lemma local0_sblk a a' : flat_map (fun b => local 0 (evG o b)) (sblk ast 5 lv a a') = stepev X ncm ngot (ax a) (ax a').
  Proof.
    unfold sblk, lvl, stepev. cbn [seq flat_map]. rewrite !flat_map_app, !flat_map_map', app_nil_r.
    rewrite !(flat_map_ext' (fun x => local 0 (evG o _)) _ _ (fun x => local0_evG o _)). cbn [lv].
    rewrite !flat_map_nil', !app_nil_r, flat_map_single. reflexivity.
  Qed.

  Theorem es_front_proj a hs : ARunH a hs ->
    ReachH X x0 StpX (ax a) (fhist hs) /\ local 0 (gtrace hs a) = ctrace X ncm ngot (fhist hs) (ax a).
  Proof.
    induction 1 as [|a a' hs l H (Rf & IH) St].
    - split; [constructor|]. reflexivity.
    - unfold gtrace, ablk in *. rewrite map_app. cbn [map fst]. rewrite <- app_assoc. cbn [app]. rewrite blk_snoc.
      rewrite flat_map_app, local_app, IH, local_flat_map, local0_sblk. unfold fhist. rewrite filter_app, map_app.
      destruct St as [x x' q n s Sx G|x x' q n s r Sx G|x q n s r Er|x r q n s s' W|x q n s s' e Bv W]; cbn.
      + split; [econstructor; eassumption|]. rewrite ctrace_snoc. reflexivity.
      + split; [econstructor; eassumption|]. rewrite ctrace_snoc. reflexivity.
      + rewrite app_nil_r. split; [exact Rf|]. unfold stepev. rewrite !Nat.sub_diag. cbn. rewrite !app_nil_r. reflexivity.
      + rewrite app_nil_r. split; [exact Rf|]. unfold stepev. rewrite !Nat.sub_diag. cbn. rewrite !app_nil_r. reflexivity.
      + rewrite app_nil_r. split; [exact Rf|]. unfold stepev. rewrite !Nat.sub_diag. cbn. rewrite !app_nil_r. reflexivity.
  Qed.

  (** ** ES14: the back projection is the block trace of hop 2's actual execution *)
  Definition isH (l : list obs) : bool := match l with [OH _] => true | _ => false end.
  Definition bhist (hs : list (ast * list obs)) : list St := map (fun p => ab (fst p)) (filter (fun p => isH (snd p)) hs).

  Definition lv2 (k : nat) (s : St) : nat := match k with 0 => length (fwds s) | 1 => length (got s) | _ => 0 end.
  Definition h2ev (b : nat * nat) : list tev :=
    match b with (0, j) => [BStart j j; BFin j] | (1, g) => [BCommit g] | _ => [] end.
  (** The lifecycle trace of hop 2's own execution: its writes and its back end's commits. *)
  Definition h2trace (h : list St) (s : St) : list tev := flat_map h2ev (blk St 2 lv2 (h ++ [s])).

  Definition isB (e : tev) : bool := match e with ACommit _ | ACancel _ => false | _ => true end.

  Lemma filter_flat_map {A B} (p : B -> bool) (f : A -> list B) l : filter p (flat_map f l) = flat_map (fun x => filter p (f x)) l.
  Proof. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite filter_app, IH. reflexivity. Qed.

  Lemma local1b_sblk a a' : flat_map (fun b => filter isB (local 1 (evG o b))) (sblk ast 5 lv a a') =
    flat_map h2ev (sblk St 2 lv2 (ab a) (ab a')).
  Proof.
    unfold sblk, lvl. cbn [seq flat_map]. rewrite !flat_map_app, !flat_map_map', ?app_nil_r.
    rewrite !(flat_map_ext' (fun x => filter isB (local 1 (evG o _))) _ _ (fun x => f_equal (filter isB) (local1_evG o _))).
    cbn [lv lv2 filter isB h2ev]. rewrite ?flat_map_nil', ?app_nil_r. reflexivity.
  Qed.

  Theorem es_back_proj a hs : ARunH a hs ->
    Exec byte qwrite request wb3 P3 mr3 (ab a :: rev (bhist hs)) /\
    filter isB (local 1 (gtrace hs a)) = h2trace (bhist hs) (ab a).
  Proof.
    induction 1 as [|a a' hs l H (Xe & IH) St].
    - split; [constructor|]. reflexivity.
    - unfold gtrace, ablk, h2trace in *. rewrite map_app. cbn [map fst]. rewrite <- app_assoc. cbn [app]. rewrite blk_snoc.
      rewrite flat_map_app, local_app, filter_app, IH, local_flat_map, filter_flat_map, local1b_sblk. unfold bhist. rewrite filter_app, map_app.
      destruct St as [x x' q n s Sx G|x x' q n s r Sx G|x q n s r Er|x r q n s s' W|x q n s s' e Bv W]; cbn.
      + rewrite app_nil_r. split; [exact Xe|]. unfold sblk, lvl. rewrite !Nat.sub_diag. cbn. rewrite !app_nil_r. reflexivity.
      + rewrite app_nil_r. split; [exact Xe|]. unfold sblk, lvl. rewrite !Nat.sub_diag. cbn. rewrite !app_nil_r. reflexivity.
      + rewrite app_nil_r. split; [exact Xe|]. unfold sblk, lvl. rewrite !Nat.sub_diag. cbn. rewrite !app_nil_r. reflexivity.
      + rewrite rev_app_distr. cbn. split; [econstructor; eassumption|]. rewrite <- app_assoc. cbn [app]. rewrite blk_snoc, flat_map_app. f_equal. unfold sblk, lvl. cbn [seq flat_map]. rewrite ?flat_map_app, ?app_nil_r. reflexivity.
      + rewrite rev_app_distr. cbn. split; [econstructor; eassumption|]. rewrite <- app_assoc. cbn [app]. rewrite blk_snoc, flat_map_app. f_equal. unfold sblk, lvl. cbn [seq flat_map]. rewrite ?flat_map_app, ?app_nil_r. reflexivity.
  Qed.
End ATrace.
