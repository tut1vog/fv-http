(** * ES19 (file ESSync): compatibility with the synchronous trace

    [es_sync_trace]: every synchronous run ([KStep], SD v1.0), embedded as
    an asynchronous run ([ESSim.es_embed], one [KW] step becoming the three
    steps commit, enqueue, write), has the asynchronous global trace
    [gtrace] equal to the synchronous trace [ktrace] of the same run.  So
    the ES-II trace is a conservative extension: on synchronous runs it is
    [ktrace], and the ES17 properties ([AsyncIntegrity]) applied to the
    embedded run give back the lifecycle conjuncts of [joint_trace].

    [kt_immediate]: in [ktrace] every hop-1 commit [GCommit 1 g g] is
    immediately followed by the write [GStart 2 g g].  This is the
    property that separates the two orders; ES20 gives an asynchronous run
    whose [gtrace] does not have it, so it is the trace of no synchronous
    run ([ESWitness2]).

    [es_drained_perm]: at a drained state the asynchronous trace and the
    synchronous trace of any synchronous run reaching the same state
    ([ESSim.es_drained_reach]) have the same events, each once
    ([Permutation]); only their order may differ. *)
From Stdlib Require Import List Bool Arith Lia Permutation.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompTrace SDMsg SDObsJoint SDTrans SDTransChain SDTransMulti
  SDTransH23 SDTransJoint ESAsync ESSim ESBlocks ESTrace.
Import ListNotations.

Section KC.
  Variables (K : Type) (n0 n1 n2 : K -> nat).
  Lemma kctl_snoc o l Y Z : kctl K n0 n1 n2 o (l ++ [Y; Z]) = kctl K n0 n1 n2 o (l ++ [Y]) ++ kev K n0 n1 n2 o Y Z.
  Proof.
    induction l as [|a l IH]; [cbn; rewrite !app_nil_r; reflexivity|].
    destruct l as [|b l].
    - cbn. rewrite !app_nil_r. reflexivity.
    - change ((a :: b :: l) ++ [Y; Z]) with (a :: b :: (l ++ [Y; Z])).
      change ((a :: b :: l) ++ [Y]) with (a :: b :: (l ++ [Y])).
      change (kctl K n0 n1 n2 o (a :: b :: (l ++ [Y; Z]))) with (kev K n0 n1 n2 o a b ++ kctl K n0 n1 n2 o (b :: (l ++ [Y; Z]))).
      change (kctl K n0 n1 n2 o (a :: b :: (l ++ [Y]))) with (kev K n0 n1 n2 o a b ++ kctl K n0 n1 n2 o (b :: (l ++ [Y]))).
      change (b :: l ++ [Y; Z]) with ((b :: l) ++ [Y; Z]) in *. change (b :: l ++ [Y]) with ((b :: l) ++ [Y]) in *.
      rewrite IH, app_assoc. reflexivity.
  Qed.
End KC.

Section Sync.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (P3 : qwrite -> Prop) (mr3 : mreader request byte).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].
  Variable ncm : X -> nat.
  Variable o : nat -> nat.

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation KS := (KStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation ARunH := (ARunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation lv := (lv X s1 ncm).
  Local Abbreviation gtrace := (gtrace X s1 ncm o).
  Local Abbreviation ktrace := (ktrace X s1 ncm o).

  Definition emb (K : X * St) : ast X := AS (fst K) [] (length (got (s1 (fst K)))) (snd K).

  Lemma sblk_evG a a' : flat_map (evG o) (sblk (ast X) 5 lv a a') =
    flat_map (fun c => [GCommit 0 c (o c); GStart 1 c c; GFin 1 c]) (seq (lv 0 a) (lv 0 a' - lv 0 a)) ++
    map (fun g => GCommit 1 g g) (seq (lv 1 a) (lv 1 a' - lv 1 a)) ++
    flat_map (fun j => [GStart 2 j j; GFin 2 j]) (seq (lv 3 a) (lv 3 a' - lv 3 a)) ++
    map (fun g => GCommit 2 g g) (seq (lv 4 a) (lv 4 a' - lv 4 a)).
  Proof.
    unfold sblk, lvl. cbn [seq flat_map]. rewrite !flat_map_app, !flat_map_map', ?app_nil_r.
    rewrite (flat_map_ext' (fun x => evG o (2, x)) (fun _ => []) _ (fun x => eq_refl)), flat_map_nil'.
    rewrite <- !flat_map_single. reflexivity.
  Qed.

  Lemma gtrace_snoc hs a l a' : gtrace (hs ++ [(a, l)]) a' = gtrace hs a ++ flat_map (evG o) (sblk (ast X) 5 lv a a').
  Proof.
    unfold ESTrace.gtrace, ablk. rewrite map_app. cbn [map fst]. rewrite <- app_assoc. cbn [app]. rewrite blk_snoc, flat_map_app.
    reflexivity.
  Qed.

  Lemma wgot s w s' : Step byte qwrite request wb3 P3 mr3 s (EWrite qwrite w) s' -> got s' = got s.
  Proof. intros W. inversion W; subst. reflexivity. Qed.

  Lemma ktrace_snoc h K K' : ktrace (h ++ [K]) K' = ktrace h K ++ kev _ (n0 X ncm) (n1 X s1) (n2 X) o K K'.
  Proof. unfold SDTransJoint.ktrace. rewrite <- app_assoc. cbn [app]. apply kctl_snoc. Qed.

  (** ES19: on a synchronous run, embedded, the asynchronous trace is the synchronous one. *)
  Theorem es_sync_trace K h : ReachH _ (k0 X x0) KS K h ->
    exists hs, ARunH (emb K) hs /\ gtrace hs (emb K) = ktrace h K.
  Proof.
    induction 1 as [|K K' h H (hs & Hh & E) St].
    - exists []. split; [unfold emb; cbn; rewrite X0; constructor|reflexivity].
    - pose proof (proj1 (proj2 (kinv X x0 StpX s1 fwd wb3 P3 mr3 X0 K h H))) as Fv.
      rewrite ktrace_snoc, <- E.
      destruct St as [x x' s Sx G|x x' s s' q Sx G W|x s s' e Bv W]; cbn [fst snd] in *.
      + exists (hs ++ [(emb (x, s), [OF x x'])]). split.
        * unfold emb in *; cbn in *. rewrite G. econstructor; [exact Hh|]. apply AF; assumption.
        * rewrite gtrace_snoc. f_equal. rewrite sblk_evG. unfold kev, n0, n1, n2, emb. cbn [ESTrace.lv ESAsync.ax ESAsync.an ESAsync.ab fst snd].
          rewrite G, !Nat.sub_diag. cbn. rewrite !app_nil_r. reflexivity.
      + set (n := length (got (s1 x))).
        assert (Eq : nth_error (got (s1 x')) n = Some q) by (rewrite G, nth_error_app2, Nat.sub_diag by (unfold n; lia); reflexivity).
        assert (Ln : length (got (s1 x')) = S n) by (rewrite G, length_app; cbn; unfold n; lia).
        destruct (write_fwds wb3 P3 mr3 _ _ _ W) as (Wf & _).
        pose proof (wgot _ _ _ W) as Wg.
        assert (Lf : length (fwds s) = n) by (rewrite Fv, length_map; reflexivity).
        exists (((hs ++ [(emb (x, s), [OF x x'])]) ++ [(AS x' [] n s, [])]) ++ [(AS x' [q] (S n) s, [OH (EWrite qwrite (fwd q))])]).
        split.
        * unfold emb in *; cbn [fst snd] in *. rewrite Ln. econstructor; [econstructor; [econstructor; [exact Hh|]|]|].
          -- eapply AC; eassumption.
          -- exact (AE _ _ _ _ _ _ _ x' [] _ s q Eq).
          -- apply AD. exact W.
        * rewrite !gtrace_snoc, <- !app_assoc. f_equal. rewrite !sblk_evG. unfold kev, n0, n1, n2, emb.
          cbn [ESTrace.lv ESAsync.ax ESAsync.an ESAsync.ab fst snd]. fold n. rewrite Ln, Wf, Wg, length_app, Lf, !Nat.sub_diag.
          replace (S n - n) with 1 by lia. replace (n + length [fwd q] - n) with 1 by (cbn; lia).
          cbn. rewrite ?app_nil_r, <- ?app_assoc. reflexivity.
      + exists (hs ++ [(emb (x, s), [OH e])]). split.
        * unfold emb in *; cbn in *. econstructor; [exact Hh|]. apply AB; assumption.
        * destruct (bev_fwds wb3 P3 mr3 _ _ _ Bv W) as (Bf & _).
          rewrite gtrace_snoc. f_equal. rewrite sblk_evG. unfold kev, n0, n1, n2, emb. cbn [ESTrace.lv ESAsync.ax ESAsync.an ESAsync.ab fst snd].
          rewrite Bf, !Nat.sub_diag. cbn. reflexivity.
  Qed.

  (** The separating property: in [ktrace] a hop-1 commit is immediately followed by its write. *)
  Definition Imm (l : list gev) : Prop :=
    forall t g j, nth_error l t = Some (GCommit 1 g j) -> nth_error l (S t) = Some (GStart 2 g g).

  Lemma imm_app l l' : Imm l -> Imm l' -> Imm (l ++ l').
  Proof.
    intros I I' t g j E. destruct (Nat.lt_ge_cases t (length l)) as [Lt|Ge].
    - rewrite nth_error_app1 in E by exact Lt. pose proof (I t g j E) as E1.
      assert (S t < length l) by (apply nth_error_Some; rewrite E1; discriminate). rewrite nth_error_app1 by lia. exact E1.
    - rewrite nth_error_app2 in E by exact Ge. rewrite nth_error_app2 by lia. replace (S t - length l) with (S (t - length l)) by lia.
      exact (I' _ g j E).
  Qed.

  Lemma imm_flat_map {A} (f : A -> list gev) l : (forall x, Imm (f x)) -> Imm (flat_map f l).
  Proof.
    intros F. induction l as [|x l IH]; [intros t g j E; destruct t; discriminate E|]. cbn. apply imm_app; [apply F|exact IH].
  Qed.

  Lemma imm_blk (l : list gev) : (forall t g j, nth_error l t = Some (GCommit 1 g j) -> t = 0 /\ nth_error l 1 = Some (GStart 2 g g)) -> Imm l.
  Proof. intros P t g j E. destruct (P t g j E) as (-> & E1). exact E1. Qed.

  Theorem kt_immediate h K : Imm (ktrace h K).
  Proof.
    unfold SDTransJoint.ktrace. generalize (h ++ [K]). intros l. induction l as [|Y r IH]; [intros t g j E; destruct t; discriminate E|].
    destruct r as [|Z r]; [intros t g j E; destruct t; discriminate E|].
    change (kctl _ (n0 X ncm) (n1 X s1) (n2 X) o (Y :: Z :: r)) with (kev _ (n0 X ncm) (n1 X s1) (n2 X) o Y Z ++ kctl _ (n0 X ncm) (n1 X s1) (n2 X) o (Z :: r)).
    apply imm_app; [|exact IH]. unfold kev. apply imm_app; [|apply imm_app]; [apply imm_flat_map| apply imm_flat_map| rewrite <- flat_map_single; apply imm_flat_map];
      intros x; apply imm_blk; intros t g j E; destruct t as [|[|[|t]]]; cbn in E;
      try discriminate E; try (destruct t; discriminate E); injection E as -> ->; split; reflexivity.
  Qed.

  (** At a drained state: the same events, each once. *)
  Variables (view3 : qwrite -> request) (R3 : request -> request -> Prop).
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Hypothesis FInit : ncm x0 = 0.
  Hypothesis NMono : forall x x', StpX x x' -> ncm x <= ncm x'.

  Lemma nodup_gof l : NoDup l -> NoDup (flat_map gof l).
  Proof.
    induction 1 as [|e l N ND IH]; [constructor|]. destruct e as [g|i]; cbn; [|exact IH].
    constructor; [|exact IH]. intros I. apply in_flat_map in I as (e & Ie & Ig). destruct e as [g'|i]; cbn in Ig; [|contradiction].
    destruct Ig as [<-|[]]. exact (N Ie).
  Qed.

  Lemma gtrace_nodup a hs : ARunH a hs -> Bd X s1 ncm hs a -> NoDup (gtrace hs a).
  Proof.
    intros H B. rewrite gtrace_atrace. apply nodup_gof. apply NoDup_nth_error. intros i j Li Eij.
    destruct (nth_error (atrace X s1 ncm o hs a) i) as [e|] eqn:Ei; [|apply nth_error_None in Ei; lia].
    exact (es_unique X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono o a hs H B i j e Ei (eq_sym Eij)).
  Qed.

  Lemma gtrace_in a hs g : ARunH a hs -> Bd X s1 ncm hs a ->
    In g (gtrace hs a) <-> exists k j, k < 5 /\ j < lv k a /\ In g (evG o (k, j)).
  Proof.
    intros H B. unfold ESTrace.gtrace. rewrite in_flat_map. split.
    - intros ((k, j) & Ib & Ig). apply (bk_in X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono a hs H B) in Ib.
      exists k, j. tauto.
    - intros (k & j & Lk & Lj & Ig). exists (k, j). split; [|exact Ig].
      apply (bk_in X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono a hs H B). auto.
  Qed.

  Theorem es_drained_perm a hs : ARunH a hs -> Drained X s1 a -> (forall hs', ARunH a hs' -> Bd X s1 ncm hs' a) ->
    exists h, ReachH _ (k0 X x0) KS (ax X a, ab X a) h /\ Permutation (gtrace hs a) (ktrace h (ax X a, ab X a)).
  Proof.
    intros H (Dq & Dn) BA. destruct (es_drained_reach X x0 StpX s1 fwd wb3 P3 mr3 X0 a _ (arunh_arun _ _ _ _ _ _ _ _ _ _ H) (conj Dq Dn))
      as (h & Hh).
    exists h. split; [exact Hh|]. destruct (es_sync_trace _ h Hh) as (hs' & H' & E).
    assert (Ea : emb (ax X a, ab X a) = a) by (destruct a; unfold emb; cbn in *; subst; reflexivity).
    rewrite Ea in H', E. rewrite <- E.
    apply NoDup_Permutation; [exact (gtrace_nodup a hs H (BA _ H))|exact (gtrace_nodup a hs' H' (BA _ H'))|].
    intros g. rewrite (gtrace_in a hs g H (BA _ H)), (gtrace_in a hs' g H' (BA _ H')). reflexivity.
  Qed.

  (** The lifecycle conjuncts of [joint_trace], recovered from the asynchronous ones through the embedding. *)
  Corollary es_sync_life K h : ReachH _ (k0 X x0) KS K h -> (forall hs, ARunH (emb K) hs -> Bd X s1 ncm hs (emb K)) ->
    LifeSafe (local 0 (ktrace h K)) /\ LifeSafe (local 1 (ktrace h K)) /\ CommitOnce (ktrace h K) /\
    exists hs, ARunH (emb K) hs /\ gtrace hs (emb K) = ktrace h K /\ AsyncIntegrity X s1 fwd ncm o hs (emb K).
  Proof.
    intros Hh BA. destruct (es_sync_trace K h Hh) as (hs & H & E). pose proof (BA hs H) as B. rewrite <- E.
    split; [exact (es_life0 X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono o _ hs H B)|].
    split; [exact (es_life1 X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono o _ hs H B)|].
    split; [exact (es_commit_once X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono o _ hs H B)|].
    exists hs. split; [exact H|]. split; [reflexivity|].
    exact (es_async_integrity X x0 StpX s1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 X0 ncm FInit NMono o _ hs H B).
  Qed.
End Sync.
