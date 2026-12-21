(** * PES-III-D2 (PES111 to PES118): the two-sided execution as a P3
    system, and what its observable guarantees need

    [PESObs] states the observable guarantees of the two-sided execution
    ([Guar], [Causal]) on [ohist], a list of [xo] events built from
    consecutive joint states.  [P3Ord] (P3-III-D3) gives P3 systems
    [SP (option In) (option Out)] an ordered observation [OObs]: the
    interleaved inputs and outputs of a run, the input of a step before
    its output.  This file puts the two on one footing.

    - PES113 [oseq], [JSys], [pes113]: the two-sided execution is a P3
      system on inputs [X] and commits [V]: its states are the joint
      states, a step is a [JStep] labelled with the input it took and the
      commit it made.  Its ordered observations are exactly the [ohist]
      of the two-sided executions with the close events dropped
      ([oseq]).  [jstep_small]: a step takes at most one input, makes at
      most one commit, never both ([jsys_onevis]).
    - PES114 [GuarE], [CausalE], [pes114_guar], [pes114_causal]: [Guar]
      and [Causal] read only the ordered observation;
      [pes114_guar_vobs]: [Guar] reads only the input and commit
      sequences; [pes114_causal_order]: [Causal] of one observation
      depends on the interleaving; [pes114_hidden]: the observation does
      not determine the internal execution.
    - PES115 [SafeG], [pes115], [pes115_writer], [pes115_writer_needed]:
      [Guar] of every observation transfers along [VObsLe]; the writer is
      part of the property: across writer models it transfers from [Wq]
      to [Wp] when [SObsLe Wq Wp], and not in general.
    - PES116 [CausalV], [pes116_iff], [pes116]: for a whole system,
      [Causal] of every ordered observation is equivalent to a bound on
      the visible observations ([VObs]): runs are closed under prefixes
      and a step shows its input first.  So [Causal] transfers along
      [VObsLe], with no ordering condition on the decomposition.
    - PES117 [AttrE], [pes117_det], [pes117_nondet], [pes117_transfer],
      [pes117_internal]: the observable attribution (every writer run on
      the observed inputs explains the commits) follows from [Guar] for a
      deterministic writer and not in general; it transfers along
      [VObsLe] with the writer relation in the other direction.  The
      internal facts ([SDSafeSt], [Attr]) are recovered only through a
      state correspondence into [JSys], and then on the corresponding
      reference execution.
    - PES112 [Vview], [pes112]: under the system contract the two-sided
      execution is ordered-observationally included in [aseq W Vview],
      the asynchronous composition of the writer with the ideal reader
      that commits the view of each buffered write.  The buffer of that
      composition is the writer outputs not yet committed; the wire, the
      reader's state and the delivered byte counts have no counterpart.
    - PES118 [ObsCorr], [OrdCorr], [StateCorr], [pes118]: the three
      correspondence contracts between a reference system and [JSys], and
      how they imply each other.

    Boundaries: one connection, request direction; closes are not in the
    P3 observation; the correspondence contracts are hypotheses on the
    reference system, not derived.  Model only.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSender ILSD PESH1 PESWriter INVCore P3Core P3Embed PESState PESJoint PESJointInstance PESObs.
From FvHttp Require Import P3Compose P3System P3Joint P3Async P3ADec P3Ord.
Import ListNotations.

Local Abbreviation Vw := (bytes * bytes * bytes)%type.

Lemma olist_hd {A} (l : list A) : length l <= 1 -> olist (hd_error l) = l.
Proof. destruct l as [|a [|b l]]; cbn; intros H; [reflexivity|reflexivity|lia]. Qed.

Lemma skipn_snoc_le {A} n (l : list A) a : n <= length l -> skipn n (l ++ [a]) = skipn n l ++ [a].
Proof. intros H. rewrite skipn_app. replace (n - length l) with 0 by lia. reflexivity. Qed.

Lemma skipn_nth {A} n (l : list A) a : nth_error l n = Some a -> skipn n l = a :: skipn (S n) l.
Proof.
  revert l. induction n as [|n IH]; intros [|b l] E; cbn in E |- *; try discriminate.
  - injection E as ->. reflexivity.
  - exact (IH l E).
Qed.

Lemma forall2_eq {A} (l l' : list A) : Forall2 eq l l' -> l = l'.
Proof. induction 1; [reflexivity|congruence]. Qed.

Lemma prefix_snoc_nth {A B} (f : A -> B) (l : list B) v (m : list A) :
  prefix_by eq (l ++ [v]) (map f m) -> exists w, nth_error m (length l) = Some w /\ f w = v.
Proof.
  intros (k & Lk & F). apply forall2_eq in F.
  assert (E : nth_error (map f m) (length l) = Some v).
  { assert (N : nth_error (firstn k (map f m)) (length l) = Some v)
      by (rewrite <- F, nth_error_app2, Nat.sub_diag by lia; reflexivity).
    assert (Lk' : length l < k).
    { pose proof (f_equal (@length B) F) as Lf. rewrite length_app, length_firstn in Lf. cbn in Lf. lia. }
    rewrite nth_error_firstn in N. destruct (Nat.ltb_spec (length l) k); [exact N|lia]. }
  rewrite nth_error_map in E. destruct (nth_error m (length l)) as [w|]; [|discriminate].
  injection E as E. exists w. auto.
Qed.

(** ** Runs through hiding *)
Section HideRun.
  Context {In Out : Type}.

  Lemma runto_hide (P : @SP (option In) (option Out)) s xs os s' : SRunTo (hide P) s xs os s' ->
    exists ys ps, SRunTo P s ys ps s' /\ flat ys = flat xs /\ flat ps = flat os.
  Proof.
    induction 1 as [s|s x o s1 xs os s2 (a & b & T & Ea & Eb) _ (ys & ps & T2 & E1 & E2)].
    - exists [], []. split; [constructor|split; reflexivity].
    - exists (a ++ ys), (b ++ ps). split; [exact (runto_app P _ _ _ _ _ _ _ T T2)|].
      rewrite !flat_app, Ea, Eb, E1, E2. split; reflexivity.
  Qed.

  Lemma runto_ohide (P : @SP (option In) (option Out)) s xs os s' : SRunTo (ohide P) s xs os s' ->
    SRunTo (hide P) s xs os s'.
  Proof.
    induction 1 as [s|s x o s1 xs os s2 St _ IH]; [constructor|].
    econstructor; [exact (ohstep_hstep P _ _ _ _ St)|exact IH].
  Qed.
End HideRun.

Section Sys.
  Context {X : Type}.
  Variables (W : @SP X qwrite) (B : HP3).

  Local Abbreviation JS := (JSt W B).
  Local Abbreviation got j := (s_got _ _ _ (j_es W B j)).

  (** ** PES113: the observation as a P3 ordered observation *)

  Definition xev (e : @xo X) : list (X + Vw) :=
    match e with XIn x => [inl x] | XCommit v => [inr v] | _ => [] end.
  Definition oseq (o : list (@xo X)) : list (X + Vw) := flat_map xev o.

  Lemma oseq_app a b : oseq (a ++ b) = oseq a ++ oseq b.
  Proof. unfold oseq. apply flat_map_app. Qed.

  Lemma ins_oseq o : ins (oseq o) = ins_of o.
  Proof.
    induction o as [|e o IH]; [reflexivity|]. change (oseq (e :: o)) with (xev e ++ oseq o).
    rewrite ins_app, IH. destruct e; reflexivity.
  Qed.

  Lemma outs_oseq o : outs (oseq o) = commits_of o.
  Proof.
    induction o as [|e o IH]; [reflexivity|]. change (oseq (e :: o)) with (xev e ++ oseq o).
    rewrite outs_app, IH. destruct e; reflexivity.
  Qed.

  Lemma oseq_in l : oseq (map XIn l) = map inl l.
  Proof. induction l as [|x l IH]; [reflexivity|cbn; f_equal; exact IH]. Qed.
  Lemma oseq_commit l : oseq (map XCommit l) = map inr l.
  Proof. induction l as [|x l IH]; [reflexivity|cbn; f_equal; exact IH]. Qed.
  Lemma oseq_flag b b' (e : @xo X) : e = XFClose \/ e = XBClose -> oseq (flag b b' e) = [].
  Proof. intros [-> | ->]; unfold flag; destruct (negb b && b'); reflexivity. Qed.

  Lemma oseq_xobs j j' : oseq (xobs W B j j') = map inl (ins_of (xobs W B j j')) ++ map inr (commits_of (xobs W B j j')).
  Proof.
    unfold xobs. rewrite !oseq_app, oseq_in, oseq_commit, !oseq_flag by auto.
    rewrite !ins_of_app, !commits_of_app, ins_of_in, ins_of_commit, commits_of_in, commits_of_commit by auto.
    rewrite !ins_of_flag, !commits_of_flag by auto. rewrite !app_nil_r. reflexivity.
  Qed.

  Lemma jstep_small j e j' : JStep W B j e j' ->
    (ins_of (xobs W B j j') = [] \/ exists x, ins_of (xobs W B j j') = [x] /\ commits_of (xobs W B j j') = []) /\
    length (commits_of (xobs W B j j')) <= 1.
  Proof.
    intros St. destruct (xobs_counts W B j e j' St) as (Ei & Ec & NN & _).
    destruct St as [s ws r ins outs x w ws' s' Sw Sh|s ws r ins outs x w k ws' s' Sw Sh|s ws r ins outs e s' r' Bk Ss];
      cbn [j_ins j_es] in Ei, Ec.
    - apply app_inv_head in Ei. rewrite <- Ei in NN |- *. destruct NN as [N|N]; [discriminate N|].
      split; [right; exists x; split; [reflexivity|exact N]|rewrite N; cbn; lia].
    - apply app_inv_head in Ei. rewrite <- Ei in NN |- *. destruct NN as [N|N]; [discriminate N|].
      split; [right; exists x; split; [reflexivity|exact N]|rewrite N; cbn; lia].
    - rewrite <- (app_nil_r ins) in Ei at 1. apply app_inv_head in Ei. split; [left; symmetry; exact Ei|].
      destruct (sstep_hstep B AllW s r e s' r' Ss) as (mr & Sh). destruct (hstep_got _ _ _ _ _ Sh) as (c & Eg & Lc & _).
      rewrite Eg in Ec. apply app_inv_head in Ec. rewrite <- Ec. exact Lc.
  Qed.

  Definition jin (j j' : JS) : option X := hd_error (ins_of (xobs W B j j')).
  Definition jout (j j' : JS) : option Vw := hd_error (commits_of (xobs W B j j')).

  Lemma ev1_jstep j e j' : JStep W B j e j' -> ev1 (jin j j', jout j j') = oseq (xobs W B j j').
  Proof.
    intros St. destruct (jstep_small j e j' St) as (Hi & L2). rewrite oseq_xobs. unfold ev1, jin, jout.
    assert (L1 : length (ins_of (xobs W B j j')) <= 1) by (destruct Hi as [-> | (x & -> & _)]; cbn; lia).
    rewrite !olist_hd by assumption. reflexivity.
  Qed.

  Definition JInit (j : JS) : Prop :=
    exists ws r, sp_init W ws /\ sp_init B r /\ j = mkJ W B (CompTrace.init byte qwrite Vw) ws r [] [].

  (** The two-sided execution as a P3 system: inputs taken, commits made. *)
  Definition JSys : @SP (option X) (option Vw) :=
    mkSP JS JInit (fun j x o j' => (exists e, JStep W B j e j') /\ x = jin j j' /\ o = jout j j').

  Theorem jsys_onevis : OneVis JSys.
  Proof.
    intros j x o j' ((e & St) & -> & ->). destruct (jstep_small j e j' St) as ([N|(y & _ & N)] & _);
      [left|right]; unfold jin, jout; rewrite N; reflexivity.
  Qed.

  Lemma jexec_runto l : JExec W B l -> forall j t, l = j :: t ->
    exists j0 xs os, JInit j0 /\ SRunTo JSys j0 xs os j /\ oev (combine xs os) = oseq (ohist W B l).
  Proof.
    induction 1 as [ws r Iw Ir|j h e j' Xe IH St]; intros j0 t E.
    - injection E as <- <-. exists (mkJ W B (CompTrace.init byte qwrite Vw) ws r [] []), [], [].
      split; [exists ws, r; auto|]. split; [constructor|reflexivity].
    - injection E as <- <-. destruct (IH j h eq_refl) as (i0 & xs & os & I0 & T & Eo).
      exists i0, (xs ++ [jin j j']), (os ++ [jout j j']). split; [exact I0|]. split.
      + apply (runto_snoc JSys _ _ _ _ _ _ _ T). split; [exists e; exact St|split; reflexivity].
      + rewrite combine_app by exact (runto_len _ _ _ _ _ T). rewrite oev_app, Eo.
        change (ohist W B (j' :: j :: h)) with (ohist W B (j :: h) ++ xobs W B j j').
        rewrite oseq_app. f_equal. cbn [combine]. change (oev [(jin j j', jout j j')]) with (ev1 (jin j j', jout j j') ++ []).
        rewrite app_nil_r. exact (ev1_jstep j e j' St).
  Qed.

  Lemma runto_jexec j xs os j' : SRunTo JSys j xs os j' -> forall t, JExec W B (j :: t) ->
    exists t', JExec W B (j' :: t') /\ oseq (ohist W B (j' :: t')) = oseq (ohist W B (j :: t)) ++ oev (combine xs os).
  Proof.
    induction 1 as [j|j x o j1 xs os j2 ((e & St) & -> & ->) _ IH]; intros t Xe.
    - exists t. split; [exact Xe|rewrite app_nil_r; reflexivity].
    - destruct (IH (j :: t) (JXStep W B j t e j1 Xe St)) as (t' & X' & E').
      exists t'. split; [exact X'|]. rewrite E'.
      change (ohist W B (j1 :: j :: t)) with (ohist W B (j :: t) ++ xobs W B j j1).
      rewrite oseq_app, <- app_assoc. f_equal. cbn [combine]. change (oev ((jin j j1, jout j j1) :: combine xs os))
        with (ev1 (jin j j1, jout j j1) ++ oev (combine xs os)). rewrite (ev1_jstep j e j1 St). reflexivity.
  Qed.

  Lemma jinit_exec j : JInit j -> JExec W B [j].
  Proof. intros (ws & r & Iw & Ir & ->). exact (JXInit W B ws r Iw Ir). Qed.

  (** PES113: the ordered observations of [JSys] are the observations of
      the two-sided executions, closes dropped. *)
  Theorem pes113 h : OObs JSys h <-> exists j t, JExec W B (j :: t) /\ h = oseq (ohist W B (j :: t)).
  Proof.
    split.
    - intros (xs & os & (j0 & I0 & R) & <-). destruct (srun_runto JSys j0 xs os R) as (j & T).
      destruct (runto_jexec j0 xs os j T [] (jinit_exec j0 I0)) as (t & Xe & E).
      exists j, t. split; [exact Xe|]. symmetry. etransitivity; [exact E|]. reflexivity.
    - intros (j & t & Xe & ->). destruct (jexec_runto _ Xe j t eq_refl) as (j0 & xs & os & I0 & T & E).
      exists xs, os. split; [|exact E]. exists j0. split; [exact I0|].
      pose proof (runto_srun_app JSys _ _ _ _ [] [] T (SNil JSys _)) as R. rewrite !app_nil_r in R. exact R.
  Qed.

  (** ** PES114: what the guarantees read *)

  (** [Guar] on the P3 observation: a run of the writer [Wr] on the
      observed inputs whose views extend the observed commits. *)
  Definition GuarV (Wr : @SP X qwrite) (vi : list X) (vo : list Vw) : Prop :=
    exists os, SObs Wr vi os /\ prefix_by eq vo (map qw_view os).
  Definition GuarE (Wr : @SP X qwrite) (h : list (X + Vw)) : Prop := GuarV Wr (ins h) (outs h).

  Definition CausalE (h : list (X + Vw)) : Prop := forall k, length (outs (firstn k h)) <= length (ins (firstn k h)).

  Theorem pes114_guar o : Guar W o <-> GuarE W (oseq o).
  Proof. unfold Guar, GuarE, GuarV. rewrite ins_oseq, outs_oseq. reflexivity. Qed.

  Lemma oseq_firstn o k : exists k', firstn k (oseq o) = oseq (firstn k' o).
  Proof.
    revert k. induction o as [|e o IH]; intros k.
    - exists 0. rewrite firstn_nil. reflexivity.
    - change (oseq (e :: o)) with (xev e ++ oseq o). destruct k as [|k]; [exists 0; reflexivity|].
      destruct e as [x| |v|]; cbn [xev app].
      + destruct (IH k) as (k' & E). exists (S k'). change (inl x :: firstn k (oseq o) = inl x :: oseq (firstn k' o)).
        rewrite E. reflexivity.
      + destruct (IH (S k)) as (k' & E). exists (S k'). rewrite E. reflexivity.
      + destruct (IH k) as (k' & E). exists (S k'). change (inr v :: firstn k (oseq o) = inr v :: oseq (firstn k' o)).
        rewrite E. reflexivity.
      + destruct (IH (S k)) as (k' & E). exists (S k'). rewrite E. reflexivity.
  Qed.

  Lemma oseq_firstn' o k : exists k', oseq (firstn k o) = firstn k' (oseq o).
  Proof.
    exists (length (oseq (firstn k o))).
    assert (E : oseq o = oseq (firstn k o) ++ oseq (skipn k o)) by (rewrite <- oseq_app, firstn_skipn; reflexivity).
    rewrite E, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
  Qed.

  Theorem pes114_causal o : Causal o <-> CausalE (oseq o).
  Proof.
    split.
    - intros H k. destruct (oseq_firstn o k) as (k' & ->). rewrite ins_oseq, outs_oseq. exact (H k').
    - intros H k. destruct (oseq_firstn' o k) as (k' & E). specialize (H k'). rewrite <- E, ins_oseq, outs_oseq in H. exact H.
  Qed.

  (** [Guar] reads only the input and commit sequences. *)
  Theorem pes114_guar_vobs Wr h h' : ins h = ins h' -> outs h = outs h' -> GuarE Wr h -> GuarE Wr h'.
  Proof. unfold GuarE. intros -> ->. exact (fun G => G). Qed.

  (** ** PES115: [Guar] along visible inclusion *)

  Definition SafeG (Wr : @SP X qwrite) (P : @SP (option X) (option Vw)) : Prop :=
    forall vi vo, VObs P vi vo -> GuarV Wr vi vo.

  Lemma vobs_oobs (P : @SP (option X) (option Vw)) vi vo : VObs P vi vo -> exists h, OObs P h /\ ins h = vi /\ outs h = vo.
  Proof.
    intros (xs & os & (s & Is & R) & E1 & E2). pose proof (srun_len P s xs os R) as L.
    exists (oev (combine xs os)). split; [exists xs, os; split; [exists s; split; assumption|reflexivity]|].
    rewrite ins_oev, outs_oev by exact L. split; assumption.
  Qed.

  Theorem safeg_iff Wr P : SafeG Wr P <-> SafeO (GuarE Wr) P.
  Proof.
    split.
    - intros H h O. exact (H _ _ (oobs_vobs P h O)).
    - intros H vi vo V. destruct (vobs_oobs P vi vo V) as (h & O & <- & <-). exact (H h O).
  Qed.

  Theorem pes115 Wr P Q : VObsLe P Q -> SafeG Wr Q -> SafeG Wr P.
  Proof. intros Le H vi vo V. exact (H _ _ (Le _ _ V)). Qed.

  Lemma guar_writer Wq Wp vi vo : SObsLe Wq Wp -> GuarV Wq vi vo -> GuarV Wp vi vo.
  Proof. intros Le (os & O & Pr). exists os. split; [exact (Le _ _ O)|exact Pr]. Qed.

  (** Across writer models: the reference system's writer [Wq] must be
      trace-included in the implementation's writer [Wp]. *)
  Theorem pes115_writer Wq Wp P Q : VObsLe P Q -> SObsLe Wq Wp -> SafeG Wq Q -> SafeG Wp P.
  Proof. intros Le Lw H vi vo V. exact (guar_writer Wq Wp _ _ Lw (H _ _ (Le _ _ V))). Qed.

  (** ** PES116: [Causal] is decided by the visible observations *)

  Definition CausalV (P : @SP (option X) (option Vw)) : Prop := forall vi vo, VObs P vi vo -> length vo <= length vi.

  Lemma srun_firstn (P : @SP (option X) (option Vw)) s xs os n : SRun P s xs os -> SRun P s (firstn n xs) (firstn n os).
  Proof.
    intros R. revert n. induction R as [s|s x o s' xs os St _ IH]; intros [|n]; cbn; try constructor.
    econstructor; [exact St|exact (IH n)].
  Qed.

  Lemma causal_counts (xs : list (option X)) (os : list (option Vw)) a b : length xs = length os ->
    (forall n, b + length (flat (firstn n os)) <= a + length (flat (firstn n xs))) ->
    forall k, b + length (outs (firstn k (oev (combine xs os)))) <= a + length (ins (firstn k (oev (combine xs os)))).
  Proof.
    revert os a b. induction xs as [|x xs IH]; intros [|o os] a b L H k; cbn in L; try discriminate.
    - specialize (H 0). cbn in H |- *. rewrite firstn_nil. cbn. exact H.
    - injection L as L. pose proof (H 0) as H0. pose proof (H 1) as H1. cbn in H0, H1.
      change (oev (combine (x :: xs) (o :: os))) with (ev1 (x, o) ++ oev (combine xs os)).
      rewrite firstn_app, ins_app, outs_app, !length_app.
      destruct (Nat.le_gt_cases (length (ev1 (x, o))) k) as [Lk|Lk].
      + rewrite firstn_all2 by exact Lk. rewrite ins_ev1, outs_ev1. cbn [fst snd].
        assert (IH' := IH os (a + length (olist x)) (b + length (olist o)) L).
        assert (Hs : forall n, b + length (olist o) + length (flat (firstn n os)) <= a + length (olist x) + length (flat (firstn n xs))).
        { intros n. specialize (H (S n)). cbn [firstn flat flat_map] in H. fold (flat (firstn n os)) in H.
          fold (flat (firstn n xs)) in H. rewrite !length_app in H. lia. }
        specialize (IH' Hs (k - length (ev1 (x, o)))). lia.
      + replace (k - length (ev1 (x, o))) with 0 by lia. rewrite firstn_O. cbn [ins outs flat_map length].
        rewrite !Nat.add_0_r. unfold flat in H1. cbn in H1. rewrite !app_nil_r in H1.
        destruct x, o; cbn in Lk, H1 |- *; destruct k as [|[|k]]; cbn; try lia.
  Qed.

  Theorem pes116_iff P : SafeO CausalE P <-> CausalV P.
  Proof.
    split.
    - intros H vi vo V. destruct (vobs_oobs P vi vo V) as (h & O & <- & <-). specialize (H h O (length h)).
      rewrite firstn_all in H. exact H.
    - intros H h (xs & os & (s & Is & R) & <-) k. pose proof (srun_len P s xs os R) as L.
      apply (causal_counts xs os 0 0 L). intros n. cbn.
      apply (H (flat (firstn n xs)) (flat (firstn n os))). exists (firstn n xs), (firstn n os).
      split; [exists s; split; [exact Is|exact (srun_firstn P s xs os n R)]|split; reflexivity].
  Qed.

  Theorem pes116 P Q : VObsLe P Q -> SafeO CausalE Q -> SafeO CausalE P.
  Proof.
    intros Le H. apply (proj2 (pes116_iff P)). intros vi vo V. exact (proj1 (pes116_iff Q) H vi vo (Le _ _ V)).
  Qed.

  (** ** PES117: attribution *)

  (** Every writer run on the observed inputs explains the commits. *)
  Definition AttrE (Wr : @SP X qwrite) (h : list (X + Vw)) : Prop :=
    forall os, SObs Wr (ins h) os -> prefix_by eq (outs h) (map qw_view os).

  Lemma sobs_det (Wr : @SP X qwrite) xs os os' : WDet Wr -> SObs Wr xs os -> SObs Wr xs os' -> os = os'.
  Proof.
    intros D O O'. apply sobs_wrun in O as (s0 & s & I & R). apply sobs_wrun in O' as (s0' & s' & I' & R').
    rewrite (proj1 D s0' s0 I' I) in R'. exact (proj1 (wrun_det Wr D _ _ _ _ _ _ R R')).
  Qed.

  Theorem pes117_det Wr h : WDet Wr -> GuarE Wr h -> AttrE Wr h.
  Proof. intros D (os & O & Pr) os' O'. rewrite <- (sobs_det Wr _ _ _ D O O'). exact Pr. Qed.

  Theorem pes117_transfer Wq Wp P Q : VObsLe P Q -> SObsLe Wp Wq -> SafeO (AttrE Wq) Q -> SafeO (AttrE Wp) P.
  Proof.
    intros Le Lw H h O os Ow. apply (oobs_vobs P h) in O.
    destruct (vobs_oobs Q _ _ (Le _ _ O)) as (h' & O' & Ei & Eo).
    rewrite <- Eo. apply (H h' O'). rewrite Ei. exact (Lw _ _ Ow).
  Qed.

  (** ** PES118: the correspondence contracts *)
  Definition ObsCorr (Q : @SP (option X) (option Vw)) : Prop := VObsLe Q JSys.
  Definition OrdCorr (Q : @SP (option X) (option Vw)) : Prop := OObsLe Q JSys.
  Definition StateCorr (Q : @SP (option X) (option Vw)) (Rel : sp_st Q -> JS -> Prop) : Prop := StepSim Q (ohide JSys) Rel.

  Theorem pes118 Q Rel : (StateCorr Q Rel -> OrdCorr Q) /\ (OrdCorr Q -> ObsCorr Q).
  Proof.
    split.
    - intros S h O. apply (proj1 (ohide_oobs JSys h)). exact (stepsim_oobs _ _ _ S h O).
    - exact (oobsle_vobsle Q JSys).
  Qed.

  (** The safety of [JSys] under the system contract. *)
  Theorem jsys_safe Lw prof b : SysC W B Lw prof b -> SafeO (GuarE W) JSys /\ SafeO CausalE JSys.
  Proof.
    intros Sc. split; intros h O; destruct (proj1 (pes113 h) O) as (j & t & Xe & ->);
      destruct (pes55 W B Lw prof b j t Sc Xe) as (G & K).
    - exact (proj1 (pes114_guar _) G).
    - exact (proj1 (pes114_causal _) K).
  Qed.

  (** Internal facts through a state correspondence: every reachable
      state of [Q] corresponds to a two-sided execution with the same
      inputs and commits, which is SD safe and attributed. *)
  Theorem pes117_internal Q Rel Lw prof b : StateCorr Q Rel -> SysC W B Lw prof b ->
    forall s0 xs os s, sp_init Q s0 -> SRunTo Q s0 xs os s ->
      exists j t, Rel s j /\ JExec W B (j :: t) /\ j_ins W B j = flat xs /\ got j = flat os /\
        SDSafeSt (j_es W B j) (map (j_es W B) (j :: t)) /\ Attr W B j.
  Proof.
    intros S Sc s0 xs os s I0 T. destruct (proj1 S s0 I0) as (u0 & Iu & R0).
    destruct (runto_sim Q (ohide JSys) Rel S s0 xs os s T u0 R0) as (u & Tu & Ru).
    destruct (runto_hide JSys u0 xs os u (runto_ohide JSys _ _ _ _ Tu)) as (ys & ps & T2 & E1 & E2).
    destruct (runto_jexec u0 ys ps u T2 [] (jinit_exec u0 Iu)) as (t & Xe & Eo).
    pose proof (runto_len _ _ _ _ _ T2) as L.
    destruct (pes54 W B _ Xe u t eq_refl) as (I1 & C1 & _).
    destruct (pes59 W B Lw prof b u t Sc Xe) as ((Sd & At) & _).
    exists u, t. split; [exact Ru|]. split; [exact Xe|].
    rewrite <- I1, <- C1, <- ins_oseq, <- outs_oseq, Eo. cbn [ohist oseq flat_map app].
    rewrite ins_oev, outs_oev by exact L. auto.
  Qed.

  (** ** PES112: under the system contract, [JSys] is an asynchronous
      composition of the writer and the ideal view reader *)
  Definition Vview : @SP qwrite Vw := of_rel (fun w v => v = qw_view w).

  Lemma jexec_aseq Lw prof b : SysC W B Lw prof b -> forall l, JExec W B l -> forall j t, l = j :: t ->
    exists c0 xs os, sp_init (aseq W Vview) c0 /\
      SRunTo (aseq W Vview) c0 xs os (j_w W B j, skipn (length (got j)) (j_outs W B j), tt) /\
      oev (combine xs os) = oseq (ohist W B l).
  Proof.
    intros Sc. induction 1 as [ws r Iw Ir|j h e j' Xe IH St]; intros j0 t E.
    - injection E as <- <-. exists (ws, [], tt), [], []. split; [split; [exact Iw|split; reflexivity]|].
      split; [constructor|reflexivity].
    - injection E as <- <-. destruct (IH j h eq_refl) as (c0 & xs & os & I0 & T & Eo).
      pose proof (JXStep W B j h e j' Xe St) as Xe'.
      destruct (got_outs W B Lw prof b j h Sc Xe) as (Pr & _). pose proof (prefix_by_length _ _ _ Pr) as Lg.
      rewrite length_map in Lg.
      destruct (got_outs W B Lw prof b j' (j :: h) Sc Xe') as (Pr' & _).
      destruct (xobs_counts W B j e j' St) as (Ei & Ec & _).
      destruct (jstep_small j e j' St) as (Hi & Lc).
      change (ohist W B (j' :: j :: h)) with (ohist W B (j :: h) ++ xobs W B j j'). rewrite oseq_app, oseq_xobs, <- Eo.
      pose proof (runto_len _ _ _ _ _ T) as L.
      destruct Hi as [Ni|(x & Ni & Nc)].
      + (* no input: the writer is unchanged *)
        assert (Ew : j_w W B j' = j_w W B j /\ j_outs W B j' = j_outs W B j).
        { destruct St as [s ws r ins outs x w ws' s' Sw Sh|s ws r ins outs x w k ws' s' Sw Sh|s ws r ins outs e s' r' Bk Ss];
            cbn [j_ins] in Ei; [| |split; reflexivity];
            rewrite Ni, app_nil_r in Ei; apply (f_equal (@length X)) in Ei; rewrite length_app in Ei; cbn in Ei; lia. }
        destruct Ew as (Ew & Eout). rewrite Ni. cbn [map app].
        destruct (commits_of (xobs W B j j')) as [|v [|v' c]] eqn:Ecv; cbn in Lc; [| |lia].
        * rewrite app_nil_r in Ec. exists c0, xs, os. split; [exact I0|]. split; [|rewrite app_nil_r; reflexivity].
          rewrite Ew, Eout, Ec. exact T.
        * rewrite Ec, Eout in Pr'. destruct (prefix_snoc_nth qw_view _ v _ Pr') as (w & Nw & Vw').
          exists c0, (xs ++ [None]), (os ++ [Some v]). split; [exact I0|]. split.
          -- apply (runto_snoc (aseq W Vview) _ _ _ _ _ _ _ T). rewrite Ew, Eout, Ec, length_app, (skipn_nth _ _ _ Nw).
             cbn [length]. rewrite Nat.add_1_r. apply ARight. cbn. symmetry. exact Vw'.
          -- rewrite combine_app by exact L. rewrite oev_app. reflexivity.
      + (* an input: a writer step *)
        rewrite Nc, app_nil_r in Ec.
        destruct St as [s ws r ins outs x' w ws' s' Sw Sh|s ws r ins outs x' w k ws' s' Sw Sh|s ws r ins outs e s' r' Bk Ss];
          cbn [j_ins j_es j_w j_outs] in *;
          rewrite Ni in Ei;
          [| |apply (f_equal (@length X)) in Ei; rewrite length_app in Ei; cbn in Ei; lia].
        all: apply app_inv_head in Ei; injection Ei as ->; rewrite Ni, Nc; cbn [map app];
          exists c0, (xs ++ [Some x]), (os ++ [None]); split; [exact I0|]; split;
          [rewrite Ec, skipn_snoc_le by exact Lg; apply (runto_snoc (aseq W Vview) _ _ _ _ _ _ _ T); apply ALeft; exact Sw
          |rewrite combine_app by exact L; rewrite oev_app; reflexivity].
  Qed.

  Theorem pes112 Lw prof b : SysC W B Lw prof b -> OObsLe JSys (aseq W Vview).
  Proof.
    intros Sc h O. destruct (proj1 (pes113 h) O) as (j & t & Xe & ->).
    destruct (jexec_aseq Lw prof b Sc _ Xe j t eq_refl) as (c0 & xs & os & I0 & T & E).
    exists xs, os. split; [|exact E]. exists c0. split; [exact I0|].
    pose proof (runto_srun_app (aseq W Vview) _ _ _ _ [] [] T (SNil _ _)) as R. rewrite !app_nil_r in R. exact R.
  Qed.
End Sys.

Arguments JSys {X} W B.
Arguments oseq {X} o.

(** ** PES114: one observation's [Causal] depends on the interleaving *)
Theorem pes114_causal_order (x : unit) (v : Vw) :
  @CausalE unit [inl x; inr v] /\ ~ @CausalE unit [inr v; inl x] /\
  ins (@inl unit Vw x :: [inr v]) = ins [inr v; inl x] /\ outs (@inl unit Vw x :: [inr v]) = outs [inr v; inl x].
Proof.
  unfold CausalE, ins, outs. split; [intros [|[|k]]; cbn; rewrite ?firstn_nil; cbn; lia|]. split; [intros H; specialize (H 1); cbn in H; lia|split; reflexivity].
Qed.

(** ** PES114: the observation does not determine the internal execution *)
Theorem pes114_hidden :
  JExec wh (two_req strict) [j1; j0] /\ JExec wh (two_req strict) [j2; j1; j0] /\
  oseq (ohist wh (two_req strict) [j1; j0]) = oseq (ohist wh (two_req strict) [j2; j1; j0]) /\
  s_dlv _ _ _ (j_es _ _ j1) <> s_dlv _ _ _ (j_es _ _ j2).
Proof.
  destruct pes56_nonunique as (X1 & X2 & E & _ & D). split; [exact X1|]. split; [exact X2|]. rewrite E. auto.
Qed.

(** ** PES115: the writer relation cannot be dropped *)
Definition wnone : @SP unit qwrite := mkSP unit (fun _ => False) (fun _ _ _ _ => False).

Theorem pes115_writer_needed :
  SafeG wh (JSys wh (two_req strict)) /\ VObs (JSys wh (two_req strict)) [] [] /\ ~ GuarV wnone [] [].
Proof.
  split; [exact (proj2 (safeg_iff _ _) (proj1 (jsys_safe wh (two_req strict) qw_ok (fun _ => strict) strict
                  (conj wh_contract (conj (two_req_contract strict) (compatB_ok strict))))))|].
  split.
  - apply (oobs_vobs _ []). apply (proj2 (pes113 _ _ [])). exists j0, []. split; [|reflexivity].
    exact (JXInit wh (two_req strict) false false eq_refl eq_refl).
  - intros (os & (s & [] & _) & _).
Qed.

(** ** PES117: [Guar] does not give the attribution for a
    nondeterministic writer *)
Definition wnd : @SP unit qwrite := of_rel (fun _ w => w = w_ok \/ w = w_b).

Theorem pes117_nondet :
  GuarE wnd [inl tt; inr (qw_view w_ok)] /\ ~ AttrE wnd [inl tt; inr (qw_view w_ok)].
Proof.
  split.
  - exists [w_ok]. split; [apply of_rel_sobs; constructor; [left; reflexivity|constructor]|].
    exists 1. split; [cbn; lia|]. cbn. constructor; [reflexivity|constructor].
  - intros H. specialize (H [w_b]). destruct H as (k & Lk & F).
    + apply of_rel_sobs. constructor; [right; reflexivity|constructor].
    + cbn in Lk. destruct k as [|[|k]]; [inversion F|cbn in F; inversion F; subst|lia].
      vm_compute in H2. discriminate H2.
Qed.
