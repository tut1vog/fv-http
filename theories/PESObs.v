(** * PES-III-B (PES51-PES60): system contracts and external observation

    PES48 ([PESJoint.pes48]) states its conclusion on the internal
    execution: the trace state of the hop, the writer and reader states,
    the bytes on the wire.  This file fixes what the system shows to its
    outside on a finite prefix, proves which guarantees survive the
    projection to that observation, and which internal facts do not.

    - PES52 [xo], [xobs]: the external observations of the two-sided
      system.  The system's boundary is the writer's input on one side
      and the back end's application on the other: an input taken by the
      writer ([XIn]), a front-end close ([XFClose]), a committed message
      ([XCommit]), a back-end close ([XBClose]).  Writer outputs, the
      wire, deliveries, positions and both component states are interface
      or internal facts and are not observed.
    - PES53 [ohist]: the observation of a finite execution prefix, built
      from consecutive states (one step contributes the inputs it took,
      the commits it made and the closes it caused).
    - PES54 [pes54]: what the projection keeps: the input sequence, the
      commit sequence, and both close flags of the last state, each in
      order ([ins_of], [commits_of], [fcl_of], [bcl_of]); a step adds
      inputs or commits, never both ([jstep_shape]).
    - PES55 [Guar], [Causal], [pes55]: soundness.  Under the system
      contract ([SysC]: writer contract, reader contract, compatibility)
      the observation of every two-sided execution satisfies [Guar]: the
      writer has a run on the observed inputs whose outputs' views extend
      the observed commits; and [Causal]: every prefix of the observation
      shows at most as many commits as inputs.  Both are stated on the
      observation only.
    - PES56 [pes56_nonunique], [WDet], [pes56_ident]: the observation does
      not determine the execution: two executions of the PES-F04 system
      have the same observation and different delivered byte counts.
      For a deterministic writer the observation determines the writer's
      outputs and state ([pes56_ident]); the delivered bytes, positions
      and reader state stay hidden.
    - PES58 [pes58]: the system contract migrates, state by state, to the
      ES reader contracts of the execution ([faithful_tr],
      [accept_stable], [NoDiscard] for the reader of every reader state
      the execution passes through, on the language [Sat Lw]) and bounds
      every write by [Sat Lw].
    - PES59 [pes59]: one entry: system contract, execution, observation
      ⇒ internal SD safety and attribution, and the observable
      guarantees.

    Boundaries: one connection, request direction; the observation is
    the system's own boundary, not a network capture; external
    consistency is not refinement: nothing here lifts an observation to
    a statement about an implementation.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSender ILSD PESH1 PESWriter INVCore P3Core P3Embed PESState PESJoint PESJointInstance.
Import ListNotations.

Local Abbreviation St := (st byte qwrite V).

Lemma skipn_len_app' {A} (l a : list A) : skipn (length l) (l ++ a) = a.
Proof. induction l as [|x l IH]; [reflexivity|exact IH]. Qed.

(** ** Step facts of the trace semantics *)

Lemma hstep_got L mr s e s' : HStep L mr s e s' ->
  exists c, s_got _ _ _ s' = s_got _ _ _ s ++ c /\ length c <= 1 /\
    (s_bclosed _ _ _ s = true -> s_bclosed _ _ _ s' = true) /\
    (s_fclosed _ _ _ s = true -> s_fclosed _ _ _ s' = true) /\
    (c <> [] -> e = ERead qwrite).
Proof.
  intros St. destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E]; cbn;
    first [exists [q] | exists []]; rewrite ?app_nil_r; repeat split; cbn; auto; try congruence; try lia.
Qed.

Section Obs.
  Context {X : Type}.
  Variables (W : @SP X qwrite) (B : HP3).

  Local Abbreviation JS := (JSt W B).

  (** ** PES52: external observations *)
  Inductive xo := XIn (x : X) | XFClose | XCommit (v : V) | XBClose.

  Definition flag (b b' : bool) (o : xo) : list xo := if negb b && b' then [o] else [].

  Definition xobs (j j' : JS) : list xo :=
    map XIn (skipn (length (j_ins _ _ j)) (j_ins _ _ j')) ++
    flag (s_fclosed _ _ _ (j_es _ _ j)) (s_fclosed _ _ _ (j_es _ _ j')) XFClose ++
    map XCommit (skipn (length (s_got _ _ _ (j_es _ _ j))) (s_got _ _ _ (j_es _ _ j'))) ++
    flag (s_bclosed _ _ _ (j_es _ _ j)) (s_bclosed _ _ _ (j_es _ _ j')) XBClose.

  (** ** PES53: the observation of a finite prefix *)
  Fixpoint ohist (h : list JS) : list xo :=
    match h with
    | j' :: ((j :: _) as t) => ohist t ++ xobs j j'
    | _ => []
    end.

  Fixpoint ins_of (o : list xo) : list X :=
    match o with [] => [] | XIn x :: t => x :: ins_of t | _ :: t => ins_of t end.
  Fixpoint commits_of (o : list xo) : list V :=
    match o with [] => [] | XCommit v :: t => v :: commits_of t | _ :: t => commits_of t end.
  Definition fcl_of (o : list xo) : bool := existsb (fun e => match e with XFClose => true | _ => false end) o.
  Definition bcl_of (o : list xo) : bool := existsb (fun e => match e with XBClose => true | _ => false end) o.

  Lemma ins_of_app a b : ins_of (a ++ b) = ins_of a ++ ins_of b.
  Proof. induction a as [|[] a IH]; cbn; rewrite ?IH; reflexivity. Qed.
  Lemma commits_of_app a b : commits_of (a ++ b) = commits_of a ++ commits_of b.
  Proof. induction a as [|[] a IH]; cbn; rewrite ?IH; reflexivity. Qed.

  Lemma ins_of_in l : ins_of (map XIn l) = l.
  Proof. induction l as [|x l IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.
  Lemma ins_of_commit l : ins_of (map XCommit l) = [].
  Proof. induction l; [reflexivity|exact IHl]. Qed.
  Lemma commits_of_in l : commits_of (map XIn l) = [].
  Proof. induction l; [reflexivity|exact IHl]. Qed.
  Lemma commits_of_commit l : commits_of (map XCommit l) = l.
  Proof. induction l as [|x l IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.
  Lemma ins_of_flag b b' o : o = XFClose \/ o = XBClose -> ins_of (flag b b' o) = [].
  Proof. intros [-> | ->]; unfold flag; destruct (negb b && b'); reflexivity. Qed.
  Lemma commits_of_flag b b' o : o = XFClose \/ o = XBClose -> commits_of (flag b b' o) = [].
  Proof. intros [-> | ->]; unfold flag; destruct (negb b && b'); reflexivity. Qed.

  Lemma fcl_in l : fcl_of (map XIn l) = false.
  Proof. induction l; [reflexivity|exact IHl]. Qed.
  Lemma fcl_commit l : fcl_of (map XCommit l) = false.
  Proof. induction l; [reflexivity|exact IHl]. Qed.
  Lemma bcl_in l : bcl_of (map XIn l) = false.
  Proof. induction l; [reflexivity|exact IHl]. Qed.
  Lemma bcl_commit l : bcl_of (map XCommit l) = false.
  Proof. induction l; [reflexivity|exact IHl]. Qed.

  Lemma fcl_xobs j j' : fcl_of (xobs j j') = negb (s_fclosed _ _ _ (j_es _ _ j)) && s_fclosed _ _ _ (j_es _ _ j').
  Proof.
    unfold xobs, fcl_of. rewrite !existsb_app. fold (fcl_of (map XIn (skipn (length (j_ins W B j)) (j_ins W B j')))).
    fold (fcl_of (map XCommit (skipn (length (s_got _ _ _ (j_es W B j))) (s_got _ _ _ (j_es W B j'))))).
    rewrite fcl_in, fcl_commit. unfold flag.
    destruct (negb (s_fclosed _ _ _ (j_es W B j)) && s_fclosed _ _ _ (j_es W B j'));
      destruct (negb (s_bclosed _ _ _ (j_es W B j)) && s_bclosed _ _ _ (j_es W B j')); reflexivity.
  Qed.

  Lemma bcl_xobs j j' : bcl_of (xobs j j') = negb (s_bclosed _ _ _ (j_es _ _ j)) && s_bclosed _ _ _ (j_es _ _ j').
  Proof.
    unfold xobs, bcl_of. rewrite !existsb_app. fold (bcl_of (map XIn (skipn (length (j_ins W B j)) (j_ins W B j')))).
    fold (bcl_of (map XCommit (skipn (length (s_got _ _ _ (j_es W B j))) (s_got _ _ _ (j_es W B j'))))).
    rewrite bcl_in, bcl_commit. unfold flag.
    destruct (negb (s_fclosed _ _ _ (j_es W B j)) && s_fclosed _ _ _ (j_es W B j'));
      destruct (negb (s_bclosed _ _ _ (j_es W B j)) && s_bclosed _ _ _ (j_es W B j')); cbn; rewrite ?orb_false_r; reflexivity.
  Qed.

  (** ** PES54: what one step adds *)
  Lemma sstep_hstep L s r e s' r' : SStep B L (s, r) e (s', r') -> exists mr, HStep L mr s e s'.
  Proof. intros St. inversion St; subst; eexists; eassumption. Qed.

  Theorem jstep_shape j e j' : JStep W B j e j' ->
    exists a c, j_ins _ _ j' = j_ins _ _ j ++ a /\ s_got _ _ _ (j_es _ _ j') = s_got _ _ _ (j_es _ _ j) ++ c /\
      (a = [] \/ c = []) /\
      (s_fclosed _ _ _ (j_es _ _ j) = true -> s_fclosed _ _ _ (j_es _ _ j') = true) /\
      (s_bclosed _ _ _ (j_es _ _ j) = true -> s_bclosed _ _ _ (j_es _ _ j') = true).
  Proof.
    intros St. destruct St as [s ws r ins outs x w ws' s' Sw Sh|s ws r ins outs x w k ws' s' Sw Sh|s ws r ins outs e s' r' Bk Ss];
      cbn [j_ins j_es].
    - destruct (hstep_got _ _ _ _ _ Sh) as (c & Ec & _ & Hb & Hf & Ce).
      assert (c = []) as -> by (destruct c; [reflexivity|discriminate (Ce ltac:(discriminate))]).
      exists [x], []. auto.
    - destruct (hstep_got _ _ _ _ _ Sh) as (c & Ec & _ & Hb & Hf & Ce).
      assert (c = []) as -> by (destruct c; [reflexivity|discriminate (Ce ltac:(discriminate))]).
      exists [x], []. auto.
    - destruct (sstep_hstep _ _ _ _ _ _ Ss) as (mr & Sh).
      destruct (hstep_got _ _ _ _ _ Sh) as (c & Ec & _ & Hb & Hf & _).
      exists [], c. rewrite app_nil_r. auto.
  Qed.

  Lemma xobs_counts j e j' : JStep W B j e j' ->
    j_ins _ _ j' = j_ins _ _ j ++ ins_of (xobs j j') /\
    s_got _ _ _ (j_es _ _ j') = s_got _ _ _ (j_es _ _ j) ++ commits_of (xobs j j') /\
    (ins_of (xobs j j') = [] \/ commits_of (xobs j j') = []) /\
    (s_fclosed _ _ _ (j_es _ _ j) = true -> s_fclosed _ _ _ (j_es _ _ j') = true) /\
    (s_bclosed _ _ _ (j_es _ _ j) = true -> s_bclosed _ _ _ (j_es _ _ j') = true).
  Proof.
    intros St. destruct (jstep_shape j e j' St) as (a & c & Ea & Ec & Ac & Hf & Hb).
    assert (Ia : ins_of (xobs j j') = a).
    { unfold xobs. rewrite !ins_of_app, Ea, skipn_len_app', ins_of_in, ins_of_commit, !ins_of_flag by auto.
      rewrite !app_nil_r. reflexivity. }
    assert (Ic : commits_of (xobs j j') = c).
    { unfold xobs. rewrite !commits_of_app, Ec, skipn_len_app', commits_of_in, commits_of_commit, !commits_of_flag by auto.
      rewrite app_nil_r. reflexivity. }
    rewrite Ia, Ic. auto.
  Qed.

  Theorem pes54 l : JExec W B l -> forall j t, l = j :: t ->
    ins_of (ohist l) = j_ins _ _ j /\ commits_of (ohist l) = s_got _ _ _ (j_es _ _ j) /\
    fcl_of (ohist l) = s_fclosed _ _ _ (j_es _ _ j) /\ bcl_of (ohist l) = s_bclosed _ _ _ (j_es _ _ j).
  Proof.
    induction 1 as [ws r Iw Ir|j h e j' Xe IH St]; intros j0 t E.
    - injection E as <- <-. repeat split.
    - injection E as <- <-. destruct (IH j h eq_refl) as (I1 & C1 & F1 & B1).
      destruct (xobs_counts j e j' St) as (Ei & Ec & _ & Hf & Hb).
      change (ohist (j' :: j :: h)) with (ohist (j :: h) ++ xobs j j').
      rewrite ins_of_app, commits_of_app, I1, C1, <- Ei, <- Ec. split; [reflexivity|]. split; [reflexivity|].
      unfold fcl_of, bcl_of in *. rewrite !existsb_app, F1, B1. fold (fcl_of (xobs j j')). fold (bcl_of (xobs j j')).
      rewrite fcl_xobs, bcl_xobs. split.
      + revert Hf. destruct (s_fclosed _ _ _ (j_es W B j)), (s_fclosed _ _ _ (j_es W B j')); cbn; intros Hf;
          try reflexivity; discriminate (Hf eq_refl).
      + revert Hb. destruct (s_bclosed _ _ _ (j_es W B j)), (s_bclosed _ _ _ (j_es W B j')); cbn; intros Hb;
          try reflexivity; discriminate (Hb eq_refl).
  Qed.

  Lemma jexec_tail j h : JExec W B (j :: h) -> h <> [] -> JExec W B h.
  Proof. intros Xe Ne. inversion Xe; subst; [contradiction (Ne eq_refl)|assumption]. Qed.

  (** ** PES55: soundness of the projection *)

  Definition SysC (Lw : lang) (prof : sp_st B -> Profile) (b : Profile) : Prop :=
    WSContract W Lw /\ SContract B prof b /\ CompatB b Lw.

  (** The writer has a run on the observed inputs whose outputs' views
      extend the observed commits. *)
  Definition Guar (o : list xo) : Prop :=
    exists os, SObs W (ins_of o) os /\ prefix_by eq (commits_of o) (map qw_view os).

  (** Every prefix of the observation shows at most as many commits as
      inputs. *)
  Definition Causal (o : list xo) : Prop :=
    forall k, length (commits_of (firstn k o)) <= length (ins_of (firstn k o)).

  Lemma prefix_by_app {A} (l1 l2 l3 : list A) : prefix_by eq l1 l2 -> prefix_by eq l1 (l2 ++ l3).
  Proof.
    intros (k & Lk & F). exists k. split; [rewrite length_app; lia|].
    rewrite firstn_app, (proj2 (Nat.sub_0_le k (length l2))) by lia. rewrite firstn_O, app_nil_r. exact F.
  Qed.

  Lemma got_outs Lw prof b j h : SysC Lw prof b -> JExec W B (j :: h) ->
    prefix_by eq (s_got _ _ _ (j_es _ _ j)) (map qw_view (j_outs _ _ j)) /\
    length (s_got _ _ _ (j_es _ _ j)) <= length (j_ins _ _ j).
  Proof.
    intros (Cw & C & Cb) Xe. destruct (pes48 W B Lw prof b j h Cw C Cb Xe) as ((Pr & _) & _ & _).
    destruct (pes44 W B j h Xe) as ((w0 & _ & R) & Hs). destruct (hist_prefix W B j Hs) as (rest & Eo).
    assert (P : prefix_by eq (s_got _ _ _ (j_es _ _ j)) (map qw_view (j_outs _ _ j)))
      by (rewrite Eo, map_app; exact (prefix_by_app _ _ _ Pr)).
    split; [exact P|]. pose proof (prefix_by_length _ _ _ P) as L. rewrite length_map in L.
    rewrite (wrun_len W _ _ _ _ R). exact L.
  Qed.

  Lemma commits_firstn_le m o : length (commits_of (firstn m o)) <= length (commits_of o).
  Proof.
    revert m. induction o as [|[] o IH]; intros [|m]; cbn; try lia; try apply IH.
    specialize (IH m). lia.
  Qed.

  Lemma causal_all Lw prof b l : SysC Lw prof b -> JExec W B l -> Causal (ohist l).
  Proof.
    intros Sc. induction 1 as [ws r Iw Ir|j h e j' Xe IH St]; [intros k; destruct k; cbn; lia|].
    pose proof (JXStep W B j h e j' Xe St) as Xe'.
    change (ohist (j' :: j :: h)) with (ohist (j :: h) ++ xobs j j').
    destruct (xobs_counts j e j' St) as (Ei & Ec & NN & _).
    destruct (pes54 _ Xe' j' (j :: h) eq_refl) as (I2 & C2 & _).
    change (ohist (j' :: j :: h)) with (ohist (j :: h) ++ xobs j j') in I2, C2.
    set (A := ohist (j :: h)) in *. set (C := xobs j j') in *.
    intros k. destruct (Nat.le_gt_cases k (length A)) as [Lk|Lk].
    - rewrite firstn_app, (proj2 (Nat.sub_0_le k (length A))) by lia. rewrite firstn_O, app_nil_r. exact (IH k).
    - rewrite firstn_app, firstn_all2 by lia. rewrite commits_of_app, ins_of_app, !length_app.
      pose proof (IH (length A)) as IA. rewrite firstn_all in IA.
      destruct NN as [N|N].
      + rewrite commits_of_app in C2. rewrite ins_of_app, N, app_nil_r in I2.
        destruct (got_outs Lw prof b j' (j :: h) Sc Xe') as (_ & Lg).
        rewrite <- C2, <- I2, length_app in Lg. pose proof (commits_firstn_le (k - length A) C) as H.
        eapply Nat.le_trans; [apply Nat.add_le_mono_l; exact H|]. eapply Nat.le_trans; [exact Lg|]. apply Nat.le_add_r.
      + assert (Z : length (commits_of (firstn (k - length A) C)) = 0)
          by (pose proof (commits_firstn_le (k - length A) C) as H; rewrite N in H; exact (proj1 (Nat.le_0_r _) H)).
        lia.
  Qed.

  Theorem pes55 Lw prof b j h : SysC Lw prof b -> JExec W B (j :: h) ->
    Guar (ohist (j :: h)) /\ Causal (ohist (j :: h)).
  Proof.
    intros Sc Xe. split; [|exact (causal_all Lw prof b _ Sc Xe)].
    destruct (pes54 _ Xe j h eq_refl) as (I1 & C1 & _). unfold Guar. rewrite I1, C1.
    exists (j_outs _ _ j). split; [exact (pes44_sobs W B j h Xe)|exact (proj1 (got_outs Lw prof b j h Sc Xe))].
  Qed.

  (** ** PES56: identifiability for a deterministic writer *)
  Definition WDet : Prop :=
    (forall s s', sp_init W s -> sp_init W s' -> s = s') /\
    (forall s x w1 s1 w2 s2, sp_step W s x w1 s1 -> sp_step W s x w2 s2 -> w1 = w2 /\ s1 = s2).

  Lemma wrun_nil_inv s0 os s : WRun W s0 [] os s -> os = [] /\ s = s0.
  Proof.
    intros R. remember [] as l eqn:El. destruct R as [|s xs os s1 x o s2 _ _]; [auto|].
    destruct (app_cons_not_nil xs [] x (eq_sym El)).
  Qed.

  Lemma wrun_snoc_inv s0 xs x os s : WRun W s0 (xs ++ [x]) os s ->
    exists os1 o s1, os = os1 ++ [o] /\ WRun W s0 xs os1 s1 /\ sp_step W s1 x o s.
  Proof.
    intros R. remember (xs ++ [x]) as l eqn:El. destruct R as [s|s xs' os s1 x' o s2 R St].
    - destruct (app_cons_not_nil xs [] x El).
    - apply app_inj_tail in El as (<- & <-). exists os, o, s1. auto.
  Qed.

  Lemma wrun_det : WDet -> forall xs s0 os os' s s', WRun W s0 xs os s -> WRun W s0 xs os' s' -> os = os' /\ s = s'.
  Proof.
    intros (_ & D) xs. induction xs as [|x xs IH] using rev_ind; intros s0 os os' s s' R R'.
    - destruct (wrun_nil_inv _ _ _ R) as (-> & ->). destruct (wrun_nil_inv _ _ _ R') as (-> & ->). auto.
    - destruct (wrun_snoc_inv _ _ _ _ _ R) as (o1 & o & s1 & -> & R1 & S1).
      destruct (wrun_snoc_inv _ _ _ _ _ R') as (o1' & o' & s1' & -> & R1' & S1').
      destruct (IH _ _ _ _ _ R1 R1') as (-> & ->). destruct (D _ _ _ _ _ _ S1 S1') as (-> & ->). auto.
  Qed.

  Theorem pes56_ident j1 h1 j2 h2 : WDet -> JExec W B (j1 :: h1) -> JExec W B (j2 :: h2) ->
    ohist (j1 :: h1) = ohist (j2 :: h2) ->
    j_ins _ _ j1 = j_ins _ _ j2 /\ s_got _ _ _ (j_es _ _ j1) = s_got _ _ _ (j_es _ _ j2) /\
    s_fclosed _ _ _ (j_es _ _ j1) = s_fclosed _ _ _ (j_es _ _ j2) /\
    s_bclosed _ _ _ (j_es _ _ j1) = s_bclosed _ _ _ (j_es _ _ j2) /\
    j_outs _ _ j1 = j_outs _ _ j2 /\ j_w _ _ j1 = j_w _ _ j2.
  Proof.
    intros Dt X1 X2 E. destruct (pes54 _ X1 j1 h1 eq_refl) as (I1 & C1 & F1 & B1).
    destruct (pes54 _ X2 j2 h2 eq_refl) as (I2 & C2 & F2 & B2). rewrite E in I1, C1, F1, B1.
    rewrite I1 in I2. rewrite C1 in C2. rewrite F1 in F2. rewrite B1 in B2.
    destruct (pes44 W B j1 h1 X1) as ((w1 & Iw1 & R1) & _). destruct (pes44 W B j2 h2 X2) as ((w2 & Iw2 & R2) & _).
    rewrite <- (proj1 Dt w1 w2 Iw1 Iw2) in R2. rewrite <- I2 in R2.
    destruct (wrun_det Dt _ _ _ _ _ _ R1 R2) as (Eo & Ew). repeat split; assumption.
  Qed.

  (** ** PES58: the system contract migrates to the ES contracts *)
  Theorem pes58 Lw prof b j h : SysC Lw prof b -> JExec W B (j :: h) ->
    Forall (Sat Lw) (s_fwd _ _ _ (j_es _ _ j)) /\
    forall s r, In (s, r) (map (proj W B) (j :: h)) ->
      exists M, Graph B r M /\ PContract M b /\
        faithful_tr qw_bytes qw_view eq (Sat Lw) (impl_mr M) /\ accept_stable (impl_mr M) /\
        NoDiscard byte qwrite V qw_bytes (Sat Lw) (impl_mr M).
  Proof.
    intros (Cw & C & Cb) Xe. split; [exact (proj2 (pes45_joint W B Lw j h Cw Xe))|].
    intros s r Hin. pose proof (pes47_sat W B Lw _ Cw Xe) as Sx.
    exact (live_faithful B prof b (Sat Lw) r C (compatB_sat b Lw Cb) (sexec_live B (Sat Lw) _ Sx s r Hin)).
  Qed.

  (** ** PES59: one entry *)
  Theorem pes59 Lw prof b j h : SysC Lw prof b -> JExec W B (j :: h) ->
    (SDSafeSt (j_es _ _ j) (map (j_es _ _) (j :: h)) /\ Attr W B j) /\
    (ins_of (ohist (j :: h)) = j_ins _ _ j /\ commits_of (ohist (j :: h)) = s_got _ _ _ (j_es _ _ j)) /\
    Guar (ohist (j :: h)) /\ Causal (ohist (j :: h)).
  Proof.
    intros Sc Xe. destruct Sc as (Cw & C & Cb) eqn:ESc.
    destruct (pes48 W B Lw prof b j h Cw C Cb Xe) as (S & A & _).
    destruct (pes54 _ Xe j h eq_refl) as (I1 & C1 & _).
    destruct (pes55 Lw prof b j h Sc Xe) as (G & K). auto.
  Qed.
End Obs.

Arguments XIn {X} x.
Arguments XFClose {X}.
Arguments XCommit {X} v.
Arguments XBClose {X}.

(** ** PES56: the observation does not determine the execution *)
Theorem pes56_nonunique :
  JExec wh (two_req strict) [j1; j0] /\ JExec wh (two_req strict) [j2; j1; j0] /\
  ohist wh (two_req strict) [j1; j0] = ohist wh (two_req strict) [j2; j1; j0] /\
  ohist wh (two_req strict) [j1; j0] = [XIn tt] /\
  s_dlv _ _ _ (j_es _ _ j1) <> s_dlv _ _ _ (j_es _ _ j2).
Proof.
  pose proof jh_exec as X6. unfold jh in X6.
  pose proof (jexec_tail _ _ _ _ X6 ltac:(discriminate)) as X5.
  pose proof (jexec_tail _ _ _ _ X5 ltac:(discriminate)) as X4.
  pose proof (jexec_tail _ _ _ _ X4 ltac:(discriminate)) as X3.
  pose proof (jexec_tail _ _ _ _ X3 ltac:(discriminate)) as X2.
  pose proof (jexec_tail _ _ _ _ X2 ltac:(discriminate)) as X1.
  split; [exact X1|]. split; [exact X2|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  vm_compute. discriminate.
Qed.

(** The writer of [pes56_nonunique] is deterministic: the hidden facts
    there are not the writer's. *)
Theorem wh_det : WDet wh.
Proof. split; [intros s s' -> ->; reflexivity|intros s x w1 s1 w2 s2 (-> & ->) (-> & ->); auto]. Qed.
