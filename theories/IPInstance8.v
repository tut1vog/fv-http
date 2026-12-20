(** * IP80 (witnesses) (file IPInstance8): SD chains for the multi-hop theorems

    Intent Preservation (IP), phase IV-C.  A bridge (it imports SD
    modules; registered in scripts/check-ip.sh).  It changes nothing in
    SD and reuses SDTransMulti's three-hop model ([Ht], [srcT], [ownT],
    hops [hopB], [hopM], [hopB]: the middle hop numbers its writers
    against the order of its commits) and IPInstance7's small hops.

    - [toy_chain_ri]: on SDTransMulti's model, with commit contents
      [[10; 20]], [[20; 10]], [[20; 10]] and policy [eq] on each hop,
      both per-hop [RequestIntegrity]s hold, so IPMultiBridge.chain_ri
      gives SD's [RequestIntegrity] of the composite source map
      [srcN srcT ownT 1] for the composite policy; [toy_e2ep]: the
      end-to-end attribution is an exchange (first hop exchanges, second
      is the identity); [toy_chain_strict]: with final contents
      [[10; 20]] the end-to-end [RequestIntegrity] fails (non-vacuity).
    - [mid_writer_loss]: a chain whose middle hop is IPInstance7.Hdup
      (two writer ids on one anchor, not [WellAnchored]): the end-to-end
      ternary attribution is [r3_diag 1] (unique, exclusive, existing),
      yet two full paths reach the final commit through different middle
      writers: SD's [Path] relation hides the intermediate writer
      identity, at n hops as IPOrigin3.proj_loses at one hop;
      [mid_writer_split]: with a source map that sends the two middle
      writers to different sources, [Path] is not a function and the
      end-to-end attribution is not unique (the premise of
      SDTransMulti.path_fun is needed).
    - [srcN_needs_faithful]: with an owner function that knows no owner,
      [srcN] loses the attribution [Path] gives (the [OwnerFaithful]
      premise of IPMultiBridge.e2e3_srcN is needed). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDTransMulti SDSemPolicy SDAudit SDConsolidate.
From FvHttp Require Import IPSeq IPSeqAuth IPOrigin3 IPSeqCSI IPSDBridge IPInstance7 IPAttrComp IPPathN IPSeqRIComp IPMultiBridge.
Import ListNotations.

(** ** SDTransMulti's model *)
Definition Hn8 (k : nat) : hop nat := Ht k.
Definition C8 (_ : nat) : Type := nat.
Definition cr8 (k : nat) : nat -> option (C8 k) := match k with 0 => nth_error [10; 20] | _ => nth_error [20; 10] end.
Definition Pol8 (k : nat) : C8 k -> C8 (S k) -> Prop := fun a c => a = c.

Lemma own_hopB p j : Own hopB p j <-> p = j /\ p < 2.
Proof.
  split.
  - intros (m & w & E & Iw & <- & [A _]). destruct p as [|[|p]]; cbn in E; [| |destruct p; discriminate E];
      injection E as <-; destruct Iw as [<-|[<-|[]]]; cbn in A |- *; try discriminate A; lia.
  - intros (<- & L). destruct p as [|[|p]]; [| |lia]; own_tac.
Qed.

Lemma originp_hopM i p : OriginP hopM srcB i p <-> (p = 0 /\ i = 1) \/ (p = 1 /\ i = 0).
Proof.
  unfold OriginP, proj3, Origin3. split.
  - intros (j & O & E). apply hopM_own in O as [[-> ->]|[-> ->]]; cbn in E; injection E as <-; auto.
  - intros [[-> ->]|[-> ->]]; [exists 1|exists 0]; (split; [apply hopM_own; auto|reflexivity]).
Qed.

Lemma originp_hopB i p : OriginP hopB srcB i p <-> i = p /\ p < 2.
Proof.
  unfold OriginP, proj3, Origin3. split.
  - intros (j & O & E). apply own_hopB in O as (<- & L). destruct p as [|[|p]]; [| |lia]; cbn in E; injection E as <-; auto.
  - intros (<- & L). exists i. split; [apply own_hopB; auto|]. destruct i as [|[|i]]; [reflexivity|reflexivity|lia].
Qed.

Lemma toy_hop_ri k : k <= 1 -> RequestIntegrity (Hn8 k) (Hn8 (S k)) (srcT k) (cr8 k) (cr8 (S k)) (Pol8 k).
Proof.
  intros L. destruct k as [|[|k]]; [| |lia]; cbn [Hn8 Ht srcT cr8 Pol8].
  - apply (ri_lists_min hopB hopM srcB [10; 20] [20; 10] eq_refl eq_refl); [exact (proj2 (proj2 hopM_bridge))|].
    split; [intros i p H; apply originp_hopM in H; cbn; lia|].
    split; [intros p Lp; cbn in Lp; destruct p as [|[|p]]; [exists 1|exists 0|lia]; apply originp_hopM; auto|].
    split; [intros i p p' A B; apply originp_hopM in A, B; lia|].
    intros i p x y H Ex Ey. apply originp_hopM in H as [[-> ->]|[-> ->]]; cbn in Ex, Ey; congruence.
  - apply (ri_lists_min hopM hopB srcB [20; 10] [20; 10] eq_refl eq_refl); [exact (proj2 (proj2 hopB_bridge))|].
    split; [intros i p H; apply originp_hopB in H; cbn; lia|].
    split; [intros p Lp; cbn in Lp; exists p; apply originp_hopB; auto|].
    split; [intros i p p' A B; apply originp_hopB in A, B; lia|].
    intros i p x y H Ex Ey. apply originp_hopB in H as (-> & _). congruence.
Qed.

Theorem toy_chain_ri :
  (forall k, k <= 1 -> RequestIntegrity (Hn8 k) (Hn8 (S k)) (srcT k) (cr8 k) (cr8 (S k)) (Pol8 k)) /\
  RequestIntegrity hopB hopB (srcN srcT ownT 1) (nth_error [10; 20]) (nth_error [20; 10]) (polN C8 Pol8 1) /\
  (forall a c, polN C8 Pol8 1 a c <-> a = c).
Proof.
  split; [exact toy_hop_ri|]. split.
  - exact (chain_ri Hn8 srcT C8 cr8 Pol8 ownT 1 ownT_faithful toy_hop_ri).
  - intros a c. cbn. unfold mcomp, Pol8. split; [intros (b & -> & ->); reflexivity|intros ->; exists c; auto].
Qed.

Theorem toy_e2ep i p : E2EP Hn8 srcT 1 i p <-> r_swap i p.
Proof.
  rewrite e2ep_acompN. cbn [acompN]. unfold acomp, SegP. change (proj3 (Seg3 Hn8 srcT 0)) with (OriginP hopM srcB).
  change (proj3 (Seg3 Hn8 srcT 1)) with (OriginP hopB srcB). unfold r_swap. split.
  - intros (q & A & B). apply originp_hopM in A. apply originp_hopB in B. lia.
  - intros [[-> ->]|[-> ->]]; [exists 1|exists 0]; (split; [apply originp_hopM|apply originp_hopB]; lia).
Qed.

Theorem toy_chain_strict :
  ~ RequestIntegrity hopB hopB (srcN srcT ownT 1) (nth_error [10; 20]) (nth_error [10; 20]) (polN C8 Pol8 1).
Proof.
  intros (_ & _ & _ & I). destruct (I 0 ltac:(cbn; lia)) as (j & i & a & c & O & Es & _ & A & Cc & P & _).
  apply own_hopB in O as (<- & _). vm_compute in Es. injection Es as <-. cbn in A, Cc.
  injection A as <-. injection Cc as <-. destruct P as (b & E1 & E2). unfold Pol8 in *. congruence.
Qed.

(** ** A middle hop that is not [WellAnchored] *)
Definition HL (k : nat) : hop nat := match k with 1 => Hdup | _ => H0a end.
Definition srcL (_ : nat) : nat -> option nat := s0.
Definition srcL2 (k : nat) : nat -> option nat := match k with 0 => s_two | _ => s0 end.

Lemma hdup_not_wa : ~ WellAnchored _ (hw Hdup).
Proof.
  intros W. specialize (W (WM 0 0 (fu 0)) (WM 1 0 (fu 0)) (or_introl eq_refl) (or_intror (or_introl eq_refl)) eq_refl).
  discriminate W.
Qed.

Lemma e2e3_HL i j p : E2E3 HL srcL 1 i j p <-> r3_diag 1 i j p.
Proof.
  unfold E2E3, r3_diag. cbn [Path HL srcL]. rewrite own_h0a. split.
  - intros ((<- & L) & q & j' & E & O & E'). unfold s0 in E'. injection E' as <-. lia.
  - intros (-> & -> & L). assert (p = 0) as -> by lia. split; [lia|]. exists 0, 0. split; [reflexivity|]. split; [apply own_hdup; lia|reflexivity].
Qed.

Theorem mid_writer_loss :
  O3Unique (E2E3 HL srcL 1) /\ O3Excl (E2E3 HL srcL 1) /\ O3Exists 1 (E2E3 HL srcL 1) /\
  Path3 (Seg3 HL srcL) 1 0 [(0, 0)] 0 0 /\ Path3 (Seg3 HL srcL) 1 0 [(1, 0)] 0 0 /\
  ~ PathUnique3 (Seg3 HL srcL) 1 /\ ~ WellAnchored _ (hw (HL 1)).
Proof.
  destruct (r3_diag_props 1) as (_ & E & U & X).
  split; [intros i j p i' j' A B; apply e2e3_HL in A, B; exact (U i j p i' j' A B)|].
  split; [intros i j j' p p' A B; apply e2e3_HL in A, B; exact (X i j j' p p' A B)|].
  split; [intros p L; destruct (E p L) as (i & j & H); exists i, j; apply e2e3_HL, H|].
  assert (P0 : Path3 (Seg3 HL srcL) 1 0 [(0, 0)] 0 0).
  { cbn [Path3]. unfold Seg3. cbn [HL srcL]. split; (split; [|reflexivity]); [apply own_hdup|apply own_h0a]; lia. }
  assert (P1 : Path3 (Seg3 HL srcL) 1 0 [(1, 0)] 0 0).
  { cbn [Path3]. unfold Seg3. cbn [HL srcL]. split; (split; [|reflexivity]); [apply own_hdup|apply own_h0a]; lia. }
  split; [exact P0|]. split; [exact P1|]. split; [|exact hdup_not_wa].
  intros PU. destruct (PU 0 [(0, 0)] 0 0 0 [(1, 0)] 0 P0 P1) as (_ & Ew & _). discriminate Ew.
Qed.

Theorem mid_writer_split :
  Path HL srcL2 1 0 0 /\ Path HL srcL2 1 0 5 /\ ~ OUnique (E2EP HL srcL2 1) /\ ~ WellAnchored _ (hw (HL 1)).
Proof.
  assert (P0 : Path HL srcL2 1 0 0) by (exists 0, 0; split; [reflexivity|split; [apply own_hdup; lia|reflexivity]]).
  assert (P5 : Path HL srcL2 1 0 5) by (exists 0, 1; split; [reflexivity|split; [apply own_hdup; lia|reflexivity]]).
  split; [exact P0|]. split; [exact P5|]. split; [|exact hdup_not_wa].
  intros U. assert (O : Own (HL 2) 0 0) by (apply own_h0a; lia).
  specialize (U 0 5 0 (ex_intro _ 0 (conj O P0)) (ex_intro _ 0 (conj O P5))). discriminate U.
Qed.

(** ** [srcN] needs faithful owner functions *)
Theorem srcN_needs_faithful :
  E2EP Hn8 srcT 1 1 0 /\ ~ OriginP hopB (srcN srcT (fun _ _ => None) 1) 1 0 /\
  ~ OwnerFaithful Hn8 (fun _ _ => None) 1.
Proof.
  split; [apply toy_e2ep; unfold r_swap; lia|]. split.
  - intros (j & _ & E). destruct j as [|[|j]]; vm_compute in E; discriminate E.
  - intros OF. assert (O : Own (Hn8 1) 0 1) by (apply hopM_own; auto).
    apply (OF 1 ltac:(lia) 0 1) in O. discriminate O.
Qed.
