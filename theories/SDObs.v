(** * SD19: the real interleaving and the normalized trace

    Review SD-R6: [SDCarrier.ctrace] puts every write before every
    commitment.  A run of [CompTrace] interleaves them.  The theorems of
    SD15/SD21 are stated on [ctrace]; this file shows what the
    normalization keeps and what it could lose.

    - [ProvFreeNC]: [ProvFree] without [Causality].  [nc_transfer]: two
      traces with the same accepted list and the same commitment list
      agree on [ProvFreeNC], whatever the order of their events
      ([OrderPres] compares acceptance positions, and those are ordered
      as the accepted list is: [aidx_le_iff]).  So [Causality] is the
      only order-sensitive part of [ProvFree].
    - [order_matters]: it is sensitive: the same events, a commitment
      moved before the write it comes from, and [ProvFree] fails.
    - [otr]: the SD trace of an execution in its real order (a write
      step emits accept+forward, a commitment step emits the commitment,
      with the provenance derived from the final offsets).
    - [otr_causal]: for *every* reader, faithful or not, the real trace
      is causal: the bytes a commitment consumed were delivered, hence
      written, before it (or belong to an aborted write, after which the
      front end writes nothing).
    - [obs_normal_iff]: hence, on every execution,
        ProvFree P_h1 (real trace)  <->  ProvFree P_h1 (ctrace ...)
      for the consumption record and for any record that ends no later
      (the message record of SD20 included).  The normalization is
      semantics-preserving on [CompTrace]; it is not on arbitrary SD
      traces ([order_matters]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompAgree CompRefine CompTrace SDExecution SDCorrespondence SDCarrier SDH1 SDMsg.
Import ListNotations.

(** ** The order-insensitive part of [ProvFree] *)
Section NC.
  Context {I O Sm K T : Type}.
  Variable P : policy Sm T.
  Local Abbreviation Tr := (trace I O Sm K T).

  Definition ProvFreeNC (tr : Tr) : Prop :=
    Totality P tr /\ Purity tr /\ Functionality P tr /\ Injectivity P tr /\ SourceAccepted tr /\ OrderPres P tr.

  Lemma provfree_nc (tr : Tr) : ProvFree P tr <-> ProvFreeNC tr /\ Causality tr.
  Proof. unfold ProvFree, ProvFreeNC. tauto. Qed.

  (** Index in the accepted list of the acceptance at position [a]. *)
  Definition aidx (tr : Tr) (a : nat) : nat := length (accepted (firstn a tr)).

  Lemma accepted_at_nth (tr : Tr) a i :
    accepted_at tr a i -> exists u, nth_error (accepted tr) (aidx tr a) = Some u /\ u_id u = i /\ nth_error tr a = Some (EAccept u).
  Proof.
    intros (u & E & Eu). exists u. split; [|auto].
    destruct (nth_error_split _ _ E) as (l1 & l2 & -> & <-).
    unfold aidx. rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
    unfold accepted. rewrite flat_map_app. cbn [flat_map acc_of app].
    rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  Qed.

  Lemma aidx_lt (tr : Tr) a a' i : accepted_at tr a i -> a < a' -> aidx tr a < aidx tr a'.
  Proof.
    intros (u & E & _) L. destruct (nth_error_split _ _ E) as (l1 & l2 & Ht & La). subst tr a.
    unfold aidx. rewrite (firstn_app (length l1)), Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
    rewrite firstn_app, firstn_all2 by lia.
    destruct (a' - length l1) as [|k] eqn:Ek; [lia|].
    cbn [firstn]. unfold accepted. rewrite flat_map_app, length_app. cbn. lia.
  Qed.

  Lemma aidx_le_iff (tr : Tr) a a' i i' :
    accepted_at tr a i -> accepted_at tr a' i' -> (a <= a' <-> aidx tr a <= aidx tr a').
  Proof.
    intros H H'. split; intros L.
    - destruct (Nat.eq_dec a a') as [->|N]; [lia|]. pose proof (aidx_lt tr a a' i H ltac:(lia)). lia.
    - destruct (Nat.le_gt_cases a a') as [|G]; [assumption|]. pose proof (aidx_lt tr a' a i' H' G). lia.
  Qed.

  Lemma nth_accepted_at (tr : Tr) x u :
    nth_error (accepted tr) x = Some u -> exists a, nth_error tr a = Some (EAccept u) /\ aidx tr a = x.
  Proof.
    revert x. induction tr as [|e tr IH]; intros x E; [destruct x; discriminate|].
    destruct e as [u0|u0|i0|d0| |]; unfold accepted in E; cbn [flat_map acc_of app] in E.
    - destruct x as [|x]; cbn in E.
      + injection E as <-. exists 0. split; reflexivity.
      + destruct (IH x E) as (a & Ea & Ia). exists (S a). split; [exact Ea|].
        unfold aidx, accepted in *. cbn [firstn flat_map acc_of app length]. lia.
    - destruct (IH x E) as (a & Ea & Ia). exists (S a). split; [exact Ea|]. unfold aidx, accepted in *. exact Ia.
    - destruct (IH x E) as (a & Ea & Ia). exists (S a). split; [exact Ea|]. unfold aidx, accepted in *. exact Ia.
    - destruct (IH x E) as (a & Ea & Ia). exists (S a). split; [exact Ea|]. unfold aidx, accepted in *. exact Ia.
    - destruct (IH x E) as (a & Ea & Ia). exists (S a). split; [exact Ea|]. unfold aidx, accepted in *. exact Ia.
    - destruct (IH x E) as (a & Ea & Ia). exists (S a). split; [exact Ea|]. unfold aidx, accepted in *. exact Ia.
  Qed.

  (** Everything but [Causality] depends only on the two lists. *)
  Theorem nc_transfer (tr1 tr2 : Tr) :
    accepted tr1 = accepted tr2 -> commits tr1 = commits tr2 -> ProvFreeNC tr1 -> ProvFreeNC tr2.
  Proof.
    intros Ea Ec (To & Pu & Fu & Inj & Sa & Op).
    split; [intros j d E; rewrite <- Ec in E; exact (To j d E)|].
    split; [intros j d i k E; rewrite <- Ec in E; exact (Pu j d i k E)|].
    split; [intros HF j d E; rewrite <- Ec in E; exact (Fu HF j d E)|].
    split; [intros HF j j' d d' i k k' E E'; rewrite <- Ec in E, E'; exact (Inj HF j j' d d' i k k' E E')|].
    split; [intros j d i k E Hi; rewrite <- Ec in E; rewrite <- Ea; exact (Sa j d i k E Hi)|].
    intros Ho j j' d d' i i' k k' a a' L E E' Hi Hi' A1 A1'. rewrite <- Ec in E, E'.
    destruct (accepted_at_nth tr2 a i A1) as (u & Eu & Iu & _).
    destruct (accepted_at_nth tr2 a' i' A1') as (u' & Eu' & Iu' & _).
    rewrite <- Ea in Eu, Eu'.
    destruct (nth_accepted_at tr1 _ u Eu) as (b & Eb & Ib).
    destruct (nth_accepted_at tr1 _ u' Eu') as (b' & Eb' & Ib').
    assert (B : accepted_at tr1 b i) by (exists u; auto).
    assert (B' : accepted_at tr1 b' i') by (exists u'; auto).
    pose proof (Op Ho j j' d d' i i' k k' b b' L E E' Hi Hi' B B') as Lb.
    apply (aidx_le_iff tr1 b b' i i' B B') in Lb. rewrite Ib, Ib' in Lb.
    apply (aidx_le_iff tr2 a a' i i' A1 A1'). exact Lb.
  Qed.

  Lemma causality_snoc (tr nw : Tr) :
    Causality tr ->
    (forall c d i, nth_error nw c = Some (ECommit d) -> In (i, KMsg) (d_src d) -> authorized (tr ++ firstn c nw) i) ->
    Causality (tr ++ nw).
  Proof.
    intros C N c d i E Hi. destruct (Nat.ltb_spec c (length tr)) as [L|L].
    - rewrite nth_error_app1 in E by exact L. rewrite firstn_app.
      replace (c - length tr) with 0 by lia. rewrite firstn_O, app_nil_r. exact (C c d i E Hi).
    - rewrite nth_error_app2 in E by exact L. rewrite firstn_app, firstn_all2 by exact L. exact (N _ d i E Hi).
  Qed.
End NC.

Lemma ctrace_commits cs es : commits (ctrace cs es) = map (cd cs es) (seq 0 (length es)).
Proof.
  unfold ctrace, commits. rewrite flat_map_app.
  assert (W : forall l, flat_map (@com_of nat unit unit nat unit) (flat_map (fun i => [EAccept (cw i); EForward (cw i)]) l) = []).
  { induction l; cbn; auto. }
  unfold cwrites. rewrite W. cbn.
  induction (seq 0 (length es)); cbn; [reflexivity|]. rewrite IHl. reflexivity.
Qed.

Lemma ctrace_causal cs es : Causality (ctrace cs es).
Proof.
  intros c d i E Hi. pose proof (ctrace_commit_pos cs es c d E) as Lc.
  assert (E0 : In d (commits (ctrace cs es))).
  { unfold commits. apply in_flat_map. exists (ECommit d). split; [exact (nth_error_In _ _ E)|left; reflexivity]. }
  apply In_nth_error in E0. destruct E0 as (j & Ej).
  destruct (ctrace_provenance cs es j d Ej) as (_ & Ed). rewrite Ed in Hi.
  apply csrc_list_spec in Hi. destruct Hi as (Li & _). apply ctrace_authorized; lia.
Qed.

(** The same events, one commitment moved before its write. *)
Theorem order_matters :
  accepted (ECommit (cd [3] [3] 0) :: cwrites 1) = accepted (ctrace [3] [3]) /\
  commits (ECommit (cd [3] [3] 0) :: cwrites 1) = commits (ctrace [3] [3]) /\
  ProvFree P_h1 (ctrace [3] [3]) /\ ~ ProvFree P_h1 (ECommit (cd [3] [3] 0) :: cwrites 1).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - apply h1_no_desync_provfree.
    + intros j L. cbn in L. destruct j; [cbn; lia|lia].
    + intros (j & L & N). destruct j; [apply N; reflexivity|cbn in L; lia].
  - intros (_ & _ & _ & _ & _ & _ & Ca).
    assert (Hi : In (0, KMsg) (d_src (cd [3] [3] 0))).
    { cbn [d_src cd]. apply csrc_list_spec. unfold csrc, overlap. cbn. repeat split; lia. }
    destruct (Ca 0 (cd [3] [3] 0) 0 eq_refl Hi) as (u & H & _). destruct H.
Qed.

(** ** The real-order trace of an execution *)
Section Obs.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.

  Local Abbreviation St := (st A W Q').
  Local Abbreviation Stp := (Step A W Q' wbytes P mr).
  Local Abbreviation X := (Exec A W Q' wbytes P mr).
  Local Abbreviation sgot s := (s_got A W Q' s).
  Local Abbreviation sfwd s := (s_fwd A W Q' s).
  Local Abbreviation spos s := (s_pos A W Q' s).
  Local Abbreviation sdlv s := (s_dlv A W Q' s).
  Local Abbreviation stail s := (s_tail A W Q' s).
  Local Abbreviation sfcl s := (s_fclosed A W Q' s).
  Local Abbreviation rf h := (recf A W Q' h).

  Definition ostep (cs es : list nat) (s s' : St) : CTr :=
    if Nat.eqb (length (sfwd s')) (length (sfwd s)) then
      (if Nat.eqb (length (sgot s')) (length (sgot s)) then [] else [ECommit (cd cs es (length (sgot s)))])
    else [EAccept (cw (length (sfwd s))); EForward (cw (length (sfwd s)))].

  Fixpoint otr (cs es : list nat) (h : list St) : CTr :=
    match h with
    | s' :: ((s :: _) as t) => otr cs es t ++ ostep cs es s s'
    | _ => []
    end.

  Lemma otr_cons cs es s' s h : otr cs es (s' :: s :: h) = otr cs es (s :: h) ++ ostep cs es s s'.
  Proof. reflexivity. Qed.

  Lemma ostep_commit cs es s s' c d :
    nth_error (ostep cs es s s') c = Some (ECommit d) ->
    c = 0 /\ d = cd cs es (length (sgot s)) /\ length (sgot s') <> length (sgot s).
  Proof.
    unfold ostep. destruct (Nat.eqb_spec (length (sfwd s')) (length (sfwd s))).
    - destruct (Nat.eqb_spec (length (sgot s')) (length (sgot s))); [destruct c; discriminate|].
      destruct c as [|c]; [|destruct c; discriminate]. intros E. injection E as <-. auto.
    - destruct c as [|[|[|c]]]; discriminate.
  Qed.

  Lemma step_fwd s e s' : Stp s e s' ->
    exists dl, sfwd s' = sfwd s ++ dl /\ (sfcl s = true -> dl = [] /\ sfcl s' = true).
  Proof.
    destruct 1 as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E]; cbn [s_fwd s_fclosed].
    - exists [w]. split; [reflexivity|congruence].
    - exists []. split; [rewrite app_nil_r; reflexivity|congruence].
    - exists []. split; [rewrite app_nil_r; reflexivity|auto].
    - exists []. split; [rewrite app_nil_r; reflexivity|auto].
    - exists []. split; [rewrite app_nil_r; reflexivity|auto].
    - exists []. split; [rewrite app_nil_r; reflexivity|auto].
    - exists []. split; [rewrite app_nil_r; reflexivity|auto].
  Qed.

  Lemma step_commit s e s' : Stp s e s' -> length (sgot s') <> length (sgot s) ->
    sfwd s' = sfwd s /\ stail s' = stail s /\ length (sgot s') = S (length (sgot s)) /\ length (sfwd s') = length (sfwd s).
  Proof.
    destruct 1 as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E]; cbn [s_fwd s_tail s_got]; intros N;
      try (exfalso; apply N; reflexivity).
    rewrite length_app. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [lia|reflexivity].
  Qed.

  (** Physical facts of every execution, for any reader. *)
  Lemma exec_phys h : X h -> forall s t, h = s :: t ->
    spos s <= sdlv s /\ sdlv s <= length (wire A W Q' wbytes s) /\ (stail s <> [] -> sfcl s = true).
  Proof.
    induction 1 as [|s h e s' Xs IH St]; intros s0 t E; injection E as E1 E2; subst.
    - cbn. split; [lia|]. split; [lia|]. intros N. exfalso. apply N. reflexivity.
    - destruct (IH s h eq_refl) as (I1 & I2 & I3). unfold wire, carrier in *.
      destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d D1 D2|s q r c B E|s B E|s|s B E];
        cbn [s_fwd s_tail s_fclosed s_dlv s_pos] in *.
      + split; [exact I1|]. split; [rewrite flat_map_app, !length_app in *; lia|].
        intros Tn. exfalso. specialize (I3 Tn). congruence.
      + assert (T0 : stail s = []) by (destruct (stail s) eqn:T; [reflexivity|]; specialize (I3 ltac:(discriminate)); congruence).
        rewrite T0 in I2. split; [exact I1|]. split; [rewrite !length_app in *; cbn in I2; lia|]. auto.
      + unfold wire, carrier in D2. split; [lia|]. split; [exact D2|exact I3].
      + assert (La : length (avail A W Q' wbytes s) <= sdlv s - spos s) by (unfold avail; rewrite length_firstn; lia).
        split; [lia|]. split; [exact I2|exact I3].
      + auto.
      + auto.
      + auto.
  Qed.

  Lemma otr_lists h : X h -> forall s t, h = s :: t -> forall cs es,
    accepted (otr cs es h) = map cw (seq 0 (length (sfwd s))) /\
    forwarded (otr cs es h) = map cw (seq 0 (length (sfwd s))) /\
    commits (otr cs es h) = map (cd cs es) (seq 0 (length (sgot s))).
  Proof.
    induction 1 as [|s h e s' Xs IH St]; intros s0 t E cs es; injection E as E1 E2; subst.
    - split; [reflexivity|]. split; reflexivity.
    - destruct (IH s h eq_refl cs es) as (Ia & If & Ic). rewrite otr_cons.
      unfold accepted, forwarded, commits in *. rewrite !flat_map_app, Ia, If, Ic. unfold ostep.
      destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d D1 D2|s q r c B E|s B E|s|s B E];
        cbn [s_fwd s_got] in *; rewrite ?Nat.eqb_refl; cbn [flat_map acc_of fwd_of com_of app]; rewrite ?app_nil_r.
      + rewrite length_app. cbn [length]. replace (Nat.eqb (length (sfwd s) + 1) (length (sfwd s))) with false
          by (symmetry; apply Nat.eqb_neq; lia).
        cbn [flat_map acc_of fwd_of com_of app]. rewrite app_nil_r.
        replace (length (sfwd s) + 1) with (S (length (sfwd s))) by lia. rewrite seq_S, map_app. cbn.
        split; [reflexivity|]. split; reflexivity.
      + split; [reflexivity|]. split; reflexivity.
      + split; [reflexivity|]. split; reflexivity.
      + rewrite length_app. cbn [length]. replace (Nat.eqb (length (sgot s) + 1) (length (sgot s))) with false
          by (symmetry; apply Nat.eqb_neq; lia).
        cbn [flat_map acc_of fwd_of com_of app]. rewrite app_nil_r.
        replace (length (sgot s) + 1) with (S (length (sgot s))) by lia. rewrite seq_S, map_app. cbn.
        split; [reflexivity|]. split; reflexivity.
      + split; [reflexivity|]. split; reflexivity.
      + split; [reflexivity|]. split; reflexivity.
      + split; [reflexivity|]. split; reflexivity.
  Qed.

  Lemma prev_ends_ge (pre f : list W) i :
    length pre <= i -> i < length (pre ++ f) -> length (carrier wbytes pre) <= prev (ends A W wbytes (pre ++ f)) i.
  Proof.
    intros L1 L2. destruct i as [|i].
    - destruct pre; [cbn; lia|cbn in L1; lia].
    - cbn [prev]. rewrite (nth_error_nth _ _ _ (ends_nth _ _ wbytes (pre ++ f) i ltac:(lia))).
      unfold cum. rewrite firstn_app, firstn_all2 by lia. unfold carrier. rewrite flat_map_app, length_app. lia.
  Qed.

  (** Every execution's real trace is causal, for any reader and any record
      that ends no later than the consumption record. *)
  Theorem otr_causal h : X h -> forall s t, h = s :: t ->
    forall f es, (sfcl s = true -> f = []) ->
    (forall k, k < length (rf h) -> nth k es 0 <= nth k (rf h) 0) ->
    Causality (otr (ends A W wbytes (sfwd s ++ f)) es h).
  Proof.
    induction 1 as [|s h e s' Xs IH St]; intros s0 t E f es Hc D; injection E as E1 E2; subst s0 t.
    - intros c d i Ec. destruct c; discriminate.
    - rewrite otr_cons. destruct (step_fwd s e s' St) as (dl & Ef & Fz).
      assert (Lr : length (rf (s :: h)) = length (sgot s))
        by exact (runrec_length _ _ _ _ _ _ _ _ (exec_runrec _ _ _ _ _ _ _ Xs s h eq_refl)).
      apply causality_snoc.
      + rewrite Ef, <- app_assoc. apply (IH s h eq_refl).
        * intros Cl. destruct (Fz Cl) as (-> & Cl'). rewrite (Hc Cl'). reflexivity.
        * intros k Lk. rewrite recf_cons in D.
          destruct (Nat.eqb (length (sgot s')) (length (sgot s))).
          -- exact (D k Lk).
          -- assert (Lk' : k < length (rf (s :: h) ++ [spos s'])) by (rewrite length_app; lia).
             pose proof (D k Lk') as Dk. rewrite app_nth1 in Dk by exact Lk. exact Dk.
      + intros c d i Ec Hi. destruct (ostep_commit _ _ s s' c d Ec) as (-> & -> & Ng).
        destruct (step_commit s e s' St Ng) as (Ef' & Et & Lg & _).
        rewrite recf_cons in D. destruct (Nat.eqb_spec (length (sgot s')) (length (sgot s))) as [|_]; [congruence|].
        assert (Lk : length (sgot s) < length (rf (s :: h) ++ [spos s'])) by (rewrite length_app, Lr; cbn [length]; lia).
        pose proof (D _ Lk) as Dk. rewrite app_nth2 in Dk by lia. rewrite Lr, Nat.sub_diag in Dk. cbn [nth] in Dk.
        cbn [d_src cd] in Hi. apply csrc_list_spec in Hi. destruct Hi as (Li & (_ & Ov) & _).
        destruct (exec_phys _ (XStep _ _ _ _ _ _ _ _ _ _ Xs St) s' (s :: h) eq_refl) as (P1 & P2 & P3).
        assert (Lc : length (ends A W wbytes (sfwd s' ++ f)) = length (sfwd s' ++ f))
          by (unfold ends; rewrite length_map, length_seq; reflexivity).
        assert (Lt : i < length (sfwd s')).
        { destruct (Nat.ltb_spec i (length (sfwd s'))) as [Lt|Ge]; [exact Lt|exfalso].
          pose proof (prev_ends_ge (sfwd s') f i Ge ltac:(lia)) as G.
          unfold wire in P2. rewrite length_app in P2.
          destruct (stail s') eqn:Tl.
          - cbn in P2. lia.
          - specialize (P3 ltac:(discriminate)). rewrite Lc, length_app, (Hc P3) in Li. cbn [length] in Li. lia. }
        exists (cw i). split; [|reflexivity]. apply in_or_app. left.
        destruct (otr_lists _ Xs s h eq_refl (ends A W wbytes (sfwd s' ++ f)) es) as (_ & Fw & _).
        assert (Hu : In (cw i) (forwarded (otr (ends A W wbytes (sfwd s' ++ f)) es (s :: h))))
          by (rewrite Fw, <- Ef'; apply in_map, in_seq; lia).
        unfold forwarded in Hu. apply in_flat_map in Hu. destruct Hu as (x & Hx & Hu).
        destruct x; cbn in Hu; try contradiction. destruct Hu as [<-|[]]. exact Hx.
  Qed.

  (** SD19: on every execution the normalization keeps the verdict. *)
  Theorem obs_normal_iff s t es : X (s :: t) -> length es = length (sgot s) ->
    (forall k, k < length (rf (s :: t)) -> nth k es 0 <= nth k (rf (s :: t)) 0) ->
    (ProvFree P_h1 (otr (ends A W wbytes (sfwd s)) es (s :: t)) <-> ProvFree P_h1 (ctrace (ends A W wbytes (sfwd s)) es)).
  Proof.
    intros Xs Le D. destruct (otr_lists _ Xs s t eq_refl (ends A W wbytes (sfwd s)) es) as (Ac & _ & Co).
    assert (Lc : length (ends A W wbytes (sfwd s)) = length (sfwd s)) by (unfold ends; rewrite length_map, length_seq; reflexivity).
    assert (Ea : accepted (otr (ends A W wbytes (sfwd s)) es (s :: t)) = accepted (ctrace (ends A W wbytes (sfwd s)) es))
      by (rewrite Ac, ctrace_accepted, Lc; reflexivity).
    assert (Ec : commits (otr (ends A W wbytes (sfwd s)) es (s :: t)) = commits (ctrace (ends A W wbytes (sfwd s)) es))
      by (rewrite Co, ctrace_commits, Le; reflexivity).
    assert (C1 : Causality (otr (ends A W wbytes (sfwd s)) es (s :: t))).
    { pose proof (otr_causal _ Xs s t eq_refl [] es (fun _ => eq_refl) D) as H. rewrite app_nil_r in H. exact H. }
    split.
    - intros H. apply provfree_nc in H as (N & _). apply provfree_nc.
      split; [exact (nc_transfer P_h1 _ _ Ea Ec N)|apply ctrace_causal].
    - intros H. apply provfree_nc in H as (N & _). apply provfree_nc.
      split; [exact (nc_transfer P_h1 _ _ (eq_sym Ea) (eq_sym Ec) N)|exact C1].
  Qed.

  Corollary obs_normal_consumption s t : X (s :: t) ->
    (ProvFree P_h1 (otr (ends A W wbytes (sfwd s)) (rf (s :: t)) (s :: t)) <->
     ProvFree P_h1 (ctrace (ends A W wbytes (sfwd s)) (rf (s :: t)))).
  Proof.
    intros Xs. apply obs_normal_iff; [exact Xs| |intros; lia].
    exact (runrec_length _ _ _ _ _ _ _ _ (exec_runrec _ _ _ _ _ _ _ Xs s t eq_refl)).
  Qed.

  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).

  (** The real trace of an open run of a faithful, stable reader. *)
  Theorem real_trace_open s t : (forall w, P w -> wbytes w <> []) -> X (s :: t) -> s_bclosed _ _ _ s = false ->
    ProvFree P_h1 (otr (ends A W wbytes (sfwd s)) (rf (s :: t)) (s :: t)).
  Proof.
    intros Ne Xs B. apply (obs_normal_consumption s t Xs).
    exact (h1_run_provfree_open _ _ _ _ wbytes view R P mr Hf Hs s _ Ne (exec_runrec _ _ _ _ _ _ _ Xs s t eq_refl) B).
  Qed.

  Variable me : list A -> nat.
  Hypotheses (Hmf : MsgFaithful A W Q' wbytes P mr me) (Hms : MsgStable A Q' mr me).

  (** The real trace with message ends, closing reads included. *)
  Theorem real_trace_msg s t : (forall w, P w -> wbytes w <> []) -> X (s :: t) ->
    ProvFree P_h1 (otr (ends A W wbytes (sfwd s)) (recm A W Q' wbytes me (s :: t)) (s :: t)).
  Proof.
    intros Ne Xs. destruct (exec_ends _ _ _ _ wbytes view R P mr Hf Hs me Hmf Hms _ Xs s t eq_refl) as (Lm & Lf & _).
    apply obs_normal_iff; [exact Xs|exact Lm| |].
    - intros k Lk. exact (proj1 (exec_discard _ _ _ _ wbytes view R P mr Hf Hs me Hmf Hms s t Xs k ltac:(lia))).
    - exact (h1_exec_msg_provfree _ _ _ _ wbytes view R P mr Hf Hs me Hmf Hms s t Ne Xs).
  Qed.
End Obs.

(** SD-R6: the relation of [P_h1] plays no part in [ProvFree]; only the
    multiplicity, order and self-origination fields do. *)
Theorem h1_rel_irrelevant (r1 r2 : unit -> unit -> Prop) (tr : CTr) :
  ProvFree (one_to_one r1) tr <-> ProvFree (one_to_one r2) tr.
Proof. reflexivity. Qed.
