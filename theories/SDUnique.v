(** * SD29: when is the record of an execution unique?

    Open problem O14 and review SD-R11.  [SDMsg.runrec_unique] assumed a
    faithful and stable reader; [SDMsg.runrec_not_unique] showed that a
    faithful, unstable reader can have two records for one state.  That
    shows only that faithfulness alone does not suffice.  Here:

    - sufficiency: [record_unique_on]: stability *on the bytes the writers
      can produce* is enough, without faithfulness.  [record_unique_stable]
      is the special case of [accept_stable].  The proof shows that every
      recorded end is the consumption of *some* prefix of what follows
      the previous end on the final wire ([exec_det]), and stability makes
      that consumption independent of the prefix.
    - non-necessity: [stable_not_necessary]: a faithful reader that is
      not [accept_stable] (it is unstable only on a byte the writers never
      send) whose records are unique on every reachable state.  So
      [accept_stable] is sufficient, not necessary; what the proof uses is
      [StableOn] on the writers' alphabet. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompAgree CompRefine CompTrace SDExecution SDCorrespondence SDCarrier SDH1 SDMsg SDObs.
Import ListNotations.

Lemma prefix_total {X} (x1 x2 z1 z2 L : list X) :
  x1 ++ z1 = L -> x2 ++ z2 = L -> (exists z, x2 = x1 ++ z) \/ (exists z, x1 = x2 ++ z).
Proof.
  revert x2 L. induction x1 as [|a x1 IH]; intros x2 L E1 E2; [left; exists x2; reflexivity|].
  destruct x2 as [|b x2]; [right; exists (a :: x1); reflexivity|].
  subst L. cbn in E2. injection E2 as -> E2.
  destruct (IH x2 _ eq_refl E2) as [(z & ->)|(z & ->)]; [left|right]; exists z; reflexivity.
Qed.

Lemma Forall_skipn {X} (G : X -> Prop) n (l : list X) : Forall G l -> Forall G (skipn n l).
Proof.
  revert l. induction n as [|n IH]; intros l F; [exact F|]. destruct l as [|a l]; [constructor|].
  inversion F; subst. apply IH. assumption.
Qed.

Section Unique.
  Variables (A W Q' : Type) (wbytes : W -> list A) (P : W -> Prop).
  Variable mr : mreader Q' A.

  Local Abbreviation St := (st A W Q').
  Local Abbreviation Stp := (Step A W Q' wbytes P mr).
  Local Abbreviation X := (Exec A W Q' wbytes P mr).
  Local Abbreviation rf h := (recf A W Q' h).
  Local Abbreviation wr s := (wire A W Q' wbytes s).
  Local Abbreviation spos s := (s_pos A W Q' s).

  (** Stability, required only on inputs over an alphabet [G]. *)
  Definition StableOn (G : A -> Prop) : Prop :=
    forall x z q r c, Forall G (x ++ z) -> mr x = MAcc q r c -> mr (x ++ z) = MAcc q (r ++ z) c.

  Lemma wire_step s h e s' : X (s :: h) -> Stp s e s' -> exists dl, wr s' = wr s ++ dl.
  Proof.
    intros Xs St. destruct (exec_phys _ _ _ _ _ _ _ Xs s h eq_refl) as (_ & _ & T).
    destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E]; unfold wire, carrier; cbn [s_fwd s_tail].
    - assert (T0 : s_tail _ _ _ s = []) by (destruct (s_tail _ _ _ s); [reflexivity|]; specialize (T ltac:(discriminate)); congruence).
      exists (wbytes w). rewrite T0, flat_map_app. cbn. rewrite !app_nil_r. reflexivity.
    - assert (T0 : s_tail _ _ _ s = []) by (destruct (s_tail _ _ _ s); [reflexivity|]; specialize (T ltac:(discriminate)); congruence).
      exists (firstn k (wbytes w)). rewrite T0, app_nil_r. reflexivity.
    - exists []. rewrite app_nil_r. reflexivity.
    - exists []. rewrite app_nil_r. reflexivity.
    - exists []. rewrite app_nil_r. reflexivity.
    - exists []. rewrite app_nil_r. reflexivity.
    - exists []. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma exec_alphabet (G : A -> Prop) : (forall w, P w -> Forall G (wbytes w)) ->
    forall h, X h -> forall s t, h = s :: t -> Forall G (wr s).
  Proof.
    intros Hw h Xs. induction Xs as [|s h e s' Xs IH St]; intros s0 t E; injection E as E1 E2; subst s0 t.
    - constructor.
    - specialize (IH s h eq_refl). pose proof (exec_phys _ _ _ _ _ _ _ Xs s h eq_refl) as (_ & _ & T).
      unfold wire, carrier in *.
      destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E]; cbn [s_fwd s_tail] in *; try exact IH.
      + apply Forall_app in IH as [I1 I2]. rewrite flat_map_app. apply Forall_app. split; [apply Forall_app; split; [exact I1|]|exact I2].
        cbn. rewrite app_nil_r. exact (Hw w Pw).
      + apply Forall_app in IH as [I1 _]. apply Forall_app. split; [exact I1|].
        pose proof (Hw w Pw) as F. rewrite <- (firstn_skipn k (wbytes w)) in F. apply Forall_app in F as [F _]. exact F.
  Qed.

  Lemma rec_le_pos h : X h -> forall s t, h = s :: t -> forall k, k < length (rf h) -> nth k (rf h) 0 <= spos s.
  Proof.
    induction 1 as [|s h e s' Xs IH St]; intros s0 t E; injection E as E1 E2; subst s0 t.
    - intros k L. cbn in L. lia.
    - specialize (IH s h eq_refl). rewrite recf_cons.
      destruct St as [s w Pw Fc|s w k0 Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
        cbn [s_got s_pos] in *; rewrite ?Nat.eqb_refl; try exact IH.
      destruct (Nat.eqb_spec (length (s_got _ _ _ s ++ [q])) (length (s_got _ _ _ s))) as [Eq|_];
        [rewrite length_app in Eq; cbn in Eq; lia|].
      intros k L. rewrite length_app in L. cbn [length] in L.
      destruct (Nat.eq_dec k (length (rf (s :: h)))) as [->|N].
      + rewrite app_nth2, Nat.sub_diag by lia. reflexivity.
      + rewrite app_nth1 by lia. pose proof (IH k ltac:(lia)). lia.
  Qed.

  Lemma prev_le_pos s t k : X (s :: t) -> k <= length (rf (s :: t)) -> prev (rf (s :: t)) k <= spos s.
  Proof.
    intros Xs L. destruct k as [|k]; [cbn; lia|]. cbn [prev]. apply (rec_le_pos _ Xs s t eq_refl). lia.
  Qed.

  (** The end recorded after [p] is [p] plus the consumption of some prefix
      of what follows [p]. *)
  Definition Witness (L : list A) (p e : nat) : Prop :=
    exists x z q r c, x ++ z = skipn p L /\ mr x = MAcc q r c /\ e = p + (length x - length r).

  Lemma witness_ext L dl p e : p <= length L -> Witness L p e -> Witness (L ++ dl) p e.
  Proof.
    intros Lp (x & z & q & r & c & Ex & Em & Ee). exists x, (z ++ dl), q, r, c. split; [|auto].
    rewrite app_assoc, Ex, skipn_app. replace (p - length L) with 0 by lia. reflexivity.
  Qed.

  Lemma exec_det h : X h -> forall s t, h = s :: t ->
    forall k, k < length (rf h) -> Witness (wr s) (prev (rf h) k) (nth k (rf h) 0).
  Proof.
    induction 1 as [|s h e s' Xs IH St]; intros s0 t E; injection E as E1 E2; subst s0 t.
    - intros k L. cbn in L. lia.
    - specialize (IH s h eq_refl).
      destruct (wire_step s h e s' Xs St) as (dl & Ew).
      pose proof (exec_phys _ _ _ _ _ _ _ Xs s h eq_refl) as (Ph1 & Ph2 & _).
      assert (Old : forall k, k < length (rf (s :: h)) -> Witness (wr s') (prev (rf (s :: h)) k) (nth k (rf (s :: h)) 0)).
      { intros k L. rewrite Ew. apply witness_ext; [|exact (IH k L)].
        pose proof (prev_le_pos s h k Xs ltac:(lia)). lia. }
      rewrite recf_cons. pose proof St as St'.
      destruct St' as [s w Pw Fc|s w k0 Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
        cbn [s_got s_pos] in *; rewrite ?Nat.eqb_refl; try exact Old.
      destruct (Nat.eqb_spec (length (s_got _ _ _ s ++ [q])) (length (s_got _ _ _ s))) as [Eq|_];
        [rewrite length_app in Eq; cbn in Eq; lia|].
      intros k L. rewrite length_app in L. cbn [length] in L.
      destruct (Nat.eq_dec k (length (rf (s :: h)))) as [->|N].
      + rewrite app_nth2, Nat.sub_diag by lia. cbn [nth].
        assert (Pv : prev (rf (s :: h) ++ [s_pos _ _ _ s + (length (avail _ _ _ wbytes s) - length r)]) (length (rf (s :: h))) = spos s).
        { rewrite <- (runrec_last _ _ _ _ _ _ s _ (exec_runrec _ _ _ _ _ _ _ Xs s h eq_refl)).
          destruct (length (rf (s :: h))) as [|n] eqn:Ln; [reflexivity|]. cbn [prev]. rewrite app_nth1 by lia. reflexivity. }
        rewrite Pv. unfold wire in *. cbn [s_fwd s_tail].
        exists (avail _ _ _ wbytes s), (skipn (s_dlv _ _ _ s - spos s) (skipn (spos s) (wire _ _ _ wbytes s))), q, r, c.
        split; [unfold avail; apply firstn_skipn|]. split; [exact E|reflexivity].
      + assert (Lk : k < length (rf (s :: h))) by lia.
        assert (Pv : prev (rf (s :: h) ++ [s_pos _ _ _ s + (length (avail _ _ _ wbytes s) - length r)]) k = prev (rf (s :: h)) k).
        { destruct k as [|k]; [reflexivity|]. cbn [prev]. apply app_nth1. lia. }
        rewrite Pv, app_nth1 by exact Lk. exact (Old k Lk).
  Qed.

  (** O14, sufficiency: stability on the writers' alphabet is enough. *)
  Theorem record_unique_on (G : A -> Prop) :
    (forall w, P w -> Forall G (wbytes w)) -> StableOn G ->
    forall s h1 h2, X (s :: h1) -> X (s :: h2) -> rf (s :: h1) = rf (s :: h2).
  Proof.
    intros Hw Hst s h1 h2 X1 X2.
    pose proof (runrec_length _ _ _ _ _ _ s _ (exec_runrec _ _ _ _ _ _ _ X1 s h1 eq_refl)) as L1.
    pose proof (runrec_length _ _ _ _ _ _ s _ (exec_runrec _ _ _ _ _ _ _ X2 s h2 eq_refl)) as L2.
    pose proof (exec_alphabet G Hw _ X1 s h1 eq_refl) as FG.
    assert (Eqk : forall k, k < length (rf (s :: h1)) -> nth k (rf (s :: h1)) 0 = nth k (rf (s :: h2)) 0).
    { induction k as [|k IH]; intros Lk;
        [assert (Pv : prev (rf (s :: h1)) 0 = prev (rf (s :: h2)) 0) by reflexivity
        |assert (Pv : prev (rf (s :: h1)) (S k) = prev (rf (s :: h2)) (S k)) by (cbn [prev]; apply IH; lia)].
      all: assert (Lk2 : _ < length (rf (s :: h2))) by (rewrite L2, <- L1; exact Lk).
      all: destruct (exec_det _ X1 s h1 eq_refl _ Lk) as (x1 & z1 & q1 & r1 & c1 & Ex1 & Em1 & Ee1);
        destruct (exec_det _ X2 s h2 eq_refl _ Lk2) as (x2 & z2 & q2 & r2 & c2 & Ex2 & Em2 & Ee2);
        rewrite <- Pv in Ex2, Ee2; rewrite Ee1, Ee2;
        assert (F1 : Forall G (x1 ++ z1)) by (rewrite Ex1; apply Forall_skipn; exact FG);
        assert (F2 : Forall G (x2 ++ z2)) by (rewrite Ex2; apply Forall_skipn; exact FG);
        destruct (prefix_total x1 x2 z1 z2 _ Ex1 Ex2) as [(z & Hz)|(z & Hz)];
        [subst x2; apply Forall_app in F2 as [F _];
         pose proof (Hst x1 z q1 r1 c1 F Em1) as M; rewrite Em2 in M; injection M as _ Er _;
         apply (f_equal (@length A)) in Er; rewrite !length_app in *; lia
        |subst x1; apply Forall_app in F1 as [F _];
         pose proof (Hst x2 z q2 r2 c2 F Em2) as M; rewrite Em1 in M; injection M as _ Er _;
         apply (f_equal (@length A)) in Er; rewrite !length_app in *; lia]. }
    apply (nth_ext _ _ 0 0); [congruence|exact Eqk].
  Qed.

  Corollary record_unique_stable : accept_stable mr ->
    forall s h1 h2, X (s :: h1) -> X (s :: h2) -> rf (s :: h1) = rf (s :: h2).
  Proof.
    intros Hs. apply (record_unique_on (fun _ => True)).
    - intros w _. apply Forall_forall. intros; exact I.
    - intros x z q r c _ E. exact (Hs x z q r c E).
  Qed.
End Unique.

(** ** Stability is not necessary *)
Section NotNecessary.
  Local Abbreviation BV := (list nat).
  Definition P1 (w : BV) : Prop := w = [1].

  (** Takes one byte [1] as a request; on any other first byte it takes a
      request and swallows everything -- a decision more bytes would change. *)
  Definition mr1 : mreader unit nat :=
    fun x => match x with [] => MMore | 1 :: rest => MAcc tt rest false | _ :: _ => MAcc tt [] false end.

  Lemma mr1_faithful : faithful_tr idb (fun _ => tt) (fun _ _ => True) P1 mr1.
  Proof.
    split; [intros q r c E; discriminate E|].
    intros w y q r c Pw E. unfold P1, idb in *. subst w. cbn in E. injection E as <- <- <-.
    split; [exact I|left; reflexivity].
  Qed.

  Lemma mr1_not_stable : ~ accept_stable mr1.
  Proof. intros H. specialize (H [2] [3] tt [] false eq_refl). discriminate H. Qed.

  Lemma mr1_stable_on : StableOn nat unit mr1 (fun b => b = 1).
  Proof.
    intros x z q r c F E. destruct x as [|a x]; [discriminate E|].
    inversion F as [|b l Ha _]; subst. cbn in E |- *. injection E as <- <- <-. reflexivity.
  Qed.

  (** O14, necessity: a faithful reader, not stable, with unique records. *)
  Theorem stable_not_necessary :
    faithful_tr idb (fun _ => tt) (fun _ _ => True) P1 mr1 /\ ~ accept_stable mr1 /\
    forall s h1 h2, Exec nat BV unit idb P1 mr1 (s :: h1) -> Exec nat BV unit idb P1 mr1 (s :: h2) ->
      recf _ _ _ (s :: h1) = recf _ _ _ (s :: h2).
  Proof.
    split; [exact mr1_faithful|]. split; [exact mr1_not_stable|].
    apply (record_unique_on nat BV unit idb P1 mr1 (fun b => b = 1)); [|exact mr1_stable_on].
    intros w Pw. unfold P1, idb in *. subst w. repeat constructor.
  Qed.
End NotNecessary.
