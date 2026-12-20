(** * INV81–INV89, ES197: the termination invariant and processing evidence

    INV-IX on [ESMuxTerm].

    INV81 [TInv]: the core satisfies [INVMux.MInv]; every recorded reset
    reason belongs to a reset stream; every GOAWAY record names an
    existing slot and a generation no later than its current one, and on
    the current generation the connection is draining with a bound no
    higher than the record; a draining connection has a record for its
    current generation; every stream above a record's bound on that
    connection is terminal; records on one connection never rise
    ([GMono]).  [tinv]: it is an invariant (INV89), [tinv_run]: along any
    finite execution.

    INV82–INV84 [rst_owned], [rst_isolated]: a reset, local or remote,
    keeps every stream key and owner, records its reason, and changes no
    other stream's state nor any other submission's state.  INV85
    [gaway_mono]: the GOAWAY bounds of one connection never rise.  INV86
    [goaway_owned]: GOAWAY keeps stream keys and owners.  INV87
    [done_stays]: a completed request stays completed.  INV88
    [ESMuxTerm.late_no_delivery].

    ES197: processing evidence, kept apart from the execution state.
    [evid]: [EDone] when the final response was observed; [EUnproc] when
    the request was never sent, or its stream is above a GOAWAY bound of
    its connection, or the server reset it with REFUSED_STREAM;
    [EPossible] otherwise -- a reset stream is [EPossible] unless one of
    those protocol signals says otherwise.  [evid_state]: how evidence
    relates to the lifecycle.  What the server really did is a separate
    predicate [P] on stream keys; [Honest P s] is the protocol-compliance
    contract: a completed stream was processed, nothing above a GOAWAY
    bound or refused was, and only sent streams were.  Under it
    [evid_done_sound] and [evid_unproc_sound]; and [evid_possible_open]:
    for an [EPossible] request both answers are consistent with the
    contract, so nothing more can be concluded. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm.
Import ListNotations.

Inductive evd := ENone | EUnproc | EPossible | EDone.

Lemma lrun_rst o es o' : LRun o es o' -> es <> [] -> Forall (fun f => f = EAct ARst) es -> o' = Some SRst.
Proof.
  induction 1 as [o|es o L IH|st a y es o Y L IH]; intros Ne F.
  - contradiction (Ne eq_refl).
  - inversion F as [|? ? Hf _]. discriminate.
  - inversion F as [|? ? Hf Fs]; subst. injection Hf as ->.
    assert (y = SRst) by (destruct st; cbn in Y; congruence). subst y.
    destruct es as [|f es]; [inversion L; reflexivity|].
    exfalso. inversion L as [| |st' a' y' es' o'' Y' L']; subst.
    inversion Fs as [|? ? Hf' _]; subst. injection Hf' as ->. cbn in Y'. discriminate.
Qed.

Lemma lrun_nil o o' : LRun o [] o' -> o' = o.
Proof. intros L. inversion L. reflexivity. Qed.

Lemma lrun_from_none es o' : LRun None es o' -> Forall (fun f => f = EAct ARst) es -> o' = None.
Proof.
  intros L F. inversion L as [o|es0 o L0|]; subst; [reflexivity|]. inversion F as [|? ? Hf _]. discriminate.
Qed.

Lemma fx_at_some x fx f : In (x, f) fx -> exists f', fx_at x fx = Some f' /\ In (x, f') fx.
Proof.
  induction fx as [|(y, g) fx IH]; cbn; intros H; [contradiction|].
  destruct (keyeq y x) eqn:E.
  - apply keyeq_iff in E. subst. exists g. auto.
  - destruct H as [H|H]; [injection H as -> ->; rewrite keyeq_refl in E; discriminate|].
    destruct (IH H) as (f' & A & B). exists f'. auto.
Qed.

Lemma fx_at_in x fx f : fx_at x fx = Some f -> In (x, f) fx.
Proof.
  induction fx as [|(y, g) fx IH]; cbn; intros H; [discriminate|].
  destruct (keyeq y x) eqn:E; [apply keyeq_iff in E; subst; injection H as ->; left; reflexivity|right; exact (IH H)].
Qed.

Lemma find_app' {A} (f : A -> bool) l1 l2 : find f (l1 ++ l2) = match find f l1 with Some a => Some a | None => find f l2 end.
Proof. induction l1 as [|a l1 IH]; cbn; [reflexivity|]. destruct (f a); [reflexivity|exact IH]. Qed.

Lemma find_none' {A} (f : A -> bool) l : (forall a, In a l -> f a = false) -> find f l = None.
Proof. induction l as [|a l IH]; cbn; intros H; [reflexivity|]. rewrite (H a (or_introl eq_refl)). apply IH. auto. Qed.

Section Inv.
Context {Q R : Type}.
Variable lim : nat.

Abbreviation tstep := (@tstep Q R lim).
Abbreviation mstep := (@mstep Q R lim).
Abbreviation run := (@run Q R lim).

(** All effects of a run of resets and closes are resets. *)
Definition rst_ev (e : mev Q R) : bool := match e with MReset _ _ | MClose _ => true | _ => false end.

Lemma rst_labels (c : mst Q) es c' ls : run c es = Some (c', ls) -> forallb rst_ev es = true ->
  Forall (fun l => Forall (fun xf => snd xf = EAct ARst) (lfx l)) ls.
Proof.
  revert c ls. induction es as [|e es IH]; cbn -[mstep]; intros c ls H F.
  - injection H as _ <-. constructor.
  - apply andb_true_iff in F as (Fe & Fs).
    destruct (mstep c e) as [(c1, l)|] eqn:E; [|discriminate].
    destruct (run c1 es) as [(c2, ls')|] eqn:G; [|discriminate]. injection H as <- <-.
    constructor; [|exact (IH c1 ls' G Fs)].
    destruct e; cbn in Fe; try discriminate; cbn -[local] in E.
    + apply local_shape in E as (? & ? & ? & _ & _ & _ & _ & _ & ->). repeat constructor.
    + destruct (nth_error (mslots c) k) as [sl|]; [|discriminate]. destruct (slive sl); [|discriminate].
      injection E as _ <-. cbn. apply Forall_forall. intros xf Hx. apply in_map_iff in Hx as (y & <- & _). reflexivity.
Qed.

Lemma proj_rst x (ls : list (lbl Q R)) : Forall (fun l => Forall (fun xf => snd xf = EAct ARst) (lfx l)) ls ->
  Forall (fun f => f = EAct ARst) (proj x ls).
Proof.
  induction 1 as [|l ls Hl _ IH]; [constructor|]. unfold proj. cbn. fold (proj x ls).
  destruct (fx_at x (lfx l)) as [f|] eqn:E; cbn; [|exact IH].
  constructor; [|exact IH]. apply fx_at_in in E. rewrite Forall_forall in Hl. exact (Hl _ E).
Qed.

Lemma proj_in x (ls : list (lbl Q R)) l f : In l ls -> In (x, f) (lfx l) -> proj x ls <> [].
Proof.
  induction ls as [|l0 ls IH]; cbn; intros Hl Hx; [contradiction|]. unfold proj. cbn. fold (proj x ls).
  destruct Hl as [<-|Hl].
  - destruct (fx_at_some x (lfx l0) f Hx) as (f' & -> & _). discriminate.
  - destruct (fx_at x (lfx l0)); [discriminate|exact (IH Hl Hx)].
Qed.

(** A reset-only run: stream states only move to reset, and every key it
    names ends reset. *)
Lemma rst_run (c : mst Q) es c' ls x : MInv lim c -> run c es = Some (c', ls) -> forallb rst_ev es = true ->
  (sstat c x = None -> sstat c' x = None) /\
  (forall st, sstat c x = Some st -> sstat c' x = Some st \/ (terminal st = false /\ sstat c' x = Some SRst)) /\
  (forall l f, In l ls -> In (x, f) (lfx l) -> sstat c' x = Some SRst).
Proof.
  intros I H F. pose proof (run_local lim c es c' ls x I H) as L. pose proof (proj_rst x ls (rst_labels c es c' ls H F)) as P.
  split; [intros N; rewrite N in L; exact (lrun_from_none _ _ L P)|]. split.
  - intros st S. rewrite S in L. destruct (proj x ls) as [|f fs] eqn:E.
    + left. exact (lrun_nil _ _ L).
    + right. split; [|exact (lrun_rst _ _ _ L ltac:(discriminate) P)].
      inversion L as [| |st' a y es' o Y _]; subst. exact (lstep_live _ _ _ Y).
  - intros l f Hl Hx. destruct (proj x ls) as [|f0 fs] eqn:E; [exact (False_ind _ (proj_in x ls l f Hl Hx E))|].
    rewrite <- E in L, P. exact (lrun_rst _ _ _ L ltac:(rewrite E; discriminate) P).
Qed.

Lemma reasons_in r (ls : list (lbl Q R)) x r' : In (x, r') (reasons r ls) -> r' = r /\ exists l f, In l ls /\ In (x, f) (lfx l).
Proof.
  unfold reasons. intros H. apply in_flat_map in H as (l & Hl & Hx). apply in_map_iff in Hx as ((y, f) & E & Hy).
  injection E as -> ->. split; [reflexivity|]. exists l, f. auto.
Qed.

Lemma find_str_in (c : mst Q) t : MInv lim c -> In t (mstr c) -> find_str (mstr c) (skey t) = Some t.
Proof.
  intros I Ht. unfold find_str. destruct (find (fun u => keyeq (skey u) (skey t)) (mstr c)) as [u|] eqn:F.
  - apply find_some in F as (Hu & E). apply keyeq_iff in E. f_equal. exact (key_unique lim c u t I Hu Ht E).
  - pose proof (find_none _ _ F t Ht) as N. cbn beta in N. rewrite keyeq_refl in N. discriminate.
Qed.

Lemma sstat_in (c : mst Q) t : MInv lim c -> In t (mstr c) -> sstat c (skey t) = Some (sstate t).
Proof. intros I Ht. unfold sstat. rewrite (find_str_in c t I Ht). reflexivity. Qed.

Lemma mstep_slots (c : mst Q) e c' l : mstep c e = Some (c', l) ->
  length (mslots c') = length (mslots c) /\
  forall k sl, nth_error (mslots c) k = Some sl -> exists sl', nth_error (mslots c') k = Some sl' /\
    ((e = MOpen k /\ sgen sl' = S (sgen sl)) \/ ((forall k0, e = MOpen k0 -> k0 <> k) /\ sgen sl' = sgen sl)).
Proof.
  intros H. destruct e as [c0 q|k0|g k0|k0 sid|k0 sid r fin|k0 sid|k0]; cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H.
  - injection H as <- _. split; [reflexivity|]. intros k sl E. exists sl. split; [exact E|right; split; [intros ? Ex; discriminate|reflexivity]].
  - destruct (nth_error (mslots c) k0) as [sl0|] eqn:S0; [|discriminate]. destruct (slive sl0); [discriminate|].
    injection H as <- _. cbn. split; [apply set_nth_length|]. intros k sl E.
    destruct (Nat.eq_dec k0 k) as [<-|Ne].
    + rewrite S0 in E. injection E as <-. eexists; split; [exact (set_nth_eq _ _ _ _ S0)|]. left. auto.
    + rewrite set_nth_neq by exact Ne. exists sl. split; [exact E|right; split; [|reflexivity]].
      intros k1 Ex. injection Ex as <-. exact Ne.
  - destruct (nth_error (mslots c) k0) as [sl0|] eqn:S0; [|discriminate]. destruct (_ && _); [|discriminate].
    injection H as <- _. cbn. split; [apply set_nth_length|]. intros k sl E.
    destruct (Nat.eq_dec k0 k) as [<-|Ne].
    + rewrite S0 in E. injection E as <-. eexists; split; [exact (set_nth_eq _ _ _ _ S0)|].
      right. split; [intros ? Ex; discriminate|reflexivity].
    + rewrite set_nth_neq by exact Ne. exists sl. split; [exact E|right; split; [intros ? Ex; discriminate|reflexivity]].
  - apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & -> & _). split; [reflexivity|]. intros k sl E. exists sl.
    split; [exact E|right; split; [intros ? Ex; discriminate|reflexivity]].
  - apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & -> & _). split; [reflexivity|]. intros k sl E. exists sl.
    split; [exact E|right; split; [intros ? Ex; discriminate|reflexivity]].
  - apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & -> & _). split; [reflexivity|]. intros k sl E. exists sl.
    split; [exact E|right; split; [intros ? Ex; discriminate|reflexivity]].
  - destruct (nth_error (mslots c) k0) as [sl0|] eqn:S0; [|discriminate]. destruct (slive sl0); [|discriminate].
    injection H as <- _. cbn. split; [apply set_nth_length|]. intros k sl E.
    destruct (Nat.eq_dec k0 k) as [<-|Ne].
    + rewrite S0 in E. injection E as <-. eexists; split; [exact (set_nth_eq _ _ _ _ S0)|].
      right. split; [intros ? Ex; discriminate|reflexivity].
    + rewrite set_nth_neq by exact Ne. exists sl. split; [exact E|right; split; [intros ? Ex; discriminate|reflexivity]].
Qed.

Lemma slot_back (c c' : mst Q) k sl' : length (mslots c') = length (mslots c) -> nth_error (mslots c') k = Some sl' ->
  exists sl, nth_error (mslots c) k = Some sl.
Proof.
  intros L E. destruct (nth_error (mslots c) k) as [sl|] eqn:F; [exists sl; reflexivity|].
  apply nth_error_None in F. assert (k < length (mslots c')) by (apply nth_error_Some; congruence). lia.
Qed.

(** A created stream comes from a start. *)
Lemma created (c : mst Q) e c' l x st : MInv lim c -> mstep c e = Some (c', l) -> sstat c x = None -> sstat c' x = Some st ->
  exists g k sl, e = MStart g k /\ nth_error (mslots c) k = Some sl /\ kslot x = k /\ kgen x = sgen sl.
Proof.
  intros I H N S. destruct (step_local lim c e c' l x I H) as (Ok & Eq). rewrite N in Ok, Eq. rewrite S in Eq.
  destruct (fx_at x (lfx l)) as [[|a]|] eqn:F; cbn in Eq; try discriminate.
  apply fx_at_in in F. destruct e as [c0 q|k0|g k0|k0 sid|k0 sid r fin|k0 sid|k0].
  - cbn in H. injection H as _ <-. destruct F.
  - cbn -[set_nth] in H. destruct (nth_error (mslots c) k0); [|discriminate]. destruct (slive s); [discriminate|].
    injection H as _ <-. destruct F.
  - destruct (start_fresh lim c g k0 c' l I H) as (sl & Sl & _ & _ & _ & _ & _ & _ & El).
    rewrite El in F. destruct F as [F|[]]. injection F as <-. exists g, k0, sl. auto.
  - cbn -[local] in H. apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & _ & ->). destruct F as [F|[]]. discriminate.
  - cbn -[local] in H. apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & _ & ->). destruct F as [F|[]]. discriminate.
  - cbn -[local] in H. apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & _ & ->). destruct F as [F|[]]. discriminate.
  - cbn -[set_nth] in H. destruct (nth_error (mslots c) k0); [|discriminate]. destruct (slive s); [|discriminate].
    injection H as _ <-. cbn in F. apply in_map_iff in F as (y & E & _). discriminate.
Qed.

(** ** INV81: the termination invariant *)

Definition GMono (gw : list key) : Prop :=
  forall i j e1 e2, i < j -> nth_error gw i = Some e1 -> nth_error gw j = Some e2 ->
    kslot e1 = kslot e2 -> kgen e1 = kgen e2 -> ksid e2 <= ksid e1.

Record TInv (s : tst Q) : Prop := {
  ti_core : MInv lim (core s);
  ti_len : length (cinf s) = length (mslots (core s));
  ti_why : forall x r, In (x, r) (why s) -> sstat (core s) x = Some SRst;
  ti_gw : forall e, In e (gaways s) -> exists sl, nth_error (mslots (core s)) (kslot e) = Some sl /\
      kgen e <= sgen sl /\ (kgen e = sgen sl -> exists L', drain_of s (kslot e) = Some L' /\ L' <= ksid e);
  ti_drain : forall k L, drain_of s k = Some L -> exists sl, nth_error (mslots (core s)) k = Some sl /\
      In (k, sgen sl, L) (gaways s);
  ti_excl : forall e x st, In e (gaways s) -> kslot x = kslot e -> kgen x = kgen e -> ksid e < ksid x ->
      sstat (core s) x = Some st -> terminal st = true;
  ti_mono : GMono (gaways s) }.

Lemma drain_init (s : tst Q) k : (forall ci, In ci (cinf s) -> cdrain ci = None) -> drain_of s k = None.
Proof.
  intros H. unfold drain_of. destruct (nth_error (cinf s) k) as [ci|] eqn:E; [|reflexivity].
  apply H. exact (nth_error_In _ _ E).
Qed.

Theorem tinv_init (s : tst Q) : TInit s -> TInv s.
Proof.
  intros (Hc & Hl & Hd & Hw & Hg). split.
  - exact (minv_init lim _ Hc).
  - exact Hl.
  - rewrite Hw. intros ? ? [].
  - rewrite Hg. intros ? [].
  - intros k L D. rewrite (drain_init s k Hd) in D. discriminate.
  - rewrite Hg. intros ? ? ? [].
  - rewrite Hg. intros i j e1 e2 _ E. destruct i; discriminate.
Qed.

Lemma nth_snoc_cases {A} (l : list A) x j e : nth_error (l ++ [x]) j = Some e ->
  (j < length l /\ nth_error l j = Some e) \/ (j = length l /\ e = x).
Proof.
  intros H. destruct (Nat.lt_ge_cases j (length l)) as [Lt|Ge].
  - left. rewrite nth_error_app1 in H by exact Lt. auto.
  - right. rewrite nth_error_app2 in H by exact Ge. destruct (j - length l) eqn:E; cbn in H.
    + injection H as <-. split; [lia|reflexivity].
    + destruct n; discriminate.
Qed.

Lemma drain_set_nth (s : tst Q) k ci k' : drain_of (mkT (core s) (set_nth k ci (cinf s)) (why s) (gaways s)) k' =
  if Nat.eqb k k' then match nth_error (cinf s) k with Some _ => cdrain ci | None => None end else drain_of s k'.
Proof.
  unfold drain_of. cbn. destruct (Nat.eqb k k') eqn:E.
  - apply Nat.eqb_eq in E. subst. destruct (nth_error (cinf s) k') as [c0|] eqn:F.
    + rewrite (set_nth_eq _ _ _ _ F). reflexivity.
    + destruct (nth_error (set_nth k' ci (cinf s)) k') eqn:G; [|reflexivity].
      exfalso. apply nth_error_None in F. assert (k' < length (set_nth k' ci (cinf s))) by (apply nth_error_Some; congruence).
      rewrite set_nth_length in H. lia.
  - apply Nat.eqb_neq in E. rewrite set_nth_neq by exact E. reflexivity.
Qed.

(** ** INV89: preservation *)

Lemma tinv_core_step (s : tst Q) e0 s' l : TInv s -> tstep s (TCore e0) = Some (s', l) -> TInv s'.
Proof.
  intros I H. cbn -[mstep] in H.
  destruct (core_ok e0 && start_ok s e0) eqn:Ok; [|discriminate].
  destruct (mstep (core s) e0) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _.
  apply andb_true_iff in Ok as (Ok & So).
  set (cs' := match e0 with MOpen k => set_nth k (mkC None 0) (cinf s) | _ => cinf s end).
  assert (Ic : MInv lim c') by exact (minv_step lim _ _ _ _ (ti_core _ I) M).
  destruct (mstep_slots _ _ _ _ M) as (Ls & Sl).
  assert (Term : forall x st, sstat (core s) x = Some st -> terminal st = true -> sstat c' x = Some st).
  { intros x st S T. exact (proj2 (no_revival lim (core s) [e0] c' [l0] x st (ti_core _ I) (run_one lim _ _ _ _ M) S T)). }
  (* drain of the new state *)
  assert (Dr : forall k, drain_of (mkT c' cs' (why s) (gaways s)) k =
            match e0 with MOpen k0 => if Nat.eqb k0 k then None else drain_of s k | _ => drain_of s k end).
  { intros k. unfold cs'. destruct e0; try reflexivity.
    replace (drain_of (mkT c' (set_nth k0 (mkC None 0) (cinf s)) (why s) (gaways s)) k)
      with (drain_of (mkT (core s) (set_nth k0 (mkC None 0) (cinf s)) (why s) (gaways s)) k) by reflexivity.
    rewrite drain_set_nth. destruct (Nat.eqb k0 k); [|reflexivity]. destruct (nth_error (cinf s) k0); reflexivity. }
  split; cbn [core cinf why gaways].
  - exact Ic.
  - unfold cs'. rewrite Ls, <- (ti_len _ I). destruct e0; try reflexivity. apply set_nth_length.
  - intros x r Hx. apply (Term x SRst (ti_why _ I x r Hx) eq_refl).
  - intros e He. destruct (ti_gw _ I e He) as (sl & S & Le & Cur).
    destruct (Sl _ _ S) as (sl' & S' & [(Eo & G)|(No & G)]).
    + exists sl'. split; [exact S'|]. rewrite G. split; [lia|]. intros Eg. lia.
    + exists sl'. rewrite G. split; [exact S'|]. split; [exact Le|]. intros Eg.
      destruct (Cur Eg) as (L' & D & DL). exists L'. split; [|exact DL]. rewrite Dr.
      destruct e0; try exact D. destruct (Nat.eqb k (kslot e)) eqn:Ek; [|exact D].
      apply Nat.eqb_eq in Ek. exfalso. exact (No k eq_refl Ek).
  - intros k L D. rewrite Dr in D.
    assert (D0 : drain_of s k = Some L /\ forall k0, e0 = MOpen k0 -> k0 <> k).
    { destruct e0; try (split; [exact D|intros ? E; discriminate]).
      destruct (Nat.eqb k0 k) eqn:Ek; [discriminate|]. apply Nat.eqb_neq in Ek.
      split; [exact D|intros k1 E; injection E as <-; exact Ek]. }
    destruct D0 as (D0 & Nk). destruct (ti_drain _ I k L D0) as (sl & S & Hin).
    destruct (Sl _ _ S) as (sl' & S' & [(Eo & G)|(No & G)]); [|exists sl'; rewrite G; auto].
    exfalso. exact (Nk k Eo eq_refl).
  - intros e x st He Ek Eg Lt S'.
    destruct (sstat (core s) x) as [st0|] eqn:S0.
    + pose proof (ti_excl _ I e x st0 He Ek Eg Lt S0) as T. rewrite (Term x st0 S0 T) in S'. injection S' as <-. exact T.
    + destruct (created _ _ _ _ _ _ (ti_core _ I) M S0 S') as (g & k & sl & -> & Sk & Kx & Gx).
      exfalso. destruct (ti_gw _ I e He) as (sl0 & S1 & _ & Cur).
      rewrite <- Ek, Kx, Sk in S1. injection S1 as <-. destruct (Cur ltac:(congruence)) as (L' & D & _).
      assert (Ke : kslot e = k) by congruence. rewrite Ke in D. unfold start_ok in So. rewrite D in So. discriminate.
  - exact (ti_mono _ I).
Qed.

Lemma tinv_rst_step s (te : tev Q R) k sid r s' l :
  TInv s -> (te = TRstLocal k sid /\ r = RLocal) \/ (exists rf, te = TRstRemote k sid rf /\ r = RRemote rf) \/
            (te = TDrop k /\ r = RConn) ->
  tstep s te = Some (s', l) -> TInv s'.
Proof.
  intros I Hte H.
  assert (Hm : exists e0 c' l0, rst_ev e0 = true /\ mstep (core s) e0 = Some (c', l0) /\
             s' = mkT c' (cinf s) (why s ++ reasons r [l0]) (gaways s) /\ (forall k0, e0 <> MOpen k0)).
  { destruct Hte as [(-> & ->)|[(rf & -> & ->)|(-> & ->)]]; cbn -[mstep] in H.
    - destruct (mstep (core s) (MReset k sid)) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _.
      exists (MReset k sid), c', l0. repeat split; [exact M|discriminate].
    - destruct (mstep (core s) (MReset k sid)) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _.
      exists (MReset k sid), c', l0. repeat split; [exact M|discriminate].
    - destruct (mstep (core s) (MClose k)) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _.
      exists (MClose k), c', l0. repeat split; [exact M|discriminate]. }
  destruct Hm as (e0 & c' & l0 & Re & M & -> & No).
  assert (Rr : run (core s) [e0] = Some (c', [l0])) by exact (run_one lim _ _ _ _ M).
  assert (Fr : forallb rst_ev [e0] = true) by (cbn; rewrite Re; reflexivity).
  pose proof (fun x => rst_run (core s) [e0] c' [l0] x (ti_core _ I) Rr Fr) as RR.
  destruct (mstep_slots _ _ _ _ M) as (Ls & Sl).
  split; cbn [core cinf why gaways].
  - exact (minv_step lim _ _ _ _ (ti_core _ I) M).
  - rewrite Ls. exact (ti_len _ I).
  - intros x r' Hx. apply in_app_or in Hx as [Hx|Hx].
    + destruct (proj1 (proj2 (RR x)) SRst (ti_why _ I x r' Hx)) as [E|(T & _)]; [exact E|discriminate].
    + apply reasons_in in Hx as (_ & l1 & f & Hl & Hf). exact (proj2 (proj2 (RR x)) l1 f Hl Hf).
  - intros e He. destruct (ti_gw _ I e He) as (sl & S & Le & Cur).
    destruct (Sl _ _ S) as (sl' & S' & [(Eo & G)|(_ & G)]); [exfalso; exact (No _ Eo)|].
    exists sl'. rewrite G. split; [exact S'|]. split; [exact Le|]. exact Cur.
  - intros k0 L D. destruct (ti_drain _ I k0 L D) as (sl & S & Hin).
    destruct (Sl _ _ S) as (sl' & S' & [(Eo & G)|(_ & G)]); [exfalso; exact (No _ Eo)|].
    exists sl'. rewrite G. auto.
  - intros e x st He Ek Eg Lt S'.
    destruct (sstat (core s) x) as [st0|] eqn:S0.
    + pose proof (ti_excl _ I e x st0 He Ek Eg Lt S0) as T.
      destruct (proj1 (proj2 (RR x)) st0 S0) as [E|(T' & _)]; [rewrite E in S'; injection S' as <-; exact T|congruence].
    + rewrite (proj1 (RR x) S0) in S'. discriminate.
  - exact (ti_mono _ I).
Qed.

Lemma run_resets_keys (c : mst Q) k sids c' ls sl sid : run c (map (fun s0 => MReset k s0) sids) = Some (c', ls) ->
  nth_error (mslots c) k = Some sl -> In sid sids -> exists l, In l ls /\ In ((k, sgen sl, sid), EAct ARst) (lfx l).
Proof.
  revert c ls. induction sids as [|s0 sids IH]; cbn -[mstep]; intros c ls H Sl Hin; [contradiction|].
  destruct (mstep c (MReset k s0)) as [(c1, l1)|] eqn:E; [|discriminate].
  destruct (run c1 _) as [(c2, ls')|] eqn:F; [|discriminate]. injection H as -> <-.
  cbn -[local] in E. apply local_shape in E as (sl' & ? & ? & Sl' & _ & _ & _ & -> & ->).
  rewrite Sl in Sl'. injection Sl' as <-.
  destruct Hin as [<-|Hin].
  - exists (mkL (MReset k s0) [((k, sgen sl, s0), EAct ARst)] None). split; [left; reflexivity|left; reflexivity].
  - destruct (IH _ _ F Sl Hin) as (l & Hl & Hx). exists l. split; [right; exact Hl|exact Hx].
Qed.

Lemma goaway_sids_gt (c : mst Q) k gn L sid : In sid (goaway_sids c k gn L) -> L < sid.
Proof.
  unfold goaway_sids. intros H. apply in_map_iff in H as (t & <- & Ht). apply filter_In in Ht as (_ & Ht).
  apply andb_true_iff in Ht as (_ & Ht). apply Nat.ltb_lt. exact Ht.
Qed.

Lemma run_resets_proj (c : mst Q) k sids c' ls sl x : run c (map (fun s0 => MReset k s0) sids) = Some (c', ls) ->
  nth_error (mslots c) k = Some sl -> (forall sid, In sid sids -> x <> (k, sgen sl, sid)) -> proj x ls = [].
Proof.
  revert c ls. induction sids as [|s0 sids IH]; cbn -[mstep]; intros c ls H Sl Nx.
  - injection H as _ <-. reflexivity.
  - destruct (mstep c (MReset k s0)) as [(c1, l1)|] eqn:E; [|discriminate].
    destruct (run c1 _) as [(c2, ls')|] eqn:F; [|discriminate]. injection H as -> <-.
    cbn -[local] in E. apply local_shape in E as (sl' & ? & ? & Sl' & _ & _ & _ & -> & ->).
    rewrite Sl in Sl'. injection Sl' as <-. unfold proj. cbn [flat_map lfx fx_at].
    rewrite keyeq_false by (intros E; apply (Nx s0 (or_introl eq_refl)); symmetry; exact E).
    cbn. exact (IH _ ls' F Sl (fun sid Hs => Nx sid (or_intror Hs))).
Qed.

Lemma tinv_goaway_step (s : tst Q) k L s' l : TInv s -> tstep s (TGoaway k L) = Some (s', l) -> TInv s'.
Proof.
  intros I H. cbn -[run] in H. destruct (nth_error (mslots (core s)) k) as [sl|] eqn:Sl; [|discriminate].
  destruct (slive sl && bound_ok s k L) eqn:G; [|discriminate].
  set (sids := goaway_sids (core s) k (sgen sl) L) in H.
  destruct (run (core s) (map (fun sid => MReset k sid) sids)) as [(c', ls)|] eqn:Rr; [|discriminate].
  injection H as <- _. apply andb_true_iff in G as (V & Bo).
  assert (Fr : forallb rst_ev (map (fun sid => @MReset Q R k sid) sids) = true).
  { clear. induction sids; cbn; [reflexivity|exact IHsids]. }
  pose proof (fun x => rst_run (core s) _ c' ls x (ti_core _ I) Rr Fr) as RR.
  destruct (run_resets_slots lim (core s) k sids c' ls Rr) as (Ss & _).
  assert (Dr : forall k', drain_of (mkT c' (set_drain k L (cinf s)) (why s ++ reasons RGoaway ls) (gaways s ++ [(k, sgen sl, L)])) k' =
                 if Nat.eqb k k' then Some L else drain_of s k').
  { intros k'. unfold set_drain. destruct (nth_error (cinf s) k) as [ci|] eqn:E.
    - change (drain_of (mkT (core s) (set_nth k (mkC (Some L) (clate ci)) (cinf s)) (why s) (gaways s)) k' =
              if Nat.eqb k k' then Some L else drain_of s k').
      rewrite drain_set_nth, E. reflexivity.
    - exfalso. apply nth_error_None in E. rewrite (ti_len _ I) in E.
      assert (k < length (mslots (core s))) by (apply nth_error_Some; congruence). lia. }
  assert (Bnd : forall L', drain_of s k = Some L' -> L <= L').
  { intros L' D. unfold bound_ok in Bo. rewrite D in Bo. apply Nat.leb_le. exact Bo. }
  split; cbn [core cinf why gaways].
  - exact (minv_run lim _ _ _ _ (ti_core _ I) Rr).
  - unfold set_drain. destruct (nth_error (cinf s) k); [rewrite set_nth_length|]; rewrite Ss; exact (ti_len _ I).
  - intros x r' Hx. apply in_app_or in Hx as [Hx|Hx].
    + destruct (proj1 (proj2 (RR x)) SRst (ti_why _ I x r' Hx)) as [E|(T & _)]; [exact E|discriminate].
    + apply reasons_in in Hx as (_ & l1 & f & Hl & Hf). exact (proj2 (proj2 (RR x)) l1 f Hl Hf).
  - intros e He. rewrite Ss. apply in_app_or in He as [He|[<-|[]]].
    + destruct (ti_gw _ I e He) as (sl0 & S & Le & Cur). exists sl0. split; [exact S|]. split; [exact Le|].
      intros Eg. destruct (Cur Eg) as (L' & D & DL). rewrite Dr.
      destruct (Nat.eqb k (kslot e)) eqn:Ek; [|exists L'; auto].
      apply Nat.eqb_eq in Ek. subst k. exists L. split; [reflexivity|]. pose proof (Bnd L' D). lia.
    + exists sl. split; [exact Sl|]. split; [cbn; lia|]. intros _. rewrite Dr. cbn. rewrite Nat.eqb_refl.
      exists L. split; [reflexivity|cbn; lia].
  - intros k' L' D. rewrite Dr in D. rewrite Ss. destruct (Nat.eqb k k') eqn:Ek.
    + apply Nat.eqb_eq in Ek. subst k'. injection D as <-. exists sl. split; [exact Sl|].
      apply in_or_app. right. left. reflexivity.
    + destruct (ti_drain _ I k' L' D) as (sl0 & S & Hin). exists sl0. split; [exact S|]. apply in_or_app. left. exact Hin.
  - intros e x st He Ek Eg Lt S'.
    destruct (sstat (core s) x) as [st0|] eqn:S0; [|rewrite (proj1 (RR x) S0) in S'; discriminate].
    destruct (proj1 (proj2 (RR x)) st0 S0) as [E|(T' & E)]; rewrite E in S'; injection S' as <-; [|reflexivity].
    apply in_app_or in He as [He|[<-|[]]]; [exact (ti_excl _ I e x st0 He Ek Eg Lt S0)|].
    destruct (terminal st0) eqn:T; [reflexivity|exfalso].
    (* a live stream above the bound was reset by the run *)
    unfold sstat in S0. destruct (find_str (mstr (core s)) x) as [t|] eqn:F; [|discriminate]. cbn in S0. injection S0 as S0.
    unfold find_str in F. pose proof F as F'. apply find_some in F' as (Ht & Ekx). apply keyeq_iff in Ekx.
    assert (Hs : In (ksid x) sids).
    { unfold sids, goaway_sids. apply in_map_iff. exists t. split; [rewrite Ekx; reflexivity|].
      apply filter_In. split; [exact Ht|]. apply andb_true_iff. split.
      - unfold live_on. rewrite on_conn_eq, Ekx. cbn in Ek, Eg. rewrite Ek, Eg, !Nat.eqb_refl, S0, T. reflexivity.
      - apply Nat.ltb_lt. rewrite Ekx. exact Lt. }
    destruct (run_resets_keys (core s) k sids c' ls sl (ksid x) Rr Sl Hs) as (l1 & Hl & Hx).
    assert (Ex : x = (k, sgen sl, ksid x)).
    { cbn in Ek, Eg. destruct x as ((a, b), d). unfold kslot, kgen, ksid in *. cbn in *. congruence. }
    rewrite <- Ex in Hx. pose proof (proj2 (proj2 (RR x)) l1 _ Hl Hx) as Fin. rewrite E in Fin.
    injection Fin as Fin. rewrite Fin in T. discriminate.
  - intros i j e1 e2 Lt N1 N2 Ks Kg.
    destruct (nth_snoc_cases _ _ _ _ N2) as [(Lj & N2')|(Ej & ->)].
    + assert (Li : i < length (gaways s)) by lia. rewrite nth_error_app1 in N1 by exact Li.
      exact (ti_mono _ I i j e1 e2 Lt N1 N2' Ks Kg).
    + assert (Li : i < length (gaways s)) by lia. rewrite nth_error_app1 in N1 by exact Li.
      apply nth_error_In in N1. destruct (ti_gw _ I e1 N1) as (sl0 & S & _ & Cur).
      cbn in Ks, Kg. rewrite Ks, Sl in S. injection S as <-.
      destruct (Cur Kg) as (L' & D & DL). rewrite Ks in D. pose proof (Bnd L' D). cbn. lia.
Qed.

Lemma tinv_late_step (s : tst Q) k sid s' l : TInv s -> tstep s (TLate k sid) = Some (s', l) -> TInv s'.
Proof.
  intros I H. pose proof (late_no_delivery lim s k sid s' l H) as (Ec & _ & _ & Ew & Eg & Ed).
  assert (Lc : length (cinf s') = length (cinf s)).
  { cbn in H. destruct (nth_error (mslots (core s)) k); [|discriminate]. destruct (slive s0); [|discriminate].
    destruct (why_of s _) as [[| | |]|]; try discriminate. injection H as <- _. cbn. unfold bump_late.
    destruct (nth_error (cinf s) k); [apply set_nth_length|reflexivity]. }
  split; rewrite ?Ec, ?Ew, ?Eg.
  - exact (ti_core _ I).
  - rewrite Lc. exact (ti_len _ I).
  - exact (ti_why _ I).
  - intros e He. destruct (ti_gw _ I e He) as (sl & S & Le & Cur). exists sl. rewrite Ed. auto.
  - intros k0 L D. rewrite Ed in D. exact (ti_drain _ I k0 L D).
  - exact (ti_excl _ I).
  - exact (ti_mono _ I).
Qed.

Theorem tinv_step (s : tst Q) e s' l : TInv s -> tstep s e = Some (s', l) -> TInv s'.
Proof.
  intros I H. destruct e as [e0|k sid|k sid rf|k L|k|k sid].
  - exact (tinv_core_step s e0 s' l I H).
  - exact (tinv_rst_step s _ k sid RLocal s' l I (or_introl (conj eq_refl eq_refl)) H).
  - exact (tinv_rst_step s _ k sid (RRemote rf) s' l I (or_intror (or_introl (ex_intro _ rf (conj eq_refl eq_refl)))) H).
  - exact (tinv_goaway_step s k L s' l I H).
  - exact (tinv_rst_step s _ k 0 RConn s' l I (or_intror (or_intror (conj eq_refl eq_refl))) H).
  - exact (tinv_late_step s k sid s' l I H).
Qed.

Theorem tinv : Invariant (tst Q) (tev Q R) TInit (TStep lim) TInv.
Proof.
  apply ind_invariant. split; [exact tinv_init|]. intros s e s' I (l & H). exact (tinv_step s e s' l I H).
Qed.

Theorem tinv_run (s : tst Q) (es : list (tev Q R)) s' ls : TInv s -> trun lim s es = Some (s', ls) -> TInv s'.
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[tstep]; intros s ls I H.
  - injection H as <- _. exact I.
  - destruct (tstep s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (trun lim s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    exact (IH s1 ls' (tinv_step s e s1 l I E) F).
Qed.

(** ** INV82–INV87 *)

Theorem gaway_mono (s : tst Q) : TInv s -> GMono (gaways s).
Proof. intros I. exact (ti_mono _ I). Qed.

Lemma upd_keys (ss : list strm) x a : map skey (upd_act ss x a) = map skey ss /\ map ssub (upd_act ss x a) = map ssub ss.
Proof. unfold upd_act. split; apply map_pres; [apply act_on_key|apply act_on_sub]. Qed.

Theorem rst_owned s (e : tev Q R) k sid s' l : TInv s -> (e = TRstLocal k sid \/ exists rf, e = TRstRemote k sid rf) ->
  tstep s e = Some (s', l) ->
  exists sl, nth_error (mslots (core s)) k = Some sl /\
    map skey (mstr (core s')) = map skey (mstr (core s)) /\ map ssub (mstr (core s')) = map ssub (mstr (core s)) /\
    sstat (core s') (k, sgen sl, sid) = Some SRst /\
    why_of s' (k, sgen sl, sid) = Some (match e with TRstRemote _ _ rf => RRemote rf | _ => RLocal end) /\
    (forall x, x <> (k, sgen sl, sid) -> sstat (core s') x = sstat (core s) x) /\
    (forall g t, find_str (mstr (core s)) (k, sgen sl, sid) = Some t -> g <> ssub t -> mstat (core s') g = mstat (core s) g).
Proof.
  intros I He H.
  assert (Hm : exists r c' l0, mstep (core s) (MReset k sid) = Some (c', l0) /\
              s' = mkT c' (cinf s) (why s ++ reasons r [l0]) (gaways s) /\
              r = match e with TRstRemote _ _ rf => RRemote rf | _ => RLocal end).
  { destruct He as [->|(rf & ->)]; cbn -[mstep] in H;
      (destruct (mstep (core s) (MReset k sid)) as [(c', l0)|] eqn:M; [|discriminate]); injection H as <- _.
    - exists RLocal, c', l0. auto.
    - exists (RRemote rf), c', l0. auto. }
  destruct Hm as (r & c' & l0 & M & -> & Er). cbn [core why].
  pose proof M as M0. cbn -[local] in M0. pose proof M0 as M1.
  apply local_shape in M0 as (sl & t & y & Sl & V & F & Y & -> & ->).
  exists sl. split; [exact Sl|]. destruct (upd_keys (mstr (core s)) (k, sgen sl, sid) ARst) as (K1 & K2).
  split; [exact K1|]. split; [exact K2|].
  destruct (step_local lim _ _ _ _ (k, sgen sl, sid) (ti_core _ I) M) as (_ & Eq).
  assert (Fs : sstat (core s) (k, sgen sl, sid) = Some (sstate t)) by (unfold sstat; rewrite F; reflexivity).
  split.
  { rewrite Eq, Fs. cbn [lfx fx_at]. rewrite keyeq_refl. cbn.
    destruct (sstate t); cbn in Y; try discriminate; reflexivity. }
  split.
  { unfold why_of. cbn [why]. rewrite find_app'.
    assert (Nw : find (fun yr => keyeq (fst yr) (k, sgen sl, sid)) (why s) = None).
    { apply find_none'. intros (x, r0) Hx. cbn. destruct (keyeq x _) eqn:Ek; [|reflexivity].
      apply keyeq_iff in Ek. subst x. pose proof (ti_why _ I _ r0 Hx) as W. rewrite Fs in W. injection W as W.
      rewrite W in Y. discriminate. }
    rewrite Nw. unfold reasons. cbn [flat_map map lfx fst find app]. rewrite keyeq_refl. rewrite Er. reflexivity. }
  split.
  { intros x Nx. destruct (step_local lim _ _ _ _ x (ti_core _ I) M) as (_ & Eqx). rewrite Eqx. cbn [lfx fx_at]. rewrite keyeq_false by (intros E; apply Nx; symmetry; exact E). reflexivity. }
  intros g t' F' Ng. rewrite F in F'. injection F' as <-.
  exact (local_isolated lim (core s) _ _ _ k sid ARst _ t g (ti_core _ I) M1 (ex_intro _ sl (conj Sl F)) Ng).
Qed.

Theorem goaway_owned (s : tst Q) k L s' l : TInv s -> tstep s (TGoaway k L) = Some (s', l) ->
  map skey (mstr (core s')) = map skey (mstr (core s)) /\ map ssub (mstr (core s')) = map ssub (mstr (core s)) /\
  exists sl, nth_error (mslots (core s)) k = Some sl /\
    (forall x, (kslot x <> k \/ kgen x <> sgen sl \/ ksid x <= L) -> sstat (core s') x = sstat (core s) x) /\
    (forall x st, kslot x = k -> kgen x = sgen sl -> L < ksid x -> sstat (core s') x = Some st -> terminal st = true).
Proof.
  intros I H. pose proof (tinv_goaway_step s k L s' l I H) as I'.
  cbn -[run] in H. destruct (nth_error (mslots (core s)) k) as [sl|] eqn:Sl; [|discriminate].
  destruct (slive sl && bound_ok s k L) eqn:G; [|discriminate].
  set (sids := goaway_sids (core s) k (sgen sl) L) in H.
  destruct (run (core s) (map (fun sid => MReset k sid) sids)) as [(c', ls)|] eqn:Rr; [|discriminate].
  injection H as <- _. cbn [core] in I' |- *.
  assert (Kp : forall (c c0 : mst Q) sids0 ls0, run c (map (fun sid => MReset k sid) sids0) = Some (c0, ls0) ->
             map skey (mstr c0) = map skey (mstr c) /\ map ssub (mstr c0) = map ssub (mstr c)).
  { intros c c0 sids0. revert c. induction sids0 as [|s0 sids0 IH]; cbn -[mstep]; intros c ls0 Hr.
    - injection Hr as <- _. auto.
    - destruct (mstep c (MReset k s0)) as [(c1, l1)|] eqn:E; [|discriminate].
      destruct (run c1 _) as [(c2, ls')|] eqn:F; [|discriminate]. injection Hr as <- _.
      cbn -[local] in E. apply local_shape in E as (? & ? & ? & _ & _ & _ & _ & -> & _).
      destruct (IH _ _ F) as (A & B). cbn [mstr] in A, B. destruct (upd_keys (mstr c) (k, sgen x, s0) ARst) as (C & D).
      split; congruence. }
  destruct (Kp _ _ _ _ Rr) as (K1 & K2). split; [exact K1|]. split; [exact K2|]. exists sl. split; [reflexivity|].
  split.
  - intros x Hx. pose proof (run_local lim (core s) _ c' ls x (ti_core _ I) Rr) as Lr.
    rewrite (run_resets_proj (core s) k sids c' ls sl x Rr Sl) in Lr; [exact (lrun_nil _ _ Lr)|].
    intros sid Hs E. apply goaway_sids_gt in Hs. subst x. unfold kslot, kgen, ksid in Hx. cbn in Hx. lia.
  - intros x st Ek Eg Lt S'. exact (ti_excl _ I' (k, sgen sl, L) x st ltac:(cbn; apply in_or_app; right; left; reflexivity) Ek Eg Lt S').
Qed.

(** ** ES197: processing evidence, kept apart from the execution state.

    [evid] reads only protocol facts the client side has observed: the
    stream state, the GOAWAY bounds received, and the reason recorded with
    a reset.  An [SRst] stream is classified [EPossible] unless a GOAWAY
    bound excludes it or the peer refused it (RST_STREAM REFUSED_STREAM);
    a reset alone never yields [EUnproc]. *)

Definition excluded (s : tst Q) (x : key) : bool :=
  existsb (fun e => Nat.eqb (kslot e) (kslot x) && Nat.eqb (kgen e) (kgen x) && Nat.ltb (ksid e) (ksid x)) (gaways s).

Definition refused (s : tst Q) (x : key) : bool :=
  match why_of s x with Some (RRemote true) => true | _ => false end.

Definition evid (s : tst Q) (g : nat) : evd :=
  if Nat.ltb g (length (msubs (core s))) then
    match sfind (mstr (core s)) g with
    | None => EUnproc
    | Some t => match sstate t with
                | SDone => EDone
                | _ => if excluded s (skey t) || refused s (skey t) then EUnproc else EPossible
                end
    end
  else ENone.

(** What the peer really did is a predicate [P] on stream keys ("the
    server processed this stream").  The model never fixes [P]; every
    conclusion about it goes through this explicit protocol-compliance
    contract. *)
Record Honest (P : key -> Prop) (s : tst Q) : Prop := {
  ho_done : forall t, In t (mstr (core s)) -> sstate t = SDone -> P (skey t);
  ho_excl : forall x, excluded s x = true -> ~ P x;
  ho_refused : forall x, refused s x = true -> ~ P x;
  ho_sent : forall x, P x -> exists t, In t (mstr (core s)) /\ skey t = x }.

Definition Processed (P : key -> Prop) (s : tst Q) (g : nat) : Prop :=
  exists t, In t (mstr (core s)) /\ ssub t = g /\ P (skey t).

Lemma excluded_term (s : tst Q) t : TInv s -> In t (mstr (core s)) -> excluded s (skey t) = true ->
  terminal (sstate t) = true.
Proof.
  intros I Ht E. unfold excluded in E. apply existsb_exists in E as (e & He & C).
  apply andb_true_iff in C as (C & Lt). apply andb_true_iff in C as (Ks & Kg).
  apply Nat.eqb_eq in Ks, Kg. apply Nat.ltb_lt in Lt.
  exact (ti_excl _ I e (skey t) (sstate t) He (eq_sym Ks) (eq_sym Kg) Lt (sstat_in _ t (ti_core _ I) Ht)).
Qed.

Lemma why_of_in (s : tst Q) x r : why_of s x = Some r -> In (x, r) (why s).
Proof.
  unfold why_of. destruct (find _ (why s)) as [(y, r0)|] eqn:F; [|discriminate]. intros E. injection E as <-.
  apply find_some in F as (Hy & Ey). cbn in Ey. apply keyeq_iff in Ey. subst y. exact Hy.
Qed.

Lemma refused_rst (s : tst Q) x : TInv s -> refused s x = true -> sstat (core s) x = Some SRst.
Proof.
  intros I E. unfold refused in E. destruct (why_of s x) as [r|] eqn:W; [|discriminate].
  exact (ti_why _ I x r (why_of_in s x r W)).
Qed.

Theorem evid_done (s : tst Q) g : evid s g = EDone <-> mstat (core s) g = JDone.
Proof.
  unfold evid, mstat. destruct (Nat.ltb g _); [|split; discriminate].
  destruct (sfind _ g) as [t|]; [|split; discriminate].
  destruct (sstate t); cbn; try (split; reflexivity);
    (destruct (excluded s _ || refused s _); split; discriminate).
Qed.

Theorem evid_unproc_state (s : tst Q) g : TInv s -> evid s g = EUnproc ->
  mstat (core s) g = JQueued \/ mstat (core s) g = JTerm.
Proof.
  intros I. unfold evid, mstat. destruct (Nat.ltb g _); [|discriminate].
  destruct (sfind _ g) as [t|] eqn:F; [|left; reflexivity]. apply sfind_some in F as (Ht & _).
  intros E. assert (Hx : excluded s (skey t) || refused s (skey t) = true /\ sstate t <> SDone).
  { destruct (sstate t); try discriminate; destruct (excluded s (skey t) || refused s (skey t)); try discriminate; (split; [reflexivity|discriminate]). }
  destruct Hx as (Hx & Nd). right.
  assert (St : sstate t = SRst).
  { apply orb_true_iff in Hx as [Ex|Rf].
    - pose proof (excluded_term s t I Ht Ex) as T. destruct (sstate t); try discriminate; reflexivity.
    - pose proof (refused_rst s _ I Rf) as W. rewrite (sstat_in _ t (ti_core _ I) Ht) in W. injection W as W. exact W. }
  rewrite St. reflexivity.
Qed.

Theorem evid_possible_state (s : tst Q) g : evid s g = EPossible ->
  mstat (core s) g = JWait \/ mstat (core s) g = JPart \/ mstat (core s) g = JTerm.
Proof.
  unfold evid, mstat. destruct (Nat.ltb g _); [|discriminate].
  destruct (sfind _ g) as [t|]; [|discriminate].
  destruct (sstate t); cbn; try discriminate; intros _; auto.
Qed.

(** An [EPossible] stream may be [SRst]: the state does not decide the
    evidence. *)
Theorem evid_rst_possible (s : tst Q) g t : g < length (msubs (core s)) -> sfind (mstr (core s)) g = Some t ->
  sstate t = SRst -> excluded s (skey t) = false -> refused s (skey t) = false -> evid s g = EPossible.
Proof.
  intros Lt F St Ex Rf. unfold evid. apply Nat.ltb_lt in Lt. rewrite Lt, F, St, Ex, Rf. reflexivity.
Qed.

Theorem evid_done_sound P (s : tst Q) g : Honest P s -> evid s g = EDone -> Processed P s g.
Proof.
  intros H. unfold evid. destruct (Nat.ltb g _); [|discriminate].
  destruct (sfind _ g) as [t|] eqn:F; [|discriminate]. apply sfind_some in F as (Ht & Eg).
  destruct (sstate t) eqn:St; try (destruct (_ || _); discriminate).
  intros _. exists t. split; [exact Ht|]. split; [exact Eg|]. exact (ho_done _ _ H t Ht St).
Qed.

Theorem evid_unproc_sound P (s : tst Q) g : TInv s -> Honest P s -> evid s g = EUnproc -> ~ Processed P s g.
Proof.
  intros I H E (t' & Ht' & Eg & Pt). subst g. unfold evid in E.
  rewrite (sfind_in lim _ t' (ti_core _ I) Ht') in E. destruct (Nat.ltb _ _); [|discriminate].
  destruct (sstate t'); try discriminate;
    (destruct (excluded s (skey t')) eqn:Ex; [exact (ho_excl _ _ H _ Ex Pt)|];
     destruct (refused s (skey t')) eqn:Rf; [exact (ho_refused _ _ H _ Rf Pt)|discriminate]).
Qed.

(** Without the contract, [EUnproc] says nothing: for any stream the
    predicate "this stream was processed" is a possible peer behaviour. *)
Theorem unproc_needs_contract (s : tst Q) g t : TInv s -> sfind (mstr (core s)) g = Some t ->
  Processed (fun x => x = skey t) s g.
Proof. intros _ F. apply sfind_some in F as (Ht & Eg). exists t. auto. Qed.

(** A completed response on a stream that a GOAWAY bound excludes is a
    protocol contradiction: no contract holds. *)
Theorem excluded_done_no_contract (s : tst Q) t : In t (mstr (core s)) -> sstate t = SDone ->
  excluded s (skey t) = true -> forall P, ~ Honest P s.
Proof. intros Ht St Ex P H. exact (ho_excl _ _ H _ Ex (ho_done _ _ H t Ht St)). Qed.

Definition DoneP (s : tst Q) (x : key) : Prop := exists u, In u (mstr (core s)) /\ sstate u = SDone /\ skey u = x.

(** [EPossible] is genuinely open: both "processed" and "not processed"
    are consistent with the contract. *)
Theorem evid_possible_open (s : tst Q) g : TInv s ->
  (forall u, In u (mstr (core s)) -> sstate u = SDone -> excluded s (skey u) = false) ->
  evid s g = EPossible ->
  exists t, sfind (mstr (core s)) g = Some t /\
    Honest (DoneP s) s /\ ~ Processed (DoneP s) s g /\
    Honest (fun x => DoneP s x \/ x = skey t) s /\ Processed (fun x => DoneP s x \/ x = skey t) s g.
Proof.
  intros I Nd E. unfold evid in E. destruct (Nat.ltb g _); [|discriminate].
  destruct (sfind _ g) as [t|] eqn:F; [|discriminate]. pose proof F as F0. apply sfind_some in F0 as (Ht & Eg).
  assert (Nt : sstate t <> SDone /\ excluded s (skey t) = false /\ refused s (skey t) = false).
  { destruct (sstate t); try discriminate;
      (destruct (excluded s (skey t)), (refused s (skey t)); cbn in E; try discriminate; (split; [discriminate|auto])). }
  destruct Nt as (Nt & Ex & Rf).
  assert (H0 : Honest (DoneP s) s).
  { split.
    - intros u Hu Su. exists u. auto.
    - intros x Xe (u & Hu & Su & <-). rewrite (Nd u Hu Su) in Xe. discriminate.
    - intros x Xr (u & Hu & Su & <-). pose proof (refused_rst s _ I Xr) as W.
      rewrite (sstat_in _ u (ti_core _ I) Hu), Su in W. discriminate.
    - intros x (u & Hu & _ & <-). exists u. auto. }
  exists t. split; [reflexivity|]. split; [exact H0|]. split.
  - intros (t' & Ht' & Eg' & (u & Hu & Su & Ek)).
    assert (u = t') by exact (key_unique lim _ u t' (ti_core _ I) Hu Ht' Ek). subst u.
    assert (t' = t) by exact (owner_unique lim _ t' t (ti_core _ I) Ht' Ht (eq_trans Eg' (eq_sym Eg))). subst t'.
    exact (Nt Su).
  - split.
    + split.
      * intros u Hu Su. left. exists u. auto.
      * intros x Xe [Px| ->]; [exact (ho_excl _ _ H0 x Xe Px)|congruence].
      * intros x Xr [Px| ->]; [exact (ho_refused _ _ H0 x Xr Px)|congruence].
      * intros x [Px| ->]; [exact (ho_sent _ _ H0 x Px)|exists t; auto].
    + exists t. split; [exact Ht|]. split; [exact Eg|]. right. reflexivity.
Qed.

(** INV87: a completed request keeps its completion fact. *)
Lemma jadv_done y : jadv JDone y -> y = JDone.
Proof. intros [E|F]; [symmetry; exact E|destruct y; contradiction]. Qed.

Theorem done_stays (s : tst Q) (e : tev Q R) s' l g : TInv s -> tstep s e = Some (s', l) ->
  evid s g = EDone -> evid s' g = EDone.
Proof.
  intros I H E. apply evid_done in E. apply evid_done.
  pose proof (mstat_run lim _ _ _ _ g (ti_core _ I) (tstep_core lim s e s' l H)) as A.
  rewrite E in A. exact (jadv_done _ A).
Qed.

(** INV88 at the evidence level: an in-flight event after a local reset
    changes no evidence. *)
Theorem late_evid (s : tst Q) k sid s' l g : tstep s (TLate k sid) = Some (s', l) -> evid s' g = evid s g.
Proof.
  intros H. destruct (late_no_delivery lim s k sid s' l H) as (Ec & _ & _ & Ew & Eg & _).
  unfold evid, excluded, refused, why_of. rewrite Ec, Ew, Eg. reflexivity.
Qed.

End Inv.
