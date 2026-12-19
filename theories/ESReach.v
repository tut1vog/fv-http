(** * ES81-ES90 (file ESReach): reverse reachability of HTTP/1.1 histories (O-a')

    DA's [DAH1.H1Rep] is a class of histories that are representable by a
    well-formed configuration.  This file asks which of them an execution
    of [SDMsg.Exec] actually produces, and under which contracts.  The
    definitions of SD v1.0, DA and ES01-ES80 are used as they are; [H1Rep]
    is not changed.

    ES82 [ObserveExec]: the history an execution shows,
    [ev (ends ws) (recf h) (recm h)].  It keeps the write boundaries, the
    message intervals and every consumption end but the last one.  It
    loses the bytes, the requests taken, the delivery count, the closing
    flags, aborts and the interleaving of steps (ES88).

    ES83 four layers, for a history [E]:
    - configuration layer: [E = ev cs ce me] for a well-formed
      configuration; this is exactly [H1Rep] ([h1rep_cfg]);
    - a fixed reader and writer, no contract: [ReachE ... E];
    - contract layer: some reader and writer that meet [faithful_tr],
      [accept_stable], [MsgFaithful] and write no empty request reach [E]
      ([HContract]);
    - RFC reference model: the RFC back end [SpFull.spec_full_mr strict]
      on [ReqFwdSp.qw_bytes_sp] writes (file [ESReachWitness]).

    ES84 forward: [exec_exactrep]: under the contracts every observation
    is [ExactRep] (message [j] is exactly write [j]); [exec_h1rep]: so it
    is [H1Rep].  No head contract ([HeadFaithful], [WHead]) is used.

    ES85-ES87 reverse:
    - [contract_layer]: [ExactRep E <-> HContract E].  One fixed instance
      ([ulp_contracts], [ulp_uniform]) reaches every [ExactRep] history:
      the quantifiers are "one reader, all histories";
    - [h1rep_layer]: [H1Rep E] iff a fixed reader and writer without
      contracts ([umr], [PAny]) reach [E] by an execution whose
      configuration is well formed.  Without the well-formedness clause
      the same instance reaches histories outside [H1Rep]
      ([any_not_h1rep]);
    - strictness: [exact_strict] gives three [H1Rep] histories that no
      contract instance produces: a truncated message, a message across
      two writes, a skipped write.  [refexact_not_exact]: every message
      of the third is [RefExact], so per-message [RefExact] does not give
      contract reachability; [refexact_diag]: [RefExact] with [i = j] for
      every message does.

    ES88 [obs_not_injective]: two different contract executions with the
    same observation; [obs_verdict]: on contract executions the K3 verdict
    of the configuration is a function of the observation.

    ES89 [exec_evsafe], [exactrep_evsafe], [es_da_safety],
    [da_to_es], [es_to_da], [es_to_da_h1]: the square execution ->
    configuration -> history commutes ([obs_cfg]), the safety verdicts
    agree along it, and properties move between the DA history layer and
    the ES execution layer exactly on [ExactRep]; the unsafe [H1Rep]
    histories of DA ([h1rep_unsafe]) are reachable only without the
    contracts.

    Model results only; nothing is run against an implementation. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDCorrespondence SDSyntax SDH1 SDMsg SDContract
  SDSynObs SDSpec SDGenericH1 DAEvent DAH1.
Import ListNotations.

(** ** ES82: the observation of an execution *)
Section Obs.
  Variables (A W Q' : Type) (wbytes : W -> list A) (P : W -> Prop) (mr : mreader Q' A) (me : list A -> nat).

  Definition ObserveExec (h : list (st A W Q')) : hist :=
    match h with
    | s :: _ => ev (SDH1.ends A W wbytes (s_fwd A W Q' s)) (recf A W Q' h) (recm A W Q' wbytes me h)
    | [] => Hist [] 0 []
    end.

  (** The configuration read off an execution is well formed (heads are
      not observed: [hs := cs], [gs := me]). *)
  Definition CfgWF (h : list (st A W Q')) : Prop :=
    match h with
    | s :: _ =>
        let cs := SDH1.ends A W wbytes (s_fwd A W Q' s) in
        UWF cs cs /\ DWF (recf A W Q' h) (recm A W Q' wbytes me h) (recm A W Q' wbytes me h) /\
        InRange cs (recm A W Q' wbytes me h)
    | [] => False
    end.

  (** A history reached by this fixed reader and writer. *)
  Definition ReachE (E : hist) : Prop := exists h, Exec A W Q' wbytes P mr h /\ ObserveExec h = E.

  (** ES89: the square commutes by definition. *)
  Lemma obs_cfg s t :
    ObserveExec (s :: t) = ev (SDH1.ends A W wbytes (s_fwd A W Q' s)) (recf A W Q' (s :: t)) (recm A W Q' wbytes me (s :: t)).
  Proof. reflexivity. Qed.
End Obs.

(** ** History-level characterization of the contract layer *)
Definition xrecvs (cs : list nat) (k : nat) : list (list nat) :=
  map (fun j => rint (prev cs j) (nth j cs 0)) (seq 0 k).

(** Message [j] is exactly write [j], for the first [k] writes. *)
Definition ExactRep (E : hist) : Prop :=
  exists cs k, SendsOf E cs /\ k <= length cs /\ recvs E = xrecvs cs k.

(** *** List facts *)
Lemma prev_firstn (l : list nat) k j : j <= k -> prev (firstn k l) j = prev l j.
Proof.
  intros L. destruct j as [|j]; [reflexivity|]. cbn [prev]. rewrite nth_firstn.
  destruct (Nat.ltb_spec j k); [reflexivity|lia].
Qed.

Lemma nth_firstn_lt (l : list nat) k j : j < k -> nth j (firstn k l) 0 = nth j l 0.
Proof. intros L. rewrite nth_firstn. destruct (Nat.ltb_spec j k); [reflexivity|lia]. Qed.

Lemma firstn_S_nth {X} (l : list X) n d : n < length l -> firstn (S n) l = firstn n l ++ [nth n l d].
Proof.
  revert n. induction l as [|x l IH]; intros n L; cbn in L; [lia|].
  destruct n as [|n]; [reflexivity|]. rewrite !firstn_cons, (IH n ltac:(lia)). reflexivity.
Qed.

Lemma repeat_snoc {X} (x : X) n : repeat x n ++ [x] = repeat x (S n).
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

(** [prev] of an end list whose entries all grow is strictly increasing. *)
Lemma prev_strict (l : list nat) : (forall j, j < length l -> prev l j < nth j l 0) ->
  forall i i', i < i' -> i' <= length l -> prev l i < prev l i'.
Proof.
  intros H i i' L1 L2. induction i' as [|i' IH]; [lia|].
  pose proof (H i' ltac:(lia)) as Hi. cbn [prev]. destruct (Nat.eq_dec i i') as [->|N]; [lia|].
  specialize (IH ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma prev_mono (l : list nat) : (forall j, j < length l -> prev l j < nth j l 0) ->
  forall i i', i <= i' -> i' <= length l -> prev l i <= prev l i'.
Proof.
  intros H i i' L1 L2. destruct (Nat.eq_dec i i') as [->|N]; [lia|].
  pose proof (prev_strict l H i i' ltac:(lia) L2). lia.
Qed.

Lemma exactrep_ev E cs k : SendsOf E cs -> k <= length cs -> recvs E = xrecvs cs k ->
  E = ev cs (firstn k cs) (firstn k cs).
Proof.
  destruct E as [tg n rv]. intros (I & En & Et) L Er. cbn in En, Et, Er. subst tg n rv.
  unfold ev. f_equal. rewrite length_firstn, Nat.min_l by exact L. unfold xrecvs.
  apply map_ext_in. intros j Hj. apply in_seq in Hj. unfold ms.
  rewrite prev_firstn, nth_firstn_lt by lia. reflexivity.
Qed.

Lemma exact_wf cs k : Incr cs -> k <= length cs ->
  UWF cs cs /\ DWF (firstn k cs) (firstn k cs) (firstn k cs) /\ InRange cs (firstn k cs).
Proof.
  intros I L. split; [|split].
  - split; [exact I|]. split; [reflexivity|]. intros i Li. pose proof (I i Li). lia.
  - split; [reflexivity|]. split; [reflexivity|]. intros j Lj. rewrite length_firstn in Lj.
    unfold ms. rewrite prev_firstn, nth_firstn_lt by lia. pose proof (I j ltac:(lia)). lia.
  - intros j Lj. rewrite length_firstn in Lj. split; [lia|]. rewrite nth_firstn_lt by lia.
    pose proof (prev_mono cs I (S j) (length cs) ltac:(lia) ltac:(lia)) as M. cbn [prev] in M.
    destruct (length cs) as [|m] eqn:Lc; [lia|]. cbn [prev pred] in *. exact M.
Qed.

(** ES84 (history side): [ExactRep] lies inside [H1Rep]. *)
Theorem exactrep_h1rep E : ExactRep E -> H1Rep E.
Proof.
  intros (cs & k & Sd & L & Er). rewrite (exactrep_ev E cs k Sd L Er).
  destruct (exact_wf cs k (proj1 Sd) L) as (U & D & R). exact (ev_h1rep _ _ _ _ _ U D R).
Qed.

(** ES86: [RefExact] with [i = j] for every message gives [ExactRep]. *)
Theorem refexact_diag cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  (forall j, j < length me -> ms ce j = prev cs j /\ nth j me 0 = nth j cs 0) -> ExactRep (ev cs ce me).
Proof.
  intros (I & _) (_ & _ & D) R H. exists cs, (length me).
  split; [split; [exact I|split; reflexivity]|]. split.
  - destruct (Nat.le_gt_cases (length me) (length cs)) as [L|L]; [exact L|exfalso].
    destruct (D (length cs) L) as (D1 & D2). destruct (H (length cs) L) as (_ & E2).
    rewrite (nth_overflow cs) in E2 by lia. lia.
  - cbn [recvs ev]. unfold xrecvs. apply map_ext_in. intros j Hj. apply in_seq in Hj.
    destruct (H j ltac:(lia)) as (E1 & E2). rewrite E1, E2. reflexivity.
Qed.

(** ** ES84: forward, under the contracts *)
Section Forward.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.
  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).
  Variable me : list A -> nat.
  Hypotheses (Hmf : MsgFaithful A W Q' wbytes P mr me) (Hne : forall w, P w -> wbytes w <> []).

  Local Abbreviation Obs := (ObserveExec A W Q' wbytes me).
  Local Abbreviation cm := (cum A W wbytes).

  Lemma exec_facts s t : Exec A W Q' wbytes P mr (s :: t) ->
    let cs := SDH1.ends A W wbytes (s_fwd A W Q' s) in
    length (s_got A W Q' s) <= length cs /\ Incr cs /\
    length (recm A W Q' wbytes me (s :: t)) = length (s_got A W Q' s) /\
    length (recf A W Q' (s :: t)) = length (s_got A W Q' s) /\
    forall j, j < length (s_got A W Q' s) ->
      prev (recf A W Q' (s :: t)) j = prev cs j /\ nth j (recm A W Q' wbytes me (s :: t)) 0 = nth j cs 0 /\
      nth j cs 0 <= nth j (recf A W Q' (s :: t)) 0.
  Proof.
    intros X cs.
    pose proof (exec_reach _ _ _ _ _ _ s t X) as Hr.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as (F & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lgf. rewrite length_map in Lgf.
    destruct (exec_ends_nms _ _ _ _ wbytes view R P mr Hf Hs me Hmf _ X s t eq_refl) as (Lm & Lf & HE).
    destruct (runrec_inv _ _ _ _ wbytes view R P mr Hf Hs s _ (exec_runrec _ _ _ _ _ _ _ X s t eq_refl)) as (_ & RI).
    split; [unfold cs; rewrite length_ends; exact Lgf|]. split; [exact (ends_incr _ _ wbytes P _ Hne F)|].
    split; [exact Lm|]. split; [exact Lf|]. intros j Lj.
    assert (Lw : j < length (s_fwd A W Q' s)) by lia.
    unfold cs. rewrite (prev_ends _ _ wbytes _ j Lw), (nth_ends _ _ wbytes _ j Lw), (proj1 (HE j Lj)).
    split; [|split; [reflexivity|exact (proj2 (HE j Lj))]].
    destruct j as [|k]; [reflexivity|]. cbn [prev]. apply RI; [lia|left; lia].
  Qed.

  Theorem exec_exactrep h : Exec A W Q' wbytes P mr h -> ExactRep (Obs h).
  Proof.
    intros X. destruct h as [|s t]; [inversion X|].
    destruct (exec_facts s t X) as (Lk & I & Lm & Lf & H).
    exists (SDH1.ends A W wbytes (s_fwd A W Q' s)), (length (s_got A W Q' s)).
    split; [split; [exact I|split; reflexivity]|]. split; [exact Lk|].
    cbn [ObserveExec recvs ev]. rewrite Lm. unfold xrecvs. apply map_ext_in. intros j Hj. apply in_seq in Hj.
    destruct (H j ltac:(lia)) as (E1 & E2 & _). unfold ms. rewrite E1, E2. reflexivity.
  Qed.

  Corollary exec_h1rep h : Exec A W Q' wbytes P mr h -> H1Rep (Obs h).
  Proof. intros X. exact (exactrep_h1rep _ (exec_exactrep h X)). Qed.

  Theorem exec_cfgwf h : Exec A W Q' wbytes P mr h -> CfgWF A W Q' wbytes me h.
  Proof.
    intros X. destruct h as [|s t]; [inversion X|]. cbn [CfgWF].
    destruct (exec_facts s t X) as (Lk & I & Lm & Lf & H).
    set (cs := SDH1.ends A W wbytes (s_fwd A W Q' s)) in *.
    split; [split; [exact I|split; [reflexivity|intros i Li; pose proof (I i Li); lia]]|]. split.
    - split; [lia|]. split; [reflexivity|]. intros j Lj. rewrite Lm in Lj.
      destruct (H j Lj) as (E1 & E2 & E3). pose proof (I j ltac:(lia)). unfold ms. rewrite E1, E2. lia.
    - intros j Lj. rewrite Lm in Lj. destruct (H j Lj) as (_ & E2 & _). split; [lia|]. rewrite E2.
      pose proof (prev_mono cs I (S j) (length cs) ltac:(lia) ltac:(lia)) as M. cbn [prev] in M.
      destruct (length cs) as [|m]; [lia|]. exact M.
  Qed.

  (** ES89: on a contract execution the DA verdict of the observation is
      the SD verdict of the configuration, and both hold. *)
  Theorem es_da_safety s t : Exec A W Q' wbytes P mr (s :: t) ->
    (EvSafe (Obs (s :: t)) <-> SmugglingFree (SDH1.ends A W wbytes (s_fwd A W Q' s)) (recf A W Q' (s :: t)) (recm A W Q' wbytes me (s :: t))).
  Proof.
    intros X. destruct (exec_cfgwf _ X) as (U & D & Rg). exact (evsafe_k3 _ _ _ _ _ U D Rg).
  Qed.

  Theorem exec_evsafe h : Exec A W Q' wbytes P mr h -> EvSafe (Obs h).
  Proof.
    intros X. destruct h as [|s t]; [inversion X|]. apply (es_da_safety s t X).
    exact (exec_smuggling_free _ _ _ _ wbytes view R P mr Hf Hs me Hmf s t Hne X).
  Qed.

  (** ES88: equal observations, equal verdicts. *)
  Theorem obs_verdict s t s' t' : Exec A W Q' wbytes P mr (s :: t) -> Exec A W Q' wbytes P mr (s' :: t') ->
    Obs (s :: t) = Obs (s' :: t') ->
    (SmugglingFree (SDH1.ends A W wbytes (s_fwd A W Q' s)) (recf A W Q' (s :: t)) (recm A W Q' wbytes me (s :: t)) <->
     SmugglingFree (SDH1.ends A W wbytes (s_fwd A W Q' s')) (recf A W Q' (s' :: t')) (recm A W Q' wbytes me (s' :: t'))).
  Proof.
    intros X X' E. rewrite <- (es_da_safety s t X), <- (es_da_safety s' t' X'), E. reflexivity.
  Qed.

  (** ES89: a property of histories that holds on [ExactRep] holds on the
      observation of every contract execution. *)
  Theorem da_to_es (Phi : hist -> Prop) : (forall E, ExactRep E -> Phi E) ->
    forall h, Exec A W Q' wbytes P mr h -> Phi (Obs h).
  Proof. intros H h X. exact (H _ (exec_exactrep h X)). Qed.
End Forward.

(** ** ES83: the contract layer, quantified over instances *)
Definition HContract (E : hist) : Prop :=
  exists (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop)
         (mr : mreader Q' A) (me : list A -> nat),
    faithful_tr wbytes view R P mr /\ accept_stable mr /\ MsgFaithful A W Q' wbytes P mr me /\
    (forall w, P w -> wbytes w <> []) /\ ReachE A W Q' wbytes P mr me E.

(** ** ES87: one fixed reader for every layer

    A byte is a pair [(a, b)].  The reader [umr] looks at the first byte
    it has: it consumes [a] bytes and reports the message end [b]
    ([ume]).  The writer writes its bytes as they are ([uid]).  With
    [PAny] every write is allowed (no contract); with [PLp] a write
    starts with [(n, n)], [n] its length, and the reader meets every
    contract ([ulp_contracts]). *)
Local Abbreviation UB := (nat * nat)%type.
Local Abbreviation UW := (list UB).

Definition umr : mreader unit UB := fun x =>
  match x with (a, _) :: _ => if a <=? length x then MAcc tt (skipn a x) false else MMore | [] => MMore end.
Definition ume (x : list UB) : nat := match x with (_, b) :: _ => b | [] => 0 end.
Definition uid (w : UW) : list UB := w.
Definition PAny (w : UW) : Prop := True.
Definition PLp (w : UW) : Prop := match w with (a, b) :: _ => a = length w /\ b = length w | [] => False end.

Local Abbreviation ReachAny := (ReachE UB UW unit uid PAny umr ume).
Local Abbreviation ReachLp := (ReachE UB UW unit uid PLp umr ume).

Lemma ulp_faithful : faithful_tr uid (fun _ => tt) (fun _ _ => True) PLp umr.
Proof.
  split; [intros q r c E; discriminate E|].
  intros w y q r c Pw E. split; [exact I|left].
  destruct w as [|[a b] w']; [contradiction|]. destruct Pw as (Ea & _). unfold uid in E.
  change (((a, b) :: w') ++ y) with ((a, b) :: (w' ++ y)) in E. unfold umr in E.
  assert (L : a <= length ((a, b) :: w' ++ y)) by (cbn [length] in Ea |- *; rewrite length_app; lia).
  apply Nat.leb_le in L. rewrite L in E. injection E as _ <- _.
  change ((a, b) :: w' ++ y) with (((a, b) :: w') ++ y). rewrite skipn_app, skipn_all2 by lia.
  replace (a - length ((a, b) :: w')) with 0 by lia. reflexivity.
Qed.

Lemma ulp_stable : accept_stable umr.
Proof.
  intros x z q r c E. destruct x as [|[a b] x']; [discriminate E|].
  unfold umr in *. destruct (Nat.leb_spec a (length ((a, b) :: x'))) as [L|_]; [|discriminate E].
  injection E as <- <- <-. unfold umr. cbn [app].
  match goal with |- context [a <=? ?m] => destruct (Nat.leb_spec a m) as [_|N] end;
    [|cbn [length] in *; rewrite length_app in N; lia].
  change ((a, b) :: x' ++ z) with (((a, b) :: x') ++ z). rewrite skipn_app.
  replace (a - length ((a, b) :: x')) with 0 by lia. reflexivity.
Qed.

Lemma ulp_msg : MsgFaithful UB UW unit uid PLp umr ume.
Proof. intros w y q r c Pw _. destruct w as [|[a b] w']; [contradiction|]. destruct Pw as (_ & Eb). exact Eb. Qed.

Lemma ulp_ne w : PLp w -> uid w <> [].
Proof. destruct w; [contradiction|]. intros _ E. discriminate E. Qed.

Theorem ulp_contracts :
  faithful_tr uid (fun _ => tt) (fun _ _ => True) PLp umr /\ accept_stable umr /\
  MsgFaithful UB UW unit uid PLp umr ume /\ (forall w, PLp w -> uid w <> []).
Proof. exact (conj ulp_faithful (conj ulp_stable (conj ulp_msg ulp_ne))). Qed.

(** *** The run: write everything, deliver everything, then read *)
Section Run.
  Variable P : UW -> Prop.
  Local Abbreviation SS := (St UB UW unit).
  Local Abbreviation Ex := (Exec UB UW unit uid P umr).
  Local Abbreviation rf := (recf UB UW unit).
  Local Abbreviation rm := (recm UB UW unit uid ume).

  Lemma run_writes ws : Forall P ws ->
    exists t, Ex (SS ws [] false 0 [] 0 false :: t) /\ rf (SS ws [] false 0 [] 0 false :: t) = [] /\
      rm (SS ws [] false 0 [] 0 false :: t) = [].
  Proof.
    induction ws as [|w ws IH] using rev_ind; intros F.
    - exists []. split; [apply XInit|split; reflexivity].
    - apply Forall_app in F as (F1 & F2). inversion F2 as [|? ? Pw _]; subst.
      destruct (IH F1) as (t & X & Ef & Em). exists (SS ws [] false 0 [] 0 false :: t).
      split; [|split; [rewrite recf_cons; exact Ef|rewrite recm_cons; exact Em]].
      apply (XStep _ _ _ _ _ _ _ _ (EWrite _ w) _ X). apply (SWrite _ _ _ uid P umr (SS ws [] false 0 [] 0 false) w Pw eq_refl).
  Qed.

  Variables (ws : list UW) (code : nat -> UB) (ce me : list nat).
  Local Abbreviation n := (length (carrier uid ws)).
  Hypotheses (F : Forall P ws) (Hcar : carrier uid ws = map code (seq 0 n)) (Lce : length ce = length me).
  Hypothesis HC : forall j, j < length me ->
    prev ce j < nth j me 0 /\ nth j me 0 <= nth j ce 0 /\ nth j ce 0 <= n /\
    code (prev ce j) = (nth j ce 0 - prev ce j, nth j me 0 - prev ce j).

  Lemma skipn_code (c : list UB) m p : c = map code (seq 0 m) -> p <= m ->
    firstn (m - p) (skipn p c) = map code (seq p (m - p)).
  Proof.
    intros -> L. assert (Es : seq 0 (p + (m - p)) = seq 0 p ++ seq p (m - p)) by (rewrite seq_app; reflexivity).
    replace (p + (m - p)) with m in Es by lia. rewrite Es, map_app, skipn_app.
    rewrite skipn_all2 by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq, Nat.sub_diag.
    cbn [skipn app Nat.add]. apply firstn_all2. rewrite length_map, length_seq. lia.
  Qed.

  Local Abbreviation str j := (SS ws [] false n (repeat tt j) (prev ce j) false).

  Lemma avail_str j : prev ce j <= n ->
    avail UB UW unit uid (str j) = map code (seq (prev ce j) (n - prev ce j)).
  Proof.
    intros L. unfold avail, wire. cbn [s_dlv s_pos s_fwd s_tail]. rewrite app_nil_r.
    exact (skipn_code (carrier uid ws) n (prev ce j) Hcar L).
  Qed.

  Lemma run_reads j : j <= length me ->
    exists t, Ex (str j :: t) /\ rf (str j :: t) = firstn j ce /\ rm (str j :: t) = firstn j me.
  Proof.
    induction j as [|j IH]; intros Lj.
    - destruct (run_writes ws F) as (t & X & Ef & Em). exists (SS ws [] false 0 [] 0 false :: t).
      split; [|split; [rewrite recf_cons; exact Ef|rewrite recm_cons; exact Em]].
      apply (XStep _ _ _ _ _ _ _ _ (EDeliver _ n) _ X). apply (SDeliver _ _ _ uid P umr (SS ws [] false 0 [] 0 false) n (Nat.le_0_l _)).
      unfold wire. cbn [s_fwd s_tail]. rewrite app_nil_r. lia.
    - destruct (IH ltac:(lia)) as (t & X & Ef & Em). destruct (HC j ltac:(lia)) as (H1 & H2 & H3 & H4).
      set (p := prev ce j) in *. set (a := nth j ce 0 - p). set (b := nth j me 0 - p).
      assert (Av : avail UB UW unit uid (str j) = (a, b) :: map code (seq (S p) (n - S p))).
      { rewrite avail_str by lia. fold p. replace (n - p) with (S (n - S p)) by lia. cbn [seq map]. rewrite H4. reflexivity. }
      assert (Mr : umr (avail UB UW unit uid (str j)) = MAcc tt (skipn a (avail UB UW unit uid (str j))) false).
      { rewrite Av. cbn [umr]. destruct (Nat.leb_spec a (length ((a, b) :: map code (seq (S p) (n - S p))))) as [_|N];
          [reflexivity|cbn in N; rewrite length_map, length_seq in N; lia]. }
      assert (La : length (avail UB UW unit uid (str j)) = n - p) by (rewrite avail_str by lia; fold p; rewrite length_map, length_seq; reflexivity).
      assert (Pos : p + (length (avail UB UW unit uid (str j)) - length (skipn a (avail UB UW unit uid (str j)))) = prev ce (S j)).
      { rewrite length_skipn, La. cbn [prev]. unfold a. lia. }
      assert (Stp : Step UB UW unit uid P umr (str j) (ERead _) (str (S j))).
      { rewrite <- repeat_snoc, <- Pos. exact (SReadAcc _ _ _ uid P umr (str j) tt _ false eq_refl Mr). }
      exists (str j :: t). split; [exact (XStep _ _ _ _ _ _ _ _ _ _ X Stp)|].
      rewrite recf_cons, recm_cons. cbn [s_got s_pos]. rewrite !repeat_length.
      replace (Nat.eqb (S j) j) with false by (symmetry; apply Nat.eqb_neq; lia).
      fold p. rewrite Ef, Em, (firstn_S_nth ce j 0), (firstn_S_nth me j 0) by lia. split; [reflexivity|].
      f_equal. f_equal. change (SS ws [] false n (repeat tt j) p false) with (str j). rewrite Av. cbn [ume]. unfold b. lia.
  Qed.

  Theorem run_exec : exists s t, Ex (s :: t) /\ s_fwd UB UW unit s = ws /\ rf (s :: t) = ce /\ rm (s :: t) = me.
  Proof.
    destruct (run_reads (length me) (le_n _)) as (t & X & Ef & Em). exists (str (length me)), t.
    split; [exact X|]. split; [reflexivity|]. rewrite Ef, Em, firstn_all, firstn_all2 by lia. split; reflexivity.
  Qed.
End Run.

(** *** Cutting a coded stream at the write ends *)
Definition chunk (code : nat -> UB) (cs : list nat) (i : nat) : UW := map code (seq (prev cs i) (nth i cs 0 - prev cs i)).
Definition chunks (code : nat -> UB) (cs : list nat) : list UW := map (chunk code cs) (seq 0 (length cs)).

Lemma carrier_chunks_firstn code cs : Incr cs -> forall k, k <= length cs ->
  carrier uid (firstn k (chunks code cs)) = map code (seq 0 (prev cs k)).
Proof.
  intros I k. induction k as [|k IH]; intros L; [reflexivity|].
  rewrite (firstn_S_nth _ k []) by (unfold chunks; rewrite length_map, length_seq; lia).
  unfold carrier in *. rewrite flat_map_app, IH by lia. unfold chunks. rewrite nth_map_seq by lia.
  cbn [flat_map]. rewrite app_nil_r. unfold uid, chunk. rewrite <- map_app. f_equal.
  pose proof (I k ltac:(lia)) as Ik. cbn [prev].
  assert (Es : seq 0 (prev cs k + (nth k cs 0 - prev cs k)) = seq 0 (prev cs k) ++ seq (prev cs k) (nth k cs 0 - prev cs k))
    by (rewrite seq_app; reflexivity).
  replace (prev cs k + (nth k cs 0 - prev cs k)) with (nth k cs 0) in Es by lia. symmetry. exact Es.
Qed.

Lemma length_chunks code cs : length (chunks code cs) = length cs.
Proof. unfold chunks. rewrite length_map, length_seq. reflexivity. Qed.

Lemma carrier_chunks code cs : Incr cs ->
  carrier uid (chunks code cs) = map code (seq 0 (length (carrier uid (chunks code cs)))).
Proof.
  intros I. rewrite <- (firstn_all (chunks code cs)), length_chunks, (carrier_chunks_firstn code cs I _ (le_n _)).
  rewrite length_map, length_seq. reflexivity.
Qed.

Lemma ncarrier_chunks code cs : Incr cs -> length (carrier uid (chunks code cs)) = prev cs (length cs).
Proof.
  intros I. rewrite <- (firstn_all (chunks code cs)), length_chunks, (carrier_chunks_firstn code cs I _ (le_n _)).
  rewrite length_map, length_seq. reflexivity.
Qed.

Lemma ends_chunks code cs : Incr cs -> SDH1.ends UB UW uid (chunks code cs) = cs.
Proof.
  intros I. unfold SDH1.ends. rewrite length_chunks. rewrite <- (map_nth_id cs) at 2. apply map_ext_in.
  intros k Hk. apply in_seq in Hk. unfold cum. rewrite (carrier_chunks_firstn code cs I (S k) ltac:(lia)).
  rewrite length_map, length_seq. reflexivity.
Qed.

(** The byte placed at the start of message [j]: what to consume and
    where the message ends, relative to that start. *)
Definition code_of (ce me : list nat) (p : nat) : UB :=
  match find (fun j => prev ce j =? p) (seq 0 (length ce)) with
  | Some j => (nth j ce 0 - p, nth j me 0 - p)
  | None => (0, 0)
  end.

Lemma code_of_at ce me j : (forall j, j < length ce -> prev ce j < nth j ce 0) -> j < length ce ->
  code_of ce me (prev ce j) = (nth j ce 0 - prev ce j, nth j me 0 - prev ce j).
Proof.
  intros H L. unfold code_of. destruct (find _ _) as [j'|] eqn:Ef.
  - apply find_some in Ef as (Hin & Heq). apply in_seq in Hin. apply Nat.eqb_eq in Heq.
    destruct (Nat.lt_trichotomy j j') as [Lt|[->|Lt]]; [|reflexivity|].
    + pose proof (prev_strict ce H j j' Lt ltac:(lia)). lia.
    + pose proof (prev_strict ce H j' j Lt ltac:(lia)). lia.
  - exfalso. assert (Hin : In j (seq 0 (length ce))) by (apply in_seq; lia).
    pose proof (find_none _ _ Ef j Hin) as N. cbn beta in N. rewrite Nat.eqb_refl in N. discriminate N.
Qed.

(** ** ES83/ES85: the configuration layer is [H1Rep] *)
Theorem h1rep_cfg E : H1Rep E <-> exists cs hs ce me gs, UWF cs hs /\ DWF ce me gs /\ InRange cs me /\ ev cs ce me = E.
Proof.
  split.
  - intros H. destruct (h1rep_of E H) as (U & D & R & Ev). exists (cs_of E), (cs_of E), (ce_of E), (me_of E), (me_of E). auto.
  - intros (cs & hs & ce & me & gs & U & D & R & <-). exact (ev_h1rep _ _ _ _ _ U D R).
Qed.

Lemma ce_of_bound E j : H1Rep E -> j < length (recvs E) -> nth j (ce_of E) 0 <= length (tags E).
Proof.
  intros (_ & H2 & _) L. unfold ce_of. rewrite nth_map_seq by exact L.
  destruct (nth_error (recvs E) (S j)) as [r'|] eqn:E'.
  - destruct (H2 _ _ E') as (a & l & Ll & -> & B). rewrite hd_seq by exact Ll. lia.
  - assert (Ej : nth_error (recvs E) j = Some (nth j (recvs E) [])) by (apply nth_error_nth'; exact L).
    destruct (H2 _ _ Ej) as (a & l & Ll & Er & B). rewrite Er, hd_seq, length_seq by exact Ll. exact B.
Qed.

(** ** ES87: reverse reachability *)

(** Every [H1Rep] history is reached by the fixed reader [umr] without
    any write contract, by an execution whose configuration is well
    formed. *)
Theorem h1rep_reach_any E : H1Rep E ->
  exists h, Exec UB UW unit uid PAny umr h /\ ObserveExec UB UW unit uid ume h = E /\ CfgWF UB UW unit uid ume h.
Proof.
  intros H. pose proof H as (Hs & _). destruct Hs as (cs0 & Sd).
  destruct (h1rep_of E H) as (U & D & R & Ev). pose proof (cs_of_eq _ _ Sd) as Ecs.
  set (cs := cs_of E) in *. set (ce := ce_of E) in *. set (me := me_of E) in *.
  destruct U as (I & _). destruct D as (Lce & _ & D).
  assert (Ice : forall j, j < length ce -> prev ce j < nth j ce 0) by (intros j Lj; destruct (D j ltac:(lia)); unfold ms in *; lia).
  assert (Lme : length me = length (recvs E)) by (unfold me, me_of; rewrite length_map; reflexivity).
  assert (Nt : length (tags E) = prev cs (length cs)).
  { destruct Sd as (_ & _ & Et). rewrite Et, Ecs. unfold tags_of. apply blocks_len; [rewrite <- Ecs; exact I|lia]. }
  destruct (run_exec PAny (chunks (code_of ce me) cs) (code_of ce me) ce me) as (s & t & X & Ew & Ef & Em).
  - apply Forall_forall. intros w _. exact Logic.I.
  - exact (carrier_chunks _ cs I).
  - exact Lce.
  - intros j Lj. destruct (D j Lj) as (D1 & D2). unfold ms in D1.
    split; [lia|]. split; [lia|]. split.
    + rewrite ncarrier_chunks by exact I. rewrite <- Nt. apply ce_of_bound; [exact H|lia].
    + apply code_of_at; [exact Ice|lia].
  - exists (s :: t). split; [exact X|]. split.
    + cbn [ObserveExec]. rewrite Ew, Ef, Em, ends_chunks by exact I. exact Ev.
    + cbn [CfgWF]. rewrite Ew, Ef, Em, ends_chunks by exact I. destruct (h1rep_of E H) as (U' & D' & R' & _). auto.
Qed.

(** Every [ExactRep] history is reached by the one instance [umr] with
    [PLp], which meets every contract. *)
Theorem exactrep_reach_lp E : ExactRep E -> ReachLp E.
Proof.
  intros (cs & k & Sd & Lk & Er). rewrite (exactrep_ev E cs k Sd Lk Er). destruct Sd as (I & _).
  set (c := firstn k cs).
  assert (Lc : length c = k) by (unfold c; rewrite length_firstn; lia).
  destruct (run_exec PLp (chunks (code_of cs cs) cs) (code_of cs cs) c c) as (s & t & X & Ew & Ef & Em).
  - apply Forall_forall. intros w Hw. unfold chunks in Hw. apply in_map_iff in Hw as (i & <- & Hi). apply in_seq in Hi.
    pose proof (I i ltac:(lia)) as Ii. unfold chunk. cbn [Nat.add] in Hi.
    replace (nth i cs 0 - prev cs i) with (S (nth i cs 0 - prev cs i - 1)) by lia. cbn [seq map].
    rewrite (code_of_at cs cs i I ltac:(lia)). cbn [PLp length]. rewrite length_map, length_seq. lia.
  - exact (carrier_chunks _ cs I).
  - reflexivity.
  - intros j Lj. rewrite Lc in Lj. unfold c. rewrite !prev_firstn, !nth_firstn_lt by lia.
    pose proof (I j ltac:(lia)) as Ij. split; [lia|]. split; [lia|]. split.
    + rewrite ncarrier_chunks by exact I. pose proof (prev_mono cs I (S j) (length cs) ltac:(lia) ltac:(lia)). cbn [prev] in *. lia.
    + apply code_of_at; [exact I|lia].
  - exists (s :: t). split; [exact X|]. cbn [ObserveExec]. rewrite Ew, Ef, Em, ends_chunks by exact I. reflexivity.
Qed.

(** ES85/ES87: the contract layer, as a set of histories, is [ExactRep]. *)
Theorem contract_layer E : HContract E <-> ExactRep E.
Proof.
  split.
  - intros (A & W & Q & Q' & wbytes & view & R & P & mr & me & Hf & Hs & Hmf & Hne & h & X & <-).
    exact (exec_exactrep A W Q Q' wbytes view R P mr Hf Hs me Hmf Hne h X).
  - intros H. exists UB, UW, unit, unit, uid, (fun _ => tt), (fun _ _ => True), PLp, umr, ume.
    destruct ulp_contracts as (C1 & C2 & C3 & C4). split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
    split; [exact C4|]. exact (exactrep_reach_lp E H).
Qed.

(** The quantifiers: one fixed instance meets the contracts and reaches
    exactly the [ExactRep] histories. *)
Theorem ulp_uniform :
  (faithful_tr uid (fun _ => tt) (fun _ _ => True) PLp umr /\ accept_stable umr /\
   MsgFaithful UB UW unit uid PLp umr ume /\ (forall w, PLp w -> uid w <> [])) /\
  forall E, ReachLp E <-> ExactRep E.
Proof.
  split; [exact ulp_contracts|]. intros E. split; [|exact (exactrep_reach_lp E)].
  intros (h & X & <-). destruct ulp_contracts as (C1 & C2 & C3 & C4).
  exact (exec_exactrep UB UW unit unit uid (fun _ => tt) (fun _ _ => True) PLp umr C1 C2 ume C3 C4 h X).
Qed.

(** ES85/ES87: [H1Rep] is the fixed-reader layer without contracts,
    restricted to well-formed configurations. *)
Theorem h1rep_layer E : H1Rep E <->
  exists h, Exec UB UW unit uid PAny umr h /\ ObserveExec UB UW unit uid ume h = E /\ CfgWF UB UW unit uid ume h.
Proof.
  split; [exact (h1rep_reach_any E)|]. intros (h & _ & <- & W). destruct h as [|s t]; [contradiction W|].
  destruct W as (U & D & R). exact (ev_h1rep _ _ _ _ _ U D R).
Qed.

(** ES89: properties of observations move back to histories. *)
Theorem es_to_da (Phi : hist -> Prop) :
  (forall h, Exec UB UW unit uid PLp umr h -> Phi (ObserveExec UB UW unit uid ume h)) -> forall E, ExactRep E -> Phi E.
Proof. intros H E X. destruct (exactrep_reach_lp E X) as (h & Xh & <-). exact (H h Xh). Qed.

Theorem es_to_da_h1 (Phi : hist -> Prop) :
  (forall h, Exec UB UW unit uid PAny umr h -> CfgWF UB UW unit uid ume h -> Phi (ObserveExec UB UW unit uid ume h)) ->
  forall E, H1Rep E -> Phi E.
Proof. intros H E X. destruct (h1rep_reach_any E X) as (h & Xh & <- & W). exact (H h Xh W). Qed.

(** ES89, the DA side of the square: [ExactRep] histories are safe. *)
Theorem exactrep_evsafe E : ExactRep E -> EvSafe E.
Proof.
  intros X. apply (es_to_da EvSafe); [|exact X]. intros h Xh. destruct ulp_contracts as (C1 & C2 & C3 & C4).
  exact (exec_evsafe UB UW unit unit uid (fun _ => tt) (fun _ _ => True) PLp umr C1 C2 ume C3 C4 h Xh).
Qed.
