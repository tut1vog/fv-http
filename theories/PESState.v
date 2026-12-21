(** * PES-II-B (PES21-PES29): contracts for stateful readers

    PES-I ([PESH1]) and PES-II-A ([PESWriter]) prove single-hop safety for a
    back end whose reader is one function [impl_mr I] used at every read:
    [ExecH1 I L] is [SDMsg.Exec] for the fixed reader [impl_mr I].  This
    file lets the reader carry a state, given as a P3 object ([P3Core.SP]
    on the HTTP events of [P3Embed]), and proves the same conclusions for
    every execution in which the reader's state moves along that object.

    - PES21 (audit) [pes21_not_h1]: a stateful execution that no fixed
      reader explains.  [two_req q] reads its first request with [spec q]
      and closes the connection after its second one (a per-connection
      request limit).  An execution reads the same bytes twice, keeps the
      connection open the first time and closes it the second time, so
      its projection is [ExecH1 I L'] for no [I] and no [L'], and
      [ExecFB F B] for no front end and back end ([pes21_not_fb]):
      [pes09_h1] and [pes18] say nothing about it.
    - PES22 [Graph], [LocalC], [SContract]: the stateful contract.  A
      reader state [s] satisfies the local contract when its transitions
      follow one parser [M] with the Profile v1 contract of the profile
      [prof s].  [SContract P prof b] is the inductive form: some [J] holds
      initially, is preserved by every continuing P3 step ([P3Core.CStep]),
      and implies the local contract and [PBelow (prof s) b].  The
      reachable states are P3's own [Live] set.
    - PES23 [prof], [Tighten], [tighten_below]: the reference Profile is a
      function of the reader state.  Different states may have different
      profiles; the one condition shared by the whole execution is a
      single bound [b] (with [CompatB b L]).  A transition constraint such
      as [Tighten] (a step never widens the profile) reduces the shared
      bound to the initial states.
    - PES24 [scontract_live], [scontract_iff]: invariant preservation.
      [SContract] holds exactly when every live state satisfies the local
      contract below [b] ([INVCore.ind_invariant]; the converse takes
      [J := Live]).
    - PES25 [live_faithful], [live_reads]: on every live state the
      reader is faithful ([faithful_tr]), stable and discards nothing
      ([NoDiscard]); a transition that accepts a write of [L] followed by
      anything returns that write's view and leaves exactly the rest.
    - PES26 [live_accept_stable], [live_reject_stable], [keep1_contract],
      [cross_state_unstable]: acceptance is stable within a state and is
      not stable across a state change: [keep1 strict] satisfies the
      stateful contract and accepts on one live state what it rejects on
      another.  The execution semantics needs stability only within a
      state, because a read that needs more input leaves the reader state
      as it is ([sstep_state]).
    - PES27 [SStep], [SExec], [sexec_live], [sstep_h1], [pes27]: the
      stateful execution.  Its state is a trace state of [CompTrace] with
      a reader state; a non-read event is a [CompTrace.Step]; a read takes
      one P3 transition on the bytes in hand and moves to the new reader
      state when the output lets the reader go on ([goes_on hcont]).
      Every reader state of an execution is [Live]; every step projects to
      a [CompTrace.Step] under the reader the current state's local
      contract names, so the projection is a run of the existing H1 trace
      semantics with a reader that may change at reads.
    - PES28 [SDSafeSt], [sexec_facts], [pes28]: single-hop SD safety.
      Under [SContract] and [CompatB b L], the last state of every
      execution satisfies the SD v1.0 conclusions: prefix, [ProvFree],
      [HopSI], [Exclusive], no [BoundaryViolation], on the consumption
      record ([recf]).  [pes28_two_req]: the execution of PES21 is an
      instance.
    - PES29 [stateless_exec], [exec_stateless], [pes29], [pes29_sd]: the
      stateless special case.  For [of_parser I] the stateful executions
      are exactly the [ExecH1 I L] executions (both directions);
      [SContract] for [of_parser I] is [PContract I b] up to the profile
      bound; and [SDSafeH1 I] implies [SDSafeSt] (the message record of
      [pes09_h1] is the consumption record); [pes29_via_pes28]: PES09's
      safety obtained through the stateful theorem.  [pes29_writer]: PES18
      with a stateful back end.

    Boundaries: the conclusion is safety only (a reader that refuses
    everything is an instance, [PESH1.pes_vacuous]); [Graph] asks the
    reader of a state to be deterministic, so a nondeterministic P3
    object is covered only through a deterministic refinement; the
    states a read that needs more input could move to are not covered.
    Model only: that a real program behaves as such a P3 object is the
    separate obligation of profile coverage.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSD PESH1 PESWriter INVCore P3Core P3Embed.
Import ListNotations.

Local Abbreviation St := (st byte qwrite V).
Local Abbreviation ERd := (ERead qwrite).

Definition avl (s : St) : bytes := avail byte qwrite V qw_bytes s.
Definition HStep (L : lang) (mr : mreader V byte) : St -> ev qwrite -> St -> Prop :=
  CompTrace.Step byte qwrite V qw_bytes L mr.
Definition CInv (L : lang) (s : St) : Prop := CompTrace.Inv byte qwrite V V qw_bytes qw_view eq L s.

(** The reader that returns one fixed outcome: a single read seen as a
    reader. *)
Lemma ev_read_dec (e : ev qwrite) : {e = ERd} + {e <> ERd}.
Proof. destruct e; [right|right|right|left|right]; try reflexivity; discriminate. Qed.

Definition omr (o : outcome) : mreader V byte := impl_mr (fun _ => o).

(** ** PES22, PES23: the contract *)
Section Contract.
  Variable P : HP3.

  (** The transitions of state [s] follow the parser [M]. *)
  Definition Graph (s : sp_st P) (M : Coverage.parser) : Prop :=
    forall x o s', sp_step P s x o s' -> M x = o.

  (** The local contract of a state: its reader is an implementation with
      the Profile v1 contract of the state's reference profile. *)
  Definition LocalC (prof : sp_st P -> Profile) (s : sp_st P) : Prop :=
    exists M, PContract M (prof s) /\ Graph s M.

  Definition SLive : sp_st P -> Prop := Live hcont P.

  (** Init => J, J and a continuing step => J, J => local contract below
      the shared bound [b]. *)
  Definition SContract (prof : sp_st P -> Profile) (b : Profile) : Prop :=
    exists J : sp_st P -> Prop,
      (forall s, sp_init P s -> J s) /\
      (forall s e s', J s -> CStep hcont P s e s' -> J s') /\
      (forall s, J s -> LocalC prof s /\ PBelow (prof s) b).

  (** A transition constraint: a continuing step never widens the
      reference profile. *)
  Definition Tighten (prof : sp_st P -> Profile) : Prop :=
    forall s e s', SLive s -> CStep hcont P s e s' -> PBelow (prof s') (prof s).

  Theorem tighten_below prof b : Tighten prof -> (forall s, sp_init P s -> PBelow (prof s) b) ->
    forall s, SLive s -> PBelow (prof s) b.
  Proof.
    intros T I0 s L. induction L as [s Is|s e s' L IH St].
    - exact (I0 s Is).
    - exact (pbelow_trans _ _ _ (T s e s' L St) IH).
  Qed.

  (** ** PES24: invariant preservation *)
  Theorem scontract_live prof b : SContract prof b -> forall s, SLive s -> LocalC prof s /\ PBelow (prof s) b.
  Proof.
    intros (J & Ji & Jp & Jl) s L. apply Jl.
    exact (ind_invariant (sp_st P) (bytes * outcome) (sp_init P) (CStep hcont P) J
             (conj Ji Jp) s L).
  Qed.

  Theorem scontract_iff prof b : SContract prof b <-> forall s, SLive s -> LocalC prof s /\ PBelow (prof s) b.
  Proof.
    split; [apply scontract_live|]. intros H. exists SLive. split; [|split].
    - intros s Is. exact (RInit _ _ _ _ s Is).
    - intros s e s' L St. exact (RNext _ _ _ _ s e s' L St).
    - exact H.
  Qed.

  (** ** PES25: faithfulness on the live states *)
  Theorem live_faithful prof b L s : SContract prof b -> CompatB b L -> SLive s ->
    exists M, Graph s M /\ PContract M b /\
      faithful_tr qw_bytes qw_view eq L (impl_mr M) /\ accept_stable (impl_mr M) /\
      NoDiscard byte qwrite V qw_bytes L (impl_mr M).
  Proof.
    intros C Cb Ls. destruct (scontract_live prof b C s Ls) as ((M & Pc & G) & Bl).
    pose proof (pcontract_up M (prof s) b Bl Pc) as (Wf & Ct).
    exists M. split; [exact G|]. split; [exact (conj Wf Ct)|].
    split; [exact (pes_faithful M b L Ct Cb)|]. split; [exact (pes_stable M Wf)|].
    intros w y v r c Lw E. exact (proj2 (pes_nodiscard M b L Ct Cb w y v r c Lw E)).
  Qed.

  Theorem live_reads prof b L s w y r rest c s' : SContract prof b -> CompatB b L -> SLive s -> L w ->
    sp_step P s (qw_bytes w ++ y) (OAccept r rest c) s' ->
    (req_method r, req_target r, req_body r) = qw_view w /\ rest = y.
  Proof.
    intros C Cb Ls Lw St. destruct (live_faithful prof b L s C Cb Ls) as (M & G & (_ & Ct) & _).
    pose proof (G _ _ _ St) as E.
    assert (E' : impl_mr M (qw_bytes w ++ y) = MAcc (req_method r, req_target r, req_body r) rest c)
      by (unfold impl_mr; rewrite E; reflexivity).
    exact (pes_nodiscard M b L Ct Cb w y _ rest c Lw E').
  Qed.

  (** ** PES26: stability within a state *)
  Theorem live_accept_stable prof b s x z r rest c o s1 s2 : SContract prof b -> SLive s ->
    sp_step P s x (OAccept r rest c) s1 -> sp_step P s (x ++ z) o s2 -> o = OAccept r (rest ++ z) c.
  Proof.
    intros C Ls S1 S2. destruct (scontract_live prof b C s Ls) as ((M & ((_ & _ & [Sa _]) & _) & G) & _).
    rewrite <- (G _ _ _ S2). exact (Sa _ _ _ _ _ (G _ _ _ S1)).
  Qed.

  Theorem live_reject_stable prof b s x z n o s1 s2 : SContract prof b -> SLive s ->
    sp_step P s x (OReject n) s1 -> sp_step P s (x ++ z) o s2 -> o = OReject n.
  Proof.
    intros C Ls S1 S2. destruct (scontract_live prof b C s Ls) as ((M & ((_ & _ & [_ Sr]) & _) & G) & _).
    rewrite <- (G _ _ _ S2). exact (Sr _ _ _ (G _ _ _ S1)).
  Qed.

  (** ** PES27: the stateful execution *)
  Inductive SStep (L : lang) : St * sp_st P -> ev qwrite -> St * sp_st P -> Prop :=
  | SOther s r e s' : e <> ERd -> HStep L (fun _ => MMore) s e s' -> SStep L (s, r) e (s', r)
  | SRead s r o r' s' : sp_step P r (avl s) o r' -> HStep L (omr o) s ERd s' ->
      SStep L (s, r) ERd (s', if goes_on hcont o then r' else r).

  Inductive SExec (L : lang) : list (St * sp_st P) -> Prop :=
  | SXInit r : sp_init P r -> SExec L [(CompTrace.init byte qwrite V, r)]
  | SXStep x h e x' : SExec L (x :: h) -> SStep L x e x' -> SExec L (x' :: x :: h).

  Lemma sexec_inv L x' x h : SExec L (x' :: x :: h) -> SExec L (x :: h) /\ exists e, SStep L x e x'.
  Proof. intros X. inversion X; subst. split; [assumption|eexists; eassumption]. Qed.

  Theorem sstep_live L s r e s' r' : SLive r -> SStep L (s, r) e (s', r') -> SLive r'.
  Proof.
    intros Lr St. inversion St as [s1 r1 e1 s1' _ _ E1 E2 E3|s1 r1 o r1' s1' Sp _ E1 E2 E3]; subst; [exact Lr|].
    unfold goes_on. destruct (hcont o) eqn:Ho; [|exact Lr].
    apply (RNext _ _ _ _ r (avl s, o) r1' Lr). split; [exact Sp|]. cbn. rewrite Ho. discriminate.
  Qed.

  (** PES26: the reader state changes only at a read whose output lets
      the reader go on; a read that needs more input, a rejection and a
      closing acceptance leave it as it is. *)
  Theorem sstep_state L s r e s' r' : SStep L (s, r) e (s', r') ->
    r' = r \/ (e = ERd /\ exists o, sp_step P r (avl s) o r' /\ hcont o <> None).
  Proof.
    intros St. inversion St as [s1 r1 e1 s1' _ _ E1 E2 E3|s1 r1 o r1' s1' Sp _ E1 E2 E3]; subst; [left; reflexivity|].
    unfold goes_on. destruct (hcont o) eqn:Ho; [|left; reflexivity].
    right. split; [reflexivity|]. exists o. split; [exact Sp|]. rewrite Ho. discriminate.
  Qed.

  (** Every reader state of an execution is a live state of the P3
      object. *)
  Theorem sexec_live L h : SExec L h -> forall s r, In (s, r) h -> SLive r.
  Proof.
    induction 1 as [ri Ir|[s0 r0] h e [s1 r1] X IH St]; intros s r Hin.
    - destruct Hin as [E|[]]. injection E as _ <-. exact (RInit _ _ _ _ ri Ir).
    - destruct Hin as [E|Hin]; [|exact (IH s r Hin)].
      injection E as <- <-. exact (sstep_live L s0 r0 e s1 r1 (IH s0 r0 (or_introl eq_refl)) St).
  Qed.

  (** A step of the H1 trace semantics does not look at the reader except
      on a read, and there only at the bytes in hand. *)
  Lemma hstep_ext L mr1 mr2 s e s' : (e = ERd -> mr1 (avl s) = mr2 (avl s)) -> HStep L mr1 s e s' -> HStep L mr2 s e s'.
  Proof.
    intros H St. unfold avl in H. destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d H1 H2|s q r c B E|s B E|s|s B E].
    - apply SWrite; assumption.
    - apply SAbort; assumption.
    - apply SDeliver; assumption.
    - apply SReadAcc; [exact B|]. rewrite <- (H eq_refl). exact E.
    - apply SReadRej; [exact B|]. rewrite <- (H eq_refl). exact E.
    - apply SBClose.
    - apply SReadMore; [exact B|]. rewrite <- (H eq_refl). exact E.
  Qed.

  (** Each step projects to a step of [CompTrace] under the reader of the
      current state. *)
  Theorem sstep_h1 L s r e s' r' M : Graph r M -> SStep L (s, r) e (s', r') -> HStep L (impl_mr M) s e s'.
  Proof.
    intros G St. inversion St as [s1 r1 e1 s1' Ne Hs E1 E2 E3|s1 r1 o r1' s1' Sp Hs E1 E2 E3]; subst.
    - apply (hstep_ext L (fun _ => MMore)); [intros Ee; contradiction|exact Hs].
    - apply (hstep_ext L (omr o)); [|exact Hs]. intros _. unfold omr, impl_mr. rewrite (G _ _ _ Sp). reflexivity.
  Qed.

  Theorem pes27 prof b L x' x h : SContract prof b -> SExec L (x' :: x :: h) ->
    SLive (snd x) /\ SLive (snd x') /\
    exists M e, PContract M (prof (snd x)) /\ HStep L (impl_mr M) (fst x) e (fst x').
  Proof.
    intros C X. destruct (sexec_inv L x' x h X) as (X0 & e & St). destruct x as [s r], x' as [s' r'].
    pose proof (sexec_live L _ X0 s r (or_introl eq_refl)) as Lr.
    split; [exact Lr|]. split; [exact (sstep_live L s r e s' r' Lr St)|].
    destruct (scontract_live prof b C r Lr) as ((M & Pc & G) & _).
    exists M, e. split; [exact Pc|]. exact (sstep_h1 L s r e s' r' M G St).
  Qed.
End Contract.

(** ** PES28: single-hop SD safety *)

Local Abbreviation recfS := (recf byte qwrite V).
Local Abbreviation cumS := (cum byte qwrite qw_bytes).
Local Abbreviation endsS := (ends byte qwrite qw_bytes).

(** The H1 hop on the consumption record. *)
Definition shop (s : St) (h : list St) : hop nat :=
  Hop (h1_w (endsS (s_fwd _ _ _ s))) (h1_r (recfS h) (recfS h)).

Definition SDSafeSt (s : St) (h : list St) : Prop :=
  prefix_by eq (s_got _ _ _ s) (map qw_view (s_fwd _ _ _ s)) /\
  ProvFree P_h1 (SDCarrier.ctrace (endsS (s_fwd _ _ _ s)) (recfS h)) /\
  HopSI (shop s h) /\ Exclusive (hr (shop s h)) /\ ~ BoundaryViolation (shop s h).

(** The record facts: the [j]-th consumption ends at the end of the
    [j]-th write. *)
Definition Facts (s : St) (rf : list nat) : Prop :=
  length rf = length (s_got _ _ _ s) /\
  forall j, j < length (s_got _ _ _ s) -> nth j rf 0 = cumS (s_fwd _ _ _ s) (S j).

Section Commit.
  Variables (L : lang) (mr : mreader V byte).
  Hypotheses (Hf : faithful_tr qw_bytes qw_view eq L mr) (Hs : accept_stable mr)
             (Hn : NoDiscard byte qwrite V qw_bytes L mr).

  Lemma commit_exact s q r c : CInv L s -> s_bclosed _ _ _ s = false -> mr (avl s) = MAcc q r c ->
    s_pos _ _ _ s + (length (avl s) - length r) = cumS (s_fwd _ _ _ s) (S (length (s_got _ _ _ s))).
  Proof.
    intros I B E. pose proof I as I'.
    destruct (read_next _ _ _ _ qw_bytes qw_view eq L mr Hf Hs s q r c I' B E) as (pre & w & post & Ef & Lp & _ & _).
    destruct I as (I0 & _ & I2 & _). specialize (I2 B).
    assert (Pw : L w) by (rewrite Ef in I0; apply Forall_app in I0 as [_ I0]; inversion I0; assumption).
    assert (F : firstn (length (s_got _ _ _ s)) (pre ++ w :: post) = pre)
      by (rewrite <- Lp, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
    assert (F1 : firstn (S (length (s_got _ _ _ s))) (pre ++ w :: post) = pre ++ [w]).
    { rewrite <- Lp, firstn_app, firstn_all2 by lia. replace (S (length pre) - length pre) with 1 by lia. reflexivity. }
    assert (Sk : skipn (s_pos _ _ _ s) (wire _ _ _ qw_bytes s) = qw_bytes w ++ (carrier qw_bytes post ++ s_tail _ _ _ s)).
    { unfold wire. rewrite I2, Ef, F. unfold carrier. rewrite flat_map_app, <- app_assoc, skipn_len_app.
      cbn [flat_map]. rewrite <- app_assoc. reflexivity. }
    set (z := skipn (s_dlv _ _ _ s - s_pos _ _ _ s) (skipn (s_pos _ _ _ s) (wire _ _ _ qw_bytes s))).
    assert (Ez : avl s ++ z = qw_bytes w ++ (carrier qw_bytes post ++ s_tail _ _ _ s)).
    { unfold z, avl, avail. rewrite firstn_skipn. exact Sk. }
    pose proof (Hs _ z _ _ _ E) as E'. rewrite Ez in E'.
    pose proof (Hn w _ _ _ _ Pw E') as Hr.
    pose proof (f_equal (@length byte) Ez) as Lz. rewrite !length_app in Lz.
    apply (f_equal (@length byte)) in Hr. rewrite !length_app in Hr.
    assert (Cum : cumS (s_fwd _ _ _ s) (S (length (s_got _ _ _ s))) = s_pos _ _ _ s + length (qw_bytes w)).
    { unfold cum. rewrite I2, Ef, F, F1. unfold carrier. rewrite flat_map_app, length_app. cbn. rewrite app_nil_r. reflexivity. }
    rewrite Cum. lia.
  Qed.

  Lemma step_facts s e s' rf : CInv L s -> HStep L mr s e s' -> Facts s rf ->
    Facts s' (if Nat.eqb (length (s_got _ _ _ s')) (length (s_got _ _ _ s)) then rf else rf ++ [s_pos _ _ _ s']).
  Proof.
    unfold Facts. intros I St (Lf & H). pose proof I as (_ & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
    destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
      cbn [s_got s_fwd s_pos] in *; rewrite ?Nat.eqb_refl.
    - split; [exact Lf|]. intros j Lj. change (j < length (s_got _ _ _ s)) in Lj.
      change (nth j rf 0 = cumS (s_fwd _ _ _ s ++ [w]) (S j)). rewrite (cum_app _ _ qw_bytes) by lia. exact (H j Lj).
    - exact (conj Lf H).
    - exact (conj Lf H).
    - destruct (Nat.eqb_spec (length (s_got _ _ _ s ++ [q])) (length (s_got _ _ _ s))) as [Eq|_];
        [rewrite length_app in Eq; cbn in Eq; lia|].
      pose proof (commit_exact s q r c I B E) as C.
      rewrite length_app. cbn [length]. split; [rewrite length_app; cbn; lia|].
      intros j Lj. rewrite length_app in Lj. cbn [length] in Lj. destruct (Nat.eq_dec j (length (s_got _ _ _ s))) as [->|N].
      + rewrite app_nth2 by lia. rewrite Lf, Nat.sub_diag. exact C.
      + rewrite app_nth1 by lia. apply H. lia.
    - exact (conj Lf H).
    - exact (conj Lf H).
    - exact (conj Lf H).
  Qed.
End Commit.

(** The SD conclusions follow from the record facts alone. *)
Lemma facts_sd L s rf : Forall L (s_fwd _ _ _ s) -> (forall w, L w -> qw_bytes w <> []) ->
  length (s_got _ _ _ s) <= length (s_fwd _ _ _ s) -> Facts s rf ->
  ProvFree P_h1 (SDCarrier.ctrace (endsS (s_fwd _ _ _ s)) rf) /\
  HopSI (Hop (h1_w (endsS (s_fwd _ _ _ s))) (h1_r rf rf)) /\
  Exclusive (hr (Hop (h1_w (endsS (s_fwd _ _ _ s))) (h1_r rf rf))) /\
  ~ BoundaryViolation (Hop (h1_w (endsS (s_fwd _ _ _ s))) (h1_r rf rf)).
Proof.
  intros Fw Ne Lg (Lf & H).
  assert (Ms : forall j, j < length (s_got _ _ _ s) -> ms rf j = cumS (s_fwd _ _ _ s) j).
  { intros j Lj. unfold ms. destruct j as [|k]; [reflexivity|]. cbn [prev]. apply H. lia. }
  assert (PF : ProvFree P_h1 (SDCarrier.ctrace (endsS (s_fwd _ _ _ s)) rf)).
  { apply h1_no_desync_provfree; [exact (ends_incr _ _ qw_bytes L _ Ne Fw)|].
    intros (j & Lj & N). apply N. rewrite Lf in Lj.
    rewrite (nth_error_nth' _ 0) by lia. rewrite (ends_nth _ _ qw_bytes) by lia. f_equal. exact (H j Lj). }
  assert (SI : HopSI (Hop (h1_w (endsS (s_fwd _ _ _ s))) (h1_r rf rf))).
  { intros m Hm. unfold h1_r in Hm. cbn [hr] in Hm. apply in_map_iff in Hm as (j & <- & Ij). apply in_seq in Ij.
    rewrite Lf in Ij. pose proof (Ms j ltac:(lia)) as E1. pose proof (H j ltac:(lia)) as E2.
    exists (WM j (prev (endsS (s_fwd _ _ _ s)) j) (iv (prev (endsS (s_fwd _ _ _ s)) j) (nth j (endsS (s_fwd _ _ _ s)) 0))).
    split.
    - unfold h1_w. cbn. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. rewrite length_ends'. lia.
    - assert (Lw : j < length (s_fwd _ _ _ s)) by lia.
      rewrite prev_ends_cum by lia. rewrite (nth_error_nth _ _ _ (ends_nth _ _ qw_bytes (s_fwd _ _ _ s) j Lw)).
      split; cbn [r_anchor w_anchor r_foot w_foot]; [exact E1|]. intros u Hu. rewrite E1, E2 in Hu. exact Hu. }
  assert (XB : Exclusive (hr (Hop (h1_w (endsS (s_fwd _ _ _ s))) (h1_r rf rf)))).
  { cbn [hr]. intros j k a b' Ea Eb E. unfold h1_r in Ea, Eb. rewrite nth_error_map in Ea, Eb.
    destruct (nth_error (List.seq 0 (length rf)) j) as [j'|] eqn:Ej; [|discriminate Ea].
    destruct (nth_error (List.seq 0 (length rf)) k) as [k'|] eqn:Ek; [|discriminate Eb].
    rewrite nth_error_seq in Ej, Ek. rewrite Lf in Ej, Ek.
    destruct (Nat.ltb_spec j (length (s_got _ _ _ s))) as [Lj|]; [|discriminate Ej].
    destruct (Nat.ltb_spec k (length (s_got _ _ _ s))) as [Lk|]; [|discriminate Ek].
    injection Ej as <-. injection Ek as <-. injection Ea as <-. injection Eb as <-. cbn [r_anchor] in E.
    rewrite (Ms j Lj), (Ms k Lk) in E.
    destruct (Nat.lt_trichotomy j k) as [Lt|[->|Lt]]; [|reflexivity|].
    - pose proof (cum_strict _ _ qw_bytes L _ Ne Fw j k Lt ltac:(lia)). lia.
    - pose proof (cum_strict _ _ qw_bytes L _ Ne Fw k j Lt ltac:(lia)). lia. }
  split; [exact PF|]. split; [exact SI|]. split; [exact XB|].
  intros BV. apply (proj1 (bv_excl _ XB) BV), SI.
Qed.

Section Safety.
  Variables (P : HP3) (prof : sp_st P -> Profile) (b : Profile) (L : lang).
  Hypotheses (C : SContract P prof b) (Cb : CompatB b L).

  Theorem sexec_facts h : SExec P L h -> forall s r t, h = (s, r) :: t ->
    CInv L s /\ SLive P r /\ Facts s (recfS (map fst h)).
  Proof.
    induction 1 as [ri Ir|[s0 r0] h e [s1 r1] X IH St]; intros s r t E.
    - injection E as <- <- <-. split; [exact (inv_init _ _ _ _ qw_bytes qw_view eq L)|].
      split; [exact (RInit _ _ _ _ ri Ir)|]. split; [reflexivity|]. intros j Lj. cbn in Lj. lia.
    - injection E as <- <- <-. destruct (IH s0 r0 h eq_refl) as (I & Lr & Fs).
      destruct (live_faithful P prof b L r0 C Cb Lr) as (M & G & _ & Hf & Hs & Hn).
      pose proof (sstep_h1 P L s0 r0 e s1 r1 M G St) as Sh.
      split; [exact (inv_step _ _ _ _ qw_bytes qw_view eq L (impl_mr M) Hf Hs s0 e s1 I Sh)|].
      split; [exact (sstep_live P L s0 r0 e s1 r1 Lr St)|].
      cbn [map fst]. rewrite (recf_cons byte qwrite V s1 s0 (map fst h)).
      exact (step_facts L (impl_mr M) Hf Hs Hn s0 e s1 _ I Sh Fs).
  Qed.

  Theorem pes28 s r t : SExec P L ((s, r) :: t) -> SDSafeSt s (map fst ((s, r) :: t)).
  Proof.
    intros X. destruct (sexec_facts _ X s r t eq_refl) as ((I0 & I1 & _) & _ & Fs).
    pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
    destruct (facts_sd L s _ I0 (proj2 Cb) Lg Fs) as (A1 & A2 & A3 & A4).
    split; [exact I1|]. exact (conj A1 (conj A2 (conj A3 A4))).
  Qed.

  (** While the connection is open the reader stands at a write boundary. *)
  Corollary pes28_boundary s r t : SExec P L ((s, r) :: t) -> s_bclosed _ _ _ s = false ->
    s_pos _ _ _ s = length (carrier qw_bytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s))).
  Proof. intros X. exact (proj1 (proj2 (proj2 (proj1 (sexec_facts _ X s r t eq_refl))))). Qed.
End Safety.

(** ** PES29: the stateless special case *)

Lemma graph_of_parser I (u : unit) : Graph (of_parser I) u I.
Proof. intros x o s' E. exact E. Qed.

(** Every stateful execution of [of_parser I] is an [ExecH1 I L]
    execution ... *)
Theorem stateless_exec I L h : SExec (of_parser I) L h -> ExecH1 I L (map fst h).
Proof.
  induction 1 as [r _|[s r] h e [s' r'] X IH St]; [constructor|].
  cbn [map fst] in *. apply (XStep _ _ _ _ _ _ s (map fst h) e s' IH).
  exact (sstep_h1 (of_parser I) L s r e s' r' I (graph_of_parser I r) St).
Qed.

(** ... and every [ExecH1 I L] execution is one. *)
Theorem exec_stateless I L h : ExecH1 I L h -> SExec (of_parser I) L (map (fun s => (s, tt)) h).
Proof.
  induction 1 as [|s h e s' X IH St]; [exact (SXInit (of_parser I) L tt Logic.I)|].
  cbn [map] in *. apply (SXStep _ L _ _ e _ IH).
  destruct (ev_read_dec e) as [->|Ne].
  - replace (s', tt) with (s', if goes_on hcont (I (avl s)) then tt else tt) by (destruct (goes_on hcont (I (avl s))); reflexivity).
    apply (SRead (of_parser I) L s tt (I (avl s)) tt s' eq_refl).
    apply (hstep_ext L (impl_mr I)); [intros _; reflexivity|exact St].
  - apply SOther; [exact Ne|]. apply (hstep_ext L (impl_mr I)); [intros Ee; contradiction|exact St].
Qed.

Theorem pes29 I b : PContract I b <-> SContract (of_parser I) (fun _ => b) b.
Proof.
  split.
  - intros Pc. apply scontract_iff. intros u _. split; [|intros i _ F; exact F].
    exists I. split; [exact Pc|exact (graph_of_parser I u)].
  - intros C. destruct (scontract_live _ _ _ C tt (RInit _ _ _ _ tt Logic.I)) as ((M & Pc & G) & _).
    assert (E : forall x, M x = I x) by (intros x; exact (G x (I x) tt eq_refl)).
    destruct Pc as ((Su & Pr & [Sa Sr]) & ch & Ra & Bd). split; [split; [|split; [|split]]|].
    + intros x r rest c Ex. rewrite <- E in Ex. exact (Su _ _ _ _ Ex).
    + intros x r rest c Ex. rewrite <- E in Ex. exact (Pr _ _ _ _ Ex).
    + intros x y r rest c Ex. rewrite <- E in Ex. rewrite <- E. exact (Sa _ _ _ _ _ Ex).
    + intros x y n Ex. rewrite <- E in Ex. rewrite <- E. exact (Sr _ _ _ Ex).
    + exists ch. split; [|exact Bd]. intros x r rest c Dx Ex. rewrite <- E in Ex. exact (Ra x r rest c Dx Ex).
Qed.

(** The PES09 conclusion is the PES28 conclusion of the same execution. *)
Theorem pes29_sd I L s t : ExecH1 I L (s :: t) -> SDSafeH1 I s t -> SDSafeSt s (s :: t).
Proof.
  intros X (A0 & A1 & A2 & A3 & A4 & A5). unfold SDSafeSt, shop.
  unfold h1hop in A2, A3, A4. rewrite A5 in A1, A2, A3, A4.
  exact (conj A0 (conj A1 (conj A2 (conj A3 A4)))).
Qed.

(** PES09 through the stateful theorem. *)
Corollary pes29_via_pes28 I b L s t : PContract I b -> CompatB b L -> ExecH1 I L (s :: t) -> SDSafeSt s (s :: t).
Proof.
  intros Pc Cb X. pose proof (exec_stateless I L _ X) as Y. cbn [map] in Y.
  pose proof (pes28 (of_parser I) (fun _ => b) b L (proj1 (pes29 I b) Pc) Cb s tt _ Y) as S.
  cbn [map fst] in S. rewrite map_map in S. cbn in S. rewrite map_id in S. exact S.
Qed.

(** PES18 with a stateful back end: a front end with the writer contract
    and a back end with the stateful contract. *)
Theorem pes29_writer {In : Type} (F : In -> qwrite -> Prop) Lw P prof b ins s r t :
  WContract F Lw -> SContract P prof b -> CompatB b Lw ->
  SExec P (WLang F) ((s, r) :: t) -> Forall2 F ins (s_fwd _ _ _ s) ->
  SDSafeSt s (map fst ((s, r) :: t)) /\
  forall j v, nth_error (s_got _ _ _ s) j = Some v -> exists i w, nth_error ins j = Some i /\ F i w /\ qw_view w = v.
Proof.
  intros Hw C Hc X F2. pose proof (pes28 P prof b (WLang F) C (compat_of_components F b Lw Hw Hc) s r t X) as Sf.
  split; [exact Sf|]. intros j v Ej. destruct Sf as (Pr & _).
  destruct (prefix_nth _ _ j v Pr Ej) as (w & Ew & Vw).
  destruct (f2_nth_r F _ _ j w F2 Ew) as (i & Ei & Fi). exists i, w. auto.
Qed.

(** ** PES21, PES26: the HTTP instances *)

(** Close the connection after every accepted request. *)
Definition close_after (M : Coverage.parser) : Coverage.parser := fun x =>
  match M x with OAccept r rest _ => OAccept r rest true | o => o end.

(** The first request is read with [spec q], the second closes the
    connection. *)
Definition two_req (q : Profile) : HP3 :=
  phase hcont (fun x o => spec q x = o) (fun x o => close_after (spec q) x = o).

Lemma close_after_pcontract q : PContract (close_after (spec q)) q.
Proof.
  pose proof (proj1 (spec_wellformed_plus q)) as (Su & Pr & [Sa Sr]). unfold close_after.
  split; [split; [|split; [|split]]|].
  - intros x r rest c E. destruct (spec q x) as [r0 rest0 c0| |] eqn:S; try discriminate E.
    injection E as <- <- _. exact (Su _ _ _ _ S).
  - intros x r rest c E. destruct (spec q x) as [r0 rest0 c0| |] eqn:S; try discriminate E.
    injection E as <- <- _. exact (Pr _ _ _ _ S).
  - intros x y r rest c E. destruct (spec q x) as [r0 rest0 c0| |] eqn:S; try discriminate E.
    injection E as <- <- <-. rewrite (Sa _ _ _ _ _ S). reflexivity.
  - intros x y n E. destruct (spec q x) as [r0 rest0 c0| |] eqn:S; try discriminate E.
    injection E as <-. rewrite (Sr _ _ _ S). reflexivity.
  - exists (fun _ => q). split; [|intros x _ i _ F; exact F].
    intros x r rest c _ E. destruct (spec q x) as [r0 rest0 c0| |] eqn:S; try discriminate E.
    injection E as <- <- <-. exists r0, c0. split; [reflexivity|]. split; [apply req_sim_refl|auto].
Qed.

Theorem two_req_contract q : SContract (two_req q) (fun _ => q) q.
Proof.
  apply scontract_iff. intros s _. split; [|intros i _ F; exact F].
  destruct s.
  - exists (close_after (spec q)). split; [exact (close_after_pcontract q)|]. intros x o s' (E & _). exact E.
  - exists (spec q). split; [exact (pcontract_spec q)|]. intros x o s' (E & _). exact E.
Qed.

Lemma refuse_all_pcontract q : PContract refuse_all q.
Proof.
  split; [exact (proj1 refuse_all_wfp)|]. exists (fun _ => q). split; [|intros x _ i _ F; exact F].
  intros x r rest c _ E. discriminate E.
Qed.

Theorem keep1_contract q : SContract (keep1 q) (fun _ => q) q.
Proof.
  apply scontract_iff. intros s _. split; [|intros i _ F; exact F].
  destruct s.
  - exists refuse_all. split; [exact (refuse_all_pcontract q)|]. intros x o s' (E & _). exact E.
  - exists (spec q). split; [exact (pcontract_spec q)|]. intros x o s' (E & _). exact E.
Qed.

(** A write the sender's rules accept: [G / HTTP/1.1], [Host:a], no body. *)
Definition w_ok : qwrite := mkQw hex [x47] [x2f] [([x48; x6f; x73; x74], [x61])] QLen [].

Lemma w_ok_ok : qw_ok w_ok.
Proof. split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

Lemma w_ok_accept : exists r, spec strict (qw_bytes w_ok) = OAccept r [] false.
Proof. eexists. vm_compute. reflexivity. Qed.

(** PES26: [keep1 strict] satisfies the stateful contract, and on two of
    its live states it accepts and then rejects the same bytes: acceptance
    is not stable across a state change. *)
Theorem cross_state_unstable :
  SContract (keep1 strict) (fun _ => strict) strict /\
  exists s1 s2 x r s1' s2', SLive (keep1 strict) s1 /\ SLive (keep1 strict) s2 /\
    sp_step (keep1 strict) s1 x (OAccept r [] false) s1' /\ sp_step (keep1 strict) s2 x (OReject 503) s2'.
Proof.
  split; [exact (keep1_contract strict)|]. destruct w_ok_accept as (r & E).
  assert (L1 : SLive (keep1 strict) false) by (apply RInit; reflexivity).
  assert (S1 : sp_step (keep1 strict) false (qw_bytes w_ok) (OAccept r [] false) true) by (split; [exact E|reflexivity]).
  exists false, true, (qw_bytes w_ok), r, true, true. split; [exact L1|]. split.
  - apply (RNext _ _ _ _ false (qw_bytes w_ok, OAccept r [] false) true L1). split; [exact S1|discriminate].
  - split; [exact S1|]. split; reflexivity.
Qed.

(** PES21: the execution of [two_req strict] that reads [w_ok] twice. *)
Section Audit.
  Let L : lang := fun w => w = w_ok.
  Let n : nat := length (qw_bytes w_ok).
  Let o1 : outcome := spec strict (qw_bytes w_ok).
  Let o2 : outcome := close_after (spec strict) (qw_bytes w_ok).
  Let v : V := ([x47], [x2f], []).

  Let s0 : St := CompTrace.init byte qwrite V.
  Let s1 : St := @CompTrace.St byte qwrite V [w_ok] [] false 0 [] 0 false.
  Let s2 : St := @CompTrace.St byte qwrite V [w_ok] [] false n [] 0 false.
  Let s3 : St := @CompTrace.St byte qwrite V [w_ok] [] false n [v] n false.
  Let s4 : St := @CompTrace.St byte qwrite V [w_ok; w_ok] [] false n [v] n false.
  Let s5 : St := @CompTrace.St byte qwrite V [w_ok; w_ok] [] false (2 * n) [v] n false.
  Let s6 : St := @CompTrace.St byte qwrite V [w_ok; w_ok] [] false (2 * n) [v; v] (2 * n) true.

  Let hA : list (St * bool) :=
    [(s6, true); (s5, true); (s4, true); (s3, true); (s2, false); (s1, false); (s0, false)].

  Lemma avl_s2 : avl s2 = qw_bytes w_ok.
  Proof. vm_compute. reflexivity. Qed.

  Lemma avl_s5 : avl s5 = qw_bytes w_ok.
  Proof. vm_compute. reflexivity. Qed.

  Lemma audit_exec : SExec (two_req strict) L hA.
  Proof.
    assert (Lw : L w_ok) by reflexivity.
    assert (E1 : omr o1 (avl s2) = MAcc v [] false) by (vm_compute; reflexivity).
    assert (E2 : omr o2 (avl s5) = MAcc v [] true) by (vm_compute; reflexivity).
    apply SXStep with (e := ERd); [apply SXStep with (e := EDeliver qwrite (2 * n));
      [apply SXStep with (e := EWrite qwrite w_ok); [apply SXStep with (e := ERd);
        [apply SXStep with (e := EDeliver qwrite n); [apply SXStep with (e := EWrite qwrite w_ok);
          [apply SXInit; reflexivity|]|]|]|]|]|].
    - apply SOther; [discriminate|]. exact (SWrite byte qwrite V qw_bytes L (fun _ => MMore) s0 w_ok Lw eq_refl).
    - apply SOther; [discriminate|]. apply (SDeliver byte qwrite V qw_bytes L (fun _ => MMore) s1 n); vm_compute; lia.
    - change (s3, true) with (s3, if goes_on hcont o1 then true else false).
      apply (SRead (two_req strict) L s2 false o1 true s3); [split; reflexivity|].
      pose proof (SReadAcc byte qwrite V qw_bytes L (omr o1) s2 v [] false eq_refl E1) as H. vm_compute in H |- *. exact H.
    - apply SOther; [discriminate|]. exact (SWrite byte qwrite V qw_bytes L (fun _ => MMore) s3 w_ok Lw eq_refl).
    - apply SOther; [discriminate|]. apply (SDeliver byte qwrite V qw_bytes L (fun _ => MMore) s4 (2 * n)); vm_compute; lia.
    - change (s6, true) with (s6, if goes_on hcont o2 then true else true).
      apply (SRead (two_req strict) L s5 true o2 true s6); [split; reflexivity|].
      pose proof (SReadAcc byte qwrite V qw_bytes L (omr o2) s5 v [] true eq_refl E2) as H. vm_compute in H |- *. exact H.
  Qed.

  Lemma exec_pair L' I h s s' : ExecH1 I L' (s' :: s :: h) -> HStep L' (impl_mr I) s ERd s' \/
    exists e, e <> ERd /\ HStep L' (impl_mr I) s e s'.
  Proof.
    intros X. inversion X as [|s0' h0 e s1' X0 St]; subst.
    destruct (ev_read_dec e) as [->|Ne]; [left; exact St|right; exists e; split; assumption].
  Qed.

  Lemma exec_tail L' I s h : ExecH1 I L' (s :: h) -> h <> [] -> ExecH1 I L' h.
  Proof. intros X Ne. inversion X; subst; [contradiction|assumption]. Qed.

  (** A step that commits a request is a read that accepts. *)
  Lemma commit_read L' I s s' : HStep L' (impl_mr I) s ERd s' \/ (exists e, e <> ERd /\ HStep L' (impl_mr I) s e s') ->
    length (s_got _ _ _ s') <> length (s_got _ _ _ s) ->
    exists q r, s_bclosed _ _ _ s = false /\ impl_mr I (avl s) = MAcc q r (s_bclosed _ _ _ s').
  Proof.
    intros [St|(e & _ & St)] Ln; destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
      cbn [s_got s_bclosed] in *; try (exfalso; exact (Ln eq_refl)); exists q, r; split; assumption.
  Qed.

  Theorem pes21_not_h1 : SExec (two_req strict) L hA /\ forall I L', ~ ExecH1 I L' (map fst hA).
  Proof.
    split; [exact audit_exec|]. intros I L' X. cbn [map fst hA] in X.
    pose proof (exec_pair L' I _ _ _ X) as P56.
    pose proof (exec_tail L' I _ _ (exec_tail L' I _ _ (exec_tail L' I _ _ X ltac:(discriminate)) ltac:(discriminate)) ltac:(discriminate)) as X3.
    pose proof (exec_pair L' I _ _ _ X3) as P23.
    destruct (commit_read L' I s5 s6 P56 ltac:(vm_compute; discriminate)) as (q & r & _ & E6).
    destruct (commit_read L' I s2 s3 P23 ltac:(vm_compute; discriminate)) as (q' & r' & _ & E3).
    rewrite avl_s5 in E6. rewrite avl_s2 in E3. rewrite E3 in E6. cbn in E6. discriminate E6.
  Qed.

  (** Nor is it an execution of PES18's two-component premise, for any
      front end. *)
  Corollary pes21_not_fb {In : Type} (F : In -> qwrite -> Prop) B ins :
    ~ ExecFB F B ins s6 [s5; s4; s3; s2; s1; s0].
  Proof. intros [X _]. exact (proj2 pes21_not_h1 B (WLang F) X). Qed.

  (** The same execution is an instance of PES28. *)
  Theorem pes28_two_req : SDSafeSt s6 (map fst hA).
  Proof.
    assert (Cb : CompatB strict L).
    { apply (compatB_antitone strict qw_ok L); [intros w Lw; rewrite Lw; exact w_ok_ok|exact (compatB_ok strict)]. }
    exact (pes28 (two_req strict) (fun _ => strict) strict L (two_req_contract strict) Cb s6 true _ audit_exec).
  Qed.
End Audit.
