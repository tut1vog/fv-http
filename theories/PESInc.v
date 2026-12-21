(** * PES-II-C (PES-F02, PES31-PES39): the incremental P3 semantics and the
    stateful ES execution describe the same single-connection run

    [PESState] runs a stateful reader inside the trace semantics of
    [CompTrace] ([SExec]): the front end writes, bytes are delivered, the
    back end reads what it has.  [P3Inc] runs the same kind of P3 object
    on input that arrives in chunks ([IStep], [IPath], [IPObs]).  This file
    proves that the two are one run seen twice.

    - PES31 [chunk], [dch]: an ES step corresponds to the arrival of the
      bytes it delivers (possibly none) followed, for a read that accepts
      or refuses, by that output.  A read that needs more input is no P3
      event; a closing [EBClose] is no P3 event; P3's end of input
      ([I_end]) is no ES event.
    - PES32 [BInv], [Corr]: the P3 buffer is the ES bytes in hand
      ([avl]), the P3 state is the reader state, the chunks so far make up
      exactly the delivered prefix of the wire.
    - PES33 [avail_deliver], PES34 [avail_consume]: a delivery appends its
      chunk to the bytes in hand; an accepting read leaves exactly its
      rest, given that reads consume a prefix ([LSuffix]).
    - PES35 [sim_step]: waits are stutters, refusals and closing accepts
      end the P3 run with the matching status, a back-end close leaves the
      P3 run open, and the correspondence never fabricates an end of
      input ([Corr] excludes [IEnded]).
    - PES36 [Corr] is the invariant, PES37 [pes37], [pes37_ipobs]: every
      stateful execution has an incremental P3 path on its own delivered
      chunks with the same reader state, buffer, consumed bytes and
      commits ([accv os = s_got s]), and so an incremental prefix
      observation ([IPObs]); no stability premise and no end of input.
    - PES38 [pes38]: the reverse: every incremental path on chunks that
      make up a prefix of the writes of [L] and that does not end the
      input is replayed by a stateful execution.  Limits: an [I_end] step
      has no counterpart, and chunks that are not a prefix of [L]'s
      writes cannot be delivered.
    - PES39 [pes39]: on one execution, under [SContract] and [CompatB],
      the incremental path, its correspondence and [SDSafeSt] hold
      together; [pes39_complete]: with [IStable] the observation is also
      a complete-input prefix observation of the delivered bytes.
    - PES-F02 [scontract_lsuffix], [scontract_outdet], [pipe],
      [pesf02_gap]: the stateful contract gives each live state a stable,
      output-deterministic reader, and nothing about successor states.
      [pipe strict] moves to a refusing reader when its first read already
      holds pipelined bytes.  It meets [SContract] and [CompatB], every
      execution is SD safe ([pes28]), it is not [IStable], and two
      segmentations of the same input give different incremental
      observations.  SD safety needs only per-state output stability;
      segmentation independence needs a successor condition (the shared
      [P3Stable] conditions of the P3 line).  [graph_graphof],
      [scontract_ostable]: in [P3Stable]'s terms the contract gives
      [OStable] and [OutputDet] on live states; [pipe_not_fstable]: not
      [FStable] or [PFStable]; [pes39_pf]: [pes39_complete] with
      [PFStable] on live states in place of [IStable]; PES-F03
      [pes39_complete_via_pf], [pes39_simpl]: the [IStable] version and
      the [P3Contract.SImplContract] version are corollaries.

    Model only; no axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSD PESH1 PESWriter INVCore P3Core P3Embed P3Refine P3Inc P3Stable P3Contract PESState.
Import ListNotations.

Local Abbreviation St := (st byte qwrite V).
Local Abbreviation ERd := (ERead qwrite).

Definition wireS (s : St) : bytes := wire byte qwrite V qw_bytes s.

(** ** List facts *)
Lemma firstn_plus {A} a b (l : list A) : firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  revert l. induction a as [|a IH]; intros l; [reflexivity|].
  destruct l as [|x l]; [cbn; destruct b; reflexivity|]. cbn. f_equal. apply IH.
Qed.

Lemma firstn_app_le {A} n (w z : list A) : n <= length w -> firstn n (w ++ z) = firstn n w.
Proof. intros L. rewrite firstn_app. replace (n - length w) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.

Lemma window_app {A} pos n (w z : list A) : pos + n <= length w ->
  firstn n (skipn pos (w ++ z)) = firstn n (skipn pos w).
Proof.
  intros L. rewrite skipn_app. replace (pos - length w) with 0 by lia. rewrite skipn_O.
  apply firstn_app_le. rewrite length_skipn. lia.
Qed.

(** PES33 *)
Lemma avail_deliver {A} (w : list A) pos dlv d : pos <= dlv -> dlv <= d ->
  firstn (d - pos) (skipn pos w) = firstn (dlv - pos) (skipn pos w) ++ firstn (d - dlv) (skipn dlv w).
Proof.
  intros L1 L2. replace (d - pos) with ((dlv - pos) + (d - dlv)) by lia.
  rewrite firstn_plus, skipn_skipn. replace (dlv - pos + pos) with dlv by lia. reflexivity.
Qed.

(** PES34 *)
Lemma avail_consume {A} (w : list A) pos dlv pre rest : pos <= dlv -> dlv <= length w ->
  firstn (dlv - pos) (skipn pos w) = pre ++ rest ->
  firstn (dlv - (pos + length pre)) (skipn (pos + length pre) w) = rest /\ pos + length pre <= dlv.
Proof.
  intros L1 L2 E.
  assert (Ln : length (pre ++ rest) = dlv - pos) by (rewrite <- E, length_firstn, length_skipn; lia).
  rewrite length_app in Ln. split; [|lia].
  rewrite (Nat.add_comm pos), <- skipn_skipn, firstn_skipn_comm.
  replace (length pre + (dlv - (length pre + pos))) with (dlv - pos) by lia.
  rewrite E, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Lemma window_split {A} (w : list A) dlv d : dlv <= d -> firstn d w = firstn dlv w ++ firstn (d - dlv) (skipn dlv w).
Proof. intros L. replace d with (dlv + (d - dlv)) at 1 by lia. apply firstn_plus. Qed.

(** ** PES32: the ES side *)
Definition BInv (s : St) : Prop :=
  s_pos _ _ _ s <= s_dlv _ _ _ s /\ s_dlv _ _ _ s <= length (wireS s) /\
  (s_tail _ _ _ s = [] \/ s_fclosed _ _ _ s = true).

Lemma avl_len s : BInv s -> length (avl s) = s_dlv _ _ _ s - s_pos _ _ _ s.
Proof. intros (L1 & L2 & _). unfold avl, avail. rewrite length_firstn, length_skipn. fold (wireS s). lia. Qed.

Lemma binv_init : BInv (CompTrace.init byte qwrite V).
Proof. split; [|split]; cbn; [lia|lia|left; reflexivity]. Qed.

(** A write or an abort extends the wire. *)
Lemma wire_ext L mr s e s' : BInv s -> HStep L mr s e s' -> exists z, wireS s' = wireS s ++ z.
Proof.
  intros (_ & _ & T) St. unfold wireS, wire.
  destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E]; cbn [s_fwd s_tail];
    try (exists []; rewrite app_nil_r; reflexivity).
  - destruct T as [T|T]; [|congruence]. rewrite T. exists (qw_bytes w).
    unfold carrier. rewrite flat_map_app. cbn. rewrite !app_nil_r. reflexivity.
  - destruct T as [T|T]; [|congruence]. rewrite T, app_nil_r. exists (firstn k (qw_bytes w)). reflexivity.
Qed.

Lemma binv_step L mr s e s' : BInv s -> HStep L mr s e s' -> BInv s'.
Proof.
  intros I St. pose proof (wire_ext L mr s e s' I St) as (z & Ez). pose proof (avl_len s I) as La.
  assert (Lw : length (wireS s') = length (wireS s) + length z) by (rewrite Ez, length_app; reflexivity).
  clear Ez. destruct I as (L1 & L2 & T).
  destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d D1 D2|s q r c B E|s B E|s|s B E];
    unfold BInv in *; cbn [s_pos s_dlv s_tail s_fclosed] in *.
  - split; [lia|split; [lia|]]. destruct T as [T|T]; [left; exact T|congruence].
  - split; [lia|split; [lia|right; reflexivity]].
  - split; [lia|split; [exact D2|exact T]].
  - change (avail byte qwrite V qw_bytes s) with (avl s) in *. split; [lia|split; [lia|exact T]].
  - split; [lia|split; [lia|exact T]].
  - split; [lia|split; [lia|exact T]].
  - split; [lia|split; [lia|exact T]].
Qed.

(** ** PES31: chunks *)
Definition chunk (s s' : St) : bytes :=
  firstn (s_dlv _ _ _ s' - s_dlv _ _ _ s) (skipn (s_dlv _ _ _ s) (wireS s')).

Definition chunkL (s s' : St) : list bytes := if s_bclosed _ _ _ s then [] else [chunk s s'].

(** The chunks delivered while the back end is open, in order. *)
Fixpoint dch (h : list St) : list bytes :=
  match h with
  | s' :: ((s :: _) as t) => dch t ++ chunkL s s'
  | _ => []
  end.

(** The requests committed by a list of outputs. *)
Definition accv (os : list outcome) : list V :=
  flat_map (fun o => match o with OAccept r _ _ => [(req_method r, req_target r, req_body r)] | _ => [] end) os.

Lemma accv_app os os' : accv (os ++ os') = accv os ++ accv os'.
Proof. apply flat_map_app. Qed.

(** ** PES32, PES36: the correspondence *)
Definition Corr {P : HP3} (s : St) (r : sp_st P) (X : list bytes) (os : list outcome) (c : icfg (sp_st P)) : Prop :=
  i_todo c = [] /\ accv os = s_got _ _ _ s /\ i_stat c <> IEnded /\
  (i_stat c <> IOpen -> s_bclosed _ _ _ s = true) /\
  (s_bclosed _ _ _ s = false ->
     i_stat c = IOpen /\ i_st c = r /\ i_buf c = avl s /\ concat X = firstn (s_dlv _ _ _ s) (wireS s)).

(** The consumed bytes are the same on both sides. *)
Theorem corr_consumed P s r X os c : BInv s -> @Corr P s r X os c -> s_bclosed _ _ _ s = false ->
  concat X = firstn (s_pos _ _ _ s) (wireS s) ++ i_buf c.
Proof.
  intros (L1 & _) (_ & _ & _ & _ & H) B. destruct (H B) as (_ & _ & -> & ->).
  unfold avl, avail. fold (wireS s). apply window_split. exact L1.
Qed.

(** Reads consume a prefix, on the live states. *)
Definition LSuffix (P : HP3) : Prop :=
  forall s, SLive P s -> forall p r rest c s', sp_step P s p (OAccept r rest c) s' -> exists pre, p = pre ++ rest.

Theorem isuffix_lsuffix P : ISuffix P -> LSuffix P.
Proof. intros H s _. exact (H s). Qed.

Theorem scontract_lsuffix P prof b : SContract P prof b -> LSuffix P.
Proof.
  intros C s Ls p r rest c s' St. destruct (scontract_live P prof b C s Ls) as ((M & ((Su & _) & _) & G) & _).
  exact (Su _ _ _ _ (G _ _ _ St)).
Qed.

(** ** Paths with more input to come *)
Definition tapp {S} (c : icfg S) (u : list bytes) : icfg S := IC (i_st c) (i_buf c) (i_todo c ++ u) (i_stat c).

Lemma istep_tapp P c e c' u : IStep P c e c' -> i_stat c' <> IEnded -> IStep P (tapp c u) e (tapp c' u).
Proof.
  intros St N. destruct St as [s b y t|s b t r rest cl s' Sp|s b t k s' Sp|s b s' Sp]; unfold tapp; cbn.
  - apply I_in.
  - exact (I_read P s b (t ++ u) r rest cl s' Sp).
  - exact (I_rej P s b (t ++ u) k s' Sp).
  - cbn in N. contradiction.
Qed.

Lemma ipath_tapp P c os c' u : IPath P c os c' -> i_stat c' <> IEnded -> IPath P (tapp c u) os (tapp c' u).
Proof.
  induction 1 as [c|c os c1 e c2 Pa IH St]; intros N; [apply IPRefl|].
  apply (IPSnoc P (tapp c u) os (tapp c1 u) e (tapp c2 u)); [|exact (istep_tapp P c1 e c2 u St N)].
  apply IH. rewrite (istep_open P c1 e c2 St). discriminate.
Qed.

Lemma ipath_iprun' P c os c' : IPath P c os c' -> forall os', IPRun P c' os' -> IPRun P c (os ++ os').
Proof.
  induction 1 as [c|c os c1 e c2 _ IH St]; intros os' R; [exact R|].
  rewrite <- app_assoc. apply IH. destruct e as [y|o]; cbn.
  - exact (IPIn P c1 y c2 os' St R).
  - exact (IPOut P c1 o c2 os' St R).
Qed.

Theorem ipath_iprun P c os c' : IPath P c os c' -> IPRun P c os.
Proof. intros H. rewrite <- (app_nil_r os). exact (ipath_iprun' P c os c' H [] (IPStop P c')). Qed.

(** ** PES33-PES35: one step *)
Lemma closed_step L mr s e s' : s_bclosed _ _ _ s = true -> HStep L mr s e s' ->
  s_bclosed _ _ _ s' = true /\ s_got _ _ _ s' = s_got _ _ _ s.
Proof.
  intros B St. destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B' E|s B' E|s|s B' E];
    cbn [s_bclosed s_got] in *; try congruence; auto.
Qed.

Lemma omr_acc o x q r c : omr o x = MAcc q r c ->
  exists rq, o = OAccept rq r c /\ q = (req_method rq, req_target rq, req_body rq).
Proof. unfold omr, impl_mr. destruct o as [rq rest c0| |]; try discriminate. intros E. injection E as <- <- <-. eauto. Qed.

Lemma omr_rej o x : omr o x = MRej -> exists k, o = OReject k.
Proof. unfold omr, impl_mr. destruct o as [rq rest c0|k|]; try discriminate. eauto. Qed.

Lemma omr_more o x : omr o x = MMore -> o = ONeedMore.
Proof. unfold omr, impl_mr. destruct o as [rq rest c0|k|]; try discriminate. reflexivity. Qed.

Lemma chunk_same s s' : s_dlv _ _ _ s' = s_dlv _ _ _ s -> chunk s s' = [].
Proof. intros E. unfold chunk. rewrite E, Nat.sub_diag. reflexivity. Qed.

(** PES33: the bytes in hand and the delivered prefix after a step that
    does not read. *)
Lemma keep_facts s s' z : BInv s -> wireS s' = wireS s ++ z -> s_dlv _ _ _ s' = s_dlv _ _ _ s ->
  s_pos _ _ _ s' = s_pos _ _ _ s ->
  avl s' = avl s ++ chunk s s' /\ firstn (s_dlv _ _ _ s') (wireS s') = firstn (s_dlv _ _ _ s) (wireS s) ++ chunk s s'.
Proof.
  intros (L1 & L2 & _) Ez Ed Ep. rewrite (chunk_same s s' Ed), !app_nil_r. unfold avl, avail. fold (wireS s') (wireS s).
  rewrite Ed, Ep, Ez. split; [apply window_app; lia|apply firstn_app_le; exact L2].
Qed.

Lemma deliver_facts s s' : BInv s -> wireS s' = wireS s -> s_pos _ _ _ s' = s_pos _ _ _ s ->
  s_dlv _ _ _ s <= s_dlv _ _ _ s' ->
  avl s' = avl s ++ chunk s s' /\ firstn (s_dlv _ _ _ s') (wireS s') = firstn (s_dlv _ _ _ s) (wireS s) ++ chunk s s'.
Proof.
  intros (L1 & L2 & _) Ew Ep Ld. unfold avl, avail, chunk. fold (wireS s') (wireS s). rewrite Ew, Ep.
  split; [apply avail_deliver; lia|apply window_split; exact Ld].
Qed.

(** PES34 *)
Lemma consume_facts s s' pre rest : BInv s -> wireS s' = wireS s -> s_dlv _ _ _ s' = s_dlv _ _ _ s ->
  s_pos _ _ _ s' = s_pos _ _ _ s + (length (avl s) - length rest) -> avl s = pre ++ rest -> avl s' = rest.
Proof.
  intros (L1 & L2 & _) Ew Ed Ep E. assert (Lp : length (avl s) - length rest = length pre) by (rewrite E, length_app; lia).
  rewrite Lp in Ep. unfold avl, avail in *. fold (wireS s') (wireS s) in *. rewrite Ew, Ed, Ep.
  exact (proj1 (avail_consume (wireS s) _ _ pre rest L1 L2 E)).
Qed.

(** A step that is not a read. *)
Lemma other_facts L s e s' : BInv s -> e <> ERd -> HStep L (fun _ => MMore) s e s' ->
  s_got _ _ _ s' = s_got _ _ _ s /\
  (s_bclosed _ _ _ s = false -> s_bclosed _ _ _ s' = false ->
     avl s' = avl s ++ chunk s s' /\ firstn (s_dlv _ _ _ s') (wireS s') = firstn (s_dlv _ _ _ s) (wireS s) ++ chunk s s').
Proof.
  intros I Ne St. pose proof (wire_ext L _ s e s' I St) as (z & Ez).
  destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d D1 D2|s q r c B E|s B E|s|s B E].
  - split; [reflexivity|]. intros _ _. apply (keep_facts s _ z I Ez); reflexivity.
  - split; [reflexivity|]. intros _ _. apply (keep_facts s _ z I Ez); reflexivity.
  - split; [reflexivity|]. intros _ _. apply (deliver_facts s); [exact I|reflexivity|reflexivity|exact D1].
  - discriminate E.
  - discriminate E.
  - split; [reflexivity|]. intros _ H. discriminate H.
  - exfalso. exact (Ne eq_refl).
Qed.

(** A read. *)
Lemma read_facts L o s s' : HStep L (omr o) s ERd s' ->
  (s' = s /\ o = ONeedMore) \/
  (exists k, o = OReject k /\ s_bclosed _ _ _ s' = true /\ s_got _ _ _ s' = s_got _ _ _ s) \/
  (exists rq rest c, o = OAccept rq rest c /\
     s_got _ _ _ s' = s_got _ _ _ s ++ [(req_method rq, req_target rq, req_body rq)] /\
     s_bclosed _ _ _ s' = c /\ s_dlv _ _ _ s' = s_dlv _ _ _ s /\ wireS s' = wireS s /\
     s_pos _ _ _ s' = s_pos _ _ _ s + (length (avl s) - length rest)).
Proof.
  intros St. inversion St as [| | |s1 q r c B E E1 E2|s1 B E E1 E2|E1|s1 B E E1 E2]; subst.
  - right; right. destruct (omr_acc _ _ _ _ _ E) as (rq & -> & ->). exists rq, r, c.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - right; left. destruct (omr_rej _ _ E) as (k & ->). exists k. split; [reflexivity|]. split; reflexivity.
  - left. split; [reflexivity|]. exact (omr_more _ _ E).
Qed.

Lemma closed_keep L mr s e s' : s_bclosed _ _ _ s = true -> HStep L mr s e s' ->
  s_bclosed _ _ _ s' = true /\ s_got _ _ _ s' = s_got _ _ _ s.
Proof.
  intros B St. destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B' E|s B' E|s|s B' E];
    try (split; [exact B|reflexivity]); try (rewrite B in B'; discriminate B'); split; reflexivity.
Qed.

Lemma sstep_cases P L s r e s' r' : SStep P L (s, r) e (s', r') ->
  (e <> ERd /\ HStep L (fun _ => MMore) s e s' /\ r' = r) \/
  (e = ERd /\ exists o r1, sp_step P r (avl s) o r1 /\ HStep L (omr o) s ERd s' /\ r' = (if goes_on hcont o then r1 else r)).
Proof. intros St. inversion St; subst; [left|right]; eauto 10. Qed.

Theorem sim_step P L (Su : LSuffix P) s r e s' r' r0 X os c :
  SLive P r -> BInv s -> SStep P L (s, r) e (s', r') ->
  IPath P (IC r0 [] X IOpen) os c -> Corr s r X os c ->
  exists os' c', IPath P (IC r0 [] (X ++ chunkL s s') IOpen) os' c' /\ Corr s' r' (X ++ chunkL s s') os' c'.
Proof.
  intros Lr I St Pa Co. destruct Co as (Ct & Ca & Ce & Cc & Co). unfold chunkL.
  assert (Hs : exists mr, HStep L mr s e s') by
    (destruct (sstep_cases P L s r e s' r' St) as [(_ & H & _)|(-> & o & r1 & _ & H & _)]; eexists; exact H).
  destruct (s_bclosed _ _ _ s) eqn:B.
  - (* closed: nothing happens on the P3 side *)
    rewrite app_nil_r. exists os, c. split; [exact Pa|]. destruct Hs as (mr & Hs).
    destruct (closed_keep L mr s e s' B Hs) as (Hc1 & Hc2).
    split; [exact Ct|]. split; [rewrite Hc2; exact Ca|]. split; [exact Ce|].
    split; [intros _; exact Hc1|]. rewrite Hc1. discriminate.
  - destruct (Co eq_refl) as (Cs & Cst & Cb & Cx). clear Co Cc.
    destruct c as [cs cb ct cst]. cbn in Ct, Cs, Cst, Cb, Ce. subst ct cst cs cb.
    pose proof (ipath_tapp P _ _ _ [chunk s s'] Pa ltac:(discriminate)) as Pa1. unfold tapp in Pa1. cbn in Pa1.
    pose proof (IPSnoc P _ _ _ (EIn (chunk s s')) _ Pa1 (I_in P r (avl s) (chunk s s') [])) as Pa2.
    cbn [outs] in Pa2. rewrite app_nil_r in Pa2.
    assert (Cx' : concat (X ++ [chunk s s']) = concat X ++ chunk s s') by (rewrite concat_app; cbn; rewrite app_nil_r; reflexivity).
    destruct (sstep_cases P L s r e s' r' St) as [(Ne & Hst & ->)|(-> & o & r1' & Sp & Hst & ->)].
    + (* a write, an abort, a delivery or a back-end close *)
      destruct (other_facts L s e s' I Ne Hst) as (Hg & Hf).
      exists os, (IC r (avl s ++ chunk s s') [] IOpen). split; [exact Pa2|].
      split; [reflexivity|]. split; [rewrite Hg; exact Ca|]. split; [discriminate|]. split; [intros N; contradiction|].
      intros B'. destruct (Hf B B') as (Ha & Hw). split; [reflexivity|]. split; [reflexivity|].
      split; [cbn; symmetry; exact Ha|]. rewrite Cx', Cx. symmetry. exact Hw.
    + (* a read *)
      assert (Ed : s_dlv _ _ _ s' = s_dlv _ _ _ s /\ wireS s' = wireS s).
      { destruct (read_facts L o s s' Hst) as [(-> & _)|[(k & _ & _ & _)|(rq & rest & cl & _ & _ & _ & D & W & _)]];
          [split; reflexivity| |split; assumption].
        inversion Hst; subst; split; reflexivity. }
      rewrite (chunk_same s s' (proj1 Ed)) in Pa2 |- *. rewrite app_nil_r in Pa2.
      assert (Cx2 : concat (X ++ [[]]) = firstn (s_dlv _ _ _ s') (wireS s')).
      { rewrite concat_app. cbn. rewrite !app_nil_r, Cx, (proj1 Ed), (proj2 Ed). reflexivity. }
      destruct (read_facts L o s s' Hst) as [(-> & ->)|[(k & -> & Hb & Hg)|(rq & rest & cl & -> & Hg & Hb & _ & _ & Hp)]].
      * (* waiting: a stutter *)
        exists os, (IC r (avl s) [] IOpen). split; [exact Pa2|]. cbn [goes_on hcont].
        split; [reflexivity|]. split; [exact Ca|]. split; [discriminate|]. split; [intros N; contradiction|].
        intros _. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact Cx2.
      * (* a refusal *)
        exists (os ++ [OReject k]), (IC r1' (avl s) [] (IFailed k)).
        split; [exact (IPSnoc P _ _ _ (EOut (OReject k)) _ Pa2 (I_rej P r (avl s) [] k r1' Sp))|].
        split; [reflexivity|]. split; [rewrite accv_app, Hg, Ca; cbn; rewrite app_nil_r; reflexivity|].
        split; [discriminate|]. split; [intros _; exact Hb|]. rewrite Hb. discriminate.
      * (* an acceptance *)
        exists (os ++ [OAccept rq rest cl]), (IC r1' rest [] (if cl then IClosed else IOpen)).
        split; [exact (IPSnoc P _ _ _ (EOut (OAccept rq rest cl)) _ Pa2 (I_read P r (avl s) [] rq rest cl r1' Sp))|].
        split; [reflexivity|]. split; [rewrite accv_app, Hg, Ca; reflexivity|].
        split; [destruct cl; discriminate|]. split; [intros N; destruct cl; [exact Hb|contradiction]|].
        intros Hb'. rewrite Hb in Hb'. rewrite Hb'. split; [reflexivity|]. split; [reflexivity|].
        split; [|exact Cx2]. cbn [i_buf]. symmetry.
        destruct (Su r Lr _ _ _ _ _ Sp) as (pre & Ep).
        exact (consume_facts s s' pre rest I (proj2 Ed) (proj1 Ed) Hp Ep).
Qed.

(** ** PES36, PES37: every stateful execution is an incremental path *)
Theorem pes37 P L (Su : LSuffix P) h : SExec P L h -> forall s r t, h = (s, r) :: t ->
  exists r0 os c, sp_init P r0 /\ IPath P (IC r0 [] (dch (map fst h)) IOpen) os c /\
    Corr s r (dch (map fst h)) os c /\ BInv s.
Proof.
  induction 1 as [ri Ir|[s0 r0'] h e [s1 r1] X IH St]; intros s r t E.
  - injection E as <- <- <-. exists ri, [], (IC ri [] [] IOpen).
    split; [exact Ir|]. split; [apply IPRefl|]. split; [|exact binv_init].
    split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [intros N; contradiction|].
    intros _. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - injection E as <- <- <-. destruct (IH s0 r0' h eq_refl) as (ri & os & c & Ir & Pa & Co & I).
    pose proof (sexec_live P L _ X s0 r0' (or_introl eq_refl)) as Lr.
    destruct (sim_step P L Su s0 r0' e s1 r1 ri _ os c Lr I St Pa Co) as (os' & c' & Pa' & Co').
    exists ri, os', c'. cbn [map fst dch] in *. split; [exact Ir|]. split; [exact Pa'|]. split; [exact Co'|].
    destruct (sstep_cases P L s0 r0' e s1 r1 St) as [(_ & H & _)|(-> & o & r2 & _ & H & _)];
      exact (binv_step L _ s0 _ s1 I H).
Qed.

(** The execution's incremental prefix observation. *)
Corollary pes37_ipobs P L s r t : LSuffix P -> SExec P L ((s, r) :: t) ->
  exists os, IPObs P (dch (map fst ((s, r) :: t))) (map vw os) /\ accv os = s_got _ _ _ s.
Proof.
  intros Su X. destruct (pes37 P L Su _ X s r t eq_refl) as (r0 & os & c & Ir & Pa & (_ & Ca & _) & _).
  exists os. split; [|exact Ca]. exists r0, os. split; [exact Ir|]. split; [exact (ipath_iprun P _ _ _ Pa)|reflexivity].
Qed.

(** ** PES39: one execution, its incremental path and SD safety *)
Theorem pes39 P prof b L s r t : SContract P prof b -> CompatB b L -> SExec P L ((s, r) :: t) ->
  exists r0 os c, sp_init P r0 /\
    IPath P (IC r0 [] (dch (map fst ((s, r) :: t))) IOpen) os c /\
    Corr s r (dch (map fst ((s, r) :: t))) os c /\
    IPObs P (dch (map fst ((s, r) :: t))) (map vw os) /\
    SDSafeSt s (map fst ((s, r) :: t)).
Proof.
  intros C Cb X. destruct (pes37 P L (scontract_lsuffix P prof b C) _ X s r t eq_refl) as (r0 & os & c & Ir & Pa & Co & _).
  exists r0, os, c. split; [exact Ir|]. split; [exact Pa|]. split; [exact Co|].
  split; [exists r0, os; split; [exact Ir|]; split; [exact (ipath_iprun P _ _ _ Pa)|reflexivity]|].
  exact (pes28 P prof b L C Cb s r t X).
Qed.

(** With [IStable], the observation is a complete-input prefix observation
    of the delivered bytes. *)
Corollary pes39_complete P prof b L s r t : SContract P prof b -> CompatB b L -> IStable P ->
  SExec P L ((s, r) :: t) -> s_bclosed _ _ _ s = false ->
  exists os, VPObs P (firstn (s_dlv _ _ _ s) (wireS s)) (map vw os) /\ accv os = s_got _ _ _ s /\
    SDSafeSt s (map fst ((s, r) :: t)).
Proof.
  intros C Cb Is X B. destruct (pes39 P prof b L s r t C Cb X) as (r0 & os & c & _ & _ & (_ & Ca & _ & _ & Co) & Ob & Sf).
  exists os. split; [|exact (conj Ca Sf)]. destruct (Co B) as (_ & _ & _ & Cx). rewrite <- Cx.
  exact (inc_psound P _ _ Is Ob).
Qed.

(** ** PES-F02: what the stateful contract gives, and what it does not *)

(** Each live state reads with one function: the output is determined by
    the input ([OutputDet] of the P3 line). *)
Theorem scontract_outdet P prof b s x o1 o2 s1 s2 : SContract P prof b -> SLive P s ->
  sp_step P s x o1 s1 -> sp_step P s x o2 s2 -> o1 = o2.
Proof.
  intros C Ls S1 S2. destruct (scontract_live P prof b C s Ls) as ((M & _ & G) & _).
  rewrite <- (G _ _ _ S1). exact (G _ _ _ S2).
Qed.

(** Run inversion helpers. *)
Lemma iprun_inv P s b t os : IPRun P (IC s b t IOpen) os ->
  os = [] \/ (exists y t', t = y :: t' /\ IPRun P (IC s (b ++ y) t' IOpen) os) \/
  (exists o c' os', os = o :: os' /\ IStep P (IC s b t IOpen) (EOut o) c' /\ IPRun P c' os').
Proof.
  intros R. inversion R as [c|c y c' os1 St R1|c o c' os1 St R1]; subst.
  - left. reflexivity.
  - right; left. inversion St; subst. exists y, t0. split; [reflexivity|exact R1].
  - right; right. exists o, c', os1. split; [reflexivity|]. split; [exact St|exact R1].
Qed.

Lemma ieout_inv P s b t o c' : IStep P (IC s b t IOpen) (EOut o) c' ->
  sp_step P s b o (i_st c') /\
  match o with
  | OAccept _ rest cl => i_buf c' = rest /\ i_todo c' = t /\ i_stat c' = (if cl then IClosed else IOpen)
  | OReject k => i_stat c' = IFailed k
  | ONeedMore => t = [] /\ i_stat c' = IEnded
  end.
Proof. intros St. inversion St; subst; cbn; auto. Qed.

(** A reader that switches to refusing when its first read already holds
    pipelined bytes: state 0 reads with [spec q]; an acceptance that
    leaves nothing moves to state 1 (keeps reading with [spec q]),
    anything else to state 2 ([refuse_all]). *)
Definition pipe_rd (q : Profile) (s : nat) : Coverage.parser :=
  match s with 0 | 1 => spec q | _ => refuse_all end.

Definition pipe_next (s : nat) (o : outcome) : nat :=
  match s with 0 => match o with OAccept _ [] _ => 1 | _ => 2 end | 1 => 1 | _ => 2 end.

Definition pipe (q : Profile) : HP3 :=
  @mkSP bytes outcome nat (fun s => s = 0) (fun s x o s' => pipe_rd q s x = o /\ s' = pipe_next s o).

Theorem pipe_contract q : SContract (pipe q) (fun _ => q) q.
Proof.
  apply scontract_iff. intros s _. split; [|intros i _ F; exact F].
  exists (pipe_rd q s). split; [|intros x o s' (E & _); exact E].
  destruct s as [|[|n]]; cbn; [exact (pcontract_spec q)|exact (pcontract_spec q)|exact (refuse_all_pcontract q)].
Qed.

(** Every execution of [pipe q] is SD safe. *)
Corollary pipe_safe q L s r t : CompatB q L -> SExec (pipe q) L ((s, r) :: t) -> SDSafeSt s (map fst ((s, r) :: t)).
Proof. intros Cb X. exact (pes28 (pipe q) (fun _ => q) q L (pipe_contract q) Cb s r t X). Qed.

Theorem pesf02_gap : exists rr,
  SContract (pipe strict) (fun _ => strict) strict /\ CompatB strict (fun w => w = w_ok) /\
  ~ IStable (pipe strict) /\
  IPObs (pipe strict) [qw_bytes w_ok; qw_bytes w_ok] [VAcc rr false; VAcc rr false] /\
  ~ IPObs (pipe strict) [qw_bytes w_ok ++ qw_bytes w_ok] [VAcc rr false; VAcc rr false].
Proof.
  destruct w_ok_accept as (rr & E). set (x := qw_bytes w_ok) in *.
  assert (Ex : exists a x', x = a :: x') by (eexists; eexists; vm_compute; reflexivity).
  destruct Ex as (a & x' & Ex).
  assert (E2 : spec strict (x ++ x) = OAccept rr x false)
    by (exact (proj1 (spec_stable strict) x x rr [] false E)).
  exists rr. split; [exact (pipe_contract strict)|]. split.
  { apply (compatB_antitone strict qw_ok); [intros w Lw; rewrite Lw; exact w_ok_ok|exact (compatB_ok strict)]. }
  split; [|split].
  - intros [Ha _]. destruct (Ha 0 x x rr [] false 1 (conj E eq_refl)) as (_ & N).
    rewrite Ex in N. cbn in N. discriminate N.
  - exists 0, [OAccept rr [] false; OAccept rr [] false]. split; [reflexivity|]. split; [|reflexivity].
    eapply IPIn; [apply I_in|]. cbn [app].
    eapply IPOut; [exact (I_read (pipe strict) 0 x [x] rr [] false 1 (conj E eq_refl))|].
    eapply IPIn; [apply I_in|]. cbn [app].
    eapply IPOut; [exact (I_read (pipe strict) 1 x [] rr [] false 1 (conj E eq_refl))|].
    apply IPStop.
  - intros (s0 & os & I0 & R & Ev). cbn in I0. subst s0.
    destruct (iprun_inv _ _ _ _ _ R) as [->|[(y & t' & Et & R1)|(o & c' & os' & -> & St & _)]].
    + discriminate Ev.
    + injection Et as <- <-. rewrite app_nil_l in R1.
      destruct (iprun_inv _ _ _ _ _ R1) as [->|[(y & t' & Et & _)|(o & c' & os' & -> & St & R2)]];
        [discriminate Ev|discriminate Et|].
      destruct (ieout_inv _ _ _ _ _ _ St) as ((Eo & Es) & H). change (spec strict (x ++ x) = o) in Eo. rewrite E2 in Eo. subst o.
      destruct H as (Hb & Ht & Hs). rewrite Ex in Es. cbn in Es.
      destruct c' as [cs cb ct cst]. cbn in Es, Hb, Ht, Hs. subst cs cb ct cst.
      destruct (iprun_inv _ _ _ _ _ R2) as [->|[(y & t' & Et & _)|(o2 & c2 & os2 & -> & St2 & _)]];
        [discriminate Ev|discriminate Et|].
      destruct (ieout_inv _ _ _ _ _ _ St2) as ((Eo2 & _) & _). cbn in Eo2. subst o2. discriminate Ev.
    + destruct (ieout_inv _ _ _ _ _ _ St) as ((Eo & _) & H). cbn [pipe_rd] in Eo.
      assert (En : spec strict [] = ONeedMore) by (vm_compute; reflexivity). rewrite En in Eo. subst o.
      destruct H as (Ht & _). discriminate Ht.
Qed.

(** ** PES38: the reverse simulation *)
Definition wst (ws : list qwrite) : St := @CompTrace.St byte qwrite V ws [] false 0 [] 0 false.

Lemma writes_exec P L r0 ws : sp_init P r0 -> Forall L ws -> exists h, SExec P L ((wst ws, r0) :: h).
Proof.
  intros Ir. induction ws as [|w ws IH] using rev_ind; intros Fw.
  - exists []. exact (SXInit P L r0 Ir).
  - apply Forall_app in Fw as [Fw Fl]. inversion Fl as [|w' l Lw _]; subst.
    destruct (IH Fw) as (h & X). exists ((wst ws, r0) :: h).
    apply (SXStep P L _ _ (EWrite qwrite w) _ X). apply SOther; [discriminate|].
    exact (SWrite byte qwrite V qw_bytes L (fun _ => MMore) (wst ws) w Lw eq_refl).
Qed.

Lemma chunk_eq (w A y B : bytes) dlv : w = A ++ y ++ B -> length A = dlv -> firstn (length y) (skipn dlv w) = y.
Proof.
  intros -> <-. rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. cbn.
  rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r. reflexivity.
Qed.

Theorem pes38 P L ws xs r0 (Su : LSuffix P) : sp_init P r0 -> Forall L ws ->
  (exists z, concat xs ++ z = carrier qw_bytes ws) ->
  forall os c, IPath P (IC r0 [] xs IOpen) os c -> i_stat c <> IEnded ->
  exists h s r, SExec P L ((s, r) :: h) /\ s_fwd _ _ _ s = ws /\ wireS s = carrier qw_bytes ws /\ BInv s /\
    accv os = s_got _ _ _ s /\
    (i_stat c = IOpen <-> s_bclosed _ _ _ s = false) /\
    (i_stat c = IOpen -> i_st c = r /\ i_buf c = avl s) /\
    firstn (s_dlv _ _ _ s) (wireS s) ++ concat (i_todo c) = concat xs.
Proof.
  intros Ir Fw (z & Ez) os c Pa. remember (IC r0 [] xs IOpen) as c0 eqn:E0.
  induction Pa as [c|c os c1 e c2 Pa IH St]; intros Ne.
  - subst c. destruct (writes_exec P L r0 ws Ir Fw) as (h & X). exists h, (wst ws), r0.
    split; [exact X|]. split; [reflexivity|]. split; [unfold wireS, wire; cbn; apply app_nil_r|].
    split; [split; [cbn; lia|split; [cbn; lia|left; reflexivity]]|].
    split; [reflexivity|]. split; [split; reflexivity|]. split; [intros _; split; reflexivity|]. reflexivity.
  - assert (O1 : i_stat c1 = IOpen) by exact (istep_open P c1 e c2 St).
    destruct (IH E0 ltac:(rewrite O1; discriminate)) as (h & s & r & X & Hf & Hw & I & Ha & Hst & Hob & Hx).
    destruct (Hob O1) as (Hr & Hb). pose proof (proj1 Hst O1) as B.
    pose proof (sexec_live P L _ X s r (or_introl eq_refl)) as Lr.
    destruct St as [s1 b y t|s1 b t rq rest cl s' Sp|s1 b t k s' Sp|s1 b s' Sp]; cbn in Hr, Hb, Hx, O1 |- *; subst s1 b.
    + (* a chunk arrives: deliver it *)
      set (d := s_dlv _ _ _ s + length y).
      set (s2 := @CompTrace.St byte qwrite V (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) d (s_got _ _ _ s) (s_pos _ _ _ s) (s_bclosed _ _ _ s)).
      assert (Lf : length (firstn (s_dlv _ _ _ s) (wireS s)) = s_dlv _ _ _ s)
        by (rewrite length_firstn; destruct I as (_ & L2 & _); lia).
      assert (Ew : wireS s = firstn (s_dlv _ _ _ s) (wireS s) ++ y ++ (concat t ++ z)).
      { transitivity (concat xs ++ z); [rewrite Hw; symmetry; exact Ez|]. rewrite <- Hx. rewrite <- !app_assoc. reflexivity. }
      assert (Ld : d <= length (wireS s)).
      { unfold d. pose proof (f_equal (@length byte) Ew) as Lw. rewrite !length_app, Lf in Lw. lia. }
      assert (Hs2 : HStep L (fun _ => MMore) s (EDeliver qwrite d) s2)
        by (apply SDeliver; [unfold d; lia|exact Ld]).
      destruct (deliver_facts s s2 I eq_refl eq_refl ltac:(unfold s2, d; cbn; lia)) as (Fa & Fd).
      assert (Ec : chunk s s2 = y).
      { unfold chunk. change (wireS s2) with (wireS s). change (s_dlv _ _ _ s2) with d. unfold d.
        replace (s_dlv _ _ _ s + length y - s_dlv _ _ _ s) with (length y) by lia. exact (chunk_eq _ _ _ _ _ Ew Lf). }
      rewrite Ec in Fa, Fd.
      assert (Nd : EDeliver qwrite d <> ERd) by discriminate.
      exists ((s, r) :: h), s2, r. split; [exact (SXStep P L _ _ _ _ X (SOther P L s r _ s2 Nd Hs2))|].
      split; [exact Hf|]. split; [exact Hw|]. split; [exact (binv_step L _ s _ s2 I Hs2)|].
      split; [rewrite app_nil_r; exact Ha|]. split; [exact Hst|]. split; [intros _; split; [reflexivity|symmetry; exact Fa]|].
      rewrite Fd, <- app_assoc. exact Hx.
    + (* a read *)
      set (o := OAccept rq rest cl).
      set (s2 := @CompTrace.St byte qwrite V (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) (s_dlv _ _ _ s)
                   (s_got _ _ _ s ++ [(req_method rq, req_target rq, req_body rq)])
                   (s_pos _ _ _ s + (length (avl s) - length rest)) cl).
      assert (Hs2 : HStep L (omr o) s ERd s2) by (apply SReadAcc; [exact B|reflexivity]).
      exists ((s, r) :: h), s2, (if goes_on hcont o then s' else r).
      split; [exact (SXStep P L _ _ _ _ X (SRead P L s r o s' s2 Sp Hs2))|].
      split; [exact Hf|]. split; [exact Hw|]. split; [exact (binv_step L _ s _ s2 I Hs2)|].
      split; [rewrite accv_app, Ha; reflexivity|].
      split; [destruct cl; cbn; split; intros H; first [reflexivity|discriminate H]|].
      split; [|exact Hx]. intros Oc. destruct cl; [discriminate Oc|]. split; [reflexivity|].
      destruct (Su r Lr _ _ _ _ _ Sp) as (pre & Ep). symmetry.
      exact (consume_facts s s2 pre rest I eq_refl eq_refl eq_refl Ep).
    + (* a refusal *)
      set (s2 := @CompTrace.St byte qwrite V (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) (s_dlv _ _ _ s)
                   (s_got _ _ _ s) (s_pos _ _ _ s) true).
      assert (Hs2 : HStep L (omr (OReject k)) s ERd s2) by (apply SReadRej; [exact B|reflexivity]).
      exists ((s, r) :: h), s2, (if goes_on hcont (OReject k) then s' else r).
      split; [exact (SXStep P L _ _ _ _ X (SRead P L s r (OReject k) s' s2 Sp Hs2))|].
      split; [exact Hf|]. split; [exact Hw|]. split; [exact (binv_step L _ s _ s2 I Hs2)|].
      split; [rewrite accv_app, Ha; cbn; apply app_nil_r|].
      split; [split; intros H; discriminate H|]. split; [intros H; discriminate H|exact Hx].
    + (* the end of input: no ES counterpart *)
      exfalso. apply Ne. reflexivity.
Qed.

(** ** PES-F02 in the shared vocabulary of [P3Stable] *)
Theorem graph_graphof P s M : Graph P s M <-> GraphOf P s M.
Proof. split; intros H; exact H. Qed.

(** The stateful contract gives every live state [OStable] and
    [OutputDet]. *)
Theorem scontract_ostable P prof b s : SContract P prof b -> SLive P s -> OStable P s /\ OutputDet P s.
Proof.
  intros C Ls. split; [split|].
  - intros x z r rest c s1 o s2 S1 S2. exact (live_accept_stable P prof b s x z r rest c o s1 s2 C Ls S1 S2).
  - intros x z k s1 o s2 S1 S2. exact (live_reject_stable P prof b s x z k o s1 s2 C Ls S1 S2).
  - intros x o1 o2 s1 s2 S1 S2. exact (scontract_outdet P prof b s x o1 o2 s1 s2 C Ls S1 S2).
Qed.

(** ... and not [FStable] or [PFStable]: the initial state of
    [pipe strict] is a counterexample. *)
Theorem pipe_not_fstable : SLive (pipe strict) 0 /\ ~ FStable (pipe strict) 0 /\ ~ PFStable (pipe strict) 0.
Proof.
  destruct w_ok_accept as (rr & E). set (x := qw_bytes w_ok) in *.
  assert (Ex : exists a x', x = a :: x') by (eexists; eexists; vm_compute; reflexivity).
  destruct Ex as (a & x' & Ex).
  assert (En : spec strict [] = ONeedMore) by (vm_compute; reflexivity).
  assert (S1 : sp_step (pipe strict) 0 x (OAccept rr [] false) 1) by (split; [exact E|reflexivity]).
  split; [apply RInit; reflexivity|]. split.
  - intros (Fa & _ & _). destruct (Fa x x rr [] 1 S1) as (s2 & (_ & Es2) & Fl).
    rewrite Ex in Es2. cbn in Es2. subst s2.
    assert (R1 : Run hcont (pipe strict) 1 x [OAccept rr [] false; ONeedMore]).
    { apply (RunCont hcont (pipe strict) 1 x (OAccept rr [] false) [] 1); [exact (conj E eq_refl)|reflexivity|].
      apply (RunEnd hcont (pipe strict) 1 [] ONeedMore 1); [exact (conj En eq_refl)|reflexivity]. }
    pose proof (Fl _ _ R1) as R2. inversion R2 as [s0 x0 o0 s0' (Eo & _) _|s0 x0 o0 y0 s0' os0 (Eo & _) _ _]; subst;
      cbn in Eo; discriminate Eo.
  - intros (Fa & _ & _). destruct (Fa x x rr [] 1 S1) as (s2 & (_ & Es2) & Fl).
    rewrite Ex in Es2. cbn in Es2. subst s2.
    assert (R1 : PRun hcont (pipe strict) 1 x [OAccept rr [] false]).
    { apply (PCont hcont (pipe strict) 1 x (OAccept rr [] false) [] 1); [exact (conj E eq_refl)|reflexivity|apply PNil]. }
    pose proof (Fl _ _ R1) as R2. inversion R2 as [|s0 x0 o0 s0' (Eo & _) _|s0 x0 o0 y0 s0' os0 (Eo & _) _ _]; subst;
      cbn in Eo; discriminate Eo.
Qed.

(** PES-O18: [pes39_complete] with [PFStable] on the live states in place
    of [IStable]. *)
Corollary pes39_pf P prof b L s r t : SContract P prof b -> CompatB b L ->
  (forall s, Live hcont P s -> PFStable P s) ->
  SExec P L ((s, r) :: t) -> s_bclosed _ _ _ s = false ->
  exists os, VPObs P (firstn (s_dlv _ _ _ s) (wireS s)) (map vw os) /\ accv os = s_got _ _ _ s /\
    SDSafeSt s (map fst ((s, r) :: t)).
Proof.
  intros C Cb F X B. destruct (pes39 P prof b L s r t C Cb X) as (r0 & os & c & _ & _ & (_ & Ca & _ & _ & Co) & Ob & Sf).
  exists os. split; [|exact (conj Ca Sf)]. destruct (Co B) as (_ & _ & _ & Cx). rewrite <- Cx.
  exact (pfstable_inc_psound P _ _ F Ob).
Qed.

(** PES-F03: the [IStable] version is a corollary of the [PFStable] one. *)
Corollary pes39_complete_via_pf P prof b L s r t : SContract P prof b -> CompatB b L -> IStable P ->
  SExec P L ((s, r) :: t) -> s_bclosed _ _ _ s = false ->
  exists os, VPObs P (firstn (s_dlv _ _ _ s) (wireS s)) (map vw os) /\ accv os = s_got _ _ _ s /\
    SDSafeSt s (map fst ((s, r) :: t)).
Proof.
  intros C Cb Is X B. apply (pes39_pf P prof b L s r t C Cb); [|exact X|exact B].
  intros s0 L0. exact (proj2 (istable_live_fstable P Is s0 L0)).
Qed.

(** PES-F03: a stateful implementation contract of the P3 line
    ([P3Contract.SImplContract P Q]) supplies the prefix stability that
    [pes39_pf] needs on the implementation [P]. *)
Corollary pes39_simpl P Q prof b L s r t : SContract P prof b -> CompatB b L -> SImplContract P Q ->
  SExec P L ((s, r) :: t) -> s_bclosed _ _ _ s = false ->
  exists os, VPObs P (firstn (s_dlv _ _ _ s) (wireS s)) (map vw os) /\ accv os = s_got _ _ _ s /\
    SDSafeSt s (map fst ((s, r) :: t)).
Proof.
  intros C Cb (_ & F) X B. apply (pes39_pf P prof b L s r t C Cb); [|exact X|exact B].
  intros s0 L0. exact (proj2 (F s0 L0)).
Qed.
