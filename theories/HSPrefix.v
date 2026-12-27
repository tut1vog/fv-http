(** * HS524–HS530: the connection-level 408 after any finite prefix

    [HSSafe6.idle_safe_views] judged the 408 after no request at all, and
    [HSAfter.after_safe] the 408 after one completed exchange.  The two
    proofs are the same proof twice: in both, the prefix enters HCC v1's
    verdict only through three things - the candidate's judgement on the
    observation with the resolving record taken away
    ([RResolve.strip]), the statuses of the earlier requests' last
    responses ([RResolve.FinalOK] and the completeness clause), and the
    two components' views of the responses.  Nothing in the verdict
    counts the prefix or looks inside it.

    This file says that once: [tail_safe] is the verdict for an
    observation whose only connection-level response is its last, with a
    prefix of any finite length.  [HSSafe6]'s run and [HSAfter]'s run are
    then the same theorem twice over ([idle_safe_via_tail],
    [after_safe_via_tail]), which is what HS530 asked for.

    [hcci_snoc_none] is the other half of the generalisation, for the
    projection side: a request the reader never read, with no response of
    its own, extends any judged observation.  That is what the client's
    unread last request is in both runs. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSLimit HSClose HSJudge HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS524: a request the reader never read extends any judgement

    The reader read no further, so the new request answers nothing and
    nothing is recorded under it.  The candidate's history gains one
    transaction with no response. *)
Theorem hcci_snoc_none (o o' : @RHccI.iobs qview) w sp v :
  RHccI.iw o = Some w -> RHccI.iw o' = Some (w ++ [(sp, v)]) ->
  RHccI.ir o' = RHccI.ir o -> RHccI.ip o' = None -> RHccI.ic o' = RHccI.ic o ->
  (forall j, RHccI.inst_at (RHccI.ig o') j = RHccI.inst_at (RHccI.ig o) j) ->
  (forall i s0, In (i, s0) (RHccI.ic o) -> i < length w) ->
  RHccI.Seq (map fst (w ++ [(sp, v)])) ->
  RHccI.HCCI qok o -> RHccI.HCCI qok o'.
Proof.
  intros Ew Ew' Er Ep Ec Eg Kn Sq (H & V & (W1 & W2 & W3) & (R1 & R2 & R3)).
  destruct (W1 w Ew) as (Esp & Eval).
  assert (Elen : length H = length w)
    by (rewrite <- (length_map RHccI.isp H), <- Esp, length_map; reflexivity).
  exists (H ++ [(sp, v, [])]).
  assert (Esp' : map RHccI.isp (H ++ [(sp, v, [])]) = map fst (w ++ [(sp, v)]))
    by (rewrite !map_app; cbn [map RHccI.isp fst snd]; rewrite Esp; reflexivity).
  assert (Erest : forall j, j < length H -> RHccI.resp_of (H ++ [(sp, v, [])]) j = RHccI.resp_of H j).
  { intros j Lj. unfold RHccI.resp_of. rewrite nth_error_app1 by exact Lj. reflexivity. }
  split; [unfold RHccI.ValidI; rewrite Esp'; exact Sq|].
  split.
  - split; [intros w0 E; rewrite Ew' in E; injection E as <-; split;
            [exact (eq_sym Esp')
            |rewrite !map_app; cbn [map RHccI.ival fst snd]; rewrite Eval; reflexivity]|].
    split.
    + intros i Ne. rewrite Ec in Ne |- *.
      destruct (W2 i Ne) as (Li & Pr).
      rewrite length_app, Erest by exact Li. cbn [length].
      split; [lia|exact Pr].
    + intros i k s0 I0 Lk. rewrite Ec in I0 |- *.
      pose proof (Kn k s0 I0) as Lkw. rewrite <- Elen in Lkw.
      rewrite Erest by lia. exact (W3 i k s0 I0 Lk).
  - split.
    + intros j sp0 v0 N. rewrite Er in N. destruct (R1 j sp0 v0 N) as (v1 & g0 & Nh & Ok).
      exists v1, g0. split; [rewrite nth_error_app1; [exact Nh|]|exact Ok].
      apply nth_error_Some. rewrite Nh. discriminate.
    + split; [intros sp0 E; rewrite Ep in E; discriminate E|].
      intros j. rewrite Eg.
      destruct (Nat.lt_ge_cases j (length H)) as [Lj|Lj]; [rewrite Erest by exact Lj; exact (R3 j)|].
      rewrite (R3 j). unfold RHccI.resp_of.
      destruct (Nat.eq_dec j (length H)) as [->|Ne].
      * rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. cbn [nth_error RHccI.iresp snd].
        rewrite (proj2 (nth_error_None H (length H)) ltac:(lia)). reflexivity.
      * rewrite (proj2 (nth_error_None H j) Lj).
        rewrite (proj2 (nth_error_None (H ++ [(sp, v, [])]) j)
                   ltac:(rewrite length_app; cbn [length]; lia)).
        reflexivity.
Qed.

(** ** HS526: the resolving record of such an observation is unique

    If the only connection-level response is [s], then [Resolves0] has
    only one solution: the span is [s], the index is the number of
    requests the reader read, and the records before it are the rest. *)
Theorem resolves_unique (o : @RHccI.iobs qview) c i s c' i' s' :
  (forall sp, In (sp, None) (RHccI.ig o) -> sp = s) ->
  Resolves0 o true c i s -> Resolves0 o true c' i' s' -> c' = c /\ i' = i /\ s' = s.
Proof.
  intros U (_ & _ & Ec & Ei & _) (_ & (g' & Eg') & Ec' & Ei' & _).
  assert (Es : s' = s) by (apply U; rewrite Eg'; apply in_or_app; right; left; reflexivity).
  assert (Eii : i' = i) by (rewrite Ei, Ei'; reflexivity).
  rewrite Es, Eii, Ec in Ec'. apply app_inj_tail in Ec' as (Ecc & _).
  split; [exact (eq_sym Ecc)|split; [exact Eii|exact Es]].
Qed.

(** ** HS527–HS528: the verdict for any finite prefix

    [OneTail o s]: [s] is the observation's only connection-level
    response, and it is one. *)
Definition OneTail (o : @RHccI.iobs qview) (s : span) : Prop :=
  In (s, None) (RHccI.ig o) /\ (forall sp, In (sp, None) (RHccI.ig o) -> sp = s).

Theorem tail_wf (o : @RHccI.iobs qview) (sts : list (span * nat)) (wv rv : list (span * rview)) :
  RHccI.ObsWF o -> RHccI.ip o = None -> FunR sts ->
  (HCCv1.WF (one o [] true sts wv rv) <->
     (ConnWF qm rmeth o (wv, rv) /\ EndWF rclose o wv true /\ StatOne sts rv)).
Proof.
  intros Wf Ip Fu. rewrite one_wf. unfold WfOne. split.
  - intros (_ & _ & Cw & Ew & _ & St). split; [exact Cw|split; [exact Ew|exact St]].
  - intros (Cw & Ew & St).
    split; [split; [exact Wf|constructor]|].
    split; [exact Fu|]. split; [exact Cw|]. split; [exact Ew|].
    split; [intros sp E; rewrite Ip in E; discriminate E|exact St].
Qed.

Theorem tail_complete (o : @RHccI.iobs qview) (c : list (nat * span)) (i : nat) (s : span)
                      (sts : list (span * nat)) (wv rv : list (span * rview)) :
  Resolves0 o true c i s -> OneTail o s -> (exists w, RHccI.iw o = Some w) ->
  (exists st, In (s, st) sts) ->
  (forall j, j < i -> exists s' st, lastr (RHccI.recs_at c j) = Some s' /\ In (s', st) sts) ->
  (HCCv1.Complete (one o [] true sts wv rv) <->
     (Views qfull o /\ ConnFull rfullc o (wv, rv) /\
      (exists r, In (s, r) wv /\ HCCv1.lfull r))).
Proof.
  intros R (Is & U) Ew Est Kn. rewrite one_complete. unfold CompleteOne. split.
  - intros (_ & Vw & _ & _ & Cf & Hl).
    split; [exact Vw|split; [exact Cf|exact (Hl s Is)]].
  - intros (Vw & Cf & Hl).
    split; [exact Ew|]. split; [exact Vw|].
    split; [intros s0 I0; rewrite (U s0 I0); exact Est|].
    split; [intros c' i' s' R' j Lj;
            destruct (resolves_unique o c i s c' i' s' U R R') as (-> & -> & ->);
            exact (Kn j Lj)|].
    split; [exact Cf|intros s0 I0; rewrite (U s0 I0); exact Hl].
Qed.

Theorem tail_cons (o : @RHccI.iobs qview) (c : list (nat * span)) (i : nat) (s : span)
                  (sts : list (span * nat)) (wv rv : list (span * rview)) :
  Resolves0 o true c i s -> RHccI.HCCI qok (strip o c) ->
  StatOK sts s -> FinalOK c i sts ->
  (HCCv1.Consistent (one o [] true sts wv rv) <-> Agree rokc (wv, rv)).
Proof.
  intros R Hc So Fo. rewrite one_cons. unfold ConsOne. split.
  - intros (_ & Ag). exact Ag.
  - intros Ag. split; [|exact Ag].
    right. exists c, i, s.
    split; [exact R|]. split; [apply RHccI.hccix_nil; exact Hc|].
    split; [exact So|exact Fo].
Qed.

(** HS530: one theorem for every finite prefix.  Of its hypotheses, only
    the first five mention the prefix at all, and none of them counts
    it. *)
Theorem tail_safe (o : @RHccI.iobs qview) (c : list (nat * span)) (i : nat) (s : span)
                  (sts : list (span * nat)) (wv rv : list (span * rview)) :
  RHccI.ObsWF o -> RHccI.ip o = None -> (exists w, RHccI.iw o = Some w) ->
  Resolves0 o true c i s -> OneTail o s -> RHccI.HCCI qok (strip o c) ->
  FunR sts -> StatOK sts s -> FinalOK c i sts ->
  (exists st, In (s, st) sts) ->
  (forall j, j < i -> exists s' st, lastr (RHccI.recs_at c j) = Some s' /\ In (s', st) sts) ->
  (HCCv1.Safe (one o [] true sts wv rv) <->
     (ConnWF qm rmeth o (wv, rv) /\ EndWF rclose o wv true /\ StatOne sts rv /\
      Views qfull o /\ ConnFull rfullc o (wv, rv) /\
      (exists r, In (s, r) wv /\ HCCv1.lfull r) /\ Agree rokc (wv, rv))).
Proof.
  intros Wf Ip Ew R Ot Hc Fu So Fo Est Kn. unfold HCCv1.Safe.
  rewrite (tail_wf o sts wv rv Wf Ip Fu),
          (tail_complete o c i s sts wv rv R Ot Ew Est Kn),
          (tail_cons o c i s sts wv rv R Hc So Fo).
  split.
  - intros ((Cw & Ewf & St) & (Vw & Cf & Hl) & Ag).
    split; [exact Cw|]. split; [exact Ewf|]. split; [exact St|].
    split; [exact Vw|]. split; [exact Cf|split; [exact Hl|exact Ag]].
  - intros (Cw & Ewf & St & Vw & Cf & Hl & Ag).
    split; [split; [exact Cw|split; [exact Ewf|exact St]]|].
    split; [split; [exact Vw|split; [exact Cf|exact Hl]]|exact Ag].
Qed.

(** ** HS527: what the exception asks of the prefix, named

    These are the two conditions of [RResolve.Resolves0] that mention the
    prefix at all: every earlier request was answered and its responses
    are exactly the records the client filed under it. *)
Theorem tail_prefix_match (o : @RHccI.iobs qview) c i s : Resolves0 o true c i s ->
  forall j, j < i -> RHccI.inst_at (RHccI.ig o) j <> [] /\
    RHccI.recs_at c j = RHccI.inst_at (RHccI.ig o) j.
Proof. intros (_ & _ & _ & _ & _ & _ & _ & P). exact P. Qed.

Theorem tail_resolved_empty (o : @RHccI.iobs qview) c i s : Resolves0 o true c i s ->
  RHccI.recs_at c i = [].
Proof. intros (_ & _ & _ & _ & _ & _ & E & _). exact E. Qed.

(** [RResolve.FinalKnown] is [RResolve.FinalOK] and more: [FinalOK] only
    bounds the statuses that are known, while [FinalKnown] also asks that
    each earlier request have a last response whose status is known.  The
    verdict needs [FinalOK] for consistency and the second half for
    completeness, which is why they enter [tail_safe] separately. *)
Theorem tail_safe_known (o : @RHccI.iobs qview) (c : list (nat * span)) (i : nat) (s : span)
                        (sts : list (span * nat)) (wv rv : list (span * rview)) :
  RHccI.ObsWF o -> RHccI.ip o = None -> (exists w, RHccI.iw o = Some w) ->
  Resolves0 o true c i s -> OneTail o s -> RHccI.HCCI qok (strip o c) ->
  FunR sts -> StatOK sts s -> FinalKnown c i sts -> (exists st, In (s, st) sts) ->
  (HCCv1.Safe (one o [] true sts wv rv) <->
     (ConnWF qm rmeth o (wv, rv) /\ EndWF rclose o wv true /\ StatOne sts rv /\
      Views qfull o /\ ConnFull rfullc o (wv, rv) /\
      (exists r, In (s, r) wv /\ HCCv1.lfull r) /\ Agree rokc (wv, rv))).
Proof.
  intros Wf Ip Ew R Ot Hc Fu So (Fo & Kn) Est.
  exact (tail_safe o c i s sts wv rv Wf Ip Ew R Ot Hc Fu So Fo Est Kn).
Qed.

(** ** HS530: [~ Viol] asks for strictly less than [Safe]

    Ruling out a violation needs only the candidate's own judgement on
    the stripped observation and the two components' agreement about each
    response.  It needs none of the completeness conditions - not the
    request views, not the full response views, not the statuses of the
    earlier responses being known.  So the two verdicts are kept
    apart. *)
Theorem tail_noviol (o : @RHccI.iobs qview) (c : list (nat * span)) (i : nat) (s : span)
                    (sts : list (span * nat)) (wv rv : list (span * rview)) :
  Resolves0 o true c i s -> RHccI.HCCI qok (strip o c) ->
  StatOK sts s -> FinalOK c i sts -> Agree rokc (wv, rv) ->
  ~ HCCv1.Viol (one o [] true sts wv rv).
Proof.
  intros R Hc So Fo Ag (_ & Nc).
  exact (Nc (proj2 (tail_cons o c i s sts wv rv R Hc So Fo) Ag)).
Qed.

(** ** HS529: the two witnesses are the same theorem twice

    For either observation the candidate-side obligations are discharged,
    so HCC v1's verdict on it is exactly the conditions on the two
    components' views of the responses - whatever those views are. *)
Corollary idle_tail_iff cx g q sq0 sp (wv rv : list (span * rview)) :
  fst sq0 < snd sq0 -> fst sp < snd sp ->
  (HCCv1.Safe (one (oidle (qvf cx g q) sq0 sp) [] true [(sp, 408)] wv rv) <->
     (ConnWF qm rmeth (oidle (qvf cx g q) sq0 sp) (wv, rv) /\
      EndWF rclose (oidle (qvf cx g q) sq0 sp) wv true /\ StatOne [(sp, 408)] rv /\
      Views qfull (oidle (qvf cx g q) sq0 sp) /\
      ConnFull rfullc (oidle (qvf cx g q) sq0 sp) (wv, rv) /\
      (exists r, In (sp, r) wv /\ HCCv1.lfull r) /\ Agree rokc (wv, rv))).
Proof.
  intros Lq Lp.
  apply (tail_safe (oidle (qvf cx g q) sq0 sp) [] 0 sp [(sp, 408)] wv rv).
  - exact (proj1 (oidle_xobswf (qvf cx g q) sq0 sp Lq Lp)).
  - reflexivity.
  - exists [(sq0, qvf cx g q)]. reflexivity.
  - exact (oidle_resolves (qvf cx g q) sq0 sp).
  - split; [left; reflexivity|].
    intros sp0 I0. destruct I0 as [E|[]]. exact (eq_sym (f_equal fst E)).
  - apply (proj1 (RHccI.hccix_nil qok _)). exact (oidle_strip (qvf cx g q) sq0 sp Lq).
  - intros x s1 s2 I1 I2. destruct I1 as [E1|[]], I2 as [E2|[]].
    exact (eq_trans (eq_sym (f_equal snd E1)) (f_equal snd E2)).
  - intros st I0. destruct I0 as [E|[]]. exact (eq_sym (f_equal snd E)).
  - intros j s0 st L. lia.
  - exists 408. left. reflexivity.
  - intros j L. lia.
Qed.

Corollary after_tail_iff g (wv rv : list (span * rview)) :
  (HCCv1.Safe (one (oafter (qvf cxh g gq)) [] true sts_after wv rv) <->
     (ConnWF qm rmeth (oafter (qvf cxh g gq)) (wv, rv) /\
      EndWF rclose (oafter (qvf cxh g gq)) wv true /\ StatOne sts_after rv /\
      Views qfull (oafter (qvf cxh g gq)) /\
      ConnFull rfullc (oafter (qvf cxh g gq)) (wv, rv) /\
      (exists r, In (sp408, r) wv /\ HCCv1.lfull r) /\ Agree rokc (wv, rv))).
Proof.
  apply (tail_safe (oafter (qvf cxh g gq)) [(0, sp200)] 1 sp408 sts_after wv rv).
  - exact (proj1 (after_obswf (qvf cxh g gq))).
  - reflexivity.
  - exists [(sq0, qvf cxh g gq); (sq1, qvf cxh g gq)]. reflexivity.
  - exact (after_resolves (qvf cxh g gq)).
  - split; [right; left; reflexivity|].
    intros sp0 I0. cbn [oafter RHccI.ig In] in I0.
    destruct I0 as [E|[E|[]]]; [discriminate (f_equal snd E)|exact (eq_sym (f_equal fst E))].
  - apply (proj1 (RHccI.hccix_nil qok _)). exact (after_strip (qvf cxh g gq)).
  - intros x s1 s2 I1 I2. exact (fun_two 200 408 x s1 s2 I1 I2).
  - intros st I0. cbn [In] in I0. destruct I0 as [E|[E|[]]]; vm_compute in E; congruence.
  - intros j s0 st L El I0. assert (j = 0) as -> by lia.
    cbn [RHccI.recs_at map filter fst snd Nat.eqb lastr rev app] in El.
    injection El as <-. cbn [In] in I0. destruct I0 as [E|[E|[]]]; vm_compute in E.
    + assert (st = 200) by congruence. lia.
    + exfalso. congruence.
  - exists 408. right. left. reflexivity.
  - intros j L. assert (j = 0) as -> by lia.
    exists sp200, 200. split; [reflexivity|left; reflexivity].
Qed.
