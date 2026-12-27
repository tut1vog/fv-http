(** * HS-V-C, HS586-HS590 (file HSCond): one conditional safety theorem, with the conditions sorted

    The main proposition - every execution of [HSFinal.DomRange] escapes
    [HCCv1.Viol] - is still open.  What can be stated now is the
    conditional form the review asked for: a theorem that quantifies over
    executions directly and keeps every remaining condition visible and
    sorted into

    - RFC obligations: what [HSFinal.DomRange] itself gives (both sides at
      [HFContext.Should], every response's status in 100-599);
    - the target subdomain: the connection's own 408 is the last response
      of the connection;
    - extra safety policy: the parts of the domain that are a choice, not
      an obligation ([HSClose.CloseOn408] is the configuration's, and the
      [Should] level is the chosen compliance grade);
    - proof-technical conditions: the projection being the run's layout
      ([HSLayout.LayoutOk]), the candidate's own judgement on the stripped
      observation, and the shape conditions of the run.

    [dom_range_tail_iff] is that theorem.  Two of the five obligations of
    [HSPrefix.tail_safe] are discharged inside it: [RResolve.StatOK] from
    the layout ([HSSeam.layout_statok]) and [RResolve.FinalOK] from the
    domain ([HSFinal.finalok_of_run_range]).  The rest stay as named
    hypotheses, which is exactly the list that HS591 and later have to
    work through. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** [RHop5.FunR] is another thing the layout gives *)

Corollary layout_funr meth k s ts sts (L : LayoutOk meth k s ts sts) :
  Forall (fun t => t <> []) ts -> FunR sts.
Proof.
  intros Ne x s1 s2 H1 H2.
  destruct (In_nth_error _ _ H1) as (n & En).
  exact (eq_sym (layout_span_status meth k s ts sts L Ne n x s1 En s2 H2)).
Qed.

(** ** The conditional theorem *)

Theorem dom_range_tail_iff
    (cx : HFTargetUri.inbound) (g : request -> nat) (meth : bytes)
    c d l k s ss (ts : list bytes) (sts : list ((nat * nat) * nat))
    (cpre : list (nat * (nat * nat))) (i n : nat) (sp : nat * nat) :
  (* RFC obligations and the chosen compliance grade, all inside [DomRange] *)
  DomRange c d (k, s) ss ->
  (* the run, and the shape conditions [HSResolve.resolves_of_run] asks of it *)
  STRun c d l (k, s) -> Framings k s -> reads k ->
  i = length (ir_of k s) -> i <= c_owner k -> i <= s_done s -> i < length (iw_of k) ->
  length (got_of i (c_got k)) = 1 ->
  ic_ev l = cpre ++ [(i, sp)] ->
  (* proof-technical: the span table is this run's layout, and the tail
     span carries the connection's own 408 *)
  LayoutOk meth k s ts sts -> Forall (fun t => t <> []) ts ->
  nth_error sts n = Some (sp, 408) ->
  (* what [FinalOK] still needs beyond the domain: the earlier statuses are
     the server's own, and none of them is a 101 *)
  (forall j sp' st, j < i -> lastr (RHccI.recs_at cpre j) = Some sp' -> In (sp', st) sts ->
     exists ws r n', nth_error (vgroups s) j = Some ws /\ nth_error ws n' = Some r /\
       S n' = length (RHccI.recs_at (ic_ev l) j) /\ st = rsp_status r) ->
  (forall j ws r n', j < i -> nth_error (vgroups s) j = Some ws -> nth_error ws n' = Some r ->
     rsp_status r <> 101) ->
  (* the two bookkeeping conditions of [HSPrefix.tail_safe] *)
  (exists st, In (sp, st) sts) ->
  (forall j, j < i -> exists s' st, lastr (RHccI.recs_at cpre j) = Some s' /\ In (s', st) sts) ->
  exists gtab, forall (o : @RHccI.iobs qview) (wv rv : list ((nat * nat) * rview)),
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
    RHccI.ip o = None ->
    RHccI.ic o = cpre ++ [(i, sp)] ->
    RHccI.ig o = gtab ++ [(sp, None)] ->
    RHccI.ObsWF o -> OneTail o sp -> RHccI.HCCI qok (strip o cpre) ->
    (HCCv1.Safe (one o [] true sts wv rv) <->
       (ConnWF qm rmeth o (wv, rv) /\ EndWF rclose o wv true /\ StatOne sts rv /\
        Views qfull o /\ ConnFull rfullc o (wv, rv) /\
        (exists r, In (sp, r) wv /\ HCCv1.lfull r) /\ Agree rokc (wv, rv))).
Proof.
  intros Dr T Fr Rd Ei Io Is Iw Lg Ec L Ne Es Hcorr H101 Est Kn.
  (* [FunR] from the layout as well *)
  assert (Fu : FunR sts) by exact (layout_funr meth k s ts sts L Ne).
  (* [StatOK] from the layout, with no attribution condition *)
  assert (So : StatOK sts sp) by exact (layout_statok meth k s ts sts L Ne n sp Es).
  (* [FinalOK] from the domain's status range *)
  assert (Fo : FinalOK cpre i sts)
    by exact (finalok_of_run_range c d l k s cpre i sp sts ss Dr T Fr Rd Io Ec Hcorr H101).
  destruct (resolves_of_run cx g c d l k s cpre i sp T Fr Rd Ei Io Is Iw Lg Ec)
    as (gtab & _ & Hres).
  exists gtab. intros o wv rv Ew Er Ip Eic Eig Wf Ot Hc.
  exact (tail_safe o cpre i sp sts wv rv Wf Ip (ex_intro _ _ Ew)
           (Hres o Ew Er Ip Eic Eig) Ot Hc Fu So Fo Est Kn).
Qed.

(** ** The premise set is satisfiable: the 200 run with the empty idle method

    [HFMulti.Framings] does not follow from the domain
    ([HSBoth.dom_both_framings_no]), so a conditional theorem that asks
    for it has to be shown non-vacuous.  With nothing read, the method the
    server answers for is the empty one ([answers_for_nil]), which is not
    HEAD, and then this line's 200 run satisfies [Framings] too. *)

Lemma answers_for_nil : AnswersFor ([] : bytes) [].
Proof.
  assert (E : head_pre lenient_req (S (length ([] : bytes))) [] = None)
    by (vm_compute; reflexivity).
  split.
  - intros m' t' v' x1 R.
    destruct (head_pre_complete _ _ _ _ R (S (length ([] : bytes))) ltac:(cbn; lia))
      as (f & E' & _). congruence.
  - intros _. left. split; discriminate.
Qed.

Lemma ok3_framings : Framings (bk8 ok3 ok3_r) (bs7 ok3 ok3_r []).
Proof.
  intros i a mm q Ea Ef Eq.
  destruct i as [|[|i]]; cbn in Ea, Eq; try discriminate.
  - injection Ea as <-. vm_compute in Ef. discriminate Ef.
  - injection Ea as <-. injection Eq as <-. vm_compute in Ef. injection Ef as <-.
    vm_compute. reflexivity.
  - rewrite nth_error_nil in Ea. discriminate Ea.
Qed.

(** ** The run-level route needs [HFClientConn.reads], and the target
       subdomain's end states do not have it

    [HSResolve.resolves_of_run] asks [reads k].  In the runs this line
    cares about the client archives the connection's own 408 and closes in
    the same step, so at the state where the last record exists the client
    is at [HFClientConn.MClosed] and [reads] is false.  That is why
    [dom_range_tail_iff] cannot be instantiated on them, and why the
    second form below takes [RResolve.Resolves0] as a hypothesis instead
    of deriving it from the run.  Re-deriving [resolves_of_run] for a
    closed client is work for HS591 and later. *)

Theorem layout_tail_iff (meth : bytes) k s (ts : list bytes) (sts : list ((nat * nat) * nat))
    (o : @RHccI.iobs qview) (cpre : list (nat * (nat * nat))) (i n : nat) (sp : nat * nat)
    (wv rv : list ((nat * nat) * rview)) :
  (* proof-technical: the span table is this run's layout *)
  LayoutOk meth k s ts sts -> Forall (fun t => t <> []) ts ->
  nth_error sts n = Some (sp, 408) ->
  (* the observation's own shape *)
  RHccI.ObsWF o -> RHccI.ip o = None -> (exists w, RHccI.iw o = Some w) ->
  Resolves0 o true cpre i sp -> OneTail o sp -> RHccI.HCCI qok (strip o cpre) ->
  (* what the domain gives, kept as a hypothesis here *)
  FinalOK cpre i sts ->
  (exists st, In (sp, st) sts) ->
  (forall j, j < i -> exists s' st, lastr (RHccI.recs_at cpre j) = Some s' /\ In (s', st) sts) ->
  (HCCv1.Safe (one o [] true sts wv rv) <->
     (ConnWF qm rmeth o (wv, rv) /\ EndWF rclose o wv true /\ StatOne sts rv /\
      Views qfull o /\ ConnFull rfullc o (wv, rv) /\
      (exists r, In (sp, r) wv /\ HCCv1.lfull r) /\ Agree rokc (wv, rv))).
Proof.
  intros L Ne Es Wf Ip Ew R Ot Hc Fo Est Kn.
  exact (tail_safe o cpre i sp sts wv rv Wf Ip Ew R Ot Hc
           (layout_funr meth k s ts sts L Ne)
           (layout_statok meth k s ts sts L Ne n sp Es) Fo Est Kn).
Qed.

(** That form does have a run: the 200-then-408 witness, with every
    hypothesis discharged. *)
Theorem after_cond (m : bytes) (v : qview) :
  HCCv1.Safe (one (oafter v) [] true sts_after wv_after rv_after) <->
     (ConnWF qm rmeth (oafter v) (wv_after, rv_after) /\
      EndWF rclose (oafter v) wv_after true /\ StatOne sts_after rv_after /\
      Views qfull (oafter v) /\ ConnFull rfullc (oafter v) (wv_after, rv_after) /\
      (exists r, In (sp408, r) wv_after /\ HCCv1.lfull r) /\ Agree rokc (wv_after, rv_after)).
Proof.
  apply (layout_tail_iff (B "GET") ak8 (as7 m) [ok3; HFMultiEx.t408] sts_after
           (oafter v) [(0, sp200)] 1 1 sp408 wv_after rv_after (after_layout m)).
  - repeat constructor; vm_compute; discriminate.
  - vm_compute. reflexivity.
  - exact (proj1 (after_obswf v)).
  - reflexivity.
  - exists [(sq0, v); (sq1, v)]. reflexivity.
  - exact (after_resolves v).
  - split; [right; left; reflexivity|].
    intros sp0 [E|[E|[]]].
    + discriminate E.
    + inversion E. reflexivity.
  - exact (proj1 (RHccI.hccix_nil qok _) (after_strip v)).
  - exact after_finalok.
  - exists 408. right. left. reflexivity.
  - intros j Lj. assert (j = 0) as -> by lia.
    exists sp200, 200. split; [vm_compute; reflexivity|left; reflexivity].
Qed.
