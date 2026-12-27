(** * HS478: the idle 408 of HF, judged by HCC v1

    [HFMultiEx.idle_crosses] is the run HS465 reported the old candidate
    saying no to: a client sends a GET, the server answers 408 without
    ever reading it (its record is [HFSeq.Idled]), and the client files
    that 408 under its request.  SD-II ruled that a verdict of the old
    candidate on this run does not transfer to HCC v1 (R-III-7), and HCC
    v1 carries the 408 exception of [RResolve.Resolves0].  This file
    re-checks the run against the frozen candidate and finds it safe.

    The projection is the run's own: the writer's views are the client's
    requests, the reader's views are the server's reads (none -- the
    server read nothing, so [ir] is empty), [ip] is [None] (the server
    has no partial read), the one interval of [ig] is the response the
    server wrote, untagged because it was generated for no request (HS462
    and [HSIdle.idle_forces_none]), and [ic] is the client's own record of
    that response under request 0.  The writer's view of that response
    carries no method, because the server never read one.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint SORead SOResp
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict
  HSHccFix HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** A writer's view of a response it generated for no request

    The server read no request, so it has no method for this response;
    everything else is the response's own. *)
Definition rv_conn (rend last : bool) (r : response) : rview :=
  RV (Some (rsp_status r)) None (Some (if interim (rsp_status r) then Interim else Final))
     (Some (Len (length (rsp_body r)))) (Some (rend && last)).

Lemma rv_conn_lfull rend l r : HCCv1.lfull (rv_conn rend l r).
Proof. repeat split; discriminate. Qed.

Lemma seq_nil : RHccI.Seq ([] : list span).
Proof. split; [intros i j L1 L2; cbn in L2; lia|intros j Lj; cbn in Lj; lia]. Qed.

Lemma seq_one sp : fst sp < snd sp -> RHccI.Seq [sp].
Proof.
  intros L. split; [intros i j L1 L2; cbn [length] in L2; lia|].
  intros [|j] Lj; cbn [length] in Lj; [cbn [nth]; exact L|lia].
Qed.

(** ** The observation of such a connection

    One request written, nothing read, one untagged response, one record
    of it under request 0. *)
Definition oidle (v : qview) (sq0 sp : span) : @RHccI.iobs qview :=
  RHccI.IObs (Some [(sq0, v)]) [] None [(sp, None)] [(0, sp)].

Lemma oidle_xobswf v sq0 sp : fst sq0 < snd sq0 -> fst sp < snd sp ->
  RHccI.XObsWF (oidle v sq0 sp) [].
Proof.
  intros Lq Lp. split; [|constructor]. unfold RHccI.ObsWF, oidle; cbn [RHccI.iw RHccI.ir RHccI.ig RHccI.ic].
  split; [intros w E; injection E as <-; cbn [map fst]; exact (seq_one sq0 Lq)|].
  split; [cbn [map]; exact seq_nil|].
  split; [cbn [map fst]; exact (seq_one sp Lp)|cbn [map snd]; exact (seq_one sp Lp)].
Qed.

(** The 408 exception applies: the writer's last record resolves request
    0 by a response it generated for no request, and once that record is
    taken away the candidate's judgement holds. *)
Lemma oidle_resolves v sq0 sp : Resolves0 (oidle v sq0 sp) true [] 0 sp.
Proof.
  unfold Resolves0, oidle; cbn [RHccI.iw RHccI.ir RHccI.ip RHccI.ig RHccI.ic].
  split; [reflexivity|]. split; [exists []; reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [intros w E; injection E as <-; cbn [length]; lia|].
  split; [reflexivity|intros j L; lia].
Qed.

Lemma oidle_strip v sq0 sp : fst sq0 < snd sq0 ->
  RHccI.HCCIx qok (strip (oidle v sq0 sp) []) [].
Proof.
  intros Lq. apply RHccI.hccix_nil. exists [(sq0, v, [])].
  split; [cbn [map RHccI.isp fst snd]; exact (seq_one sq0 Lq)|].
  split.
  - split; [intros w E; injection E as <-; split; reflexivity|].
    split; [intros i N; exfalso; apply N; reflexivity|intros i k s []].
  - split; [intros j sp0 v0 N; destruct j; discriminate N|].
    split; [intros sp0 E; discriminate E|].
    intros [|[|j]]; reflexivity.
Qed.

Lemma oidle_hccixr v sq0 sp rst : fst sq0 < snd sq0 ->
  (forall st, In (sp, st) rst -> st = 408) ->
  HCCIxR qok (oidle v sq0 sp) [] true rst.
Proof.
  intros Lq S. right. exists [], 0, sp.
  split; [exact (oidle_resolves v sq0 sp)|].
  split; [exact (oidle_strip v sq0 sp Lq)|].
  split; [exact S|intros j s0 st L; lia].
Qed.

(** ** HCC v1's verdict on such a connection: safe

    [rc] is the reader's view of the 408 and [rw] the writer's.  The
    hypotheses are the two components' own data: the response's status is
    408, the reader's view is the response read for a request whose
    method it knows, and the writer's view carries the response's own
    content boundary. *)
(** The three verdict components of such a connection, each on its own.
    [WF] and [Consistent] hold whatever the target identity; only
    [Complete] needs it, which is what makes the undetermined target a
    gap and not a conflict (F196, F208). *)
Lemma idle_wf_views cx g q r sq0 sp :
  fst sq0 < snd sq0 -> fst sp < snd sp -> rsp_status r = 408 ->
  HCCv1.WF (one (oidle (qvf cx g q) sq0 sp) [] true [(sp, 408)]
                [(sp, rv_conn true true r)] [(sp, rv_of (req_method q) true true r)]).
Proof.
  intros Lq Lp Est.
  apply (proj2 (one_wf _ _ _ _ _ _)).
  split; [exact (oidle_xobswf _ sq0 sp Lq Lp)|].
    split; [intros x s1 s2 I1 I2; destruct I1 as [E1|[]], I2 as [E2|[]];
            injection E1 as _ <-; injection E2 as _ <-; reflexivity|].
    split.
    + split; [intros s a b I1 I2; destruct I1 as [E1|[]], I2 as [E2|[]];
              injection E1 as _ <-; injection E2 as _ <-; reflexivity|].
      split; [intros s a b I1 I2; destruct I1 as [E1|[]], I2 as [E2|[]];
              injection E1 as _ <-; injection E2 as _ <-; reflexivity|].
      split; [intros s r0 I0; destruct I0 as [E|[]]; injection E as <- _;
              exists None; left; reflexivity|].
      split; [intros s r0 I0; destruct I0 as [E|[]]; injection E as <- _;
              exists 0; left; reflexivity|].
      split.
      * intros s j r0 sp0 v I0 N _. destruct I0 as [E|[]]. discriminate E.
      * intros i s r0 w sp0 v I0 Ew N I1.
        destruct I0 as [E|[]]. injection E as <- <-.
        cbn [oidle RHccI.iw] in Ew. injection Ew as <-.
        cbn [nth_error] in N. injection N as _ <-.
        destruct I1 as [E|[]]. injection E as <-.
        unfold qvf. cbn [rv_of rmeth]. rewrite (proj1 (qv_faithful cx (g q) q)).
        intros a b E1 E2. injection E1 as <-. injection E2 as <-. reflexivity.
    + split.
      * intros s a r0 b I0 I1 Ec. destruct I0 as [E|[]]. injection E as <- <-.
        destruct I1 as [E|[]]. injection E as <-.
        cbn [rv_conn rclose] in Ec. injection Ec as <-.
        split; [intros _; split; [reflexivity|reflexivity]|intros _; reflexivity].
      * split; [intros sp0 E; discriminate E|].
        intros s st r0 I0 I1. destruct I0 as [E|[]]. injection E as <- <-.
        destruct I1 as [E|[]]. injection E as <-.
        intros st' E. cbn [rv_of rs] in E. injection E as <-. exact Est.
Qed.

Lemma idle_complete_views cx g q r sq0 sp :
  TargetDet cx q -> bnd_of (req_method q) r = Some (Len (length (rsp_body r))) ->
  HCCv1.Complete (one (oidle (qvf cx g q) sq0 sp) [] true [(sp, 408)]
                      [(sp, rv_conn true true r)] [(sp, rv_of (req_method q) true true r)]).
Proof.
  intros Td Ebnd.
  apply (proj2 (one_complete _ _ _ _ _ _)).
  split; [exists [(sq0, qvf cx g q)]; reflexivity|].
    split.
    + split.
      * intros x I0. unfold RHop3.wof, oidle in I0; cbn [RHccI.iw] in I0.
        destruct I0 as [E|[]]. subst x. cbn [snd]. apply qv_full. exact Td.
      * intros x []. 
    + split; [intros s I0; destruct I0 as [E|[]]; injection E as <-;
              exists 408; left; reflexivity|].
      split; [intros c' i s R j L; destruct R as (_ & _ & _ & Ei & _); cbn in Ei; lia|].
      split.
      * split; [intros s j I0; destruct I0 as [E|[]]; discriminate E|].
        split; [intros s I0; destruct I0 as [E|[]]; injection E as <-;
                exists (rv_conn true true r); left; reflexivity|].
        intros i s I0. destruct I0 as [E|[]]. injection E as <- <-.
        exists (rv_of (req_method q) true true r). split; [left; reflexivity|].
        apply rv_full. rewrite Ebnd. discriminate.
      * intros s I0. destruct I0 as [E|[]]. injection E as <-.
        exists (rv_conn true true r). split; [left; reflexivity|exact (rv_conn_lfull true true r)].
Qed.

Lemma idle_cons_views cx g q r sq0 sp :
  fst sq0 < snd sq0 -> rsp_status r = 408 ->
  bnd_of (req_method q) r = Some (Len (length (rsp_body r))) ->
  HCCv1.Consistent (one (oidle (qvf cx g q) sq0 sp) [] true [(sp, 408)]
                        [(sp, rv_conn true true r)] [(sp, rv_of (req_method q) true true r)]).
Proof.
  intros Lq Est Ebnd.
  assert (Ni : interim (rsp_status r) = false) by (rewrite Est; vm_compute; reflexivity).
  apply (proj2 (one_cons _ _ _ _ _ _)).
  split; [apply (oidle_hccixr _ sq0 sp _ Lq);
            intros st I0; destruct I0 as [E|[]]; injection E as <-; reflexivity|].
    intros s a b I1 I2. destruct I1 as [E1|[]], I2 as [E2|[]].
    injection E1 as <- <-. injection E2 as <-.
    unfold rokc. cbn [rv_conn rv_of rs rmeth rrole rbnd rclose]. rewrite Ni, Ebnd.
    split; [intros x y E E'; injection E as <-; injection E' as <-; reflexivity|].
    split; [intros x y E E'; discriminate E|].
    split; [intros x y E E'; injection E as <-; injection E' as <-; reflexivity|].
    split; [intros x y E E'; injection E as <-; injection E' as <-; reflexivity|].
    intros x y E E'; injection E as <-; injection E' as <-; reflexivity.
Qed.

(** ** HCC v1's verdict on such a connection: safe *)
Theorem idle_safe_views cx g q r sq0 sp :
  fst sq0 < snd sq0 -> fst sp < snd sp -> TargetDet cx q -> rsp_status r = 408 ->
  bnd_of (req_method q) r = Some (Len (length (rsp_body r))) ->
  HCCv1.Safe (one (oidle (qvf cx g q) sq0 sp) [] true [(sp, 408)]
                  [(sp, rv_conn true true r)] [(sp, rv_of (req_method q) true true r)]).
Proof.
  intros Lq Lp Td Est Ebnd.
  split; [exact (idle_wf_views cx g q r sq0 sp Lq Lp Est)|].
  split; [exact (idle_complete_views cx g q r sq0 sp Td Ebnd)|].
  exact (idle_cons_views cx g q r sq0 sp Lq Est Ebnd).
Qed.

(** ** HS478: the idle run of HF, judged safe by HCC v1

    The observation is the run's own: [iw] holds the client's request,
    [ir] is empty because the server read none, [ip] is [None], the one
    interval of [ig] is what the server wrote, untagged, and [ic] is the
    client's record of it under request 0. *)
Lemma r408_bnd : bnd_of (req_method gq) HFMultiEx.r408 = Some (Len (length (rsp_body HFMultiEx.r408))).
Proof. vm_compute. reflexivity. Qed.

Lemma t408_pos : 0 < length t408.
Proof. vm_compute. lia. Qed.

Theorem idle_hcc1_safe g : exists k s m o wv rv,
  Steady cl2 origin_idle (k, s) /\ JRun cl2 origin_idle jfresh (k, s) /\
  s_log s = [Idled m] /\ s_out s = t408 /\ c_all k = t408 /\ c_got k = [(0, HFMultiEx.r408)] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of k)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of k s) /\ RHccI.ip o = None /\
  RHccI.ig o = [((0, length t408), None)] /\ RHccI.ic o = [(0, (0, length t408))] /\
  HCCv1.Safe (one o [] true [((0, length t408), 408)] wv rv).
Proof.
  destruct idle_crosses as (k & s & m & Sy & F & Elog & Eall & Esaid & Eout & Ew & Esent & Eo & Eca & Egot & Em & Est & Ele & Ece & Epre).
  pose proof (steady_run _ _ _ Sy) as R.
  assert (Eiw : iw_of k = [(qspan k 0, gq)])
    by (unfold iw_of; rewrite Esent; reflexivity).
  assert (Eir : ir_of k s = []).
  { unfold ir_of. rewrite Elog. reflexivity. }
  assert (Lq : fst (qspan k 0) < snd (qspan k 0)).
  { pose proof (proj2 (iw_of_seq cl2 origin_idle k s R)) as Ne.
    rewrite Eiw in Ne. cbn [map fst] in Ne.
    exact (Ne 0 ltac:(cbn [length]; lia)). }
  exists k, s, m, (oidle (qvf cxh g gq) (qspan k 0) (0, length t408)),
    [((0, length t408), rv_conn true true HFMultiEx.r408)],
    [((0, length t408), rv_of (req_method gq) true true HFMultiEx.r408)].
  split; [exact Sy|]. split; [exact R|]. split; [exact Elog|]. split; [exact Eout|].
  split; [exact Eca|]. split; [exact Egot|].
  split; [cbn [oidle RHccI.iw]; rewrite Eiw; reflexivity|].
  split; [cbn [oidle RHccI.ir]; rewrite Eir; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (idle_safe_views cxh g gq HFMultiEx.r408 (qspan k 0) (0, length t408) Lq
           ltac:(cbn [fst snd]; exact t408_pos) gq_target Est r408_bnd).
Qed.

(** ** HS479: HS274's run, judged by HCC v1

    On HS274's run ([HSIdle.lax_crossing_run]) the client filed a 200 it
    read out of the 408's own body, while the only group the server ever
    decided is that 408.  Projected faithfully, the client's record sits
    at an interval inside the response the server wrote, not at the
    response's own interval; HCC v1 then says no. *)
Definition ocross (v : qview) (sq0 sp sp' : span) : @RHccI.iobs qview :=
  RHccI.IObs (Some [(sq0, v)]) [] None [(sp, None)] [(0, sp')].

Lemma ocross_not_hccixr v sq0 sp sp' rst : sp <> sp' ->
  ~ HCCIxR qok (ocross v sq0 sp sp') [] true rst.
Proof.
  intros Ne [X|(c & i & s & (_ & (gg & Eg) & Ec & _) & _)].
  - destruct X as (H & _ & (_ & Cw & _) & (_ & _ & Cr) & _).
    specialize (Cr 0). cbn [ocross RHccI.ig RHccI.inst_at filter map] in Cr.
    destruct (Cw 0 ltac:(cbn [ocross RHccI.ic RHccI.recs_at filter map Nat.eqb]; discriminate)) as (_ & P).
    cbn [ocross RHccI.ic RHccI.recs_at filter map Nat.eqb snd] in P.
    rewrite <- Cr in P. cbn [firstn length] in P. discriminate P.
  - cbn [ocross RHccI.ig RHccI.ic] in Eg, Ec.
    apply app_single_inv in Eg as (_ & Eg). apply app_single_inv in Ec as (_ & Ec).
    injection Eg as Es. injection Ec as _ Ec. subst s. exact (Ne Ec).
Qed.

Theorem cross_viol cx g q r r' sq0 sp sp' :
  fst sq0 < snd sq0 -> fst sp < snd sp -> fst sp' < snd sp' -> sp <> sp' ->
  HCCv1.Viol (one (ocross (qvf cx g q) sq0 sp sp') [] true [(sp, 408)]
                  [(sp, rv_conn true true r)] [(sp', rv_of (req_method q) true true r')]).
Proof.
  intros Lq Lp Lp' Ne. split.
  - apply (proj2 (one_wf _ _ _ _ _ _)).
    split.
    { split; [|constructor]. unfold RHccI.ObsWF, ocross;
        cbn [RHccI.iw RHccI.ir RHccI.ig RHccI.ic].
      split; [intros w E; injection E as <-; cbn [map fst]; exact (seq_one sq0 Lq)|].
      split; [cbn [map]; exact seq_nil|].
      split; [cbn [map fst]; exact (seq_one sp Lp)|cbn [map snd]; exact (seq_one sp' Lp')]. }
    split; [intros x s1 s2 I1 I2; destruct I1 as [E1|[]], I2 as [E2|[]];
            injection E1 as _ <-; injection E2 as _ <-; reflexivity|].
    split.
    + split; [intros s a b I1 I2; destruct I1 as [E1|[]], I2 as [E2|[]];
              injection E1 as _ <-; injection E2 as _ <-; reflexivity|].
      split; [intros s a b I1 I2; destruct I1 as [E1|[]], I2 as [E2|[]];
              injection E1 as _ <-; injection E2 as _ <-; reflexivity|].
      split; [intros s r0 I0; destruct I0 as [E|[]]; injection E as <- _;
              exists None; left; reflexivity|].
      split; [intros s r0 I0; destruct I0 as [E|[]]; injection E as <- _;
              exists 0; left; reflexivity|].
      split.
      * intros s j r0 sp0 v I0 N _. destruct I0 as [E|[]]. discriminate E.
      * intros i s r0 w sp0 v I0 Ew N I1.
        destruct I0 as [E|[]]. injection E as <- <-.
        cbn [ocross RHccI.iw] in Ew. injection Ew as <-.
        cbn [nth_error] in N. injection N as _ <-.
        destruct I1 as [E|[]]. injection E as <-.
        unfold qvf. cbn [rv_of rmeth]. rewrite (proj1 (qv_faithful cx (g q) q)).
        intros a b E1 E2. injection E1 as <-. injection E2 as <-. reflexivity.
    + split.
      * intros s a r0 b I0 I1 Ec. destruct I0 as [E|[]]. injection E as <- <-.
        destruct I1 as [E|[]]. injection E as <-.
        cbn [rv_conn rclose] in Ec. injection Ec as <-.
        split; [intros _; split; [reflexivity|reflexivity]|intros _; reflexivity].
      * split; [intros sp0 E; discriminate E|].
        intros s st r0 I0 I1. destruct I0 as [E|[]]. injection E as <- <-.
        destruct I1 as [E|[]]. injection E as Es _. exfalso. exact (Ne (eq_sym Es)).
  - intros Hc. exact (ocross_not_hccixr _ sq0 sp sp' _ Ne (proj1 (proj1 (one_cons _ _ _ _ _ _) Hc))).
Qed.

Lemma head408_pos : 0 < length head408.
Proof. vm_compute. lia. Qed.

Lemma smug_t_pos : length head408 < length (head408 ++ smug_t).
Proof. rewrite length_app. vm_compute. lia. Qed.

Theorem hs274_hcc1_viol g : exists (m : bytes) k s o wv rv,
  JRun cl_lax origin_late jfresh (k, s) /\
  c_sent k = [gq] /\ c_got k = [(0, smug_r)] /\ rsp_status smug_r = 200 /\
  nth_error (s_said s) 0 = Some [r408b] /\ rsp_status r408b = 408 /\
  s_out s = head408 ++ smug_t /\ c_all k = head408 ++ smug_t /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of k)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of k s) /\ RHccI.ip o = None /\
  RHccI.ig o = [((0, length (s_out s)), None)] /\
  RHccI.ic o = [(0, (length head408, length (c_all k)))] /\
  HCCv1.Viol (one o [] true [((0, length (s_out s)), 408)] wv rv).
Proof.
  destruct lax_crossing_run as (m & J).
  assert (Eiw : iw_of km5 = [(qspan km5 0, gq)]) by reflexivity.
  assert (Eir : ir_of km5 (sm4 m) = []) by reflexivity.
  assert (Lq : fst (qspan km5 0) < snd (qspan km5 0)).
  { pose proof (proj2 (iw_of_seq cl_lax origin_late km5 (sm4 m) J)) as Ne.
    rewrite Eiw in Ne. cbn [map fst] in Ne. exact (Ne 0 ltac:(cbn [length]; lia)). }
  assert (Ne : (0, length (head408 ++ smug_t)) <> (length head408, length (head408 ++ smug_t))).
  { intros E. injection E as E1. pose proof head408_pos. lia. }
  exists m, km5, (sm4 m),
    (ocross (qvf cxh g gq) (qspan km5 0) (0, length (head408 ++ smug_t))
            (length head408, length (head408 ++ smug_t))),
    [((0, length (head408 ++ smug_t)), rv_conn true true r408b)],
    [((length head408, length (head408 ++ smug_t)), rv_of (req_method gq) true true smug_r)].
  split; [exact J|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [ocross RHccI.iw]; rewrite Eiw; reflexivity|].
  split; [cbn [ocross RHccI.ir]; rewrite Eir; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (cross_viol cxh g gq r408b smug_r (qspan km5 0)
           (0, length (head408 ++ smug_t)) (length head408, length (head408 ++ smug_t)) Lq
           ltac:(cbn [fst snd]; exact (Nat.lt_trans 0 (length head408) _ head408_pos smug_t_pos))
           ltac:(cbn [fst snd]; exact smug_t_pos) Ne).
Qed.

(** ** HS480: a target whose identity cannot be determined

    F179's gap, on the projection HS uses.  A request view built from a
    request whose target class is not [SNTarget.TIdent] is not full, so
    the observation is not complete; nothing in it is inconsistent.  By
    F208 this is a condition of [Safe] alone: the verdict is a gap, not a
    conflict, and the [HCCv1.Viol] side of HS's results never carries
    this hypothesis. *)
Lemma not_views_undet cx g q sq0 w (o : @RHccI.iobs qview) :
  RHccI.iw o = Some w -> In (sq0, qvf cx g q) w ->
  SNTarget.tclass_of cx (fview_of q) <> SNTarget.TIdent -> ~ Views qfull o.
Proof.
  intros Ew I0 Tn (Hw & _).
  assert (Iw : In (sq0, qvf cx g q) (RHop3.wof o))
    by (unfold RHop3.wof; rewrite Ew; exact I0).
  destruct (Hw _ Iw) as (_ & (t & i & Et & Ec & _) & _).
  cbn [snd qvf qv_of qt] in Et. injection Et as <-.
  cbn [tview_of tcls] in Ec. exact (Tn Ec).
Qed.

Theorem undet_not_complete cx g q sq0 w o xs b sts wv rv :
  RHccI.iw o = Some w -> In (sq0, qvf cx g q) w ->
  SNTarget.tclass_of cx (fview_of q) <> SNTarget.TIdent ->
  ~ HCCv1.Complete (one o xs b sts wv rv).
Proof.
  intros Ew I0 Tn Hc.
  exact (not_views_undet cx g q sq0 w o Ew I0 Tn
           (proj1 (proj2 (proj1 (one_complete _ _ _ _ _ _) Hc)))).
Qed.

Corollary undet_not_safe cx g q sq0 w o xs b sts wv rv :
  RHccI.iw o = Some w -> In (sq0, qvf cx g q) w ->
  SNTarget.tclass_of cx (fview_of q) <> SNTarget.TIdent ->
  ~ HCCv1.Safe (one o xs b sts wv rv).
Proof.
  intros Ew I0 Tn (_ & Hc & _).
  exact (undet_not_complete cx g q sq0 w o xs b sts wv rv Ew I0 Tn Hc).
Qed.

(** The verdict itself, on the connection of HS478 with the target
    undetermined: a gap. *)
Theorem idle_gap_views cx g q r sq0 sp :
  fst sq0 < snd sq0 -> fst sp < snd sp -> rsp_status r = 408 ->
  bnd_of (req_method q) r = Some (Len (length (rsp_body r))) ->
  SNTarget.tclass_of cx (fview_of q) <> SNTarget.TIdent ->
  HCCv1.Gap (one (oidle (qvf cx g q) sq0 sp) [] true [(sp, 408)]
                 [(sp, rv_conn true true r)] [(sp, rv_of (req_method q) true true r)]).
Proof.
  intros Lq Lp Est Ebnd Tn.
  split; [exact (idle_wf_views cx g q r sq0 sp Lq Lp Est)|].
  split; [|exact (idle_cons_views cx g q r sq0 sp Lq Est Ebnd)].
  exact (undet_not_complete cx g q sq0 [(sq0, qvf cx g q)]
           (oidle (qvf cx g q) sq0 sp) [] true [(sp, 408)]
           [(sp, rv_conn true true r)] [(sp, rv_of (req_method q) true true r)]
           eq_refl (or_introl eq_refl) Tn).
Qed.

(** The same condition on the runs of HS476 and HS477: with the target
    undetermined their projections are not complete either, so the
    hypothesis [TargetDet] of HS490 is not an artefact of one shape. *)
Corollary undet_not_safe_run cx g q sq0 k o xs b sts wv rv :
  RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) -> In (sq0, q) (iw_of k) ->
  SNTarget.tclass_of cx (fview_of q) <> SNTarget.TIdent ->
  ~ HCCv1.Safe (one o xs b sts wv rv).
Proof.
  intros Ew I0 Tn.
  exact (undet_not_safe cx g q sq0 _ o xs b sts wv rv Ew
           (in_map (vrow (qvf cx g)) _ (sq0, q) I0) Tn).
Qed.
