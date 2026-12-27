(** * SD-II-RC: DCore v0.3 on one HTTP/1.1 connection

    RC01: the scope is one HTTP/1.1 connection between an HF client and an
    HF server ([HFConn.JStep]).  Proxies and multi-hop runs are not in this
    first candidate; the units that need them stay in the denominator.

    RC02-RC04: a unified execution is a list of tagged steps ([UTr]): each
    step says which side moved and carries both states.  Everything the
    three clauses read is a function of that one list: the final states
    ([ufin]), the joint labels ([ulj]), the server's event trace ([uls])
    and the security observation ([alpha]).  So the clauses cannot be fed
    from two different runs that only end in the same state (F124).  A
    unified execution is an HF joint run and every HF joint run has one
    ([utr_jrun], [jrun_utr]); its server trace is a [SOEvent.TRun]
    ([utr_trun]) and its joint labels a [SOFour.JTr] ([utr_jtr]).

    The domain asks for nothing else: no [Steady], [Keeps] or
    [BodyAgrees].  Those stay premises of the protocol theorems. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response Server HFContext HFSeq HFServerRead HFServerConn HFClientConn HFConn HFMulti HSIdle SORead SOResp SONs SOFour.
From FvHttp Require SOEvent SOWrite TwoHop HIHttp HISem HIAdmit HFTargetUri SNTarget SNField.
Import ListNotations.

(** ** RC02: the unified execution *)
Inductive side := SCli | SSrv.
Definition ustep : Type := (side * step)%type.

Definition ULegal (c : ccfg) (d : scfg) (y : ustep) : Prop :=
  match y with
  | (SCli, ((k, s), (k', s'))) => s' = s /\ KStep c k k' /\ Begins (c_all k') (s_out s) /\ FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s)
  | (SSrv, ((k, s), (k', s'))) => k' = k /\ SStep d s s' /\ Begins (s_all s') (c_out k) /\ FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k)
  end.

Inductive UTr (c : ccfg) (d : scfg) : list ustep -> cconn * sconn -> Prop :=
| U_here : UTr c d [] jfresh
| U_step u b g b' : UTr c d u b -> ULegal c d (g, (b, b')) -> UTr c d (u ++ [(g, (b, b'))]) b'.

Definition ufin (u : list ustep) : cconn * sconn := match rev u with [] => jfresh | y :: _ => snd (snd y) end.
Definition ulj (u : list ustep) : list jev := map (fun y => jlab (fst (snd y)) (snd (snd y))) u.
Definition slab (y : ustep) : list SOEvent.sev :=
  match fst y with SSrv => [SOEvent.lab (snd (fst (snd y))) (snd (snd (snd y)))] | SCli => [] end.
Definition uls (u : list ustep) : list SOEvent.sev := flat_map slab u.

Lemma ufin_snoc u y : ufin (u ++ [y]) = snd (snd y).
Proof. unfold ufin. rewrite rev_app_distr. reflexivity. Qed.

(** The final state is a function of the list. *)
Theorem utr_fin c d u b : UTr c d u b -> b = ufin u.
Proof. destruct 1; [reflexivity|rewrite ufin_snoc; reflexivity]. Qed.

Lemma ulegal_jstep c d g b b' : ULegal c d (g, (b, b')) -> JStep c d b b'.
Proof.
  destruct b as [k s], b' as [k' s'], g; cbn.
  - intros (-> & K & B & F). exact (J_client _ _ _ _ _ K B F).
  - intros (-> & S & B & F). exact (J_server _ _ _ _ _ S B F).
Qed.

Lemma jstep_ulegal c d b b' : JStep c d b b' -> exists g, ULegal c d (g, (b, b')).
Proof.
  destruct 1 as [k k' s K B F|k s s' S B F]; [exists SCli|exists SSrv]; cbn; auto.
Qed.

(** ** RC04: the HF joint run *)
Theorem utr_jrun c d u b : UTr c d u b -> JRun c d jfresh b.
Proof. induction 1 as [|u b g b' _ IH L]; [apply JR_here|exact (JR_step _ _ _ _ _ IH (ulegal_jstep _ _ _ _ _ L))]. Qed.

Theorem jrun_utr c d b : JRun c d jfresh b -> exists u, UTr c d u b.
Proof.
  induction 1 as [|b b' _ (u & IH) J]; [exists []; apply U_here|].
  destruct (jstep_ulegal _ _ _ _ J) as (g & L). exists (u ++ [(g, (b, b'))]). exact (U_step _ _ _ _ _ _ IH L).
Qed.

(** ** RC03: the joint labels and the server trace of the same run *)
Theorem utr_jtr c d u b : UTr c d u b -> JTr c d (ulj u) (map snd u) b.
Proof.
  induction 1 as [|u b g b' _ IH L]; [apply JT_here|].
  unfold ulj. rewrite !map_app. exact (JT_step _ _ _ _ _ _ IH (ulegal_jstep _ _ _ _ _ L)).
Qed.

Theorem utr_trun c d u k s : UTr c d u (k, s) -> SOEvent.TRun d sfresh (uls u) s.
Proof.
  intros U. remember (k, s) as b eqn:Eb. revert k s Eb.
  induction U as [|u b g b' U IH L]; intros k s Eb.
  - injection Eb as <- <-. apply SOEvent.TR_here.
  - subst b'. destruct b as [k0 s0]. unfold uls. rewrite flat_map_app. cbn [flat_map slab fst snd]. rewrite app_nil_r.
    destruct g; cbn in L.
    + destruct L as (E & _). subst. rewrite app_nil_r. exact (IH _ _ Logic.eq_refl).
    + destruct L as (E & S & _). subst. exact (SOEvent.TR_step _ _ _ _ _ (IH _ _ Logic.eq_refl) S).
Qed.

Corollary utr_runs c d u k s : UTr c d u (k, s) -> KRun c cfresh k /\ SRun d sfresh s.
Proof. intros U. destruct (conn_ends _ _ _ _ (utr_jrun _ _ _ _ U)) as (K & S & _). split; assumption. Qed.

(** ** RC05-RC06: observations and the security observation

    An observation ([obs]) holds what the three clauses read: the client's
    state (registered requests, records), the server's state (log, decided
    groups, written bytes), the server's event trace, the client's record
    labels, and the evidence for the client's message spans ([o_w]).  An HF
    unified execution gives one by [obs_of]: its spans are the [WSpans] of
    the client's fixed text, which exist and are unique on every HF run
    ([obs_of_spans]).  A historical fact or an implementation trace gives
    one by its own correspondence, with spans from its own evidence or none
    at all (F128): [dcore_obs] only says that the HF projection is the same
    predicate; a faithful correspondence of an external fact is still to be
    established on its own.

    Component 0 of the security observation is the client, component 1 the
    server.  Component 0's messages are the registered requests; component
    1's are the requests the server took, in the order of the trace, with
    the position where each began.  Message [j] of the server comes from
    message [i] of the client iff it began where the [i]-th span begins.
    The relation is built from the span evidence alone: it does not
    presuppose that the request source holds (F124). *)
Record obs := Obs { o_k : cconn; o_s : sconn; o_ls : list SOEvent.sev; o_lj : list jev; o_w : list (nat * nat) -> Prop }.

Definition obs_of (u : list ustep) : obs :=
  Obs (fst (ufin u)) (snd (ufin u)) (uls u) (ulj u) (SOWrite.WSpans 0 (c_sent (fst (ufin u))) (SOWrite.ctext (fst (ufin u)))).

Definition tooks (l : list SOEvent.sev) : list (request * nat) :=
  flat_map (fun e => match e with SOEvent.EvEntry (Took q) p _ => [(q, p)] | _ => [] end) l.

Definition vnone : TwoHop.fview := ([], [], [], []).
Definition vq (q : option request) : TwoHop.fview := match q with Some q => SNField.fview_of q | None => vnone end.

(** F129: span evidence is usable only when it is unique and has one span
    per registered request ([SpansOK]); missing or conflicting evidence is
    a gap.  Sources are read off that evidence, never off a default. *)
Definition SpansOK (o : obs) (w : list (nat * nat)) : Prop :=
  o_w o w /\ (forall w', o_w o w' -> w' = w) /\ length w = length (c_sent (o_k o)).

Definition asrc (o : obs) (m j i : nat) : Prop :=
  m = 0 /\ exists w q p sp, SpansOK o w /\ nth_error (tooks (o_ls o)) j = Some (q, p) /\ nth_error w i = Some sp /\ fst sp = p.
Definition amsgs (o : obs) (m : nat) : nat :=
  match m with 0 => length (c_sent (o_k o)) | 1 => length (tooks (o_ls o)) | _ => 0 end.
Definition aview (o : obs) (m j : nat) : TwoHop.fview :=
  match m with 0 => vq (nth_error (c_sent (o_k o)) j) | _ => vq (option_map fst (nth_error (tooks (o_ls o)) j)) end.

Definition oexec (o : obs) : @HISem.exec TwoHop.fview unit :=
  HISem.Exec (amsgs o) (asrc o) (aview o) (fun _ _ => False) (fun _ _ _ _ => False).
Definition alpha (u : list ustep) : @HISem.exec TwoHop.fview unit := oexec (obs_of u).

(** RC06 (F125): the context is fixed before the run.  One wire hop
    ([wire]), the inbound form of each component ([cx]), and the
    authorization of the one hop ([t]: its edit and the aspects granted to
    it).  The policy always has exactly two components ([polc_last]): no
    choice of context can empty the semantic clause.  On a direct
    connection nothing is granted ([t0]); any other [t] is fixed before the
    evaluation, not chosen case by case, and that it holds is a premise of
    the evaluation, not one of its conclusions. *)
Definition wire : nat -> HIAdmit.role := fun _ => HIAdmit.Wire.
Definition pol : Type := @HISem.policy TwoHop.fview HIHttp.ha (list bytes) unit.
Definition hop : Type := @HISem.step TwoHop.fview HIHttp.ha.
Definition polc (t : hop) : pol :=
  @HISem.Policy TwoHop.fview HIHttp.ha (list bytes) unit 1 HIHttp.hnf (fun _ => t)
    (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False).
Definition t0 : hop := @HISem.Step TwoHop.fview HIHttp.ha (fun v => v) (fun _ => False).

Lemma polc_last t : HISem.p_last (polc t) = 1.
Proof. reflexivity. Qed.

Section DCore03.
  Variables (cx : nat -> HFTargetUri.inbound) (t : hop).
  Let P := polc t.

  (** ** RC07-RC09, RC13: the three clauses and DCore v0.3 on an observation *)
  Definition OReq (o : obs) : Prop := forall w, o_w o w -> SOEvent.R1e w (o_ls o).
  Definition OSem (o : obs) : Prop := SNField.R3h cx wire P (oexec o).
  Definition OResp (o : obs) : Prop := InstAttribRV (o_k o) (o_s o) (o_lj o).
  Definition ODCore (o : obs) : Prop := OReq o /\ OSem o /\ OResp o.

  (** ** RC10-RC12: where each clause judges

      - Request: when the span evidence is usable ([SpansOK]: unique, one
        span per registered request).  Missing or conflicting evidence is a
        gap, never a holding source nor a violation (F128, F129).
      - Semantics: [SemCore] (source, method, fields, content) whenever
        there is span evidence: without it the correspondence of messages
        cannot be built, and a missing source is a gap, not a violation.  The
        target part ([SNTarget.TargetIntegrity]) judges each message whose
        input target has an identity ([SNTarget.IdentT], not
        [SNTarget.Compliant]) on its own: a failure there is a violation
        whatever the other messages are (F126).  The run is fully judged
        only if every message is ([SNTarget.TargetJudged]).
      - Responses: only while the client still reads and has not seen the
        end of its input ([RespScope]); the clause speaks of groups complete
        before [c_owner] and ended by themselves.  A failure there is a
        violation even if a later group is incomplete.  The run is fully
        judged only if the client has no record yet for the group still open
        ([RespJudged], F127): records of an incomplete group, groups ended by
        the close and states after the client saw the end are gaps. *)
  Definition SemCore (e : @HISem.exec TwoHop.fview unit) : Prop :=
    SNTarget.SourceExists P e /\ SNField.MethodKept P e /\ SNField.FieldIntegrity wire P e /\ SNField.ContentIntegrity P e.

  Definition ReqJudged (o : obs) : Prop := exists w, SpansOK o w.
  Definition SemJudged (o : obs) : Prop := SNTarget.TargetJudged cx P (oexec o).
  Definition RespScope (o : obs) : Prop := reads (o_k o) /\ c_end (o_k o) = EOpen.
  Definition RespJudged (o : obs) : Prop := RespScope o /\ recs_at (c_owner (o_k o)) (o_lj o) = [].
  Definition OJudged (o : obs) : Prop := ReqJudged o /\ SemJudged o /\ RespJudged o.

  (** ** RC14: a violation is a failure where its clause judges.  Every
      determined failure counts, whatever gaps the observation has. *)
  Definition ReqViol (o : obs) : Prop := exists w, SpansOK o w /\ ~ SOEvent.R1e w (o_ls o).
  Definition SemViol (o : obs) : Prop := ReqJudged o /\ (~ SemCore (oexec o) \/ ~ SNTarget.TargetIntegrity cx P (oexec o)).
  Definition RespViol (o : obs) : Prop := RespScope o /\ ~ OResp o.
  Definition OViol (o : obs) : Prop := ReqViol o \/ SemViol o \/ RespViol o.

  (** Three pairwise exclusive verdicts: safe, violation, gap. *)
  Definition OSafe (o : obs) : Prop := ODCore o /\ OJudged o.
  Definition OGap (o : obs) : Prop := ~ OViol o /\ ~ OJudged o.

  Lemma r3h_split e : SNField.R3h cx wire P e <-> SemCore e /\ SNTarget.TargetIntegrity cx P e.
  Proof. unfold SNField.R3h, SemCore. tauto. Qed.

  Theorem oviol_not_dcore o : OViol o -> ~ ODCore o.
  Proof.
    intros V (Rq & Sm & Rs). apply r3h_split in Sm as (Sc & Ti).
    destruct V as [(w & (W & _) & N)|[(_ & [V|V])|(_ & V)]]; auto.
  Qed.
  Theorem osafe_not_viol o : OSafe o -> ~ OViol o.
  Proof. intros (D & _) V. exact (oviol_not_dcore o V D). Qed.
  Theorem ogap_not_safe o : OGap o -> ~ OSafe o.
  Proof. intros (_ & NJ) (_ & J). exact (NJ J). Qed.
  Theorem ogap_not_viol o : OGap o -> ~ OViol o.
  Proof. intros (N & _). exact N. Qed.

  (** On a fully judged observation, no violation means DCore v0.3 cannot fail. *)
  Theorem ojudged_dichotomy o : OJudged o -> ~ OViol o -> ~ ~ ODCore o.
  Proof.
    intros ((w & (W & Uw & Lw)) & _ & (Sc & _)) NV ND.
    assert (Ok : SpansOK o w) by (split; [exact W|split; assumption]).
    apply NV. left. exists w. split; [exact Ok|]. intros R.
    apply NV. right; left. split; [exists w; exact Ok|]. left. intros Co.
    apply NV. right; left. split; [exists w; exact Ok|]. right. intros Ti.
    apply NV. right; right. split; [exact Sc|]. intros Rs.
    apply ND. split; [intros w' W'; rewrite (Uw w' W'); exact R|]. split; [apply r3h_split; split; assumption|exact Rs].
  Qed.

  (** F126: a determined target failure is a violation, whatever the other
      messages; F123: a gap in the targets hides no other failure. *)
  Theorem target_failure_viol o w : SpansOK o w -> ~ SNTarget.TargetIntegrity cx P (oexec o) -> OViol o.
  Proof. intros W N. right; left. split; [exists w; exact W|right; exact N]. Qed.
  Theorem untargeted_still_judged o : ~ SemJudged o -> (ReqViol o \/ SemViol o \/ RespViol o) -> OViol o.
  Proof. intros _ V. exact V. Qed.
  (** F127: a failure at a complete group is a violation, whatever the open group. *)
  Theorem complete_failure_viol o : RespScope o -> ~ OResp o -> OViol o.
  Proof. intros S N. right; right; split; assumption. Qed.
  (** F128, F129, F130: without usable span evidence (missing or
      conflicting) neither the request clause nor the semantic clause,
      which depends on its sources, can produce a violation or a safe
      verdict; a determined response failure still counts. *)
  Theorem no_spans_no_req o : (forall w, ~ SpansOK o w) -> ~ ReqJudged o /\ ~ ReqViol o /\ ~ SemViol o /\ ~ OSafe o.
  Proof.
    intros N. split; [intros (w & W); exact (N w W)|]. split; [intros (w & W & _); exact (N w W)|].
    split; [intros ((w & W) & _); exact (N w W)|]. intros (_ & (w & W) & _). exact (N w W).
  Qed.
  Theorem conflicting_spans o w1 w2 : o_w o w1 -> o_w o w2 -> w1 <> w2 -> forall w, ~ SpansOK o w.
  Proof. intros W1 W2 D w (_ & U & _). apply D. rewrite (U w1 W1), (U w2 W2). reflexivity. Qed.

  (** ** RC13-RC14 on a unified execution: the same predicates on its observation *)
  Definition CReq (u : list ustep) : Prop := OReq (obs_of u).
  Definition CSem (u : list ustep) : Prop := OSem (obs_of u).
  Definition CResp (u : list ustep) : Prop := OResp (obs_of u).
  Definition DCore03 (u : list ustep) : Prop := ODCore (obs_of u).
  Definition Viol03 (u : list ustep) : Prop := OViol (obs_of u).
  Definition Judged (u : list ustep) : Prop := OJudged (obs_of u).
  Definition Safe03 (u : list ustep) : Prop := OSafe (obs_of u).
  Definition Gap03 (u : list ustep) : Prop := OGap (obs_of u).

  Lemma creq_jr1e u : CReq u <-> SOWrite.JR1e (fst (ufin u)) (uls u).
  Proof. reflexivity. Qed.
  Lemma cresp_rv u : CResp u <-> InstAttribRV (fst (ufin u)) (snd (ufin u)) (ulj u).
  Proof. reflexivity. Qed.
End DCore03.

(** ** RC17: what HS and IV can cite *)

(** On an HF run the span evidence exists and is unique, so the request
    clause always judges and its violation is the failure of [JR1e]. *)
Theorem obs_of_spans c d u k s : UTr c d u (k, s) -> ReqJudged (obs_of u).
Proof.
  intros U. pose proof (utr_fin _ _ _ _ U) as E. unfold ReqJudged, SpansOK, obs_of. rewrite <- E. cbn [fst o_w o_k].
  destruct (SOWrite.client_wspans _ _ (proj1 (utr_runs _ _ _ _ _ U))) as (w & W).
  exists w. split; [exact W|]. split; [intros w' W'; exact (SOWrite.wspans_unique _ _ _ _ _ W' W)|exact (SOWrite.wspans_len _ _ _ _ W)].
Qed.

Theorem reqviol_jr1e c d u k s : UTr c d u (k, s) -> ReqViol (obs_of u) <-> ~ SOWrite.JR1e k (uls u).
Proof.
  intros U. pose proof (utr_fin _ _ _ _ U) as E. unfold ReqViol, SpansOK, obs_of. rewrite <- E. cbn [fst o_w o_ls o_k].
  destruct (SOWrite.client_wspans _ _ (proj1 (utr_runs _ _ _ _ _ U))) as (w & W). split.
  - intros (w' & (W' & _) & N) J. exact (N (J w' W')).
  - intros N. exists w. split; [split; [exact W|split; [intros w' W'; exact (SOWrite.wspans_unique _ _ _ _ _ W' W)|exact (SOWrite.wspans_len _ _ _ _ W)]]|].
    intros R. apply N. intros w' W'. rewrite (SOWrite.wspans_unique _ _ _ _ _ W' W). exact R.
Qed.

(** Building a unified execution one step at a time. *)
Lemma U_cli c d u k s k' : UTr c d u (k, s) -> KStep c k k' -> Begins (c_all k') (s_out s) ->
  FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> UTr c d (u ++ [(SCli, ((k, s), (k', s)))]) (k', s).
Proof. intros U K B F. apply (U_step _ _ _ _ _ _ U). cbn. auto. Qed.

Lemma U_srv c d u k s s' : UTr c d u (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> UTr c d (u ++ [(SSrv, ((k, s), (k, s')))]) (k, s').
Proof. intros U S B F. apply (U_step _ _ _ _ _ _ U). cbn. auto. Qed.

(** The response clause reads the records of complete groups only. *)
Lemma rv_recs k s l l' : (forall i, i < c_owner k -> recs_at i l = recs_at i l') -> InstAttribRV k s l -> InstAttribRV k s l'.
Proof. intros E RV i L. rewrite <- (E i L). exact (RV i L). Qed.

(** HF's steady theorem, on a unified execution whose server never
    decides past the requests the client registered. *)
Lemma utr_strun c d u b : UTr c d u b ->
  Forall (fun y => s_done (snd (snd (snd y))) <= length (c_sent (fst (snd (snd y))))) u -> STRun c d (ulj u) b.
Proof.
  induction 1 as [|u b g b' U IH L]; intros F; [apply ST_here|].
  apply Forall_app in F as [F1 F2]. inversion F2 as [|y ys Dn _]; subst. cbn in Dn.
  unfold ulj. rewrite map_app. exact (ST_step _ _ _ _ _ (IH F1) (ulegal_jstep _ _ _ _ _ L) Dn).
Qed.

Section Interface.
  Variables (cx : nat -> HFTargetUri.inbound) (t : hop).

  (** Request side: [CReq] is [R1e] against the spans of the client's fixed
      text (HS: O-O1-1 asks for it on every run). *)
  Theorem creq_iff c d u k s w : UTr c d u (k, s) -> SOWrite.WSpans 0 (c_sent k) (SOWrite.ctext k) w ->
    (CReq u <-> SOEvent.R1e w (uls u)).
  Proof.
    intros U W. rewrite creq_jr1e. rewrite <- (utr_fin _ _ _ _ U). cbn [fst].
    exact (SOWrite.jr1e_iff c k (uls u) w (proj1 (utr_runs _ _ _ _ _ U)) W).
  Qed.

  (** Response side: the protocol theorem.  [Keeps] on every step and
      [BodyAgrees] are premises of the guarantee, not of the domain. *)
  Theorem cresp_guarantee c d u k s : UTr c d u (k, s) -> Forall StepKeeps (map snd u) -> BodyAgrees k s -> reads k -> CResp u.
  Proof.
    intros U F B R. rewrite cresp_rv. rewrite <- (utr_fin _ _ _ _ U). cbn [fst snd].
    exact (jtr_rv _ _ _ _ _ _ (utr_jtr _ _ _ _ U) F B R).
  Qed.

  (** And its violation side: on the same execution, a failure of [CResp]
      under [BodyAgrees] cannot come with no drifting client step. *)
  Theorem cresp_violation_drift c d u k s : UTr c d u (k, s) -> BodyAgrees k s -> reads k -> ~ CResp u ->
    ~ ~ exists y, In y u /\ KStep c (fst (fst (snd y))) (fst (snd (snd y))) /\ Drifts (fst (fst (snd y))) (fst (snd (snd y))).
  Proof.
    intros U B R N E. rewrite cresp_rv in N. rewrite <- (utr_fin _ _ _ _ U) in N. cbn [fst snd] in N.
    apply (rv_violation_drift _ _ _ _ _ _ (utr_jtr _ _ _ _ U) B R N). intros (x & I & K & D).
    apply E. apply in_map_iff in I as (y & <- & I). exists y. auto.
  Qed.

  (** [dcore_obs]: DCore v0.3 on an HF run is the observation predicate on
      its HF projection.  Nothing more: an external fact needs its own
      faithful correspondence to an observation. *)
  Theorem dcore_obs u : DCore03 cx t u <-> ODCore cx t (obs_of u).
  Proof. reflexivity. Qed.
End Interface.

Lemma obs_of_fin u k s : ufin u = (k, s) -> obs_of u = Obs k s (uls u) (ulj u) (SOWrite.WSpans 0 (c_sent k) (SOWrite.ctext k)).
Proof. unfold obs_of. intros ->. reflexivity. Qed.
