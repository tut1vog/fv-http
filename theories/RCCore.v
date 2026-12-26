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
From FvHttp Require Import Bytes Spec Response Server HFContext HFSeq HFServerConn HFClientConn HFConn HFMulti HSIdle SORead SOResp SONs SOFour.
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

(** ** RC05-RC06: the security observation of the run

    Component 0 is the client, component 1 the server.  Component 0's
    messages are the registered requests [c_sent]; component 1's are the
    requests the server took, in the order of the trace, with the position
    where each began.  Message [j] of the server comes from message [i] of
    the client iff it began where the [i]-th span of the client's fixed
    text begins.  The relation is built from the two span observations
    alone: it does not presuppose [SOWrite.JR1e] (F124), so a run whose
    request source is violated still has an observation. *)
Definition tooks (l : list SOEvent.sev) : list (request * nat) :=
  flat_map (fun e => match e with SOEvent.EvEntry (Took q) p _ => [(q, p)] | _ => [] end) l.

Definition vnone : TwoHop.fview := ([], [], [], []).
Definition vq (q : option request) : TwoHop.fview := match q with Some q => SNField.fview_of q | None => vnone end.

Definition asrc (k : cconn) (ls : list SOEvent.sev) (m j i : nat) : Prop :=
  m = 0 /\ i < length (c_sent k) /\
  exists w q p, SOWrite.WSpans 0 (c_sent k) (SOWrite.ctext k) w /\ nth_error (tooks ls) j = Some (q, p) /\ fst (nth i w (0, 0)) = p.

Definition amsgs (k : cconn) (ls : list SOEvent.sev) (m : nat) : nat :=
  match m with 0 => length (c_sent k) | 1 => length (tooks ls) | _ => 0 end.
Definition aview (k : cconn) (ls : list SOEvent.sev) (m j : nat) : TwoHop.fview :=
  match m with 0 => vq (nth_error (c_sent k) j) | _ => vq (option_map fst (nth_error (tooks ls) j)) end.

Definition aexec (k : cconn) (ls : list SOEvent.sev) : @HISem.exec TwoHop.fview unit :=
  HISem.Exec (amsgs k ls) (asrc k ls) (aview k ls) (fun _ _ => False) (fun _ _ _ _ => False).

Definition alpha (u : list ustep) : @HISem.exec TwoHop.fview unit := aexec (fst (ufin u)) (uls u).

(** RC06: the context is fixed before the run: one wire hop, the inbound
    form of each component ([cx]) and an authorization policy [P] with two
    components.  On a direct connection nothing is granted ([P0]); a
    policy that grants an aspect is a premise of the evaluation, not one
    of its conclusions. *)
Definition wire : nat -> HIAdmit.role := fun _ => HIAdmit.Wire.
Definition pol : Type := @HISem.policy TwoHop.fview HIHttp.ha (list bytes) unit.

Section DCore03.
  Variables (cx : nat -> HFTargetUri.inbound) (P : pol).

  (** ** RC07-RC09: the three clauses, all read off one unified execution *)
  Definition CReq (u : list ustep) : Prop := SOWrite.JR1e (fst (ufin u)) (uls u).
  Definition CSem (u : list ustep) : Prop := SNField.R3h cx wire P (alpha u).
  Definition CResp (u : list ustep) : Prop := InstAttribRV (fst (ufin u)) (snd (ufin u)) (ulj u).

  (** ** RC13: DCore v0.3 *)
  Definition DCore03 (u : list ustep) : Prop := CReq u /\ CSem u /\ CResp u.

  (** ** RC10-RC12: where each clause can judge

      - [CReq]: always.
      - [CSem] without its target part: always.  Its target part
        ([SNTarget.TargetIntegrity]) only judges a hop whose input target
        has an identity ([SNTarget.IdentT], not [SNTarget.Compliant]); it
        judges the run iff [SNTarget.TargetJudged] (RC11, F123).
      - [CResp]: only while the client still reads ([reads]); it only
        speaks of groups complete before [c_owner], ended by themselves
        ([GTexts]).  Groups not yet complete, groups ended by the close and
        states after the client closed are not judged (RC12, O-O2-1). *)
  Definition SemCore (e : @HISem.exec TwoHop.fview unit) : Prop :=
    SNTarget.SourceExists P e /\ SNField.MethodKept P e /\ SNField.FieldIntegrity wire P e /\ SNField.ContentIntegrity P e.
  Definition JudgedT (u : list ustep) : Prop := SNTarget.TargetJudged cx P (alpha u).
  Definition JudgedA (u : list ustep) : Prop := reads (fst (ufin u)).
  Definition Judged (u : list ustep) : Prop := JudgedT u /\ JudgedA u.

  Lemma r3h_split e : SNField.R3h cx wire P e <-> SemCore e /\ SNTarget.TargetIntegrity cx P e.
  Proof. unfold SNField.R3h, SemCore. tauto. Qed.

  (** ** RC14: a violation is a judged clause that fails.  A target that
      cannot be judged does not hide the failure of another clause. *)
  Definition Viol03 (u : list ustep) : Prop :=
    ~ CReq u \/ ~ SemCore (alpha u) \/ (JudgedT u /\ ~ SNTarget.TargetIntegrity cx P (alpha u)) \/ (JudgedA u /\ ~ CResp u).

  (** The three verdicts: safe (every clause judged and holding), a
      violation, and a gap (no judged clause fails, some clause not judged). *)
  Definition Safe03 (u : list ustep) : Prop := DCore03 u /\ Judged u.
  Definition Gap03 (u : list ustep) : Prop := ~ Viol03 u /\ ~ Judged u.

  Theorem viol_not_dcore u : Viol03 u -> ~ DCore03 u.
  Proof. intros V (Rq & Sm & Rs). apply r3h_split in Sm as (Sc & Ti). destruct V as [V|[V|[(_ & V)|(_ & V)]]]; auto. Qed.

  Theorem safe_not_viol u : Safe03 u -> ~ Viol03 u.
  Proof. intros (D & _) V. exact (viol_not_dcore u V D). Qed.

  Theorem gap_not_safe u : Gap03 u -> ~ Safe03 u.
  Proof. intros (_ & NJ) (_ & J). exact (NJ J). Qed.

  Theorem gap_not_viol u : Gap03 u -> ~ Viol03 u.
  Proof. intros (N & _). exact N. Qed.

  (** On a judged run, no violation means DCore v0.3 cannot fail. *)
  Theorem judged_dichotomy u : Judged u -> ~ Viol03 u -> ~ ~ DCore03 u.
  Proof.
    intros (Jt & Ja) NV ND. apply NV. left. intros Rq. apply NV. right; left. intros Sc.
    apply NV. right; right; left. split; [exact Jt|]. intros Ti.
    apply NV. right; right; right. split; [exact Ja|]. intros Rs.
    apply ND. split; [exact Rq|]. split; [apply r3h_split; split; assumption|exact Rs].
  Qed.

  (** F123: a target without identity hides nothing else. *)
  Theorem untargeted_still_judged u : ~ JudgedT u -> (~ CReq u \/ ~ SemCore (alpha u) \/ (JudgedA u /\ ~ CResp u)) -> Viol03 u.
  Proof. intros _ [V|[V|V]]; unfold Viol03; tauto. Qed.
End DCore03.

(** ** RC17: what HS and IV can cite *)

(** Building a unified execution one step at a time. *)
Lemma U_cli c d u k s k' : UTr c d u (k, s) -> KStep c k k' -> Begins (c_all k') (s_out s) ->
  FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> UTr c d (u ++ [(SCli, ((k, s), (k', s)))]) (k', s).
Proof. intros U K B F. apply (U_step _ _ _ _ _ _ U). cbn. auto. Qed.

Lemma U_srv c d u k s s' : UTr c d u (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> UTr c d (u ++ [(SSrv, ((k, s), (k, s')))]) (k, s').
Proof. intros U S B F. apply (U_step _ _ _ _ _ _ U). cbn. auto. Qed.

(** The response clause only reads the client's records. *)
Lemma rv_recs k s l l' : recs l = recs l' -> InstAttribRV k s l -> InstAttribRV k s l'.
Proof. intros E RV i L. unfold recs_at. rewrite <- E. exact (RV i L). Qed.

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
  Variables (cx : nat -> HFTargetUri.inbound) (P : pol).

  (** Request side: on a unified execution [CReq] is [R1e] against the
      spans of the client's fixed text (HS: O-O1-1 asks for it on every run). *)
  Theorem creq_iff c d u k s w : UTr c d u (k, s) -> SOWrite.WSpans 0 (c_sent k) (SOWrite.ctext k) w ->
    (CReq u <-> SOEvent.R1e w (uls u)).
  Proof.
    intros U W. unfold CReq. rewrite <- (utr_fin _ _ _ _ U). cbn [fst].
    exact (SOWrite.jr1e_iff c k (uls u) w (proj1 (utr_runs _ _ _ _ _ U)) W).
  Qed.

  (** Response side: the protocol theorem.  [Keeps] on every step and
      [BodyAgrees] are premises of the guarantee, not of the domain. *)
  Theorem cresp_guarantee c d u k s : UTr c d u (k, s) -> Forall StepKeeps (map snd u) -> BodyAgrees k s -> reads k -> CResp u.
  Proof.
    intros U F B R. unfold CResp. rewrite <- (utr_fin _ _ _ _ U). cbn [fst snd].
    exact (jtr_rv _ _ _ _ _ _ (utr_jtr _ _ _ _ U) F B R).
  Qed.

  (** And its violation side: on the same execution, a judged failure of
      [CResp] under [BodyAgrees] cannot come with no drifting client step. *)
  Theorem cresp_violation_drift c d u k s : UTr c d u (k, s) -> BodyAgrees k s -> reads k -> ~ CResp u ->
    ~ ~ exists y, In y u /\ KStep c (fst (fst (snd y))) (fst (snd (snd y))) /\ Drifts (fst (fst (snd y))) (fst (snd (snd y))).
  Proof.
    intros U B R N E. unfold CResp in N. rewrite <- (utr_fin _ _ _ _ U) in N. cbn [fst snd] in N.
    apply (rv_violation_drift _ _ _ _ _ _ (utr_jtr _ _ _ _ U) B R N). intros (x & I & K & D).
    apply E. apply in_map_iff in I as (y & <- & I). exists y. auto.
  Qed.
End Interface.

(** ** RC17: the same predicate on observations

    The clauses only read four observations: the client's state (its
    registered requests, fixed text and records), the server's state (its
    log, decided groups and written bytes), the server's event trace and
    the client's record labels.  [ODCore] states DCore v0.3 on such a tuple.
    An HF run gives it by [obs_of] ([dcore_obs]); a historical fact or an
    implementation trace gives it by its own correspondence (IV), with no
    claim that the ends behave as HF prescribes.  Execution admission (an
    HF run, for protocol theorems) and protocol compliance (what HF
    prescribes for the ends) stay apart. *)
Definition obs : Type := (cconn * sconn * list SOEvent.sev * list jev)%type.
Definition obs_of (u : list ustep) : obs := (fst (ufin u), snd (ufin u), uls u, ulj u).

Section Obs.
  Variables (cx : nat -> HFTargetUri.inbound) (P : pol).

  Definition ODCore (o : obs) : Prop :=
    match o with (k, s, ls, lj) => SOWrite.JR1e k ls /\ SNField.R3h cx wire P (aexec k ls) /\ InstAttribRV k s lj end.
  Definition OViol (o : obs) : Prop :=
    match o with (k, s, ls, lj) =>
      ~ SOWrite.JR1e k ls \/ ~ SemCore P (aexec k ls) \/
      (SNTarget.TargetJudged cx P (aexec k ls) /\ ~ SNTarget.TargetIntegrity cx P (aexec k ls)) \/
      (reads k /\ ~ InstAttribRV k s lj) end.
  Definition OJudged (o : obs) : Prop :=
    match o with (k, _, ls, _) => SNTarget.TargetJudged cx P (aexec k ls) /\ reads k end.

  Theorem dcore_obs u : DCore03 cx P u <-> ODCore (obs_of u).
  Proof. unfold DCore03, CReq, CSem, CResp, alpha, ODCore, obs_of. tauto. Qed.
  Theorem viol_obs u : Viol03 cx P u <-> OViol (obs_of u).
  Proof. unfold Viol03, CReq, CResp, JudgedT, JudgedA, alpha, OViol, obs_of. tauto. Qed.
  Theorem judged_obs u : Judged cx P u <-> OJudged (obs_of u).
  Proof. unfold Judged, JudgedT, JudgedA, alpha, OJudged, obs_of. tauto. Qed.
End Obs.
