(** * Connection lifecycle, functional reachability and the integrated baseline (BL07–BL10)

    - BL07 [lstep]: accept, wait (no step but bytes or end), refuse,
      end of input, close; [contract_life_fsim]: a contract gives EA3's
      [FSimStd] for a one-way status relation [st_rel].
    - BL08 [lstep_terminal]; [refusal_one_way]: refusal is not refined;
      [SafeLife], [contract_life_secure], [indep_life_secure]: the
      implementation never reads a request after one the reference reads
      as closing, on its own states.
    - BL09 [service_reachable], [nonvacuous]: runs of service requests are
      reachable and read in full; the safety theorem holds on a two-request
      state.
    - BL10 [IndepBaseline], [indep_baseline]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun CloseExec SpecStructure Coverage H1Infer ImplContract.
From FvHttp Require ContractEvidence IndepParser IndepService BehaviourOrder PrefixSufficient Approximation BestApprox InferResult ProfileEquiv.
From FvNgxBridge Require ImplEA2 ImplEA3 ImplContractEA.
Import ListNotations.
From Stdlib Require String.
Import String.StringSyntax.

Module E2 := FvNgxBridge.ImplEA2.
Module E3 := FvNgxBridge.ImplEA3.
Module CE := FvNgxBridge.ImplContractEA.

(** ** BL07: accept, wait, refuse, end of input, close *)

Inductive status := Open | Closed | Failed (s : nat) | Ended.

Record lst := LS { l_wire : bytes; l_pend : bytes; l_reqs : list request; l_status : status }.

Definition linit : lst := LS [] [] [] Open.

(** From an open connection: bytes arrive; the parser reads a request
    (and the connection closes if the parser says so); the parser refuses
    (the connection fails with that status); or the input ends.  While the
    parser answers [ONeedMore] only bytes or the end can come.  Nothing
    happens on a closed, failed or ended connection. *)
Inductive lstep (P : parser) : lst -> lst -> Prop :=
| L_in w p rs y : lstep P (LS w p rs Open) (LS (w ++ y) (p ++ y) rs Open)
| L_read w p rs r rest c : P p = OAccept r rest c ->
    lstep P (LS w p rs Open) (LS w rest (rs ++ [r]) (if c then Closed else Open))
| L_refuse w p rs s : P p = OReject s -> lstep P (LS w p rs Open) (LS w p rs (Failed s))
| L_eof w p rs : lstep P (LS w p rs Open) (LS w p rs Ended).

(** BL08: closed, failed and ended are terminal. *)
Theorem lstep_terminal P x x' : lstep P x x' -> l_status x = Open.
Proof. destruct 1; reflexivity. Qed.

(** The relation, one way: the implementation may close or refuse where
    the reference goes on, never the other way. *)
Definition st_rel (i m : status) : Prop :=
  match i with
  | Open => m = Open
  | Closed => m = Closed \/ m = Open
  | Failed _ => m = Open
  | Ended => m = Ended
  end.

Definition lrel (x s : lst) : Prop :=
  l_wire x = l_wire s /\ l_pend x = l_pend s /\ Forall2 req_sim (l_reqs x) (l_reqs s) /\ st_rel (l_status x) (l_status s).

Theorem contract_life_fsim P b :
  Contract all_inputs P b -> E3.FSimStd lst lst lrel linit (lstep P) linit (lstep (spec b)).
Proof.
  intros (f & R & B). split.
  - exists linit. split; [apply E3.MS0|]. repeat split; auto.
  - intros x x' s _ _ (Ew & Ep & Er & Es) St. destruct s as [ws ps rss ss].
    destruct St as [w p rs y|w p rs r rest c E|w p rs st E|w p rs]; cbn in Ew, Ep, Er, Es; subst ws ps ss.
    + exists (LS (w ++ y) (p ++ y) rss Open). split; [eapply E3.MS1; [apply L_in|apply E3.MS0]|repeat split; auto].
    + destruct (R p r rest c eq_refl E) as (r1 & c1 & E1 & S1 & C1).
      destruct (stricter_close_eq (f p) b p r1 rest c1 (BehaviourOrder.le_of_fld _ _ (B p eq_refl)) E1) as (r2 & E2 & S2).
      exists (LS w rest (rss ++ [r2]) (if c1 then Closed else Open)). split.
      * eapply E3.MS1; [apply L_read; exact E2|apply E3.MS0].
      * cbn. split; [reflexivity|split; [reflexivity|split]].
        -- apply Forall2_app; [exact Er|]. constructor; [exact (req_sim_trans _ _ _ S1 S2)|constructor].
        -- destruct c1; [rewrite (C1 eq_refl); left; reflexivity|]. destruct c; cbn; auto.
    + exists (LS w p rss Open). split; [apply E3.MS0|]. cbn. repeat split; auto.
    + exists (LS w p rss Ended). split; [eapply E3.MS1; [apply L_eof|apply E3.MS0]|repeat split; auto].
Qed.

(** BM (P2): the close claim, precisely.  At a read, the reference reads
    the same bytes, leaves the same rest, and if it closes so does the
    implementation. *)
Theorem read_close P b p r rest c : Contract all_inputs P b -> P p = OAccept r rest c ->
  exists r2 c2, spec b p = OAccept r2 rest c2 /\ req_sim r r2 /\ (c2 = true -> c = true).
Proof.
  intros (f & R & B) E. destruct (R p r rest c eq_refl E) as (r1 & c1 & E1 & S1 & C1).
  destruct (stricter_close_eq (f p) b p r1 rest c1 (BehaviourOrder.le_of_fld _ _ (B p eq_refl)) E1) as (r2 & E2 & S2).
  exists r2, c1. split; [exact E2|split; [exact (req_sim_trans _ _ _ S1 S2)|exact C1]].
Qed.

(** Along a run: every reachable implementation state has a reference
    state on the same bytes with the same requests, in which a closed
    reference means a closed implementation, and a failed implementation
    means an open reference (refusal is the only one-way step). *)
Theorem life_status P b x : Contract all_inputs P b -> E2.IR lst linit (lstep P) x ->
  exists s, E3.MR lst linit (lstep (spec b)) s /\ lrel x s /\
    (l_status s = Closed -> l_status x = Closed) /\ (forall st, l_status x = Failed st -> l_status s = Open).
Proof.
  intros K Rx. destruct (E3.fsim_std_covered _ _ _ _ _ _ _ (contract_life_fsim P b K) x Rx) as (s & Rs & L).
  exists s. split; [exact Rs|split; [exact L|]]. destruct L as (_ & _ & _ & Es).
  destruct (l_status x), (l_status s); cbn in Es; split; intros; try discriminate; try reflexivity;
    destruct Es as [Es|Es]; discriminate.
Qed.

(** ** The observation and lifecycle safety *)

Definition ol (x : lst) : CE.cobs := CE.CO (l_wire x) (l_pend x) (map CE.rview (l_reqs x)).

(** [SafeConn] with the close decisions: the requests are the reference
    readings of consecutive pieces of the client's bytes, and the
    reference reads none of them but the last as closing the connection.
    So the implementation never reads a request after one the reference
    closes on. *)
Definition SafeLife (b : Profile) (o : CE.cobs) : Prop :=
  exists segs rcs, CE.o_wire o = concat segs ++ CE.o_pend o /\ map CE.rview (map fst rcs) = CE.o_reqs o /\
    Forall2 (fun seg rc => Req b seg (fst rc) [] (snd rc)) segs rcs /\
    Forall (fun rc => snd rc = false) (removelast rcs).

Lemma removelast_snoc {A} (l : list A) a : removelast (l ++ [a]) = l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. destruct l; reflexivity. Qed.

Lemma life_inv b s : E3.MR lst linit (lstep (spec b)) s ->
  exists segs rcs, l_wire s = concat segs ++ l_pend s /\ map fst rcs = l_reqs s /\
    Forall2 (fun seg rc => Req b seg (fst rc) [] (snd rc)) segs rcs /\
    Forall (fun rc => snd rc = false) (removelast rcs) /\
    (l_status s = Open -> Forall (fun rc => snd rc = false) rcs).
Proof.
  induction 1 as [|s s' _ IH St].
  - exists [], []. cbn. repeat split; constructor.
  - destruct IH as (segs & rcs & Ew & Er & F & Fl & Fo). destruct St as [w p rs y|w p rs r rest c E|w p rs st E|w p rs];
      cbn in *.
    + exists segs, rcs. repeat split; auto. rewrite Ew, app_assoc. reflexivity.
    + destruct (spec_suffix _ _ _ _ _ E) as [pre Ep].
      pose proof (spec_accept _ _ _ _ _ (spec_cps _ _ _ _ _ _ E Ep)) as Rq.
      exists (segs ++ [pre]), (rcs ++ [(r, c)]). split; [|split; [|split; [|split]]].
      * rewrite Ew, Ep, concat_app. cbn. rewrite app_nil_r, app_assoc. reflexivity.
      * rewrite map_app, Er. reflexivity.
      * apply Forall2_app; [exact F|]. constructor; [exact Rq|constructor].
      * rewrite removelast_snoc. exact (Fo eq_refl).
      * intros Hc. destruct c; [discriminate|]. apply Forall_app. split; [exact (Fo eq_refl)|]. repeat constructor.
    + exists segs, rcs. repeat split; auto; discriminate.
    + exists segs, rcs. repeat split; auto; discriminate.
Qed.

Theorem life_model_secure b :
  E2.ModelSecure lst CE.cobs (E3.MR lst linit (lstep (spec b))) ol (SafeLife b) (fun _ => True).
Proof.
  intros s Rs _. destruct (life_inv b s Rs) as (segs & rcs & Ew & Er & F & Fl & _).
  exists segs, rcs. unfold ol. cbn. rewrite Er. repeat split; assumption.
Qed.

Theorem life_obs_preserved P b :
  E2.ObsPreserved lst lst CE.cobs (E2.IR lst linit (lstep P)) (E3.MR lst linit (lstep (spec b))) lrel ol ol.
Proof. intros x s _ _ (Ew & Ep & Er & _). unfold ol. rewrite Ew, Ep, (CE.reqs_view _ _ Er). reflexivity. Qed.

Theorem contract_life_secure P b : Contract all_inputs P b ->
  E2.ImplSecure lst CE.cobs (E2.IR lst linit (lstep P)) ol (SafeLife b) (fun _ => True).
Proof.
  intros K.
  exact (E3.ea3_transfer lst lst CE.cobs lrel ol ol (SafeLife b) (fun _ => True) (fun _ => True)
           linit (lstep P) linit (lstep (spec b)) (contract_life_fsim P b K) (life_obs_preserved P b)
           (life_model_secure b) (fun _ _ _ _ _ _ => I)).
Qed.

Theorem indep_life_secure :
  E2.ImplSecure lst CE.cobs (E2.IR lst linit (lstep IndepParser.indep)) ol (SafeLife strict) (fun _ => True).
Proof. exact (contract_life_secure _ _ (IndepParser.indep_contract strict)). Qed.

(** ** BL09: a benign run of service requests is reachable *)

Lemma ir_step P x x' : E2.IR lst linit (lstep P) x -> lstep P x x' -> E2.IR lst linit (lstep P) x'.
Proof. intros H S. exact (E2.IR1 _ _ _ x x' H S). Qed.

Lemma service_reads W qs : forall rs,
  Forall (fun q => IndepService.Required q = true /\ persistent 1 (IndepService.sv_fields q) = true) qs ->
  E2.IR lst linit (lstep IndepParser.indep) (LS W (concat (map IndepService.ser qs)) rs Open) ->
  E2.IR lst linit (lstep IndepParser.indep) (LS W [] (rs ++ map IndepService.svc_request qs) Open).
Proof.
  induction qs as [|q qs IH]; intros rs F H; [rewrite app_nil_r; exact H|].
  inversion F as [|q0 qs0 [Rq Pq] F' E0]; subst.
  cbn [map concat] in H.
  pose proof (IndepService.service_complete q (concat (map IndepService.ser qs)) Rq) as E.
  rewrite Pq in E. cbn in E.
  pose proof (ir_step _ _ _ H (L_read _ W _ rs _ _ false E)) as H1. cbn in H1.
  pose proof (IH (rs ++ [IndepService.svc_request q]) F' H1) as H2. rewrite <- app_assoc in H2. exact H2.
Qed.

Theorem service_reachable qs :
  Forall (fun q => IndepService.Required q = true /\ persistent 1 (IndepService.sv_fields q) = true) qs ->
  E2.IR lst linit (lstep IndepParser.indep)
    (LS (concat (map IndepService.ser qs)) [] (map IndepService.svc_request qs) Open).
Proof.
  intros F. set (W := concat (map IndepService.ser qs)).
  pose proof (ir_step IndepParser.indep _ _ (E2.IR0 _ _ _) (L_in IndepParser.indep [] [] [] W)) as H0. cbn in H0.
  exact (service_reads W qs [] F H0).
Qed.

(** The final safety theorem is not vacuous: a two-request run (a GET and
    a POST with content) reaches a state with both requests read, and
    lifecycle safety holds there. *)
Theorem nonvacuous :
  exists x, E2.IR lst linit (lstep IndepParser.indep) x /\ length (l_reqs x) = 2 /\ l_pend x = [] /\
            SafeLife strict (ol x).
Proof.
  set (qs := [IndepService.q_get; IndepService.q_post]).
  assert (F : Forall (fun q => IndepService.Required q = true /\ persistent 1 (IndepService.sv_fields q) = true) qs)
    by (repeat constructor; vm_compute; reflexivity).
  pose proof (service_reachable qs F) as H. eexists. split; [exact H|split; [reflexivity|split; [reflexivity|]]].
  exact (indep_life_secure _ H I).
Qed.

(** BL08: refusal is not refined: [indep] refuses a chunked request that
    the strict reference accepts, so the relation lets the implementation
    fail where the model goes on. *)
Local Open Scope string_scope.
Definition w_chunked : bytes :=
  IndepParser.s2b "POST / HTTP/1.1" ++ [CR; LF] ++ IndepParser.s2b "Host: a" ++ [CR; LF] ++
  IndepParser.s2b "Transfer-Encoding: chunked" ++ [CR; LF; CR; LF] ++ IndepParser.s2b "0" ++ [CR; LF; CR; LF].

Theorem refusal_one_way : IndepParser.indep w_chunked = OReject 400 /\ facc strict w_chunked = true.
Proof. split; vm_compute; reflexivity. Qed.

Local Close Scope string_scope.

(** ** BL10: the integrated baseline *)

Definition IndepBaseline : Prop :=
  (forall b, Contract all_inputs IndepParser.indep b) /\
  PrefixSufficient.WellFormedPlus IndepParser.indep /\
  (forall q rest, IndepService.Required q = true ->
     IndepParser.indep (IndepService.ser q ++ rest) =
       OAccept (IndepService.svc_request q) rest (negb (persistent 1 (IndepService.sv_fields q)))) /\
  Approximation.LeastUpper IndepParser.indep strict /\ BestApprox.SoundPlus IndepParser.indep /\
  E2.ImplSecure lst CE.cobs (E2.IR lst linit (lstep IndepParser.indep)) ol (SafeLife strict) (fun _ => True) /\
  (exists s, InferResult.infer_r (Approximation.oracle_of IndepParser.indep) = InferResult.IConsistent s /\
     Approximation.LeastUpper IndepParser.indep (InferResult.decode s) /\ ProfileEquiv.acc_equiv (InferResult.decode s) strict) /\
  (forall qs, Forall (fun q => IndepService.Required q = true /\ persistent 1 (IndepService.sv_fields q) = true) qs ->
     E2.IR lst linit (lstep IndepParser.indep)
       (LS (concat (map IndepService.ser qs)) [] (map IndepService.svc_request qs) Open)) /\
  (exists x, E2.IR lst linit (lstep IndepParser.indep) x /\ length (l_reqs x) = 2 /\ l_pend x = [] /\
     SafeLife strict (ol x)).

Theorem indep_baseline : IndepBaseline.
Proof.
  split; [exact IndepParser.indep_contract|].
  split; [exact IndepParser.indep_wfplus|].
  split; [exact IndepService.service_complete|].
  split; [exact IndepService.indep_least_upper|].
  split; [exact IndepService.indep_sound_plus|].
  split; [exact indep_life_secure|].
  split; [exact IndepService.indep_inferred|].
  split; [exact service_reachable|].
  exact nonvacuous.
Qed.
