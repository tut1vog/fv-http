(** * From a parser contract to EA3's transfer theorem (BK08–BK10)

    - [cst], [cstep P]: one client connection read by a parser [P]:
      bytes arrive, or [P] reads one request from what is pending.
    - BK08 [contract_fsim]: [Contract all_inputs P b] gives EA3's forward
      simulation with model steps ([FSimStd]) into [cstep (spec b)],
      for the relation [crel] (same bytes, same pending bytes, requests
      pairwise [req_sim], the model closes only if [P] does).
    - BK09 [conn_obs_preserved], [conn_model_secure],
      [contract_impl_secure]: the observation [oc] is kept; every
      reachable model state satisfies [SafeConn b] (the requests are the
      reference readings of consecutive pieces of the client's bytes);
      [ea3_transfer] carries it to the implementation's own states.
      [evidence_impl_secure]: the same for a deployment with evidence.
    - BK10 [indep_impl_secure]: the first integrated instance, with no
      premise: the independent parser of IndepParser.v. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun CloseExec SpecStructure Coverage H1Infer ImplContract.
From FvHttp Require ContractEvidence IndepParser BehaviourOrder.
From FvNgxBridge Require ImplEA2 ImplEA3.
Import ListNotations.

(** ** One client connection, read by a parser *)

Record cst := CS { c_wire : bytes; c_pend : bytes; c_reqs : list request; c_closed : bool }.

Definition cinit : cst := CS [] [] [] false.

(** Bytes arrive; or the parser reads one request from what is pending.
    After a request that closes the connection, nothing happens. *)
Inductive cstep (P : parser) : cst -> cst -> Prop :=
| CS_in w p rs y : cstep P (CS w p rs false) (CS (w ++ y) (p ++ y) rs false)
| CS_read w p rs r rest c : P p = OAccept r rest c -> cstep P (CS w p rs false) (CS w rest (rs ++ [r]) c).

(** The implementation's connection and the model's: the same bytes, the
    same pending bytes, the same requests up to [req_sim], and the model
    closes only if the implementation does. *)
Definition crel (x s : cst) : Prop :=
  c_wire x = c_wire s /\ c_pend x = c_pend s /\ Forall2 req_sim (c_reqs x) (c_reqs s) /\
  (c_closed s = true -> c_closed x = true).

(** ** BK08: a contract gives a forward simulation with model steps *)

Theorem contract_fsim P b :
  Contract all_inputs P b -> FvNgxBridge.ImplEA3.FSimStd cst cst crel cinit (cstep P) cinit (cstep (spec b)).
Proof.
  intros (f & R & B). split.
  - exists cinit. split; [apply FvNgxBridge.ImplEA3.MS0|]. repeat split; auto.
  - intros x x' s _ _ (Ew & Ep & Er & Ec) St. destruct St as [w p rs y|w p rs r rest c E].
    + destruct s as [ws ps rss cs]; cbn in *. subst ws ps.
      destruct cs; [discriminate (Ec eq_refl)|].
      exists (CS (w ++ y) (p ++ y) rss false). split.
      * eapply FvNgxBridge.ImplEA3.MS1; [apply CS_in|apply FvNgxBridge.ImplEA3.MS0].
      * repeat split; auto.
    + destruct s as [ws ps rss cs]; cbn in *. subst ws ps.
      destruct cs; [discriminate (Ec eq_refl)|].
      destruct (R p r rest c eq_refl E) as (r1 & c1 & E1 & S1 & C1).
      destruct (stricter_close_eq (f p) b p r1 rest c1 (BehaviourOrder.le_of_fld _ _ (B p eq_refl)) E1) as (r2 & E2 & S2).
      exists (CS w rest (rss ++ [r2]) c1). split.
      * eapply FvNgxBridge.ImplEA3.MS1; [apply CS_read; exact E2|apply FvNgxBridge.ImplEA3.MS0].
      * cbn. repeat split; auto. apply Forall2_app; [exact Er|]. constructor; [exact (req_sim_trans _ _ _ S1 S2)|constructor].
Qed.

(** ** BK09: the observation, its preservation, and model security *)

Definition fview (f : field) : bytes * bytes := (fst f, sq (snd f)).
Definition rview (r : request) := (req_method r, req_target r, req_version r, map fview (req_fields r), req_body r,
                                   map fview (req_trailers r)).

Record cobs := CO { o_wire : bytes; o_pend : bytes; o_reqs : list (bytes * bytes * (nat * nat) * list (bytes * bytes) * bytes * list (bytes * bytes)) }.

Definition oc (x : cst) : cobs := CO (c_wire x) (c_pend x) (map rview (c_reqs x)).

Lemma fs_sim_view fs gs : fs_sim fs gs -> map fview fs = map fview gs.
Proof. induction 1 as [|f g fs gs [E1 E2] _ IH]; [reflexivity|]. cbn. unfold fview at 1 3. rewrite E1, E2, IH. reflexivity. Qed.

Lemma req_sim_view r r' : req_sim r r' -> rview r = rview r'.
Proof.
  intros (Em & Et & Ev & Ef & Eb & Etr). unfold rview. rewrite Em, Et, Ev, Eb, (fs_sim_view _ _ Ef), (fs_sim_view _ _ Etr).
  reflexivity.
Qed.

Lemma reqs_view rs rs' : Forall2 req_sim rs rs' -> map rview rs = map rview rs'.
Proof. induction 1; [reflexivity|]. cbn. rewrite (req_sim_view _ _ H), IHForall2. reflexivity. Qed.

(** The safety of a connection's observation: the requests read are, up
    to the view, the reference readings (profile [b]) of consecutive
    pieces of the client's bytes, each piece read on its own, and what is
    pending is what follows them.  So the implementation splits the byte
    stream exactly where the reference does: no request is cut
    differently. *)
Definition SafeConn (b : Profile) (o : cobs) : Prop :=
  exists segs rs, o_wire o = concat segs ++ o_pend o /\ map rview rs = o_reqs o /\
    Forall2 (fun seg r => exists c, Req b seg r [] c) segs rs.

Lemma model_inv b s : FvNgxBridge.ImplEA3.MR cst cinit (cstep (spec b)) s ->
  exists segs, c_wire s = concat segs ++ c_pend s /\ Forall2 (fun seg r => exists c, Req b seg r [] c) segs (c_reqs s).
Proof.
  induction 1 as [|s s' _ IH St].
  - exists []. split; [reflexivity|constructor].
  - destruct IH as (segs & Ew & F). destruct St as [w p rs y|w p rs r rest c E]; cbn in *.
    + exists segs. split; [rewrite Ew, app_assoc; reflexivity|exact F].
    + destruct (spec_suffix _ _ _ _ _ E) as [pre Ep].
      pose proof (spec_accept _ _ _ _ _ (spec_cps _ _ _ _ _ _ E Ep)) as Rq.
      exists (segs ++ [pre]). split.
      * rewrite Ew, Ep, concat_app. cbn. rewrite app_nil_r, app_assoc. reflexivity.
      * apply Forall2_app; [exact F|]. constructor; [exists c; exact Rq|constructor].
Qed.

Theorem conn_model_secure b :
  FvNgxBridge.ImplEA2.ModelSecure cst cobs (FvNgxBridge.ImplEA3.MR cst cinit (cstep (spec b))) oc (SafeConn b) (fun _ => True).
Proof.
  intros s Rs _. destruct (model_inv b s Rs) as (segs & Ew & F). exists segs, (c_reqs s). split; [exact Ew|split; [reflexivity|exact F]].
Qed.

Theorem conn_obs_preserved P b :
  FvNgxBridge.ImplEA2.ObsPreserved cst cst cobs (FvNgxBridge.ImplEA2.IR cst cinit (cstep P))
    (FvNgxBridge.ImplEA3.MR cst cinit (cstep (spec b))) crel oc oc.
Proof.
  intros x s _ _ (Ew & Ep & Er & _). unfold oc. rewrite Ew, Ep, (reqs_view _ _ Er). reflexivity.
Qed.

(** BK09: any parser with a contract over all inputs splits every
    connection as the reference [spec b] does, on its own states.  The
    proof is EA3's [ea3_transfer] with the simulation of BK08. *)
Theorem contract_impl_secure P b :
  Contract all_inputs P b ->
  FvNgxBridge.ImplEA2.ImplSecure cst cobs (FvNgxBridge.ImplEA2.IR cst cinit (cstep P)) oc (SafeConn b) (fun _ => True).
Proof.
  intros K.
  exact (FvNgxBridge.ImplEA3.ea3_transfer cst cst cobs crel oc oc (SafeConn b) (fun _ => True) (fun _ => True)
           cinit (cstep P) cinit (cstep (spec b)) (contract_fsim P b K) (conn_obs_preserved P b) (conn_model_secure b)
           (fun _ _ _ _ _ _ => I)).
Qed.

(** BK10: the first integrated instance.  The independent parser of
    IndepParser.v, with no premise: its connections are split as the
    strict reference splits them. *)
Theorem indep_impl_secure :
  FvNgxBridge.ImplEA2.ImplSecure cst cobs (FvNgxBridge.ImplEA2.IR cst cinit (cstep IndepParser.indep)) oc
    (SafeConn strict) (fun _ => True).
Proof. exact (contract_impl_secure _ _ (IndepParser.indep_contract strict)). Qed.

(** A deployment with evidence for its model (BJ03): the same conclusion
    for what it runs. *)
Theorem evidence_impl_secure M d b :
  ContractEvidence.Evidence M d b ->
  FvNgxBridge.ImplEA2.ImplSecure cst cobs (FvNgxBridge.ImplEA2.IR cst cinit (cstep (ContractEvidence.run_dep M d))) oc
    (SafeConn b) (fun _ => True).
Proof. intros Ev. exact (contract_impl_secure _ _ (ContractEvidence.evidence_contract M d b Ev)). Qed.
