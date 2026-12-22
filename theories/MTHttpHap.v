(** * MT25–MT26, MT30 (file MTHttpHap): the staged HAProxy connection in the H1 universe

    The implementation is [PCHapImpl.IStepH] (PC107): HAProxy 3.5.0's
    connection read by stage calls, defined without the profile and
    without the whole-buffer parser.  Its deployment environment is
    [PCHapImpl.IEnv] (well-formed forwarded writes, no give-up).

    - [hapC hfull]: the component; [hap_dom]: it is in the H1 domain
      (its environment is closed backwards: [PCEvid.ev_env] of
      [hap_stage_evidence]).
    - [hap_simto]: the back-end profile [BStep hap_full_mr] simulates it:
      [MTHttp.evidence_then_sim] composes the PC evidence
      [PCHapImpl.hap_stage_evidence] (staged connection to [PCHap.HBStep])
      with [PCHap.hap_backend_obs_sim] ([HBStep] to [BStep hap_full_mr]).
    - [hap_over]: in every H1 context, alone and behind the nginx
      reference front end, each observation of the HAProxy component is
      an observation of the profile ([MTHttp.simto_over]);
      [hap_safe]: profile safety transfers, for any criterion.
    - [hap_simulable]: the component lies in the simulable subdomain on
      which [MTHttp.h1s_overapprox] holds.
    - [hap_p3]: the same inclusion read in Profile v3: ordered
      observation inclusion [P3Ord.OObsLeOn] of the two [P3PC.lsp]
      systems on [IEnv] ([P3PC.conforms_oobs] of
      [PCHapImpl.hap_stage_profile]).
    - [hap_alone_read]: non-vacuity: an alone run of the component in its
      environment observes a read that commits one request, and so does
      the profile; [hap_has_exec]: the instance has an initial state and
      a non-empty alone port trace (MT-F09 [HasInit], [HasExec]).  Only
      the alone context is shown non-empty here; behind a front end the
      same trace interleaves with the front end's forwards
      ([MTPortTrace.par_fintrace]), not proved here for this run.

    Evidence level: the model [IStepH] is the PC107 function model; that
    HAProxy's C stage functions are [PCHapStage.scall] is the PC local
    contract H8a–H8g, not proved here (docs/pc-evidence.tsv).  The
    reader [hap_full_mr] is the model of HAProxy's parser, not an RFC
    reference.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd INVCore INVEvent PCCore PCChain PCComp PCEvid
  HapFull PCHap PCEvidHap PCHapStage PCHapImpl P3Ord P3PC MTUniverse MTSemantics MTContext MTExpressiveness MTHttp.
Import ListNotations.

Definition hlabH : iev -> option bev := obind iev (option bev) bev ilab (fun l => l).

Definition hapC (hfull : bytes -> bool) : HComp := HC ist iev IInitH (IStepH hfull) hlabH IEnv.

Theorem hap_dom hfull : HDom (hapC hfull).
Proof. exact (ev_env _ _ _ _ _ _ _ _ _ _ _ _ (hap_stage_evidence hfull)). Qed.

Theorem hap_simto hfull : SimTo (hapC hfull) hap_full_mr.
Proof.
  eexists. exact (evidence_then_sim ist iev hst (option bev) IInitH (IStepH hfull) ilab HInitP (HBStep hfull) ipi IInv IEnv
    DomH (fun l => l) hap_full_mr RelH (hap_stage_evidence hfull) ienv_domh (hap_backend_obs_sim hfull)).
Qed.

Theorem hap_over hfull C t : ctrace (hapC hfull) C t -> ptrace hap_full_mr C t.
Proof. exact (simto_ctx (hapC hfull) hap_full_mr C t (hap_simto hfull)). Qed.

Theorem hap_safe Q hfull C :
  PSafe (U := H1 Q) (PS := P3B Q) C [hap_full_mr] tt -> ISafe (U := H1 Q) C [hapC hfull] tt.
Proof.
  apply (simto_safe Q C (hapC hfull) hap_full_mr (hap_simto hfull)).
  apply h1_legal. exists (hapC hfull). split; [reflexivity|exact (hap_dom hfull)].
Qed.

Theorem hap_simulable Q hfull : InDom (H1S Q) (hapC hfull).
Proof. split; [exact (hap_dom hfull)|exists hap_full_mr; exact (hap_simto hfull)]. Qed.

Theorem hap_p3 hfull :
  OObsLeOn (lsp IInitH (IStepH hfull) hlabH bio) (lsp SInit (BStep hap_full_mr) (@Some bev) bio) IEnv.
Proof.
  exact (conforms_oobs ist iev pst bev bev qwrite bev IInitH (IStepH hfull) hlabH SInit (BStep hap_full_mr) (@Some bev) bio
    IEnv (hap_stage_profile hfull)).
Qed.

(** ** Non-vacuity *)
Definition read1 (b : bev) : bool := match b with BRead g _ => Nat.eqb (length g) 1 | _ => false end.

Lemma cl_reads :
  match irun [] iinit icmds_cl with
  | Some (h, _) => existsb read1 (proj bev hlabH (evs h)) = true
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem hap_alone_read hfull : exists t0,
  ctrace (hapC hfull) CAlone (map PR t0) /\ ptrace hap_full_mr CAlone (map PR t0) /\ existsb read1 t0 = true.
Proof.
  pose proof cl_reads as K. destruct (irun [] iinit icmds_cl) as [[h i]|] eqn:E; [|destruct K].
  pose proof (irun_sound hfull icmds_cl [] iinit h i (HInit _ _ _ _ iinit eq_refl) E) as R.
  assert (Ei : IEnv i).
  { pose proof summ_cl as S. rewrite E in S. cbn [summ] in S. injection S as Ew _ _ _ _ _ Eg.
    split; [rewrite Ew; constructor; [exact qw_ok_post|constructor]|exact Eg]. }
  assert (T : ctrace (hapC hfull) CAlone (map PR (proj bev hlabH (evs h)))).
  { exists (proj bev hlabH (evs h)). split; [|reflexivity].
    exists h, i. split; [exact (hreach_env _ _ _ _ _ _ _ _ _ _ _ _ (hap_stage_evidence hfull) h i R Ei)|reflexivity]. }
  exists (proj bev hlabH (evs h)). split; [exact T|split; [exact (hap_over hfull CAlone _ T)|exact K]].
Qed.

(** MT-F09: the registered non-emptiness of the HAProxy instance: an
    initial state, and a non-empty alone port trace in its environment
    that commits one request. *)
Theorem hap_has_exec hfull : HasInit (hapC hfull) /\ HasExec (hapC hfull).
Proof.
  assert (X : HasExec (hapC hfull)).
  { destruct (hap_alone_read hfull) as (t0 & T & _ & K). exists t0. split.
    - intros ->. discriminate K.
    - exact (proj1 (alone_iff (hapC hfull) t0) T). }
  split; [exact (exec_init _ X)|exact X].
Qed.
