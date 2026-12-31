(** * FS-I-B, FS19 and FS20: the conformance of HTTP/1.1 under SD 2.1, and
      how to use it

    FS19.  [Conf21] is an execution [TRMade1.RRun], as SD 2.1 takes it,
    whose connection conforms.  It says nothing of what a response was made
    for or used for:

    - [conf21_onto]: every conforming run of the connection has such an
      execution, with any source for each octet that names a request begun
      by then;
    - [conf21_open]: under every reading and at every level there is one
      connection with three such executions: one with the sources and the
      uses right and no SD 2.1 desync, one with a wrong source, one with a
      wrong use, each of these a desync.  So no conformance here has
      [Made_in_turn], [Used_as_filed], [~ Astray] or [~ Desync_on] in it.

    - [never_all21], [formal_no21]: so "no SD 2.1 desync, whatever is
      registered" is false under every reading, the formal ones too.  With
      constraints on sources and uses of their own it is open;

    FS20.  For SK:

    - [Within], [Within21]: a property of every conforming run under one
      reading; [within_mono]: it goes down to a smaller reading;
    - [all_formal]: a property of the runs under every formal reading is
      one of the runs under S₀ with H₁ on what is sent, for S₀ has the runs
      of both others.

    For DELTA:

    - [server_fits]: a server shown to keep to its own part, H₂ included,
      conforms under every reading of the HEAD duty with every conforming
      client; [server_joint]: without H₂ the duty on an actual HEAD is left
      to be shown of the run of both.

    What was there, in these terms:

    - [old_yes], [old_yes21]: the YES of HSD-III-B and the conditional YES
      of HSD-IV-A are of S₂ at the decision with H₁ on the text;
    - [old_yes_open]: that reading is not a formal one, and no formal one is
      inside it;
    - [formal_no]: under each formal reading SD 2.0 finds a desync, in
      [HSDLate.late_]: the 408 was made for no request the server had read,
      and the client files it under its own.  Nothing of HEAD, nor of an
      unsent rest of a response, is in it.

    No axiom, and no definition of SD is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFLimits HFContext HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSettled TRHop TRCommon TRGate TRDesync TRPledge TRShape TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRLinkOld TRNumber TRMade1 HFMultiEx HSIdle HSRefuse HSDOne HSDInterp HSDZero HSDLate HSDH1 HSDLateH1 HSDWireSem HSDVerdict HSDSd21 FSHead FSLocal FSInterp FSOrder FSApart.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** FS19: the executions of SD 2.1 *)
Definition Conf21 Ls Lc si ci c d (rt : list rev1) : Prop := (exists b, RRun (std d) c d rt b) /\ Conf Ls Lc si ci c d (TRMade1.conn rt).
Theorem conf21_onto Ls Lc si ci c d t : Conf Ls Lc si ci c d t -> forall src, Ready src t -> Conf21 Ls Lc si ci c d (lift src t) /\ TRMade1.conn (lift src t) = t.
Proof.
  intros C src Rd. destruct (lift_run _ _ _ _ _ _ (proj2 (run_std _ _ _ _) (conf_run _ _ _ _ _ _ _ C)) Rd) as (R & E). split; [|exact E]. split; [eexists; exact R|rewrite E; exact C].
Qed.
Corollary conf21_some Ls Lc si ci c d t : Conf Ls Lc si ci c d t -> exists rt, Conf21 Ls Lc si ci c d rt /\ TRMade1.conn rt = t.
Proof. intros C. exists (lift (fun _ => None) t). apply conf21_onto; [exact C|]. intros c1 v c2 p j _ _ E. discriminate E. Qed.

(** *** Nothing is said of sources and uses *)
Local Abbreviation cz := cl_should.
Local Abbreviation dz := origin_late.
Lemma z_conf Ls Lc si ci : Conf Ls Lc si ci cz dz head8z.
Proof.
  destruct si as [z h]. pose proof (local_of _ _ _ head8z_xrun) as S. apply bare_conf; [exact (head8z_trace LShould)| | |].
  - apply (no_idle _ _ _ S). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - apply bare_of; [|exact (take_once _ _ S)]. intros g Ig. left. rewrite gens_sevs in Ig. vm_compute in Ig. destruct Ig as [<-|[]]. unfold WireHead. apply (Response.rhead_exec_sound rstrict 200). vm_compute. reflexivity.
  - destruct ci; [intros n e _; exact I|]. exact (proj1 (crule_part Strict head8z) (proj2 (proj2 (proj1 (head8z_admit LMust ZNone Strict))))).
Qed.
Lemma zt_conf Ls Lc si ci src j : src < 2 -> j < 2 -> Conf21 Ls Lc si ci cz dz (zt src j).
Proof. intros A B. split; [exists (replay head8z); exact (zt_run _ _ A B)|rewrite zt_conn; apply z_conf]. Qed.
Theorem conf21_open Ls Lc si ci : exists c d t, Conf Ls Lc si ci c d t /\
  (exists rt, TRMade1.conn rt = t /\ Conf21 Ls Lc si ci c d rt /\ Made_in_turn rt /\ Used_as_filed rt /\ (exists p n, Takes rt p n) /\ ~ Astray rt /\ ~ Desync_on (pledge1 (std d) c d rt)) /\
  (exists rt, TRMade1.conn rt = t /\ Conf21 Ls Lc si ci c d rt /\ ~ Made_in_turn rt /\ Used_as_filed rt /\ Astray rt /\ Desync_on (pledge1 (std d) c d rt)) /\
  (exists rt, TRMade1.conn rt = t /\ Conf21 Ls Lc si ci c d rt /\ Made_in_turn rt /\ ~ Used_as_filed rt /\ Astray rt /\ Desync_on (pledge1 (std d) c d rt)).
Proof.
  assert (Z0 : 0 < 2) by lia. assert (Z1 : 1 < 2) by lia.
  assert (No : forall src j, src < 2 -> j < 2 -> src <> j -> ~ (Made_in_turn (zt src j) /\ Used_as_filed (zt src j))).
  { intros src j A B Ne (M & U). refine (s21_safe cz dz _ _ (zt_run _ _ A B) _ _ M U (proj2 (zt_is _ _ A B) Ne)); rewrite zt_conn; [exact z_zrule|exact z_h1]. }
  exists cz, dz, head8z. split; [apply z_conf|]. split; [|split].
  - exists (zt 0 0). split; [apply zt_conn|]. split; [exact (zt_conf _ _ _ _ _ _ Z0 Z0)|]. split; [exact (zt_turn 0)|]. split; [exact (zt_filed 0)|]. split; [exists 0, 0; apply zt_takes; auto|]. rewrite (zt_astray _ _ Z0 Z0), (zt_is _ _ Z0 Z0). split; intros X; exact (X eq_refl).
  - exists (zt 1 0). split; [apply zt_conn|]. split; [exact (zt_conf _ _ _ _ _ _ Z1 Z0)|]. split; [intros M; exact (No _ _ Z1 Z0 ltac:(discriminate) (conj M (zt_filed 1)))|]. split; [exact (zt_filed 1)|]. rewrite (zt_astray _ _ Z1 Z0), (zt_is _ _ Z1 Z0). split; discriminate.
  - exists (zt 0 1). split; [apply zt_conn|]. split; [exact (zt_conf _ _ _ _ _ _ Z0 Z1)|]. split; [exact (zt_turn 1)|]. split; [intros U; exact (No _ _ Z0 Z1 ltac:(discriminate) (conj (zt_turn 1) U))|]. rewrite (zt_astray _ _ Z0 Z1), (zt_is _ _ Z0 Z1). split; discriminate.
Qed.

(** ** FS20: for SK *)
Definition Within Ls Lc si ci (P : ccfg -> scfg -> list xev -> Prop) : Prop := forall c d t, Conf Ls Lc si ci c d t -> P c d t.
Definition Within21 Ls Lc si ci (P : ccfg -> scfg -> list rev1 -> Prop) : Prop := forall c d rt, Conf21 Ls Lc si ci c d rt -> P c d rt.
Theorem within_mono Ls Lc si ci Ls' Lc' si' ci' P : conf_le Ls Lc si ci Ls' Lc' si' ci' = true -> Within Ls' Lc' si' ci' P -> Within Ls Lc si ci P.
Proof. intros Le W c d t C. exact (W c d t (conf_mono _ _ _ _ _ _ _ _ _ _ _ Le C)). Qed.
Theorem within21_mono Ls Lc si ci Ls' Lc' si' ci' P : conf_le Ls Lc si ci Ls' Lc' si' ci' = true -> Within21 Ls' Lc' si' ci' P -> Within21 Ls Lc si ci P.
Proof. intros Le W c d rt (R & C). exact (W c d rt (conj R (conf_mono _ _ _ _ _ _ _ _ _ _ _ Le C))). Qed.
Definition widest : sreading := mkS WAny HSent.
Lemma formal_le Ls Lc si ci : Formal si ci -> conf_le Ls Lc si ci Ls Lc widest CFiles = true.
Proof. intros F. apply formal_is in F as (Z & H & ->). unfold conf_le. rewrite H. cbn [widest idle_of head_of]. destruct Ls, Lc; destruct Z as [-> |[-> | ->]]; reflexivity. Qed.
Lemma widest_formal : Formal widest CFiles. Proof. apply formal_is. cbn. auto. Qed.
Theorem all_formal Ls Lc P : (forall si ci, Formal si ci -> Within Ls Lc si ci P) <-> Within Ls Lc widest CFiles P.
Proof. split; [intros H; exact (H _ _ widest_formal)|intros W si ci F; exact (within_mono _ _ _ _ _ _ _ _ _ (formal_le _ _ _ _ F) W)]. Qed.
Theorem all_formal21 Ls Lc P : (forall si ci, Formal si ci -> Within21 Ls Lc si ci P) <-> Within21 Ls Lc widest CFiles P.
Proof. split; [intros H; exact (H _ _ widest_formal)|intros W si ci F; exact (within21_mono _ _ _ _ _ _ _ _ _ (formal_le _ _ _ _ F) W)]. Qed.

(** With every registration [Conf21] allows, no reading is free of SD 2.1
    desync.  The registrations that make it so have a wrong source or a wrong
    use, which HF does not record; this says nothing against the RFC. *)
Corollary never_all21 Ls Lc si ci : ~ Within21 Ls Lc si ci (fun c d rt => ~ Desync_on (pledge1 (std d) c d rt)).
Proof. intros W. destruct (conf21_open Ls Lc si ci) as (c & d & t & _ & _ & (rt & _ & C & _ & _ & _ & X) & _). exact (W c d rt C X). Qed.
Corollary formal_no21 Ls Lc : forall si ci, Formal si ci -> exists c d rt, Conf21 Ls Lc si ci c d rt /\ Desync_on (pledge1 (std d) c d rt).
Proof. intros si ci _. destruct (conf21_open Ls Lc si ci) as (c & d & t & _ & _ & (rt & _ & C & _ & _ & _ & X) & _). exists c, d, rt. exact (conj C X). Qed.

(** ** FS20: for DELTA *)
Theorem server_joint Ls Lc si ci c d t : ServerConf Ls si d (sevs t) -> ClientConf Lc ci c (kevs t) -> Net t -> HeadJoint (head_of si) t -> Conf Ls Lc si ci c d t.
Proof. intros S K N H. exact (conj K (conj S (conj N H))). Qed.
Theorem server_fits Ls Lc z h ci c d t : ServerConf Ls (mkS z HBare) d (sevs t) -> ClientConf Lc ci c (kevs t) -> Net t -> Conf Ls Lc (mkS z h) ci c d t.
Proof. intros S K N. apply (conf_mono Ls Lc (mkS z HBare) ci); [unfold conf_le; destruct Ls, Lc, z, h, ci; reflexivity|]. exact (server_joint _ _ _ _ _ _ _ S K N I). Qed.

(** ** The verdicts there were *)
Definition decided : sreading := mkS WDecide HMade.
Lemma decided_h1 Ls Lc ci c d t : Conf Ls Lc decided ci c d t -> XRun c d t (replay t) /\ ZRule ZNone t /\ H1 t.
Proof.
  intros C. pose proof (conf_run _ _ _ _ _ _ _ C) as X. destruct C as (_ & (_ & _ & _ & _ & Z & _) & _ & W). split; [exact X|]. split; [exact (proj2 (zrule_part ZNone t) Z)|exact (proj2 (h1_is_wire _ _ _ _ X) W)].
Qed.
Theorem old_yes Ls Lc ci : Within Ls Lc decided ci (fun c d t => ~ D c d t).
Proof. intros c d t C. destruct (decided_h1 _ _ _ _ _ _ C) as (X & Z & H). exact (s2_h1_run _ _ _ _ X Z H). Qed.
Theorem old_yes21 Ls Lc ci : Within21 Ls Lc decided ci (fun c d rt => Made_in_turn rt -> Used_as_filed rt -> ~ Desync_on (pledge1 (std d) c d rt)).
Proof. intros c d rt ((b & R) & C) M U. destruct (decided_h1 _ _ _ _ _ _ C) as (_ & Z & H). exact (s21_safe _ _ _ _ R Z H M U). Qed.
Theorem old_yes_open Ls Lc ci : ~ Formal decided ci /\ forall si ci', Formal si ci' -> conf_le Ls Lc si ci' Ls Lc decided ci = false.
Proof.
  split; [intros F; apply formal_is in F as (_ & E & _); discriminate E|]. intros si ci' F. apply formal_is in F as (Z & H & ->). unfold conf_le. rewrite H. cbn [decided idle_of head_of head_leb]. rewrite !andb_false_r. reflexivity.
Qed.
Lemma late_conf Ls Lc : Conf Ls Lc (mkS WMake HSent) CFiles cl2 origin_idle late_.
Proof.
  apply conf_of; [exact (late_trace LShould)|exact (proj1 (late_part late_) late_zrule_at)|intros n e _; exact I|exact I|exact (wire_sent _ (proj2 late_h1))].
Qed.
Theorem formal_no Ls Lc si ci : Formal si ci -> Conf Ls Lc si ci cl2 origin_idle late_ /\ D cl2 origin_idle late_.
Proof.
  intros F. split; [|exact late_desync1]. apply formal_is in F as (Z & H & ->). destruct si as [z h]. cbn [idle_of head_of] in *. subst h.
  apply (conf_mono Ls Lc (mkS WMake HSent) CFiles); [unfold conf_le; destruct Ls, Lc; destruct Z as [-> |[-> | ->]]; reflexivity|exact (late_conf _ _)].
Qed.
