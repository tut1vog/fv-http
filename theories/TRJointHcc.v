(** * SD-TR: the frozen verdicts and the joint reference (TR51, TR53)

    HCC-X v0.2 as it was frozen ([UFinalI]), against [TRJoint.Good], on
    the two-hop domain [FDom]: one gateway, one connection to the origin,
    each request forwarded at most once, whole responses, answers of the
    gateway final.  The gateway need not be right.

    - [safe_joint]: an execution that looks like a Safe observation is
      settled and is explained by a good joint history; all its joint
      histories are good.
    - [viol_joint]: one that looks like a Viol observation gives a stream
      the response to another request.  Its joint histories are wrong in
      the attribution and right in all the rest.
    - [conflicts_exact]: the conflicts of v0.2 are neither more nor fewer
      than the executions without a good history.
    - [no_convr], [no_length]: conflicts of conversion and of length do
      not occur, so that nothing is said here about their meaning; that
      is [TRConv].
    - [assoc_error]: a conflict of association is a response at the wrong
      stream, in octets (TR51). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst XOne XOneView XOneH1B XTwo XTwoHF
  RefH2Watch RefH2Run RTSys RTObs RTAbort RTAbortObs RTAbortEx RTSettled RTGen RTHops RTRight RTProxy RTConv TREnd TRRep TRConv TRObs TRMach TRRun TRSettle TRSource TREx TRHcc TRBegun TRVerdict TREarly TRGround TRBound TRReal TRJoint TRJointRun.
From FvHttp Require RTEx UConvR UConvR3 UConvR4 UConvR5 UObsC UObsD UFinalI UFinalS UBoundOK TRBoundHcc UV02T UCand2.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation J := UV02T.J21q.
Local Abbreviation cut := UObsD.od_cut.
Local Abbreviation seen s := (observed_cut (k_t s) (k_u s) (k_x s)).

(** ** What is relayed on the domain *)
Section Domain.
Variables (jobs : list job) (e : exe).
Hypothesis D : FDom jobs e.
Local Abbreviation s := (snd e).
Local Abbreviation o := (new_view e).
Lemma relayed_is v b z : In v (w (rsp (ta (cut o)))) -> In (wi v, Relayed b) (fr (cut o)) -> In z (r (rsp (ob J21 (cut o)))) -> rs z = Some b ->
  exists q r0 w0 a, RefServer.reply q false = (r0, w0, CKeep) /\ down_of (req_method q) r0 = Some a /\ fwd1 (h1rsp r0) (fnview (fst a) (snd a) []) /\ v1of (rv z) = Some (h1rsp r0) /\ wv v = fnview (fst a) (snd a) [].
Proof.
  destruct D as [[W Sg] Fi]. intros Iv Ip Ix Sx. pose proof (desk_run _ _ (walk_at _ _ _ W)) as Rn. pose proof (run_reach _ _ _ _ Rn) as X. pose proof (run_asked _ _ _ _ Rn) as Ak. pose proof (ends_any _ _ _ W Fi) as En.
  pose proof (cut_rel _ _ _ _ Ip) as Ip0. destruct (source_relay _ _ _ _ _ X Ip0 (gate_write _ _ Iv)) as (i & n & Rl & Wi & Wk & -> & _).
  destruct (relay_kept _ _ _ W _ _ Rl) as (q & r0 & a & Dn & So & G & Sq & K). destruct (b_got _ _ _ X Ak _ _ Ix Sx) as (_ & q' & w0 & r' & G' & Sq' & Re & _ & Vx). rewrite G in G'. injection G' as <-. rewrite Sq in Sq'. injection Sq' as <-.
  apply (a_wr _ _ _ En) in Iv as (i' & fs & bd & Sv & _ & ->). injection Wi as ->. unfold RTAbort.answer_of in Sv. rewrite So in Sv. injection Sv as ->. exists q, r0, w0, (fs, bd). repeat (split; [assumption|]). split; [now rewrite Vx|reflexivity].
Qed.
(** No conflict of conversion, by the older rule or the newer. *)
Theorem no_convr : ~ ConvR J (cut o).
Proof.
  intros (v & b & z & Iv & Ip & Ix & Sx & N). destruct (relayed_is _ _ _ Iv Ip Ix Sx) as (q & r0 & w0 & [fs bd] & Re & Dn & K & Vz & Wv). destruct (relay_clean _ _ _ _ _ Re Dn) as (A & B & _). apply N. exists (h1rsp r0), (wv v). split; [exact Vz|]. split; [reflexivity|]. rewrite Wv. exact (fwd_r _ _ A B K).
Qed.
Theorem no_convr_r : ~ ConvR UConvR5.J21r (cut o).
Proof. intros C. exact (no_convr (UFinalI.convr_q _ C)). Qed.
(** Nor of a length, whatever the log says. *)
Theorem no_length l : ~ UObsC.CLConf (UObsC.ObsC o l).
Proof.
  intros (v & z & m & st & (Iv & (b & Ip & Ix & Sx) & _) & Jd). destruct (relayed_is _ _ _ Iv Ip Ix Sx) as (q & r0 & w0 & [fs bd] & Re & Dn & _ & Vz & Wv). destruct (relay_clean _ _ _ _ _ Re Dn) as (_ & _ & (_ & Le) & _).
  unfold UObsC.judge_at in Jd. rewrite Vz, Wv in Jd. cbn [fnview h1rsp vf vc fst snd] in Jd. unfold lens in Le.
  destruct Le as [Le|Le]; rewrite Le in Jd; [rewrite UConvR3.cl_ok_kept in Jd|rewrite UConvR3.cl_ok_removed in Jd]; discriminate Jd.
Qed.
Theorem conflict_mis : UCand2.TConflictV J (cut o) -> UObsD.DMis o.
Proof.
  intros C. apply (mis_exactly _ _ (proj1 D)). change (~ OK (fst e)). destruct D as [[W Sg] Fi].
  assert (T : TConflict J21 (seen s)).
  { unfold UCand2.TConflictV in C. destruct C as [[Z|[Z|Z]]|[Z|[Z|[Z|[Z|Z]]]]].
    - left. left. exact Z.
    - left. right. exact (UViewC.conflictC_conflict _ Z).
    - destruct (same_start_none _ _ _ W Z).
    - right. left. exact Z.
    - destruct (no_convr Z).
    - unfold TConflict. do 3 right. left. exact Z.
    - unfold TConflict. do 6 right. left. exact Z.
    - unfold TConflict. do 7 right. exact Z. }
  exact (assoc_not_ok _ _ _ W (kinds_any _ _ _ W Fi T)).
Qed.

(** ** The final interface *)
Variable f : UFinalI.obsF.
Hypothesis Ef : UObsC.oc_obs (UFinalI.of_c f) = o.
Theorem conflict_wrong : UFinalI.of_late f = false -> (UFinalI.FConf f <-> ~ OK (fst e)).
Proof.
  intros Lt. change (OK (fst e)) with (ok e). rewrite (mis_exactly _ _ (proj1 D)). unfold UFinalI.FConf, UFinalI.FConfA, UFinalI.FConfT, UFinalI.FConfH, UFinalI.FConfB, UFinalI.hopB. rewrite Ef. split.
  - assert (T : UCand2.TConflictV J (cut o) -> UObsD.DMis o) by exact conflict_mis. unfold UCand2.TConflictV in T. intros [C|[C|[C|C]]].
    + tauto.
    + destruct C as [C|[C|C]]; [tauto|destruct (no_convr_r C)|]. exfalso. destruct f as [[ob ln] se la]. cbn in Ef, C. subst ob. exact (no_length _ C).
    + tauto.
    + exfalso. destruct C as [C|C]; [|congruence]. apply C. destruct D as [[W _] _]. exact (TRBoundHcc.rt_bound _ _ _ (run_reach _ _ _ _ (desk_run _ _ (walk_at _ _ _ W)))).
  - tauto.
Qed.
Theorem safe_right : UFinalI.FSafe f -> OK (fst e) /\ Settled s.
Proof.
  intros (_ & N & Dn). split.
  - destruct (ok_dec (fst e)) as [K|K]; [exact K|exfalso]. apply N. left. right. right. right. rewrite Ef. exact (proj1 (mis_exactly _ _ (proj1 D)) K).
  - pose proof (UFinalI.fd_settled _ Dn) as Dd. rewrite Ef in Dd. exact (done_settled _ _ D Dd).
Qed.
End Domain.

(** ** The joint reference on executions *)
(** [h] is a joint history of the execution [e]. *)
(** What happened in the execution [e], as a joint history; not that it is
    right. *)
Definition Realizes (jobs : list job) (e : exe) (h : hist) : Prop := exists r, Joined jobs (fst e) (snd e) h r.
Theorem run_parts jobs e h : Walk jobs (fst e) (snd e) -> Realizes jobs e h -> Boundary h /\ Transformation h /\ EndGrounded h /\ (Attribution h <-> OK (fst e)).
Proof.
  destruct e as [p s]. cbn [fst snd]. intros W (r & Jn). cbn [fst snd] in *. pose proof (proj1 (joined_transforms _ _ _ _ _ W Jn)) as Fa. destruct Jn as [A F X El _]. split; [exact (proj2 (boundary_same _ _ A) (real_bound _ _ _ _ W F))|]. split; [exact Fa|]. split.
  - intros c. destruct (Nat.eq_dec c 0) as [->|N]; [exact (run_no_bad _ _ _ _ X)|]. rewrite (El _ N). intros (t1 & x & t2 & ? & ? & ? & ? & E & _). destruct t1; discriminate E.
  - rewrite (attribution_same _ _ A), (real_judge _ _ _ _ W F), <- (walk_exactly _ _ _ W). split; [|tauto]. intros H. destruct (ok_dec p) as [K|K]; [exact K|contradiction].
Qed.
Theorem run_good jobs e h : Walk jobs (fst e) (snd e) -> Realizes jobs e h -> (Good h <-> OK (fst e)).
Proof. intros W H. destruct (run_parts _ _ _ W H) as (B & T & G & A). unfold Good. tauto. Qed.
(** Which history is taken does not matter. *)
Theorem run_joint jobs e : Walk jobs (fst e) (snd e) -> (exists h, Realizes jobs e h) /\ ((exists h, Realizes jobs e h /\ Good h) <-> OK (fst e)) /\ ((forall h, Realizes jobs e h -> Good h) <-> OK (fst e)).
Proof.
  intros W. assert (Ex : exists h, Realizes jobs e h) by (destruct e as [p s]; destruct (walk_joint _ _ _ W) as (h & r & Jn); exists h, r; exact Jn). split; [exact Ex|]. destruct Ex as (h0 & H0). split; split.
  - intros (h & H & G). exact (proj1 (run_good _ _ _ W H) G).
  - intros K. exists h0. split; [exact H0|exact (proj2 (run_good _ _ _ W H0) K)].
  - intros A. exact (proj1 (run_good _ _ _ W H0) (A _ H0)).
  - intros K h H. exact (proj2 (run_good _ _ _ W H) K).
Qed.

(** ** Safe and Viol of v0.2 *)
(** The observation [f] is one of the execution [e]. *)
Definition Shows_ (e : exe) (f : UFinalI.obsF) : Prop := UObsC.oc_obs (UFinalI.of_c f) = new_view e /\ UFinalI.of_late f = false.
Lemma final_shows e : Shows_ e (UFinalS.final_of (snd e)).
Proof. split; reflexivity. Qed.
(** Question one: every execution that looks like a Safe observation is
    explained by one good history, and by no wrong one, and is settled. *)
Theorem safe_joint jobs f : UFinalI.FSafe f -> forall e, FDom jobs e -> Shows_ e f -> Settled (snd e) /\ (exists h, Realizes jobs e h /\ Good h) /\ forall h, Realizes jobs e h -> Good h.
Proof.
  intros S e D [E _]. destruct (safe_right _ _ D _ E S) as [K St]. destruct (run_joint _ _ (proj1 (proj1 D))) as (_ & J1 & J2). split; [exact St|]. split; [now apply J1|now apply J2].
Qed.
(** Question two: every execution that looks like a Viol observation has a
    response at the wrong stream, and that is what is wrong with every joint history of it. *)
Theorem viol_joint jobs f : UFinalI.FViol f -> forall e, FDom jobs e -> Shows_ e f -> Misdelivered (k_t (snd e)) (x_core (k_x (snd e))) /\
  forall h, Realizes jobs e h -> ~ Good h /\ ~ Attribution h /\ Boundary h /\ Transformation h /\ EndGrounded h.
Proof.
  intros (_ & C) e D [E L]. apply (conflict_wrong _ _ D _ E L) in C. pose proof (proj1 (proj1 D)) as W. split; [exact (proj1 (walk_exactly _ _ _ W) C)|]. intros h H. destruct (run_parts _ _ _ W H) as (B & T & G & A). unfold Good. tauto.
Qed.
(** The conflicts are the errors: none is missed, a Gap has none. *)
Theorem conflicts_exact jobs f : forall e, FDom jobs e -> Shows_ e f -> (UFinalI.FConf f <-> ~ exists h, Realizes jobs e h /\ Good h).
Proof. intros e D [E L]. rewrite (conflict_wrong _ _ D _ E L). destruct (run_joint _ _ (proj1 (proj1 D))) as (_ & J1 & _). now rewrite J1. Qed.
(** So no two executions with one observation differ in this. *)
Theorem same_view jobs e e' : FDom jobs e -> FDom jobs e' -> new_view e = new_view e' -> ((exists h, Realizes jobs e h /\ Good h) <-> exists h, Realizes jobs e' h /\ Good h).
Proof.
  intros D D' E. destruct (run_joint _ _ (proj1 (proj1 D))) as (_ & J1 & _). destruct (run_joint _ _ (proj1 (proj1 D'))) as (_ & J1' & _). rewrite J1, J1'.
  pose proof (mis_exactly _ _ (proj1 D)) as M. pose proof (mis_exactly _ _ (proj1 D')) as M'. rewrite E in M. unfold ok in *. destruct (ok_dec (fst e)), (ok_dec (fst e')); tauto.
Qed.

(** ** An association conflict (TR51) *)
(** [Assoc] compares the gateway's own tables: the exchange for which a
    response was read, and the exchange it was given to.  In this domain
    it comes to octets: *)
Theorem assoc_error jobs e : FDom jobs e -> Assoc J (cut (new_view e)) -> Misdelivered (k_t (snd e)) (x_core (k_x (snd e))) /\ forall h, Realizes jobs e h -> ~ Attribution h.
Proof.
  intros D A. pose proof (proj1 (proj1 D)) as W. assert (N : ~ OK (fst e)) by (apply (mis_exactly _ _ (proj1 D)); apply (conflict_mis _ _ D); unfold UCand2.TConflictV; tauto).
  split; [exact (proj1 (walk_exactly _ _ _ W) N)|]. intros h H. destruct (run_parts _ _ _ W H) as (_ & _ & _ & K). tauto.
Qed.
