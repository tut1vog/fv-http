(** * SD-TR: an upstream response that is not on record (TR62)

    The [ConvR] of v0.2 has two causes: the reader is told something
    other than what is on record, and nothing is on record.  The second is
    want of evidence.  Here it is shown to reach the final verdict, and
    the two are set apart in a candidate that changes no Safe. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response XOneView XOne XOneH1B XTwo TREnd TRRep TRConv TRJoint TRMake TRMakeObs TRMakeJudge TRMakeEx.
From FvHttp Require UObsC UObsD UFinalI UV02T UCand UBoundOK UConvR3 UConvR5.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The candidate, for any observation *)
Local Abbreviation cut f := (UObsD.od_cut (UObsC.oc_obs (UFinalI.of_c f))).
Local Abbreviation Jr := UConvR5.J21r.
Definition UnheardAt (t : two (@obs view1) hobs) : Prop :=
  exists y i x, In y (w (rsp (oa Jr t))) /\ In (wi y, Relayed i) (fr t) /\ In x (r (rsp (ob Jr t))) /\ rs x = Some i /\ Unheard (rv x).
(** No response read on the hop to the origin is a promised one. *)
Definition NoPush (t : two (@obs view1) hobs) : Prop := forall x v, In x (r (rsp (ob Jr t))) -> v1of (rv x) = Some v -> vt v = None.
Definition RConf f : Prop := UFinalI.FConfA f \/ (ConvQ UV02T.J21q (cut f) \/ KnownR (cut f) \/ UObsC.CLConf (UFinalI.of_c f)) \/ UFinalI.FConfH f \/ UFinalI.FConfB f.
Definition RDone f : Prop := UFinalI.FDone f /\ ~ UnheardAt (cut f).
Definition RSafe f := UFinalI.FValid f /\ ~ RConf f /\ RDone f.
Definition RViol f := UFinalI.FValid f /\ RConf f.
Definition RGap f := UFinalI.FValid f /\ ~ RConf f /\ ~ RDone f.
Lemma convr_two t : NoPush t -> (ConvR Jr t <-> UnheardAt t \/ KnownR t).
Proof.
  intros Q. rewrite (convr_told t Q). split.
  - intros (y & i & x & Y & F & X & S & [H|(a & E & M)]); [left; exists y, i, x; auto|right; exists y, i, x, a; auto 6].
  - intros [(y & i & x & Y & F & X & S & H)|(y & i & x & a & Y & F & X & S & E & M)]; exists y, i, x; repeat (split; [assumption|]); [now left|right; eauto].
Qed.
Theorem two_causes f : NoPush (cut f) -> (UFinalI.FConf f <-> RConf f \/ UnheardAt (cut f)).
Proof. intros Q. unfold UFinalI.FConf, RConf, UFinalI.FConfT. rewrite (convr_two _ Q). tauto. Qed.
(** Safe is what it was, and Viol only gets less: what leaves it is Gap. *)
Theorem safe_kept f : NoPush (cut f) -> (RSafe f <-> UFinalI.FSafe f).
Proof. intros Q. unfold RSafe, UFinalI.FSafe, RDone. rewrite (two_causes _ Q). tauto. Qed.
Theorem viol_kept f : NoPush (cut f) -> RViol f -> UFinalI.FViol f.
Proof. intros Q [V C]. split; [exact V|]. apply (two_causes _ Q). now left. Qed.
Theorem viol_split f : NoPush (cut f) -> (UFinalI.FViol f /\ ~ RConf f <-> UFinalI.FValid f /\ ~ RConf f /\ UnheardAt (cut f)).
Proof. intros Q. unfold UFinalI.FViol. rewrite (two_causes _ Q). tauto. Qed.
Theorem viol_to_gap f : NoPush (cut f) -> UFinalI.FViol f -> ~ RConf f -> RGap f.
Proof. intros Q V N. destruct (proj1 (viol_split _ Q) (conj V N)) as (A & _ & U). split; [exact A|]. split; [exact N|]. now intros [_ D]. Qed.
Theorem gap_kept f : NoPush (cut f) -> UFinalI.FGap f -> RGap f.
Proof. intros Q (V & N & D). split; [exact V|]. rewrite (two_causes _ Q) in N. split; [tauto|]. now intros [D' _]. Qed.

(** ** On the domain of the gateways *)
Section System.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
Local Abbreviation Shape := (TRMake.Shape jobs site able).
Local Abbreviation see := (TRMakeObs.see jobs site).
Local Abbreviation dim := (TRMakeObs.dim jobs site).
Local Abbreviation done_conv := (TRMake.done_conv jobs site).
Theorem heard_all e seal : Shape e -> ~ UnheardAt (cut (see e seal)).
Proof.
  intros Sh (y & i & x & Y & F & X & S & U). destruct (relay_in _ _ _ P true _ Sh _ _ _ Y F X S) as (g & _ & _ & _ & ->). unfold Unheard in U. cbn [rv] in U. rewrite v1_hrv in U. discriminate U.
Qed.
(** All on record: the candidate is v0.2. *)
Theorem see_same e seal : Shape e -> (RConf (see e seal) <-> UFinalI.FConf (see e seal)).
Proof. intros Sh. rewrite (two_causes (see e seal) (pushed_none _ _ _ P true _ Sh)). pose proof (heard_all e seal Sh). tauto. Qed.
(** Nothing on record: v0.2 finds a violation in every execution that
    answers anything, whatever was done. *)
Theorem dim_viol e seal : Shape e -> x_given e <> [] -> UFinalI.FViol (dim e seal).
Proof.
  intros Sh N. split; [exact (valid_k _ _ _ P false _ Sh seal)|]. apply (fconf_k _ _ _ P false _ Sh). destruct (x_given e) as [|g l]; [congruence|]. exists g. split; [now left|now left].
Qed.
(** The candidate finds an answer to another request, and nothing else. *)
Theorem dim_rconf e seal : Shape e -> (RConf (dim e seal) <-> exists g, In g (x_given e) /\ ~ matched e g).
Proof.
  intros Sh. unfold RConf. change (cut (dim e seal)) with (both jobs site false e). split.
  - intros [[C|[C|[C|C]]]|[[C|[C|C]]|[[C|C]|[C|C]]]].
    + now apply (assoc_is _ _ _ P false _ Sh) in C.
    + destruct (no_orphan _ _ _ P false _ Sh C).
    + exact (dup_wrong _ _ _ false _ Sh C).
    + exact (mis_wrong _ _ false _ C).
    + destruct (no_convq _ _ _ P false _ Sh C).
    + apply (known_is _ _ _ P false _ Sh) in C as [C _]. discriminate C.
    + apply (length_k _ _ _ P false _ Sh) in C as [C _]. discriminate C.
    + destruct (hop_a_clean _ _ _ _ Sh C).
    + destruct (hop_b_clean _ _ _ P false _ Sh C).
    + destruct (C (hop_b_bound _ _ _ P false _ Sh)).
    + discriminate C.
  - intros C. left. left. now apply (assoc_is _ _ _ P false _ Sh).
Qed.
Theorem dim_gap e seal : Shape e -> x_given e <> [] -> (forall g, In g (x_given e) -> matched e g) -> RGap (dim e seal).
Proof.
  intros Sh N M. apply viol_to_gap; [exact (pushed_none _ _ _ P false _ Sh)|now apply dim_viol|]. rewrite dim_rconf by exact Sh. intros (g & I & B). exact (B (M _ I)).
Qed.
(** The lengths are then unknown as well, and v0.2 has a Gap for that:
    only [ConvR] makes of the same want of evidence a violation. *)
Theorem dim_lengths e : Shape e -> x_given e <> [] -> UObsC.CLUnk (UFinalI.of_c (dim e false)) /\ ~ UObsC.CLConf (UFinalI.of_c (dim e false)).
Proof.
  intros Sh N. split; [apply (unknown_k _ _ _ P false _ Sh)|intros C; apply (length_k _ _ _ P false _ Sh) in C as [C _]; discriminate C]. destruct (x_given e) as [|g l]; [congruence|]. exists g. split; [now left|now left].
Qed.
End System.

(** ** A violation reported of an execution that is right *)
Theorem false_violation : let e := right_e in let see := TRMakeObs.see [head_q; get_q] shelf in let dim := TRMakeObs.dim [head_q; get_q] shelf in
  Reached [head_q; get_q] shelf editor e /\ ExOK [head_q; get_q] shelf editor e /\ UFinalI.FSafe (see e false) /\ UFinalI.FViol (dim e false) /\ RGap (dim e false).
Proof.
  intros e see dim. destruct same_seen as (R & _ & _ & G & _ & S). split; [exact R|]. split; [exact G|]. split; [exact S|]. destruct R as (h & R). pose proof (shape_of _ _ _ _ _ R) as Sh.
  split; [exact (dim_viol _ _ _ proper_shelf _ _ Sh ltac:(discriminate))|]. apply (dim_gap _ _ _ proper_shelf _ _ Sh); [discriminate|]. intros g [<-|[]]. reflexivity.
Qed.
