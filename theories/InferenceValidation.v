(** * Blind validation of profile inference on known models (AA09).

    The inference procedure [H1Infer.infer] takes an acceptance oracle and
    nothing else, so it cannot read the profile behind it.  Here it is run
    on models whose answer is known, and an independent check (which does
    read the profile) compares.  Nothing here runs a real program: every
    black box is a model of this repository.

    1. The catalogued RFC profiles (HAProxy, HAProxy trusted, Node.js,
       Tomcat, Envoy, Apache httpd, Go, Pingora) as black boxes:
       [catalogue_recovered]: every point the summary fixes is the true
       value; [catalogue_unknowns]: the points left open, which are
       exactly the two conditional points of [H1Infer.h1_cand_iff];
       [apache_identified], [pingora_identified]: two of them are
       identified uniquely among all 2^24 profiles; [node_ambiguous]: for
       Node.js two candidates remain, yet [node_covered] (a property of
       all candidates) holds and [node_not_hap_covered] fails on all of
       them.
    2. Implementation models that are not profiles: the nginx and HAProxy
       function models ([ReqFwd.be_ngx], [ReqFwd.be_hap]) as black boxes.
       Both accept a request-line with two spaces but reject one split by
       a bare CR, which no profile does ([rl_conflict]: the RFC point
       [lenient_request_line] admits both).  The 24 probes alone leave no
       candidate ([ngx_out_of_space], [hap_out_of_space]): no profile
       represents either model under exact acceptance.  ([H1Infer.infer]
       itself still returns a summary for these oracles;
       [InferResult.infer_r] returns [IConflict] for them.)
    3. What the conflict means: under one-sided evidence (a profile must
       accept what the black box accepts, the direction that
       [Refine.gamma_accept_subset] needs) [hap_profile] is consistent
       with HAProxy's answers ([hap_upper]); but one-sided evidence is
       upward closed ([upper_lenient]) and so never bounds the black box
       from above. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Mono ReqFwd Candidates ObsEquiv H1Infer.
From FvHttp Require HapReqLine LlhttpHeaders TomcatProfile EnvoyProfile ApacheProfile GoProfile
  PingoraReq NgxReq.
Import ListNotations.

(** ** Black boxes *)

Definition oacc (be : backend) : bytes -> bool :=
  fun x => match be x with Some _ => true | None => false end.

Lemma oacc_spec q x : oacc (be_spec q) x = facc q x.
Proof. unfold oacc, be_spec, facc, acc. destruct (spec q x); reflexivity. Qed.

(** The evidence of probing an oracle. *)
Definition E_box (o : bytes -> bool) : evidence bytes bool := map (fun x => (x, o x)) probes.

Lemma in_box o k : k < 24 -> In (probe_at k, o (probe_at k)) (E_box o).
Proof.
  intros Hk. unfold E_box. apply (in_map (fun x => (x, o x))), nth_In.
  rewrite probes_length. exact Hk.
Qed.

Lemma box_observes o : Observes (Iacc o) (E_box o).
Proof. unfold Observes, E_box. rewrite Forall_map, Forall_forall. intros x _. reflexivity. Qed.

(** ** 1. The catalogue *)

Definition catalogue : list Profile :=
  [HapReqLine.hap_profile; HapReqLine.hap_profile_trusted; LlhttpHeaders.node_profile;
   TomcatProfile.tomcat_profile; EnvoyProfile.envoy_profile; ApacheProfile.apache_profile;
   GoProfile.go_profile; PingoraReq.pingora_profile].

(** The independent check: it reads the profile. *)
Definition agrees (l : list (option bool)) (t : Profile) : bool :=
  forallb (fun k => match nth k l None with Some b => Bool.eqb b (fld k t) | None => true end)
          (seq 0 24).

Theorem catalogue_recovered : forallb (fun t => agrees (infer (facc t)) t) catalogue = true.
Proof. vm_compute. reflexivity. Qed.

(** The same fact for every profile, as a theorem. *)
Theorem infer_truth t k b : k < 24 -> nth k (infer (facc t)) None = Some b -> fld k t = b.
Proof. apply (proj1 (infer_exact t t) (h1_truth_kept t)). Qed.

Theorem catalogue_unknowns :
  map (fun t => unknowns (facc t)) catalogue =
  [[12; 23]; [12; 23]; [12]; [12; 23]; [12; 23]; []; [23]; []].
Proof. vm_compute. reflexivity. Qed.

Theorem apache_identified q :
  Cand semA Hall (E_of ApacheProfile.apache_profile) q <-> q = ApacheProfile.apache_profile.
Proof. apply h1_identified; vm_compute; reflexivity. Qed.

Theorem pingora_identified q :
  Cand semA Hall (E_of PingoraReq.pingora_profile) q <-> q = PingoraReq.pingora_profile.
Proof. apply h1_identified; vm_compute; reflexivity. Qed.

(** Node.js: [bare_cr_start] stays open, the property "accepts a bare CR
    in the start-line" is not decided, and coverage by the most lenient
    RFC request parser is decided (true) for every candidate. *)
Lemma bool_iff_eq (a b : bool) : (a = true <-> b = true) -> a = b.
Proof. destruct a, b; intuition congruence. Qed.

Theorem node_ambiguous :
  let t := LlhttpHeaders.node_profile in
  Cand semA Hall (E_of t) (flip 12 t) /\ flip 12 t <> t /\
  ~ PropertyDetermined semA Hall (E_of t) (fun q => bare_cr_start q = true).
Proof.
  intros t. destruct (proj1 (h1_undetermined t)) as [Hc Hn]; [vm_compute; reflexivity|].
  split; [exact Hc|split].
  - intros E. apply Hn. rewrite E. reflexivity.
  - intros Hd. apply Hn. specialize (Hd t (flip 12 t) (h1_truth_kept t) Hc). cbv beta in Hd.
    symmetry. apply bool_iff_eq. exact Hd.
Qed.

Theorem node_covered :
  PropertyDetermined semA Hall (E_of LlhttpHeaders.node_profile) (Covers lenient_req) /\
  forall q, Cand semA Hall (E_of LlhttpHeaders.node_profile) q -> Covers lenient_req q.
Proof.
  assert (H : forall q, Cand semA Hall (E_of LlhttpHeaders.node_profile) q -> Covers lenient_req q)
    by (apply cand_covered; vm_compute; reflexivity).
  split; [|exact H]. intros p q Hp Hq. split; intros _; auto.
Qed.

(** Probe 11 (a "gzip, chunked" body) is accepted by the Node.js profile
    and refused by HAProxy's: no candidate is covered by an inspector
    with HAProxy's profile. *)
Theorem node_not_hap_covered :
  forall q, Cand semA Hall (E_of LlhttpHeaders.node_profile) q -> ~ Covers HapReqLine.hap_profile q.
Proof. apply (cand_not_covered _ _ 11); [lia|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

(** ** 2. Models outside the space *)

(** Two spaces accepted, a bare CR refused: no profile does that. *)
Theorem rl_conflict E :
  In (probe_at 4, true) E -> In (probe_at 12, false) E -> forall q, ~ Cand semA Hall E q.
Proof.
  intros H4 H12 q [_ Hc]. unfold Compatible in Hc. rewrite Forall_forall in Hc.
  pose proof (Hc _ H4) as C4. pose proof (Hc _ H12) as C12.
  unfold semA, semf in C4, C12. cbn [fst snd] in C4, C12.
  rewrite probe_formula in C4, C12 by lia. unfold pform in C4, C12. cbn [Nat.eqb] in C4, C12.
  rewrite C4 in C12. discriminate.
Qed.

Lemma box_conflict o :
  o (probe_at 4) = true -> o (probe_at 12) = false -> forall q, ~ Cand semA Hall (E_box o) q.
Proof.
  intros E4 E12. apply rl_conflict.
  - rewrite <- E4. apply in_box. lia.
  - rewrite <- E12. apply in_box. lia.
Qed.

Theorem ngx_out_of_space :
  let o := oacc (be_ngx NgxReq.lim0) in
  (forall q, ~ Cand semA Hall (E_box o) q) /\ ~ exists q, Hall q /\ Represents semA (Iacc o) q.
Proof.
  intros o. assert (He : forall q, ~ Cand semA Hall (E_box o) q)
    by (apply box_conflict; vm_compute; reflexivity).
  split; [exact He|]. exact (empty_refutes _ _ _ semA Hall (Iacc o) (E_box o) He (box_observes o)).
Qed.

Theorem hap_out_of_space :
  let o := oacc be_hap in
  (forall q, ~ Cand semA Hall (E_box o) q) /\ ~ exists q, Hall q /\ Represents semA (Iacc o) q.
Proof.
  intros o. assert (He : forall q, ~ Cand semA Hall (E_box o) q)
    by (apply box_conflict; vm_compute; reflexivity).
  split; [exact He|]. exact (empty_refutes _ _ _ semA Hall (Iacc o) (E_box o) He (box_observes o)).
Qed.

(** ** 3. One-sided evidence *)

(** A profile is consistent with an observation if it accepts whatever
    the black box was seen to accept; a refusal says nothing. *)
Definition semU (q : Profile) (x : bytes) (b : bool) : Prop := b = true -> facc q x = true.
Definition semUb (q : Profile) (x : bytes) (b : bool) : bool := implb b (facc q x).

Lemma semUb_spec q x b : semUb q x b = true <-> semU q x b.
Proof. unfold semUb, semU. destruct b, (facc q x); cbn; intuition congruence. Qed.

Theorem hap_upper : Compatible semU (E_box (oacc be_hap)) HapReqLine.hap_profile.
Proof.
  apply (proj1 (compatb_spec _ _ _ semU semUb semUb_spec _ _)). vm_compute. reflexivity.
Qed.

(** One-sided evidence is upward closed, so [lenient] always survives it. *)
Theorem upper_mono E q q' : profile_le q q' -> Compatible semU E q -> Compatible semU E q'.
Proof.
  intros Hle. unfold Compatible. apply Forall_impl. intros [x b] H Hb.
  apply (facc_mono q q' x Hle), H, Hb.
Qed.

Corollary upper_lenient E q : Compatible semU E q -> Compatible semU E lenient.
Proof. apply upper_mono, profile_le_lenient. Qed.
