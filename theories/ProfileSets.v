(** * Which profiles are RFC profiles, by role.

    [Catalogue.RfcProfile] is true of every record ([every_profile_rfc]):
    the record has one boolean per RFC freedom, so it cannot express a
    deviation.  That makes the raw space and the RFC space equal by
    definition, which is too coarse in one place: [ws_colon] is an RFC
    choice only for a *response* recipient.  RFC 9112 §5.1: "A server
    MUST reject, with a response status code of 400 (Bad Request), any
    received request message that contains whitespace between a header
    field name and colon."  [Allowed] has always used [lenient_req], and
    [Ambiguity.allowed_accept_iff] carries [ws_colon p = false] as an
    extra premise; this file names that invariant.

    The four sets the assurance discussion uses
    (see [docs/assurance.md]):
    - [P_raw]: every [Profile] record.
    - [P_RFC_req]: [RfcReqProfile], the records a request recipient may
      take.  [P_RFC_resp]: every [RProfile] ([every_rprofile_rfc]).
    - [P_real]: the profiles written down for real implementations
      ([real_req_profiles], [real_resp_profiles]).
    - [P_verified]: those of [P_real] tied to a function model of the
      implementation by a universally quantified refinement theorem
      ([hap_profile] by [HapHeaders.hap_headers_refines], [node_profile] by
      [LlhttpHeaders.ll_headers_refines], both on the field section).
      The others ([envoy_profile], [tomcat_profile], [apache_profile],
      [go_profile], [pingora_profile]) are justified by reading source and
      by finitely many tests or [Example]s: evidence of the form
      "for all x in T", not "for all x".

    Proved here: [P_real ⊆ P_RFC_req ⊊ P_raw], with a witness input that a
    profile outside [P_RFC_req] accepts and [Allowed] does not. *)

From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Spec Exec Main Mono Catalogue Ambiguity Response
  HapReqLine LlhttpHeaders LlhttpResp NgxHeaders PingoraReq EnvoyProfile TomcatProfile
  ApacheProfile GoProfile CurlProfile.
Import ListNotations.

(** ** The request-recipient invariant *)

Definition RfcReqProfile (p : Profile) : Prop := ws_colon p = false.

Definition rfc_req_profileb (p : Profile) : bool := negb (ws_colon p).

Lemma rfc_req_profileb_spec p : rfc_req_profileb p = true <-> RfcReqProfile p.
Proof. unfold rfc_req_profileb, RfcReqProfile. destruct (ws_colon p); split; easy. Qed.

(** [allowed_accept_iff] with the invariant as the set it ranges over. *)
Theorem allowed_accept_req_iff x r rest close :
  Allowed x (OAccept r rest close) <-> exists p, RfcReqProfile p /\ Req p x r rest close.
Proof.
  rewrite allowed_accept_iff. split.
  - intros (p & _ & Hw & H). eauto.
  - intros (p & Hw & H). exists p. split; [apply every_profile_rfc|]. auto.
Qed.

(** The most lenient request profile is the top of [P_RFC_req]. *)
Theorem rfc_req_top p : RfcReqProfile p <-> profile_le p lenient_req.
Proof.
  split; [apply profile_le_lenient_req|].
  intros H. unfold RfcReqProfile. destruct (ws_colon p) eqn:E; [|reflexivity].
  apply profile_le_pointwise in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw & _).
  discriminate (Hw E).
Qed.

(** ** [P_RFC_req] is strictly inside [P_raw] *)

(** "GET / HTTP/1.1", "Host: a", "X : 1", "": whitespace before the
    colon. *)
Definition w_ws_colon : bytes :=
  bytes_of_nats [71;69;84;32;47;32;72;84;84;80;47;49;46;49;13;10;
                 72;111;115;116;58;32;97;13;10;
                 88;32;58;32;49;13;10;
                 13;10].

Theorem raw_not_rfc_req :
  ~ RfcReqProfile lenient /\
  exists r rest c, Req lenient w_ws_colon r rest c /\ ~ Allowed w_ws_colon (OAccept r rest c).
Proof.
  split; [discriminate|].
  destruct (spec lenient w_ws_colon) as [r rest c| |] eqn:E.
  all: try (exfalso; vm_compute in E; discriminate E).
  exists r, rest, c. split; [exact (spec_accept _ _ _ _ _ E)|].
  intros H. cbn [Allowed] in H.
  destruct (spec_complete _ _ _ _ _ H) as (r' & c' & E' & _).
  vm_compute in E'. discriminate E'.
Qed.

(** ** Response recipients

    Every [RProfile] is an RFC response profile: [ws_colon] is the
    proxy's "remove the whitespace" reading (RFC 9112 §5.1), and
    [lenient_status_line] is RFC 9112 §4's MAY. *)
Definition RfcRespProfile (rp : RProfile) : Prop := True.

Theorem every_rprofile_rfc rp : RfcRespProfile rp.
Proof. exact I. Qed.

(** ** [P_real] *)

Definition real_req_profiles : list Profile :=
  [ hap_profile; hap_profile_trusted; node_profile; ngx_fields_profile; pingora_profile;
    envoy_profile; tomcat_profile; apache_profile; go_profile ].

Definition real_resp_profiles : list RProfile := [ curl_rprofile; node_rprofile ].

Theorem real_req_rfc : Forall RfcReqProfile real_req_profiles.
Proof. repeat constructor. Qed.

Theorem real_resp_rfc : Forall RfcRespProfile real_resp_profiles.
Proof. repeat constructor. Qed.

(** So on the accept branch every real profile's verdict is one [Allowed]
    permits: an implementation profile accepting with some reading means
    the RFC allows that reading. *)
Corollary real_accept_allowed p x r rest close :
  In p real_req_profiles -> Req p x r rest close -> Allowed x (OAccept r rest close).
Proof.
  intros Hin H. apply allowed_accept_req_iff. exists p. split; [|exact H].
  pose proof real_req_rfc as Hr. rewrite Forall_forall in Hr. exact (Hr p Hin).
Qed.

(** ** [P_verified]

    The two field-section refinements, restated with the fixed profile
    outermost: one profile, all inputs.  This is the quantifier order an
    implementation claim needs (exists p, forall x), as opposed to the
    per-input order of [allowed_accept_req_iff] (forall x, exists p). *)
Theorem hap_one_profile_all_inputs :
  exists p, In p real_req_profiles /\
    forall tlr s x s' fs r first,
      HapHeaders.hap_headers tlr s x = HapHeaders.HDone s' fs r <->
      exists fs0, Fields p (HapHeaders.hpos tlr) None first x fs0 r /\
                  HapHeaders.index_all tlr s fs0 = Some (s', fs).
Proof.
  exists hap_profile. split; [cbn; auto|]. apply HapHeaders.hap_headers_refines.
Qed.

Theorem node_one_profile_all_inputs :
  exists p, In p real_req_profiles /\
    forall tlr s x s' fs r first,
      Llhttp.ll_headers s x = Llhttp.HDone s' fs r <->
      Fields p (lpos tlr) None first x fs r /\ lindex_all s fs = Some s'.
Proof.
  exists node_profile. split; [cbn; auto|]. intros. apply ll_headers_refines.
Qed.
