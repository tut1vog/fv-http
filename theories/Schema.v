(** * The profile schema, joined to the semantics.

    [Downgrade] fixes the catalogue and cannot import the semantic layers,
    which import it.  This file sits above both, and adds four things to
    the schema of [docs/profile-design.md]:

    - for each new catalogue point that mirrors a semantic decision, the
      bijection to the semantic type and the theorem that says whether
      the choice is observable ([Observ]);
    - the semantic reading of the cross-document asymmetries A4 and of
      the idle-DATA point;
    - the limit layer (Tomcat gap G3): an implementation that rejects
      input the RFC allows.  A limit is neither an RFC choice nor a
      deviation, so it is indexed by where it acts ([LimSite]), not by a
      catalogue point, and the [Spec.Profile] record is untouched;
    - the request-line deviation vocabulary (gap G6), with the existing
      witness theorems as its coverage check.

    It also carries two sender-side facts that close requirement rows:
    the HTTP/3 abort codes of RFC 9114 §6.2 and §6.2.3. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Downgrade.
From FvHttp Require H3Frame H3Stream2 H3Settings H3Push Qpack H3Cancel H3Send
  H2Wire H2Frame H2State H2Errata NgxReqLine HapReq HapResp NodeReq PingoraReq XReqLine.
Import ListNotations.

(** ** Bridges from catalogue values to semantic profiles *)

Definition to_dup (c : DupReact) : H3Settings.dup_reaction :=
  match c with
  | DrError => H3Settings.DupError
  | DrFirst => H3Settings.DupFirst
  | DrLast => H3Settings.DupLast
  end.

Definition of_dup (d : H3Settings.dup_reaction) : DupReact :=
  match d with
  | H3Settings.DupError => DrError
  | H3Settings.DupFirst => DrFirst
  | H3Settings.DupLast => DrLast
  end.

Theorem to_dup_bij : (forall c, of_dup (to_dup c) = c) /\ (forall d, to_dup (of_dup d) = d).
Proof. split; intros []; reflexivity. Qed.

Definition to_unk (c : UnkReact) : H3Stream2.unk_reaction :=
  match c with UrAbort => H3Stream2.URAbort | UrDiscard => H3Stream2.URDiscard end.

Definition of_unk (u : H3Stream2.unk_reaction) : UnkReact :=
  match u with H3Stream2.URAbort => UrAbort | H3Stream2.URDiscard => UrDiscard end.

Theorem to_unk_bij : (forall c, of_unk (to_unk c) = c) /\ (forall u, to_unk (of_unk u) = u).
Proof. split; intros []; reflexivity. Qed.

Definition to_cmp (b : bool) : H3Push.cmpprofile := H3Push.mkCmpProfile b.
Definition to_q (b : bool) : Qpack.qprofile := Qpack.mkQProfile b.

Theorem to_cmp_bij : forall c, to_cmp (H3Push.cp_compare c) = c.
Proof. intros []; reflexivity. Qed.

Theorem to_q_bij : forall q, to_q (Qpack.qp_reject_large_ric q) = q.
Proof. intros []; reflexivity. Qed.

(** ** Observability

    Most decision points are invisible in what a receiver accepts:
    two conforming choices give the same message or the same error.
    Those need no query, because no pair of profiles can disagree on
    them.  A few are not, and those are the coordinates a smuggling or
    desynchronisation search over profiles has to vary.

    [ObsAccept]: two conforming values accept different inputs, or reach
    different verdicts on the same input.  [ObsNone]: every value gives
    the same run.  The classification is partial on purpose: a point is
    classified only when a theorem says which, and [observ_sound] below
    is that theorem for each classified point. *)
Inductive Observ := ObsNone | ObsAccept.

Definition observ (k : XPoint) : option Observ :=
  match k with
  | XH3 H3DupSetting => Some ObsAccept
  | XH3 H3PromiseCompare => Some ObsAccept
  | XH3 H3LargerRic => Some ObsAccept
  | XH3 H3ZeroRttCapacity => Some ObsAccept
  | XH3 H3UnknownUniStream => Some ObsNone
  | XH2 H2IdleData => Some ObsAccept
  | _ => None
  end.

(** RFC 9114 §7.2.4: the two tolerant readings of a repeated setting
    disagree on whether a 50-byte field section is acceptable. *)
Theorem observ_dup :
  exists st1 st2,
    H3Settings.recv_settings (H3Settings.mkGProfile (to_dup DrFirst)) H3Settings.dup_block = Some st1
    /\ H3Settings.recv_settings (H3Settings.mkGProfile (to_dup DrLast)) H3Settings.dup_block = Some st2
    /\ H3Settings.section_ok st1 50 <> H3Settings.section_ok st2 50.
Proof.
  destruct H3Settings.duplicate_choice_changes_the_accept_set
    as (st1 & st2 & A & B & C & D).
  exists st1, st2. split; [exact A|split; [exact B|]].
  rewrite C, D. discriminate.
Qed.

(** RFC 9114 §7.2.5: whether a client compares a repeated promise
    decides whether it owes a connection error. *)
Theorem observ_cmp st pid old fl :
  H3Push.allowed st pid = true ->
  H3Push.section_of pid (H3Push.px_sections st) = Some old ->
  H3Push.fields_eqb old fl = false ->
  H3Push.promise_verdict (to_cmp true) H3Frame.H3Client H3Frame.SkRequest st pid fl
  <> H3Push.promise_verdict (to_cmp false) H3Frame.H3Client H3Frame.SkRequest st pid fl.
Proof.
  intros A S M.
  destruct (H3Push.comparison_is_a_decision_point st pid old fl A S M) as [X Y].
  change (to_cmp true) with H3Push.cmp_strict.
  change (to_cmp false) with H3Push.cmp_trusting.
  rewrite X, Y. discriminate.
Qed.

(** RFC 9204 §2.2.1: on a section the decoder can process, a larger
    Required Insert Count is an error for one reading and a normal
    decode for the other. *)
Theorem observ_ric ins expected ric :
  ric <= ins -> Nat.ltb ric expected = false -> Nat.eqb ric expected = false ->
  Qpack.ric_verdict (to_q true) ins expected ric <> Qpack.ric_verdict (to_q false) ins expected ric.
Proof.
  intros I L E.
  destruct (Qpack.larger_insert_count_is_a_decision_point ins expected ric I L E) as [X Y].
  change (to_q true) with Qpack.q_impatient.
  change (to_q false) with Qpack.q_tolerant.
  rewrite X, Y. discriminate.
Qed.

(** RFC 9114 §6.2: aborting or discarding an unknown unidirectional
    stream leaves the connection run unchanged, whatever abort code is
    used. *)
Theorem observ_unk c1 c2 e1 e2 c evs :
  H3Stream2.crun (H3Stream2.mkSProfile (to_unk c1) e1) c evs
  = H3Stream2.crun (H3Stream2.mkSProfile (to_unk c2) e2) c evs.
Proof. apply H3Stream2.crun_profile_free. Qed.

(** ** A4: the two readings of a remembered QPACK capacity *)

Definition zr_ok (z : ZeroRttCap) (rem cur : nat) : bool :=
  match z with
  | ZrNoReduce => Nat.leb rem cur
  | ZrExact => Qpack.qpack_0rtt_ok rem cur
  end.

(** [ZrNoReduce] is exactly the capacity clause of
    [H3Settings.compatible]; [ZrExact] is exactly RFC 9204 §3.2.3. *)
Theorem zr_no_reduce_is_h3_settings rem cur :
  H3Settings.compatible rem cur = true ->
  zr_ok ZrNoReduce (H3Settings.s_qpack_capacity rem) (H3Settings.s_qpack_capacity cur) = true.
Proof.
  unfold H3Settings.compatible. intros H.
  apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. exact H.
Qed.

Theorem zr_exact_is_qpack : zr_ok ZrExact = Qpack.qpack_0rtt_ok.
Proof. reflexivity. Qed.

(** The exact reading never accepts what the other rejects... *)
Theorem zr_exact_implies_no_reduce rem cur :
  zr_ok ZrExact rem cur = true -> zr_ok ZrNoReduce rem cur = true.
Proof.
  cbn. unfold Qpack.qpack_0rtt_ok. intros H.
  destruct (Nat.eqb rem 0) eqn:Z.
  - apply Nat.eqb_eq in Z. subst. reflexivity.
  - apply Nat.eqb_eq in H. subst. apply Nat.leb_refl.
Qed.

(** ...and the converse fails, which is why only [ZrExact] conforms. *)
Theorem observ_zero_rtt :
  zr_ok ZrNoReduce 1 2 = true /\ zr_ok ZrExact 1 2 = false.
Proof. split; reflexivity. Qed.

(** ** The idle-DATA reading

    [Idle51] is the model ([H2Errata.recv_step_obeys_5_1_pre_open]);
    [Idle61Literal] is what a receiver that followed §6.1's sentence on
    its own does.  The two give different verdicts on one DATA frame on
    an idle stream, a connection error against a stream error, and no
    receiver can give both.  (RFC 9113 §5.4 lets §6.1 be met with §5.1's
    answer, [H2Errata.rfc9113_section_5_4_reconciles_them]; it does not
    let §6.1's own answer meet §5.1.) *)
Definition obeys_reading (r : IdleReading) (step : H2State.sstate -> H2Wire.frame -> H2State.step_result) : Prop :=
  match r with
  | Idle51 => H2Errata.obeys_5_1_pre_open step
  | Idle61Literal => H2Errata.obeys_6_1_literal step
  end.

Theorem the_model_takes_the_conforming_reading p r :
  obeys_reading Idle51 (H2State.recv_step p r) /\ idle_rfc Idle51 = true.
Proof. split; [apply H2Errata.recv_step_obeys_5_1_pre_open|reflexivity]. Qed.

Theorem observ_idle :
  ~ exists step, obeys_reading Idle51 step /\ obeys_reading Idle61Literal step.
Proof. exact H2Errata.literal_6_1_contradicts_5_1. Qed.

(** ** Every classified point is classified correctly

    One conjunct per classified point, in the order of [observ]. *)
Theorem observ_sound :
  observ (XH3 H3DupSetting) = Some ObsAccept
  /\ observ (XH3 H3PromiseCompare) = Some ObsAccept
  /\ observ (XH3 H3LargerRic) = Some ObsAccept
  /\ observ (XH3 H3ZeroRttCapacity) = Some ObsAccept
  /\ observ (XH3 H3UnknownUniStream) = Some ObsNone
  /\ observ (XH2 H2IdleData) = Some ObsAccept.
Proof. repeat split. Qed.

(** ** The limit layer (Tomcat gap G3)

    A limit rejects some input the RFC allows: a version other than
    1.0/1.1, a Host value stricter than [uri-host], a chunk-size of more
    than eight digits.  It is not a deviation (it never accepts what the
    RFC rejects) and not an RFC choice (no clause offers it).  The
    generic facts are that a limit only rejects, so it cannot move a
    boundary, and that two acceptors that agree keep agreeing after
    limits are added on either side. *)
Section Limits.
  Variable A : Type.

  Definition limited (acc : bytes -> option A) (lim : bytes -> bool) (x : bytes) : option A :=
    if lim x then None else acc x.

  Theorem limit_only_rejects acc lim x a :
    limited acc lim x = Some a -> acc x = Some a.
  Proof. unfold limited. destruct (lim x); [discriminate|exact id]. Qed.

  Theorem limit_keeps_agreement acc1 acc2 lim1 lim2 :
    (forall x a b, acc1 x = Some a -> acc2 x = Some b -> a = b) ->
    forall x a b, limited acc1 lim1 x = Some a -> limited acc2 lim2 x = Some b -> a = b.
  Proof.
    intros H x a b Ha Hb.
    exact (H x a b (limit_only_rejects _ _ _ _ Ha) (limit_only_rejects _ _ _ _ Hb)).
  Qed.

  (** On a connection a limit ends the request sequence early: what a
      limited front end passes on is a prefix of what it would have
      passed on without the limit. *)
  Fixpoint lstream (lim : A -> bool) (ms : list A) : list A :=
    match ms with
    | [] => []
    | m :: ms' => if lim m then [] else m :: lstream lim ms'
    end.

  Theorem lstream_prefix lim ms : exists rest, ms = lstream lim ms ++ rest.
  Proof.
    induction ms as [|m ms' [rest IH]]; [exists []; reflexivity|].
    cbn. destruct (lim m).
    - exists (m :: ms'). reflexivity.
    - exists rest. cbn. rewrite <- IH. reflexivity.
  Qed.

  Theorem lstream_no_limit ms : lstream (fun _ => false) ms = ms.
  Proof. induction ms as [|m ms' IH]; [reflexivity|cbn; rewrite IH; reflexivity]. Qed.
End Limits.

(** Where a limit acts, and the vocabulary.  Entries are the limits
    recorded for the H1 implementations ([docs/profile-design.md] for
    nginx and HAProxy, [docs/<name>-profile.md] for Tomcat, Envoy,
    Node.js, Pingora and curl); [LChunkSizeDigits], [LPathChecks] and
    [LFoldLeadingSp] are Tomcat gaps G2, G4 and G7. *)
Inductive LimSite :=
| LsRequestLine | LsTarget | LsHost | LsFields | LsChunk | LsTrailer
| LsBody | LsMethod | LsStatus.

Inductive Limit :=
| LVersionMajor1        (** only HTTP/1.x; 505 otherwise *)
| LVersion10or11        (** only HTTP/1.0 and HTTP/1.1 *)
| LLowerMethod          (** a method with lowercase letters *)
| LReqLineWs            (** trailing whitespace, or VT/FF as separator *)
| LTargetBytes          (** bytes request-target allows, e.g. "[" *)
| LPathChecks           (** G4: the decoded path must be clean UTF-8 etc. *)
| LHostSyntax           (** a Host value stricter than uri-host *)
| LAbsHostMismatch      (** absolute-form host differs from Host *)
| LConnectAuthority     (** CONNECT target not host:port *)
| LExpect               (** an Expect other than 100-continue: 417 *)
| LDupUnique            (** a repeated field the implementation keeps unique *)
| LClValue              (** a Content-Length above a machine integer *)
| LClLeadingZero        (** a Content-Length with leading zeros *)
| LTeEmptyElem          (** an empty element or a repeated chunked *)
| LFoldLeadingSp        (** G7: a folded value that starts with SP *)
| LChunkSizeDigits      (** G2: more than a fixed number of hex digits *)
| LChunkSizeValue       (** a chunk-size above a machine integer *)
| LChunkExtBws          (** BWS in a chunk extension *)
| LChunkExtQpair        (** a quoted-pair in a chunk extension *)
| LForbiddenTrailer     (** a trailer field the implementation forbids *)
| LHttp10BodyMethod     (** HTTP/1.0 GET/HEAD/DELETE with content *)
| LWebsocketKey         (** an upgrade without a 24-byte key *)
| LConnect              (** CONNECT refused *)
| LTrace                (** TRACE refused *)
| LFieldSection         (** field-section size *)
| LFieldCount           (** number of fields *)
| LStatusRange          (** a response status outside 100..599 *)
| LNoContentLength      (** 1xx/204 with a non-zero Content-Length *)
| LVersion11Only        (** only HTTP/1.1; HTTP/1.0 too gets 426 (Envoy) *)
| LMethodAllow          (** a method outside a fixed list (Envoy, Node) *)
| LTeClBoth             (** Transfer-Encoding with Content-Length *)
| LTeNotChunked         (** a transfer coding other than exactly chunked *)
| LStatusVersion        (** a status line version other than 1.0, 1.1 *)
| LStatusLineWs         (** status line whitespace other than one SP/HTAB *)
| LWsLineNoColon.       (** a whitespace-led first field line without ":" *)

Definition site (l : Limit) : LimSite :=
  match l with
  | LVersionMajor1 | LVersion10or11 | LVersion11Only | LReqLineWs => LsRequestLine
  | LLowerMethod | LConnect | LTrace | LMethodAllow => LsMethod
  | LTargetBytes | LPathChecks => LsTarget
  | LHostSyntax | LAbsHostMismatch | LConnectAuthority => LsHost
  | LExpect | LDupUnique | LClValue | LClLeadingZero | LTeEmptyElem
  | LFoldLeadingSp | LWebsocketKey | LFieldSection | LFieldCount
  | LTeClBoth | LTeNotChunked | LWsLineNoColon => LsFields
  | LChunkSizeDigits | LChunkSizeValue | LChunkExtBws | LChunkExtQpair => LsChunk
  | LForbiddenTrailer => LsTrailer
  | LHttp10BodyMethod => LsBody
  | LStatusRange | LNoContentLength | LStatusVersion | LStatusLineWs => LsStatus
  end.

(** nginx, default configuration ([NgxReq]): versions above 1.x get 505;
    unique fields repeated, a Content-Length that overflows, CONNECT and
    TRACE are rejected; the buffer sizes and URI normalization are not
    modelled, which is why [NgxReq.ngx_req] accepts a superset. *)
Definition ngx_limits : list Limit :=
  [LVersionMajor1; LDupUnique; LClValue; LConnect; LTrace; LPathChecks; LFieldSection].

(** HAProxy, untrusted hardening set ([docs/profile-design.md]). *)
Definition hap_limits : list Limit :=
  [LVersion10or11; LLowerMethod; LReqLineWs; LTeEmptyElem; LClLeadingZero;
   LAbsHostMismatch; LConnectAuthority; LHttp10BodyMethod; LWebsocketKey;
   LChunkSizeValue; LForbiddenTrailer; LFieldCount; LFieldSection;
   LStatusRange; LNoContentLength].

(** Tomcat 11.0.30, default connector ([docs/tomcat-profile.md]). *)
Definition tomcat_limits : list Limit :=
  [LVersion10or11; LReqLineWs; LAbsHostMismatch; LHostSyntax; LPathChecks;
   LTargetBytes; LChunkSizeDigits; LChunkSizeValue; LChunkExtBws;
   LChunkExtQpair; LClValue; LFoldLeadingSp; LExpect; LConnect;
   LFieldSection; LFieldCount].

(** Envoy, default configuration ([docs/envoy-profile.md], limit table):
    426 for anything but HTTP/1.1, a 35-method whitelist, VT/FF in the
    request line, TE with CL, a coding other than exactly chunked, two
    Content-Length lines, a Content-Length or chunk-size above size_t, and
    a byte-level target check stricter than RFC 3986 on absolute-form. *)
Definition envoy_limits : list Limit :=
  [LVersion11Only; LMethodAllow; LReqLineWs; LTeClBoth; LTeNotChunked;
   LDupUnique; LClValue; LChunkSizeValue; LTargetBytes].

(** Node.js / llhttp ([docs/node-profile.md], limit table): llhttp's
    method table, versions 1.0 and 1.1 among those the RFC accepts, HTAB
    as a separator, integers above 2^64 - 1, 16 KiB of header, and 417
    for an Expect other than 100-continue. *)
Definition node_limits : list Limit :=
  [LMethodAllow; LVersion10or11; LReqLineWs; LClValue; LChunkSizeValue;
   LFieldSection; LExpect].

(** Pingora, default configuration ([docs/pingora-profile.md]): a
    Content-Length above u64, more than 256 fields, status 000, and
    CONNECT refused with 405 unless proxying it is switched on. *)
Definition pingora_limits : list Limit :=
  [LClValue; LFieldCount; LStatusRange; LConnect].

(** curl as a response receiver ([docs/curl-profile.md], L1-L4). *)
Definition curl_limits : list Limit :=
  [LStatusVersion; LStatusLineWs; LStatusRange; LTeNotChunked;
   LChunkSizeDigits; LWsLineNoColon].

(** The limits with a proved witness: the implementation rejects and an
    RFC receiver accepts.  The rest are recorded from source reading and
    differential runs ([diff/]). *)
Definition lim_witness (l : Limit) : Prop :=
  match l with
  | LStatusRange => ltac:(let t := type of HapResp.hap_resp_lim_oor in exact t)
  | LNoContentLength => ltac:(let t := type of HapResp.hap_resp_lim_204_cl in exact t)
  | _ => True
  end.

Theorem hap_limits_witnessed : forall l, In l hap_limits -> lim_witness l.
Proof.
  intros l H.
  repeat (destruct H as [<-|H]; [first [exact I | exact HapResp.hap_resp_lim_oor
                                       | exact HapResp.hap_resp_lim_204_cl]|]).
  contradiction.
Qed.

(** ** The request-line vocabulary (Tomcat gap G6)

    [Downgrade.DevVocab] gives [PtSkipLeadingEmpty] the vocabulary
    [LeadDev] and [PtLenientRequestLine] the vocabulary [ReqLineDev].
    The coverage check: every entry an implementation's profile uses
    that has a Rocq model is witnessed by a theorem of that model,
    "the implementation accepts, no RFC profile does". *)
Definition ngx_lead_dev : list LeadDev := [SkipBareCr].
Definition ngx_reqline_dev : list ReqLineDev := [Http09; TargetExtraBytes; MinorDigits].
Definition hap_lead_dev : list LeadDev := [].
Definition hap_reqline_dev : list ReqLineDev := [TargetExtraBytes; AsteriskAnyMethod].
(** Tomcat has no Rocq model; its entries come from differential runs
    (deviations D1 and D2 of [docs/tomcat-profile.md]). *)
Definition tomcat_lead_dev : list LeadDev := [SkipBareCr].
Definition tomcat_reqline_dev : list ReqLineDev := [Http09].

Definition ngx_lead_witness (d : LeadDev) : Prop :=
  match d with
  | SkipBareCr => ltac:(let t := type of NgxReqLine.ngx_leading_crlf_needed in exact t)
  end.

Definition ngx_rl_witness (d : ReqLineDev) : Prop :=
  match d with
  | Http09 => ltac:(let t := type of NgxReqLine.ngx_http09_needed in exact t)
  | TargetExtraBytes => ltac:(let t := type of NgxReqLine.ngx_target_bytes_needed in exact t)
  | MinorDigits => ltac:(let t := type of NgxReqLine.ngx_version_digits_needed in exact t)
  | AsteriskAnyMethod => False
  end.

Definition hap_rl_witness (d : ReqLineDev) : Prop :=
  match d with
  | TargetExtraBytes => ltac:(let t := type of HapReq.hap_dev_target in exact t)
  | AsteriskAnyMethod => ltac:(let t := type of HapReq.hap_dev_asterisk in exact t)
  | _ => False
  end.

Theorem ngx_reqline_dev_witnessed :
  (forall d, In d ngx_lead_dev -> ngx_lead_witness d)
  /\ (forall d, In d ngx_reqline_dev -> ngx_rl_witness d).
Proof.
  split; intros d H.
  - destruct H as [<-|[]]. exact NgxReqLine.ngx_leading_crlf_needed.
  - destruct H as [<-|[<-|[<-|[]]]].
    + exact NgxReqLine.ngx_http09_needed.
    + exact NgxReqLine.ngx_target_bytes_needed.
    + exact NgxReqLine.ngx_version_digits_needed.
Qed.

Theorem hap_reqline_dev_witnessed :
  forall d, In d hap_reqline_dev -> hap_rl_witness d.
Proof.
  intros d H. destruct H as [<-|[<-|[]]].
  - exact HapReq.hap_dev_target.
  - exact HapReq.hap_dev_asterisk.
Qed.

(** Envoy has no Rocq model; its entries come from differential runs
    (deviations D1 and D7 of [docs/envoy-profile.md]). *)
Definition envoy_lead_dev : list LeadDev := [SkipBareCr].
Definition envoy_reqline_dev : list ReqLineDev := [TargetExtraBytes].
(** Node.js: D1 and D4/D5 of [docs/node-profile.md].  Its HTTP/0.9
    reading (D7) goes on to a field section, which is not [Http09]; its
    HTTP/2.0 and RTSP/ICE request lines (D2, D3) have no entry. *)
Definition node_lead_dev : list LeadDev := [SkipBareCr].
Definition node_reqline_dev : list ReqLineDev := [TargetExtraBytes].
(** Pingora: R1 and R2 of [docs/pingora-profile.md]. *)
Definition pingora_lead_dev : list LeadDev := [].
Definition pingora_reqline_dev : list ReqLineDev := [TargetExtraBytes].

Theorem node_reqline_dev_witnessed :
  (forall d, In d node_lead_dev -> d = SkipBareCr /\
     ltac:(let t := type of NodeReq.node_dev_lead_cr in exact t))
  /\ (forall d, In d node_reqline_dev -> d = TargetExtraBytes /\
     ltac:(let t := type of NodeReq.node_dev_target in exact t)).
Proof.
  split; intros d [<-|[]]; split; try reflexivity.
  - exact NodeReq.node_dev_lead_cr.
  - exact NodeReq.node_dev_target.
Qed.

Theorem pingora_reqline_dev_witnessed :
  forall d, In d pingora_reqline_dev -> d = TargetExtraBytes /\
    ltac:(let t := type of PingoraReq.pg_dev_target in exact t).
Proof. intros d [<-|[]]. split; [reflexivity|exact PingoraReq.pg_dev_target]. Qed.

(** The semantics of each entry ([XReqLine]): with the entry, the
    relation accepts an input that no RFC profile accepts. *)
Definition lead_sem (d : LeadDev) : Prop :=
  match d with
  | SkipBareCr => ltac:(let t := type of XReqLine.xhead_skip_bare_cr in exact t)
  end.

Definition rl_sem (d : ReqLineDev) : Prop :=
  match d with
  | Http09 => ltac:(let t := type of XReqLine.xreq_http09 in exact t)
  | TargetExtraBytes => ltac:(let t := type of XReqLine.xrl_target_extra in exact t)
  | MinorDigits => ltac:(let t := type of XReqLine.xrl_minor_digits in exact t)
  | AsteriskAnyMethod => ltac:(let t := type of XReqLine.xrl_asterisk_any in exact t)
  end.

Theorem reqline_dev_semantics : (forall d, lead_sem d) /\ (forall d, rl_sem d).
Proof.
  split; intros []; simpl.
  - exact XReqLine.xhead_skip_bare_cr.
  - exact XReqLine.xreq_http09.
  - exact XReqLine.xrl_target_extra.
  - exact XReqLine.xrl_minor_digits.
  - exact XReqLine.xrl_asterisk_any.
Qed.

(** ** Abort codes on unidirectional streams (RFC 9114 §6.2, §6.2.3)

    A reader that aborts an unknown stream SHOULD use
    H3_STREAM_CREATION_ERROR or a reserved code; a reset of a reserved
    stream type SHOULD use H3_NO_ERROR or a reserved code.  Reserved
    codes are 0x1f * N + 0x21 (§8.1), the same arithmetic progression as
    [H3Send.grease]. *)
Definition reserved_code (n : nat) : bool :=
  Nat.leb 33 n && Nat.eqb ((n - 33) mod 31) 0.

Theorem grease_is_reserved k : reserved_code (H3Send.grease k) = true.
Proof.
  unfold reserved_code, H3Send.grease.
  apply andb_true_intro. split.
  - apply Nat.leb_le. lia.
  - apply Nat.eqb_eq. replace (31 * k + 33 - 33) with (k * 31) by lia.
    apply Nat.Div0.mod_mul.
Qed.

(** No reserved code is one of the seventeen defined codes, so a
    recipient reads every one of them as H3_NO_ERROR (§8). *)
Theorem reserved_code_is_unknown n :
  reserved_code n = true -> H3Cancel.err_of_code n = None.
Proof.
  intros R. unfold H3Cancel.err_of_code.
  destruct (Nat.ltb n H3Cancel.err_base) eqn:L; [reflexivity|].
  apply Nat.ltb_ge in L. unfold H3Cancel.err_base in L. cbn in L.
  destruct (Nat.le_gt_cases (n - H3Cancel.err_base) 16) as [S|S].
  - unfold H3Cancel.err_base in *. cbn [Nat.pow Nat.mul Nat.add] in *.
    assert (E : exists m, m <= 16 /\ n = 256 + m) by (exists (n - 256); lia).
    destruct E as [m [Hm ->]].
    do 17 (destruct m as [|m]; [vm_compute in R; discriminate|]). lia.
  - remember (n - H3Cancel.err_base) as m eqn:Hm.
    do 17 (destruct m as [|m]; [lia|]). reflexivity.
Qed.

Theorem reserved_code_reads_as_no_error n :
  reserved_code n = true -> H3Cancel.normalize n = H3Frame.H3_NO_ERROR.
Proof. intros R. apply H3Cancel.unknown_code_is_no_error, reserved_code_is_unknown, R. Qed.

Definition abort_read_code_ok (n : nat) : bool :=
  Nat.eqb n (H3Cancel.err_code H3Frame.H3_STREAM_CREATION_ERROR) || reserved_code n.

Definition reserved_reset_code_ok (n : nat) : bool :=
  Nat.eqb n (H3Cancel.err_code H3Frame.H3_NO_ERROR) || reserved_code n.

(** Whichever recommended code a sender picks, the recipient sees either
    the code the RFC names or H3_NO_ERROR: the SHOULD is visible only as
    that, and the connection run does not depend on it at all
    ([observ_unk], where the abort code is the second field). *)
Theorem abort_read_code_reads_as n :
  abort_read_code_ok n = true ->
  H3Cancel.normalize n = H3Frame.H3_STREAM_CREATION_ERROR
  \/ H3Cancel.normalize n = H3Frame.H3_NO_ERROR.
Proof.
  unfold abort_read_code_ok. intros H. apply orb_true_iff in H as [H|H].
  - left. apply Nat.eqb_eq in H. subst. apply H3Cancel.normalize_known.
  - right. apply reserved_code_reads_as_no_error, H.
Qed.

Theorem reserved_reset_code_reads_as_no_error n :
  reserved_reset_code_ok n = true -> H3Cancel.normalize n = H3Frame.H3_NO_ERROR.
Proof.
  unfold reserved_reset_code_ok. intros H. apply orb_true_iff in H as [H|H].
  - apply Nat.eqb_eq in H. subst. apply H3Cancel.normalize_known.
  - apply reserved_code_reads_as_no_error, H.
Qed.

Example grease_abort_ok : abort_read_code_ok (H3Send.grease 2) = true.
Proof. reflexivity. Qed.
