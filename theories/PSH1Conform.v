(** * PS-II-A on fv-http: specification, model and implementation for the
      PS-I framing guarantee, and the Expect/100-continue obligations

    Protocol Security branch, phase PS-II-A ([docs/ps-v2.md]).  The
    generic vocabulary is [PSConform]; this file puts fv-http's own
    definitions in each place.  No existing definition is changed.

    The three behaviour sets of PS13, for a request reader:

    - S, specification-allowed: [RfcReader] -- every outcome is one the
      RFC relation [Spec.Allowed] admits.  [Allowed] is fv-http's
      formalization of RFC 9112/9110; that it says what the RFC text says
      is the specification-adequacy assumption (concept level,
      [docs/validation.md]), not a theorem.
    - M, model-expressed: the profile readers [h1 p].
    - I, implementation: a function model ([ReqFwd.be_ngx], [be_hap]),
      seen through the view (method, target, body, remainder).

    Results:

    - PS15 [rfc_reader_covered]: an RFC-conformant reader is [Covered].
      [lenient_not_rfc_reader]: [Covered] is strictly weaker (it says
      nothing about rejection, waiting or the close flag, and admits the
      response-only choice [ws_colon]).
    - PS16 [h1_intrinsic_framing]: the PS-I guarantee holds for *every*
      pair of RFC-conformant readers, not only for profiles.  It is proved
      through [PSConform.down_transfer2] (S inside the downward closure of
      M, the property antitone).  "RFC-conformant" here means conformant
      to [Allowed]: this is an intrinsic framing property relative to
      [Allowed].  Attributing it to RFC MUST-level conformance needs a
      further coverage proof or an explicit sufficiency assumption
      ([PSH1Adequacy.must_framing_if_bridge]).
    - PS14 on fv-http: [profiles_in_rfc] (M_req ⊆ S, the profiles without
      [ws_colon]) and [rfc_reject_breaks_model_property]: a property every
      profile has fails for an RFC-conformant reader.  Properties of the
      reject or wait branch do not move from M to S.
    - PS18 [acceptbound_below], [below_acceptbound]: for a back end,
      [Below] a profile is [ImplContract.AcceptBound] plus
      [ImplContract.BoundaryAgree].  [ngx_not_covered], [hap_not_covered]:
      the nginx and HAProxy models are below no profile (their
      [AcceptBound] is refuted, [BlindCompare]); [ngx_not_accept_conform]:
      nginx's model is not accept-conformant to [Allowed].  So the
      implementation evidence fv-http has for them is co-acceptance
      agreement ([ImplContract.ngx_boundary_agree]), which by
      [PSConform.coagree_not_transitive] does not compose.
    - PS12, PS17, PS19 on Expect: a three-entry obligation table taken
      from [docs/rfc-requirements.md] (#82 RFC 9110 §7.5 SHOULD, #100
      RFC 9112 §9.3 MUST, and the model's sender well-formedness).
      [expect_intrinsic_full]: at MUST+SHOULD conformance the back end
      reads a prefix of what the client sent in full, at every timing;
      [expect_not_intrinsic_must]: at MUST-only conformance it does not
      ([ExpectTiming.expect_abort_reuse_desyncs]);
      [expect_conditional_must]: at MUST-only it is conditional on the
      contract "the client keeps sending".  [ob82] is a strengthened
      model contract, not RFC 9110 §7.5 as stated: it drops the trigger
      and the exception ([PSH1Adequacy.ob82_strong]).  So [expect_level]
      separates the two readings of this table; it is not the RFC's
      MUST/SHOULD boundary.  [expect_sender_not_enough]:
      a conformant client alone is not enough either. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete Main
  Ambiguity Stream NgxReq ReqFwd ReqFwdDev BodyDev Expect ConnState ExpectTiming
  ImplContract BlindCompare.
From FvHttp Require Import CompSpec CompStream PSDefs PSH1 PSConform.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** S: RFC-conformant readers *)

Definition RfcReader (mr : mreader request byte) : Prop :=
  forall x,
    match mr x with
    | MAcc r rest c => Allowed x (OAccept r rest c)
    | MRej => exists s, Allowed x (OReject s)
    | MMore => Allowed x ONeedMore
    end.

(** M: the profile readers. *)
Definition ProfileReader (mr : mreader request byte) : Prop := exists p, mr = h1 p.

(** ** PS15: conformance implies coverage *)

Theorem rfc_reader_covered mr : RfcReader mr -> Covered mr.
Proof.
  intros H. exists lenient_req. intros x r rest c E.
  specialize (H x). rewrite E in H. cbn [Allowed] in H.
  destruct (spec_complete lenient_req _ _ _ _ H) as (r' & c' & E' & S).
  exists r', c'. split; [apply h1_acc; exact E'|exact S].
Qed.

(** The profiles that do not take the response-only choice are
    RFC-conformant readers ([Main.spec_sound]). *)
Theorem profiles_in_rfc p : ws_colon p = false -> RfcReader (h1 p).
Proof.
  intros Hw x. pose proof (spec_sound p x Hw) as A. unfold h1, spec_mr.
  destruct (spec p x) as [r rest c|s|]; [exact A|exists s; exact A|exact A].
Qed.

(** Coverage is strictly weaker: [lenient] removes whitespace before a
    field colon, which RFC 9112 §5.1 forbids for requests. *)
Definition x_wsc : bytes := req_of ["GET / HTTP/1.1"; "Host: a"; "X : b"] [].

Lemma lenient_req_rejects_wsc : spec lenient_req x_wsc = OReject 400.
Proof. vm_compute. reflexivity. Qed.

Lemma lenient_accepts_wsc :
  spec lenient x_wsc = OAccept (acc_req (spec lenient x_wsc)) [] false.
Proof. vm_compute. reflexivity. Qed.

Theorem lenient_not_rfc_reader : Covered (h1 lenient) /\ ~ RfcReader (h1 lenient).
Proof.
  split; [apply h1_covered|]. intros H. specialize (H x_wsc).
  unfold h1, spec_mr in H. rewrite lenient_accepts_wsc in H. cbn [Allowed] in H.
  destruct (spec_complete lenient_req _ _ _ _ H) as (r' & c' & E' & _).
  rewrite lenient_req_rejects_wsc in E'. discriminate E'.
Qed.

(** ** PS16: the PS-I guarantee is intrinsic to [Allowed] *)

Lemma coaccept_antitone : Antitone2 (@Below request byte req_sim) (CoAcceptUnique req_sim).
Proof.
  intros a b a' b' La Lb H x q1 r1 c1 q2 r2 c2 E1 E2.
  destruct (La _ _ _ _ E1) as (q1' & c1' & F1 & S1).
  destruct (Lb _ _ _ _ E2) as (q2' & c2' & F2 & S2).
  destruct (H _ _ _ _ _ _ _ F1 F2) as [S <-]. split; [|reflexivity].
  eapply req_sim_trans; [exact S1|]. eapply req_sim_trans; [exact S|]. apply req_sim_sym, S2.
Qed.

Lemma rfc_in_down : Incl RfcReader (Down (@Below request byte req_sim) ProfileReader).
Proof.
  intros mr H. destruct (rfc_reader_covered mr H) as (p & Hb). exists (h1 p).
  split; [exists p; reflexivity|exact Hb].
Qed.

Lemma profiles_coaccept : Sat2 ProfileReader (CoAcceptUnique req_sim).
Proof. intros a b (p & ->) (q & ->). apply h1_coaccept_unique. Qed.

Theorem h1_intrinsic_framing :
  Sat2 RfcReader (CoAcceptUnique req_sim) /\
  (forall mr1 mr2, RfcReader mr1 -> RfcReader mr2 ->
     forall fuel x, CompStream.comparable req_sim (mstream mr1 fuel x) (mstream mr2 fuel x)).
Proof.
  assert (U : Sat2 RfcReader (CoAcceptUnique req_sim))
    by exact (down_transfer2 _ _ _ _ coaccept_antitone rfc_in_down profiles_coaccept).
  split; [exact U|]. intros mr1 mr2 H1 H2.
  exact (coaccept_stream_comparable req_sim mr1 mr2 (U mr1 mr2 H1 H2)).
Qed.

(** ** PS14 on fv-http: what does not move from M to S *)

(** [Allowed] admits the limit statuses on any input. *)
Lemma allowed_431 x : Allowed x (OReject 431).
Proof. cbn [Allowed]. do 9 right. reflexivity. Qed.

Definition rd_limit : mreader request byte := fun _ => MRej.

Lemma rd_limit_rfc : RfcReader rd_limit.
Proof. intros x. exists 431. apply allowed_431. Qed.

Definition ProfileReqReader (mr : mreader request byte) : Prop :=
  exists p, ws_colon p = false /\ mr = h1 p.

(** Every profile reader accepts [x_get]; an RFC-conformant reader need
    not.  So M ⊆ S and M ⊨ φ, but S ⊭ φ, on fv-http's own definitions. *)
Theorem rfc_reject_breaks_model_property :
  Incl ProfileReqReader RfcReader /\
  Sat ProfileReqReader (fun mr => accepts mr x_get) /\
  ~ Sat RfcReader (fun mr => accepts mr x_get).
Proof.
  split; [intros mr (p & Hw & ->); apply profiles_in_rfc, Hw|split].
  - intros mr (p & _ & ->). apply h1_accepts_get.
  - intros H. destruct (H rd_limit rd_limit_rfc) as (r & rest & c & E). discriminate E.
Qed.

(** ** PS18: implementation models *)

(** For a back end, [Below] a profile in the view is exactly the two
    halves of [ImplContract.backend_contract]. *)
Theorem acceptbound_below be q :
  ImplContract.BoundaryAgree be q -> ImplContract.AcceptBound be q -> Below eq (be_mr be) (be_mr (be_spec q)).
Proof.
  intros Hb Ha x v r c E. unfold be_mr in E.
  destruct (be x) as [[[[m t] b] r0]|] eqn:Ex; [|discriminate].
  injection E as <- <- <-.
  unfold be_mr. rewrite (backend_contract be q Hb Ha x _ Ex).
  exists (m, t, b), false. split; reflexivity.
Qed.

Theorem below_acceptbound be q : Below eq (be_mr be) (be_mr (be_spec q)) -> ImplContract.AcceptBound be q.
Proof.
  intros H x m t b r Ex.
  assert (E : be_mr be x = MAcc (m, t, b) r false) by (unfold be_mr; rewrite Ex; reflexivity).
  destruct (H _ _ _ _ E) as (v & c & F & _). unfold be_mr, be_spec in F.
  destruct (spec q x) as [rq r' c'|s|] eqn:Es; try discriminate.
  apply spec_accept in Es. eauto.
Qed.

Definition CoveredB (be : backend) : Prop := exists q, Below eq (be_mr be) (be_mr (be_spec q)).

Theorem ngx_not_covered : ~ CoveredB (be_ngx lim0).
Proof. intros (q & H). exact (ngx_accept_bound_false q (below_acceptbound _ _ H)). Qed.

Theorem hap_not_covered : ~ CoveredB be_hap.
Proof. intros (q & H). exact (hap_accept_bound_false q (below_acceptbound _ _ H)). Qed.

(** What fv-http has for nginx instead: agreement whenever both accept,
    for every profile that makes the same choices on the points nginx
    fixes. *)
Theorem ngx_coagree lim q : ngx_agree_profile q -> CoAcceptUnique eq (be_mr (be_ngx lim)) (be_mr (be_spec q)).
Proof.
  intros Hq x v1 r1 c1 v2 r2 c2 E1 E2. unfold be_mr in E1, E2.
  destruct (be_ngx lim x) as [[[[m t] b] r]|] eqn:Ex; [|discriminate].
  unfold be_spec in E2. destruct (spec q x) as [rq r' c'|s|] eqn:Es; try discriminate.
  injection E1 as <- <- <-. injection E2 as <- <- <-.
  apply spec_accept in Es.
  destruct (ngx_boundary_agree lim q Hq x _ _ _ _ _ _ _ Ex Es) as (-> & -> & -> & ->).
  split; reflexivity.
Qed.

(** Accept-branch conformance of a back end to [Allowed], in the view. *)
Definition AcceptConformB (be : backend) : Prop :=
  forall x m t b r, be x = Some (m, t, b, r) ->
    exists rq c, Allowed x (OAccept rq r c) /\ req_method rq = m /\ req_target rq = t /\ req_body rq = b.

Theorem ngx_not_accept_conform : ~ AcceptConformB (be_ngx lim0).
Proof.
  intros H. apply (ngx_accept_bound_false lenient_req).
  intros x m t b r Ex. destruct (H _ _ _ _ _ Ex) as (rq & c & A & _). exists rq, r, c. exact A.
Qed.

(** ** PS12, PS17, PS19: Expect/100-continue, by role and strength

    A behaviour is the client's writes with an action each, and the
    server's action at each position. *)
Definition xbeh : Type := list (qwrite * cact) * (nat -> sact).

(** #82 (RFC 9110 §7.5, SHOULD): a client that receives a response while
    still sending the request continues sending it, unless it receives an
    explicit indication to the contrary.  In this model: every request is
    sent in full.  That is a strengthened model contract: the trigger
    (a response arrived during sending) and the exception are dropped,
    and [xbeh] cannot represent either ([PSH1Adequacy.r82_unrep],
    [PSH1Adequacy.ob82_strong]). *)
Definition ob82 : oblig xbeh :=
  mkOblig 82 RSender Should (fun b => Forall (fun wa => snd wa = CSend) (fst b)).

(** #100 (RFC 9112 §9.3, MUST): a server reads the entire request body or
    closes the connection after sending its response.  Here: it never
    skips the content and goes on reading. *)
Definition ob100 : oblig xbeh :=
  mkOblig 100 RRecipient Must (fun b => forall j, snd b j <> SFinalSkip).

(** The sender's message generation, as the model states it
    ([ReqFwdDev.qw_ok_ctl]); entry 0 marks it as a modelling predicate,
    not one requirement of the table. *)
Definition obgen : oblig xbeh :=
  mkOblig 0 RSender Must (fun b => Forall (fun wa => qw_ok_ctl (fst wa)) (fst b)).

Definition xobls : list (oblig xbeh) := [ob82; ob100; obgen].

(** The property: at every fuel, the back end reads a prefix of the
    requests the client sent in full. *)
Definition XSafe (q : Profile) (b : xbeh) : Prop :=
  forall fuel, exists k, k <= length (csent (fst b)) /\
    be_cstream (fun j => be_sact q (snd b j)) 0 fuel (cwire (fst b)) = map qw_view (firstn k (csent (fst b))).

Lemma conf_parts l b :
  SysConf l xobls b ->
  (binds l Should = true -> Forall (fun wa => snd wa = CSend) (fst b)) /\
  (forall j, snd b j <> SFinalSkip) /\ Forall (fun wa => qw_ok_ctl (fst wa)) (fst b).
Proof.
  intros H. apply sysconf_iff in H. unfold xobls in H.
  inversion H as [|? ? H82 H']. inversion H' as [|? ? H100 H'']. inversion H'' as [|? ? Hgen _].
  split; [exact H82|split; [apply H100; destruct l; reflexivity|apply Hgen; destruct l; reflexivity]].
Qed.

Lemma c_ok_of ws :
  Forall (fun wa => snd wa = CSend) ws -> Forall (fun wa => qw_ok_ctl (fst wa)) ws -> Forall c_ok ws.
Proof.
  intros H1 H2. induction ws as [|wa ws IH]; [constructor|].
  inversion H1; inversion H2; subst. constructor; [|apply IH; assumption].
  split; [assumption|]. destruct wa as [w a]. cbn in *. subst a. exact I.
Qed.

Theorem expect_intrinsic_full q : Intrinsic (SysConf LFull xobls) (XSafe q).
Proof.
  intros [ws sa] H fuel. destruct (conf_parts _ _ H) as (H82 & H100 & Hgen).
  apply (expect_timing_safe q sa fuel 0 ws H100).
  apply c_ok_of; [apply H82; reflexivity|exact Hgen].
Qed.

Theorem expect_conditional_must q :
  Conditional (SysConf LMust xobls) (ob_holds ob82) (XSafe q).
Proof.
  intros [ws sa] H H82 fuel. destruct (conf_parts _ _ H) as (_ & H100 & Hgen).
  apply (expect_timing_safe q sa fuel 0 ws H100). apply c_ok_of; assumption.
Qed.

(** The 0.CL witness: the client stops the POST's content after the head
    and sends [GET /evil] on the same connection; the server is
    conformant (it reads the content).  Only the SHOULD of #82 is broken. *)
Definition xb_abort : xbeh := ([(w_post body30, CAbortReuse head_len); (w_evil, CSend)], fun _ => S100Read).

Lemma xb_abort_must : SysConf LMust xobls xb_abort.
Proof.
  apply sysconf_iff. destruct w_ok as (Hev & Hpost & _).
  constructor; [intros Hb; discriminate Hb|].
  constructor; [intros _ j; discriminate|].
  constructor; [intros _; constructor; [exact Hpost|constructor; [exact Hev|constructor]]|constructor].
Qed.

Lemma xb_abort_unsafe : ~ XSafe strict xb_abort.
Proof.
  intros H. destruct (H 3) as (k & Hk & E). unfold xb_abort in Hk, E. cbn [fst snd] in Hk, E.
  rewrite be_cstream_const in E.
  destruct expect_abort_reuse_desyncs as [Hc Hs].
  rewrite (Hs S100Read ltac:(discriminate)) in E. rewrite Hc in Hk, E.
  destruct k as [|[|k]]; [discriminate E| |cbn in Hk; lia].
  vm_compute in E. discriminate E.
Qed.

Theorem expect_not_intrinsic_must : ~ Intrinsic (SysConf LMust xobls) (XSafe strict).
Proof. intros H. exact (xb_abort_unsafe (H _ xb_abort_must)). Qed.

(** And the level matters: the guarantee is intrinsic at MUST+SHOULD
    and not at MUST only, on this table.  Since [ob82] is strengthened,
    this separates the contract reading of the table from its MUST-only
    reading; it is not the RFC's MUST/SHOULD boundary
    ([PSH1Adequacy.expect_full_not_intrinsic_rfc82]). *)
Corollary expect_level :
  Intrinsic (SysConf LFull xobls) (XSafe strict) /\ ~ Intrinsic (SysConf LMust xobls) (XSafe strict).
Proof. split; [apply expect_intrinsic_full|exact expect_not_intrinsic_must]. Qed.

(** A conformant client alone is not enough: with every sender
    obligation met at MUST+SHOULD, a server that skips the content
    ([ExpectTiming.expect_skip_smuggles], the CL.0 shape) breaks the
    property.  The guarantee needs both roles. *)
Definition xb_skip : xbeh := ([(w_post (qw_bytes w_evil), CSend)], fun _ => SFinalSkip).

Theorem expect_sender_not_enough :
  Conforms LFull xobls RSender xb_skip /\ ~ XSafe strict xb_skip.
Proof.
  split.
  - destruct w_ok as (_ & _ & Hpe & _).
    constructor; [intros _ _; constructor; [reflexivity|constructor]|].
    constructor; [intros Hr; discriminate Hr|].
    constructor; [intros _ _; constructor; [exact Hpe|constructor]|constructor].
  - intros H. destruct (H 3) as (k & Hk & E). unfold xb_skip in Hk, E. cbn [fst snd] in Hk, E.
    rewrite be_cstream_const in E.
    destruct expect_skip_smuggles as (Hc & Hs & _).
    rewrite Hs in E. rewrite Hc in Hk, E.
    destruct k as [|[|k]]; [discriminate E| |cbn in Hk; lia].
    vm_compute in E. discriminate E.
Qed.

(** ** PS20: two small facts used in the re-evaluation of PS-I *)

(** Inside S, readers with different languages: [strict] and
    [lenient_req] (both RFC-conformant) differ on bare LF line ends. *)
Theorem rfc_accept_diff :
  RfcReader (h1 strict) /\ RfcReader (h1 lenient_req) /\ AcceptDiff (h1 strict) (h1 lenient_req) x_lf.
Proof.
  split; [apply profiles_in_rfc; reflexivity|split; [apply profiles_in_rfc; reflexivity|]].
  right. split.
  - intros (r & rest & c & E). vm_compute in E. discriminate E.
  - unfold h1, spec_mr. destruct (spec lenient_req x_lf) as [r rest c|s|] eqn:E;
      try (vm_compute in E; discriminate). exists r, rest, c. rewrite E. reflexivity.
Qed.

(** The CL.0 reader of PS-I is not RFC-conformant. *)
Corollary cl0_not_rfc : ~ RfcReader (xspec_mr cl0_all strict).
Proof. intros H. exact (cl0_reader_not_covered (rfc_reader_covered _ H)). Qed.
