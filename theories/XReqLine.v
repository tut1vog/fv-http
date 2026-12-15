(** * The request-line deviations, given a semantics

    [Downgrade.LeadDev] and [Downgrade.ReqLineDev] name what an
    implementation accepts before and in the request line beyond the RFC
    (Tomcat gap G6, [docs/modeling-gaps.md] item 14); [Schema] lists the
    entries each implementation uses and witnesses them with that
    implementation's own model.  This file says what each entry means, as
    a relation on bytes next to [Spec.Head] and [Spec.Req]:

    - [SkipBareCr]: a CR before the request line is skipped, as nginx,
      Tomcat, Envoy and Node.js do with "\r\r\nGET ..." ([XL_cr]);
    - [TargetExtraBytes]: the target may hold any visible ASCII byte, not
      only those of request-target ([xtarget]);
    - [MinorDigits]: the minor version may have more than one digit
      ([xversion]);
    - [AsteriskAnyMethod]: asterisk-form with any method ([xtarget_ok]);
    - [Http09]: "method SP target" with no version is a whole HTTP/0.9
      request: no field section, no content, and the connection closes
      ([XR_09]).  Node.js's reading, which goes on to a field section
      (its deviation D7), is a different choice and is not this entry.

    With no entry selected [XReq] is [Spec.Req] ([xreq_rfc_iff]), and
    each entry has a witness: an input [XReq] or [XHead] accepts with
    that entry and no RFC profile accepts.

    The deviated request line uses single SP separators: the combination
    with [lenient_request_line] is not modelled. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Downgrade.
From FvHttp Require NgxReqLine Mono.
Import ListNotations.

Record RLDev := mkRLDev {
  lead_devs : list LeadDev;
  rl_devs : list ReqLineDev
}.

Definition rfc_rldev : RLDev := mkRLDev [] [].

(** A visible ASCII byte: 0x21 to 0x7E. *)
Definition vis_byte (b : byte) : bool := (33 <=? bnat b) && (bnat b <=? 126).

Definition xtarget (dv : RLDev) (t : bytes) : Prop :=
  matches request_target t
  \/ (In TargetExtraBytes (rl_devs dv) /\ t <> [] /\ forallb vis_byte t = true).

Definition http_slash : bytes := [x48; x54; x54; x50; x2f].

Definition xversion (dv : RLDev) (v : bytes) (ver : nat * nat) : Prop :=
  (matches HTTP_version v /\ ver = version_of v)
  \/ (In MinorDigits (rl_devs dv) /\
      exists d ds, v = http_slash ++ d :: x2e :: ds /\ is_digit_s d = true /\
        ds <> [] /\ forallb is_digit_s ds = true /\ ver = (bnat d - 48, decimal_value ds)).

Inductive XReqLine (dv : RLDev) (p : Profile) : bytes -> reqline -> Prop :=
| XRL_rfc c rl : ReqLine p c rl -> XReqLine dv p c rl
| XRL_dev m t v ver :
    matches method_r m -> xtarget dv t -> xversion dv v ver ->
    XReqLine dv p (m ++ SP :: t ++ SP :: v) (m, t, ver).

(** What comes before the request line. *)
Inductive XLead (dv : RLDev) (p : Profile) : bytes -> bytes -> Prop :=
| XL_none x : XLead dv p x x
| XL_empty x x1 x2 :
    skip_leading_empty p = true -> pline p PStart x = LOk [] x1 ->
    XLead dv p x1 x2 -> XLead dv p x x2
| XL_cr x1 x2 :
    In SkipBareCr (lead_devs dv) -> XLead dv p x1 x2 -> XLead dv p (CR :: x1) x2.

Definition XHead (dv : RLDev) (p : Profile) (x : bytes) (rl : reqline) (fs : list field) (x' : bytes) : Prop :=
  exists x0 c x1, XLead dv p x x0 /\ pline p PStart x0 = LOk c x1 /\
    XReqLine dv p c rl /\ Fields p PFields None true x1 fs x'.

Definition xtarget_ok (dv : RLDev) (p : Profile) (m t : bytes) : Prop :=
  target_ok p m t = true
  \/ (In AsteriskAnyMethod (rl_devs dv) /\ t = [x2a])
  \/ (In TargetExtraBytes (rl_devs dv) /\ bytes_eqb m s_CONNECT = false /\
      matchb request_target t = false).

Inductive XReq (dv : RLDev) (p : Profile) : bytes -> request -> bytes -> bool -> Prop :=
| XR_intro x m t maj minor fs x1 body tr x' forced close :
    XHead dv p x (m, t, (maj, minor)) fs x1 ->
    maj = 1 ->
    xtarget_ok dv p m t ->
    host_ok minor fs = true ->
    conn_noctl fs = true ->
    ReqBody p m minor fs x1 body tr x' forced ->
    (close = false -> forced = false /\ persistent minor fs = true) ->
    XReq dv p x (mkRequest m t (maj, minor) fs body tr) x' close
| XR_09 x x0 m t x1 :
    In Http09 (rl_devs dv) ->
    XLead dv p x x0 -> pline p PStart x0 = LOk (m ++ SP :: t) x1 ->
    matches method_r m -> xtarget dv t -> xtarget_ok dv p m t ->
    XReq dv p x (mkRequest m t (0, 9) [] [] []) x1 true.

(** ** No entry selected: exactly the RFC *)

Lemma xreqline_rfc_iff p c rl : XReqLine rfc_rldev p c rl <-> ReqLine p c rl.
Proof.
  split; [|apply XRL_rfc].
  intros [c0 rl0 H|m t v ver Hm [Ht|[[] _]] [[Hv ->]|[[] _]]]; [exact H|].
  apply RL_strict; assumption.
Qed.

Lemma xhead_rfc_iff p x rl fs x' : XHead rfc_rldev p x rl fs x' <-> Head p x rl fs x'.
Proof.
  split.
  - intros (x0 & c & x1 & HL & E & Hr & Hf). apply xreqline_rfc_iff in Hr.
    induction HL as [x|x x1' x2 Hs E' _ IH|x1' x2 [] _].
    + eapply H_start; eassumption.
    + eapply H_skip_empty; [exact Hs|exact E'|exact (IH E)].
  - induction 1 as [x x1 rl fs x' Hs E _ (x0 & c & x2 & HL & E' & Hr & Hf)|x c x1 rl fs x' E Hr Hf].
    + exists x0, c, x2. split; [|split; [exact E'|split; assumption]].
      eapply XL_empty; eassumption.
    + exists x, c, x1. split; [apply XL_none|split; [exact E|split; [apply XRL_rfc; exact Hr|exact Hf]]].
Qed.

Lemma xtarget_ok_rfc p m t : xtarget_ok rfc_rldev p m t <-> target_ok p m t = true.
Proof. split; [intros [H|[[[] _]|[[] _]]]; exact H|intros H; left; exact H]. Qed.

Theorem xreq_rfc_iff p x r x' close : XReq rfc_rldev p x r x' close <-> Req p x r x' close.
Proof.
  split.
  - intros [x0 m t maj minor fs x1 body tr x0' forced c Hh Hm Ht Hho Hco Hb Hc|_ _ _ _ _ [] _ _ _ _ _ _].
    apply xhead_rfc_iff in Hh. apply xtarget_ok_rfc in Ht.
    eapply R_intro; eassumption.
  - intros [x0 m t maj minor fs x1 body tr x0' forced c Hh Hm Ht Hho Hco Hb Hc].
    apply xhead_rfc_iff in Hh. apply xtarget_ok_rfc in Ht.
    eapply XR_intro; eassumption.
Qed.

(** ** Witnesses: each entry accepts an input no RFC profile does *)

Ltac mtch := apply matchb_spec; vm_compute; reflexivity.

(** "GET /a#b HTTP/1.1" ([NgxReqLine.w_frag]). *)
Theorem xrl_target_extra :
  XReqLine (mkRLDev [] [TargetExtraBytes]) strict NgxReqLine.w_frag
    (NgxReqLine.get_bytes, [x2f; x61; x23; x62], (1, 1))
  /\ forall p rl, ~ ReqLine p NgxReqLine.w_frag rl.
Proof.
  split; [|exact (proj2 NgxReqLine.ngx_target_bytes_needed)].
  change NgxReqLine.w_frag with
    (NgxReqLine.get_bytes ++ SP :: [x2f; x61; x23; x62] ++ SP :: [x48; x54; x54; x50; x2f; x31; x2e; x31]).
  apply XRL_dev; [mtch| |].
  - right. split; [left; reflexivity|split; [discriminate|reflexivity]].
  - left. split; [mtch|reflexivity].
Qed.

(** "GET / HTTP/1.10" ([NgxReqLine.w_ver]). *)
Theorem xrl_minor_digits :
  XReqLine (mkRLDev [] [MinorDigits]) strict NgxReqLine.w_ver
    (NgxReqLine.get_bytes, [x2f], (1, 10))
  /\ forall p rl, ~ ReqLine p NgxReqLine.w_ver rl.
Proof.
  split; [|exact (proj2 NgxReqLine.ngx_version_digits_needed)].
  change NgxReqLine.w_ver with
    (NgxReqLine.get_bytes ++ SP :: [x2f] ++ SP :: (http_slash ++ x31 :: x2e :: [x31; x30])).
  apply XRL_dev; [mtch|left; mtch|].
  right. split; [left; reflexivity|].
  exists x31, [x31; x30]. repeat split; [discriminate].
Qed.

(** "FOO * HTTP/1.1": asterisk-form is for OPTIONS only. *)
Definition foo_bytes : bytes := [x46; x4f; x4f].

Theorem xrl_asterisk_any :
  xtarget_ok (mkRLDev [] [AsteriskAnyMethod]) strict foo_bytes [x2a]
  /\ forall p, target_ok p foo_bytes [x2a] = false.
Proof.
  split; [right; left; split; [left; reflexivity|reflexivity]|].
  intros p. unfold target_ok. vm_compute. reflexivity.
Qed.

Lemma no_head_lenient x : (forall rl fs x', ~ Head lenient x rl fs x') ->
  forall p rl fs x', ~ Head p x rl fs x'.
Proof.
  intros H p rl fs x' Hh. apply (H rl fs x').
  exact (Mono.Head_mono p lenient (Mono.profile_le_lenient p) _ _ _ _ Hh).
Qed.

(** "GET /" CRLF: an HTTP/0.9 simple request. *)
Definition w_09 : bytes := NgxReqLine.w_09 ++ [CR; LF].

Theorem xreq_http09 :
  XReq (mkRLDev [] [Http09]) strict w_09 (mkRequest NgxReqLine.get_bytes [x2f] (0, 9) [] [] []) [] true
  /\ forall p r x' c, ~ Req p w_09 r x' c.
Proof.
  split.
  - apply (XR_09 _ _ w_09 w_09 NgxReqLine.get_bytes [x2f] []).
    + left; reflexivity.
    + apply XL_none.
    + vm_compute. reflexivity.
    + mtch.
    + left. mtch.
    + left. vm_compute. reflexivity.
  - intros p r x' c Hr. inversion Hr; subst.
    match goal with Hh : Head _ _ _ _ _ |- _ => revert Hh end. apply no_head_lenient. intros rl fs' x'' H.
    inversion H as [y0 y1 rl0 fs0 y0' _ E _ | y0 c' y1 rl0 fs0 y0' E Hrl _]; subst.
    + vm_compute in E. discriminate E.
    + vm_compute in E. injection E as <- _. revert Hrl. apply NgxReqLine.no_reqline. vm_compute. reflexivity.
Qed.

(** "\r\r\nGET / HTTP/1.1\r\n\r\n" ([NgxReqLine.w_lead]): the RFC skips
    empty lines only. *)
Theorem xhead_skip_bare_cr :
  XHead (mkRLDev [SkipBareCr] []) lenient NgxReqLine.w_lead (NgxReqLine.get_bytes, [x2f], (1, 1)) [] []
  /\ forall p rl fs x', ~ Head p NgxReqLine.w_lead rl fs x'.
Proof.
  split; [|exact (proj2 NgxReqLine.ngx_leading_crlf_needed)].
  exists ([x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] ++ [CR; LF; CR; LF]),
         [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31], [CR; LF].
  split; [|split; [vm_compute; reflexivity|split]].
  - apply XL_cr; [left; reflexivity|]. eapply XL_empty; [reflexivity|vm_compute; reflexivity|apply XL_none].
  - apply XRL_rfc.
    change [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] with
      (NgxReqLine.get_bytes ++ SP :: [x2f] ++ SP :: [x48; x54; x54; x50; x2f; x31; x2e; x31]).
    apply RL_strict; mtch.
  - eapply F_end; vm_compute; reflexivity.
Qed.
