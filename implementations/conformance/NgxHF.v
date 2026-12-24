(** * IV181-IV188: one request that nginx accepted, as an HF request

    A layer of its own: it reads nginx's semantics
    ([FvNgxBridge.IVNgxSemObs]: bytes, [r->http_version], header lines as
    stored, body data) and HF's ([Spec.Req], [HFMessage.request_msg]) and
    relates them.  Neither side knows of the other.

    - [ngx_request], [ngx_reads] (IV183): the map.  It takes what nginx
      stored, byte for byte, and looks up nothing in HF: not the reading
      [q], not a parse of the input;
    - [enc_dec] (IV182): on the octets of an accepted request the change
      of representation loses nothing;
    - [control_same] (IV185), [fields_same] (IV186), [body_same] (IV187):
      HF reads [q] and nginx accepts, so the parts correspond;
    - [message_same] (IV188): the abstract message of RFC 9110 §6;
    - [plain_same]: in the first subdomain, the same HF request;
    - [client_means]: what a client means by the octets it sent is what
      nginx's request means, and nginx goes on at the octet after it.

    The direction is: HF reads a request from the octets, nginx accepts
    them, so the two are one request.  That HF reads whatever nginx
    accepts is another statement, and false without more premises:
    [NgxHFWitness.accepts_more].  That is a difference in what the two
    cover; it does not say that the RFCs forbid it.  The target URI is the
    one [target_of] gives for what nginx stored, not the resource nginx
    selects.  No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Deviation H1Ser NgxHeaders HFUri SenderRules HFTargetUri HFRouted HFField HFMessage HFTurn HFExact.
From FvHttp Require NgxReq NgxFull NgxPolicy.
From NginxFV Require SpecChunked SpecBodyCaller.
From FvNgxBridge Require ReqLineStep ImplDecide IVNgxTarget IVNgxSemCall IVNgxSemObs IVNgxState.
Import ListNotations.

Module SO := FvNgxBridge.IVNgxSemObs.
Module SC := FvNgxBridge.IVNgxSemCall.
Module D := FvNgxBridge.ImplDecide.
Module Q := FvNgxBridge.IVNgxReqState.

Abbreviation enc := ReqLineStep.zs (only parsing).   (* octets as C reads them *)
Abbreviation dec := D.bs (only parsing).             (* and back *)

(** ** The map (IV182, IV183) *)

(** The request that nginx holds, in HF's record.  The header values are
    the stored bytes. *)
Definition ngx_request (r : SO.obs) (body : list Z) : request :=
  let l := SO.ob_line r in
  mkRequest (dec (SO.lo_method l)) (dec (SO.lo_target l)) (D.vdec (SO.lo_version l)) (map D.bpair (SO.ob_fields r)) (dec body) [].

(** RFC 9110 §5.5: white space at the ends of a field line's content is
    not in the value. *)
Definition trimmed (f : field) : field := (fst f, trim (snd f)).
Definition ows_free (q : request) : request :=
  mkRequest (req_method q) (req_target q) (req_version q) (map trimmed (req_fields q)) (req_body q) (req_trailers q).
Definition ngx_reads (r : SO.obs) (body : list Z) : request := ows_free (ngx_request r body).

(** That is HF's own reading of a line's content ([HFField.Takes]), where
    the content has no octet that HF lets a reader change or refuse. *)
Theorem ows_free_takes q f v : In f (req_fields q) -> (forall b, In b (snd f) -> is_bad b = false /\ is_ctl b = false) ->
  Takes (snd f) (Some v) -> In (fst f, v) (req_fields (ows_free q)).
Proof.
  intros I L T. apply (takes_legal _ _ L) in T. injection T as ->. exact (in_map trimmed _ _ I).
Qed.

(** ** One request (IV185-IV187) *)

(** The fields that nginx keeps in its default configuration
    ([ignore_invalid_headers on], [underscores_in_headers off]): a name of
    letters, digits and "-". *)
Definition kept_name (n : bytes) : bool := forallb alnum_dash n.
Definition kept (fs : list field) : list field := filter (fun f => kept_name (fst f)) fs.

(** The readers of HF that the theorems are about: the profiles that make
    none of these eight choices.  The proofs need that; what holds for the
    other profiles is open.  [strict] is one of them ([strict_reader]). *)
Definition Reader (p : Profile) : Prop :=
  unfold_obs_fold p PFields = false /\ consume_ws_lines p = false /\ bare_cr p PFields = false /\
  nul_sp p PFields = false /\ ws_colon p = false /\ bare_lf p PTrailer = false /\
  bare_cr_chunk p = false /\ bare_cr_trailer p = false.
Lemma strict_reader : Reader strict. Proof. repeat split. Qed.

Lemma kept_values n fs : kept_name n = true -> field_values n (kept fs) = field_values n fs.
Proof. exact (NgxReq.fv_nview n fs). Qed.

(** The request that HF reads and the one that nginx holds. *)
Record Corresponds (q a : request) : Prop := mkCorr {
  co_method : req_method a = req_method q;
  co_target : req_target a = req_target q;
  co_version : req_version a = req_version q;
  co_fields : req_fields a = kept (req_fields q);     (* names, values, order *)
  co_body : req_body a = req_body q;
  co_trailers : req_trailers a = []                   (* nginx reads and drops them *)
}.

Section Ngx.
  (** nginx's calls, by their contracts; the default configuration. *)
  Variables (on : SC.S.guard -> bool) (Srv : Q.srvR) (V : list Z -> bool -> Prop) (Call : SC.S.CallR) (Disp : SC.S.DispR)
    (PCall : SC.P.prh_in -> SC.P.prh_out -> Prop) (TgtR : list Z -> list Z -> Prop) (KR : SC.K.ka_in -> Z -> Prop).
  Hypothesis CS : SC.Calls on V Call Disp PCall TgtR KR.

  (** nginx accepts a request at the head of the octets [x]: from any
      split into reads, it stores [r] and [body] and leaves [rest]. *)
  Definition Accepts (x : bytes) (r : SO.obs) (body rest : list Z) : Prop :=
    SO.WRun Q.conf_default Srv V Call Disp PCall TgtR KR (enc x) (SO.RsAcc r body rest).

  (** Fewer octets than nginx's largest chunk size, about 2^63. *)
  Definition Short (x : bytes) : Prop := (Z.of_nat (length x) <= SpecChunked.MAXOFF - 9)%Z.

  Lemma enc_ok x : SpecChunked.bytes_ok (enc x).
  Proof. apply Forall_forall. intros z I. apply in_map_iff in I as (b & <- & _). destruct b; vm_compute; split; congruence. Qed.
  Lemma enc_len x : SpecBodyCaller.blen (enc x) = Z.of_nat (length x).
  Proof. unfold SpecBodyCaller.blen, ReqLineStep.zs. now rewrite length_map. Qed.

  (** Every stored part is the image of the octets it is mapped to. *)
  Record Exact (r : SO.obs) (body rest : list Z) : Prop := mkExact {
    ex_method : enc (dec (SO.lo_method (SO.ob_line r))) = SO.lo_method (SO.ob_line r);
    ex_target : enc (dec (SO.lo_target (SO.ob_line r))) = SO.lo_target (SO.ob_line r);
    ex_fields : map (fun f => (enc (fst f), enc (snd f))) (map D.bpair (SO.ob_fields r)) = SO.ob_fields r;
    ex_body : enc (dec body) = body;
    ex_rest : enc (dec rest) = rest
  }.

  (** In proofs only: the reference reader of [NgxReq] on the same octets. *)
  Lemma read_by_model x r body rest : Short x -> Accepts x r body rest ->
    exists m t v fs b y c, NgxReq.ngx_req D.lim x = NgxReq.NAccept m t v fs b y c /\
      SO.lo_method (SO.ob_line r) = enc m /\ SO.lo_target (SO.ob_line r) = enc t /\ D.vdec (SO.lo_version (SO.ob_line r)) = v /\
      SO.ob_fields r = map (fun f => (enc (fst f), enc (snd f))) fs /\ body = enc b /\ rest = enc y.
  Proof.
    intros Sh A. set (e := fun _ _ : bytes => false).
    assert (Ln : (SpecBodyCaller.blen (enc x) <= SpecChunked.MAXOFF - 9)%Z) by (rewrite enc_len; exact Sh).
    pose proof (proj2 (IVNgxState.wire_idec on Srv V Call Disp PCall TgtR KR e (enc x) r body rest CS (enc_ok x) Ln A)) as E. cbv zeta in E.
    pose proof (D.c_req_refines e x) as R. rewrite <- E in R. rewrite D.c_req_enc in E. unfold NgxPolicy.ngx_full_mr_close in E, R.
    destruct (NgxReq.ngx_req D.lim x) as [m t v fs b y c| |]; try discriminate E.
    cbn [D.cenc] in E. injection E as E1 E2 E3 E4 E5 E6. cbn [D.aout] in R. injection R as _ _ R3 _ _ _.
    exists m, t, v, fs, b, y, c. repeat (split; [first [reflexivity|assumption]|]). assumption.
  Qed.

  (** IV182. *)
  Theorem enc_dec x r body rest : Short x -> Accepts x r body rest -> Exact r body rest.
  Proof.
    intros Sh A. destruct (read_by_model x r body rest Sh A) as (m & t & v & fs & b & y & c & _ & E1 & E2 & _ & E4 & -> & ->).
    constructor; rewrite ?E1, ?E2, ?E4, ?D.bpair_zs, ?D.bs_zs; reflexivity.
  Qed.

  (** IV185-IV187: HF reads [q] and stops at [y]; nginx accepts.  Then
      nginx holds [q], but for the fields and trailers that it drops, and
      stops at [y]. *)
  Theorem request_same p x r body rest q y c : Reader p -> Short x ->
    Req p x q y c -> Accepts x r body rest -> Corresponds q (ngx_reads r body) /\ rest = enc y.
  Proof.
    intros P Sh H A. destruct (read_by_model x r body rest Sh A) as (m & t & v & fs & b & y' & c' & N & E1 & E2 & E3 & E4 & -> & ->).
    destruct (NgxFull.ngx_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ P N H) as (H1 & H2 & H3 & -> & H5 & H6).
    split; [|reflexivity]. unfold ngx_reads, ows_free, ngx_request. constructor; cbn [req_method req_target req_version req_fields req_body req_trailers];
      rewrite ?E1, ?E2, ?E3, ?E4, ?D.bpair_zs, ?D.bs_zs; auto.
  Qed.

  Section Parts.
    Variables (p : Profile) (x : bytes) (r : SO.obs) (body rest : list Z) (q : request) (y : bytes) (c : bool).
    Hypotheses (P : Reader p) (Sh : Short x) (H : Req p x q y c) (A : Accepts x r body rest).

    (** RFC 9112 §3. *)
    Theorem control_same : dec (SO.lo_method (SO.ob_line r)) = req_method q /\ dec (SO.lo_target (SO.ob_line r)) = req_target q /\
      D.vdec (SO.lo_version (SO.ob_line r)) = req_version q.
    Proof. destruct (request_same p x r body rest q y c P Sh H A) as [[E1 E2 E3 _ _ _] _]. exact (conj E1 (conj E2 E3)). Qed.

    (** RFC 9110 §5.1 to §5.5: the kept lines, in order, and per name. *)
    Theorem fields_same : map trimmed (map D.bpair (SO.ob_fields r)) = kept (req_fields q) /\
      forall n, kept_name n = true -> field_values n (map trimmed (map D.bpair (SO.ob_fields r))) = field_values n (req_fields q).
    Proof.
      destruct (request_same p x r body rest q y c P Sh H A) as [[_ _ _ E _ _] _]. cbn [ngx_reads ows_free ngx_request req_fields] in E.
      split; [exact E|]. intros n K. rewrite E. exact (kept_values n _ K).
    Qed.

    (** RFC 9112 §6: the content, and where the next message starts. *)
    Theorem body_same : dec body = req_body q /\ dec rest = y.
    Proof. destruct (request_same p x r body rest q y c P Sh H A) as [[_ _ _ _ E _] ->]. split; [exact E|apply D.bs_zs]. Qed.
  End Parts.

  (** ** The message (IV188) *)

  Lemma low_kept n : kept_name (lower n) = kept_name n.
  Proof.
    unfold kept_name, lower. induction n as [|b n IH]; [reflexivity|]. cbn [map forallb]. rewrite IH. f_equal. destruct b; reflexivity.
  Qed.
  Lemma dropped_none n fs : kept_name n = false -> field_values n (kept fs) = [].
  Proof.
    intros K. unfold field_values, kept, kept_name. induction fs as [|[m v] fs IH]; [reflexivity|]. cbn [filter fst] in *. destruct (forallb alnum_dash m) eqn:F; [|exact IH].
    cbn [filter fst]. destruct (bytes_eqb (lower m) n) eqn:E; [|exact IH]. apply bytes_eqb_eq in E. subst n. rewrite low_kept in K. unfold kept_name in K. congruence.
  Qed.

  (** The same message, but for what nginx drops: the fields of a name
      with an octet other than a letter, a digit or "-", and the
      trailers. *)
  Record SameMessage (a b : message) : Prop := mkSame {
    sm_control : ms_control b = ms_control a;
    sm_version : ms_version b = ms_version a;
    sm_content : ms_content b = ms_content a;
    sm_headers : forall n, kept_name n = true -> field_values n (ms_headers b) = field_values n (ms_headers a);
    sm_dropped : forall n, kept_name n = false -> field_values n (ms_headers b) = [];
    sm_trailers : ms_trailers b = []
  }.

  Lemma corresponds_msg cx q a : Corresponds q a -> forall mq, request_msg cx q = Some mq -> exists ma, request_msg cx a = Some ma /\ SameMessage mq ma.
  Proof.
    intros [E1 E2 E3 E4 E5 E6] mq. unfold request_msg.
    assert (T : target_of cx a = target_of cx q).
    { unfold target_of, host_field. rewrite E1, E2, E4. rewrite (kept_values s_host (req_fields q) eq_refl). reflexivity. }
    rewrite T. destruct (target_of cx q) as [u|]; cbn [option_map]; [|discriminate]. intros E. injection E as <-. eexists. split; [reflexivity|].
    constructor; cbn [ms_control ms_version ms_headers ms_content ms_trailers]; try congruence.
    - intros n K. rewrite E4. exact (kept_values n _ K).
    - intros n K. rewrite E4. exact (dropped_none n _ K).
  Qed.

  Theorem message_same p x r body rest q y c cx mq : Reader p -> Short x ->
    Req p x q y c -> Accepts x r body rest -> request_msg cx q = Some mq ->
    exists ma, request_msg cx (ngx_reads r body) = Some ma /\ SameMessage mq ma /\ rest = enc y.
  Proof.
    intros P Sh H A M. destruct (request_same p x r body rest q y c P Sh H A) as [C ->].
    destruct (corresponds_msg cx q _ C mq M) as (ma & E & S). exists ma. auto.
  Qed.

  (** ** The first subdomain *)

  (** No trailers, and names of letters, digits and "-". *)
  Definition Plain (q : request) : Prop := req_trailers q = [] /\ forallb (fun f => kept_name (fst f)) (req_fields q) = true.
  Lemma plain_kept fs : forallb (fun f => kept_name (fst f)) fs = true -> kept fs = fs.
  Proof.
    unfold kept, kept_name. induction fs as [|[n v] fs IH]; [reflexivity|]. cbn [forallb filter fst] in *. intros H. apply andb_true_iff in H as [-> H]. now rewrite (IH H).
  Qed.
  Lemma corresponds_plain q a : Corresponds q a -> Plain q -> a = q.
  Proof.
    intros [E1 E2 E3 E4 E5 E6] [T N]. rewrite (plain_kept _ N) in E4. destruct q, a. cbn in *. congruence.
  Qed.

  (** There, nginx holds the request that HF reads: one HF request, so
      one message for every server context. *)
  Theorem plain_same p x r body rest q y c : Reader p -> Short x -> Plain q ->
    Req p x q y c -> Accepts x r body rest -> ngx_reads r body = q /\ (forall cx, request_msg cx (ngx_reads r body) = request_msg cx q) /\ rest = enc y.
  Proof.
    intros P Sh Pl H A. destruct (request_same p x r body rest q y c P Sh H A) as [C ->]. rewrite (corresponds_plain _ _ C Pl). auto.
  Qed.

  (** IV181: HTTP/1.1, GET or POST, origin-form, no content or a content
      of a given length, no upgrade. *)
  Definition m_GET : bytes := [x47; x45; x54].
  Definition m_POST : bytes := [x50; x4f; x53; x54].
  Record First (q : request) : Prop := mkFirst {
    fi_version : req_version q = (1, 1);
    fi_method : req_method q = m_GET \/ req_method q = m_POST;
    fi_origin : matches origin_form (req_target q);
    fi_te : field_values s_transfer_encoding (req_fields q) = [];
    fi_upgrade : field_values s_upgrade (req_fields q) = [];
    fi_plain : Plain q
  }.
  Theorem first_same x r body rest q y c : Short x -> First q -> Req strict x q y c -> Accepts x r body rest ->
    ngx_reads r body = q /\ (forall cx, request_msg cx (ngx_reads r body) = request_msg cx q) /\ rest = enc y.
  Proof.
    intros Sh F H A. exact (plain_same strict x r body rest q y c strict_reader Sh (fi_plain _ F) H A).
  Qed.

  (** ** From the client *)

  Theorem client_means w u q cx y r body rest : Sends ToOrigin w u q -> ser_ok q = true -> SchemeOf cx u -> Plain q ->
    Short (ser q ++ y) -> Accepts (ser q ++ y) r body rest ->
    ngx_reads r body = q /\ rest = enc y /\ exists a, request_msg cx (ngx_reads r body) = Some a /\ Means (meant_msg w u q) a.
  Proof.
    intros S O C Pl Sh A. destruct (plain_same strict _ r body rest q y _ strict_reader Sh Pl (ser_roundtrip q y O) A) as (E & _ & R).
    split; [exact E|]. split; [exact R|]. rewrite E. exact (read_means _ _ _ _ _ S (fun _ => C)).
  Qed.
End Ngx.
