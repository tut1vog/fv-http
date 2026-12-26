(** * HF-I-D, the proxy: what it forwards (HF32, HF33, HF34)

    [FwdReq lv px q q']: RFC 9110 §7.6, §7.7 and RFC 9112 §3.2 let the
    proxy [px], having read [q], forward it as [q'].  [FwdResp] is the
    same for one response, [FwdAll] for the responses to one request,
    interim ones included.

    They are relations: a proxy may keep or drop the credentials meant
    for it, shorten Via, block fields it is configured to block, and add
    control options of its own.  [relay_req] and [relay_resp] are one
    choice, built from [H1Ser.fwd], [RSer.rfwd] and [LastHop], and are
    shown to be allowed.

    One request, one proxy, no tunnel and no protocol switch: this proxy
    drops Upgrade.  Trailers are not forwarded (RFC 9110 §6.5.1 lets a
    recipient discard them). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Proxy LastHop Conditional Range Cache Origin Server ClientReq
  HFContext HFConditional HFProcessing HFStatus HFMethod HFResource HFVia.
From FvHttp Require HFTargetUri HFUri.
Import ListNotations.

(** ** The proxy, as its owner configures it *)
Record proxy := mkPx {
  px_name : bytes;               (* its received-by in Via, a pseudonym if the host is sensitive *)
  px_next : bytes -> bool;       (* for this target the next inbound server is another proxy *)
  px_self : bytes -> bool;       (* the authorities that are this proxy itself *)
  px_max : nat;                  (* the largest Max-Forwards it supports *)
  px_blocks : bytes -> bool;     (* fields it is configured to block or transform, §5.1 *)
  px_own : bytes -> bool;        (* connection options of its own *)
  px_gen : bytes -> list bytes;  (* the control fields it makes for its own next hop: their values *)
  px_org : bytes -> bytes -> bool;   (* Via members of one organization, their hosts replaced by pseudonyms *)
  px_transforms : bool;          (* it is a transforming proxy, §7.7 *)
  px_clock : option (nat * civil)   (* its year, for two-digit years, and the time of receipt *)
}.

(** ** Field names *)
Definition s_via_n : bytes := [x76; x69; x61].
Definition s_authorization : bytes := bytes_of [97;117;116;104;111;114;105;122;97;116;105;111;110].
Definition s_proxy_authorization : bytes :=
  bytes_of [112;114;111;120;121;45;97;117;116;104;111;114;105;122;97;116;105;111;110].
Definition s_auth_info : bytes :=
  bytes_of [97;117;116;104;101;110;116;105;99;97;116;105;111;110;45;105;110;102;111].
Definition s_proxy_auth_info : bytes :=
  bytes_of [112;114;111;120;121;45;97;117;116;104;101;110;116;105;99;97;116;105;111;110;45;105;110;102;111].

(** §7.6.1: known to need removal, listed in Connection or not. *)
Definition hop_known : list bytes := [s_keep_alive_n; s_proxy_connection; s_te_n; s_transfer_encoding; s_upgrade].

(** What the proxy writes anew or decides on by a rule of its own.
    Credentials for a proxy (§11.7.2) and challenges from one (§11.7.1,
    §11.7.3) concern one hop; it may consume or relay them. *)
Definition remade_req : list bytes := [s_connection; s_host; s_via_n; s_max_forwards; s_content_length; s_proxy_authorization].
Definition remade_resp : list bytes := [s_connection; s_via_n; s_content_length; s_date; s_proxy_auth; s_proxy_auth_info].

(** All other fields are for every recipient on the chain. *)
Definition EndToEnd (px : proxy) (remade opts : list bytes) (n : bytes) : Prop :=
  ~ In n opts /\ ~ In n hop_known /\ ~ In n remade /\ px_blocks px n = false.

(** Where the field [n] of the forwarded message comes from.  A field the
    received Connection names is removed; if one of that name is sent, it
    is the proxy's own, made from its configuration and not from what it
    received. Control fields must be announced in Connection (§7.6.1).
    Transfer-Encoding used for message framing is distinct from the TE
    control field. It is regenerated, but need not be an option. *)
Definition Own (px : proxy) (fs' : list field) (n : bytes) : Prop :=
  field_values n fs' = px_gen px n /\
  (In n (conn_options fs') \/ (n = s_transfer_encoding /\ px_own px n = true)).
Lemma own_enabled px fs n :
  (forall o, In o (conn_options fs) -> px_own px o = true) ->
  Own px fs n -> px_own px n = true.
Proof. intros P [_ [I|[_ E]]]; auto. Qed.
Definition Kept (fs fs' : list field) (n : bytes) : Prop :=
  field_values n fs' = field_values n fs /\ ~ In n (conn_options fs).

(** §7.6.1: Connection is taken away with the fields it names, or replaced
    by the proxy's own; the fields known to be for one hop SHOULD go too. *)
Definition HopOk (lv : level) (px : proxy) (remade : list bytes) (fs fs' : list field) : Prop :=
  (forall o, In o (conn_options fs') -> px_own px o = true) /\
  (forall n, In n (conn_options fs) -> ~ In n remade -> field_values n fs' = [] \/ Own px fs' n) /\
  (forall n, In n hop_known -> field_values n fs' = [] \/ Own px fs' n \/ (lv <> Should /\ Kept fs fs' n)).

(** What concerns this proxy (§11.7) it may consume, relay, or make. *)
Definition HopAuth (px : proxy) (fs fs' : list field) (n : bytes) : Prop :=
  field_values n fs' = [] \/ field_values n fs' = px_gen px n \/ Kept fs fs' n.

(** ** Via (§7.6.3) *)

(** A proxy may edit a member (drop a comment, hide a host behind a
    pseudonym) and combine neighbours with the same protocol; it SHOULD
    NOT unless they are of one organization and under pseudonyms. *)
Inductive ViaEdit (lv : level) (org : bytes -> bytes -> bool) : list bytes -> list bytes -> Prop :=
| VE_same l : ViaEdit lv org l l
| VE_edit a b l1 l2 l' : via_proto b = via_proto a -> ViaEdit lv org (l1 ++ b :: l2) l' -> ViaEdit lv org (l1 ++ a :: l2) l'
| VE_combine a b c l1 l2 l' : via_proto a = via_proto b -> via_proto c = via_proto a -> (lv = Should -> org a b = true) ->
    ViaEdit lv org (l1 ++ c :: l2) l' -> ViaEdit lv org (l1 ++ a :: b :: l2) l'.

(** The version it received; the name of the protocol is left out for HTTP. *)
Definition via_version (v : nat * nat) : bytes := [digit_byte (fst v); x2e; digit_byte (snd v)].
Definition ver_ok (v : nat * nat) : bool := (fst v <=? 9) && (snd v <=? 9).
Definition ViaOk (lv : level) (v : nat * nat) (px : proxy) (fs fs' : list field) : Prop :=
  exists old, ViaEdit lv (px_org px) (if mem s_via_n (conn_options fs) then [] else via_elems (field_values s_via_n fs)) old /\
    exists own, via_elems (field_values s_via_n fs') = old ++ [own] /\ exists c, ViaMember (via_version v) (px_name px) c own.
Lemma via_edit_obeys a b org l l' : obeys a b -> ViaEdit a org l l' -> ViaEdit b org l l'.
Proof. intros O. destruct (obeys_facts a b O) as (_ & _ & F). induction 1; [apply VE_same|eapply VE_edit; eauto|eapply VE_combine; eauto]. Qed.
Lemma via_ok_obeys a b v px fs fs' : obeys a b -> ViaOk a v px fs fs' -> ViaOk b v px fs fs'.
Proof. intros O (old & E & H). exists old. split; [exact (via_edit_obeys a b _ _ _ O E)|exact H]. Qed.

(** Whatever is edited, each protocol that was recorded stays visible. *)
Theorem via_protocols lv org l l' : ViaEdit lv org l l' -> forall e, In e l -> exists e', In e' l' /\ via_proto e' = via_proto e.
Proof.
  induction 1 as [l|a b l1 l2 l' P _ IH|a b c l1 l2 l' P1 P2 _ _ IH]; intros e I; [eauto|..];
    apply in_app_or in I as [I|I]; try (apply IH; apply in_or_app; left; exact I); destruct I as [<-|I].
  - rewrite <- P. apply IH. apply in_or_app. right. left. reflexivity.
  - apply IH. apply in_or_app. right. right. exact I.
  - rewrite <- P2. apply IH. apply in_or_app. right. left. reflexivity.
  - destruct I as [<-|I]; [rewrite <- P1, <- P2; apply IH; apply in_or_app; right; left; reflexivity|].
    apply IH. apply in_or_app. right. right. exact I.
Qed.

(** ** Requests (HF32, HF33) *)

(** §7.7, RFC 9112 §3.2: to another proxy the target as it is; to the
    origin server its path and query, "/" or "*" when they are empty. *)
Definition next_target (px : proxy) (q : request) : bytes :=
  if px_next px (req_target q) then req_target q else origin_target (req_method q) (req_target q).

(** §7.6.2: zero is not forwarded; more is decremented, and capped.  With
    other methods it may be ignored. *)
Definition MfOk (px : proxy) (q q' : request) : Prop :=
  (field_values s_max_forwards (req_fields q) = [] -> field_values s_max_forwards (req_fields q') = []) /\
  (forall n, mf_applies (req_method q) = true -> mf_value (req_fields q) = Some n ->
     n <> 0 /\ mf_value (req_fields q') = Some (Nat.min (pred n) (px_max px))).

(** §7.6: never to itself, unless something breaks the loop: here, that
    its own name is not in Via yet. *)
Definition via_by (px : proxy) (e : bytes) : bool := match via_rcv e with Some b => bytes_eqb b (px_name px) | None => false end.
Definition seen_by (px : proxy) (fs : list field) : bool := existsb (via_by px) (via_elems (field_values s_via_n fs)).
(** Absolute-form always replaces Host, including the empty value
    when the URI has no authority. Other forms retain the old rule. *)
Definition forward_host m t :=
  match HFTargetUri.form_of m t with
  | HFTargetUri.FAbsolute =>
      Some (match host_port (HFUri.parse_ref t) with Some a => a | None => [] end)
  | _ => uri_authority t
  end.
Lemma host_for_http ui m t :
  HttpUri ui (HFUri.parse_ref t) -> HFUri.u_frag (HFUri.parse_ref t) = None ->
  forward_host m t = host_port (HFUri.parse_ref t).
Proof.
  intros H F. unfold forward_host. rewrite (uri_authority_uri _ _ H F).
  destruct (hu_auth _ _ H) as (a & A & _).
  unfold host_port. rewrite A. destruct (HFTargetUri.form_of m t); reflexivity.
Qed.
Definition authority_of (q : request) : bytes :=
  match forward_host (req_method q) (req_target q) with Some a => a | None => match effective_authority q with Some a => a | None => [] end end.
(** An origin server is asked over HTTP for http and https resources; a
    target of another scheme goes to another proxy. *)
Definition next_scheme (px : proxy) (t : bytes) : bool :=
  match uri_authority t, target_authority t with Some _, None => px_next px t | _, _ => true end.
Definition LoopOk (px : proxy) (q : request) : Prop := px_self px (authority_of q) = true -> seen_by px (req_fields q) = false.

(** The trailer section (§6.5, §7.6.1) is forwarded or dropped, field by
    field; the proxy writes no field into it that it did not receive
    there, unless it is configured to, and none that Connection named. *)
Definition TrailersOk (px : proxy) (opts : list bytes) (tr tr' : list field) : Prop :=
  forall n, px_blocks px n = false -> field_values n tr' = [] \/ (field_values n tr' = field_values n tr /\ ~ In n opts).
Lemma no_trailers_ok px opts tr : TrailersOk px opts tr [].
Proof. intros n _. left. reflexivity. Qed.

Record FwdReq (lv : level) (px : proxy) (q q' : request) : Prop := mkFwdReq {
  fq_coding : te_plain (req_fields q) = true;   (* another coding is answered with 501, RFC 9112 §6.1 *)
  fq_loop : LoopOk px q;
  fq_scheme : next_scheme px (req_target q) = true;
  fq_method : req_method q' = req_method q;
  fq_target : req_target q' = next_target px q;
  fq_version : req_version q' = (1, 1);         (* its own, §2.5 *)
  (* RFC 9112 §3.2.2: the host of the target, whatever its scheme, without userinfo *)
  fq_host : forall a, forward_host (req_method q) (req_target q) = Some a -> field_values s_host (req_fields q') = [a];
  fq_host_kept : forward_host (req_method q) (req_target q) = None -> ~ In s_host (conn_options (req_fields q)) ->
    field_values s_host (req_fields q') = field_values s_host (req_fields q);
  fq_host_gone : forward_host (req_method q) (req_target q) = None -> In s_host (conn_options (req_fields q)) ->
    field_values s_host (req_fields q') = [];   (* no valid request; it is not sent *)
  fq_hop : HopOk lv px remade_req (req_fields q) (req_fields q');
  fq_proxy_auth : HopAuth px (req_fields q) (req_fields q') s_proxy_authorization;
  (* RFC 9110 §8.6: 1*DIGIT, and the value is the length of the content;
     leading zeros are not excluded (IV478, H2-0).  The canonical decimal a
     sender of HF's makes is the stronger [canon_length] *)
  fq_length : field_values s_content_length (req_fields q') = [] \/
    exists v, field_values s_content_length (req_fields q') = [v] /\ matches content_length v /\ decimal_value v = length (req_body q');
  fq_fields : forall n, EndToEnd px remade_req (conn_options (req_fields q)) n ->
    field_values n (req_fields q') = field_values n (req_fields q);
  (* §11.6.2: whatever it is configured to block *)
  fq_auth : ~ In s_authorization (conn_options (req_fields q)) ->
    field_values s_authorization (req_fields q') = field_values s_authorization (req_fields q);
  fq_via : ViaOk lv (req_version q) px (req_fields q) (req_fields q');
  fq_max : MfOk px q q';
  fq_body : px_transforms px = false -> req_body q' = req_body q;
  fq_trailers : TrailersOk px (conn_options (req_fields q)) (req_trailers q) (req_trailers q')
}.

(** The canonical decimal that HF's own senders write (IV478): stronger than
    [fq_length], which RFC 9110 §8.6 asks for. *)
Definition canon_length (q' : request) : Prop :=
  field_values s_content_length (req_fields q') = [] \/ field_values s_content_length (req_fields q') = [dec (length (req_body q'))].
Lemma canon_length_ok q' : canon_length q' -> field_values s_content_length (req_fields q') = [] \/
  exists v, field_values s_content_length (req_fields q') = [v] /\ matches content_length v /\ decimal_value v = length (req_body q').
Proof. intros [E|E]; [left; exact E|right; exists (dec (length (req_body q'))); split; [exact E|apply dec_ok]]. Qed.
(** Not the other way: "05" is a length of 5 (RFC 9110 §8.6 has no rule
    against leading zeros) but not the canonical text. *)
Lemma leading_zero_length : matches content_length [x30; x35] /\ decimal_value [x30; x35] = 5 /\ [x30; x35] <> dec 5.
Proof. split; [apply matchb_spec; vm_compute; reflexivity|split; [reflexivity|vm_compute; discriminate]]. Qed.

Theorem fwd_req_obeys a b px q q' : obeys a b -> FwdReq a px q q' -> FwdReq b px q q'.
Proof.
  intros O []. destruct (obeys_facts a b O) as (_ & F2 & _). constructor; auto; try (eapply via_ok_obeys; eassumption); try (destruct (obeys_facts a b O) as (_ & _ & F); auto; fail).
  match goal with X : HopOk _ _ _ _ _ |- _ => destruct X as (H1 & H2 & H3) end. split; [exact H1|]. split; [exact H2|]. intros n I. destruct (H3 n I) as [X|[X|[X Y]]]; auto.
Qed.

(** *** Where each field comes from (HF-F22)

    A field of the forwarded request is the client's, and then Connection
    did not name it; or the proxy's own, made from its configuration; or
    one the protocol has it compute; or one it is configured to change. *)
Inductive Source (px : proxy) (q q' : request) (n : bytes) : Prop :=
| Sc_received : Kept (req_fields q) (req_fields q') n -> Source px q q' n
| Sc_own : field_values n (req_fields q') = px_gen px n -> Source px q q' n
| Sc_computed : In n [s_connection; s_host; s_via_n; s_max_forwards; s_content_length] -> Source px q q' n
| Sc_configured : px_blocks px n = true -> Source px q q' n.

Lemma in_dec_b (n : bytes) l : In n l \/ ~ In n l.
Proof. destruct (mem n l) eqn:E; [left; apply mem_In; exact E|right; intros I; apply mem_In in I; congruence]. Qed.

Theorem fwd_sources lv px q q' n : FwdReq lv px q q' -> field_values n (req_fields q') <> [] -> Source px q q' n.
Proof.
  intros F N. destruct (px_blocks px n) eqn:B; [apply Sc_configured; exact B|].
  destruct (in_dec_b n remade_req) as [R|R].
  - cbn in R. destruct R as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; try (apply Sc_computed; cbn; tauto).
    destruct (fq_proxy_auth _ _ _ _ F) as [E|[E|E]]; [destruct (N E)|apply Sc_own; exact E|apply Sc_received; exact E].
  - destruct (fq_hop _ _ _ _ F) as (_ & H2 & H3). destruct (in_dec_b n (conn_options (req_fields q))) as [O|O].
    + destruct (H2 n O R) as [E|[E _]]; [congruence|apply Sc_own; exact E].
    + destruct (in_dec_b n hop_known) as [K|K].
      * destruct (H3 n K) as [E|[[E _]|[_ E]]]; [congruence|apply Sc_own; exact E|apply Sc_received; exact E].
      * apply Sc_received. split; [|exact O]. apply (fq_fields _ _ _ _ F). repeat split; assumption.
Qed.

(** What Connection named does not get through: a field of that name is
    the proxy's own and controls are announced as such.  It does not depend on the
    value received. *)
Theorem named_is_own lv px q q' n : FwdReq lv px q q' -> In n (conn_options (req_fields q)) -> ~ In n remade_req ->
  field_values n (req_fields q') = [] \/ (Own px (req_fields q') n /\ px_own px n = true).
Proof.
  intros F O R. destruct (fq_hop _ _ _ _ F) as (H1 & H2 & _). destruct (H2 n O R) as [E|E]; [left; exact E|].
  right. split; [exact E|]. eapply own_enabled; eauto.
Qed.
(** *** What follows for any proxy *)

(** What it has forwarded once carries its name, so it does not send the
    same request to itself again. *)
Lemma via_by_own px p c e : ViaMember p (px_name px) c e -> via_by px e = true.
Proof. intros M. unfold via_by. destruct (via_reads _ _ _ _ M) as (_ & -> & _). apply bytes_eqb_eq. reflexivity. Qed.
Theorem no_second_pass lv px q q1 q2 : FwdReq lv px q q1 ->
  px_self px (authority_of q1) = true -> ~ FwdReq lv px q1 q2.
Proof.
  intros F S G. pose proof (fq_loop _ _ _ _ G S) as L. destruct (fq_via _ _ _ _ F) as (old & _ & own & E & c & O).
  unfold seen_by in L. rewrite E, existsb_app in L. apply orb_false_iff in L as [_ L]. cbn [existsb] in L. rewrite orb_false_r in L.
  rewrite (via_by_own _ _ _ _ O) in L. discriminate L.
Qed.

(** A TRACE or OPTIONS with Max-Forwards 0 is not forwarded: the proxy is
    its final recipient, and answers it as a server. *)
Theorem max_forwards_zero lv px q q' : mf_applies (req_method q) = true -> mf_value (req_fields q) = Some 0 ->
  ~ FwdReq lv px q q'.
Proof. intros M V H. destruct (proj2 (fq_max _ _ _ _ H) 0 M V) as [X _]. congruence. Qed.

(** A chain of proxies, each reading what the one before wrote. *)
Inductive Hops : list proxy -> request -> request -> Prop :=
| Hp_nil q : Hops [] q q
| Hp_cons lv px l q q1 q2 q3 : FwdReq lv px q q1 -> req_sim q1 q2 -> Hops l q2 q3 -> Hops (px :: l) q q3.

Lemma mf_value_sim fs fs' : fs_sim fs fs' -> mf_value fs' = mf_value fs.
Proof.
  intros H. apply (field_values_sim s_max_forwards) in H. unfold mf_value.
  destruct (field_values s_max_forwards fs) as [|v [|v2 l]], (field_values s_max_forwards fs') as [|w [|w2 l']];
    try discriminate H; try reflexivity.
  cbn [map] in H. assert (E : sq v = sq w) by congruence. clear H.
  assert (N : forall u, matchb content_length u = true -> ~ In SP u).
  { intros u M I. apply matchb_spec in M. apply (alpha_ok_sound (fun b => negb (isSP b)) content_length) in M; [|reflexivity].
    rewrite Forall_forall in M. discriminate (M _ I). }
  destruct (matchb content_length v) eqn:V.
  - rewrite (sq_eq_nosp v v w (N v V) E eq_refl), V. reflexivity.
  - destruct (matchb content_length w) eqn:W; [|reflexivity].
    rewrite (sq_eq_nosp w w v (N w W) (eq_sym E) eq_refl) in V. congruence.
Qed.

(** §7.6.2: Max-Forwards n lets a TRACE or OPTIONS pass n proxies. *)
Theorem hops_bounded l q q' : Hops l q q' -> forall n, mf_applies (req_method q) = true ->
  mf_value (req_fields q) = Some n -> length l <= n.
Proof.
  induction 1 as [q|lv px l q q1 q2 q3 F S _ IH]; intros n M V; cbn [length]; [lia|].
  destruct (proj2 (fq_max _ _ _ _ F) n M V) as [Z V1]. destruct S as (S1 & _ & _ & S2 & _).
  assert (L : length l <= Nat.min (pred n) (px_max px)).
  { apply IH; [rewrite <- S1, (fq_method _ _ _ _ F); exact M|]. rewrite (mf_value_sim _ _ S2). exact V1. }
  lia.
Qed.

(** ** Responses (HF34) *)

Definition s_no_transform : bytes := bytes_of [110;111;45;116;114;97;110;115;102;111;114;109].
Definition no_transform (fs : list field) : bool :=
  mem s_no_transform (map lower (list_elems (field_values s_cache_control fs))).

(** Fields a proxy may not touch at all: Allow (§10.2.1), WWW-Authenticate
    (§11.6.1), Authentication-Info (§11.6.3). *)
Definition untouched : list bytes := [s_allow; s_www_auth; s_auth_info].

Record FwdResp (lv : level) (px : proxy) (m : bytes) (r r' : response) : Prop := mkFwdResp {
  fr_coding : te_plain (rsp_fields r) = true;   (* another coding would be lost; 502 instead *)
  fr_version : rsp_version r' = (1, 1);
  (* §7.7: a transformation of a 200 may be told by 203 *)
  fr_status : rsp_status r' = rsp_status r \/ (px_transforms px = true /\ rsp_status r = 200 /\ rsp_status r' = 203);
  fr_hop : HopOk lv px remade_resp (rsp_fields r) (rsp_fields r');
  fr_fields : forall n, EndToEnd px remade_resp (conn_options (rsp_fields r)) n ->
    field_values n (rsp_fields r') = field_values n (rsp_fields r);
  fr_untouched : forall n, In n untouched -> ~ In n (conn_options (rsp_fields r)) ->
    field_values n (rsp_fields r') = field_values n (rsp_fields r);
  fr_proxy_auth : forall n, In n [s_proxy_auth; s_proxy_auth_info] -> HopAuth px (rsp_fields r) (rsp_fields r') n;
  fr_via : ViaOk lv (rsp_version r) px (rsp_fields r) (rsp_fields r');
  (* §6.6.1: with a clock, a Date is added where there is none; an invalid one may be replaced *)
  fr_date : ~ In s_date (conn_options (rsp_fields r)) ->
    match px_clock px with Some (y, _) => date_field y s_date (rsp_fields r) <> None | None => True end ->
    field_values s_date (rsp_fields r') = field_values s_date (rsp_fields r);
  fr_date_made : field_values s_date (rsp_fields r') = [] \/ Kept (rsp_fields r) (rsp_fields r') s_date \/
    exists y now, px_clock px = Some (y, now) /\ field_values s_date (rsp_fields r') = [imf_render now];
  fr_dated : px_clock px <> None -> field_values s_date (rsp_fields r') <> [];
  (* §7.7 *)
  fr_body : rsp_body r' = rsp_body r \/ (px_transforms px = true /\ no_transform (rsp_fields r) = false);
  (* §8.6: for HEAD and 304 the length is one the proxy cannot check *)
  fr_length : bodiless m (rsp_status r) = true -> field_values s_content_length (rsp_fields r') = [] \/
    field_values s_content_length (rsp_fields r') = field_values s_content_length (rsp_fields r);
  fr_framed : Framed m (to_resp r');
  fr_trailers : TrailersOk px (conn_options (rsp_fields r)) (rsp_trailers r) (rsp_trailers r')
}.

(** §10.1.1: the request expects 100-continue. *)
Definition expects (q : request) : bool := mem s_100_continue (elems_lower s_expect (req_fields q)).
(** The proxy asked for a 100 itself: it sent the expectation, and the
    client did not. *)
Definition proxy_asked (q q' : request) : bool := expects q' && negb (expects q).

(** It is then of the proxy's making: a field it is configured to change,
    or one of its own in place of an Expect that Connection named. *)
Theorem asked_own lv px q q' : FwdReq lv px q q' -> proxy_asked q q' = true ->
  px_blocks px s_expect = true \/ (In s_expect (conn_options (req_fields q)) /\ field_values s_expect (req_fields q') = px_gen px s_expect).
Proof.
  intros F A. unfold proxy_asked in A. apply andb_true_iff in A as [A1 A2]. apply negb_true_iff in A2.
  assert (N : field_values s_expect (req_fields q') <> []) by (intros E; unfold expects, elems_lower in A1; rewrite E in A1; discriminate A1).
  destruct (px_blocks px s_expect) eqn:B; [left; reflexivity|right]. destruct (in_dec_b s_expect (conn_options (req_fields q))) as [I|I].
  - assert (J : ~ In s_expect remade_req) by (intros J; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); exact J).
    destruct (named_is_own _ _ _ _ _ F I J) as [X|[[X _] _]]; [congruence|auto].
  - exfalso. assert (E : field_values s_expect (req_fields q') = field_values s_expect (req_fields q)).
    { apply (fq_fields _ _ _ _ F). split; [exact I|]. split; [|split; [|exact B]]; intros J; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); exact J. }
    unfold expects, elems_lower in A1, A2. rewrite E in A1. congruence.
Qed.
(** A proxy that neither changes Expect nor makes one never asks. *)
Corollary never_asked lv px q q' : FwdReq lv px q q' -> px_blocks px s_expect = false -> px_gen px s_expect = [] -> proxy_asked q q' = false.
Proof.
  intros F B G. destruct (proxy_asked q q') eqn:A; [exfalso|reflexivity]. destruct (asked_own _ _ _ _ F A) as [X|[_ X]]; [congruence|].
  rewrite G in X. unfold proxy_asked, expects, elems_lower in A. rewrite X in A. discriminate A.
Qed.

(** §15.2: every interim response is forwarded, but none to an HTTP/1.0
    client, and not a 100 the proxy asked for itself ([asked]). *)
Inductive FwdAll (lv : level) (px : proxy) (minor : nat) (asked : bool) (m : bytes) : list response -> list response -> Prop :=
| FA_final r r' : interim (rsp_status r) = false -> FwdResp lv px m r r' -> FwdAll lv px minor asked m [r] [r']
| FA_interim r r' rs rs' : interim (rsp_status r) = true -> 1 <= minor -> FwdResp lv px m r r' ->
    FwdAll lv px minor asked m rs rs' -> FwdAll lv px minor asked m (r :: rs) (r' :: rs')
| FA_dropped r rs rs' : interim (rsp_status r) = true -> minor = 0 \/ (asked = true /\ rsp_status r = 100) ->
    FwdAll lv px minor asked m rs rs' -> FwdAll lv px minor asked m (r :: rs) rs'.

Theorem fwd_resp_obeys a b px m r r' : obeys a b -> FwdResp a px m r r' -> FwdResp b px m r r'.
Proof.
  intros O []. destruct (obeys_facts a b O) as (_ & F2 & _). constructor; auto; try (eapply via_ok_obeys; eassumption); try (destruct (obeys_facts a b O) as (_ & _ & F); auto; fail).
  match goal with X : HopOk _ _ _ _ _ |- _ => destruct X as (H1 & H2 & H3) end. split; [exact H1|]. split; [exact H2|]. intros n I. destruct (H3 n I) as [X|[X|[X Y]]]; auto.
Qed.
Theorem fwd_all_obeys a b px minor k m rs rs' : obeys a b -> FwdAll a px minor k m rs rs' -> FwdAll b px minor k m rs rs'.
Proof.
  intros O. induction 1; [apply FA_final|apply FA_interim|apply FA_dropped]; eauto using fwd_resp_obeys.
Qed.

Theorem named_is_own_resp lv px m r r' n : FwdResp lv px m r r' -> In n (conn_options (rsp_fields r)) -> ~ In n remade_resp ->
  field_values n (rsp_fields r') = [] \/ (Own px (rsp_fields r') n /\ px_own px n = true).
Proof.
  intros F O R. destruct (fr_hop _ _ _ _ _ F) as (H1 & H2 & _). destruct (H2 n O R) as [E|E]; [left; exact E|].
  right. split; [exact E|]. eapply own_enabled; eauto.
Qed.

(** The one final response is the last, on both sides, and nothing is
    invented: each response sent stands for one received. *)
Theorem fwd_all_final lv px minor k m rs rs' : FwdAll lv px minor k m rs rs' ->
  exists l r l' r', rs = l ++ [r] /\ rs' = l' ++ [r'] /\ FwdResp lv px m r r' /\ interim (rsp_status r) = false /\
    Forall (fun x => interim (rsp_status x) = true) l /\ length l' <= length l /\
    Forall (fun x' => exists x, In x l /\ FwdResp lv px m x x') l'.
Proof.
  induction 1 as [r r' N F|r r' rs rs' I V F _ IH|r rs rs' I V _ IH].
  - exists [], r, [], r'. do 4 (split; [auto|]). split; [constructor|]. split; [apply le_n|constructor].
  - destruct IH as (l & a & l' & a' & -> & -> & H1 & H2 & H3 & H4 & H5). exists (r :: l), a, (r' :: l'), a'.
    do 4 (split; [auto|]). split; [auto|]. split; [cbn; lia|]. constructor; [exists r; split; [left; reflexivity|exact F]|].
    eapply Forall_impl; [|exact H5]. intros x' (x & X & Y). exists x. split; [right; exact X|exact Y].
  - destruct IH as (l & a & l' & a' & -> & -> & H1 & H2 & H3 & H4 & H5). exists (r :: l), a, l', a'.
    do 4 (split; [auto|]). split; [auto|]. split; [cbn; lia|]. eapply Forall_impl; [|exact H5]. intros x' (x & X & Y). exists x. split; [right; exact X|exact Y].
Qed.

(** §15.2: to an HTTP/1.1 client, if the proxy asked for no 100 itself,
    all of them arrive. *)
Theorem interim_all_forwarded lv px minor m rs rs' : 1 <= minor -> FwdAll lv px minor false m rs rs' ->
  Forall2 (FwdResp lv px m) rs rs'.
Proof. intros V. induction 1 as [| |r rs rs' I [E|[E _]]]; [auto|auto|lia|discriminate E]. Qed.
(** With their codes; if the proxy asked for a 100, all but the 100s. *)
Definition passed_on (asked : bool) (n : nat) : bool := interim n && negb (asked && (n =? 100)).
Theorem interim_codes lv px k m minor rs rs' : 1 <= minor -> FwdAll lv px minor k m rs rs' ->
  filter (passed_on k) (map rsp_status rs') = filter (passed_on k) (map rsp_status rs).
Proof.
  intros V. induction 1 as [r r' I F|r r' rs rs' I _ F _ IH|r rs rs' I [E|[E1 E2]] _ IH].
  - cbn [map filter]. unfold passed_on. rewrite I. destruct (fr_status _ _ _ _ _ F) as [->|(_ & _ & ->)]; [rewrite I|]; reflexivity.
  - cbn [map filter]. rewrite IH. destruct (fr_status _ _ _ _ _ F) as [->|(_ & E & _)]; [reflexivity|]. rewrite E in I. discriminate I.
  - lia.
  - cbn [map filter]. rewrite IH. unfold passed_on at 2. rewrite E1, E2. reflexivity.
Qed.
Theorem interim_none_to_10 lv px k m rs rs' : FwdAll lv px 0 k m rs rs' -> length rs' = 1.
Proof. induction 1; [reflexivity|lia|assumption]. Qed.

(** The content of an answer marked no-transform is the origin's. *)
Theorem no_transform_kept lv px m r r' : FwdResp lv px m r r' -> no_transform (rsp_fields r) = true ->
  rsp_body r' = rsp_body r.
Proof. intros H N. destruct (fr_body _ _ _ _ _ H) as [E|[_ E]]; [exact E|congruence]. Qed.

(** ** One proxy that keeps all of this

    The loop is broken by looking for its own name in Via; Max-Forwards 0
    and a coding other than chunked are answered, not forwarded; so is
    what would not be a valid request ("Connection: host"). *)

(** The request without the old Max-Forwards, and the new field.  It is
    added after the fields Connection names are gone: "Connection:
    max-forwards" removes the received field, not the duty to send an
    updated one. *)
Definition mf_cap (px : proxy) (q : request) : option (request * list field) :=
  if mf_applies (req_method q) then
    match mf_value (req_fields q) with
    | Some 0 => None
    | Some (S n) =>
        Some (mkRequest (req_method q) (req_target q) (req_version q) (Proxy.drop_named s_max_forwards (req_fields q))
                (req_body q) (req_trailers q), [(s_Max_Forwards, dec (Nat.min n (px_max px)))])
    | None => Some (q, [])
    end
  else Some (q, []).

(** The Host it writes (HF-D7). *)
Definition host_set (q : request) : request :=
  match forward_host (req_method q) (req_target q) with
  | Some a => mkRequest (req_method q) (req_target q) (req_version q) ((s_Host, a) :: Proxy.drop_named s_host (req_fields q)) (req_body q) (req_trailers q)
  | None => q
  end.
Lemma host_set_host q a : forward_host (req_method q) (req_target q) = Some a -> field_values s_host (req_fields (host_set q)) = [a].
Proof.
  intros E. unfold host_set. rewrite E. cbn [req_fields].
  change ((s_Host, a) :: Proxy.drop_named s_host (req_fields q)) with ([(s_Host, a)] ++ Proxy.drop_named s_host (req_fields q)).
  rewrite field_values_app, Proxy.field_values_drop. reflexivity.
Qed.

Definition relay_req (px : proxy) (q : request) : option request :=
  if te_plain (req_fields q) && negb (px_self px (authority_of q) && seen_by px (req_fields q)) && next_scheme px (req_target q) && ver_ok (req_version q) then
    match mf_cap px q with
    | Some (q1, new) =>
        let f := fwd (px_name px) (host_set q1) in
        let q' := mkRequest (req_method f) (next_target px q) (1, 1) (req_fields f ++ new) (req_body f) [] in
        if ser_ok q' then Some q' else None
    | None => None
    end
  else None.

(** [None]: what it received cannot be forwarded; it answers 502. *)
Definition relay_resp (px : proxy) (m : bytes) (r : response) : option response :=
  let r' := match px_clock px with Some (y, now) => rfwd_dated y now (px_name px) m r | None => rfwd (px_name px) m r end in
  if te_plain (rsp_fields r) && ver_ok (rsp_version r) && rser_ok m r' && (negb (rsp_status r =? 205) || is_nil (rsp_body r)) then Some r' else None.

(** Its name is a token, so it is one member of Via. *)
Definition NameOk (px : proxy) : Prop := matchb token (px_name px) = true.

(** *** Values of the fields it writes *)
Lemma eqb_refl_b n : bytes_eqb n n = true. Proof. apply bytes_eqb_eq. reflexivity. Qed.
Lemma eqb_neq n m : n <> m -> bytes_eqb n m = false.
Proof. intros H. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. exact (H E). Qed.

Lemma fv_one k v n : field_values n [(k, v)] = if bytes_eqb (lower k) n then [v] else [].
Proof. unfold field_values. cbn [filter fst map snd]. destruct (bytes_eqb (lower k) n); reflexivity. Qed.

Lemma fv_drop_other n k fs : n <> k -> field_values n (Proxy.drop_named k fs) = field_values n fs.
Proof.
  intros N. unfold field_values, Proxy.drop_named. induction fs as [|[a v] fs IH]; [reflexivity|]. cbn [filter fst].
  destruct (bytes_eqb (lower a) k) eqn:E; cbn [negb filter fst].
  - apply bytes_eqb_eq in E. rewrite E, (eqb_neq k n (not_eq_sym N)). exact IH.
  - destruct (bytes_eqb (lower a) n); cbn [map]; rewrite IH; reflexivity.
Qed.

Lemma conn_options_same fs fs' : field_values s_connection fs' = field_values s_connection fs -> conn_options fs' = conn_options fs.
Proof. unfold conn_options. intros ->. reflexivity. Qed.

Lemma mf_cap_spec px q q1 new : mf_cap px q = Some (q1, new) ->
  (req_method q1 = req_method q /\ req_target q1 = req_target q /\ req_version q1 = req_version q /\ req_body q1 = req_body q) /\
  forall n, n <> s_max_forwards -> field_values n (req_fields q1) = field_values n (req_fields q) /\ field_values n new = [].
Proof.
  unfold mf_cap. intros H. destruct (mf_applies (req_method q)); [destruct (mf_value (req_fields q)) as [[|k]|]|];
    try discriminate H; injection H as <- <-; (split; [auto|]); intros n N; cbn [req_fields]; try (split; reflexivity).
  rewrite fv_drop_other, fv_one by exact N. change (lower s_Max_Forwards) with s_max_forwards.
  rewrite (eqb_neq _ n (not_eq_sym N)). split; reflexivity.
Qed.

Lemma host_set_rest q : req_method (host_set q) = req_method q /\ req_version (host_set q) = req_version q /\
  req_body (host_set q) = req_body q.
Proof. unfold host_set. destruct (forward_host (req_method q) (req_target q)); auto. Qed.
Lemma host_set_other q n : n <> s_host -> field_values n (req_fields (host_set q)) = field_values n (req_fields q).
Proof.
  intros N. unfold host_set. destruct (forward_host (req_method q) (req_target q)); [|reflexivity]. cbn [req_fields].
  change ((s_Host, b) :: Proxy.drop_named s_host (req_fields q)) with ([(s_Host, b)] ++ Proxy.drop_named s_host (req_fields q)).
  rewrite field_values_app, fv_drop_other, fv_one by exact N. change (lower s_Host) with s_host.
  rewrite (eqb_neq _ n (not_eq_sym N)). reflexivity.
Qed.

Lemma fwd_values n ps q : field_values n (fwd_fields ps q) =
  (if hop (conn_options (req_fields q)) n then [] else field_values n (req_fields q)) ++
  (if bytes_eqb s_via_n n then [via_value (req_version q) ps] else []) ++
  (if is_nil (req_body q) then [] else if bytes_eqb s_content_length n then [dec (length (req_body q))] else []).
Proof.
  rewrite fwd_fields_split, !field_values_app, field_values_kept_gen, fv_one. change (lower s_via) with s_via_n.
  destruct (is_nil (req_body q)); [reflexivity|]. rewrite fv_one. change (lower s_Content_Length) with s_content_length. reflexivity.
Qed.

Lemma hop_spec opts n : hop opts n = true <->
  In n [s_connection; s_keep_alive_n; s_proxy_connection; s_te_n; s_transfer_encoding; s_upgrade; s_content_length] \/ In n opts.
Proof.
  unfold hop. rewrite existsb_exists. split.
  - intros (y & I & E). apply bytes_eqb_eq in E. subst y. apply in_app_or in I. exact I.
  - intros I. exists n. split; [apply in_or_app; exact I|apply eqb_refl_b].
Qed.

Lemma hop_false px remade opts n : EndToEnd px remade opts n -> In s_connection remade -> In s_content_length remade ->
  hop opts n = false.
Proof.
  intros (O & H & R & _) C L. apply not_true_iff_false. rewrite hop_spec. intros [I|I]; [|exact (O I)].
  cbn in I. unfold hop_known in H. cbn in H. destruct I as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; tauto.
Qed.

(** *** Its member of Via *)
Definition no_sep (b : byte) : bool := negb (byte_eqb b COMMA || byte_eqb b x22).
Lemma split_no_sep u : Forall (fun b => no_sep b = true) u -> split_list u = [u].
Proof.
  unfold split_list. induction 1 as [|b u H _ IH]; [reflexivity|]. cbn [split_list_aux]. unfold no_sep in H.
  apply negb_true_iff, orb_false_iff in H as [H1 H2]. rewrite H1, H2, IH. reflexivity.
Qed.

Lemma trim_ends a u z : is_sp_htab a = false -> is_sp_htab z = false -> trim (a :: u ++ [z]) = a :: u ++ [z].
Proof.
  intros A Z. unfold trim. cbn [ltrim]. rewrite A. unfold rtrim. change (a :: u ++ [z]) with ((a :: u) ++ [z]).
  rewrite rev_app_distr. cbn [rev List.app ltrim]. rewrite Z. change (z :: rev u ++ [a]) with ([z] ++ rev (a :: u)).
  rewrite rev_app_distr, rev_involutive. reflexivity.
Qed.

Lemma digit_byte_ok n : no_sep (digit_byte n) = true /\ is_sp_htab (digit_byte n) = false.
Proof.
  unfold digit_byte. destruct (Byte.of_nat (48 + n)) as [b|] eqn:E; [|split; reflexivity].
  apply Byte.to_of_nat in E. unfold no_sep, is_sp_htab. split.
  - apply negb_true_iff, orb_false_iff. split; apply not_true_iff_false; intros X; apply byte_eqb_eq in X; subst b; cbn in E; lia.
  - apply orb_false_iff. split; apply not_true_iff_false; intros X; apply byte_eqb_eq in X; subst b; cbn in E; lia.
Qed.

Lemma via_elem v ps : matchb token ps = true -> list_elems [via_value v ps] = [via_value v ps].
Proof.
  intros T. apply matchb_spec in T.
  assert (F : Forall (fun b => no_sep b && negb (is_sp_htab b) = true) ps) by (apply (alpha_ok_sound _ token); [reflexivity|exact T]).
  assert (N : ps <> []) by (intros ->; apply matchb_spec in T; discriminate T).
  destruct (exists_last N) as (u & z & ->). apply Forall_app in F as [Fu Fz]. inversion Fz as [|? ? Hz _]; subst.
  apply andb_true_iff in Hz as [Z1 Z2]. apply negb_true_iff in Z2.
  destruct (digit_byte_ok (fst v)) as [A1 A2]. destruct (digit_byte_ok (snd v)) as [B1 _].
  unfold list_elems. cbn [flat_map]. rewrite app_nil_r, split_no_sep.
  - cbn [map]. unfold via_value.
    change ([digit_byte (fst v); x2e; digit_byte (snd v); SP] ++ u ++ [z]) with (digit_byte (fst v) :: ([x2e; digit_byte (snd v); SP] ++ u) ++ [z]).
    rewrite trim_ends by assumption. reflexivity.
  - unfold via_value. apply Forall_app. split; [repeat constructor; auto|]. apply Forall_app. split; [|constructor; auto].
    eapply Forall_impl; [|exact Fu]. cbv beta. intros b H. apply andb_true_iff in H. apply H.
Qed.

Lemma own_member v px : ver_ok v = true -> NameOk px -> ViaMember (via_version v) (px_name px) None (via_value v (px_name px)).
Proof.
  intros V N. assert (E : via_value v (px_name px) = via_text (via_version v) (px_name px) None) by (unfold via_text; rewrite app_nil_r; reflexivity).
  rewrite E. apply via_text_member; [| |exact I].
  - apply andb_true_iff in V as [A B]. apply Nat.leb_le in A, B. destruct v as [a b]. cbn [fst snd] in *. unfold via_version. cbn [fst snd]. apply matchb_spec.
    do 10 (destruct a as [|a]; [do 10 (destruct b as [|b]; [vm_compute; reflexivity|]); lia|]). lia.
  - rewrite <- (app_nil_r (px_name px)). apply MSeq; [apply matchb_spec; exact N|]. apply opt_matches. left. reflexivity.
Qed.

(** *** The request it sends *)
Theorem relay_req_ok px q q' : NameOk px -> relay_req px q = Some q' -> FwdReq Should px q q'.
Proof.
  intros NK. unfold relay_req. destruct (te_plain (req_fields q)) eqn:TE; [|discriminate]. cbn [andb].
  destruct (px_self px (authority_of q) && seen_by px (req_fields q)) eqn:LO; [discriminate|]. cbn [negb andb].
  destruct (next_scheme px (req_target q)) eqn:NS; [|discriminate]. cbn [andb].
  destruct (ver_ok (req_version q)) eqn:VO; [|discriminate].
  destruct (mf_cap px q) as [[q1 new]|] eqn:MC; [|discriminate]. cbv zeta.
  destruct (ser_ok _) eqn:SO; [|discriminate]. intros H. injection H as <-.
  apply ser_ok_host_one in SO. cbn [req_fields fwd] in SO.
  destruct (mf_cap_spec _ _ _ _ MC) as ((M1 & T1 & V1 & B1) & MO). destruct (host_set_rest q1) as (M2 & V2 & B2).
  assert (OP : conn_options (req_fields (host_set q1)) = conn_options (req_fields q)).
  { apply conn_options_same. rewrite host_set_other by discriminate. apply MO. discriminate. }
  assert (FV : forall n, n <> s_host -> n <> s_max_forwards -> field_values n (req_fields (host_set q1)) = field_values n (req_fields q)).
  { intros n A B. rewrite host_set_other by exact A. apply MO. exact B. }
  assert (NC : field_values s_connection (fwd_fields (px_name px) (host_set q1)) = []).
  { rewrite fwd_values. rewrite (proj2 (hop_spec _ s_connection)) by (left; left; reflexivity).
    change (bytes_eqb s_via_n s_connection) with false. change (bytes_eqb s_content_length s_connection) with false.
    destruct (is_nil _); reflexivity. }
  assert (GONE : forall n, hop (conn_options (req_fields q)) n = true -> n <> s_via_n -> n <> s_content_length ->
             field_values n (fwd_fields (px_name px) (host_set q1)) = []).
  { intros n A B C. rewrite fwd_values, OP, A, (eqb_neq s_via_n n (not_eq_sym B)), (eqb_neq s_content_length n (not_eq_sym C)).
    destruct (is_nil _); reflexivity. }
  constructor; cbn [req_method req_target req_version req_fields req_body fwd].
  - exact TE.
  - intros S. rewrite S in LO. exact LO.
  - exact NS.
  - congruence.
  - reflexivity.
  - reflexivity.
  - intros a E. rewrite field_values_app, (proj2 (MO s_host ltac:(discriminate))), app_nil_r, fwd_values, OP. change (bytes_eqb s_via_n s_host) with false.
    change (bytes_eqb s_content_length s_host) with false. rewrite <- T1, <- M1 in E. rewrite (host_set_host q1 a E).
    destruct (hop (conn_options (req_fields q)) s_host) eqn:HH; [|destruct (is_nil _); reflexivity].
    exfalso. rewrite field_values_app, (proj2 (MO s_host ltac:(discriminate))), app_nil_r, (GONE s_host HH) in SO by discriminate. discriminate SO.
  - intros E NI. rewrite field_values_app, (proj2 (MO s_host ltac:(discriminate))), app_nil_r, fwd_values, OP. change (bytes_eqb s_via_n s_host) with false.
    change (bytes_eqb s_content_length s_host) with false.
    replace (hop (conn_options (req_fields q)) s_host) with false.
    2: { symmetry. apply not_true_iff_false. rewrite hop_spec. intros [I|I]; [|exact (NI I)]. cbn in I.
         repeat (destruct I as [I|I]; [discriminate I|]). exact I. }
    unfold host_set. rewrite T1, M1, E, (proj1 (MO s_host ltac:(discriminate))).
    destruct (is_nil _); apply app_nil_r.
  - intros _ I. exfalso. rewrite field_values_app, (proj2 (MO s_host ltac:(discriminate))), app_nil_r, (GONE s_host) in SO;
      [discriminate SO|apply hop_spec; right; exact I|discriminate|discriminate].
  - split; [|split].
    + unfold conn_options at 1. rewrite field_values_app, NC, (proj2 (MO s_connection ltac:(discriminate))). intros o [].
    + intros n I R. left. rewrite field_values_app, (proj2 (MO n ltac:(intros ->; apply R; cbn; tauto))), app_nil_r. apply GONE; [apply hop_spec; right; exact I|intros ->; apply R; cbn; tauto|intros ->; apply R; cbn; tauto].
    + intros n I. left. unfold hop_known in I. cbn in I.
      rewrite field_values_app, (proj2 (MO n ltac:(intros ->; repeat (destruct I as [I|I]; [discriminate I|]); exact I))), app_nil_r.
      apply GONE; [apply hop_spec; left; cbn; tauto|intros ->|intros ->];
        repeat (destruct I as [I|I]; [discriminate I|]); exact I.
  - unfold HopAuth, Kept. rewrite field_values_app, (proj2 (MO s_proxy_authorization ltac:(discriminate))), app_nil_r.
    destruct (hop (conn_options (req_fields q)) s_proxy_authorization) eqn:HH; [left; apply GONE; [exact HH|discriminate|discriminate]|].
    right; right. split; [|intros I; apply not_true_iff_false in HH; apply HH, hop_spec; right; exact I].
    rewrite fwd_values, OP, HH. change (bytes_eqb s_via_n s_proxy_authorization) with false.
    change (bytes_eqb s_content_length s_proxy_authorization) with false.
    rewrite (FV s_proxy_authorization) by discriminate. destruct (is_nil _); apply app_nil_r.
  - rewrite field_values_app, (proj2 (MO s_content_length ltac:(discriminate))), app_nil_r, fwd_values, OP.
    rewrite (proj2 (hop_spec _ s_content_length)) by (left; cbn; tauto). change (bytes_eqb s_via_n s_content_length) with false.
    change (bytes_eqb s_content_length s_content_length) with true. destruct (is_nil _); [left; reflexivity|right; eexists; split; [reflexivity|apply dec_ok]].
  - intros n EE. pose proof (hop_false _ _ _ _ EE) as HF. destruct EE as (_ & _ & R & _). cbn in R.
    rewrite field_values_app, (proj2 (MO n ltac:(intros ->; tauto))), app_nil_r, fwd_values, OP, HF by (cbn; tauto).
    rewrite (eqb_neq s_via_n n), (eqb_neq s_content_length n), (FV n) by (intros X; apply R; subst; tauto).
    destruct (is_nil _); apply app_nil_r.
  - intros NI. rewrite field_values_app, (proj2 (MO s_authorization ltac:(discriminate))), app_nil_r, fwd_values, OP.
    replace (hop (conn_options (req_fields q)) s_authorization) with false.
    2: { symmetry. apply not_true_iff_false. rewrite hop_spec. intros [I|I]; [|exact (NI I)]. cbn in I.
         repeat (destruct I as [I|I]; [discriminate I|]). exact I. }
    change (bytes_eqb s_via_n s_authorization) with false. change (bytes_eqb s_content_length s_authorization) with false.
    rewrite (FV s_authorization) by discriminate. destruct (is_nil _); apply app_nil_r.
  - eexists. split; [apply VE_same|]. exists (via_value (req_version q) (px_name px)). split; [|exists None; exact (own_member _ _ VO NK)].
    rewrite field_values_app, (proj2 (MO s_via_n ltac:(discriminate))), app_nil_r, fwd_values, OP, V2, V1. change (bytes_eqb s_via_n s_via_n) with true. change (bytes_eqb s_content_length s_via_n) with false.
    rewrite (FV s_via_n) by discriminate.
    replace (if is_nil _ then @nil bytes else []) with (@nil bytes) by (destruct (is_nil _); reflexivity).
    rewrite app_nil_r, via_elems_app, (via_elems_one _ _ _ _ (own_member _ _ VO NK)). f_equal.
    destruct (mem s_via_n (conn_options (req_fields q))) eqn:ME.
    + rewrite (proj2 (hop_spec _ s_via_n)); [reflexivity|]. right. apply mem_In. exact ME.
    + assert (HV : hop (conn_options (req_fields q)) s_via_n = false).
      { apply not_true_iff_false. rewrite hop_spec. intros [I|I]; [|apply mem_In in I; congruence]. cbn in I.
        repeat (destruct I as [I|I]; [discriminate I|]). exact I. }
      rewrite HV. reflexivity.
  - assert (MV : field_values s_max_forwards (fwd_fields (px_name px) (host_set q1)) =
                 if hop (conn_options (req_fields q)) s_max_forwards then [] else field_values s_max_forwards (req_fields q1)).
    { rewrite fwd_values, OP, (host_set_other q1) by discriminate. change (bytes_eqb s_via_n s_max_forwards) with false.
      change (bytes_eqb s_content_length s_max_forwards) with false. destruct (is_nil _); apply app_nil_r. }
    unfold mf_cap in MC. split; cbn [req_fields].
    + intros E. unfold mf_value in MC. rewrite E in MC.
      assert (X : (q1, new) = (q, [])) by (destruct (mf_applies (req_method q)); congruence). injection X as -> ->.
      rewrite app_nil_r, MV, E. destruct (hop _ _); reflexivity.
    + intros n A V. rewrite A, V in MC. destruct n as [|n]; [discriminate MC|]. injection MC as <- <-. split; [discriminate|].
      unfold mf_value. rewrite field_values_app, MV. cbn [req_fields]. rewrite Proxy.field_values_drop, fv_one.
      change (lower s_Max_Forwards) with s_max_forwards. rewrite eqb_refl_b.
      replace (if hop (conn_options (req_fields q)) s_max_forwards then @nil bytes else []) with (@nil bytes) by (destruct (hop _ _); reflexivity).
      destruct (dec_ok (Nat.min n (px_max px))) as [D1 D2]. cbn [List.app pred]. apply matchb_spec in D1. rewrite D1, D2. reflexivity.
  - intros _. congruence.
  - apply no_trailers_ok.
Qed.

(** *** The response it sends *)

Lemma rfwd_values n ps m r : field_values n (rfwd_fields ps m r) =
  (if hop (conn_options (rsp_fields r)) n then [] else field_values n (rsp_fields r)) ++
  (if bytes_eqb s_via_n n then [via_value (rsp_version r) ps] else []) ++
  (if bytes_eqb s_content_length n then
     if bodiless m (rsp_status r) then if no_cl m (rsp_status r) then [] else field_values s_content_length (rsp_fields r)
     else [dec (length (rsp_body r))] else []).
Proof.
  unfold rfwd_fields. rewrite !field_values_app, field_values_kept_gen, fv_one. change (lower s_via) with s_via_n. do 2 f_equal.
  destruct (bodiless m (rsp_status r)); [|rewrite fv_one; reflexivity].
  destruct (no_cl m (rsp_status r)); [destruct (bytes_eqb _ n); reflexivity|].
  destruct (bytes_eqb s_content_length n) eqn:E; [apply bytes_eqb_eq in E; subst n; apply field_values_filter_same|].
  unfold field_values. induction (rsp_fields r) as [|[k v] fs IH]; [reflexivity|]. cbn [filter fst].
  destruct (bytes_eqb (lower k) s_content_length) eqn:F; [|exact IH]. cbn [filter fst].
  apply bytes_eqb_eq in F. rewrite F, E. exact IH.
Qed.

Lemma not_named_gone n fs : field_values n (filter (not_named n) fs) = [].
Proof.
  unfold field_values, not_named. induction fs as [|f l IH]; [reflexivity|]. cbn [filter].
  destruct (bytes_eqb (lower (fst f)) n) eqn:X; cbn [negb]; [exact IH|]. cbn [filter]. rewrite X. exact IH.
Qed.
Lemma add_date_other n y now fs : n <> s_date -> field_values n (add_date y now fs) = field_values n fs.
Proof.
  intros N. unfold add_date. destruct (date_field y s_date fs); [reflexivity|].
  rewrite field_values_app, fv_one. change (lower s_Date) with s_date. rewrite (eqb_neq _ n (not_eq_sym N)), app_nil_r.
  exact (fv_drop_other n s_date fs N).
Qed.

Lemma add_date_present y now fs : field_values s_date (add_date y now fs) <> [].
Proof.
  unfold add_date. destruct (date_field y s_date fs) eqn:E; intros X.
  - unfold date_field in E. rewrite X in E. discriminate E.
  - rewrite field_values_app, field_values_date1 in X. destruct (field_values _ _); discriminate X.
Qed.

Lemma date_field_same y fs fs' : field_values s_date fs = field_values s_date fs' -> date_field y s_date fs = date_field y s_date fs'.
Proof. unfold date_field. intros ->. reflexivity. Qed.

(** What it sends is a valid response, too. *)
Theorem relay_resp_ser px m r r' : relay_resp px m r = Some r' -> rser_ok m r' = true.
Proof. unfold relay_resp. destruct (te_plain _); [|discriminate]. cbn [andb]. destruct (ver_ok _); [|discriminate]. cbn [andb]. destruct (rser_ok m _) eqn:R; [|discriminate]. cbn [andb].
  destruct (_ || _); [|discriminate]. intros H. injection H as <-. exact R. Qed.
Theorem relay_req_ser px q q' : relay_req px q = Some q' -> ser_ok q' = true.
Proof.
  unfold relay_req. destruct (_ && _); [|discriminate]. destruct (mf_cap px q) as [[q1 new]|]; [|discriminate]. cbv zeta.
  destruct (ser_ok _) eqn:R; [|discriminate]. intros H. injection H as <-. exact R.
Qed.

(** [r] was read from a connection, so it has no content where its status
    has none ([RSer.Resp_bodiless]). *)
Theorem relay_resp_ok px m r r' : NameOk px -> (bodiless m (rsp_status r) = true -> rsp_body r = []) ->
  relay_resp px m r = Some r' -> FwdResp Should px m r r'.
Proof.
  intros NK BL RR. pose proof (relay_resp_ser _ _ _ _ RR) as SO. unfold relay_resp in RR.
  destruct (te_plain (rsp_fields r)) eqn:TE; [|discriminate]. cbn [andb] in RR. destruct (ver_ok (rsp_version r)) eqn:VO; [|discriminate]. cbn [andb] in RR. destruct (rser_ok m _); [|discriminate].
  cbn [andb] in RR. destruct (negb (rsp_status r =? 205) || is_nil (rsp_body r)) eqn:R205; [|discriminate].
  assert (BD : (if bodiless m (rsp_status r) then [] else rsp_body r) = rsp_body r)
    by (destruct (bodiless m (rsp_status r)); [symmetry; auto|reflexivity]).
  assert (X : rsp_version r' = (1, 1) /\ rsp_status r' = rsp_status r /\ rsp_body r' = rsp_body r /\
              (forall n, n <> s_date -> field_values n (rsp_fields r') = field_values n (rfwd_fields (px_name px) m r)) /\
              field_values s_date (rsp_fields r') = field_values s_date
                match px_clock px with Some (y, now) => add_date y now (rfwd_fields (px_name px) m r) | None => rfwd_fields (px_name px) m r end).
  { destruct (px_clock px) as [[y now]|]; injection RR as <-; cbn [rfwd_dated rfwd rsp_version rsp_status rsp_body rsp_fields];
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [exact BD|]); (split; [|reflexivity]); intros n N;
      [apply add_date_other; exact N|reflexivity]. }
  assert (TR : rsp_trailers r' = []) by (destruct (px_clock px) as [[y now]|]; injection RR as <-; reflexivity).
  clear RR. destruct X as (V & ST & B & FO & FD).
  assert (NC : field_values s_connection (rsp_fields r') = []) by (rewrite FO by discriminate; apply rfwd_fields_no_connection).
  assert (HN : forall n, ~ In n (conn_options (rsp_fields r)) ->
     ~ In n [s_connection; s_keep_alive_n; s_proxy_connection; s_te_n; s_transfer_encoding; s_upgrade; s_content_length] ->
     hop (conn_options (rsp_fields r)) n = false).
  { intros n A C. apply not_true_iff_false. rewrite hop_spec. tauto. }
  assert (GONE : forall n, hop (conn_options (rsp_fields r)) n = true -> n <> s_via_n -> n <> s_content_length -> n <> s_date ->
             field_values n (rsp_fields r') = []).
  { intros n A D C E. rewrite FO, rfwd_values, A, (eqb_neq s_via_n n (not_eq_sym D)), (eqb_neq s_content_length n (not_eq_sym C)) by exact E.
    reflexivity. }
  assert (KEEP : forall n, hop (conn_options (rsp_fields r)) n = false -> n <> s_via_n -> n <> s_content_length ->
             field_values n (rfwd_fields (px_name px) m r) = field_values n (rsp_fields r)).
  { intros n A D C. rewrite rfwd_values, A, (eqb_neq s_via_n n (not_eq_sym D)), (eqb_neq s_content_length n (not_eq_sym C)). apply app_nil_r. }
  constructor.
  - exact TE.
  - exact V.
  - left. exact ST.
  - split; [|split].
    + unfold conn_options at 1. rewrite NC. intros o [].
    + intros n I R. left. apply GONE; [apply hop_spec; right; exact I|intros ->; apply R; cbn; tauto..].
    + intros n I. left. unfold hop_known in I. cbn in I.
      apply GONE; [apply hop_spec; left; cbn; tauto|intros ->; repeat (destruct I as [I|I]; [discriminate I|]); exact I..].
  - intros n EE. pose proof (hop_false _ _ _ _ EE ltac:(cbn; tauto) ltac:(cbn; tauto)) as HF. destruct EE as (_ & _ & R & _). cbn in R.
    rewrite FO by (intros ->; tauto). apply KEEP; [exact HF|intros ->; tauto..].
  - intros n I NI. unfold untouched in I. cbn in I.
    assert (hop (conn_options (rsp_fields r)) n = false /\ n <> s_date /\ n <> s_via_n /\ n <> s_content_length) as (A & D & E & F).
    { split; [|repeat (destruct I as [<-|I]; [repeat split; discriminate|]); destruct I]. apply HN; [exact NI|].
      repeat (destruct I as [<-|I]; [intros J; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); exact J|]). destruct I. }
    rewrite FO by exact D. exact (KEEP n A E F).
  - intros n I. unfold HopAuth, Kept.
    assert (n <> s_date /\ n <> s_via_n /\ n <> s_content_length) as (D & E & F)
      by (cbn in I; repeat (destruct I as [<-|I]; [repeat split; discriminate|]); destruct I).
    destruct (hop (conn_options (rsp_fields r)) n) eqn:HH; [left; exact (GONE n HH E F D)|].
    right; right. split; [rewrite FO by exact D; exact (KEEP n HH E F)|].
    intros J. apply not_true_iff_false in HH. apply HH, hop_spec. right. exact J.
  - eexists. split; [apply VE_same|]. exists (via_value (rsp_version r) (px_name px)). split; [|exists None; exact (own_member _ _ VO NK)].
    rewrite FO, rfwd_values by discriminate. change (bytes_eqb s_via_n s_via_n) with true. change (bytes_eqb s_content_length s_via_n) with false.
    rewrite app_nil_r, via_elems_app, (via_elems_one _ _ _ _ (own_member _ _ VO NK)). f_equal.
    destruct (mem s_via_n (conn_options (rsp_fields r))) eqn:ME.
    + rewrite (proj2 (hop_spec _ s_via_n)); [reflexivity|]. right. apply mem_In. exact ME.
    + rewrite HN; [reflexivity|intros I; apply mem_In in I; congruence|].
      intros J; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); exact J.
  - intros NI D. assert (HD : hop (conn_options (rsp_fields r)) s_date = false).
    { apply HN; [exact NI|]. intros J; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); exact J. }
    pose proof (KEEP s_date HD ltac:(discriminate) ltac:(discriminate)) as K. rewrite FD.
    destruct (px_clock px) as [[y now]|]; [|exact K]. unfold add_date. rewrite (date_field_same y _ _ K).
    destruct (date_field y s_date (rsp_fields r)); [exact K|congruence].
  - rewrite FD. assert (RK : field_values s_date (rfwd_fields (px_name px) m r) = [] \/ Kept (rsp_fields r) (rfwd_fields (px_name px) m r) s_date).
    { destruct (hop (conn_options (rsp_fields r)) s_date) eqn:HH.
      - left. rewrite rfwd_values, HH. reflexivity.
      - right. split; [exact (KEEP s_date HH ltac:(discriminate) ltac:(discriminate))|].
        intros J. apply not_true_iff_false in HH. apply HH, hop_spec. right. exact J. }
    unfold Kept in *. rewrite FD. destruct (px_clock px) as [[y now]|]; [|tauto]. unfold add_date.
    destruct (date_field y s_date _); [tauto|]. right; right. exists y, now. split; [reflexivity|].
    rewrite Cache.field_values_app, field_values_date1. rewrite <- (List.app_nil_l [imf_render now]). f_equal.
    apply not_named_gone.
  - intros D. rewrite FD. destruct (px_clock px) as [[y now]|]; [|congruence]. apply add_date_present.
  - left. exact B.
  - intros BO. rewrite FO, rfwd_values, BO by discriminate. rewrite (proj2 (hop_spec _ s_content_length)) by (left; cbn; tauto).
    change (bytes_eqb s_via_n s_content_length) with false. change (bytes_eqb s_content_length s_content_length) with true.
    destruct (no_cl m (rsp_status r)); [left; reflexivity|right; reflexivity].
  - unfold rser_ok in SO. rewrite !andb_true_iff in SO. destruct SO as [[[_ NT0] _] F].
    assert (NT : field_values s_transfer_encoding (rsp_fields r') = []) by (destruct (field_values s_transfer_encoding (rsp_fields r')); [reflexivity|discriminate NT0]).
    unfold rframe_ok in F. constructor; unfold values; cbn [to_resp status rfields rbody].
    + rewrite B, ST in *. intros [BO|E]; [exact (BL BO)|]. rewrite E in R205. cbn in R205. destruct (rsp_body r); [reflexivity|discriminate R205].
    + intros N. split; [|exact NT]. rewrite FO, rfwd_values by discriminate. rewrite (proj2 (hop_spec _ s_content_length)) by (left; cbn; tauto).
      change (bytes_eqb s_via_n s_content_length) with false. change (bytes_eqb s_content_length s_content_length) with true.
      rewrite ST in N. rewrite N. unfold no_cl in N. replace (bodiless m (rsp_status r)) with true; [reflexivity|]. symmetry.
      unfold bodiless, no_body. destruct (tunnel m (rsp_status r)); [reflexivity|]. cbn in *.
      apply orb_true_iff in N as [N|N]; rewrite N; rewrite ?orb_true_r; reflexivity.
    + intros BO. rewrite BO in F. apply andb_true_iff in F as [_ F]. right. exact F.
  - rewrite TR. apply no_trailers_ok.
Qed.

(** ** Joined to HF-I-A: conditions and Range pass unchanged

    [HFProcessing.FwdKeeps] asks that a relay leave the conditional
    fields and Range alone.  A proxy that follows §7.6 does, unless it is
    configured to block them or Connection names them. *)
Theorem fwd_keeps_conditions lv px x q q' : FwdReq lv px q q' ->
  (forall n, In n (s_range :: cond_names) -> px_blocks px n = false /\ ~ In n (conn_options (req_fields q))) ->
  FwdKeeps x q q'.
Proof.
  intros F H. assert (E : forall n, In n (s_range :: cond_names) -> field_values n (req_fields q') = field_values n (req_fields q)).
  { intros n I. destruct (H n I) as [B O]. apply (fq_fields _ _ _ _ F). split; [exact O|]. cbn in I.
    repeat (destruct I as [<-|I]; [split; [|split; [|exact B]]; intros J; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); exact J|]).
    destruct I. }
  split; [exact (fq_method _ _ _ _ F)|]. split; [intros n I; apply E; right; exact I|left; apply E; left; reflexivity].
Qed.

(** ** Examples

    "TRACE http://h/a" with Max-Forwards 5, "Connection: x-hop", an X-Hop
    and an X-End: the proxy "p" drops the first two, keeps X-End, takes
    Host from the target, adds Via and decrements.  With Max-Forwards 0,
    or for itself when it is already in Via, it does not forward. *)
Definition s_x_hop : bytes := [x78; x2d; x68; x6f; x70].
Definition s_x_end : bytes := [x78; x2d; x65; x6e; x64].
Definition ex_px (self : bool) : proxy := mkPx [x70] (fun _ => false) (fun _ => self) 255 (fun _ => false) (fun _ => false) (fun _ => []) (fun _ _ => false) false None.
Definition ex_target_abs : bytes := [x68; x74; x74; x70; x3a; x2f; x2f; x68; x2f; x61].
Definition ex_fwd (mf : bytes) (via : list field) : request :=
  mkRequest s_TRACE_c ex_target_abs (1, 1)
    ([(s_host, [x6f; x6c; x64]); (s_connection, s_x_hop); (s_x_hop, [x31]); (s_x_end, [x32]); (s_max_forwards, mf)] ++ via) [] [].

Example relay_example : relay_req (ex_px false) (ex_fwd [x35] []) =
  Some (mkRequest s_TRACE_c [x2f; x61] (1, 1)
    [(s_Host, [x68]); (s_x_end, [x32]); (s_via, [x31; x2e; x31; SP; x70]); (s_Max_Forwards, [x34])] [] []).
Proof. vm_compute. reflexivity. Qed.
Example relay_stops : relay_req (ex_px false) (ex_fwd [x30] []) = None /\
  relay_req (ex_px true) (ex_fwd [x35] [(s_via, [x31; x2e; x31; SP; x70])]) = None.
Proof. split; vm_compute; reflexivity. Qed.
