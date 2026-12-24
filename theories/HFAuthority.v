(** * HF-II-A, authoritative access (HF47, RFC 9110 §4.3.2–§4.3.4, §7.4)

    Who may answer for an origin.  What HTTP takes from elsewhere is in
    [world], as abstract facts: name resolution, the verification of a
    certificate (RFC 6125), alternative services.  Nothing here models
    DNS or TLS, and nothing is assumed of those facts.

    [Authoritative]: the server at the other end of a channel is one for
    this origin.  [CertStep]: what a client does with a certificate.
    [RouteOk]: which requests a server may take as its own, and which it
    must reject as misdirected. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HFContext HFStatus HFUri HFResource HFPercent HFOrigin HFTargetUri.
Import ListNotations.

(** ** Reference identities (§4.3.4) *)

(** A CN-ID is not among them: a client MUST NOT use one. *)
Inductive refid := IpId (h : bytes) | DnsId (h : bytes).
Definition ref_identity (h : bytes) : refid := match kind_of h with KName => DnsId h | _ => IpId h end.
Theorem ref_identity_ip h : matches uri_host h -> (exists w, ref_identity h = IpId w) <-> matches IP_literal h \/ matches IPv4address h.
Proof.
  intros _. unfold ref_identity, kind_of. destruct (matchb IP_literal h) eqn:L; [split; [left; apply matchb_spec; exact L|eauto]|].
  destruct (matchb IPv4address h) eqn:F; [split; [right; apply matchb_spec; exact F|eauto]|].
  split; [intros (w & X); discriminate X|]. intros [M|M]; apply matchb_spec in M; congruence.
Qed.

(** ** External facts *)
Record world (Addr Cert : Type) := mkWorld {
  w_address : refid -> Addr -> Prop;      (* the address an IP literal is, or a name resolves to *)
  w_valid : Cert -> refid -> Prop;        (* the certificate leads to a trust anchor and names this identity *)
  w_pinned : Cert -> origin -> Prop;      (* the client is specially configured to accept it for this origin *)
  w_alternative : origin -> Addr -> nat -> Prop   (* a service the origin has declared to be one for it too *)
}.
Arguments w_address {_ _}. Arguments w_valid {_ _}. Arguments w_pinned {_ _}. Arguments w_alternative {_ _}.

(** A connection as its two ends know it; [ch_cert] is [None] unless the
    channel is secured, and is then the certificate whose key the server
    has proven to hold. *)
Record channel (Addr Cert : Type) := mkChannel {
  ch_addr : Addr; ch_port : nat; ch_cert : option Cert;
  ch_host : bytes;     (* the host the client opened it for *)
  ch_shared : bool     (* a version that lets one connection serve several hosts: HTTP/2, HTTP/3 *)
}.
Arguments mkChannel {_ _}. Arguments ch_addr {_ _}. Arguments ch_port {_ _}. Arguments ch_cert {_ _}. Arguments ch_host {_ _}. Arguments ch_shared {_ _}.

Section Authority.
Context {Addr Cert : Type}.

Section World.
Variable W : world Addr Cert.

Definition identity (o : origin) : refid := ref_identity (o_host o).
Definition Located (c : channel Addr Cert) (o : origin) : Prop := w_address W (identity o) (ch_addr c) /\ ch_port c = o_port o.
Definition Verified (c : channel Addr Cert) (o : origin) : Prop := exists k, ch_cert c = Some k /\ w_valid W k (identity o).

(** §4.3.2: for http, whoever listens at the port of the host.  §4.3.3:
    for https, whoever proves to hold a certificate for the host; up to
    HTTP/1.1 on a connection made for that host, later also on one the
    client could have opened for it. *)
Definition Authoritative (c : channel Addr Cert) (o : origin) : Prop :=
  match o_scheme o with
  | Http => Located c o \/ w_alternative W o (ch_addr c) (ch_port c)
  | Https => Verified c o /\ (ch_host c = o_host o \/ (ch_shared c = true /\ w_address W (identity o) (ch_addr c)) \/
      w_alternative W o (ch_addr c) (ch_port c))
  end.

(** Equivalent URIs have the same authorities. *)
Definition AuthoritativeFor (c : channel Addr Cert) (u : uref) : Prop := exists o, origin_of u = Some o /\ Authoritative c o.
Theorem authoritative_equivalent c u v : Equivalent u v -> AuthoritativeFor c u -> AuthoritativeFor c v.
Proof. intros E (o & O & A). destruct (equivalent_same_origin _ _ E) as (o' & O1 & O2). exists o. split; [congruence|exact A]. Qed.

(** Control of the address, of name resolution, or of the path is
    authority for http and none for https. *)
Theorem https_needs_certificate c o : o_scheme o = Https -> ch_cert c = None -> ~ Authoritative c o.
Proof. unfold Authoritative. intros -> N ((k & K & _) & _). congruence. Qed.
Theorem http_is_the_listener c o : o_scheme o = Http -> w_address W (identity o) (ch_addr c) -> ch_port c = o_port o -> Authoritative c o.
Proof. unfold Authoritative. intros -> A P. left. split; assumption. Qed.

(** §4.3.3: an answer on such a channel is an authoritative one, if it is
    not interim. *)
Definition AuthoritativeAnswer (c : channel Addr Cert) (u : uref) (st : nat) : Prop := AuthoritativeFor c u /\ interim st = false.
End World.

(** For https before HTTP/2 the answer does not depend on addresses. *)
Theorem https_not_by_address (W W' : world Addr Cert) c o : o_scheme o = Https -> ch_shared c = false ->
  (forall k i, w_valid W k i <-> w_valid W' k i) -> (forall a p, ~ w_alternative W o a p) -> Authoritative W c o -> Authoritative W' c o.
Proof.
  unfold Authoritative. intros -> S V N ((k & K & X) & [H|[[H _]|H]]); [|congruence|destruct (N _ _ H)].
  split; [exists k; split; [exact K|apply V; exact X]|left; exact H].
Qed.

(** ** The client and the certificate (§4.2.2, §4.3.4) *)
Inductive agent :=
| UserAgent
| Automated (check : bool) (log : bool).   (* its setting; an audit log is available *)
Record step := mkStep { st_go : bool; st_confirmed : bool; st_logged : bool; st_error : bool }.

(** [ok]: the certificate is valid for the origin, or one the client is
    configured to accept. *)
Definition CertStep (lv : level) (a : agent) (ok : Prop) (s : step) : Prop :=
  ok \/
  match a with
  | UserAgent => if st_go s then st_confirmed s = true else st_error s = true
  | Automated false _ => True                            (* MAY be turned off *)
  | Automated true log => (log = true -> st_logged s = true) /\ (lv = Should -> st_go s = false /\ st_error s = true)
  end.
Definition cert_step (a : agent) (ok : bool) : step :=
  if ok then mkStep true false false false
  else match a with Automated false _ => mkStep true false false false | Automated true log => mkStep false false log true | UserAgent => mkStep false false false true end.
Theorem cert_step_ok lv a (P : Prop) b : (b = true -> P) -> CertStep lv a P (cert_step a b).
Proof. intros H. destruct b; [left; auto|right]. destruct a as [|[] []]; cbn; auto. Qed.

Definition Acceptable (W : world Addr Cert) (c : channel Addr Cert) (o : origin) : Prop :=
  exists k, ch_cert c = Some k /\ (w_valid W k (identity o) \/ w_pinned W k o).

(** §4.2.2: a request for an https resource goes out on a secured channel
    whose server has been identified, and the response comes in on the
    same one. *)
Definition MaySend (lv : level) (W : world Addr Cert) (a : agent) (s : step) (c : channel Addr Cert) (o : origin) : Prop :=
  o_scheme o = Https -> ch_cert c <> None /\ CertStep lv a (Acceptable W c o) s /\ st_go s = true.
Theorem send_needs_identity W s c o : MaySend Should W (Automated true true) s c o -> o_scheme o = Https -> Acceptable W c o.
Proof. intros M H. destruct (M H) as (_ & [A|[_ D]] & G); [exact A|]. destruct (D eq_refl). congruence. Qed.
Theorem user_must_confirm lv W s c o : MaySend lv W UserAgent s c o -> o_scheme o = Https -> Acceptable W c o \/ st_confirmed s = true.
Proof. intros M H. destruct (M H) as (_ & [A|A] & G); [auto|]. rewrite G in A. auto. Qed.
Theorem never_in_clear lv W a s c o : MaySend lv W a s c o -> ch_cert c = None -> o_scheme o = Http.
Proof. intros M N. destruct (o_scheme o) eqn:E; [reflexivity|]. destruct (M E) as (X & _). contradiction. Qed.

(** ** The server and the target (§7.4) *)
Record server := mkServer {
  sv_serves : origin -> bool;              (* the origins it is configured for *)
  sv_trusted : channel Addr Cert -> bool;               (* a gateway it trusts is at the other end *)
  sv_covers : Cert -> refid -> bool;       (* its certificate is valid for this identity *)
  sv_inbound : channel Addr Cert -> inbound             (* what fixes scheme and authority, [HFTargetUri] *)
}.
(** §7.4: an https target needs a channel secured with a certificate for
    its origin.  For http there is no such requirement. *)
Definition fit (sv : server) (c : channel Addr Cert) (o : origin) : bool :=
  sv_trusted sv c ||
  match o_scheme o with Http => true | Https => match ch_cert c with Some k => sv_covers sv k (identity o) | None => false end end.

Inductive verdict := VServe (u : uref) (i : ident) | VReject (st : nat) | VDrop.

(** §4.2: a target without a host is invalid; one with userinfo SHOULD be
    treated as an error (§4.2.4). *)
Definition Usable (lv : level) (u : uref) : Prop := HttpUri true u /\ (lv = Should -> HttpUri false u).

(** What the server may do with a request; 421 is for a target it is not
    configured for or that does not fit the connection. *)
Inductive RouteOk (lv : level) (sv : server) (c : channel Addr Cert) (q : request) : verdict -> Prop :=
| RO_serve u i : target_of (sv_inbound sv c) q = Some u -> ident_of u = Some i -> Usable lv u -> fit sv c (i_origin i) = true ->
    sv_serves sv (i_origin i) = true -> RouteOk lv sv c q (VServe u i)
| RO_misdirected u i : target_of (sv_inbound sv c) q = Some u -> ident_of u = Some i ->
    fit sv c (i_origin i) && sv_serves sv (i_origin i) = false -> RouteOk lv sv c q (VReject 421)
| RO_reject st : 400 <= st < 600 -> st <> 421 -> RouteOk lv sv c q (VReject st)
| RO_drop : RouteOk lv sv c q VDrop.

Definition route (sv : server) (c : channel Addr Cert) (q : request) : verdict :=
  match target_of (sv_inbound sv c) q with
  | Some u => if negb (http_uri_ok false u) then VReject 400 else
              match ident_of u with
              | Some i => if fit sv c (i_origin i) && sv_serves sv (i_origin i) then VServe u i else VReject 421
              | None => VReject 400 end
  | None => VReject 400
  end.
Theorem route_ok lv sv c q : RouteOk lv sv c q (route sv c q).
Proof.
  unfold route. destruct (target_of _ q) as [u|] eqn:T; [|apply RO_reject; [lia|discriminate]].
  destruct (http_uri_ok false u) eqn:Ok; [|apply RO_reject; [lia|discriminate]]. apply http_uri_ok_iff in Ok. cbn [negb].
  assert (Us : Usable lv u) by (split; [apply (http_uri_weaken _ Ok)|auto]).
  destruct (ident_of u) as [i|] eqn:I; [|apply RO_reject; [lia|discriminate]].
  destruct (_ && _) eqn:F; [|exact (RO_misdirected _ _ _ _ _ _ T I F)]. apply andb_true_iff in F as [F S]. exact (RO_serve _ _ _ _ _ _ T I Us F S).
Qed.

(** An https resource is served on a channel secured for its origin, or to
    a trusted gateway. *)
Theorem served_secured lv sv c q u i : RouteOk lv sv c q (VServe u i) -> o_scheme (i_origin i) = Https ->
  sv_trusted sv c = true \/ exists k, ch_cert c = Some k /\ sv_covers sv k (identity (i_origin i)) = true.
Proof.
  intros R H. inversion R as [u' i' _ _ _ F _| | |]; subst. unfold fit in F. rewrite H in F. apply orb_true_iff in F as [F|F]; [auto|right].
  destruct (ch_cert c) as [k|]; [eauto|discriminate F].
Qed.
(** The port is part of the target: a service on one port does not answer
    for another, wherever the connection was led (§4.3.3). *)
Theorem no_host_refused lv sv c q u i u' : target_of (sv_inbound sv c) q = Some u -> http_uri_ok true u = false -> ~ RouteOk lv sv c q (VServe u' i).
Proof. intros T N R. inversion R as [? ? T' _ [U _] _ _| | |]; subst. apply http_uri_ok_iff in U. congruence. Qed.
Theorem other_origin_refused sv c q u i : target_of (sv_inbound sv c) q = Some u -> http_uri_ok false u = true -> ident_of u = Some i ->
  sv_serves sv (i_origin i) = false -> route sv c q = VReject 421 /\ forall lv u' i', ~ RouteOk lv sv c q (VServe u' i').
Proof.
  intros T O I S. split; [unfold route; rewrite T, O, I, S, andb_false_r; reflexivity|]. intros lv u' i' R. inversion R; subst. congruence.
Qed.
(** Both ends: a channel the client may use for an https resource, with a
    certificate valid by the client's rules, is one the server accepts it
    on, if it knows what its own certificate covers. *)
Theorem ends_agree (W : world Addr Cert) sv c o : Verified W c o -> (forall k i, w_valid W k i -> sv_covers sv k i = true) -> fit sv c o = true.
Proof.
  intros (k & K & V) C. unfold fit. rewrite K. destruct (o_scheme o); [apply orb_true_r|]. rewrite (C _ _ V). apply orb_true_r.
Qed.
End Authority.
