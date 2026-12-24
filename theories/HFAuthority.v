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
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HFContext HFStatus HFUri HFResource HFPercent HFAddress HFOrigin HFTargetUri.
Import ListNotations.

(** ** Reference identities (§4.3.4, §4.3.5)

    An IP-ID is the octets of the address, 4 or 16 of them; the length
    tells the version.  There is none for any other version (IPvFuture).
    A CN-ID is not among them: a client MUST NOT use one. *)
Inductive refid := IpId (octets : bytes) | DnsId (h : bytes).
Definition inside (h : bytes) : bytes := removelast (tl h).      (* without the brackets *)
Definition ref_identity (h : bytes) : option refid :=
  match kind_of h with
  | KName => Some (DnsId h)
  | KIPv4 => Some (IpId (dec4 h))
  | KLiteral => if matchb IPv6address (inside h) then option_map IpId (dec6 (inside h)) else None
  end.

Lemma inside_literal h : matches IP_literal h -> h = x5b :: inside h ++ [x5d] /\ (matches IPv6address (inside h) \/ matches IPvFuture (inside h)).
Proof.
  intros M. apply seq_matches in M as (a & b & -> & A & M). apply char_matches in A as ->. apply seq_matches in M as (w & c & -> & M & C). apply char_matches in C as ->.
  assert (E : inside ([x5b] ++ w ++ [x5d]) = w) by (unfold inside; cbn [List.app tl]; apply removelast_last). rewrite E. split; [reflexivity|].
  inversion M; subst; auto.
Qed.
Lemma literal_of w : matches IPv6address w -> matches IP_literal (x5b :: w ++ [x5d]) /\ inside (x5b :: w ++ [x5d]) = w.
Proof.
  intros M. split; [|unfold inside; cbn [tl]; apply removelast_last]. change (x5b :: w ++ [x5d]) with ([x5b] ++ w ++ [x5d]). apply MSeq; [apply char_matches; reflexivity|].
  apply MSeq; [apply MAltL; exact M|apply char_matches; reflexivity].
Qed.

(** 4 octets for IPv4, 16 for IPv6. *)
Theorem ip_id_length h o : ref_identity h = Some (IpId o) -> (matches IPv4address h /\ length o = 4) \/ (matches IPv6address (inside h) /\ length o = 16).
Proof.
  unfold ref_identity, kind_of. destruct (matchb IP_literal h); [|destruct (matchb IPv4address h) eqn:F].
  - destruct (matchb IPv6address (inside h)) eqn:M; [|discriminate]. apply matchb_spec in M. destruct (dec6_ok _ M) as (a & -> & L & _). intros E. injection E as <-. auto.
  - apply matchb_spec in F. intros E. injection E as <-. left. split; [exact F|exact (dec4_len h F)].
  - discriminate.
Qed.
(** Whatever way an IPv6 address is written, its IP-ID is the same. *)
Theorem ip_id_same a u v : matches IPv6address u -> matches IPv6address v -> Writes6 a u -> Writes6 a v ->
  ref_identity (x5b :: u ++ [x5d]) = Some (IpId a) /\ ref_identity (x5b :: v ++ [x5d]) = Some (IpId a).
Proof.
  assert (K : forall w, matches IPv6address w -> Writes6 a w -> ref_identity (x5b :: w ++ [x5d]) = Some (IpId a)).
  { intros w M E. destruct (literal_of w M) as [L I]. unfold ref_identity, kind_of. apply matchb_spec in L, M. rewrite L, I, M, (writes_dec6 a w E). reflexivity. }
  auto.
Qed.
(** Of a legal host only IPvFuture is without identity. *)
Theorem no_identity h : matches uri_host h -> (ref_identity h = None <-> matches IP_literal h /\ ~ matches IPv6address (inside h)).
Proof.
  intros _. unfold ref_identity, kind_of. destruct (matchb IP_literal h) eqn:L.
  - apply matchb_spec in L. destruct (matchb IPv6address (inside h)) eqn:M.
    + apply matchb_spec in M. destruct (dec6_ok _ M) as (a & -> & _). split; [discriminate|intros [_ N]; contradiction].
    + split; [|reflexivity]. intros _. split; [exact L|]. intros X. apply matchb_spec in X. congruence.
  - split; [destruct (matchb IPv4address h); discriminate|]. intros [X _]. apply matchb_spec in X. congruence.
Qed.

(** The host of an origin is in normal form; its identity is that of the
    host as written. *)
Lemma host_norm_plain h : ~ In PCT h -> host_norm h = lower h.
Proof.
  induction h as [|c h IH]; intros N; [reflexivity|]. unfold host_norm, pnorm in *. rewrite items_lit by (intros ->; apply N; left; reflexivity). cbn [map norm_item flat_map show List.app lower].
  f_equal. apply IH. intros I. apply N. right. exact I.
Qed.
Theorem origin_ip6 a w : matches IPv6address w -> Writes6 a w -> ref_identity (host_norm (x5b :: w ++ [x5d])) = Some (IpId a).
Proof.
  intros M E. rewrite host_norm_plain.
  - unfold lower. cbn [map]. rewrite map_app. exact (proj1 (ip_id_same a (lower w) (lower w) (lc_ipv6 w M) (lc_ipv6 w M) (writes_lower a w E) (writes_lower a w E))).
  - intros [I|I]; [discriminate I|]. apply in_app_or in I as [I|[I|[]]]; [|discriminate I]. revert I. apply (no_char PCT IPv6address); [vm_compute; reflexivity|exact M].
Qed.
(** So two spellings of an address are one server and yet two origins. *)
Example one_address_two_origins : let u := parse_ref (B "https://[::1]/") in let v := parse_ref (B "https://[0:0:0:0:0:0:0:1]/") in
  ~ SameOrigin u v /\ exists o o' i, origin_of u = Some o /\ origin_of v = Some o' /\ ref_identity (o_host o) = Some i /\ ref_identity (o_host o') = Some i.
Proof.
  cbv zeta. split; [intros (o & X & Y); vm_compute in X, Y; congruence|]. do 3 eexists. repeat split; vm_compute; reflexivity.
Qed.

(** ** External facts *)
Record world (Addr Cert : Type) := mkWorld {
  w_address : refid -> Addr -> Prop;      (* the address with these octets, or one the name resolves to *)
  w_future : bytes -> Addr -> Prop;       (* IPvFuture: for a later IP version to define, by the text of the literal *)
  w_valid : Cert -> refid -> Prop;        (* the certificate leads to a trust anchor and names this identity *)
  w_pinned : Cert -> origin -> Prop;      (* the client is specially configured to accept it for this origin *)
  w_alternative : origin -> Addr -> nat -> Prop   (* a service the origin has declared to be one for it too *)
}.
Arguments w_address {_ _}. Arguments w_future {_ _}. Arguments w_valid {_ _}. Arguments w_pinned {_ _}. Arguments w_alternative {_ _}.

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

Definition identity (o : origin) : option refid := ref_identity (o_host o).
Definition At (o : origin) (a : Addr) : Prop := match identity o with Some i => w_address W i a | None => w_future W (o_host o) a end.
Definition Located (c : channel Addr Cert) (o : origin) : Prop := At o (ch_addr c) /\ ch_port c = o_port o.
Definition Verified (c : channel Addr Cert) (o : origin) : Prop := exists k, ch_cert c = Some k /\ exists i, identity o = Some i /\ w_valid W k i.

(** §4.3.2: for http, whoever listens at the port of the host.  §4.3.3:
    for https, whoever proves to hold a certificate for the host; up to
    HTTP/1.1 on a connection made for that host, later also on one the
    client could have opened for it. *)
Definition Authoritative (c : channel Addr Cert) (o : origin) : Prop :=
  match o_scheme o with
  | Http => Located c o \/ w_alternative W o (ch_addr c) (ch_port c)
  | Https => Verified c o /\ (ch_host c = o_host o \/ (ch_shared c = true /\ At o (ch_addr c)) \/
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
Theorem http_is_the_listener c o : o_scheme o = Http -> At o (ch_addr c) -> ch_port c = o_port o -> Authoritative c o.
Proof. unfold Authoritative. intros -> A P. left. split; assumption. Qed.

(** §4.3.5: no certificate names an IPvFuture host. *)
Theorem future_not_verified c o : identity o = None -> ~ Verified c o.
Proof. intros N (k & _ & i & I & _). congruence. Qed.

(** §4.3.3: an answer on such a channel is an authoritative one, if it is
    not interim. *)
Definition AuthoritativeAnswer (c : channel Addr Cert) (u : uref) (st : nat) : Prop := AuthoritativeFor c u /\ interim st = false.
End World.

(** For https before HTTP/2 the answer does not depend on addresses. *)
Theorem https_not_by_address (W W' : world Addr Cert) c o : o_scheme o = Https -> ch_shared c = false ->
  (forall k i, w_valid W k i <-> w_valid W' k i) -> (forall a p, ~ w_alternative W o a p) -> Authoritative W c o -> Authoritative W' c o.
Proof.
  unfold Authoritative. intros -> S V N ((k & K & X) & [H|[[H _]|H]]); [|congruence|destruct (N _ _ H)].
  destruct X as (i & I & X). split; [exists k; split; [exact K|]; exists i; split; [exact I|apply V; exact X]|left; exact H].
Qed.

(** ** The client and the certificate (§4.2.2, §4.3.4) *)

(** An automated client: which settings of the check its configuration
    provides, which one is in force, and whether it has an audit log. *)
Record automated := mkAuto {
  au_provides : bool -> bool;    (* [true]: the check can be enabled; [false]: it can be disabled *)
  au_check : bool;               (* in force *)
  au_log : bool
}.
Inductive agent := UserAgent | Automated (c : automated).
(** It MAY provide a setting that disables the check and MUST provide one
    that enables it: a duty of the client as built, whatever is in force. *)
Record AutoOk (c : automated) : Prop := mkAutoOk {
  ak_enable : au_provides c true = true;
  ak_in_force : au_provides c (au_check c) = true
}.
Definition AgentOk (a : agent) : Prop := match a with UserAgent => True | Automated c => AutoOk c end.
Definition set_check (c : automated) (b : bool) : automated := if au_provides c b then mkAuto (au_provides c) b (au_log c) else c.
Theorem can_enable c : AutoOk c -> au_check (set_check c true) = true /\ AutoOk (set_check c true).
Proof. intros [E F]. unfold set_check. rewrite E. split; [reflexivity|]. constructor; exact E. Qed.
Theorem disable_optional : exists c, AutoOk c /\ forall b, au_check (set_check c b) = true.
Proof. exists (mkAuto (fun b => b) true false). split; [constructor; reflexivity|intros []; reflexivity]. Qed.
(** Being in force now says nothing of that ability. *)
Theorem setting_not_ability : exists c, au_check c = false /\ ~ AutoOk c.
Proof. exists (mkAuto negb false false). split; [reflexivity|]. intros [E _]. discriminate E. Qed.

Record step := mkStep { st_go : bool; st_confirmed : bool; st_logged : bool; st_error : bool }.

(** [ok]: the certificate is valid for the origin, or one the client is
    configured to accept. *)
Definition CertStep (lv : level) (a : agent) (ok : Prop) (s : step) : Prop :=
  ok \/
  match a with
  | UserAgent => if st_go s then st_confirmed s = true else st_error s = true
  | Automated c => au_check c = false \/ ((au_log c = true -> st_logged s = true) /\ (lv = Should -> st_go s = false /\ st_error s = true))
  end.
Definition cert_step (a : agent) (ok : bool) : step :=
  if ok then mkStep true false false false
  else match a with Automated c => if au_check c then mkStep false false (au_log c) true else mkStep true false false false | UserAgent => mkStep false false false true end.
Theorem cert_step_ok lv a (P : Prop) b : (b = true -> P) -> CertStep lv a P (cert_step a b).
Proof. intros H. destruct b; [left; auto|right]. destruct a as [|[pr [] lg]]; cbn; auto. Qed.

Definition Acceptable (W : world Addr Cert) (c : channel Addr Cert) (o : origin) : Prop :=
  exists k, ch_cert c = Some k /\ ((exists i, identity o = Some i /\ w_valid W k i) \/ w_pinned W k o).

(** §4.2.2: a request for an https resource goes out on a secured channel
    whose server has been identified, and the response comes in on the
    same one. *)
Definition MaySend (lv : level) (W : world Addr Cert) (a : agent) (s : step) (c : channel Addr Cert) (o : origin) : Prop :=
  o_scheme o = Https -> ch_cert c <> None /\ CertStep lv a (Acceptable W c o) s /\ st_go s = true.
Theorem send_needs_identity W au s c o : au_check au = true -> MaySend Should W (Automated au) s c o -> o_scheme o = Https -> Acceptable W c o.
Proof. intros K M H. destruct (M H) as (_ & [A|[A|[_ D]]] & G); [exact A|congruence|]. destruct (D eq_refl). congruence. Qed.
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
  match o_scheme o with Http => true | Https => match ch_cert c with Some k => match identity o with Some i => sv_covers sv k i | None => false end | None => false end end.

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
  sv_trusted sv c = true \/ exists k, ch_cert c = Some k /\ exists d, identity (i_origin i) = Some d /\ sv_covers sv k d = true.
Proof.
  intros R H. inversion R as [u' i' _ _ _ F _| | |]; subst. unfold fit in F. rewrite H in F. apply orb_true_iff in F as [F|F]; [auto|right].
  destruct (ch_cert c) as [k|]; [|discriminate F]. destruct (identity _) as [d|]; [eauto|discriminate F].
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
  intros (k & K & i & I & V) C. unfold fit. rewrite K, I. destruct (o_scheme o); [apply orb_true_r|]. rewrite (C _ _ V). apply orb_true_r.
Qed.
End Authority.
