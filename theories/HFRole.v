(** * HF-II-A, intermediaries and routing (HF48, HF49, RFC 9110 §3.7, §7.3, §7.6, §7.7)

    Proxy, gateway, tunnel and interception proxy: what each has to do and
    what sets it apart.  [Inter]: the duties of every intermediary that is
    no tunnel (§7.6).  A proxy ([HFProxy.FwdReq]) has these and more
    (§7.7); a gateway these, and towards the next server those of a user
    agent ([GwReq]).  A tunnel has none: it is no party ([Tunnel]).  An
    interception proxy is not an HTTP role: [intercepted_https].

    [NextHop]: where a client directs a request (§7.3).  [Completed]: a
    proxy may add its domain to a name that is not fully qualified (§7.7).
    Via as its readers and a firewall portal take it (§7.6.3). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Prefix Response H1Ser RSer Proxy LastHop Conditional Range Cache Origin Server
  ClientReq SenderRules HFContext HFConditional HFProcessing HFStatus HFMethod HFClient HFTurn HFProxy HFTrip
  HFUri HFResource HFPercent HFOrigin HFTargetUri HFAuthority HFRouted.
Import ListNotations.

(** ** Every intermediary but a tunnel (§7.6) *)
Record Inter (lv : level) (px : proxy) (q q' : request) : Prop := mkInter {
  in_loop : LoopOk px q;
  in_version : req_version q' = (1, 1);
  in_hop : HopOk lv px remade_req (req_fields q) (req_fields q');
  in_max : MfOk px q q';
  in_via : ViaOk lv (req_version q) px (req_fields q) (req_fields q')
}.
Theorem proxy_inter lv px q q' : FwdReq lv px q q' -> Inter lv px q q'.
Proof. intros []. constructor; assumption. Qed.

(** ** Gateway

    An origin server to its client, so [HFExchange] is its outbound side.
    Which inbound server it asks for what is its own affair (§3.7); over
    HTTP it asks as a user agent does. *)
Record GwReq (lv : level) (px : proxy) (c : client) (q q' : request) : Prop := mkGwReq {
  gq_inter : Inter lv px q q';
  gq_agent : ClientReq lv c q'
}.
(** §7.6.3: Via in responses is up to it. *)
Record GwResp (lv : level) (px : proxy) (m : bytes) (r r' : response) : Prop := mkGwResp {
  gr_version : rsp_version r' = (1, 1);
  gr_hop : HopOk lv px remade_resp (rsp_fields r) (rsp_fields r');
  gr_via : ViaOk lv (rsp_version r) px (rsp_fields r) (rsp_fields r') \/ Kept (rsp_fields r) (rsp_fields r') s_via_n \/
    (In s_via_n (conn_options (rsp_fields r)) /\ field_values s_via_n (rsp_fields r') = []);
  gr_framed : Framed m (to_resp r')
}.
(** So what serves as a proxy serves as a gateway, if a user agent could
    have sent it. *)
Theorem gateway_as_proxy lv px c q q' : FwdReq lv px q q' -> ClientReq lv c q' -> GwReq lv px c q q'.
Proof. intros F C. split; [exact (proxy_inter _ _ _ _ F)|exact C]. Qed.
Theorem gateway_resp_as_proxy lv px m r r' : FwdResp lv px m r r' -> GwResp lv px m r r'.
Proof. intros []. constructor; auto. Qed.
(** A proxy signs every message with Via; a gateway may leave a response
    unsigned. *)
Theorem proxy_signs lv px m r r' : FwdResp lv px m r r' -> field_values s_via_n (rsp_fields r') <> [].
Proof. intros F E. destruct (fr_via _ _ _ _ _ F) as (old & _ & own & V & _). rewrite E in V. destruct old; discriminate V. Qed.
Theorem gateway_unsigned lv px : exists r r', GwResp lv px s_GET r r' /\ field_values s_via_n (rsp_fields r') = [] /\ ~ FwdResp lv px s_GET r r'.
Proof.
  set (r := mkResponse (1, 1) 204 [] [] [] []). exists r, r. assert (V : field_values s_via_n (rsp_fields r) = []) by reflexivity.
  split; [|split; [exact V|intros F; exact (proxy_signs _ _ _ _ _ F V)]]. constructor.
  - reflexivity.
  - split; [intros o []|]. split; [intros n []|]. intros n _. left. reflexivity.
  - right. left. split; [reflexivity|intros []].
  - constructor; cbn; auto; intros; try discriminate; auto.
Qed.

(** ** Tunnel (§3.7, §9.3.6)

    One direction: what came in, what went out; when it has closed,
    nothing is held back.  It is no party to the communication: there is
    nothing it may change, sign, count or reject. *)
Definition Tunnel (closed : bool) (came went : bytes) : Prop := exists held, came = went ++ held /\ (closed = true -> held = []).
Theorem tunnel_blind p q q' y went : Reads p q q' -> Tunnel true (ser q ++ y) went -> exists c, spec p went = OAccept q' y c.
Proof. intros R (held & E & H). rewrite (H eq_refl), app_nil_r in E. rewrite <- E. apply R. Qed.
Theorem tunnel_chain came mid went : Tunnel true came mid -> Tunnel true mid went -> went = came.
Proof. intros (h1 & -> & H1) (h2 & -> & H2). rewrite H1, H2, !app_nil_r by reflexivity. reflexivity. Qed.

(** ** Interception

    Not chosen by the client, and no different from an attacker on the
    path (§3.7).  For an https resource it is no authority without a
    certificate for the origin, and a client that checks does not send it
    the request; for http the client has nothing to check. *)
Section Interception.
Context {Addr Cert : Type} (W : world Addr Cert).
Theorem intercepted_https ch o s : o_scheme o = Https -> ~ Acceptable W ch o ->
  ~ Authoritative W ch o /\ ~ MaySend Should W (Automated true true) s ch o.
Proof.
  intros H N. split.
  - unfold Authoritative. rewrite H. intros [(k & K & V) _]. apply N. exists k. auto.
  - intros M. exact (N (send_needs_identity W s ch o M H)).
Qed.
Theorem intercepted_http lv a s ch o : o_scheme o = Http -> MaySend lv W a s ch o.
Proof. intros H X. congruence. Qed.
End Interception.

(** ** Where a client directs a request (§7.3) *)
Inductive hop_to := HCache | HProxy (at_uri : bytes) | HOrigin (o : origin).
Record routing := mkRouting {
  rt_cached : uref -> bool;             (* its cache can satisfy the request *)
  rt_proxy : uref -> option bytes       (* the proxy configured for this URI *)
}.
Inductive NextHop (rt : routing) (u : uref) : hop_to -> Prop :=
| NH_cache : rt_cached rt u = true -> NextHop rt u HCache
| NH_proxy p : rt_proxy rt u = Some p -> NextHop rt u (HProxy p)
| NH_origin o : rt_proxy rt u = None -> origin_of u = Some o -> NextHop rt u (HOrigin o).
Definition next_hop (rt : routing) (u : uref) : option hop_to :=
  if rt_cached rt u then Some HCache else match rt_proxy rt u with Some p => Some (HProxy p) | None => option_map HOrigin (origin_of u) end.
Theorem next_hop_ok rt ui u : HttpUri ui u -> exists h, next_hop rt u = Some h /\ NextHop rt u h.
Proof.
  intros H. unfold next_hop. destruct (rt_cached rt u) eqn:C; [eauto using NextHop|]. destruct (rt_proxy rt u) as [p|] eqn:P; [eauto using NextHop|].
  destruct (http_ident ui u H) as (i & I). apply ident_origin in I. rewrite I. cbn. eauto using NextHop.
Qed.
(** The form of the request-target goes with the next hop. *)
Definition hop_dest (h : hop_to) : option dest := match h with HCache => None | HProxy _ => Some ToProxy | HOrigin _ => Some ToOrigin end.
(** Whatever route is taken, the origin server finds the target the
    client meant: [HFRouted.direct_target], [HFRouted.chain_target]. *)
Theorem any_route rt h d cx l w u q q' q'' : NextHop rt u h -> hop_dest h = Some d -> Sends d w u q -> SchemeOf cx u ->
  match h with HProxy _ => Leads l /\ Hops l q q' | _ => q' = q end -> req_sim q' q'' ->
  exists v, target_of cx q'' = Some v /\ SameTarget (req_method q) (meant w (req_method q) u) v /\ HttpUri false v.
Proof.
  intros _ D S C K R. destruct h; [discriminate D| |]; injection D as <-.
  - destruct K as [K1 K2]. exact (chain_target cx l w u q q' q'' S K1 K2 R C).
  - subst q'. exact (direct_target cx w u q q'' S R C).
Qed.

(** ** Host names that are not fully qualified (§7.7) *)
Record naming := mkNaming {
  nm_full : bytes -> bool;       (* the name is fully qualified: what the proxy knows of names *)
  nm_domain : bytes              (* its own domain *)
}.
Definition with_domain (n : naming) (u : uref) : uref :=
  match u_auth u with
  | Some a => let x := parse_auth a in
              mkRef (u_sch u) (Some (print_hp (a_host x ++ x2e :: nm_domain n) (a_port x))) (u_path u) (u_qry u) (u_frag u)
  | None => u
  end.
Definition retarget (t : bytes) (q : request) : request := mkRequest (req_method q) t (req_version q) (req_fields q) (req_body q) (req_trailers q).

Inductive Completed (n : naming) (q : request) : request -> Prop :=
| Cm_as_is : Completed n q q
| Cm_domain a : let u := parse_ref (req_target q) in HttpUri true u -> u_auth u = Some a -> kind_of (a_host (parse_auth a)) = KName ->
    nm_full n (a_host (parse_auth a)) = false -> HttpUri false (with_domain n u) ->
    Completed n q (retarget (print_ref (with_domain n u)) q).
(** A proxy that completes names forwards as if the completed URI had
    been asked for. *)
Definition FwdNamed (lv : level) (px : proxy) (n : naming) (q q' : request) : Prop := exists q0, Completed n q q0 /\ FwdReq lv px q0 q'.

(** A fully qualified name, an address, and every path and query stay. *)
Theorem full_name_kept lv px n q q' a : FwdNamed lv px n q q' -> u_auth (parse_ref (req_target q)) = Some a ->
  nm_full n (a_host (parse_auth a)) = true \/ kind_of (a_host (parse_auth a)) <> KName -> FwdReq lv px q q'.
Proof. intros (q0 & C & F) A H. destruct C as [|b u _ B K N _]; [exact F|]. exfalso. subst u. assert (b = a) as -> by congruence. destruct H; congruence. Qed.
Theorem completed_rest n q q0 : Completed n q q0 -> let u := parse_ref (req_target q) in let u0 := parse_ref (req_target q0) in
  u_sch u0 = u_sch u /\ u_path u0 = u_path u /\ u_qry u0 = u_qry u /\ req_method q0 = req_method q /\ req_fields q0 = req_fields q /\ req_body q0 = req_body q.
Proof.
  intros C. destruct C as [|a u H A K N V]; cbv zeta; [auto 10|]. cbn [retarget req_target req_method req_fields req_body].
  rewrite (parse_print _ (http_uwf _ _ V)). unfold with_domain. rewrite A. cbn. auto 10.
Qed.
(** Host follows the completed name. *)
Theorem completed_host lv px n q q' a h p : FwdNamed lv px n q q' -> HttpUri false (parse_ref (req_target q)) -> u_frag (parse_ref (req_target q)) = None ->
  u_auth (parse_ref (req_target q)) = Some a -> parse_auth a = mkAuth None h p ->
  field_values s_host (req_fields q') = [print_hp h p] \/ (nm_full n h = false /\ field_values s_host (req_fields q') = [print_hp (h ++ x2e :: nm_domain n) p]).
Proof.
  intros (q0 & C & F) V0 FR A P. destruct C as [|b u H B K N V].
  - left. apply (fq_host _ _ _ _ F). rewrite (uri_authority_uri false _ V0 FR). unfold host_port. rewrite A, P. reflexivity.
  - right. subst u. assert (b = a) as -> by congruence. rewrite P in *. cbn [a_host a_port] in *. split; [exact N|].
    apply (fq_host _ _ _ _ F). cbn [retarget req_target]. pose proof (parse_print _ (http_uwf _ _ V)) as R.
    rewrite (uri_authority_uri false); [|rewrite R; exact V|rewrite R; unfold with_domain; rewrite A; exact FR].
    rewrite R. destruct V as [_ (b & B' & O & _ & U) _ _]. unfold with_domain in *. rewrite A, P in *. cbn [u_auth a_host a_port] in *. injection B' as <-.
    unfold host_port. cbn [u_auth]. f_equal. rewrite <- (print_parse_auth (print_hp _ p)) at 3. unfold print_auth. rewrite (U eq_refl). reflexivity.
Qed.

(** ** Reading Via (§7.6.3) *)

(** received-by of a member. *)
Definition via_rcv (e : bytes) : option bytes :=
  match split_first SP e with Some (_, r) => Some (match split_first SP r with Some (n, _) => n | None => r end) | None => None end.
(** Without a port it may be taken as the default one of the received
    protocol, or as unknown. *)
Inductive ViaPort (sc : scheme) (e : bytes) : option nat -> Prop :=
| VP_given h d : via_rcv e = Some (print_hp h (Some d)) -> HostText h -> Digits d -> ViaPort sc e (Some (port_num sc (Some d)))
| VP_default h : via_rcv e = Some h -> snd (split_hp h) = None -> ViaPort sc e (Some (port_of_scheme sc))
| VP_unknown h : via_rcv e = Some h -> snd (split_hp h) = None -> ViaPort sc e None.

(** *** A portal through a firewall *)
Record portal := mkPortal {
  po_enabled : bool;             (* explicitly enabled to tell the hosts inside *)
  po_inside : bytes -> bool;     (* received-by of a host inside *)
  po_pseudonym : bytes -> bytes
}.
Definition PortalOk (lv : level) (po : portal) (sent : list bytes) : Prop :=
  lv = Should -> po_enabled po = false -> forall e h, In e sent -> via_rcv e = Some h -> po_inside po h = false.
Definition hide (po : portal) (e : bytes) : bytes :=
  match split_first SP e with
  | Some (pr, r) =>
      match split_first SP r with
      | Some (n, c) => pr ++ SP :: (if po_inside po n then po_pseudonym po n else n) ++ SP :: c
      | None => pr ++ SP :: (if po_inside po r then po_pseudonym po r else r)
      end
  | None => e
  end.
(** Its pseudonyms are words, and tell no host inside. *)
Definition PseudoOk (po : portal) : Prop := forall h, ~ In SP (po_pseudonym po h) /\ po_inside po (po_pseudonym po h) = false.

Lemma split_first_nosep sep u l r : split_first sep u = Some (l, r) -> ~ In sep l.
Proof.
  revert l r. induction u as [|b u IH]; intros l r E; [discriminate E|]. cbn [split_first] in E. destruct (byte_eqb b sep) eqn:B.
  - injection E as <- <-. intros [].
  - destruct (split_first sep u) as [[l' r']|]; [|discriminate E]. injection E as <- <-. intros [->|I]; [|exact (IH _ _ eq_refl I)].
    apply not_true_iff_false in B. apply B, byte_eqb_eq. reflexivity.
Qed.
Lemma split_none_nosep sep u : split_first sep u = None -> ~ In sep u.
Proof.
  induction u as [|b u IH]; intros E; [intros []|]. cbn [split_first] in E. destruct (byte_eqb b sep) eqn:B; [discriminate E|].
  destruct (split_first sep u) as [[? ?]|]; [discriminate E|]. intros [->|I]; [|exact (IH eq_refl I)]. apply not_true_iff_false in B. apply B, byte_eqb_eq. reflexivity.
Qed.
Lemma hide_member po e : PseudoOk po -> via_proto (hide po e) = via_proto e /\ forall h, via_rcv (hide po e) = Some h -> po_inside po h = false.
Proof.
  intros P. unfold hide, via_proto. destruct (split_first SP e) as [[pr r]|] eqn:E.
  2:{ rewrite E. split; [reflexivity|]. unfold via_rcv. rewrite E. discriminate. }
  pose proof (split_first_nosep _ _ _ _ E) as NP. unfold via_rcv. destruct (split_first SP r) as [[n c]|] eqn:R.
  - pose proof (split_first_nosep _ _ _ _ R) as NN. rewrite !(split_first_here SP pr) by exact NP. split; [reflexivity|]. intros h.
    destruct (po_inside po n) eqn:I; rewrite split_first_here by (exact NN || apply P); intros H; injection H as <-; [apply P|exact I].
  - pose proof (split_none_nosep _ _ R) as NN. rewrite !(split_first_here SP pr) by exact NP. split; [reflexivity|]. intros h.
    destruct (po_inside po r) eqn:I; rewrite split_first_absent by (exact NN || apply P); intros H; injection H as <-; [apply P|exact I].
Qed.
(** Hiding them all is an edit of Via a proxy may make, and is enough. *)
Theorem hide_ok lv org po l : PseudoOk po -> ViaEdit lv org l (map (hide po) l) /\ PortalOk lv po (map (hide po) l).
Proof.
  intros P. split.
  - enough (H : forall d, ViaEdit lv org (d ++ l) (d ++ map (hide po) l)) by exact (H []). induction l as [|e l IH]; intros d; [apply VE_same|]. cbn [map].
    apply (VE_edit lv org e (hide po e)); [apply hide_member; exact P|]. specialize (IH (d ++ [hide po e])). rewrite <- !app_assoc in IH. exact IH.
  - intros _ _ e h I R. apply in_map_iff in I as (x & <- & _). exact (proj2 (hide_member po x P) h R).
Qed.

(** ** Examples *)
Definition ex_portal : portal := mkPortal false (fun h => bytes_eqb h [x69; x6e]) (fun _ => [x78]).
Example hide_example : hide ex_portal [x31; x2e; x31; SP; x69; x6e] = [x31; x2e; x31; SP; x78] /\ PseudoOk ex_portal.
Proof. split; [reflexivity|]. intros h. split; [intros [E|[]]; discriminate E|reflexivity]. Qed.
(** "http://h/" becomes "http://h.d/". *)
Definition ex_naming : naming := mkNaming (fun h => existsb (byte_eqb x2e) h) [x64].
Example completed_example : exists q0, Completed ex_naming via_q q0 /\ req_target q0 = [x68; x74; x74; x70; x3a; x2f; x2f; x68; x2e; x64; x2f].
Proof.
  eexists. split; [apply (Cm_domain ex_naming via_q [x68]); try (vm_compute; reflexivity)|vm_compute; reflexivity].
  - constructor; [exists Grammar.s_http, Http; split; vm_compute; reflexivity| |apply matchb_spec; vm_compute; reflexivity|exact I].
    exists [x68]. split; [vm_compute; reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; auto]].
    constructor; [exact I|apply matchb_spec; vm_compute; reflexivity|exact I].
  - constructor; [exists Grammar.s_http, Http; split; vm_compute; reflexivity| |apply matchb_spec; vm_compute; reflexivity|exact I].
    exists [x68; x2e; x64]. split; [vm_compute; reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; auto]].
    constructor; [exact I|apply matchb_spec; vm_compute; reflexivity|exact I].
Qed.
