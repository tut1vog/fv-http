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
  ClientReq SenderRules HFContext HFConditional HFProcessing HFStatus HFMethod HFClient HFTurn HFProxy HFVia HFTrip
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
Theorem intercepted_https au ch o s : au_check au = true -> o_scheme o = Https -> ~ Acceptable W ch o ->
  ~ Authoritative W ch o /\ ~ MaySend Should W (Automated au) s ch o.
Proof.
  intros C H N. split.
  - unfold Authoritative. rewrite H. intros [(k & K & V) _]. apply N. exists k. auto.
  - intros M. exact (N (send_needs_identity W au s ch o C M H)).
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
  match h with HProxy _ => Leads l (req_target q) /\ Hops l q q' | _ => q' = q end -> req_sim q' q'' ->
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
    nm_full n (a_host (parse_auth a)) = false -> matches reg_name (nm_domain n) -> HttpUri false (with_domain n u) ->
    Completed n q (retarget (print_ref (with_domain n u)) q).
(** A proxy that completes names forwards as if the completed URI had
    been asked for. *)
Definition FwdNamed (lv : level) (px : proxy) (n : naming) (q q' : request) : Prop := exists q0, Completed n q q0 /\ FwdReq lv px q0 q'.

(** A fully qualified name, an address, and every path and query stay. *)
Theorem full_name_kept lv px n q q' a : FwdNamed lv px n q q' -> u_auth (parse_ref (req_target q)) = Some a ->
  nm_full n (a_host (parse_auth a)) = true \/ kind_of (a_host (parse_auth a)) <> KName -> FwdReq lv px q q'.
Proof. intros (q0 & C & F) A H. destruct C as [|b u _ B K N _ _]; [exact F|]. exfalso. subst u. assert (b = a) as -> by congruence. destruct H; congruence. Qed.
Theorem completed_rest n q q0 : Completed n q q0 -> let u := parse_ref (req_target q) in let u0 := parse_ref (req_target q0) in
  u_sch u0 = u_sch u /\ u_path u0 = u_path u /\ u_qry u0 = u_qry u /\ req_method q0 = req_method q /\ req_fields q0 = req_fields q /\ req_body q0 = req_body q.
Proof.
  intros C. destruct C as [|a u H A K N _ V]; cbv zeta; [auto 10|]. cbn [retarget req_target req_method req_fields req_body].
  rewrite (parse_print _ (http_uwf _ _ V)). unfold with_domain. rewrite A. cbn. auto 10.
Qed.
(** Host follows the completed name. *)
Theorem completed_host lv px n q q' a h p : FwdNamed lv px n q q' -> HttpUri false (parse_ref (req_target q)) -> u_frag (parse_ref (req_target q)) = None ->
  u_auth (parse_ref (req_target q)) = Some a -> parse_auth a = mkAuth None h p ->
  field_values s_host (req_fields q') = [print_hp h p] \/ (nm_full n h = false /\ field_values s_host (req_fields q') = [print_hp (h ++ x2e :: nm_domain n) p]).
Proof.
  intros (q0 & C & F) V0 FR A P. destruct C as [|b u H B K N _ V].
  - left. apply (fq_host _ _ _ _ F). rewrite (uri_authority_uri false _ V0 FR). unfold host_port. rewrite A, P. reflexivity.
  - right. subst u. assert (b = a) as -> by congruence. rewrite P in *. cbn [a_host a_port] in *. split; [exact N|].
    apply (fq_host _ _ _ _ F). cbn [retarget req_target]. pose proof (parse_print _ (http_uwf _ _ V)) as R.
    rewrite (uri_authority_uri false); [|rewrite R; exact V|rewrite R; unfold with_domain; rewrite A; exact FR].
    rewrite R. destruct V as [_ (b & B' & O & _ & U) _ _]. unfold with_domain in *. rewrite A, P in *. cbn [u_auth a_host a_port] in *. injection B' as <-.
    unfold host_port. cbn [u_auth]. f_equal. rewrite <- (print_parse_auth (print_hp _ p)) at 3. unfold print_auth. rewrite (U eq_refl). reflexivity.
Qed.

(** *** What a chain of such proxies changes (HF-F33)

    [NamedHops]: each proxy may complete the name, then forwards by its
    own routing.  It is [Hops] when no name is completed
    ([named_reduces]).  Otherwise the origin server finds the URI the
    client meant with one or more domains added to its host
    ([named_target]); scheme, port, path, query and method are the same
    ([added_rest]).  [HFRouted.chain_target] speaks of [Hops] only.

    Whether the longer name is the same resource is for name resolution
    and the application: [SameByName] is an assumption, and with it the
    resource is the one the client named ([named_resource]). *)
Inductive NamedHops : list (proxy * naming) -> request -> request -> Prop :=
| NHp_last lv px n q q0 q1 q2 : Completed n q q0 -> FwdReq lv px q0 q1 -> px_next px (req_target q0) = false -> req_sim q1 q2 -> NamedHops [(px, n)] q q2
| NHp_cons lv px n l q q0 q1 q2 q3 : Completed n q q0 -> FwdReq lv px q0 q1 -> px_next px (req_target q0) = true -> req_sim q1 q2 -> NamedHops l q2 q3 ->
    NamedHops ((px, n) :: l) q q3.

Definition Settled (n : naming) (h : bytes) : Prop := nm_full n h = true \/ kind_of h <> KName.
Lemma settled_same n q q0 a : Completed n q q0 -> u_auth (parse_ref (req_target q)) = Some a -> Settled n (a_host (parse_auth a)) -> q0 = q.
Proof. intros C A H. destruct C as [|b u _ B K N _ _]; [reflexivity|]. exfalso. subst u. assert (b = a) as -> by congruence. destruct H; congruence. Qed.
Theorem named_reduces l q q' : NamedHops l q q' -> forall a, u_auth (parse_ref (req_target q)) = Some a -> Forall (fun x => Settled (snd x) (a_host (parse_auth a))) l ->
  Leads (map fst l) (req_target q) /\ Hops (map fst l) q q'.
Proof.
  induction 1 as [lv px n q q0 q1 q2 C F N R|lv px n l q q0 q1 q2 q3 C F N R K IH]; intros a A G; inversion G as [|? ? G1 G2]; subst; cbn [snd] in G1;
    pose proof (settled_same n q q0 a C A G1) as ->.
  - split; [exact N|]. eapply Hp_cons; [exact F|exact R|constructor].
  - assert (T : req_target q2 = req_target q) by (rewrite <- (proj1 (proj2 R)), (fq_target _ _ _ _ F); unfold next_target; rewrite N; reflexivity).
    rewrite <- T in A. destruct (IH a A G2) as [L H]. rewrite T in L. split; [|eapply Hp_cons; eassumption].
    destruct K; (split; [exact N|exact L]).
Qed.

Definition add_domain (n : naming) (i : ident) : ident :=
  mkIdent (mkOrigin (o_scheme (i_origin i)) (o_host (i_origin i) ++ x2e :: host_norm (nm_domain n)) (o_port (i_origin i))) (i_path i) (i_query i).
Inductive Added : list (proxy * naming) -> ident -> ident -> Prop :=
| Ad_nil i : Added [] i i
| Ad_keep x l i j : Added l i j -> Added (x :: l) i j
| Ad_domain x l i j h : o_host (i_origin i) = host_norm h -> nm_full (snd x) h = false -> kind_of h = KName -> Added l (add_domain (snd x) i) j -> Added (x :: l) i j.
Theorem added_rest l i j : Added l i j -> o_scheme (i_origin j) = o_scheme (i_origin i) /\ o_port (i_origin j) = o_port (i_origin i) /\ i_path j = i_path i /\ i_query j = i_query i /\
  exists ds, incl ds (map (fun x => nm_domain (snd x)) l) /\ o_host (i_origin j) = o_host (i_origin i) ++ flat_map (fun d => x2e :: host_norm d) ds /\ (ds = [] -> j = i).
Proof.
  induction 1 as [i|x l i j _ (A & B & C & D & ds & I & H & N)|x l i j h _ _ _ _ (A & B & C & D & ds & I & H & N)].
  - repeat (split; [reflexivity|]). exists []. split; [intros ? []|]. split; [symmetry; apply app_nil_r|reflexivity].
  - repeat (split; [assumption|]). exists ds. split; [intros d X; right; exact (I d X)|auto].
  - repeat (split; [assumption|]). exists (nm_domain (snd x) :: ds). split; [intros d [<-|X]; [left; reflexivity|right; exact (I d X)]|].
    split; [rewrite H; cbn [add_domain i_origin o_host flat_map]; rewrite <- app_assoc; reflexivity|discriminate].
Qed.

Lemma host_norm_domain h d : PctOk h -> host_norm (h ++ x2e :: d) = host_norm h ++ x2e :: host_norm d.
Proof. intros P. unfold host_norm, pnorm. rewrite (items_app _ _ P), items_lit by discriminate. rewrite map_app, flat_map_app. reflexivity. Qed.
Lemma name_nocolon h : matches uri_host h -> kind_of h = KName -> ~ In x3a h.
Proof.
  intros M K. pose proof (kind_ok h M) as T. rewrite K in T. apply (no_char x3a reg_name); [reflexivity|exact T].
Qed.
Lemma domain_read n h p : matches uri_host h -> kind_of h = KName -> matches reg_name (nm_domain n) -> match p with Some d => matches port d | None => True end ->
  parse_auth (print_hp (h ++ x2e :: nm_domain n) p) = mkAuth None (h ++ x2e :: nm_domain n) p.
Proof.
  intros M K D P. apply parse_hp.
  - apply notin_app; [apply (no_char x40 uri_host); [reflexivity|exact M]|]. intros [E|I]; [discriminate E|]. revert I. apply (no_char x40 reg_name); [reflexivity|exact D].
  - left. apply notin_app; [exact (name_nocolon h M K)|]. intros [E|I]; [discriminate E|]. revert I. apply (no_char x3a reg_name); [reflexivity|exact D].
  - destruct p; [apply digits_port; exact P|exact I].
Qed.
Lemma completed_ident ui n u i a : HttpUri ui u -> ident_of u = Some i -> u_auth u = Some a -> kind_of (a_host (parse_auth a)) = KName -> matches reg_name (nm_domain n) ->
  ident_of (with_domain n u) = Some (add_domain n i) /\ o_host (i_origin i) = host_norm (a_host (parse_auth a)).
Proof.
  intros H I A K D. destruct H as [(s & sc & S & SC) (a' & A' & [_ HM HD] & _) _ _]. assert (a' = a) as -> by congruence.
  unfold ident_of, origin_of in I |- *. rewrite S, A, SC in I. injection I as <-. split; [|reflexivity].
  unfold with_domain. rewrite A. cbn [u_sch u_auth u_path u_qry]. rewrite S, SC, (domain_read n _ _ HM K D HD). cbn [a_host a_port].
  rewrite host_norm_domain by (apply (pct_rule_ok uri_host); [reflexivity|exact HM]). reflexivity.
Qed.

Lemma named_step n lv px t q q0 q1 q2 i : Completed n q q0 -> let v := parse_ref (req_target q) in
  HttpUri false v -> u_frag v = None -> meant true (req_method q) v = v -> req_method q <> s_CONNECT -> ident_of v = Some i ->
  FwdReq lv px q0 q1 -> req_sim q1 q2 -> t = req_target q0 ->
  let v0 := parse_ref t in Sends (next_dest px t) true v0 q2 /\ HttpUri false v0 /\ u_frag v0 = None /\ meant true (req_method q) v0 = v0 /\ req_method q2 = req_method q /\ u_sch v0 = u_sch v /\
  server_wide (req_method q) v0 = server_wide (req_method q) v /\ exists j, ident_of v0 = Some j /\ forall l k, Added l j k -> Added ((px, n) :: l) i k.
Proof.
  intros C v V FR M NC I F R ->. cbv zeta. assert (MM : req_method q2 = req_method q0) by (rewrite <- (proj1 R); exact (fq_method _ _ _ _ F)). destruct C as [|a u H A K N D V0].
  - split; [exact (sends_sim _ _ _ _ _ (forward_reads lv px q q1 F V FR M NC) R)|]. do 6 (split; [assumption || reflexivity|]). exists i. split; [exact I|]. intros l k X. apply Ad_keep. exact X.
  - cbn [retarget req_target req_method] in *. subst v. fold u in V, FR, M, I |- *. clearbody u. rewrite (parse_print _ (http_uwf _ _ V0)).
    assert (P : u_sch (with_domain n u) = u_sch u /\ u_path (with_domain n u) = u_path u /\ u_qry (with_domain n u) = u_qry u /\ u_frag (with_domain n u) = u_frag u) by (unfold with_domain; rewrite A; auto).
    destruct P as (P1 & P2 & P3 & P4).
    assert (SW : server_wide (req_method q) (with_domain n u) = server_wide (req_method q) u) by (unfold server_wide; rewrite P2, P3; reflexivity).
    assert (M0 : meant true (req_method q) (with_domain n u) = with_domain n u).
    { unfold meant in *. rewrite SW. destruct (true && server_wide (req_method q) u); [reflexivity|]. pose proof (f_equal u_path M) as E. cbn [u_path] in E.
      rewrite P1, P2, P3, P4. rewrite E. unfold with_domain. rewrite A. reflexivity. }
    pose proof (forward_reads lv px _ q1 F) as Y. cbn [retarget req_target req_method] in Y. rewrite (parse_print _ (http_uwf _ _ V0)) in Y.
    split; [apply (sends_sim _ _ _ q1); [apply Y; [exact V0|congruence|exact M0|exact NC]|exact R]|]. do 6 (split; [assumption || congruence|]).
    destruct (completed_ident _ n u i a H I A K D) as [J O]. exists (add_domain n i). split; [exact J|]. intros l k X. exact (Ad_domain (px, n) l i k _ O N K X).
Qed.

Lemma named_sends l q q' : NamedHops l q q' -> forall i, let v := parse_ref (req_target q) in
  HttpUri false v -> u_frag v = None -> meant true (req_method q) v = v -> req_method q <> s_CONNECT -> ident_of v = Some i ->
  exists u' j, Sends ToOrigin true u' q' /\ req_method q' = req_method q /\ u_sch u' = u_sch v /\ server_wide (req_method q) u' = server_wide (req_method q) v /\ meant true (req_method q) u' = u' /\ ident_of u' = Some j /\ Added l i j.
Proof.
  induction 1 as [lv px n q q0 q1 q2 C F N R|lv px n l q q0 q1 q2 q3 C F N R K IH]; intros i v V FR M NC I;
    destruct (named_step n lv px _ q q0 q1 q2 i C V FR M NC I F R eq_refl) as (S & V0 & FR0 & M0 & MM & SC & SW & j & J & AD); subst v; unfold next_dest in S; rewrite N in S.
  - exists (parse_ref (req_target q0)), j. repeat (split; [assumption|]). apply AD. constructor.
  - destruct (proxy_reads true _ q2 S) as (V2 & FR2 & M2 & [E2 W2] & C2). rewrite MM in *. rewrite M0 in E2, W2. destruct E2 as (j' & J1 & J2). assert (j' = j) as -> by congruence.
    destruct (IH j V2 FR2 M2 NC J2) as (u' & k & S' & MM' & SC' & SW' & M' & K' & AD'). exists u', k. split; [exact S'|]. split; [exact MM'|]. split; [exact (eq_trans SC' (eq_trans C2 SC))|]. split; [exact (eq_trans SW' (eq_trans (eq_sym W2) SW))|].
    split; [exact M'|]. split; [exact K'|]. exact (AD l k AD').
Qed.
Theorem named_target cx l w u i q q' q'' : Sends ToProxy w u q -> ident_of u = Some i -> NamedHops l q q' -> req_sim q' q'' -> SchemeOf cx u ->
  req_method q'' = req_method q /\ exists v j, target_of cx q'' = Some v /\ HttpUri false v /\ ident_of v = Some j /\ Added l i j /\ server_wide (req_method q) v = (w && server_wide (req_method q) u).
Proof.
  intros S I K R C. destruct (proxy_reads w u q S) as (V & FR & M & E & SC). destruct (same_ident _ _ _ _ _ I E) as [J W].
  destruct (named_sends l q q' K i V FR M (se_connect _ _ _ _ S) J) as (u' & j & S' & MM & SC' & SW & M' & J' & AD).
  assert (C' : SchemeOf cx u') by (intros s X; apply C; congruence). destruct (direct_target cx true u' q' q'' S' R C') as (v & T & E' & V').
  rewrite MM, M' in E'. split; [rewrite <- (proj1 R); exact MM|]. exists v, j. destruct E' as [(j' & J1 & J2) W']. repeat (split; [assumption || congruence|]). congruence.
Qed.
(** The two names are one resource, to the application: external. *)
Definition SameByName (nm : bool -> ident -> bytes) (l : list (proxy * naming)) (i : ident) : Prop := forall wide j, Added l i j -> nm wide j = nm wide i.
Theorem named_resource {St : Type} (A : app St) nm cx l w u i q q' q'' : Names A cx nm -> SameByName nm l i -> Sends ToProxy w u q -> ident_of u = Some i ->
  NamedHops l q q' -> req_sim q' q'' -> SchemeOf cx u -> a_target A q'' = nm (w && server_wide (req_method q) u) i.
Proof.
  intros N B S I K R C. destruct (named_target cx l w u i q q' q'' S I K R C) as (M & v & j & T & _ & J & AD & W). rewrite (N _ _ _ T J), M, W. apply B. exact AD.
Qed.
(** The condition is needed: an application may keep the two apart. *)
Theorem name_may_differ px n i : kind_of (o_host (i_origin i)) = KName -> host_norm (o_host (i_origin i)) = o_host (i_origin i) -> nm_full n (o_host (i_origin i)) = false ->
  ~ SameByName (fun _ j => o_host (i_origin j)) [(px, n)] i.
Proof.
  intros K H N B. specialize (B false (add_domain n i) (Ad_domain (px, n) [] i _ _ (eq_sym H) N K (Ad_nil _))). cbn [add_domain i_origin o_host] in B.
  apply (f_equal (@length byte)) in B. rewrite length_app in B. cbn [length] in B. lia.
Qed.

(** ** Reading Via (§7.6.3)

    A member is read by [HFVia]: any white space, any protocol, with or
    without a comment. *)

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
(** A host inside is told by its pseudonym, and what its comment says goes
    with it; the other members stay as they are written. *)
Definition hide (po : portal) (e : bytes) : bytes :=
  match via_rcv e with
  | Some n => if po_inside po n then via_text (via_proto e) (po_pseudonym po n) None else e
  | None => e
  end.
(** What it writes instead is a received-by, and tells no host inside. *)
Definition PseudoOk (po : portal) : Prop := forall h, matches received_by (po_pseudonym po h) /\ po_inside po (po_pseudonym po h) = false.

Lemma word_ink e : Forall (fun b => ink b = true) (word e).
Proof. unfold word. induction e as [|b e IH]; [constructor|]. cbn [span]. destruct (ink b) eqn:I; [|constructor]. destruct (span ink e). constructor; assumption. Qed.
Lemma hide_member po e : PseudoOk po -> via_proto (hide po e) = via_proto e /\ forall h, via_rcv (hide po e) = Some h -> po_inside po h = false.
Proof.
  intros P. unfold hide. destruct (via_rcv e) as [n|] eqn:R; [|split; [reflexivity|congruence]]. destruct (po_inside po n) eqn:I; [|split; [reflexivity|congruence]].
  destruct (P n) as [M O]. destruct (by_ink _ M) as [N K]. unfold via_text. rewrite app_nil_r. set (b := po_pseudonym po n) in *.
  assert (S : Starts b) by (rewrite <- (app_nil_r b); apply ink_starts; assumption).
  destruct (word_blank (via_proto e) [SP] b (word_ink e) ltac:(discriminate) ltac:(repeat constructor) S) as [E1 E2]. cbn [List.app] in E1, E2.
  split; [exact E1|]. intros h. unfold via_rcv. rewrite E2, (proj1 (word_end b K)). intros H. destruct b; [discriminate H|]. injection H as <-. exact O.
Qed.
(** A legal member, however it is spaced and with or without a comment, is
    a legal one again, for the same protocol. *)
Theorem hide_legal po p b c e : PseudoOk po -> ViaMember p b c e -> exists b' c', ViaMember p b' c' (hide po e) /\ po_inside po b' = false.
Proof.
  intros P M. unfold hide. destruct (via_reads _ _ _ _ M) as (-> & -> & _). destruct (po_inside po b) eqn:I; [|eauto].
  exists (po_pseudonym po b), None. split; [|apply P]. apply via_text_member; [destruct M; assumption|apply P|exact Logic.I].
Qed.
(** The port read depends on the member and not on its spelling. *)
Theorem via_port_same sc p b c e x : ViaMember p b c e -> (ViaPort sc e x <-> ViaPort sc (via_text p b c) x).
Proof.
  intros M. destruct (via_same_reading _ _ _ _ M) as (_ & R & _).
  split; intros [h d V H D|h V H|h V H]; first [rewrite R in V|rewrite <- R in V]; econstructor; eassumption.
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
Proof. split; [vm_compute; reflexivity|]. intros h. split; [apply matchb_spec; vm_compute; reflexivity|reflexivity]. Qed.
(** "http://h/" becomes "http://h.d/". *)
Definition ex_naming : naming := mkNaming (fun h => existsb (byte_eqb x2e) h) [x64].
Example completed_example : exists q0, Completed ex_naming via_q q0 /\ req_target q0 = [x68; x74; x74; x70; x3a; x2f; x2f; x68; x2e; x64; x2f].
Proof.
  eexists. split; [apply (Cm_domain ex_naming via_q [x68]); try (vm_compute; reflexivity)|vm_compute; reflexivity].
  - constructor; [exists Grammar.s_http, Http; split; vm_compute; reflexivity| |apply matchb_spec; vm_compute; reflexivity|exact I].
    exists [x68]. split; [vm_compute; reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; auto]].
    constructor; [exact I|apply matchb_spec; vm_compute; reflexivity|exact I].
  - apply matchb_spec. vm_compute. reflexivity.
  - constructor; [exists Grammar.s_http, Http; split; vm_compute; reflexivity| |apply matchb_spec; vm_compute; reflexivity|exact I].
    exists [x68; x2e; x64]. split; [vm_compute; reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; auto]].
    constructor; [exact I|apply matchb_spec; vm_compute; reflexivity|exact I].
Qed.
