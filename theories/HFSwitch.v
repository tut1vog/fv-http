(** * HF-II-F, leaving HTTP: Upgrade and CONNECT (HF91, HF92; RFC 9110 §7.8, §9.3.6)

    [Server.server_ok] and [HFStatus.InterimOk] check the shape of a 101
    and that it names what was offered.  What was missing is what the
    switch means:

    - [Protocol]: a member of Upgrade, a name and perhaps a version;
      [protocol_read]; [SameProtocol]: names without regard to case;
    - [upgrades]: what a server supports and prefers, and the facts about
      the protocols themselves: their layers, and whether they can honour
      a request; [UpgradesOk]: any protocol can honour an OPTIONS;
    - [UpgradeOk]: the duties of a server towards Upgrade in every answer;
    - [SwitchTurn]: a whole switch, with the request answered in the new
      protocol; [switch_exists], [switch_answers], [switch_honoured];
    - [ConnectFor]: the target of a CONNECT for a URI, always with a port
      ([connect_port]); [port_guard]: the policy of a proxy for ports
      ([unsafe_refused]).

    How long a tunnel lasts and what is done with the octets left in it
    is a matter of connections: HF-III. *)

From Stdlib Require Import List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq SenderRules
  HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFClient HFUri HFResource HFOrigin HFTargetUri HFProxy
  HFVia HFSyntax HFTurn HFCheck HFField HFMedia HFValidator HFAuth HFAccess HFRequestFields HFAccept HFVary HFReceive HFNegotiate HFNegotiated.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** The field *)
Record protocol := mkProtocol { pr_name : bytes; pr_version : option bytes }.
Definition protocol_ok (p : protocol) : Prop := matches token (pr_name p) /\ match pr_version p with Some v => matches token v | None => True end.
Definition protocol_text (p : protocol) : bytes := pr_name p ++ pre [x2f] (pr_version p).
Definition Protocol (p : protocol) (w : bytes) : Prop := protocol_ok p /\ w = protocol_text p.
Definition read_protocol (w : bytes) : protocol := match split_first x2f w with Some (n, v) => mkProtocol n (Some v) | None => mkProtocol w None end.
Lemma token_no_slash n : matches token n -> ~ In x2f n.
Proof. apply (no_char x2f token). vm_compute. reflexivity. Qed.
Theorem protocol_read p w : Protocol p w -> read_protocol w = p.
Proof.
  destruct p as [n v]. intros [[N V] ->]. unfold protocol_text, read_protocol. cbn [pr_name pr_version] in *. apply token_no_slash in N. destruct v as [v|]; cbn [pre].
  - cbn [List.app]. rewrite split_first_app by exact N. reflexivity.
  - rewrite app_nil_r. destruct (split_first x2f n) as [[a b]|] eqn:E; [|reflexivity]. exfalso. apply split_first_spec in E. apply N. rewrite E. apply in_or_app. right. left. reflexivity.
Qed.
Lemma protocol_solid p w : Protocol p w -> Solid COMMA w.
Proof.
  destruct p as [n v]. intros [[N V] ->]. unfold protocol_text. cbn [pr_name pr_version] in *. destruct v as [v|]; cbn [pre]; [|rewrite app_nil_r; exact (proj1 (solid_token n N))].
  destruct (solid_token n N) as [[(x & u & E & X) _ W] _]. destruct (solid_token v V) as [[_ (k & y & F & Y) W'] _]. split.
  - exists x, (u ++ [x2f] ++ v). rewrite E. auto.
  - exists (n ++ [x2f] ++ k), y. rewrite F, <- !app_assoc. auto.
  - apply whole_app; [exact W|]. apply whole_app; [apply whole_plain; [reflexivity|repeat constructor]|exact W'].
Qed.
Definition UpgradeField : list protocol -> list bytes -> Prop := ListField Protocol.
Definition UpgradeSent (ps : list protocol) (vs : list bytes) : Prop := UpgradeField ps vs /\ SentLines (fun w => exists p, Protocol p w) vs.
Theorem upgrade_read ps vs : UpgradeField ps vs -> map read_protocol (list_elems vs) = ps.
Proof. apply (field_reads Protocol protocol_solid). exact protocol_read. Qed.
Definition upgrade_value (ps : list protocol) : bytes := join_list (map protocol_text ps).
Theorem upgrade_written ps : Forall protocol_ok ps -> UpgradeSent ps [upgrade_value ps].
Proof. intros F. apply (field_written Protocol (fun w => exists p, Protocol p w) protocol_text). eapply Forall_impl; [|exact F]. intros p H. split; [split; auto|exists p; split; auto]. Qed.

(** "recipients SHOULD use case-insensitive comparison when matching each
    protocol-name": the name, not the version. *)
Definition SameProtocol (p o : protocol) : Prop := lower (pr_name p) = lower (pr_name o) /\ pr_version p = pr_version o.
Lemma same_text p o : SameProtocol p o -> lower (protocol_text p) = lower (protocol_text o).
Proof. intros [N V]. unfold protocol_text, lower in *. rewrite !map_app, N, V. reflexivity. Qed.

(** ** What the server can do *)
Record upgrades := mkUpgrades {
  ug_wants : request -> list protocol;            (* what it accepts now, best first: its own choice *)
  ug_layer : protocol -> nat;                     (* a fact: the layer of a protocol, the lowest first *)
  ug_honours : list protocol -> request -> Prop;  (* a fact: with these protocols the request keeps its meaning *)
  ug_http : list protocol -> bool                 (* a fact: they carry HTTP semantics *)
}.
Definition UpgradesOk (U : upgrades) : Prop :=
  (forall q, Forall protocol_ok (ug_wants U q)) /\ (forall ps q, req_method q = s_OPTIONS_c -> ug_honours U ps q).
Definition Offered (q : request) (p : protocol) : Prop := exists os o, UpgradeField os (field_values s_upgrade (req_fields q)) /\ In o os /\ SameProtocol p o.
Definition Ascending (U : upgrades) : list protocol -> Prop := StronglySorted (fun a b => ug_layer U a < ug_layer U b).

(** What one answer says.  A 101: the new protocols, all offered in a
    request that is not HTTP/1.0, from the lowest layer up, and only if
    they can honour the request.  A 426: all it would accept.  In another
    answer some of these may be advertised, best first. *)
Record UpgradeOk (U : upgrades) (q : request) (r : resp) : Prop := mkUpgradeOk {
  uo_101 : status r = 101 -> 1 <= snd (req_version q) /\ exists ps, ps <> [] /\ UpgradeSent ps (values s_upgrade r) /\ Forall (Offered q) ps /\ Ascending U ps /\ ug_honours U ps q;
  uo_426 : status r = 426 -> ug_wants U q <> [] /\ UpgradeSent (ug_wants U q) (values s_upgrade r);
  uo_other : status r <> 101 -> status r <> 426 -> values s_upgrade r = [] \/ exists f, UpgradeSent (filter f (ug_wants U q)) (values s_upgrade r);
  uo_option : values s_upgrade r <> [] -> In s_upgrade (conn_options (rfields r))
}.
(** Upgrade can be ignored: an answer that does not speak of it. *)
Theorem upgrade_ignored U q r : status r <> 101 -> status r <> 426 -> values s_upgrade r = [] -> UpgradeOk U q r.
Proof. intros A B C. constructor; intros; [contradiction|contradiction|left; exact C|contradiction]. Qed.
Lemma offered_names q ps : Forall (Offered q) ps -> forall p, In p ps -> In (lower (protocol_text p)) (elems_lower s_upgrade (req_fields q)).
Proof.
  intros F p I. destruct (proj1 (Forall_forall _ _) F p I) as (os & o & U & J & S). unfold elems_lower. rewrite (same_text p o S). apply in_map.
  pose proof (field_members Protocol protocol_solid _ _ U) as M. clear -M J. induction M as [|x w xs ws [_ ->] _ IH]; [destruct J|]. destruct J as [<-|J]; [left; reflexivity|right; exact (IH J)].
Qed.
Lemma sent_names ps vs : UpgradeSent ps vs -> list_elems vs = map protocol_text ps.
Proof. intros [F _]. pose proof (field_members Protocol protocol_solid _ _ F) as M. clear F. induction M as [|x w xs ws [_ ->] _ IH]; [reflexivity|]. cbn [map]. rewrite IH. reflexivity. Qed.
(** The check there was before follows from it. *)
Theorem switch_known U q r : UpgradeOk U q r -> status r = 101 -> forall u, In u (elems_lower s_upgrade (rfields r)) -> In u (elems_lower s_upgrade (req_fields q)).
Proof.
  intros X S u I. destruct (uo_101 _ _ _ X S) as (_ & ps & _ & F & O & _). unfold elems_lower in I. change (field_values s_upgrade (rfields r)) with (values s_upgrade r) in I. rewrite (sent_names _ _ F), map_map in I.
  apply in_map_iff in I as (p & <- & I). exact (offered_names q ps O p I).
Qed.

(** ** A whole switch (§7.8)

    After the 101 the server still owes an answer: it goes on "as if it
    had received its equivalent within the new protocol".  [Carried]: the
    same request but for the fields that concern this connection.  If the
    new protocols do not carry HTTP semantics, what follows is theirs. *)
Definition Carried (q q' : request) : Prop :=
  req_method q' = req_method q /\ req_target q' = req_target q /\ req_body q' = req_body q /\
  forall n, ~ In n (s_connection :: hop_known ++ conn_options (req_fields q)) -> field_values n (req_fields q') = field_values n (req_fields q).
Section Switch.
Context {St : Type} (A : app St) (L : local) (U : upgrades).
Inductive Outstanding (lv : level) (ps : list protocol) (s : St) (q : request) : St -> option resp -> Prop :=
| OU_http q' s' r : ug_http U ps = true -> Carried q q' -> Exchange A L lv s q' s' r -> Outstanding lv ps s q s' (Some r)
| OU_other s' : ug_http U ps = false -> Outstanding lv ps s q s' None.
(** What goes out over HTTP/1.1, [ls] and then the 101 [w], and the answer
    that follows. *)
Inductive SwitchTurn (lv : level) (s : St) (q : request) (ls : list response) (w : response) (ps : list protocol) (s' : St) (o : option resp) : Prop :=
| ST_switch : rsp_status w = 101 -> server_ok q (ls ++ [w]) = true -> UpgradeOk U q (to_resp w) -> UpgradeSent ps (field_values s_upgrade (rsp_fields w)) ->
    Outstanding lv ps s q s' o -> SwitchTurn lv s q ls w ps s' o.

Lemma sent_one ps ps' vs : UpgradeSent ps vs -> UpgradeSent ps' vs -> ps = ps'.
Proof. intros [F _] [G _]. rewrite <- (upgrade_read _ _ F). exact (upgrade_read _ _ G). Qed.
(** The connection is in the protocols named, all offered, in order, and
    they keep the meaning of the request. *)
Theorem switch_honoured lv s q ls w ps s' o : SwitchTurn lv s q ls w ps s' o ->
  ps <> [] /\ 1 <= snd (req_version q) /\ Forall (Offered q) ps /\ Ascending U ps /\ ug_honours U ps q /\ mode_after (req_method q) (to_resp w) = MSwitched (map (fun p => lower (protocol_text p)) ps).
Proof.
  intros [S _ X F _]. destruct (uo_101 _ _ _ X S) as (V & ps' & N & F' & O & AS & H). rewrite <- (sent_one ps ps' _ F F') in *. repeat (split; [assumption|]).
  unfold mode_after. cbn [to_resp status rfields]. rewrite S. cbn [Nat.eqb]. unfold elems_lower. rewrite (sent_names _ _ F), map_map. reflexivity.
Qed.
(** The request is not repeated and not forgotten: in protocols that carry
    HTTP, its one final answer is an answer of the exchange. *)
Theorem switch_answers lv s q ls w ps s' o : SwitchTurn lv s q ls w ps s' o -> ug_http U ps = true ->
  exists q' r, o = Some r /\ Carried q q' /\ Exchange A L lv s q' s' r.
Proof. intros [_ _ _ _ [q' s1 r _ C X|s1 E]] H; [eauto|congruence]. Qed.
(** An expectation is met first. *)
Theorem switch_continue lv s q ls w ps s' o : SwitchTurn lv s q ls w ps s' o -> expects q = true -> exists r, In r ls /\ rsp_status r = 100.
Proof.
  intros [S OK X _ _] E. unfold server_ok in OK. apply andb_true_iff in OK as [_ OK]. change (expects_continue q) with (expects q) in OK. rewrite E in OK.
  assert (NN : is_nil_list (elems_lower s_upgrade (req_fields q)) = false).
  { destruct (uo_101 _ _ _ X S) as (_ & ps' & N & _ & O & _). destruct ps' as [|p l]; [contradiction|]. pose proof (offered_names q _ O p (or_introl eq_refl)) as I. destruct (elems_lower _ _); [destruct I|reflexivity]. }
  rewrite NN in OK. cbn [andb negb] in OK. rewrite !existsb_app in OK. cbn [existsb] in OK. rewrite S in OK. cbn in OK. rewrite orb_true_r, orb_false_r in OK. cbn [negb orb] in OK.
  apply existsb_exists in OK as (r & I & R). exists r. split; [exact I|apply Nat.eqb_eq; exact R].
Qed.

(** *** It can be done *)
Definition switching (ps : list protocol) : response :=
  mkResponse (1, 1) 101 (B "Switching Protocols") [(B "Connection", s_upgrade); (B "Upgrade", upgrade_value ps)] [] [].
Definition continue : response := mkResponse (1, 1) 100 (B "Continue") [] [] [].
Lemma protocol_fit p : protocol_ok p -> Fit (protocol_text p).
Proof.
  destruct p as [n [v|]]; intros [N V]; unfold protocol_text; cbn [pr_name pr_version pre] in *; [|rewrite app_nil_r; exact (fit_token n N)].
  change (n ++ x2f :: v) with (n ++ [x2f] ++ v). apply fit_around; [exact (fit_token n N)| |exact (fit_token v V)]. repeat constructor; vm_compute; reflexivity.
Qed.
Lemma protocol_plain p : protocol_ok p -> plain_elem (protocol_text p).
Proof.
  assert (T : forall t, matches token t -> Forall (fun b => b <> COMMA /\ b <> x22 /\ is_sp_htab b = false) t).
  { intros t M. apply Forall_forall. intros b I. pose proof (proj1 (Forall_forall _ _) (token_all t M) b I) as X. cbn beta in X. repeat split; [intros ->; vm_compute in X; discriminate X|intros ->; vm_compute in X; discriminate X|]. apply not_true_iff_false. intros Y. destruct b; try discriminate Y; vm_compute in X; discriminate X. }
  destruct p as [n v]. intros [N V]. unfold protocol_text. cbn [pr_name pr_version] in *. split.
  - intros E. apply app_eq_nil in E as [-> _]. apply matchb_spec in N. discriminate N.
  - apply Forall_app. split; [exact (T n N)|]. destruct v as [v|]; [|constructor]. cbn [pre]. constructor; [repeat split; discriminate|exact (T v V)].
Qed.
Lemma upgrade_full ps : ps <> [] -> Forall protocol_ok ps -> full_line (upgrade_value ps) = true.
Proof.
  intros N F. destruct (join_list_elems (map protocol_text ps)) as [_ H]; [apply Forall_map; eapply Forall_impl; [|exact F]; exact protocol_plain|destruct ps; [contradiction|discriminate]|].
  unfold full_line. apply forallb_forall. intros u I. rewrite Forall_forall in H. specialize (H u I). destruct (trim u); [contradiction|reflexivity].
Qed.
Lemma switching_values ps n : field_values n (rsp_fields (switching ps)) = (if bytes_eqb s_connection n then [s_upgrade] else []) ++ (if bytes_eqb s_upgrade n then [upgrade_value ps] else []).
Proof. cbn [switching rsp_fields]. rewrite !fv_cons. change (lower (B "Connection")) with s_connection. change (lower (B "Upgrade")) with s_upgrade. destruct (bytes_eqb s_connection n), (bytes_eqb s_upgrade n); reflexivity. Qed.
Lemma switching_sent ps : Forall protocol_ok ps -> UpgradeSent ps (field_values s_upgrade (rsp_fields (switching ps))).
Proof. intros F. rewrite switching_values. exact (upgrade_written ps F). Qed.
Lemma switching_ok q ps : 1 <= snd (req_version q) -> ps <> [] -> Forall protocol_ok ps -> Forall (Offered q) ps -> one_ok q (switching ps) = true.
Proof.
  intros V N K O. pose proof (switching_sent ps K) as SE. pose proof (sent_names _ _ SE) as E. pose proof (switching_values ps) as FV.
  assert (UP : elems_lower s_upgrade (rsp_fields (switching ps)) = map (fun p => lower (protocol_text p)) ps) by (unfold elems_lower; rewrite E, map_map; reflexivity).
  assert (UN : is_nil_list (map (fun p => lower (protocol_text p)) ps) = false) by (destruct ps; [contradiction|reflexivity]).
  assert (OF : is_nil_list (elems_lower s_upgrade (req_fields q)) = false).
  { destruct ps as [|p l]; [contradiction|]. pose proof (offered_names q _ O p (or_introl eq_refl)) as I. destruct (elems_lower s_upgrade (req_fields q)); [contradiction|reflexivity]. }
  unfold one_ok. rewrite UP, UN, OF. cbn [switching rsp_status]. rewrite !andb_true_iff. repeat split; try reflexivity.
  - assert (FO : forallb field_ok (rsp_fields (switching ps)) = true).
    { cbn [switching rsp_fields forallb]. rewrite (fit_field (B "Upgrade")); [vm_compute; reflexivity|vm_compute; reflexivity|].
      apply fit_join; [destruct ps; [contradiction|discriminate]|]. apply Forall_map. eapply Forall_impl; [|exact K]. exact protocol_fit. }
    assert (T : tunnel (req_method q) 101 = true) by (unfold tunnel; rewrite (Nat.eqb_refl 101), orb_true_r; reflexivity).
    unfold rser_ok. rewrite FO. unfold rframe_ok, cl_fwd_ok, bodiless, no_cl. rewrite !FV. cbn [switching rsp_status]. rewrite T. reflexivity.
  - apply orb_true_iff. right. apply Nat.leb_le. exact V.
  - cbn [Nat.eqb negb orb andb]. apply forallb_forall. intros u I. apply in_map_iff in I as (p & <- & I). apply mem_In. exact (offered_names q ps O p I).
  - unfold sender_lists_ok. apply andb_true_iff. split; [|reflexivity]. unfold no_empty_elems. apply forallb_forall. intros n _. unfold list_lines_ok. rewrite FV. apply orb_true_iff. left.
    destruct (bytes_eqb s_connection n), (bytes_eqb s_upgrade n); cbn [List.app forallb]; rewrite ?(upgrade_full ps N K); reflexivity.
Qed.
(** Whenever protocols it wants were offered, in order and able to honour
    the request, the switch can be made, with the 100 first if one is
    expected; and the request is answered. *)
Theorem switch_exists lv s q ps : 1 <= snd (req_version q) -> ps <> [] -> Forall protocol_ok ps -> Forall (Offered q) ps -> Ascending U ps -> ug_honours U ps q ->
  (ug_http U ps = true -> exists s' r, Exchange A L lv s q s' r) ->
  exists ls s' o, SwitchTurn lv s q ls (switching ps) ps s' o.
Proof.
  intros V N K O AS H X. exists (if expects q then [continue] else []).
  assert (OU : exists s' o, Outstanding lv ps s q s' o).
  { destruct (ug_http U ps) eqn:E; [|exists s, None; apply OU_other; exact E]. destruct (X eq_refl) as (s' & r & Y). exists s', (Some r). apply (OU_http _ _ _ _ q); [exact E|repeat split|exact Y]. }
  destruct OU as (s' & o & OU). exists s', o. pose proof (switching_sent ps K) as SE. pose proof (switching_ok q ps V N K O) as OK. constructor; [reflexivity| | |exact SE|exact OU].
  - unfold server_ok. change (expects_continue q) with (expects q). destruct (expects q); cbn [List.app shape_ok forallb existsb]; rewrite OK; [|reflexivity]. cbn [andb].
    assert (C : one_ok q continue = true); [|rewrite C; cbn; rewrite orb_true_r; reflexivity].
    assert (T : bodiless (req_method q) 100 = true) by (unfold bodiless, no_body; change (is_1xx 100) with true; rewrite ?orb_true_r; reflexivity).
    unfold one_ok, rser_ok, rframe_ok. cbn [continue rsp_status]. rewrite T, (proj2 (Nat.leb_le _ _) V). unfold no_cl. rewrite ?orb_true_r. reflexivity.
  - constructor; [intros _; split; [exact V|]; exists ps; auto|discriminate|intros Y; exfalso; apply Y; reflexivity|]. intros _. vm_compute. left. reflexivity.
Qed.
End Switch.
(** One way to choose: the first protocol the server wants that was
    offered and can honour the request; one layer, so no order to keep. *)
Definition offeredb (q : request) (p : protocol) : bool :=
  existsb (fun o => bytes_eqb (lower (pr_name p)) (lower (pr_name o)) && match pr_version p, pr_version o with None, None => true | Some a, Some b => bytes_eqb a b | _, _ => false end)
    (map read_protocol (list_elems (field_values s_upgrade (req_fields q)))).
Theorem offeredb_ok q os p : UpgradeField os (field_values s_upgrade (req_fields q)) -> (offeredb q p = true <-> Offered q p).
Proof.
  intros F. unfold offeredb. rewrite (upgrade_read _ _ F), existsb_exists. split.
  - intros (o & I & E). exists os, o. split; [exact F|]. split; [exact I|]. apply andb_true_iff in E as [E1 E2]. apply bytes_eqb_eq in E1. split; [exact E1|]. destruct (pr_version p), (pr_version o); try discriminate E2; [apply bytes_eqb_eq in E2; congruence|reflexivity].
  - intros (os' & o & F' & I & S1 & S2). rewrite <- (upgrade_read _ _ F), (upgrade_read _ _ F'). exists o. split; [exact I|]. rewrite S1, S2, (proj2 (bytes_eqb_eq _ _) eq_refl). destruct (pr_version o); [apply bytes_eqb_eq|]; reflexivity.
Qed.

(** *** Examples *)
Definition up_q (m target : bytes) (offers : bytes) (expect : bool) : request :=
  mkRequest m target (1, 1) ([(B "Host", B "h.example"); (B "Connection", B "upgrade"); (B "Upgrade", offers)] ++ if expect then [(B "Expect", B "100-continue"); (B "Content-Length", B "1")] else []) (if expect then B "x" else []) [].
Definition tls : protocol := mkProtocol (B "TLS") (Some (B "1.0")).
Definition http11 : protocol := mkProtocol (B "HTTP") (Some (B "1.1")).
Definition socket : protocol := mkProtocol (B "websocket") None.
(** TLS lies below HTTP and carries it; a websocket carries something
    else, and has an answer only for GET, or for OPTIONS. *)
Definition ex_upgrades : upgrades := mkUpgrades (fun _ => [tls; http11; socket]) (fun p => if bytes_eqb (pr_name p) (pr_name tls) then 0 else 1)
  (fun ps q => ps = [tls; http11] \/ req_method q = s_GET \/ req_method q = s_OPTIONS_c) (fun ps => existsb (fun p => bytes_eqb (pr_name p) (B "HTTP")) ps).
Example ex_layers : let q := up_q s_GET (B "/") (B "HTTP/1.1, tls/1.0, WebSocket") false in
  UpgradesOk ex_upgrades /\ Forall (Offered q) [tls; http11; socket] /\ Ascending ex_upgrades [tls; http11] /\ ~ Ascending ex_upgrades [http11; tls] /\ ~ Offered q (mkProtocol (B "TLS") None).
Proof.
  cbv zeta. set (q := up_q _ _ _ _). assert (F : UpgradeField [http11; mkProtocol (B "tls") (Some (B "1.0")); mkProtocol (B "WebSocket") None] (field_values s_upgrade (req_fields q))).
  { change (UpgradeField [http11; mkProtocol (B "tls") (Some (B "1.0")); mkProtocol (B "WebSocket") None] [upgrade_value [http11; mkProtocol (B "tls") (Some (B "1.0")); mkProtocol (B "WebSocket") None]]). apply upgrade_written.
    repeat constructor; apply matchb_spec; vm_compute; reflexivity. }
  split; [split|split; [|split; [|split]]].
  - intros q0. cbn [ex_upgrades ug_wants]. repeat constructor; apply matchb_spec; vm_compute; reflexivity.
  - intros ps r M. right. right. exact M.
  - repeat constructor; apply (offeredb_ok q _ _ F); vm_compute; reflexivity.
  - repeat constructor.
  - intros X. inversion X as [|? ? _ Y]. inversion Y as [|? ? Z]. vm_compute in Z. inversion Z.
  - intros X. apply (offeredb_ok q _ _ F) in X. vm_compute in X. discriminate X.
Qed.

(** ** CONNECT (§9.3.6)

    The target of the request for the URI [u]: its host and always a port,
    its own or that of its scheme. *)
Definition connect_target (u : uref) : option bytes :=
  match u_sch u, u_auth u with
  | Some s, Some a => match scheme_of s with
    | Some sc => Some (print_hp (a_host (parse_auth a)) (Some (match a_port (parse_auth a) with Some (b :: p) => b :: p | _ => dec (port_of_scheme sc) end)))
    | None => None end
  | _, _ => None end.
Definition ConnectFor (u : uref) (q : request) : Prop := req_method q = s_CONNECT /\ connect_target u = Some (req_target q).
(** Whoever reads it finds the host and the port of the URI, and the port
    is written out: "there is no default port". *)
Theorem connect_port ui u q : HttpUri ui u -> ConnectFor u q -> exists h p o,
  split_hp (req_target q) = (h, Some p) /\ p <> [] /\ origin_of u = Some o /\ host_norm h = o_host o /\ decimal_value p = o_port o.
Proof.
  intros H [_ T]. destruct (host_port u) as [hp|] eqn:HP; [|unfold host_port in HP; destruct H as [_ (a & A & _) _ _]; rewrite A in HP; discriminate HP].
  destruct (host_port_parts ui u hp H HP) as (a & h & po & A & PA & _ & _ & _ & MH & MP). unfold connect_target in T. unfold origin_of. destruct (u_sch u) as [s|]; [|discriminate T]. rewrite A in *. destruct (scheme_of s) as [sc|]; [|discriminate T].
  rewrite PA in *. cbn [a_host a_port] in *. injection T as T. rewrite <- T. set (p := match po with Some (b :: p0) => b :: p0 | _ => dec (port_of_scheme sc) end).
  assert (D : Digits p /\ p <> [] /\ decimal_value p = port_num sc po).
  { destruct po as [[|b p0]|]; subst p; [destruct sc; (split; [repeat constructor|split; [discriminate|vm_compute; reflexivity]])| |destruct sc; (split; [repeat constructor|split; [discriminate|vm_compute; reflexivity]])].
    split; [apply digits_port; exact MP|split; [discriminate|reflexivity]]. }
  destruct D as (D1 & D2 & D3). exists h, p. eexists. split; [exact (split_print_hp h (Some p) (host_text h MH) D1)|]. repeat split; assumption.
Qed.
(** *** The ports a proxy connects to

    "Proxies that support CONNECT SHOULD restrict its use to a limited set
    of known ports or a configurable list of safe request targets":
    [safe] is that list.  It is a guard like any other. *)
Definition port_guard (safe : bytes -> bool) : guard :=
  mkGuard (fun q => if bytes_eqb (req_method q) s_CONNECT && negb (safe (req_target q)) then Inadequate else HFAccess.Open) (fun _ _ => True).
Theorem port_guard_ok safe : GuardOk (port_guard safe).
Proof.
  constructor.
  - intros q. unfold port_guard, checked, is_m. cbn [gd_judge]. destruct (bytes_eqb (req_method (bare q)) s_HEAD_c) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. cbn [bare as_get req_method req_target] in *. rewrite E. reflexivity.
  - intros q V. exfalso. cbn [port_guard gd_judge] in V. destruct (_ && _); cbn in V; intuition discriminate.
Qed.
(** Then no tunnel is made to another target. *)
Theorem unsafe_refused {St} (A : app St) safe L s q s' r : AuthExchange A (port_guard safe) L Should s q s' r -> req_method q = s_CONNECT -> safe (req_target q) = false ->
  (status r = 403 \/ status r = 404) /\ mode_after (req_method q) r = MHttp.
Proof.
  intros [_ C] M U. assert (V : status r = 403 \/ status r = 404).
  { apply (cd_refuses _ _ _ _ _ C eq_refl). cbn [port_guard gd_judge]. rewrite M, U. reflexivity. }
  split; [exact V|]. apply mode_after_http. unfold tunnel. destruct V as [-> | ->]; cbn; rewrite andb_false_r; reflexivity.
Qed.
Theorem unsafe_exists {St} (A : app St) safe L s q : ServerOk A -> (forall k a, exists b, a_side A k a b) -> req_method q = s_CONNECT -> safe (req_target q) = false ->
  exists s' r, AuthExchange A (port_guard safe) (with_pre 403 L) Should s q s' r.
Proof.
  intros K T M U. destruct (T (bare q) s) as (s' & SD). exists s', (HFAccess.refusal 403 [mkChal tok (IParams [])] (req_method q)).
  apply (guard_answers A (port_guard safe) L s s' q 403 [mkChal tok (IParams [])] K).
  - discriminate.
  - repeat constructor. apply matchb_spec. reflexivity.
  - exists (mkChal tok (IParams [])). split; [left; reflexivity|exact I].
  - exact SD.
  - apply port_guard_ok.
  - right. split; [reflexivity|]. cbn [port_guard gd_judge]. rewrite M, U. reflexivity.
Qed.
Example ex_connect : ConnectFor (parse_ref (B "https://server.example.com/x")) (mkRequest s_CONNECT (B "server.example.com:443") (1, 1) [(B "Host", B "server.example.com:443")] [] []) /\
  gd_judge (port_guard (fun t => target_port t =? 443)) (mkRequest s_CONNECT (B "example.com:25") (1, 1) [(B "Host", B "example.com:25")] [] []) = Inadequate.
Proof. split; [split|]; vm_compute; reflexivity. Qed.
