(** RFC 9112 §§2.2–3.2.4. Local decisions with their triggering data. *)
From Stdlib Require Import String List Arith Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Proxy Response
  HFContext HFUri HFResource HFOrigin HFTargetUri HFProxy HFH1CoverageWire
  HFH1CoverageSyntax HFOctets HFGiven HFSend.
Import ListNotations.
Local Open Scope list_scope.

(** §2.2. Puts allows an unfinished body. Check the actual end event. *)
Theorem ending_count fs d v tr :
  Ends KCount fs (d ++ [CR; LF]) v tr -> Announces fs (length d + 2).
Proof. intros E. rewrite <- counted_crlf. inversion E; subst; intuition discriminate. Qed.

Theorem extra_unannounced fs d v tr :
  Announces fs (length d) -> ~ Ends KCount fs (d ++ [CR; LF]) v tr.
Proof.
  intros A E. pose proof (announces_one _ _ _ A (ending_count _ _ _ _ E)). lia.
Qed.

Example two_counted :
  Ends KCount [(s_content_length,B "2")] [CR;LF] [] [].
Proof.
  apply EN_count. split; [discriminate|]. split.
  - constructor; [apply matchb_spec; reflexivity|constructor].
  - constructor; [reflexivity|constructor].
Qed.

(** §3. A finite set of implemented method names and an optional target
    capacity, in octets. A mandatory 414 takes precedence over a 501
    recommendation when both limits are exceeded. None leaves the next
    decision to later checks. *)
Definition long_method (implemented : list bytes) (m : bytes) :=
  forallb (fun known => length known <? length m) implemented.
Definition line_limit (lv : level) (implemented : list bytes)
    (capacity : option nat) (m t : bytes) : option nat :=
  if match capacity with Some n => n <? length t | None => false end
  then Some 414
  else match lv with
       | Should => if long_method implemented m then Some 501 else None
       | Must | Lax => None
       end.

Theorem target_overflow lv implemented cap m t :
  cap < length t ->
  line_limit lv implemented (Some cap) m t = Some 414 /\ ExcessTarget 414.
Proof. intros H. unfold line_limit. rewrite (proj2 (Nat.ltb_lt _ _) H). split; reflexivity. Qed.

Theorem method_overflow implemented cap m t :
  (forall n, cap = Some n -> length t <= n) ->
  (line_limit Should implemented cap m t = Some 501 <->
   forall known, In known implemented -> length known < length m).
Proof.
  intros Fits. unfold line_limit, long_method.
  assert (E : match cap with Some n => n <? length t | None => false end = false).
  { destruct cap as [n|]; [apply Nat.ltb_ge; apply Fits; reflexivity|reflexivity]. }
  rewrite E. set (test := fun known : bytes => length known <? length m).
  assert (F : (if forallb test implemented then Some 501 else None) = Some 501 <->
              forallb test implemented = true).
  { destruct (forallb test implemented); intuition discriminate. }
  unfold test in F. rewrite F, forallb_forall. split; intros H k I; apply Nat.ltb_lt; auto.
Qed.

Example competing_limits :
  line_limit Should [B "GET"] (Some 1) (B "POST") (B "/a") = Some 414 /\
  line_limit Should [B "GET"] (Some 2) (B "POST") (B "/a") = Some 501 /\
  line_limit Must [B "GET"] (Some 2) (B "POST") (B "/a") = None /\
  line_limit Should [B "GET"] None (B "PUT") (B "/") = None.
Proof. repeat split. Qed.

(** §3.2.2. For an already classified absolute-form target, regenerate
    Host even if parse_ref found NO authority. This operation is local to
    the Host field. It does not authorize forwarding an invalid message. *)
Definition absolute_fields (t : bytes) (fs : list field) :=
  (s_Host, match host_port (parse_ref t) with Some hp => hp | None => [] end)
    :: Proxy.drop_named s_host fs.

Theorem regenerated t fs : HostFrom (parse_ref t) (absolute_fields t fs).
Proof.
  unfold HostFrom, absolute_fields.
  set (value := match host_port _ with Some hp => hp | None => [] end).
  change (field_values s_host ([(s_Host,value)] ++ Proxy.drop_named s_host fs) = [value]).
  rewrite field_values_app, Proxy.field_values_drop. reflexivity.
Qed.

Theorem no_authority t fs :
  u_auth (parse_ref t) = None -> field_values s_host (absolute_fields t fs) = [[]].
Proof. intros H. exact (absent_authority _ _ H (regenerated t fs)). Qed.

Theorem agrees_http ui q :
  HttpUri ui (parse_ref (req_target q)) ->
  u_frag (parse_ref (req_target q)) = None ->
  req_fields (host_set q) = absolute_fields (req_target q) (req_fields q).
Proof.
  intros H F. unfold host_set, absolute_fields.
  rewrite (host_for_http _ _ _ H F).
  destruct (hu_auth _ _ H) as (a & A & _). unfold host_port. rewrite A. reflexivity.
Qed.

Example foreign_target :
  matches absolute_form (B "urn:a") /\
  absolute_fields (B "urn:a") [(B "hOst",B "old")] = [(s_Host,[])] /\
  HostFrom (parse_ref (B "urn:a"))
      (req_fields (host_set (mkRequest (B "GET") (B "urn:a") (1,1)
        [(s_Host,B "old")] [] []))).
Proof. split; [apply matchb_spec; reflexivity|]. split; reflexivity. Qed.

Example remove_old_hosts :
  absolute_fields (B "ftp://u@a:21/x")
    [(s_Host,B "old");(B "X",B "v");(B "host",B "other")] =
    [(s_Host,B "a:21");(B "X",B "v")].
Proof. reflexivity. Qed.

(** §3.2.3. Derive the tunnel address from the URI. A default belongs to
    the URI scheme, never to the CONNECT recipient. Use decimal notation
    for the port number, including when the URI used leading zeroes. *)
Definition tunnel_address (u : uref) : option bytes :=
  match u_sch u, u_auth u with
  | Some s, Some a =>
      match scheme_of s with
      | Some sc =>
          let x := parse_auth a in
          let n := port_num sc (a_port x) in
          if (1 <=? n) && (n <=? 65535) && negb (is_nil (a_host x))
          then Some (print_hp (a_host x) (Some (dec n)))
          else None
      | None => None
      end
  | _, _ => None
  end.

Lemma numbered h n :
  target_port (print_hp h (Some (dec n))) = n.
Proof.
  destruct (dec_port n) as [D _].
  unfold target_port, print_hp. cbn [pre List.app].
  replace (rev (h ++ x3a :: dec n)) with (rev (dec n) ++ x3a :: rev h)
    by (rewrite rev_app_distr; cbn [rev]; rewrite <- app_assoc; reflexivity).
  assert (E : span is_digit_s (rev (dec n) ++ x3a :: rev h) = (rev (dec n), x3a :: rev h)).
  { apply Forall_rev in D. induction D as [|b l X _ IH]; [reflexivity|].
    cbn [List.app span]. rewrite X, IH. reflexivity. }
  rewrite E. cbn [fst]. rewrite rev_involutive. exact (proj2 (dec_ok n)).
Qed.

Theorem tunnel_valid ui u t p :
  HttpUri ui u -> tunnel_address u = Some t ->
  ConnectTarget t t /\ target_ok p s_CONNECT t = true /\
  exists o, origin_of u = Some o /\ o_port o = target_port t /\
    o_host o = host_norm (host_of t).
Proof.
  intros [(s & sc & S & SC) (a & A & [_ H _] & N & _) _ _].
  unfold tunnel_address, origin_of. rewrite S,A,SC.
  set (h := a_host (parse_auth a)) in *.
  set (n := port_num sc (a_port (parse_auth a))).
  destruct ((_ && _) && _) eqn:Check; [|discriminate].
  apply andb_true_iff in Check as [Range Nonempty].
  intros E. injection E as <-.
  assert (Host : host_of (print_hp h (Some (dec n))) = h).
  { rewrite <- split_hp_host, split_print_hp;
      [reflexivity|exact (host_text _ H)|exact (proj1 (dec_port n))]. }
  assert (D : matches (RPlus DIGIT) (dec n)) by exact (proj1 (dec_ok n)).
  assert (P : matches port (dec n)) by (apply digits_port; exact (proj1 (dec_port n))).
  split.
  - split; [|reflexivity]. unfold print_hp. apply MSeq; [exact H|].
    apply MSeq; [apply char_matches; reflexivity|exact P].
  - split.
    + unfold target_ok, port_ok. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl), numbered, Host.
      rewrite Range, Nonempty, !andb_true_r. apply matchb_spec.
      unfold print_hp. apply MSeq; [exact H|]. apply MSeq; [apply char_matches; reflexivity|exact D].
    + rewrite Host, numbered. eexists. repeat split.
Qed.

Theorem omitted_port u s sc a :
  u_sch u = Some s -> scheme_of s = Some sc -> u_auth u = Some a ->
  a_host (parse_auth a) <> [] -> a_port (parse_auth a) = None ->
  tunnel_address u = Some (print_hp (a_host (parse_auth a)) (Some (dec (port_of_scheme sc)))).
Proof.
  intros S SC A N P. unfold tunnel_address. rewrite S,A,SC,P.
  destruct (a_host (parse_auth a)); [contradiction|]. destruct sc; reflexivity.
Qed.

Example connect_examples :
  tunnel_address (parse_ref (B "http://a")) = Some (B "a:80") /\
  tunnel_address (parse_ref (B "https://a")) = Some (B "a:443") /\
  tunnel_address (parse_ref (B "https://u@a:81/x")) = Some (B "a:81") /\
  tunnel_address (parse_ref (B "http://a:0")) = None /\
  tunnel_address (parse_ref (B "http://")) = None.
Proof. repeat split. Qed.

(** §3.2.4. For a previously parsed absolute target, decide whether to
    override the ordinary last-hop target. None and Some [] differ. *)
Definition options_override (last : bool) (m t : bytes) : option bytes :=
  if last && server_wide m (parse_ref t) then Some [x2a] else None.

Theorem last_star last m t :
  options_override last m t = Some [x2a] <->
  last = true /\ m = s_OPTIONS /\
  u_path (parse_ref t) = [] /\ u_qry (parse_ref t) = None.
Proof.
  unfold options_override, server_wide.
  destruct (bytes_eqb m s_OPTIONS) eqn:E.
  - apply bytes_eqb_eq in E. subst m.
    destruct last, (u_path (parse_ref t)), (u_qry (parse_ref t)); intuition discriminate.
  - assert (N : m <> s_OPTIONS) by (intros ->; discriminate).
    destruct last; intuition discriminate.
Qed.

Example options_examples :
  options_override true s_OPTIONS (B "ftp://a") = Some [x2a] /\
  options_override false s_OPTIONS (B "ftp://a") = None /\
  options_override true s_OPTIONS (B "http://a?") = None /\
  options_override true s_OPTIONS (B "http://a/") = None.
Proof. repeat split. Qed.

(** §§3.2–3.2.4. The target check is independent of the server role.
    The same profile-specific http(s) restrictions still apply. *)
Theorem accepts_absolute p m t :
  m <> s_CONNECT -> matches absolute_form t ->
  (forall rest, Spec.http_scheme t = Some rest ->
     matches (http_rest (userinfo_ok p)) rest) ->
  target_ok p m t = true /\ form_of m t = FAbsolute.
Proof.
  intros N A R.
  assert (E : bytes_eqb m s_CONNECT = false).
  { destruct (bytes_eqb m s_CONNECT) eqn:C; [apply bytes_eqb_eq in C; contradiction|reflexivity]. }
  split.
  - unfold target_ok. rewrite E. apply orb_true_iff. left.
    apply orb_true_iff. right. apply andb_true_iff. split; [apply matchb_spec; assumption|].
    destruct (Spec.http_scheme t) as [r|] eqn:H; [apply matchb_spec; apply R; reflexivity|reflexivity].
  - destruct (absolute_letter _ A) as (c & r & -> & X & Y).
    unfold form_of. rewrite E. cbn [bytes_eqb]. rewrite X,Y. reflexivity.
Qed.

Theorem reserved_forms p m t :
  target_ok p m t = true ->
  (form_of m t = FAuthority <-> m = s_CONNECT) /\
  (form_of m t = FAsterisk -> m = s_OPTIONS).
Proof. intros H. exact (proj2 (form_ok _ _ _ H)). Qed.

Theorem forward_absolute lv px q q' :
  FwdReq lv px q q' -> form_of (req_method q) (req_target q) = FAbsolute ->
  HostFrom (parse_ref (req_target q)) (req_fields q').
Proof.
  intros F A. apply (fq_host _ _ _ _ F). unfold forward_host. rewrite A. reflexivity.
Qed.

Theorem relay_absolute px q q' :
  NameOk px -> relay_req px q = Some q' ->
  form_of (req_method q) (req_target q) = FAbsolute ->
  HostFrom (parse_ref (req_target q)) (req_fields q').
Proof. intros N R. apply (forward_absolute _ _ _ _ (relay_req_ok _ _ _ N R)). Qed.
