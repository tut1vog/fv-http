(** * HF-II-A, the target of a request (HF46, RFC 9110 §7.1, §7.2, RFC 9112 §3.2, §3.3)

    [target_of cx q]: the target URI a server makes of the request-target,
    of Host, and of the connection [cx] the request came in on; [None] if
    there is none, and the request is rejected.  [target_kept]: what a
    client sends for a URI, straight to the server or to a proxy, is read
    back as that URI, up to normalization. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser Proxy LastHop ClientReq SenderRules HFUri HFResource HFPercent HFOrigin.
Import ListNotations.

(** ** The forms (RFC 9112 §3.2) *)
Inductive tform := FOrigin | FAbsolute | FAuthority | FAsterisk.
Definition form_of (m t : bytes) : tform :=
  if bytes_eqb m s_CONNECT then FAuthority else if bytes_eqb t [x2a] then FAsterisk
  else match t with c :: _ => if byte_eqb c x2f then FOrigin else FAbsolute | [] => FAbsolute end.
Definition form_rule (f : tform) : rule :=
  match f with FOrigin => origin_form | FAbsolute => absolute_form | FAuthority => connect_authority | FAsterisk => asterisk_form end.

Lemma origin_slash t : matches origin_form t -> exists r, t = x2f :: r.
Proof.
  intros M. apply seq_matches in M as (a & b & -> & A & _). apply seq_matches in A as (c & d & -> & C & _). apply seq_matches in C as (e & g & -> & E & _).
  apply char_matches in E as ->. eexists. reflexivity.
Qed.
Lemma absolute_letter t : matches absolute_form t -> exists c r, t = c :: r /\ byte_eqb c x2f = false /\ byte_eqb c x2a = false.
Proof.
  intros M. apply seq_matches in M as (a & b & -> & A & _). apply seq_matches in A as (c & d & -> & C & _).
  pose proof (alpha_ok_sound (fun b => negb (byte_eqb b x2f) && negb (byte_eqb b x2a)) ALPHA c ltac:(vm_compute; reflexivity) C) as F.
  destruct c as [|c0 c]; [apply matchb_spec in C; discriminate C|]. inversion F as [|? ? X _]; subst. apply andb_true_iff in X as [X Y]. apply negb_true_iff in X, Y.
  exists c0, (c ++ d ++ b). split; [rewrite <- app_assoc; reflexivity|auto].
Qed.

(** §7.1: a valid target has the grammar of its form; authority-form comes
    with CONNECT and only with it, asterisk-form only with OPTIONS. *)
Theorem form_ok p m t : target_ok p m t = true ->
  matches (form_rule (form_of m t)) t /\ (form_of m t = FAuthority <-> m = s_CONNECT) /\ (form_of m t = FAsterisk -> m = s_OPTIONS).
Proof.
  unfold target_ok, form_of. destruct (bytes_eqb m s_CONNECT) eqn:C.
  { apply bytes_eqb_eq in C. intros H. rewrite !andb_true_iff in H. destruct H as [[H _] _]. split; [apply matchb_spec; exact H|]. split; [tauto|discriminate]. }
  assert (N : m <> s_CONNECT) by (intros ->; discriminate C). intros H. apply orb_true_iff in H as [H|H]; [apply orb_true_iff in H as [H|H]|].
  - apply matchb_spec in H. pose proof (origin_slash t H) as (r & ->). change (bytes_eqb (x2f :: r) [x2a]) with false. cbn. split; [exact H|]. split; [split; [discriminate|contradiction]|discriminate].
  - apply andb_true_iff in H as [H _]. apply matchb_spec in H. destruct (absolute_letter t H) as (c & r & -> & X & Y). cbn [bytes_eqb]. rewrite Y, X. cbn.
    split; [exact H|]. split; [split; [discriminate|contradiction]|discriminate].
  - apply andb_true_iff in H as [O H]. apply matchb_spec in H. apply char_matches in H as ->. apply bytes_eqb_eq in O. cbn. split; [apply char_matches; reflexivity|].
    split; [split; [discriminate|contradiction]|auto].
Qed.

(** ** Reconstruction (RFC 9112 §3.3) *)

(** What the server knows of the connection. *)
Record inbound := mkIn {
  in_fixed : option scheme;     (* a scheme its configuration or a trusted gateway gives *)
  in_secured : bool;            (* it came in on a secured connection *)
  in_default : option bytes     (* the authority to use when the request names none; [None]: it rejects *)
}.
Definition in_scheme (cx : inbound) : scheme := match in_fixed cx with Some s => s | None => if in_secured cx then Https else Http end.

Definition host_field (q : request) : bytes := match field_values s_host (req_fields q) with [h] => h | _ => [] end.
Definition named_auth (cx : inbound) (h : bytes) : option bytes := match Spec.host_of h with [] => in_default cx | _ => Some h end.

Definition target_of (cx : inbound) (q : request) : option uref :=
  let t := req_target q in
  let sc := Some (scheme_name (in_scheme cx)) in
  match form_of (req_method q) t with
  | FAbsolute => Some (parse_ref t)
  | FAuthority => Some (mkRef sc (Some t) [] None None)
  | FAsterisk => match named_auth cx (host_field q) with Some a => Some (mkRef sc (Some a) [] None None) | None => None end
  | FOrigin => match named_auth cx (host_field q) with
               | Some a => let '(p, qs) := cut x3f t in Some (mkRef sc (Some a) p qs None)
               | None => None end
  end.

(** The authority [Spec] works with is the one of the target, for an http
    or https target and for origin-form. *)
Theorem effective_agrees p cx q u : target_ok p (req_method q) (req_target q) = true -> target_of cx q = Some u ->
  (form_of (req_method q) (req_target q) = FAbsolute -> exists ui, HttpUri ui u) -> form_of (req_method q) (req_target q) <> FAuthority ->
  Spec.host_of (host_field q) <> [] \/ form_of (req_method q) (req_target q) = FAbsolute -> effective_authority q = u_auth u.
Proof.
  intros OK T AB NA HN. destruct (form_ok p _ _ OK) as (M & _). unfold target_of in T. unfold effective_authority.
  assert (HOST : target_authority (req_target q) = None -> Spec.host_of (host_field q) <> [] ->
    match target_authority (req_target q) with Some a => Some a | None => match field_values s_host (req_fields q) with [h] => Some h | _ => None end end = Some (host_field q)).
  { intros -> N. unfold host_field in *. destruct (field_values s_host (req_fields q)) as [|h [|? ?]]; [destruct N; reflexivity|reflexivity|destruct N; reflexivity]. }
  assert (NAU : Spec.host_of (host_field q) <> [] -> named_auth cx (host_field q) = Some (host_field q)) by (intros N; unfold named_auth; destruct (Spec.host_of _); [congruence|reflexivity]).
  destruct (form_of (req_method q) (req_target q)) eqn:F; [| |congruence|].
  - destruct HN as [HN|X]; [|discriminate X]. rewrite (NAU HN) in T. destruct (origin_slash _ M) as (r & E). rewrite HOST; [|rewrite E|exact HN].
    + destruct (cut x3f (req_target q)). injection T as <-. reflexivity.
    + unfold target_authority, Spec.http_scheme. destruct (split_first COLON (x2f :: r)) as [[s z]|] eqn:SF; [|reflexivity]. apply split_first_spec in SF.
      destruct s as [|c s]; [discriminate SF|]. injection SF as <- _. replace (bytes_eqb (lower (x2f :: s)) Grammar.s_http || bytes_eqb (lower (x2f :: s)) Grammar.s_https) with false; [reflexivity|].
      cbn [lower map bytes_eqb]. reflexivity.
  - injection T as <-. destruct (AB eq_refl) as (ui & H). assert (FR : u_frag (parse_ref (req_target q)) = None).
    { assert (N : ~ In x23 (req_target q)) by (apply (no_char _ absolute_form); [vm_compute; reflexivity|exact M]). unfold parse_ref.
      assert (cut x23 (req_target q) = (req_target q, None)) as -> by (pose proof (cut_app x23 (req_target q) None N) as C; cbn [pre] in C; rewrite app_nil_r in C; exact C).
      destruct (cut x3f (req_target q)) as [t2 qq]. destruct (match split_first COLON t2 with Some _ => _ | None => _ end) as [s t3].
      destruct t3 as [|c1 [|c2 r]]; try reflexivity. destruct (_ && _); [destruct (to_slash r); reflexivity|reflexivity]. }
    rewrite (target_authority_uri ui _ H FR). destruct H as [_ (a & A & _) _ _]. rewrite A. reflexivity.
  - destruct HN as [HN|X]; [|discriminate X]. rewrite (NAU HN) in T. apply char_matches in M. rewrite HOST; [injection T as <-; reflexivity|rewrite M; reflexivity|exact HN].
Qed.

(** For the target of another scheme it is not: [Spec] falls back to Host,
    which RFC 9112 §3.2.2 says to ignore (HF-D7). *)
Example other_scheme_dev : let q := mkRequest [x47; x45; x54] [x66; x74; x70; x3a; x2f; x2f; x61; x2f] (1, 1) [(s_Host, [x62])] [] [] in
  effective_authority q = Some [x62] /\ forall cx, option_map u_auth (target_of cx q) = Some (Some [x61]).
Proof. split; reflexivity. Qed.

(** ** What a client sends for a URI *)

(** OPTIONS for the server as a whole is not OPTIONS for "/" (§4.2.3). *)
Definition server_wide (m : bytes) (u : uref) : bool :=
  bytes_eqb m s_OPTIONS && is_nil (u_path u) && match u_qry u with None => true | Some _ => false end.
Definition SameTarget (m : bytes) (u v : uref) : Prop := Equivalent u v /\ server_wide m u = server_wide m v.

(** The control data for the URI [u]: path and Host to the origin server,
    the whole URI to a proxy; [wide]: the client means the server as a
    whole.  Without userinfo (§4.2.4) and fragment (§7.1). *)
Record Sends (d : dest) (wide : bool) (u : uref) (q : request) : Prop := mkSends {
  se_uri : exists ui, HttpUri ui u;
  se_target : exists s hp, u_sch u = Some s /\ host_port u = Some hp /\
    req_target q = request_target d (wide && server_wide (req_method q) u) (req_method q) s hp (u_path u) (u_qry u) /\ field_values s_host (req_fields q) = [hp];
  se_connect : req_method q <> s_CONNECT
}.
(** The URI it means: an empty path is "/", unless the server as a whole. *)
Definition meant (wide : bool) (m : bytes) (u : uref) : uref :=
  if wide && server_wide m u then u else mkRef (u_sch u) (u_auth u) (if is_nil (u_path u) then [x2f] else u_path u) (u_qry u) (u_frag u).
Lemma meant_same w m u : ident_of (meant w m u) = ident_of u.
Proof. unfold meant. destruct (_ && _); [reflexivity|]. destruct u as [s a p q f]. unfold ident_of, origin_of. cbn [u_sch u_auth u_path u_qry is_nil]. destruct p; reflexivity. Qed.

(** *** Parts of an http URI *)
Lemma host_port_parts ui u hp : HttpUri ui u -> host_port u = Some hp -> exists a h p,
  u_auth u = Some a /\ parse_auth a = mkAuth (a_user (parse_auth a)) h p /\ hp = print_hp h p /\ parse_auth hp = mkAuth None h p /\ h <> [] /\
  matches uri_host h /\ match p with Some d => matches port d | None => True end.
Proof.
  intros [_ (a & A & [AU AH AP] & HN & _) _ _] E. unfold host_port in E. rewrite A in E. injection E as <-. destruct (parse_auth a) as [o h p] eqn:PA. cbn [a_user a_host a_port] in *.
  exists a, h, p. rewrite PA. split; [exact A|]. split; [reflexivity|]. split; [reflexivity|]. split; [|auto].
  apply (parse_print_auth (mkAuth None h p)). constructor; [exact I|exact AH|exact AP].
Qed.
Lemma host_port_host ui u hp : HttpUri ui u -> host_port u = Some hp -> Spec.host_of hp <> [].
Proof.
  intros H E. destruct (host_port_parts ui u hp H E) as (a & h & p & _ & _ & -> & _ & N & M & D). rewrite <- split_hp_host, split_print_hp; [exact N|exact (host_text h M)|].
  destruct p; [apply digits_port; exact D|exact I].
Qed.
(** The same URI with [hp] for its authority, i.e. without userinfo, and
    another spelling of the scheme. *)
Lemma ident_swap ui u hp s' p q f : HttpUri ui u -> host_port u = Some hp ->
  (exists s, u_sch u = Some s /\ scheme_of s' = scheme_of s) -> path_norm p = path_norm (u_path u) -> q = u_qry u ->
  ident_of (mkRef (Some s') (Some hp) p q f) = ident_of u.
Proof.
  intros H E (s & S & SC) P ->. destruct (host_port_parts ui u hp H E) as (a & h & po & A & PA & _ & PH & _).
  unfold ident_of, origin_of. cbn [u_sch u_auth u_path u_qry]. rewrite S, A, SC, PH, PA, P. reflexivity.
Qed.
Lemma cut_path ui u : HttpUri ui u -> forall p, p = (if is_nil (u_path u) then [x2f] else u_path u) -> cut x3f (p ++ pre [x3f] (u_qry u)) = (p, u_qry u).
Proof.
  intros [_ _ P _] p ->. apply cut_app. destruct (is_nil (u_path u)); [intros [E|[]]; discriminate E|]. apply (no_char _ path_abempty); [reflexivity|exact P].
Qed.
Lemma path_query_pre p q : path_query p q = (if is_nil p then [x2f] else p) ++ pre [x3f] q.
Proof. unfold path_query. destruct q; reflexivity. Qed.
Lemma path_first ui u : HttpUri ui u -> exists r, (if is_nil (u_path u) then [x2f] else u_path u) = x2f :: r.
Proof. intros [_ _ P _]. destruct (path_rooted _ P) as [->|(r & ->)]; eexists; reflexivity. Qed.

(** The absolute URI as it stands in a request to a proxy. *)
Lemma absolute_read ui u s hp p : HttpUri ui u -> u_sch u = Some s -> host_port u = Some hp -> p = u_path u \/ p = (if is_nil (u_path u) then [x2f] else u_path u) ->
  parse_ref (s ++ s_scheme_sep ++ hp ++ p ++ pre [x3f] (u_qry u)) = mkRef (Some s) (Some hp) p (u_qry u) None /\
  HttpUri false (mkRef (Some s) (Some hp) p (u_qry u) None).
Proof.
  intros H S E P. destruct (host_port_parts ui u hp H E) as (a & h & po & A & PA & EH & PH & HN & HM & HD).
  assert (V : HttpUri false (mkRef (Some s) (Some hp) p (u_qry u) None)).
  { destruct H as [(s' & sc & S' & SC) _ PP Q]. constructor; cbn [u_sch u_auth u_path u_qry]; [exists s, sc; split; [reflexivity|congruence]| | |exact Q].
    - exists hp. split; [reflexivity|]. rewrite PH. split; [constructor; [exact I|exact HM|exact HD]|]. auto.
    - destruct P as [->| ->]; [exact PP|]. destruct (is_nil (u_path u)); [apply matchb_spec; reflexivity|exact PP]. }
  split; [|exact V]. replace (s ++ s_scheme_sep ++ hp ++ p ++ pre [x3f] (u_qry u)) with (print_ref (mkRef (Some s) (Some hp) p (u_qry u) None)); [exact (parse_print _ (http_uwf _ _ V))|].
  unfold print_ref. cbn [u_sch u_auth u_path u_qry u_frag pre]. rewrite app_nil_r, <- !app_assoc. reflexivity.
Qed.
Lemma scheme_form m s sc r : m <> s_CONNECT -> scheme_of s = Some sc -> form_of m (s ++ r) = FAbsolute.
Proof.
  intros N SC. unfold form_of. replace (bytes_eqb m s_CONNECT) with false by (symmetry; apply not_true_iff_false; intros E; apply bytes_eqb_eq in E; exact (N E)).
  pose proof (scheme_chars s sc x2f SC ltac:(vm_compute; lia)) as N1. pose proof (scheme_chars s sc x2a SC ltac:(vm_compute; lia)) as N2. pose proof (scheme_ne s sc SC) as N3.
  destruct s as [|c s]; [congruence|]. cbn [List.app bytes_eqb].
  replace (byte_eqb c x2a) with false by (symmetry; apply not_true_iff_false; intros E; apply byte_eqb_eq in E; apply N2; left; exact E).
  replace (byte_eqb c x2f) with false by (symmetry; apply not_true_iff_false; intros E; apply byte_eqb_eq in E; apply N1; left; exact E). reflexivity.
Qed.

(** ** The target arrives (HF46)

    Whoever reads the request finds the URI the client meant; the origin
    server, which is sent no scheme, if the connection tells it the right
    one. *)
Theorem target_kept d wide u q cx : Sends d wide u q -> (d = ToOrigin -> forall s, u_sch u = Some s -> scheme_of s = Some (in_scheme cx)) ->
  exists v, target_of cx q = Some v /\ SameTarget (req_method q) (meant wide (req_method q) u) v /\ HttpUri false v.
Proof.
  intros [(ui & H) (s & hp & S & HP & T & HF) NC] CX. pose proof H as [(s' & sc & S' & SC) _ PP Q]. assert (s' = s) as -> by congruence.
  destruct (http_ident ui u H) as (i & ID). unfold SameTarget, Equivalent. rewrite meant_same.
  assert (NCb : bytes_eqb (req_method q) s_CONNECT = false) by (apply not_true_iff_false; intros E; apply bytes_eqb_eq in E; exact (NC E)).
  assert (NA : named_auth cx (host_field q) = Some hp).
  { unfold host_field. rewrite HF. unfold named_auth. pose proof (host_port_host ui u hp H HP). destruct (Spec.host_of hp); [congruence|reflexivity]. }
  unfold target_of. unfold request_target in T. rewrite NCb in T. set (p' := if is_nil (u_path u) then [x2f] else u_path u).
  assert (PN : path_norm p' = path_norm (u_path u)) by (unfold p'; destruct (u_path u); reflexivity).
  assert (VO : forall sc', scheme_of (scheme_name sc') = Some sc' -> scheme_of s = Some sc' -> forall p, p = u_path u \/ p = p' -> HttpUri false (mkRef (Some (scheme_name sc')) (Some hp) p (u_qry u) None)).
  { intros sc' X Y p P. destruct (absolute_read ui u s hp p H S HP P) as [_ [_ V2 V3 V4]]. constructor; [exists (scheme_name sc'), sc'; auto|exact V2|exact V3|exact V4]. }
  destruct (wide && server_wide (req_method q) u) eqn:W.
  - (* the server as a whole *) assert (OP : bytes_eqb (req_method q) s_OPTIONS = true /\ u_path u = [] /\ u_qry u = None).
    { apply andb_true_iff in W as [_ W]. unfold server_wide in W. rewrite !andb_true_iff in W. destruct W as [[W1 W2] W3]. split; [exact W1|].
      split; [destruct (u_path u); [reflexivity|discriminate W2]|destruct (u_qry u); [discriminate W3|reflexivity]]. }
    destruct OP as (OP & P0 & Q0). rewrite OP in T. cbn [andb] in T. unfold meant. rewrite W. destruct d.
    + rewrite T. unfold form_of. rewrite NCb. cbn. rewrite NA. eexists. split; [reflexivity|]. specialize (CX eq_refl s S). split; [split|].
      * exists i. split; [exact ID|]. rewrite <- ID. apply (ident_swap ui); auto; [exists s; split; [exact S|rewrite scheme_name_of; congruence]|rewrite P0; reflexivity].
      * unfold server_wide. rewrite P0, Q0. reflexivity.
      * pose proof (VO _ (scheme_name_of (in_scheme cx)) CX (u_path u) (or_introl eq_refl)) as V. rewrite P0, Q0 in V. exact V.
    + rewrite T. rewrite (scheme_form _ s sc _ NC SC). destruct (absolute_read ui u s hp (u_path u) H S HP (or_introl eq_refl)) as [R V].
      rewrite P0, Q0 in R. cbn [pre List.app] in R. rewrite app_nil_r in R. rewrite R. eexists. split; [reflexivity|]. split; [split|].
      * exists i. split; [exact ID|]. rewrite <- ID. apply (ident_swap ui); auto; [exists s; auto|rewrite P0; reflexivity].
      * unfold server_wide. rewrite P0, Q0. reflexivity.
      * rewrite P0, Q0 in V. exact V.
  - assert (T' : req_target q = match d with ToOrigin => path_query (u_path u) (u_qry u) | ToProxy => target_uri s hp (u_path u) (u_qry u) end).
    { rewrite T, andb_false_r. reflexivity. }
    clear T. unfold meant. rewrite W. fold p'. destruct (path_first ui u H) as (r & FS). fold p' in FS.
    assert (SW : forall x y, server_wide (req_method q) (mkRef (u_sch u) (u_auth u) p' (u_qry u) (u_frag u)) = server_wide (req_method q) (mkRef x y p' (u_qry u) None))
      by (intros x y; unfold server_wide; cbn [u_path u_qry]; reflexivity).
    destruct d; rewrite T'.
    + rewrite path_query_pre. fold p'. assert (form_of (req_method q) (p' ++ pre [x3f] (u_qry u)) = FOrigin) as ->.
      { rewrite FS. unfold form_of. rewrite NCb. reflexivity. }
      rewrite NA, (cut_path ui u H p' eq_refl). eexists. split; [reflexivity|]. specialize (CX eq_refl s S). split; [split|].
      * exists i. split; [exact ID|]. rewrite <- ID. apply (ident_swap ui); auto. exists s. split; [exact S|]. rewrite scheme_name_of. congruence.
      * apply SW.
      * apply VO; [apply scheme_name_of|exact CX|auto].
    + unfold target_uri. rewrite path_query_pre. fold p'. rewrite (scheme_form _ s sc _ NC SC). destruct (absolute_read ui u s hp p' H S HP (or_intror eq_refl)) as [R V].
      rewrite R. eexists. split; [reflexivity|]. split; [split|exact V].
      * exists i. split; [exact ID|]. rewrite <- ID. apply (ident_swap ui); auto. exists s. auto.
      * apply SW.
Qed.
