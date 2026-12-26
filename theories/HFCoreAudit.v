(** RFC 9110 §§1-8. Connect the field, request, and representation
    contracts. TLS protection and certificate parsing remain external. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer HFContext
  HFUri HFResource HFOrigin HFTargetUri HFAuthority HFField HFSyntax HFMedia
  HFRepr HFVersion HFFieldPolicyRepresentation HFFieldPolicyMeaning
  HFFieldPolicyRoute HFFieldPolicyDate.
From FvHttp Require HFStatus HFMethod HFProxy HFVia HFGenerate HFValidator.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** §4.1, §7.1. The fragment belongs to the reference the user supplied,
    never to the resolved target. *)
Definition target_reference base text :=
  if matchb HFStatus.uri_reference text then
    let u := HFUri.resolve base (parse_ref text) in
    Some (mkRef (u_sch u) (u_auth u) (u_path u) (u_qry u) None)
  else None.
Theorem absolute_target base text target :
  u_sch base <> None -> target_reference base text = Some target ->
  matches HFStatus.uri_reference text /\ u_sch target <> None /\
  u_frag target = None /\ u_qry target = u_qry (HFUri.resolve base (parse_ref text)).
Proof.
  unfold target_reference. destruct (matchb _ _) eqn:E; [|discriminate].
  intros H R. injection R as <-. apply matchb_spec in E.
  destruct (u_sch base) eqn:B; [|contradiction].
  destruct (resolve_scheme base (parse_ref text) _ B) as [s S].
  cbn [u_sch u_frag u_qry]. rewrite S. intuition discriminate.
Qed.
Theorem https_default p :
  p = None \/ p = Some [] -> port_num Https p = 443.
Proof. intros [-> | ->]; reflexivity. Qed.
Theorem options_scope u v :
  u_path u = [] -> u_qry u = None -> u_path v <> [] ->
  ~ SameTarget s_OPTIONS u v.
Proof.
  intros A B C [_ D]. unfold server_wide in D. rewrite A,B in D.
  destruct (u_path v); [contradiction|discriminate].
Qed.
Definition field_references (extract : field -> list bytes) (fs : list field) :=
  forallb ref_clean (flat_map extract fs).
Theorem no_embedded_user extract fs f v a :
  field_references extract fs = true -> In f fs -> In v (extract f) ->
  (u_sch (parse_ref v) = None \/
    exists s sc, u_sch (parse_ref v) = Some s /\ scheme_of s = Some sc) ->
  u_auth (parse_ref v) = Some a -> a_user (parse_auth a) = None.
Proof.
  unfold field_references. rewrite forallb_forall. intros F I V S A.
  specialize (F v (proj2 (in_flat_map _ _ _) (ex_intro _ f (conj I V)))).
  unfold ref_clean in F. rewrite A in F.
  destruct S as [N | [s [sc [N K]]]]; rewrite N in F; try rewrite K in F;
    destruct (a_user (parse_auth a)); [discriminate|reflexivity|discriminate|reflexivity].
Qed.

(** §4.3.5. Input is the list of decoded subjectAltName iPAddress
    values, not text, CNs, or a mixture of different SAN types. *)
Definition ip_match host (addresses : list bytes) :=
  match ref_identity host with
  | Some (IpId ip) => existsb (bytes_eqb ip) addresses
  | _ => false
  end.
Theorem ip_match_exact h addresses :
  ip_match h addresses = true <->
  exists ip, ref_identity h = Some (IpId ip) /\ In ip addresses /\
    (length ip = 4 \/ length ip = 16).
Proof.
  unfold ip_match. destruct (ref_identity h) as [[ip|name]|] eqn:E;
    try (split; [discriminate|intros [x [H _]]; discriminate]).
  rewrite existsb_exists. split.
  - intros [x [I Q]]. apply bytes_eqb_eq in Q. subst x.
    exists ip. pose proof (ip_id_length h ip E). tauto.
  - intros [x [Q [I _]]]. injection Q as <-. exists ip.
    split; [assumption|apply bytes_eqb_eq; reflexivity].
Qed.

(** §§4.2.2, 4.3.2-3, 7.3.3. One direct exchange on one channel.
    The transport supplies end-to-end confidentiality and integrity
    observations for each direction. The client applies the existing
    certificate policy before sending. *)
Inductive access_event := ResolveHost | OpenTcp | TlsReady | SendRequest | AcceptReply.
Section Direct.
Context {Addr Cert : Type} (W : world Addr Cert) (c : channel Addr Cert)
  (o : origin) (cx : inbound) (q : request) (target : uref).
Definition connected_target :=
  origin_of target = Some o /\ Located W c o /\
  exists u, target_of cx q = Some u /\ SameTarget (req_method q) target u.
Definition direct_path :=
  [ResolveHost; OpenTcp] ++
  (match o_scheme o with Http => [] | Https => [TlsReady] end) ++ [SendRequest].
Definition protected (confidential intact : Prop) :=
  ch_cert c <> None /\ confidential /\ intact.
Inductive exchange (lv : level) (a : agent) (s : step)
  (sent_conf sent_int recv_conf recv_int : Prop) : list access_event -> Prop :=
| sent :
    connected_target -> Authoritative W c o -> MaySend lv W a s c o ->
    (o_scheme o = Https -> protected sent_conf sent_int) ->
    exchange lv a s sent_conf sent_int recv_conf recv_int direct_path
| answered :
    exchange lv a s sent_conf sent_int recv_conf recv_int direct_path ->
    (o_scheme o = Https -> protected recv_conf recv_int) ->
    exchange lv a s sent_conf sent_int recv_conf recv_int (direct_path ++ [AcceptReply]).

Theorem direct_http lv a s x y z t :
  connected_target -> o_scheme o = Http ->
  exchange lv a s x y z t [ResolveHost;OpenTcp;SendRequest].
Proof.
  intros K H. replace [ResolveHost;OpenTcp;SendRequest] with direct_path by
    (unfold direct_path; rewrite H; reflexivity).
  constructor; [assumption| |unfold MaySend; congruence|congruence].
  unfold Authoritative. rewrite H. left. exact (proj1 (proj2 K)).
Qed.
Theorem direct_https lv a s x y z t :
  connected_target -> o_scheme o = Https -> Authoritative W c o ->
  MaySend lv W a s c o -> protected x y ->
  exchange lv a s x y z t [ResolveHost;OpenTcp;TlsReady;SendRequest].
Proof.
  intros K H A S P.
  replace [ResolveHost;OpenTcp;TlsReady;SendRequest] with direct_path by
    (unfold direct_path; rewrite H; reflexivity).
  constructor; auto.
Qed.
Theorem secure_both_ways lv a s x y z t events :
  o_scheme o = Https -> exchange lv a s x y z t events ->
  Authoritative W c o /\ protected x y /\
  (events = [ResolveHost;OpenTcp;TlsReady;SendRequest] \/
   events = [ResolveHost;OpenTcp;TlsReady;SendRequest;AcceptReply] /\ protected z t).
Proof.
  intros H R. induction R as [K A S P|R [A [P _]] Q].
  - split; [assumption|]. split; [auto|left]. unfold direct_path. now rewrite H.
  - split; [assumption|]. split; [assumption|right]. split; [|auto].
    unfold direct_path. now rewrite H.
Qed.
End Direct.

(** §5.3. A proxy can split or combine list fields. Two legal layouts
    with a common source have the same ordered sequence of members. *)
Theorem regroup_order d source left right n :
  Combines d source left -> Combines d source right ->
  list_elems (field_values n left) = list_elems (field_values n right).
Proof.
  intros L R. rewrite (proj1 (combine_elems _ _ _ L n)).
  symmetry. exact (proj1 (combine_elems _ _ _ R n)).
Qed.

(** §5.6.1. Bound the count of actual members separately from empty
    slots. Quoted commas must not increase the number of slots. *)
Definition arity {T : Type} low (high : option nat) (xs : list T) :=
  low <= length xs /\ match high with None => True | Some n => length xs <= n end.
Definition list_sent low high E xs w :=
  arity low high xs /\ Send COMMA (fun v => E v /\ v <> []) xs w.
Theorem no_empty_member low high E xs w :
  list_sent low high E xs w -> arity low high xs /\ ~ In [] xs.
Proof.
  intros [A M]. split; [exact A|].
  destruct M as [|x rest tail [_ X] R]; [auto|].
  assert (N : ~ In [] rest).
  { clear A X. induction R as [|o1 o2 e l u _ _ [_ D] T IH]; cbn [In]; tauto. }
  cbn [In]. tauto.
Qed.
Definition slots (w : bytes) :=
  match w with [] => [] | _ => qsplit COMMA false false w end.
Definition read_bounded (budget : nat) w :=
  let raw := slots w in
  let members := pieces raw in
  if length raw - length members <=? budget then Some members else None.
Theorem read_with_empty_slots E xs w budget :
  (forall e, E e -> Solid COMMA e) -> Recv COMMA E xs w ->
  (read_bounded budget w = Some xs <-> length (slots w) - length xs <= budget) /\
  (budget < length (slots w) - length xs -> read_bounded budget w = None).
Proof.
  intros S R. pose proof (recv_reads COMMA E S eq_refl eq_refl xs w R) as L.
  assert (M : pieces (slots w) = xs).
  { rewrite <- L. destruct w; reflexivity. }
  unfold read_bounded. rewrite M. destruct (_ <=? _) eqn:D.
  - apply Nat.leb_le in D. intuition lia.
  - apply Nat.leb_gt in D. intuition (try discriminate; lia).
Qed.

(** §§5.6.5-6. Comments are enabled by a field's own grammar.
    Interpretation of parameters is chosen by the normalized parameter name. *)
Definition comment_allowed (permits : bytes -> bool) n c :=
  permits (lower n) = true /\ HFVia.Comment c.
Theorem no_comment permits n c :
  permits (lower n) = false -> ~ comment_allowed permits n c.
Proof. intros D [Y _]. congruence. Qed.
Definition parameter_match ci n v m w :=
  lower n = lower m /\ pnorm_by ci (lower n) v = pnorm_by ci (lower m) w.
Theorem parameter_case ci n v m w :
  parameter_match ci n v m w <->
  lower n = lower m /\ (if ci (lower n) then lower v = lower w else v = w).
Proof.
  unfold parameter_match, pnorm_by. split; intros [E H]; split; try exact E;
    rewrite <- E in *; destruct (ci (lower n)); assumption.
Qed.
Theorem media_case ci a b :
  same_media ci a b = true ->
  lower (m_type a) = lower (m_type b) /\ lower (m_sub a) = lower (m_sub b) /\
  forall n, map (pnorm_by ci n) (pvals n (m_params a)) =
            map (pnorm_by ci n) (pvals n (m_params b)).
Proof. apply same_media_iff. Qed.

(** §6.2. Only prior normal exchanges with this peer can witness a
    downgrade. The detector sees the status and header fields only. *)
Definition attempt := (bytes * version * response)%type.
Definition evidence (detect : nat -> list field -> bool) peer mine top
    (past : list attempt) :=
  exists v r, In (peer,v,r) past /\ ClientVersion Should mine top false v /\
    detect (rsp_status r) (rsp_fields r) = true.
Inductive choose_version detect peer mine top past v : Prop :=
| normal_version : ClientVersion Should mine top false v ->
    choose_version detect peer mine top past v
| lower_version :
    evidence detect peer mine top past ->
    ClientVersion Should mine top true v ->
    (exists normal, Highest mine top normal /\ ~ VLe normal v) ->
    choose_version detect peer mine top past v.
Theorem downgrade_witness detect peer mine top past v :
  choose_version detect peer mine top past v ->
  ~ ClientVersion Should mine top false v ->
  In v mine /\ evidence detect peer mine top past /\ past <> [].
Proof.
  intros V N. inversion V as [U|E C L]; [contradiction|].
  split; [exact (cv_own _ _ _ _ _ C)|]. split; [exact E|].
  destruct E as [w [r [I _]]]. intros Q. rewrite Q in I. contradiction.
Qed.

(** §6.4.1. Classify actual response body derivations before interpreting
    the octets left over after a protocol switch. *)
Theorem no_content_frames p eof m st minor fs x data trailers rest mode :
  RBody p eof m st minor fs x data trailers rest mode ->
  bodiless m st = true ->
  data = [] /\ trailers = [] /\ rest = x /\
  (tunnel m st = true -> mode = CTunnel).
Proof.
  unfold bodiless. inversion 1; subst;
    repeat match goal with H : _ = false |- _ => progress rewrite H end;
    intuition discriminate.
Qed.
Theorem connect_tunnel p eof st minor fs x data tr rest mode :
  200 <= st < 300 ->
  RBody p eof s_CONNECT st minor fs x data tr rest mode ->
  mode = CTunnel /\ data = [] /\ rest = x.
Proof.
  intros [L U] R. assert (T : tunnel s_CONNECT st = true).
  { unfold tunnel. rewrite (proj2 (Nat.leb_le _ _) L), (proj2 (Nat.ltb_lt _ _) U).
    reflexivity. }
  assert (B : bodiless s_CONNECT st = true) by (unfold bodiless; rewrite T; reflexivity).
  destruct (no_content_frames _ _ _ _ _ _ _ _ _ _ _ R B) as [D [_ [X M]]]. auto.
Qed.

(** §6.6.1. Compare the sender's available timestamps, including the
    exact time if it is among the available choices. *)
From FvHttp Require Import Conditional CacheMore.
Definition date_choice (available : nat -> Prop) moment stamp v :=
  DateWritten stamp v /\ Acquired Should available moment (to_seconds stamp).
Theorem best_date available moment stamp v year :
  date_choice available moment stamp v ->
  exists stamp_seconds, http_date year v = Some stamp_seconds /\
    available stamp_seconds /\
    forall t, available t -> gap stamp_seconds moment <= gap t moment.
Proof.
  intros [D [A C]]. exists (to_seconds stamp).
  split; [apply date_reads; assumption|]. auto.
Qed.

(** §7.3.1. This is the customary cache-first policy, not an obligation
    to hit a cache when request directives rule out reuse. *)
Definition cache_first (hit : bool) fallback := if hit then LocalCache else fallback.
Theorem cache_route hit configured usable same fallback :
  Routing false configured usable same fallback ->
  Routing hit configured usable same (cache_first hit fallback) /\
  (hit = true -> cache_first hit fallback = LocalCache).
Proof. intros F. destruct hit; split; [apply Hit; reflexivity|reflexivity|exact F|discriminate]. Qed.

(** §§7.6.1, 7.6.3. Apply semantics before removing the incoming fields.
    The output state can regenerate only its own options. *)
Definition hop_pipeline {State : Type} (apply_fields : State -> list field -> State)
    (known : bytes -> Prop) (own : State -> bytes -> Prop)
    before incoming outgoing after :=
  after = apply_fields before incoming /\ KnownHop Should known (own after) outgoing.
Theorem regenerated_after {State} (apply_fields : State -> list field -> State)
    known own before incoming outgoing after n :
  hop_pipeline apply_fields known own before incoming outgoing after ->
  known n -> field_values n outgoing <> [] -> own (apply_fields before incoming) n.
Proof. intros [-> H] K N. destruct (H eq_refl n K); congruence. Qed.

Definition inbound_gateway lv version px src dst :=
  ViaRequired Gateway true true /\ HFProxy.ViaOk lv version px src dst.
Theorem gateway_last lv version px src dst :
  inbound_gateway lv version px src dst ->
  exists old own comment,
    HFVia.via_elems (field_values HFProxy.s_via_n dst) = old ++ [own] /\
    HFVia.ViaMember (HFProxy.via_version version) (HFProxy.px_name px) comment own.
Proof. intros [_ [old [_ [own [E [c C]]]]]]. eauto 8. Qed.
Definition portal enabled inside alias real sent (port : option nat) :=
  Firewall Should enabled inside alias real sent /\
  (enabled = false -> inside = true -> port = None).
Theorem hide_inside alias real sent port :
  portal false true alias real sent port ->
  alias real sent /\ sent <> real /\ port = None.
Proof. intros [F P]. destruct (F eq_refl eq_refl eq_refl). auto. Qed.

(** §8.2. Metadata can describe a selected representation even when no
    bytes of that representation appear in this particular response. *)
Definition describes (p : HFMethod.repr) (r : resp) :=
  forall n, In n meta_names -> HFStatus.values n r <> [] ->
    HFStatus.values n r = field_values n (HFMethod.p_fields p).
Theorem header_only_metadata p st :
  describes p (mkResp st (HFMethod.p_fields p) []) /\
  rbody (mkResp st (HFMethod.p_fields p) []) = [].
Proof. split; [intros n I H; reflexivity|reflexivity]. Qed.

(** §8.3.2. A registration policy for new names, separate from the
    consumer's comparison of an already received charset parameter. *)
Definition charset_policy (registered : bytes -> Prop) lv name :=
  matches token name /\ (lv = Should -> registered (lower name)).
Theorem registration_case registered n m :
  charset_policy registered Should n -> lower n = lower m ->
  matches token m -> charset_policy registered Should m.
Proof. intros [_ A] E T. split; [exact T|]. rewrite <- E. exact A. Qed.

Definition multipart_message (fs : list field) parts data :=
  exists raw m b, field_values s_ctype fs = [raw] /\ MediaText m raw /\
    lower (m_type m) = B "multipart" /\ pvals (B "boundary") (m_params m) = [b] /\
    MultipartSent b parts data.
Theorem multipart_boundary fs parts data :
  multipart_message fs parts data ->
  exists raw m b, field_values s_ctype fs = [raw] /\ MediaText m raw /\
    pvals (B "boundary") (m_params m) = [b] /\
    HFMultipart.MultiBody true b parts data.
Proof. intros [v [m [b [F [M [_ [P [D _]]]]]]]]. eauto 9. Qed.

(** §8.4. The inherent encoding belongs to the media type, extra
    codings to Content-Encoding. Other metadata is evaluated on the
    coded representation unless the field explicitly has another scope. *)
Definition coded_rep C inherent extra raw media_data (p : HFMethod.repr) :=
  Applied C inherent raw media_data /\ Applied C extra media_data (HFMethod.p_data p) /\
  EncodingSent Should extra (HFMethod.p_fields p).
Definition metadata_subject (exception : option bytes) (p : HFMethod.repr) :=
  match exception with None => HFMethod.p_data p | Some other => other end.
Theorem extra_only C inherent extra raw d p :
  coded_rep C inherent extra raw d p ->
  codings Should (HFMethod.p_fields p) = extra /\
  Applied C (inherent ++ extra) raw (HFMethod.p_data p).
Proof.
  intros [I [E [_ O _]]]. split; [exact O|eapply applied_app; eauto].
Qed.
Theorem coded_metadata C inherent extra raw d p :
  lossless C -> coded_rep C inherent extra raw d p ->
  let subject := metadata_subject None p in
  Applied C extra d subject /\
  decode C (codings Should (HFMethod.p_fields p)) subject = Some d /\
  decode C (inherent ++ extra) subject = Some raw.
Proof.
  intros L R subject. destruct (extra_only _ _ _ _ _ _ R) as [K A].
  destruct R as [_ [E _]]. rewrite K. split; [exact E|].
  split; apply decode_applied; assumption.
Qed.

(** §8.5. The audience comes from the sender. The languages present
    in the document are intentionally not consulted. *)
Definition intended (wanted : bytes -> Prop) fs :=
  LanguageSent fs /\ forall t, wanted t <-> Audience fs None \/ Audience fs (Some (lower t)).
Theorem all_if_absent wanted fs :
  intended wanted fs -> field_values s_cl fs = [] -> forall t, wanted t.
Proof.
  intros [_ I] A t. apply I. left. constructor. now rewrite A.
Qed.

(** §8.7. Distinguish the sender's statement about the source of a
    request from the recipient's decision to trust that statement. *)
Definition source_link base (q : request) original :=
  located base (req_fields q) = Some original.
Theorem original_reference base q original :
  source_link base q original ->
  exists text, field_values s_cloc (req_fields q) = [text] /\
    matches HFStatus.uri_reference text /\ u_frag (parse_ref text) = None /\
    original = HFUri.resolve base (parse_ref text).
Proof.
  unfold source_link, located, loc_ok.
  destruct (field_values _ _) as [|v [|v' rest]]; try discriminate.
  destruct (_ && _) eqn:E; [|discriminate].
  apply andb_true_iff in E as [G F]. apply matchb_spec in G.
  destruct (u_frag (parse_ref v)) eqn:U; [discriminate|].
  intros R. injection R as <-. exists v. auto.
Qed.
Theorem distinct_requires_owner owner m target r u :
  ContentFor owner m target r u -> u <> target -> owner target u.
Proof. inversion 1; subst; intuition. Qed.

Definition created_location target r u :=
  status r = 201 /\ exists v, HFStatus.values HFStatus.s_location r = [v] /\
  HFStatus.values s_cloc r = [v] /\ loc_ok v = true /\
  u = HFUri.resolve target (parse_ref v).
Theorem created_current owner m target r u :
  created_location target r u -> ~ Equivalent u target -> owner target u ->
  ContentFor owner m target r u.
Proof.
  intros [C [v [_ [F [L Q]]]]] N O. apply CF_other; try assumption.
  - rewrite C. reflexivity.
  - unfold HFStatus.values in F. unfold located. now rewrite F,L,Q.
Qed.
Theorem created_target owner m target r u :
  created_location target r u -> Equivalent u target -> ContentFor owner m target r target.
Proof.
  intros [C [v [_ [F [L Q]]]]] E. apply CF_same with (u:=u); try assumption.
  - rewrite C. reflexivity.
  - unfold HFStatus.values in F. unfold located. now rewrite F,L,Q.
Qed.

(** §8.8.3. If a tag is available before writing content, place it
    in the header. A late tag may instead be placed in trailers. *)
Definition place_tag (late : bool) found :=
  if late then ([],HFValidator.tag_stamp found) else (HFValidator.tag_stamp found,[]).
Theorem early_tag late found :
  HFValidator.TagOk found ->
  let '(hd,tr) := place_tag late found in
  TagSections Should found hd tr /\ (late = false -> tr = []).
Proof.
  intros K. destruct late; cbn [place_tag]; unfold TagSections;
    cbn [app]; try rewrite app_nil_r; split; try apply HFValidator.tag_stamp_ok;
    intuition discriminate.
Qed.

(** §6.4.1. PUT supplies a desired state, POST an input for processing
    by the target. Both clauses specialize the existing method relation. *)
Theorem put_request {State} (A : HFMethod.app State) s q after :
  req_method q = B "PUT" -> HFMethod.Asked A s q after ->
  exists p, HFMethod.PutAsks A s q p /\
    HFMethod.SetAt A (HFMethod.a_target A q) (Some p) s after.
Proof.
  intros M. unfold HFMethod.Asked, HFMethod.is_m. rewrite M. exact (fun H => H).
Qed.
Theorem post_request {State} (A : HFMethod.app State) s q after :
  req_method q = B "POST" -> HFMethod.Asked A s q after ->
  exists created, HFMethod.a_act A s q after created.
Proof.
  intros M. unfold HFMethod.Asked, HFMethod.is_m. rewrite M. exact (fun H => H).
Qed.

(** §8.2. Any metadata actually sent in a HEAD or 304 field section
    describes the selected representation, not an empty payload. *)
Theorem metadata_only p method r n :
  (method = s_HEAD \/ status r = 304) ->
  HFStatus.Framed method r -> describes p r -> In n meta_names ->
  HFStatus.values n r <> [] ->
  rbody r = [] /\ HFStatus.values n r = field_values n (HFMethod.p_fields p).
Proof.
  intros K [F _] D I P. split; [apply F; left|auto].
  unfold bodiless, no_body. apply orb_true_iff. right.
  destruct K as [-> | ->]; [reflexivity|now rewrite orb_true_r].
Qed.

(** §4.2.5. Location permits a fragment. Content-Location requires
    the same reference grammar but without a fragment. *)
Theorem location_fragment v :
  loc_ok v = true <->
    matches HFStatus.uri_reference v /\ u_frag (parse_ref v) = None.
Proof.
  unfold loc_ok. rewrite andb_true_iff, matchb_spec.
  destruct (u_frag (parse_ref v)); intuition discriminate.
Qed.
