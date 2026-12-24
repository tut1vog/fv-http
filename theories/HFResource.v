(** * HF-II-A, http and https URIs (HF41–HF43, RFC 9110 §4)

    One view of a URI for all of HF: the components of [HFUri.uref], the
    authority split into userinfo, host and port ([auth]), and what an
    http or https URI has to be ([HttpUri]).  The definitions the RFC
    layer already had are shown to agree with it: the grammar of the
    request-target ([http_rest_uri]), the authority [Spec] takes from it
    ([target_authority_uri], [uri_authority_uri]), and the target
    [LastHop] writes for an origin server ([origin_target_uri]).

    Normalization is in [HFOrigin]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser Proxy LastHop Conditional Range Cache Origin Sender Server ClientReq SenderRules
  HFUri.
Import ListNotations.

(** ** Schemes (HF42, §4.2) *)
Inductive scheme := Http | Https.
Definition scheme_of (s : bytes) : option scheme :=
  if bytes_eqb (lower s) Grammar.s_http then Some Http else if bytes_eqb (lower s) Grammar.s_https then Some Https else None.
Definition scheme_name (sc : scheme) : bytes := match sc with Http => Grammar.s_http | Https => Grammar.s_https end.
Definition port_of_scheme (sc : scheme) : nat := match sc with Http => 80 | Https => 443 end.

Lemma scheme_of_iff s sc : scheme_of s = Some sc <-> lower s = scheme_name sc.
Proof.
  unfold scheme_of. destruct (bytes_eqb (lower s) Grammar.s_http) eqn:E1; [apply bytes_eqb_eq in E1; rewrite E1; destruct sc; split; intros H; try reflexivity; discriminate H|].
  destruct (bytes_eqb (lower s) Grammar.s_https) eqn:E2; [apply bytes_eqb_eq in E2; rewrite E2; destruct sc; split; intros H; try reflexivity; discriminate H|].
  split; [discriminate|]. intros H. destruct sc; cbn [scheme_name] in H; rewrite H in E1, E2; discriminate.
Qed.
Lemma scheme_name_of sc : scheme_of (scheme_name sc) = Some sc.
Proof. destruct sc; reflexivity. Qed.
(** The same default ports as in the older [Sender.normalize]. *)
Lemma default_port_agrees sc : Sender.default_port (scheme_name sc) = Some (port_of_scheme sc).
Proof. destruct sc; reflexivity. Qed.

Lemma lower_letters s l : lower s = l -> forallb (fun b => (97 <=? bnat b) && (bnat b <=? 122)) l = true ->
  forall c, bnat c < 65 -> ~ In c s.
Proof.
  intros <- F c L I. rewrite forallb_forall in F. specialize (F (lower_byte c) (in_map lower_byte _ _ I)).
  apply andb_true_iff in F as [F _]. apply Nat.leb_le in F. unfold lower_byte in F. replace (65 <=? bnat c) with false in F by (symmetry; apply Nat.leb_gt; exact L).
  cbn [andb] in F. lia.
Qed.
Lemma scheme_chars s sc c : scheme_of s = Some sc -> bnat c < 65 -> ~ In c s.
Proof. intros H. apply scheme_of_iff in H. apply (lower_letters s _ H). destruct sc; reflexivity. Qed.
Lemma scheme_ne s sc : scheme_of s = Some sc -> s <> [].
Proof. intros H ->. discriminate H. Qed.

(** ** Authority (HF43, RFC 3986 §3.2) *)
Record auth := mkAuth { a_user : option bytes; a_host : bytes; a_port : option bytes }.

(** The digits after the last colon are the port. *)
Definition split_hp (a : bytes) : bytes * option bytes :=
  let d := fst (span is_digit_s (rev a)) in
  match skipn (length d) (rev a) with
  | b :: r => if byte_eqb b x3a then (rev r, Some (rev d)) else (a, None)
  | [] => (a, None)
  end.
Definition parse_auth (a : bytes) : auth :=
  let '(u, hp) := match split_first x40 a with Some (u, r) => (Some u, r) | None => (None, a) end in
  let '(h, p) := split_hp hp in mkAuth u h p.
Definition print_hp (h : bytes) (p : option bytes) : bytes := h ++ pre [x3a] p.
Definition print_auth (x : auth) : bytes := match a_user x with Some u => u ++ [x40] | None => [] end ++ print_hp (a_host x) (a_port x).

Lemma split_hp_host a : fst (split_hp a) = Spec.host_of a.
Proof. unfold split_hp, Spec.host_of. destruct (skipn _ _) as [|b r]; [reflexivity|]. change x3a with x3a. destruct (byte_eqb b x3a); reflexivity. Qed.

Lemma span_spec (p : byte -> bool) u : u = fst (span p u) ++ snd (span p u) /\ Forall (fun b => p b = true) (fst (span p u)) /\
  match snd (span p u) with [] => True | b :: _ => p b = false end.
Proof.
  induction u as [|b u (E & F & N)]; [repeat split; constructor|]. cbn [span]. destruct (p b) eqn:P; [|repeat split; [constructor|exact P]].
  destruct (span p u) as [l r]. cbn [fst snd List.app] in *. split; [congruence|]. split; [constructor; assumption|exact N].
Qed.
Lemma skip_span (p : byte -> bool) u : skipn (length (fst (span p u))) u = snd (span p u).
Proof. destruct (span_spec p u) as (E & _). rewrite E at 2. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Lemma print_split_hp a : print_hp (fst (split_hp a)) (snd (split_hp a)) = a.
Proof.
  unfold split_hp. rewrite skip_span. destruct (span_spec is_digit_s (rev a)) as (E & _ & _). destruct (snd (span is_digit_s (rev a))) as [|b r] eqn:S.
  - unfold print_hp. cbn [fst snd pre]. apply app_nil_r.
  - destruct (byte_eqb b x3a) eqn:B; [|unfold print_hp; cbn [fst snd pre]; apply app_nil_r]. apply byte_eqb_eq in B. subst b.
    unfold print_hp. cbn [fst snd pre]. apply (f_equal (@rev byte)) in E. rewrite rev_involutive, rev_app_distr in E. cbn [rev] in E.
    rewrite <- app_assoc in E. symmetry. exact E.
Qed.
Theorem print_parse_auth a : print_auth (parse_auth a) = a.
Proof.
  unfold parse_auth. destruct (split_first x40 a) as [[u r]|] eqn:E.
  - pose proof (print_split_hp r) as P. destruct (split_hp r) as [h p]. unfold print_auth. cbn [a_user a_host a_port fst snd] in *. rewrite P.
    apply split_first_spec in E. rewrite E, <- app_assoc. reflexivity.
  - pose proof (print_split_hp a) as P. destruct (split_hp a) as [h p]. exact P.
Qed.

(** What makes host and port readable: a colon in the host only inside
    brackets. *)
Definition Digits (p : bytes) : Prop := Forall (fun b => is_digit_s b = true) p.
Definition HostText (h : bytes) : Prop := ~ In x3a h \/ exists w, h = w ++ [x5d].
Lemma split_print_hp h p : HostText h -> match p with Some d => Digits d | None => True end -> split_hp (print_hp h p) = (h, p).
Proof.
  intros H D. unfold split_hp. rewrite skip_span. destruct p as [d|]; unfold print_hp; cbn [pre].
  - replace (rev (h ++ [x3a] ++ d)) with (rev d ++ x3a :: rev h) by (rewrite !rev_app_distr, <- app_assoc; reflexivity).
    assert (SP : span is_digit_s (rev d ++ x3a :: rev h) = (rev d, x3a :: rev h)).
    { apply Forall_rev in D. induction D as [|b l X _ IH]; [reflexivity|]. cbn [List.app span]. rewrite X, IH. reflexivity. }
    rewrite SP. cbn [fst snd]. change (byte_eqb x3a x3a) with true. cbv iota. rewrite !rev_involutive. reflexivity.
  - rewrite app_nil_r. destruct (span_spec is_digit_s (rev h)) as (E & _ & N). destruct (snd (span is_digit_s (rev h))) as [|b r] eqn:S; [reflexivity|].
    destruct (byte_eqb b x3a) eqn:B; [|reflexivity]. apply byte_eqb_eq in B. subst b. exfalso. destruct H as [H|(w & ->)].
    + apply H. apply in_rev. rewrite E. apply in_or_app. right. left. reflexivity.
    + rewrite rev_app_distr in S. cbn in S. discriminate S.
Qed.

(** The components of a legal authority. *)
Record AuthOk (x : auth) : Prop := mkAuthOk {
  ao_user : match a_user x with Some u => matches userinfo u | None => True end;
  ao_host : matches uri_host (a_host x);
  ao_port : match a_port x with Some p => matches port p | None => True end
}.

Lemma digits_port p : matches port p <-> Digits p.
Proof.
  split; [apply (alpha_ok_sound is_digit_s port); reflexivity|]. induction 1 as [|b l X _ IH]; [apply MStarNil|].
  change (b :: l) with ([b] ++ l). apply MStarCons; [|exact IH]. unfold is_digit_s in X. apply andb_true_iff in X as [X Y].
  apply Nat.leb_le in X, Y. apply MRange. change (bnat x30) with 48. change (bnat x39) with 57. lia.
Qed.
Lemma no_char (c : byte) r w : alpha_ok (fun b => negb (byte_eqb b c)) r = true -> matches r w -> ~ In c w.
Proof.
  intros A M I. pose proof (alpha_ok_sound _ _ _ A M) as F. rewrite Forall_forall in F. specialize (F c I). cbv beta in F.
  rewrite (proj2 (byte_eqb_eq c c) eq_refl) in F. discriminate F.
Qed.
Lemma host_text h : matches uri_host h -> HostText h.
Proof.
  intros M. unfold uri_host in M. cbn [RAlts] in M. inversion M as [| | |? ? ? L|? ? ? R| |]; subst.
  - right. unfold IP_literal in L. inversion L as [| |? ? u v _ V| | | |]; subst. inversion V as [| |? ? u' v' _ V'| | | |]; subst.
    inversion V' as [|? ? c B| | | | |]; subst. assert (c = x5d) as -> by (apply bnat_inj; lia). exists (u ++ u'). rewrite app_assoc. reflexivity.
  - left. inversion R as [| | |? ? ? L|? ? ? R'| |]; subst; [apply (no_char x3a IPv4address)|apply (no_char x3a reg_name)]; try reflexivity; assumption.
Qed.

Theorem parse_print_auth x : AuthOk x -> parse_auth (print_auth x) = x.
Proof.
  intros [U H P]. destruct x as [u h p]. cbn [a_user a_host a_port] in *. unfold parse_auth, print_auth. cbn [a_user a_host a_port].
  assert (HP : ~ In x40 (print_hp h p)).
  { unfold print_hp. apply notin_app; [apply (no_char x40 uri_host); [reflexivity|exact H]|]. destruct p as [p|]; cbn [pre]; [|intros []].
    apply notin_app; [intros [E|[]]; discriminate E|]. apply (no_char x40 port); [reflexivity|exact P]. }
  assert (SH : split_hp (print_hp h p) = (h, p)) by (apply split_print_hp; [exact (host_text h H)|destruct p; [apply digits_port; exact P|exact I]]).
  destruct u as [u|]; cbn [List.app].
  - rewrite <- app_assoc. cbn [List.app]. rewrite split_first_app by (apply (no_char x40 userinfo); [reflexivity|exact U]). rewrite SH. reflexivity.
  - destruct (split_first x40 (print_hp h p)) as [[l r]|] eqn:E; [|rewrite SH; reflexivity]. apply split_first_spec in E. exfalso. apply HP. rewrite E.
    apply in_or_app. right. left. reflexivity.
Qed.

Lemma opt_matches r w : matches (ROpt r) w <-> w = [] \/ matches r w.
Proof. split; [intros H; inversion H as [| | |? ? ? L|? ? ? R| |]; subst; [auto|inversion R; auto]|intros [->|H]; [apply MAltR; constructor|apply MAltL; exact H]]. Qed.
Lemma char_matches c w : matches (RChar c) w <-> w = [c].
Proof.
  split; [intros H; inversion H as [|? ? d B| | | | |]; subst; f_equal; apply bnat_inj; lia|intros ->; apply MRange; lia].
Qed.
Lemma seq_matches a b w : matches (RSeq a b) w <-> exists u v, w = u ++ v /\ matches a u /\ matches b v.
Proof. split; [intros H; inversion H; subst; eauto|intros (u & v & -> & U & V); apply MSeq; assumption]. Qed.

Lemma port_part w : matches (ROpt (RSeq (RChar x3a) port)) w <-> exists p, w = pre [x3a] p /\ match p with Some d => matches port d | None => True end.
Proof.
  rewrite opt_matches, seq_matches. split.
  - intros [->|(u & v & -> & U & V)]; [exists None; auto|]. apply char_matches in U as ->. exists (Some v). auto.
  - intros ([d|] & -> & D); [right; exists [x3a], d; repeat split; [apply char_matches; reflexivity|exact D]|left; reflexivity].
Qed.

(** The grammar and the components agree (HF41). *)
Theorem authority_iff a : matches authority a <-> AuthOk (parse_auth a).
Proof.
  split.
  - intros M. unfold authority in M. apply seq_matches in M as (u & v & -> & U & V). apply seq_matches in V as (h & w & -> & H & W).
    apply port_part in W as (p & -> & P). apply opt_matches in U.
    assert (E : exists o, u = match o with Some u => u ++ [x40] | None => [] end /\ match o with Some u => matches userinfo u | None => True end).
    { destruct U as [->|U]; [exists None; auto|]. apply seq_matches in U as (u1 & u2 & -> & U1 & U2). apply char_matches in U2 as ->. exists (Some u1). auto. }
    destruct E as (o & -> & O). assert (K : AuthOk (mkAuth o h p)) by (constructor; assumption).
    change (AuthOk (parse_auth (print_auth (mkAuth o h p)))). rewrite parse_print_auth by exact K. exact K.
  - intros [U H P]. rewrite <- (print_parse_auth a). unfold print_auth. destruct (parse_auth a) as [u h p]. cbn [a_user a_host a_port] in *.
    unfold authority. apply MSeq; [|apply MSeq; [exact H|apply port_part; eauto]]. apply opt_matches. destruct u as [u|]; [right|left; reflexivity].
    apply MSeq; [exact U|apply char_matches; reflexivity].
Qed.

(** Kinds of host; the first of the three that fits (RFC 3986 §3.2.2). *)
Inductive host_kind := KLiteral | KIPv4 | KName.
Definition kind_of (h : bytes) : host_kind := if matchb IP_literal h then KLiteral else if matchb IPv4address h then KIPv4 else KName.
Theorem kind_ok h : matches uri_host h ->
  match kind_of h with KLiteral => matches IP_literal h | KIPv4 => matches IPv4address h | KName => matches reg_name h end.
Proof.
  intros M. unfold kind_of. destruct (matchb IP_literal h) eqn:E1; [apply matchb_spec; exact E1|]. destruct (matchb IPv4address h) eqn:E2; [apply matchb_spec; exact E2|].
  unfold uri_host in M. cbn [RAlts] in M. inversion M as [| | |? ? ? L|? ? ? R| |]; subst; [apply matchb_spec in L; congruence|].
  inversion R as [| | |? ? ? L|? ? ? R'| |]; subst; [apply matchb_spec in L; congruence|exact R'].
Qed.

(** ** http and https URIs (HF42, HF43, §4.2.1, §4.2.2, §4.2.4) *)

(** No empty host for anyone: a sender does not write one, a recipient
    rejects it.  [Should]: no userinfo either; a sender MUST NOT write it,
    a recipient SHOULD take it for an error when it does not trust the
    source ([ui], what this recipient still accepts). *)
Record HttpUri (ui : bool) (u : uref) : Prop := mkHttpUri {
  hu_scheme : exists s sc, u_sch u = Some s /\ scheme_of s = Some sc;
  hu_auth : exists a, u_auth u = Some a /\ AuthOk (parse_auth a) /\ a_host (parse_auth a) <> [] /\ (ui = false -> a_user (parse_auth a) = None);
  hu_path : matches path_abempty (u_path u);
  hu_query : match u_qry u with Some q => matches query q | None => True end
}.

Definition http_uri_ok (ui : bool) (u : uref) : bool :=
  match u_sch u, u_auth u with
  | Some s, Some a => match scheme_of s with Some _ => true | None => false end && matchb authority a && negb (is_nil (a_host (parse_auth a))) &&
      (ui || match a_user (parse_auth a) with None => true | Some _ => false end)
  | _, _ => false
  end && matchb path_abempty (u_path u) && match u_qry u with Some q => matchb query q | None => true end.
Theorem http_uri_ok_iff ui u : http_uri_ok ui u = true <-> HttpUri ui u.
Proof.
  unfold http_uri_ok. split.
  - intros H. rewrite !andb_true_iff in H. destruct H as [[H P] Q]. apply matchb_spec in P.
    destruct (u_sch u) as [s|] eqn:S; [|discriminate H]. destruct (u_auth u) as [a|] eqn:A; [|discriminate H]. rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
    destruct (scheme_of s) as [sc|] eqn:SC; [|discriminate H1]. apply matchb_spec, authority_iff in H2. constructor; [exists s, sc; auto| |exact P|].
    + exists a. split; [exact A|]. split; [exact H2|]. split; [intros E; rewrite E in H3; discriminate H3|]. intros ->. destruct (a_user (parse_auth a)); [discriminate H4|reflexivity].
    + destruct (u_qry u); [apply matchb_spec; exact Q|exact I].
  - intros [(s & sc & S & SC) (a & A & O & N & U) P Q]. rewrite S, A, SC. apply authority_iff, matchb_spec in O. apply matchb_spec in P. rewrite O, P.
    destruct (a_host (parse_auth a)); [congruence|]. destruct (u_qry u) as [q|]; [apply matchb_spec in Q; rewrite Q|]; destruct ui; cbn; try reflexivity; rewrite (U eq_refl); reflexivity.
Qed.

Lemma http_uri_weaken u : HttpUri false u -> HttpUri true u.
Proof. intros [S (a & A & O & N & _) P Q]. constructor; [exact S|exists a; repeat split; auto; try apply O; discriminate|exact P|exact Q]. Qed.

Lemma host_ne_iff h : matches host_ne h <-> matches uri_host h /\ h <> [].
Proof.
  unfold host_ne, uri_host. cbn [RAlts]. split.
  - intros M. inversion M as [| | |? ? ? L|? ? ? R| |]; subst; [split; [apply MAltL; exact L|]|inversion R as [| | |? ? ? L|? ? ? R'| |]; subst; (split; [apply MAltR|])].
    + intros ->. apply matchb_spec in L. discriminate L.
    + apply MAltL. exact L.
    + intros ->. apply matchb_spec in L. discriminate L.
    + apply MAltR. inversion R' as [| |? ? u v U V| | | |]; subst. apply MStarCons; assumption.
    + intros ->. apply matchb_spec in R'. discriminate R'.
  - intros [M N]. inversion M as [| | |? ? ? L|? ? ? R| |]; subst; [apply MAltL; exact L|]. apply MAltR.
    inversion R as [| | |? ? ? L|? ? ? R'| |]; subst; [apply MAltL; exact L|]. apply MAltR. inversion R' as [| | | | | |? u v U V]; subst; [congruence|].
    apply MSeq; assumption.
Qed.

Lemma path_rooted p : matches path_abempty p -> Rooted p.
Proof.
  intros M. inversion M as [| | | | | |? u v U _]; subst; [left; reflexivity|right]. apply seq_matches in U as (c & w & -> & C & _). apply char_matches in C as ->.
  exists (w ++ v). reflexivity.
Qed.

(** Such a URI is one the reader of [HFUri] reads as its components. *)
Lemma http_uwf ui u : HttpUri ui u -> UWf u.
Proof.
  intros [(s & sc & S & SC) (a & A & AO & _ & _) P Q]. unfold UWf. rewrite S, A.
  assert (M : matches authority a) by (apply authority_iff; exact AO).
  split; [split; [exact (scheme_ne s sc SC)|]; repeat split; apply (scheme_chars s sc _ SC); vm_compute; lia|].
  split; [split; [|split; [|split]]; [apply (no_char _ authority); [reflexivity|exact M]..|exact (path_rooted _ P)]|].
  split; [discriminate|]. split; [apply (no_char _ path_abempty); [reflexivity|exact P]|]. split; [apply (no_char _ path_abempty); [reflexivity|exact P]|].
  destruct (u_qry u); [apply (no_char _ query); [reflexivity|exact Q]|exact I].
Qed.

Lemma query_part w : matches (ROpt (RSeq (RChar x3f) query)) w <-> exists q, w = pre [x3f] q /\ match q with Some q => matches query q | None => True end.
Proof.
  rewrite opt_matches, seq_matches. split.
  - intros [->|(u & v & -> & U & V)]; [exists None; auto|]. apply char_matches in U as ->. exists (Some v). auto.
  - intros ([d|] & -> & D); [right; exists [x3f], d; repeat split; [apply char_matches; reflexivity|exact D]|left; reflexivity].
Qed.

(** HF41: the grammar for what follows the scheme in a request-target, and
    in any reference without a fragment, is this notion of http URI. *)
Theorem http_rest_uri ui t rest : Spec.http_scheme t = Some rest ->
  (matches (http_rest ui) rest <-> HttpUri ui (parse_ref t) /\ u_frag (parse_ref t) = None).
Proof.
  intros H. unfold Spec.http_scheme in H. destruct (split_first COLON t) as [[s r]|] eqn:SF; [|discriminate H].
  assert (SC : exists sc, scheme_of s = Some sc) by (unfold scheme_of; destruct (bytes_eqb (lower s) Grammar.s_http); [eauto|]; destruct (bytes_eqb (lower s) Grammar.s_https); [eauto|discriminate H]).
  assert (r = rest) as -> by (destruct (_ || _); congruence). clear H. destruct SC as (sc & SC). apply split_first_spec in SF. split.
  - intros M. unfold http_rest in M. apply seq_matches in M as (w1 & w & -> & W1 & M).
    assert (w1 = [x2f; x2f]) as ->.
    { cbn [RStr] in W1. apply seq_matches in W1 as (c1 & c2 & -> & C1 & W1). apply char_matches in C1 as ->. apply seq_matches in W1 as (c3 & c4 & -> & C3 & W1).
      apply char_matches in C3 as ->. inversion W1; subst. reflexivity. }
    apply seq_matches in M as (u & w2 & -> & U & M). apply seq_matches in M as (h & w3 & -> & HN & M). apply seq_matches in M as (p & w4 & -> & P & M).
    apply seq_matches in M as (pa & q & -> & PA & Q). apply port_part in P as (po & -> & PO). apply query_part in Q as (qo & -> & QO). apply host_ne_iff in HN as [HM HN].
    assert (E : exists o, u = match o with Some u => u ++ [x40] | None => [] end /\ match o with Some u => matches userinfo u | None => True end /\ (ui = false -> o = None)).
    { destruct ui; [|inversion U; subst; exists None; auto]. apply opt_matches in U. destruct U as [->|U]; [exists None; repeat split; discriminate|].
      apply seq_matches in U as (u1 & u2 & -> & U1 & U2). apply char_matches in U2 as ->. exists (Some u1). repeat split; [exact U1|discriminate]. }
    destruct E as (o & -> & O & ON). set (x := mkAuth o h po). assert (K : AuthOk x) by (constructor; assumption).
    set (v := mkRef (Some s) (Some (print_auth x)) pa qo None). assert (V : HttpUri ui v).
    { constructor; [exists s, sc; auto| |exact PA|exact QO]. exists (print_auth x). split; [reflexivity|]. rewrite (parse_print_auth x K). auto. }
    assert (T : t = print_ref v).
    { rewrite SF. unfold v, print_ref, print_auth, print_hp, x. cbn [u_sch u_auth u_path u_qry u_frag a_user a_host a_port pre]. rewrite app_nil_r, <- !app_assoc. reflexivity. }
    rewrite T, (parse_print v (http_uwf ui v V)). split; [exact V|reflexivity].
  - intros [[(s' & sc' & S' & SC') (a & A & AO & HN & UN) P Q] F]. set (v := parse_ref t) in *. pose proof (print_parse t) as T. fold v in T.
    unfold print_ref in T. rewrite S', A, F in T. cbn [pre] in T. rewrite app_nil_r, <- app_assoc in T. cbn [List.app] in T.
    assert (E : split_first COLON t = Some (s', SLASH :: SLASH :: a ++ u_path v ++ pre [x3f] (u_qry v))).
    { rewrite <- T. apply split_first_app. apply (scheme_chars s' sc' _ SC'). vm_compute. lia. }
    rewrite SF, split_first_app in E by (apply (scheme_chars s sc _ SC); vm_compute; lia). injection E as _ ->.
    pose proof (print_parse_auth a) as PA. destruct (parse_auth a) as [o h po]. destruct AO as [AU AH AP]. cbn [a_user a_host a_port] in *. rewrite <- PA.
    unfold http_rest, print_auth, print_hp. cbn [a_user a_host a_port]. rewrite <- !app_assoc. change (SLASH :: SLASH :: ?x) with ([x2f; x2f] ++ x).
    apply MSeq; [apply matchb_spec; reflexivity|]. apply MSeq.
    + destruct ui; [|rewrite (UN eq_refl); constructor]. apply opt_matches. destruct o as [o|]; [right; apply MSeq; [exact AU|apply char_matches; reflexivity]|left; reflexivity].
    + apply MSeq; [apply host_ne_iff; auto|]. apply MSeq; [apply port_part; eauto|]. apply MSeq; [exact P|apply query_part; eauto].
Qed.

(** *** The older readers of a request-target *)
Lemma prefix_app a w : ~ In x2f a -> ~ In x3f a -> (w = [] \/ (exists r, w = x2f :: r) \/ (exists r, w = x3f :: r)) ->
  authority_prefix (a ++ w) = a /\ after_authority (a ++ w) = w.
Proof.
  intros N1 N2 W. induction a as [|c a IH].
  - destruct W as [->|[(r & ->)|(r & ->)]]; split; reflexivity.
  - cbn [List.app authority_prefix after_authority]. assert (byte_eqb c x2f || byte_eqb c x3f = false) as ->.
    { apply orb_false_iff. split; apply not_true_iff_false; intros E; apply byte_eqb_eq in E; subst c; [apply N1|apply N2]; left; reflexivity. }
    destruct IH as [-> ->]; [intros I; apply N1; right; exact I|intros I; apply N2; right; exact I|]. auto.
Qed.
Lemma after_at_app u acc : ~ In x40 u -> after_at u acc = rev acc ++ u.
Proof.
  revert acc. induction u as [|b u IH]; intros acc N; cbn [after_at]; [rewrite app_nil_r; reflexivity|].
  replace (byte_eqb b x40) with false by (symmetry; apply not_true_iff_false; intros E; apply byte_eqb_eq in E; apply N; left; exact E).
  rewrite IH by (intros I; apply N; right; exact I). cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma after_at_user u v acc : ~ In x40 v -> after_at (u ++ x40 :: v) acc = v.
Proof.
  intros N. revert acc. induction u as [|b u IH]; intros acc; cbn [List.app after_at].
  - change (byte_eqb x40 x40) with true. cbv iota. rewrite after_at_app by exact N. reflexivity.
  - destruct (byte_eqb b x40); apply IH.
Qed.

(** The text of an http URI, and what the older functions see in it. *)
Lemma http_text ui t : HttpUri ui (parse_ref t) -> u_frag (parse_ref t) = None ->
  exists s sc a, u_sch (parse_ref t) = Some s /\ scheme_of s = Some sc /\ u_auth (parse_ref t) = Some a /\
    t = s ++ COLON :: SLASH :: SLASH :: a ++ u_path (parse_ref t) ++ pre [x3f] (u_qry (parse_ref t)) /\
    authority_prefix (a ++ u_path (parse_ref t) ++ pre [x3f] (u_qry (parse_ref t))) = a /\
    after_authority (a ++ u_path (parse_ref t) ++ pre [x3f] (u_qry (parse_ref t))) = u_path (parse_ref t) ++ pre [x3f] (u_qry (parse_ref t)).
Proof.
  intros [(s & sc & S & SC) (a & A & AO & _) P Q] F. exists s, sc, a. do 3 (split; [assumption|]). split.
  - rewrite <- (print_parse t) at 1. unfold print_ref. rewrite S, A, F. cbn [pre]. rewrite app_nil_r, <- !app_assoc. reflexivity.
  - assert (M : matches authority a) by (apply authority_iff; exact AO). apply prefix_app; [apply (no_char _ authority); [reflexivity|exact M]..|].
    destruct (path_rooted _ P) as [->|(r & ->)]; [|right; left; eexists; reflexivity]. destruct (u_qry (parse_ref t)); [right; right; eexists; reflexivity|left; reflexivity].
Qed.
Lemma text_scheme s sc r : scheme_of s = Some sc -> Spec.http_scheme (s ++ COLON :: r) = Some r.
Proof.
  intros SC. unfold Spec.http_scheme. rewrite split_first_app by (apply (scheme_chars s sc _ SC); vm_compute; lia).
  apply scheme_of_iff in SC. rewrite SC. destruct sc; reflexivity.
Qed.

Theorem target_authority_uri ui t : HttpUri ui (parse_ref t) -> u_frag (parse_ref t) = None -> target_authority t = u_auth (parse_ref t).
Proof.
  intros H F. destruct (http_text ui t H F) as (s & sc & a & _ & SC & A & T & X & _). rewrite A. rewrite T at 1. unfold target_authority.
  rewrite (text_scheme s sc _ SC). change (byte_eqb SLASH x2f && byte_eqb SLASH x2f) with true. cbv iota. f_equal. exact X.
Qed.

Definition host_port (u : uref) : option bytes :=
  match u_auth u with Some a => Some (print_hp (a_host (parse_auth a)) (a_port (parse_auth a))) | None => None end.
Theorem uri_authority_uri ui t : HttpUri ui (parse_ref t) -> u_frag (parse_ref t) = None -> uri_authority t = host_port (parse_ref t).
Proof.
  intros H F. destruct (http_text ui t H F) as (s & sc & a & _ & SC & A & T & X & _). unfold host_port. rewrite A. rewrite T at 1. unfold uri_authority.
  rewrite split_first_app by (apply (scheme_chars s sc _ SC); vm_compute; lia).
  assert (forallb scheme_char s = true) as ->.
  { apply scheme_of_iff in SC. assert (L : forallb scheme_char (lower s) = true) by (rewrite SC; destruct sc; reflexivity). clear -L SC.
    assert (K : forallb (fun b => (97 <=? bnat b) && (bnat b <=? 122)) (lower s) = true) by (rewrite SC; destruct sc; reflexivity). clear SC L.
    induction s as [|c s IH]; [reflexivity|]. cbn [lower map forallb] in *. apply andb_true_iff in K as [K1 K2]. rewrite (IH K2), andb_true_r.
    revert K1. clear. destruct c; vm_compute; auto. }
  replace (is_nil s) with false by (pose proof (scheme_ne s sc SC); destruct s; [congruence|reflexivity]).
  cbn [negb andb]. change (byte_eqb SLASH x2f) with true. cbn [andb]. rewrite X. f_equal.
  destruct H as [_ (a' & A' & AO & _) _ _]. assert (a' = a) as -> by congruence. pose proof (print_parse_auth a) as PA. destruct (parse_auth a) as [o h p]. destruct AO as [AU AH AP].
  cbn [a_user a_host a_port] in *. rewrite <- PA. unfold print_auth. cbn [a_user a_host a_port].
  assert (N : ~ In x40 (print_hp h p)).
  { unfold print_hp. apply notin_app; [apply (no_char x40 uri_host); [reflexivity|exact AH]|]. destruct p as [p|]; cbn [pre]; [|intros []].
    apply notin_app; [intros [E|[]]; discriminate E|]. apply (no_char x40 port); [reflexivity|exact AP]. }
  destruct o as [o|]; [rewrite <- app_assoc; cbn [List.app]; apply after_at_user; exact N|apply after_at_app; exact N].
Qed.

(** What a proxy writes for an origin server is the path and query. *)
Theorem origin_target_uri ui m t : HttpUri ui (parse_ref t) -> u_frag (parse_ref t) = None ->
  origin_target m t = match u_path (parse_ref t), u_qry (parse_ref t) with
                      | [], None => if bytes_eqb m s_OPTIONS then [x2a] else [x2f]
                      | p, q => path_query p q end.
Proof.
  intros H F. destruct (http_text ui t H F) as (s & sc & a & _ & SC & A & T & _ & X). unfold origin_target.
  assert (target_rest t = Some (u_path (parse_ref t) ++ pre [x3f] (u_qry (parse_ref t)))) as ->.
  { rewrite T at 1. unfold target_rest. rewrite (text_scheme s sc _ SC). change (byte_eqb SLASH x2f && byte_eqb SLASH x2f) with true. cbv iota. f_equal. exact X. }
  destruct (path_rooted _ (hu_path _ _ H)) as [->|(r & ->)]; [destruct (u_qry (parse_ref t)); reflexivity|]. destruct (u_qry (parse_ref t)); reflexivity.
Qed.
