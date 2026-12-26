(** RFC 9113 §§8.2-8.3, 8.5, 8.6. Ordered decoded HPACK field lines.
    Distinguish sender grammar, mandatory receiver checks, recommended
    generic HTTP validation and field-specific processing. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition pseudo (n : bytes) : bool :=
  match n with [] => false | c :: _ => byte_eqb c COLON end.
Definition bare (n : bytes) : bytes := if pseudo n then tl n else n.

Definition name_octet c :=
  (33 <=? bnat c) && (bnat c <=? 126) &&
  negb ((65 <=? bnat c) && (bnat c <=? 90)) && negb (byte_eqb c COLON).

Definition value_octet c :=
  negb ((bnat c =? 0) || (bnat c =? 10) || (bnat c =? 13)).

Definition good_edge v := match v with
  | [] => true | c :: _ => negb (is_sp_htab c) end.

Definition minimal (f : field) :=
  forallb name_octet (bare (fst f)) && forallb value_octet (snd f) &&
  good_edge (snd f) && good_edge (rev (snd f)).

Definition generic (f : field) :=
  matches field_name (bare (fst f)) /\ matches field_value (snd f).

Definition checked_line (excuse : field -> Prop) (f : field) :=
  minimal f = true /\ (generic f \/ excuse f).

Definition constructed (input output : field) :=
  output = (lower (fst input), snd input) /\
  checked_line (fun _ => False) output.

Theorem cannot_waive excuse f : checked_line excuse f -> minimal f = true.
Proof. exact (@proj1 _ _). Qed.

Theorem names_visible excuse f c :
  checked_line excuse f -> In c (bare (fst f)) ->
  33 <= bnat c <= 126 /\ ~ (65 <= bnat c <= 90) /\ c <> COLON.
Proof.
  intros [M _] I. unfold minimal in M.
  repeat rewrite andb_true_iff in M. destruct M as [[[N _] _] _].
  apply forallb_forall with (x:=c) in N; [|exact I].
  unfold name_octet in N. repeat rewrite andb_true_iff in N.
  destruct N as [[[A B0] C] D]. apply Nat.leb_le in A, B0.
  split; [auto|]. split.
  - intros [H K]. apply Nat.leb_le in H, K. rewrite H, K in C. discriminate.
  - intros E. apply byte_eqb_eq in E. rewrite E in D. discriminate.
Qed.

Theorem values_clean excuse f c :
  checked_line excuse f -> In c (snd f) ->
  bnat c <> 0 /\ bnat c <> 10 /\ bnat c <> 13.
Proof.
  intros [M _] I. unfold minimal in M. repeat rewrite andb_true_iff in M.
  destruct M as [[[_ V] _] _]. apply forallb_forall with (x:=c) in V; [|exact I].
  unfold value_octet in V. repeat split; intros E; rewrite E in V; discriminate.
Qed.

Example interior_htab : minimal (B "x", [x61;HTAB;x62]) = true.
Proof. reflexivity. Qed.
Example trailing_space : minimal (B "x", [x61;SP]) = false.
Proof. reflexivity. Qed.
Example double_colon : minimal (B "::method", B "GET") = false.
Proof. reflexivity. Qed.
Example validate_more :
  checked_line (fun _ => True) (B "x(", B "a") /\
  ~ checked_line (fun _ => False) (B "x(", B "a").
Proof.
  split; [split; [reflexivity|auto]|].
  intros [_ [[N _]|F]]; [apply matchb_spec in N; discriminate|exact F].
Qed.

Inductive section := Request (m : bytes) | Response (status : nat)
                   | RequestTrailer | ResponseTrailer.

Definition forbidden : list bytes :=
  [s_connection; B "proxy-connection"; s_keep_alive; s_transfer_encoding; B "upgrade"].

Definition connection_free (extra : bytes -> Prop) (f : field) :=
  ~ In (lower (fst f)) forbidden /\ ~ extra (lower (fst f)).

(** The per-connection extension registry [extra] lists additional hop
    fields. TE is handled separately, on the combined header value. *)
Definition te_ok k (fs : list field) :=
  let vs := field_values (B "te") fs in
  vs = [] \/ (exists m, k = Request m /\ list_elems vs <> [] /\
      Forall (fun v => lower v = B "trailers") (list_elems vs)).

Definition remove_hop (src dst : list field) :=
  forall f, In f dst -> ~ In (lower (fst f)) (conn_options src).

Theorem te_request k fs :
  te_ok k fs -> field_values (B "te") fs <> [] ->
  exists m, k = Request m /\ forall v,
    In v (list_elems (field_values (B "te") fs)) -> lower v = B "trailers".
Proof.
  intros [E|[m [E [_ F]]]] N; [contradiction|].
  exists m. split; [assumption|]. apply Forall_forall. exact F.
Qed.

Example trailers_allowed m : te_ok (Request m) [(B "te", B "Trailers")].
Proof. right. exists m. split; [reflexivity|]. split; [discriminate|].
  constructor; [reflexivity|constructor]. Qed.

Example no_response_te st : ~ te_ok (Response st) [(B "te",B "trailers")].
Proof. intros [H|[m [H _]]]; discriminate. Qed.

Definition request_pseudos := [B ":method"; B ":scheme"; B ":authority"; B ":path"].
Definition standard k : list bytes :=
  match k with
  | Request _ => request_pseudos
  | Response _ => [B ":status"]
  | _ => []
  end.

(** All extension predicates are negotiated externally; they must be false
    for any standard pseudo-header and cannot authorize one in trailers. *)
Definition authorized (ext : section -> field -> Prop) k (f : field) :=
  In (fst f) (standard k) \/
  (~ In (fst f) (B ":status" :: request_pseudos) /\
   k <> RequestTrailer /\ k <> ResponseTrailer /\ ext k f).

Definition layout (ext : section -> field -> Prop) k (fs : list field) :=
  exists ps rs, fs = ps ++ rs /\
    Forall (fun f => pseudo (fst f) = true /\ authorized ext k f) ps /\
    Forall (fun f => pseudo (fst f) = false) rs /\ NoDup (map fst ps).

Theorem only_authorized ext k fs f :
  layout ext k fs -> In f fs -> pseudo (fst f) = true -> authorized ext k f.
Proof.
  intros (ps & rs & -> & P & R & _) I H. apply in_app_or in I.
  rewrite Forall_forall in *. destruct I as [I|I].
  - exact (proj2 (P _ I)).
  - specialize (R _ I). congruence.
Qed.

Theorem no_trailer_pseudo ext k fs f :
  k = RequestTrailer \/ k = ResponseTrailer -> layout ext k fs ->
  In f fs -> pseudo (fst f) = false.
Proof.
  intros K L I. destruct (pseudo (fst f)) eqn:P; [|reflexivity].
  destruct (only_authorized _ _ _ _ L I P) as [H|[_ [A [D _]]]].
  - destruct K; subst; contradiction.
  - tauto.
Qed.

Theorem pseudo_first ext k fs pre f post g :
  layout ext k fs -> fs = pre ++ f :: post -> pseudo (fst f) = false ->
  In g post -> pseudo (fst g) = false.
Proof.
  intros (ps & rs & E & P & R & _) -> F G.
  revert ps P E. induction pre as [|a pre IH]; intros [|b ps] P E.
  - simpl in E. subst rs. rewrite Forall_forall in R. apply R. right; exact G.
  - simpl in E. inversion E; subst. inversion P; subst. intuition congruence.
  - simpl in E. subst rs. rewrite Forall_forall in R. apply R.
    right. apply in_or_app. right. right. exact G.
  - simpl in E. injection E as _ E. inversion P; subst. eapply IH; eassumption.
Qed.

Theorem no_repeat ext k fs n :
  layout ext k fs -> pseudo n = true ->
  count_occ (list_eq_dec Byte.byte_eq_dec) (map fst fs) n <= 1.
Proof.
  intros (ps & rs & -> & _ & R & N) P. rewrite map_app, count_occ_app.
  assert (T : ~ In n (map fst rs)).
  { intros I. apply in_map_iff in I as [f [<- I]].
    rewrite Forall_forall in R. specialize (R _ I). congruence. }
  rewrite (proj1 (count_occ_not_In _ _ _) T), Nat.add_0_r.
  apply (proj1 (NoDup_count_occ _ _) N).
Qed.

(** For extension-free HTTP, supply [False] for both extension hooks.
    The generic URI handler for other schemes is a separate dependency.
    [excuse] applies only to the SHOULD check. *)
Record policy := Policy {
  excuse : field -> Prop;
  extra_hop : bytes -> Prop;
  negotiated : section -> field -> Prop;
  other_scheme : bytes -> bytes -> bytes -> list bytes -> Prop;
  extended_connect : list field -> Prop
}.

Definition base := Policy (fun _ => False) (fun _ => False)
  (fun _ _ => False) (fun _ _ _ _ => False) (fun _ => False).

Definition ordinary c m fs :=
  m <> s_CONNECT /\ matches method_r m /\
  exists s p, field_values (B ":scheme") fs = [s] /\
    field_values (B ":path") fs = [p] /\ matches scheme_r s /\
    let auth := field_values (B ":authority") fs in
    (((lower s = s_http \/ lower s = s_https) /\ web_path m p /\
        Forall (matches web_authority) auth) \/
     (lower s <> s_http /\ lower s <> s_https /\ other_scheme c m s p auth)).

Definition classic fs :=
  field_values (B ":scheme") fs = [] /\ field_values (B ":path") fs = [] /\
  exists v, field_values (B ":authority") fs = [v] /\
    matches connect_authority v /\ host_of v <> [].

Definition control c k fs :=
  match k with
  | Request m =>
    field_values (B ":method") fs = [m] /\
    (ordinary c m fs \/ (m = s_CONNECT /\ (classic fs \/ extended_connect c fs)))
  | Response st =>
    exists code, field_values (B ":status") fs = [code] /\
      matches status_code code /\ decimal_value code = st /\ st <> 101
  | _ => True
  end.

Record valid c k (fs : list field) : Prop := {
  octets : Forall (checked_line (excuse c)) fs;
  hops : Forall (connection_free (extra_hop c)) fs;
  trailers_te : te_ok k fs;
  order : layout (negotiated c) k fs;
  required : control c k fs
}.

Definition send c k fs :=
  valid c k fs /\ Forall generic fs /\
  match k with Response st => 100 <= st <= 599 | _ => True end.

Definition from_h1 c k src dst :=
  send c k dst /\ remove_hop src dst.

Theorem drop_nominated c k src dst f :
  from_h1 c k src dst -> In (lower (fst f)) (conn_options src) -> ~ In f dst.
Proof. intros [_ D] N I. exact (D _ I N). Qed.

Theorem prohibited c k fs f :
  In f fs -> In (lower (fst f)) forbidden -> ~ valid c k fs.
Proof.
  intros I H V. pose proof (hops _ _ _ V) as X. rewrite Forall_forall in X.
  exact (proj1 (X _ I) H).
Qed.

Theorem fails_minimum c k fs f :
  In f fs -> minimal f = false -> ~ valid c k fs.
Proof.
  intros I H V. pose proof (octets _ _ _ V) as X. rewrite Forall_forall in X.
  specialize (X _ I). destruct X. congruence.
Qed.

Theorem status_required c st fs :
  valid c (Response st) fs ->
  exists code, field_values (B ":status") fs = [code] /\
    matches status_code code /\ decimal_value code = st /\ st <> 101.
Proof. apply required. Qed.

Theorem no_upgrade c fs : ~ valid c (Response 101) fs.
Proof. intros V. destruct (status_required _ _ _ V) as (? & _ & _ & _ & N). auto. Qed.

Theorem method_required c m fs : valid c (Request m) fs ->
  field_values (B ":method") fs = [m].
Proof. intros V. exact (proj1 (required _ _ _ V)). Qed.

Theorem classic_connect fs : valid base (Request s_CONNECT) fs -> classic fs.
Proof.
  intros V. destruct (required _ _ _ V) as [_ [[N _]|[_ [C|X]]]].
  - contradiction.
  - exact C.
  - destruct X.
Qed.

Theorem required_path c m fs :
  valid c (Request m) fs -> m <> s_CONNECT ->
  exists p, field_values (B ":path") fs = [p].
Proof.
  intros V N. destruct (required _ _ _ V) as [_ [[_ [_ [s [p [_ [P _]]]]]]|[E _]]].
  - eauto.
  - contradiction.
Qed.

Theorem required_scheme c m fs :
  valid c (Request m) fs -> m <> s_CONNECT ->
  exists s, field_values (B ":scheme") fs = [s] /\ matches scheme_r s.
Proof.
  intros V N. destruct (required _ _ _ V) as [_ [[_ [_ [s [p [S [_ [M _]]]]]]]|[E _]]].
  - eauto.
  - contradiction.
Qed.

Theorem no_empty_http_path c m fs s :
  valid c (Request m) fs -> m <> s_CONNECT ->
  field_values (B ":scheme") fs = [s] ->
  lower s = s_http \/ lower s = s_https ->
  field_values (B ":path") fs <> [[]].
Proof.
  intros V N S H. destruct (required _ _ _ V) as [_ [O|[E _]]]; [|contradiction].
  destruct O as (_ & _ & s' & p & T & P & _ & W).
  rewrite S in T. injection T as <-.
  destruct W as [[_ [A _]]|[A [D _]]]; [|tauto].
  pose proof (path_nonempty _ _ A). congruence.
Qed.

Theorem status_unique c fs n m :
  valid c (Response n) fs -> valid c (Response m) fs -> n = m.
Proof.
  intros V W. destruct (status_required _ _ _ V) as (a & A & _ & X & _).
  destruct (status_required _ _ _ W) as (b & D & _ & Y & _). congruence.
Qed.

(** §8.2.3. Segment one ordered sequence of cookie-pairs into nonempty
    groups. A generic application or an H1 hop receives one value.
    The cookie-pair grammar belongs to the Cookie specification. *)
Fixpoint join_pairs (vs : list bytes) : bytes :=
  match vs with [] => [] | x :: xs =>
    match xs with [] => x | _ :: _ => x ++ [x3b;SP] ++ join_pairs xs end
  end.

Definition non_h2_cookies (values : list bytes) :=
  match values with [] => [] | _ => [join_pairs values] end.

Definition cookie_groups (pair : bytes -> Prop) (pairs values : list bytes) :=
  exists groups, Forall (fun group => group <> [] /\ Forall pair group) groups /\
    concat groups = pairs /\ map join_pairs groups = values.

Lemma join_nonempty a b : a <> [] -> b <> [] ->
  join_pairs (a ++ b) = join_pairs a ++ [x3b;SP] ++ join_pairs b.
Proof.
  induction a as [|x xs IH]; intros N M; [contradiction|].
  destruct xs as [|y ys].
  - destruct b; [contradiction|reflexivity].
  - change (x ++ [x3b; SP] ++ join_pairs ((y :: ys) ++ b) =
      (x ++ [x3b; SP] ++ join_pairs (y :: ys)) ++ [x3b; SP] ++ join_pairs b).
    rewrite IH by (try discriminate; assumption). repeat rewrite app_assoc. reflexivity.
Qed.

Theorem cookie_rejoin pair pairs values :
  cookie_groups pair pairs values -> non_h2_cookies values = non_h2_cookies pairs.
Proof.
  intros (groups & F & <- & <-). induction F as [|g gs [N P] F IH]; [reflexivity|].
  destruct gs as [|h hs].
  - cbn [map concat]. rewrite app_nil_r. destruct g; [contradiction|reflexivity].
  - inversion F as [|? ? [M _] _]; subst.
    assert (D : concat (h :: hs) <> []).
    { destruct h; [contradiction|discriminate]. }
    cbn [map concat] in *.
    change ([join_pairs g ++ [x3b; SP] ++ join_pairs (join_pairs h :: map join_pairs hs)] =
       non_h2_cookies (g ++ h ++ concat hs)).
    destruct (h ++ concat hs) as [|v vs] eqn:E; [contradiction|].
    cbn [non_h2_cookies] in IH. injection IH as IH.
    destruct g as [|t ts]; [contradiction|].
    change (join_pairs (join_pairs h :: map join_pairs hs) = join_pairs (v :: vs)) in IH.
    change ([join_pairs (t :: ts) ++ [x3b;SP] ++ join_pairs (join_pairs h :: map join_pairs hs)]
      = [join_pairs ((t :: ts) ++ v :: vs)]).
    rewrite join_nonempty by discriminate. rewrite IH. reflexivity.
Qed.

Example separated : cookie_groups (fun _ => True) [B "a=1"; B "b=2"]
    [B "a=1"; B "b=2"].
Proof. exists [[B "a=1"];[B "b=2"]]. repeat split; repeat constructor; discriminate. Qed.

Example combined : non_h2_cookies [B "a=1"; B "b=2"] = [B "a=1; b=2"].
Proof. reflexivity. Qed.
