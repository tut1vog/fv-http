(** RFC 9114 §§4.2–4.3, 4.4. Decoded sections before conversion to a
    map. A duplicate, original case and relative order remain observable. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Inductive place := RequestHead | ResponseHead | Trailer.
Definition method_name := B ":method".
Definition scheme_name := B ":scheme".
Definition path_name := B ":path".
Definition authority_name := B ":authority".
Definition status_name := B ":status".
Definition te_name := B "te".
Definition cookie_name := B "cookie".
Definition predefined := [method_name; scheme_name; path_name; authority_name; status_name].

Definition pseudo (n : bytes) : bool :=
  match n with x3a :: _ => true | _ => false end.

Definition allowed_control at_ n :=
  match at_ with
  | RequestHead => In n [method_name; scheme_name; path_name; authority_name]
  | ResponseHead => n = status_name
  | Trailer => False
  end.

(** The additional pseudo-field hook requires actual negotiated semantics.
    A peer cannot promote an unknown name merely by sending it. *)
Definition additional := place -> field -> Prop.
Definition unextended : additional := fun _ _ => False.
Definition control_line (ext : additional) p (f : field) :=
  pseudo (fst f) = true /\ lower (fst f) = fst f /\ p <> Trailer /\
  (allowed_control p (fst f) \/
   (~ In (fst f) predefined /\ ext p f)).

Definition fixed_hop :=
  [s_connection; B "proxy-connection"; s_keep_alive; s_transfer_encoding; B "upgrade"].

(** TE has list syntax. Empty list elements do not denote codings.
    Only a request header may use this exception. *)
Definition te_exception p v :=
  p = RequestHead /\ Forall (fun t => lower t = B "trailers") (list_elems [v]).
Definition ordinary_line (more_hop : bytes -> Prop) p (f : field) :=
  let n := fst f in let v := snd f in
  pseudo n = false /\ lower n = n /\ matches field_name n /\ matches field_value v /\
  ~ In n fixed_hop /\ ~ more_hop n /\ (n = te_name -> te_exception p v).

Definition layout ext more_hop p (fs : list field) :=
  exists cs rs, fs = cs ++ rs /\ Forall (control_line ext p) cs /\
    Forall (ordinary_line more_hop p) rs.

Theorem each_line ext hop p fs f :
  layout ext hop p fs -> In f fs ->
  control_line ext p f \/ ordinary_line hop p f.
Proof.
  intros (cs & rs & -> & C & R) F.
  rewrite Forall_forall in C,R. apply in_app_or in F as [H|H]; auto.
Qed.

Theorem lowercase_required ext hop p fs n v :
  layout ext hop p fs -> In (n,v) fs -> lower n = n.
Proof.
  intros W F. destruct (each_line _ _ _ _ _ W F) as [[_ [L _]]|[_ [L _]]]; exact L.
Qed.

Theorem pseudo_context ext hop p fs n v :
  layout ext hop p fs -> In (n,v) fs -> pseudo n = true ->
  p <> Trailer /\ (allowed_control p n \/ (~ In n predefined /\ ext p (n,v))).
Proof.
  intros W F P. destruct (each_line _ _ _ _ _ W F) as [[_ [_ C]]|[O _]].
  - exact C.
  - change (pseudo n = false) in O. congruence.
Qed.

Theorem no_new_control hop p fs n v :
  layout unextended hop p fs -> In (n,v) fs -> pseudo n = true ->
  allowed_control p n.
Proof.
  intros W F P. destruct (pseudo_context _ _ _ _ _ _ W F P) as [_ [A|[_ X]]].
  - exact A.
  - destruct X.
Qed.

Theorem pseudo_before_regular ext hop p fs i j f g :
  layout ext hop p fs ->
  nth_error fs i = Some f -> nth_error fs j = Some g ->
  pseudo (fst f) = false -> pseudo (fst g) = true -> j < i.
Proof.
  intros (cs & rs & -> & C & R) F G O P.
  rewrite Forall_forall in C,R.
  assert (length cs <= i).
  { destruct (lt_dec i (length cs)) as [I|I]; [|lia].
    rewrite nth_error_app1 in F by exact I.
    destruct (C f (nth_error_In _ _ F)) as [H _]. congruence. }
  destruct (lt_dec j (length cs)) as [J|J]; [lia|].
  rewrite nth_error_app2 in G by lia.
  destruct (R g (nth_error_In _ _ G)) as [H' _]. congruence.
Qed.

Theorem no_transfer_encoding ext hop p fs v :
  layout ext hop p fs -> ~ In (s_transfer_encoding,v) fs.
Proof.
  intros W F. destruct (each_line _ _ _ _ _ W F) as [[P _]|[_ [_ [_ [_ [N _]]]]]].
  - discriminate.
  - apply N. right; right; right; left. reflexivity.
Qed.

Theorem te_request_only ext hop p fs v :
  layout ext hop p fs -> In (te_name,v) fs -> te_exception p v.
Proof.
  intros W F. destruct (each_line _ _ _ _ _ W F) as [[P _]|[_ [_ [_ [_ [_ [_ T]]]]]]].
  - discriminate.
  - exact (T eq_refl).
Qed.

(** H1 transformation. The input here is the list of old regular fields;
    an outgoing HTTP/3 proxy may independently add new fields. *)
Definition strip_required fs n :=
  In n fixed_hop \/ n = te_name \/ In n (conn_options fs).
Definition kept_from_h1 (other : bytes -> Prop) fs (retained : list field) :=
  forall n v, In (n,v) retained -> In (n,v) fs /\
    ~ strip_required fs (lower n) /\ ~ other (lower n).
Theorem nominated_removed other fs out n v :
  kept_from_h1 other fs out -> In (n,v) fs ->
  In (lower n) (conn_options fs) -> ~ In (n,v) out.
Proof.
  intros K F C O. apply (proj1 (proj2 (K n v O))). right; right; exact C.
Qed.

(** Fields to encode. Normalization on output cannot repair an uppercase
    field already received from a peer. *)
Definition encode_names (fs : list field) :=
  map (fun f => (lower (fst f), snd f)) fs.
Theorem name_encoded fs i n v :
  nth_error fs i = Some (n,v) ->
  nth_error (encode_names fs) i = Some (lower n,v).
Proof. intros E. unfold encode_names. rewrite nth_error_map, E. reflexivity. Qed.

(** Control projections. Non-web schemes can supply their own path,
    mandatory-authority and authority syntax rules. *)
Definition optional_value (vs : list bytes) (a : option bytes) :=
  vs = match a with Some v => [v] | None => [] end.
Definition web_scheme s := lower s = s_http \/ lower s = s_https.
Definition nonweb := bytes -> bytes -> bytes -> option bytes -> option bytes -> Prop.

Definition ordinary_target (extra : nonweb) m s p a h :=
  m <> s_CONNECT /\ matches method_r m /\ matches scheme_r s /\
  ((web_scheme s /\ web_path m p /\ syntax a /\ syntax h /\ h3_required a h) \/
   (~ web_scheme s /\ extra m s p a h)).

Definition connect_endpoint a :=
  matches connect_authority a /\ port_ok a = true /\ host_of a <> [].

Definition request_control (extra : nonweb) fs m :=
  field_values method_name fs = [m] /\
  ( (m = s_CONNECT /\ field_values scheme_name fs = [] /\
     field_values path_name fs = [] /\
     exists a, field_values authority_name fs = [a] /\ connect_endpoint a)
  \/ exists s p a h, field_values scheme_name fs = [s] /\
      field_values path_name fs = [p] /\
      optional_value (field_values authority_name fs) a /\
      optional_value (field_values s_host fs) h /\
      ordinary_target extra m s p a h ).

Definition response_control fs st :=
  exists v, field_values status_name fs = [v] /\ matches status_code v /\
    decimal_value v = st /\ 100 <= st < 600 /\ st <> 101.

Theorem status_unique fs x y :
  response_control fs x -> response_control fs y -> x = y.
Proof. intros (a & A & _ & X & _) (b & B0 & _ & Y & _). congruence. Qed.

Theorem missing_status fs st :
  field_values status_name fs = [] -> ~ response_control fs st.
Proof. intros E (v & V & _). congruence. Qed.

Theorem no_switching fs : ~ response_control fs 101.
Proof. intros (v & _ & _ & _ & _ & N). exact (N eq_refl). Qed.

Theorem connect_target extra fs :
  request_control extra fs s_CONNECT ->
  field_values scheme_name fs = [] /\ field_values path_name fs = [] /\
  exists a, field_values authority_name fs = [a] /\ connect_endpoint a.
Proof.
  intros [_ [[_ H]|(s & p & a & h & _ & _ & _ & _ & N & _)]].
  - exact H.
  - contradiction.
Qed.

Theorem method_unique extra fs m n :
  request_control extra fs m -> request_control extra fs n -> m = n.
Proof. intros [E _] [F _]. congruence. Qed.

Theorem web_projection extra fs m s :
  request_control extra fs m -> field_values scheme_name fs = [s] ->
  web_scheme s ->
  web_control (field_values method_name fs) (field_values scheme_name fs)
              (field_values path_name fs).
Proof.
  intros [M [[_ [E _]]|(s' & p & a & h & S & P & _ & _ & N & T & _ & D)]] F W.
  - congruence.
  - assert (s' = s) by congruence. subst s'.
    destruct D as [[_ [H _]]|[X _]]; [|contradiction].
    right. exists m,s,p. auto 9.
Qed.

(** Cookie. A split is witnessed by a nonempty partition of the
    cookie-pair sequence. Cookie-pair syntax comes from the cookie spec. *)
Fixpoint cookie_string (pairs : list bytes) : bytes :=
  match pairs with
  | [] => []
  | [x] => x
  | x :: rest => x ++ B "; " ++ cookie_string rest
  end.
Definition cookie_split (pair_ok : bytes -> Prop) pairs lines :=
  exists groups : list (list bytes),
    groups <> [] /\ Forall (fun g => g <> [] /\ Forall pair_ok g) groups /\
    concat groups = pairs /\ map cookie_string groups = lines.

Inductive destination := ToH2 | ToH3 | OtherContext.
Definition cookie_export dest fs (out : list bytes) :=
  let values := field_values cookie_name fs in
  match dest, values with
  | OtherContext, _ :: _ :: _ => out = [cookie_string values]
  | OtherContext, _ => out = values
  | _, _ => out = values \/ out = [cookie_string values] /\ values <> []
  end.

Theorem external_combines fs x y tail out :
  field_values cookie_name fs = x :: y :: tail ->
  cookie_export OtherContext fs out ->
  out = [cookie_string (x :: y :: tail)].
Proof. intros E. unfold cookie_export. rewrite E. auto. Qed.

Example cookie_delimiter :
  cookie_export OtherContext [(cookie_name,B "a=1"); (cookie_name,B "b=2")] [B "a=1; b=2"].
Proof. reflexivity. Qed.

Example split_possible (valid : bytes -> Prop) x y :
  valid x -> valid y -> cookie_split valid [x;y] [x;y].
Proof.
  intros X Y. exists [[x];[y]]. split; [discriminate|].
  split; [repeat constructor; auto; discriminate|].
  split; reflexivity.
Qed.

Fixpoint section_size (fs : list field) : nat :=
  match fs with
  | [] => 0
  | (n,v) :: rest => length n + length v + 32 + section_size rest
  end.

Definition exceeds (limit : option nat) fs :=
  match limit with None => False | Some bound => bound < section_size fs end.
Definition peer_advice limit fs (justified : Prop) :=
  exceeds limit fs -> justified.

Inductive size_action := Continue | Reply431 | DiscardReply | Decline.
Definition check_limit (server : bool) limit fs act :=
  match act with
  | Continue => True
  | Reply431 => server = true /\ exceeds limit fs
  | DiscardReply => server = false /\ exceeds limit fs
  | Decline => exceeds limit fs
  end.

Theorem size_append a b :
  section_size (a ++ b) = section_size a + section_size b.
Proof. induction a as [|[n v] a IH]; simpl; [reflexivity|rewrite IH; lia]. Qed.

Theorem advice_bound n fs :
  peer_advice (Some n) fs False <-> section_size fs <= n.
Proof. unfold peer_advice, exceeds. lia. Qed.

Example uncompressed_limit :
  check_limit true (Some 33) [(B "x",B "y")] Reply431 /\
  check_limit false (Some 33) [(B "x",B "y")] DiscardReply /\
  peer_advice (Some 34) [(B "x",B "y")] False.
Proof. unfold check_limit, peer_advice, exceeds. cbn. intuition lia. Qed.
