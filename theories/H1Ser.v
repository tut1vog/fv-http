(** * Serializing requests, and forwarding them (RFC 9112 §3–§6, RFC 9110 §7.6)

    The sender side of the request direction.

    - [ser f] writes a request in the one canonical form a strict sender
      produces: single SP in the request-line, HTTP/1.1, "name:value"
      field lines, CRLF everywhere, and the content framed by
      Content-Length (or not at all when it is empty).
    - [ser_ok f] says when [f] can be written that way: every element is
      in the strict grammar, there is exactly one Host, no
      Transfer-Encoding, no trailers, and Content-Length (if present)
      equals the length of the content.  These are the sender MUSTs of
      RFC 9112 §3, §5, §6.2, §6.3 and RFC 9110 §5.5, §7.2.
    - [ser_roundtrip]: the strict receiver reads [ser f] back as exactly
      [f], and stops right after it.  By [Mono.Req_mono] and
      [Main.spec_complete], so does every profile ([ser_all_profiles]).

    [fwd ps r] is what an intermediary sends on after receiving [r]
    (RFC 9110 §7.6): hop-by-hop fields and the connection options they
    name are removed (§7.6.1), the message is re-framed by
    Content-Length (RFC 9112 §6.1, §7.1.3: an intermediary that decodes
    chunked removes it), a Via field is added (RFC 9110 §7.6.3), and the
    version becomes the intermediary's own, HTTP/1.1 (RFC 9110 §6.2).

    [no_smuggling_through_proxy]: when a front end with any profile
    accepts a request and forwards it, every back end, whatever its
    profile, reads exactly one request from the forwarded bytes, with the
    same method, target and content, and the next request starts where
    the front end's next forwarded request starts.  Request smuggling
    through an RFC-conforming intermediary needs a deviation at one of
    the two ends. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main.
Import ListNotations.

(** ** Decimal numerals *)

Fixpoint digits (fuel n : nat) : bytes :=
  match fuel with
  | 0 => []
  | S fuel' =>
      let d := match Byte.of_nat (48 + n mod 10) with Some b => b | None => x30 end in
      if n <? 10 then [d] else digits fuel' (n / 10) ++ [d]
  end.

Definition dec (n : nat) : bytes := digits (S n) n.

Lemma digit_ok k : k < 10 ->
  let d := match Byte.of_nat (48 + k) with Some b => b | None => x30 end in
  matches DIGIT [d] /\ bnat d - 48 = k.
Proof.
  intros H. do 10 (destruct k as [|k]; [split; [apply MRange; vm_compute; lia|reflexivity]|]). lia.
Qed.

Lemma decimal_value_snoc u b : decimal_value (u ++ [b]) = decimal_value u * 10 + (bnat b - 48).
Proof. unfold decimal_value. rewrite fold_left_app. reflexivity. Qed.

Lemma digits_ok fuel : forall n, n < fuel ->
  matches content_length (digits fuel n) /\ decimal_value (digits fuel n) = n.
Proof.
  induction fuel as [|fuel IH]; intros n Hn; [lia|]. cbn [digits]. cbv zeta.
  destruct (digit_ok (n mod 10) (Nat.mod_upper_bound n 10 ltac:(lia))) as [Hd Hv].
  set (d := match Byte.of_nat (48 + n mod 10) with Some b => b | None => x30 end) in *.
  destruct (n <? 10) eqn:L.
  - apply Nat.ltb_lt in L. split.
    + apply plus_of; [discriminate|constructor; [apply matchb_spec; exact Hd|constructor]].
    + unfold decimal_value. change (0 * 10 + (bnat d - 48) = n). rewrite Hv, Nat.mod_small by lia. reflexivity.
  - apply Nat.ltb_ge in L.
    destruct (IH (n / 10)) as [Hm Hval]; [assert (n / 10 < n) by (apply Nat.div_lt; lia); lia|].
    split.
    + destruct (plus_charclass DIGIT _ eq_refl Hm) as [Hne F]. apply plus_of.
      * intros E. apply app_eq_nil in E as [_ E]. discriminate E.
      * apply Forall_app. split; [exact F|]. constructor; [apply matchb_spec; exact Hd|constructor].
    + rewrite decimal_value_snoc, Hval, Hv.
      rewrite (Nat.div_mod_eq n 10) at 3. lia.
Qed.

Lemma dec_ok n : matches content_length (dec n) /\ decimal_value (dec n) = n.
Proof. apply digits_ok. lia. Qed.

(** ** Lines *)

Definition lff (b : byte) : bool := negb (byte_eqb b LF).
Definition CRLF_b : bytes := [CR; LF].

Lemma split_lf_nolf c z : Forall (fun b => lff b = true) c -> split_lf (c ++ LF :: z) = Some (c, z).
Proof.
  induction 1 as [|b c Hb _ IH]; [reflexivity|]. simpl.
  unfold lff in Hb. apply negb_true_iff in Hb. rewrite Hb, IH. reflexivity.
Qed.

Lemma next_line_crlf c z : Forall (fun b => lff b = true) c ->
  next_line false (c ++ CR :: LF :: z) = LOk c z.
Proof.
  intros H. unfold next_line.
  replace (c ++ CR :: LF :: z) with ((c ++ [CR]) ++ LF :: z) by (rewrite <- app_assoc; reflexivity).
  rewrite split_lf_nolf; [|apply Forall_app; split; [exact H|constructor; [reflexivity|constructor]]].
  unfold strip_cr. rewrite rev_app_distr. simpl. rewrite rev_involutive. reflexivity.
Qed.

Lemma pline_strict pos c z : Forall (fun b => lff b = true) c ->
  pline strict pos (c ++ CR :: LF :: z) = LOk c z.
Proof.
  intros H. unfold pline. destruct pos; simpl; rewrite line_nocr; apply next_line_crlf; exact H.
Qed.

Lemma lff_method : alpha_ok lff method_r = true. Proof. vm_compute. reflexivity. Qed.
Lemma lff_target : alpha_ok lff request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma lff_version : alpha_ok lff HTTP_version = true. Proof. vm_compute. reflexivity. Qed.
Lemma lff_name : alpha_ok lff field_name = true. Proof. vm_compute. reflexivity. Qed.
Lemma lff_flr : alpha_ok lff field_line_rest = true. Proof. vm_compute. reflexivity. Qed.

(** ** The serializer *)

Definition s_HTTP11 : bytes := [x48; x54; x54; x50; x2f; x31; x2e; x31].

Definition ser_field (f : field) : bytes := fst f ++ COLON :: snd f ++ CRLF_b.

Definition ser (f : request) : bytes :=
  req_method f ++ SP :: req_target f ++ SP :: s_HTTP11 ++ CRLF_b ++
  flat_map ser_field (req_fields f) ++ CRLF_b ++ req_body f.

Definition field_ok (f : field) : bool :=
  matchb field_name (fst f) && matchb field_line_rest (snd f) && bytes_eqb (trim (snd f)) (snd f).

Definition cl_ok (fs : list field) (body : bytes) : bool :=
  match field_values s_content_length fs with
  | [] => is_nil body
  | [v] => matchb content_length v && (decimal_value v =? length body)
  | _ => false
  end.

(** ** Sender rules checkable on the message

    - RFC 9110 §5.6.1.1: "a sender MUST NOT generate empty list elements"
      ([no_empty_elems], for the list-valued fields the model sends).  A
      list with no element at all is another matter: "#element" is
      "[ 1#element ]", so its one line may be blank, except for
      Accept-Ranges, which is "1#range-unit" ([list_lines_ok]);
    - RFC 9111 §5.2: delta-seconds arguments of Cache-Control are sent in
      token form, never as a quoted-string ([cc_delta_ok]). *)
Definition sl_list_names : list bytes :=
  [[x63; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e];
   [x74; x65];
   [x75; x70; x67; x72; x61; x64; x65];
   [x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c];
   [x76; x61; x72; x79];
   [x74; x72; x61; x69; x6c; x65; x72];
   [x63; x6f; x6e; x74; x65; x6e; x74; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67];
   [x74; x72; x61; x6e; x73; x66; x65; x72; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67];
   [x76; x69; x61];
   [x61; x63; x63; x65; x70; x74; x2d; x72; x61; x6e; x67; x65; x73];
   [x61; x6c; x6c; x6f; x77];
   [x69; x66; x2d; x6d; x61; x74; x63; x68];
   [x69; x66; x2d; x6e; x6f; x6e; x65; x2d; x6d; x61; x74; x63; x68]].

Definition sl_cache_control : bytes := [x63; x61; x63; x68; x65; x2d; x63; x6f; x6e; x74; x72; x6f; x6c].

Definition sl_delta_names : list bytes :=
  [[x6d; x61; x78; x2d; x61; x67; x65];
   [x73; x2d; x6d; x61; x78; x61; x67; x65];
   [x6d; x61; x78; x2d; x73; x74; x61; x6c; x65];
   [x6d; x69; x6e; x2d; x66; x72; x65; x73; x68];
   [x73; x74; x61; x6c; x65; x2d; x77; x68; x69; x6c; x65; x2d; x72; x65; x76; x61; x6c; x69; x64; x61; x74; x65];
   [x73; x74; x61; x6c; x65; x2d; x69; x66; x2d; x65; x72; x72; x6f; x72]].

Definition sl_accept_ranges : bytes := [x61; x63; x63; x65; x70; x74; x2d; x72; x61; x6e; x67; x65; x73].

Definition full_line (v : bytes) : bool := forallb (fun u => negb (is_nil (trim u))) (split_list v).
Definition list_lines_ok (n : bytes) (vs : list bytes) : bool :=
  forallb full_line vs || match vs with [v] => is_nil (trim v) && negb (bytes_eqb n sl_accept_ranges) | _ => false end.
Definition no_empty_elems (fs : list field) : bool :=
  forallb (fun n => list_lines_ok n (field_values n fs)) sl_list_names.

Definition digit_b (b : byte) : bool := (48 <=? bnat b) && (bnat b <=? 57).

Definition cc_delta_ok (fs : list field) : bool :=
  forallb (fun v => forallb (fun el =>
    match split_first x3d (trim el) with
    | Some (n, a) => negb (existsb (bytes_eqb (lower (trim n))) sl_delta_names)
                     || (negb (is_nil a) && forallb digit_b a)
    | None => true
    end) (split_list v)) (field_values sl_cache_control fs).

Definition sender_lists_ok (fs : list field) : bool := no_empty_elems fs && cc_delta_ok fs.

Definition ser_ok (f : request) : bool :=
  matchb method_r (req_method f) && matchb request_target (req_target f) &&
  target_ok strict (req_method f) (req_target f) &&
  (fst (req_version f) =? 1) && (snd (req_version f) =? 1) &&
  forallb field_ok (req_fields f) && host_ok 1 (req_fields f) &&
  is_nil_list (field_values s_transfer_encoding (req_fields f)) &&
  is_nil_list (req_trailers f) && cl_ok (req_fields f) (req_body f) &&
  (negb (bytes_eqb (req_method f) s_CONNECT) || is_nil (req_body f)).

(** ** Round trip *)

Lemma flush_strict_field n v : field_ok (n, v) = true ->
  flush strict PFields (Some (n, v)) = Some [(n, v)].
Proof.
  unfold field_ok. simpl. intros H. rewrite !andb_true_iff in H. destruct H as [[_ Hv] Ht].
  apply bytes_eqb_eq in Ht. unfold flush, fvalue, frule. simpl. rewrite Hv, Ht. reflexivity.
Qed.

Lemma ser_fields_ok fs : forall cur o first z,
  flush strict PFields cur = Some o -> forallb field_ok fs = true ->
  Fields strict PFields cur first (flat_map ser_field fs ++ CRLF_b ++ z) (o ++ fs) z.
Proof.
  induction fs as [|[n v] fs IH]; intros cur o first z Hf Hok.
  - simpl. rewrite app_nil_r. eapply F_end; [|exact Hf].
    exact (pline_strict PFields [] z (Forall_nil _)).
  - simpl in Hok |- *. apply andb_true_iff in Hok as [Hn Hfs].
    pose proof Hn as Hn'. unfold field_ok in Hn'. simpl in Hn'.
    rewrite !andb_true_iff in Hn'. destruct Hn' as [[Hname Hval] _].
    apply matchb_spec in Hname, Hval.
    cbn [flat_map].
    replace ((ser_field (n, v) ++ flat_map ser_field fs) ++ CR :: LF :: z)
      with ((n ++ COLON :: v) ++ CR :: LF :: (flat_map ser_field fs ++ CR :: LF :: z))
      by (unfold ser_field, CRLF_b; cbn [fst snd]; rewrite <- !app_assoc; cbn [app];
          rewrite <- !app_assoc; reflexivity).
    change (o ++ (n, v) :: fs) with (o ++ ([(n, v)] ++ fs)).
    eapply F_field.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_name Hname)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_flr Hval)].
    + exact Hname.
    + exact Hf.
    + exact (IH _ _ false z (flush_strict_field n v Hn) Hfs).
Qed.

Lemma split_on_nosep sep u : Forall (fun b => byte_eqb b sep = false) u -> split_on sep u = [u].
Proof.
  induction 1 as [|b u Hb _ IH]; [reflexivity|]. simpl. rewrite Hb, IH. reflexivity.
Qed.

Lemma cl_pieces_single v : matches content_length v -> cl_pieces [v] = [v].
Proof.
  intros H. destruct (plus_charclass DIGIT _ eq_refl H) as [Hne F].
  unfold cl_pieces. simpl. rewrite app_nil_r.
  rewrite split_on_nosep.
  - simpl. f_equal. unfold trim, rtrim.
    destruct v as [|b v]; [congruence|].
    assert (Hl : forall u, Forall (fun b => matchb DIGIT [b] = true) u -> ltrim u = u).
    { intros u Hu. destruct Hu as [|c u Hc _]; [reflexivity|]. simpl.
      destruct c; vm_compute in Hc; try discriminate Hc; reflexivity. }
    rewrite (Hl _ F). rewrite (Hl (rev (b :: v))); [apply rev_involutive|].
    apply Forall_rev. exact F.
  - eapply Forall_impl; [|exact F]. intros c Hc. destruct c; vm_compute in Hc; try discriminate Hc; reflexivity.
Qed.

Lemma cl_elems_single v : matches content_length v -> cl_elems [v] = [v].
Proof.
  intros H. unfold cl_elems. rewrite (cl_pieces_single v H).
  destruct (plus_charclass DIGIT _ eq_refl H) as [Hne _].
  destruct v; [congruence|reflexivity].
Qed.

Lemma conn_noctl_fields fs : forallb field_ok fs = true -> conn_noctl fs = true.
Proof.
  intros Hfs. apply conn_noctl_of. apply Forall_forall. intros f Hf. eapply forallb_forall in Hfs; [|exact Hf].
  apply andb_true_iff in Hfs as [Hfs _]. apply andb_true_iff in Hfs as [_ Hfs]. apply matchb_spec. exact Hfs.
Qed.

Theorem ser_roundtrip f y : ser_ok f = true ->
  Req strict (ser f ++ y) f y (negb (persistent 1 (req_fields f))).
Proof.
  destruct f as [m t [maj minor] fs body tr]. unfold ser_ok. simpl.
  intros H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[[Hm Ht] Htg] Hmaj] Hmin] Hfs] Hho] Hte] Htr] Hcl] Hcn].
  apply matchb_spec in Hm, Ht. apply Nat.eqb_eq in Hmaj, Hmin. subst maj minor.
  apply is_nil_list_true in Htr. subst tr.
  apply is_nil_list_true in Hte.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  assert (Hbody : exists forced, Body strict 1 fs (body ++ y) body [] y forced /\ forced = false).
  { unfold cl_ok in Hcl. destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Ecl;
      try discriminate.
    - destruct body; [|discriminate]. exists false. split; [apply B_none; auto|reflexivity].
    - apply andb_true_iff in Hcl as [Hc Hn]. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn.
      exists false. split; [|reflexivity].
      eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
      + discriminate.
      + constructor; [exact Hc|constructor].
      + constructor; [exact Hn|constructor].
      + simpl. lia. }
  destruct Hbody as [forced [Hb ->]].
  assert (E : ser (mkRequest m t (1, 1) fs body []) ++ y =
              (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF :: (flat_map ser_field fs ++ CRLF_b ++ body ++ y)).
  { unfold ser. cbn [req_method req_target req_fields req_body].
    repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E.
  eapply R_intro.
  - eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict m t s_HTTP11 Hm Ht Hv).
    + exact (ser_fields_ok fs None [] true (body ++ y) eq_refl Hfs).
  - reflexivity.
  - exact Htg.
  - exact Hho.
  - exact (conn_noctl_fields fs Hfs).
  - unfold ReqBody. destruct (bytes_eqb m s_CONNECT) eqn:Ec; [|exact Hb].
    try rewrite Ec in Hcn. simpl in Hcn. destruct body; [|discriminate Hcn].
    repeat split; [reflexivity..|]. exact (Body_framing _ _ _ _ _ _ _ _ Hb).
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 fs); [reflexivity|discriminate].
Qed.

(** Every profile reads a serialized request back, up to SP runs, and
    stops right after it. *)
Corollary ser_all_profiles q f y : ser_ok f = true ->
  exists f' c, spec q (ser f ++ y) = OAccept f' y c /\ req_sim f f'.
Proof.
  intros H. exact (spec_complete q _ _ _ _ (Req_mono strict q (profile_le_strict q) _ _ _ _ (ser_roundtrip f y H))).
Qed.

(** ** Forwarding (RFC 9110 §7.6) *)

Definition s_keep_alive_n : bytes := [x6b; x65; x65; x70; x2d; x61; x6c; x69; x76; x65].
Definition s_proxy_connection : bytes :=
  [x70; x72; x6f; x78; x79; x2d; x63; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e].
Definition s_te_n : bytes := [x74; x65].
Definition s_upgrade : bytes := [x75; x70; x67; x72; x61; x64; x65].
Definition s_via : bytes := [x56; x69; x61].
Definition s_Content_Length : bytes :=
  [x43; x6f; x6e; x74; x65; x6e; x74; x2d; x4c; x65; x6e; x67; x74; x68].

(** Fields not forwarded: Connection and the options it names, the
    hop-by-hop fields of RFC 9110 §7.6.1 and RFC 9112 §9.6, and the
    framing fields, which the intermediary regenerates. *)
Definition hop (opts : list bytes) (n : bytes) : bool :=
  existsb (bytes_eqb n)
    ([s_connection; s_keep_alive_n; s_proxy_connection; s_te_n; s_transfer_encoding; s_upgrade;
      s_content_length] ++ opts).

(** RFC 9110 §7.6.3: Via = received-protocol RWS received-by, where the
    protocol name may be omitted for HTTP: "1.0" or "1.1", the version of
    the message as received, not the forwarded one. *)
Definition digit_byte (n : nat) : byte := match Byte.of_nat (48 + n) with Some b => b | None => x30 end.
Definition via_value (v : nat * nat) (ps : bytes) : bytes :=
  [digit_byte (fst v); x2e; digit_byte (snd v); SP] ++ ps.

(** [fwd] and [rfwd] remove Transfer-Encoding and send the content they
    read, which the parser has decoded only of chunked.  They are used only
    when chunked is the sole transfer coding ([te_plain]); with any other
    coding the intermediary answers itself (501 to a request, RFC 9112
    §6.1; 502 for a response). *)
Definition te_plain (fs : list field) : bool :=
  forallb (fun el => bytes_eqb (coding_name el) s_chunked) (list_elems (field_values s_transfer_encoding fs)).

Definition fwd_fields (ps : bytes) (r : request) : list field :=
  let fs := req_fields r in
  filter (fun f => negb (hop (conn_options fs) (lower (fst f)))) fs ++
  [(s_via, via_value (req_version r) ps)] ++
  (if is_nil (req_body r) then [] else [(s_Content_Length, dec (length (req_body r)))]).

Definition fwd (ps : bytes) (r : request) : request :=
  mkRequest (req_method r) (req_target r) (1, 1) (fwd_fields ps r) (req_body r) [].

(** An intermediary forwards [fwd ps r] when [ser_ok] holds of it (else it
    answers 400 or 502 itself).  Then, whatever the front end's profile
    and whatever the back end's: *)
Theorem no_smuggling_through_proxy p q x r rest c ps y :
  Req p x r rest c -> ser_ok (fwd ps r) = true ->
  exists f' c', spec q (ser (fwd ps r) ++ y) = OAccept f' y c' /\
    req_method f' = req_method r /\ req_target f' = req_target r /\ req_body f' = req_body r.
Proof.
  intros _ Hok. destruct (ser_all_profiles q _ y Hok) as (f' & c' & E & (Hm & Ht & _ & _ & Hb & _)).
  exists f', c'. simpl in Hm, Ht, Hb. auto.
Qed.

(** The re-framing never needs Transfer-Encoding: what [fwd] produces has
    none and carries a Content-Length that matches the content. *)
Definition kept (opts : list bytes) (fs : list field) : list field :=
  filter (fun f => negb (hop opts (lower (fst f)))) fs.

Lemma field_values_kept nm opts fs :
  In nm [s_connection; s_keep_alive_n; s_proxy_connection; s_te_n; s_transfer_encoding; s_upgrade;
         s_content_length] ->
  field_values nm (kept opts fs) = [].
Proof.
  intros Hin. unfold field_values, kept. induction fs as [|[n v] fs IH]; [reflexivity|]. simpl.
  destruct (hop opts (lower n)) eqn:H; simpl; [exact IH|].
  destruct (bytes_eqb (lower n) nm) eqn:E; simpl; [|exact IH].
  apply bytes_eqb_eq in E. rewrite E in H. unfold hop in H.
  assert (existsb (bytes_eqb nm) ([s_connection; s_keep_alive_n; s_proxy_connection; s_te_n;
            s_transfer_encoding; s_upgrade; s_content_length] ++ opts) = true).
  { apply existsb_exists. exists nm. split; [apply in_or_app; left; exact Hin|apply bytes_eqb_eq; reflexivity]. }
  congruence.
Qed.

Lemma fwd_fields_split ps r : fwd_fields ps r =
  kept (conn_options (req_fields r)) (req_fields r) ++ [(s_via, via_value (req_version r) ps)] ++
  (if is_nil (req_body r) then [] else [(s_Content_Length, dec (length (req_body r)))]).
Proof. reflexivity. Qed.

Lemma field_values_app nm a b : field_values nm (a ++ b) = field_values nm a ++ field_values nm b.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

Lemma fwd_no_te ps r : field_values s_transfer_encoding (fwd_fields ps r) = [].
Proof.
  rewrite fwd_fields_split, !field_values_app, field_values_kept by (simpl; tauto).
  destruct (is_nil (req_body r)); reflexivity.
Qed.

Lemma fwd_cl_ok ps r : cl_ok (fwd_fields ps r) (req_body r) = true.
Proof.
  unfold cl_ok. rewrite fwd_fields_split, !field_values_app, field_values_kept by (simpl; tauto).
  destruct (req_body r) as [|b body] eqn:Eb; [reflexivity|].
  destruct (dec_ok (length (b :: body))) as [Hc Hv].
  remember (dec (length (b :: body))) as d eqn:Ed. remember (length (b :: body)) as n eqn:En.
  simpl. apply matchb_spec in Hc. rewrite Hc, Hv, Nat.eqb_refl. reflexivity.
Qed.

(** So [ser_ok (fwd ps r)] only asks that what the intermediary keeps is
    in the strict grammar and names one Host: the framing conditions hold
    by construction. *)
Lemma fwd_ser_ok ps r :
  matchb method_r (req_method r) = true -> matchb request_target (req_target r) = true ->
  target_ok strict (req_method r) (req_target r) = true ->
  forallb field_ok (fwd_fields ps r) = true -> host_ok 1 (fwd_fields ps r) = true ->
  (bytes_eqb (req_method r) s_CONNECT = true -> req_body r = []) ->
  ser_ok (fwd ps r) = true.
Proof.
  intros Hm Ht Htg Hf Hh Hc. unfold ser_ok, fwd. cbn [req_method req_target req_version req_fields req_body req_trailers fst snd].
  rewrite Hm, Ht, Htg, Hf, Hh, fwd_no_te, fwd_cl_ok.
  destruct (bytes_eqb (req_method r) s_CONNECT); [rewrite Hc by reflexivity|]; reflexivity.
Qed.

(** The last hypothesis always holds of a received request. *)
Lemma Req_connect_nobody p x r x' c :
  Req p x r x' c -> bytes_eqb (req_method r) s_CONNECT = true -> req_body r = [].
Proof.
  intros H Hc. inversion H as [x0 m t maj minor fs x1 body tr x0' forced c0 _ _ _ _ _ Hb _]; subst.
  cbn [req_method req_body] in *. unfold ReqBody in Hb. rewrite Hc in Hb. apply Hb.
Qed.
