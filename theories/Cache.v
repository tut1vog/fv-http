(** * HTTP caching (RFC 9111)

    A cache's decisions as functions of the messages and of the cache's
    own choices ([cache_cfg]: shared or private, clock, disconnected,
    serving stale by an extension, the heuristic lifetime it picks,
    Range support, the qualified no-cache/private forms, case-insensitive
    dates, must-understand).

    - [cc fs]: the Cache-Control directives of a message (§5.2), names
      case-insensitive, arguments in token or quoted-string form.
      [cc_view]: the directives the cache knows; the first occurrence
      wins, an invalid delta-seconds argument counts as 0 (stale, §4.2.1),
      and every other directive is ignored ([unknown_directive_ignored],
      §5.2).
    - [lifetime]: s-maxage (shared), then max-age, then Expires - Date
      (an invalid Expires is in the past, §5.3), then the heuristic, only
      if no explicit time is present and the status or public/private
      allows it (§4.2.1, §4.2.2).
    - [current_age]: §4.2.3, the Age field read as its first member.
    - [may_store]: §3, §3.3, §3.5, §5.2.1.5, §5.2.2.3, §5.2.2.5, §5.2.2.7;
      [stored_fields]: what a shared cache keeps under a qualified private.
    - [reuse]: §4, §4.1, §4.2.4, §5.2.1, §5.2.2: serve, validate, forward,
      or 504.
    - [serve_fields]: the stored fields with one Age field (§4, §5.1),
      without the fields a qualified no-cache lists (§5.2.2.4).
    - [update_fields]: a 304 or HEAD response's fields replace stored
      ones of the same name (§3.2, §4.3.4).
    - [invalidates]: an unsafe method with a non-error status (§4.4). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range.
Import ListNotations.

(** ** Names *)

Definition s_cache_control : bytes := bytes_of [99;97;99;104;101;45;99;111;110;116;114;111;108].
Definition s_age : bytes := bytes_of [97;103;101].
Definition s_Age : bytes := bytes_of [65;103;101].
Definition s_date : bytes := bytes_of [100;97;116;101].
Definition s_expires : bytes := bytes_of [101;120;112;105;114;101;115].
Definition s_vary : bytes := bytes_of [118;97;114;121].
Definition s_authorization : bytes := bytes_of [97;117;116;104;111;114;105;122;97;116;105;111;110].
Definition d_max_age : bytes := bytes_of [109;97;120;45;97;103;101].
Definition d_s_maxage : bytes := bytes_of [115;45;109;97;120;97;103;101].
Definition d_no_cache : bytes := bytes_of [110;111;45;99;97;99;104;101].
Definition d_no_store : bytes := bytes_of [110;111;45;115;116;111;114;101].
Definition d_private : bytes := bytes_of [112;114;105;118;97;116;101].
Definition d_public : bytes := bytes_of [112;117;98;108;105;99].
Definition d_must_reval : bytes := bytes_of [109;117;115;116;45;114;101;118;97;108;105;100;97;116;101].
Definition d_proxy_reval : bytes := bytes_of [112;114;111;120;121;45;114;101;118;97;108;105;100;97;116;101].
Definition d_max_stale : bytes := bytes_of [109;97;120;45;115;116;97;108;101].
Definition d_min_fresh : bytes := bytes_of [109;105;110;45;102;114;101;115;104].
Definition d_only_if_cached : bytes := bytes_of [111;110;108;121;45;105;102;45;99;97;99;104;101;100].
Definition d_must_understand : bytes := bytes_of [109;117;115;116;45;117;110;100;101;114;115;116;97;110;100].

Definition known_directives : list bytes :=
  [d_max_age; d_s_maxage; d_no_cache; d_no_store; d_private; d_public;
   d_must_reval; d_proxy_reval; d_max_stale; d_min_fresh; d_only_if_cached; d_must_understand].

(** ** delta-seconds (§1.2.2): a value past 2^31 is 2^31. *)

Definition delta_cap : nat := 2 ^ 31.

Definition delta (u : bytes) : option nat :=
  match read_pos u with Some (n, []) => Some (if delta_cap <? n then delta_cap else n) | _ => None end.

Lemma delta_le u n : delta u = Some n -> n <= delta_cap.
Proof.
  unfold delta. destruct (read_pos u) as [[k [|]]|]; try discriminate.
  intros H; injection H as <-. destruct (Nat.ltb_spec delta_cap k); lia.
Qed.

(** ** Cache-Control (§5.2) *)

Record directive := mkDir { d_name : bytes; d_arg : option bytes }.

Fixpoint unesc (u : bytes) : bytes :=
  match u with
  | b :: r =>
      if byte_eqb b x5c then match r with c :: r' => c :: unesc r' | [] => [] end
      else b :: unesc r
  | [] => []
  end.

Definition unquote (u : bytes) : bytes :=
  match u with
  | b :: r =>
      if byte_eqb b x22 then
        match rev r with c :: r' => if byte_eqb c x22 then unesc (rev r') else u | [] => u end
      else u
  | [] => u
  end.

Definition parse_dir (e : bytes) : directive :=
  match split_first x3d e with
  | Some (n, v) => mkDir (lower (trim n)) (Some (unquote (trim v)))
  | None => mkDir (lower e) None
  end.

Definition cc (fs : list field) : list directive :=
  map parse_dir (list_elems (field_values s_cache_control fs)).

Definition first_arg (n : bytes) (ds : list directive) : option (option bytes) :=
  match find (fun d => bytes_eqb (d_name d) n) ds with Some d => Some (d_arg d) | None => None end.

Definition has (n : bytes) (ds : list directive) : bool :=
  match first_arg n ds with Some _ => true | None => false end.

Definition secs (a : option bytes) : nat :=
  match a with Some u => match delta u with Some k => k | None => 0 end | None => 0 end.

Definition num (n : bytes) (ds : list directive) : option nat := option_map secs (first_arg n ds).

(** The field names a qualified no-cache or private lists (§5.2.2.4,
    §5.2.2.7): [no-cache="a, b"]; empty for the unqualified form. *)
Definition arg_fields (n : bytes) (ds : list directive) : list bytes :=
  match first_arg n ds with
  | Some (Some u) => map lower (list_elems [u])
  | _ => []
  end.

Record ccv := mkV {
  v_max_age : option nat; v_s_maxage : option nat;
  v_no_cache : bool; v_no_store : bool; v_private : bool; v_public : bool;
  v_must_reval : bool; v_proxy_reval : bool;
  v_max_stale : option (option nat); v_min_fresh : option nat; v_only_if_cached : bool;
  v_no_cache_fields : list bytes; v_private_fields : list bytes; v_must_understand : bool }.

Definition cc_view (ds : list directive) : ccv :=
  mkV (num d_max_age ds) (num d_s_maxage ds)
      (has d_no_cache ds) (has d_no_store ds) (has d_private ds) (has d_public ds)
      (has d_must_reval ds) (has d_proxy_reval ds)
      (option_map (option_map (fun u => secs (Some u))) (first_arg d_max_stale ds))
      (num d_min_fresh ds) (has d_only_if_cached ds)
      (arg_fields d_no_cache ds) (arg_fields d_private ds) (has d_must_understand ds).

Lemma first_arg_skip n d ds : bytes_eqb (d_name d) n = false -> first_arg n (d :: ds) = first_arg n ds.
Proof. intros H. unfold first_arg. simpl. rewrite H. reflexivity. Qed.

(** §5.2: "A cache MUST ignore unrecognized cache directives." *)
Theorem unknown_directive_ignored d ds :
  existsb (bytes_eqb (d_name d)) known_directives = false ->
  cc_view (d :: ds) = cc_view ds.
Proof.
  intros H. unfold known_directives in H. cbn [existsb] in H.
  repeat match type of H with (_ || _) = false => apply orb_false_iff in H; destruct H as [? H] end.
  unfold cc_view, num, has, arg_fields. repeat rewrite first_arg_skip by assumption. reflexivity.
Qed.

(** ** Cache configuration and stored responses *)

(** The cache's own choices.  Besides the ones above:
    - [k_qualified]: whether the cache uses the qualified forms of
      no-cache and private (§5.2.2.4 "MAY use the response ... if the
      listed header fields are excluded", §5.2.2.7 "MAY store the remainder
      of the response message without those header fields").  A cache that
      does not treats them as the unqualified forms, which is also allowed.
    - [k_date_ci]: whether dates are matched case-insensitively (§4.2
      "a cache recipient SHOULD match the field value case-insensitively").
    - [k_mu]: [Some ss] if the cache implements the must-understand
      directive (§5.2.2.3), [ss] being the status codes whose caching
      requirements it understands and implements; [None] if it does not,
      in which case must-understand is an unknown directive. *)
Record cache_cfg := mkCfg {
  k_shared : bool; k_clock : bool; k_disconnected : bool; k_serve_stale : bool;
  k_year : nat; k_heur : nat; k_range : bool;
  k_qualified : bool; k_date_ci : bool; k_mu : option (list nat) }.

(** ** Dates matched case-insensitively (§4.2)

    [canon_case] lowers a value, then gives each letter run the case the
    HTTP-date grammar uses: an initial capital ("Sun", "Sunday", "Nov"),
    and "GMT" in capitals.  The grammar has no other letters, so a value
    is a valid date ignoring case exactly when its [canon_case] is. *)
Definition is_letter (b : byte) : bool := let n := bnat b in ((65 <=? n) && (n <=? 90)) || ((97 <=? n) && (n <=? 122)).

Definition upper_byte (b : byte) : byte :=
  let n := bnat b in
  if (97 <=? n) && (n <=? 122) then match Byte.of_nat (n - 32) with Some b' => b' | None => b end else b.

Definition letter_next (u : bytes) : bool := match u with b :: _ => is_letter b | [] => false end.

Fixpoint recase (prev : bool) (u : bytes) : bytes :=
  match u with
  | [] => []
  | b :: r =>
      if is_letter b then
        if prev then b :: recase true r
        else match r with
             | m :: t :: r' =>
                 if byte_eqb b x67 && byte_eqb m x6d && byte_eqb t x74 && negb (letter_next r')
                 then x47 :: x4d :: x54 :: recase true r'
                 else upper_byte b :: recase true r
             | _ => upper_byte b :: recase true r
             end
      else b :: recase false r
  end.

Definition canon_case (u : bytes) : bytes := recase false (lower u).

Definition cache_date (c : cache_cfg) (u : bytes) : option nat :=
  http_date (k_year c) (if k_date_ci c then canon_case u else u).

Definition cache_date_field (c : cache_cfg) (nm : bytes) (fs : list field) : option nat :=
  match field_values nm fs with [v] => cache_date c v | _ => None end.

(** §4.2: with [k_date_ci], two values that differ only in case give the
    same date. *)
Theorem date_case_insensitive c u u' :
  k_date_ci c = true -> lower u = lower u' -> cache_date c u = cache_date c u'.
Proof. intros H E. unfold cache_date, canon_case. rewrite H, E. reflexivity. Qed.

(** Without it the cache reads dates as the grammar writes them. *)
Theorem date_case_sensitive c nm fs :
  k_date_ci c = false -> cache_date_field c nm fs = date_field (k_year c) nm fs.
Proof.
  intros H. unfold cache_date_field, date_field, cache_date. rewrite H.
  destruct (field_values nm fs) as [|v [|]]; reflexivity.
Qed.

Record stored := mkSt {
  s_uri : bytes; s_req_method : bytes; s_req : list field; s_status : nat; s_resp : list field;
  s_req_time : nat; s_resp_time : nat }.

(** ** Freshness (§4.2) *)

Definition heur_status : list nat := [200; 203; 204; 206; 300; 301; 308; 404; 405; 410; 414; 501].

Definition date_value (c : cache_cfg) (st : stored) : nat :=
  match cache_date_field c s_date (s_resp st) with Some d => d | None => s_resp_time st end.

Definition expires_in (c : cache_cfg) (st : stored) : nat :=
  match cache_date_field c s_expires (s_resp st) with
  | Some e => e - date_value c st
  | None => 0
  end.

Definition explicit (c : cache_cfg) (st : stored) : option nat :=
  let v := cc_view (cc (s_resp st)) in
  match (if k_shared c then v_s_maxage v else None) with
  | Some n => Some n
  | None =>
      match v_max_age v with
      | Some n => Some n
      | None => if is_nil_list (field_values s_expires (s_resp st)) then None else Some (expires_in c st)
      end
  end.

Definition heuristic_ok (c : cache_cfg) (st : stored) : bool :=
  let v := cc_view (cc (s_resp st)) in
  existsb (Nat.eqb (s_status st)) heur_status || v_public v || (negb (k_shared c) && v_private v).

Definition lifetime (c : cache_cfg) (st : stored) : nat :=
  match explicit c st with
  | Some n => n
  | None => if heuristic_ok c st then k_heur c else 0
  end.

Definition age_value (fs : list field) : nat :=
  match list_elems (field_values s_age fs) with
  | v :: _ => match delta v with Some n => n | None => 0 end
  | [] => 0
  end.

Definition corrected_initial_age (c : cache_cfg) (st : stored) : nat :=
  Nat.max (s_resp_time st - date_value c st) (age_value (s_resp st) + (s_resp_time st - s_req_time st)).

Definition current_age (c : cache_cfg) (now : nat) (st : stored) : nat :=
  corrected_initial_age c st + (now - s_resp_time st).

Definition fresh (c : cache_cfg) (now : nat) (st : stored) : bool :=
  current_age c now st <? lifetime c st.

(** §4.2.1: s-maxage, then max-age, override Expires. *)
Theorem max_age_overrides_expires c st n :
  (k_shared c = false \/ v_s_maxage (cc_view (cc (s_resp st))) = None) ->
  v_max_age (cc_view (cc (s_resp st))) = Some n -> explicit c st = Some n.
Proof.
  intros Hs Hm. unfold explicit.
  destruct Hs as [Hs|Hs]; rewrite Hs; [|destruct (k_shared c)]; rewrite Hm; reflexivity.
Qed.

Theorem s_maxage_overrides c st n :
  k_shared c = true -> v_s_maxage (cc_view (cc (s_resp st))) = Some n -> explicit c st = Some n.
Proof. intros Hs Hm. unfold explicit. rewrite Hs, Hm. reflexivity. Qed.

(** §4.2.2: no heuristic when an explicit expiration time is present. *)
Theorem explicit_no_heuristic c st n : explicit c st = Some n -> lifetime c st = n.
Proof. intros H. unfold lifetime. rewrite H. reflexivity. Qed.

(** §5.3: an invalid Expires (e.g. "0") is already expired. *)
Theorem invalid_expires_expired c st now :
  (k_shared c = false \/ v_s_maxage (cc_view (cc (s_resp st))) = None) ->
  v_max_age (cc_view (cc (s_resp st))) = None ->
  field_values s_expires (s_resp st) <> [] ->
  cache_date_field c s_expires (s_resp st) = None ->
  fresh c now st = false.
Proof.
  intros Hs Hm He Hd. unfold fresh, lifetime, explicit, expires_in.
  destruct Hs as [Hs|Hs]; rewrite Hs; [|destruct (k_shared c)]; rewrite Hm;
    (destruct (field_values s_expires (s_resp st)); [congruence|]); simpl; rewrite Hd;
    apply Nat.ltb_ge; lia.
Qed.

(** §4.2.3: the age only grows with time and is never below the Age
    the response carried. *)
Theorem current_age_mono c st t1 t2 : t1 <= t2 -> current_age c t1 st <= current_age c t2 st.
Proof. unfold current_age. lia. Qed.

Theorem current_age_ge_age_value c st now : age_value (s_resp st) <= current_age c now st.
Proof. unfold current_age, corrected_initial_age. lia. Qed.

(** ** Storing (§3) *)

Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

Definition is_1xx_c (s : nat) : bool := (100 <=? s) && (s <? 200).

(** must-understand (§5.2.2.3): active when the cache implements it and
    the response carries it; then the response's no-store is ignored if
    the cache understands the status code, and the response is not stored
    otherwise. *)
Definition mu_active (c : cache_cfg) (v : ccv) : bool :=
  match k_mu c with Some _ => v_must_understand v | None => false end.

Definition mu_status_ok (c : cache_cfg) (status : nat) : bool :=
  match k_mu c with Some ss => existsb (Nat.eqb status) ss | None => false end.

Definition resp_no_store (c : cache_cfg) (status : nat) (v : ccv) : bool :=
  v_no_store v && negb (mu_active c v && mu_status_ok c status).

(** A qualified form, used only by a cache that implements it. *)
Definition qualified (c : cache_cfg) (ns : list bytes) : bool := k_qualified c && negb (is_nil_list ns).

(** private keeps a shared cache from storing the response, unless it is
    qualified: then only the listed fields are kept out ([stored_fields]). *)
Definition private_blocks (c : cache_cfg) (v : ccv) : bool :=
  k_shared c && v_private v && negb (qualified c (v_private_fields v)).

(** §3.3: a cache stores a 206 only if it understands its range unit:
    the response carries one Content-Range in bytes. *)
Definition s_cr_name : bytes := bytes_of [99;111;110;116;101;110;116;45;114;97;110;103;101].

Definition cr_understood (fs : list field) : bool :=
  match field_values s_cr_name fs with [v] => is_some (parse_content_range v) | _ => false end.

Definition may_store (c : cache_cfg) (m : bytes) (status : nat) (q fs : list field) : bool :=
  let v := cc_view (cc fs) in
  let qv := cc_view (cc q) in
  get_or_head m && negb (is_1xx_c status || (status =? 304))
  && (negb (status =? 206) || (k_range c && cr_understood fs))
  && negb (resp_no_store c status v || v_no_store qv || (mu_active c v && negb (mu_status_ok c status)))
  && negb (private_blocks c v)
  && (negb (k_shared c) || is_nil_list (field_values s_authorization q)
      || v_must_reval v || v_public v || is_some (v_s_maxage v))
  && (v_public v || (negb (k_shared c) && v_private v)
      || negb (is_nil_list (field_values s_expires fs)) || is_some (v_max_age v)
      || (k_shared c && is_some (v_s_maxage v))
      || existsb (Nat.eqb status) heur_status).

Ltac store_unfold H := unfold may_store in H; repeat rewrite andb_true_iff in H.

(** §3: a 304 is not a response to store; it only updates stored ones
    (§4.3.4). *)
Theorem not_modified_not_stored c m q fs : may_store c m 304 q fs = false.
Proof.
  apply not_true_iff_false. intros H. store_unfold H.
  destruct H as [[[[[[_ H] _] _] _] _] _]. rewrite orb_true_r in H. discriminate.
Qed.

(** §5.2.1.5, §5.2.2.5 *)
Theorem no_store_not_stored c m status q fs :
  resp_no_store c status (cc_view (cc fs)) = true \/ v_no_store (cc_view (cc q)) = true ->
  may_store c m status q fs = false.
Proof.
  intros Hn. apply not_true_iff_false. intros H. store_unfold H.
  destruct H as [[[[[[_ _] _] H] _] _] _]. apply negb_true_iff, orb_false_iff in H as [H _].
  apply orb_false_iff in H.
  destruct Hn as [Hn|Hn]; rewrite Hn in H; destruct H; discriminate.
Qed.

(** A cache that does not implement must-understand, or a response
    without it: the response's no-store applies as written. *)
Theorem no_store_without_mu c status v :
  mu_active c v = false -> resp_no_store c status v = v_no_store v.
Proof. intros H. unfold resp_no_store. rewrite H. simpl. apply andb_true_r. Qed.

(** §5.2.2.3: "the cache SHOULD ignore the no-store directive if it
    understands and implements the status code's caching requirements". *)
Theorem mu_ignores_no_store c status v :
  mu_active c v = true -> mu_status_ok c status = true -> resp_no_store c status v = false.
Proof. intros H1 H2. unfold resp_no_store. rewrite H1, H2. simpl. apply andb_false_r. Qed.

(** §5.2.2.3: must-understand "limits caching of the response to a cache
    that understands and conforms to the requirements for that response's
    status code". *)
Theorem mu_unknown_status_not_stored c m status q fs :
  mu_active c (cc_view (cc fs)) = true -> mu_status_ok c status = false ->
  may_store c m status q fs = false.
Proof.
  intros H1 H2. apply not_true_iff_false. intros H. store_unfold H.
  destruct H as [[[[[[_ _] _] H] _] _] _]. rewrite H1, H2, orb_true_r in H. discriminate.
Qed.

(** §5.2.2.7: unqualified private, or a cache that does not use the
    qualified form. *)
Theorem private_not_shared c m status q fs :
  k_shared c = true -> v_private (cc_view (cc fs)) = true ->
  qualified c (v_private_fields (cc_view (cc fs))) = false ->
  may_store c m status q fs = false.
Proof.
  intros Hs Hp Hq. apply not_true_iff_false. intros H. store_unfold H.
  destruct H as [[[[[[_ _] _] _] H] _] _]. unfold private_blocks in H. rewrite Hs, Hp, Hq in H. discriminate.
Qed.

(** ** Stored and served fields without the listed ones *)

Definition drop_named (ns : list bytes) (fs : list field) : list field :=
  filter (fun f => negb (existsb (bytes_eqb (lower (fst f))) ns)) fs.

Lemma field_values_drop_named n ns fs : In n ns -> field_values n (drop_named ns fs) = [].
Proof.
  intros Hn. induction fs as [|f fs IH]; [reflexivity|]. unfold drop_named in *. simpl.
  destruct (existsb (bytes_eqb (lower (fst f))) ns) eqn:E; simpl; [exact IH|].
  unfold field_values in *. simpl.
  destruct (bytes_eqb (lower (fst f)) n) eqn:F; [|exact IH].
  exfalso. apply bytes_eqb_eq in F. rewrite F in E.
  assert (existsb (bytes_eqb n) ns = true).
  { apply existsb_exists. exists n. split; [exact Hn|apply bytes_eqb_eq; reflexivity]. }
  congruence.
Qed.

(** What a cache keeps of a response it stores: a shared cache using the
    qualified private form leaves out the listed fields (§5.2.2.7). *)
Definition stored_fields (c : cache_cfg) (fs : list field) : list field :=
  let v := cc_view (cc fs) in
  if k_shared c && qualified c (v_private_fields v) then drop_named (v_private_fields v) fs else fs.

(** §5.2.2.7: "a shared cache MUST NOT store the listed header fields". *)
Theorem private_fields_not_stored c fs n :
  k_shared c = true -> qualified c (v_private_fields (cc_view (cc fs))) = true ->
  In n (v_private_fields (cc_view (cc fs))) ->
  field_values n (stored_fields c fs) = [].
Proof.
  intros Hs Hq Hn. unfold stored_fields. rewrite Hs, Hq. apply field_values_drop_named, Hn.
Qed.

(** ... "but MAY store the remainder of the response message": a
    qualified private alone does not keep a shared cache from storing. *)
Theorem private_qualified_no_block c v :
  qualified c (v_private_fields v) = true -> private_blocks c v = false.
Proof. intros H. unfold private_blocks. rewrite H. apply andb_false_r. Qed.

(** §3.5 *)
Theorem shared_authorization c m status q fs :
  may_store c m status q fs = true -> k_shared c = true ->
  field_values s_authorization q <> [] ->
  v_must_reval (cc_view (cc fs)) = true \/ v_public (cc_view (cc fs)) = true \/
  v_s_maxage (cc_view (cc fs)) <> None.
Proof.
  intros H Hs Ha. store_unfold H. destruct H as [[[[[[_ _] _] _] _] H] _].
  set (v := cc_view (cc fs)) in *. clearbody v. rewrite Hs in H. simpl in H.
  destruct (field_values s_authorization q); [congruence|]. simpl in H.
  destruct (v_must_reval v); [left; reflexivity|].
  destruct (v_public v); [right; left; reflexivity|].
  right; right. destruct (v_s_maxage v); [intro; discriminate|simpl in H; discriminate].
Qed.

(** §3.3, §3.4: partial content only with Range support; never a 1xx. *)
Theorem partial_needs_range c m q fs :
  may_store c m 206 q fs = true -> k_range c = true.
Proof.
  intros H. store_unfold H. destruct H as [[[[[[_ _] H] _] _] _] _]. apply andb_true_iff in H. tauto.
Qed.

(** §3.3: a 206 in a range unit the cache does not understand is not
    stored. *)
Theorem partial_unknown_unit c m q fs : cr_understood fs = false -> may_store c m 206 q fs = false.
Proof.
  intros Hu. apply not_true_iff_false. intros H. store_unfold H.
  destruct H as [[[[[[_ _] H] _] _] _] _]. rewrite Hu, andb_false_r in H. discriminate.
Qed.

Theorem store_only_get_head c m status q fs :
  may_store c m status q fs = true -> get_or_head m = true.
Proof. intros H. store_unfold H. tauto. Qed.

(** ** Reusing (§4) *)

Fixpoint lb_eqb (a b : list bytes) : bool :=
  match a, b with
  | x :: a', y :: b' => bytes_eqb x y && lb_eqb a' b'
  | [], [] => true
  | _, _ => false
  end.

Definition vary_names (fs : list field) : list bytes := map lower (list_elems (field_values s_vary fs)).

(** §4.1: every nominated field matches, after trimming; "*" never matches. *)
Definition vary_match (q : list field) (st : stored) : bool :=
  let ns := vary_names (s_resp st) in
  negb (existsb (bytes_eqb [x2a]) ns)
  && forallb (fun n => lb_eqb (map trim (field_values n q)) (map trim (field_values n (s_req st)))) ns.

Definition method_ok (m : bytes) (st : stored) : bool :=
  get_or_head m &&
  (bytes_eqb m (s_req_method st) || (bytes_eqb m s_HEAD_c && bytes_eqb (s_req_method st) s_GET)).

Definition stale_ok (c : cache_cfg) (qv : ccv) (staleness : nat) : bool :=
  k_disconnected c || k_serve_stale c ||
  match v_max_stale qv with Some None => true | Some (Some n) => staleness <=? n | None => false end.

Definition needs_validation (c : cache_cfg) (now : nat) (q : list field) (st : stored) : bool :=
  let v := cc_view (cc (s_resp st)) in
  let qv := cc_view (cc q) in
  let age := current_age c now st in
  let life := lifetime c st in
  negb (k_clock c) || (v_no_cache v && negb (qualified c (v_no_cache_fields v))) || v_no_cache qv
  || match v_max_age qv with Some n => n <? age | None => false end
  || match v_min_fresh qv with Some n => life <? age + n | None => false end
  || ((life <=? age) &&
      (v_must_reval v || (k_shared c && (v_proxy_reval v || is_some (v_s_maxage v)))
       || negb (stale_ok c qv (age - life)))).

Inductive cuse := CServe | CValidate | CForward | CGateway.

Definition unsafe (m : bytes) : bool :=
  negb (get_or_head m || bytes_eqb m s_OPTIONS_c || bytes_eqb m s_TRACE_c).

(** The primary cache key is the target URI and the method (§2); the
    request is [u], the absolute target URI.  A request with an unsafe
    method is written through (§4, §4.4), only-if-cached or not. *)
Definition key_ok (u m : bytes) (st : stored) : bool := bytes_eqb u (s_uri st) && method_ok m st.

Definition reuse (c : cache_cfg) (now : nat) (u m : bytes) (q : list field) (st : stored) : cuse :=
  let oic := v_only_if_cached (cc_view (cc q)) in
  if unsafe m then CForward
  else if negb (key_ok u m st && vary_match q st) then (if oic then CGateway else CForward)
  else if needs_validation c now q st then (if k_disconnected c || oic then CGateway else CValidate)
  else CServe.

Lemma reuse_serve c now u m q st :
  reuse c now u m q st = CServe ->
  bytes_eqb u (s_uri st) = true /\ method_ok m st = true /\ vary_match q st = true /\
  needs_validation c now q st = false.
Proof.
  unfold reuse, key_ok. destruct (unsafe m); [discriminate|].
  destruct (bytes_eqb u (s_uri st) && method_ok m st && vary_match q st) eqn:E;
    destruct (needs_validation c now q st), (k_disconnected c), (v_only_if_cached (cc_view (cc q)));
    cbn [negb orb]; intros H; try discriminate; repeat rewrite andb_true_iff in E; tauto.
Qed.

(** §2: a stored response is used only for its own target URI. *)
Theorem other_uri_not_served c now u m q st :
  bytes_eqb u (s_uri st) = false -> reuse c now u m q st <> CServe.
Proof. intros H Hr. apply reuse_serve in Hr. rewrite H in Hr. destruct Hr; discriminate. Qed.

(** §4.4, §5.2.1.7: an unsafe request is forwarded even with
    only-if-cached; the cache does not answer 504 for it. *)
Theorem unsafe_forwarded c now u m q st : unsafe m = true -> reuse c now u m q st = CForward.
Proof. intros H. unfold reuse. rewrite H. reflexivity. Qed.

(** §4 and §4.4: a cache never answers an unsafe method from storage. *)
Theorem unsafe_write_through c now u m q st :
  get_or_head m = false -> reuse c now u m q st <> CServe.
Proof. intros H Hr. apply reuse_serve in Hr as [_ [Hm _]]. unfold method_ok in Hm. rewrite H in Hm. discriminate. Qed.

(** §4.1: "Vary: *" always fails to match. *)
Theorem vary_star_never c now u m q st :
  In [x2a] (vary_names (s_resp st)) -> reuse c now u m q st <> CServe.
Proof.
  intros Hin Hr. apply reuse_serve in Hr as [_ [_ [Hv _]]]. unfold vary_match in Hv.
  apply andb_true_iff in Hv as [Hv _]. apply negb_true_iff in Hv.
  assert (existsb (bytes_eqb [x2a]) (vary_names (s_resp st)) = true).
  { apply existsb_exists. exists [x2a]. split; [exact Hin|reflexivity]. }
  congruence.
Qed.

Lemma needs_validation_false c now q st :
  needs_validation c now q st = false ->
  k_clock c = true /\
  v_no_cache (cc_view (cc (s_resp st))) && negb (qualified c (v_no_cache_fields (cc_view (cc (s_resp st))))) = false /\
  v_no_cache (cc_view (cc q)) = false /\
  (lifetime c st <=? current_age c now st) &&
    (v_must_reval (cc_view (cc (s_resp st))) ||
     (k_shared c && (v_proxy_reval (cc_view (cc (s_resp st))) || is_some (v_s_maxage (cc_view (cc (s_resp st))))))
     || negb (stale_ok c (cc_view (cc q)) (current_age c now st - lifetime c st))) = false.
Proof.
  unfold needs_validation. intros H. repeat rewrite orb_false_iff in H.
  destruct H as [[[[[H1 H2] H3] _] _] H6].
  apply negb_false_iff in H1. tauto.
Qed.

(** §5.2.2.4: no-cache (unqualified, or with a cache that does not use
    the qualified form): never used without validation; §5.2.1.4 too. *)
Theorem no_cache_validates c now u m q st :
  (v_no_cache (cc_view (cc (s_resp st))) = true /\
   qualified c (v_no_cache_fields (cc_view (cc (s_resp st)))) = false)
  \/ v_no_cache (cc_view (cc q)) = true ->
  reuse c now u m q st <> CServe.
Proof.
  intros Hn Hr. apply reuse_serve in Hr as [_ [_ [_ Hv]]]. apply needs_validation_false in Hv.
  destruct Hv as [_ [H1 [H2 _]]]. destruct Hn as [[A B]|A].
  - rewrite A, B in H1. discriminate.
  - congruence.
Qed.

(** §4.2: a cache without a clock revalidates on every use. *)
Theorem no_clock_validates c now u m q st : k_clock c = false -> reuse c now u m q st <> CServe.
Proof. intros Hc Hr. apply reuse_serve in Hr as [_ [_ [_ Hv]]]. apply needs_validation_false in Hv. destruct Hv. congruence. Qed.

(** §5.2.2.2, §5.2.2.8, §5.2.2.10: must-revalidate (and, in a shared
    cache, proxy-revalidate and s-maxage) forbid serving stale. *)
Theorem must_revalidate_no_stale c now u m q st :
  fresh c now st = false ->
  v_must_reval (cc_view (cc (s_resp st))) = true \/
  (k_shared c = true /\ (v_proxy_reval (cc_view (cc (s_resp st))) = true \/
                         v_s_maxage (cc_view (cc (s_resp st))) <> None)) ->
  reuse c now u m q st <> CServe.
Proof.
  intros Hf Hm Hr. apply reuse_serve in Hr as [_ [_ [_ Hv]]]. apply needs_validation_false in Hv.
  destruct Hv as [_ [_ [_ Hv]]]. unfold fresh in Hf. apply Nat.ltb_ge, Nat.leb_le in Hf.
  rewrite Hf, andb_true_l in Hv. apply orb_false_iff in Hv as [Hv _].
  destruct Hm as [Hm|[Hs [Hm|Hm]]].
  - rewrite Hm in Hv. discriminate.
  - rewrite Hs, Hm, orb_true_r in Hv. discriminate.
  - rewrite Hs in Hv. destruct (v_s_maxage _); [|congruence]. rewrite !orb_true_r in Hv. discriminate.
Qed.

(** §4.2.4: a stale response is served only when disconnected, when an
    extension allows it, or when the request's max-stale allows it. *)
Theorem stale_served_only_if_allowed c now u m q st :
  reuse c now u m q st = CServe -> fresh c now st = false ->
  k_disconnected c = true \/ k_serve_stale c = true \/ v_max_stale (cc_view (cc q)) <> None.
Proof.
  intros Hr Hf. apply reuse_serve in Hr as [_ [_ [_ Hv]]]. apply needs_validation_false in Hv.
  destruct Hv as [_ [_ [_ Hv]]]. unfold fresh in Hf. apply Nat.ltb_ge, Nat.leb_le in Hf.
  rewrite Hf, andb_true_l in Hv. apply orb_false_iff in Hv as [_ Hv]. apply negb_false_iff in Hv.
  unfold stale_ok in Hv. destruct (k_disconnected c); [left; reflexivity|].
  destruct (k_serve_stale c); [right; left; reflexivity|].
  right; right. destruct (v_max_stale _); [intro; discriminate|discriminate].
Qed.

(** §5.2.2.2: a disconnected cache answers 504 rather than serve a stale
    must-revalidate response. *)
Theorem disconnected_must_revalidate_504 c now u m q st :
  k_disconnected c = true -> fresh c now st = false ->
  v_must_reval (cc_view (cc (s_resp st))) = true ->
  unsafe m = false -> key_ok u m st = true -> vary_match q st = true ->
  reuse c now u m q st = CGateway.
Proof.
  intros Hd Hf Hm Hu Ho Hv. unfold reuse. rewrite Hu, Ho, Hv. simpl.
  replace (needs_validation c now q st) with true. { rewrite Hd. reflexivity. }
  unfold needs_validation. unfold fresh in Hf. apply Nat.ltb_ge, Nat.leb_le in Hf.
  rewrite Hf, Hm. simpl. rewrite !orb_true_r. reflexivity.
Qed.

(** ** Serving: one Age field (§4, §5.1) *)

Definition not_named (n : bytes) (f : field) : bool := negb (bytes_eqb (lower (fst f)) n).

(** A response served without validation leaves out the fields a
    qualified no-cache lists, when the cache uses that form (§5.2.2.4). *)
Definition nc_drop (c : cache_cfg) (st : stored) : list bytes :=
  let ns := v_no_cache_fields (cc_view (cc (s_resp st))) in
  if qualified c ns then ns else [].

Definition serve_fields (c : cache_cfg) (now : nat) (st : stored) : list field :=
  filter (not_named s_age) (drop_named (nc_drop c st) (s_resp st)) ++ [(s_Age, dec (current_age c now st))].

Lemma field_values_app n a b : field_values n (a ++ b) = field_values n a ++ field_values n b.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

Lemma field_values_drop_same n fs : field_values n (filter (not_named n) fs) = [].
Proof.
  induction fs as [|f fs IH]; [reflexivity|]. unfold not_named in *. simpl.
  destruct (bytes_eqb (lower (fst f)) n) eqn:E; simpl; [exact IH|].
  unfold field_values in *. simpl. rewrite E. exact IH.
Qed.

Theorem serve_one_age c now st :
  field_values s_age (serve_fields c now st) = [dec (current_age c now st)].
Proof. unfold serve_fields. rewrite field_values_app, field_values_drop_same. reflexivity. Qed.

Lemma field_values_filter_sub n P fs :
  field_values n fs = [] -> field_values n (filter P fs) = [].
Proof.
  unfold field_values. intros H. induction fs as [|f fs IH]; [reflexivity|].
  simpl in *. destruct (bytes_eqb (lower (fst f)) n) eqn:E; [discriminate|].
  destruct (P f); simpl; rewrite ?E; apply IH, H.
Qed.

(** §5.2.2.4: with the qualified no-cache form, the response may be
    served without validation ... *)
Theorem no_cache_qualified_no_validation c v :
  qualified c (v_no_cache_fields v) = true -> v_no_cache v && negb (qualified c (v_no_cache_fields v)) = false.
Proof. intros H. rewrite H. apply andb_false_r. Qed.

(** ... "if the listed header fields are excluded from the subsequent
    response". *)
Theorem no_cache_fields_not_served c now st n :
  qualified c (v_no_cache_fields (cc_view (cc (s_resp st)))) = true ->
  In n (v_no_cache_fields (cc_view (cc (s_resp st)))) -> n <> s_age ->
  field_values n (serve_fields c now st) = [].
Proof.
  intros Hq Hn Ha. unfold serve_fields, nc_drop. rewrite Hq, field_values_app.
  rewrite (field_values_filter_sub _ _ _ (field_values_drop_named _ _ _ Hn)).
  unfold field_values. cbn [filter app fst].
  destruct (bytes_eqb (lower s_Age) n) eqn:E; [|reflexivity].
  exfalso. apply bytes_eqb_eq in E. apply Ha. rewrite <- E. reflexivity.
Qed.

(** ** Updating stored fields (§3.2) *)

(** [update_raw]: the newer fields replace every stored field of the same
    name, the others are kept. *)
Definition update_raw (old new : list field) : list field :=
  new ++ filter (fun f => negb (existsb (fun g => bytes_eqb (lower (fst g)) (lower (fst f))) new)) old.

(** §3.2: the fields not used for the update: those excepted from storage
    in §3.1 (Connection, the options it names, and the other hop-by-hop
    fields) and Content-Length. *)
Definition update_src (new : list field) : list field :=
  filter (fun f => negb (hop (conn_options new) (lower (fst f)))) new.

Definition update_fields (old new : list field) : list field := update_raw old (update_src new).

Lemma field_values_filter_name (P : bytes -> bool) n l :
  field_values n (filter (fun f => P (lower (fst f))) l) = if P n then field_values n l else [].
Proof.
  unfold field_values. induction l as [|[k v] l IH]; [destruct (P n); reflexivity|]. cbn [filter fst].
  destruct (bytes_eqb (lower k) n) eqn:E.
  - pose proof (proj1 (bytes_eqb_eq _ _) E) as E'. rewrite E'.
    destruct (P n) eqn:Pn; cbn [filter fst map]; rewrite ?E', ?(proj2 (bytes_eqb_eq n n) eq_refl);
      cbn [map snd]; rewrite IH; reflexivity.
  - destruct (P (lower k)); cbn [filter fst map]; rewrite ?E; exact IH.
Qed.

Lemma field_values_update_src n new :
  field_values n (update_src new) = if hop (conn_options new) n then [] else field_values n new.
Proof.
  unfold update_src. rewrite (field_values_filter_name (fun x => negb (hop (conn_options new) x))).
  destruct (hop _ n); reflexivity.
Qed.

Theorem update_raw_replaces n old new :
  field_values n new <> [] -> field_values n (update_raw old new) = field_values n new.
Proof.
  intros Hn. unfold update_raw. rewrite field_values_app.
  assert (Hx : existsb (fun g => bytes_eqb (lower (fst g)) n) new = true).
  { unfold field_values in Hn. destruct (filter (fun f => bytes_eqb (lower (fst f)) n) new) as [|g l] eqn:E; [simpl in Hn; congruence|].
    assert (In g (filter (fun f => bytes_eqb (lower (fst f)) n) new)) by (rewrite E; left; reflexivity).
    apply filter_In in H. apply existsb_exists. exists g. tauto. }
  enough (field_values n (filter (fun f => negb (existsb (fun g => bytes_eqb (lower (fst g)) (lower (fst f))) new)) old) = [])
    by (rewrite H, app_nil_r; reflexivity).
  clear Hn. induction old as [|f old IH]; [reflexivity|]. simpl.
  destruct (bytes_eqb (lower (fst f)) n) eqn:E.
  - apply bytes_eqb_eq in E. rewrite E, Hx. simpl. exact IH.
  - destruct (negb _); [|exact IH]. unfold field_values in *. simpl. rewrite E. exact IH.
Qed.

Theorem update_raw_keeps n old new :
  field_values n new = [] -> field_values n (update_raw old new) = field_values n old.
Proof.
  intros Hn. unfold update_raw. rewrite field_values_app, Hn. simpl.
  assert (Hx : existsb (fun g => bytes_eqb (lower (fst g)) n) new = false).
  { apply not_true_iff_false. intros H. apply existsb_exists in H as [g [Hg Hgn]].
    assert (In (snd g) (field_values n new)) by (apply in_map, filter_In; tauto).
    rewrite Hn in H. exact H. }
  induction old as [|f old IH]; [reflexivity|]. simpl.
  destruct (bytes_eqb (lower (fst f)) n) eqn:E.
  - pose proof (proj1 (bytes_eqb_eq _ _) E) as E'. rewrite E', Hx. simpl.
    unfold field_values in *. simpl. rewrite E'. rewrite (proj2 (bytes_eqb_eq n n) eq_refl). simpl. f_equal. exact IH.
  - destruct (negb _); unfold field_values in *; simpl; rewrite E; exact IH.
Qed.

Theorem update_replaces n old new :
  hop (conn_options new) n = false -> field_values n new <> [] ->
  field_values n (update_fields old new) = field_values n new.
Proof.
  intros Hh Hn. unfold update_fields. rewrite update_raw_replaces; rewrite field_values_update_src, Hh; auto.
Qed.

Theorem update_keeps n old new :
  field_values n new = [] -> field_values n (update_fields old new) = field_values n old.
Proof.
  intros Hn. unfold update_fields. apply update_raw_keeps. rewrite field_values_update_src, Hn.
  destruct (hop _ n); reflexivity.
Qed.

(** §3.2: the stored Content-Length and hop-by-hop fields are not taken
    from the newer response. *)
Theorem update_skips_excepted n old new :
  hop (conn_options new) n = true -> field_values n (update_fields old new) = field_values n old.
Proof.
  intros Hh. unfold update_fields. apply update_raw_keeps. rewrite field_values_update_src, Hh. reflexivity.
Qed.

Theorem update_keeps_length old new :
  field_values s_content_length (update_fields old new) = field_values s_content_length old.
Proof.
  apply update_skips_excepted. unfold hop. apply existsb_exists. exists s_content_length.
  split; [right; right; right; right; right; right; left; reflexivity|apply bytes_eqb_eq; reflexivity].
Qed.

(** ** Invalidation (§4.4) *)

Definition invalidates (m : bytes) (status : nat) : bool :=
  unsafe m && (200 <=? status) && (status <? 400).

(** Other URIs (Location, Content-Location) only within the same origin. *)
Definition invalidates_other (m : bytes) (status : nat) (target_origin other_origin : bytes) : bool :=
  invalidates m status && bytes_eqb target_origin other_origin.

Theorem unsafe_success_invalidates m status :
  unsafe m = true -> 200 <= status < 400 -> invalidates m status = true.
Proof.
  intros Hu Hs. unfold invalidates. rewrite Hu.
  replace (200 <=? status) with true by (symmetry; apply Nat.leb_le; lia).
  replace (status <? 400) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
Qed.

Theorem no_cross_origin_invalidation m status a b :
  invalidates_other m status a b = true -> a = b.
Proof. unfold invalidates_other. intros H. apply andb_true_iff in H as [_ H]. exact (proj1 (bytes_eqb_eq _ _) H). Qed.
