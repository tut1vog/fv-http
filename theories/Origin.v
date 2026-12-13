(** * Origin-server and client generation rules (RFC 9110 §5.6.7, §6.6.1,
      §8.8, §13.1.5, §14.3–§14.5, §15.3.7, §15.4.5)

    - [imf_render]: the IMF-fixdate a sender generates; [imf_render_roundtrip]:
      the recipient's parser reads it back exactly (so no other format and
      no extra whitespace, §5.6.7).
    - [add_date], [origin_date_fields]: Date generation (§6.6.1).
    - [lm_gen], [etag_gen], [etag_render]: validators (§8.8).
    - [client_if_range]: If-Range only with Range, never a weak tag, a
      date only without an entity tag (§13.1.5).
    - [gen_304]: the fields of a 304 (§15.4.5).
    - [resp_206]: single part with Content-Range, or multipart/byteranges
      with a Content-Range in every part and none in the header section
      (§15.3.7). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional Range Cache.
Import ListNotations.

(** ** Fixed-width numerals *)

Definition dgt (d : nat) : byte := match Byte.of_nat (48 + d) with Some b => b | None => x30 end.

Fixpoint pad (k n : nat) : bytes :=
  match k with 0 => [] | S k' => dgt (n / 10 ^ k') :: pad k' (n mod 10 ^ k') end.

Lemma dig_dgt d : d < 10 -> dig (dgt d) = Some d.
Proof. intros H. do 10 (destruct d as [|d]; [reflexivity|]). lia. Qed.

Lemma read_num_pad k n r : n < 10 ^ k -> read_num k (pad k n ++ r) = Some (n, r).
Proof.
  revert n. induction k as [|k IH]; intros n Hn.
  - simpl in Hn. assert (n = 0) by lia. subst. reflexivity.
  - cbn [pad app read_num].
    assert (P : 0 < 10 ^ k) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    rewrite dig_dgt by (apply Nat.Div0.div_lt_upper_bound; rewrite Nat.pow_succ_r' in Hn; lia).
    rewrite IH by (apply Nat.mod_upper_bound; lia).
    f_equal. f_equal. pose proof (Nat.div_mod_eq n (10 ^ k)). lia.
Qed.

Lemma read_lit_app l r : read_lit l (l ++ r) = Some r.
Proof.
  induction l as [|c l IH]; [reflexivity|]. cbn [app read_lit].
  rewrite (proj2 (byte_eqb_eq c c) eq_refl). exact IH.
Qed.

Lemma read_lit_self l : read_lit l l = Some [].
Proof. rewrite <- (app_nil_r l) at 2. apply read_lit_app. Qed.

(** ** IMF-fixdate generation (§5.6.7) *)

Definition days_since_epoch (c : civil) : nat :=
  days_before_year (c_year c) + days_before_month (c_year c) (c_month c) + (c_day c - 1).

(** 0000-01-01 (proleptic Gregorian) was a Saturday; Monday is 0. *)
Definition weekday (c : civil) : nat := (days_since_epoch c + 5) mod 7.

Definition imf_render (c : civil) : bytes :=
  nth (weekday c) day_names [] ++ [COMMA; SP] ++ pad 2 (c_day c) ++ [SP] ++
  nth (c_month c - 1) months [] ++ [SP] ++ pad 4 (c_year c) ++ [SP] ++
  pad 2 (c_hour c) ++ [x3a] ++ pad 2 (c_min c) ++ [x3a] ++ pad 2 (c_sec c) ++ SP :: s_GMT.

Lemma read_day i r : i < 7 -> read_one_of day_names (nth i day_names [] ++ r) = Some r.
Proof. intros H. do 7 (destruct i as [|i]; [reflexivity|]). lia. Qed.

Lemma read_month_nth m r : 1 <= m <= 12 -> read_month (nth (m - 1) months [] ++ r) = Some (m, r).
Proof. intros H. destruct m as [|m]; [lia|]. do 12 (destruct m as [|m]; [reflexivity|]). lia. Qed.

Lemma month_days_le y m : month_days y m <= 31.
Proof. unfold month_days. destruct m as [|[|[|[|[|[|[|[|[|[|[|[|[|]]]]]]]]]]]]]; try destruct (leap y); lia. Qed.

Theorem imf_render_roundtrip c :
  civil_ok c = true -> c_year c < 10 ^ 4 -> imf_fixdate (imf_render c) = Some c.
Proof.
  intros Hok Hy. pose proof Hok as Hok'. unfold civil_ok in Hok'. repeat rewrite andb_true_iff in Hok'.
  destruct Hok' as [[[[[[[H1 H2] H3] H4] H5] H6] H7] H8].
  apply Nat.leb_le in H1, H2, H3, H4, H5, H6, H7, H8.
  pose proof (month_days_le (c_year c) (c_month c)).
  unfold imf_render, imf_fixdate.
  rewrite read_day by (apply Nat.mod_upper_bound; lia).
  rewrite read_lit_app, read_num_pad by (assumption || (simpl; lia)).
  rewrite read_lit_app, read_month_nth by lia.
  rewrite read_lit_app, read_num_pad by (assumption || (simpl; lia)).
  rewrite read_lit_app. unfold read_time.
  rewrite read_num_pad by (assumption || (simpl; lia)). rewrite read_lit_app.
  rewrite read_num_pad by (assumption || (simpl; lia)). rewrite read_lit_app.
  rewrite read_num_pad by (assumption || (simpl; lia)). rewrite read_lit_self.
  unfold finish. destruct c. simpl. simpl in Hok. rewrite Hok. reflexivity.
Qed.

Theorem http_date_render y c :
  civil_ok c = true -> c_year c < 10 ^ 4 -> http_date y (imf_render c) = Some (to_seconds c).
Proof.
  intros Hok Hy. unfold http_date, http_date_civil. rewrite imf_render_roundtrip by assumption. reflexivity.
Qed.

(** ** Date (§6.6.1) *)

Definition s_Date : bytes := bytes_of [68;97;116;101].

(** A recipient with a clock adds the time of receipt when Date is
    missing or invalid. *)
Definition add_date (y : nat) (now : civil) (fs : list field) : list field :=
  match date_field y s_date fs with
  | Some _ => fs
  | None => filter (not_named s_date) fs ++ [(s_Date, imf_render now)]
  end.

Lemma field_values_date1 v : field_values s_date [(s_Date, v)] = [v].
Proof.
  unfold field_values. cbn [filter fst map snd].
  replace (bytes_eqb (lower s_Date) s_date) with true by (vm_compute; reflexivity). reflexivity.
Qed.

Theorem add_date_valid y now fs :
  civil_ok now = true -> c_year now < 10 ^ 4 ->
  date_field y s_date (add_date y now fs) =
  match date_field y s_date fs with Some t => Some t | None => Some (to_seconds now) end.
Proof.
  intros Hok Hy. unfold add_date. destruct (date_field y s_date fs) eqn:E; [exact E|].
  unfold date_field. rewrite Cache.field_values_app, field_values_drop_same, field_values_date1.
  apply http_date_render; assumption.
Qed.

Definition origin_date_fields (has_clock : bool) (status y : nat) (now : civil) (fs : list field) : list field :=
  if has_clock then (if (200 <=? status) && (status <? 500) then add_date y now fs else fs)
  else filter (not_named s_date) fs.

Theorem origin_date_rules has_clock status y now fs :
  (has_clock = true -> 200 <= status < 500 -> field_values s_date (origin_date_fields has_clock status y now fs) <> []) /\
  (has_clock = false -> field_values s_date (origin_date_fields has_clock status y now fs) = []).
Proof.
  split.
  - intros Hc Hs. unfold origin_date_fields. rewrite Hc.
    replace ((200 <=? status) && (status <? 500)) with true
      by (symmetry; apply andb_true_iff; split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia).
    unfold add_date. destruct (date_field y s_date fs) eqn:E.
    + unfold date_field in E. destruct (field_values s_date fs); [discriminate|congruence].
    + rewrite Cache.field_values_app, field_values_drop_same, field_values_date1. discriminate.
  - intros Hc. unfold origin_date_fields. rewrite Hc. apply field_values_drop_same.
Qed.

(** ** Validators (§8.8) *)

(** Last-Modified: never after the Date (a future time becomes the Date);
    without a clock only a value assigned by a system with one. *)
Definition lm_gen (has_clock assigned : bool) (lm : option nat) (date : nat) : option nat :=
  if has_clock then option_map (fun t => if t <=? date then t else date) lm
  else if assigned then lm else None.

Theorem lm_not_after_date assigned lm date t :
  lm_gen true assigned lm date = Some t -> t <= date.
Proof.
  unfold lm_gen. destruct lm as [u|]; simpl; [|discriminate]. intros H. injection H as <-.
  destruct (u <=? date) eqn:E; [apply Nat.leb_le in E|]; lia.
Qed.

Theorem lm_no_clock lm date : lm_gen false false lm date = None.
Proof. reflexivity. Qed.

(** An entity tag whose generation lacks the strong-validator properties
    is marked weak (§8.8.3). *)
Definition etag_gen (strong_ok : bool) (o : bytes) : etag := mkEtag (negb strong_ok) o.

Theorem etag_gen_weak o : weak (etag_gen false o) = true.
Proof. reflexivity. Qed.

Definition etag_render (e : etag) : bytes :=
  (if weak e then [x57; x2f] else []) ++ x22 :: opaque e ++ [x22].

Lemma etagc_not_quote b : etagc b = true -> byte_eqb b x22 = false.
Proof.
  intros H. destruct (byte_eqb b x22) eqn:E; [|reflexivity].
  apply byte_eqb_eq in E. subst. discriminate.
Qed.

Lemma read_opaque_app f o r :
  forallb etagc o = true -> length o < f -> read_opaque f (o ++ x22 :: r) = Some (o, r).
Proof.
  revert f. induction o as [|b o IH]; intros f Ho Hf; (destruct f as [|f]; [simpl in Hf; lia|]).
  - reflexivity.
  - simpl in Ho. apply andb_true_iff in Ho as [Hb Ho]. cbn [app read_opaque].
    rewrite etagc_not_quote, Hb by exact Hb. rewrite IH by (simpl in Hf; lia || assumption). reflexivity.
Qed.

Theorem etag_roundtrip e : forallb etagc (opaque e) = true -> read_etag (etag_render e) = Some (e, []).
Proof.
  intros H. destruct e as [w o]. unfold etag_render, read_etag. cbn [weak opaque] in H |- *.
  destruct w.
  - rewrite read_lit_app. cbn [app read_lit]. rewrite (proj2 (byte_eqb_eq x22 x22) eq_refl).
    rewrite read_opaque_app by (exact H || (rewrite length_app; simpl; lia)). reflexivity.
  - cbn [app read_lit]. replace (byte_eqb x22 x57) with false by reflexivity.
    cbn [read_lit]. rewrite (proj2 (byte_eqb_eq x22 x22) eq_refl).
    rewrite read_opaque_app by (exact H || (rewrite length_app; simpl; lia)). reflexivity.
Qed.

(** ** If-Range generation (§13.1.5) *)

Definition client_if_range (has_range : bool) (e : option etag) (lm : option bytes) : list field :=
  if negb has_range then []
  else match e with
       | Some t => if weak t then [] else [(s_if_range, etag_render t)]
       | None => match lm with Some v => [(s_if_range, v)] | None => [] end
       end.

Theorem if_range_needs_range e lm : client_if_range false e lm = [].
Proof. reflexivity. Qed.

Theorem if_range_never_weak b t lm : weak t = true -> client_if_range b (Some t) lm = [].
Proof. intros H. unfold client_if_range. destruct b; simpl; [rewrite H|]; reflexivity. Qed.

Theorem if_range_date_only_without_etag b e lm v :
  In (s_if_range, v) (client_if_range b e lm) -> (exists t, e = Some t /\ v = etag_render t) \/ (e = None /\ lm = Some v).
Proof.
  unfold client_if_range. destruct b; simpl; [|intros []].
  destruct e as [t|].
  - destruct (weak t); [intros []|]. intros [H|[]]. injection H as <-. left. exists t. auto.
  - destruct lm as [w|]; [|intros []]. intros [H|[]]. injection H as <-. right. auto.
Qed.

(** ** 304 Not Modified (§15.4.5) *)

Definition s_content_location : bytes := bytes_of [99;111;110;116;101;110;116;45;108;111;99;97;116;105;111;110].
Definition s_etag_o : bytes := bytes_of [101;116;97;103].
Definition keep304 : list bytes := [s_cache_control; s_content_location; s_date; s_etag_o; s_expires; s_vary].

Definition gen_304 (base : list field) : list field :=
  filter (fun f => existsb (bytes_eqb (lower (fst f))) keep304) base.

Lemma existsb_eq_name n m : bytes_eqb m n = true -> existsb (bytes_eqb m) keep304 = existsb (bytes_eqb n) keep304.
Proof. intros H. apply bytes_eqb_eq in H. subst. reflexivity. Qed.

Theorem gen_304_keeps n base :
  existsb (bytes_eqb n) keep304 = true -> field_values n (gen_304 base) = field_values n base.
Proof.
  intros Hn. unfold gen_304, field_values. induction base as [|[k v] base IH]; [reflexivity|].
  cbn [filter fst]. destruct (bytes_eqb (lower k) n) eqn:E.
  - rewrite (existsb_eq_name _ _ E), Hn. cbn [filter fst map snd]. rewrite ?E. cbn [map]. f_equal. exact IH.
  - destruct (existsb (bytes_eqb (lower k)) keep304); cbn [filter fst]; rewrite ?E; exact IH.
Qed.

Theorem gen_304_drops n base :
  existsb (bytes_eqb n) keep304 = false -> field_values n (gen_304 base) = [].
Proof.
  intros Hn. unfold gen_304, field_values. induction base as [|[k v] base IH]; [reflexivity|].
  cbn [filter fst]. destruct (bytes_eqb (lower k) n) eqn:E.
  - rewrite (existsb_eq_name _ _ E), Hn. exact IH.
  - destruct (existsb (bytes_eqb (lower k)) keep304); cbn [filter fst]; rewrite ?E; exact IH.
Qed.

(** ** 206 Partial Content (§15.3.7) *)

Definition s_content_range : bytes := bytes_of [99;111;110;116;101;110;116;45;114;97;110;103;101].
Definition s_Content_Range : bytes := bytes_of [67;111;110;116;101;110;116;45;82;97;110;103;101].
Definition s_content_type : bytes := bytes_of [99;111;110;116;101;110;116;45;116;121;112;101].
Definition s_Content_Type : bytes := bytes_of [67;111;110;116;101;110;116;45;84;121;112;101].
Definition s_multipart : bytes :=
  bytes_of [109;117;108;116;105;112;97;114;116;47;98;121;116;101;114;97;110;103;101;115;59;32;98;111;117;110;100;97;114;121;61].
Definition crlf : bytes := [CR; LF].

(** The header section of a 206: with If-Range only the fields a 304
    would carry (§15.3.7, SHOULD NOT send other representation fields),
    else all of the 200's; never a stale Content-Range or Content-Type, and
    no Content-Length (framing adds the length of the 206's own content). *)
Definition base_206 (if_range : bool) (base : list field) : list field :=
  filter (not_named s_content_type) (filter (not_named s_content_range)
    (filter (not_named s_content_length) (if if_range then gen_304 base else base))).

Definition part_fields (ctype : option bytes) (len : nat) (r : nat * nat) : list field :=
  (match ctype with Some t => [(s_Content_Type, t)] | None => [] end) ++
  [(s_Content_Range, content_range (CRSat (fst r) (snd r) len))].

Definition render_fields (fs : list field) : bytes :=
  flat_map (fun f => fst f ++ [x3a; SP] ++ snd f ++ crlf) fs.

Definition part_bytes (bnd : bytes) (ctype : option bytes) (rep : bytes) (r : nat * nat) : bytes :=
  [x2d; x2d] ++ bnd ++ crlf ++ render_fields (part_fields ctype (length rep) r) ++ crlf ++
  partial_body rep r ++ crlf.

Definition multipart_body (bnd : bytes) (ctype : option bytes) (rep : bytes) (rs : list (nat * nat)) : bytes :=
  flat_map (part_bytes bnd ctype rep) rs ++ [x2d; x2d] ++ bnd ++ [x2d; x2d] ++ crlf.

Definition resp_206_parts (if_range : bool) (base : list field) (ctype : option bytes) (bnd rep : bytes)
  (rs : list (nat * nat)) : list field * bytes :=
  match rs with
  | [r] =>
      (base_206 if_range base ++ (match ctype with Some t => [(s_Content_Type, t)] | None => [] end) ++
       [(s_Content_Range, content_range (CRSat (fst r) (snd r) (length rep)))], partial_body rep r)
  | _ => (base_206 if_range base ++ [(s_Content_Type, s_multipart ++ bnd)], multipart_body bnd ctype rep rs)
  end.

(** A 206 has at least one part (RFC 9110 §15.3.7): with no satisfiable
    range there is no 206 to send ([None]); the server sends 416. *)
Definition resp_206 (if_range : bool) (base : list field) (ctype : option bytes) (bnd rep : bytes)
  (rs : list (nat * nat)) : option (list field * bytes) :=
  match rs with [] => None | _ => Some (resp_206_parts if_range base ctype bnd rep rs) end.

Theorem resp_206_has_parts ir base ctype bnd rep rs x : resp_206 ir base ctype bnd rep rs = Some x -> rs <> [].
Proof. destruct rs; [discriminate|intros _; discriminate]. Qed.

Lemma field_values_one_other n k v : bytes_eqb (lower k) n = false -> field_values n [(k, v)] = [].
Proof. intros H. unfold field_values. cbn [filter fst]. rewrite H. reflexivity. Qed.

Lemma base_206_no_cr ir base : field_values s_content_range (base_206 ir base) = [].
Proof.
  unfold base_206. generalize (filter (not_named s_content_length) (if ir then gen_304 base else base)). intros l.
  unfold field_values. induction l as [|[k v] l IH]; [reflexivity|].
  unfold not_named in *. cbn [filter fst].
  destruct (bytes_eqb (lower k) s_content_range) eqn:E; cbn [negb filter fst].
  - exact IH.
  - destruct (bytes_eqb (lower k) s_content_type); cbn [negb filter fst]; [exact IH|]. rewrite E. exact IH.
Qed.

(** A single part carries its Content-Range in the header section and the
    exact bytes; a multipart response carries none there. *)
Theorem single_part_206 ir base ctype bnd rep a z :
  a <= z < length rep ->
  field_values s_content_range (fst (resp_206_parts ir base ctype bnd rep [(a, z)])) =
    [content_range (CRSat a z (length rep))] /\
  snd (resp_206_parts ir base ctype bnd rep [(a, z)]) = firstn (S z - a) (skipn a rep) /\
  length (snd (resp_206_parts ir base ctype bnd rep [(a, z)])) = S z - a.
Proof.
  intros H. cbn [resp_206_parts fst snd]. split; [|split].
  - rewrite !Cache.field_values_app, base_206_no_cr.
    destruct ctype; [rewrite field_values_one_other by (vm_compute; reflexivity)|]; unfold field_values; cbn [filter fst map snd app];
      replace (bytes_eqb (lower s_Content_Range) s_content_range) with true by (vm_compute; reflexivity); reflexivity.
  - reflexivity.
  - unfold partial_body. cbn [fst snd]. rewrite length_firstn, length_skipn. lia.
Qed.

Theorem multipart_no_header_cr ir base ctype bnd rep rs :
  (match rs with [_] => False | _ => True end) ->
  field_values s_content_range (fst (resp_206_parts ir base ctype bnd rep rs)) = [].
Proof.
  intros H. destruct rs as [|r [|r' rs]]; [| destruct H |];
    cbn [resp_206_parts fst]; rewrite Cache.field_values_app, base_206_no_cr, field_values_one_other by (vm_compute; reflexivity);
    reflexivity.
Qed.

(** Every part has exactly one Content-Range, for its own range. *)
Theorem part_has_content_range ctype len r :
  field_values s_content_range (part_fields ctype len r) = [content_range (CRSat (fst r) (snd r) len)].
Proof.
  unfold part_fields. rewrite Cache.field_values_app.
  destruct ctype; [rewrite field_values_one_other by (vm_compute; reflexivity)|]; unfold field_values; cbn [filter fst map snd app];
    replace (bytes_eqb (lower s_Content_Range) s_content_range) with true by (vm_compute; reflexivity); reflexivity.
Qed.

Theorem part_has_content_type t len r : field_values s_content_type (part_fields (Some t) len r) = [t].
Proof.
  unfold part_fields. rewrite Cache.field_values_app, (field_values_one_other s_content_type s_Content_Range) by (vm_compute; reflexivity).
  unfold field_values. cbn [filter fst map snd app].
  replace (bytes_eqb (lower s_Content_Type) s_content_type) with true by (vm_compute; reflexivity). reflexivity.
Qed.

(** ** Content-Range and Accept-Ranges (§14.3–§14.5) *)

Definition s_none : bytes := bytes_of [110;111;110;101].
Definition s_PUT : bytes := bytes_of [80;85;84].

Definition accept_ranges (supports : bool) : bytes := if supports then s_bytes else s_none.

(** A recipient recombines only a valid byte Content-Range for the
    representation it holds (§14.4). *)
Definition recombine_ok (v : bytes) (len : nat) : bool :=
  match parse_content_range v with
  | Some (CRSat a z l) => (a <=? z) && (z <? l) && (l =? len)
  | _ => false
  end.

Theorem recombine_valid v len :
  recombine_ok v len = true -> exists a z, parse_content_range v = Some (CRSat a z len) /\ a <= z < len.
Proof.
  unfold recombine_ok. destruct (parse_content_range v) as [[a z l|l|a z]|]; try discriminate.
  intros H. repeat rewrite andb_true_iff in H. destruct H as [[H1 H2] H3].
  apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. apply Nat.eqb_eq in H3. subst. exists a, z. auto.
Qed.

Inductive cr_req := CRIgnore | CRPartialPut | CR400.

(** §14.4, §14.5: Content-Range in a request is ignored except on PUT,
    where a server without partial PUT answers 400. *)
Definition request_content_range (partial_put : bool) (m : bytes) (fs : list field) : cr_req :=
  if is_nil_list (field_values s_content_range fs) then CRIgnore
  else if bytes_eqb m s_PUT then (if partial_put then CRPartialPut else CR400)
  else CRIgnore.

Theorem content_range_ignored_unless_put pp m fs :
  bytes_eqb m s_PUT = false -> request_content_range pp m fs = CRIgnore.
Proof. intros H. unfold request_content_range. rewrite H. destruct (is_nil_list _); reflexivity. Qed.
