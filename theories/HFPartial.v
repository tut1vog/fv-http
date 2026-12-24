(** * HF-I-D, the client asks again or for a part (HF35, HF40)

    What HF-I-A left to the client: the validators it may send
    ([Revalidates], [IfRangeOk]), the ranges it may ask for
    ([RangeAsk], §14.2, §15.3.7.2), what it may conclude from
    Accept-Ranges (§14.3), and how the parts it receives are told apart
    ([multi_unique]) and put together ([Combined], §15.3.7.3).

    [range_ask] is one way of asking; it obeys the SHOULDs
    ([range_ask_ok]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache CacheMore Origin Sender
  Client206 Server ClientReq HFContext HFConditional HFProcessing HFStatus HFMethod HFTarget HFClient HFProxy HFReceive.
Import ListNotations.

(** ** Validators (§13.1) *)

(** What the client holds of the representation: its entity tag, if it
    has one, and its Last-Modified, if it has one, with whether that is a
    strong validator (§8.8.2.2). *)
Record held := mkHeld { h_tag : option etag; h_date : option (bytes * bool) }.

(** §13.1.5: If-Range only with Range; never a weak tag; a date only when
    there is no tag at all, and it is strong. *)
Definition IfRangeOk (h : held) (q : request) : Prop :=
  forall v, In v (field_values s_if_range (req_fields q)) ->
    present s_range q /\
    ((exists t, h_tag h = Some t /\ weak t = false /\ v = etag_render t) \/ (h_tag h = None /\ h_date h = Some (v, true))).

(** §13.1.2 SHOULD: to update stored responses that have tags, a GET lists
    them all in If-None-Match. *)
Definition Revalidates (lv : level) (tags : list etag) (q : request) : Prop :=
  req_method q = s_GET /\ (lv = Should -> tags <> [] ->
    exists l, etag_list (field_values s_if_none_match (req_fields q)) = Some (Some l) /\ forall t, In t tags <-> In t l).

(** One line for each tag is a way to do it. *)
Lemma read_render t w : forallb etagc (opaque t) = true -> read_etag (etag_render t ++ w) = Some (t, w).
Proof.
  intros K. destruct t as [b o]. unfold etag_render, read_etag. cbn [weak opaque] in K |- *. destruct b; cbn [List.app].
  - change (read_lit [x57; x2f] (x57 :: x2f :: x22 :: (o ++ [x22]) ++ w)) with (Some (x22 :: (o ++ [x22]) ++ w)).
    cbn [read_lit]. rewrite (proj2 (byte_eqb_eq x22 x22) eq_refl), <- app_assoc. cbn [List.app].
    rewrite read_opaque_app by (exact K || (rewrite length_app; simpl; lia)). reflexivity.
  - cbn [read_lit]. replace (byte_eqb x22 x57) with false by reflexivity. cbn [read_lit].
    rewrite (proj2 (byte_eqb_eq x22 x22) eq_refl), <- app_assoc. cbn [List.app].
    rewrite read_opaque_app by (exact K || (rewrite length_app; simpl; lia)). reflexivity.
Qed.
Lemma render_head t w : exists c r, etag_render t ++ w = c :: r /\ is_sp_htab c = false /\ byte_eqb c x2a = false /\ byte_eqb c COMMA = false.
Proof. unfold etag_render. destruct (weak t); eexists; eexists; (split; [reflexivity|]); repeat split. Qed.

Definition tag_lines (tags : list etag) : bytes := concat (map (fun v => v ++ [COMMA]) (map etag_render tags)).
Lemma read_tags_all tags : Forall (fun t => forallb etagc (opaque t) = true) tags -> forall f, length tags < f ->
  read_tags f (tag_lines tags) = Some tags.
Proof.
  induction 1 as [|t l K _ IH]; intros f F; (destruct f as [|f]; [cbn in F; lia|]); [reflexivity|].
  unfold tag_lines. cbn [map concat]. fold (tag_lines l). rewrite <- app_assoc. cbn [List.app].
  destruct (render_head t (COMMA :: tag_lines l)) as (c & r & E & S1 & _ & S3).
  cbn [read_tags]. assert (SK : skip_ows_commas (etag_render t ++ COMMA :: tag_lines l) = etag_render t ++ COMMA :: tag_lines l)
    by (rewrite E; cbn [skip_ows_commas]; rewrite S1, S3; reflexivity).
  rewrite SK, E, <- E, (read_render t _ K). cbn [skip_ows]. change (is_sp_htab COMMA) with false. cbv iota.
  change (byte_eqb COMMA COMMA) with true. cbv iota. rewrite IH by (cbn in F; lia). reflexivity.
Qed.
Lemma tag_lines_long tags : length tags <= length (tag_lines tags).
Proof.
  induction tags as [|t l IH]; [apply Nat.le_0_l|]. unfold tag_lines in *. cbn [map concat length]. rewrite !length_app. cbn [length]. lia.
Qed.

Theorem revalidates_all tags p v m : Forall (fun t => forallb etagc (opaque t) = true) tags ->
  Revalidates Should tags (mkRequest s_GET p v (map (fun t => (s_if_none_match, etag_render t)) tags) [] m).
Proof.
  intros K. split; [reflexivity|]. intros _ N. exists tags. split; [|reflexivity]. cbn [req_fields].
  replace (field_values s_if_none_match _) with (map etag_render tags).
  2: { clear. unfold field_values. induction tags as [|t l IH]; [reflexivity|]. cbn [map filter fst snd].
       change (bytes_eqb (lower s_if_none_match) s_if_none_match) with true. cbn [map snd]. rewrite IH. reflexivity. }
  unfold etag_list. cbv zeta. fold (tag_lines tags). pose proof (tag_lines_long tags) as L.
  pose proof (read_tags_all tags K (S (length (tag_lines tags))) ltac:(lia)) as R.
  destruct tags as [|t l]; [congruence|].
  destruct (render_head t (COMMA :: tag_lines l)) as (c & r & E & S1 & S2 & _).
  assert (E' : tag_lines (t :: l) = c :: r) by (rewrite <- E; unfold tag_lines; cbn [map concat]; rewrite <- app_assoc; reflexivity).
  rewrite E' in *. cbn [skip_ows]. rewrite S1, S2. cbn [andb]. rewrite R. reflexivity.
Qed.

(** §13.1.1, §13.1.4 MAY: a GET with If-Match or If-Unmodified-Since, for
    a client that would rather have a 412, is a request like others. *)
Definition with_field (f : field) (q : request) : request :=
  mkRequest (req_method q) (req_target q) (req_version q) (req_fields q ++ [f]) (req_body q) (req_trailers q).
(** The names the rules for a client's request read; a field of another
    name can be added to any request (TRACE and OPTIONS have rules of
    their own, §9.3.7, §9.3.8). *)
Definition client_reads : list bytes :=
  [s_host; s_content_length; s_connection; s_transfer_encoding; s_te_n; s_upgrade; s_expect; s_cache_control; s_if_range; s_range; s_etag; Proxy.s_max_forwards; s_content_type].
Theorem with_field_ok lv c q n v : ~ In (lower n) client_reads -> field_ok (n, v) = true -> no_empty_elems [(n, v)] = true ->
  field_values (lower n) (req_fields q) = [] -> req_method q <> s_TRACE_c -> req_method q <> s_OPTIONS_c -> ClientReq lv c q -> ClientReq lv c (with_field (n, v) q).
Proof.
  intros I F E Z M M' (K & C & _ & _ & X). unfold with_field.
  assert (V : forall k, k <> lower n -> field_values k (req_fields q ++ [(n, v)]) = field_values k (req_fields q)).
  { intros k N. rewrite H1Ser.field_values_app. replace (field_values k [(n, v)]) with (@nil bytes); [apply app_nil_r|].
    unfold field_values. cbn [filter fst]. replace (bytes_eqb (lower n) k) with false; [reflexivity|].
    symmetry. apply not_true_iff_false. intros B. apply bytes_eqb_eq in B. congruence. }
  assert (N : forall k, existsb (bytes_eqb k) client_reads = true -> k <> lower n).
  { intros k B ->. apply I. apply existsb_exists in B as (x & J & B). apply bytes_eqb_eq in B. rewrite B. exact J. }
  assert (E2 : no_empty_elems (req_fields q ++ [(n, v)]) = no_empty_elems (req_fields q)).
  { apply eq_true_iff_eq. unfold no_empty_elems in *. rewrite !forallb_forall in *. split; intros H k J; specialize (H k J); specialize (E k J); rewrite H1Ser.field_values_app in *.
    - destruct (list_eq_dec Byte.byte_eq_dec k (lower n)) as [->|D]; [rewrite Z; reflexivity|]. specialize (V k D). rewrite H1Ser.field_values_app in V. rewrite V in H. exact H.
    - destruct (list_eq_dec Byte.byte_eq_dec k (lower n)) as [->|D]; [rewrite Z; exact E|]. specialize (V k D). rewrite H1Ser.field_values_app in V. rewrite V. exact H. }
  split; [|split; [|split; [|split]]].
  - unfold client_ok, ser_ok, host_ok, cl_ok, conn_options, elems_lower, sender_lists_ok, cc_delta_ok, if_range_ok in *.
    cbn [req_method req_target req_version req_fields req_body req_trailers] in K |- *. rewrite !forallb_app. unfold field in *. rewrite E2.
    rewrite !V by (apply N; reflexivity).
    assert (E1 : forallb field_ok [(n, v)] = true) by (cbn [forallb]; rewrite F; reflexivity).
    repeat match goal with |- context [@forallb ?A ?f (@cons ?B (n, v) ?t)] => replace (@forallb A f (@cons B (n, v) t)) with true by (symmetry; exact E1) end.
    rewrite !andb_true_r. exact K.
  - unfold ContentOk in *. cbn [req_method req_target req_body]. exact C.
  - unfold TraceOk. cbn [req_method]. intros T. contradiction.
  - unfold OptionsOk. cbn [req_method]. intros T. contradiction.
  - unfold MaxForwardsOk in *. cbn [req_fields]. rewrite V by (apply N; reflexivity). exact X.
Qed.
Theorem may_prefer_412 lv c q n v : In n [s_if_match; s_if_unmodified_since] -> field_ok (n, v) = true -> no_empty_elems [(n, v)] = true ->
  field_values n (req_fields q) = [] -> req_method q = s_GET -> ClientReq lv c q -> ClientReq lv c (with_field (n, v) q).
Proof.
  intros I F E Z M. assert (L : lower n = n) by (destruct I as [<-|[<-|[]]]; reflexivity).
  apply with_field_ok; try assumption; [|rewrite L; exact Z|rewrite M; discriminate..]. rewrite L. intros J.
  destruct I as [<-|[<-|[]]]; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); exact J.
Qed.

(** ** Asking for ranges (§14.2, §15.3.7.2) *)

Definition closed (p : nat * nat) : rspec := SInt (fst p) (Some (snd p)).

(** Ascending by first position; a suffix range comes last. *)
Definition before (a b : rspec) : bool :=
  match a, b with SInt x _, SInt y _ => x <=? y | _, SSuffix _ => true | SSuffix _, SInt _ _ => false end.
Fixpoint in_order (l : list rspec) : bool :=
  match l with a :: ((b :: _) as r) => before a b && in_order r | _ => true end.

(** The one range from the first to the last position asked for. *)
Definition covering (p : nat * nat) (ps : list (nat * nat)) : nat * nat :=
  fold_right (fun x acc => (Nat.min (fst x) (fst acc), Nat.max (snd x) (snd acc))) p ps.
(** One reading of "less efficient" (§14.2): each part costs [gap] octets
    around its data, and together they come to more than the covering
    range.  Time, or work at the server, is not counted.  Equal cost is
    not less efficient; [even] is for a client that prefers the single
    range then too, as [plan] does. *)
Definition cost (gap : nat) (ps : list (nat * nat)) : nat := list_sum (map (fun p => S (snd p) - fst p + gap) ps).
Definition wasteful (gap : nat) (ps : list (nat * nat)) : bool :=
  match ps with
  | p :: ((_ :: _) as r) => let c := covering p r in S (snd c) - fst c <? cost gap ps
  | _ => false
  end.
Definition even (gap : nat) (ps : list (nat * nat)) : bool :=
  match ps with
  | p :: ((_ :: _) as r) => let c := covering p r in S (snd c) - fst c =? cost gap ps
  | _ => false
  end.

(** [multi]: the client can process multipart/byteranges; [need]: it has
    a reason to want a later part first. *)
Definition RangeAsk (lv : level) (multi need : bool) (gap : nat) (h : held) (l : list rspec) (q : request) : Prop :=
  req_method q = s_GET /\ (exists v, field_values s_range (req_fields q) = [v] /\ parse_ranges v = RBytes l) /\
  (2 <= length l -> multi = true) /\ IfRangeOk h q /\
  (lv = Should -> need = true \/ in_order l = true) /\
  (lv = Should -> forall ps, l = map closed ps -> wasteful gap ps = false).

(** *** One way of asking *)
Definition print_range (p : nat * nat) : bytes := dec (fst p) ++ x2d :: dec (snd p).
Fixpoint print_set (ps : list (nat * nat)) : bytes :=
  match ps with [] => [] | [p] => print_range p | p :: r => print_range p ++ COMMA :: print_set r end.
Definition range_value (ps : list (nat * nat)) : bytes := s_bytes ++ x3d :: print_set ps.

Definition plan (multi : bool) (gap : nat) (p : nat * nat) (ps : list (nat * nat)) : list (nat * nat) :=
  let l := client_ranges true (p :: ps) in
  if multi && in_order (map closed l) && negb (wasteful gap l || even gap l) && negb (is_nil_list l) && forallb validb l then l else [covering p ps].

Definition if_range_line (h : held) : list field :=
  match h_tag h, h_date h with
  | Some t, _ => if weak t then [] else [(s_if_range, etag_render t)]
  | None, Some (v, true) => [(s_if_range, v)]
  | None, _ => []
  end.
Definition range_ask (multi : bool) (gap : nat) (h : held) (target : bytes) (p : nat * nat) (ps : list (nat * nat)) : request :=
  mkRequest s_GET target (1, 1) ((s_range, range_value (plan multi gap p ps)) :: if_range_line h) [] [].

Definition plain_byte (b : byte) : bool := negb (is_sp_htab b) && no_sep b.
Lemma dec_plain n : Forall (fun b => plain_byte b = true) (dec n).
Proof. destruct (dec_ok n) as [D _]. apply (alpha_ok_sound plain_byte content_length); [vm_compute; reflexivity|exact D]. Qed.
Lemma range_plain p : Forall (fun b => plain_byte b = true) (print_range p).
Proof. unfold print_range. apply Forall_app. split; [apply dec_plain|]. constructor; [reflexivity|apply dec_plain]. Qed.
Lemma plain_trim u : Forall (fun b => plain_byte b = true) u -> trim u = u.
Proof.
  intros H. assert (H' : Forall (fun b => is_sp_htab b = false) u).
  { eapply Forall_impl; [|exact H]. intros b X. apply andb_true_iff in X as [X _]. apply negb_true_iff in X. exact X. }
  assert (LT : forall w, Forall (fun b => is_sp_htab b = false) w -> ltrim w = w) by (intros w X; destruct X as [|b w X _]; [reflexivity|cbn [ltrim]; rewrite X; reflexivity]).
  unfold trim, rtrim. rewrite (LT u H'), (LT (rev u)) by (apply Forall_rev; exact H'). apply rev_involutive.
Qed.
Lemma split_cons u w : Forall (fun b => no_sep b = true) u -> split_list (u ++ COMMA :: w) = u :: split_list w.
Proof.
  unfold split_list. induction 1 as [|b u H _ IH]; [reflexivity|]. cbn [List.app split_list_aux]. unfold no_sep in H.
  apply negb_true_iff, orb_false_iff in H as [H1 H2]. rewrite H1, H2, IH. reflexivity.
Qed.
Lemma parse_spec_range p : validb p = true -> parse_spec (print_range p) = Some (closed p).
Proof.
  intros V. destruct p as [a z]. unfold validb, print_range, closed in *. cbn [fst snd] in *.
  assert (H : exists b r, dec a = b :: r /\ byte_eqb b x2d = false).
  { destruct (dec_digits a) as (F & N & _). destruct (dec a) as [|b r]; [congruence|]. exists b, r. split; [reflexivity|].
    inversion F as [|? ? D _]; subst. destruct (dig_DIGIT b D) as [d E]. apply not_true_iff_false. intros X. apply byte_eqb_eq in X. subst b. discriminate E. }
  destruct H as (b & r & E & NB). unfold parse_spec. rewrite E. cbn [List.app]. rewrite NB.
  change (b :: r ++ x2d :: dec z) with ((b :: r) ++ x2d :: dec z). rewrite <- E, read_pos_stop by reflexivity.
  change (byte_eqb x2d x2d) with true. cbv iota. destruct (dec_digits z) as (_ & N & _). rewrite read_pos_end, V.
  destruct (dec z); [congruence|reflexivity].
Qed.
Lemma print_set_elems ps : list_elems [print_set ps] = map print_range ps.
Proof.
  unfold list_elems. cbn [flat_map]. rewrite app_nil_r. induction ps as [|p ps IH]; [reflexivity|].
  assert (NN : negb (is_nil (print_range p)) = true) by (unfold print_range; destruct (dec (fst p)); reflexivity).
  assert (SP1 : Forall (fun b => no_sep b = true) (print_range p)).
  { eapply Forall_impl; [|apply range_plain]. intros b X. apply andb_true_iff in X. apply X. }
  destruct ps as [|p2 ps].
  - cbn [print_set]. rewrite split_no_sep by exact SP1. cbn [map filter]. rewrite (plain_trim _ (range_plain p)), NN. reflexivity.
  - change (print_set (p :: p2 :: ps)) with (print_range p ++ COMMA :: print_set (p2 :: ps)). rewrite split_cons by exact SP1.
    cbn [map filter]. rewrite (plain_trim _ (range_plain p)), NN. f_equal. exact IH.
Qed.
Theorem range_value_read ps : ps <> [] -> forallb validb ps = true -> parse_ranges (range_value ps) = RBytes (map closed ps).
Proof.
  intros N V. unfold parse_ranges, range_value.
  replace (split_first x3d (s_bytes ++ x3d :: print_set ps)) with (Some (s_bytes, print_set ps)) by reflexivity.
  change (matchb token s_bytes) with true. change (bytes_eqb (lower s_bytes) s_bytes) with true. cbn [negb]. rewrite print_set_elems.
  assert (A : all_some (map parse_spec (map print_range ps)) = Some (map closed ps)).
  { clear N. induction ps as [|p ps IH]; [reflexivity|]. cbn [forallb] in V. apply andb_true_iff in V as [V1 V2].
    cbn [map all_some]. rewrite (parse_spec_range p V1), (IH V2). reflexivity. }
  rewrite A. destruct ps; [congruence|reflexivity].
Qed.

Lemma covering_valid p ps : validb p = true -> validb (covering p ps) = true.
Proof.
  intros V. unfold validb in *. induction ps as [|x ps IH]; [exact V|]. cbn [covering fold_right fst snd]. fold (covering p ps).
  apply Nat.leb_le in IH. apply Nat.leb_le. lia.
Qed.
Theorem covering_covers p ps x : In x (p :: ps) -> fst (covering p ps) <= fst x /\ snd x <= snd (covering p ps).
Proof.
  intros [<-|I].
  - induction ps as [|y ps IH]; [cbn; lia|]. cbn [covering fold_right fst snd]. fold (covering p ps). lia.
  - induction ps as [|y ps IH]; [destruct I|]. cbn [covering fold_right fst snd]. fold (covering p ps).
    destruct I as [<-|I]; [lia|]. specialize (IH I). lia.
Qed.

Theorem range_ask_ok multi need gap h t p ps : validb p = true ->
  RangeAsk Should multi need gap h (map closed (plan multi gap p ps)) (range_ask multi gap h t p ps).
Proof.
  intros V. assert (IR : field_values s_range (if_range_line h) = [] /\ field_values s_if_range (if_range_line h) = map snd (if_range_line h)).
  { unfold if_range_line. destruct (h_tag h) as [e|]; [destruct (weak e)|destruct (h_date h) as [[v []]|]]; split; reflexivity. }
  destruct IR as [I1 I2]. set (q := range_ask multi gap h t p ps).
  assert (R : field_values s_range (req_fields q) = [range_value (plan multi gap p ps)]).
  { cbn [q range_ask req_fields]. change (?a :: if_range_line h) with ([a] ++ if_range_line h). rewrite H1Ser.field_values_app, I1. reflexivity. }
  assert (PL : plan multi gap p ps <> [] /\ forallb validb (plan multi gap p ps) = true /\ (2 <= length (plan multi gap p ps) -> multi = true) /\
    in_order (map closed (plan multi gap p ps)) = true /\ wasteful gap (plan multi gap p ps) = false).
  { unfold plan. cbv zeta. destruct (multi && _ && _ && _ && _) eqn:E.
    - rewrite !andb_true_iff in E. destruct E as [[[[E1 E2] E3] E4] E5]. apply negb_true_iff in E3, E4. apply orb_false_iff in E3 as [E3 _].
      split; [intros X; rewrite X in E4; discriminate E4|]. auto.
    - split; [discriminate|]. split; [cbn [forallb]; rewrite covering_valid by exact V; reflexivity|]. split; [cbn; lia|]. split; reflexivity. }
  destruct PL as (P1 & P2 & P3 & P4 & P5). split; [reflexivity|]. split; [eexists; split; [exact R|apply range_value_read; assumption]|].
  split; [rewrite length_map; exact P3|]. split; [|split; [auto|]].
  - intros v I. split; [unfold present; rewrite R; discriminate|]. revert I. cbn [q range_ask req_fields].
    change (?a :: if_range_line h) with ([a] ++ if_range_line h). rewrite H1Ser.field_values_app, I2.
    change (field_values s_if_range [(s_range, _)]) with (@nil bytes). cbn [List.app]. unfold if_range_line.
    destruct (h_tag h) as [e|]; [destruct (weak e) eqn:W; [intros []|]; intros [<-|[]]; left; exists e; auto|].
    destruct (h_date h) as [[d []]|]; [|intros []|intros []]. intros [<-|[]]. right. auto.
  - intros _ ps' E. assert (IJ : ps' = plan multi gap p ps).
    { revert E. generalize (plan multi gap p ps). clear. intros l. revert ps'. induction l as [|[a z] l IH]; intros [|[a' z'] ps'] E; try discriminate E; [reflexivity|].
      cbn [map] in E. unfold closed at 1 3 in E. cbn [fst snd] in E. injection E as -> -> E. rewrite (IH _ E). reflexivity. }
    rewrite IJ. exact P5.
Qed.

(** A server that reads it that way serves it as HF-I-A says; it may also
    not.  What the client has learnt it learns from the answer: neither
    what it asked for nor an earlier Accept-Ranges (§14.3) is an argument,
    so receiving one never stands for a partial response. *)
Inductive Learns (r : resp) : list (nat * bytes) -> Prop :=
| L_whole : status r = 200 -> Learns r [(0, rbody r)]
| L_parts l : Holds206 r l -> Learns r l
| L_nothing : status r <> 200 -> status r <> 206 -> Learns r [].

(** ** Telling the parts apart (§15.3.7.2)

    A multipart body has one reading: with a boundary that occurs in no
    part, two lists of parts that make the same content are the same,
    text by text.  The client inspects the Content-Range of each part
    ([Holds206]), whichever and in whatever order it had asked for. *)
Definition text_of (b : bpart) : bytes := part_text (b_fields b) (b_data b).
Definition Apart (bnd : bytes) (l : list bpart) : Prop := Forall (fun b => occurs (delimiter bnd) (text_of b) = false) l.

Fixpoint tail_of (bnd : bytes) (l : list bpart) : bytes :=
  match l with [] => [x2d; x2d] ++ crlf | b :: r => text_of b ++ delimiter bnd ++ tail_of bnd r end.
Lemma print_multi_tail bnd l : crlf ++ print_multi bnd l = delimiter bnd ++ tail_of bnd l.
Proof.
  unfold print_multi. induction l as [|b l IH]; [unfold delimiter; cbn [flat_map tail_of List.app]; rewrite <- !app_assoc; reflexivity|].
  cbn [flat_map tail_of]. rewrite <- IH. unfold print_part, text_of, part_text, delimiter. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma starts_app w c : starts w (w ++ c) = true.
Proof. induction w as [|b w IH]; [reflexivity|]. cbn [List.app starts]. rewrite (proj2 (byte_eqb_eq b b) eq_refl), IH. reflexivity. Qed.
Lemma occurs_in w a c : occurs w (a ++ w ++ c) = true.
Proof.
  induction a as [|b a IH].
  - cbn [List.app]. destruct (w ++ c) eqn:E; cbn [occurs]; rewrite <- E, starts_app; reflexivity.
  - cbn [List.app occurs]. rewrite IH. apply orb_true_r.
Qed.
(** [CR] begins the delimiter and is nowhere else in it, so its first
    occurrences coincide. *)
Lemma first_delim w u1 u2 r1 r2 : ~ In CR w -> occurs (CR :: w) u1 = false -> occurs (CR :: w) u2 = false ->
  u1 ++ (CR :: w) ++ r1 = u2 ++ (CR :: w) ++ r2 -> u1 = u2 /\ r1 = r2.
Proof.
  intros N. assert (H : forall u v r s, occurs (CR :: w) v = false -> u ++ (CR :: w) ++ r = v ++ (CR :: w) ++ s -> length u <= length v -> u = v /\ r = s).
  { intros u v r s F E L. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
    - subst u. rewrite length_app in L. assert (l = []) by (destruct l; [reflexivity|cbn in L; lia]). subst l. rewrite app_nil_r in *.
      split; [reflexivity|]. cbn [List.app] in E2. injection E2 as E2. apply app_inv_head in E2. symmetry. exact E2.
    - destruct l as [|b l].
      + subst v. rewrite app_nil_r. split; [reflexivity|]. cbn [List.app] in E2. injection E2 as E2. apply app_inv_head in E2. exact E2.
      + exfalso. cbn [List.app] in E2. injection E2 as <- E2. symmetry in E2. apply app_eq_app in E2 as (k & [[K1 K2]|[K1 K2]]).
        * subst l. subst v. pose proof (occurs_in (CR :: w) u k) as O. cbn [List.app] in O. rewrite O in F. discriminate F.
        * destruct k as [|c k]; [rewrite app_nil_r in K1; subst l; subst v; pose proof (occurs_in (CR :: w) u []) as O; rewrite app_nil_r in O; rewrite O in F; discriminate F|].
          cbn [List.app] in K2. injection K2 as <- _. apply N. rewrite K1. apply in_or_app. right. left. reflexivity. }
  intros F1 F2 E. destruct (Nat.le_ge_cases (length u1) (length u2)) as [L|L]; [exact (H _ _ _ _ F2 E L)|].
  symmetry in E. destruct (H _ _ _ _ F1 E L). auto.
Qed.
Lemma bchar_no_cr bnd : forallb bchar bnd = true -> ~ In CR ([LF; x2d; x2d] ++ bnd).
Proof.
  intros H [X|[X|[X|I]]]; [discriminate X|discriminate X|discriminate X|]. rewrite forallb_forall in H. specialize (H _ I). discriminate H.
Qed.

Theorem multi_unique bnd l1 l2 : forallb bchar bnd = true -> Apart bnd l1 -> Apart bnd l2 ->
  print_multi bnd l1 = print_multi bnd l2 -> map text_of l1 = map text_of l2.
Proof.
  intros B A1 A2 E. assert (T : tail_of bnd l1 = tail_of bnd l2).
  { apply (app_inv_head (delimiter bnd)). rewrite <- !print_multi_tail, E. reflexivity. }
  clear E. revert l2 A2 T. induction A1 as [|b l1 F _ IH]; intros l2 A2 T; destruct A2 as [|b2 l2 F2 A2]; [reflexivity|discriminate T|discriminate T|].
  cbn [tail_of] in T. apply (first_delim _ _ _ _ _ (bchar_no_cr bnd B) F F2) in T as [T1 T2]. cbn [map]. rewrite T1. f_equal. exact (IH l2 A2 T2).
Qed.

(** What a server of HF-I-A sends has its parts apart. *)
Theorem gen206_apart lv x q l base parts r : Gen206 lv x q l base parts true r ->
  exists bnd ps, values s_content_type r = [s_multipart ++ bnd] /\ rbody r = print_multi bnd ps /\ forallb bchar bnd = true /\ Apart bnd ps.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & bnd & ct & CT & BD & BO & _).
  exists bnd, (map (fun p => mkPart (part_fields ct (length (x_data x)) p) (partial_body (x_data x) p)) parts).
  unfold boundary_ok in BO. rewrite !andb_true_iff in BO. destruct BO as [[[B1 _] _] B2].
  split; [exact CT|]. split; [|split; [exact B1|]].
  - rewrite BD. unfold multipart_body, print_multi. f_equal. rewrite !flat_map_concat_map, map_map. reflexivity.
  - apply Forall_forall. intros b I. apply in_map_iff in I as (p & <- & I). rewrite forallb_forall in B2. specialize (B2 p I).
    apply negb_true_iff in B2. exact B2.
Qed.

(** ** Combining (§15.3.7.3, §14.4) *)

(** A partial response the client keeps: its fields, one piece of the
    representation, and whether it came as a 206 or an incomplete 200. *)
Record partial := mkPartial { pt_status : nat; pt_fields : list field; pt_piece : piece }.
Definition tag_of (fs : list field) : option etag :=
  match field_values s_etag fs with [v] => match read_etag v with Some (e, []) => Some e | _ => None end | _ => None end.

(** §14.4: with a range unit it does not understand or an invalid
    Content-Range there is no piece, so nothing to combine. *)
Definition Kept (r : resp) (p : partial) : Prop :=
  pt_status p = status r /\ pt_fields p = rfields r /\
  ((status r = 200 /\ CacheMore.p_first (pt_piece p) = 0 /\ CacheMore.p_data (pt_piece p) = rbody r) \/
   exists l, Holds206 r l /\ In (CacheMore.p_first (pt_piece p), CacheMore.p_data (pt_piece p)) l).

(** MAY, and only with the same strong validator. *)
Definition MayCombine (a b : partial) : Prop :=
  combinable (tag_of (pt_fields a)) (tag_of (pt_fields b)) (pt_piece a) (pt_piece b) = true.
Definition joined (last200 : option (list field)) (old new : partial) (forward : bool) : partial :=
  mkPartial (pt_status new) (combined_fields (pt_status new) last200 (pt_fields old) (pt_fields new))
    (if forward then combine (pt_piece old) (pt_piece new) else combine (pt_piece new) (pt_piece old)).

(** What the result is processed as; [len] is the complete length. *)
Inductive processed := AsComplete (r : resp) | AsIncomplete200 (r : resp) | As206 (r : resp).
Inductive Combined (len : nat) (p : partial) : processed -> Prop :=
| CB_whole : CacheMore.p_first (pt_piece p) = 0 -> length (CacheMore.p_data (pt_piece p)) = len ->
    Combined len p (AsComplete (mkResp 200 (complete_fields (pt_fields p) (pt_piece p)) (CacheMore.p_data (pt_piece p))))
| CB_prefix fs : CacheMore.p_first (pt_piece p) = 0 -> length (CacheMore.p_data (pt_piece p)) < len ->
    (forall n, n <> s_content_range -> n <> s_content_length -> field_values n fs = field_values n (pt_fields p)) ->
    Combined len p (AsIncomplete200 (mkResp 200 fs (CacheMore.p_data (pt_piece p))))
| CB_part fs : length (CacheMore.p_data (pt_piece p)) < len ->
    placed fs (CacheMore.p_data (pt_piece p)) = Some (CacheMore.p_first (pt_piece p), CacheMore.p_data (pt_piece p)) ->
    (forall n, n <> s_content_range -> n <> s_content_length -> field_values n fs = field_values n (pt_fields p)) ->
    Combined len p (As206 (mkResp 206 fs (CacheMore.p_data (pt_piece p)))).

(** A piece kept from what a server sent is true to the representation. *)
Theorem kept_true lv x q l base parts multi r (p : piece) :
  Gen206 lv x q l base parts multi r -> In (CacheMore.p_first p, CacheMore.p_data p) (map (fun p => (fst p, partial_body (x_data x) p)) parts) ->
  true_piece (x_data x) p.
Proof.
  intros G I. apply in_map_iff in I as ([a z] & E & I). cbn [fst] in E. injection E as E1 E2.
  destruct G as (_ & _ & P & _). rewrite Forall_forall in P. assert (H : fst (a, z) <= snd (a, z) < length (x_data x)) by (apply (P _ I)). cbn [fst snd] in H.
  unfold true_piece. rewrite <- E1, <- E2. destruct (partial_body_exact _ a z H) as [L _]. rewrite L. reflexivity.
Qed.

(** Combining true pieces gives a true piece, and when it is processed as
    a complete 200 the content is the representation. *)
Theorem joined_true rep last200 old new (b : bool) : MayCombine (if b then old else new) (if b then new else old) ->
  true_piece rep (pt_piece old) -> true_piece rep (pt_piece new) -> true_piece rep (pt_piece (joined last200 old new b)).
Proof. intros M T1 T2. destruct b; cbn [joined pt_piece]; eapply combine_true; eauto. Qed.

Theorem combined_whole rep p r : true_piece rep (pt_piece p) -> Combined (length rep) p (AsComplete r) ->
  status r = 200 /\ rbody r = rep /\ values s_content_length r = [dec (length rep)].
Proof.
  intros T H. inversion H as [F L| |]; subst. split; [reflexivity|]. cbn [rbody]. unfold true_piece in T. rewrite F, L in T.
  cbn [skipn] in T. rewrite firstn_all in T. split; [exact T|]. unfold values. cbn [rfields]. rewrite complete_length, L. reflexivity.
Qed.

(** The whole is never taken for a part, nor a part for the whole. *)
Theorem combined_must p len o : Combined len p o -> CacheMore.p_first (pt_piece p) = 0 -> length (CacheMore.p_data (pt_piece p)) = len ->
  exists r, o = AsComplete r.
Proof. intros H F L. inversion H; subst; [eauto|lia|lia]. Qed.
