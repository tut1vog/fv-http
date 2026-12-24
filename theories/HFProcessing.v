(** * HF-I-A, the processing relation (HF06-HF09)

    [Processing lv x q o]: in the context [x], RFC 9110 §13-§15 let the
    server answer the request [q] with the outcome [o]; [lv] says
    whether only the MUSTs are obeyed or the SHOULDs too.  It joins the
    admission and the order of [HFConditional] with Range (§14.2) and
    with what a 206, 304, 412 or 416 has to contain (§15).

    [AllowedProcessing] is the MUST level.  [exec] is one algorithm, put
    together from the existing [eval_pre], [range_decision], [gen_304]
    and [resp_206_parts]; [exec_sound] places it in the relation at both
    levels, so the relation is never empty ([processing_nonempty]).  It
    is not a function: [allowed_not_unique]. *)

From Stdlib Require Import List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Cache CacheMore Origin AuditFixes
  HFContext HFConditional.
Import ListNotations.

(** ** Reading the Range field (HF06, §14.1, §14.2) *)

Inductive reading :=
| RdBytes (l : list rspec)     (* a valid bytes ranges-specifier *)
| RdOther                      (* valid, a unit understood but not supported for the target *)
| RdInvalid                    (* an invalid ranges-specifier *)
| RdUnknown.                   (* a unit the server does not understand *)

Definition read1 (x : ctx) (v : bytes) : reading :=
  match parse_ranges v with
  | RBytes l => RdBytes l
  | RInvalid => RdInvalid
  | ROther =>
      match split_first x3d v with
      | Some (u, s) => match x_other x (lower u) s with
                       | UUnknown => RdUnknown | UInvalid => RdInvalid | UUnsupported => RdOther end
      | None => RdInvalid
      end
  end.

(** Range is not a list field.  With several field lines the value is
    invalid, or the recipient has joined the lines first (§5.3); both
    are open. *)
Fixpoint join_lines (vs : list bytes) : bytes :=
  match vs with [] => [] | [v] => v | v :: r => v ++ COMMA :: SP :: join_lines r end.

Definition Reading (x : ctx) (q : request) (R : reading) : Prop :=
  match field_values s_range (req_fields q) with
  | [] => False
  | [v] => R = read1 x v
  | vs => R = RdInvalid \/ R = read1 x (join_lines vs)
  end.

(** Byte ranges as sets of positions (§14.1.2). *)
Definition SpecSat (len : nat) (s : rspec) : Prop :=
  match s with SInt a _ => a < len | SSuffix n => 0 < n end.

Definition SelByte (len : nat) (s : rspec) (i : nat) : Prop :=
  i < len /\ match s with
             | SInt a None => a <= i
             | SInt a (Some z) => a <= i <= z
             | SSuffix n => len <= i + n
             end.

Definition Unsat (len : nat) (l : list rspec) : Prop := forall s, In s l -> ~ SpecSat len s.

(** §14.2: more than two overlapping ranges, or many small ranges not in
    ascending order.  "Many" and "small" are the server's ([x_small]). *)
Definition overlap (r s : nat * nat) : bool := (fst r <=? snd s) && (fst s <=? snd r).
Definition overlapping (rs : list (nat * nat)) : nat :=
  length (filter (fun r => 2 <=? length (filter (overlap r) rs)) rs).
Fixpoint ascending (rs : list (nat * nat)) : bool :=
  match rs with
  | r :: ((s :: _) as t) => (fst r <=? fst s) && ascending t
  | _ => true
  end.
Definition excessive (x : ctx) (l : list rspec) : bool :=
  let rs := satisfiable (length (x_data x)) l in
  (2 <? overlapping rs) || (x_small x rs && negb (ascending rs)).

(** ** The parts of a 206 (§15.3.7) *)

Definition Requested (len : nat) (l : list rspec) (i : nat) : Prop := exists s, In s l /\ SelByte len s i.

(** A part holds requested bytes, and bytes of a gap between requested
    ones smaller than the overhead of a part (coalescing).  It need not
    hold all of a range: a 206 may satisfy the request partially. *)
Definition PartOK (gap len : nat) (l : list rspec) (p : nat * nat) : Prop :=
  fst p <= snd p < len /\
  forall i, fst p <= i <= snd p ->
    Requested len l i \/
    exists u v, fst p <= u < i /\ i < v <= snd p /\ Requested len l u /\ Requested len l v /\ v - u <= gap.

(** SHOULD: the parts come in the order of the request, a coalesced part
    in the place of one of its ranges. *)
Definition OrderOK (len : nat) (l : list rspec) (parts : list (nat * nat)) : Prop :=
  exists idx, StronglySorted lt idx /\
    Forall2 (fun k p => exists s i, nth_error l k = Some s /\ fst p <= i <= snd p /\ SelByte len s i) idx parts.

(** ** What the responses contain (HF08) *)

(** Representation header fields beyond those of [keep304] (§8). *)
Definition s_content_encoding : bytes := bytes_of [99;111;110;116;101;110;116;45;101;110;99;111;100;105;110;103].
Definition s_content_language : bytes := bytes_of [99;111;110;116;101;110;116;45;108;97;110;103;117;97;103;101].
Definition other_rep : list bytes := [s_content_encoding; s_content_language; s_last_modified].

Definition SameFields (ns : list bytes) (a b : list field) : Prop :=
  forall n, In n ns -> field_values n a = field_values n b.
Definition NoFields (ns : list bytes) (a : list field) : Prop :=
  forall n, In n ns -> field_values n a = [].

(** §15.4.5.  Last-Modified is left out of the SHOULD NOT when there is
    no ETag to guide the cache update. *)
Definition Gen304 (lv : level) (base r : resp) : Prop :=
  status r = 304 /\ rbody r = [] /\ SameFields keep304 (rfields r) (rfields base) /\
  (lv = Should -> NoFields [s_content_type; s_content_encoding; s_content_language] (rfields r) /\
     (field_values s_etag (rfields base) <> [] -> field_values s_last_modified (rfields r) = [])).

Definition ctype_of (b : resp) : option bytes :=
  match field_values s_content_type (rfields b) with [t] => Some t | _ => None end.

Definition Gen206 (lv : level) (x : ctx) (q : request) (l : list rspec) (base : resp)
  (parts : list (nat * nat)) (multi : bool) (r : resp) : Prop :=
  let len := length (x_data x) in
  status r = 206 /\
  parts <> [] /\ Forall (PartOK (x_gap x) len l) parts /\
  (2 <= length parts -> multi = true) /\ (length l = 1 -> multi = false) /\
  SameFields keep304 (rfields r) (rfields base) /\
  (~ present s_if_range q -> SameFields other_rep (rfields r) (rfields base)) /\
  (lv = Should -> present s_if_range q -> NoFields other_rep (rfields r)) /\
  (lv = Should -> OrderOK len l parts) /\
  (field_values s_content_length (rfields r) = [] \/
   field_values s_content_length (rfields r) = [dec (length (rbody r))]) /\
  if multi then
    field_values s_content_range (rfields r) = [] /\
    exists bnd ct, field_values s_content_type (rfields r) = [s_multipart ++ bnd] /\
      rbody r = multipart_body bnd ct (x_data x) parts /\ (lv = Should -> ct = ctype_of base)
  else
    exists a z, parts = [(a, z)] /\ rbody r = partial_body (x_data x) (a, z) /\
      (field_values s_content_range (rfields r) = [content_range (CRSat a z len)] \/
       (lv = Must /\ field_values s_content_range (rfields r) = [content_range (CRSatU a z)])) /\
      (~ present s_if_range q -> field_values s_content_type (rfields r) = field_values s_content_type (rfields base)) /\
      (lv = Should -> present s_if_range q -> field_values s_content_type (rfields r) = []).

Definition Gen416 (lv : level) (x : ctx) (R : reading) (r : resp) : Prop :=
  status r = 416 /\
  (lv = Should -> forall l, R = RdBytes l ->
     field_values s_content_range (rfields r) = [content_range (CRUnsat (length (x_data x)))]).

(** ** Forwarding (§13.2.1, §14.2, RFC 9111 §4.3.2)

    Only the conditional fields and Range are spoken of; the target and
    the other fields are the business of RFC 9112 and §7.6. *)
Definition FwdKeeps (x : ctx) (q q' : request) : Prop :=
  req_method q' = req_method q /\
  SameFields cond_names (req_fields q') (req_fields q) /\
  (field_values s_range (req_fields q') = field_values s_range (req_fields q) \/
   (field_values s_range (req_fields q') = [] /\ Reading x q RdUnknown)).

Definition listed (q : request) (l : list etag) : Prop :=
  (field_values s_if_none_match (req_fields q) = [] /\ l = []) \/
  etag_list (field_values s_if_none_match (req_fields q)) = Some (Some l).

(** A cache may add its own validators: entity tags to If-None-Match, and
    an If-Modified-Since where the client sent none (RFC 9111 §4.3.1). *)
Definition FwdCache (x : ctx) (q q' : request) : Prop :=
  req_method q' = req_method q /\
  SameFields [s_if_match; s_if_unmodified_since; s_if_range; s_range] (req_fields q') (req_fields q) /\
  (field_values s_if_none_match (req_fields q') = field_values s_if_none_match (req_fields q) \/
   exists l extra, listed q l /\ incl extra (x_tags x) /\
     etag_list (field_values s_if_none_match (req_fields q')) = Some (Some (l ++ extra))) /\
  (field_values s_if_modified_since (req_fields q') = field_values s_if_modified_since (req_fields q) \/
   ~ present s_if_modified_since q).

(** ** The relation (HF07) *)

Inductive outcome :=
| OPerform (r : resp)       (* the answer to the request without conditions and Range *)
| ONotModified (r : resp)   (* 304 *)
| OFailed (r : resp)        (* 412: the method is not performed *)
| OAlready (r : resp)       (* 2xx: not performed, the change was already made *)
| OPartial (r : resp)       (* 206 *)
| OUnsat (r : resp)         (* 416 *)
| OReject (r : resp)        (* another 4xx for the Range field *)
| OForward (q' : request).

(** Range can matter: the preconditions leave it open, the answer without
    it is 200, and the server supports it (§14.2). *)
Definition RangeGate (x : ctx) (b : bool) (base : resp) : Prop :=
  b = true /\ status base = 200 /\ x_range x = true.

(** When the SHOULDs do not ask for 206 or 416. *)
Definition MayIgnore (x : ctx) (q : request) (b : bool) (base : resp) : Prop :=
  ~ RangeGate x b base \/ x_data x = [] \/
  exists R, Reading x q R /\
    (R = RdInvalid \/ R = RdUnknown \/ exists l, R = RdBytes l /\ excessive x l = true).

(** When the range-set may be answered with 416 (§14.2, §15.5.17). *)
Definition Refusable (x : ctx) (R : reading) : Prop :=
  R = RdOther \/
  exists l, R = RdBytes l /\ (x_bytes x = false \/ Unsat (length (x_data x)) l \/ excessive x l = true).

Inductive Processing (lv : level) (x : ctx) (q : request) : outcome -> Prop :=
| AP_forward q' : x_role x = RRelay -> FwdKeeps x q q' -> Processing lv x q (OForward q')
| AP_cache_forward q' : x_role x = RCacheHit \/ x_role x = RCacheMiss -> FwdCache x q q' ->
    Processing lv x q (OForward q')
| AP_plain r : ~ Admit x q -> x_base x r -> Processing lv x q (OPerform r)
| AP_304 base r : Admit x q -> Prec lv x q S1 VNotModified -> x_base x base -> Gen304 lv base r ->
    Processing lv x q (ONotModified r)
| AP_412 e r : Admit x q -> Prec lv x q S1 (VFail e) -> status r = 412 -> Processing lv x q (OFailed r)
| AP_already r : Admit x q -> Prec lv x q S1 (VFail true) ->
    x_applied x = true -> state_changing (req_method q) = true -> is_2xx (status r) = true ->
    Processing lv x q (OAlready r)
| AP_perform b r : Admit x q -> Prec lv x q S1 (VGo b) -> x_base x r ->
    (lv = Should -> MayIgnore x q b r) -> Processing lv x q (OPerform r)
| AP_206 b base l parts multi r : Admit x q -> Prec lv x q S1 (VGo b) -> x_base x base -> RangeGate x b base ->
    Reading x q (RdBytes l) -> x_bytes x = true -> Gen206 lv x q l base parts multi r ->
    Processing lv x q (OPartial r)
| AP_416 b base R r : Admit x q -> Prec lv x q S1 (VGo b) -> x_base x base -> RangeGate x b base ->
    Reading x q R -> Refusable x R -> Gen416 lv x R r -> Processing lv x q (OUnsat r)
| AP_reject b base R r : Admit x q -> Prec lv x q S1 (VGo b) -> x_base x base -> RangeGate x b base ->
    Reading x q R -> (R = RdInvalid \/ exists l, R = RdBytes l /\ excessive x l = true) ->
    is_4xx (status r) = true -> Processing lv x q (OReject r).

Definition AllowedProcessing := Processing Must.
Definition RecommendedProcessing := Processing Should.

(** Obeying the SHOULDs is one way of obeying the MUSTs. *)
Lemma prec_weaken x q s v : Prec Should x q s v -> Prec Must x q s v.
Proof.
  induction 1; try discriminate;
    [eapply P1_true|eapply P1_false|eapply P1_skip|eapply P2_true|eapply P2_false|eapply P2_skip|eapply P3_true
    |eapply P3_false_get|eapply P3_false|eapply P3_skip|eapply P4_true|eapply P4_false|eapply P4_skip
    |eapply P5_range|eapply P5_full]; eauto.
Qed.

Lemma gen206_weaken x q l base parts multi r :
  Gen206 Should x q l base parts multi r -> Gen206 Must x q l base parts multi r.
Proof.
  unfold Gen206. intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _ & _ & H10 & H11).
  repeat (split; [assumption|]). split; [discriminate|]. split; [discriminate|]. split; [assumption|].
  destruct multi.
  - destruct H11 as (A & bnd & ct & B & C & _). split; [exact A|]. exists bnd, ct. repeat split; auto; discriminate.
  - destruct H11 as (a & z & A & B & C & D & _). exists a, z.
    repeat (split; [assumption|]). split; [destruct C as [C|[C _]]; [auto|discriminate]|]. split; [exact D|discriminate].
Qed.

Theorem recommended_allowed x q o : RecommendedProcessing x q o -> AllowedProcessing x q o.
Proof.
  intros H. inversion H; subst.
  - apply AP_forward; assumption.
  - apply AP_cache_forward; assumption.
  - apply AP_plain; assumption.
  - eapply AP_304; eauto using prec_weaken. unfold Gen304 in *. intuition discriminate.
  - eapply AP_412; eauto using prec_weaken.
  - eapply AP_already; eauto using prec_weaken.
  - eapply AP_perform; eauto using prec_weaken; discriminate.
  - eapply AP_206; eauto using prec_weaken. apply gen206_weaken. eassumption.
  - eapply AP_416; eauto using prec_weaken. unfold Gen416 in *. intuition discriminate.
  - eapply AP_reject; eauto using prec_weaken.
Qed.

(** ** The existing range functions against the relation *)

Definition spec_valid (s : rspec) : Prop := match s with SInt a (Some z) => a <= z | _ => True end.

Lemma parse_spec_valid u s : parse_spec u = Some s -> spec_valid s.
Proof.
  unfold parse_spec. destruct u as [|b r]; [discriminate|]. destruct (byte_eqb b x2d).
  - destruct (read_pos r) as [[n [|]]|]; try discriminate. intros H. injection H as <-. exact I.
  - destruct (read_pos (b :: r)) as [[a [|b2 r2]]|]; try discriminate.
    destruct (byte_eqb b2 x2d); [|discriminate]. destruct r2 as [|c r2]; [intros H; injection H as <-; exact I|].
    destruct (read_pos (c :: r2)) as [[z [|]]|]; try discriminate.
    destruct (a <=? z) eqn:E; [|discriminate]. intros H. injection H as <-. apply Nat.leb_le. exact E.
Qed.

Lemma all_some_in {A} (l : list (option A)) l' a : all_some l = Some l' -> In a l' -> In (Some a) l.
Proof.
  revert l'. induction l as [|[b|] l IH]; intros l'; cbn; [intros H; injection H as <-; intros []| |discriminate].
  destruct (all_some l) as [k|]; [|discriminate]. intros H. injection H as <-.
  intros [->|H]; [auto|right; eapply IH; eauto].
Qed.

Lemma parse_ranges_valid v l : parse_ranges v = RBytes l -> l <> [] /\ Forall spec_valid l.
Proof.
  unfold parse_ranges. destruct (split_first x3d v) as [[u s]|]; [|discriminate].
  destruct (negb (matchb token u)); [discriminate|]. destruct (negb (bytes_eqb (lower u) s_bytes)); [discriminate|].
  destruct (all_some (map parse_spec (list_elems [s]))) as [[|a k]|] eqn:E; try discriminate.
  intros H. injection H as <-. split; [discriminate|]. apply Forall_forall. intros c Hc.
  pose proof (all_some_in _ _ _ E Hc) as Hi. apply in_map_iff in Hi as (u' & Hu & _). eapply parse_spec_valid; eauto.
Qed.

Lemma reading_valid x v l : read1 x v = RdBytes l -> parse_ranges v = RBytes l.
Proof.
  unfold read1. destruct (parse_ranges v) as [k| |]; [congruence| |discriminate].
  destruct (split_first x3d v) as [[u s]|]; [|discriminate]. destruct (x_other x (lower u) s); discriminate.
Qed.

(** [Range.resolve] selects exactly the bytes of the RFC's definition. *)
Theorem resolve_bytes len s a z : resolve len s = Some (a, z) -> forall i, a <= i <= z <-> SelByte len s i.
Proof.
  unfold SelByte. destruct s as [f [t|]|n]; cbn -[Nat.ltb Nat.leb].
  - destruct ((f <? len) && (f <=? t)) eqn:E; [|discriminate]. apply andb_true_iff in E as [E1 E2].
    apply Nat.ltb_lt in E1. apply Nat.leb_le in E2. intros H i. injection H as <- <-. lia.
  - destruct (f <? len) eqn:E1; [|discriminate]. apply Nat.ltb_lt in E1. intros H i. injection H as <- <-. lia.
  - destruct ((0 <? n) && (0 <? len)) eqn:E; [|discriminate]. apply andb_true_iff in E as [E1 E2].
    apply Nat.ltb_lt in E1, E2. intros H i. injection H as <- <-. lia.
Qed.

(** It finds nothing exactly when the range is not satisfiable, for data
    of non-zero length.  For empty data §14.1.2 calls a suffix-range
    satisfiable and [resolve] does not ([resolve_empty]); no response
    depends on it, the range field being ignored there. *)
Theorem resolve_unsat len s : 0 < len -> spec_valid s -> (resolve len s = None <-> ~ SpecSat len s).
Proof.
  intros L V. destruct s as [f [t|]|n]; cbn -[Nat.ltb Nat.leb] in *.
  - rewrite (proj2 (Nat.leb_le f t) V), andb_true_r. destruct (f <? len) eqn:E; [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E]; split; intros; try discriminate; try reflexivity; lia.
  - destruct (f <? len) eqn:E; [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E]; split; intros; try discriminate; try reflexivity; lia.
  - rewrite (proj2 (Nat.ltb_lt 0 len) L), andb_true_r. destruct (0 <? n) eqn:E; [apply Nat.ltb_lt in E|apply Nat.ltb_ge in E]; split; intros; try discriminate; try reflexivity; lia.
Qed.

Example resolve_empty : resolve 0 (SSuffix 5) = None /\ SpecSat 0 (SSuffix 5).
Proof. split; [reflexivity|cbn; lia]. Qed.

Lemma satisfiable_nil len l : 0 < len -> Forall spec_valid l -> (satisfiable len l = [] <-> Unsat len l).
Proof.
  intros L V. unfold Unsat. induction V as [|s l Vs V IH]; cbn.
  - split; [intros _ s []|reflexivity].
  - pose proof (resolve_unsat len s L Vs) as R. destruct (resolve len s).
    + split; [discriminate|]. intros H. assert (E : Some p = None) by (apply R; auto). discriminate.
    + rewrite IH. split; [intros H t [<-|Ht]; [apply R; reflexivity|auto]|auto].
Qed.

Lemma satisfiable_parts gap len l : Forall (PartOK gap len l) (satisfiable len l).
Proof.
  assert (K : forall k, incl k l -> Forall (PartOK gap len l) (satisfiable len k)).
  { induction k as [|s k IH]; intros Hi; [constructor|]. cbn.
    pose proof (IH (fun a Ha => Hi a (or_intror Ha))) as T.
    destruct (resolve len s) as [[a z]|] eqn:R; [|exact T]. constructor; [|exact T].
    split; [exact (resolve_in _ _ _ _ R)|]. cbn. intros i Hb. left. exists s.
    split; [apply Hi; left; reflexivity|]. apply (resolve_bytes _ _ _ _ R). exact Hb. }
  apply K. apply incl_refl.
Qed.

Lemma satisfiable_length len l : length (satisfiable len l) <= length l.
Proof. induction l as [|s l IH]; cbn; [lia|]. destruct (resolve len s); cbn; lia. Qed.

Lemma satisfiable_order len l : OrderOK len l (satisfiable len l).
Proof.
  unfold OrderOK. induction l as [|s l (idx & S & F)]; [exists []; split; constructor|].
  assert (S' : StronglySorted lt (map Datatypes.S idx)).
  { clear F. induction S as [|a k _ IH H]; cbn; constructor; [exact IH|].
    apply Forall_forall. intros b Hb. apply in_map_iff in Hb as (c & <- & Hc).
    rewrite Forall_forall in H. specialize (H c Hc). lia. }
  assert (F' : Forall2 (fun k p => exists t i, nth_error (s :: l) k = Some t /\ fst p <= i <= snd p /\ SelByte len t i)
                (map Datatypes.S idx) (satisfiable len l)).
  { clear S S'. induction F; cbn; constructor; auto. }
  cbn. destruct (resolve len s) as [[a z]|] eqn:R.
  - exists (0 :: map Datatypes.S idx). split.
    + constructor; [exact S'|]. apply Forall_forall. intros b Hb. apply in_map_iff in Hb as (c & <- & _). lia.
    + constructor; [|exact F']. exists s, a. pose proof (resolve_in _ _ _ _ R). split; [reflexivity|]. cbn.
      split; [lia|]. apply (resolve_bytes _ _ _ _ R). lia.
  - exists (map Datatypes.S idx). auto.
Qed.

(** ** The existing response generators against the relation *)

Lemma values_filter_other n k fs : bytes_eqb n k = false ->
  field_values n (filter (not_named k) fs) = field_values n fs.
Proof.
  intros H. unfold field_values, not_named. induction fs as [|[a v] fs IH]; [reflexivity|]. cbn [filter fst].
  destruct (bytes_eqb (lower a) k) eqn:E; cbn [negb filter fst].
  - apply bytes_eqb_eq in E. rewrite E. destruct (bytes_eqb k n) eqn:F; [|exact IH].
    apply bytes_eqb_eq in F. subst n. rewrite (proj2 (bytes_eqb_eq k k) eq_refl) in H. discriminate.
  - destruct (bytes_eqb (lower a) n); cbn [map]; [f_equal|]; exact IH.
Qed.

Definition stripped (n : bytes) : bool :=
  bytes_eqb n s_content_type || bytes_eqb n s_content_range || bytes_eqb n s_content_length.

Lemma base_206_other ir base n : stripped n = false ->
  field_values n (base_206 ir base) = field_values n (if ir then gen_304 base else base).
Proof.
  unfold stripped. intros H. apply orb_false_iff in H as [H H3]. apply orb_false_iff in H as [H1 H2].
  unfold base_206. rewrite !values_filter_other by assumption. reflexivity.
Qed.

Lemma base_206_stripped ir base n : stripped n = true -> field_values n (base_206 ir base) = [].
Proof.
  intros H. unfold base_206. set (l := if ir then gen_304 base else base).
  unfold stripped in H. apply orb_true_iff in H as [H|H]; [apply orb_true_iff in H as [H|H]|]; apply bytes_eqb_eq in H; subst n.
  - apply field_values_drop_same.
  - rewrite values_filter_other by reflexivity. apply field_values_drop_same.
  - rewrite !values_filter_other by reflexivity. apply field_values_drop_same.
Qed.

Lemma keep304_in n : In n keep304 -> existsb (bytes_eqb n) keep304 = true /\ stripped n = false.
Proof. unfold keep304. intros H. repeat (destruct H as [<-|H]; [split; reflexivity|]). destruct H. Qed.

Lemma other_rep_in n : In n other_rep -> existsb (bytes_eqb n) keep304 = false /\ stripped n = false.
Proof. unfold other_rep. intros H. repeat (destruct H as [<-|H]; [split; reflexivity|]). destruct H. Qed.

Theorem gen_304_ok lv b : Gen304 lv b (mkResp 304 (gen_304 (rfields b)) []).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - intros n Hn. apply gen_304_keeps. apply keep304_in. exact Hn.
  - intros _. split.
    + intros n Hn. apply gen_304_drops. repeat (destruct Hn as [<-|Hn]; [reflexivity|]). destruct Hn.
    + intros _. apply gen_304_drops. reflexivity.
Qed.

(** The tail [resp_206_parts] adds to [base_206]. *)
Lemma tail_other n (t : list field) : stripped n = false ->
  Forall (fun f => stripped (lower (fst f)) = true) t -> field_values n t = [].
Proof.
  intros H F. unfold field_values. induction F as [|[k v] t Hk _ IH]; [reflexivity|]. cbn [filter fst] in *.
  destruct (bytes_eqb (lower k) n) eqn:E; [|exact IH]. apply bytes_eqb_eq in E. congruence.
Qed.

Lemma one_field_same k v n : bytes_eqb (lower k) n = true -> field_values n [(k, v)] = [v].
Proof. intros H. unfold field_values. cbn [filter fst]. rewrite H. reflexivity. Qed.

Lemma ctype_line (o : option bytes) : field_values s_content_type (match o with Some t => [(s_Content_Type, t)] | None => [] end)
  = match o with Some t => [t] | None => [] end.
Proof. destruct o; [apply one_field_same|]; reflexivity. Qed.

(** [resp_206_parts], for what it is given: [ir] only when If-Range is
    present, and the parts [satisfiable] finds. *)
Lemma resp_206_ok lv x q l b ir ct bnd fs body :
  let len := length (x_data x) in
  satisfiable len l <> [] ->
  length (field_values s_content_type (rfields b)) <= 1 ->
  (ir = true -> present s_if_range q) ->
  (lv = Should -> present s_if_range q -> ir = true) ->
  (~ present s_if_range q \/ length (satisfiable len l) <> 1 -> ct = ctype_of b) ->
  (lv = Should -> present s_if_range q -> length (satisfiable len l) = 1 -> ct = None) ->
  resp_206_parts ir (rfields b) ct bnd (x_data x) (satisfiable len l) = (fs, body) ->
  Gen206 lv x q l b (satisfiable len l) (negb (length (satisfiable len l) =? 1)) (mkResp 206 fs body).
Proof.
  intros len Hne Hct Hir Hsh Hc1 Hc2 E.
  assert (Hfs : exists t, fs = base_206 ir (rfields b) ++ t /\ Forall (fun f => stripped (lower (fst f)) = true) t).
  { destruct (satisfiable len l) as [|r [|r' rs]]; [congruence| |]; cbn [resp_206_parts] in E; injection E as <- <-;
      (eexists; split; [reflexivity|]); [destruct ct|]; repeat constructor. }
  destruct Hfs as (t & Ht & Ft).
  assert (O : forall n, stripped n = false -> field_values n fs = field_values n (if ir then gen_304 (rfields b) else rfields b)).
  { intros n Hn. rewrite Ht, Cache.field_values_app, (tail_other n t Hn Ft), app_nil_r. apply base_206_other. exact Hn. }
  unfold Gen206. cbn [status rfields rbody]. fold len.
  split; [reflexivity|]. split; [exact Hne|]. split; [apply satisfiable_parts|].
  split; [intros H; destruct (_ =? 1) eqn:X; [apply Nat.eqb_eq in X; lia|reflexivity]|].
  split.
  { intros H. pose proof (satisfiable_length len l). destruct (satisfiable len l) as [|r [|]]; [congruence|reflexivity|cbn in *; lia]. }
  split; [intros n Hn; destruct (keep304_in n Hn) as [K S]; rewrite (O n S); destruct ir; [apply gen_304_keeps; exact K|reflexivity]|].
  split.
  { intros H n Hn. destruct (other_rep_in n Hn) as [K S]. rewrite (O n S). destruct ir; [elim (H (Hir eq_refl))|reflexivity]. }
  split.
  { intros L H n Hn. destruct (other_rep_in n Hn) as [K S]. rewrite (O n S), (Hsh L H). apply gen_304_drops. exact K. }
  split; [intros _; apply satisfiable_order|].
  assert (CL : field_values s_content_length fs = []).
  { destruct (satisfiable len l) as [|r [|r' rs]]; [congruence| |]; cbn [resp_206_parts] in E; injection E as <- <-;
      rewrite !Cache.field_values_app, base_206_stripped by reflexivity; [destruct ct|]; reflexivity. }
  split; [left; exact CL|].
  destruct (satisfiable len l) as [|[a z] [|r' rs]]; [congruence| |].
  - cbn [length Nat.eqb negb]. exists a, z. cbn [resp_206_parts] in E. injection E as <- <-.
    split; [reflexivity|]. split; [reflexivity|].
    assert (CT : field_values s_content_type (base_206 ir (rfields b) ++
        match ct with Some t0 => [(s_Content_Type, t0)] | None => [] end ++
        [(s_Content_Range, content_range (CRSat a z (length (x_data x))))]) = match ct with Some t => [t] | None => [] end).
    { rewrite !Cache.field_values_app, base_206_stripped, ctype_line by reflexivity.
      rewrite field_values_one_other by reflexivity. rewrite app_nil_r. reflexivity. }
    split; [left|split].
    + cbn [fst snd]. rewrite !Cache.field_values_app, base_206_stripped by reflexivity.
      rewrite (one_field_same s_Content_Range) by reflexivity. destruct ct; reflexivity.
    + intros H. refine (eq_trans CT _). rewrite (Hc1 (or_introl H)). unfold ctype_of.
      destruct (field_values s_content_type (rfields b)) as [|t0 [|]]; [reflexivity|reflexivity|cbn in Hct; lia].
    + intros L H. refine (eq_trans CT _). rewrite (Hc2 L H eq_refl). reflexivity.
  - cbn [length Nat.eqb negb]. cbn [resp_206_parts] in E. injection E as <- <-. split.
    + rewrite Cache.field_values_app, base_206_stripped by reflexivity. reflexivity.
    + exists bnd, ct. split; [|split; [reflexivity|]].
      * rewrite Cache.field_values_app, base_206_stripped by reflexivity. apply one_field_same. reflexivity.
      * intros _. apply Hc1. right. cbn. lia.
Qed.

(** ** A reference algorithm (HF09) *)

Definition one_ctype (b : resp) : Prop := length (field_values s_content_type (rfields b)) <= 1.

Definition unsat_resp (x : ctx) : resp := mkResp 416 (unsat_fields (length (x_data x))) [].

Definition resp206 (x : ctx) (q : request) (bnd : bytes) (b : resp) (rs : list (nat * nat)) : resp :=
  let ir := presentb s_if_range q in
  let ct := if ir && (length rs =? 1) then None else ctype_of b in
  let '(fs, body) := resp_206_parts ir (rfields b) ct bnd (x_data x) rs in mkResp 206 fs body.

Definition exec_range (x : ctx) (q : request) (bnd : bytes) (h : bool) (b : resp) : outcome :=
  if negb (h && (status b =? 200) && x_range x) || is_nil_list (x_data x) then OPerform b
  else match field_values s_range (req_fields q) with
       | [v] =>
           match read1 x v with
           | RdBytes _ =>
               if x_bytes x then
                 match range_decision true h (req_method q) [v] (length (x_data x)) with
                 | RFull => OPerform b
                 | RPartial rs => OPartial (resp206 x q bnd b rs)
                 | RUnsatisfiable => OUnsat (unsat_resp x)
                 end
               else OUnsat (unsat_resp x)
           | RdOther => OUnsat (mkResp 416 [] [])
           | _ => OPerform b
           end
       | _ => OPerform b
       end.

(** [b] is the answer the server would give to the bare request, [bnd] a
    multipart boundary. *)
Definition exec (x : ctx) (q : request) (bnd : bytes) (b : resp) : outcome :=
  if evaluator x then
    if admitb x q then
      match hf_eval x q with
      | PNotModified => ONotModified (mkResp 304 (gen_304 (rfields b)) [])
      | PFailed => OFailed (mkResp 412 [] [])
      | PProceed h => exec_range x q bnd h b
      end
    else OPerform b
  else OForward q.

Lemma go_open lv x q b : Prec lv x q S1 (VGo b) -> b = true -> RangeOpen x q.
Proof.
  intros H Hb. remember (VGo b) as v. induction H; try discriminate; auto. congruence.
Qed.

Lemma unsat_416 lv x R : Gen416 lv x R (unsat_resp x).
Proof. split; [reflexivity|]. intros _ l _. cbn [unsat_resp rfields unsat_fields]. apply one_field_same. reflexivity. Qed.

Lemma exec_range_sound x q bnd h b : wf x q -> Admit x q -> Prec Should x q S1 (VGo h) -> x_base x b -> one_ctype b ->
  RecommendedProcessing x q (exec_range x q bnd h b).
Proof.
  intros W A P B C. unfold exec_range.
  destruct (negb (h && (status b =? 200) && x_range x)) eqn:G; cbn [orb].
  { eapply AP_perform; eauto. intros _. left. intros (-> & S & R). rewrite S, R in G. discriminate. }
  apply negb_false_iff, andb_true_iff in G as [G G3]. apply andb_true_iff in G as [G1 G2]. subst h.
  apply Nat.eqb_eq in G2.
  destruct (x_data x) as [|c0 data] eqn:D; cbn [is_nil_list].
  { eapply AP_perform; eauto. intros _. right. left. exact D. }
  rewrite <- D. assert (Len : 0 < length (x_data x)) by (rewrite D; cbn; lia). clear c0 data D.
  assert (Gate : RangeGate x true b) by (repeat split; assumption).
  destruct (go_open _ _ _ _ P eq_refl) as (M & Pr & _).
  destruct (field_values s_range (req_fields q)) as [|v [|w vs]] eqn:V; [elim (Pr V)| |].
  2: { eapply AP_perform; eauto. intros _. right. right. exists RdInvalid. unfold Reading. rewrite V. auto. }
  assert (Rd : Reading x q (read1 x v)) by (unfold Reading; rewrite V; reflexivity).
  destruct (read1 x v) as [l| | |] eqn:R1.
  - pose proof (reading_valid _ _ _ R1) as Pv. destruct (parse_ranges_valid _ _ Pv) as [_ Vl].
    destruct (x_bytes x) eqn:Xb.
    2: { eapply AP_416; eauto using unsat_416. right. exists l. auto. }
    unfold range_decision. rewrite M. cbn [andb negb]. replace (bytes_eqb s_GET s_GET) with true by reflexivity.
    cbn [negb]. rewrite Pv. destruct (length (x_data x) =? 0) eqn:Z; [apply Nat.eqb_eq in Z; lia|].
    destruct (satisfiable (length (x_data x)) l) as [|r rs] eqn:S.
    + eapply AP_416; eauto using unsat_416. right. exists l. split; [reflexivity|]. right. left.
      apply satisfiable_nil; assumption.
    + rewrite <- S. unfold resp206.
      destruct (resp_206_parts (presentb s_if_range q) (rfields b)
        (if presentb s_if_range q && (length (satisfiable (length (x_data x)) l) =? 1) then None else ctype_of b)
        bnd (x_data x) (satisfiable (length (x_data x)) l)) as [fs body] eqn:E.
      eapply AP_206; eauto.
      eapply resp_206_ok; [rewrite S; discriminate|exact C| | | | |exact E].
      * apply presentb_spec.
      * intros _. apply presentb_spec.
      * intros [H|H]; [apply presentb_false in H; rewrite H; reflexivity|].
        apply Nat.eqb_neq in H. rewrite H, andb_false_r. reflexivity.
      * intros _ H1 H2. apply presentb_spec in H1. rewrite H1, H2. reflexivity.
  - eapply AP_416; eauto; [left; reflexivity|]. split; [reflexivity|discriminate].
  - eapply AP_perform; eauto. intros _. right. right. exists RdInvalid. auto.
  - eapply AP_perform; eauto. intros _. right. right. exists RdUnknown. auto.
Qed.

Lemma fwd_keeps_refl x q : FwdKeeps x q q.
Proof. split; [reflexivity|]. split; [intros n _; reflexivity|auto]. Qed.
Lemma fwd_cache_refl x q : FwdCache x q q.
Proof. split; [reflexivity|]. split; [intros n _; reflexivity|auto]. Qed.

(** The algorithm obeys the MUSTs and the SHOULDs. *)
Theorem exec_recommended x q bnd b : wf x q -> (evaluator x = true -> x_base x b) -> one_ctype b ->
  RecommendedProcessing x q (exec x q bnd b).
Proof.
  intros W B C. unfold exec. destruct (evaluator x) eqn:Ev.
  2: { unfold evaluator in Ev. destruct (x_role x) eqn:R; try discriminate.
       - apply AP_cache_forward; [auto|apply fwd_cache_refl].
       - apply AP_forward; [exact R|apply fwd_keeps_refl]. }
  specialize (B eq_refl). destruct (admitb x q) eqn:A.
  2: { apply AP_plain; [|exact B]. rewrite <- admitb_spec, A. discriminate. }
  apply admitb_spec in A. pose proof (hf_eval_verdict x q W) as H.
  assert (P : Prec Should x q S1 (v1 x q)) by (apply prec_should_iff; auto).
  destruct (hf_eval x q) as [h| |], (v1 x q) as [h'| |e]; try contradiction.
  - cbn in H. subst h'. apply exec_range_sound; assumption.
  - eapply AP_304; eauto. apply gen_304_ok.
  - eapply AP_412; eauto.
Qed.

Theorem exec_sound x q bnd b : wf x q -> (evaluator x = true -> x_base x b) -> one_ctype b ->
  AllowedProcessing x q (exec x q bnd b).
Proof. intros. apply recommended_allowed, exec_recommended; assumption. Qed.

(** Some behaviour is always allowed, and one that obeys the SHOULDs. *)
Theorem processing_nonempty x q : wf x q -> (forall r, x_base x r -> one_ctype r) ->
  exists o, RecommendedProcessing x q o /\ AllowedProcessing x q o.
Proof.
  intros W C. destruct (evaluator x) eqn:E.
  - destruct (wf_base _ _ W E) as [b B]. exists (exec x q [] b).
    split; [apply exec_recommended|apply exec_sound]; auto.
  - exists (exec x q [] (mkResp 200 [] [])).
    assert (one_ctype (mkResp 200 [] [])) by (unfold one_ctype; cbn; lia).
    split; [apply exec_recommended|apply exec_sound]; auto; congruence.
Qed.

(** ** The older [range_answer] is allowed (MUST level) *)

(** [AuditFixes.range_answer], given what the relation asks of its
    callers: the answer without Range is 200, and [supports] is Range
    support with the bytes unit.  It sends all representation fields also
    with If-Range, which only a SHOULD NOT is against. *)
Theorem range_answer_allowed x q h b bnd s fs body : wf x q -> Admit x q -> Prec Must x q S1 (VGo h) ->
  x_base x b -> one_ctype b -> status b = 200 -> (h = true -> rbody b = x_data x) ->
  range_answer (x_range x && x_bytes x) h (req_method q) (field_values s_range (req_fields q))
    (rfields b) (ctype_of b) bnd (x_data x) = (s, fs, body) ->
  (s = 200 /\ fs = rfields b /\ body = x_data x /\ AllowedProcessing x q (OPerform b)) \/
  (s = 206 /\ AllowedProcessing x q (OPartial (mkResp s fs body))) \/
  (s = 416 /\ AllowedProcessing x q (OUnsat (mkResp s fs body))).
Proof.
  intros W A P B C S D. unfold range_answer.
  assert (PF : AllowedProcessing x q (OPerform b)) by (eapply AP_perform; eauto; discriminate).
  destruct (range_decision _ _ _ _ _) as [|rs|] eqn:R.
  - intros E. injection E as <- <- <-. auto.
  - assert (K : rs <> []).
    { unfold range_decision in R. destruct (negb _); [discriminate|].
      destruct (field_values s_range (req_fields q)) as [|v [|]]; try discriminate.
      destruct (parse_ranges v); try discriminate. destruct (_ =? 0); [discriminate|].
      destruct (satisfiable _ _); [discriminate|]. injection R as <-. discriminate. }
    unfold range_decision in R.
    destruct (x_range x && x_bytes x && h && bytes_eqb (req_method q) s_GET) eqn:G; [|discriminate]. cbn [negb] in R.
    apply andb_true_iff in G as [G G4]. apply andb_true_iff in G as [G G3]. apply andb_true_iff in G as [G1 G2].
    destruct (field_values s_range (req_fields q)) as [|v [|]] eqn:V; try discriminate.
    destruct (parse_ranges v) as [l| |] eqn:Pv; try discriminate. destruct (length (x_data x) =? 0); [discriminate|].
    assert (Rs : satisfiable (length (x_data x)) l = rs) by (destruct (satisfiable _ _); [discriminate|injection R; auto]).
    unfold resp_206. destruct rs as [|r rs]; [congruence|]. rewrite <- Rs in *.
    destruct (resp_206_parts false (rfields b) (ctype_of b) bnd (x_data x) (satisfiable (length (x_data x)) l)) as [f' b'] eqn:E.
    intros X. injection X as <- <- <-. right. left. split; [reflexivity|].
    eapply AP_206 with (b := true); eauto; [subst h; exact P|repeat split; auto| |].
    { unfold Reading. rewrite V. unfold read1. rewrite Pv. reflexivity. }
    eapply (resp_206_ok Must x q l b false (ctype_of b) bnd); [exact K|exact C|discriminate|discriminate|reflexivity|discriminate|exact E].
  - intros E. injection E as <- <- <-. right. right. split; [reflexivity|].
    unfold range_decision in R.
    destruct (x_range x && x_bytes x && h && bytes_eqb (req_method q) s_GET) eqn:G; [|discriminate]. cbn [negb] in R.
    apply andb_true_iff in G as [G G4]. apply andb_true_iff in G as [G G3]. apply andb_true_iff in G as [G1 G2].
    destruct (field_values s_range (req_fields q)) as [|v [|]] eqn:V; try discriminate.
    destruct (parse_ranges v) as [l| |] eqn:Pv; try discriminate. destruct (length (x_data x) =? 0) eqn:Z; [discriminate|].
    apply Nat.eqb_neq in Z. destruct (parse_ranges_valid _ _ Pv) as [_ Vl].
    eapply AP_416 with (b := true) (R := RdBytes l); eauto; [subst h; exact P|repeat split; auto| | |apply unsat_416].
    { unfold Reading. rewrite V. unfold read1. rewrite Pv. reflexivity. }
    right. exists l. split; [reflexivity|]. right. left. apply satisfiable_nil; [lia|exact Vl|].
    destruct (satisfiable _ _); [reflexivity|discriminate].
Qed.

(** ** When each response is allowed (HF08) *)

Theorem allowed_304 lv x q r : Processing lv x q (ONotModified r) ->
  status r = 304 /\ rbody r = [] /\ Admit x q /\ get_or_head (req_method q) = true /\
  ((present s_if_none_match q /\ INM_false x q) \/
   (~ present s_if_none_match q /\ exists d lm, IMS_applies x q d lm /\ lm <= d)).
Proof.
  intros H. inversion H; subst.
  match goal with X : Gen304 _ _ _ |- _ => destruct X as (S & B & _) end.
  match goal with X : Prec _ _ _ _ _ |- _ => rename X into P end.
  destruct (prec_304 _ _ _ _ P) as [G D]. repeat (split; [assumption|]).
  destruct (presentb s_if_none_match q) eqn:E.
  - apply presentb_spec in E. left. split; [exact E|]. eapply prec_304_inm; eauto.
  - apply presentb_false in E. right. split; [exact E|]. destruct D as [[D _]|D]; [contradiction|exact D].
Qed.

Theorem allowed_206 lv x q r : Processing lv x q (OPartial r) ->
  status r = 206 /\ Admit x q /\ RangeOpen x q /\ x_range x = true /\ x_bytes x = true /\
  (exists base, x_base x base /\ status base = 200) /\
  exists l parts multi base, Reading x q (RdBytes l) /\ Gen206 lv x q l base parts multi r.
Proof.
  intros H. inversion H; subst.
  match goal with X : RangeGate _ _ _ |- _ => destruct X as (E & S & R) end.
  split; [match goal with X : Gen206 _ _ _ _ _ _ _ _ |- _ => apply X end|]. split; [assumption|].
  split; [eapply go_open; eauto|]. repeat (split; [solve [assumption|eauto]|]). eauto 7.
Qed.

Theorem allowed_416 lv x q r : Processing lv x q (OUnsat r) ->
  status r = 416 /\ Admit x q /\ RangeOpen x q /\ x_range x = true /\
  exists R, Reading x q R /\ Refusable x R.
Proof.
  intros H. inversion H; subst.
  match goal with X : RangeGate _ _ _ |- _ => destruct X as (E & S & R') end.
  split; [match goal with X : Gen416 _ _ _ _ |- _ => apply X end|]. split; [assumption|].
  split; [eapply go_open; eauto|]. split; [assumption|]. eauto.
Qed.

(** A Range unit the server does not understand is always ignored. *)
Theorem unknown_unit_ignored lv x q v : field_values s_range (req_fields q) = [v] -> read1 x v = RdUnknown ->
  (forall r, ~ Processing lv x q (OPartial r)) /\ (forall r, ~ Processing lv x q (OUnsat r)) /\
  (forall r, ~ Processing lv x q (OReject r)).
Proof.
  intros V R. split; [|split]; intros r H; inversion H; subst;
    match goal with X : Reading _ _ _ |- _ => unfold Reading in X; rewrite V, R in X; try discriminate X; subst end.
  - match goal with X : Refusable _ _ |- _ => destruct X as [X|(? & X & _)]; discriminate end.
  - match goal with X : _ \/ _ |- _ => destruct X as [X|(? & X & _)]; discriminate end.
Qed.

Lemma prec_fail lv x q s e : Prec lv x q s (VFail e) ->
  (x_role x = ROrigin /\ ((present s_if_match q /\ ~ IM_true x q) \/ exists d lm, IUS_applies x q d lm /\ d < lm)) \/
  (present s_if_none_match q /\ INM_false x q /\ get_or_head (req_method q) = false).
Proof.
  remember (VFail e) as v. intros H. induction H; subst; try discriminate; auto.
  left. split; [assumption|]. right. eauto.
Qed.

Theorem allowed_412 lv x q r : Processing lv x q (OFailed r) ->
  status r = 412 /\ Admit x q /\
  ((x_role x = ROrigin /\ ((present s_if_match q /\ ~ IM_true x q) \/ exists d lm, IUS_applies x q d lm /\ d < lm)) \/
   (present s_if_none_match q /\ INM_false x q /\ get_or_head (req_method q) = false)).
Proof. intros H. inversion H; subst. repeat (split; [assumption|]). eapply prec_fail; eauto. Qed.

(** The 2xx without performing the method (HF05). *)
Theorem allowed_already lv x q r : Processing lv x q (OAlready r) ->
  is_2xx (status r) = true /\ x_role x = ROrigin /\ x_applied x = true /\ state_changing (req_method q) = true /\
  ((present s_if_match q /\ ~ IM_true x q) \/
   (~ present s_if_match q /\ exists d lm, IUS_applies x q d lm /\ d < lm)).
Proof.
  intros H. inversion H; subst. split; [assumption|].
  destruct (prec_exception lv x q ltac:(assumption)) as [O D]. auto.
Qed.

(** §13.1.1: with a false If-Match the origin server does not perform the
    method, whatever else the request says; 412 or the exception is all
    that is left. *)
Theorem im_false_not_performed lv x q o : Admit x q -> x_role x = ROrigin -> present s_if_match q -> ~ IM_true x q ->
  Processing lv x q o -> (exists r, o = OFailed r) \/ (exists r, o = OAlready r).
Proof.
  intros A O P N H.
  assert (K : forall v, Prec lv x q S1 v -> v = VFail true) by (intros v X; inversion X; subst; tauto).
  inversion H; subst; try congruence; try contradiction; eauto;
    try (match goal with X : Prec _ _ _ _ _ |- _ => apply K in X; discriminate end);
    match goal with X : _ \/ _ |- _ => destruct X; congruence end.
Qed.

(** Where the RFC fixes the answer: the origin server, a GET or HEAD whose
    first two conditions pass and whose If-None-Match is false.  Every
    allowed outcome is a 304. *)
Theorem inm_false_only_304 lv x q o : Admit x q -> x_role x = ROrigin ->
  ~ present s_if_match q -> ~ present s_if_unmodified_since q ->
  present s_if_none_match q -> INM_false x q -> get_or_head (req_method q) = true ->
  Processing lv x q o -> exists r, o = ONotModified r /\ status r = 304.
Proof.
  intros A O N1 N2 P F G H.
  assert (N2' : forall d lm, ~ IUS_applies x q d lm).
  { intros d lm ((v & E & _) & _). apply N2. unfold present. rewrite E. discriminate. }
  assert (K3 : forall v, Prec lv x q S3 v -> v = VNotModified).
  { intros v X. inversion X; subst; try contradiction; congruence. }
  assert (K : forall v, Prec lv x q S1 v -> v = VNotModified).
  { intros v X. inversion X; subst; try contradiction.
    match goal with Y : Prec _ _ _ S2 _ |- _ => inversion Y; subst; auto end; exfalso; eapply N2'; eauto. }
  inversion H; subst; try congruence; try contradiction;
    try (match goal with X : Prec _ _ _ _ _ |- _ => apply K in X; discriminate end);
    try (match goal with X : _ \/ _ |- _ => destruct X; congruence end).
  eexists. split; [reflexivity|]. match goal with X : Gen304 _ _ _ |- _ => apply X end.
Qed.

(** A server that is neither origin nor cache forwards the conditional
    fields unchanged, or answers for itself; it never uses them. *)
Theorem relay_never_evaluates lv x q o : x_role x = RRelay -> Processing lv x q o ->
  (exists q', o = OForward q' /\ SameFields cond_names (req_fields q') (req_fields q)) \/
  (exists r, o = OPerform r /\ x_base x r).
Proof.
  intros R H.
  assert (N : ~ Admit x q) by (intros [E _]; unfold evaluator in E; rewrite R in E; discriminate).
  inversion H; subst; try contradiction; eauto.
  - left. exists q'. split; [reflexivity|]. match goal with X : FwdKeeps _ _ _ |- _ => apply X end.
  - match goal with X : _ \/ _ |- _ => destruct X; congruence end.
Qed.

(** §13.2.1: a redirect or an error found early is answered as it is. *)
Theorem early_answer_wins lv x q o : wf x q -> x_role x = ROrigin -> pre_ok x = false -> Processing lv x q o ->
  exists r, o = OPerform r /\ x_base x r /\ status r = x_pre x.
Proof.
  intros W O E H. assert (N : ~ Admit x q) by (intros (_ & X & _); congruence).
  inversion H; subst; try contradiction; try congruence.
  - match goal with X : _ \/ _ |- _ => destruct X; congruence end.
  - eexists. split; [reflexivity|]. split; [assumption|]. apply (wf_early _ _ W E). assumption.
Qed.

(** ** Examples: the relation is not a function, and the four places where
    the older definitions leave it *)

Definition mkq (m : bytes) (fs : list field) : request := mkRequest m [x2f] (1, 1) fs [] [].

(** The first second of the calendar: later dates are large unary numbers. *)
Definition d1 : bytes := imf_render (mkCivil 0 1 1 0 0 0).
Definition t1 : nat := to_seconds (mkCivil 0 1 1 0 0 0).

Lemma t1_date y : http_date y d1 = Some t1.
Proof. apply http_date_render; [reflexivity|cbn; lia]. Qed.

Definition abc : bytes := [x61; x62; x63].
Definition ok_abc : resp := mkResp 200 [] abc.
Definition tag_a : etag := mkEtag false [x61].
Definition ex_rep : rep := mkRep true (Some tag_a) (Some t1).
Definition ex_ctx (strong applied : bool) : ctx := origin_ctx 2020 200 ex_rep strong applied true ok_abc abc.

Lemma ex_wf s a q : wf (ex_ctx s a) q.
Proof. apply origin_ctx_wf; [discriminate|reflexivity]. Qed.

Definition range01 : field := (s_range, s_bytes ++ [x3d; x30; x2d; x31]).   (* bytes=0-1 *)
Definition q_range : request := mkq s_GET [range01].

(** The whole representation and the part are both allowed. *)
Theorem allowed_not_unique :
  exists x q o1 o2, wf x q /\ AllowedProcessing x q o1 /\ AllowedProcessing x q o2 /\
    (exists r, o1 = OPerform r /\ status r = 200) /\ (exists r, o2 = OPartial r /\ status r = 206).
Proof.
  exists (ex_ctx true false), q_range, (OPerform ok_abc), (exec (ex_ctx true false) q_range [] ok_abc).
  pose proof (ex_wf true false q_range) as W.
  assert (A : Admit (ex_ctx true false) q_range) by (apply admitb_spec; reflexivity).
  split; [exact W|]. split.
  { eapply AP_perform; [exact A| |reflexivity|discriminate]. apply prec_iff; [exact W|]. left. reflexivity. }
  split; [apply exec_sound; [exact W|reflexivity|unfold one_ctype; cbn; lia]|].
  split; [exists ok_abc; auto|]. eexists. split; [vm_compute; reflexivity|reflexivity].
Qed.

Definition q_put : request := mkq s_PUT_h [(s_if_match, [x22; x62; x22])].   (* If-Match: "b" *)

(** Even with every SHOULD obeyed: 412, or 2xx when the change was
    already made. *)
Theorem recommended_not_unique :
  exists x q o1 o2, wf x q /\ RecommendedProcessing x q o1 /\ RecommendedProcessing x q o2 /\
    (exists r, o1 = OFailed r /\ status r = 412) /\ (exists r, o2 = OAlready r /\ status r = 204).
Proof.
  exists (ex_ctx true true), q_put, (OFailed (mkResp 412 [] [])), (OAlready (mkResp 204 [] [])).
  pose proof (ex_wf true true q_put) as W.
  assert (A : Admit (ex_ctx true true) q_put) by (apply admitb_spec; reflexivity).
  assert (P : Prec Should (ex_ctx true true) q_put S1 (VFail true)) by (apply prec_should_iff; [exact W|reflexivity]).
  split; [exact W|]. split; [eapply AP_412; eauto|]. split; [apply AP_already; auto|]. eauto 6.
Qed.

(** HF-D1.  If-None-Match present but not a valid list, together with
    If-Modified-Since: §13.1.3 has the date ignored, [parse_conds] reads
    the first field as absent and answers 304. *)
Definition q_inm : request := mkq s_GET [(s_if_none_match, [x61]); (s_if_modified_since, d1)].

Theorem hf_d1 :
  eval_pre s_GET ex_rep (parse_conds 2020 (req_fields q_inm)) = PNotModified /\
  (forall lv r, ~ Processing lv (ex_ctx true false) q_inm (ONotModified r)) /\
  hf_eval (ex_ctx true false) q_inm = PProceed false.
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
  intros lv r H. apply allowed_304 in H as (_ & _ & _ & _ & [[_ F]|[N _]]); [|apply N; discriminate].
  destruct F as [[F _]|(l & e & t & F & _)]; vm_compute in F; discriminate.
Qed.

(** HF-D2.  A date in If-Range that is not a strong validator makes the
    condition false (§13.1.5); [eval_pre] only compares it with
    Last-Modified. *)
Definition q_ird : request := mkq s_GET [range01; (s_if_range, d1)].

Theorem hf_d2 :
  eval_pre s_GET ex_rep (parse_conds 2020 (req_fields q_ird)) = PProceed true /\
  (forall lv r, ~ Processing lv (ex_ctx false false) q_ird (OPartial r)) /\
  hf_eval (ex_ctx false false) q_ird = PProceed false.
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
  intros lv r H. apply allowed_206 in H as (_ & _ & (_ & _ & I) & _).
  destruct (I ltac:(discriminate)) as (v & E & [(t & e & F & _)|(_ & d & _ & F & _)]); [|discriminate].
  injection E as <-. vm_compute in F. discriminate.
Qed.

(** HF-D3.  A cache whose stored response has no Last-Modified compares
    If-Modified-Since with Date (RFC 9111 §4.3.2).  [stored_rep] uses the
    same date for If-Range, whose rule knows only Last-Modified. *)
Definition ex_cfg : cache_cfg := mkCfg true true false false 2020 0 true false false None.
Definition ex_st : stored :=
  mkSt [x75] s_GET [] 200 [(s_date, d1); (s_cache_control, d_max_age ++ [x3d; x39; x39])] t1 t1.

Theorem hf_d3 :
  cache_role ex_cfg t1 [x75] q_ird ex_st = RCacheHit /\
  cache_range ex_cfg s_GET (req_fields q_ird) ex_st = true /\
  (forall lv sc r, ~ Processing lv (cache_ctx ex_cfg t1 [x75] q_ird ex_st abc sc []) q_ird (OPartial r)).
Proof.
  split; [lazy; reflexivity|]. split; [vm_compute; reflexivity|].
  intros lv sc r H. apply allowed_206 in H as (_ & _ & (_ & _ & I) & _).
  destruct (I ltac:(discriminate)) as (v & E & [(t & e & F & _)|(_ & d & _ & _ & F)]).
  - injection E as <-. vm_compute in F. discriminate.
  - change (stored_lm ex_cfg ex_st = Some d) in F. vm_compute in F. discriminate.
Qed.

(** HF-D4.  [precondition] with [base_ok = false] still says that Range is
    to be honored; Range counts only when the answer would be 200 (§14.2),
    so its caller has to check the status.  Here the answer is 404. *)
Theorem hf_d4 :
  let x := origin_ctx 2020 404 ex_rep true false true (mkResp 404 [] []) abc in
  precondition (evaluator x) (pre_ok x) 2020 s_GET (req_fields q_range) ex_rep = PProceed true /\
  (forall lv r, ~ Processing lv x q_range (OPartial r)) /\ (forall lv r, ~ Processing lv x q_range (OUnsat r)).
Proof.
  cbv zeta. split; [vm_compute; reflexivity|].
  split; intros lv r H; [apply allowed_206 in H as (_ & (_ & A & _) & _)|apply allowed_416 in H as (_ & (_ & A & _) & _)];
    discriminate.
Qed.
