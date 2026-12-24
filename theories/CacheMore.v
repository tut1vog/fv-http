(** * HTTP caching, continued (RFC 9111 §3.3–§3.4, §4, §4.3, §5.2)

    - [select]: among the stored responses that match the request, the
      most recent by Date (§4, §4.1).
    - [validation_fields]: the validators a cache sends when it
      revalidates one stored response (§4.3.1).
    - [cache_eval]: a cache answering a conditional GET/HEAD from a stored
      response evaluates only If-None-Match and If-Modified-Since, with the
      stored Date standing in for a missing Last-Modified (§4.3.2).
    - [inm_union]: the entity tags a cache adds when it forwards an
      If-None-Match, never those of partial stored responses (§4.3.2).
    - [after_304]: a forwarded 304 whose ETag the client did not list
      becomes a 200 from the stored response (§4.3.2).
    - [update_targets]: the stored responses a 304 updates (§4.3.4).
    - [head_update]: a 200 to HEAD updates the stored response or
      invalidates it (§4.3.5).
    - [may_store_incomplete], [from_piece], [piece_answer]: incomplete
      responses (§3.3).
    - [render_dir]: the sender's directive syntax (§5.2.1, §5.2.2).
    - [fwd_keeps_cache_control], [rfwd_keeps_cache_control]: a proxy
      passes Cache-Control through (§5.2). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Proxy Conditional Range Cache.
Import ListNotations.

Definition s_etag : bytes := bytes_of [101;116;97;103].
Definition s_last_modified : bytes := bytes_of [108;97;115;116;45;109;111;100;105;102;105;101;100].

Definition stored_etag (st : stored) : option etag :=
  match field_values s_etag (s_resp st) with
  | [v] => match read_etag v with Some (e, []) => Some e | _ => None end
  | _ => None
  end.

Definition stored_lm (c : cache_cfg) (st : stored) : option nat :=
  cache_date_field c s_last_modified (s_resp st).

(** ** Choosing among stored responses (§4) *)

(** A stored 206 is a part of the representation: it is never used as a
    whole response, only through [from_piece] (§3.3, §3.4). *)
Definition candidate (m : bytes) (q : list field) (st : stored) : bool :=
  method_ok m st && vary_match q st && negb (s_status st =? 206).

Fixpoint newest (c : cache_cfg) (sts : list stored) : option stored :=
  match sts with
  | [] => None
  | s :: r =>
      match newest c r with
      | None => Some s
      | Some t => if date_value c t <=? date_value c s then Some s else Some t
      end
  end.

Definition select (c : cache_cfg) (m : bytes) (q : list field) (sts : list stored) : option stored :=
  newest c (filter (candidate m q) sts).

Lemma newest_in c l s : newest c l = Some s -> In s l.
Proof.
  induction l as [|x l IH]; simpl; [discriminate|].
  destruct (newest c l) as [t|]; [|intros H; injection H as <-; left; reflexivity].
  destruct (date_value c t <=? date_value c x); intros H; injection H as <-; [left; reflexivity|right; auto].
Qed.

Lemma newest_max c l s : newest c l = Some s -> forall t, In t l -> date_value c t <= date_value c s.
Proof.
  revert s. induction l as [|x l IH]; intros s; simpl; [discriminate|].
  destruct (newest c l) as [u|] eqn:E.
  - destruct (date_value c u <=? date_value c x) eqn:L; intros H; injection H as <-;
      apply Nat.leb_le in L || apply Nat.leb_gt in L; intros t [<-|Ht]; try lia.
    + pose proof (IH u eq_refl t Ht). lia.
    + exact (IH u eq_refl t Ht).
  - intros H; injection H as <-. intros t [<-|Ht]; [lia|].
    destruct l; [destruct Ht|]. simpl in E. destruct (newest c l); [destruct (_ <=? _); discriminate|discriminate].
Qed.

Lemma newest_some c l : l <> [] -> newest c l <> None.
Proof.
  destruct l as [|x l]; [congruence|]. intros _. simpl.
  destruct (newest c l); [destruct (_ <=? _); discriminate|discriminate].
Qed.

(** §4: the response chosen matches the request and no matching stored
    response is more recent. *)
Theorem select_most_recent c m q sts s :
  select c m q sts = Some s ->
  In s sts /\ candidate m q s = true /\
  forall t, In t sts -> candidate m q t = true -> date_value c t <= date_value c s.
Proof.
  unfold select. intros H. pose proof (newest_in _ _ _ H) as Hin. apply filter_In in Hin.
  split; [tauto|split; [tauto|]]. intros t Ht Hc. apply (newest_max _ _ _ H). apply filter_In. tauto.
Qed.

Theorem select_finds c m q sts :
  (exists t, In t sts /\ candidate m q t = true) -> select c m q sts <> None.
Proof.
  intros [t [Ht Hc]]. unfold select. apply newest_some. intros E.
  assert (In t (filter (candidate m q) sts)) by (apply filter_In; tauto). rewrite E in H. exact H.
Qed.

(** A stored 206 is never chosen as a whole response. *)
Theorem partial_not_selected c m q sts st : select c m q sts = Some st -> s_status st <> 206.
Proof.
  intros H. apply select_most_recent in H as [_ [H _]]. unfold candidate in H.
  apply andb_true_iff in H as [_ H]. apply negb_true_iff, Nat.eqb_neq in H. exact H.
Qed.

(** ** Validation requests (§4.3.1) *)

Lemma firstn_In_sub {A} n (l : list A) x : In x (firstn n l) -> In x l.
Proof. intros H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.

(** For a subrange request the entity tag goes in If-Range only if it is
    strong (RFC 9110 §13.1.5: "A client MUST NOT generate an If-Range
    header field containing an entity tag that is marked as weak"). *)
Definition strong_tag (v : bytes) : bool :=
  match read_etag v with Some (e, []) => negb (weak e) | _ => false end.

Definition validation_fields (subrange : bool) (st : stored) : list field :=
  let tags := firstn 1 (if subrange then filter strong_tag (field_values s_etag (s_resp st))
                        else field_values s_etag (s_resp st)) in
  let lm := firstn 1 (field_values s_last_modified (s_resp st)) in
  map (fun v => ((if subrange then s_if_range else s_if_none_match), v)) tags ++
  (if subrange
   then (if is_nil_list tags then map (fun v => (s_if_range, v)) lm else [])
   else map (fun v => (s_if_modified_since, v)) lm).

Lemma field_values_map_same n k vs :
  field_values n (map (fun v => (k, v)) vs) = if bytes_eqb (lower k) n then vs else [].
Proof.
  unfold field_values. induction vs as [|v vs IH]; simpl; [destruct (bytes_eqb _ _); reflexivity|].
  destruct (bytes_eqb (lower k) n); simpl; [f_equal|]; exact IH.
Qed.

(** The stored entity tag is sent in If-None-Match, the Last-Modified in
    If-Modified-Since. *)
Theorem validation_sends_etag st v vs :
  field_values s_etag (s_resp st) = v :: vs ->
  field_values s_if_none_match (validation_fields false st) = [v].
Proof.
  intros H. unfold validation_fields. rewrite H. cbn [firstn].
  rewrite field_values_app, !field_values_map_same. vm_compute. reflexivity.
Qed.

Theorem validation_sends_lm st v vs :
  field_values s_last_modified (s_resp st) = v :: vs ->
  field_values s_if_modified_since (validation_fields false st) = [v].
Proof.
  intros H. unfold validation_fields. rewrite H. cbn [firstn].
  rewrite field_values_app, !field_values_map_same.
  destruct (firstn 1 (field_values s_etag (s_resp st))); vm_compute; reflexivity.
Qed.

(** No weak entity tag is sent in If-Range. *)
Theorem validation_if_range_strong st v :
  In v (field_values s_if_range (validation_fields true st)) ->
  strong_tag v = true \/ In v (field_values s_last_modified (s_resp st)).
Proof.
  unfold validation_fields. rewrite field_values_app, !field_values_map_same.
  replace (bytes_eqb (lower s_if_range) s_if_range) with true by (vm_compute; reflexivity).
  intros H. apply in_app_or in H as [H|H].
  - left. apply firstn_In_sub in H. apply filter_In in H. tauto.
  - right. destruct (is_nil_list _); [|destruct H].
    rewrite field_values_map_same in H.
    replace (bytes_eqb (lower s_if_range) s_if_range) with true in H by (vm_compute; reflexivity).
    exact (firstn_In_sub _ _ _ H).
Qed.

(** ** Conditional requests answered by a cache (§4.3.2) *)

(** Last-Modified is a strong validator for a cache when its Date is at
    least a second later and both come from the same clock
    ([same_clock], which the stored response cannot show; RFC 9110
    §8.8.2.2).  Without a Last-Modified nothing is. *)
Definition cache_lm_strong (c : cache_cfg) (same_clock : bool) (st : stored) : bool :=
  match stored_lm c st, cache_date_field c s_date (s_resp st) with
  | Some lm, Some d => same_clock && (lm + 1 <=? d)
  | _, _ => false
  end.

(** Date stands in for a missing Last-Modified in If-Modified-Since only
    (§4.3.2); it never satisfies If-Range ([cache_if_range_no_lm]). *)
Definition stored_rep (c : cache_cfg) (same_clock : bool) (st : stored) : rep :=
  mkRep true (stored_etag st)
        (match stored_lm c st with Some t => Some t | None => Some (date_value c st) end)
        (cache_lm_strong c same_clock st).

(** The cache also evaluates If-Range when it answers a Range request
    from a stored response (RFC 9110 §13.1.5, §14.2): [cache_range]. *)
Definition cache_conds (c : cache_cfg) (q : list field) : conds :=
  let k := parse_conds (k_year c) q in mkConds None None (c_inm k) (c_ims k) (c_ir k) (c_range k).

Inductive canswer := AStored | ANotModified.

Definition cache_eval (c : cache_cfg) (m : bytes) (q : list field) (st : stored) : canswer :=
  match eval_pre m (stored_rep c false st) (cache_conds c q) with PNotModified => ANotModified | _ => AStored end.

(** Whether the cache answers the Range of a GET with a part. *)
Definition cache_range (c : cache_cfg) (same_clock : bool) (m : bytes) (q : list field) (st : stored) : bool :=
  match eval_pre m (stored_rep c same_clock st) (cache_conds c q) with PProceed b => b | _ => false end.

Theorem cache_only_inm_ims c q :
  c_im (cache_conds c q) = None /\ c_ius (cache_conds c q) = None.
Proof. split; reflexivity. Qed.

(** An If-Range the stored response does not satisfy makes the cache send
    the whole representation. *)
Theorem cache_if_range_false c sc q st v :
  c_inm (cache_conds c q) = None -> c_ims (cache_conds c q) = None ->
  c_ir (cache_conds c q) = Some (Some v) -> if_range_true (stored_rep c sc st) v = false ->
  cache_range c sc s_GET q st = false.
Proof.
  intros H1 H2 H3 H4. unfold cache_range, eval_pre, step34, ius_step, ims_step, step5.
  cbn [c_im c_ius]. rewrite H1, H2. cbn [cache_conds c_range].
  destruct (bytes_eqb s_GET s_GET && _); [rewrite H3, H4|]; reflexivity.
Qed.

Theorem cache_if_range_no_lm c sc st d : stored_lm c st = None -> if_range_true (stored_rep c sc st) (inr d) = false.
Proof. intros H. apply ir_weak_date_false. cbn. unfold cache_lm_strong. rewrite H. reflexivity. Qed.

Theorem cache_date_for_missing_lm c sc st :
  stored_lm c st = None -> r_lm (stored_rep c sc st) = Some (date_value c st).
Proof. intros H. unfold stored_rep. simpl. rewrite H. reflexivity. Qed.

(** ** Forwarding an If-None-Match (§4.3.2) *)

Definition opt_list {A} (o : option A) : list A := match o with Some x => [x] | None => [] end.

Definition inm_union (client : list etag) (sts : list stored) : list etag :=
  client ++ flat_map (fun st => if s_status st =? 206 then [] else opt_list (stored_etag st)) sts.

Theorem inm_union_no_partial client sts e :
  In e (inm_union client sts) ->
  In e client \/ exists st, In st sts /\ s_status st <> 206 /\ stored_etag st = Some e.
Proof.
  unfold inm_union. intros H. apply in_app_or in H as [H|H]; [left; exact H|right].
  apply in_flat_map in H as [st [Hs He]]. exists st. split; [exact Hs|].
  destruct (s_status st =? 206) eqn:E; [destruct He|]. apply Nat.eqb_neq in E. split; [exact E|].
  destruct (stored_etag st); [destruct He as [<-|[]]; reflexivity|destruct He].
Qed.

(** [client] is the client's own If-None-Match: [None] when it sent none,
    [Some None] for "*".  A client that sent no condition gets the stored
    response (200), as does one whose list the new validator is not in. *)
Definition after_304 (client : option (option (list etag))) (new_etag : option etag) : canswer :=
  match client, new_etag with
  | None, _ => AStored
  | Some None, _ => ANotModified
  | Some (Some l), Some e => if existsb (weak_cmp e) l then ANotModified else AStored
  | Some (Some _), None => AStored
  end.

Theorem after_304_unconditional e : after_304 None e = AStored.
Proof. reflexivity. Qed.

Theorem after_304_not_listed l e :
  existsb (weak_cmp e) l = false -> after_304 (Some (Some l)) (Some e) = AStored.
Proof. intros H. simpl. rewrite H. reflexivity. Qed.

(** ** Which stored responses a 304 updates (§4.3.4) *)

Definition resp_etag (fs : list field) : option etag :=
  match field_values s_etag fs with
  | [v] => match read_etag v with Some (e, []) => Some e | _ => None end
  | _ => None
  end.

Definition update_targets (c : cache_cfg) (fs : list field) (sts : list stored) : list stored :=
  match resp_etag fs with
  | Some e =>
      if weak e then opt_list (newest c (filter (fun st => match stored_etag st with
                                                           | Some e' => weak_cmp e e' | None => false end) sts))
      else filter (fun st => match stored_etag st with Some e' => strong_cmp e e' | None => false end) sts
  | None =>
      match cache_date_field c s_last_modified fs with
      | Some t => opt_list (newest c (filter (fun st => match stored_lm c st with
                                                        | Some t' => t =? t' | None => false end) sts))
      | None =>
          match sts with
          | [st] => if is_nil_list (field_values s_etag (s_resp st)) &&
                       is_nil_list (field_values s_last_modified (s_resp st)) then [st] else []
          | _ => []
          end
      end
  end.

Lemma opt_list_newest_in c l st : In st (opt_list (newest c l)) -> In st l.
Proof. destruct (newest c l) eqn:E; simpl; [intros [<-|[]]; exact (newest_in _ _ _ E)|intros []]. Qed.

Theorem update_targets_stored c fs sts st : In st (update_targets c fs sts) -> In st sts.
Proof.
  unfold update_targets. destruct (resp_etag fs) as [e|].
  - destruct (weak e); intros H.
    + apply opt_list_newest_in, filter_In in H. tauto.
    + apply filter_In in H. tauto.
  - destruct (cache_date_field c _ fs).
    + intros H. apply opt_list_newest_in, filter_In in H. tauto.
    + destruct sts as [|x [|y r]]; [intros []| |intros []].
      destruct (_ && _); [intros [<-|[]]; left; reflexivity|intros []].
Qed.

(** A strong validator in the 304 selects only stored responses with the
    same strong validator; with no shared validator, nothing is updated. *)
Theorem update_targets_strong c fs sts st e :
  resp_etag fs = Some e -> weak e = false ->
  In st (update_targets c fs sts) -> exists e', stored_etag st = Some e' /\ strong_cmp e e' = true.
Proof.
  intros He Hw H. unfold update_targets in H. rewrite He, Hw in H. apply filter_In in H as [_ H].
  destruct (stored_etag st) as [e'|]; [exists e'; tauto|discriminate].
Qed.

(** ** HEAD responses (§4.3.5) *)

Definition same_if_present (n : bytes) (head old : list field) : bool :=
  is_nil_list (field_values n head) || lb_eqb (field_values n head) (field_values n old).

Definition head_update (st : stored) (head : list field) : option stored :=
  if same_if_present s_etag head (s_resp st) && same_if_present s_last_modified head (s_resp st)
     && same_if_present s_content_length head (s_resp st)
  then Some (mkSt (s_uri st) (s_req_method st) (s_req st) (s_status st) (update_fields (s_resp st) head)
                  (s_req_time st) (s_resp_time st))
  else None.

Lemma lb_eqb_eq a b : lb_eqb a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b]; simpl; try discriminate; [reflexivity|].
  intros H. apply andb_true_iff in H as [H1 H2]. apply bytes_eqb_eq in H1. subst. f_equal. auto.
Qed.

Theorem head_update_matches st head st' n :
  head_update st head = Some st' ->
  In n [s_etag; s_last_modified; s_content_length] -> field_values n head <> [] ->
  field_values n head = field_values n (s_resp st) /\ s_resp st' = update_fields (s_resp st) head.
Proof.
  unfold head_update. destruct (_ && _ && _) eqn:E; [|discriminate]. intros H. injection H as <-.
  repeat rewrite andb_true_iff in E. destruct E as [[E1 E2] E3]. intros Hn Hne. split; [|reflexivity].
  destruct Hn as [<-|[<-|[<-|[]]]];
    [unfold same_if_present in E1; rename E1 into E|unfold same_if_present in E2; rename E2 into E
    |unfold same_if_present in E3; rename E3 into E];
    (destruct (field_values _ head); [congruence|]); apply lb_eqb_eq; exact E.
Qed.

(** ** Incomplete responses (§3.3) *)

Definition may_store_incomplete (c : cache_cfg) (m : bytes) (status : nat) : bool :=
  k_range c && bytes_eqb m s_GET && ((status =? 200) || (status =? 206)).

Theorem incomplete_needs_range c m status : may_store_incomplete c m status = true -> k_range c = true.
Proof. unfold may_store_incomplete. intros H. repeat rewrite andb_true_iff in H. tauto. Qed.

Record piece := mkPiece { p_first : nat; p_data : bytes }.

Definition true_piece (rep : bytes) (p : piece) : Prop :=
  p_data p = firstn (length (p_data p)) (skipn (p_first p) rep).

Definition covers (p : piece) (a z : nat) : bool :=
  (p_first p <=? a) && (a <=? z) && (z <? p_first p + length (p_data p)).

Definition from_piece (p : piece) (a z : nat) : bytes := firstn (S z - a) (skipn (a - p_first p) (p_data p)).

(** A cache answers from an incomplete response only for a range it holds
    wholly, and the bytes are those of the representation. *)
Theorem from_piece_exact rep p a z :
  true_piece rep p -> covers p a z = true -> from_piece p a z = partial_body rep (a, z).
Proof.
  unfold true_piece, covers, from_piece, partial_body. cbn [fst snd]. intros Ht Hc.
  repeat rewrite andb_true_iff in Hc. destruct Hc as [[H1 H2] H3].
  apply Nat.leb_le in H1, H2. apply Nat.ltb_lt in H3.
  set (L := length (p_data p)) in *. clearbody L. rewrite Ht.
  rewrite skipn_firstn_comm, skipn_skipn, firstn_firstn.
  replace (a - p_first p + p_first p) with a by lia.
  replace (Nat.min (S z - a) (L - (a - p_first p))) with (S z - a) by lia. reflexivity.
Qed.

(** §3.3: a partial answer carries 206 and a Content-Range. *)
(** §3.3: "A cache MUST NOT use an incomplete response to answer requests
    unless ... the request is partial and specifies a range wholly within
    the incomplete response": there is no answer for a range the piece
    does not cover. *)
Definition piece_answer (p : piece) (a z len : nat) : option (nat * crange * bytes) :=
  if covers p a z then Some (206, CRSat a z len, from_piece p a z) else None.

Theorem piece_answer_206 p a z len r : piece_answer p a z len = Some r -> fst (fst r) = 206.
Proof. unfold piece_answer. destruct (covers p a z); [intros H; injection H as <-; reflexivity|discriminate]. Qed.

Theorem piece_answer_exact rep p a z len r :
  true_piece rep p -> piece_answer p a z len = Some r -> snd r = partial_body rep (a, z).
Proof.
  unfold piece_answer. destruct (covers p a z) eqn:C; [|discriminate]. intros Ht H. injection H as <-.
  exact (from_piece_exact rep p a z Ht C).
Qed.

(** ** Sender syntax of directives (§5.2.1, §5.2.2) *)

Definition is_digit_b (b : byte) : bool := match dig b with Some _ => true | None => false end.

(** delta-seconds arguments in token form; field-name lists quoted. *)
Definition render_dir (d : directive) : bytes :=
  match d_arg d with
  | None => d_name d
  | Some a => d_name d ++ [x3d] ++ (if forallb is_digit_b a then a else x22 :: a ++ [x22])
  end.

Lemma digits_no_quote a : forallb is_digit_b a = true -> ~ In x22 a.
Proof.
  intros H Hin. rewrite forallb_forall in H. specialize (H _ Hin). vm_compute in H. discriminate.
Qed.

Theorem render_delta_token d a :
  d_arg d = Some a -> forallb is_digit_b a = true -> ~ In x22 (d_name d) ->
  ~ In x22 (render_dir d).
Proof.
  intros Ha Hd Hn Hin. unfold render_dir in Hin. rewrite Ha, Hd in Hin.
  apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)|].
  destruct Hin as [E|Hin]; [discriminate|exact (digits_no_quote a Hd Hin)].
Qed.

Theorem render_list_quoted d a :
  d_arg d = Some a -> forallb is_digit_b a = false ->
  render_dir d = d_name d ++ [x3d] ++ x22 :: a ++ [x22].
Proof. intros Ha Hd. unfold render_dir. rewrite Ha, Hd. reflexivity. Qed.

(** §5.3: an origin server without a clock sends no Expires, unless the
    value is a fixed time in the past. *)
Definition origin_expires_ok (has_clock : bool) (expires_past : bool) (fs : list field) : bool :=
  has_clock || expires_past || is_nil_list (field_values s_expires fs).

(** ** Proxies pass cache directives through (§5.2) *)

Lemma hop_cc opts : existsb (bytes_eqb s_cache_control) opts = false -> hop opts s_cache_control = false.
Proof. intros H. unfold hop. rewrite existsb_app, H. vm_compute. reflexivity. Qed.

Theorem fwd_keeps_cache_control ps r :
  existsb (bytes_eqb s_cache_control) (conn_options (req_fields r)) = false ->
  field_values s_cache_control (fwd_fields ps r) = field_values s_cache_control (req_fields r).
Proof.
  intros H. unfold fwd_fields. rewrite !Cache.field_values_app.
  change (filter (fun f => negb (hop (conn_options (req_fields r)) (lower (fst f)))) (req_fields r))
    with (kept (conn_options (req_fields r)) (req_fields r)).
  rewrite field_values_kept_gen, hop_cc by exact H.
  replace (field_values s_cache_control [(s_via, via_value (req_version r) ps)]) with (@nil bytes) by reflexivity.
  destruct (is_nil (req_body r)); [|replace (field_values s_cache_control [(s_Content_Length, dec (length (req_body r)))]) with (@nil bytes) by reflexivity];
    rewrite !app_nil_r; reflexivity.
Qed.

Lemma cc_not_cl (l : list field) :
  filter (fun f => bytes_eqb (lower (fst f)) s_cache_control)
    (filter (fun f => bytes_eqb (lower (fst f)) s_content_length) l) = [].
Proof.
  induction l as [|[n v] l IH]; [reflexivity|]. cbn [filter fst].
  destruct (bytes_eqb (lower n) s_content_length) eqn:E; [|exact IH].
  apply bytes_eqb_eq in E. cbn [filter fst]. rewrite E.
  replace (bytes_eqb s_content_length s_cache_control) with false by (vm_compute; reflexivity). exact IH.
Qed.

Theorem rfwd_keeps_cache_control ps m r :
  existsb (bytes_eqb s_cache_control) (conn_options (rsp_fields r)) = false ->
  field_values s_cache_control (rfwd_fields ps m r) = field_values s_cache_control (rsp_fields r).
Proof.
  intros H. unfold rfwd_fields. rewrite !Cache.field_values_app.
  rewrite field_values_kept_gen, hop_cc by exact H.
  replace (field_values s_cache_control [(s_via, via_value (rsp_version r) ps)]) with (@nil bytes) by reflexivity.
  destruct (bodiless m (rsp_status r)); [destruct (no_cl m (rsp_status r))|].
  - rewrite !app_nil_r. reflexivity.
  - replace (field_values s_cache_control (filter (fun f => bytes_eqb (lower (fst f)) s_content_length) (rsp_fields r)))
      with (@nil bytes).
    + rewrite !app_nil_r. reflexivity.
    + unfold field_values. rewrite cc_not_cl. reflexivity.
  - replace (field_values s_cache_control [(s_Content_Length, dec (length (rsp_body r)))]) with (@nil bytes) by reflexivity.
    rewrite !app_nil_r. reflexivity.
Qed.
