(** RFC 9111 §3.4 and RFC 9110 §15.3.7.3. A merge consumes a newest
    response and a nonempty, newest-first list of matching older
    responses. Overlaps, holes and multiple pieces are allowed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec H1Ser Conditional Range Cache CacheMore
  Origin Client206 HFContext HFStatus HFReceive HFPartial HFOrigin
  HFCacheRangeHeaders HFCacheRange.
Import ListNotations.

(** [target] denotes the cache's resolved target identity, not the
    spelling of Host. Clock confidence means either a common clock or
    sufficient separation to make synchronization error unlikely. *)
Record sample := Sample {
  target : ident;
  request_for : request;
  response_from : resp;
  fragment : entry;
  stamp : nat;
  confident : bool
}.

Definition admitted (ordinary : request -> resp -> Prop) cap x :=
  let q := request_for x in let r := response_from x in
  exists ended, retain (ordinary q r) cap q r true ended (fragment x).

Inductive validator := VTag (opaque_value : bytes) | VDate (seconds : nat).
Definition strong (cfg : cache_cfg) x v :=
  let fs := headers (fragment x) in
  match v with
  | VTag o => tag_of fs = Some (mkEtag false o)
  | VDate lm =>
      cache_date_field cfg s_last_modified fs = Some lm /\
      exists d, cache_date_field cfg s_date fs = Some d /\
                S lm <= d /\ confident x = true
  end.

Theorem weak_not_tag cfg x o :
  tag_of (headers (fragment x)) = Some (mkEtag true o) ->
  forall o', ~ strong cfg x (VTag o').
Proof. cbn [strong]. congruence. Qed.

Theorem uncertain_date cfg x t :
  confident x = false -> ~ strong cfg x (VDate t).
Proof. intros E [_ (d & _ & _ & C)]. congruence. Qed.

(** Same validator for the entire set, not just pairwise overlaps.
    stamp orders receipt of the headers. Ties may be broken either way. *)
Fixpoint newest_first (x : sample) (xs : list sample) :=
  match xs with
  | [] => True
  | y :: ys => stamp y <= stamp x /\ newest_first y ys
  end.

Definition compatible cfg new older :=
  older <> [] /\ newest_first new older /\
  exists v, forall x, In x (new :: older) ->
    target x = target new /\ strong cfg x v.

Theorem common_tag cfg x xs :
  compatible cfg x xs ->
  (forall y, In y (x :: xs) -> forall t, ~ strong cfg y (VDate t)) ->
  forall y z, In y (x :: xs) -> In z (x :: xs) ->
    exists a b, tag_of (headers (fragment y)) = Some a /\
      tag_of (headers (fragment z)) = Some b /\ strong_cmp a b = true.
Proof.
  intros [_ [_ [[o|t] V]]] D y z Y Z;
    destruct (V _ Y) as [_ A]; destruct (V _ Z) as [_ B].
  - exists (mkEtag false o), (mkEtag false o).
    split; [exact A|]. split; [exact B|].
    cbn [strong_cmp weak opaque andb negb]. apply bytes_eqb_eq. reflexivity.
  - exact (False_rect _ (D _ Y _ A)).
Qed.

(** The domain of the stored union is exactly the set of octets
    received, independent of their physical segmentation. *)
Definition pool xs := flat_map (fun x => pieces (fragment x)) xs.

Theorem union_octet xs i v :
  has_byte (pool xs) i v <->
  exists x, In x xs /\ has_byte (pieces (fragment x)) i v.
Proof.
  split.
  - intros (p & j & P & I & B).
    apply in_flat_map in P as (x & X & Q).
    exists x. split; [exact X|]. exists p,j. auto.
  - intros (x & X & p & j & P & I & B).
    exists p,j. split; [apply in_flat_map; exists x; auto|auto].
Qed.

Definition contiguous ps a data :=
  same_bytes ps [mkPiece a data].

Definition entire ps len :=
  exists data, length data = len /\ contiguous ps 0 data.

Theorem gap_not_complete ps len i :
  i < len -> (forall v, ~ has_byte ps i v) -> ~ entire ps len.
Proof.
  intros L G (d & D & H).
  assert (i < length d) by lia. apply nth_error_Some in H0.
  destruct (nth_error d i) as [v|] eqn:E; [|contradiction].
  apply (G v), H. exists (mkPiece 0 d),i. auto using in_eq.
Qed.

Theorem complete_exact rep xs data :
  Forall (fun x => Forall (true_piece rep) (pieces (fragment x))) xs ->
  length data = length rep -> contiguous (pool xs) 0 data -> data = rep.
Proof.
  intros F L C. rewrite Forall_forall in F.
  apply nth_error_ext. intros i.
  destruct (nth_error data i) as [v|] eqn:E.
  - symmetry. assert (H : has_byte (pool xs) i v).
    { apply C. exists (mkPiece 0 data),i. auto using in_eq. }
    apply union_octet in H as (x & X & B). exact (true_octet _ _ (F _ X) _ _ B).
  - symmetry. apply nth_error_None in E. apply nth_error_None. lia.
Qed.

(** Select client metadata and update the stored copies separately.
    When the newest is 206 and a prior 200 exists, that 200 supplies
    the client base. Every prior cache entry still gets the §3.2 update.
    In the all-206 case, never overlay a part's Content-Range. *)
Fixpoint recent_200 (xs : list sample) : option (list field) :=
  match xs with
  | [] => None
  | x :: rest =>
      if received (fragment x) =? 200 then Some (headers (fragment x))
      else recent_200 rest
  end.

Definition overlay p old new :=
  update_raw old
    (select_fields (fun n => bytes_eqb n s_content_range || skipped p n) new).

Definition base p new older :=
  match recent_200 (new :: older) with
  | Some fs => fs
  | None =>
      match older with
      | [] => headers (fragment new)
      | y :: _ => overlay p (headers (fragment y)) (rfields (response_from new))
      end
  end.

Definition refreshed p new older :=
  map (fun x => refresh p (headers (fragment x)) (rfields (response_from new))) older.

Theorem newest_200 p new older :
  received (fragment new) = 200 -> base p new older = headers (fragment new).
Proof. intros N. unfold base. cbn [recent_200]. rewrite N. reflexivity. Qed.

Theorem prior_200 p new older fs :
  received (fragment new) = 206 -> recent_200 older = Some fs -> base p new older = fs.
Proof. intros N H. unfold base. cbn [recent_200]. rewrite N. cbn. rewrite H. reflexivity. Qed.

Theorem all_206_fields p x y ys n :
  recent_200 (x :: y :: ys) = None ->
  n <> s_content_range -> skipped p n = false ->
  field_values n (rfields (response_from x)) <> [] ->
  field_values n (base p x (y :: ys)) = field_values n (rfields (response_from x)).
Proof.
  intros H N S V. unfold base. rewrite H. unfold overlay.
  assert (B : bytes_eqb n s_content_range = false).
  { apply not_true_iff_false. intros E. apply N, bytes_eqb_eq, E. }
  rewrite update_raw_replaces; rewrite selected, B, S; auto.
Qed.

Theorem all_206_range p x y ys :
  recent_200 (x :: y :: ys) = None ->
  field_values s_content_range (base p x (y :: ys)) =
  field_values s_content_range (headers (fragment y)).
Proof.
  intros H. unfold base. rewrite H. apply update_raw_keeps.
  rewrite selected, (proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Theorem updated_all p new older x :
  In x older ->
  In (refresh p (headers (fragment x)) (rfields (response_from new)))
     (refreshed p new older).
Proof. intros X. apply in_map_iff. exists x. auto. Qed.

(** Processing alternatives. These are internal interpretations of the
    union; a prefix stored as incomplete is not a sendable 200. *)
Inductive disposition :=
| Whole (r : resp)
| Prefix (e : entry)
| Multipart (r : resp)
| Separate (rs : list resp).

Definition preserves_except (except : list bytes) fs r :=
  forall n, ~ In n except -> field_values n (rfields r) = field_values n fs.

Definition one_range fs r p :=
  Holds206 r (placements [p]) /\
  placed (rfields r) (rbody r) = Some (p_first p, p_data p) /\
  preserves_except [s_content_length;s_content_range] fs r.

Inductive process (len : nat) (fs : list field) (ps : list piece) : disposition -> Prop :=
| full_result d :
    length d = len -> contiguous ps 0 d ->
    process len fs ps (Whole (mkResp 200 (complete_fields fs (mkPiece 0 d)) d))
| prefix_result d :
    length d < len -> contiguous ps 0 d ->
    process len fs ps (Prefix (Entry 200 fs [mkPiece 0 d] true))
| multipart_result qs r :
    ~ entire ps len -> qs <> [] -> same_bytes ps qs ->
    Holds206 r (placements qs) -> values s_content_range r = [] ->
    preserves_except [s_content_length;s_content_range;s_content_type] fs r ->
    process len fs ps (Multipart r)
| separate_result qs rs :
    ~ entire ps len -> qs <> [] -> same_bytes ps qs ->
    Forall2 (one_range fs) rs qs ->
    process len fs ps (Separate rs).

Lemma contiguous_size ps d d' :
  contiguous ps 0 d -> contiguous ps 0 d' -> length d = length d'.
Proof.
  intros H H'. assert (E : forall i, i < length d <-> i < length d').
  { intros i. rewrite <- !nth_error_Some.
    assert (V : forall v, nth_error d i = Some v <-> nth_error d' i = Some v).
    { intros v. specialize (H i v). specialize (H' i v).
      rewrite one_piece in H, H'. cbn [p_first p_data] in H, H'.
      rewrite Nat.sub_0_r in H, H'. assert (0 <= i) by lia. tauto. }
    destruct (nth_error d i) as [v|], (nth_error d' i) as [w|]; try (split; congruence).
    - specialize (V v). intuition discriminate.
    - specialize (V w). intuition discriminate. }
  specialize (E (Nat.min (length d) (length d'))). lia.
Qed.

Theorem whole_only len fs ps o :
  process len fs ps o -> entire ps len ->
  exists r, o = Whole r /\ status r = 200 /\ values s_content_length r = [dec len].
Proof.
  intros P H. destruct P as [d L U|d L U| |]; try contradiction.
  - eexists. split; [reflexivity|]. split; [reflexivity|].
    unfold values. cbn [rfields]. rewrite complete_length. cbn [p_data]. rewrite L. reflexivity.
  - destruct H as (d' & E & C). pose proof (contiguous_size _ _ _ U C). lia.
Qed.

Theorem prefix_flag len fs ps e :
  process len fs ps (Prefix e) -> incomplete e = true.
Proof. intros P. inversion P. reflexivity. Qed.

Theorem separate_marked len fs ps rs :
  process len fs ps (Separate rs) -> Forall (fun r => status r = 206) rs.
Proof.
  intros P. inversion P as [| | |qs rs' N Q U F]; subst.
  clear -F. induction F; [constructor|]. constructor; [exact (proj1 (proj1 H))|exact IHF].
Qed.

Record merge ordinary cap cfg p new older len result updates : Prop := Merge {
  admissible_set : Forall (admitted ordinary cap) (new :: older);
  same_validator : compatible cfg new older;
  policy_ok : refresh_ok p (rfields (response_from new));
  update_stored : updates = refreshed p new older;
  client_result : process len (base p new older) (pool (new :: older)) result
}.

(** Completing an earlier incomplete response using a subsequent GET
    honors the client Range and If-Range obligations. *)
Definition fill ordinary cap cfg p new older len r updates :=
  (exists lv multi need gap h ranges,
      RangeAsk lv multi need gap h ranges (request_for new)) /\
  status (response_from new) = 206 /\
  merge ordinary cap cfg p new older len (Whole r) updates.

Theorem filled_content ordinary cap cfg p new older rep r updates :
  fill ordinary cap cfg p new older (length rep) r updates ->
  Forall (fun x => Forall (true_piece rep) (pieces (fragment x))) (new :: older) ->
  status r = 200 /\ rbody r = rep /\ values s_content_length r = [dec (length rep)].
Proof.
  intros [_ [_ [_ _ _ _ P]]] F. inversion P as [d L U| | |]; subst.
  split; [reflexivity|]. split.
  - exact (complete_exact _ _ _ F L U).
  - unfold values. cbn [rfields]. rewrite complete_length. cbn [p_data]. rewrite L. reflexivity.
Qed.
