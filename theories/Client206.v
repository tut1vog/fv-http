(** * A client's handling of 206 and the empty Host (RFC 9110 §15.3.7;
      RFC 9112 §3.2)

    - [host_value]: with no authority in the target URI, Host is empty.
    - [client_part]: a client reads the range of each part from that
      part's own Content-Range ([client_part_roundtrip]).
    - [combine]: two pieces of one representation with the same strong
      validator that overlap or touch combine into one piece of it
      ([combine_true]).
    - [combined_kind]: the whole representation is a 200 with its length;
      a prefix is an incomplete 200; otherwise a 206 (§15.3.7.3).
    - [combined_fields]: the source of the combined response's fields
      (§15.3.7.3). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Cache CacheMore Origin.
Import ListNotations.

(** ** Empty Host (RFC 9112 §3.2) *)

Definition host_value (authority : option bytes) : bytes :=
  match authority with Some a => a | None => [] end.

Definition host_field (authority : option bytes) : field := (s_host, host_value authority).

Theorem host_empty_without_authority : snd (host_field None) = [].
Proof. reflexivity. Qed.

Lemma field_values_host1 a : field_values s_host [host_field a] = [host_value a].
Proof.
  unfold field_values, host_field. cbn [filter fst map snd].
  replace (bytes_eqb (lower s_host) s_host) with true by (vm_compute; reflexivity). reflexivity.
Qed.

(** ** Reading the parts of a 206 (§15.3.7, §15.3.7.2) *)

Definition client_part (fs : list field) : option crange :=
  match field_values s_content_range fs with
  | [v] => parse_content_range v
  | _ => None
  end.

Theorem client_part_roundtrip ctype len a z :
  a <= z < len -> client_part (part_fields ctype len (a, z)) = Some (CRSat a z len).
Proof.
  intros H. unfold client_part. rewrite part_has_content_range. cbn [fst snd].
  apply content_range_roundtrip. exact H.
Qed.

(** ** Combining partial responses (§15.3.7.3) *)

Lemma firstn_add {A} a b (l : list A) : firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  revert l. induction a as [|a IH]; intros l; [reflexivity|].
  destruct l as [|x l]; [destruct b; reflexivity|]. simpl. f_equal. apply IH.
Qed.

Definition combine (p1 p2 : piece) : piece :=
  mkPiece (p_first p1) (p_data p1 ++ skipn (p_first p1 + length (p_data p1) - p_first p2) (p_data p2)).

Definition combinable (e1 e2 : option etag) (p1 p2 : piece) : bool :=
  match e1, e2 with
  | Some a, Some b => strong_cmp a b
  | _, _ => false
  end && (p_first p1 <=? p_first p2) && (p_first p2 <=? p_first p1 + length (p_data p1)).

Theorem combine_true rep e1 e2 p1 p2 :
  true_piece rep p1 -> true_piece rep p2 -> combinable e1 e2 p1 p2 = true ->
  true_piece rep (combine p1 p2).
Proof.
  unfold true_piece, combine, combinable. cbn [p_first p_data]. intros H1 H2 Hc.
  repeat rewrite andb_true_iff in Hc. destruct Hc as [[_ Ha] Hb]. apply Nat.leb_le in Ha, Hb.
  destruct p1 as [f1 d1], p2 as [f2 d2]. cbn [p_first p_data] in *.
  set (L1 := length d1) in *. set (L2 := length d2) in *.
  set (k := f1 + L1 - f2).
  assert (E2 : skipn k d2 = firstn (L2 - k) (skipn (f1 + L1) rep)).
  { rewrite H2, skipn_firstn_comm, skipn_skipn. fold L2. f_equal. f_equal. unfold k. lia. }
  rewrite length_app, length_skipn. fold L1 L2 k.
  rewrite E2, firstn_add. rewrite <- H1. f_equal. rewrite skipn_skipn. do 2 f_equal. lia.
Qed.

Inductive ckind := KComplete | KIncomplete200 | K206.

Definition combined_kind (len : nat) (p : piece) : ckind :=
  if p_first p =? 0 then (if length (p_data p) =? len then KComplete else KIncomplete200) else K206.

Theorem combined_complete len p :
  p_first p = 0 -> length (p_data p) = len -> combined_kind len p = KComplete.
Proof. intros H1 H2. unfold combined_kind. rewrite H1, H2, !Nat.eqb_refl. reflexivity. Qed.

(** As a complete 200 the combined response carries its own length. *)
Definition complete_fields (stored : list field) (p : piece) : list field :=
  filter (not_named s_content_range) (filter (not_named s_content_length) stored) ++
  [(s_content_length, dec (length (p_data p)))].

Theorem complete_length stored p :
  field_values s_content_length (complete_fields stored p) = [dec (length (p_data p))].
Proof.
  unfold complete_fields. rewrite Cache.field_values_app.
  assert (field_values s_content_length (filter (not_named s_content_range) (filter (not_named s_content_length) stored)) = []).
  { generalize stored. intros l. unfold field_values. induction l as [|[k v] l IH]; [reflexivity|].
    unfold not_named in *. cbn [filter fst].
    destruct (bytes_eqb (lower k) s_content_length) eqn:E; cbn [negb filter fst]; [exact IH|].
    destruct (bytes_eqb (lower k) s_content_range); cbn [negb filter fst]; [exact IH|]. rewrite E. exact IH. }
  rewrite H. unfold field_values. cbn [filter fst map snd app].
  replace (bytes_eqb (lower s_content_length) s_content_length) with true by (vm_compute; reflexivity). reflexivity.
Qed.

(** §15.3.7.3: where the combined response's fields come from.  A newer
    incomplete 200 gives its own fields; a newer 206 with a stored 200
    gives the most recent stored 200's fields ([last200]); otherwise the
    most recent stored 206's fields ([stored]), with each field of the
    newer response but Content-Range replacing all of its instances.  The
    newer 206's Content-Length and hop-by-hop fields describe that message
    only and are not taken (§3.2 of RFC 9111, [update_fields]). *)
Definition combined_fields (newer_status : nat) (last200 : option (list field))
  (stored newer : list field) : list field :=
  if newer_status =? 200 then newer
  else match last200 with
       | Some fs => fs
       | None => update_fields stored (filter (not_named s_content_range) newer)
       end.

Theorem combined_from_200 last200 stored newer :
  combined_fields 200 last200 stored newer = newer.
Proof. reflexivity. Qed.

Theorem combined_from_stored_200 fs stored newer :
  combined_fields 206 (Some fs) stored newer = fs.
Proof. reflexivity. Qed.

Theorem combined_fields_newer stored newer n :
  bytes_eqb n s_content_range = false -> hop (conn_options (filter (not_named s_content_range) newer)) n = false ->
  field_values n newer <> [] ->
  field_values n (combined_fields 206 None stored newer) = field_values n newer.
Proof.
  intros Hn Hh Hne.
  assert (E : field_values n (filter (not_named s_content_range) newer) = field_values n newer).
  { clear Hne Hh. unfold field_values. induction newer as [|[k v] l IH]; [reflexivity|].
    unfold not_named. cbn [filter fst].
    destruct (bytes_eqb (lower k) s_content_range) eqn:E1; cbn [negb filter fst map].
    - destruct (bytes_eqb (lower k) n) eqn:E2; [|exact IH].
      apply bytes_eqb_eq in E1, E2. rewrite E1 in E2. subst. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in Hn. discriminate.
    - destruct (bytes_eqb (lower k) n); cbn [map]; [f_equal|]; exact IH. }
  unfold combined_fields. cbn [Nat.eqb]. rewrite update_replaces by (rewrite ?E; assumption). exact E.
Qed.

(** The newer 206's own Content-Length never replaces the stored one. *)
Theorem combined_keeps_length stored newer :
  field_values s_content_length (combined_fields 206 None stored newer) = field_values s_content_length stored.
Proof. apply update_keeps_length. Qed.
