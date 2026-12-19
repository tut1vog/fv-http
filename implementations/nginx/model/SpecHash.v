(** * ngx_hash_key / ngx_hash_key_lc / ngx_hash_strlow: specification

    Independent of C, CompCert and VST.  Bytes are their unsigned values.

    C (nginx-1.30.6, src/core/ngx_hash.c, src/core/ngx_hash.h):
      #define ngx_hash(key, c)  ((ngx_uint_t) key * 31 + c)
      ngx_uint_t ngx_hash_key(u_char *data, size_t len);
      ngx_uint_t ngx_hash_key_lc(u_char *data, size_t len);     -- of tolower(data)
      ngx_uint_t ngx_hash_strlow(u_char *dst, u_char *src, size_t n);
                                  -- dst := tolower(src), returns its key

    [hash] is the polynomial hash over unbounded integers; the C value is
    [hash s mod 2^64] ([ngx_uint_t] arithmetic wraps). *)

From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require Import SpecHost.
Import ListNotations.
Open Scope Z_scope.

Definition hstep (k c : Z) : Z := k * 31 + c.

Definition hash (s : list Z) : Z := fold_left hstep s 0.

(** The value nginx computes. *)
Definition ngx_hash_val (s : list Z) : Z := hash s mod 2 ^ 64.

Definition lower (s : list Z) : list Z := map tolower s.

Lemma hash_snoc s c : hash (s ++ [c]) = hstep (hash s) c.
Proof. unfold hash. rewrite fold_left_app. reflexivity. Qed.

Lemma tolower_idem c : tolower (tolower c) = tolower c.
Proof.
  unfold tolower, is_upper.
  destruct (Z.leb_spec 65 c), (Z.leb_spec c 90); simpl;
  destruct (Z.leb_spec 65 (c + 32)), (Z.leb_spec (c + 32) 90); simpl;
  try destruct (Z.leb_spec 65 c); try destruct (Z.leb_spec c 90); simpl; lia.
Qed.

(** The key of a lowercased name is its lowercase key: the key computed
    by [ngx_hash_strlow] (or inline while lowercasing a header name) and
    the key [ngx_hash_key_lc] stored in the table agree. *)
Lemma lower_idem s : lower (lower s) = lower s.
Proof.
  unfold lower. rewrite map_map. apply map_ext. apply tolower_idem.
Qed.

Lemma hash_lc_of_lower s : hash (lower (lower s)) = hash (lower s).
Proof. rewrite lower_idem. reflexivity. Qed.

(** Case-insensitive names have the same lowercase key. *)
Lemma hash_lc_case_insensitive s t : lower s = lower t -> hash (lower s) = hash (lower t).
Proof. intros ->. reflexivity. Qed.

(** The hash is weak: equal keys do not mean equal names, so lookups
    must compare the names ([ngx_hash_find] does). *)
Example hash_collision : ngx_hash_val [97; 126] = ngx_hash_val [98; 95].  (* "a~", "b_" *)
Proof. reflexivity. Qed.

Example hash_ex : ngx_hash_val [104; 111; 115; 116] = 3208616.            (* "host" *)
Proof. reflexivity. Qed.

(** ** ngx_hash_find: lookup model

    A table has [size] buckets; a bucket is NULL ([None]) or a list of
    (name, value) entries.  [ngx_hash_find hash key name len] looks in bucket
    [key mod size] and returns the value of the first entry whose name is
    [name], else NULL. *)

Section Find.
Variable A : Type.

Fixpoint find_bucket (es : list (list Z * A)) (s : list Z) : option A :=
  match es with
  | [] => None
  | (n, v) :: r => if list_eq_dec Z.eq_dec n s then Some v else find_bucket r s
  end.

Definition table := list (option (list (list Z * A))).

Definition bucket_of (b : option (list (list Z * A))) : list (list Z * A) :=
  match b with Some es => es | None => [] end.

Definition hash_find (t : table) (key : Z) (s : list Z) : option A :=
  match nth_error t (Z.to_nat (key mod Z.of_nat (length t))) with
  | Some (Some es) => find_bucket es s
  | _ => None
  end.

Definition entries (t : table) : list (list Z * A) := concat (map bucket_of t).

(** What [ngx_hash_init] builds: every entry sits in bucket
    [ngx_hash_val name mod size], and names are distinct. *)
Definition well_formed (t : table) : Prop :=
  (forall i es n v, nth_error t i = Some (Some es) -> In (n, v) es ->
     Z.of_nat i = ngx_hash_val n mod Z.of_nat (length t)) /\
  NoDup (map fst (entries t)).

Lemma find_bucket_In es s v : find_bucket es s = Some v -> In (s, v) es.
Proof.
  induction es as [|[n w] r IH]; simpl; [discriminate|].
  destruct (list_eq_dec Z.eq_dec n s) as [<-|]; [injection 1 as <-; auto|auto].
Qed.

Lemma find_bucket_unique es s v :
  NoDup (map fst es) -> In (s, v) es -> find_bucket es s = Some v.
Proof.
  induction es as [|[n w] r IH]; simpl; [contradiction|].
  intros ND [E|Hin]; inversion ND as [|? ? Hn ND']; subst.
  - injection E as -> ->. destruct (list_eq_dec Z.eq_dec s s); [auto|contradiction].
  - destruct (list_eq_dec Z.eq_dec n s) as [->|]; [|auto].
    exfalso. apply Hn. apply (in_map fst) in Hin. auto.
Qed.

Lemma entries_In t i es e :
  nth_error t i = Some (Some es) -> In e es -> In e (entries t).
Proof.
  intros Hn He. unfold entries. apply in_concat. exists es. split; auto.
  apply in_map_iff. exists (Some es). split; auto. eapply nth_error_In; eauto.
Qed.

Lemma In_entries t e :
  In e (entries t) -> exists i es, nth_error t i = Some (Some es) /\ In e es.
Proof.
  unfold entries. rewrite in_concat. intros (l & Hl & He).
  apply in_map_iff in Hl as ([es|] & <- & Hb); [|contradiction].
  apply In_nth_error in Hb as (i & Hi). eauto.
Qed.

Lemma NoDup_bucket t i es :
  nth_error t i = Some (Some es) -> NoDup (map fst (entries t)) -> NoDup (map fst es).
Proof.
  revert i. unfold entries. induction t as [|b t IH]; intros [|i] Hn ND; try discriminate.
  - injection Hn as ->. simpl in ND. rewrite map_app in ND. eapply NoDup_app_remove_r; eauto.
  - simpl in ND. rewrite map_app in ND. eapply IH; eauto. eapply NoDup_app_remove_l; eauto.
Qed.

(** Lookup with the right key finds exactly the stored entries. *)
Theorem hash_find_correct t s v :
  t <> [] -> well_formed t ->
  (hash_find t (ngx_hash_val s) s = Some v <-> In (s, v) (entries t)).
Proof.
  intros Hne (Hb & ND). unfold hash_find. split.
  - destruct (nth_error t _) as [[es|]|] eqn:Hn; try discriminate.
    intro F. apply find_bucket_In in F. eapply entries_In; eauto.
  - intro Hin. destruct (In_entries _ _ Hin) as (i & es & Hn & He).
    pose proof (Hb _ _ _ _ Hn He) as Hi.
    replace (Z.to_nat (ngx_hash_val s mod Z.of_nat (length t))) with i by lia.
    rewrite Hn. apply find_bucket_unique; auto. eapply NoDup_bucket; eauto.
Qed.

Corollary hash_find_absent t s :
  t <> [] -> well_formed t -> (forall v, ~ In (s, v) (entries t)) ->
  hash_find t (ngx_hash_val s) s = None.
Proof.
  intros Hne Hw Hn. destruct (hash_find t (ngx_hash_val s) s) as [v|] eqn:E; auto.
  exfalso. apply (Hn v). apply (hash_find_correct t s v Hne Hw). auto.
Qed.

End Find.
