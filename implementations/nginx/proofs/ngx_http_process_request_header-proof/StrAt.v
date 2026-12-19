(** * The bytes of an [ngx_str_t] whose [data] may be NULL when [len] is 0

    nginx keeps an empty string as [{0, NULL}] (a zeroed [ngx_str_t], such
    as [r->headers_in.server] of a request that has no Host yet).  A
    function that reads [data[0 .. len)] and nothing else at [len = 0] can
    take such a string.  [str_at sh s p]: [p] is NULL and [s] is empty, or
    [p] points to the [|s|] bytes of [s].  For a non-NULL [p] it is the
    usual [data_at] of the byte array. *)

Require Import VST.floyd.proofauto.
From NginxFV Require VerifLib.

Definition str_at {cs : compspecs} (sh : share) (s : list byte) (p : val) : mpred :=
  if Val.eq p nullval then !! (s = []) && emp
  else data_at sh (tarray tuchar (Zlength s)) (map Vubyte s) p.

Section StrAt.
Context {cs : compspecs}.

Lemma str_at_ptr sh s p :
  p <> nullval -> str_at sh s p = data_at sh (tarray tuchar (Zlength s)) (map Vubyte s) p.
Proof. intro N. unfold str_at. destruct (Val.eq p nullval); [contradiction|reflexivity]. Qed.

Lemma str_at_null sh s : str_at sh s nullval = (!! (s = []) && emp)%logic.
Proof. unfold str_at. destruct (Val.eq nullval nullval); [reflexivity|contradiction]. Qed.

(** A non-empty string has a non-NULL [data]. *)
Lemma str_at_nonempty sh s p :
  s <> [] -> str_at sh s p = data_at sh (tarray tuchar (Zlength s)) (map Vubyte s) p.
Proof.
  intro NE. unfold str_at. destruct (Val.eq p nullval) as [E|E]; [|reflexivity].
  subst p. apply pred_ext.
  - Intros. contradiction.
  - entailer!. destruct H as [H _]. contradiction.
Qed.

Lemma data_at_str_at sh s p :
  data_at sh (tarray tuchar (Zlength s)) (map Vubyte s) p |-- str_at sh s p.
Proof.
  unfold str_at. destruct (Val.eq p nullval) as [E|E]; [|apply derives_refl].
  subst p. entailer!. destruct H as [H _]. contradiction.
Qed.

Lemma str_at_local_facts sh s p :
  str_at sh s p |-- !! (is_pointer_or_null p /\ (p = nullval -> s = [])).
Proof.
  unfold str_at. destruct (Val.eq p nullval) as [E|E].
  - subst p. Intros. subst s. apply prop_right. split; [|auto]. unfold nullval; simpl; auto.
  - entailer!; try (split; [auto|]); try (intro F; contradiction).
Qed.

(** The empty string at NULL or at any pointer. *)
Lemma str_at_nil sh p : is_pointer_or_null p -> str_at sh [] p = emp.
Proof.
  intro P. unfold str_at. destruct (Val.eq p nullval) as [E|E].
  - apply pred_ext; [Intros; apply derives_refl | entailer!].
  - rewrite Zlength_nil. apply data_at_zero_array_eq; auto.
    destruct p; try contradiction; simpl; auto. simpl in P. subst. contradiction.
Qed.

(** The length fits [size_t] (as [VerifLib.array_len_fits]). *)
Lemma str_at_len sh s p : str_at sh s p |-- !! (Zlength s <= Int64.max_unsigned).
Proof.
  unfold str_at. destruct (Val.eq p nullval) as [E|E].
  - Intros. subst s. apply prop_right. rewrite Zlength_nil. rep_lia.
  - assert_PROP (field_compatible (tarray tuchar (Zlength s)) [] p) as FC by entailer!.
    apply prop_right. exact (VerifLib.array_len_fits _ _ FC).
Qed.

End StrAt.

#[export] Hint Resolve str_at_local_facts : saturate_local.
