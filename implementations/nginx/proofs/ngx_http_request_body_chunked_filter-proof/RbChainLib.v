(** * Chains for the request body filters: input chains, building the
    output chain, and splitting [*rb] around the chain callees. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel ngx_http_request_body_filters RbDefs.
Local Open Scope logic.

(** ** Input chains *)

(** An input link: its address, [cl->buf], the byte array [base .. base + |s|)
    whose bytes from offset [i_pos] are unread ([b->last = base + |s|]),
    [b->start], [b->end = base + i_en] and the other fields of the buffer. *)
Record ib : Type := mkib {
  i_link : val; i_buf : val; i_base : val; i_s : list byte; i_pos : Z; i_en : Z;
  i_start : val; i_tag : val; i_temp : val; i_flush : val; i_lb : val;
  i_fp : val; i_fl : val; i_file : val; i_shadow : val; i_mem : val; i_mmap : val;
  i_rec : val; i_infile : val; i_sync : val; i_lic : val; i_ls : val; i_tf : val;
  i_num : val }.

#[export] Instance Inhabitant_ib : Inhabitant ib :=
  mkib nullval nullval nullval [] 0 0 nullval nullval nullval nullval nullval
    nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval
    nullval nullval nullval.
#[export] Instance Inhabitant_cbuf : Inhabitant cbuf := zbuf.

Definition ib_cbuf (x : ib) (p : Z) : cbuf :=
  mkbuf (offset_val p (i_base x)) (offset_val (Zlength (i_s x)) (i_base x)) (i_fp x) (i_fl x) (i_start x) (offset_val (i_en x) (i_base x)) (i_tag x) (i_file x) (i_shadow x) (i_temp x) (i_mem x) (i_mmap x) (i_rec x) (i_infile x) (i_flush x) (i_sync x) (i_lb x) (i_lic x) (i_ls x) (i_tf x) (i_num x).

Definition ib_ok (x : ib) : Prop :=
  isptr (i_base x) /\ 0 <= i_pos x <= Zlength (i_s x) /\ Zlength (i_s x) <= i_en x /\
  Zlength (i_s x) <= Int64.max_signed.

Definition inext' (l : list ib) (t : val) : val :=
  match l with [] => t | x :: _ => i_link x end.

Definition inext (l : list ib) : val := inext' l nullval.

(** The links of a chain segment ending in [t]; read-only. *)
Fixpoint ilseg (sh : share) (l : list ib) (t : val) : mpred :=
  match l with
  | [] => emp
  | x :: l' => data_at sh tchain (i_buf x, inext' l' t) (i_link x) * ilseg sh l' t
  end.

(** The buffers, each with its current [pos]. *)
Fixpoint ibufs (l : list (ib * Z)) : mpred :=
  match l with
  | [] => emp
  | (x, p) :: l' => data_at Tsh tbuf (buf_val (ib_cbuf x p)) (i_buf x) * ibufs l'
  end.

Definition ipos0 (l : list ib) : list (ib * Z) := map (fun x => (x, i_pos x)) l.

Definition imem (l : list ib) : list (val * list byte) := map (fun x => (i_base x, i_s x)) l.

Lemma ilseg_app sh l1 l2 t :
  ilseg sh (l1 ++ l2) t = ilseg sh l1 (inext' l2 t) * ilseg sh l2 t.
Proof.
  induction l1 as [|x l1 IH]; simpl.
  - rewrite emp_sepcon. reflexivity.
  - rewrite IH, sepcon_assoc. f_equal. f_equal. destruct l1; reflexivity.
Qed.

Lemma ibufs_app l1 l2 : ibufs (l1 ++ l2) = ibufs l1 * ibufs l2.
Proof.
  induction l1 as [|[x p] l1 IH]; simpl.
  - rewrite emp_sepcon. reflexivity.
  - rewrite IH, sepcon_assoc. reflexivity.
Qed.

Lemma ilseg_local_facts sh l t :
  readable_share sh -> ilseg sh l t |-- !! (is_pointer_or_null (inext' l t) \/ l = []).
Proof.
  intros. destruct l as [|x l]; simpl; entailer!.
Qed.

(** ** Building the output chain *)

Lemma oseg_app1 (O : list olink) (x : olink) pa ll :
  oseg O pa ll *
  (data_at Tsh (tptr tchain) (o_link x) ll *
   field_at Tsh tchain (DOT _buf) (o_bufp x) (o_link x) *
   data_at Tsh tbuf (buf_val (o_buf x)) (o_bufp x))
  |-- oseg (O ++ [x]) pa (field_address tchain (DOT _next) (o_link x)).
Proof.
  revert pa. induction O as [|y O IH]; intros pa; simpl.
  - Intros. subst. entailer!.
  - specialize (IH (field_address tchain (DOT _next) (o_link y))).
    sep_apply IH. cancel.
Qed.

Lemma oseg_close (O : list olink) pa ll :
  oseg O pa ll * data_at Tsh (tptr tchain) nullval ll
  |-- data_at Tsh (tptr tchain) (onext O) pa * ochain O (onext O).
Proof.
  revert pa. induction O as [|x O IH]; intros pa; simpl.
  - Intros. subst. entailer!.
  - specialize (IH (field_address tchain (DOT _next) (o_link x))).
    sep_apply IH. Intros. entailer!.
    unfold_data_at (data_at Tsh tchain _ (o_link x)).
    rewrite (field_at_data_at Tsh tchain (DOT _next)). cancel.
Qed.

(** A link from ngx_chain_get_free_buf, split for [oseg_app1]. *)
Lemma chain_split bp nx tl :
  data_at Tsh tchain (bp, nx) tl =
  field_at Tsh tchain (DOT _buf) bp tl *
  data_at Tsh (tptr tchain) nx (field_address tchain (DOT _next) tl).
Proof.
  unfold_data_at (data_at Tsh tchain _ tl).
  rewrite (field_at_data_at Tsh tchain (DOT _next)). reflexivity.
Qed.

(** ** [*rb] around the chain callees *)

(** The fields of [*rb] other than [free] and [busy]. *)
Definition rb_others (rest recv : Z) (ch : val) (p : val) : mpred :=
  field_at Tsh trb (DOT _rest) (vl rest) p *
  field_at Tsh trb (DOT _received) (vl recv) p *
  field_at Tsh trb (DOT _chunked) ch p.

Lemma rb_split rest recv f bz ch (p : val) :
  data_at Tsh trb (vl rest, (vl recv, (f, (bz, ch)))) p =
  data_at Tsh (tptr tchain) f (field_address trb (DOT _free) p) *
  data_at Tsh (tptr tchain) bz (field_address trb (DOT _busy) p) *
  rb_others rest recv ch p.
Proof.
  unfold rb_others.
  unfold_data_at (data_at Tsh trb _ p).
  rewrite (field_at_data_at Tsh trb (DOT _free)).
  rewrite (field_at_data_at Tsh trb (DOT _busy)).
  apply pred_ext; cancel.
Qed.

(** ** Focusing on link [j] of an input chain *)

Lemma sub_cons {A} {d : Inhabitant A} (L : list A) j : 0 <= j < Zlength L ->
  sublist j (Zlength L) L = Znth j L :: sublist (j + 1) (Zlength L) L.
Proof.
  intros. rewrite (sublist_split j (j + 1)) by lia. rewrite sublist_len_1 by lia. reflexivity.
Qed.

Lemma ilseg_focus sh L j : 0 <= j < Zlength L ->
  ilseg sh L nullval =
  ilseg sh (sublist 0 j L) (i_link (Znth j L)) *
  data_at sh tchain (i_buf (Znth j L), inext (sublist (j + 1) (Zlength L) L)) (i_link (Znth j L)) *
  ilseg sh (sublist (j + 1) (Zlength L) L) nullval.
Proof.
  intros. rewrite <- (sublist_same 0 (Zlength L) L) at 1 by auto.
  rewrite (sublist_split 0 j (Zlength L)) by lia. rewrite ilseg_app.
  rewrite sub_cons by lia. cbn [ilseg inext']. unfold inext. rewrite sepcon_assoc. reflexivity.
Qed.

Lemma ilseg_end (L : list ib) : inext (sublist (Zlength L) (Zlength L) L) = nullval.
Proof. rewrite sublist_nil. reflexivity. Qed.

Lemma ilseg_valid sh L j : readable_share sh -> 0 <= j <= Zlength L ->
  ilseg sh L nullval |-- valid_pointer (inext (sublist j (Zlength L) L)).
Proof.
  intros. destruct (Z.eq_dec j (Zlength L)) as [->|Hj].
  - rewrite ilseg_end. apply valid_pointer_null.
  - rewrite (ilseg_focus sh L j) by lia. rewrite (sub_cons L j) by lia.
    unfold inext; cbn [inext']. auto with valid_pointer.
Qed.

Lemma combine_snoc {A B} (l1 : list A) (m1 : list B) a b : length l1 = length m1 ->
  combine (l1 ++ [a]) (m1 ++ [b]) = combine l1 m1 ++ [(a, b)].
Proof.
  revert m1; induction l1 as [|x l1 IH]; intros [|y m1] E; simpl in *; try discriminate; auto.
  rewrite IH by lia. reflexivity.
Qed.

Lemma ibufs_focus L (Q : list Z) j : 0 <= j < Zlength L ->
  ibufs (combine (sublist 0 j L) (sublist 0 j Q) ++ ipos0 (sublist j (Zlength L) L)) =
  ibufs (combine (sublist 0 j L) (sublist 0 j Q)) *
  data_at Tsh tbuf (buf_val (ib_cbuf (Znth j L) (i_pos (Znth j L)))) (i_buf (Znth j L)) *
  ibufs (ipos0 (sublist (j + 1) (Zlength L) L)).
Proof.
  intros. rewrite ibufs_app, sub_cons by lia. cbn [ipos0 map ibufs]. rewrite sepcon_assoc. reflexivity.
Qed.

Lemma ibufs_step L (Q : list Z) j : 0 <= j < Zlength L -> j < Zlength Q ->
  ibufs (combine (sublist 0 (j + 1) L) (sublist 0 (j + 1) Q) ++ ipos0 (sublist (j + 1) (Zlength L) L)) =
  ibufs (combine (sublist 0 j L) (sublist 0 j Q)) *
  data_at Tsh tbuf (buf_val (ib_cbuf (Znth j L) (Znth j Q))) (i_buf (Znth j L)) *
  ibufs (ipos0 (sublist (j + 1) (Zlength L) L)).
Proof.
  intros. rewrite ibufs_app.
  rewrite (sublist_split 0 j (j + 1) L), (sublist_split 0 j (j + 1) Q) by lia.
  rewrite !sublist_len_1 by lia. rewrite combine_snoc.
  2:{ rewrite <- !ZtoNat_Zlength, !Zlength_sublist by lia. reflexivity. }
  rewrite ibufs_app. cbn [ibufs]. rewrite sepcon_emp. reflexivity.
Qed.

Lemma ilseg_ptr sh l : readable_share sh -> ilseg sh l nullval |-- !! is_pointer_or_null (inext l).
Proof.
  intros. destruct l as [|x l]; unfold inext; simpl; entailer!.
Qed.

Lemma ochain_ptr l p : ochain l p |-- !! is_pointer_or_null p.
Proof.
  destruct l as [|x l]; simpl; entailer!.
Qed.
