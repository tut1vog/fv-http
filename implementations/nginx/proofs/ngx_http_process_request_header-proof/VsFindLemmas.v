(** * Lemmas for ngx_http_find_virtual_server and ngx_http_set_virtual_server *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHash VerifLib ngx_http_vserver VsHash VsHashLemmas VsDefs.

Lemma comb_m_vals C key s :
  comb_ok C -> comb_m C key s = nullval \/ In (comb_m C key s) (comb_vals C).
Proof.
  intros (_ & _ & _ & TT). destruct C as [e ho to]. unfold comb_m, comb_vals; simpl in *.
  destruct (Val.eq (exact_m e key s) nullval) as [E|E].
  - destruct (Zlength s =? 0); auto.
    destruct (Val.eq (match ho with Some t => wc_head_m t s | None => nullval end) nullval) as [E2|E2].
    + destruct to as [t|]; auto. destruct (wc_tail_m_vals t s TT) as [Z|I]; auto.
      right. apply in_app; right. apply in_app; right. auto.
    + destruct ho as [t|]; [|contradiction]. destruct (wc_head_m_vals t s) as [Z|I]; auto.
      right. apply in_app; right. apply in_app; left. auto.
  - right. destruct e as [sz|bp tbl]; simpl in *; [contradiction|].
    destruct (tbl_vals_find tbl key s) as [Z|I]; [contradiction|]. apply in_app; left; auto.
Qed.

Lemma comb_m_vp sh C h key s :
  comb_ok C -> comb_m C key s <> nullval ->
  comb_rep sh C h |-- valid_pointer (comb_m C key s).
Proof.
  intros OK. pose proof OK as (_ & _ & _ & TT). destruct C as [e ho to].
  unfold comb_rep, comb_m; simpl in *.
  destruct (Val.eq (exact_m e key s) nullval) as [E|E].
  - destruct (Zlength s =? 0); [intro N; contradiction|].
    destruct (Val.eq (match ho with Some t => wc_head_m t s | None => nullval end) nullval) as [E2|E2].
    + destruct to as [t|]; [|intro N; contradiction]. intro N.
      destruct (wc_tail_m_vals t s TT) as [Z|I]; [contradiction|].
      simpl wt_opt_rep. apply sepcon_valid_pointer2. apply wt_rep_vp; auto.
    + destruct ho as [t|]; [|contradiction]. intro N.
      destruct (wc_head_m_vals t s) as [Z|I]; [contradiction|].
      simpl wt_opt_rep. apply sepcon_valid_pointer1. apply sepcon_valid_pointer2.
      apply wt_rep_vp; auto.
  - intro N. destruct e as [sz|bp tbl]; simpl in *; [contradiction|].
    do 4 apply sepcon_valid_pointer1.
    apply sepcon_valid_pointer2. apply find_val_vp; auto.
Qed.

Lemma ehash_rep_vp sh e q : readable_share sh -> ehash_rep sh e q |-- valid_pointer q.
Proof.
  intros SH. destruct e; simpl.
  - apply data_at_valid_ptr; [apply readable_nonidentity; auto|simpl; lia].
  - do 2 apply sepcon_valid_pointer1.
    apply data_at_valid_ptr; [apply readable_nonidentity; auto|simpl; lia].
Qed.

Lemma vn_names_addr vn :
  field_compatible tvn (DOT _nregex) vn ->
  field_address tcomb (DOT _hash) (field_address tvn (DOT _names) vn) = vn.
Proof.
  intros FC. pose proof FC as (P & _).
  assert (F1 : field_compatible tvn (DOT _names) vn).
  { destruct FC as (A & B & C & D & E). repeat split; auto. simpl. left. auto. }
  pose proof (field_compatible_nested_field _ _ _ F1) as F0. simpl in F0.
  rewrite (field_compatible_field_address _ _ _ F1). simpl.
  assert (F2 : field_compatible tcomb (DOT _hash) (offset_val 0 vn)).
  { destruct F0 as (A & B & C & D & E). repeat split; auto; simpl; auto; left; auto. }
  rewrite (field_compatible_field_address _ _ _ F2). simpl.
  destruct vn; try contradiction. simpl. rewrite !Ptrofs.add_zero. auto.
Qed.

Lemma iter_sepcon_split3 {A} {d : Inhabitant A} (f : A -> mpred) (l : list A) i :
  0 <= i < Zlength l ->
  iter_sepcon f l =
  (iter_sepcon f (sublist 0 i l) * f (Znth i l) * iter_sepcon f (sublist (i + 1) (Zlength l) l))%logic.
Proof.
  intros H. rewrite <- (sublist_same 0 (Zlength l) l) at 1 by auto.
  rewrite (sublist_split 0 i (Zlength l)) by lia.
  rewrite (sublist_split i (i + 1) (Zlength l)) by lia.
  rewrite !iter_sepcon_app. rewrite sublist_len_1 by lia. simpl.
  rewrite sepcon_emp, sepcon_assoc. auto.
Qed.

Lemma decl_evs_snoc isnull sns s i :
  0 <= i < Zlength sns ->
  decl_evs isnull (sublist 0 (i + 1) sns) s =
  decl_evs isnull (sublist 0 i sns) s ++ decl_evs isnull [Znth i sns] s.
Proof.
  intros. unfold decl_evs. rewrite (sublist_split 0 i (i + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite map_app. auto.
Qed.

Lemma tre_split sh rx len nd re :
  data_at sh tre (rx, (len, nd)) re =
  (field_at sh tre (DOT _regex) rx re *
   data_at sh tstr (len, nd) (field_address tre (DOT _name) re))%logic.
Proof.
  unfold_data_at (data_at _ _ _ _). rewrite (field_at_data_at sh tre (DOT _name)). reflexivity.
Qed.
