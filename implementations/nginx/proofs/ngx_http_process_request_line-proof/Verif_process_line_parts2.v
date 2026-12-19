(** * ngx_http_process_request_line: more helpers (kept apart so that the
    files built on [Verif_process_line_parts] need not be rebuilt) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts.

(** [p == NULL] for a pointer [p] at offset [i] in the buffer. *)
Ltac cts_test' S i :=
  match goal with |- ?L |-- denote_tc_test_eq ?a _ =>
    let W := fresh "W" in
    assert (W : cts_at S |-- weak_valid_pointer (offset_val i (x_st S))) by (apply cts_weak; lia);
    change (denote_tc_test_eq a (Vlong Int64.zero)) with
      (!! (Int64.zero = Int64.zero) && weak_valid_pointer a);
    apply andp_right; [apply prop_right; reflexivity|];
    match goal with E : x_st S = _ |- _ => rewrite E in W end; simpl offset_val in W;
    repeat (first [apply sepcon_weak_valid_pointer2; exact W | apply sepcon_weak_valid_pointer1])
  end.

Lemma sub_pp_uchar b o a c : 0 <= c <= a -> a - c <= Ptrofs.max_signed ->
  force_val (sem_sub_pp tuchar (Vptr b (Ptrofs.add o (Ptrofs.repr a)))
                               (Vptr b (Ptrofs.add o (Ptrofs.repr c)))) = vl (a - c).
Proof.
  intros H1 H2. unfold sem_sub_pp. simpl. rewrite if_true by auto.
  assert (E : Ptrofs.sub (Ptrofs.add o (Ptrofs.repr a)) (Ptrofs.add o (Ptrofs.repr c)) =
              Ptrofs.repr (a - c)).
  { rewrite <- (Ptrofs.repr_unsigned o). rewrite !ptrofs_add_repr, ptrofs_sub_repr. f_equal. lia. }
  rewrite E. change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.divs_one by (cbv; congruence).
  simpl. unfold Vptrofs. simpl. rewrite ptrofs_to_int64_repr by reflexivity. reflexivity.
Qed.

(** Fold the request back before a call, after the rewrites [rws]. *)
Ltac fold_req F S rws :=
  let RF := fresh "RF" in
  assert (RF := derives_refl (REQ F S)); unfold REQ at 1, REQL at 1 in RF;
  simpl fold_right_sepcon in RF; rws RF; sep_apply RF; clear RF.

Lemma sub_pp_off b a c : isptr b -> 0 <= c <= a -> a - c <= Ptrofs.max_signed ->
  force_val (sem_sub_pp tuchar (offset_val a b) (offset_val c b)) = vl (a - c).
Proof. intros Hb. destruct b; try contradiction. apply sub_pp_uchar. Qed.

Lemma sameblock_off b a c : isptr b -> is_true (sameblock (offset_val a b) (offset_val c b)).
Proof.
  intros Hb. destruct b; try contradiction. unfold sameblock. simpl.
  destruct (peq b b); [reflexivity | contradiction].
Qed.

Transparent denote_tc_test_eq.
Lemma tc_test_null a : isptr a -> weak_valid_pointer a |-- denote_tc_test_eq a (Vlong Int64.zero).
Proof.
  intros Ha. destruct a; try contradiction. unfold denote_tc_test_eq. simpl.
  apply andp_right; [apply prop_right; auto | auto].
Qed.
Opaque denote_tc_test_eq.

Ltac cts_test S i :=
  match goal with |- ?L |-- denote_tc_test_eq ?a _ =>
    let W := fresh "W" in
    assert (W : cts_at S |-- weak_valid_pointer (offset_val i (x_st S))) by (apply cts_weak; lia);
    eapply derives_trans; [|apply tc_test_null; auto];
    repeat (first [apply sepcon_weak_valid_pointer2; exact W | apply sepcon_weak_valid_pointer1])
  end.

Ltac ne_absurd := exfalso; match goal with Hx : ?a <> ?b |- _ => apply Hx; reflexivity end.

Ltac find_rec R n :=
  match R with
  | ?a :: ?R' =>
      match a with
      | ?r ?x => match type of x with list ev => constr:(n) end
      | _ => let n' := eval compute in (n + 1)%Z in find_rec R' n'
      end
  end.

(** The post of [if (c->log->log_level >= 7) ngx_log_error_core(...)]:
    [ev] appended when the level allows. *)
Ltac log_if_post lvl ev :=
  match goal with |- semax _ (PROPx _ (LOCALx _ (SEPx ?R))) _ _ =>
    let n := find_rec R 0%Z in focus_SEP n
  end;
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx (?r ?x :: ?R')))) _ _ =>
    forward_if (PROPx P (LOCALx Q (SEPx (r (x ++ logif lvl ev) :: R'))))
  end.

Lemma logif_yes lvl e : 7 <= lvl -> logif lvl e = [e].
Proof. intros. unfold logif. rewrite (proj2 (Z.leb_le _ _) H). reflexivity. Qed.
Lemma logif_no lvl e : lvl < 7 -> logif lvl e = [].
Proof. intros. unfold logif. destruct (Z.leb_spec 7 lvl); [lia | reflexivity]. Qed.

Lemma junk_merge X Y : junk X * junk Y |-- junk (X ++ Y).
Proof. rewrite junk_app. auto. Qed.

Ltac lvl_facts :=
  repeat match goal with
  | Hx : Int64.unsigned (Int64.repr _) < Int64.unsigned (Int64.repr _) |- _ =>
      rewrite !Int64.unsigned_repr in Hx by rep_lia
  | Hx : Int64.unsigned (Int64.repr _) >= Int64.unsigned (Int64.repr _) |- _ =>
      rewrite !Int64.unsigned_repr in Hx by rep_lia
  end.

Ltac if_absurd :=
  first [ ne_absurd
        | exfalso; match goal with Hx : Int64.eq _ _ = true |- _ => vm_compute in Hx; discriminate Hx end
        | exfalso; match goal with Hx : Int64.repr _ = Int64.repr _ |- _ =>
            apply (f_equal Int64.signed) in Hx; vm_compute in Hx; discriminate Hx end ].

Lemma vh_ok_port m q : vh_ret m 0 q = NGX_OK -> exists p, vh_port m 0 q Vundef = vi p.
Proof.
  unfold vh_ret, vh_port. destruct m as [[[h p] up]|]; [|discriminate].
  destruct (does_alloc 0 up); [destruct (eq_dec q nullval)|]; eauto; discriminate.
Qed.

Ltac rc_absurd n :=
  exfalso; apply n;
  match goal with Hx : Int64.eq _ _ = true |- _ =>
    apply Int64.same_if_eq in Hx; apply (f_equal Int64.signed) in Hx;
    try change (Int.signed (Int.neg (Int.repr 1))) with (-1) in Hx;
    try change (Int.signed (Int.neg (Int.repr 2))) with (-2) in Hx;
    try change (Int.signed (Int.neg (Int.repr 5))) with (-5) in Hx;
    rewrite !Int64.signed_repr in Hx by rep_lia; exact Hx end.

Lemma vh_host_ptr m sh n d q : isptr d ->
  vh_buf m sh 0 q |-- !! (vh_ret m 0 q = NGX_OK -> isptr (snd (vh_host m n d 0 q))).
Proof.
  intros Hd. unfold vh_buf, vh_ret, vh_host. destruct m as [[[h p] up]|]; [|apply prop_right; discriminate].
  destruct (does_alloc 0 up).
  - destruct (eq_dec q nullval); [apply prop_right; discriminate|].
    entailer!.
  - apply prop_right; auto.
Qed.
