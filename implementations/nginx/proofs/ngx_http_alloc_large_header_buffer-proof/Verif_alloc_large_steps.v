(** * ngx_http_alloc_large_header_buffer: the relocation of one field, and
    how relocations compose.

    [reloc_spec gfs fe t1 t2]: the statement
      [t1 = r->F; if (t1) { t2 = r->F; r->F = new + (t2 - old); }]
    on the one field [F] (at path [gfs], expression [fe]) and the header
    bytes: a field NULL or [hs + z] becomes NULL or [nb + (z - O)].
    [reloc_tac] proves an instance.  [semax_steps] composes a sequence of
    such steps, each on its own field, by the frame rule. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib.

(** ** Composition *)

Lemma sep_swap (A B : mpred) (d X : list mpred) :
  fold_right_sepcon (B :: d ++ A :: X) = fold_right_sepcon ([A; B] ++ d ++ X).
Proof.
  simpl. rewrite !fold_right_sepcon_app. simpl. apply pred_ext; cancel.
Qed.

Lemma SEPx_swap P Q (A B : mpred) (d X : list mpred) :
  PROPx P (LOCALx Q (SEPx (B :: d ++ A :: X))) =
  PROPx P (LOCALx (Q ++ nil) (SEPx ([A; B] ++ d ++ X))).
Proof.
  rewrite app_nil_r. f_equal. f_equal. unfold SEPx. rewrite sep_swap. reflexivity.
Qed.

Section Steps.
Context {Espec : OracleKind} (Delta : tycontext) (Q : list localdef) (B : mpred).

(** A step: a statement that turns [A] into [A'], reading [B]. *)
Definition step : Type := (statement * mpred * mpred)%type.
Definition s_stmt (s : step) : statement := fst (fst s).
Definition s_pre (s : step) : mpred := snd (fst s).
Definition s_post (s : step) : mpred := snd s.

Definition step_ok (s : step) : Prop :=
  semax Delta (PROPx nil (LOCALx Q (SEPx [s_pre s; B]))) (s_stmt s)
    (normal_ret_assert (PROPx nil (LOCALx Q (SEPx [s_post s; B])))).

Fixpoint seqs (c : statement) (cs : list statement) : statement :=
  match cs with
  | nil => c
  | c' :: t => Ssequence c (seqs c' t)
  end.

Lemma semax_step1 (s : step) (d X : list mpred) :
  step_ok s ->
  semax Delta (PROPx nil (LOCALx Q (SEPx (B :: d ++ s_pre s :: X)))) (s_stmt s)
    (normal_ret_assert (PROPx nil (LOCALx Q (SEPx (B :: d ++ s_post s :: X))))).
Proof.
  intros H. rewrite !SEPx_swap. apply semax_frame_PQR; [|exact H].
  unfold closed_wrt_modvars. auto 50 with closed.
Qed.

(** The steps [s :: ss] in sequence, with the fields [d] before and [a]
    after them untouched. *)
Lemma semax_steps (ss : list step) : forall (s : step) (d a : list mpred),
  Forall step_ok (s :: ss) ->
  semax Delta (PROPx nil (LOCALx Q (SEPx (B :: d ++ map s_pre (s :: ss) ++ a))))
    (seqs (s_stmt s) (map s_stmt ss))
    (normal_ret_assert (PROPx nil (LOCALx Q (SEPx (B :: d ++ map s_post (s :: ss) ++ a))))).
Proof.
  induction ss as [|s' ss IH]; intros s d a H.
  - inversion H; subst. simpl. apply semax_step1; auto.
  - inversion H; subst. simpl seqs.
    eapply semax_seq'.
    + change (map s_pre (s :: s' :: ss) ++ a) with (s_pre s :: (map s_pre (s' :: ss) ++ a)).
      apply semax_step1; auto.
    + specialize (IH s' (d ++ [s_post s]) a H3).
      rewrite <- !app_assoc in IH. exact IH.
Qed.

End Steps.

(** ** One relocation *)

(** [r->F] and [r->http_protocol.F]. *)
Definition e_r : expr := Ederef (Etempvar _r (tptr treq)) treq.
Definition e_fld (i : ident) : expr := Efield e_r i (tptr tuchar).
Definition e_hp_data : expr :=
  Efield (Efield e_r _http_protocol (Tstruct _ngx_str_s noattr)) _data (tptr tuchar).

(** [t1 = fe; if (t1) { t2 = fe; fe = new + (t2 - old); }] *)
Definition reloc_stmt (fe : expr) (t1 t2 : ident) : statement :=
  Ssequence (Sset t1 fe)
    (Sifthenelse (Etempvar t1 (tptr tuchar))
       (Ssequence (Sset t2 fe)
          (Sassign fe
             (Ebinop Oadd (Etempvar _new (tptr tuchar))
                (Ebinop Osub (Etempvar t2 (tptr tuchar)) (Etempvar _old (tptr tuchar)) tlong)
                (tptr tuchar))))
       Sskip).

(** The locals every step keeps. *)
Definition reloc_locals (r nb hs : val) (O rl : Z) : list localdef :=
  [temp _r r; temp _new nb; temp _old (offset_val O hs);
   temp _request_line (Vlong (Int64.repr rl))].

Notation reloc_spec gfs fe t1 t2 :=
  (forall (Espec : OracleKind) (r nb hs : val) (O P rl : Z) (shb : share)
          (hbytes : list val) (o : option Z),
     readable_share shb -> 0 < P -> isptr hs -> isptr nb ->
     (forall z, o = Some z -> 0 <= z <= P) ->
     step_ok Delta_f (reloc_locals r nb hs O rl) (data_at shb (tarray tuchar P) hbytes hs)
       (reloc_stmt fe t1 t2,
        field_at Tsh treq gfs (pval hs o) r,
        field_at Tsh treq gfs (reloc O nb o) r)).

Lemma pval_ptr_or_null hs o : isptr hs -> is_pointer_or_null (pval hs o).
Proof.
  intros. destruct o; simpl.
  - destruct hs; try contradiction; exact I.
  - apply mapsto_memory_block.is_pointer_or_null_nullval.
Qed.

Lemma pval_some_not_null hs z : isptr hs -> offset_val z hs <> nullval.
Proof. intros. destruct hs; try contradiction. simpl. intro E. discriminate E. Qed.

Ltac reloc_open :=
  unfold step_ok, s_pre, s_post, s_stmt, reloc_locals, reloc_stmt, e_fld, e_hp_data, e_r;
  cbn [fst snd];
  simplify_func_tycontext; abbreviate_semax.

Ltac reloc_tac :=
  intros Espec r nb hs O P rl shb hbytes o SH HP Phs Pnb Hz;
  reloc_open;
  pose proof (pval_ptr_or_null hs o Phs) as Hpn;
  forward;
  forward_if;
  [ eapply (tc_pval shb _ hbytes hs o); [exact SH | exact HP | exact Phs | exact Hz | cancel]
  | destruct o as [z|]; [|contradiction];
    simpl pval in *; pose proof (Hz z eq_refl);
    forward;
    forward; [ entailer!; apply prop_right; apply sameblock_off; auto | ];
    rewrite reloc_val by auto; cbn [reloc]; entailer!
  | destruct o as [z|];
    [ exfalso; simpl pval in *; apply (pval_some_not_null hs z Phs); assumption | ];
    forward; cbn [reloc pval]; entailer! ].

(** [t1 = fe1; if (t1) { t2 = fe1; fe1 = new + (t2 - old); inner }], where
    [inner] relocates a second field: it is relocated only when the first
    one is set. *)
Definition nest_stmt (fe : expr) (t1 t2 : ident) (inner : statement) : statement :=
  Ssequence (Sset t1 fe)
    (Sifthenelse (Etempvar t1 (tptr tuchar))
       (Ssequence
          (Ssequence (Sset t2 fe)
             (Sassign fe
                (Ebinop Oadd (Etempvar _new (tptr tuchar))
                   (Ebinop Osub (Etempvar t2 (tptr tuchar)) (Etempvar _old (tptr tuchar)) tlong)
                   (tptr tuchar))))
          inner)
       Sskip).

Notation nest_spec gfs1 fe1 t1 t2 gfs2 fe2 t3 t4 :=
  (forall (Espec : OracleKind) (r nb hs : val) (O P rl : Z) (shb : share)
          (hbytes : list val) (o1 o2 : option Z),
     readable_share shb -> 0 < P -> isptr hs -> isptr nb ->
     (forall z, o1 = Some z -> 0 <= z <= P) -> (forall z, o2 = Some z -> 0 <= z <= P) ->
     step_ok Delta_f (reloc_locals r nb hs O rl) (data_at shb (tarray tuchar P) hbytes hs)
       (nest_stmt fe1 t1 t2 (reloc_stmt fe2 t3 t4),
        (field_at Tsh treq gfs1 (pval hs o1) r * field_at Tsh treq gfs2 (pval hs o2) r)%logic,
        (field_at Tsh treq gfs1 (reloc O nb o1) r *
         field_at Tsh treq gfs2
           (match o1 with Some _ => reloc O nb o2 | None => pval hs o2 end) r)%logic)).

Ltac nest_tac :=
  intros Espec r nb hs O P rl shb hbytes o1 o2 SH HP Phs Pnb Hz1 Hz2;
  unfold nest_stmt; reloc_open; Intros;
  pose proof (pval_ptr_or_null hs o1 Phs) as Hpn1;
  pose proof (pval_ptr_or_null hs o2 Phs) as Hpn2;
  forward;
  forward_if;
  [ eapply (tc_pval shb _ hbytes hs o1); [exact SH | exact HP | exact Phs | exact Hz1 | cancel]
  | destruct o1 as [z1|]; [|contradiction];
    simpl pval in *; pose proof (Hz1 z1 eq_refl);
    forward;
    forward; [ entailer!; apply prop_right; apply sameblock_off; auto | ];
    rewrite reloc_val by auto;
    forward;
    forward_if;
    [ eapply (tc_pval shb _ hbytes hs o2); [exact SH | exact HP | exact Phs | exact Hz2 | cancel]
    | destruct o2 as [z2|]; [|contradiction];
      simpl pval in *; pose proof (Hz2 z2 eq_refl);
      forward;
      forward; [ entailer!; apply prop_right; apply sameblock_off; auto | ];
      rewrite reloc_val by auto; cbn [reloc]; entailer!
    | destruct o2 as [z2|];
      [ exfalso; simpl pval in *; apply (pval_some_not_null hs z2 Phs); assumption | ];
      forward; cbn [reloc pval]; entailer! ]
  | destruct o1 as [z1|];
    [ exfalso; simpl pval in *; apply (pval_some_not_null hs z1 Phs); assumption | ];
    forward; cbn [reloc pval]; entailer! ].

(** [r->F = new]. *)
Notation set_spec fld :=
  (forall (Espec : OracleKind) (r nb hs : val) (O P rl : Z) (shb : share)
          (hbytes : list val) (v : val),
     step_ok Delta_f (reloc_locals r nb hs O rl) (data_at shb (tarray tuchar P) hbytes hs)
       (Sassign (e_fld fld) (Etempvar _new (tptr tuchar)),
        field_at Tsh treq [StructField fld] v r,
        field_at Tsh treq [StructField fld] nb r)).

Ltac set_tac := intros; reloc_open; forward; entailer!.
