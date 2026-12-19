(** * Chains of links and buffers, built one link at a time *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec.

(** Links [l] holding buffers [b] with contents [v]; every link points to
    the next one, the last one to [nx]. *)
Fixpoint segg (sh : share) (xs : list (val * val * reptype tbuf)) (nx : val) : mpred :=
  match xs with
  | [] => emp
  | (l, b, v) :: xs' =>
      (data_at sh tchain (b, match xs' with [] => nx | (l', _, _) :: _ => l' end) l *
       data_at sh tbuf v b * segg sh xs' nx)%logic
  end.

Lemma segg_snoc sh xs l b v nx :
  segg sh (xs ++ [(l, b, v)]) nx =
  (segg sh xs l * (data_at sh tchain (b, nx) l * data_at sh tbuf v b))%logic.
Proof.
  induction xs as [|[[l0 b0] v0] xs IH]; simpl.
  - rewrite emp_sepcon, sepcon_emp. reflexivity.
  - rewrite IH. destruct xs as [|[[l1 b1] v1] xs]; simpl;
      rewrite !sepcon_assoc; reflexivity.
Qed.

Lemma chain_segg sh bs : chain_rep sh bs = segg sh bs nullval.
Proof.
  induction bs as [|[[l b] v] bs IH]; simpl; [reflexivity|].
  rewrite IH. destruct bs as [|[[l1 b1] v1] bs]; reflexivity.
Qed.

(** The links the function allocates, paired with the client's buffers. *)
Fixpoint mk (outs : list (val * val)) (bs : list (val * val * reptype tbuf))
    : list (val * val * reptype tbuf) :=
  match outs, bs with
  | (l, b) :: outs', (_, _, v) :: bs' => (l, b, v) :: mk outs' bs'
  | _, _ => []
  end.

Lemma mk_snoc outs bs l b x y v :
  Zlength outs = Zlength bs ->
  mk (outs ++ [(l, b)]) (bs ++ [(x, y, v)]) = mk outs bs ++ [(l, b, v)].
Proof.
  revert bs. induction outs as [|[l0 b0] outs IH]; intros [|[[x0 y0] v0] bs] H;
    rewrite ?Zlength_cons, ?Zlength_nil in H; simpl.
  - reflexivity.
  - pose proof (Zlength_nonneg bs). lia.
  - pose proof (Zlength_nonneg outs). lia.
  - rewrite IH by lia. reflexivity.
Qed.

Lemma set_flush_eq (v : reptype tbuf) :
  exists a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21,
  v = (a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (a10, (a11, (a12, (a13, (a14,
       (a15, (a16, (a17, (a18, (a19, (a20, a21)))))))))))))))))))) .
Proof.
  destruct v as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & a10 & a11 & a12 & a13 & a14 &
                 a15 & a16 & a17 & a18 & a19 & a20 & a21).
  do 21 eexists. reflexivity.
Qed.

(** The chain when the function returns: the last link points to NULL,
    the last buffer is flushed. *)
Lemma chain_close bs : forall outs l b v pre lc bc vc,
  Zlength outs = Zlength bs ->
  pre ++ [(lc, bc, vc)] = (l, b, v) :: mk outs bs ->
  (segg Tsh pre lc * data_at Tsh tchain (bc, nullval) lc * data_at Tsh tbuf (set_flush vc) bc)%logic
  |-- (data_at Tsh tchain (b, next_of outs) l *
       data_at Tsh tbuf (match bs with [] => set_flush v | _ => v end) b * out_rep bs outs)%logic.
Proof.
  induction bs as [|[[x y] v1] bs IH]; intros outs l b v pre lc bc vc Hz He.
  - destruct outs; [|rewrite Zlength_cons, Zlength_nil in Hz; pose proof (Zlength_nonneg outs); lia].
    simpl in He. destruct pre as [|p pre].
    + simpl in He. inversion He; subst. simpl. rewrite emp_sepcon, sepcon_emp. apply derives_refl.
    + simpl in He; inversion He; destruct pre; simpl in *; discriminate.
  - destruct outs as [|[l1 b1] outs]; [rewrite Zlength_cons, Zlength_nil in Hz; pose proof (Zlength_nonneg bs); lia|].
    rewrite !Zlength_cons in Hz.
    simpl in He. destruct pre as [|p pre].
    + simpl in He; inversion He; destruct outs as [|[? ?] ?], bs as [|[[? ?] ?] ?]; simpl in *; discriminate.
    + simpl in He. inversion He; subst p.
      specialize (IH outs l1 b1 v1 pre lc bc vc ltac:(lia) H1).
      simpl segg. cbn [out_rep next_of].
      replace (match pre with [] => lc | (l', _, _) :: _ => l' end) with l1.
      * sep_apply IH. cancel.
      * destruct pre as [|[[? ?] ?] ?]; simpl in H1; inversion H1; reflexivity.
Qed.
