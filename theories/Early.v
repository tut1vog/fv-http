(** * Semantic dead ends before the header section ends (validation V6)

    The executable layer checks what the bytes so far already decide
    ([Exec.early]): once the request-line is in, a major version other
    than 1 is answered with 505 and a request-target the profile rejects
    with 400; once a field line is final (the next one has begun), a
    second Host, an invalid Host value or a CTL in Connection is answered
    with 400.  [Prefix.exec_fuel_prefix] shows the answer does not depend
    on how the input was split; here [exec_wait_not_early] shows that the
    parser never waits on input that [Spec.HeadEarlyBad] already rules
    out. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Exec Mono Sound Complete Prefix.
Import ListNotations.

Section Early.
  Variable p : Profile.

  Lemma head_pre_complete x rl x1 : ReqStart p x rl x1 -> forall n, length x < n ->
    exists f, head_pre p n x = Some (rl, fields_pre p PFields f None true x1) /\ length x1 < f.
  Proof.
    induction 1 as [x x2 rl x1 Hs E _ IH|x c x1 rl E Hr]; intros [|n] Hlt; try lia;
      cbn [head_pre]; rewrite E; unfold pline in E; pose proof (line_length _ _ _ _ _ E) as L.
    - rewrite Hs. apply IH. lia.
    - destruct c as [|b c]; [exfalso; exact (ReqLine_nonempty p _ _ Hr eq_refl)|].
      rewrite (reqline_exec_complete p _ _ Hr). exists n. split; [reflexivity|lia].
  Qed.

  Lemma fields_pre_complete pos cur x fs : FieldsSoFar p pos cur x fs ->
    forall f first, length x < f -> exists z, fields_pre p pos f cur first x = fs ++ z.
  Proof.
    induction 1 as [cur x|cur x x1 n0 r o fs E Hn _ Ef _ IH]; intros f first Hlt; [eexists; reflexivity|].
    destruct f as [|f]; [lia|]. cbn [fields_pre]. rewrite E.
    unfold pline in E. pose proof (line_length _ _ _ _ _ E) as L.
    pose proof (alpha_ok_sound _ _ _ token_not_colon Hn) as Hcol.
    pose proof (alpha_ok_sound _ _ _ token_not_sp_htab Hn) as Hws.
    destruct n0 as [|b n1]; [exfalso; eapply not_nullable_nonempty; [exact token_nn|exact Hn|reflexivity]|].
    simpl app. inversion Hws as [|? ? Hb0 _]; subst. unfold not_sp_htab in Hb0.
    apply negb_true_iff in Hb0. rewrite Hb0.
    change (b :: n1 ++ COLON :: r) with ((b :: n1) ++ COLON :: r).
    rewrite split_first_app.
    - apply matchb_spec in Hn. rewrite Hn, Ef.
      destruct (IH f false) as [z Ez]; [lia|]. exists z. rewrite <- app_assoc. f_equal. exact Ez.
    - intros Hin. eapply Forall_forall in Hcol; [|exact Hin].
      unfold not_colon in Hcol. rewrite (proj2 (byte_eqb_eq COLON COLON) eq_refl) in Hcol. discriminate.
  Qed.
End Early.

Lemma crfree_not_in u : ~ In CR u -> crfree u.
Proof.
  intros H. apply Forall_forall. intros b Hb. unfold crf. apply negb_true_iff, not_true_iff_false.
  intros E. apply byte_eqb_eq in E. subst. exact (H Hb).
Qed.

Lemma FieldsSoFar_mono p q (Hle : profile_le p q) pos cur x fs :
  FieldsSoFar p pos cur x fs -> FieldsSoFar q pos cur x fs.
Proof.
  induction 1 as [cur x|cur x x1 n r o fs E Hn Hr Ef _ IH]; [constructor|].
  eapply FS_field; [|exact Hn|exact Hr|exact (flush_mono p q Hle _ _ _ Ef)|exact IH].
  rewrite <- (qview_crfree p q pos (n ++ COLON :: r)); [exact (pline_mono p q Hle _ _ _ _ E)|].
  apply crfree_app. split; [exact (crfree_of _ _ crf_field_name Hn)|].
  constructor; [reflexivity|exact (crfree_not_in _ Hr)].
Qed.

(** The parser never waits on a head that is already decided. *)
Theorem exec_wait_not_early p x : ws_colon p = false ->
  exec_fuel p (S (length x)) x = More -> ~ HeadEarlyBad x.
Proof.
  intros Hw H (m & t & maj & minor & x1 & Hs & Hb).
  apply (ReqStart_mono strict p (profile_le_strict p)) in Hs.
  destruct (head_pre_complete p _ _ _ Hs (S (length x))) as (f & Hp & Hf); [lia|].
  unfold exec_fuel in H. destruct (early p (S (length x)) x) eqn:Ee; [discriminate|].
  unfold early in Ee. rewrite Hp in Ee.
  destruct (negb (maj =? 1)) eqn:Mj; [discriminate|]. apply negb_false_iff, Nat.eqb_eq in Mj.
  destruct Hb as [Hb|[Hb|(fs & Hfs & Hb)]].
  - exact (Hb Mj).
  - destruct (target_ok p m t) eqn:Tg.
    + rewrite (target_ok_mono p lenient_req (profile_le_lenient_req p Hw) _ _ Tg) in Hb. discriminate.
    + discriminate.
  - apply (FieldsSoFar_mono strict p (profile_le_strict p)) in Hfs.
    destruct (fields_pre_complete p _ _ _ _ Hfs f true Hf) as [z Ez]. rewrite Ez in Ee.
    destruct Hb as [Hb|Hb].
    + rewrite (host_bad_app _ _ Hb), orb_true_r in Ee. cbn in Ee. discriminate.
    + rewrite conn_noctl_app, Hb in Ee. cbn in Ee. rewrite orb_true_r in Ee. discriminate.
Qed.
