(** * Completeness of the executable layer: whatever [Req p] relates, the
    parser for [p] accepts with the same request boundary, and a request
    that differs at most in the length of SP runs inside field values
    (where an obs-fold became more than one SP; RFC 9112 §5.2). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Facts Sound SpRun.
Import ListNotations.

Lemma next_line_length b x c x1 : next_line b x = LOk c x1 -> length x1 < length x.
Proof.
  unfold next_line. destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  pose proof (split_lf_length _ _ _ E) as HL.
  destruct (strip_cr raw); [intros H; inversion H; subst; auto|].
  destruct b; intros H; inversion H; subst; auto.
Qed.

Lemma line_length blf bcr x c x1 : line blf bcr x = LOk c x1 -> length x1 < length x.
Proof.
  unfold line. destruct (next_line blf x) as [c0 x0| |] eqn:E; try discriminate.
  intros H. injection H as _ <-. exact (next_line_length _ _ _ _ E).
Qed.

Ltac llen E :=
  first [ pose proof (line_length _ _ _ _ _ E)
        | pose proof (line_length _ _ _ _ _ (E : line _ _ _ = _))
        | pose proof (next_line_length _ _ _ _ E) ].

Definition hd_ok (P : byte -> bool) (r : bytes) : Prop :=
  match r with [] => True | b :: _ => P b = false end.

Lemma span_take P l r : Forall (fun b => P b = true) l -> hd_ok P r -> span P (l ++ r) = (l, r).
Proof. intros. apply span_app; auto. Qed.

Lemma span_stop P r : hd_ok P r -> span P r = ([], r).
Proof. intros H. exact (span_take P [] r (Forall_nil _) H). Qed.

Lemma hd_ok_nonempty P u : u <> [] -> Forall (fun b => P b = false) u -> hd_ok P u.
Proof. intros Hne H. destruct H as [|b u Hb _]; [congruence|]. exact Hb. Qed.

Lemma span_cons1 P b r : P b = true -> hd_ok P r -> span P (b :: r) = ([b], r).
Proof. intros Hb Hr. simpl. rewrite Hb, (span_stop P r Hr). reflexivity. Qed.

Lemma hd_ok_app P u rest : u <> [] -> Forall (fun b => P b = false) u -> hd_ok P (u ++ rest).
Proof. intros Hne H. destruct H as [|b u Hb _]; [congruence|]. exact Hb. Qed.

Lemma Forall_negb P (u : bytes) :
  Forall (fun b => negb (P b) = true) u -> Forall (fun b => P b = false) u.
Proof. apply Forall_impl. intros b H. apply negb_true_iff. exact H. Qed.

Lemma Forall_negb' P (u : bytes) :
  Forall (fun b => P b = true) u -> Forall (fun b => negb (P b) = false) u.
Proof. apply Forall_impl. intros b H. rewrite H. reflexivity. Qed.

Lemma Fields_length p pos cur first x fs x' :
  Fields p pos cur first x fs x' -> length x' < length x.
Proof.
  induction 1;
    match goal with E : pline _ _ _ = LOk _ _ |- _ => llen E end;
    lia.
Qed.

Lemma Head_length p x rl fs x' : Head p x rl fs x' -> length x' < length x.
Proof.
  induction 1 as [x x1 rl fs x' _ E _ IH|x c x1 rl fs x' E _ HF].
  - llen E. lia.
  - llen E. pose proof (Fields_length _ _ _ _ _ _ _ HF). lia.
Qed.

Lemma has_semi_sq u : has_semi (sq u) = has_semi u.
Proof.
  induction u as [|b r IH]; [reflexivity|]. cbn [sq].
  destruct (isSP b) eqn:S.
  - assert (Hb : byte_eqb b x3b = false).
    { unfold isSP in S. apply byte_eqb_eq in S. subst. reflexivity. }
    destruct r as [|c r'].
    + reflexivity.
    + destruct (isSP c).
      * unfold has_semi in *. simpl. rewrite Hb. exact IH.
      * unfold has_semi in *. simpl. rewrite Hb. simpl. exact IH.
  - unfold has_semi in *. simpl. rewrite IH. reflexivity.
Qed.

Lemma comp_param_sim l l' : map sq l = map sq l' -> existsb comp_param l = existsb comp_param l'.
Proof.
  revert l'. induction l as [|u l IH]; intros [|u' l'] H; try discriminate; [reflexivity|].
  injection H as H1 H2. simpl. rewrite (IH _ H2). f_equal. unfold comp_param.
  rewrite <- (has_semi_sq u), <- (has_semi_sq u'), <- (coding_name_sq u), <- (coding_name_sq u'), H1.
  reflexivity.
Qed.

Lemma last_semi_sim l l' : map sq l = map sq l' -> has_semi (last l []) = has_semi (last l' []).
Proof.
  revert l'. induction l as [|u l IH]; intros [|u' l'] H; try discriminate; [reflexivity|].
  injection H as H1 H2. destruct l as [|v l], l' as [|v' l']; try discriminate.
  - simpl. rewrite <- (has_semi_sq u), <- (has_semi_sq u'), H1. reflexivity.
  - change (has_semi (last (v :: l) []) = has_semi (last (v' :: l') [])). apply IH. exact H2.
Qed.

Lemma ltrim_app_ws w u : forallb is_sp_htab w = true -> ltrim (w ++ u) = ltrim u.
Proof.
  induction w as [|b w IH]; simpl; [reflexivity|].
  intros H. apply andb_true_iff in H as [Hb Hw]. rewrite Hb. apply IH, Hw.
Qed.

Lemma ltrim_nows u : Forall (fun b => not_sp_htab b = true) u -> ltrim u = u.
Proof.
  destruct u as [|b u]; [reflexivity|]. intros H. inversion H as [|? ? Hb _]; subst.
  unfold not_sp_htab in Hb. apply negb_true_iff in Hb. simpl. rewrite Hb. reflexivity.
Qed.

Lemma rtrim_app_ws n w :
  Forall (fun b => not_sp_htab b = true) n -> forallb is_sp_htab w = true -> rtrim (n ++ w) = n.
Proof.
  intros Hn Hw. unfold rtrim. rewrite rev_app_distr, ltrim_app_ws.
  - rewrite ltrim_nows; [apply rev_involutive|]. apply Forall_rev, Hn.
  - rewrite forallb_forall in Hw |- *. intros b Hb. apply Hw, in_rev, Hb.
Qed.

Lemma token_ws_not_token n w :
  Forall (fun b => not_sp_htab b = true) n -> w <> [] -> forallb is_sp_htab w = true ->
  matchb field_name (n ++ w) = false.
Proof.
  intros _ Hne Hw. destruct (matchb field_name (n ++ w)) eqn:M; [|reflexivity].
  apply matchb_spec in M. pose proof (alpha_ok_sound _ _ _ token_not_sp_htab M) as F.
  destruct w as [|b w]; [congruence|]. simpl in Hw. apply andb_true_iff in Hw as [Hb _].
  apply Forall_app in F as [_ F]. inversion F as [|? ? Hb' _]; subst.
  unfold not_sp_htab in Hb'. rewrite Hb in Hb'. discriminate.
Qed.

Lemma forallb_sq (P : byte -> bool) u : P SP = true -> forallb P (sq u) = forallb P u.
Proof.
  intros H. apply eq_true_iff_eq. rewrite !forallb_forall, <- !Forall_forall.
  symmetry. apply (Forall_sq (fun b => P b = true)). exact H.
Qed.

(** [conn_noctl] reads the Connection values octet by octet, and SP passes. *)
Lemma conn_noctl_sim fs fs' : fs_sim fs fs' -> conn_noctl fs' = conn_noctl fs.
Proof.
  intros H. unfold conn_noctl. pose proof (field_values_sim s_connection _ _ H) as V. revert V.
  generalize (field_values s_connection fs') as l'. generalize (field_values s_connection fs) as l.
  induction l as [|u l IH]; intros [|u' l'] V; try discriminate; [reflexivity|].
  simpl in V. injection V as V1 V2. simpl.
  rewrite <- (forallb_sq no_ctl u') by reflexivity. rewrite <- V1, forallb_sq by reflexivity.
  rewrite (IH _ V2). reflexivity.
Qed.

(** ** Checks before the header section ends *)

Lemma fvals_app nm a b : field_values nm (a ++ b) = field_values nm a ++ field_values nm b.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

Lemma host_bad_app fs z : host_bad fs = true -> host_bad (fs ++ z) = true.
Proof.
  unfold host_bad. rewrite fvals_app, length_app, forallb_app. intros H.
  apply orb_true_iff in H as [H|H].
  - apply Nat.ltb_lt in H. apply orb_true_iff. left. apply Nat.ltb_lt. lia.
  - apply negb_true_iff in H. rewrite H. apply orb_true_r.
Qed.

Lemma host_bad_not_ok minor fs : host_bad fs = true -> host_ok minor fs = false.
Proof.
  unfold host_bad, host_ok. intros H. apply orb_true_iff in H as [H|H].
  - apply Nat.ltb_lt in H. replace (length (field_values s_host fs) <=? 1) with false
      by (symmetry; apply Nat.leb_gt; lia). reflexivity.
  - apply negb_true_iff in H. rewrite H. apply andb_false_r.
Qed.

Lemma conn_noctl_app a b : conn_noctl (a ++ b) = conn_noctl a && conn_noctl b.
Proof. unfold conn_noctl. rewrite fvals_app, forallb_app. reflexivity. Qed.

Section Complete.
  Variable p : Profile.

  Lemma fields_loop_complete pos cur first x fs x' :
    Fields p pos cur first x fs x' ->
    forall cur' n, cur_sim cur cur' -> length x < n ->
    exists fs', fields_loop p pos n cur' first x = Ok fs' x' /\ fs_sim fs fs'.
  Proof.
    induction 1 as [cur first x x' o E Ef
                   |cur first x x1 n0 r o fs x' E Hn Ef HF IH
                   |cur first x x1 n0 w r o fs x' Hwc E Hn Hwne Hwf Ef HF IH
                   |x x1 b c fs x' Hc E Hb HF IH
                   |first x x1 n0 r b c k fs x' U E Hb HF IH];
      intros cur' [|n] Hcs Hlt; try lia; cbn [fields_loop]; rewrite E.
    - destruct (flush_sim _ _ _ _ _ Hcs Ef) as (o' & Ef' & Ho). rewrite Ef'. eauto.
    - llen E.
      pose proof (alpha_ok_sound _ _ _ token_not_colon Hn) as Hcol.
      pose proof (alpha_ok_sound _ _ _ token_not_sp_htab Hn) as Hws.
      destruct n0 as [|b n1];
        [exfalso; eapply not_nullable_nonempty; [exact token_nn|exact Hn|reflexivity]|].
      simpl app. inversion Hws as [|? ? Hb0 _]; subst. unfold not_sp_htab in Hb0.
      apply negb_true_iff in Hb0. rewrite Hb0.
      change (b :: n1 ++ COLON :: r) with ((b :: n1) ++ COLON :: r).
      rewrite split_first_app.
      + apply matchb_spec in Hn. rewrite Hn.
        destruct (flush_sim _ _ _ _ _ Hcs Ef) as (o' & Ef' & Ho). rewrite Ef'.
        destruct (IH (@Some (bytes * bytes) (b :: n1, r)) n) as (fs' & E' & Hfs); [split; reflexivity|lia|].
        exists (o' ++ fs'). split; [|apply fs_sim_app; assumption].
        transitivity (res_map (fun fs => o' ++ fs) (Ok fs' x' : res (list field))); [f_equal; exact E'|reflexivity].
      + intros Hin. eapply Forall_forall in Hcol; [|exact Hin].
        unfold not_colon in Hcol. rewrite (proj2 (byte_eqb_eq COLON COLON) eq_refl) in Hcol. discriminate.
    - llen E.
      pose proof (alpha_ok_sound _ _ _ token_not_colon Hn) as Hcol.
      pose proof (alpha_ok_sound _ _ _ token_not_sp_htab Hn) as Hws.
      assert (Hwcol : forall b, In b w -> b <> COLON).
      { intros b Hb ->. eapply forallb_forall in Hwf; [|exact Hb]. discriminate. }
      destruct n0 as [|b n1];
        [exfalso; eapply not_nullable_nonempty; [exact token_nn|exact Hn|reflexivity]|].
      simpl app. inversion Hws as [|? ? Hb0 _]; subst. unfold not_sp_htab in Hb0.
      apply negb_true_iff in Hb0. rewrite Hb0.
      replace (b :: n1 ++ w ++ COLON :: r) with (((b :: n1) ++ w) ++ COLON :: r)
        by (simpl; rewrite <- app_assoc; reflexivity).
      rewrite split_first_app.
      + rewrite (token_ws_not_token _ _ Hws Hwne Hwf), Hwc.
        assert (Ht : rtrim ((b :: n1) ++ w) = b :: n1) by exact (rtrim_app_ws _ _ Hws Hwf).
        assert (Hok : ws_name_ok ((b :: n1) ++ w) = true).
        { unfold ws_name_ok. rewrite Ht. replace (skipn (length (b :: n1)) ((b :: n1) ++ w)) with w
            by (rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
          apply matchb_spec in Hn. rewrite Hn, Hwf, (proj2 (bytes_eqb_eq _ _) eq_refl).
          destruct w as [|? ?]; [congruence|]. reflexivity. }
        rewrite Hok. cbn [andb]. rewrite Ht.
        destruct (flush_sim _ _ _ _ _ Hcs Ef) as (o' & Ef' & Ho). rewrite Ef'.
        destruct (IH (@Some (bytes * bytes) (b :: n1, r)) n) as (fs' & E' & Hfs); [split; reflexivity|lia|].
        exists (o' ++ fs'). split; [|apply fs_sim_app; assumption].
        transitivity (res_map (fun fs => o' ++ fs) (Ok fs' x' : res (list field))); [f_equal; exact E'|reflexivity].
      + intros Hin. apply in_app_or in Hin as [Hin|Hin].
        * eapply Forall_forall in Hcol; [|exact Hin].
          unfold not_colon in Hcol. rewrite (proj2 (byte_eqb_eq COLON COLON) eq_refl) in Hcol. discriminate.
        * exact (Hwcol _ Hin eq_refl).
    - llen E. destruct cur' as [[? ?]|]; [destruct Hcs|]. rewrite Hb, Hc. simpl. apply IH; [exact I|lia].
    - llen E. destruct cur' as [[n0' r']|]; [|destruct Hcs]. destruct Hcs as [<- Hr].
      rewrite Hb, U. apply IH; [split; [reflexivity|]|lia].
      exact (fold_sim r r' b c k Hr).
  Qed.

  Lemma reqline_exec_complete c rl : ReqLine p c rl -> reqline_exec p c = Some rl.
  Proof.
    intros H. inversion H as [m t v Hm Ht Hv|w0 m w1 t w2 v w3 Hl H0 H1 H2 H3 Hm Ht Hv]; subst.
    - pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ token_not_lws Hm)) as Fm.
      pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ target_not_lws Ht)) as Ft.
      pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ version_not_lws Hv)) as Fv.
      pose proof (not_nullable_nonempty _ _ token_nn Hm) as Nm.
      pose proof (not_nullable_nonempty _ _ target_nn Ht) as Nt.
      pose proof (not_nullable_nonempty _ _ version_nn Hv) as Nv.
      unfold reqline_exec.
      rewrite (span_stop is_lenient_ws (m ++ SP :: t ++ SP :: v)); [|apply hd_ok_app; auto].
      rewrite (span_take not_lws m (SP :: t ++ SP :: v));
        [|eapply Forall_impl; [|exact Fm]; intros b Hb; unfold not_lws; rewrite Hb; auto|reflexivity].
      rewrite (span_cons1 is_lenient_ws SP (t ++ SP :: v)); [|reflexivity|apply hd_ok_app; auto].
      rewrite (span_take not_lws t (SP :: v));
        [|eapply Forall_impl; [|exact Ft]; intros b Hb; unfold not_lws; rewrite Hb; auto|reflexivity].
      rewrite (span_cons1 is_lenient_ws SP v); [|reflexivity|apply hd_ok_nonempty; auto].
      rewrite <- (app_nil_r v) at 1.
      rewrite (span_take not_lws v []);
        [|eapply Forall_impl; [|exact Fv]; intros b Hb; unfold not_lws; rewrite Hb; auto|exact I].
      simpl span.
      apply matchb_spec in Hm, Ht, Hv. rewrite Hm, Ht, Hv. simpl.
      rewrite orb_true_r. reflexivity.
    - pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ token_not_lws Hm)) as Fm.
      pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ target_not_lws Ht)) as Ft.
      pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ version_not_lws Hv)) as Fv.
      pose proof (not_nullable_nonempty _ _ token_nn Hm) as Nm.
      pose proof (not_nullable_nonempty _ _ target_nn Ht) as Nt.
      pose proof (star_charclass _ _ lenient_ws_cc H0) as F0.
      pose proof (star_charclass _ _ lenient_ws_cc H3) as F3.
      destruct (plus_charclass _ _ lenient_ws_cc H1) as [N1 F1].
      destruct (plus_charclass _ _ lenient_ws_cc H2) as [N2 F2].
      assert (Hnl : forall u, Forall (fun b => matchb lenient_ws [b] = true) u ->
                Forall (fun b => not_lws b = true) u -> u = []).
      { intros u A B. destruct A as [|b u Ab _]; auto. inversion B as [|? ? Bb _]; subst.
        unfold not_lws, is_lenient_ws in Bb. rewrite Ab in Bb. discriminate. }
      assert (Flws : forall u, Forall (fun b => matchb lenient_ws [b] = true) u ->
                Forall (fun b => not_lws b = false) u).
      { intros u A. eapply Forall_impl; [|exact A]. intros b Hb. unfold not_lws, is_lenient_ws.
        rewrite Hb. reflexivity. }
      assert (Fnl : forall u, Forall (fun b => is_lenient_ws b = false) u ->
                Forall (fun b => not_lws b = true) u).
      { intros u A. eapply Forall_impl; [|exact A]. intros b Hb. unfold not_lws. rewrite Hb. reflexivity. }
      unfold reqline_exec.
      rewrite (span_take is_lenient_ws w0); [|exact F0|apply hd_ok_app; auto].
      rewrite (span_take not_lws m); [|auto|apply hd_ok_app; auto].
      rewrite (span_take is_lenient_ws w1); [|exact F1|apply hd_ok_app; auto].
      rewrite (span_take not_lws t); [|auto|apply hd_ok_app; auto].
      rewrite (span_take is_lenient_ws w2); [|exact F2|].
      2:{ apply hd_ok_app; auto. eapply not_nullable_nonempty; [exact version_nn|exact Hv]. }
      rewrite (span_take not_lws v); [|auto|].
      2:{ destruct w3 as [|b w3]; [exact I|]. inversion F3 as [|? ? Hb _]; subst.
          simpl. unfold not_lws, is_lenient_ws. rewrite Hb. reflexivity. }
      rewrite <- (app_nil_r w3) at 1.
      rewrite (span_take is_lenient_ws w3 []); [|exact F3|exact I].
      apply matchb_spec in Hm, Ht, Hv, H1, H2. rewrite Hm, Ht, Hv, H1, H2, Hl. reflexivity.
  Qed.

  Lemma ReqLine_nonempty c rl : ReqLine p c rl -> c <> [].
  Proof.
    intros H. inversion H; subst;
      match goal with Hm : matches method_r ?m |- _ =>
        pose proof (not_nullable_nonempty _ _ token_nn Hm) as Nm; destruct m; [congruence|] end.
    - simpl. discriminate.
    - match goal with |- ?w0 ++ _ <> [] => destruct w0; simpl; discriminate end.
  Qed.

  Lemma head_loop_complete x rl fs x' :
    Head p x rl fs x' -> forall n, length x < n ->
    exists fs', head_loop p n x = Ok (rl, fs') x' /\ fs_sim fs fs'.
  Proof.
    induction 1 as [x x1 rl fs x' Sk E H IH|x c x1 rl fs x' E Hr HF];
      intros [|n] Hlt; try lia; cbn [head_loop]; rewrite E;
      llen E.
    - rewrite Sk. apply IH. lia.
    - pose proof (ReqLine_nonempty _ _ Hr). destruct c as [|b c]; [congruence|].
      rewrite (reqline_exec_complete _ _ Hr).
      destruct (fields_loop_complete _ _ _ _ _ _ HF None n I) as (fs' & E' & Hs); [lia|].
      rewrite E'. exists fs'. split; [reflexivity|exact Hs].
  Qed.

  Lemma chunk_loop_complete x d tr x' :
    Chunked p x d tr x' -> forall n, length x < n ->
    exists tr', chunk_loop p n x = Ok (d, tr') x' /\ fs_sim tr tr'.
  Proof.
    induction 1 as [x x1 zs ext tr x' E Hz He HF
                   |x x1 hs ext d x2 data tr x' E Hh He Hpos Hlen Hx1 HC IH];
      intros [|n] Hlt; try lia; cbn [chunk_loop]; rewrite E;
      llen E.
    - pose proof (alpha_ok_sound _ _ _ zeros_hexdig Hz) as Fz.
      rewrite span_take; [|exact Fz|].
      2:{ destruct ext as [|b ext]; [exact I|]. pose proof (first_ok_sound _ _ _ _ chunk_ext_first He).
          unfold not_hexdig in H0. apply negb_true_iff. exact H0. }
      assert (Hcs : matchb chunk_size zs = true).
      { apply matchb_spec. apply plus_of; [eapply not_nullable_nonempty; [exact zeros_nn|exact Hz]|].
        exact Fz. }
      rewrite Hcs. apply matchb_spec in He. rewrite He. simpl.
      rewrite hex_value_zeros.
      2:{ eapply Forall_impl; [|exact (alpha_ok_sound _ _ _ zeros_zero Hz)].
          intros b Hb. apply byte_eqb_eq. exact Hb. }
      simpl. apply matchb_spec in Hz. rewrite Hz.
      destruct (fields_loop_complete _ _ _ _ _ _ HF None n I) as (tr' & E' & Ht); [lia|].
      rewrite E'. exists tr'. split; [reflexivity|exact Ht].
    - destruct (plus_charclass _ _ hexdig_cc Hh) as [_ Fh].
      rewrite span_take; [|exact Fh|].
      2:{ destruct ext as [|b ext]; [exact I|]. pose proof (first_ok_sound _ _ _ _ chunk_ext_first He).
          unfold not_hexdig in H0. apply negb_true_iff. exact H0. }
      apply matchb_spec in Hh, He. rewrite Hh, He. simpl.
      assert (Hz : (hex_value hs =? 0) = false) by (apply Nat.eqb_neq; lia). rewrite Hz.
      subst x1. rewrite length_app. simpl.
      assert (L : (length d + S (S (length x2)) <? hex_value hs + 2) = false) by (apply Nat.ltb_ge; lia).
      rewrite L. rewrite <- Hlen. rewrite skipn_app, skipn_all, Nat.sub_diag. simpl.
      rewrite length_app in H. simpl in H.
      destruct (IH n) as (tr' & E' & Ht); [lia|]. rewrite E'. exists tr'. split; [|exact Ht].
      simpl. rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
      rewrite app_nil_r. reflexivity.
  Qed.

  Lemma body_exec_complete minor fs fs' x b tr x' f :
    Body p minor fs x b tr x' f -> fs_sim fs fs' -> forall fuel, length x < fuel ->
    exists tr', body_exec p fuel minor fs' x = Ok (b, tr', f) x' /\ fs_sim tr tr'.
  Proof.
    intros H Hs. unfold body_exec.
    pose proof (field_values_sim s_transfer_encoding _ _ Hs) as Vte.
    pose proof (field_values_sim s_content_length _ _ Hs) as Vcl.
    pose proof (map_sq_nil _ _ Vte) as Nte. pose proof (map_sq_nil _ _ Vcl) as Ncl.
    destruct H as [x body tr x' Hte Hne Hall Hlast Hcl H10 Hoth Hcp HCq HC
                  |x n body x' Hte Hne Hall Heq Hdup Hx Hlen
                  |x Hte Hcl]; intros fuel Hlt; try subst x; try subst n.
    - assert (Els : map sq (list_elems (field_values s_transfer_encoding fs)) =
                    map sq (list_elems (field_values s_transfer_encoding fs'))).
      { rewrite <- (list_elems_sq (field_values s_transfer_encoding fs)),
                <- (list_elems_sq (field_values s_transfer_encoding fs')), Vte. reflexivity. }
      pose proof (map_sq_coding _ _ Els) as Cn.
      pose proof (map_sq_Forall _ _ _ Cl_transfer_coding Els Hall) as Hall'.
      assert (Hne' : list_elems (field_values s_transfer_encoding fs') <> []).
      { intros E. apply Hne. apply (map_sq_nil _ _ Els). exact E. }
      assert (Hte' : field_values s_transfer_encoding fs' <> []) by (intros E; apply Hte, Nte, E).
      rewrite <- Cn in *. clear Cn.
      assert (Hforced : is_nil_list (field_values s_content_length fs') =
                        is_nil_list (field_values s_content_length fs)).
      { pose proof (map_sq_length _ _ Vcl) as L.
        destruct (field_values s_content_length fs), (field_values s_content_length fs');
          simpl in L; first [reflexivity|discriminate L]. }
      rewrite Hforced.
      destruct (field_values s_transfer_encoding fs') as [|e te] eqn:Ete; [congruence|].
      destruct (list_elems (e :: te)) as [|el els] eqn:Els'; [congruence|]. simpl is_nil_list. cbv iota.
      rewrite <- Els' in *.
      assert (Fa : forallb (matchb transfer_coding) (list_elems (e :: te)) = true).
      { apply forallb_forall. intros u Hu. apply matchb_spec. eapply Forall_forall; eauto. }
      rewrite Fa. rewrite Hlast. rewrite (proj2 (bytes_eqb_eq s_chunked s_chunked) eq_refl). simpl.
      assert (A1 : negb (is_nil_list (field_values s_content_length fs)) && negb (te_with_cl p) = false).
      { destruct (field_values s_content_length fs); [reflexivity|]. rewrite Hcl; [reflexivity|discriminate]. }
      rewrite A1.
      assert (A2 : (minor =? 0) && negb (te_in_http10 p) = false).
      { destruct (minor =? 0) eqn:M; [|reflexivity]. apply Nat.eqb_eq in M. rewrite H10; auto. }
      rewrite A2.
      assert (A3 : negb (bytes_list_eqb (map coding_name (list_elems (field_values s_transfer_encoding fs))) [s_chunked])
                   && negb (other_codings p) = false).
      { destruct (bytes_list_eqb _ _) eqn:E; [reflexivity|]. rewrite Hoth; [reflexivity|].
        intros Heq. apply bytes_list_eqb_eq in Heq. congruence. }
      rewrite A3.
      assert (A4 : has_semi (last (list_elems (e :: te)) []) && negb (chunked_params p) = false).
      { rewrite <- (last_semi_sim _ _ Els). destruct (has_semi _) eqn:E; [|reflexivity]. rewrite Hcp; reflexivity. }
      rewrite A4.
      assert (A5 : existsb comp_param (list_elems (e :: te)) && negb (comp_params p) = false).
      { rewrite <- (comp_param_sim _ _ Els). destruct (existsb _ _) eqn:E; [|reflexivity]. rewrite HCq; reflexivity. }
      rewrite A5.
      destruct (chunk_loop_complete _ _ _ _ HC fuel Hlt) as (tr' & E' & Ht). rewrite E'.
      exists tr'. split; [reflexivity|exact Ht].
    - assert (Hte' : field_values s_transfer_encoding fs' = []) by (apply Nte; exact Hte).
      rewrite Hte'.
      assert (Hns : Forall (fun e => ~ In SP e) (cl_elems (field_values s_content_length fs))).
      { eapply Forall_impl; [|exact Hall]. intros e He. apply nsp_not_In.
        exact (alpha_ok_sound _ _ _ nsp_content_length He). }
      assert (Ecl : cl_elems (field_values s_content_length fs') = cl_elems (field_values s_content_length fs)).
      { assert (Mcl : map sq (cl_elems (field_values s_content_length fs)) =
                      map sq (cl_elems (field_values s_content_length fs'))).
        { rewrite <- (cl_elems_sq (field_values s_content_length fs)),
                  <- (cl_elems_sq (field_values s_content_length fs')), Vcl. reflexivity. }
        exact (map_sq_nosp _ _ Mcl Hns). }
      assert (Lp : length (cl_pieces (field_values s_content_length fs')) =
                   length (cl_pieces (field_values s_content_length fs))).
      { apply map_sq_length. rewrite <- !cl_pieces_sq, Vcl. reflexivity. }
      destruct (field_values s_content_length fs') as [|e cl] eqn:Ecl0.
      { exfalso. apply Hne. rewrite <- Ecl. reflexivity. }
      rewrite Ecl. clear Ecl0 Ecl.
      destruct (field_values s_content_length fs) as [|e0 cl0] eqn:Ecl1; [exfalso; apply Hne; reflexivity|].
      destruct (cl_elems (e0 :: cl0)) as [|el els] eqn:Els; [congruence|]. simpl is_nil_list. cbv iota.
      rewrite <- Els in *.
      assert (Fa : forallb (matchb content_length) (cl_elems (e0 :: cl0)) = true).
      { apply forallb_forall. intros u Hu. apply matchb_spec. eapply Forall_forall; eauto. }
      rewrite Fa. simpl negb. cbv iota.
      assert (Hn : decimal_value (hd [] (cl_elems (e0 :: cl0))) = length body).
      { rewrite Els. simpl. eapply Forall_forall in Heq; [exact Heq|]. rewrite Els. left; auto. }
      rewrite Hn.
      assert (Fb : forallb (fun e1 => decimal_value e1 =? length body) (cl_elems (e0 :: cl0)) = true).
      { apply forallb_forall. intros u Hu. apply Nat.eqb_eq. eapply Forall_forall in Heq; eauto. }
      rewrite Fb. simpl negb. cbv iota.
      assert (D : (1 <? length (cl_pieces (e :: cl))) && negb (cl_duplicates p) = false).
      { destruct (1 <? _) eqn:L; [|reflexivity]. apply Nat.ltb_lt in L. rewrite Lp in L. rewrite Hdup; auto. }
      rewrite D. rewrite length_app.
      assert (L : (length body + length x' <? length body) = false) by (apply Nat.ltb_ge; lia).
      rewrite L. rewrite firstn_app, firstn_all, Nat.sub_diag, skipn_app, skipn_all, Nat.sub_diag.
      simpl. rewrite app_nil_r. exists []. split; [reflexivity|constructor].
    - rewrite (proj1 Nte Hte), (proj1 Ncl Hcl). exists []. split; [reflexivity|constructor].
  Qed.

  Lemma framing_exec_complete minor fs fs' x f :
    Framing p minor fs f -> fs_sim fs fs' ->
    framing_exec p minor fs' x = Ok ([], [], f) x.
  Proof.
    intros H Hs. unfold framing_exec.
    pose proof (field_values_sim s_transfer_encoding _ _ Hs) as Vte.
    pose proof (field_values_sim s_content_length _ _ Hs) as Vcl.
    pose proof (map_sq_nil _ _ Vte) as Nte. pose proof (map_sq_nil _ _ Vcl) as Ncl.
    destruct H as [Hte Hne Hall Hlast Hcl H10 Hoth Hcp HC
                  |n Hte Hne Hall Heq Hdup
                  |Hte Hcl].
    - assert (Els : map sq (list_elems (field_values s_transfer_encoding fs)) =
                    map sq (list_elems (field_values s_transfer_encoding fs'))).
      { rewrite <- (list_elems_sq (field_values s_transfer_encoding fs)),
                <- (list_elems_sq (field_values s_transfer_encoding fs')), Vte. reflexivity. }
      pose proof (map_sq_coding _ _ Els) as Cn.
      pose proof (map_sq_Forall _ _ _ Cl_transfer_coding Els Hall) as Hall'.
      assert (Hne' : list_elems (field_values s_transfer_encoding fs') <> []).
      { intros E. apply Hne. apply (map_sq_nil _ _ Els). exact E. }
      assert (Hte' : field_values s_transfer_encoding fs' <> []) by (intros E; apply Hte, Nte, E).
      rewrite <- Cn in *. clear Cn.
      assert (Hforced : is_nil_list (field_values s_content_length fs') =
                        is_nil_list (field_values s_content_length fs)).
      { pose proof (map_sq_length _ _ Vcl) as L.
        destruct (field_values s_content_length fs), (field_values s_content_length fs');
          simpl in L; first [reflexivity|discriminate L]. }
      rewrite Hforced.
      destruct (field_values s_transfer_encoding fs') as [|e te] eqn:Ete; [congruence|].
      destruct (list_elems (e :: te)) as [|el els] eqn:Els'; [congruence|]. simpl is_nil_list. cbv iota.
      rewrite <- Els' in *.
      assert (Fa : forallb (matchb transfer_coding) (list_elems (e :: te)) = true).
      { apply forallb_forall. intros u Hu. apply matchb_spec. eapply Forall_forall; eauto. }
      rewrite Fa. rewrite Hlast. rewrite (proj2 (bytes_eqb_eq s_chunked s_chunked) eq_refl). simpl.
      assert (A1 : negb (is_nil_list (field_values s_content_length fs)) && negb (te_with_cl p) = false).
      { destruct (field_values s_content_length fs); [reflexivity|]. rewrite Hcl; [reflexivity|discriminate]. }
      rewrite A1.
      assert (A2 : (minor =? 0) && negb (te_in_http10 p) = false).
      { destruct (minor =? 0) eqn:M; [|reflexivity]. apply Nat.eqb_eq in M. rewrite H10; auto. }
      rewrite A2.
      assert (A3 : negb (bytes_list_eqb (map coding_name (list_elems (field_values s_transfer_encoding fs))) [s_chunked])
                   && negb (other_codings p) = false).
      { destruct (bytes_list_eqb _ _) eqn:E; [reflexivity|]. rewrite Hoth; [reflexivity|].
        intros Heq. apply bytes_list_eqb_eq in Heq. congruence. }
      rewrite A3.
      assert (A4 : has_semi (last (list_elems (e :: te)) []) && negb (chunked_params p) = false).
      { rewrite <- (last_semi_sim _ _ Els). destruct (has_semi _) eqn:E; [|reflexivity]. rewrite Hcp; reflexivity. }
      rewrite A4.
      assert (A5 : existsb comp_param (list_elems (e :: te)) && negb (comp_params p) = false).
      { rewrite <- (comp_param_sim _ _ Els). destruct (existsb _ _) eqn:E; [|reflexivity]. rewrite HC; reflexivity. }
      rewrite A5. reflexivity.
    - assert (Hte' : field_values s_transfer_encoding fs' = []) by (apply Nte; exact Hte).
      rewrite Hte'.
      assert (Hns : Forall (fun e => ~ In SP e) (cl_elems (field_values s_content_length fs))).
      { eapply Forall_impl; [|exact Hall]. intros e He. apply nsp_not_In.
        exact (alpha_ok_sound _ _ _ nsp_content_length He). }
      assert (Ecl : cl_elems (field_values s_content_length fs') = cl_elems (field_values s_content_length fs)).
      { assert (Mcl : map sq (cl_elems (field_values s_content_length fs)) =
                      map sq (cl_elems (field_values s_content_length fs'))).
        { rewrite <- (cl_elems_sq (field_values s_content_length fs)),
                  <- (cl_elems_sq (field_values s_content_length fs')), Vcl. reflexivity. }
        exact (map_sq_nosp _ _ Mcl Hns). }
      assert (Lp : length (cl_pieces (field_values s_content_length fs')) =
                   length (cl_pieces (field_values s_content_length fs))).
      { apply map_sq_length. rewrite <- !cl_pieces_sq, Vcl. reflexivity. }
      destruct (field_values s_content_length fs') as [|e cl] eqn:Ecl0.
      { exfalso. apply Hne. rewrite <- Ecl. reflexivity. }
      rewrite Ecl. clear Ecl0 Ecl.
      destruct (field_values s_content_length fs) as [|e0 cl0] eqn:Ecl1; [exfalso; apply Hne; reflexivity|].
      destruct (cl_elems (e0 :: cl0)) as [|el els] eqn:Els; [congruence|]. simpl is_nil_list. cbv iota.
      rewrite <- Els in *.
      assert (Fa : forallb (matchb content_length) (cl_elems (e0 :: cl0)) = true).
      { apply forallb_forall. intros u Hu. apply matchb_spec. eapply Forall_forall; eauto. }
      rewrite Fa. simpl negb. cbv iota.
      assert (Hn : decimal_value (hd [] (cl_elems (e0 :: cl0))) = n).
      { rewrite Els. simpl. eapply Forall_forall in Heq; [exact Heq|]. rewrite Els. left; auto. }
      rewrite Hn.
      assert (Fb : forallb (fun e1 => decimal_value e1 =? n) (cl_elems (e0 :: cl0)) = true).
      { apply forallb_forall. intros u Hu. apply Nat.eqb_eq. eapply Forall_forall in Heq; eauto. }
      rewrite Fb. simpl negb. cbv iota.
      assert (D : (1 <? length (cl_pieces (e :: cl))) && negb (cl_duplicates p) = false).
      { destruct (1 <? _) eqn:L; [|reflexivity]. apply Nat.ltb_lt in L. rewrite Lp in L. rewrite Hdup; auto. }
      rewrite D. reflexivity.
    - rewrite (proj1 Nte Hte), (proj1 Ncl Hcl). reflexivity.
  Qed.

  Lemma fields_pre_ok pos n : forall cur first x fs x',
    fields_loop p pos n cur first x = Ok fs x' -> exists z, fs = fields_pre p pos n cur first x ++ z.
  Proof.
    induction n as [|n IH]; intros cur first x fs x' H; cbn [fields_loop fields_pre] in H |- *; [discriminate|].
    destruct (pline p pos x) as [[|b c] x1| |]; [|
      |discriminate|destruct (name_dead x); discriminate].
    { destruct (flush p pos cur) as [o|]; [|discriminate]. injection H as <- _. exists o. reflexivity. }
    repeat match goal with
      | H : (if ?b then _ else _) = Ok _ _ |- _ => destruct b
      | H : (match ?t with _ => _ end) = Ok _ _ |- _ => destruct t
      | H : Err _ = Ok _ _ |- _ => discriminate H
      end;
    try (apply res_map_ok in H as [fs1 [H ->]];
         destruct (IH _ _ _ _ _ H) as [z ->]; exists z; rewrite app_assoc; reflexivity);
    exact (IH _ _ _ _ _ H).
  Qed.

  Lemma head_pre_ok n : forall x rl fs x1, head_loop p n x = Ok (rl, fs) x1 ->
    exists fs0 z, head_pre p n x = Some (rl, fs0) /\ fs = fs0 ++ z.
  Proof.
    induction n as [|n IH]; intros x rl fs x1 H; cbn [head_loop head_pre] in H |- *; [discriminate|].
    destruct (pline p PStart x) as [[|b c] x2| |]; [| |discriminate|destruct (start_dead x); discriminate].
    - destruct (skip_leading_empty p); [exact (IH _ _ _ _ H)|discriminate].
    - destruct (reqline_exec p (b :: c)) as [rl'|]; [|discriminate].
      apply res_map_ok in H as [fs' [H Heq]]. injection Heq as <- <-.
      destruct (fields_pre_ok _ _ _ _ _ _ _ H) as [z ->]. eauto.
  Qed.

  Lemma early_core_ok n x r x' : exec_core p n x = Ok r x' -> early p n x = None.
  Proof.
    unfold exec_core, early.
    destruct (head_loop p n x) as [[[[m t] [maj minor]] fs] x1| | |] eqn:Hh; try discriminate.
    destruct (head_pre_ok _ _ _ _ _ Hh) as (fs0 & z & -> & ->).
    destruct (negb (maj =? 1)); [discriminate|]. destruct (negb (target_ok p m t)); [discriminate|].
    destruct (negb (host_ok minor (fs0 ++ z))) eqn:Ho; [discriminate|].
    destruct (negb (conn_noctl (fs0 ++ z))) eqn:Co; [discriminate|]. intros _.
    apply negb_false_iff in Ho, Co. rewrite conn_noctl_app in Co. apply andb_true_iff in Co as [Co _].
    destruct (host_bad fs0) eqn:Hb; [rewrite (host_bad_not_ok minor _ (host_bad_app _ z Hb)) in Ho; discriminate|].
    rewrite Co. reflexivity.
  Qed.

  Theorem exec_fuel_complete x r x' close :
    Req p x r x' close -> forall n, length x < n ->
    exists r' close', exec_fuel p n x = Ok (r', close') x' /\ req_sim r r'.
  Proof.
    intros H n Hlt. cut (exists r' close', exec_core p n x = Ok (r', close') x' /\ req_sim r r').
    { intros (r' & c' & E & Hs). exists r', c'. unfold exec_fuel. rewrite (early_core_ok _ _ _ _ E). auto. }
    inversion H as [x0 m t maj minor fs x1 body tr x0' forced c Hh Hmaj Htg Hho Hco Hb Hc]; subst.
    unfold exec_core. destruct (head_loop_complete _ _ _ _ Hh n Hlt) as (fs' & Eh & Hs). rewrite Eh. simpl.
    rewrite Htg. simpl.
    assert (Hho' : host_ok minor fs' = true).
    { unfold host_ok in *. pose proof (field_values_sim s_host _ _ Hs) as V.
      rewrite <- (map_sq_length _ _ V), <- (map_sq_forallb _ _ _ (Cl_spfree _ nsp_host_value) V). exact Hho. }
    rewrite Hho'. simpl.
    rewrite (conn_noctl_sim _ _ Hs), Hco. simpl.
    pose proof (Head_length _ _ _ _ _ Hh).
    unfold req_body_exec. unfold ReqBody in Hb. destruct (bytes_eqb m s_CONNECT).
    - destruct Hb as (-> & -> & -> & Hf). rewrite (framing_exec_complete _ _ _ _ _ Hf Hs). simpl.
      eexists. eexists. split; [reflexivity|]. repeat split; auto; constructor.
    - destruct (body_exec_complete _ _ _ _ _ _ _ _ Hb Hs n) as (tr' & Eb & Ht); [lia|]. rewrite Eb. simpl.
      eexists. eexists. split; [reflexivity|]. repeat split; auto.
  Qed.
End Complete.
