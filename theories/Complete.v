(** * Completeness of the executable layer: whatever [Req p] relates, the
    parser for [p] accepts with the same request boundary. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Facts Sound.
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

Section Complete.
  Variable p : Profile.

  Lemma fields_loop_complete pos cur first x fs x' :
    Fields p pos cur first x fs x' ->
    forall n, length x < n -> fields_loop p pos n cur first x = Ok fs x'.
  Proof.
    induction 1 as [cur first x x' o E Ef
                   |cur first x x1 n0 r o fs x' E Hn Ef HF IH
                   |x x1 b c fs x' Hc E Hb HF IH
                   |first x x1 n0 r b c fs x' U E Hb HF IH];
      intros [|n] Hlt; try lia; cbn [fields_loop]; rewrite E.
    - rewrite Ef. reflexivity.
    - llen E.
      pose proof (alpha_ok_sound _ _ _ token_not_colon Hn) as Hcol.
      pose proof (alpha_ok_sound _ _ _ token_not_sp_htab Hn) as Hws.
      destruct n0 as [|b n1];
        [exfalso; eapply not_nullable_nonempty; [exact token_nn|exact Hn|reflexivity]|].
      simpl app. inversion Hws as [|? ? Hb0 _]; subst. unfold not_sp_htab in Hb0.
      apply negb_true_iff in Hb0. rewrite Hb0.
      change (b :: n1 ++ COLON :: r) with ((b :: n1) ++ COLON :: r).
      rewrite split_first_app.
      + apply matchb_spec in Hn. rewrite Hn, Ef.
        transitivity (res_map (fun fs => o ++ fs) (Ok fs x' : res (list field))); [|reflexivity].
        f_equal. apply IH. lia.
      + intros Hin. eapply Forall_forall in Hcol; [|exact Hin].
        unfold not_colon in Hcol. rewrite (proj2 (byte_eqb_eq COLON COLON) eq_refl) in Hcol. discriminate.
    - llen E. rewrite Hb, Hc. simpl. apply IH. lia.
    - llen E. rewrite Hb, U. apply IH. lia.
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
    Head p x rl fs x' -> forall n, length x < n -> head_loop p n x = Ok (rl, fs) x'.
  Proof.
    induction 1 as [x x1 rl fs x' Sk E H IH|x c x1 rl fs x' E Hr HF];
      intros [|n] Hlt; try lia; cbn [head_loop]; rewrite E;
      llen E.
    - rewrite Sk. apply IH. lia.
    - pose proof (ReqLine_nonempty _ _ Hr). destruct c as [|b c]; [congruence|].
      rewrite (reqline_exec_complete _ _ Hr).
      rewrite (fields_loop_complete _ _ _ _ _ _ HF n); [reflexivity|lia].
  Qed.

  Lemma chunk_loop_complete x d tr x' :
    Chunked p x d tr x' -> forall n, length x < n -> chunk_loop p n x = Ok (d, tr) x'.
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
      rewrite (fields_loop_complete _ _ _ _ _ _ HF n); [reflexivity|lia].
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
      rewrite (IH n); [|lia]. simpl. rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
      rewrite app_nil_r. reflexivity.
  Qed.

  Lemma body_exec_complete minor fs x b tr x' f :
    Body p minor fs x b tr x' f -> forall fuel, length x < fuel -> body_exec p fuel minor fs x = Ok (b, tr, f) x'.
  Proof.
    intros H. unfold body_exec.
    destruct H as [x body tr x' Hte Hne Hall Hlast Hcl H10 Hoth HC
                  |x n body x' Hte Hne Hall Heq Hdup Hx Hlen
                  |x Hte Hcl]; intros fuel Hlt; try subst x; try subst n.
    - destruct (field_values s_transfer_encoding fs) as [|e te] eqn:Ete; [congruence|].
      destruct (list_elems (e :: te)) as [|el els] eqn:Els; [congruence|]. simpl is_nil_list. cbv iota.
      rewrite <- Els in *.
      assert (Fa : forallb (matchb transfer_coding) (list_elems (e :: te)) = true).
      { apply forallb_forall. intros u Hu. apply matchb_spec. eapply Forall_forall; eauto. }
      rewrite Fa. rewrite Hlast. rewrite (proj2 (bytes_eqb_eq s_chunked s_chunked) eq_refl). simpl.
      assert (A1 : negb (is_nil_list (field_values s_content_length fs)) && negb (te_with_cl p) = false).
      { destruct (field_values s_content_length fs); [reflexivity|]. rewrite Hcl; [reflexivity|discriminate]. }
      rewrite A1.
      assert (A2 : (minor =? 0) && negb (te_in_http10 p) = false).
      { destruct (minor =? 0) eqn:M; [|reflexivity]. apply Nat.eqb_eq in M. rewrite H10; auto. }
      rewrite A2.
      assert (A3 : negb (bytes_list_eqb (map coding_name (list_elems (e :: te))) [s_chunked])
                   && negb (other_codings p) = false).
      { destruct (bytes_list_eqb _ _) eqn:E; [reflexivity|]. rewrite Hoth; [reflexivity|].
        intros Heq. apply bytes_list_eqb_eq in Heq. congruence. }
      rewrite A3.
      rewrite (chunk_loop_complete _ _ _ _ HC fuel Hlt). reflexivity.
    - rewrite Hte.
      destruct (field_values s_content_length fs) as [|e cl] eqn:Ecl; [exfalso; apply Hne; reflexivity|].
      destruct (cl_elems (e :: cl)) as [|el els] eqn:Els; [congruence|]. simpl is_nil_list. cbv iota.
      rewrite <- Els in *.
      assert (Fa : forallb (matchb content_length) (cl_elems (e :: cl)) = true).
      { apply forallb_forall. intros u Hu. apply matchb_spec. eapply Forall_forall; eauto. }
      rewrite Fa. simpl negb. cbv iota.
      assert (Hn : decimal_value (hd [] (cl_elems (e :: cl))) = length body).
      { rewrite Els. simpl. eapply Forall_forall in Heq; [exact Heq|]. rewrite Els. left; auto. }
      rewrite Hn.
      assert (Fb : forallb (fun e0 => decimal_value e0 =? length body) (cl_elems (e :: cl)) = true).
      { apply forallb_forall. intros u Hu. apply Nat.eqb_eq. eapply Forall_forall in Heq; eauto. }
      rewrite Fb. simpl negb. cbv iota.
      assert (D : (1 <? length (cl_elems (e :: cl))) && negb (cl_duplicates p) = false).
      { destruct (1 <? _) eqn:L; [|reflexivity]. apply Nat.ltb_lt in L. rewrite Hdup; auto. }
      rewrite D. rewrite length_app.
      assert (L : (length body + length x' <? length body) = false) by (apply Nat.ltb_ge; lia).
      rewrite L. rewrite firstn_app, firstn_all, Nat.sub_diag, skipn_app, skipn_all, Nat.sub_diag.
      simpl. rewrite app_nil_r. reflexivity.
    - rewrite Hte, Hcl. reflexivity.
  Qed.

  Theorem exec_fuel_complete x r x' close :
    Req p x r x' close -> forall n, length x < n -> exists close', exec_fuel p n x = Ok (r, close') x'.
  Proof.
    intros H n Hlt. inversion H as [x0 m t maj minor fs x1 body tr x0' forced c Hh Hmaj Hho Hb Hc]; subst.
    unfold exec_fuel. rewrite (head_loop_complete _ _ _ _ Hh n Hlt). simpl. rewrite Hho. simpl.
    pose proof (Head_length _ _ _ _ _ Hh).
    rewrite (body_exec_complete _ _ _ _ _ _ _ Hb n); [|lia]. simpl. eexists. reflexivity.
  Qed.
End Complete.
