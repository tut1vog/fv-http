(** * Soundness of the executable layer: whatever [spec p] accepts is
    related by [Req p]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Facts.
Import ListNotations.

Lemma res_map_ok {A B} (f : A -> B) r b x :
  res_map f r = Ok b x -> exists a, r = Ok a x /\ b = f a.
Proof. destruct r; simpl; intros H; inversion H; subst; eauto. Qed.

Lemma is_nil_true (u : bytes) : is_nil u = true -> u = [].
Proof. destruct u; simpl; congruence. Qed.

Lemma is_nil_list_true {A} (l : list A) : is_nil_list l = true -> l = [].
Proof. destruct l; simpl; congruence. Qed.

Lemma span_forall P u l r : span P u = (l, r) -> Forall (fun b => P b = true) l.
Proof.
  revert l r; induction u as [|b u IH]; intros l r H; simpl in H.
  - inversion H; constructor.
  - destruct (P b) eqn:E; [|inversion H; constructor].
    destruct (span P u) as [l' r'] eqn:E2. inversion H; subst. constructor; eauto.
Qed.

Lemma bytes_list_eqb_eq l1 l2 : bytes_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  revert l2; induction l1 as [|u l1 IH]; intros [|v l2]; simpl; try (split; congruence).
  rewrite andb_true_iff, bytes_eqb_eq, IH. split; [intros [-> ->]; auto|intros H; inversion H; auto].
Qed.

Lemma lws_star w : Forall (fun b => is_lenient_ws b = true) w -> matches (RStar lenient_ws) w.
Proof. apply charclass_star_of. Qed.

Section Sound.
  Variable p : Profile.

  Lemma fields_loop_sound pos n : forall cur first x fs x',
    fields_loop p pos n cur first x = Ok fs x' -> Fields p pos cur first x fs x'.
  Proof.
    induction n as [|n IH]; intros cur first x fs x' H; cbn [fields_loop] in H; [discriminate|].
    destruct (pline p pos x) as [c x1| |] eqn:E; try discriminate; try (match goal with H : (if ?b then _ else _) = _ |- _ => destruct b; discriminate H end).
    destruct c as [|b c].
    - destruct (flush p pos cur) eqn:Ef; inversion H; subst. eapply F_end; eauto.
    - destruct (is_sp_htab b) eqn:Ews.
      + destruct cur as [[n0 r]|].
        * destruct (unfold_obs_fold p pos) eqn:U; [|discriminate].
          eapply (F_obs_fold p pos _ _ _ _ _ _ _ 0); eauto.
        * destruct (first && consume_ws_lines p) eqn:F; [|discriminate].
          apply andb_true_iff in F as [-> Hc]. eapply F_ws_line; eauto.
      + destruct (split_first COLON (b :: c)) as [[n0 r]|] eqn:Es; [|discriminate].
        destruct (matchb field_name n0) eqn:Em.
        * destruct (flush p pos cur) eqn:Ef; [|discriminate].
          apply res_map_ok in H as [fs0 [Hr ->]].
          apply split_first_spec in Es. rewrite Es in E.
          eapply F_field; eauto. apply matchb_spec; auto.
        * destruct (ws_colon_at p pos && ws_name_ok n0) eqn:Ww; [|discriminate].
          apply andb_true_iff in Ww as [Wc Wn].
          destruct (flush p pos cur) eqn:Ef; [|discriminate].
          apply res_map_ok in H as [fs0 [Hr ->]].
          apply split_first_spec in Es.
          unfold ws_name_ok in Wn. rewrite !andb_true_iff in Wn. destruct Wn as [[[Wm Wne] Wf] We].
          apply bytes_eqb_eq in We.
          rewrite Es, <- We, <- app_assoc in E.
          eapply (F_field_ws p pos cur first x x1 (rtrim n0) (skipn (length (rtrim n0)) n0) r); eauto.
          -- apply matchb_spec; auto.
          -- destruct (skipn (length (rtrim n0)) n0); [discriminate|congruence].
  Qed.

  Lemma reqline_exec_sound c rl : reqline_exec p c = Some rl -> ReqLine p c rl.
  Proof.
    unfold reqline_exec.
    destruct (span is_lenient_ws c) as [w0 r0] eqn:S0.
    destruct (span not_lws r0) as [m r1] eqn:S1.
    destruct (span is_lenient_ws r1) as [w1 r2] eqn:S2.
    destruct (span not_lws r2) as [t r3] eqn:S3.
    destruct (span is_lenient_ws r3) as [w2 r4] eqn:S4.
    destruct (span not_lws r4) as [v r5] eqn:S5.
    destruct (span is_lenient_ws r5) as [w3 r6] eqn:S6.
    pose proof (span_spec _ _ _ _ S0). pose proof (span_spec _ _ _ _ S1).
    pose proof (span_spec _ _ _ _ S2). pose proof (span_spec _ _ _ _ S3).
    pose proof (span_spec _ _ _ _ S4). pose proof (span_spec _ _ _ _ S5).
    pose proof (span_spec _ _ _ _ S6). subst.
    destruct (_ && _) eqn:B; intros H; inversion H; subst; clear H.
    repeat rewrite andb_true_iff in B.
    destruct B as [[[[[[Hn Hm] Ht] Hv] Hw1] Hw2] Hl].
    apply is_nil_true in Hn; subst. rewrite app_nil_r.
    apply matchb_spec in Hm, Ht, Hv, Hw1, Hw2.
    apply orb_true_iff in Hl as [Hl|Hs].
    - apply RL_lenient; auto; apply lws_star; eapply span_forall; eauto.
    - repeat rewrite andb_true_iff in Hs. destruct Hs as [[[H0 H1] H2] H3].
      apply is_nil_true in H0, H3. apply bytes_eqb_eq in H1, H2. subst.
      simpl. rewrite app_nil_r. apply RL_strict; auto.
  Qed.

  Lemma head_loop_sound n : forall x rl fs x',
    head_loop p n x = Ok (rl, fs) x' -> Head p x rl fs x'.
  Proof.
    induction n as [|n IH]; intros x rl fs x' H; cbn [head_loop] in H; [discriminate|].
    destruct (pline p PStart x) as [c x1| |] eqn:E; try discriminate; try (match goal with H : (if ?b then _ else _) = _ |- _ => destruct b; discriminate H end).
    destruct c as [|b c].
    - destruct (skip_leading_empty p) eqn:Sk; [|discriminate]. eapply H_skip_empty; eauto.
    - destruct (reqline_exec p (b :: c)) as [rl0|] eqn:R; [|discriminate].
      apply res_map_ok in H as [fs0 [Hr Heq]]. inversion Heq; subst.
      eapply H_start; eauto using reqline_exec_sound, fields_loop_sound.
  Qed.

  Lemma chunk_loop_sound n : forall x d tr x',
    chunk_loop p n x = Ok (d, tr) x' -> Chunked p x d tr x'.
  Proof.
    induction n as [|n IH]; intros x d tr x' H; cbn [chunk_loop] in H; [discriminate|].
    destruct (line false (bare_cr_chunk p) x) as [c x1| |] eqn:E; try discriminate; try (match goal with H : (if ?b then _ else _) = _ |- _ => destruct b; discriminate H end).
    destruct (span is_hexdig c) as [hs ext] eqn:Sp.
    pose proof (span_spec _ _ _ _ Sp); subst c.
    destruct (matchb chunk_size hs && matchb chunk_ext ext) eqn:G; simpl in H; [|discriminate].
    apply andb_true_iff in G as [G1 G2]. apply matchb_spec in G1, G2.
    destruct (hex_value hs =? 0) eqn:Z.
    - destruct (matchb zeros hs) eqn:Hz; [|discriminate].
      apply res_map_ok in H as [tr0 [Hr Heq]]. inversion Heq; subst.
      eapply C_last; eauto using fields_loop_sound. apply matchb_spec; auto.
    - apply Nat.eqb_neq in Z.
      destruct (length x1 <? hex_value hs + 2) eqn:L; [destruct (_ && _); discriminate|].
      apply Nat.ltb_ge in L.
      destruct (skipn (hex_value hs) x1) as [|b1 [|b2 x2]] eqn:Sk; try discriminate.
      destruct (byte_eqb b1 CR && byte_eqb b2 LF) eqn:Crlf; [|discriminate].
      apply andb_true_iff in Crlf as [C1 C2]. apply byte_eqb_eq in C1, C2. subst.
      apply res_map_ok in H as [[d0 tr0] [Hr Heq]]. inversion Heq; subst.
      eapply C_chunk; eauto; [lia| |].
      + rewrite length_firstn. lia.
      + rewrite <- Sk. symmetry. apply firstn_skipn.
  Qed.

  Lemma body_exec_sound fuel minor fs x b tr x' f :
    body_exec p fuel minor fs x = Ok (b, tr, f) x' -> Body p minor fs x b tr x' f.
  Proof.
    unfold body_exec.
    destruct (field_values s_transfer_encoding fs) as [|e te] eqn:Ete.
    - destruct (field_values s_content_length fs) as [|e cl] eqn:Ecl.
      + intros H; inversion H; subst. apply B_none; auto.
      + set (els := cl_elems (e :: cl)).
        destruct (is_nil_list els) eqn:N; [discriminate|].
        destruct (negb (forallb (matchb content_length) els)) eqn:F; [discriminate|].
        set (n := decimal_value (hd [] els)).
        destruct (negb (forallb (fun e0 => decimal_value e0 =? n) els)) eqn:F2; [discriminate|].
        destruct ((1 <? length (cl_pieces (e :: cl))) && negb (cl_duplicates p)) eqn:D; [discriminate|].
        destruct (length x <? n) eqn:L; [discriminate|].
        intros H; inversion H; subst.
        apply negb_false_iff in F, F2. apply Nat.ltb_ge in L.
        apply (B_length _ _ _ _ n); try rewrite Ecl; fold els.
        * exact Ete.
        * intros Hc. rewrite Hc in N. discriminate.
        * apply Forall_forall. intros u Hu. apply matchb_spec.
          eapply forallb_forall in F; eauto.
        * apply Forall_forall. intros u Hu. apply Nat.eqb_eq.
          eapply forallb_forall in F2; eauto.
        * intros Hl. destruct (cl_duplicates p); auto.
          apply Nat.ltb_lt in Hl. rewrite Hl in D. discriminate.
        * symmetry. apply firstn_skipn.
        * rewrite length_firstn. lia.
    - set (els := list_elems (e :: te)).
      destruct (is_nil_list els) eqn:N; [discriminate|].
      destruct (negb (forallb (matchb transfer_coding) els)) eqn:F; [discriminate|].
      destruct (negb (bytes_eqb (last (map coding_name els) []) s_chunked)) eqn:Ch; [discriminate|].
      destruct (negb (is_nil_list (field_values s_content_length fs)) && negb (te_with_cl p)) eqn:TC;
        [discriminate|].
      destruct ((minor =? 0) && negb (te_in_http10 p)) eqn:H10; [discriminate|].
      destruct (negb (bytes_list_eqb (map coding_name els) [s_chunked]) && negb (other_codings p)) eqn:Oc;
        [discriminate|].
      destruct (has_semi (last els []) && negb (chunked_params p)) eqn:Cp; [discriminate|].
      destruct (existsb comp_param els && negb (comp_params p)) eqn:Cq; [discriminate|].
      intros H. apply res_map_ok in H as [[b0 tr0] [Hr Heq]]. inversion Heq; subst.
      apply negb_false_iff in F, Ch. apply bytes_eqb_eq in Ch.
      apply B_chunked; rewrite ?Ete; fold els.
      + discriminate.
      + intros Hc. rewrite Hc in N. discriminate.
      + apply Forall_forall. intros u Hu. apply matchb_spec. eapply forallb_forall in F; eauto.
      + exact Ch.
      + intros Hc. destruct (field_values s_content_length fs); [congruence|].
        destruct (te_with_cl p); simpl in TC; congruence.
      + intros ->. destruct (te_in_http10 p); simpl in H10; congruence.
      + intros Hne. destruct (other_codings p); auto.
        destruct (bytes_list_eqb (map coding_name els) [s_chunked]) eqn:E; [|simpl in Oc; discriminate].
        apply bytes_list_eqb_eq in E. contradiction.
      + intros Hs. destruct (chunked_params p); auto. rewrite Hs in Cp. discriminate.
      + intros Hs. destruct (comp_params p); auto. rewrite Hs in Cq. discriminate.
      + eapply chunk_loop_sound; eauto.
  Qed.

  Lemma framing_exec_sound minor fs x b tr x' f :
    framing_exec p minor fs x = Ok (b, tr, f) x' -> b = [] /\ tr = [] /\ x' = x /\ Framing p minor fs f.
  Proof.
    unfold framing_exec.
    destruct (field_values s_transfer_encoding fs) as [|e te] eqn:Ete.
    - destruct (field_values s_content_length fs) as [|e cl] eqn:Ecl.
      + intros H; inversion H; subst. repeat split; auto. apply FR_none; auto.
      + set (els := cl_elems (e :: cl)).
        destruct (is_nil_list els) eqn:N; [discriminate|].
        destruct (negb (forallb (matchb content_length) els)) eqn:F; [discriminate|].
        set (n := decimal_value (hd [] els)).
        destruct (negb (forallb (fun e0 => decimal_value e0 =? n) els)) eqn:F2; [discriminate|].
        destruct ((1 <? length (cl_pieces (e :: cl))) && negb (cl_duplicates p)) eqn:D; [discriminate|].
        intros H; inversion H; subst. repeat split; auto.
        apply negb_false_iff in F, F2.
        apply (FR_length _ _ _ n); try rewrite Ecl; fold els.
        * exact Ete.
        * intros Hc. rewrite Hc in N. discriminate.
        * apply Forall_forall. intros u Hu. apply matchb_spec.
          eapply forallb_forall in F; eauto.
        * apply Forall_forall. intros u Hu. apply Nat.eqb_eq.
          eapply forallb_forall in F2; eauto.
        * intros Hl. destruct (cl_duplicates p); auto.
          apply Nat.ltb_lt in Hl. rewrite Hl in D. discriminate.
    - set (els := list_elems (e :: te)).
      destruct (is_nil_list els) eqn:N; [discriminate|].
      destruct (negb (forallb (matchb transfer_coding) els)) eqn:F; [discriminate|].
      destruct (negb (bytes_eqb (last (map coding_name els) []) s_chunked)) eqn:Ch; [discriminate|].
      destruct (negb (is_nil_list (field_values s_content_length fs)) && negb (te_with_cl p)) eqn:TC;
        [discriminate|].
      destruct ((minor =? 0) && negb (te_in_http10 p)) eqn:H10; [discriminate|].
      destruct (negb (bytes_list_eqb (map coding_name els) [s_chunked]) && negb (other_codings p)) eqn:Oc;
        [discriminate|].
      destruct (has_semi (last els []) && negb (chunked_params p)) eqn:Cp; [discriminate|].
      destruct (existsb comp_param els && negb (comp_params p)) eqn:Cq; [discriminate|].
      intros H; inversion H; subst. repeat split; auto.
      apply negb_false_iff in F, Ch.
      apply FR_chunked; rewrite ?Ete; fold els.
      + discriminate.
      + intros Hc. rewrite Hc in N. discriminate.
      + apply Forall_forall. intros u Hu. apply matchb_spec. eapply forallb_forall in F; eauto.
      + apply bytes_eqb_eq in Ch. exact Ch.
      + intros Hne. destruct (te_with_cl p); auto.
        destruct (field_values s_content_length fs); [contradiction|]. simpl in TC. discriminate.
      + intros ->. destruct (te_in_http10 p); simpl in H10; congruence.
      + intros Hne. destruct (other_codings p); auto.
        destruct (bytes_list_eqb (map coding_name els) [s_chunked]) eqn:E; [|simpl in Oc; discriminate].
        apply bytes_list_eqb_eq in E. contradiction.
      + intros Hs. destruct (chunked_params p); auto. rewrite Hs in Cp. discriminate.
      + intros Hs. destruct (comp_params p); auto. rewrite Hs in Cq. discriminate.
  Qed.

  Lemma req_body_exec_sound fuel m minor fs x b tr x' f :
    req_body_exec p fuel m minor fs x = Ok (b, tr, f) x' -> ReqBody p m minor fs x b tr x' f.
  Proof.
    unfold req_body_exec, ReqBody. destruct (bytes_eqb m s_CONNECT).
    - apply framing_exec_sound.
    - apply body_exec_sound.
  Qed.

  Theorem exec_fuel_sound n x r close x' :
    exec_fuel p n x = Ok (r, close) x' -> Req p x r x' close.
  Proof.
    unfold exec_fuel. destruct (early p n x); [discriminate|]. unfold exec_core.
    destruct (head_loop p n x) as [[[[m t] [maj minor]] fs] x1| | |] eqn:Hh; try discriminate.
    destruct (negb (maj =? 1)) eqn:Mj; [discriminate|].
    destruct (negb (target_ok p m t)) eqn:Tg; [discriminate|].
    destruct (negb (host_ok minor fs)) eqn:Ho; [discriminate|].
    destruct (negb (conn_noctl fs)) eqn:Co; [discriminate|].
    intros H. apply res_map_ok in H as [[[b tr] f] [Hb Heq]]. inversion Heq; subst.
    apply negb_false_iff in Mj, Tg, Ho, Co. apply Nat.eqb_eq in Mj. subst.
    econstructor; eauto using head_loop_sound, req_body_exec_sound.
    intros Hc. apply orb_false_iff in Hc as [-> Hp]. split; auto. apply negb_false_iff; auto.
  Qed.

  Lemma Head_start x rl fs x' : Head p x rl fs x' -> exists x1, ReqStart p x rl x1.
  Proof.
    induction 1 as [x x1 rl fs x' Hs E _ [x2 IH]|x c x1 rl fs x' E Hr _].
    - exists x2. eapply RS_skip; eauto.
    - exists x1. eapply RS_line; eauto.
  Qed.

  Lemma head_pre_sound n x rl fs : head_pre p n x = Some (rl, fs) -> exists x1, ReqStart p x rl x1.
  Proof.
    revert x; induction n as [|n IH]; intros x H; cbn [head_pre] in H; [discriminate|].
    destruct (pline p PStart x) as [[|b c] x1| |] eqn:E; try discriminate.
    - destruct (skip_leading_empty p) eqn:Sk; [|discriminate].
      destruct (IH _ H) as [x' Hs]. exists x'. eapply RS_skip; eauto.
    - destruct (reqline_exec p (b :: c)) as [rl'|] eqn:R; [|discriminate].
      injection H as <- _. exists x1. eapply RS_line; [exact E|]. apply reqline_exec_sound. exact R.
  Qed.
End Sound.
