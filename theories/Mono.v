(** * Monotonicity of the spec in the profile: more permissions, more
    accepted inputs. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec.
Import ListNotations.

Lemma profile_le_lenient p : profile_le p lenient.
Proof. repeat split; auto. Qed.

Lemma profile_le_lenient_req p : ws_colon p = false -> profile_le p lenient_req.
Proof. intros H. repeat split; auto. rewrite H. discriminate. Qed.

Lemma profile_le_strict p : profile_le strict p.
Proof. repeat split; simpl; discriminate. Qed.

Lemma next_line_mono b1 b2 x c x' :
  (b1 = true -> b2 = true) -> next_line b1 x = LOk c x' -> next_line b2 x = LOk c x'.
Proof.
  unfold next_line. intros Hb H. destruct (split_lf x) as [[raw z]|]; [|discriminate].
  destruct (strip_cr raw); [exact H|]. destruct b1; [rewrite Hb; auto|discriminate].
Qed.

(** ** Bare CR, NUL and CTL

    A profile that replaces bare CR (or NUL) by SP sees different line
    contents from one that does not.  Monotonicity still holds because a
    derivation that succeeds without the replacement never contains a CR
    (or NUL) where the replacement would change anything: every grammar
    that a line content must match excludes them, and the only lines that
    are not matched are consumed whitespace-preceded lines, whose first
    octet is SP or HTAB either way. *)

Definition crf (b : byte) : bool := negb (byte_eqb b CR).
Definition crfree (u : bytes) : Prop := Forall (fun b => crf b = true) u.
Definition nulf (b : byte) : bool := negb (byte_eqb b x00).

Lemma map_sub_id c t u : Forall (fun b => negb (byte_eqb b c) = true) u -> map (sub_byte c t) u = u.
Proof.
  induction 1 as [|b u Hb _ IH]; [reflexivity|]. simpl. rewrite IH. unfold sub_byte.
  destruct (byte_eqb b c); [discriminate|reflexivity].
Qed.

Lemma crfree_app u v : crfree (u ++ v) <-> crfree u /\ crfree v.
Proof. unfold crfree. rewrite Forall_app. tauto. Qed.

Lemma ltrim_split u : exists w, u = w ++ ltrim u /\ Forall (fun b => is_sp_htab b = true) w.
Proof.
  induction u as [|b u IH]; simpl.
  - exists []. auto.
  - destruct (is_sp_htab b) eqn:E.
    + destruct IH as (w & Hw & Hf). exists (b :: w). split; [simpl; congruence|constructor; auto].
    + exists []. auto.
Qed.

Lemma rtrim_split u : exists w, u = rtrim u ++ w /\ Forall (fun b => is_sp_htab b = true) w.
Proof.
  unfold rtrim. destruct (ltrim_split (rev u)) as (w & Hw & Hf). exists (rev w). split.
  - rewrite <- (rev_involutive u) at 1. rewrite Hw at 1. rewrite rev_app_distr. reflexivity.
  - apply Forall_rev; auto.
Qed.

Lemma sp_htab_not_cr b : is_sp_htab b = true -> crf b = true.
Proof.
  unfold crf. destruct (byte_eqb b CR) eqn:E; [|reflexivity].
  apply byte_eqb_eq in E. subst. discriminate.
Qed.

Lemma sp_htab_crfree w : Forall (fun b => is_sp_htab b = true) w -> crfree w.
Proof. apply Forall_impl. exact sp_htab_not_cr. Qed.

Lemma fold_crfree r b c k : crfree (rtrim r ++ repeat SP (S k) ++ ltrim (b :: c)) -> crfree r /\ crfree (b :: c).
Proof.
  intros H. apply crfree_app in H as [H1 H2]. apply crfree_app in H2 as [_ H3].
  destruct (rtrim_split r) as (w & Hw & Hf). destruct (ltrim_split (b :: c)) as (w' & Hw' & Hf').
  split.
  - rewrite Hw. apply crfree_app. split; [exact H1|apply sp_htab_crfree; exact Hf].
  - rewrite Hw'. apply crfree_app. split; [apply sp_htab_crfree; exact Hf'|exact H3].
Qed.

Lemma crfree_of r u : alpha_ok crf r = true -> matches r u -> crfree u.
Proof. apply alpha_ok_sound. Qed.

Lemma crf_field_name : alpha_ok crf field_name = true. Proof. vm_compute. reflexivity. Qed.
Lemma crf_flr : alpha_ok crf field_line_rest = true. Proof. vm_compute. reflexivity. Qed.
Lemma crf_flr_ctl : alpha_ok crf field_line_rest_ctl = true. Proof. vm_compute. reflexivity. Qed.
Lemma nulf_flr : alpha_ok nulf field_line_rest = true. Proof. vm_compute. reflexivity. Qed.
Lemma nulf_flr_ctl : alpha_ok nulf field_line_rest_ctl = true. Proof. vm_compute. reflexivity. Qed.
Lemma crf_method : alpha_ok crf method_r = true. Proof. vm_compute. reflexivity. Qed.
Lemma crf_target : alpha_ok crf request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma crf_version : alpha_ok crf HTTP_version = true. Proof. vm_compute. reflexivity. Qed.
Lemma crf_zeros : alpha_ok crf zeros = true. Proof. vm_compute. reflexivity. Qed.
Lemma crf_chunk_size : alpha_ok crf chunk_size = true. Proof. vm_compute. reflexivity. Qed.
Lemma crf_chunk_ext : alpha_ok crf chunk_ext = true. Proof. vm_compute. reflexivity. Qed.

Lemma crfree_nul_map r : crfree (map (sub_byte x00 SP) r) -> crfree r.
Proof.
  induction r as [|b r IH]; intros H; [constructor|]. inversion H as [|? ? Hb Hr]; subst.
  constructor; [|exact (IH Hr)]. unfold crf, sub_byte in *.
  destruct (byte_eqb b x00) eqn:E0; [|exact Hb].
  apply byte_eqb_eq in E0. subst. reflexivity.
Qed.

(** Rule inclusion, for the CTL point. *)
Inductive rsub : rule -> rule -> Prop :=
| RS_seq a b c d : rsub a c -> rsub b d -> rsub (RSeq a b) (RSeq c d)
| RS_alt a b c d : rsub a c -> rsub b d -> rsub (RAlt a b) (RAlt c d)
| RS_star a c : rsub a c -> rsub (RStar a) (RStar c)
| RS_leaf a b : (forall w, matches a w -> matches b w) -> rsub a b.

Lemma rsub_refl a : rsub a a.
Proof. apply RS_leaf. auto. Qed.

Lemma rsub_sound a b : rsub a b -> forall w, matches a w -> matches b w.
Proof.
  induction 1 as [a b c d _ IH1 _ IH2|a b c d _ IH1 _ IH2|a c _ IH|a b H]; intros w Hw.
  - inversion Hw; subst. constructor; auto.
  - inversion Hw; subst; [apply MAltL|apply MAltR]; auto.
  - remember (RStar a) as s eqn:Es. induction Hw; inversion Es; subst.
    + constructor.
    + constructor; auto.
  - auto.
Qed.

Lemma flr_ctl_sub w : matches field_line_rest w -> matches field_line_rest_ctl w.
Proof.
  apply rsub_sound. assert (Hv : rsub field_vchar field_vchar_ctl)
    by (apply RS_leaf; intros u Hu; apply MAltL; exact Hu).
  unfold field_line_rest, field_line_rest_ctl, field_line_rest_g, field_content_g, ROpt, RPlus, RAlts.
  apply RS_seq; [apply rsub_refl|]. apply RS_seq; [|apply rsub_refl]. apply RS_star.
  apply RS_seq; [exact Hv|]. apply RS_alt; [|apply rsub_refl].
  apply RS_seq; [|exact Hv].
  apply RS_seq; [apply RS_alt; [apply rsub_refl|apply RS_alt; [apply rsub_refl|exact Hv]]|].
  apply RS_star. apply RS_alt; [apply rsub_refl|apply RS_alt; [apply rsub_refl|exact Hv]].
Qed.

Lemma frule_crfree p pos v : matches (frule p pos) v -> crfree v.
Proof.
  unfold frule. destruct (ctl_ok p pos); apply crfree_of; [exact crf_flr_ctl|exact crf_flr].
Qed.

Lemma frule_nulfree p pos v : matches (frule p pos) v -> Forall (fun b => nulf b = true) v.
Proof.
  unfold frule. destruct (ctl_ok p pos); apply alpha_ok_sound; [exact nulf_flr_ctl|exact nulf_flr].
Qed.

Lemma flush_crfree p pos n r o : flush p pos (Some (n, r)) = Some o -> crfree r.
Proof.
  unfold flush. destruct (matchb (frule p pos) (fvalue p pos r)) eqn:E; [|discriminate]. intros _.
  apply matchb_spec, frule_crfree in E. unfold fvalue in E.
  destruct (nul_sp p pos); [exact (crfree_nul_map r E)|exact E].
Qed.

Lemma is_lws_map b : is_lenient_ws b = true -> is_lenient_ws (sub_byte CR SP b) = true.
Proof.
  unfold sub_byte. destruct (byte_eqb b CR); [reflexivity|auto].
Qed.

Lemma lws_star_map w : matches (RStar lenient_ws) w -> matches (RStar lenient_ws) (map (sub_byte CR SP) w).
Proof.
  intros H. apply star_charclass in H; [|reflexivity]. apply charclass_star_of.
  apply Forall_map. eapply Forall_impl; [|exact H]. intros b Hb. apply is_lws_map. exact Hb.
Qed.

Lemma lws_plus_map w : matches (RPlus lenient_ws) w -> matches (RPlus lenient_ws) (map (sub_byte CR SP) w).
Proof.
  intros H. apply plus_charclass in H as [Hne H]; [|reflexivity]. apply plus_of.
  - destruct w; [congruence|discriminate].
  - apply Forall_map. eapply Forall_impl; [|exact H]. intros b Hb. apply is_lws_map. exact Hb.
Qed.

Lemma sp_htab_map b : is_sp_htab b = true -> sub_byte CR SP b = b.
Proof.
  intros H. pose proof (sp_htab_not_cr b H) as Hc. unfold crf, sub_byte in *.
  destruct (byte_eqb b CR); [discriminate|reflexivity].
Qed.

Lemma http_rest_false_true w : matches (http_rest false) w -> matches (http_rest true) w.
Proof.
  unfold http_rest. intros H.
  inversion H as [| |? ? u1 v1 H1 H2| | | |]; subst. constructor; [exact H1|].
  inversion H2 as [| |? ? u2 v2 H3 H4| | | |]; subst. inversion H3; subst.
  change ([] ++ v2) with ([] ++ v2). constructor; [apply MAltR; constructor|exact H4].
Qed.

Section Mono.
  Variables p q : Profile.
  Hypothesis Hle : profile_le p q.

  Lemma bare_lf_mono pos : bare_lf p pos = true -> bare_lf q pos = true.
  Proof.
    destruct Hle as (H1 & H2 & H3 & _). destruct pos; simpl; auto.
  Qed.

  Lemma unfold_obs_fold_mono pos : unfold_obs_fold p pos = true -> unfold_obs_fold q pos = true.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & _ & H7 & H8 & _). destruct pos; simpl; auto.
  Qed.

  Lemma next_line_pos_mono pos x c x' :
    next_line (bare_lf p pos) x = LOk c x' -> next_line (bare_lf q pos) x = LOk c x'.
  Proof. apply next_line_mono, bare_lf_mono. Qed.

  Lemma bare_cr_mono pos : bare_cr p pos = true -> bare_cr q pos = true.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H13 & H14 & H15 & _).
    destruct pos; simpl; auto.
  Qed.

  Lemma bare_cr_chunk_mono : bare_cr_chunk p = true -> bare_cr_chunk q = true.
  Proof. destruct Hle as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H16 & _). exact H16. Qed.

  Lemma nul_sp_mono pos : nul_sp p pos = true -> nul_sp q pos = true.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H17 & H18 & _).
    destruct pos; simpl; auto.
  Qed.

  Lemma ctl_ok_mono pos : ctl_ok p pos = true -> ctl_ok q pos = true.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H19 & H20 & _).
    destruct pos; simpl; auto.
  Qed.

  Lemma ws_colon_at_mono pos : ws_colon_at p pos = true -> ws_colon_at q pos = true.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H23 & _).
    destruct pos; simpl; auto.
  Qed.

  Lemma target_ok_mono m t : target_ok p m t = true -> target_ok q m t = true.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H21 & _).
    unfold target_ok. destruct (bytes_eqb m s_CONNECT); [auto|].
    rewrite !orb_true_iff. intros [[H|H]|H]; [left; left; exact H| |right; exact H].
    left; right. apply andb_true_iff in H as [Ha Hr]. rewrite Ha. simpl.
    destruct (http_scheme t) as [rest|]; [|reflexivity].
    destruct (userinfo_ok p) eqn:U; [rewrite (H21 eq_refl); exact Hr|].
    apply matchb_spec in Hr. apply matchb_spec. destruct (userinfo_ok q); [|exact Hr].
    exact (http_rest_false_true rest Hr).
  Qed.

  (** The content [q] sees for a line [p] reads as [c]. *)
  Definition qview (pos : Pos) (c : bytes) : bytes :=
    if negb (bare_cr p pos) && bare_cr q pos then map (sub_byte CR SP) c else c.

  Lemma qview_nil pos : qview pos [] = [].
  Proof. unfold qview. destruct (_ && _); reflexivity. Qed.

  Lemma qview_crfree pos c : crfree c -> qview pos c = c.
  Proof. intros H. unfold qview. destruct (_ && _); [apply map_sub_id; exact H|reflexivity]. Qed.

  Lemma pline_mono pos x c x' : pline p pos x = LOk c x' -> pline q pos x = LOk (qview pos c) x'.
  Proof.
    unfold pline, line, qview. destruct (next_line (bare_lf p pos) x) as [c0 x0| |] eqn:E; try discriminate.
    intros H. injection H as <- <-. rewrite (next_line_pos_mono _ _ _ _ E).
    destruct (bare_cr p pos) eqn:Ep; simpl.
    - rewrite (bare_cr_mono pos Ep). simpl. reflexivity.
    - destruct (bare_cr q pos); reflexivity.
  Qed.

  Lemma flush_mono pos cur o : flush p pos cur = Some o -> flush q pos cur = Some o.
  Proof.
    destruct cur as [[n r]|]; [|auto]. intros H. pose proof H as H0. unfold flush in H |- *.
    destruct (matchb (frule p pos) (fvalue p pos r)) eqn:E; [|discriminate].
    apply matchb_spec in E.
    assert (Hv : fvalue q pos r = fvalue p pos r).
    { unfold fvalue. destruct (nul_sp p pos) eqn:Np.
      - rewrite (nul_sp_mono pos Np). reflexivity.
      - destruct (nul_sp q pos); [|reflexivity]. unfold fvalue in E. rewrite Np in E.
        apply map_sub_id. exact (frule_nulfree _ _ _ E). }
    rewrite Hv. replace (matchb (frule q pos) (fvalue p pos r)) with true; [exact H|].
    symmetry. apply matchb_spec. unfold frule in E |- *.
    destruct (ctl_ok p pos) eqn:Cp.
    - rewrite (ctl_ok_mono pos Cp). exact E.
    - destruct (ctl_ok q pos); [apply flr_ctl_sub|]; exact E.
  Qed.

  Lemma Fields_mono_cr pos cur first x fs x' :
    Fields p pos cur first x fs x' ->
    Fields q pos cur first x fs x' /\ (forall n r, cur = Some (n, r) -> crfree r).
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & H6 & _).
    induction 1 as [cur first x x' o E Hf|cur first x x1 n r o fs x' E Hn Hf _ [IH Hr]
                   |cur first x x1 n w r o fs x' Hwc E Hn Hw Hwf Hf _ [IH Hr]
                   |x x1 b c fs x' Hc E Hb _ [IH _]|first x x1 n r b c k fs x' Hu E Hb _ [IH Hr]].
    - split; [eapply F_end; [rewrite <- (qview_nil pos); exact (pline_mono _ _ _ _ E)|exact (flush_mono _ _ _ Hf)]|].
      intros n r ->. exact (flush_crfree _ _ _ _ _ Hf).
    - split.
      + eapply F_field; [|exact Hn|exact (flush_mono _ _ _ Hf)|exact IH].
        rewrite <- (qview_crfree pos (n ++ COLON :: r)); [exact (pline_mono _ _ _ _ E)|].
        apply crfree_app. split; [exact (crfree_of _ _ crf_field_name Hn)|].
        constructor; [reflexivity|exact (Hr n r eq_refl)].
      + intros n0 r0 ->. exact (flush_crfree _ _ _ _ _ Hf).
    - split.
      + eapply F_field_ws; [exact (ws_colon_at_mono pos Hwc)| |exact Hn|exact Hw|exact Hwf|exact (flush_mono _ _ _ Hf)|exact IH].
        rewrite <- (qview_crfree pos (n ++ w ++ COLON :: r)); [exact (pline_mono _ _ _ _ E)|].
        apply crfree_app. split; [exact (crfree_of _ _ crf_field_name Hn)|].
        apply crfree_app. split.
        * apply sp_htab_crfree. apply Forall_forall. intros b Hb. eapply forallb_forall in Hwf; eauto.
        * constructor; [reflexivity|exact (Hr n r eq_refl)].
      + intros n0 r0 ->. exact (flush_crfree _ _ _ _ _ Hf).
    - split; [|discriminate]. pose proof (pline_mono _ _ _ _ E) as E'. unfold qview in E'.
      destruct (_ && _).
      + simpl in E'. rewrite (sp_htab_map b Hb) in E'. eapply F_ws_line; eauto.
      + eapply F_ws_line; eauto.
    - destruct (fold_crfree r b c k (Hr _ _ eq_refl)) as [Hr1 Hbc]. split.
      + eapply F_obs_fold; [exact (unfold_obs_fold_mono pos Hu)| |exact Hb|exact IH].
        rewrite <- (qview_crfree pos (b :: c) Hbc). exact (pline_mono _ _ _ _ E).
      + intros n0 r0 E0. injection E0 as <- <-. exact Hr1.
  Qed.

  Lemma Fields_mono pos cur first x fs x' :
    Fields p pos cur first x fs x' -> Fields q pos cur first x fs x'.
  Proof. intros H. exact (proj1 (Fields_mono_cr _ _ _ _ _ _ H)). Qed.

  Lemma ReqLine_mono c rl : ReqLine p c rl -> ReqLine q c rl.
  Proof.
    destruct Hle as (_ & _ & _ & _ & H5 & _). intros H; inversion H; subst.
    - apply RL_strict; auto.
    - apply RL_lenient; auto.
  Qed.

  Lemma ReqLine_mono_cr c rl : ReqLine p c rl -> ReqLine q (qview PStart c) rl.
  Proof.
    intros H. unfold qview. destruct (_ && _); [|apply ReqLine_mono; exact H].
    apply ReqLine_mono in H. inversion H; subst.
    - rewrite map_app. cbn [map]. rewrite map_app. cbn [map].
      rewrite (map_sub_id CR SP m) by (eapply crfree_of; [exact crf_method|eassumption]).
      rewrite (map_sub_id CR SP t) by (eapply crfree_of; [exact crf_target|eassumption]).
      rewrite (map_sub_id CR SP v) by (eapply crfree_of; [exact crf_version|eassumption]).
      replace (sub_byte CR SP SP) with SP by reflexivity. apply RL_strict; assumption.
    - rewrite !map_app.
      rewrite (map_sub_id CR SP m) by (eapply crfree_of; [exact crf_method|eassumption]).
      rewrite (map_sub_id CR SP t) by (eapply crfree_of; [exact crf_target|eassumption]).
      rewrite (map_sub_id CR SP v) by (eapply crfree_of; [exact crf_version|eassumption]).
      apply RL_lenient; auto using lws_star_map, lws_plus_map.
  Qed.

  Lemma Head_mono x rl fs x' : Head p x rl fs x' -> Head q x rl fs x'.
  Proof.
    destruct Hle as (_ & _ & _ & H4 & _). induction 1 as [x x1 rl fs x' Hs E _ IH|x c x1 rl fs x' E Hr Hf].
    - eapply H_skip_empty; [exact (H4 Hs)| |exact IH]. rewrite <- (qview_nil PStart). exact (pline_mono _ _ _ _ E).
    - eapply H_start; [exact (pline_mono _ _ _ _ E)|exact (ReqLine_mono_cr _ _ Hr)|exact (Fields_mono _ _ _ _ _ _ Hf)].
  Qed.

  Lemma ReqStart_mono x rl x' : ReqStart p x rl x' -> ReqStart q x rl x'.
  Proof.
    destruct Hle as (_ & _ & _ & H4 & _). induction 1 as [x x1 rl x' Hs E _ IH|x c x1 rl E Hr].
    - eapply RS_skip; [exact (H4 Hs)| |exact IH]. rewrite <- (qview_nil PStart). exact (pline_mono _ _ _ _ E).
    - eapply RS_line; [exact (pline_mono _ _ _ _ E)|exact (ReqLine_mono_cr _ _ Hr)].
  Qed.

  Lemma chunk_line_mono x c x1 : crfree c ->
    line false (bare_cr_chunk p) x = LOk c x1 -> line false (bare_cr_chunk q) x = LOk c x1.
  Proof.
    intros Hc. unfold line. destruct (next_line false x) as [c0 x0| |]; try discriminate.
    intros H. injection H as <- <-. destruct (bare_cr_chunk p) eqn:Ep.
    - rewrite (bare_cr_chunk_mono Ep). reflexivity.
    - destruct (bare_cr_chunk q); [|reflexivity]. rewrite (map_sub_id CR SP c0 Hc). reflexivity.
  Qed.

  Lemma Chunked_mono x d tr x' : Chunked p x d tr x' -> Chunked q x d tr x'.
  Proof.
    induction 1 as [x x1 zs ext tr x' E Hz He Hf|x x1 hs ext d x2 data tr x' E Hh He Hpos Hlen Ex _ IH].
    - eapply C_last; [|exact Hz|exact He|exact (Fields_mono _ _ _ _ _ _ Hf)].
      apply chunk_line_mono; [|exact E]. apply crfree_app.
      split; eapply crfree_of; eauto; [exact crf_zeros|exact crf_chunk_ext].
    - eapply C_chunk; [|exact Hh|exact He|exact Hpos|exact Hlen|exact Ex|exact IH].
      apply chunk_line_mono; [|exact E]. apply crfree_app.
      split; eapply crfree_of; eauto; [exact crf_chunk_size|exact crf_chunk_ext].
  Qed.

  Lemma Body_mono minor fs x b tr x' f : Body p minor fs x b tr x' f -> Body q minor fs x b tr x' f.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & _ & _ & _ & H9 & H10 & H11 & H12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H22 & _ & H24).
    intros H; inversion H; subst.
    - apply B_chunked; auto using Chunked_mono.
    - eapply B_length; eauto.
    - apply B_none; auto.
  Qed.

  Lemma Framing_mono minor fs f : Framing p minor fs f -> Framing q minor fs f.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & _ & _ & _ & H9 & H10 & H11 & H12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H22 & _ & H24).
    intros H; inversion H; subst.
    - apply FR_chunked; auto.
    - eapply FR_length; eauto.
    - apply FR_none; auto.
  Qed.

  Lemma ReqBody_mono m minor fs x b tr x' f :
    ReqBody p m minor fs x b tr x' f -> ReqBody q m minor fs x b tr x' f.
  Proof.
    unfold ReqBody. destruct (bytes_eqb m s_CONNECT); [|apply Body_mono].
    intros (? & ? & ? & H). repeat split; auto. apply Framing_mono, H.
  Qed.

  Lemma Req_mono x r x' c : Req p x r x' c -> Req q x r x' c.
  Proof.
    intros H; inversion H; subst. econstructor; eauto using Head_mono, ReqBody_mono, target_ok_mono.
  Qed.
End Mono.
