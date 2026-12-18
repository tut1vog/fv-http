(** * Observational equivalence of profiles and normal forms (AC01–AC08).

    [H1Infer.h1_cand_iff] left two decision points open after the 24
    probes: [bare_cr_start] when [lenient_request_line] holds, and
    [comp_params] when [other_codings] does not.  This file proves that
    both are semantically redundant there (AC03), on every input, not only
    on the probes:

    - [bcs_redundant]: with [lenient_request_line], the value of
      [bare_cr_start] changes no [Req] derivation (a lenient request-line
      already reads a bare CR as whitespace);
    - [cp_redundant]: without [other_codings], the value of [comp_params]
      changes no [Req] derivation (a compression coding is never allowed,
      with or without parameters).

    Observational equivalences (AC01–AC02): [acc_equiv] (acceptance),
    [frame_equiv] (the back-end view [ReqFwd.be_spec]: method, target,
    content, remainder) and [stream_equiv] (the request sequence on a
    connection, [ReqFwd.be_stream]).  [acc_frame]: for profiles, equal
    acceptance already gives equal framing, because two profiles that
    both accept read the same ([Ambiguity.req_unique]); so the three
    coincide on the profile space ([acc_iff_frame], [frame_stream]).
    Contrast [Coverage.acceptance_cannot_decide_semantic]: for arbitrary
    implementations acceptance decides nothing about framing.

    Normal form (AC04–AC06): [norm] clears the two redundant points.
    [norm_equiv]: it preserves behaviour; [norm_idem]; [equiv_iff_norm]:
    two profiles are equivalent iff their normal forms are equal, so the
    normal forms are exactly the equivalence classes.

    Identification (AC07): [probes_separate]: two profiles are equivalent
    iff they answer the 24 probes alike, so the probe set separates the
    whole space of 2^24 profiles into its behavioural classes;
    [cand_iff_equiv]: the candidate set after probing any profile is
    exactly its class ([BehaviourDetermined] holds, [cand_behaviour]).
    The classes correspond to the consistent answer vectors: 3 · 3 for
    the four constrained probes ([InferResult.combos_consistent]) times
    2^20 for the free ones, 9 · 2^20 = 9,437,184 classes.

    Invariant properties (AC08): [covers_invariant] (an inspector covering
    a back end, both directions), [refine_invariant_backend] (any property
    of the back-end view, which includes [Refine.gamma W] and
    [Refine.NoSmuggle F]).  [property_decided]: every such property is
    Confirmed or Refuted by the 24 probes, for every true profile. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono SpRun Main Ambiguity ReqFwd Refine
  Candidates ObsEquiv H1Infer InferenceValidation.
From FvHttp Require LlhttpHeaders.
Import ListNotations.

(** ** Profiles with one point replaced *)

Definition set_bcs (p : Profile) (b : bool) : Profile :=
  mkProfile (bare_lf_start p) (bare_lf_fields p) (bare_lf_trailer p) (skip_leading_empty p)
    (lenient_request_line p) (consume_ws_lines p) (unfold_obs_fold_fields p)
    (unfold_obs_fold_trailer p) (te_with_cl p) (cl_duplicates p) (te_in_http10 p)
    (other_codings p) b (bare_cr_fields p) (bare_cr_trailer p) (bare_cr_chunk p)
    (nul_sp_fields p) (nul_sp_trailer p) (ctl_fields p) (ctl_trailer p) (userinfo_ok p)
    (chunked_params p) (ws_colon p) (comp_params p).

Definition set_cp (p : Profile) (b : bool) : Profile :=
  mkProfile (bare_lf_start p) (bare_lf_fields p) (bare_lf_trailer p) (skip_leading_empty p)
    (lenient_request_line p) (consume_ws_lines p) (unfold_obs_fold_fields p)
    (unfold_obs_fold_trailer p) (te_with_cl p) (cl_duplicates p) (te_in_http10 p)
    (other_codings p) (bare_cr_start p) (bare_cr_fields p) (bare_cr_trailer p) (bare_cr_chunk p)
    (nul_sp_fields p) (nul_sp_trailer p) (ctl_fields p) (ctl_trailer p) (userinfo_ok p)
    (chunked_params p) (ws_colon p) b.

Lemma set_bcs_self p : set_bcs p (bare_cr_start p) = p.
Proof. destruct p; reflexivity. Qed.

Lemma set_cp_self p : set_cp p (comp_params p) = p.
Proof. destruct p; reflexivity. Qed.

Lemma flip12_set p : flip 12 p = set_bcs p (negb (bare_cr_start p)).
Proof. destruct p; reflexivity. Qed.

Lemma flip23_set p : flip 23 p = set_cp p (negb (comp_params p)).
Proof. destruct p; reflexivity. Qed.

(** ** Congruence: a relation reads a profile only through these points *)

Section Congr.
  Variables p q : Profile.

  Lemma Fields_congr pos :
    bare_lf p pos = bare_lf q pos -> bare_cr p pos = bare_cr q pos ->
    nul_sp p pos = nul_sp q pos -> ctl_ok p pos = ctl_ok q pos ->
    ws_colon_at p pos = ws_colon_at q pos -> consume_ws_lines p = consume_ws_lines q ->
    unfold_obs_fold p pos = unfold_obs_fold q pos ->
    forall cur first x fs x', Fields p pos cur first x fs x' -> Fields q pos cur first x fs x'.
  Proof.
    intros E1 E2 E3 E4 E5 E6 E7.
    assert (Hp : forall x, pline p pos x = pline q pos x) by (intros; unfold pline; rewrite E1, E2; reflexivity).
    assert (Hf : forall c, flush p pos c = flush q pos c)
      by (intros [[n r]|]; unfold flush, fvalue, frule; [rewrite E3, E4|]; reflexivity).
    induction 1.
    - eapply F_end; [rewrite <- Hp; eassumption|rewrite <- Hf; eassumption].
    - eapply F_field; [rewrite <- Hp; eassumption|eassumption|rewrite <- Hf; eassumption|eassumption].
    - eapply F_field_ws; [rewrite <- E5; eassumption|rewrite <- Hp; eassumption|eassumption|eassumption
                         |eassumption|rewrite <- Hf; eassumption|eassumption].
    - eapply F_ws_line; [rewrite <- E6; eassumption|rewrite <- Hp; eassumption|eassumption|eassumption].
    - eapply F_obs_fold; [rewrite <- E7; eassumption|rewrite <- Hp; eassumption|eassumption|eassumption].
  Qed.

  Hypothesis Etr : forall cur first x fs x',
    Fields p PTrailer cur first x fs x' -> Fields q PTrailer cur first x fs x'.

  Lemma Chunked_congr : bare_cr_chunk p = bare_cr_chunk q ->
    forall x d tr x', Chunked p x d tr x' -> Chunked q x d tr x'.
  Proof.
    intros Ec. induction 1.
    - eapply C_last; [rewrite <- Ec; eassumption|eassumption|eassumption|apply Etr; eassumption].
    - eapply C_chunk; [rewrite <- Ec; eassumption|eassumption|eassumption|eassumption|eassumption
                      |eassumption|eassumption].
  Qed.

  (** [comp_params] may differ when [p] rejects other codings: then no
      list with a parametrized compression coding gets as far as the
      check. *)
  Hypothesis Ecp : comp_params p = true -> comp_params q = true \/ other_codings p = false.
  Hypotheses (E8 : te_with_cl p = te_with_cl q) (E9 : te_in_http10 p = te_in_http10 q)
    (E10 : other_codings p = other_codings q) (E11 : chunked_params p = chunked_params q)
    (E12 : cl_duplicates p = cl_duplicates q).

  Lemma comp_param_chunked els : map coding_name els = [s_chunked] -> existsb comp_param els = false.
  Proof.
    destruct els as [|e [|e' els]]; cbn; try discriminate. intros H. injection H as H.
    unfold comp_param. rewrite H. rewrite andb_false_r. reflexivity.
  Qed.

  Lemma comp_premise els :
    (map coding_name els <> [s_chunked] -> other_codings p = true) ->
    (existsb comp_param els = true -> comp_params p = true) ->
    existsb comp_param els = true -> comp_params q = true.
  Proof.
    intros Ho Hc He. destruct (Ecp (Hc He)) as [H|H]; [exact H|].
    destruct (list_eq_dec (list_eq_dec Byte.byte_eq_dec) (map coding_name els) [s_chunked]) as [Eq|N].
    - rewrite (comp_param_chunked els Eq) in He. discriminate.
    - rewrite (Ho N) in H. discriminate.
  Qed.

  Hypothesis Ech : bare_cr_chunk p = bare_cr_chunk q.

  Lemma Body_congr minor fs x b tr x' f : Body p minor fs x b tr x' f -> Body q minor fs x b tr x' f.
  Proof.
    intros H. inversion H; subst.
    - apply B_chunked; try assumption; try (rewrite <- E8; assumption); try (rewrite <- E9; assumption);
        try (rewrite <- E10; assumption); try (rewrite <- E11; assumption);
        try (apply comp_premise; assumption);
        apply (Chunked_congr Ech); assumption.
    - eapply B_length; eauto; try (rewrite <- E12; eauto).
    - apply B_none; assumption.
  Qed.

  Lemma Framing_congr minor fs f : Framing p minor fs f -> Framing q minor fs f.
  Proof.
    intros H. inversion H; subst.
    - apply FR_chunked; try assumption; try (rewrite <- E8; assumption); try (rewrite <- E9; assumption);
        try (rewrite <- E10; assumption); try (rewrite <- E11; assumption);
        try (apply comp_premise; assumption).
    - eapply FR_length; eauto; try (rewrite <- E12; eauto).
    - apply FR_none; assumption.
  Qed.

  Lemma ReqBody_congr m minor fs x b tr x' f :
    ReqBody p m minor fs x b tr x' f -> ReqBody q m minor fs x b tr x' f.
  Proof.
    unfold ReqBody. destruct (bytes_eqb m s_CONNECT).
    - intros (H1 & H2 & H3 & H4). repeat split; auto. apply Framing_congr, H4.
    - apply Body_congr.
  Qed.
End Congr.

Lemma target_ok_congr p q m t :
  userinfo_ok p = userinfo_ok q -> target_ok p m t = target_ok q m t.
Proof. intros E. unfold target_ok. rewrite E. reflexivity. Qed.

Lemma ReqLine_congr p q c rl :
  lenient_request_line p = lenient_request_line q -> ReqLine p c rl -> ReqLine q c rl.
Proof.
  intros E H. inversion H; subst; [apply RL_strict; assumption|].
  apply RL_lenient; try assumption. rewrite <- E. assumption.
Qed.

(** ** AC03, first point: [bare_cr_start] under a lenient request-line *)

Definition nsp (b : byte) : bool := negb (byte_eqb b SP).

Lemma nsp_method : alpha_ok nsp method_r = true. Proof. vm_compute. reflexivity. Qed.
Lemma nsp_target : alpha_ok nsp request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma nsp_version : alpha_ok nsp HTTP_version = true. Proof. vm_compute. reflexivity. Qed.

(** A word without SP is unchanged by the CR substitution it came from. *)
Lemma map_sub_nsp u w :
  map (sub_byte CR SP) u = w -> Forall (fun b => nsp b = true) w -> u = w.
Proof.
  revert w. induction u as [|b u IH]; intros w E Hw; [exact E|].
  destruct w as [|b' w]; [discriminate|]. injection E as Eb Eu. inversion Hw as [|? ? Hb Hw']; subst.
  f_equal; [|apply IH; auto]. unfold sub_byte, nsp in *.
  destruct (byte_eqb b CR); [discriminate|reflexivity].
Qed.

Lemma lws_cr : matchb lenient_ws [CR] = true. Proof. reflexivity. Qed.

Lemma lws_unmap b : matchb lenient_ws [sub_byte CR SP b] = true -> matchb lenient_ws [b] = true.
Proof.
  unfold sub_byte. destruct (byte_eqb b CR) eqn:E; [|auto].
  intros _. apply byte_eqb_eq in E. subst. exact lws_cr.
Qed.

Lemma lws_star_unmap u : matches (RStar lenient_ws) (map (sub_byte CR SP) u) -> matches (RStar lenient_ws) u.
Proof.
  intros H. apply star_charclass in H; [|reflexivity]. apply charclass_star_of.
  apply Forall_map in H. eapply Forall_impl; [|exact H]. intros b. apply lws_unmap.
Qed.

Lemma lws_plus_unmap u : matches (RPlus lenient_ws) (map (sub_byte CR SP) u) -> matches (RPlus lenient_ws) u.
Proof.
  intros H. apply plus_charclass in H as [Hne H]; [|reflexivity]. apply plus_of.
  - destruct u; [contradiction|discriminate].
  - apply Forall_map in H. eapply Forall_impl; [|exact H]. intros b. apply lws_unmap.
Qed.

Lemma sp_lws b : sub_byte CR SP b = SP -> matchb lenient_ws [b] = true.
Proof. intros H. apply lws_unmap. rewrite H. reflexivity. Qed.

Ltac split_map H :=
  let u1 := fresh "u" in let u2 := fresh "u" in let E := fresh "E" in
  let E1 := fresh "E" in let E2 := fresh "E" in
  apply map_eq_app in H as (u1 & u2 & E & E1 & E2); subst.

(** With a lenient request-line, the CR substitution does not change what
    a start-line reads as. *)
Lemma ReqLine_uncr p c rl :
  lenient_request_line p = true -> ReqLine p (map (sub_byte CR SP) c) rl -> ReqLine p c rl.
Proof.
  intros Hl H. inversion H as [m t v Hm Ht Hv E|w0 m w1 t w2 v w3 _ H0 H1 H2 H3 Hm Ht Hv E]; subst.
  - symmetry in E. apply map_eq_app in E as (cm & c1 & -> & Em & E).
    apply map_eq_cons in E as (b1 & c2 & -> & Eb1 & E).
    apply map_eq_app in E as (ct & c3 & -> & Et & E).
    apply map_eq_cons in E as (b2 & cv & -> & Eb2 & Ev).
    apply map_sub_nsp in Em; [|exact (alpha_ok_sound _ _ _ nsp_method Hm)].
    apply map_sub_nsp in Et; [|exact (alpha_ok_sound _ _ _ nsp_target Ht)].
    apply map_sub_nsp in Ev; [|exact (alpha_ok_sound _ _ _ nsp_version Hv)]. subst.
    replace (m ++ b1 :: t ++ b2 :: v) with ([] ++ m ++ [b1] ++ t ++ [b2] ++ v ++ [])
      by (cbn; rewrite app_nil_r; reflexivity).
    apply RL_lenient; try assumption; [constructor| | |constructor];
      apply plus_of; try discriminate; constructor; [apply sp_lws; assumption|constructor|apply sp_lws; assumption|constructor].
  - symmetry in E.
    apply map_eq_app in E as (c0 & c1 & -> & E0 & E).
    apply map_eq_app in E as (cm & c2 & -> & Em & E).
    apply map_eq_app in E as (c3 & c4 & -> & E3 & E).
    apply map_eq_app in E as (ct & c5 & -> & Et & E).
    apply map_eq_app in E as (c6 & c7 & -> & E6 & E).
    apply map_eq_app in E as (cv & c8 & -> & Ev & E8).
    apply map_sub_nsp in Em; [|exact (alpha_ok_sound _ _ _ nsp_method Hm)].
    apply map_sub_nsp in Et; [|exact (alpha_ok_sound _ _ _ nsp_target Ht)].
    apply map_sub_nsp in Ev; [|exact (alpha_ok_sound _ _ _ nsp_version Hv)]. subst.
    apply RL_lenient; try assumption.
    + apply lws_star_unmap. exact H0.
    + apply lws_plus_unmap. exact H1.
    + apply lws_plus_unmap. exact H2.
    + apply lws_star_unmap. exact H3.
Qed.

Lemma ReqLine_cr p c rl :
  lenient_request_line p = true -> ReqLine p c rl -> ReqLine p (map (sub_byte CR SP) c) rl.
Proof.
  intros Hl H. inversion H; subst.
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

Lemma pline_bcs p b x :
  pline (set_bcs p b) PStart x =
  match next_line (bare_lf_start p) x with
  | LOk c x' => LOk (if b then map (sub_byte CR SP) c else c) x'
  | r => r
  end.
Proof. reflexivity. Qed.

Lemma Fields_bcs p b b' pos cur first x fs x' : pos <> PStart ->
  Fields (set_bcs p b) pos cur first x fs x' -> Fields (set_bcs p b') pos cur first x fs x'.
Proof. intros Hpos. apply Fields_congr; destruct pos; try contradiction; reflexivity. Qed.

Lemma Head_bcs p b b' x rl fs x' :
  lenient_request_line p = true ->
  Head (set_bcs p b) x rl fs x' -> Head (set_bcs p b') x rl fs x'.
Proof.
  intros Hl. induction 1 as [x x1 rl fs x' Hs E _ IH|x c x1 rl fs x' E Hr Hf].
  - eapply H_skip_empty; [exact Hs| |exact IH]. rewrite pline_bcs in *.
    destruct (next_line (bare_lf_start p) x) as [c x0| |]; try discriminate.
    injection E as Ec <-. destruct b, b'; cbn in *; try (apply map_eq_nil in Ec); subst; reflexivity.
  - rewrite pline_bcs in E. destruct (next_line (bare_lf_start p) x) as [c0 x0| |] eqn:En; try discriminate.
    injection E as <- <-.
    eapply H_start; [rewrite pline_bcs, En; reflexivity| |apply (Fields_bcs p b b'); [discriminate|exact Hf]].
    apply (ReqLine_congr (set_bcs p b)); [reflexivity|].
    apply (ReqLine_congr _ p) in Hr; [|reflexivity].
    apply (ReqLine_congr p); [reflexivity|].
    destruct b, b'.
    + exact Hr.
    + exact (ReqLine_uncr p c0 rl Hl Hr).
    + exact (ReqLine_cr p c0 rl Hl Hr).
    + exact Hr.
Qed.

Lemma ReqBody_bcs p b b' m minor fs x bd tr x' f :
  ReqBody (set_bcs p b) m minor fs x bd tr x' f -> ReqBody (set_bcs p b') m minor fs x bd tr x' f.
Proof.
  apply ReqBody_congr; try reflexivity.
  - intros cur first y fs' y'. apply Fields_bcs. discriminate.
  - intros H. left. exact H.
Qed.

Theorem bcs_req p b b' x r rest c :
  lenient_request_line p = true -> Req (set_bcs p b) x r rest c -> Req (set_bcs p b') x r rest c.
Proof.
  intros Hl H. inversion H as [x0 m t maj minor fs x1 body tr x' forced close Hh Hmaj Ht Hho Hc Hb Hcl];
    subst.
  eapply R_intro; [exact (Head_bcs p b b' _ _ _ _ Hl Hh)|reflexivity|rewrite <- (target_ok_congr (set_bcs p b)) by reflexivity; exact Ht|exact Hho|exact Hc
                  |exact (ReqBody_bcs p b b' _ _ _ _ _ _ _ _ Hb)|exact Hcl].
Qed.

(** ** AC03, second point: [comp_params] without other codings *)

Lemma Head_cp p b b' x rl fs x' : Head (set_cp p b) x rl fs x' -> Head (set_cp p b') x rl fs x'.
Proof.
  induction 1 as [x x1 rl fs x' Hs E _ IH|x c x1 rl fs x' E Hr Hf].
  - eapply H_skip_empty; [exact Hs|exact E|exact IH].
  - eapply H_start; [exact E|apply (ReqLine_congr (set_cp p b)); [reflexivity|exact Hr]|].
    apply (Fields_congr (set_cp p b)); try reflexivity. exact Hf.
Qed.

Theorem cp_req p b b' x r rest c :
  other_codings p = false -> Req (set_cp p b) x r rest c -> Req (set_cp p b') x r rest c.
Proof.
  intros Ho H. inversion H as [x0 m t maj minor fs x1 body tr x' forced close Hh Hmaj Ht Hho Hc Hb Hcl];
    subst.
  eapply R_intro; [exact (Head_cp p b b' _ _ _ _ Hh)|reflexivity|rewrite <- (target_ok_congr (set_cp p b)) by reflexivity; exact Ht|exact Hho|exact Hc| |exact Hcl].
  apply (ReqBody_congr (set_cp p b)); try reflexivity.
  - intros cur first y fs' y'. apply (Fields_congr (set_cp p b)); reflexivity.
  - intros _. right. exact Ho.
  - exact Hb.
Qed.

(** ** AC01–AC02: observational equivalences *)

Definition acc_equiv (p q : Profile) : Prop := forall x, facc p x = facc q x.
Definition frame_equiv (p q : Profile) : Prop := forall x, be_spec p x = be_spec q x.
Definition stream_equiv (p q : Profile) : Prop :=
  forall fuel x, be_stream (be_spec p) fuel x = be_stream (be_spec q) fuel x.

Lemma req_transfer_acc p q :
  (forall x r rest c, Req p x r rest c -> Req q x r rest c) ->
  forall x, facc p x = true -> facc q x = true.
Proof.
  intros Ht x. unfold facc, acc. destruct (spec p x) as [r rest c| |] eqn:E; try discriminate.
  intros _. apply spec_accept, Ht in E. destruct (spec_complete q _ _ _ _ E) as (r' & c' & -> & _).
  reflexivity.
Qed.

Lemma acc_equiv_of p q :
  (forall x r rest c, Req p x r rest c -> Req q x r rest c) ->
  (forall x r rest c, Req q x r rest c -> Req p x r rest c) -> acc_equiv p q.
Proof.
  intros H1 H2 x. destruct (facc p x) eqn:E.
  - symmetry. exact (req_transfer_acc p q H1 x E).
  - destruct (facc q x) eqn:E'; [|reflexivity]. rewrite (req_transfer_acc q p H2 x E') in E. discriminate.
Qed.

(** Equal acceptance gives equal framing, for profiles. *)
Theorem acc_frame p q : acc_equiv p q -> frame_equiv p q.
Proof.
  intros He x. pose proof (He x) as Ex. unfold facc, acc, be_spec in *.
  destruct (spec p x) as [r1 rest1 c1| |] eqn:E1, (spec q x) as [r2 rest2 c2| |] eqn:E2;
    try discriminate; try reflexivity.
  apply spec_accept in E1, E2. destruct (req_unique p q x _ _ _ _ _ _ E1 E2) as [(Hm & Ht & _ & _ & Hb & _) ->].
  rewrite Hm, Ht, Hb. reflexivity.
Qed.

Lemma frame_acc p q : frame_equiv p q -> acc_equiv p q.
Proof.
  intros He x. specialize (He x). unfold facc, acc, be_spec in *.
  destruct (spec p x), (spec q x); congruence.
Qed.

Corollary acc_iff_frame p q : acc_equiv p q <-> frame_equiv p q.
Proof. split; [apply acc_frame|apply frame_acc]. Qed.

Lemma be_stream_pointwise be be' : (forall x, be x = be' x) ->
  forall fuel x, be_stream be fuel x = be_stream be' fuel x.
Proof.
  intros E fuel. induction fuel as [|n IH]; intros x; [reflexivity|].
  cbn [be_stream]. rewrite E. destruct (be' x) as [[[[m t] b] r]|]; [rewrite IH|]; reflexivity.
Qed.

Lemma be_stream_one (be : backend) x :
  be_stream be 1 x = match be x with Some (m, t, b, _) => [(m, t, b)] | None => [] end.
Proof. cbn [be_stream]. destruct (be x) as [[[[m t] b] r]|]; reflexivity. Qed.

Theorem frame_stream p q : frame_equiv p q -> stream_equiv p q.
Proof. intros He fuel x. apply be_stream_pointwise, He. Qed.

Lemma stream_frame p q : stream_equiv p q -> frame_equiv p q.
Proof.
  intros He x. pose proof (He 1 x) as E. rewrite !be_stream_one in E. unfold be_spec in *.
  destruct (spec p x) as [r1 rest1 c1| |] eqn:E1, (spec q x) as [r2 rest2 c2| |] eqn:E2;
    try discriminate; try reflexivity.
  injection E as Hm Ht Hb. rewrite Hm, Ht, Hb. f_equal. f_equal.
  apply spec_accept in E1, E2. exact (proj2 (req_unique p q x _ _ _ _ _ _ E1 E2)).
Qed.

Lemma acc_equiv_refl p : acc_equiv p p. Proof. intros x. reflexivity. Qed.
Lemma acc_equiv_sym p q : acc_equiv p q -> acc_equiv q p. Proof. intros H x. symmetry. apply H. Qed.
Lemma acc_equiv_trans p q r : acc_equiv p q -> acc_equiv q r -> acc_equiv p r.
Proof. intros H1 H2 x. rewrite H1. apply H2. Qed.

(** ** AC03: the two open points are redundant *)

Theorem bcs_redundant p b : lenient_request_line p = true -> acc_equiv p (set_bcs p b).
Proof.
  intros Hl. rewrite <- (set_bcs_self p) at 1.
  apply acc_equiv_of; intros x r rest c; apply bcs_req; exact Hl.
Qed.

Theorem cp_redundant p b : other_codings p = false -> acc_equiv p (set_cp p b).
Proof.
  intros Ho. rewrite <- (set_cp_self p) at 1.
  apply acc_equiv_of; intros x r rest c; apply cp_req; exact Ho.
Qed.

(** ** AC04–AC06: normal form *)

Definition norm (p : Profile) : Profile :=
  set_cp (set_bcs p (if lenient_request_line p then false else bare_cr_start p))
         (if other_codings p then comp_params p else false).

Theorem norm_equiv p : acc_equiv p (norm p).
Proof.
  unfold norm. set (p1 := set_bcs p (if lenient_request_line p then false else bare_cr_start p)).
  apply (acc_equiv_trans _ p1).
  - unfold p1. destruct (lenient_request_line p) eqn:El; [apply bcs_redundant, El|].
    rewrite set_bcs_self. apply acc_equiv_refl.
  - assert (Eo1 : other_codings p1 = other_codings p) by reflexivity.
    assert (Ec1 : comp_params p1 = comp_params p) by reflexivity.
    destruct (other_codings p) eqn:Eo.
    + rewrite <- Ec1, set_cp_self. apply acc_equiv_refl.
    + apply cp_redundant. rewrite Eo1. reflexivity.
Qed.

Lemma fld_norm i p : i < 24 ->
  fld i (norm p) = if i =? 12 then (if fld 4 p then false else fld 12 p)
                   else if i =? 23 then (if fld 11 p then fld 23 p else false)
                   else fld i p.
Proof. intros Hi. do 24 (destruct i as [|i]; [reflexivity|]). lia. Qed.

Theorem norm_idem p : norm (norm p) = norm p.
Proof. destruct p as [? ? ? ? l ? ? ? ? ? ? o c ? ? ? ? ? ? ? ? ? ? cp]. destruct l, o; reflexivity. Qed.

(** ** AC07: the probes separate the behavioural classes *)

Lemma probes_norm p q :
  (forall k, k < 24 -> facc p (probe_at k) = facc q (probe_at k)) -> norm p = norm q.
Proof.
  intros H. apply profile_ext. intros i Hi. rewrite !fld_norm by exact Hi.
  assert (Hc : forall k, k < 24 -> pform k p = pform k q)
    by (intros k Hk; rewrite <- !probe_formula by exact Hk; apply H, Hk).
  assert (Hf : forall k, k < 24 -> k <> 12 -> k <> 23 -> fld k p = fld k q)
    by (intros k Hk N1 N2; rewrite <- !(pform_other k) by assumption; apply Hc, Hk).
  pose proof (Hc 12 ltac:(lia)) as H12. pose proof (Hc 23 ltac:(lia)) as H23.
  unfold pform in H12, H23. cbn [Nat.eqb] in H12, H23.
  rewrite (Hf 4 ltac:(lia) ltac:(lia) ltac:(lia)) in H12 |- *.
  rewrite (Hf 11 ltac:(lia) ltac:(lia) ltac:(lia)) in H23 |- *.
  destruct (Nat.eq_dec i 12) as [->|N1]; [|destruct (Nat.eq_dec i 23) as [->|N2]].
  - cbn [Nat.eqb]. destruct (fld 4 q); [reflexivity|exact H12].
  - cbn [Nat.eqb]. destruct (fld 11 q); [exact H23|reflexivity].
  - rewrite (proj2 (Nat.eqb_neq i 12) N1), (proj2 (Nat.eqb_neq i 23) N2). apply Hf; assumption.
Qed.

Theorem equiv_iff_norm p q : acc_equiv p q <-> norm p = norm q.
Proof.
  split.
  - intros He. apply probes_norm. intros k _. apply He.
  - intros E. apply (acc_equiv_trans _ (norm p)); [apply norm_equiv|].
    rewrite E. apply acc_equiv_sym, norm_equiv.
Qed.

Theorem probes_separate p q :
  acc_equiv p q <-> forall k, k < 24 -> facc p (probe_at k) = facc q (probe_at k).
Proof.
  split; [intros He k _; apply He|]. intros H. apply equiv_iff_norm, probes_norm, H.
Qed.

(** The candidate set after probing any profile is its class. *)
Theorem cand_iff_equiv t q : Cand semA Hall (E_of t) q <-> acc_equiv q t.
Proof.
  rewrite probes_separate. unfold Cand, Hall, E_of, semA. rewrite probe_compatible.
  split.
  - intros [_ H] k Hk. apply H, in_probes. eauto.
  - intros H. split; [exact I|]. intros x Hx. apply in_probes in Hx as (k & Hk & ->). apply H, Hk.
Qed.

Theorem cand_behaviour t : BehaviourDetermined facc Hall (E_of t).
Proof.
  intros p q Hp Hq. apply cand_iff_equiv in Hp, Hq.
  exact (acc_equiv_trans _ _ _ Hp (acc_equiv_sym _ _ Hq)).
Qed.

(** ** AC08: properties invariant on a class *)

Theorem covers_invariant f p q : acc_equiv p q -> (Covers f p <-> Covers f q).
Proof.
  assert (D : forall p q, acc_equiv p q -> Covers f p -> Covers f q).
  { intros p0 q0 He Hc x r rest c E. pose proof (He x) as Ex. unfold facc, acc in Ex.
    rewrite E in Ex. destruct (spec p0 x) as [r0 rest0 c0| |] eqn:E0; try discriminate.
    destruct (Hc x r0 rest0 c0 E0) as (r' & c' & Ef & Hs).
    apply spec_accept in E0, E. destruct (req_unique p0 q0 x _ _ _ _ _ _ E0 E) as [Hs' <-].
    exists r', c'. split; [exact Ef|]. exact (req_sim_trans _ _ _ (req_sim_sym _ _ Hs') Hs). }
  intros He. split; apply D; [exact He|apply acc_equiv_sym, He].
Qed.

Theorem inspector_invariant f p q : acc_equiv p q -> (Covers p f <-> Covers q f).
Proof.
  assert (D : forall p q, acc_equiv p q -> Covers p f -> Covers q f).
  { intros p0 q0 He Hc x r rest c E. destruct (Hc x r rest c E) as (r' & c' & Ef & Hs).
    pose proof (He x) as Ex. unfold facc, acc in Ex. rewrite Ef in Ex.
    destruct (spec q0 x) as [r1 rest1 c1| |] eqn:E1; try discriminate.
    apply spec_accept in Ef, E1. destruct (req_unique p0 q0 x _ _ _ _ _ _ Ef E1) as [Hs' <-].
    exists r1, c1. split; [reflexivity|]. exact (req_sim_trans _ _ _ Hs Hs'). }
  intros He. split; apply D; [exact He|apply acc_equiv_sym, He].
Qed.

(** Any property of the back-end view that reads the back end only
    pointwise is a class invariant; [Refine.gamma W] and
    [Refine.NoSmuggle F] are such properties. *)
Definition Pointwise (SB : backend -> Prop) : Prop :=
  forall be be', (forall x, be x = be' x) -> SB be -> SB be'.

Theorem backend_invariant (SB : backend -> Prop) p q :
  Pointwise SB -> acc_equiv p q -> (SB (be_spec p) <-> SB (be_spec q)).
Proof.
  intros Hp He. pose proof (acc_frame p q He) as Hf.
  split; apply Hp; intros x; [apply Hf|symmetry; apply Hf].
Qed.

Lemma pointwise_gamma W : Pointwise (gamma W).
Proof.
  intros be be' E [Hn Hf]. split; [rewrite <- E; exact Hn|].
  intros w y Hw. rewrite <- E. apply Hf, Hw.
Qed.



Lemma pointwise_nosmuggle F : Pointwise (NoSmuggle F).
Proof.
  intros be be' E H fuel ws Hws. unfold observed. rewrite <- (be_stream_pointwise be be' E).
  apply H, Hws.
Qed.

(** Every invariant property is determined by the 24 probes, for every
    true profile: the verdict follows the truth of the property at the
    true profile, Confirmed if it holds, Refuted if it does not.  This
    transfers a verdict; it does not compute one.  Which of the two
    holds is a question about [S t] itself: see PropertyVerdict.v (BB04)
    for decidability. *)
Theorem property_verdict_transfer (S : Profile -> Prop) t :
  (forall p q, acc_equiv p q -> S p -> S q) ->
  (S t -> Judged semA Hall (E_of t) S Confirmed) /\ (~ S t -> Judged semA Hall (E_of t) S Refuted).
Proof.
  intros Hi. apply determined_plus_judged; [|apply h1_truth_kept].
  split; [exists t; apply h1_truth_kept|].
  intros p q Hp Hq. pose proof (cand_behaviour t p q Hp Hq) as Hpq.
  split; apply Hi; [exact Hpq|apply acc_equiv_sym, Hpq].
Qed.

(** The normal forms are the profiles with both redundant points cleared;
    there are 3 · 3 · 2^20 of them. *)
Theorem norm_fixed p :
  norm p = p <-> (lenient_request_line p = true -> bare_cr_start p = false) /\
                 (other_codings p = false -> comp_params p = false).
Proof.
  destruct p as [? ? ? ? l ? ? ? ? ? ? o c ? ? ? ? ? ? ? ? ? ? cp]. cbn.
  destruct l, o, c, cp; cbn; split; intros H;
    first [ reflexivity
          | (split; intros; first [reflexivity | discriminate])
          | (exfalso; injection H; intros; discriminate)
          | (destruct H as [H1 H2]; exfalso; first [discriminate (H1 eq_refl) | discriminate (H2 eq_refl)]) ].
Qed.

(** Node.js: a parameter left open, the behaviour determined. *)
Theorem node_param_vs_behaviour :
  let t := LlhttpHeaders.node_profile in
  ~ PropertyDetermined semA Hall (E_of t) (fun q => bare_cr_start q = true) /\
  BehaviourDetermined facc Hall (E_of t).
Proof.
  intros t. split; [exact (proj2 (proj2 node_ambiguous))|apply cand_behaviour].
Qed.
