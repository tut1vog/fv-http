(** * Meet is intersection (BG07).

    For two canonical profiles [a] and [b], every input both accept is
    accepted by their pointwise conjunction [pand a b]
    ([pand_accept]).  The proof is a three-way simulation of the
    executable layer ([Exec.v]): the runs under [a], [b] and [pand a b]
    read the same lines, and at every step where a profile choice is
    made the run under [pand a b] takes the branch both other runs took.

    - Line contents.  A line is read with the same boundary by all three
      runs ([line3]); the contents differ at most in bare CR replaced by
      SP.  When exactly one of [a], [b] replaces bare CR, the run of the
      other one either reads a CR-free content (then all three contents
      are equal: [step_content], [chunk_content], [strict_rl_crfree]) or
      consumes a whitespace-preceded line whose content is discarded.
    - Gates.  Every other profile choice is a gate [cond && negb f] that
      stops the run, so both runs passing it means the conjunction passes
      it ([gate3]); field values ([flush3]) and the request-target
      ([target3]) need the same argument once through [fvalue], [frule]
      and [http_rest].
    - The request-line is the one place where two points combine by "or":
      a bare CR in the request-line is accepted either by replacing it
      ([bare_cr_start]) or as a delimiter ([lenient_request_line]).  On
      canonical profiles the second implies the first, which is what
      [reqline3] uses.

    [meet_inter]: [MeetInter] holds; with [AcceptFilter] every non-empty
    set of profiles accepting an input is a principal filter
    ([principal_all]), [minacc x] is the least profile accepting [x]
    ([minacc_least]), and every representable language has a least upper
    profile with the Galois property ([galois_constructive],
    [upper_iff_minacc_all]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound Complete H1Infer ProfileEquiv
  BehaviourOrder Approximation BestApprox AcceptFilter.
Import ListNotations.

Definition pand (a b : Profile) : Profile :=
  mkProfile (bare_lf_start a && bare_lf_start b) (bare_lf_fields a && bare_lf_fields b)
            (bare_lf_trailer a && bare_lf_trailer b) (skip_leading_empty a && skip_leading_empty b)
            (lenient_request_line a && lenient_request_line b) (consume_ws_lines a && consume_ws_lines b)
            (unfold_obs_fold_fields a && unfold_obs_fold_fields b)
            (unfold_obs_fold_trailer a && unfold_obs_fold_trailer b) (te_with_cl a && te_with_cl b)
            (cl_duplicates a && cl_duplicates b) (te_in_http10 a && te_in_http10 b)
            (other_codings a && other_codings b) (bare_cr_start a && bare_cr_start b)
            (bare_cr_fields a && bare_cr_fields b) (bare_cr_trailer a && bare_cr_trailer b)
            (bare_cr_chunk a && bare_cr_chunk b) (nul_sp_fields a && nul_sp_fields b)
            (nul_sp_trailer a && nul_sp_trailer b) (ctl_fields a && ctl_fields b)
            (ctl_trailer a && ctl_trailer b) (userinfo_ok a && userinfo_ok b)
            (chunked_params a && chunked_params b) (ws_colon a && ws_colon b)
            (comp_params a && comp_params b).

Lemma pmeet_pand a b : pmeet a b = pand a b.
Proof. reflexivity. Qed.

Section Views.
  Variables a b : Profile.
  Lemma bare_lf_pand pos : bare_lf (pand a b) pos = bare_lf a pos && bare_lf b pos.
  Proof. destruct pos; reflexivity. Qed.
  Lemma bare_cr_pand pos : bare_cr (pand a b) pos = bare_cr a pos && bare_cr b pos.
  Proof. destruct pos; reflexivity. Qed.
  Lemma unfold_pand pos : unfold_obs_fold (pand a b) pos = unfold_obs_fold a pos && unfold_obs_fold b pos.
  Proof. destruct pos; reflexivity. Qed.
  Lemma nul_sp_pand pos : nul_sp (pand a b) pos = nul_sp a pos && nul_sp b pos.
  Proof. destruct pos; reflexivity. Qed.
  Lemma ctl_ok_pand pos : ctl_ok (pand a b) pos = ctl_ok a pos && ctl_ok b pos.
  Proof. destruct pos; reflexivity. Qed.
  Lemma ws_colon_at_pand pos : ws_colon_at (pand a b) pos = ws_colon_at a pos && ws_colon_at b pos.
  Proof. destruct pos; reflexivity. Qed.
End Views.

Definition crmap : bytes -> bytes := map (sub_byte CR SP).

Definition cv (bcr : bool) (raw : bytes) : bytes := if bcr then crmap raw else raw.

Lemma crmap_crfree u : crfree u -> crmap u = u.
Proof. intros H. exact (map_sub_id CR SP u H). Qed.

Lemma cv_crfree bcr u : crfree u -> cv bcr u = u.
Proof. intros H. unfold cv. destruct bcr; [apply crmap_crfree, H|reflexivity]. Qed.

Lemma cv_nil bcr : cv bcr [] = [].
Proof. destruct bcr; reflexivity. Qed.

Lemma cv_cons_nil bcr r0 rs : cv bcr (r0 :: rs) <> [].
Proof. destruct bcr; discriminate. Qed.

Lemma res_map_ok {A B} (f : A -> B) r v y : res_map f r = Ok v y -> exists v0, r = Ok v0 y /\ v = f v0.
Proof. destruct r as [v0 y0| | |]; cbn; intros H; try discriminate. injection H as <- <-. eauto. Qed.

Lemma line3 blf1 bcr1 blf2 bcr2 x c1 y1 c2 y2 :
  line blf1 bcr1 x = LOk c1 y1 -> line blf2 bcr2 x = LOk c2 y2 ->
  exists raw, y2 = y1 /\ c1 = cv bcr1 raw /\ c2 = cv bcr2 raw /\
              line (blf1 && blf2) (bcr1 && bcr2) x = LOk (cv (bcr1 && bcr2) raw) y1.
Proof.
  unfold line, next_line, cv. destruct (split_lf x) as [[raw z]|]; [|discriminate].
  destruct (strip_cr raw) as [c|].
  - intros H1 H2. injection H1 as <- <-. injection H2 as <- <-. exists c. auto.
  - destruct blf1, blf2; cbn [andb]; intros H1 H2; try discriminate.
    injection H1 as <- <-. injection H2 as <- <-. exists raw. auto.
Qed.

Lemma cv_and bcr1 bcr2 raw : cv (bcr1 && bcr2) raw = if bcr1 then cv bcr2 raw else cv bcr1 raw.
Proof. destruct bcr1, bcr2; reflexivity. Qed.

(** One of the contents equals all three, unless the non-replacing one reads
    CR-free content. *)
Lemma cv_mixed bcr1 bcr2 raw :
  bcr1 <> bcr2 -> crfree raw -> cv bcr1 raw = raw /\ cv bcr2 raw = raw /\ cv (bcr1 && bcr2) raw = raw.
Proof. intros _ H. repeat split; apply cv_crfree, H. Qed.

Lemma sp_crmap b0 c0 : is_sp_htab b0 = true -> crmap (b0 :: c0) = b0 :: crmap c0.
Proof. intros H. cbn. rewrite (sp_htab_map b0 H). reflexivity. Qed.

Lemma ws_name_crfree n : ws_name_ok n = true -> crfree n.
Proof.
  unfold ws_name_ok. cbv zeta. intros H.
  apply andb_true_iff in H as [H E]. apply andb_true_iff in H as [H W]. apply andb_true_iff in H as [N _].
  apply bytes_eqb_eq in E. rewrite <- E. apply crfree_app. split.
  - apply matchb_spec in N. exact (crfree_of _ _ crf_field_name N).
  - apply sp_htab_crfree. apply Forall_forall. intros c Hc. exact (proj1 (forallb_forall _ _) W c Hc).
Qed.

Lemma fl_cur_crfree c pos f : forall n r first x fs y,
  fields_loop c pos f (Some (n, r)) first x = Ok fs y -> crfree r.
Proof.
  induction f as [|f IH]; intros n r first x fs y H; [discriminate|]. cbn [fields_loop] in H.
  destruct (pline c pos x) as [[|b0 c0] x1| |];
    [| |discriminate|destruct (name_dead x); discriminate].
  - destruct (flush c pos (Some (n, r))) eqn:F; [|discriminate]. exact (flush_crfree _ _ _ _ _ F).
  - destruct (is_sp_htab b0).
    + destruct (unfold_obs_fold c pos); [|discriminate]. apply IH in H.
      exact (proj1 (fold_crfree r b0 c0 0 H)).
    + destruct (split_first COLON (b0 :: c0)) as [[n0 r0]|]; [|discriminate].
      destruct (matchb field_name n0); [|destruct (ws_colon_at c pos && ws_name_ok n0); [|discriminate]];
        (destruct (flush c pos (Some (n, r))) eqn:F; [|discriminate]); exact (flush_crfree _ _ _ _ _ F).
Qed.

Lemma step_content c pos f cur first x fs y u x1 :
  fields_loop c pos (S f) cur first x = Ok fs y -> pline c pos x = LOk u x1 ->
  crfree u \/ (exists b0 c0, u = b0 :: c0 /\ is_sp_htab b0 = true /\ cur = None).
Proof.
  intros H P. cbn [fields_loop] in H. rewrite P in H. destruct u as [|b0 c0]; [left; constructor|].
  destruct (is_sp_htab b0) eqn:S.
  - destruct cur as [[n r]|]; [|right; eauto].
    left. destruct (unfold_obs_fold c pos); [|discriminate]. apply fl_cur_crfree in H.
    exact (proj2 (fold_crfree r b0 c0 0 H)).
  - left. destruct (split_first COLON (b0 :: c0)) as [[n r]|] eqn:Sp; [|discriminate].
    apply split_first_spec in Sp. rewrite Sp.
    destruct (matchb field_name n) eqn:Fn.
    + destruct (flush c pos cur); [|discriminate]. apply res_map_ok in H as (v & H & _).
      apply fl_cur_crfree in H. apply crfree_app. split.
      * apply matchb_spec in Fn. exact (crfree_of _ _ crf_field_name Fn).
      * constructor; [reflexivity|exact H].
    + destruct (ws_colon_at c pos && ws_name_ok n) eqn:W; [|discriminate].
      apply andb_true_iff in W as [_ W].
      destruct (flush c pos cur); [|discriminate]. apply res_map_ok in H as (v & H & _).
      apply fl_cur_crfree in H. apply crfree_app. split; [exact (ws_name_crfree n W)|].
      constructor; [reflexivity|exact H].
Qed.

Lemma chunk_content c f x u x1 d tr y :
  chunk_loop c (S f) x = Ok (d, tr) y -> line false (bare_cr_chunk c) x = LOk u x1 -> crfree u.
Proof.
  intros H P. cbn [chunk_loop] in H. rewrite P in H.
  destruct (span is_hexdig u) as [hs ext] eqn:Sp.
  destruct (matchb chunk_size hs) eqn:M1; [|discriminate]. destruct (matchb chunk_ext ext) eqn:M2; [|discriminate].
  apply span_spec in Sp. rewrite Sp. apply crfree_app. apply matchb_spec in M1, M2.
  split; [exact (crfree_of _ _ crf_chunk_size M1)|exact (crfree_of _ _ crf_chunk_ext M2)].
Qed.

Lemma strict_rl_crfree p c rl : reqline_exec p c = Some rl -> lenient_request_line p = false -> crfree c.
Proof.
  intros H L. apply reqline_exec_sound in H. inversion H; subst; [|congruence].
  match goal with Hm : matches method_r ?m, Ht : matches request_target ?t, Hv : matches HTTP_version ?v |- _ =>
    apply crfree_app; split; [exact (crfree_of _ _ crf_method Hm)|];
    constructor; [reflexivity|]; apply crfree_app; split; [exact (crfree_of _ _ crf_target Ht)|];
    constructor; [reflexivity|exact (crfree_of _ _ crf_version Hv)] end.
Qed.

Lemma gate3 c fa fb : c && negb fa = false -> c && negb fb = false -> c && negb (fa && fb) = false.
Proof. destruct c, fa, fb; cbn; intros; try reflexivity; discriminate. Qed.

Lemma lenient_bcs p : canonical p -> lenient_request_line p = true -> bare_cr_start p = true.
Proof.
  intros C L. unfold canonical in C. assert (E : fld 12 (canon p) = fld 4 p || fld 12 p) by (rewrite fld_canon by lia; reflexivity).
  rewrite C in E. change (bare_cr_start p) with (fld 12 p). rewrite E. change (fld 4 p) with (lenient_request_line p).
  rewrite L. reflexivity.
Qed.

Lemma reqline_same p q c r1 r2 :
  reqline_exec p c = Some r1 -> reqline_exec q c = Some r2 ->
  r2 = r1 /\ reqline_exec (pand p q) c = Some r1.
Proof.
  unfold reqline_exec.
  destruct (span is_lenient_ws c) as [w0 r0]; cbn beta iota.
  destruct (span not_lws r0) as [m r1']; cbn beta iota.
  destruct (span is_lenient_ws r1') as [w1 r2']; cbn beta iota.
  destruct (span not_lws r2') as [t r3]; cbn beta iota.
  destruct (span is_lenient_ws r3) as [w2 r4]; cbn beta iota.
  destruct (span not_lws r4) as [v r5]; cbn beta iota.
  destruct (span is_lenient_ws r5) as [w3 r6]; cbn beta iota.
  cbn [lenient_request_line pand].
  generalize (is_nil w0 && bytes_eqb w1 [SP] && bytes_eqb w2 [SP] && is_nil w3). intros S.
  generalize (is_nil r6 && matchb method_r m && matchb request_target t && matchb HTTP_version v
            && matchb (RPlus lenient_ws) w1 && matchb (RPlus lenient_ws) w2). intros A.
  destruct A, (lenient_request_line p), (lenient_request_line q), S; cbn;
    intros H1 H2; try discriminate; injection H1 as <-; injection H2 as <-; auto.
Qed.

Lemma target3 p q mt t : target_ok p mt t = true -> target_ok q mt t = true -> target_ok (pand p q) mt t = true.
Proof.
  unfold target_ok. cbn [userinfo_ok pand]. destruct (bytes_eqb mt s_CONNECT); [auto|].
  destruct (userinfo_ok p), (userinfo_ok q); cbn [andb]; auto.
Qed.

Section Three.
  Variables a b : Profile.

  Lemma flush3 pos cur o1 o2 :
    flush a pos cur = Some o1 -> flush b pos cur = Some o2 -> o2 = o1 /\ flush (pand a b) pos cur = Some o1.
  Proof.
    destruct cur as [[n r]|]; [|cbn; intros H1 H2; injection H1 as <-; injection H2 as <-; auto].
    intros H1 H2. unfold flush in *.
    destruct (matchb (frule a pos) (fvalue a pos r)) eqn:M1; [|discriminate].
    destruct (matchb (frule b pos) (fvalue b pos r)) eqn:M2; [|discriminate].
    injection H1 as <-. injection H2 as <-.
    assert (V : fvalue (pand a b) pos r = fvalue a pos r /\ fvalue b pos r = fvalue a pos r).
    { pose proof M1 as N1. pose proof M2 as N2.
      apply matchb_spec, frule_nulfree in N1. apply matchb_spec, frule_nulfree in N2.
      revert N1 N2. unfold fvalue. rewrite nul_sp_pand.
      destruct (nul_sp a pos), (nul_sp b pos); cbn [andb]; intros N1 N2; try (split; reflexivity).
      - rewrite (map_sub_id x00 SP r N2). split; reflexivity.
      - rewrite (map_sub_id x00 SP r N1). split; reflexivity. }
    destruct V as [V1 V2]. rewrite V1, V2. rewrite V2 in M2.
    assert (Mm : matchb (frule (pand a b) pos) (fvalue a pos r) = true).
    { revert M1 M2. unfold frule. rewrite ctl_ok_pand. destruct (ctl_ok a pos), (ctl_ok b pos); cbn [andb]; auto. }
    rewrite Mm. auto.
  Qed.

  Lemma fields3 pos f : forall cur first x fs1 y1 fs2 y2,
    fields_loop a pos f cur first x = Ok fs1 y1 -> fields_loop b pos f cur first x = Ok fs2 y2 ->
    fs2 = fs1 /\ y2 = y1 /\ fields_loop (pand a b) pos f cur first x = Ok fs1 y1.
  Proof.
    induction f as [|f IH]; intros cur first x fs1 y1 fs2 y2 Ha Hb; [discriminate|].
    pose proof Ha as Ha0. pose proof Hb as Hb0. cbn [fields_loop] in Ha, Hb |- *.
    destruct (pline a pos x) as [va xa| |] eqn:Pa; [|discriminate|destruct (name_dead x); discriminate].
    destruct (pline b pos x) as [vb xb| |] eqn:Pb; [|discriminate|destruct (name_dead x); discriminate].
    unfold pline in Pa, Pb. destruct (line3 _ _ _ _ _ _ _ _ _ Pa Pb) as (raw & -> & Ea & Eb & Pm).
    assert (Pm' : pline (pand a b) pos x = LOk (cv (bare_cr (pand a b) pos) raw) xa)
      by (unfold pline; rewrite bare_lf_pand, bare_cr_pand; exact Pm).
    rewrite Pm'. rewrite bare_cr_pand.
    (* The three contents agree, or the step consumes a whitespace line. *)
    assert (Hv : (va = vb /\ cv (bare_cr a pos && bare_cr b pos) raw = va) \/
                 (cur = None /\ exists b0 ca cb cm, va = b0 :: ca /\ vb = b0 :: cb /\
                    cv (bare_cr a pos && bare_cr b pos) raw = b0 :: cm /\ is_sp_htab b0 = true)).
    { rewrite cv_and. subst va vb.
      destruct (bare_cr a pos) eqn:A, (bare_cr b pos) eqn:B; try (left; split; reflexivity).
      - assert (Pb' : pline b pos x = LOk (cv false raw) xa) by (unfold pline; rewrite B; exact Pb).
        destruct (step_content _ _ _ _ _ _ _ _ _ _ Hb0 Pb') as [C|(b0 & c0 & E & S & ->)].
        + left. cbn [cv] in C |- *. rewrite (crmap_crfree raw C). split; reflexivity.
        + right. split; [reflexivity|]. cbn [cv] in E |- *. subst raw.
          exists b0, (crmap c0), c0, c0. rewrite (sp_crmap b0 c0 S). repeat split; try reflexivity; exact S.
      - assert (Pa' : pline a pos x = LOk (cv false raw) xa) by (unfold pline; rewrite A; exact Pa).
        destruct (step_content _ _ _ _ _ _ _ _ _ _ Ha0 Pa') as [C|(b0 & c0 & E & S & ->)].
        + left. cbn [cv] in C |- *. rewrite (crmap_crfree raw C). split; reflexivity.
        + right. split; [reflexivity|]. cbn [cv] in E |- *. subst raw.
          exists b0, c0, (crmap c0), c0. rewrite (sp_crmap b0 c0 S). repeat split; try reflexivity; exact S. }
    destruct Hv as [[E1 E2]|(Ec & b0 & ca & cb & cm & E1 & E2 & E3 & S)].
    - rewrite E2. rewrite <- E1 in Hb. clear Ea Eb E1 E2.
      destruct va as [|b0 c0]; cbn beta iota in Ha, Hb |- *.
      + destruct (flush a pos cur) as [o1|] eqn:Fa; [|discriminate].
        destruct (flush b pos cur) as [o2|] eqn:Fb; [|discriminate].
        destruct (flush3 _ _ _ _ Fa Fb) as (-> & ->). injection Ha as <- <-. injection Hb as <- <-. auto.
      + destruct (is_sp_htab b0).
        * destruct cur as [[n r]|]; cbn beta iota in Ha, Hb |- *.
          -- rewrite unfold_pand. destruct (unfold_obs_fold a pos); [|discriminate].
             destruct (unfold_obs_fold b pos); [|discriminate]. cbn [andb]. exact (IH _ _ _ _ _ _ _ Ha Hb).
          -- destruct (first && consume_ws_lines a) eqn:Ca; [|discriminate].
             destruct (first && consume_ws_lines b) eqn:Cb; [|discriminate].
             replace (first && consume_ws_lines (pand a b)) with true
               by (cbn [consume_ws_lines pand]; destruct first, (consume_ws_lines a), (consume_ws_lines b); cbn in Ca, Cb |- *; congruence).
             exact (IH _ _ _ _ _ _ _ Ha Hb).
        * destruct (split_first COLON (b0 :: c0)) as [[n r]|]; [|discriminate].
          cbn beta iota in Ha, Hb |- *.
          destruct (matchb field_name n).
          -- destruct (flush a pos cur) as [o1|] eqn:Fa; [|discriminate].
             destruct (flush b pos cur) as [o2|] eqn:Fb; [|discriminate].
             destruct (flush3 _ _ _ _ Fa Fb) as (-> & ->).
             apply res_map_ok in Ha as (v1 & Ha & ->). apply res_map_ok in Hb as (v2 & Hb & ->).
             destruct (IH _ _ _ _ _ _ _ Ha Hb) as (-> & -> & Hm). rewrite Hm. auto.
          -- destruct (ws_colon_at a pos && ws_name_ok n) eqn:Wa; [|discriminate].
             destruct (ws_colon_at b pos && ws_name_ok n) eqn:Wb; [|discriminate].
             replace (ws_colon_at (pand a b) pos && ws_name_ok n) with true
               by (rewrite ws_colon_at_pand; destruct (ws_colon_at a pos), (ws_colon_at b pos), (ws_name_ok n);
                   cbn in Wa, Wb |- *; congruence).
             destruct (flush a pos cur) as [o1|] eqn:Fa; [|discriminate].
             destruct (flush b pos cur) as [o2|] eqn:Fb; [|discriminate].
             destruct (flush3 _ _ _ _ Fa Fb) as (-> & ->).
             apply res_map_ok in Ha as (v1 & Ha & ->). apply res_map_ok in Hb as (v2 & Hb & ->).
             destruct (IH _ _ _ _ _ _ _ Ha Hb) as (-> & -> & Hm). rewrite Hm. auto.
    - subst cur. rewrite E1 in Ha. rewrite E2 in Hb. rewrite E3. cbn beta iota in Ha, Hb |- *.
      rewrite S in Ha, Hb |- *. cbn beta iota in Ha, Hb |- *.
      destruct (first && consume_ws_lines a) eqn:Ca; [|discriminate].
      destruct (first && consume_ws_lines b) eqn:Cb; [|discriminate].
      replace (first && consume_ws_lines (pand a b)) with true
        by (cbn [consume_ws_lines pand]; destruct first, (consume_ws_lines a), (consume_ws_lines b); cbn in Ca, Cb |- *; congruence).
      exact (IH _ _ _ _ _ _ _ Ha Hb).
  Qed.

  Hypothesis Ca : canonical a.
  Hypothesis Cb : canonical b.

  Lemma reqline3 raw rl1 rl2 :
    reqline_exec a (cv (bare_cr_start a) raw) = Some rl1 -> reqline_exec b (cv (bare_cr_start b) raw) = Some rl2 ->
    rl2 = rl1 /\ reqline_exec (pand a b) (cv (bare_cr_start a && bare_cr_start b) raw) = Some rl1.
  Proof.
    intros H1 H2. destruct (bare_cr_start a) eqn:A, (bare_cr_start b) eqn:B; cbn [andb].
    - exact (reqline_same _ _ _ _ _ H1 H2).
    - assert (L : lenient_request_line b = false)
        by (destruct (lenient_request_line b) eqn:L; [rewrite (lenient_bcs b Cb L) in B; discriminate|reflexivity]).
      pose proof (strict_rl_crfree _ _ _ H2 L) as C. cbn [cv] in *. rewrite (crmap_crfree raw C) in H1.
      exact (reqline_same _ _ _ _ _ H1 H2).
    - assert (L : lenient_request_line a = false)
        by (destruct (lenient_request_line a) eqn:L; [rewrite (lenient_bcs a Ca L) in A; discriminate|reflexivity]).
      pose proof (strict_rl_crfree _ _ _ H1 L) as C. cbn [cv] in *. rewrite (crmap_crfree raw C) in H2.
      exact (reqline_same _ _ _ _ _ H1 H2).
    - exact (reqline_same _ _ _ _ _ H1 H2).
  Qed.

  Lemma head3 f : forall x rl1 fs1 y1 rl2 fs2 y2,
    head_loop a f x = Ok (rl1, fs1) y1 -> head_loop b f x = Ok (rl2, fs2) y2 ->
    rl2 = rl1 /\ fs2 = fs1 /\ y2 = y1 /\ head_loop (pand a b) f x = Ok (rl1, fs1) y1.
  Proof.
    induction f as [|f IH]; intros x rl1 fs1 y1 rl2 fs2 y2 Ha Hb; [discriminate|].
    cbn [head_loop] in Ha, Hb |- *.
    destruct (pline a PStart x) as [va xa| |] eqn:Pa; [|discriminate|destruct (start_dead x); discriminate].
    destruct (pline b PStart x) as [vb xb| |] eqn:Pb; [|discriminate|destruct (start_dead x); discriminate].
    unfold pline in Pa, Pb. destruct (line3 _ _ _ _ _ _ _ _ _ Pa Pb) as (raw & -> & -> & -> & Pm).
    assert (Pm' : pline (pand a b) PStart x = LOk (cv (bare_cr_start a && bare_cr_start b) raw) xa)
      by (unfold pline; rewrite bare_lf_pand, bare_cr_pand; exact Pm).
    rewrite Pm'. cbn [bare_cr] in Ha, Hb. cbn beta iota.
    destruct raw as [|r0 rs].
    - rewrite !cv_nil in *. cbn beta iota in Ha, Hb |- *. cbn [skip_leading_empty pand].
      destruct (skip_leading_empty a); [|discriminate]. destruct (skip_leading_empty b); [|discriminate].
      exact (IH _ _ _ _ _ _ _ Ha Hb).
    - destruct (cv (bare_cr_start a) (r0 :: rs)) as [|ca la] eqn:Va; [exfalso; exact (cv_cons_nil _ _ _ Va)|].
      destruct (cv (bare_cr_start b) (r0 :: rs)) as [|cb lb] eqn:Vb; [exfalso; exact (cv_cons_nil _ _ _ Vb)|].
      destruct (cv (bare_cr_start a && bare_cr_start b) (r0 :: rs)) as [|cm lm] eqn:Vm;
        [exfalso; exact (cv_cons_nil _ _ _ Vm)|].
      cbn beta iota in Ha, Hb |- *.
      rewrite <- Va in Ha. rewrite <- Vb in Hb. rewrite <- Vm.
      destruct (reqline_exec a (cv (bare_cr_start a) (r0 :: rs))) as [rla|] eqn:Ra; [|discriminate].
      destruct (reqline_exec b (cv (bare_cr_start b) (r0 :: rs))) as [rlb|] eqn:Rb; [|discriminate].
      cbn beta iota in Ha, Hb.
      destruct (reqline3 _ _ _ Ra Rb) as (-> & Rm). rewrite Rm. cbn beta iota.
      apply res_map_ok in Ha as (v1 & Ha & E1). apply res_map_ok in Hb as (v2 & Hb & E2).
      injection E1 as -> ->. injection E2 as -> ->.
      destruct (fields3 _ _ _ _ _ _ _ _ _ Ha Hb) as (-> & -> & Hm). rewrite Hm. auto.
  Qed.

  Lemma chunk3 f : forall x d1 tr1 y1 d2 tr2 y2,
    chunk_loop a f x = Ok (d1, tr1) y1 -> chunk_loop b f x = Ok (d2, tr2) y2 ->
    d2 = d1 /\ tr2 = tr1 /\ y2 = y1 /\ chunk_loop (pand a b) f x = Ok (d1, tr1) y1.
  Proof.
    induction f as [|f IH]; intros x d1 tr1 y1 d2 tr2 y2 Ha Hb; [discriminate|].
    pose proof Ha as Ha0. pose proof Hb as Hb0. cbn [chunk_loop] in Ha, Hb |- *.
    destruct (line false (bare_cr_chunk a) x) as [va xa| |] eqn:Pa; [|discriminate|destruct (chunk_line_dead x); discriminate].
    destruct (line false (bare_cr_chunk b) x) as [vb xb| |] eqn:Pb; [|discriminate|destruct (chunk_line_dead x); discriminate].
    destruct (line3 _ _ _ _ _ _ _ _ _ Pa Pb) as (raw & -> & Ea & Eb & Pm). change (false && false) with false in Pm.
    cbn [bare_cr_chunk pand]. rewrite Pm.
    assert (Hv : va = vb /\ cv (bare_cr_chunk a && bare_cr_chunk b) raw = va).
    { rewrite cv_and. subst va vb.
      destruct (bare_cr_chunk a) eqn:A, (bare_cr_chunk b) eqn:B; try (split; reflexivity).
      - assert (Pb' : line false (bare_cr_chunk b) x = LOk (cv false raw) xa) by (rewrite B; exact Pb).
        pose proof (chunk_content _ _ _ _ _ _ _ _ Hb0 Pb') as C. cbn [cv] in C |- *.
        rewrite (crmap_crfree raw C). split; reflexivity.
      - assert (Pa' : line false (bare_cr_chunk a) x = LOk (cv false raw) xa) by (rewrite A; exact Pa).
        pose proof (chunk_content _ _ _ _ _ _ _ _ Ha0 Pa') as C. cbn [cv] in C |- *.
        rewrite (crmap_crfree raw C). split; reflexivity. }
    destruct Hv as [E1 E2]. rewrite E2. rewrite <- E1 in Hb. clear Ea Eb E1 E2.
    cbn beta iota zeta in Ha, Hb |- *.
    destruct (span is_hexdig va) as [hs ext]; cbn beta iota zeta in Ha, Hb |- *.
    destruct (negb (matchb chunk_size hs && matchb chunk_ext ext)); [discriminate|].
    destruct (hex_value hs =? 0).
    - destruct (matchb zeros hs); [|discriminate].
      apply res_map_ok in Ha as (v1 & Ha & E1). apply res_map_ok in Hb as (v2 & Hb & E2).
      destruct (fields3 _ _ _ _ _ _ _ _ _ Ha Hb) as (-> & -> & Hm). rewrite Hm. cbn.
      injection E1 as -> ->. injection E2 as -> ->. auto.
    - destruct (length xa <? hex_value hs + 2).
      + destruct ((hex_value hs <? length xa) && negb (byte_eqb (nth (hex_value hs) xa x00) CR)); discriminate.
      + destruct (skipn (hex_value hs) xa) as [|b1 [|b2 x2]]; [discriminate|discriminate|].
        cbn beta iota in Ha, Hb |- *.
        destruct (byte_eqb b1 CR && byte_eqb b2 LF); [|discriminate].
        apply res_map_ok in Ha as ([e1 t1] & Ha & E1). apply res_map_ok in Hb as ([e2 t2] & Hb & E2).
        destruct (IH _ _ _ _ _ _ _ Ha Hb) as (-> & -> & -> & Hm). rewrite Hm. cbn.
        injection E1 as -> ->. injection E2 as -> ->. auto.
  Qed.

  Ltac gates :=
    repeat match goal with
    | H : (if ?c then Err _ else _) = Ok _ _ |- _ =>
        let E := fresh "G" in destruct c eqn:E; [discriminate|]
    | H : (if ?c then More else _) = Ok _ _ |- _ =>
        let E := fresh "G" in destruct c eqn:E; [discriminate|]
    end.

  Lemma body3 fuel minor fs x r1 y1 r2 y2 :
    body_exec a fuel minor fs x = Ok r1 y1 -> body_exec b fuel minor fs x = Ok r2 y2 ->
    r2 = r1 /\ y2 = y1 /\ body_exec (pand a b) fuel minor fs x = Ok r1 y1.
  Proof.
    unfold body_exec. cbv zeta. cbn [te_with_cl te_in_http10 other_codings chunked_params comp_params cl_duplicates pand].
    destruct (field_values s_transfer_encoding fs) as [|t ts].
    - destruct (field_values s_content_length fs) as [|c cs]; [intros H1 H2; injection H1 as <- <-; injection H2 as <- <-; auto|].
      intros Ha Hb.
      destruct (is_nil_list (cl_elems (c :: cs))); [discriminate|].
      destruct (negb (forallb (matchb content_length) (cl_elems (c :: cs)))); [discriminate|].
      destruct (negb (forallb (fun e => decimal_value e =? decimal_value (hd [] (cl_elems (c :: cs)))) (cl_elems (c :: cs))));
        [discriminate|].
      destruct ((1 <? length (cl_pieces (c :: cs))) && negb (cl_duplicates a)) eqn:G1; [discriminate|].
      destruct ((1 <? length (cl_pieces (c :: cs))) && negb (cl_duplicates b)) eqn:G2; [discriminate|].
      rewrite (gate3 _ _ _ G1 G2).
      destruct (length x <? decimal_value (hd [] (cl_elems (c :: cs)))); [discriminate|].
      injection Ha as <- <-. injection Hb as <- <-. auto.
    - intros Ha Hb.
      destruct (is_nil_list (list_elems (t :: ts))); [discriminate|].
      destruct (negb (forallb (matchb transfer_coding) (list_elems (t :: ts)))); [discriminate|].
      destruct (negb (bytes_eqb (last (map coding_name (list_elems (t :: ts))) []) s_chunked)); [discriminate|].
      destruct (negb (is_nil_list (field_values s_content_length fs)) && negb (te_with_cl a)) eqn:G1; [discriminate|].
      destruct (negb (is_nil_list (field_values s_content_length fs)) && negb (te_with_cl b)) eqn:G2; [discriminate|].
      rewrite (gate3 _ _ _ G1 G2).
      destruct ((minor =? 0) && negb (te_in_http10 a)) eqn:G3; [discriminate|].
      destruct ((minor =? 0) && negb (te_in_http10 b)) eqn:G4; [discriminate|].
      rewrite (gate3 _ _ _ G3 G4).
      destruct (negb (bytes_list_eqb (map coding_name (list_elems (t :: ts))) [s_chunked]) && negb (other_codings a)) eqn:G5;
        [discriminate|].
      destruct (negb (bytes_list_eqb (map coding_name (list_elems (t :: ts))) [s_chunked]) && negb (other_codings b)) eqn:G6;
        [discriminate|].
      rewrite (gate3 _ _ _ G5 G6).
      destruct (has_semi (last (list_elems (t :: ts)) []) && negb (chunked_params a)) eqn:G7; [discriminate|].
      destruct (has_semi (last (list_elems (t :: ts)) []) && negb (chunked_params b)) eqn:G8; [discriminate|].
      rewrite (gate3 _ _ _ G7 G8).
      destruct (existsb comp_param (list_elems (t :: ts)) && negb (comp_params a)) eqn:G9; [discriminate|].
      destruct (existsb comp_param (list_elems (t :: ts)) && negb (comp_params b)) eqn:G10; [discriminate|].
      rewrite (gate3 _ _ _ G9 G10).
      apply res_map_ok in Ha as ([d1 tr1] & Ha & ->). apply res_map_ok in Hb as ([d2 tr2] & Hb & ->).
      destruct (chunk3 _ _ _ _ _ _ _ _ Ha Hb) as (-> & -> & -> & Hm). rewrite Hm. auto.
  Qed.

  Lemma framing3 minor fs x r1 y1 r2 y2 :
    framing_exec a minor fs x = Ok r1 y1 -> framing_exec b minor fs x = Ok r2 y2 ->
    r2 = r1 /\ y2 = y1 /\ framing_exec (pand a b) minor fs x = Ok r1 y1.
  Proof.
    unfold framing_exec. cbv zeta. cbn [te_with_cl te_in_http10 other_codings chunked_params comp_params cl_duplicates pand].
    destruct (field_values s_transfer_encoding fs) as [|t ts].
    - destruct (field_values s_content_length fs) as [|c cs]; [intros H1 H2; injection H1 as <- <-; injection H2 as <- <-; auto|].
      intros Ha Hb.
      destruct (is_nil_list (cl_elems (c :: cs))); [discriminate|].
      destruct (negb (forallb (matchb content_length) (cl_elems (c :: cs)))); [discriminate|].
      destruct (negb (forallb (fun e => decimal_value e =? decimal_value (hd [] (cl_elems (c :: cs)))) (cl_elems (c :: cs))));
        [discriminate|].
      destruct ((1 <? length (cl_pieces (c :: cs))) && negb (cl_duplicates a)) eqn:G1; [discriminate|].
      destruct ((1 <? length (cl_pieces (c :: cs))) && negb (cl_duplicates b)) eqn:G2; [discriminate|].
      rewrite (gate3 _ _ _ G1 G2). injection Ha as <- <-. injection Hb as <- <-. auto.
    - intros Ha Hb.
      destruct (is_nil_list (list_elems (t :: ts))); [discriminate|].
      destruct (negb (forallb (matchb transfer_coding) (list_elems (t :: ts)))); [discriminate|].
      destruct (negb (bytes_eqb (last (map coding_name (list_elems (t :: ts))) []) s_chunked)); [discriminate|].
      destruct (negb (is_nil_list (field_values s_content_length fs)) && negb (te_with_cl a)) eqn:G1; [discriminate|].
      destruct (negb (is_nil_list (field_values s_content_length fs)) && negb (te_with_cl b)) eqn:G2; [discriminate|].
      rewrite (gate3 _ _ _ G1 G2).
      destruct ((minor =? 0) && negb (te_in_http10 a)) eqn:G3; [discriminate|].
      destruct ((minor =? 0) && negb (te_in_http10 b)) eqn:G4; [discriminate|].
      rewrite (gate3 _ _ _ G3 G4).
      destruct (negb (bytes_list_eqb (map coding_name (list_elems (t :: ts))) [s_chunked]) && negb (other_codings a)) eqn:G5;
        [discriminate|].
      destruct (negb (bytes_list_eqb (map coding_name (list_elems (t :: ts))) [s_chunked]) && negb (other_codings b)) eqn:G6;
        [discriminate|].
      rewrite (gate3 _ _ _ G5 G6).
      destruct (has_semi (last (list_elems (t :: ts)) []) && negb (chunked_params a)) eqn:G7; [discriminate|].
      destruct (has_semi (last (list_elems (t :: ts)) []) && negb (chunked_params b)) eqn:G8; [discriminate|].
      rewrite (gate3 _ _ _ G7 G8).
      destruct (existsb comp_param (list_elems (t :: ts)) && negb (comp_params a)) eqn:G9; [discriminate|].
      destruct (existsb comp_param (list_elems (t :: ts)) && negb (comp_params b)) eqn:G10; [discriminate|].
      rewrite (gate3 _ _ _ G9 G10). injection Ha as <- <-. injection Hb as <- <-. auto.
  Qed.

  Lemma core3 fuel x r1 y1 r2 y2 :
    exec_core a fuel x = Ok r1 y1 -> exec_core b fuel x = Ok r2 y2 ->
    exec_core (pand a b) fuel x = Ok r1 y1.
  Proof.
    intros H1 H2. unfold exec_core in *. unfold req_body_exec in *.
    destruct (head_loop a fuel x) as [[[[m t] [maj minor]] fs] x1| | |] eqn:Ha; try discriminate.
    destruct (head_loop b fuel x) as [[[[m2 t2] [maj2 minor2]] fs2] x2| | |] eqn:Hb; try discriminate.
    destruct (head3 _ _ _ _ _ _ _ _ Ha Hb) as (E & -> & -> & Hm). injection E as -> -> -> ->. rewrite Hm.
    cbn beta iota in H1, H2 |- *.
    destruct (negb (maj =? 1)); [discriminate|].
    destruct (target_ok a m t) eqn:Ta; [|discriminate]. destruct (target_ok b m t) eqn:Tb; [|discriminate].
    rewrite (target3 _ _ _ _ Ta Tb). cbn [negb].
    destruct (negb (host_ok minor fs)); [discriminate|]. destruct (negb (conn_noctl fs)); [discriminate|].
    destruct (bytes_eqb m s_CONNECT).
    - apply res_map_ok in H1 as (v1 & H1 & ->). apply res_map_ok in H2 as (v2 & H2 & ->).
      destruct (framing3 _ _ _ _ _ _ _ H1 H2) as (_ & _ & Hm'). rewrite Hm'. reflexivity.
    - apply res_map_ok in H1 as (v1 & H1 & ->). apply res_map_ok in H2 as (v2 & H2 & ->).
      destruct (body3 _ _ _ _ _ _ _ _ H1 H2) as (_ & _ & Hm'). rewrite Hm'. reflexivity.
  Qed.

  Theorem pand_accept x : facc a x = true -> facc b x = true -> facc (pand a b) x = true.
  Proof.
    intros Fa Fb. unfold facc, acc, spec in Fa, Fb |- *.
    destruct (exec_fuel a (S (length x)) x) as [[r1 c1] y1| | |] eqn:Ea; try discriminate.
    destruct (exec_fuel b (S (length x)) x) as [[r2 c2] y2| | |] eqn:Eb; try discriminate.
    unfold exec_fuel in Ea, Eb.
    destruct (early a (S (length x)) x); [discriminate|]. destruct (early b (S (length x)) x); [discriminate|].
    pose proof (core3 _ _ _ _ _ _ Ea Eb) as Em.
    unfold exec_fuel. rewrite (early_core_ok _ _ _ _ _ Em), Em. reflexivity.
  Qed.
End Three.

(** ** Consequences *)

Theorem meet_inter : MeetInter.
Proof.
  intros p q x Hp Hq. unfold meet. rewrite pmeet_pand.
  apply pand_accept; [apply canon_canonical|apply canon_canonical| |].
  - rewrite <- (canon_equiv p x). exact Hp.
  - rewrite <- (canon_equiv q x). exact Hq.
Qed.

Theorem meet_is_intersection p q x : facc (meet p q) x = facc p x && facc q x.
Proof.
  destruct (facc p x) eqn:Ep, (facc q x) eqn:Eq; cbn [andb].
  - exact (meet_inter p q x Ep Eq).
  - destruct (facc (meet p q) x) eqn:E; [|reflexivity]. rewrite (meet_lb_r p q x E) in Eq. discriminate.
  - destruct (facc (meet p q) x) eqn:E; [|reflexivity]. rewrite (meet_lb_l p q x E) in Ep. discriminate.
  - destruct (facc (meet p q) x) eqn:E; [|reflexivity]. rewrite (meet_lb_l p q x E) in Ep. discriminate.
Qed.

Theorem principal_all : PrincipalAll.
Proof. exact (proj1 meet_inter_iff_principal meet_inter). Qed.

Theorem minacc_least x : (exists p, facc p x = true) -> Principal x (minacc x).
Proof. exact (minacc_spec x meet_inter). Qed.

Theorem upper_meet_closed_all I p q : Upper I p -> Upper I q -> Upper I (meet p q).
Proof. intros Hp Hq x Hx. apply meet_inter; [apply Hp|apply Hq]; exact Hx. Qed.

Theorem upper_iff_minacc_all L p :
  Representable L -> (UpperL L p <-> forall x, L x = true -> accept_le (minacc x) p).
Proof. exact (upper_iff_minacc L p meet_inter). Qed.

Theorem galois_constructive L (dec : forall p, {UpperL L p} + {~ UpperL L p}) :
  Representable L -> exists a, Galois L a.
Proof. exact (galois_decidable L dec meet_inter). Qed.

Theorem galois_em (em : forall P : Prop, P \/ ~ P) L : Representable L -> exists a, Galois L a.
Proof. exact (galois_classical em L meet_inter). Qed.

Theorem least_upper_iff_exists I : (exists p, Upper I p) -> forall (dec : forall p, {Upper I p} + {~ Upper I p}),
  exists u, LeastUpper I u.
Proof. intros He dec. exact (least_upper_exists I dec (upper_meet_closed_all I) He). Qed.

Theorem minimal_upper_least I u : MinimalUpper I u -> LeastUpper I u.
Proof. exact (minimal_least_of_meet_closed I u (upper_meet_closed_all I)). Qed.
