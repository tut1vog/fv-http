(** * VST proof: ngx_http_parse_request_line (nginx-1.31.10), restructured
    without [goto] in [c/ngx_http_parse_request_line.c].

    The contract is in [Verif_request_line_defs.v].  The body of the loop is
    [switch (state)] over 27 states; the code of each [case] is verified by
    a lemma of its own ([Verif_request_line_a.v] .. [_d.v], [_m.v] ..
    [_m3.v]).  This file puts them together: [switch_all] is the whole
    [switch], [body_ngx_http_parse_request_line] the function. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecRequestLine VerifLib ngx_http_parse_request_line
  Verif_request_line_defs Verif_request_line_split Verif_request_line_a Verif_request_line_b
  Verif_request_line_c Verif_request_line_d Verif_request_line_m Verif_request_line_m3.

Section Switch.
Context {Espec : OracleKind}.
Variables (shr shb shs shu : share) (r b buf : val) (s : list byte) (cap pos : Z)
          (m0 : st) (fx : fixed) (gv : globals).
Local Notation n := (Zlength s).
Local Notation bs := (bytes s).
Local Notation Delta0 := (func_tycontext f_ngx_http_parse_request_line Vprog Gprog nil).
Local Notation fnret := (FNRET shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation preg := (PREG shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation pregp := (fun P => PREGP P shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation brka := (BRKA shr shb shs shu r b buf s cap pos m0 fx gv).

Hypothesis Wshr : writable_share shr.
Hypothesis Wshb : writable_share shb.
Hypothesis Rshs : readable_share shs.
Hypothesis Rshu : readable_share shu.
Hypothesis FCb : field_compatible (tarray tuchar n) [] buf.
Hypothesis Hcap : n <= cap.
Hypothesis Hcap0 : 0 < cap.

(** The code of one [case] that does not fall through, followed by the
    other cases. *)
Lemma case_seq P c rest B :
  semax Delta0 P c (SWP FF B fnret) ->
  semax Delta0 P (Ssequence c rest) (switch_ret_assert (overridePost B fnret)).
Proof.
  intro H. apply semax_seq with FF; [exact H | apply semax_ff].
Qed.

Lemma pregp_intro (P : Prop) k m c stv st R :
  (P -> semax Delta0 (preg k m c stv) st R) ->
  semax Delta0 (pregp P k m c stv) st R.
Proof.
  intro H. unfold PREGP, PREG in *. Intros. apply H. assumption.
Qed.

(** The cases from [i] on. *)
Local Notation rest_from i := (seq_of_labeled_statement (ls_drop i sw_cases)).

(** The host states: [sw_host_end], and the three that fall through into
    it. *)
Lemma chain_host_end k m c stv rest :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 ->
  0 <= s_method m <= Int64.max_unsigned ->
  (s_method m = M_CONNECT \/ exists e, s_se m = PAt e /\ 0 <= e < k) ->
  forall rr, rr = host_end k m c -> STOP s pos m0 k rr ->
  semax Delta0 (preg k m c stv) (Ssequence cs_host_end rest)
    (switch_ret_assert (overridePost (brka k rr) fnret)).
Proof.
  intros. apply case_seq. eapply code_host_end; eauto.
Qed.

Lemma chain_host k m c rest :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 ->
  0 <= s_method m <= Int64.max_unsigned ->
  (s_method m = M_CONNECT \/ exists e, s_se m = PAt e /\ 0 <= e < k) ->
  forall rr, rr = host k m c -> STOP s pos m0 k rr ->
  semax Delta0 (preg k m c 8) (Ssequence cs_host (Ssequence cs_host_end rest))
    (switch_ret_assert (overridePost (brka k rr) fnret)).
Proof.
  intros Hk Hkn Hc Hmt Hse rr Hrr Hstop.
  apply semax_seq with (pregp (rr = host_end k m c) k m c 8).
  - eapply code_host; eauto.
  - apply pregp_intro; intro E. eapply chain_host_end; eauto.
Qed.

Lemma chain_host_start k m c stv rest :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 ->
  0 <= s_method m <= Int64.max_unsigned ->
  (s_method m = M_CONNECT \/ exists e, s_se m = PAt e /\ 0 <= e < k) ->
  forall rr, rr = host_start k m c -> STOP s pos m0 k rr ->
  semax Delta0 (preg k m c stv)
    (Ssequence cs_host_start (Ssequence cs_host (Ssequence cs_host_end rest)))
    (switch_ret_assert (overridePost (brka k rr) fnret)).
Proof.
  intros Hk Hkn Hc Hmt Hse rr Hrr Hstop.
  apply semax_seq with (pregp (rr = host k (set_hs m (PAt k)) c) k (set_hs m (PAt k)) c 8).
  - eapply code_host_start; eauto.
  - apply pregp_intro; intro E. eapply chain_host; eauto.
Qed.

(** [safe] after [state = sw_port] in [sw_port_start]. *)
Lemma safe_port n k m : safe n k m -> s_q m = QPortStart -> safe n k (set_q m QPort).
Proof.
  intros (A & B & C & D & E & F & G) Q. rewrite Q in E. specialize (E eq_refl).
  unfold safe. cbn [set_q s_q s_major s_minor s_method s_rs s_se s_re hostish].
  split; [exact A|]. split; [exact B|]. split; [exact C|].
  split; [intro H; discriminate H|]. split; [intros _; exact E|].
  split; [intro H; discriminate H|]. exact G.
Qed.

(** The statement of the goal is (convertible to) [st]: the selected
    [case] and those after it. *)
Ltac sel st :=
  match goal with |- semax _ _ ?st0 _ => change st0 with st end.

(** [switch (state)]: the iteration on the byte [c] at offset [k] with
    fields [m].  It leaves the switch with the fields of [RCont m'], or
    returns the result of the call. *)
Lemma switch_all k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c (sst_code (s_q m)))
    (Sswitch (Etempvar _state tint) sw_cases)
    (overridePost (brka k (step bs k m c)) fnret).
Proof.
  intros Hk Hkn Hc Hsafe Hstop.
  pose proof Hsafe as (_ & _ & Hmt & _ & Hse & _). apply mt_range in Hmt.
  apply semax_switch_PQR with (n := sst_code (s_q m)).
  { reflexivity. }
  { unfold PREG. entailer!!. }
  { unfold PREG. entailer!!. }
  destruct (s_q m) eqn:Hq.
  Ltac hfin :=
    first [ solve [match goal with Hq : s_q _ = _, Hse : hostish _ = true -> _ |- _ =>
                     rewrite Hq in Hse; auto end]
          | solve [unfold step; match goal with Hq : s_q _ = _ |- _ => rewrite Hq end;
                   reflexivity] ].
  - sel (Ssequence cs_start (rest_from 1%nat)). apply case_seq. apply case_start; auto.
  - sel (Ssequence cs_method (rest_from 2%nat)). apply case_seq. apply case_method; auto.
  - sel (Ssequence cs_sp_uri (rest_from 3%nat)). apply case_seq. apply case_sp_uri; auto.
  - sel (Ssequence cs_schema (rest_from 4%nat)). apply case_seq. apply case_schema; auto.
  - sel (Ssequence cs_schema_sl (rest_from 5%nat)). apply case_seq.
    apply case_schema_sl; auto.
  - sel (Ssequence cs_schema_slsl (rest_from 6%nat)). apply case_seq.
    apply case_schema_slsl; auto.
  - (* sw_spaces_before_host *)
    sel (Ssequence cs_sp_host
              (Ssequence cs_host_start (Ssequence cs_host (Ssequence cs_host_end
                 (rest_from 10%nat))))).
    apply semax_seq with (pregp (step bs k m c = host_start k m c) k m c 6).
    + apply code_sp_host; auto.
    + apply pregp_intro; intro E.
      apply chain_host_start; auto; hfin.
  - (* sw_host_start *)
    sel (Ssequence cs_host_start (Ssequence cs_host (Ssequence cs_host_end
              (rest_from 10%nat)))).
    apply chain_host_start; auto; hfin.
  - (* sw_host *)
    sel (Ssequence cs_host (Ssequence cs_host_end (rest_from 10%nat))).
    apply chain_host; auto; hfin.
  - (* sw_host_end *)
    sel (Ssequence cs_host_end (rest_from 10%nat)).
    apply chain_host_end; auto; hfin.
  - sel (Ssequence cs_ip_lit (rest_from 11%nat)). apply case_seq. apply case_ip_lit; auto.
  - (* sw_port_start, which falls through into sw_port *)
    sel (Ssequence cs_port_start (Ssequence cs_port (rest_from 13%nat))).
    apply semax_seq
      with (pregp (step bs k m c = step bs k (set_q m QPort) c) k (set_q m QPort) c 12).
    + apply code_port_start; auto.
    + apply pregp_intro; intro E. rewrite E. apply case_seq.
      assert (Hs' := safe_port n k m Hsafe Hq).
      assert (Hst' : STOP s pos m0 k (step bs k (set_q m QPort) c))
        by (rewrite <- E; exact Hstop).
      apply case_port; auto.
  - sel (Ssequence cs_port (rest_from 13%nat)). apply case_seq. apply case_port; auto.
  - sel (Ssequence cs_after_slash (rest_from 14%nat)). apply case_seq.
    apply case_after_slash; auto.
  - sel (Ssequence cs_check_uri (rest_from 15%nat)). apply case_seq.
    apply case_check_uri; auto.
  - sel (Ssequence cs_uri (rest_from 16%nat)). apply case_seq. apply case_uri; auto.
  - sel (Ssequence cs_http_09 (rest_from 17%nat)). apply case_seq. apply case_http_09; auto.
  - sel (Ssequence cs_http_H (rest_from 18%nat)). apply case_seq. apply case_http_H; auto.
  - sel (Ssequence cs_http_HT (rest_from 19%nat)). apply case_seq. apply case_http_HT; auto.
  - sel (Ssequence cs_http_HTT (rest_from 20%nat)). apply case_seq.
    apply case_http_HTT; auto.
  - sel (Ssequence cs_http_HTTP (rest_from 21%nat)). apply case_seq.
    apply case_http_HTTP; auto.
  - sel (Ssequence cs_first_major (rest_from 22%nat)). apply case_seq.
    apply case_first_major; auto.
  - sel (Ssequence cs_major (rest_from 23%nat)). apply case_seq. apply case_major; auto.
  - sel (Ssequence cs_first_minor (rest_from 24%nat)). apply case_seq.
    apply case_first_minor; auto.
  - sel (Ssequence cs_minor (rest_from 25%nat)). apply case_seq. apply case_minor; auto.
  - sel (Ssequence cs_sp_after_digit (rest_from 26%nat)). apply case_seq.
    apply case_sp_after_digit; auto.
  - sel (Ssequence cs_almost (rest_from 27%nat)). apply case_seq. apply case_almost; auto.
Qed.

End Switch.

(** ** The function *)

(** The loop invariant, the state at [continue] (the byte at [k] has been
    consumed) and the state after the loop. *)
Definition INV shr shb shs shu r b buf (s : list byte) (cap pos : Z) (m0 : st) (fx : fixed)
    (gv : globals) : environ -> mpred :=
  EX k : Z, EX m : st,
  PROPx [pos <= k <= Zlength s;
         run (bytes s) pos (sublist pos k (bytes s)) m0 = OAgain k m;
         safe (Zlength s) k m]
  (LOCALx [temp _p (offset_val k buf); temp _state (vs (sst_code (s_q m)));
           gvars gv; temp _r r; temp _b b]
  (SEPx (req_at shr fx buf (vl (sst_code (s_q m0))) (f_ver fx) m r
         ++ rest_at shb shs shu b buf s cap pos gv))).

Definition CONT shr shb shs shu r b buf (s : list byte) (cap pos : Z) (m0 : st) (fx : fixed)
    (gv : globals) : environ -> mpred :=
  EX k : Z, EX m : st,
  PROPx [pos <= k < Zlength s;
         run (bytes s) pos (sublist pos (k + 1) (bytes s)) m0 = OAgain (k + 1) m;
         safe (Zlength s) (k + 1) m]
  (LOCALx [temp _p (offset_val k buf); temp _state (vs (sst_code (s_q m)));
           gvars gv; temp _r r; temp _b b]
  (SEPx (req_at shr fx buf (vl (sst_code (s_q m0))) (f_ver fx) m r
         ++ rest_at shb shs shu b buf s cap pos gv))).

Definition BRK shr shb shs shu r b buf (s : list byte) (cap pos : Z) (m0 : st) (fx : fixed)
    (gv : globals) : environ -> mpred :=
  EX m : st,
  PROPx [run (bytes s) pos (sublist pos (Zlength s) (bytes s)) m0 = OAgain (Zlength s) m;
         safe (Zlength s) (Zlength s) m]
  (LOCALx [temp _p (offset_val (Zlength s) buf); temp _state (vs (sst_code (s_q m)));
           gvars gv; temp _r r; temp _b b]
  (SEPx (req_at shr fx buf (vl (sst_code (s_q m0))) (f_ver fx) m r
         ++ rest_at shb shs shu b buf s cap pos gv))).

Lemma body_ngx_http_parse_request_line :
  semax_body Vprog Gprog f_ngx_http_parse_request_line ngx_http_parse_request_line_spec.
Proof.
  start_function.
  match goal with H : safe _ _ _ |- _ => rename H into Hsafe0 end.
  assert (Hbs : Zlength (bytes s) = Zlength s) by (unfold bytes; apply Zlength_map).
  assert_PROP (field_compatible (tarray tuchar (Zlength s)) [] buf) as FCb by entailer!.
  assert (Pbuf : isptr buf) by (destruct FCb; auto).
  assert (LEN := array_len_fits _ _ FCb).
  assert (Hq0 : 0 <= sst_code (s_q m0) <= 26) by (destruct (s_q m0); simpl; lia).
  unfold req_rep.
  forward.
  forward.
  rewrite Int64.unsigned_repr by rep_lia.
  forward.
  forward_loop (INV shr shb shs shu r b buf s cap pos m0 fx gv)
  continue: (CONT shr shb shs shu r b buf s cap pos m0 fx gv)
  break: (BRK shr shb shs shu r b buf s cap pos m0 fx gv).
  - unfold INV. Exists pos m0.
    erewrite <- sep_cons_app by (apply req_split).
    unfold rest_at, req_rep. entailer!!.
    rewrite sublist_nil. reflexivity.
  - unfold INV. Intros k m. rl_simpl.
    match goal with H : run _ _ _ _ = OAgain _ _ |- _ => rename H into Hrun end.
    match goal with H : safe _ _ _ |- _ => rename H into Hsafe end.
    match goal with H : pos <= k <= Zlength s |- _ => rename H into Hk end.
    forward.
    forward_if.
    { apply test_order_offsets; [auto | wvp_buf | wvp_buf]. }
    2: { match goal with H : context [sem_cmp_pp Clt _ _] |- _ => rename H into HF end.
         rewrite (cmp_lt_buf (Zlength s)) in HF by (auto; lia).
         destruct (Z.ltb_spec k (Zlength s)); [unfold typed_false in HF; simpl in HF; discriminate|].
         forward. unfold BRK. Exists m. replace k with (Zlength s) in * by lia. rl_simpl.
         entailer!!. }
    match goal with H : context [sem_cmp_pp Clt _ _] |- _ => rename H into HT end.
    rewrite (cmp_lt_buf (Zlength s)) in HT by (auto; lia).
    destruct (Z.ltb_spec k (Zlength s)) as [Hkn|];
      [|unfold typed_true in HT; simpl in HT; discriminate].
    clear HT.
    assert_PROP (offset_val k buf = field_address (tarray tuchar (Zlength s)) [ArraySubsc k] buf)
      as Hpk.
    { entailer!. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
    forward.
    { entailer!!. unfold Vubyte. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite Znth_map by lia. unfold Vubyte.
    remember (Byte.unsigned (Znth k s)) as c eqn:Ec.
    assert (Hc : 0 <= c <= 255) by (subst c; rep_lia).
    assert (Hcz : Znth k (bytes s) = c)
      by (subst c; unfold bytes; rewrite Znth_map; auto; lia).
    forward.
    rewrite ze8 by lia.
    assert (Hnext : run (bytes s) pos (sublist pos (k + 1) (bytes s)) m0
                    = lift k (step (bytes s) k m c)).
    { rewrite <- Hcz. apply run_next; auto; lia. }
    assert (Hstop : STOP s pos m0 k (step (bytes s) k m c)).
    { intros o E Ho. unfold res_of, parse. f_equal.
      apply (run_stop (bytes s) pos k m0); auto; try lia. rewrite Hnext; auto. }
    clear Ec Hcz.
    eapply semax_post;
      [ .. | eapply semax_pre;
             [ | eapply semax_Delta_subsumption;
                 [ | apply (switch_all shr shb shs shu r b buf s cap pos m0 fx gv)
                       with (k := k) (m := m) (c := c); auto; lia ] ] ].
    6: { (* the lemmas are about the function's own type context; here the
            table of function specifications is abstract *)
         split; [|split; [|split; [|split; [|split]]]].
         - intro id. change (temp_types Delta) with
             (temp_types (func_tycontext f_ngx_http_parse_request_line Vprog Gprog nil)).
           destruct (Maps.PTree.get id
                       (temp_types (func_tycontext f_ngx_http_parse_request_line Vprog Gprog nil)));
             auto.
         - intro id. reflexivity.
         - reflexivity.
         - intro id. hnf. change (glob_types Delta) with
             (glob_types (func_tycontext f_ngx_http_parse_request_line Vprog Gprog nil)).
           destruct (Maps.PTree.get id
                       (glob_types (func_tycontext f_ngx_http_parse_request_line Vprog Gprog nil)));
             auto.
         - intro id. simpl. rewrite ?Maps.PTree.gempty. first [exact I | hnf; auto].
         - intro id. apply Annotation_sub_refl. }
    + (* out of the switch: on to [p++] *)
      unfold_abbrev_ret. unfold FNRET. simpl_ret_assert.
      unfold BRKA. Intros m'.
      match goal with H : step _ _ _ _ = RCont _ |- _ => rename H into Hs end.
      rewrite Hs in Hnext. cbn [lift] in Hnext.
      assert (Hsafe' : safe (Zlength s) (k + 1) m') by (eapply step_safe; eauto; lia).
      unfold CONT. Exists k m'. rl_simpl. entailer!!.
    + unfold_abbrev_ret. unfold FNRET. simpl_ret_assert.
      rewrite FF_sepcon. apply andp_left2. apply FF_left.
    + unfold_abbrev_ret. unfold FNRET. simpl_ret_assert.
      rewrite FF_sepcon. apply andp_left2. apply FF_left.
    + (* a [return] inside the switch: the contract's postcondition *)
      intro vl0. unfold_abbrev_ret. unfold FNRET. simpl_ret_assert.
      rewrite <- rl_post_eq. apply ENTAIL_refl.
    + (* the state at the switch *)
      unfold PREG. rl_simpl. entailer!!.
  - (* p++ *)
    unfold CONT. Intros k m. rl_simpl.
    forward.
    unfold INV. Exists (k + 1) m. rl_simpl. entailer!!.
  - (* after the loop: NGX_AGAIN *)
    unfold BRK. Intros m. rl_simpl.
    match goal with H : run _ _ _ _ = OAgain _ _ |- _ => rename H into Hrun end.
    assert (Hp : res_of s pos m0 = finish (OAgain (Zlength s) m)).
    { unfold res_of, parse. rewrite run_full by lia. rewrite Hbs, Hrun. reflexivity. }
    forward.
    forward.
    forward.
    rewrite Hp. rewrite req_split. res_simpl. cbn [fold_right_sepcon].
    rewrite Int.signed_repr by (destruct (s_q m); simpl; rep_lia).
    entailer!!.
Qed.
