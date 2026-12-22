(** * VST proof: ngx_http_process_user_agent (nginx-1.31.10 src/http/ngx_http_request.c:1953) (IV55) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral LibcAdaptStr SpecStrn StrnLemmas HdrModel HdrDefs HdrLemmas
  ngx_http_header_handlers.
Local Open Scope logic.

Lemma needles_nz : Forall (Forall (needle_ok false))
  [s_msie; s_sv1; s_opera; s_gecko; s_chrome; s_safari; s_macosx; s_konqueror].
Proof.
  unfold s_msie, s_sv1, s_opera, s_gecko, s_chrome, s_safari, s_macosx, s_konqueror, str. simpl.
  repeat constructor; unfold needle_ok; intro E; apply (f_equal Byte.unsigned) in E; vm_compute in E; discriminate E.
Qed.

(** The occurrence of ["MSIE "]: inside the string, before the NUL that
    ends it, and not at its very end when the value has no trailing space. *)
Lemma pre_eq_len ci t : forall s, pre_eq ci t s = true -> Zlength t <= Zlength s.
Proof.
  induction t as [|a t IH]; intros s H; [rewrite Zlength_nil; apply Zlength_nonneg|].
  destruct s as [|b s]; [discriminate|]. apply andb_true_iff in H as [_ H]. apply IH in H.
  rewrite !Zlength_cons. lia.
Qed.

Lemma pre_eq_nth t : forall s i, pre_eq false t s = true -> 0 <= i < Zlength t -> Znth i s = Znth i t.
Proof.
  induction t as [|a t IH]; intros [|b s] i H R; simpl in H; try discriminate;
    rewrite ?Zlength_cons, ?Zlength_nil in R; try lia.
  apply andb_true_iff in H as [E H]. destruct (zeq i 0) as [->|N].
  - rewrite !Znth_0_cons. unfold beq in E. apply Z.eqb_eq in E. unfold ub in E.
    rewrite <- (Byte.repr_unsigned a), <- (Byte.repr_unsigned b), E. reflexivity.
  - rewrite !Znth_pos_cons by lia. apply IH; [exact H|lia].
Qed.

Lemma findsub_pre t : forall s i, findsub false t s = Some i -> 0 <= i /\ pre_eq false t (sublist i (Zlength s) s) = true.
Proof.
  induction s as [|b s IH]; intros i H; [discriminate|]. cbn [findsub] in H.
  destruct (pre_eq false t (b :: s)) eqn:P.
  - injection H as <-. split; [lia|]. rewrite sublist_same by auto. exact P.
  - destruct (findsub false t s) as [j|]; [|discriminate]. injection H as <-. destruct (IH j eq_refl) as [J K].
    split; [lia|]. rewrite Zlength_cons. rewrite (sublist_S_cons (Z.succ j)) by lia.
    replace (Z.succ j - 1) with j by lia. replace (Z.succ (Zlength s) - 1) with (Zlength s) by lia. exact K.
Qed.

Lemma msie_at vb vn i : 0 <= vn -> Zlength vb = vn + 1 -> Znth vn vb = Byte.zero ->
  (0 < vn -> Znth (vn - 1) vb <> Byte.repr 32) ->
  findsub false s_msie (cstr vb) = Some i -> 0 <= i /\ i + 5 < vn.
Proof.
  intros V L Z T F.
  assert (Hz : In Byte.zero vb) by (rewrite <- Z; apply Znth_In; lia).
  pose proof (nul_lt vb Hz) as N.
  assert (LC : Zlength (cstr vb) = nul vb) by (rewrite cstr_prefix, Zlength_sublist; lia).
  destruct (findsub_pre _ _ _ F) as [I P].
  assert (S5 : Zlength s_msie = 5) by reflexivity.
  destruct (zlt (Zlength (cstr vb)) i) as [B|B].
  { rewrite sublist_nil_gen in P by lia. discriminate P. }
  pose proof (pre_eq_len _ _ _ P) as M. rewrite S5, Zlength_sublist in M by lia.
  split; [exact I|]. destruct (zlt (i + 5) vn) as [|G]; [assumption|exfalso].
  assert (i + 5 = vn) by lia. assert (nul vb = vn) by lia.
  apply T; [lia|]. pose proof (pre_eq_nth _ _ 4 P ltac:(lia)) as Q.
  rewrite Znth_sublist in Q by lia. rewrite Znth_cstr in Q by lia.
  replace (vn - 1) with (4 + i) by lia. rewrite Q. reflexivity.
Qed.

(** ** Pointer comparisons within the value *)

Lemma arr_wvp sh n (l : list val) p k : readable_share sh -> 0 < n -> 0 <= k <= n ->
  data_at sh (tarray tuchar n) l p * TT |-- weak_valid_pointer (offset_val k p).
Proof.
  intros. apply sepcon_weak_valid_pointer1. eapply derives_trans; [apply data_at_memory_block|].
  replace (sizeof (tarray tuchar n)) with n by (simpl; lia).
  apply memory_block_weak_valid_pointer; try lia. apply readable_nonidentity; auto.
Qed.

Lemma test_order_offsets P buf k1 k2 : isptr buf ->
  P |-- weak_valid_pointer (offset_val k1 buf) -> P |-- weak_valid_pointer (offset_val k2 buf) ->
  P |-- denote_tc_test_order (offset_val k1 buf) (offset_val k2 buf).
Proof.
  intros Hp H1 H2. destruct buf; try contradiction. unfold denote_tc_test_order, test_order_ptrs. simpl.
  unfold sameblock. simpl. destruct (peq b b) as [E|C]; [|congruence]. simpl. apply andp_right; auto.
Qed.

Lemma cmp_lt_buf n buf k1 k2 : field_compatible (tarray tuchar n) [] buf -> 0 <= k1 <= n -> 0 <= k2 <= n ->
  force_val (sem_cast_i2bool (compare_pp Clt (offset_val k1 buf) (offset_val k2 buf))) =
  Vint (if k1 <? k2 then Int.one else Int.zero).
Proof.
  intros (Hp & _ & Hsz & _) ? ?. destruct buf; try contradiction. simpl in Hsz. pose proof (Ptrofs.unsigned_range i).
  unfold compare_pp. simpl. rewrite if_true by reflexivity. unfold Ptrofs.ltu. rewrite Z.mul_1_l, Z.max_r in Hsz by lia.
  rewrite !Ptrofs.add_unsigned. rewrite (Ptrofs.unsigned_repr k1), (Ptrofs.unsigned_repr k2) by rep_lia.
  rewrite !Ptrofs.unsigned_repr by rep_lia. destruct (zlt _ _), (Z.ltb_spec k1 k2); try lia; reflexivity.
Qed.

(** ** The function *)

Lemma is_byte_val b : is_int I8 Unsigned (Vubyte b).
Proof. unfold Vubyte. simpl. rewrite Int.unsigned_repr; rep_lia. Qed.
Lemma byte_int b k : 0 <= k <= 255 -> Int.repr (Byte.unsigned b) = Int.repr k -> ub b = k.
Proof. intros K E. apply repr_inj_unsigned in E; [exact E|rep_lia|rep_lia]. Qed.

(** The end of a branch: the memory, with the flags of the model. *)
Ltac flags_sep :=
  unfold flags_rep, ua_lits, lit;
  cbn [f_msie f_msie6 f_opera f_gecko f_chrome f_safari f_konqueror
       set_msie set_msie6 set_opera set_gecko set_chrome set_safari set_konqueror]; cancel.
Ltac flags_done := entailer!; flags_sep.
Ltac tcf := match goal with |- _ |-- denote_tc_test_eq (found ?ci ?t ?vb ?vd) _ =>
  match goal with SH : readable_share ?sh |- _ =>
    apply derives_trans with (data_at sh (tarray tuchar (Zlength vb)) (map Vubyte vb) vd * TT);
    [cancel | apply found_tc_frame; auto] end end.
Ltac nz k := let H := fresh in pose proof needles_nz as H; rewrite Forall_forall in H; apply H; simpl; tauto.
Ltac find shv vd vb gv k s n :=
  forward_call (shv, vd, vb, Ers, gv k, s ++ [Byte.zero], n);
  [ split; [cbv; discriminate |]; change (sublist 0 (n + 1) (s ++ [Byte.zero])) with s; nz k
  | change (sublist 0 (n + 1) (s ++ [Byte.zero])) with s ].

Ltac ms := match goal with
  | Q := _, Fi : findsub false s_msie _ = Some _, C : (_ <? _) = true, E6 : _ |- _ =>
      unfold Q, ua_msie; rewrite Fi, C; cbv zeta; try match goal with b6 := Znth (_ + 6) _, b5 := Znth (_ + 5) _ |- _ => fold b6 b5 end;
      match goal with b6 := Znth (_ + 6) _, E : ub ?b = 46 |- _ => rewrite E; cbn [Z.eqb Pos.eqb]
                    | b6 := Znth (_ + 6) _, E : (ub ?b =? 46) = false |- _ => rewrite E end end.

(** The two outcomes of a search. *)
Ltac no B := match goal with P : isptr ?vd, H : match findsub ?c ?t ?l with _ => _ end = nullval |- _ =>
  let N := fresh "Bt" in assert (N : B = false) by
    (unfold B, has; revert H; destruct (findsub c t l); [destruct vd; try contradiction; intro; discriminate | reflexivity]);
  clear H end.
Ltac yes B := match goal with H : isptr (match findsub ?c ?t ?l with _ => _ end) |- _ =>
  let N := fresh "Bt" in assert (N : B = true) by
    (unfold B, has; revert H; destruct (findsub c t l); [reflexivity | intros []]); clear H end.
Ltac rs := match goal with Q := _, C2 : andb (Int.eq _ _) _ = true, B3 := _, B4 := _, B5 := _, B6 := _, B7 := _ |- _ =>
  unfold Q, ua_rest; rewrite C2; fold B3 B4 B5 B6 B7 end.

Lemma body_ngx_http_process_user_agent {XR : Type} (Rq : XR -> mpred) :
  semax_body Vprog (Gprog Rq) f_ngx_http_process_user_agent ngx_http_process_user_agent_spec.
Proof.
  start_function.
  rename H into FCh, H0 into FCes, H1 into Hoff, H2 into Hvn, H3 into Lvb, H4 into Zvb, H5 into Tvb.
  assert (Hz : In Byte.zero vb) by (rewrite <- Zvb; apply Znth_In; lia).
  unfold flags_rep at 1. Intros.
  assert_PROP (field_compatible treq (DOT _headers_in DOT _msie) r) as FCr' by entailer!.
  pose proof (fc_root _ _ _ FCr') as FCr.
  replace (vn + 1)%Z with (Zlength vb) by lia.
  forward_call (r, h, off, es).
  forward_if; [discriminate |].
  forward.
  unfold ua_lits, lit. Intros.
  assert_PROP (isptr vd) as Pvd by entailer!.
  find shv vd vb gv ___stringlit_5 s_msie 4.
  assert (Mi : forall i, findsub false s_msie (cstr vb) = Some i -> 0 <= i /\ i + 5 < vn).
  { intros i Fi. apply (msie_at vb vn i Hvn Lvb Zvb); [|exact Fi]. intros P. apply Tvb. lia. }
  set (c1 := match findsub false s_msie (cstr vb) with Some i => i + 7 <? vn | None => false end).
  freeze [1;2;3;5;6;7;8;9;10;11;12;13;14;15;16;17;18] FR.
  forward_if (PROP ()
    LOCAL (temp _t'4 (Vint (if c1 then Int.one else Int.zero)); temp _msie (found false s_msie vb vd);
           temp _user_agent vd; gvars gv; temp _r r; temp _h h)
    SEP (data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd; FRZL FR;
         @field_at CompSpecs shv telt (DOT _value) (vl vn, vd) h)).
  { tcf. }
  { unfold found in *. destruct (findsub false s_msie (cstr vb)) as [i|] eqn:Fi; [|contradiction].
    destruct (Mi i eq_refl) as [I0 I5].
    assert_PROP (field_compatible (tarray tuchar (Zlength vb)) [] vd) as FCv by entailer!.
    assert (P7 : force_val (sem_add_ptr_int tuchar Signed (offset_val i vd) (vi 7)) = offset_val (i + 7) vd).
    { destruct vd; try contradiction. simpl. unfold sem_add_ptr_int. simpl. rewrite Ptrofs.add_assoc. f_equal. f_equal.
      normalize. }
    assert (Pn : force_val (sem_add_ptr_long tuchar vd (vl vn)) = offset_val vn vd).
    { destruct FCv as (_ & _ & Sz & _). destruct vd; try contradiction. simpl in Sz. pose proof (Ptrofs.unsigned_range i0).
      simpl. unfold sem_add_ptr_long. simpl. f_equal. f_equal. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
      unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia. reflexivity. }
    forward. forward.
    { entailer!. apply test_order_offsets; [exact Pvd| |];
        (eapply derives_trans; [| apply (arr_wvp shv (Zlength vb) (map Vubyte vb) vd); [auto | lia | lia]]; cancel). }
    { entailer!. subst c1. symmetry. apply (cmp_lt_buf (Zlength vb)); [exact FCv | lia | lia]. } }
  { forward. subst c1. unfold found in *. destruct (findsub false s_msie (cstr vb)); [destruct vd; try contradiction; discriminate|].
    entailer!. }
  set (Q := (PROP () LOCAL (temp _user_agent vd; gvars gv; temp _r r; temp _h h)
    SEP (data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd;
         cells (slot r off) (map fst es ++ [h]); hashes es; @field_at CompSpecs shv telt (DOT _value) (vl vn, vd) h;
         flags_rep r (ua_msie vb vn F); ua_lits gv))%assert).
  forward_if Q.
  { assert (C1 : c1 = true) by (destruct c1; [reflexivity|contradiction]). subst c1.
    destruct (findsub false s_msie (cstr vb)) as [i|] eqn:Fi; [|discriminate C1]. pose proof C1 as C1b.
    apply Z.ltb_lt in C1. destruct (Mi i eq_refl) as [I0 I5].
    replace (found false s_msie vb vd) with (offset_val i vd) by (unfold found; rewrite Fi; reflexivity).
    assert_PROP (field_compatible (tarray tuchar (Zlength vb)) [] vd) as FCv by entailer!.
    assert (At : forall k, 0 <= k <= 8 -> i + k < Zlength vb ->
      force_val (sem_add_ptr_int tuchar Signed (offset_val i vd) (vi k)) = field_address (tarray tuchar (Zlength vb)) [ArraySubsc (i + k)] vd).
    { intros k K1 K2. rewrite field_address_offset by auto with field_compatible. destruct vd; try contradiction.
      simpl. unfold sem_add_ptr_int. simpl. rewrite Ptrofs.add_assoc. f_equal. f_equal. normalize. }
    thaw FR. forward.
    pose proof (At 6 ltac:(lia) ltac:(lia)) as A6. pose proof (At 5 ltac:(lia) ltac:(lia)) as A5.
    forward.
    { entailer!. apply is_byte_val. }
    rewrite Znth_map by lia.
    set (b6 := Znth (i + 6) vb) in *. set (b5 := Znth (i + 5) vb) in *.
    forward_if.
    { match goal with H : Byte.unsigned b6 = 46 |- _ => change (ub b6 = 46) in H; rename H into E6 end.
      forward.
      { entailer!. apply is_byte_val. }
      rewrite Znth_map by lia. fold b5.
      forward_if.
      - (* '4' *) match goal with H : _ = 52 |- _ => change (ub b5 = 52) in H; rename H into E5 end.
        forward. forward. ms. rewrite E5. flags_done.
      - (* '5' *) match goal with H : _ = 53 |- _ => change (ub b5 = 53) in H; rename H into E5 end.
        forward. forward. ms. rewrite E5. flags_done.
      - (* '6' *) match goal with H : _ = 54 |- _ => change (ub b5 = 54) in H; rename H into E5 end.
        set (tl := sublist (i + 8) (Zlength vb) vb).
        assert (Ltl : Zlength tl = Zlength vb - (i + 8)) by (unfold tl; rewrite Zlength_sublist; lia).
        assert (Ztl : In Byte.zero tl).
        { rewrite <- Zvb. replace vn with (vn - (i + 8) + (i + 8)) by lia. rewrite <- (Znth_sublist (i + 8) (vn - (i + 8)) (Zlength vb) vb) by lia.
          apply Znth_In. fold tl. lia. }
        assert (Sp : data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd =
          data_at shv (tarray tuchar (i + 8)) (sublist 0 (i + 8) (map Vubyte vb)) vd *
          data_at shv (tarray tuchar (Zlength tl)) (map Vubyte tl) (offset_val (i + 8) vd)).
        { rewrite (split2_data_at_Tarray_tuchar shv (Zlength vb) (i + 8)) by (rewrite ?Zlength_map; lia).
          rewrite field_address0_offset by auto with field_compatible.
          simpl nested_field_offset. rewrite Z.mul_1_l, Z.add_0_l. unfold tl. rewrite Zlength_sublist, !sublist_map by lia. reflexivity. }
        rewrite Sp. Intros.
        find shv (offset_val (i + 8) vd) tl gv ___stringlit_6 s_sv1 2.
        assert (Ptl : isptr (offset_val (i + 8) vd)) by (destruct vd; try contradiction; exact I).
        set (S1 := has false s_sv1 (cstr tl)) in *.
        forward_if (PROP () LOCAL (temp _user_agent vd; gvars gv; temp _r r; temp _h h)
          SEP (data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd;
               cells (slot r off) (map fst es ++ [h]); hashes es; @field_at CompSpecs shv telt (DOT _value) (vl vn, vd) h;
               flags_rep r (if S1 then set_msie Int.one F else set_msie6 Int.one (set_msie Int.one F)); ua_lits gv)).
        { tcf. }
        { match goal with H : found _ _ _ _ = _ |- _ => apply found_null_has in H; [|exact Ptl]; fold S1 in H; rename H into St end.
          forward. rewrite Sp, St. flags_done. }
        { match goal with H : found _ _ _ _ <> _ |- _ => assert (St : S1 = true) by
            (unfold S1; destruct (has false s_sv1 (cstr tl)) eqn:X; [reflexivity|]; exfalso; apply H; apply found_has; assumption) end.
          forward. rewrite Sp, St. flags_done. }
        forward. ms. rewrite E5, <- Lvb. fold tl S1. cbn [Z.eqb Pos.eqb orb]. entailer!.
      - (* another version *)
        repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => rewrite !Int.unsigned_repr in H by rep_lia end.
        repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => rewrite !Int.unsigned_repr in H by rep_lia end.
        repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => rewrite !Int.unsigned_repr in H by rep_lia end.
        repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => rewrite !Int.unsigned_repr in H by rep_lia end.
        repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => rewrite !Int.unsigned_repr in H by rep_lia end.
        repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => rewrite !Int.unsigned_repr in H by rep_lia end.
        repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => rewrite !Int.unsigned_repr in H by rep_lia end.
        repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => rewrite !Int.unsigned_repr in H by rep_lia end.
        forward. ms. change (Byte.unsigned b5) with (ub b5) in *.
        repeat match goal with H : ub b5 <> _ |- _ => apply Z.eqb_neq in H; rewrite H; clear H end. cbn [orb]. flags_done. }
    { match goal with H : Byte.unsigned b6 <> 46 |- _ => change (ub b6 <> 46) in H; apply Z.eqb_neq in H; rename H into E6 end.
      forward. ms. flags_done. } }
  { forward. thaw FR. subst c1. unfold Q, ua_msie. destruct (findsub false s_msie (cstr vb)) as [i|]; [|flags_done].
    destruct (i + 7 <? vn); [discriminate|]. flags_done. }
  unfold Q; clear Q.
  set (F1 := ua_msie vb vn F). set (B2 := has false s_opera (cstr vb)).
  unfold ua_lits, lit. Intros.
  find shv vd vb gv ___stringlit_7 s_opera 4.
  forward_if (PROP () LOCAL (temp _user_agent vd; gvars gv; temp _r r; temp _h h)
    SEP (data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd;
         cells (slot r off) (map fst es ++ [h]); hashes es; @field_at CompSpecs shv telt (DOT _value) (vl vn, vd) h;
         flags_rep r (ua_opera vb F1); ua_lits gv)).
  { tcf. }
  { yes B2. unfold flags_rep. Intros. forward. forward. forward. unfold ua_opera. fold B2. rewrite Bt. flags_done. }
  { no B2. forward. unfold ua_opera. fold B2. rewrite Bt. flags_done. }
  set (F2 := ua_opera vb F1).
  set (c2 := andb (Int.eq (f_msie F2) Int.zero) (Int.eq (f_opera F2) Int.zero)).
  unfold flags_rep. Intros.
  forward.
  forward_if (PROP () LOCAL (temp _t'12 (Vint (if c2 then Int.one else Int.zero)); temp _user_agent vd; gvars gv; temp _r r; temp _h h)
    SEP (data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd;
         cells (slot r off) (map fst es ++ [h]); hashes es; @field_at CompSpecs shv telt (DOT _value) (vl vn, vd) h;
         flags_rep r F2; ua_lits gv)).
  { forward. forward. subst c2. match goal with H : f_msie F2 = _ |- _ => rewrite H end.
    rewrite Int.eq_true. cbn [andb]. entailer!; [destruct (Int.eq (f_opera F2) Int.zero); reflexivity | flags_sep; match goal with H : f_msie F2 = _ |- _ => rewrite H end; cancel]. }
  { forward. subst c2. match goal with H : f_msie F2 <> _ |- _ => rewrite (Int.eq_false _ _ H) end. cbn [andb]. flags_done. }
  set (Q := (PROP () LOCAL (temp _r r; temp _h h; gvars gv)
    SEP (data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd;
         cells (slot r off) (map fst es ++ [h]); hashes es; @field_at CompSpecs shv telt (DOT _value) (vl vn, vd) h;
         flags_rep r (ua_rest vb F2); ua_lits gv))%assert).
  forward_if Q.
  { assert (C2 : c2 = true) by (destruct c2; [reflexivity|contradiction]). unfold c2 in C2.
    unfold flags_rep, ua_lits, lit. Intros.
    set (B3 := has false s_gecko (cstr vb)). set (B4 := has false s_chrome (cstr vb)).
    set (B5 := has false s_safari (cstr vb)). set (B6 := has false s_macosx (cstr vb)). set (B7 := has false s_konqueror (cstr vb)).
    find shv vd vb gv ___stringlit_8 s_gecko 5.
    forward_if. { tcf. }
    { yes B3. forward. rs. rewrite Bt. flags_done. }
    no B3. rename Bt into N3.
    find shv vd vb gv ___stringlit_9 s_chrome 6.
    forward_if. { tcf. }
    { yes B4. forward. rs. rewrite N3, Bt. flags_done. }
    no B4. rename Bt into N4.
    find shv vd vb gv ___stringlit_11 s_safari 6.
    forward_if (PROP () LOCAL (temp _t'8 (Vint (if andb B5 B6 then Int.one else Int.zero)); temp _user_agent vd; gvars gv; temp _r r; temp _h h)
      SEP (data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd;
         cells (slot r off) (map fst es ++ [h]); hashes es; @field_at CompSpecs shv telt (DOT _value) (vl vn, vd) h;
         flags_rep r F2; ua_lits gv)).
    { tcf. }
    { yes B5. find shv vd vb gv ___stringlit_10 s_macosx 7. forward. { entailer!. tcf. }
      entailer!; try flags_sep;
      rewrite ?Bt; cbn [andb]; unfold B6, has, found; destruct (findsub false s_macosx (cstr vb)); [destruct vd; try contradiction|]; reflexivity. }
    { no B5. forward. entailer!; try flags_sep; rewrite ?Bt; reflexivity. }
    unfold flags_rep, ua_lits, lit. Intros.
    forward_if.
    { assert (Bt : andb B5 B6 = true) by (destruct (andb B5 B6); [reflexivity|contradiction]).
      forward. rs. rewrite N3, N4, Bt. flags_done. }
    assert (N5 : andb B5 B6 = false) by (destruct (andb B5 B6); [discriminate|reflexivity]).
    find shv vd vb gv ___stringlit_12 s_konqueror 8.
    forward_if. { tcf. }
    { yes B7. forward. rs. rewrite N3, N4, N5, Bt. flags_done. }
    no B7. forward. rs. rewrite N3, N4, N5, Bt. flags_done. }
  { assert (C2 : c2 = false) by (destruct c2; [discriminate|reflexivity]). unfold c2 in C2.
    forward. unfold Q, ua_rest. rewrite C2. flags_done. }
  unfold Q; clear Q. forward. unfold ua_flags. fold F1 F2. entailer!. rewrite Lvb. apply derives_refl.
Qed.
