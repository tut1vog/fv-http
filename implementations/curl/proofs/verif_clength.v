(** * VST: curl's Content-Length value loop computes [CurlCore.cl_loop]

    [c/curl.c] ends with [http_header_c_cl]: the [do { ... } while(1)]
    loop of [http_header_c] (lib/http.c:3097-3133 of curl 8.24.0, copied
    verbatim) that reads the value of a Content-Length field line, with
    [v] pointing right after "Content-Length:".  [body_http_header_c_cl]
    shows that it returns [CURLE_OK] exactly when the model's
    [CurlCore.cl_loop] gives [Some h'], and then leaves [k->size] and the
    close bit as [h'] says; otherwise it returns
    [CURLE_WEIRD_SERVER_REPLY].  This is where deviation C7 lives: a
    value above [CURL_OFF_T_MAX] closes the connection and is otherwise
    ignored.  The precondition takes [max_filesize] at its default 0. *)

Require Import VST.floyd.proofauto.
Require Import CurlC.curl.
From FvHttp Require Bytes CurlCore.
Require Import CurlV.verif_strnum CurlV.verif_strparse.

(** ** The model, fuel aside *)

Lemma numblanks_shorter v n v2 : CurlCore.str_numblanks v = CurlCore.NumOk n v2 -> (length v2 < length v)%nat.
Proof.
  unfold CurlCore.str_numblanks, CurlCore.str_num_base.
  destruct (Bytes.span _ _) as [ds rest] eqn:E. apply Bytes.span_spec in E.
  destruct ds as [|d ds]; [discriminate|].
  destruct (_ <? _)%N; [discriminate|]. intros H; inversion H; subst.
  assert (L : (length (CurlCore.drop_blanks v) <= length v)%nat).
  { clear. induction v as [|b v IH]; simpl; [lia|]. destruct (CurlCore.isblank b); simpl; lia. }
  rewrite E in L. simpl in L. rewrite length_app in L. lia.
Qed.

Lemma drop_blanks_le v : (length (CurlCore.drop_blanks v) <= length v)%nat.
Proof. induction v as [|b v IH]; simpl; [lia|]. destruct (CurlCore.isblank b); simpl; lia. Qed.

(** [cl_loop] does not depend on its fuel once the fuel exceeds the
    length of the value. *)
Lemma cl_loop_fuel f1 : forall f2 v h, (length v < f1)%nat -> (length v < f2)%nat ->
  CurlCore.cl_loop f1 v h = CurlCore.cl_loop f2 v h.
Proof.
  induction f1 as [|f1 IH]; intros f2 v h H1 H2; [lia|].
  destruct f2 as [|f2]; [lia|]. cbn [CurlCore.cl_loop].
  destruct (CurlCore.str_numblanks v) as [n v2| |] eqn:E; auto.
  pose proof (numblanks_shorter _ _ _ E) as Hs.
  destruct (match CurlCore.h_size h with Some k => _ | None => _ end); auto.
  destruct (CurlCore.drop_blanks v2) as [|b v4] eqn:D; auto.
  pose proof (drop_blanks_le v2) as Hd. rewrite D in Hd. simpl in Hd.
  destruct (Bytes.byte_eqb b Bytes.COMMA); auto. apply IH; lia.
Qed.

Definition cl_res (w : list byte) (h : CurlCore.hst) : option CurlCore.hst :=
  CurlCore.cl_loop (S (length w)) (map cb w) h.

(** What a successful read leaves: the rest of the string after the
    digits, and a value at most [max]. *)
Lemma model_ok_inv base max s n r : model base max s = CurlCore.NumOk n r ->
  exists i, 0 < i <= Zlength s /\ r = map cb (sublist i (Zlength s) s) /\
            res_used (CurlCore.NumOk n r) (Zlength s) = i /\ (n <= Z.to_N max)%N.
Proof.
  unfold model, CurlCore.str_num_base.
  destruct (Bytes.span _ _) as [ds rest] eqn:E. apply Bytes.span_spec in E.
  destruct ds as [|d ds']; [discriminate|].
  destruct (_ <? _)%N eqn:Hm; [discriminate|]. intros H; inversion H; subst n r. clear H.
  set (ds := d :: ds') in *.
  assert (Lz : Zlength s = Zlength ds + Zlength rest)
    by (rewrite <- (Zlength_map _ _ cb s), E, Zlength_app; reflexivity).
  assert (Ld : 0 < Zlength ds) by (unfold ds; rewrite Zlength_cons; pose proof (Zlength_nonneg ds'); lia).
  pose proof (Zlength_nonneg rest).
  exists (Zlength ds). split; [lia|]. split; [|split].
  - rewrite <- sublist_map, E, sublist_app2 by lia. rewrite Z.sub_diag.
    replace (Zlength s - Zlength ds) with (Zlength rest) by lia. rewrite sublist_same by lia. reflexivity.
  - unfold res_used. rewrite <- Zlength_correct. lia.
  - apply N.ltb_ge in Hm. exact Hm.
Qed.

(** The same for [curlx_str_numblanks], in terms of the whole string. *)
Lemma numblanks_ok_inv s n r : CurlCore.str_numblanks (map cb s) = CurlCore.NumOk n r ->
  nblank s < nb_used s <= Zlength s /\ r = map cb (sublist (nb_used s) (Zlength s) s) /\
  (n <= CurlCore.OFF_T_MAX)%N.
Proof.
  intros H. pose proof H as H'. rewrite numblanks_model in H'.
  destruct (model_ok_inv _ _ _ _ _ H') as (i & Hi & Er & Eu & Hn).
  pose proof (nblank_range s) as Hr.
  rewrite Zlength_sublist in * by lia.
  unfold nb_used. rewrite H. rewrite Eu.
  split; [lia|]. split; [|exact Hn].
  rewrite Er. f_equal. rewrite sublist_sublist by lia. f_equal; lia.
Qed.

(** C bytes against the model's [COMMA] and [isnewline]. *)
Lemma all_comma_nl_ok : forallb (fun z =>
    andb (Bool.eqb (Bytes.byte_eqb (cb (Byte.repr z)) Bytes.COMMA) (Byte.signed (Byte.repr z) =? 44))
    (Bool.eqb (CurlCore.isnewline (cb (Byte.repr z))) (isnl (Byte.signed (Byte.repr z)))))
  (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute; reflexivity. Qed.

Lemma comma_nl_cb b : Bytes.byte_eqb (cb b) Bytes.COMMA = (Byte.signed b =? 44) /\
  CurlCore.isnewline (cb b) = isnl (Byte.signed b).
Proof.
  pose proof all_comma_nl_ok as H. rewrite forallb_forall in H.
  assert (R : 0 <= Byte.unsigned b < 256) by (pose proof (Byte.unsigned_range b) as R; exact R).
  rewrite <- (Byte.repr_unsigned b).
  assert (X : In (Byte.unsigned b) (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat (Byte.unsigned b)). split; [rewrite Z2Nat.id; [reflexivity|lia]|apply in_seq; lia]. }
  specialize (H _ X). apply andb_prop in H as [H1 H2].
  split; apply Bool.eqb_prop; assumption.
Qed.

(** ** A cursor into a C string *)

Lemma cs_split sh w p j : 0 <= j <= Zlength w ->
  cstring sh w p |-- data_at sh (tarray tschar j) (map Vbyte (sublist 0 j w)) p *
                     cstring sh (sublist j (Zlength w) w) (offset_val j p).
Proof.
  intros Hj. unfold cstring. Intros.
  assert_PROP (field_compatible (tarray tschar (Zlength w + 1)) [] p) as FC by entailer!.
  rewrite (bytes_split w j) by lia.
  rewrite (split2_data_at_Tarray_app j (Zlength w + 1) sh tschar) by (rewrite Zlength_map; try rewrite Zlength_app; try (rewrite Zlength_sublist by lia); rewrite ?Zlength_cons, ?Zlength_nil; lia).
  rewrite arr_field_address0 by (auto; lia). change (sizeof tschar) with 1. rewrite Z.mul_1_l.
  rewrite Zlength_sublist by lia.
  replace (Zlength w + 1 - j) with (Zlength w - j + 0 + 1) by lia. rewrite Z.add_0_r.
  entailer!!. match goal with X : In Byte.zero (sublist _ _ _) |- _ => apply H; eapply sublist_In; exact X end.
Qed.

Lemma cs_join sh w p j : field_compatible (tarray tschar (Zlength w + 1)) [] p -> ~ In Byte.zero w ->
  0 <= j <= Zlength w ->
  data_at sh (tarray tschar j) (map Vbyte (sublist 0 j w)) p *
  cstring sh (sublist j (Zlength w) w) (offset_val j p) |-- cstring sh w p.
Proof.
  intros FC Hz Hj. unfold cstring. Intros. entailer!!.
  rewrite (bytes_split w j) by lia.
  rewrite (split2_data_at_Tarray_app j (Zlength w + 1) sh tschar) by (rewrite Zlength_map; try rewrite Zlength_app; try (rewrite Zlength_sublist by lia); rewrite ?Zlength_cons, ?Zlength_nil; lia).
  rewrite arr_field_address0 by (auto; lia). change (sizeof tschar) with 1. rewrite Z.mul_1_l.
  rewrite Zlength_sublist by lia.
  replace (Zlength w + 1 - j) with (Zlength w - j + 1) by lia. cancel.
Qed.

Lemma cs_move sh w p a b : field_compatible (tarray tschar (Zlength w + 1)) [] p -> ~ In Byte.zero w ->
  0 <= a <= Zlength w -> 0 <= b <= Zlength w ->
  data_at sh (tarray tschar a) (map Vbyte (sublist 0 a w)) p * cstring sh (sublist a (Zlength w) w) (offset_val a p)
  |-- data_at sh (tarray tschar b) (map Vbyte (sublist 0 b w)) p * cstring sh (sublist b (Zlength w) w) (offset_val b p).
Proof.
  intros FC Hz Ha Hb. eapply derives_trans; [apply cs_join; auto|]. apply cs_split; auto.
Qed.

Lemma sub_sub (w : list byte) j k : 0 <= j <= Zlength w -> 0 <= k <= Zlength w - j ->
  sublist k (Zlength (sublist j (Zlength w) w)) (sublist j (Zlength w) w) = sublist (j + k) (Zlength w) w.
Proof.
  intros Hj Hk. rewrite Zlength_sublist by lia. rewrite sublist_sublist by lia. f_equal; lia.
Qed.

(** The positions the C pointer passes in one round of the loop. *)
Lemma round_facts w j n r2 : 0 <= j <= Zlength w ->
  CurlCore.str_numblanks (map cb (sublist j (Zlength w) w)) = CurlCore.NumOk n r2 ->
  let j2 := j + nb_used (sublist j (Zlength w) w) in
  let j3 := j2 + nblank (sublist j2 (Zlength w) w) in
  j < j2 <= Zlength w /\ j2 <= j3 <= Zlength w /\
  r2 = map cb (sublist j2 (Zlength w) w) /\
  CurlCore.drop_blanks r2 = map cb (sublist j3 (Zlength w) w) /\
  (n <= CurlCore.OFF_T_MAX)%N.
Proof.
  intros Hj Er j2 j3.
  destruct (numblanks_ok_inv _ _ _ Er) as (Hu & Er2 & Hn).
  pose proof (nblank_range (sublist j (Zlength w) w)) as Hb1.
  rewrite Zlength_sublist in Hu, Hb1 by lia.
  assert (E2 : r2 = map cb (sublist j2 (Zlength w) w)).
  { rewrite Er2. f_equal. unfold j2. apply sub_sub; lia. }
  pose proof (nblank_range (sublist j2 (Zlength w) w)) as Hb2.
  rewrite Zlength_sublist in Hb2 by (unfold j2; lia).
  split; [unfold j2; lia|]. split; [unfold j3; lia|]. split; [exact E2|]. split; [|exact Hn].
  rewrite E2, <- dropb_cb, <- nblank_sublist. f_equal. unfold j3. apply sub_sub; unfold j2 in *; lia.
Qed.

Ltac int_neq :=
  match goal with
  | Hx : Int.repr _ = Int.zero |- _ =>
      apply (f_equal Int.unsigned) in Hx; rewrite Int.unsigned_repr, Int.unsigned_zero in Hx by rep_lia; discriminate
  | Hx : Int.repr _ <> Int.zero |- _ => exfalso; apply Hx; reflexivity
  end.

(** ** The specification *)

Definition size_val (o : option N) : val :=
  Vlong (Int64.repr (match o with None => -1 | Some n => Z.of_N n end)).
Definition close_val (b : bool) : val := Vint (Int.repr (if b then 1 else 0)).
Definition size_ok (o : option N) : Prop :=
  match o with None => True | Some n => (n <= CurlCore.OFF_T_MAX)%N end.

Lemma offmax : Z.of_N CurlCore.OFF_T_MAX = Int64.max_signed.
Proof. reflexivity. Qed.

Lemma l64_eq a b : 0 <= a <= Int64.max_signed -> 0 <= b <= Int64.max_signed ->
  Int64.eq (Int64.repr a) (Int64.repr b) = (a =? b).
Proof.
  intros Ha Hb. unfold Int64.eq. rewrite !Int64.unsigned_repr by rep_lia.
  destruct (zeq a b); symmetry; [apply Z.eqb_eq|apply Z.eqb_neq]; auto.
Qed.

Lemma size_m1 o : size_ok o ->
  Int64.eq (Int64.repr (match o with Some n => Z.of_N n | None => -1 end)) (Int64.repr (Int.signed (Int.repr (- (1)))))
  = match o with None => true | Some _ => false end.
Proof.
  intros H. rewrite Int.signed_repr by rep_lia. destruct o as [k|]; [|reflexivity].
  unfold size_ok in H. apply N2Z.inj_le in H. rewrite offmax in H.
  apply Int64.eq_false. intro X. apply (f_equal Int64.signed) in X.
  rewrite !Int64.signed_repr in X by rep_lia. lia.
Qed.

Lemma eqb_N2Z k n : (Z.of_N k =? Z.of_N n) = (k =? n)%N.
Proof. destruct (N.eqb_spec k n), (Z.eqb_spec (Z.of_N k) (Z.of_N n)); lia. Qed.

Lemma head_facts (w : list byte) k : 0 <= k <= Zlength w ->
  (k = Zlength w /\ sublist k (Zlength w) w = [] /\ c0 (sublist k (Zlength w) w) = 0) \/
  (k < Zlength w /\ sublist k (Zlength w) w = Znth k w :: sublist (k + 1) (Zlength w) w /\
   c0 (sublist k (Zlength w) w) = Byte.signed (Znth k w)).
Proof.
  intros Hk. destruct (Z.eq_dec k (Zlength w)) as [E|E].
  - left. subst k. rewrite sublist_nil_gen by lia. split; [reflexivity|]. split; reflexivity.
  - right. assert (S : sublist k (Zlength w) w = Znth k w :: sublist (k + 1) (Zlength w) w).
    { rewrite (sublist_split k (k + 1) (Zlength w)) by lia. rewrite sublist_len_1 by lia. reflexivity. }
    split; [lia|]. split; [exact S|]. unfold c0. rewrite S. reflexivity.
Qed.

Definition cl_code (r : option CurlCore.hst) : Z := match r with Some _ => 0 | None => 8 end.

Definition http_header_c_cl_spec :=
 DECLARE _http_header_c_cl
  WITH gv : globals, sh : share, shd : share, data : val, conn : val,
       w : list byte, str : val, h : CurlCore.hst, md : val, hl : val, te : val
  PRE [ tptr (Tstruct _Curl_easy noattr), tptr tschar ]
    PROP (readable_share sh; writable_share shd; size_ok (CurlCore.h_size h))
    PARAMS (data; str)
    GLOBALS (gv)
    SEP (data_at shd (Tstruct _Curl_easy noattr)
           (conn, ((size_val (CurlCore.h_size h), (md, hl)), (Vlong (Int64.repr 0), te))) data;
         data_at shd (Tstruct _connectdata noattr) (close_val (CurlCore.h_close h)) conn;
         cstring sh w str;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))
  POST [ tint ]
    EX sz : val, EX md' : val, EX cl : val,
    PROP (match cl_res w h with
          | Some h' => sz = size_val (CurlCore.h_size h') /\ cl = close_val (CurlCore.h_close h')
          | None => True end)
    RETURN (Vint (Int.repr (cl_code (cl_res w h))))
    SEP (data_at shd (Tstruct _Curl_easy noattr) (conn, ((sz, (md', hl)), (Vlong (Int64.repr 0), te))) data;
         data_at shd (Tstruct _connectdata noattr) cl conn;
         cstring sh w str;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable)).

Definition cl_inv gv sh shd data conn w str h md hl te v_v v_contentlength : environ -> mpred :=
  (@exp (environ -> mpred) _ Z (fun j => @exp (environ -> mpred) _ CurlCore.hst (fun h' =>
  PROP (0 <= j <= Zlength w;
        cl_res w h = CurlCore.cl_loop (S (length (sublist j (Zlength w) w)))
                       (map cb (sublist j (Zlength w) w)) h';
        size_ok (CurlCore.h_size h'); CurlCore.h_close h' = CurlCore.h_close h)
  LOCAL (temp _k (field_address (Tstruct _Curl_easy noattr) [StructField _req] data);
         temp _conn conn; lvar _contentlength tlong v_contentlength;
         lvar _v (tptr tschar) v_v; gvars gv; temp _data data)
  SEP (data_at_ Tsh tlong v_contentlength;
       data_at Tsh (tptr tschar) (offset_val j str) v_v;
       data_at shd (Tstruct _Curl_easy noattr)
         (conn, ((size_val (CurlCore.h_size h'), (md, hl)), (Vlong (Int64.repr 0), te))) data;
       data_at shd (Tstruct _connectdata noattr) (close_val (CurlCore.h_close h)) conn;
       cstring sh w str;
       data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))))).

Lemma body_http_header_c_cl : semax_body Vprog Gprog f_http_header_c_cl http_header_c_cl_spec.
Proof.
  start_function.
  unfold cstring. Intros. rename H0 into Hz.
  assert_PROP (field_compatible (tarray tschar (Zlength w + 1)) [] str) as FCw by entailer!.
  replace_SEP 4 (cstring sh w str) by (unfold cstring; entailer!!).
  forward. forward. forward. forward.
  assert_PROP (isptr str) as Pstr by entailer!.
  forward_if (PROP (False) LOCAL () SEP ()).
  { entailer!!. apply denote_tc_test_eq_split; [|apply valid_pointer_zero64; reflexivity].
    apply derives_trans with (sepcon (cstring sh w str) TT); [cancel|]. apply sepcon_valid_pointer1, cstring_valid_pointer. apply readable_nonidentity; auto. }
  2:{ subst str. contradiction. }
  forward_loop (cl_inv gv sh shd data conn w str h md hl te v_v v_contentlength)
  break: (PROP (False) LOCAL () SEP ()).
  { assert_PROP (field_compatible (Tstruct _Curl_easy noattr) [StructField _req] data) as FCr
      by (entailer!; auto with field_compatible).
    unfold cl_inv. Exists 0 h. entailer!!.
    - rewrite (sublist_same 0 (Zlength w) w) by lia. reflexivity.
    - apply derives_refl. }
  { unfold cl_inv. Intros j h'.
    match goal with Hx : 0 <= j <= Zlength w |- _ => rename Hx into Hjr end.
    match goal with Hx : size_ok (CurlCore.h_size h') |- _ => rename Hx into Hsz end.
    match goal with Hx : CurlCore.h_close h' = CurlCore.h_close h |- _ => rename Hx into Hcl end.
    sep_apply (cs_split sh w str j ltac:(lia)).
    forward_call (gv, sh, Tsh, Tsh, v_v, offset_val j str, sublist j (Zlength w) w, v_contentlength).
    { cancel. }
    set (s1 := sublist j (Zlength w) w) in *.
    assert (Hstep : cl_res w h = match CurlCore.str_numblanks (map cb s1) with
      | CurlCore.NumOverflow => Some (CurlCore.set_close h' true)
      | CurlCore.NumNoNum => None
      | CurlCore.NumOk n v2 =>
          if match CurlCore.h_size h' with None => true | Some k => (k =? n)%N end then
            let h2 := CurlCore.set_size h' n in
            match CurlCore.drop_blanks v2 with
            | b :: v4 =>
                if Bytes.byte_eqb b Bytes.COMMA then CurlCore.cl_loop (length s1) v4 h2
                else if CurlCore.isnewline b then Some h2 else None
            | [] => None
            end
          else None
      end) by (rewrite H2; reflexivity).
    clear H2.
    destruct (CurlCore.str_numblanks (map cb s1)) as [n r2| |] eqn:Er.
    - (* a number *)
      destruct (round_facts w j n r2 Hjr Er) as (Hj2 & Hj3 & Er2 & Ed & Hn).
      fold s1 in Hj2, Hj3, Er2, Ed.
      set (j2 := j + nb_used s1) in *. set (j3 := j2 + nblank (sublist j2 (Zlength w) w)) in *.
      forward_if (PROP (False) LOCAL () SEP ()).
      { discriminate. }
      2:{ Intros. contradiction. }
      set (smatch := match CurlCore.h_size h' with None => true | Some k => (k =? n)%N end) in *.
      forward_if (temp _t'4 (Vint (Int.repr (Z.b2z smatch)))).
      { forward.
        forward_if (temp _t'4 (Vint (Int.repr (Z.b2z smatch)))).
        { forward. entailer!!.
          match goal with Hx : Int64.eq _ _ = true |- _ => rewrite (size_m1 _ Hsz) in Hx end.
          unfold smatch. destruct (CurlCore.h_size h'); [discriminate|reflexivity]. }
        { forward. forward. forward. forward. entailer!!.
          unfold smatch, size_ok in *. destruct (CurlCore.h_size h') as [k|] eqn:Hs.
          - apply N2Z.inj_le in Hsz. apply N2Z.inj_le in Hn. rewrite offmax in Hsz, Hn.
            unfold Int64.cmp. cbn [res_num]. rewrite l64_eq by (pose proof (N2Z.is_nonneg k); pose proof (N2Z.is_nonneg n); lia). rewrite eqb_N2Z. destruct (k =? n)%N; reflexivity.
          - exfalso. match goal with Hx : Int64.repr _ <> _ |- _ => apply Hx end.
            rewrite Int.signed_repr by rep_lia. reflexivity. }
        entailer!!. }
      { contradiction. }
      assert (Hm1 : forall (hh : CurlCore.hst) (c : val) (pv : val) (cv : val) (sz : val), True) by auto.
      clear Hm1.
      forward_if (@exp (environ -> mpred) _ val (fun sz => @exp (environ -> mpred) _ val (fun pv =>
        @exp (environ -> mpred) _ val (fun cv =>
        PROP (cl_res w h = None)
        LOCAL (temp _k (field_address (Tstruct _Curl_easy noattr) [StructField _req] data);
               temp _conn conn; lvar _contentlength tlong v_contentlength;
               lvar _v (tptr tschar) v_v; gvars gv; temp _data data)
        SEP (data_at Tsh tlong cv v_contentlength; data_at Tsh (tptr tschar) pv v_v;
             data_at shd (Tstruct _Curl_easy noattr) (conn, ((sz, (md, hl)), (Vlong (Int64.repr 0), te))) data;
             data_at shd (Tstruct _connectdata noattr) (close_val (CurlCore.h_close h)) conn;
             cstring sh w str;
             data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable)))))).
      { (* the size matches *)
        match goal with Hx : smatch = true |- _ => rename Hx into Hsm end.
        forward. forward.
        rewrite offset_offset_val. fold j2.
        change (cstring sh s1 (offset_val j str)) with (cstring sh (sublist j (Zlength w) w) (offset_val j str)).
        sep_apply (cs_move sh w str j j2 FCw Hz ltac:(lia) ltac:(lia)).
        forward_call (sh, Tsh, v_v, offset_val j2 str, sublist j2 (Zlength w) w).
        { cancel. }
        rewrite offset_offset_val. fold j3.
        sep_apply (cs_move sh w str j2 j3 FCw Hz ltac:(lia) ltac:(lia)).
        forward_call (sh, Tsh, v_v, offset_val j3 str, sublist j3 (Zlength w) w, 44).
        { cancel. }
        rewrite Hsm in Hstep. cbv zeta in Hstep. rewrite Ed in Hstep.
        destruct (head_facts w j3 ltac:(lia)) as [(Ej3 & Es3 & Ec3) | (Lj3 & Es3 & Ec3)];
          rewrite Es3 in Hstep; rewrite Ec3.
        + (* the line ends after the blanks: neither a comma nor a newline *)
          simpl in Hstep. replace (0 =? 44) with false by reflexivity.
          match goal with |- semax _ ?P _ _ => forward_if P end.
          { int_neq. }
          { forward. entailer!!. }
          rewrite isptr_offset_val_zero by auto.
          forward_call (sh, Tsh, v_v, offset_val j3 str, sublist j3 (Zlength w) w).
          all: try solve [cancel].
          rewrite Ec3. replace (isnl 0) with false by reflexivity.
          forward_if.
          { int_neq. }
          forward.
          Exists (Vlong (Int64.repr (Z.of_N n))) (offset_val (Zlength w) str) (Vlong (Int64.repr (Z.of_N n))).
          entailer!!. rewrite Ej3.
          sep_apply (cs_join sh w str (Zlength w) FCw Hz ltac:(lia)). cancel.
        + destruct (comma_nl_cb (Znth j3 w)) as [Ecm Enl].
          cbn [map] in Hstep. rewrite Ecm, Enl in Hstep.
          destruct (Byte.signed (Znth j3 w) =? 44) eqn:Ec.
          * (* a comma: next element *)
            forward_if (PROP (False) LOCAL () SEP ()).
            2:{ int_neq. }
            forward. unfold cl_inv. Exists (j3 + 1) (CurlCore.set_size h' n). entailer!!.
            - rewrite Hstep. cbn beta iota.
              assert (Lr : (length (sublist (j3 + 1) (Zlength w) w) < length s1)%nat).
              { apply Nat2Z.inj_lt. rewrite <- !Zlength_correct. unfold s1.
                rewrite !Zlength_sublist by lia. lia. }
              apply cl_loop_fuel; rewrite length_map; lia.
            - sep_apply (cs_join sh w str j3 FCw Hz ltac:(lia)). cancel.
          * (* not a comma *)
            match goal with |- semax _ ?P _ _ => forward_if P end.
            { int_neq. }
            { forward. entailer!!. }
            rewrite isptr_offset_val_zero by auto.
            forward_call (sh, Tsh, v_v, offset_val j3 str, sublist j3 (Zlength w) w).
            all: try solve [cancel].
            rewrite Ec3.
            destruct (isnl (Byte.signed (Znth j3 w))) eqn:En.
            -- forward_if.
               2:{ int_neq. }
               forward. forward. forward.
               Exists (Vlong (Int64.repr (Z.of_N n))) (Vlong (Int64.repr (Z.of_N n))) (close_val (CurlCore.h_close h)).
               rewrite Hstep. simpl cl_code. entailer!!.
               { cbn [CurlCore.h_close CurlCore.set_size]. rewrite Hcl. reflexivity. }
               sep_apply (cs_join sh w str (j2 + nblank (sublist j2 (Zlength w) w)) FCw Hz ltac:(lia)). cancel.
            -- forward_if.
               { int_neq. }
               forward.
               Exists (Vlong (Int64.repr (Z.of_N n))) (offset_val j3 str) (Vlong (Int64.repr (Z.of_N n))).
               entailer!!.
               sep_apply (cs_join sh w str j3 FCw Hz ltac:(lia)). cancel. }
      { (* a different size *)
        match goal with Hx : _ = false |- _ => rename Hx into Hsm end.
        forward. Exists (size_val (CurlCore.h_size h')) (offset_val (nb_used s1) (offset_val j str))
          (Vlong (Int64.repr (res_num (CurlCore.NumOk n r2)))).
        entailer!!.
        - rewrite Hstep, Hsm. reflexivity.
        - eapply derives_trans; [|apply (cs_join sh w str j FCw Hz ltac:(lia))]. unfold s1. cancel. }
      Intros sz pv cv.
      skip_assert'; [entailer!! | forward; apply ENTAIL_refl | ].
      forward.
      Exists sz md (close_val (CurlCore.h_close h)).
      match goal with Hx : cl_res w h = None |- _ => rewrite Hx end. simpl cl_code. entailer!!.
    - (* no digits *)
      forward_if (PROP (False) LOCAL () SEP ()).
      { discriminate. }
      2:{ Intros. contradiction. }
      forward_if (temp _t'4 (Vint (Int.repr 0))).
      { discriminate. }
      { forward. entailer!!. }
      match goal with |- semax _ ?P _ _ => forward_if P end.
      { contradiction. }
      { forward. entailer!!. }
      skip_assert'; [entailer!! | forward; apply ENTAIL_refl | ].
      forward.
      Exists (size_val (CurlCore.h_size h')) md (close_val (CurlCore.h_close h)).
      rewrite Hstep. simpl cl_code. entailer!!.
      eapply derives_trans; [|apply (cs_join sh w str j FCw Hz ltac:(lia))]. unfold s1. cancel.
    - (* overflow: C7 *)
      forward_if (PROP (False) LOCAL () SEP ()).
      2:{ contradiction. }
      2:{ Intros. contradiction. }
      forward.
      forward_if.
      { exfalso. match goal with Hx : Int64.repr 0 <> _ |- _ => apply Hx; reflexivity end. }
      forward.
      skip_assert'; [entailer!! | forward; apply ENTAIL_refl | ].
      forward.
      Exists (size_val (CurlCore.h_size h')) md (Vint (Int.repr 1)).
      rewrite Hstep. simpl cl_code. entailer!!.
      eapply derives_trans; [|apply (cs_join sh w str j FCw Hz ltac:(lia))]. unfold s1. cancel. }
  Intros. contradiction.
Qed.

(** [CurlResp] runs [cl_loop (length hd) (skipn 15 hd) h] on a header line
    [hd] that starts with "Content-Length:" (15 bytes); the C loop starts
    on the same bytes, and the two agree. *)
Lemma cl_res_resp w hd h : map cb w = skipn 15 hd -> (15 <= length hd)%nat ->
  cl_res w h = CurlCore.cl_loop (length hd) (skipn 15 hd) h.
Proof.
  intros E L. unfold cl_res. rewrite E.
  assert (Lw : length w = length (skipn 15 hd)) by (rewrite <- E, length_map; reflexivity).
  rewrite Lw. apply cl_loop_fuel; rewrite length_skipn; lia.
Qed.

(** Only the axioms VST itself uses (classical logic, extensionality). *)
Print Assumptions body_http_header_c_cl.
