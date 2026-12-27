(** * IV601, IV603: a final response with a length, as text

    Both programs write a response line by line: "HTTP/1.1", the code, the
    reason, "name: value" lines, an empty line and the content.  [resp_text]
    is that text; [NgxRespText] and [HapRespOut] say with which fields.
    Here is how the two readers take it:

    - [text_client] (IV605, IV607): a client that follows RFC 9112, with any
      profile, reads the code, the reason and the content back, and stops at
      the end, whatever follows;
    - [text_hap]: HAProxy's reader ([HapResp.hap_resp], IV-O383) takes the
      same octets, and holds the code, the content, and those fields that
      [HapHeaders.index_all] leaves.

    [plain_field]: a field that neither frames the message nor speaks of the
    connection, and that HAProxy does not drop or change.

    [length_read]: the decimal text of a length is one that
    [http_parse_cont_len_header] accepts, if it fits in 64 bits.
    No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Response H1Ser RSer FwdSer ReqFwdSp HapReqLine HapHeaders.
From FvHttp Require DowngradeAgree HapReq HapResp HapFull.
From IVLife Require Import HapLength HapRelay.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition resp_text (code : nat) (why : bytes) (fs : list field) (b : bytes) : bytes :=
  s_HTTP11 ++ SP :: st_bytes code ++ SP :: why ++ CRLF_b ++ flat_map ser_field_sp fs ++ CRLF_b ++ b.

(** The reason is one that is read back as it is. *)
Definition reason_ok (why : bytes) : bool := matchb reason_phrase why && bytes_eqb (trim_lws (SP :: why)) why.

(** ** The client (IV605, IV607) *)
Section CLIENT.
Variables (m : bytes) (code : nat) (why : bytes) (fs : list field) (b : bytes).
Hypotheses (Hc : 200 <= code < 600) (Hw : reason_ok why = true) (Hf : forallb field_ok fs = true) (Hte : field_values s_transfer_encoding fs = [])
  (Tn : tunnel m code = false) (Hb : if no_body m code then b = [] else field_values s_content_length fs <> [] /\ cl_ok fs b = true).

(** With the end decision that the fields announce. *)
Theorem text_resp_at eof y : Response.Resp rstrict eof m (resp_text code why fs b ++ y) (mkResponse (1, 1) code why fs b []) y (if persistent 1 fs then CKeep else CClose).
Proof.
  unfold reason_ok in Hw. apply andb_true_iff in Hw as [Hr Htr]. apply matchb_spec in Hr. apply bytes_eqb_eq in Htr. destruct (st_bytes_ok code ltac:(lia)) as [Hs Hsv].
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  pose proof (SL_strict rstrict s_HTTP11 (st_bytes code) why Hv Hs Hr) as HSL. rewrite Hsv, Htr in HSL. change (version_of s_HTTP11) with (1, 1) in HSL.
  assert (E : resp_text code why fs b ++ y = (s_HTTP11 ++ SP :: st_bytes code ++ SP :: why) ++ CR :: LF :: (flat_map DowngradeAgree.lf fs ++ CRLF_b ++ b ++ y)).
  { unfold resp_text. rewrite (flat_map_ext _ _ ser_field_sp_lf fs). repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. assert (HH : RHead rstrict ((s_HTTP11 ++ SP :: st_bytes code ++ SP :: why) ++ CR :: LF :: (flat_map DowngradeAgree.lf fs ++ CRLF_b ++ b ++ y)) (1, 1) code why fs (b ++ y)).
  { eapply RH_intro; [|exact HSL|].
    - apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_version Hv)|]. constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_status Hs)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_reason Hr)].
    - exact (DowngradeAgree.ser_fields_sp_ok fs None [] true (b ++ y) eq_refl Hf). }
  destruct (no_body m code) eqn:Nb.
  - rewrite Hb in *. eapply Rs_intro; [exact HH|reflexivity|apply RB_nobody; assumption|]. cbn. destruct (persistent 1 fs); [right; auto|left; reflexivity].
  - destruct Hb as (Ne & Cl). eapply Rs_intro; [exact HH|reflexivity| |].
    + apply RB_framed; auto. exact (cl_body fs b y Hte Cl).
    + cbn. destruct (persistent 1 fs); [right; auto|left; reflexivity].
Qed.
Theorem text_resp eof y : exists c, Response.Resp rstrict eof m (resp_text code why fs b ++ y) (mkResponse (1, 1) code why fs b []) y c.
Proof. eexists. apply text_resp_at. Qed.
Theorem text_client rp eof y : exists r c, spec_resp rp eof m (resp_text code why fs b ++ y) = RAccept r y c /\ rsp_status r = code /\ rsp_reason r = why /\ rsp_body r = b.
Proof.
  destruct (text_resp eof y) as (c & H). destruct (spec_resp_complete rp _ _ _ _ _ _ (Resp_mono rstrict rp (rprofile_le_strict rp) _ _ _ _ _ _ H)) as (r & c' & E & (_ & Hs & Hrs & _ & Hbd & _)).
  exists r, c'. auto.
Qed.
End CLIENT.

(** ** A length in decimal *)
Lemma content_dig w : matches content_length w -> w <> [] /\ Forall (fun c => is_dig c = true) w.
Proof.
  intros M. destruct (plus_charclass DIGIT _ eq_refl M) as (N & F). split; [exact N|]. eapply Forall_impl; [|exact F]. intros c. destruct c; vm_compute; congruence.
Qed.
Definition value (cl : N) (ds : bytes) : N := fold_left (fun a c => (a * 10 + dval c)%N) ds cl.
Lemma value_up ds : forall cl, (cl <= value cl ds)%N.
Proof. induction ds as [|c ds IH]; intros cl; [cbn; lia|]. unfold value in *. cbn [fold_left]. specialize (IH (cl * 10 + dval c)%N). lia. Qed.
Lemma value_nat ds : forall cl a, N.to_nat cl = a -> N.to_nat (value cl ds) = fold_left (fun a b => a * 10 + (bnat b - 48)) ds a.
Proof. induction ds as [|c ds IH]; intros cl a E; [exact E|]. unfold value in *. cbn [fold_left]. apply IH. rewrite N2Nat.inj_add, N2Nat.inj_mul, dval_nat, E. reflexivity. Qed.
Lemma digits_all ds : forall f cl w, Forall (fun c => is_dig c = true) ds -> length ds < f -> (ds <> [] -> cl <> 0%N) -> (value cl ds <= ullong_max)%N -> cl_digits f false cl w ds = Some (value cl ds, rev w ++ ds, []).
Proof.
  induction ds as [|c ds IH]; intros [|f] cl w F L Z B; try (cbn in L; lia).
  - cbn. rewrite app_nil_r. reflexivity.
  - inversion F as [|? ? Dc F']; subst. specialize (Z ltac:(discriminate)). unfold value in B. cbn [fold_left] in B. pose proof (value_up ds (cl * 10 + dval c)%N) as U. unfold value in U.
    cbn [cl_digits]. rewrite Dc. replace (cl =? 0)%N with false by (symmetry; apply N.eqb_neq; exact Z). cbn [andb].
    replace (ullong_max / 10 <? cl)%N with false by (symmetry; apply N.ltb_ge; apply N.div_le_lower_bound; lia).
    replace (ullong_max <? cl * 10 + dval c)%N with false by (symmetry; apply N.ltb_ge; lia).
    rewrite IH; [|exact F'|cbn in L; lia|lia|exact B]. cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma dec_head n : exists c ds, dec n = c :: ds /\ (ds = [] \/ bnat c - 48 <> 0).
Proof.
  induction n as [n IH] using lt_wf_ind. destruct (Nat.lt_ge_cases n 10) as [L|L].
  - unfold dec. cbn [digits]. replace (n <? 10) with true by (symmetry; apply Nat.ltb_lt; exact L). eexists _, []. auto.
  - assert (Q : n / 10 < n) by (apply Nat.div_lt; lia). assert (P : 0 < n / 10) by (apply Nat.div_str_pos; lia). destruct (IH _ Q) as (c & ds & E & Z).
    unfold dec at 1. cbn [digits]. replace (n <? 10) with false by (symmetry; apply Nat.ltb_ge; exact L). rewrite (digits_fuel n (S (n / 10)) (n / 10) Q (Nat.lt_succ_diag_r _)). fold (dec (n / 10)). rewrite E.
    eexists c, _. split; [reflexivity|]. right. destruct Z as [->|Z]; [|exact Z]. intros W. destruct (dec_ok (n / 10)) as (_ & V). rewrite E in V. unfold decimal_value in V. cbn [fold_left] in V. lia.
Qed.
Theorem length_read n : (N.of_nat n <= ullong_max)%N -> cl_parse None (dec n) = Some (N.of_nat n, dec n, true).
Proof.
  intros B. destruct (dec_ok n) as (M & V). destruct (content_dig _ M) as (_ & F). destruct (dec_head n) as (c & ds & E & Z). rewrite E in *. pose proof (Forall_inv F) as Dc. pose proof (Forall_inv_tail F) as F'.
  assert (Vn : value (dval c) ds = N.of_nat n).
  { apply N2Nat.inj. rewrite Nat2N.id, <- V. unfold decimal_value. cbn [fold_left]. apply value_nat. rewrite dval_nat. reflexivity. }
  assert (Lw : hap_lws c = false) by (destruct c; vm_compute in Dc |- *; congruence).
  unfold cl_parse. cbn [length cl_loop]. rewrite Lw. remember (S (length ds)) as f eqn:Ef. cbn [cl_digits]. rewrite Dc, andb_false_r. cbn [andb].
  replace (ullong_max / 10 <? 0)%N with false by reflexivity. rewrite N.mul_0_l, N.add_0_l. pose proof (value_up ds (dval c)) as U. replace (ullong_max <? dval c)%N with false by (symmetry; apply N.ltb_ge; lia).
  rewrite digits_all; [|exact F'|lia|intros Ne; destruct Z as [Z|Z]; [contradiction|]; intros W; apply Z; rewrite <- dval_nat, W; reflexivity|rewrite Vn; exact B].
  cbn [cl_tail rev app]. rewrite Vn. reflexivity.
Qed.

(** ** HAProxy's reader *)
Lemma dg_dig k : k < 10 -> hap_lws (dg k) = false /\ HapResp.hap_digit (dg k) = true /\ bnat (dg k) - 48 = k.
Proof. intros L. do 10 (destruct k as [|k]; [vm_compute; auto|]). lia. Qed.
Lemma prun_reason v code x w : forall r, Forall (fun c => hap_crlf c = false) w -> HapResp.prun (HapResp.PReason v code r) (w ++ CR :: LF :: x) = HapResp.PDone (rev v) code (rev r ++ w) x.
Proof.
  induction w as [|c w IH]; intros r F; [cbn; rewrite app_nil_r; reflexivity|]. inversion F as [|? ? Hc F']; subst. cbn [app HapResp.prun HapResp.pstep]. rewrite Hc. cbn [negb]. rewrite (IH _ F'). cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma reason_bytes w : matches reason_phrase w -> Forall (fun c => hap_crlf c = false) w.
Proof. intros M. assert (A : alpha_ok (fun c => negb (hap_crlf c)) reason_phrase = true) by (vm_compute; reflexivity). eapply Forall_impl; [|exact (alpha_ok_sound _ _ _ A M)]. intros c. apply negb_true_iff. Qed.
Lemma ltrim_cons a l : ltrim_lws (a :: l) = if is_lenient_ws a then ltrim_lws l else a :: l.
Proof. unfold ltrim_lws. cbn [span]. destruct (is_lenient_ws a); [|reflexivity]. destruct (span is_lenient_ws l); reflexivity. Qed.
Lemma reason_front c w : trim_lws (SP :: c :: w) = c :: w -> hap_lws c = false \/ hap_crlf c = true.
Proof.
  intros E. destruct (hap_lws c) eqn:L; [|auto]. destruct (hap_crlf c) eqn:Q; [auto|exfalso]. assert (S : is_lenient_ws c = true) by (destruct c; vm_compute in L, Q |- *; congruence).
  unfold trim_lws in E. assert (E1 : ltrim_lws (SP :: c :: w) = ltrim_lws w) by (rewrite !ltrim_cons, S; reflexivity). rewrite E1 in E.
  assert (Le : forall l, length (ltrim_lws l) <= length l) by (intros l; induction l as [|a l IH]; [cbn; lia|rewrite ltrim_cons; destruct (is_lenient_ws a); cbn [length]; lia]).
  apply (f_equal (@length _)) in E. rewrite length_rev in E. pose proof (Le (rev (ltrim_lws w))) as L1. rewrite length_rev in L1. pose proof (Le w). cbn [length] in E. lia.
Qed.
Lemma prun_code v k n c x : HapResp.hap_digit c = true -> n < 3 -> HapResp.prun (HapResp.PCode v k n) (c :: x) = HapResp.prun (HapResp.PCode v (k * 10 + (bnat c - 48)) (S n)) x.
Proof. intros D L. cbn [HapResp.prun HapResp.pstep]. unfold HapResp.code_step. rewrite D. replace (3 <=? n) with false by (symmetry; apply Nat.leb_gt; exact L). reflexivity. Qed.
Lemma prun_first v c x : hap_lws c = false -> HapResp.hap_digit c = true -> HapResp.prun (HapResp.PVerSp v) (c :: x) = HapResp.prun (HapResp.PCode v (0 * 10 + (bnat c - 48)) 1) x.
Proof. intros W D. cbn [HapResp.prun HapResp.pstep]. rewrite W. cbn [negb]. unfold HapResp.code_step. rewrite D. reflexivity. Qed.
Lemma prun_line code why x : 200 <= code < 1000 -> reason_ok why = true ->
  HapResp.prun HapResp.PBefore (s_HTTP11 ++ SP :: st_bytes code ++ SP :: why ++ CR :: LF :: x) = HapResp.PDone s_HTTP11 code why x.
Proof.
  intros Hc Hw. unfold reason_ok in Hw. apply andb_true_iff in Hw as [Hr Htr]. apply matchb_spec in Hr. apply bytes_eqb_eq in Htr.
  destruct (dg_dig (code / 100) ltac:(apply Nat.Div0.div_lt_upper_bound; lia)) as (L1 & D1 & V1). destruct (dg_dig (code / 10 mod 10) (Nat.mod_upper_bound _ 10 ltac:(lia))) as (L2 & D2 & V2). destruct (dg_dig (code mod 10) (Nat.mod_upper_bound _ 10 ltac:(lia))) as (L3 & D3 & V3).
  assert (Vc : (((0 * 10 + (bnat (dg (code / 100)) - 48)) * 10 + (bnat (dg (code / 10 mod 10)) - 48)) * 10 + (bnat (dg (code mod 10)) - 48)) = code).
  { rewrite V1, V2, V3. pose proof (Nat.div_mod_eq code 10). pose proof (Nat.div_mod_eq (code / 10) 10) as Q. rewrite Nat.Div0.div_div in Q. change (10 * 10) with 100 in Q. lia. }
  unfold st_bytes. set (a := dg (code / 100)) in *. set (b := dg (code / 10 mod 10)) in *. set (c := dg (code mod 10)) in *.
  transitivity (HapResp.prun (HapResp.PVerSp (rev s_HTTP11)) (a :: b :: c :: SP :: why ++ CR :: LF :: x)); [reflexivity|].
  rewrite (prun_first _ _ _ L1 D1), (prun_code _ _ 1 _ _ D2 ltac:(lia)), (prun_code _ _ 2 _ _ D3 ltac:(lia)), Vc.
  change (HapResp.prun (HapResp.PCode (rev s_HTTP11) code 3) (SP :: why ++ CR :: LF :: x)) with (HapResp.prun (HapResp.PCodeSp (rev s_HTTP11) code) (why ++ CR :: LF :: x)).
  destruct why as [|d w]; [reflexivity|]. cbn [app HapResp.prun HapResp.pstep]. pose proof (reason_bytes _ Hr) as F. pose proof (Forall_inv F) as Hd. pose proof (Forall_inv_tail F) as F'. cbv beta in Hd.
  destruct (reason_front d w Htr) as [L|L]; [|congruence]. rewrite L. cbn [negb]. rewrite (prun_reason _ _ _ _ _ F'). reflexivity.
Qed.

(** The fields as they stand in the text. *)
Lemma fields_read fs s s' out z : forallb field_ok fs = true -> index_all false s fs = Some (s', out) -> hap_headers false s (flat_map ser_field_sp fs ++ CRLF_b ++ z) = HDone s' out z.
Proof.
  intros F I. apply (hap_headers_refines false _ _ _ _ _ true). exists fs. split; [|exact I]. rewrite (flat_map_ext _ _ ser_field_sp_lf fs).
  exact (Fields_mono strict hap_profile (profile_le_strict hap_profile) _ _ _ _ _ _ (DowngradeAgree.ser_fields_sp_ok fs None [] true z eq_refl F)).
Qed.

Definition no_content (m : bytes) (code : nat) : bool := (code =? 204) || (code =? 304) || match HapReq.find_meth m with HapReq.MHead => true | _ => false end.
Theorem text_hap q11 m code why fs b s out rest : 200 <= code < 600 -> code <> 204 -> HapReq.is_connect (HapReq.find_meth m) = false -> reason_ok why = true -> forallb field_ok fs = true ->
  index_all false ix0r fs = Some (s, out) -> ix_te s = false -> ix_teo s = false -> (if no_content m code then b = [] else ix_clen s = Some (N.of_nat (length b))) ->
  Reads1 q11 m (resp_text code why fs b) rest (Resp s_HTTP11 code out b [] (ix_clo s)).
Proof.
  intros Hc H4 Hm Hw Hf Hi Ht Ho Hl.
  assert (E : resp_text code why fs b ++ rest = s_HTTP11 ++ SP :: st_bytes code ++ SP :: why ++ CR :: LF :: (flat_map ser_field_sp fs ++ CRLF_b ++ b ++ rest)) by (unfold resp_text; repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc); reflexivity).
  pose proof (prun_line code why (flat_map ser_field_sp fs ++ CRLF_b ++ b ++ rest) ltac:(lia) Hw) as P. unfold Reads1. rewrite E. cbn [rp_vsn rp_code rp_fields rp_body rp_trail rp_close]. split; [|split; [eauto|lia]].
  unfold HapResp.hap_resp. cbn [HapResp.hap_resp_go]. rewrite P, (fields_read _ _ _ _ _ Hf Hi).
  assert (Hd : HapResp.head_ok code s_HTTP11 s out = true).
  { unfold HapResp.head_ok, HapResp.forb_payload, HapResp.ws_accept_missing. rewrite Ht, Ho. replace (code <? 200) with false by (symmetry; apply Nat.ltb_ge; lia). replace (code =? 204) with false by (symmetry; apply Nat.eqb_neq; exact H4). replace (code =? 101) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (100 <=? code) with true by (symmetry; apply Nat.leb_le; lia). replace (code <=? 599) with true by (symmetry; apply Nat.leb_le; lia). reflexivity. }
  rewrite Hd, Hm, Ht. replace (code <? 200) with false by (symmetry; apply Nat.ltb_ge; lia). replace (code =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [negb andb orb].
  change (HapReq.ver11 s_HTTP11) with true. cbn [negb orb]. rewrite !orb_false_r. fold (no_content m code). destruct (no_content m code); [subst b; reflexivity|]. rewrite Hl, Nat2N.id.
  replace (length (b ++ rest) <? length b) with false by (symmetry; apply Nat.ltb_ge; rewrite length_app; lia). rewrite firstn_app, firstn_all, Nat.sub_diag, skipn_app, skipn_all, Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity.
Qed.

(** ** Fields and methods that both writers meet *)
(** A field that neither frames nor speaks of the connection. *)
Definition plain_field (f : field) : bool := field_ok f && HapFull.keep_hap (lower (fst f)) && negb (bytes_eqb (lower (fst f)) s_transfer_encoding) && negb (bytes_eqb (lower (fst f)) (s2b "te")).
Lemma plain_ok fs : forallb plain_field fs = true -> forallb field_ok fs = true.
Proof. rewrite !forallb_forall. intros H f I. specialize (H f I). unfold plain_field in H. rewrite !andb_true_iff in H. tauto. Qed.
Lemma plain_values n fs : n = s_content_length \/ n = s_transfer_encoding \/ n = s_connection -> forallb plain_field fs = true -> field_values n fs = [].
Proof.
  intros N. induction fs as [|f fs IH]; [reflexivity|]. cbn [forallb]. rewrite andb_true_iff. intros [P F]. unfold field_values in *. cbn [filter]. unfold plain_field, HapFull.keep_hap in P. rewrite !andb_true_iff, !negb_true_iff in P.
  replace (bytes_eqb (lower (fst f)) n) with false by (destruct N as [->|[->| ->]]; symmetry; tauto). exact (IH F).
Qed.

Lemma no_body_head m c : 200 <= c -> c <> 204 -> c <> 304 -> no_body m c = bytes_eqb m s_HEAD.
Proof. intros L N4 N3. unfold no_body. replace (c <? 200) with false by (symmetry; apply Nat.ltb_ge; exact L). replace (c =? 204) with false by (symmetry; apply Nat.eqb_neq; exact N4). replace (c =? 304) with false by (symmetry; apply Nat.eqb_neq; exact N3). rewrite andb_false_r, !orb_false_r. reflexivity. Qed.
Lemma no_tunnel m c : c <> 101 -> bytes_eqb m s_CONNECT = false -> tunnel m c = false.
Proof. intros L H. unfold tunnel. rewrite H. cbn [andb orb]. replace (c =? 101) with false by (symmetry; apply Nat.eqb_neq; exact L). reflexivity. Qed.
