(** * The connection options of the request that HAProxy sends (IV471)

    RFC 9110 §7.6.1 speaks of the options in Connection and of the fields
    that they name.  [HapKeep.left_clean] says which options are gone from
    the output; here is the whole list:

    - [rw_elems]: the rewriting of a list value ([HapHeaders.list_rw]) keeps
      exactly the elements that pass its test, in order, as RFC 9110 §5.6.1
      splits the value;
    - [Sent]: [a] is the request that is read from HAProxy's text for the
      client's request [q].  [source_sent]: it holds of every attached
      message ([HapBackConn.Source]);
    - [options_out]: the options of [a] are those of [q] without "close",
      "keep-alive" and "upgrade", in order, and then HAProxy's own "close" if
      it adds one.

    So an option that names a field goes on as it is; [HapRules] says what
    becomes of the field.  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer HSSend HFOctets ReqFwd ReqFwdSp HapReqLine HapHeaders HapReq HapFull HapFwd HapConn.
From FvHttp Require HapResp HFField HFNegotiate.
From HapFV Require HapInc.
From HapFV Require Import HapState HapObs HapFinal.
From FvHapBridge Require Import HeadSpec HapHtx HapEmit HapBack.
From IVHF Require HapHF.
From IVLife Require Import HapOutput HapForward HapBackConn HapKeep.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation E := HapResp.E.

(** ** What a rewriting keeps *)
Section Elems.
Variables (keep : bytes -> bool) (orig : bytes).
Hypothesis keep_nil : keep [] = true.
Hypothesis Plain : all nocrlf orig.

Lemma rw_elems f : forall pre p out x, orig = pre ++ x -> length x < f -> (x <> [] -> shut out = true) ->
  (x <> [] -> length out = p /\ Front pre out \/ length out < p < length pre) -> E (list_rw keep orig f (length pre) p out x) = E out ++ filter keep (E x).
Proof.
  induction f as [|f IH]; intros pre p out x Eo Lf Sh Pl; [lia|]. destruct x as [|c x]; [cbn; symmetry; apply app_nil_r|]. specialize (Sh ltac:(discriminate)). specialize (Pl ltac:(discriminate)).
  cbn [list_rw]. pose proof Plain as Pn. rewrite Eo in Pn. assert (Hx : all nocrlf (c :: x)) by exact (HapResp.all_app_r _ _ _ Pn).
  pose proof (Forall_inv Hx) as Hc. pose proof (Forall_inv_tail Hx) as Hx'. cbv beta in Hc. cbn [length] in Lf. destruct (hap_lws c) eqn:El.
  - pose proof (HapResp.nocrlf_spht c Hc El) as Bc. replace (S (length pre)) with (length (pre ++ [c])) by (rewrite length_app; cbn; lia).
    change (c :: x) with ([c] ++ x). rewrite (E_lead [c] x (Forall_cons _ Bc (Forall_nil _))).
    apply IH; [rewrite <- app_assoc; exact Eo|lia|auto|]. intros _. destruct Pl as [(L & gap & Eg & G)|(L1 & L2)]; [left|right; rewrite length_app; cbn; lia].
    split; [exact L|]. exists (gap ++ [c]). split; [rewrite Eg, <- app_assoc; reflexivity|]. destruct G as [(-> & G)|(g & -> & G)]; [left; split; [reflexivity|]|right; exists (g ++ [c]); split; [reflexivity|]]; (apply Forall_app; split; [exact G|constructor; [exact Bc|constructor]]).
  - pose proof (HapResp.fve_app (c :: x) false false) as Ea. pose proof (E_word (c :: x)) as Ew. destruct (fve_one (c :: x) false false (fun _ => eq_refl)) as (_ & Sw).
    destruct (fve false false (c :: x)) as [w r]. cbn [fst snd] in Ea, Ew, Sw.
    assert (Hw : rtrim_lws w = trim w).
    { destruct w as [|c0 w']; [reflexivity|]. injection Ea as Ec0 Ea'. subst c0. symmetry. apply HapResp.trim_rtrim_lws; [exact Hc|exact El|]. rewrite <- Ea' in Hx'. exact (HapResp.all_app_l _ _ _ Hx'). }
    rewrite Hw. cbv zeta. set (n := length pre + length w).
    match goal with |- context [if keep (trim w) then ?a else ?b] => set (out' := if keep (trim w) then a else b) end.
    assert (Eo2 : orig = (pre ++ w) ++ r) by (rewrite Eo, <- Ea, app_assoc; reflexivity).
    assert (Ln : length (pre ++ w) = n) by (unfold n; apply length_app).
    assert (Fn : firstn n orig = pre ++ w) by (rewrite Eo2, <- Ln, List.firstn_app, List.firstn_all, Nat.sub_diag, firstn_O; apply app_nil_r).
    assert (Kw : filter keep (E w) = if keep (trim w) then E w else []) by (rewrite Ew; destruct (is_nil (trim w)); cbn [filter]; destruct (keep (trim w)); reflexivity).
    assert (Hout : E out' = E out ++ filter keep (E w) /\ (r <> [] -> shut out' = true) /\ (r <> [] -> length out' = n /\ out' = pre ++ w \/ length out' < n)).
    { rewrite Kw. unfold out'. destruct (keep (trim w)) eqn:Kp.
      - destruct Pl as [(L & gap & Eg & G)|(L1 & L2)].
        + rewrite L, Nat.eqb_refl, Fn. assert (Ep : E (pre ++ w) = E out ++ E w /\ shut pre = true).
          { rewrite Eg. destruct G as [(-> & G)|(g & -> & G)].
            - cbn [app]. rewrite (E_lead _ _ G). split; [reflexivity|exact (shut_blank _ G)].
            - rewrite <- app_assoc. cbn [app]. rewrite (E_app _ _ Sh), (E_lead _ _ G). split; [reflexivity|]. rewrite (shut_app _ _ Sh). exact (shut_blank g G). }
          destruct Ep as (Ep & Sp). split; [exact Ep|]. split; [|intros _; left; auto]. intros N. rewrite (shut_app _ _ Sp). unfold shut. rewrite (proj1 (Sw N)). reflexivity.
        + replace (length out =? p) with false by (symmetry; apply Nat.eqb_neq; lia). pose proof (trim_length w) as Lt.
          assert (St : r <> [] -> shut (trim w) = true) by (intros N; apply shut_trim; unfold shut; rewrite (proj1 (Sw N)); reflexivity).
          destruct out as [|b out]; cbn [is_nil app].
          * split; [apply E_trim|]. split; [exact St|]. intros _. right. unfold n. lia.
          * split; [change (E ((b :: out) ++ COMMA :: trim w) = E (b :: out) ++ E w); rewrite (E_app _ _ Sh), E_trim; reflexivity|]. split.
            -- intros N. change (shut ((b :: out) ++ COMMA :: trim w) = true). rewrite (shut_app _ _ Sh). exact (St N).
            -- intros _. right. cbn [length] in *. rewrite length_app. cbn [length]. unfold n. lia.
      - split; [symmetry; apply app_nil_r|]. split; [auto|]. intros _. right. assert (Nw : w <> []) by (intros ->; change (trim []) with (@nil byte) in Kp; rewrite keep_nil in Kp; discriminate). assert (0 < length w) by (destruct w; [contradiction|cbn; lia]).
        destruct Pl as [(L & gap & Eg & _)|(L1 & L2)]; [apply (f_equal (@length _)) in Eg; rewrite length_app in Eg|]; unfold n; lia. }
    clearbody out'. destruct Hout as (K1 & S1 & P1). destruct r as [|b r].
    + rewrite app_nil_r in Ea. rewrite Ea in K1. cbn [tl]. destruct f; exact K1.
    + destruct (Sw ltac:(discriminate)) as (Sq & r0 & Er). injection Er as -> <-. cbn [tl].
      replace (E (c :: x)) with (E w ++ E r) by (rewrite <- Ea; symmetry; apply E_app; unfold shut; rewrite Sq; reflexivity). rewrite filter_app, app_assoc, <- K1.
      replace (S n) with (length ((pre ++ w) ++ [COMMA])) by (rewrite (length_app (pre ++ w)), Ln; cbn; lia).
      apply IH; [rewrite <- (app_assoc (pre ++ w)); exact Eo2| |intros _; apply S1; discriminate|].
      * apply (f_equal (@length _)) in Ea. rewrite length_app in Ea. cbn [length] in Ea. lia.
      * intros _. rewrite (length_app (pre ++ w)), Ln. cbn [length]. destruct (P1 ltac:(discriminate)) as [(L & Q)|L]; [left|right; lia]. split; [exact L|].
        exists [COMMA]. split; [rewrite Q; reflexivity|]. right. exists []. auto.
Qed.
End Elems.

Lemma rewritten keep v : keep [] = true -> all nocrlf v -> E (list_rw keep v (S (length v)) 0 0 [] v) = filter keep (E v).
Proof.
  intros Kn H. change 0 with (length (@nil byte)) at 1. rewrite (rw_elems keep v Kn H); [reflexivity|reflexivity|lia|reflexivity|].
  intros _. left. split; [reflexivity|]. exists []. split; [reflexivity|]. left. auto.
Qed.

(** [HapHeaders]'s first pass, and the one before writing. *)
Definition stays (o : bytes) : bool := negb (bytes_eqb o s_keep_alive || bytes_eqb o s_close).
Definition not_upg (o : bytes) : bool := negb (bytes_eqb o HapHeaders.s_upgrade).

Lemma lower_filter (g : bytes -> bool) l : map lower (filter (fun w => g (lower w)) l) = filter g (map lower l).
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [filter map]. destruct (g (lower w)); cbn [map]; rewrite IH; reflexivity. Qed.
Lemma filter_same (f : bytes -> bool) l : (forall w, In w l -> f w = true) -> filter f l = l.
Proof. induction l as [|w l IH]; intros H; [reflexivity|]. cbn [filter]. rewrite (H w (or_introl eq_refl)), IH; [reflexivity|]. intros u I. exact (H u (or_intror I)). Qed.
Lemma filter_twice (f : bytes -> bool) l : filter f (filter f l) = filter f l.
Proof. apply filter_same. intros w I. apply filter_In in I. exact (proj2 I). Qed.
Lemma filter_swap (f g : bytes -> bool) l : filter f (filter g l) = filter g (filter f l).
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [filter]. destruct (f w) eqn:F, (g w) eqn:G; cbn [filter]; rewrite ?F, ?G, IH; reflexivity. Qed.

(** The options in the value [v]. *)
Definition opts (v : bytes) : list bytes := map lower (E v).
Theorem left_opts v : all nocrlf v -> opts (conn_left v) = filter stays (opts v).
Proof.
  intros H. unfold opts, conn_left, conn_parse. cbn [snd]. rewrite (rewritten (conn_keep true) v eq_refl H), <- lower_filter. reflexivity.
Qed.
Theorem cut_opts v : all nocrlf v -> opts (cut_value HapHeaders.s_upgrade v) = filter not_upg (opts v).
Proof. intros H. unfold opts, cut_value. rewrite (rewritten _ v eq_refl H), <- lower_filter. f_equal. Qed.
Lemma nil_opts v : is_nil v = true -> opts v = []. Proof. destruct v; [reflexivity|discriminate]. Qed.

(** ** Field sections *)
Definition Lines (hs : list field) : Prop := Forall (fun f : field => all nocrlf (snd f)) hs.

Lemma options_app a b : conn_options (a ++ b) = conn_options a ++ conn_options b.
Proof. unfold conn_options. rewrite fv_app, HFField.elems_app, map_app. reflexivity. Qed.
Lemma options_one n v : conn_options [(n, v)] = if ieq n s_connection then opts v else [].
Proof. unfold conn_options, field_values, ieq. cbn [filter fst]. destruct (bytes_eqb (lower n) s_connection); [|reflexivity]. cbn [map snd]. rewrite HapResp.list_elems_cons. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma xfield_lines hs : forallb xfield_ok hs = true -> Lines hs.
Proof.
  intros H. rewrite forallb_forall in H. apply Forall_forall. intros f Hf. specialize (H f Hf). unfold xfield_ok in H. apply andb_true_iff in H as [_ H].
  apply matchb_spec, flr_iff in H. unfold all in *. eapply Forall_impl; [|exact H]. intros b. destruct b; vm_compute; congruence.
Qed.

Lemma te_loop_upg f : forall s x s', te_loop f s x = Some s' -> ix_upg s' = ix_upg s.
Proof.
  induction f as [|f IH]; intros s x s' H; cbn [te_loop] in H; [injection H as <-; auto|]. destruct x as [|c x]; [injection H as <-; auto|]. destruct (hap_lws c); [exact (IH _ _ _ H)|].
  destruct (fve _ _ _) as [w r]. destruct r as [|r0 [|r1 r]]; [|discriminate|]; (destruct (te_word s _) as [s1|] eqn:E; [|discriminate]); rewrite (IH _ _ _ H);
    revert E; unfold te_word; destruct (is_nil _); try discriminate; destruct (ieq _ s_chunked); cbn [set_te ix_tec]; destruct (ix_tec s); try discriminate; intros E; injection E as <-; auto.
Qed.
Lemma te_parse_upg s v s' : te_parse s v = Some s' -> ix_upg s' = ix_upg s.
Proof. unfold te_parse. destruct (is_nil v); [discriminate|]. exact (te_loop_upg _ _ _ _). Qed.

(** Reading the client's fields: "close" and "keep-alive" go. *)
Lemma index_opts s0 n v s o : index false s0 (n, v) = Some (s, o) -> all nocrlf v ->
  conn_options o = filter stays (conn_options [(n, v)]) /\ ix_upg s = ix_upg s0 || existsb (bytes_eqb HapHeaders.s_upgrade) (conn_options [(n, v)]).
Proof.
  intros H Hv. rewrite options_one. unfold index in H. destruct (has_us n) eqn:Eu.
  { injection H as <- <-. rewrite (us_not_ieq n s_connection Eu eq_refl). cbn. rewrite orb_false_r. auto. }
  destruct (ieq n s_transfer_encoding) eqn:E1.
  { assert (X : ieq n s_connection = false) by (unfold ieq in *; apply bytes_eqb_eq in E1; rewrite E1; reflexivity). destruct (te_parse s0 v) as [s1|] eqn:P; [|discriminate]. injection H as <- <-.
    rewrite options_one, X. cbn. rewrite orb_false_r. split; [reflexivity|]. exact (te_parse_upg _ _ _ P). }
  destruct (ieq n s_content_length) eqn:E2.
  { assert (X : ieq n s_connection = false) by (unfold ieq in *; apply bytes_eqb_eq in E2; rewrite E2; reflexivity). destruct (cl_parse _ _) as [[[cl w] []]|]; [| |discriminate]; injection H as <- <-; rewrite ?options_one, X; cbn; rewrite orb_false_r; auto. }
  destruct (ieq n s_connection) eqn:E3.
  { unfold conn_parse in H. pose proof (left_opts v Hv) as L. unfold conn_left, conn_parse in L. cbn [snd negb] in L, H.
    assert (U : ix_upg s = ix_upg s0 || existsb (bytes_eqb HapHeaders.s_upgrade) (opts v)).
    { unfold opts. rewrite <- (ex_words HapHeaders.s_upgrade v ltac:(discriminate) Hv). destruct (is_nil _); injection H as <- _; reflexivity. }
    split; [|exact U]. rewrite <- L. destruct (is_nil _) eqn:N; injection H as _ <-; [symmetry; exact (nil_opts _ N)|]. rewrite options_one, E3. reflexivity. }
  destruct (ieq n HapHeaders.s_upgrade) eqn:E4.
  { unfold upg_parse in H. destruct (is_nil _); injection H as <- <-; rewrite ?options_one, ?E3; cbn; rewrite orb_false_r; auto. }
  destruct (_ && _); [destruct (ix_host s0); [destruct (ieq2 v b); [|discriminate]|destruct (auth_forbidden v); [discriminate|]]|]; injection H as <- <-; rewrite ?options_one, ?E3; cbn; rewrite orb_false_r; auto.
Qed.
Lemma index_all_opts fs : forall s0 s out, index_all false s0 fs = Some (s, out) -> Lines fs ->
  conn_options out = filter stays (conn_options fs) /\ ix_upg s = ix_upg s0 || existsb (bytes_eqb HapHeaders.s_upgrade) (conn_options fs).
Proof.
  induction fs as [|[n v] fs IH]; intros s0 s out H L; cbn [index_all] in H; [injection H as <- <-; cbn; rewrite orb_false_r; auto|].
  destruct (index false s0 (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate]. destruct (index_all false s1 fs) as [[s2 o']|] eqn:Ea; [|discriminate]. injection H as <- <-. inversion L as [|? ? Lv L']; subst.
  destruct (index_opts _ _ _ _ _ Ei Lv) as (O1 & U1). destruct (IH _ _ _ Ea L') as (O2 & U2). change ((n, v) :: fs) with ([(n, v)] ++ fs). rewrite !options_app, filter_app, existsb_app, O1, O2, U2, U1, orb_assoc. auto.
Qed.

(** The two corrections about Upgrade, and writing. *)
Lemma options_lower hs : conn_options (map lower_hdr hs) = conn_options hs.
Proof. unfold conn_options. rewrite fv_lower. reflexivity. Qed.
Lemma cut_all hs : Lines hs -> conn_options (cut_upgrade hs) = filter not_upg (conn_options hs).
Proof.
  induction 1 as [|[n v] hs Lv _ IH]; [reflexivity|]. change ((n, v) :: hs) with ([(n, v)] ++ hs). unfold cut_upgrade. rewrite flat_map_app. fold (cut_upgrade hs). rewrite !options_app, filter_app, IH. f_equal.
  cbn [flat_map fst snd]. rewrite app_nil_r, options_one. destruct (ieq n s_connection) eqn:X; [|rewrite options_one, X; reflexivity]. cbv zeta. rewrite <- (cut_opts v Lv).
  destruct (is_nil _) eqn:N; [symmetry; exact (nil_opts _ N)|]. rewrite options_one, X. reflexivity.
Qed.
Lemma drop_all hs : conn_options (drop_upgrade hs) = conn_options hs.
Proof.
  unfold drop_upgrade, conn_options. f_equal. f_equal. unfold field_values. induction hs as [|f hs IH]; [reflexivity|]. cbn [filter]. unfold ieq at 1. destruct (bytes_eqb (lower (fst f)) HapHeaders.s_upgrade) eqn:X; cbn [negb].
  - apply bytes_eqb_eq in X. rewrite X. exact IH.
  - cbn [filter]. destruct (bytes_eqb (lower (fst f)) s_connection); cbn [map]; rewrite IH; reflexivity.
Qed.

Lemma conn_vals_opts vs : Forall (all nocrlf) vs -> map lower (list_elems (map trim (filter nonempty (map conn_left vs)))) = filter stays (map lower (list_elems vs)).
Proof.
  induction 1 as [|v vs Hv _ IH]; [reflexivity|]. rewrite HapResp.list_elems_cons, map_app, filter_app, <- IH. fold (opts v). rewrite <- (left_opts v Hv). cbn [map filter]. unfold nonempty at 1. destruct (is_nil (conn_left v)) eqn:N; cbn [negb].
  - rewrite (nil_opts _ N). reflexivity.
  - cbn [map]. rewrite HapResp.list_elems_cons, map_app, E_trim. reflexivity.
Qed.

(** ** What HAProxy sends for a request *)

(** [c]: the record that [D] starts from. *)
Record Sent (p : phi) (c : hrec) (q a : request) : Prop := mkSent {
  se_ok : ser_ok q = true;
  se_index : exists s, index_all false ix0 (req_fields q) = Some (s, hr_hdrs c);
  se_flags : FlagsOf q (hr_flags c);
  se_dom : in_dom c = true;
  se_target : hl_u (hr_line c) = req_target q;
  se_good : Good c;
  se_out : a = fwd_request p c;
  se_corr : FwdCorr q a;
  se_valid : ser_ok a = true }.

Section CLIENT.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (HR : HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Theorem forward_sent p q y r rest len h : ser_ok q = true -> req_method q <> m_connect -> HapHF.Completes K Kq C cap (ser q ++ y) r rest -> FlagsOf q (r_flags r) ->
  D (rec_from r len) = DFwd h -> Sent p (rec_from r len) q (fwd_request p (rec_from r len)).
Proof.
  intros Ok Nc A F HD. destruct (forward_octets K Kok Kq C cap OK QOK HR Hcap p q y r rest len h Ok Nc A F HD) as (_ & _ & _ & Oa & Co).
  destruct (d_message _ _ HD) as (Dom & _). assert (B : body_whole_b (rec_from r len) = true) by (unfold in_dom in Dom; apply andb_true_iff in Dom as [_ Dom]; exact Dom).
  destruct (client_good K Kok Kq C cap OK QOK HR Hcap _ _ _ _ _ Ok Nc A F B) as (G & _ & _). destruct (client_record K Kok Kq C cap OK QOK HR Hcap _ _ _ _ Ok Nc A) as (_ & _ & Et & _ & _ & _ & s & Hi).
  split; try assumption; [exists s; exact Hi|reflexivity].
Qed.
Theorem source_sent x q a : Source K Kq C cap x q a -> exists c, D c = DFwd (snd x) /\ Sent (fst x) c q a.
Proof. intros [Ok Nc (y & r & rest & len & A & F & HD & ->)]. exists (rec_from r len). split; [exact HD|exact (forward_sent _ _ _ _ _ _ _ Ok Nc A F HD)]. Qed.
End CLIENT.

Lemma req_lines q : ser_ok q = true -> Lines (req_fields q).
Proof.
  intros Ok. apply xfield_lines. destruct (ser_parts q Ok) as (_ & _ & _ & F & _). rewrite forallb_forall in *. intros f Hf. exact (proj1 (field_ok_xfield f (F f Hf))).
Qed.

(** HAProxy's own option. *)
Definition own_opt (p : phi) (c : hrec) : list bytes := match own_conn p (d_hdrs_out c) with [] => [] | _ => [s_close] end.
(** The three options that it takes for itself. *)
Definition passes (o : bytes) : bool := stays o && not_upg o.

Theorem options_out p c q a : Sent p c q a -> conn_options (req_fields a) = filter passes (conn_options (req_fields q)) ++ own_opt p c.
Proof.
  intros [Ok (s & Hi) F Dom _ G -> _ _]. pose proof (req_lines q Ok) as Lq. destruct (index_all_opts _ _ _ _ Hi Lq) as (O1 & U1). cbn [ix0 ix_upg orb] in U1.
  destruct F as (_ & s' & out' & Hi' & _ & _ & _ & Fu & _). rewrite Hi in Hi'. injection Hi' as <- <-.
  assert (O2 : conn_options (d_hdrs_out c) = filter passes (conn_options (req_fields q))).
  { unfold d_hdrs_out. rewrite options_lower.
    assert (Z : filter passes (conn_options (req_fields q)) = filter not_upg (conn_options (hr_hdrs c))).
    { rewrite O1. generalize (conn_options (req_fields q)). intros l. induction l as [|w l IH]; [reflexivity|]. cbn [filter]. unfold passes at 1. destruct (stays w); cbn [andb filter]; [destruct (not_upg w); rewrite IH; reflexivity|exact IH]. }
    rewrite Z. assert (Un : hflag F_CONN_UPG (hr_flags c) = false -> filter not_upg (conn_options (hr_hdrs c)) = conn_options (hr_hdrs c)).
    { intros N. rewrite Fu, U1 in N. apply filter_same. intros w I. rewrite O1 in I. apply filter_In in I as [I _]. unfold not_upg. destruct (bytes_eqb w HapHeaders.s_upgrade) eqn:X; [|reflexivity]. apply bytes_eqb_eq in X. subst w.
      assert (T : existsb (bytes_eqb HapHeaders.s_upgrade) (conn_options (req_fields q)) = true) by (apply existsb_exists; exists HapHeaders.s_upgrade; split; [exact I|apply bytes_eqb_eq; reflexivity]). congruence. }
    unfold post_hdrs. unfold in_dom in Dom. rewrite !andb_true_iff, !negb_true_iff in Dom. destruct Dom as [[[[_ Nu] _] _] _]. destruct (hflag F_CONN_UPG (hr_flags c)) eqn:Cu, (hflag F_UPG_HDR (hr_flags c)); try discriminate Nu.
    - apply cut_all, xfield_lines. exact (g_lines _ G).
    - rewrite drop_all. symmetry. auto.
    - symmetry. auto. }
  unfold fwd_request. cbn [req_fields]. unfold conn_options at 1. rewrite fv_trimf, fwd_connection, map_app, HFField.elems_app, map_app, (conn_vals_opts _ (conn_values_plain c G)).
  fold (conn_options (d_hdrs_out c)). rewrite O2. f_equal.
  - apply filter_same. intros w I. apply filter_In in I as [_ I]. unfold passes in I. apply andb_true_iff in I. exact (proj1 I).
  - unfold own_opt, own_conn. destruct (_ && _ && _); reflexivity.
Qed.
