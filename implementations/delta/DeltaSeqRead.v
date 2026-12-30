(** * IV1066 (file DeltaSeqRead): where HAProxy's reader of a response stops

    [one_text]: the octets begin with the text of a response of nginx
    ([DMNginx.NgxOrigin.resp_text]), for the method [m], and HAProxy reads a
    final response from them, for the same method.  Then what it took is
    that text, all of it and no more.  Whether HAProxy accepts the response
    is not said: with some fields it does not.  A 204 and a 304 are
    included, and a response to HEAD.  For the bare 100 see
    [DMJoint.NgxReadsAs].  A statement on two functions; no run is here.  No
    axiom. *)
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders.
From FvHttp Require Import Deviation ReqFwdSp.
From FvHttp Require HapReq HapResp DowngradeAgree ReqFwdSp Mono HFReceive.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxOrigin NgxSide.
From DMHaproxy Require Import HapProxy.
From IVLife Require RespText HapInterim HapRespSrc HccInterim.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module O := DMNginx.NgxOrigin.

(** ** The framing of the header section *)
Definition Fr (c : option N) (s : ix) : Prop := ix_te s = false /\ ix_clen s = c.
Lemma ieq_lower n k : ieq n k = bytes_eqb (lower n) k. Proof. reflexivity. Qed.
Lemma other_index f s s' o c : O.other_field f = true -> index false s f = Some (s', o) -> Fr c s -> Fr c s'.
Proof.
  destruct f as (n, v). unfold O.other_field. cbn [fst snd]. rewrite !andb_true_iff, !negb_true_iff. intros (((_ & N1) & N2) & N3) E (T & L). unfold index in E. rewrite !ieq_lower, N1, N2, N3 in E.
  destruct (has_us n); [injection E as <- _; split; assumption|]. destruct (bytes_eqb (lower n) s_upgrade).
  - unfold upg_parse in E. repeat match type of E with context [let (_, _) := ?x in _] => destruct x end. destruct (is_nil _); injection E as <- _; split; assumption.
  - destruct (_ && _); [|injection E as <- _; split; assumption]. destruct (ix_host s); [destruct (ieq2 _ _); [injection E as <- _; split; assumption|discriminate E]|]. destruct (auth_forbidden v); [discriminate E|]. injection E as <- _. split; assumption.
Qed.
Lemma others_index fs : forall s s' o c, forallb O.other_field fs = true -> index_all false s fs = Some (s', o) -> Fr c s -> Fr c s'.
Proof.
  induction fs as [|f fs IH]; intros s s' o c F E H; cbn [index_all forallb] in *; [injection E as <- _; exact H|]. apply andb_true_iff in F as (F1 & F2). destruct (index false s f) as [(s1, o1)|] eqn:E1; [|discriminate E].
  destruct (index_all false s1 fs) as [(s2, o2)|] eqn:E2; [|discriminate E]. injection E as <- _. exact (IH _ _ _ _ F2 E2 (other_index _ _ _ _ _ F1 E1 H)).
Qed.
Lemma split_index a b : forall s s2 o, index_all false s (a ++ b) = Some (s2, o) -> exists s1 o1 o2, index_all false s a = Some (s1, o1) /\ index_all false s1 b = Some (s2, o2).
Proof.
  induction a as [|f a IH]; intros s s2 o E; [exists s, [], o; split; [reflexivity|exact E]|]. cbn [app index_all] in *. destruct (index false s f) as [(s1, o1)|]; [|discriminate E]. destruct (index_all false s1 (a ++ b)) as [(s3, o3)|] eqn:E1; [|discriminate E]. injection E as <- _.
  destruct (IH _ _ _ E1) as (s4 & o4 & o5 & A & B). rewrite A. eauto 8.
Qed.
Definition framed (r : O.resp) : option N := if O.no_body (O.r_code r) then None else Some (N.of_nat (length (O.r_body r))).
Lemma fields_index r s o : O.resp_ok r -> (N.of_nat (length (O.r_body r)) <= ullong_max)%N -> index_all false ix0r (O.resp_fields r) = Some (s, o) -> Fr (framed r) s.
Proof.
  intros [_ _ _ Pr Mi Po] Le E. unfold O.resp_fields in E. destruct (split_index _ _ _ _ _ E) as (s1 & o1 & o1' & A1 & B1). destruct (split_index _ _ _ _ _ B1) as (s2 & o2 & o2' & A2 & B2). destruct (split_index _ _ _ _ _ B2) as (s3 & o3 & o3' & A3 & B3). destruct (split_index _ _ _ _ _ B3) as (s4 & o4 & o4' & A4 & B4).
  assert (F1 : Fr None s1) by (exact (others_index _ _ _ _ _ Pr A1 (conj eq_refl eq_refl))).
  assert (F2 : Fr (framed r) s2).
  { unfold O.len_field in A2. unfold framed. destruct (O.no_body (O.r_code r)); [injection A2 as <- _; exact F1|]. cbn [index_all] in A2.
    change (index false s1 (O.n_length, dec (length (O.r_body r)))) with (match cl_parse (ix_clen s1) (dec (length (O.r_body r))) with None => None | Some (cl, w, true) => Some (set_clen s1 cl, [(O.n_length, w)]) | Some (cl, w, false) => Some (s1, []) end) in A2.
    destruct F1 as (T1 & L1). rewrite L1, (RespText.length_read _ Le) in A2. injection A2 as <- _. split; [exact T1|reflexivity]. }
  pose proof (others_index _ _ _ _ _ Mi A3 F2) as F3.
  assert (F4 : Fr (framed r) s4).
  { cbn [index_all] in A4. set (v := if O.r_keep r then _ else _) in A4. change (index false s3 (O.n_connection, v)) with (let (s', v') := conn_parse true s3 v in if is_nil v' then Some (s', []) else Some (s', [(O.n_connection, v')])) in A4.
    unfold conn_parse in A4. repeat match type of A4 with context [let (_, _) := ?x in _] => destruct x end. destruct (is_nil _); injection A4 as <- _; exact F3. }
  exact (others_index _ _ _ _ _ Po B4 F4).
Qed.
Lemma other_ok f : O.other_field f = true -> field_ok f = true.
Proof. unfold O.other_field. rewrite !andb_true_iff. tauto. Qed.
Lemma fields_ok r : O.resp_ok r -> forallb field_ok (O.resp_fields r) = true.
Proof.
  intros [_ _ _ Pr Mi Po]. assert (G : forall l, forallb O.other_field l = true -> forallb field_ok l = true) by (intros l H; rewrite forallb_forall in *; intros f I; exact (other_ok f (H f I))).
  pose proof (HFReceive.cl_field_ok (length (O.r_body r))) as F. change s_Content_Length with O.n_length in F.
  assert (C : forallb field_ok [(O.n_connection, if O.r_keep r then O.v_keep else O.v_close)] = true) by (destruct (O.r_keep r); vm_compute; reflexivity).
  assert (L : forallb field_ok (O.len_field r) = true) by (unfold O.len_field; destruct (O.no_body (O.r_code r)); [reflexivity|]; cbn [forallb]; rewrite F; reflexivity).
  apply G in Pr, Mi, Po. unfold O.resp_fields. assert (J : forall a b : list field, forallb field_ok a = true -> forallb field_ok b = true -> forallb field_ok (a ++ b) = true) by (intros a b X Y; rewrite forallb_app, X; exact Y).
  exact (J _ _ Pr (J _ _ L (J _ _ Mi (J _ _ C Po)))).
Qed.

(** ** The header section ends where the writer ended it *)
Lemma colon_cut n r n' r' : ~ In COLON n -> ~ In COLON n' -> n ++ COLON :: r = n' ++ COLON :: r' -> n = n' /\ r = r'.
Proof.
  revert n'. induction n as [|c n IH]; intros [|c' n'] A B E; cbn [app] in E; [injection E as ->; auto|injection E as E1 _; destruct B; left; congruence|injection E as E1 _; destruct A; left; congruence|injection E as E1 E2]. subst c'. destruct (IH n' ltac:(intros I; apply A; right; exact I) ltac:(intros I; apply B; right; exact I) E2) as (-> & ->). auto.
Qed.
Lemma name_colon n : name_ok rfc_hdev n -> ~ In COLON n.
Proof.
  unfold name_ok. cbn. intros M I. assert (A : alpha_ok (fun c => negb (byte_eqb c COLON)) field_name = true) by (vm_compute; reflexivity). pose proof (alpha_ok_sound _ _ _ A M) as F. rewrite Forall_forall in F. specialize (F _ I). vm_compute in F. discriminate F.
Qed.
Lemma xfields_one p pos x fs z : XFields rfc_hdev p pos x fs z -> forall fs' z', XFields rfc_hdev p pos x fs' z' -> fs = fs' /\ z = z'.
Proof.
  induction 1 as [x z E|x x1 n r fs z E Hn Hv _ IH|x x1 x2 n r r' fs z Hx]; [| |discriminate Hx]; intros fs' z' H.
  - destruct H as [x z' E'|x x1 n r fs' z' E' _ _ _|x x1 x2 n r r' fs' z' Hx]; [| |discriminate Hx].
    + rewrite E in E'. injection E' as ->. auto.
    + rewrite xline_rfc, E in E'. injection E' as Q _. destruct n; discriminate Q.
  - destruct H as [x z' E'|x x1' n' r' fs' z' E' Hn' _ H|x x1' x2 n' r' r'' fs' z' Hx]; [| |discriminate Hx].
    + rewrite xline_rfc, E' in E. injection E as Q _. destruct n; discriminate Q.
    + rewrite E in E'. injection E' as Q ->. destruct (colon_cut _ _ _ _ (name_colon _ Hn) (name_colon _ Hn') Q) as (-> & ->). destruct (IH _ _ H) as (-> & ->). auto.
Qed.
Lemma head_end fs z s' o rest : forallb field_ok fs = true -> hap_headers false ix0r (flat_map ser_field_sp fs ++ CRLF_b ++ z) = HapHeaders.HDone s' o rest -> rest = z /\ index_all false ix0r fs = Some (s', o).
Proof.
  intros F H. apply (hap_headers_refines false _ _ _ _ _ true) in H as (fs0 & H & I). rewrite (flat_map_ext _ _ ReqFwdSp.ser_field_sp_lf fs) in H.
  pose proof (Mono.Fields_mono strict hap_profile (Mono.profile_le_strict hap_profile) _ _ _ _ _ _ (DowngradeAgree.ser_fields_sp_ok fs None [] true z eq_refl F)) as G.
  apply (xfields_rfc_iff hap_profile PFields _ _ _ eq_refl eq_refl eq_refl) in H, G. destruct (xfields_one _ _ _ _ _ H _ _ G) as (-> & ->). auto.
Qed.
(** ** One response *)
Theorem one_text q11 m t rest v r y : O.resp_ok r -> (N.of_nat (length (O.r_body r)) <= ullong_max)%N -> m <> s_CONNECT -> reads_final q11 m t rest v -> t ++ rest = O.resp_text m r ++ y -> t = O.resp_text m r.
Proof.
  intros Ok Le Nc (H & _ & Lc) E. rewrite E in H. enough (rest = y) as -> by exact (app_inv_tail _ _ _ E).
  assert (Tx : O.resp_text m r ++ y = s_HTTP11 ++ SP :: st_bytes (O.r_code r) ++ SP :: O.r_why r ++ CR :: LF :: (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y))
    by (unfold O.resp_text, msg_text; change field_line with ser_field_sp; repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc); reflexivity).
  pose proof (O.ro_code _ Ok) as Hc. pose proof (RespText.prun_line (O.r_code r) (O.r_why r) (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y) ltac:(lia) (O.ro_why _ Ok)) as P.
  unfold HapResp.hap_resp in H. cbn [HapResp.hap_resp_go] in H. rewrite Tx, P in H. destruct (hap_headers false ix0r _) as [s fs x2| |] eqn:Hh; try discriminate H.
  destruct (head_end _ _ _ _ _ (fields_ok r Ok) Hh) as (-> & Ix). destruct (fields_index r s fs Ok Le Ix) as (T & L).
  destruct (negb (HapResp.head_ok _ _ _ _)); [discriminate H|]. replace (O.r_code r <? 200) with false in H by (symmetry; apply Nat.ltb_ge; lia). cbn [andb] in H.
  assert (Cn : HapReq.is_connect (HapReq.find_meth m) = false) by (rewrite HapReq.is_connect_find; destruct (bytes_eqb m s_CONNECT) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity]).
  rewrite Cn, T in H. replace (O.r_code r =? 101) with false in H by (symmetry; apply Nat.eqb_neq; lia). cbn [andb orb] in H. unfold O.resp_body in *.
  rewrite <- (HapResp.is_head_find m) in *. fold (O.no_body (O.r_code r)) in H. unfold framed in L. destruct (O.no_body (O.r_code r)) eqn:Nb.
  - rewrite ?orb_true_r in *. cbn [orb app] in H. injection H as _ _ _ _ _ Q _. symmetry. exact Q.
  - cbn [orb] in H. rewrite ?orb_false_r in *. destruct (HapReq.find_meth m); try (injection H as _ _ _ _ _ Q _; symmetry; exact Q); cbn [app] in H; rewrite L, Nat2N.id in H;
      (replace (length (O.r_body r ++ y) <? length (O.r_body r)) with false in H by (symmetry; apply Nat.ltb_ge; rewrite length_app; lia)); injection H as _ _ _ _ _ Q _; rewrite skipn_app, skipn_all, Nat.sub_diag in Q; symmetry; exact Q.
Qed.
