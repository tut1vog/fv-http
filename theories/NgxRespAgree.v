(** * nginx reading an upstream response: framing agreement

    [ngx_resp_agree]: when nginx parses a status line (no HTTP/0.9
    fallback), the request was not CONNECT, and a client whose profile
    reads field sections the way [NgxReq.ngx_agree_profile] says reads a
    final response (status 200 or more) from the same bytes, both read the
    same status and content and stop at the same byte.

    The proof:
    - [srun_line]: what [srun] accepts is a line without CR or LF, then
      CRLF or LF; so [pline] in any profile reads the same line;
    - [srun_fwd]: on a line of the RFC's shape (version, whitespace, three
      digits, whitespace or nothing) [srun] reads the same version and
      code;
    - [rfc_hrun] and [NgxResp.urun_hrun]: the upstream header machine stops
      where the RFC's field section ends, and its fields with
      alphanumeric names are the RFC's, values trimmed;
    - [uhandle_cl], [uhandle_te]: what nginx's handlers say about the
      Content-Length and Transfer-Encoding values.

    The HTTP/0.9 fallback does disagree: [ngx_resp_dev_09_tab] is a
    response an RFC client reads as a 200 with no content and nginx
    forwards whole as the content of a 200. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Exec Mono Complete Response Deviation.
From FvHttp Require NgxHeaders NgxChunked NgxReq NgxReqLine HapReqLine HapReq HapChunked NgxResp.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Import NgxResp.

Local Abbreviation all := HapReqLine.all.
Local Abbreviation nocrlf := HapReqLine.nocrlf.
Local Abbreviation eol_ok := HapReqLine.eol_ok.

(** ** What [srun] accepts *)

Lemma sstep_cr st st' : sstep st CR = Some (inl st') -> exists a b c, st' = SAlmost a b c.
Proof. destruct st; cbn; intros H; try discriminate; injection H as <-; eauto. Qed.

Lemma sstep_lf st st' : sstep st LF = Some (inl st') -> False.
Proof. destruct st; cbn; intros H; discriminate. Qed.

Lemma sstep_done st c r : sstep st c = Some (inr r) -> c = LF.
Proof.
  destruct st; cbn; intros H;
  repeat match type of H with context [if ?b then _ else _] => let E := fresh in destruct b eqn:E end;
  try discriminate;
  match goal with E : byte_eqb c LF = true |- _ => apply byte_eqb_eq in E; exact E end.
Qed.

Lemma sstep_almost a b c ch st' : sstep (SAlmost a b c) ch = Some (inl st') -> False.
Proof. cbn. destruct (byte_eqb ch LF); discriminate. Qed.

Lemma crlf_cases c : nocrlf c = false -> c = CR \/ c = LF.
Proof.
  unfold HapReqLine.nocrlf, HapReqLine.hap_crlf. destruct (byte_eqb c CR) eqn:E1; [left; apply byte_eqb_eq; exact E1|].
  destruct (byte_eqb c LF) eqn:E2; [right; apply byte_eqb_eq; exact E2|]. discriminate.
Qed.

Lemma srun_line_gen y : forall st maj mi code x1, srun st y = SOk maj mi code x1 ->
  (forall a b c, st = SAlmost a b c -> y = LF :: x1) /\
  exists line e, y = line ++ e ++ x1 /\ all nocrlf line /\ eol_ok e.
Proof.
  induction y as [|c y IH]; intros st maj mi code x1 H; [discriminate|].
  cbn [srun] in H. destruct (sstep st c) as [[st'|[[a b] d]]|] eqn:Es; [| |discriminate].
  - destruct (IH _ _ _ _ _ H) as [Ha (line & e & -> & Hl & He)].
    split; [intros a b d ->; exfalso; exact (sstep_almost _ _ _ _ _ Es)|].
    destruct (nocrlf c) eqn:Ec.
    + exists (c :: line), e. split; [reflexivity|split; [constructor; [exact Ec|exact Hl]|exact He]].
    + destruct (crlf_cases c Ec) as [-> | ->].
      * destruct (sstep_cr _ _ Es) as (a & b & d & ->). specialize (Ha a b d eq_refl).
        destruct line as [|l0 line']; [|exfalso; injection Ha as E _; subst l0; inversion Hl as [|? ? Hb _]; discriminate Hb].
        destruct He as [-> | ->]; [discriminate Ha|].
        exists [], [CR; LF]. split; [reflexivity|split; [constructor|left; reflexivity]].
      * exfalso. exact (sstep_lf _ _ Es).
  - pose proof (sstep_done _ _ _ Es) as ->. injection H as <- <- <- <-.
    split; [intros; reflexivity|]. exists [], [LF]. split; [reflexivity|split; [constructor|right; reflexivity]].
Qed.

Lemma srun_line x maj mi code x1 : srun SStart x = SOk maj mi code x1 ->
  exists line e, x = line ++ e ++ x1 /\ all nocrlf line /\ eol_ok e.
Proof. intros H. exact (proj2 (srun_line_gen _ _ _ _ _ _ H)). Qed.

(** ** The RFC's status line, read by [srun] *)

Lemma range_one lo hi w : matches (RRange lo hi) w -> exists c, w = [c] /\ bnat lo <= bnat c <= bnat hi.
Proof. intros H. inversion H; subst. eauto. Qed.

Lemma char_one c w : matches (RChar c) w -> w = [c].
Proof. intros H. destruct (range_one _ _ _ H) as (b & -> & Hb). f_equal. f_equal. apply bnat_inj. lia. Qed.

Lemma digit_of c : bnat x30 <= bnat c <= bnat x39 -> digit c = true.
Proof.
  intros H. unfold digit, NgxReqLine.is_digit, NgxReqLine.in_rng. cbn in H.
  apply andb_true_iff. split; apply Nat.leb_le; lia.
Qed.

Lemma version_shape v : matches HTTP_version v ->
  exists d1 d2, v = [x48; x54; x54; x50; x2f; d1; x2e; d2] /\ digit d1 = true /\ digit d2 = true.
Proof.
  unfold HTTP_version. intros H.
  apply HapChunked.seq_iff in H as (u1 & r1 & -> & H1 & H).
  apply matches_str in H1. subst u1.
  apply HapChunked.seq_iff in H as (u2 & r2 & -> & H2 & H). apply char_one in H2. subst u2.
  apply HapChunked.seq_iff in H as (u3 & r3 & -> & H3 & H). destruct (range_one _ _ _ H3) as (d1 & -> & Hd1).
  apply HapChunked.seq_iff in H as (u4 & r4 & -> & H4 & H5). apply char_one in H4. subst u4.
  destruct (range_one _ _ _ H5) as (d2 & -> & Hd2).
  exists d1, d2. split; [reflexivity|split; apply digit_of; assumption].
Qed.

Lemma status_shape s : matches status_code s ->
  exists a b c, s = [a; b; c] /\ digit a = true /\ digit b = true /\ digit c = true.
Proof.
  unfold status_code. intros H.
  apply HapChunked.seq_iff in H as (u1 & r1 & -> & H1 & H). destruct (range_one _ _ _ H1) as (a & -> & Ha).
  apply HapChunked.seq_iff in H as (u2 & r2 & -> & H2 & H3). destruct (range_one _ _ _ H2) as (b & -> & Hb).
  destruct (range_one _ _ _ H3) as (c & -> & Hc).
  exists a, b, c. split; [reflexivity|split; [|split]; apply digit_of; assumption].
Qed.

Lemma lws_not_sp_digit b : is_lenient_ws b = true -> digit b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma lws_not_h b : is_lenient_ws b = true -> byte_eqb b x48 = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma digit_not_sp b : digit b = true -> byte_eqb b SP = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma scode_ws maj mi w y r : Forall (fun b => is_lenient_ws b = true) w ->
  srun (SCode maj mi 0 0) (w ++ y) = r -> r <> SErr -> srun (SCode maj mi 0 0) y = r.
Proof.
  induction 1 as [|b w Hb _ IH]; intros H Hr; [exact H|].
  cbn [app srun sstep] in H. destruct (byte_eqb b SP); [exact (IH H Hr)|].
  rewrite (lws_not_sp_digit b Hb) in H. subst r. congruence.
Qed.

Lemma stext_fwd maj mi code t e x1 r : all nocrlf t -> eol_ok e ->
  srun (SText maj mi code) (t ++ e ++ x1) = r -> r = SOk maj mi code x1.
Proof.
  induction 1 as [|b t Hb _ IH]; intros He H.
  - destruct He as [-> | ->]; cbn in H; exact (eq_sym H).
  - cbn [app srun sstep] in H. unfold HapReqLine.nocrlf, HapReqLine.hap_crlf in Hb.
    destruct (byte_eqb b CR); [discriminate|]. destruct (byte_eqb b LF); [discriminate|]. exact (IH He H).
Qed.

Lemma srun_http y : srun SStart (x48 :: x54 :: x54 :: x50 :: x2f :: y) = srun SMaj1 y.
Proof. reflexivity. Qed.
Lemma sstep_dot m : sstep (SMaj m) x2e = Some (inl (SMin1 m)).
Proof. reflexivity. Qed.
Lemma srun_sp_crlf m i c y : srun (SSpAfter m i c) (CR :: LF :: y) = SOk m i c y.
Proof. reflexivity. Qed.
Lemma srun_sp_lf m i c y : srun (SSpAfter m i c) (LF :: y) = SOk m i c y.
Proof. reflexivity. Qed.
Lemma srun_sp_text m i c y : srun (SSpAfter m i c) (SP :: y) = srun (SText m i c) y.
Proof. reflexivity. Qed.

Lemma srun_fwd d1 d2 w1 a b c rest e x1 maj mi code x1' :
  digit d1 = true -> digit d2 = true -> w1 <> [] -> Forall (fun z => is_lenient_ws z = true) w1 ->
  digit a = true -> digit b = true -> digit c = true -> starts_lws rest = true -> all nocrlf rest -> eol_ok e ->
  srun SStart ([x48; x54; x54; x50; x2f; d1; x2e; d2] ++ w1 ++ [a; b; c] ++ rest ++ e ++ x1) = SOk maj mi code x1' ->
  maj = dv d1 /\ mi = dv d2 /\ code = (dv a * 10 + dv b) * 10 + dv c /\ x1' = x1.
Proof.
  intros Hd1 Hd2 Hw0 Hw Ha Hb Hc Hr Hrn He H.
  cbn [app] in H. rewrite srun_http in H. cbn [srun sstep] in H. rewrite Hd1 in H. cbn [andb] in H.
  destruct (byte_eqb d1 x30); [discriminate|]. cbn [negb] in H. rewrite sstep_dot in H. cbn [srun sstep] in H.
  rewrite Hd2 in H.
  destruct w1 as [|z w1']; [congruence|]. inversion Hw as [|? ? Hz Hw']; subst. cbn [app srun sstep] in H.
  destruct (byte_eqb z SP); [|rewrite (lws_not_sp_digit z Hz) in H; discriminate].
  apply (scode_ws _ _ _ _ _ Hw') in H; [|discriminate].
  cbn [app srun sstep] in H. rewrite (digit_not_sp a Ha), Ha in H. cbn [Nat.eqb srun sstep] in H.
  rewrite (digit_not_sp b Hb), Hb in H. cbn [Nat.eqb srun sstep] in H.
  rewrite (digit_not_sp c Hc), Hc in H. cbn [Nat.eqb] in H.
  destruct rest as [|r0 rest'].
  - destruct He as [-> | ->]; cbn [app] in H; [rewrite srun_sp_crlf in H|rewrite srun_sp_lf in H];
      injection H as <- <- <- <-; auto.
  - cbn [starts_lws] in Hr. inversion Hrn as [|? ? Hr0 Hrn']; subst. cbn [app] in H.
    destruct (byte_eqb r0 SP) eqn:Esp.
    + apply byte_eqb_eq in Esp. subst r0. rewrite srun_sp_text in H.
      apply (stext_fwd _ _ _ _ _ _ _ Hrn' He) in H. injection H as <- <- <- <-. auto.
    + cbn [srun sstep] in H. rewrite Esp in H.
      replace (byte_eqb r0 x2e) with false in H by (destruct r0; vm_compute in Hr |- *; congruence).
      unfold HapReqLine.nocrlf, HapReqLine.hap_crlf in Hr0. cbn [orb] in H.
      destruct (byte_eqb r0 CR); [discriminate|]. destruct (byte_eqb r0 LF); discriminate.
Qed.

Lemma lws_nh_start b : is_lenient_ws b = true -> forall y, srun SStart (b :: y) = SErr.
Proof. intros H y. cbn [srun sstep]. rewrite (lws_not_h b H). reflexivity. Qed.

Lemma all_suffix (P : byte -> bool) u v : all P (u ++ v) -> all P v.
Proof. intros H. apply HapReqLine.all_app in H. tauto. Qed.

Lemma dec3 a b c : decimal_value [a; b; c] = (dv a * 10 + dv b) * 10 + dv c.
Proof. unfold decimal_value, dv. cbn. lia. Qed.

(** The status line of an RFC reading, read by nginx. *)
Theorem ngx_sl_agree rp line e x1 maj mi code x1' ver st rs :
  all nocrlf line -> eol_ok e -> StatusLine rp line ver st rs ->
  srun SStart (line ++ e ++ x1) = SOk maj mi code x1' -> ver = (maj, mi) /\ st = code /\ x1' = x1.
Proof.
  intros Hl He Hs H. destruct Hs as [v s r Hv Hst Hr | w0 v w1 s rest _ H0 H1 Hv Hst Hrs Hr].
  - destruct (version_shape v Hv) as (d1 & d2 & -> & Hd1 & Hd2).
    destruct (status_shape s Hst) as (a & b & c & -> & Ha & Hb & Hc).
    assert (Hr' : all nocrlf (SP :: r)).
    { replace ([x48; x54; x54; x50; x2f; d1; x2e; d2] ++ SP :: [a; b; c] ++ SP :: r)
        with (([x48; x54; x54; x50; x2f; d1; x2e; d2] ++ [SP] ++ [a; b; c]) ++ SP :: r) in Hl by reflexivity.
      exact (all_suffix _ _ _ Hl). }
    replace (([x48; x54; x54; x50; x2f; d1; x2e; d2] ++ SP :: [a; b; c] ++ SP :: r) ++ e ++ x1)
      with ([x48; x54; x54; x50; x2f; d1; x2e; d2] ++ [SP] ++ [a; b; c] ++ (SP :: r) ++ e ++ x1) in H by
      (rewrite <- !app_assoc; reflexivity).
    destruct (srun_fwd d1 d2 [SP] a b c (SP :: r) e x1 _ _ _ _ Hd1 Hd2 ltac:(discriminate) ltac:(repeat constructor)
                Ha Hb Hc eq_refl Hr' He H) as (-> & -> & -> & ->).
    rewrite dec3. auto.
  - destruct w0 as [|z w0'].
    2:{ exfalso. pose proof (star_charclass lenient_ws _ eq_refl H0) as Hz. inversion Hz as [|? ? Hz0 _]; subst.
        cbn [app] in H. rewrite (lws_nh_start z Hz0) in H. discriminate. }
    destruct (version_shape v Hv) as (d1 & d2 & -> & Hd1 & Hd2).
    destruct (status_shape s Hst) as (a & b & c & -> & Ha & Hb & Hc).
    destruct (plus_charclass lenient_ws _ eq_refl H1) as [Hw0 Hw].
    assert (Hr' : all nocrlf rest).
    { rewrite app_nil_l in Hl. replace ([x48; x54; x54; x50; x2f; d1; x2e; d2] ++ w1 ++ [a; b; c] ++ rest)
        with (([x48; x54; x54; x50; x2f; d1; x2e; d2] ++ w1 ++ [a; b; c]) ++ rest) in Hl by (rewrite <- !app_assoc; reflexivity).
      exact (all_suffix _ _ _ Hl). }
    rewrite app_nil_l in H.
    replace (([x48; x54; x54; x50; x2f; d1; x2e; d2] ++ w1 ++ [a; b; c] ++ rest) ++ e ++ x1)
      with ([x48; x54; x54; x50; x2f; d1; x2e; d2] ++ w1 ++ [a; b; c] ++ rest ++ e ++ x1) in H by
      (rewrite <- !app_assoc; reflexivity).
    destruct (srun_fwd _ _ _ _ _ _ _ _ _ _ _ _ _ Hd1 Hd2 Hw0 Hw Ha Hb Hc Hrs Hr' He H) as (-> & -> & -> & ->).
    rewrite dec3. auto.
Qed.

(** ** The field section *)

Lemma rfc_hrun p x fs x' :
  unfold_obs_fold p PFields = false -> consume_ws_lines p = false ->
  bare_cr p PFields = false -> nul_sp p PFields = false -> ws_colon p = false ->
  Fields p PFields None true x fs x' ->
  exists fsn, NgxHeaders.ngx_headers x = NgxHeaders.HDone fsn x' /\ map NgxReq.tp fsn = NgxHeaders.nview fs.
Proof.
  intros Hu Hc Hcr Hnu Hw HF.
  apply (xfields_rfc_iff p PFields x fs x' Hu Hc Hw) in HF.
  destruct (NgxHeaders.rfc_to_nginx_fields p NgxHeaders.ngx_fields_profile x fs x' Hcr Hnu eq_refl eq_refl eq_refl HF)
    as (fsn & HX & Hm).
  apply (NgxHeaders.ngx_headers_refines NgxHeaders.ngx_fields_profile x fsn x' eq_refl eq_refl eq_refl) in HX.
  exists fsn. split; [exact HX|exact Hm].
Qed.

(** ** nginx's handlers *)

Lemma field_values_cons nm n v fs :
  field_values nm ((n, v) :: fs) = if bytes_eqb (lower n) nm then v :: field_values nm fs else field_values nm fs.
Proof. unfold field_values. simpl. destruct (bytes_eqb (lower n) nm); reflexivity. Qed.

Lemma s_cl_b : s_content_length = s2b "content-length". Proof. vm_compute. reflexivity. Qed.
Lemma s_te_b : s_transfer_encoding = s2b "transfer-encoding". Proof. vm_compute. reflexivity. Qed.

Lemma uhandle_not_cl s n v s1 : bytes_eqb (lower n) (s2b "content-length") = false ->
  uhandle s (n, v) = Some s1 -> u_cl s1 = u_cl s /\ u_seen_cl s1 = u_seen_cl s.
Proof.
  intros Hn. unfold uhandle. cbn [fst snd]. rewrite Hn.
  destruct (bytes_eqb (lower n) (s2b "transfer-encoding")).
  - destruct (_ || _); [discriminate|]. destruct (ieq v _); [|discriminate]. intros H; injection H as <-. auto.
  - destruct (bytes_eqb (lower n) (s2b "connection")); intros H; injection H as <-; auto.
Qed.

Lemma uhandle_not_te s n v s1 : bytes_eqb (lower n) (s2b "transfer-encoding") = false ->
  uhandle s (n, v) = Some s1 -> u_te s1 = u_te s /\ u_seen_te s1 = u_seen_te s.
Proof.
  intros Hn. unfold uhandle. cbn [fst snd].
  destruct (bytes_eqb (lower n) (s2b "content-length")).
  - destruct (_ || _); [discriminate|]. destruct (NgxReq.atoof v); [|discriminate]. intros H; injection H as <-. auto.
  - rewrite Hn. destruct (bytes_eqb (lower n) (s2b "connection")); intros H; injection H as <-; auto.
Qed.

Lemma uhandle_cl fs : forall s s', uhandle_all s fs = Some s' ->
  (u_seen_cl s = true -> field_values s_content_length fs = [] /\ u_cl s' = u_cl s) /\
  (u_seen_cl s = false -> u_cl s = None ->
     (u_cl s' = None /\ field_values s_content_length fs = []) \/
     exists v k, u_cl s' = Some k /\ field_values s_content_length fs = [v] /\ NgxReq.atoof v = Some k).
Proof.
  induction fs as [|[n v] fs IH]; intros s s' H.
  - injection H as <-. split; intros; auto.
  - cbn [uhandle_all] in H. destruct (uhandle s (n, v)) as [s1|] eqn:E1; [|discriminate].
    rewrite field_values_cons, s_cl_b. rewrite <- s_cl_b.
    destruct (bytes_eqb (lower n) s_content_length) eqn:Ec.
    + rewrite s_cl_b in Ec. unfold uhandle in E1. cbn [fst snd] in E1. rewrite Ec in E1.
      destruct (u_seen_cl s || u_seen_te s) eqn:Eseen; [discriminate|].
      destruct (NgxReq.atoof v) as [k|] eqn:Ea; [|discriminate]. injection E1 as <-.
      destruct (IH _ _ H) as [IH1 _]. destruct (IH1 eq_refl) as [Hf Hk]. cbn [u_cl] in Hk.
      apply orb_false_iff in Eseen as [Es1 _].
      split; [intros Hs; congruence|]. intros _ _. right. exists v, k. rewrite Hf. auto.
    + rewrite s_cl_b in Ec. destruct (uhandle_not_cl _ _ _ _ Ec E1) as [Ecl Esc].
      destruct (IH _ _ H) as [IH1 IH2]. split.
      * intros Hs. rewrite <- Esc in Hs. destruct (IH1 Hs) as [Hf Hk]. rewrite Hk, Ecl. auto.
      * intros Hs Hn0. rewrite <- Esc in Hs. rewrite <- Ecl in Hn0. exact (IH2 Hs Hn0).
Qed.

Lemma uhandle_te fs : forall s s', uhandle_all s fs = Some s' ->
  (u_seen_te s = true -> field_values s_transfer_encoding fs = [] /\ u_te s' = u_te s) /\
  (u_seen_te s = false -> u_te s = false ->
     (u_te s' = false /\ field_values s_transfer_encoding fs = []) \/
     (u_te s' = true /\ exists v, field_values s_transfer_encoding fs = [v] /\ ieq v (s2b "chunked") = true)).
Proof.
  induction fs as [|[n v] fs IH]; intros s s' H.
  - injection H as <-. split; intros; auto.
  - cbn [uhandle_all] in H. destruct (uhandle s (n, v)) as [s1|] eqn:E1; [|discriminate].
    rewrite field_values_cons.
    destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:Ec.
    + rewrite s_te_b in Ec. unfold uhandle in E1. cbn [fst snd] in E1.
      replace (bytes_eqb (lower n) (s2b "content-length")) with false in E1 by
        (apply bytes_eqb_eq in Ec; rewrite Ec; vm_compute; reflexivity).
      rewrite Ec in E1.
      destruct (u_seen_te s || u_seen_cl s) eqn:Eseen; [discriminate|].
      destruct (ieq v (s2b "chunked")) eqn:Ei; [|discriminate]. injection E1 as <-.
      destruct (IH _ _ H) as [IH1 _]. destruct (IH1 eq_refl) as [Hf Hk]. cbn [u_te] in Hk.
      apply orb_false_iff in Eseen as [Es1 _].
      split; [intros Hs; congruence|]. intros _ _. right. split; [exact Hk|]. exists v. rewrite Hf. auto.
    + rewrite s_te_b in Ec. destruct (uhandle_not_te _ _ _ _ Ec E1) as [Ete Est].
      destruct (IH _ _ H) as [IH1 IH2]. split.
      * intros Hs. rewrite <- Est in Hs. destruct (IH1 Hs) as [Hf Hk]. rewrite Hk, Ete. auto.
      * intros Hs Hn0. rewrite <- Est in Hs. rewrite <- Ete in Hn0. exact (IH2 Hs Hn0).
Qed.

(** ** "chunked" in any case is a one-element list ending in chunked *)

Lemma tchar_lower b : is_tchar (lower_byte b) = is_tchar b.
Proof. destruct b; reflexivity. Qed.
Lemma tchar_nsp b : is_tchar b = true -> is_sp_htab b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma tchar_nsep b : is_tchar b = true -> byte_eqb b COMMA = false /\ byte_eqb b x22 = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | split; reflexivity]. Qed.

Lemma ltrim_nsp u : Forall (fun b => is_sp_htab b = false) u -> ltrim u = u.
Proof. destruct 1 as [|b u Hb _]; [reflexivity|]. cbn [ltrim]. rewrite Hb. reflexivity. Qed.

Lemma split_nsep u : Forall (fun b => is_tchar b = true) u -> split_list_aux false false u = [u].
Proof.
  induction 1 as [|b u Hb _ IH]; [reflexivity|]. cbn [split_list_aux].
  destruct (tchar_nsep b Hb) as [-> ->]. rewrite IH. reflexivity.
Qed.

Lemma chunked_elems v : ieq v (s2b "chunked") = true ->
  list_elems [trim v] = [v] /\ coding_name v = s_chunked.
Proof.
  intros H. unfold ieq, NgxReq.ieq in H. apply bytes_eqb_eq in H.
  assert (Ht : Forall (fun b => is_tchar b = true) v).
  { assert (Hl : Forall (fun b => is_tchar b = true) (lower v)) by (rewrite H; repeat constructor).
    unfold lower in Hl. apply Forall_map in Hl. eapply Forall_impl; [|exact Hl].
    intros b Hb. rewrite <- tchar_lower. exact Hb. }
  assert (Hs : Forall (fun b => is_sp_htab b = false) v) by (eapply Forall_impl; [|exact Ht]; exact tchar_nsp).
  assert (Etr : trim v = v).
  { unfold trim, rtrim. rewrite (ltrim_nsp v Hs), (ltrim_nsp (rev v)) by (apply Forall_rev; exact Hs).
    apply rev_involutive. }
  assert (Hne : v <> []) by (intros ->; discriminate H).
  rewrite Etr. split.
  - unfold list_elems. cbn [flat_map]. rewrite app_nil_r. unfold split_list. rewrite (split_nsep v Ht).
    cbn [map filter]. rewrite Etr. destruct v; [congruence|reflexivity].
  - unfold coding_name. rewrite <- (app_nil_r v) at 1. rewrite (span_app is_tchar v [] Ht I). cbn [fst].
    rewrite H. reflexivity.
Qed.

(** ** Framing agreement *)

Lemma s_head_eq : s_HEAD_n = s_HEAD. Proof. vm_compute. reflexivity. Qed.

Theorem ngx_resp_agree rp lim eof m x ver code fs b r c resp r' c' :
  NgxReq.ngx_agree_profile (rp_base rp) -> bytes_eqb m s_CONNECT = false ->
  ngx_resp lim eof m x = NRAccept ver code fs b r c -> ver <> (0, 9) ->
  Resp rp eof m x resp r' c' -> 200 <= rsp_status resp ->
  rsp_status resp = code /\ rsp_body resp = b /\ r' = r.
Proof.
  intros (Hu & Hcw & Hcr & Hnu & Hw & Hlt & Hcc & Hct) Hcn H H09 HR Hst.
  inversion HR as [x0 maj' minor st rs fsR x1R body trR x' c0 c1 Hh Hmaj Hb Hc]; subst. cbn [rsp_status rsp_body] in *.
  inversion Hh as [x0 cl x1' ver0 st0 rs0 fs0' x0' Epl Hsl HF]; subst.
  unfold ngx_resp in H. cbn [ngx_resp_go] in H.
  destruct (srun SStart x) as [maj mi code0 x1| |] eqn:Es;
    [| destruct eof; [injection H as E0 _ _ _ _ _; congruence|discriminate]
     | destruct eof; [injection H as E0 _ _ _ _ _; congruence|discriminate]].
  destruct (srun_line _ _ _ _ _ Es) as (line & e & -> & Hline & He).
  destruct (HapReq.pline_any _ _ _ _ _ Hline He _ _ Epl) as [-> ->].
  destruct (ngx_sl_agree rp line e x1 maj mi code0 x1 _ _ _ Hline He Hsl Es) as (Ev & <- & _).
  injection Ev as <- <-.
  replace (st =? 103) with false in H by (symmetry; apply Nat.eqb_neq; lia). cbn [andb] in H.
  destruct (urun (UH NgxHeaders.HStart) x1) as [fsu x2| |] eqn:Eu; try discriminate.
  destruct (rfc_hrun _ _ _ _ Hu Hcw Hcr Hnu Hw HF) as (fsn & Eh & Hview).
  destruct (urun_hrun _ _ _ _ _ _ Eh Eu) as [<- Hn]. subst fsn.
  destruct (uhandle_all uix0 fsu) as [s|] eqn:Ehs; [|discriminate]. cbv zeta in H.
  replace (st =? 101) with false in H by (symmetry; apply Nat.eqb_neq; lia).
  pose proof (NgxReq.fv_agree NgxReq.s_te fsR _ eq_refl Hview) as Vte.
  rewrite NgxReq.fv_nview in Vte by reflexivity. rewrite <- NgxReq.s_te_eq in Vte.
  pose proof (NgxReq.fv_agree NgxReq.s_cl fsR _ eq_refl Hview) as Vcl.
  rewrite NgxReq.fv_nview in Vcl by reflexivity. rewrite <- NgxReq.s_cl_eq in Vcl.
  assert (Htun : tunnel m st = false).
  { unfold tunnel. rewrite Hcn. replace (st =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  assert (Hnb : no_body m st = (st =? 204) || (st =? 304) || bytes_eqb m s_HEAD_n).
  { unfold no_body. rewrite s_head_eq.
    replace ((100 <=? st) && (st <? 200)) with false by
      (replace (st <? 200) with false by (symmetry; apply Nat.ltb_ge; exact Hst); rewrite andb_false_r; reflexivity).
    destruct (bytes_eqb m s_HEAD), (st =? 204), (st =? 304); reflexivity. }
  destruct (proj2 (uhandle_te fsu uix0 s Ehs) eq_refl eq_refl) as [[Ets Fte]|[Ets (v & Fte & Ech)]];
    rewrite Fte in Vte; cbn [map] in Vte.
  - (* no Transfer-Encoding *)
    destruct (proj2 (uhandle_cl fsu uix0 s Ehs) eq_refl eq_refl) as [[Ecl Fcl]|(v & k & Ecl & Fcl & Ea)];
      rewrite Fcl in Vcl; cbn [map] in Vcl.
    + inversion Hb as [? Ht1 | ? Ht1 Hnb1 | ? Ht1 Hnb1 Htc Heof | ? Ht1 Hnb1 Hte1 Hcl1 Heof | ? body1 tr1 x1'' f1 Ht1 Hnb1 Hor Hbody]; subst.
      * congruence.
      * rewrite Hnb in Hnb1. rewrite Hnb1 in H. injection H as <- <- <- <- <- _. auto.
      * destruct Htc as (Hte & _). congruence.
      * rewrite Hnb in Hnb1. rewrite Hnb1, Ets, Ecl in H. injection H as <- <- <- <- <- _. auto.
      * exfalso. destruct Hor; contradiction.
    + destruct (NgxReq.atoof_spec v k Ea) as (Hne & Hdg & Hk).
      inversion Hb as [? Ht1 | ? Ht1 Hnb1 | ? Ht1 Hnb1 Htc Heof | ? Ht1 Hnb1 Hte1 Hcl1 Heof | ? body1 tr1 x1'' f1 Ht1 Hnb1 Hor Hbody]; subst.
      * congruence.
      * rewrite Hnb in Hnb1. rewrite Hnb1 in H. injection H as <- <- <- <- <- _. auto.
      * destruct Htc as (Hte & _). congruence.
      * rewrite Vcl in Hcl1. discriminate.
      * rewrite Hnb in Hnb1. rewrite Hnb1, Ets, Ecl in H.
        destruct (N.to_nat k <=? length x2) eqn:Elen; [|destruct eof; discriminate].
        injection H as <- <- <- <- <- _.
        inversion Hbody as [? ? ? ? Hte2 | ? n' ? ? Hte2 Hcl2 Hall Hdec _ Ex Hlen | ? Hte2 Hcl2]; subst.
        -- congruence.
        -- rewrite Vcl, (NgxReq.cl_elems_digits v Hne Hdg) in Hdec.
           inversion Hdec as [|? ? He1 _]; subst.
           rewrite Hk, He1. rewrite HapChunked.firstn_app_len, HapChunked.skipn_app_len. auto.
        -- rewrite Vcl in Hcl2. discriminate.
  - (* Transfer-Encoding: chunked *)
    destruct (chunked_elems v Ech) as [Hel Hcn'].
    inversion Hb as [? Ht1 | ? Ht1 Hnb1 | ? Ht1 Hnb1 Htc Heof | ? Ht1 Hnb1 Hte1 Hcl1 Heof | ? body1 tr1 x1'' f1 Ht1 Hnb1 Hor Hbody]; subst.
    + congruence.
    + rewrite Hnb in Hnb1. rewrite Hnb1 in H. injection H as <- <- <- <- <- _. auto.
    + exfalso. destruct Htc as (_ & _ & _ & Hlast & _). apply Hlast. rewrite Vte, Hel. exact Hcn'.
    + rewrite Vte in Hte1. discriminate.
    + rewrite Hnb in Hnb1. rewrite Hnb1, Ets in H.
      destruct (NgxChunked.ngx_chunked lim x2) as [b1 r1| |] eqn:Ech2; try (destruct eof; discriminate); try discriminate.
      injection H as <- <- <- <- <- _.
      inversion Hbody as [? ? ? ? Hte2 _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte2 | ? Hte2 _]; subst.
      * destruct (NgxChunked.nginx_rfc_agree lim _ _ _ _ _ _ _ Ech2 Hch Hlt Hcc Hct) as [-> ->]. auto.
      * rewrite Vte in Hte2. discriminate.
      * rewrite Vte in Hte2. discriminate.
Qed.

(** ** Where the hypotheses bite: the HTTP/0.9 fallback

    An HTAB between the version and the code: RFC 9112 §4 lets a client
    split the status line on whitespace, and such a client reads a 200
    with no content.  [ngx_http_parse_status_line] wants SP there, so
    nginx falls back to HTTP/0.9 and, once the upstream closes, forwards
    the whole response, status line included, as the content of a 200. *)
Definition w_09_tab : bytes :=
  resp_of [String.append "HTTP/1.1" (String.String (Ascii.ascii_of_nat 9) "200 OK"); "Content-Length: 0"] "".

Theorem ngx_resp_dev_09_tab :
  view (ngx_resp lim0 true get w_09_tab) = Some (200, [], w_09_tab, [], true) /\
  (exists r rest c, spec_resp rlenient true get w_09_tab = RAccept r rest c) /\
  forall rp r rest c, Resp rp true get w_09_tab r rest c -> rsp_status r = 200 /\ rsp_body r = [].
Proof.
  split; [vm_compute; reflexivity|]. split; [do 3 eexists; vm_compute; reflexivity|].
  intros rp r rest c HR. apply (Resp_mono rp rlenient (rprofile_le_lenient rp)) in HR.
  destruct (spec_resp_complete rlenient _ _ _ _ _ _ HR) as (r' & c' & E & Hs).
  vm_compute in E. injection E as <- <- _. destruct Hs as (_ & Hst & _ & _ & Hb & _).
  cbn in Hst, Hb. split; congruence.
Qed.
