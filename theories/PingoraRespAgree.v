(** * Pingora 0.9.1 reading an upstream response: framing agreement

    [pg_resp_agree]: when Pingora ([PingoraResp.pg_resp]) accepts a final
    response, the request was not CONNECT, and a client with any response
    profile reads a final response (status 200 or more) from the same
    bytes, both read the same status, the same field section, the same
    content, and stop at the same byte, provided Pingora's test for a
    chunked response agrees with the RFC's ([te_consistent]).

    The proviso is exactly where the deviations S1 and S2
    ([pg_resp_dev_te_comma], [pg_resp_dev_te_param]) live: Pingora looks
    only at the text after the last comma of the last Transfer-Encoding
    line, the RFC at the name of the last list element (empty elements
    ignored, parameters cut off).  [te_consistent_examples] checks the
    usual forms; [pg_resp_te_comma_inconsistent] and
    [pg_resp_te_param_inconsistent] are S1 and S2.  The other conditions are the other
    deviations: CONNECT (S4) and 101 (S3) are excluded by the hypotheses;
    S5 (an empty line before the status line) has no RFC reading at all;
    S6 is about reuse, which the theorem does not speak about.

    The model leaves out two httparse switches that Pingora turns on for
    responses (spaces after a field name, obs-fold): with them Pingora
    accepts more, and the theorem does not cover those inputs.

    The proof:
    - [hp_resp_ok]: what [hp_resp] accepts is empty lines, then
      "HTTP/1.0" or "HTTP/1.1", SP, three digits, then the line end or SP
      and reason bytes, then a field section that is an [XFields] of the
      HAProxy relation (the same machine as on the request side);
    - [pg_sl_agree]: on such a line every [StatusLine] reads the same
      code; and a leading empty line leaves the RFC an empty status line,
      which no profile reads;
    - [HapReq.hap_det]: the field sections agree;
    - the content, case by case, with [pg_chunked_agree] for chunked. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation Exec Mono Complete Response
  HapReqLine HapHeaders HapReq PingoraChunked PingoraReq PingoraResp.
From FvHttp Require NgxRespAgree.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** What the status line reader accepts *)

Lemma hp_sp_ok x y : hp_sp x = HOk tt y -> x = SP :: y.
Proof.
  destruct x as [|b x]; cbn; intros H; [discriminate|].
  destruct (byte_eqb b SP) eqn:E; [|discriminate]. apply beq_t in E. subst. injection H as <-. reflexivity.
Qed.

Lemma hp_code_ok x k y : hp_code x = HOk k y ->
  exists a b c, x = a :: b :: c :: y /\ is_dig_b a = true /\ is_dig_b b = true /\ is_dig_b c = true /\
    k = (bnat a - 48) * 100 + (bnat b - 48) * 10 + (bnat c - 48).
Proof.
  destruct x as [|a [|b [|c y']]]; cbn [hp_code]; intros H.
  - destruct (forallb is_dig_b []); discriminate.
  - destruct (forallb is_dig_b [a]); discriminate.
  - destruct (forallb is_dig_b [a; b]); discriminate.
  - destruct (is_dig_b a) eqn:Ea, (is_dig_b b) eqn:Eb, (is_dig_b c) eqn:Ec; cbn [andb] in H; try discriminate.
    injection H as <- <-. exists a, b, c. auto 6.
Qed.

Lemma reason_nocrlf r : reason_b r = true -> nocrlf r = true.
Proof. destruct r; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma hp_reason_ok : forall x y, hp_reason x = HOk tt y ->
  exists r e, x = r ++ e ++ y /\ all reason_b r /\ eol_ok e.
Proof.
  induction x as [|b x IH]; intros y H; [discriminate|]. cbn [hp_reason] in H.
  destruct (byte_eqb b CR) eqn:Ecr.
  - apply beq_t in Ecr. subst b. destruct x as [|c y']; [discriminate|].
    destruct (byte_eqb c LF) eqn:El; [|discriminate]. apply beq_t in El. subst c. injection H as <-.
    exists [], [CR; LF]. split; [reflexivity|split; [constructor|exact eol_crlf]].
  - destruct (byte_eqb b LF) eqn:El.
    + apply beq_t in El. subst b. injection H as <-. exists [], [LF].
      split; [reflexivity|split; [constructor|exact eol_lf]].
    + destruct (reason_b b) eqn:Er; [|discriminate].
      destruct (IH y H) as (r & e & -> & Hr & He). exists (b :: r), e.
      split; [reflexivity|split; [constructor; assumption|exact He]].
Qed.

Lemma hp_after_code_ok x y : hp_after_code x = HOk tt y ->
  exists t e, x = t ++ e ++ y /\ eol_ok e /\ (t = [] \/ exists r, t = SP :: r /\ all reason_b r).
Proof.
  destruct x as [|b x]; cbn [hp_after_code]; intros H; [discriminate|].
  destruct (byte_eqb b SP) eqn:Es.
  - apply beq_t in Es. subst b. destruct (hp_reason_ok _ _ H) as (r & e & -> & Hr & He).
    exists (SP :: r), e. split; [reflexivity|split; [exact He|right; eauto]].
  - destruct (byte_eqb b CR) eqn:Ecr.
    + apply beq_t in Ecr. subst b. destruct x as [|c y']; [discriminate|].
      destruct (byte_eqb c LF) eqn:El; [|discriminate]. apply beq_t in El. subst c. injection H as <-.
      exists [], [CR; LF]. split; [reflexivity|split; [exact eol_crlf|left; reflexivity]].
    + destruct (byte_eqb b LF) eqn:El; [|discriminate]. apply beq_t in El. subst b. injection H as <-.
      exists [], [LF]. split; [reflexivity|split; [exact eol_lf|left; reflexivity]].
Qed.

Definition PgSL (line : bytes) (v : bytes) (code : nat) : Prop :=
  exists a b c t, line = v ++ SP :: [a; b; c] ++ t /\
    is_dig_b a = true /\ is_dig_b b = true /\ is_dig_b c = true /\
    code = (bnat a - 48) * 100 + (bnat b - 48) * 10 + (bnat c - 48) /\
    (t = [] \/ exists r, t = SP :: r /\ all reason_b r).

Lemma dig_nocrlf a : is_dig_b a = true -> nocrlf a = true.
Proof. destruct a; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma ver_nocrlf v : v = http10 \/ v = http11 -> all nocrlf v.
Proof. intros [-> | ->]; repeat constructor. Qed.

Lemma pgsl_nocrlf line v code : (v = http10 \/ v = http11) -> PgSL line v code -> all nocrlf line.
Proof.
  intros Hv (a & b & c & t & -> & Ha & Hb & Hc & _ & Ht). apply all_app. split; [exact (ver_nocrlf v Hv)|].
  constructor; [reflexivity|]. constructor; [exact (dig_nocrlf a Ha)|].
  constructor; [exact (dig_nocrlf b Hb)|]. constructor; [exact (dig_nocrlf c Hc)|].
  destruct Ht as [-> | (r & -> & Hr)]; [constructor|]. constructor; [reflexivity|].
  exact (all_impl _ _ _ reason_nocrlf Hr).
Qed.

Lemma hp_resp_ok x v code fs y : hp_resp x = HOk (v, code, fs) y ->
  exists lead line e x4, x = lead ++ line ++ e ++ x4 /\ Lead lead /\ (v = http10 \/ v = http11) /\
    PgSL line v code /\ eol_ok e /\ XFields rfc_hdev hap_profile PFields x4 fs y.
Proof.
  unfold hp_resp, hbind. intros H.
  destruct (hp_skip x) as [[] x0| |] eqn:E0; try discriminate.
  destruct (hp_version x0) as [v0 x1| |] eqn:E1; try discriminate.
  destruct (hp_sp x1) as [[] x2| |] eqn:E2; try discriminate.
  destruct (hp_code x2) as [k x3| |] eqn:E3; try discriminate.
  destruct (hp_after_code x3) as [[] x4| |] eqn:E4; try discriminate.
  destruct (hp_headers x4) as [fs0 x5| |] eqn:E5; try discriminate.
  injection H as <- <- <- <-.
  destruct (hp_skip_ok (S (length x)) x x0 (Nat.lt_succ_diag_r _) E0) as (lead & -> & Hld).
  destruct (hp_version_ok _ _ _ E1) as (-> & Hv).
  apply hp_sp_ok in E2. subst x1.
  destruct (hp_code_ok _ _ _ E3) as (a & b & c & -> & Ha & Hb & Hc & ->).
  destruct (hp_after_code_ok _ _ E4) as (t & e & -> & He & Ht).
  destruct (hp_hdrs_ok _ _ _ _ _ _ E5) as (fs' & Efs & HX). simpl in Efs. subst fs0.
  exists lead, (v0 ++ SP :: [a; b; c] ++ t), e, x4.
  split; [rewrite <- !app_assoc; reflexivity|].
  split; [exact Hld|split; [exact Hv|split; [|split; [exact He|exact HX]]]].
  exists a, b, c, t. auto 7.
Qed.

(** ** The status line in RFC terms *)

Lemma app_len_inj (u u' w w' : bytes) : length u = length u' -> u ++ w = u' ++ w' -> u = u' /\ w = w'.
Proof.
  revert u'. induction u as [|a u IH]; intros [|a' u'] Hl E; cbn in *; try lia; [auto|].
  injection E as -> E. destruct (IH u' ltac:(lia) E) as [-> ->]. auto.
Qed.

Lemma dig_digit a : is_dig_b a = true -> NgxResp.digit a = true.
Proof. destruct a; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma dv_dig a : is_dig_b a = true -> NgxResp.dv a = bnat a - 48.
Proof. destruct a; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma pg_sl_agree rp line v code ver st rs : (v = http10 \/ v = http11) ->
  PgSL line v code -> StatusLine rp line ver st rs -> st = code.
Proof.
  intros Hv (a & b & c & t & -> & Ha & Hb & Hc & -> & _) Hs.
  assert (Hl : length v = 8) by (destruct Hv as [-> | ->]; reflexivity).
  inversion Hs as [v' s r Hv' Hst Hr E | w0 v' w1 s rest _ H0 H1 Hv' Hst Hrs Hr E]; subst.
  - destruct (app_len_inj v' v _ _ ltac:(rewrite (version_len _ Hv'), Hl; reflexivity) E) as [-> E2].
    injection E2 as E2.
    destruct (app_len_inj s [a; b; c] _ _ ltac:(rewrite (status_len _ Hst); reflexivity) E2) as [-> _].
    rewrite NgxRespAgree.dec3, !dv_dig by assumption. lia.
  - destruct w0 as [|z w0'].
    2:{ exfalso. pose proof (star_charclass lenient_ws _ eq_refl H0) as Hz. inversion Hz as [|? ? Hz0 _]; subst.
        destruct Hv as [-> | ->]; cbn in E; injection E as Ez _; subst z; discriminate Hz0. }
    cbn [app] in E.
    destruct (app_len_inj v' v _ _ ltac:(rewrite (version_len _ Hv'), Hl; reflexivity) E) as [-> E2].
    destruct (plus_charclass lenient_ws _ eq_refl H1) as [Hw0 Hw].
    destruct w1 as [|z w1']; [congruence|]. inversion Hw as [|? ? Hz Hw']; subst.
    cbn [app] in E2. injection E2 as -> E2.
    destruct w1' as [|z' w1''].
    + cbn [app] in E2.
      destruct (app_len_inj s [a; b; c] _ _ ltac:(rewrite (status_len _ Hst); reflexivity) E2) as [-> _].
      rewrite NgxRespAgree.dec3, !dv_dig by assumption. lia.
    + inversion Hw' as [|? ? Hz' _]; subst. cbn [app] in E2. injection E2 as -> _.
      exfalso. apply dig_digit in Ha. rewrite (NgxRespAgree.lws_not_sp_digit _ Hz') in Ha. discriminate.
Qed.

Lemma sl_nil rp ver st rs : StatusLine rp [] ver st rs -> False.
Proof.
  intros Hs. remember (@nil byte) as l eqn:El.
  destruct Hs as [v s r Hv _ _ | w0 v w1 s rest _ _ _ Hv _ _ _];
    apply (f_equal (@length _)) in El; rewrite !length_app, (version_len _ Hv) in El; cbn in El; lia.
Qed.

(** ** Framing agreement *)

Ltac contra :=
  match goal with
  | Htc : TeClose _ _ _, Hl : last _ _ = s_chunked |- _ =>
      let Hlast := fresh in destruct Htc as (_ & _ & _ & Hlast & _); exact (Hlast Hl)
  | Htc : TeClose _ _ _, Ete : _ = [] |- _ =>
      let Hte := fresh in destruct Htc as (Hte & _); exact (Hte Ete)
  | Hne : ?l <> [], H : ?l = [] |- _ => exact (Hne H)
  | Hne : ?l <> [], H : ?l' = [] |- _ => exact (Hne H)
  | Hor : ?a <> [] \/ ?b <> [], Ha : ?a = [], Hb : ?b = [] |- _ =>
      let Ho := fresh in destruct Hor as [Ho|Ho]; [exact (Ho Ha)|exact (Ho Hb)]
  | Hor : _ <> [] \/ _ <> [], Ha : _ = [], Hb : _ = [] |- _ =>
      let Ho := fresh in destruct Hor as [Ho|Ho]; [exact (Ho Ha)|exact (Ho Hb)]
  | Hne : ~ (?l = []), H : ?l = [] |- _ => exact (Hne H)
  end.

(** Pingora's chunked test agrees with the RFC's on this
    Transfer-Encoding value list. *)
Definition te_consistent (tes : list bytes) : Prop :=
  tes <> [] -> te_chunked tes = bytes_eqb (last (map coding_name (list_elems tes)) []) s_chunked.

Lemma te_chunked_nil : te_chunked [] = false. Proof. reflexivity. Qed.

Theorem pg_resp_agree rp eof upg m x code fs b r k resp r' c' :
  bytes_eqb m s_CONNECT = false ->
  pg_resp eof upg m x = PRAccept code fs b r k ->
  Resp rp eof m x resp r' c' -> 200 <= rsp_status resp ->
  te_consistent (field_values s_transfer_encoding (rsp_fields resp)) ->
  rsp_status resp = code /\ rsp_fields resp = fs /\ rsp_body resp = b /\ r' = r.
Proof.
  intros Hcn H HR Hst Hcons.
  inversion HR as [x0 maj minor st rs fsR x1R body trR x' c0 c1 Hh Hmaj Hb Hc]; subst. cbn [rsp_status rsp_body rsp_fields] in *.
  inversion Hh as [x0 cl x1' ver st0 rs0 fs0' x0' Epl Hsl HF]; subst.
  unfold pg_resp in H. cbn [pg_resp_go] in H.
  destruct (hp_resp x) as [[[v code0] fs0] x2| |] eqn:Ehp;
    [| destruct eof; discriminate | discriminate].
  destruct (hp_resp_ok _ _ _ _ _ Ehp) as (lead & line & e & x4 & -> & Hld & Hv & Hsl' & He & HX).
  (* no leading empty line: the RFC would read it as the status line *)
  destruct Hld as [|e0 lead' He0 _].
  2:{ exfalso. rewrite <- app_assoc in Epl.
      destruct (pline_any (rp_base rp) PStart [] e0 (lead' ++ line ++ e ++ x4) (Forall_nil _) He0 _ _ Epl) as [-> _].
      exact (sl_nil _ _ _ _ Hsl). }
  cbn [app] in Epl.
  destruct (pline_any _ _ _ _ _ (pgsl_nocrlf _ _ _ Hv Hsl') He _ _ Epl) as [-> ->].
  pose proof (pg_sl_agree _ _ _ _ _ _ _ Hv Hsl' Hsl) as ->.
  destruct (hap_det (rp_base rp) false x4 fs0 x2 HX None true _ _ HF) as (o & Ho & -> & ->).
  injection Ho as <-. cbn [app] in *.
  replace (code0 <? 100) with false in H by (symmetry; apply Nat.ltb_ge; lia).
  set (tes := field_values s_transfer_encoding fs0) in *.
  set (cls := field_values s_content_length fs0) in *.
  assert (Htun : tunnel m code0 = false).
  { unfold tunnel. rewrite Hcn. replace (code0 =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  assert (Hnb : no_body m code0 = (code0 =? 204) || (code0 =? 304) || bytes_eqb m s_HEAD_).
  { unfold no_body, s_HEAD_.
    replace ((100 <=? code0) && (code0 <? 200)) with false by
      (replace (code0 <? 200) with false by (symmetry; apply Nat.ltb_ge; exact Hst); rewrite andb_false_r; reflexivity).
    destruct (bytes_eqb m s_HEAD), (code0 =? 204), (code0 =? 304); reflexivity. }
  destruct (if negb (is_nil_list tes) then CLNone else cl_parse cls) as [| |n] eqn:Eclr; [| discriminate |].
  all: replace ((code0 =? 101) && upg) with false in H by
         (replace (code0 =? 101) with false by (symmetry; apply Nat.eqb_neq; lia); reflexivity).
  all: replace ((100 <=? code0) && (code0 <? 200) && negb (code0 =? 101)) with false in H by
         (replace (code0 <? 200) with false by (symmetry; apply Nat.ltb_ge; exact Hst);
          rewrite andb_false_r; reflexivity).
  all: destruct ((code0 =? 204) || (code0 =? 304) || bytes_eqb m s_HEAD_) eqn:Enb.
  (* no content *)
  1,3: injection H as <- <- <- <- _;
       inversion Hb as [? Ht1 | ? Ht1 Hnb1 | ? Ht1 Hnb1 | ? Ht1 Hnb1 | ? ? ? ? ? Ht1 Hnb1];
       subst; try congruence; auto.
  - (* clr = CLNone: Transfer-Encoding, or neither field *)
    destruct (te_chunked tes) eqn:Etc.
    + destruct (pg_chunked x2) as [b0 r0| |] eqn:Ech; try (destruct eof; discriminate); try discriminate.
      injection H as <- <- <- <- _.
      assert (Hne : tes <> []) by (intros E; rewrite E in Etc; discriminate).
      pose proof (Hcons Hne) as Hl. fold tes in Hl. rewrite Etc in Hl. symmetry in Hl. apply bytes_eqb_eq in Hl.
      inversion Hb; subst; try congruence; try solve [exfalso; contra].
      match goal with Hbody : Body _ _ _ _ _ _ _ _ |- _ => inversion Hbody; subst end;
        try solve [exfalso; contra].
      match goal with Hch : Chunked _ _ _ _ _ |- _ =>
        destruct (pg_chunked_agree _ _ _ _ _ _ _ Ech Hch) as [-> ->] end. auto.
    + destruct (negb (is_nil_list tes)) eqn:Ete.
      * (* Transfer-Encoding without chunked last: until the connection closes *)
        destruct eof; [|discriminate]. injection H as <- <- <- <- _.
        assert (Hne : tes <> []) by (destruct tes; [discriminate|discriminate]).
        pose proof (Hcons Hne) as Hl. fold tes in Hl. rewrite Etc in Hl. symmetry in Hl.
        inversion Hb; subst; try congruence; try solve [exfalso; contra]; [auto|].
        match goal with Hbody : Body _ _ _ _ _ _ _ _ |- _ => inversion Hbody; subst end;
          try solve [exfalso; contra].
        exfalso. match goal with Hlast : last _ _ = s_chunked |- _ => fold tes in Hlast; rewrite Hlast in Hl end.
        discriminate.
      * (* neither field *)
        apply negb_false_iff in Ete. apply Sound.is_nil_list_true in Ete.
        apply cl_parse_none in Eclr.
        destruct eof; [|discriminate]. injection H as <- <- <- <- _.
        inversion Hb; subst; try congruence; try solve [exfalso; contra]; auto.
  - (* clr = CLOk n: Content-Length, no Transfer-Encoding *)
    destruct (negb (is_nil_list tes)) eqn:Ete; [discriminate|].
    apply negb_false_iff in Ete. apply Sound.is_nil_list_true in Ete.
    replace (te_chunked tes) with false in H by (rewrite Ete; reflexivity).
    destruct (length x2 <? N.to_nat n) eqn:L; [destruct eof; discriminate|].
    injection H as <- <- <- <- _.
    destruct (cl_parse_ok _ _ Eclr) as (Hne & Hf).
    inversion Hb; subst; try congruence; try solve [exfalso; contra].
    match goal with Hbody : Body _ _ _ _ _ _ _ _ |- _ => inversion Hbody; subst end;
      try solve [exfalso; contra].
    match goal with Hv0 : Forall (fun e => decimal_value e = length ?body2) (cl_elems _),
                    Hc0 : cl_elems _ <> [] |- _ =>
      assert (Hlen' : length body2 = N.to_nat n);
      [ unfold cls in Hf; destruct (cl_elems (field_values s_content_length fs0)) as [|e1 es];
        [exfalso; exact (Hc0 eq_refl)|];
        inversion Hv0 as [|? ? Hv1 _]; inversion Hf as [|? ? Hf1 _]; subst; congruence | ]
    end.
    rewrite <- Hlen', firstn_app, skipn_app, Nat.sub_diag, firstn_all, skipn_all. cbn. rewrite app_nil_r. auto.
Qed.

(** ** The proviso is needed: S1 and S2 *)

Theorem pg_resp_te_comma_inconsistent :
  ~ te_consistent [(s2b "chunked,")].
Proof. intros H. specialize (H ltac:(discriminate)). vm_compute in H. discriminate H. Qed.

Theorem pg_resp_te_param_inconsistent :
  ~ te_consistent [(s2b "chunked;a=b")].
Proof. intros H. specialize (H ltac:(discriminate)). vm_compute in H. discriminate H. Qed.

Example te_consistent_examples :
  te_consistent [(s2b "chunked")] /\
  te_consistent [(s2b "gzip, chunked")] /\
  te_consistent [(s2b "gzip"); (s2b "chunked")] /\
  te_consistent [(s2b "chunked, gzip")].
Proof. repeat split; intros _; vm_compute; reflexivity. Qed.
