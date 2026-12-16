(** * HTTP/2 and HTTP/3 clients through HAProxy or Envoy: the pair theorems

    [NgxH2Pair] joined the downgrade theorems with the HTTP/1.1 pair
    theorems for nginx as the HTTP/2 / HTTP/3 front end, and left
    HAProxy's and Envoy's own HTTP/2 / HTTP/3 receivers unmodelled.
    [HapH2] and [EnvoyH2] model them; this file does for them what
    [NgxH2Pair] did for nginx.

    Neither has a separate HTTP/2-to-HTTP/1.1 translator either:

    - HAProxy turns the stream into an HTX message ([h2_make_htx_request],
      [h3_req_headers_to_htx]) and [mux_h1] writes it on the server side,
      whatever the client spoke: the start line through
      [h1_format_htx_reqline], the header blocks in order, Content-Length
      or chunked framing.  That writer is [Pair.hap_fwd_req]; with the
      blocks of [HapH2.hap_h2] / [HapH2.hap_h3] it is the downgrade.
      mux_h2 refuses a DATA frame that takes the received length past a
      Content-Length before it passes it on, and a stream that ends short
      ([h2c_frt_handle_data]); mux_quic does the same through
      [h3_check_body_size].  So the content is the DATA concatenation, of
      the declared length when one was declared -- and [hap_fwd_req]
      writes the length of the content anyway.
    - Envoy turns the stream into a header map and [RequestEncoderImpl]
      writes it, whatever the client spoke: [EnvoyPair.env_fwd], with Host
      the [:authority], the target the [:path], and the "content to come"
      flag ([te_in] of [env_fwd]) set when the HEADERS frame did not end
      the stream -- which is how [encodeHeaders] decides chunked framing
      for a request without Content-Length.  nghttp2
      ([nghttp2_http_on_data_chunk], [nghttp2_http_on_remote_end_stream])
      and Envoy's HTTP/3 stream ([updateReceivedContentBytes]) reset a
      stream whose DATA does not add up to its Content-Length.

    The axis new compared with HTTP/1.1 is again the whitespace around
    field values: HAProxy trims every value but the merged cookie
    ([HapH2.hap_cookie_untrimmed]), Envoy trims none
    ([EnvoyH2.env_dev_edge_ws]).  [NgxH2Pair.qw_ok_ws] already holds such
    writes, with back ends faithful on it: nginx, HAProxy, every RFC 9112
    profile (targets in [request-target]), every Tomcat back end.

    Results:

    - [hap_v2_front_ws]: every HTTP/1.1 write HAProxy makes for a request
      it accepted over HTTP/2 ([hap_h2_rd_ok]) or HTTP/3
      ([hap_h3_rd_ok]), under any hardening profile, is in [qw_ok_ws] --
      provided the target is a path or "OPTIONS *" and there is one valid
      Host ([hap_side]).  Both are checkable on the write, and both can
      fail: [HapH2.hap_get_star] ("GET *"), [HapH2.hap_other_scheme] (an
      absolute URI), and [HapH2.hap_h2_no_authority] (no Host at all).  A
      back end that refuses such a request reads nothing from it, so they
      are not smuggling, but the theorems below do not cover them.
    - [env_v2_front_ws]: the same for Envoy ([env_h2_rd_ok],
      [env_h3_rd_ok]), under any [headers_with_underscores_action], with
      the same checkable condition ([env_side]);
      [EnvoyH2.env3_host_coalesced] shows a Host that is valid yet names
      another host.  The writer lemma [env_fwd_dev] is
      [EnvoyPair.env_fwd_is_qser] with the content tied to the
      Content-Length by the stream layer instead of an HTTP/1.1 reading.
    - Pair theorems, request direction: [pair_v2_hap_ngx], [pair_v2_hap_hap],
      [pair_v2_hap_rfc], [pair_v2_hap_tomcat]; [pair_v2_env_ngx],
      [pair_v2_env_hap], [pair_v2_env_rfc], [pair_v2_env_tomcat]; and the
      HTTP/2 and HTTP/3 forms.
    - Requests cut short (a reset, a DATA sequence that overruns its
      Content-Length) with the write already started:
      [pair_v2_hap_abort_rfc], [pair_v2_env_abort_rfc]. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  H1Ser FwdSer Deviation NgxHeaders ReqFwd Pair Ambiguity ReqFwdDev NgxH2Pair.
From FvHttp Require H2Msg HapH2 EnvoyH2 EnvoyPair NgxTomcat Expect HapReqLine.
Import ListNotations.

(** ** Kept fields, generically *)

(** A field the writer keeps is a token name and a value without NUL,
    CR or LF; the writer drops by name ([hidden]) anything else. *)
Definition kok (f : field) : Prop := matchb field_name (fst f) = true /\ Forall vbyte (snd f).

Definition hk (hidden : list bytes) (f : field) : Prop :=
  existsb (bytes_eqb (lower (fst f))) hidden = true \/ kok f.

Lemma kok_field_ok f : kok f -> bytes_eqb (lower (fst f)) s_connection = false ->
  field_ok_ctl (trimf f) = true /\ flr_ok f = true.
Proof.
  destruct f as [n v]. intros (Hn & Hvb) Hc. cbn [fst snd] in *.
  unfold field_ok_ctl, flr_ok, trimf. cbn [fst snd].
  rewrite Hn, Hc, trim_idem.
  rewrite (proj2 (matchb_spec _ _) (flr_ctl_all _ (Forall_trim _ _ Hvb))).
  rewrite (proj2 (matchb_spec _ _) (flr_ctl_all _ Hvb)).
  rewrite (proj2 (bytes_eqb_eq (trim v) (trim v)) eq_refl). split; reflexivity.
Qed.

Lemma drop_hk_ok hidden kept : existsb (bytes_eqb s_connection) hidden = true ->
  Forall (hk hidden) kept ->
  forallb field_ok_ctl (drop_names hidden (map trimf kept)) = true /\
  forallb flr_ok (drop_names hidden kept) = true.
Proof.
  intros Hcn. rewrite drop_names_trim. unfold drop_names.
  induction 1 as [|f kept Hf Hk [IH1 IH2]]; [auto|].
  cbn [filter]. destruct (negb (existsb (bytes_eqb (lower (fst f))) hidden)) eqn:E; [|auto].
  apply negb_true_iff in E.
  destruct Hf as [Hh|Hf]; [rewrite Hh in E; discriminate|].
  assert (Hc : bytes_eqb (lower (fst f)) s_connection = false).
  { destruct (bytes_eqb (lower (fst f)) s_connection) eqn:Ec; [|reflexivity].
    apply bytes_eqb_eq in Ec. rewrite Ec in E. rewrite E in Hcn. discriminate. }
  destruct (kok_field_ok f Hf Hc) as [H1 H2].
  cbn [map forallb]. rewrite H1, H2, IH1, IH2. auto.
Qed.

Lemma Forall_vbyte_app a b : Forall vbyte a -> Forall vbyte b -> Forall vbyte (a ++ b).
Proof. intros; apply Forall_app; auto. Qed.

(** Byte facts, by enumeration. *)
Lemma tchar_of_hap_tok : forall b, HapReqLine.hap_tok b = true -> matchb tchar [b] = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma tchar_of_ng_method : forall b, EnvoyH2.ng_method_byte b = true -> matchb tchar [b] = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma tchar_of_ng_name : forall b, EnvoyH2.ng_name_byte b = true -> matchb tchar [b] = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma lower_ng_name : forall b, EnvoyH2.ng_name_byte b = true -> lower_byte b = b.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma digit_of_is_digit : forall b, H2Msg.is_digit b = true -> matchb DIGIT [b] = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma plus_forallb (r : rule) (p : byte -> bool) w :
  (forall b, p b = true -> matchb r [b] = true) -> w <> [] -> forallb p w = true -> matchb (RPlus r) w = true.
Proof.
  intros Hp Hne Hw. apply matchb_spec, plus_of; [exact Hne|].
  apply Forall_forall. intros b Hb. apply Hp. exact (proj1 (forallb_forall _ _) Hw b Hb).
Qed.

Definition vbyte_b (b : byte) : bool := negb (byte_eqb b x00 || byte_eqb b CR || byte_eqb b LF).

Lemma vbyte_b_ok b : vbyte_b b = true -> vbyte b.
Proof.
  unfold vbyte_b. rewrite negb_true_iff, !orb_false_iff. intros [[H0 HC] HL].
  unfold vbyte. repeat split; intros ->; [discriminate H0|discriminate HC|discriminate HL].
Qed.

Lemma vbyte_of (p : byte -> bool) v :
  (forall b, p b = true -> vbyte_b b = true) -> forallb p v = true -> Forall vbyte v.
Proof.
  intros Hp Hv. apply Forall_forall. intros b Hb. apply vbyte_b_ok. exact (Hp b (proj1 (forallb_forall _ _) Hv b Hb)).
Qed.

Lemma ltrim_nows u : Forall (fun b => is_sp_htab b = false) u -> ltrim u = u.
Proof. destruct u as [|b u]; [reflexivity|]. intros H. inversion H; subst. cbn. rewrite H2. reflexivity. Qed.

Lemma trim_nows u : Forall (fun b => is_sp_htab b = false) u -> trim u = u.
Proof.
  intros H. unfold trim, rtrim. rewrite (ltrim_nows u H).
  rewrite (ltrim_nows (rev u)) by (apply Forall_rev; exact H). apply rev_involutive.
Qed.

(** ** HAProxy *)

Section Hap.
Import HapH2.

Lemma hap_value_vbyte hd v : hap_value_ok hd v = true -> Forall vbyte v.
Proof.
  unfold hap_value_ok. intros H. apply Forall_forall. intros b Hb.
  pose proof (proj1 (forallb_forall _ _) H b Hb) as Hb'. cbn beta in Hb'.
  rewrite andb_true_iff, negb_true_iff, !orb_false_iff in Hb'. destruct Hb' as [[[H0 HC] HL] _].
  apply vbyte_b_ok. unfold vbyte_b. rewrite H0, HC, HL. reflexivity.
Qed.

Lemma hap_path_vbyte v : hap_path_chars_ok v = true -> Forall vbyte v.
Proof.
  apply vbyte_of. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity].
Qed.

Lemma hap_name_token hd n : hap_name_bytes_ok hd n = true -> n <> [] -> matchb field_name n = true.
Proof.
  intros H Hne. unfold field_name, token. apply (plus_forallb _ (fun c => HapReqLine.hap_tok c)); [exact tchar_of_hap_tok|exact Hne|].
  apply forallb_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) H c Hc) as Hc'. cbn beta in Hc'.
  rewrite !andb_true_iff in Hc'. tauto.
Qed.

Lemma hap_method_token hd m : hap_method_ok hd m = true -> matchb method_r m = true.
Proof.
  unfold hap_method_ok. rewrite andb_true_iff. intros [Hne H].
  unfold method_r, token. apply (plus_forallb _ (fun c => HapReqLine.hap_tok c)); [exact tchar_of_hap_tok| |].
  - intros ->. discriminate Hne.
  - apply forallb_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) H c Hc) as Hc'. cbn beta in Hc'.
    rewrite andb_true_iff in Hc'. tauto.
Qed.

Lemma join_cookies_vbyte cs : Forall (Forall vbyte) cs -> Forall vbyte (join_cookies cs).
Proof.
  induction 1 as [|c cs Hc Hcs IH]; [constructor|]. destruct cs as [|c' cs']; [exact Hc|].
  cbn [join_cookies]. apply Forall_app; split; [exact Hc|]. apply Forall_app; split; [|exact IH].
  repeat constructor; unfold vbyte; repeat split; discriminate.
Qed.

Lemma cookie_fields_hk hidden cs : Forall (Forall vbyte) cs -> Forall (hk hidden) (cookie_fields cs).
Proof.
  intros H. destruct cs as [|c cs]; [constructor|]. constructor; [|constructor]. right. split.
  - reflexivity.
  - exact (join_cookies_vbyte _ H).
Qed.

Lemma span_split (p : byte -> bool) u : fst (span p u) ++ snd (span p u) = u.
Proof.
  induction u as [|b u IH]; [reflexivity|]. cbn [span]. destruct (p b); [|reflexivity].
  destruct (span p u) as [l r]. cbn in *. rewrite IH. reflexivity.
Qed.

Lemma strip_default_port_vbyte s a : Forall vbyte a -> Forall vbyte (strip_default_port s a).
Proof.
  intros Ha. unfold strip_default_port.
  pose proof (span_split H2Msg.is_digit (rev a)) as E.
  destruct (span H2Msg.is_digit (rev a)) as [ds rest]. cbn [fst snd] in E.
  destruct rest as [|c rest']; [exact Ha|].
  destruct (byte_eqb c COLON); [|exact Ha].
  destruct (_ || _ || _); [|exact Ha].
  assert (Hr : Forall vbyte (rev a)) by (apply Forall_rev; exact Ha).
  rewrite <- E in Hr. apply Forall_app in Hr as [_ Hr]. inversion Hr; subst.
  apply Forall_rev. assumption.
Qed.

Lemma host_kok hidden a : Forall vbyte a -> hk hidden (HapH2.s_host, a).
Proof. intros H. right. split; [reflexivity|exact H]. Qed.

(** *** HTTP/2 *)

Definition inv2 (hidden : list bytes) (st : h2st) : Prop :=
  Forall (hk hidden) (st_out st) /\ Forall (Forall vbyte) (st_ck st) /\
  (forall a, hp_auth (st_ps st) = Some a -> Forall vbyte a).

Lemma hps_set_auth k v p p' :
  hps_set k v p = Some p' -> (forall a, hp_auth p = Some a -> Forall vbyte a) ->
  (k = HpAuth -> Forall vbyte v) -> forall a, hp_auth p' = Some a -> Forall vbyte a.
Proof.
  destruct p as [m s a0 pa st pr]. intros Hs Hp Hk a Ea.
  destruct k; cbn [hps_set hp_meth hp_schm hp_auth hp_path hp_stat hp_prot] in Hs;
    repeat match type of Hs with
           | context [match ?x with _ => _ end] => destruct x; try discriminate Hs
           | context [if ?x then _ else _] => destruct x; try discriminate Hs
           end;
    injection Hs as <-; cbn in Ea; first [exact (Hp a Ea) | injection Ea as <-; exact (Hk eq_refl)].
Qed.

Lemma h2_field_inv hd f st st' : h2_field hd f st = Some st' -> inv2 hap_req_hidden st -> inv2 hap_req_hidden st'.
Proof.
  destruct f as [n v]. unfold h2_field. intros E (Ho & Hc & Ha).
  destruct (Nat.eqb (length n) 0) eqn:Hn0; [discriminate|].
  destruct (hph_of n) as [[k|]|] eqn:Eph; cbv zeta in E; simpl in E.
  - destruct (hap_name_bytes_ok hd (tl n)); [|discriminate]. simpl in E.
    assert (Hk : k = HpAuth -> match k with HpPath => hap_path_chars_ok v | _ => hap_value_ok hd v end = true -> Forall vbyte v)
      by (intros -> Hv; exact (hap_value_vbyte hd v Hv)).
    destruct (match k with HpPath => hap_path_chars_ok v | _ => hap_value_ok hd v end); [|discriminate]. simpl in E.
    destruct (st_none st); [discriminate|].
    destruct (hps_set k v (st_ps st)) as [ps'|] eqn:Es; [|discriminate].
    injection E as <-. split; [exact Ho|]. split; [exact Hc|]. cbn [st_ps].
    apply (hps_set_auth k v (st_ps st) ps' Es Ha). intros ->. exact (Hk eq_refl eq_refl).
  - destruct (hap_name_bytes_ok hd (tl n)); simpl in E; [|discriminate].
    destruct (hap_value_ok hd v); discriminate.
  - destruct (hap_name_bytes_ok hd n) eqn:Hnm; simpl in E; [|discriminate].
    destruct (hap_value_ok hd v) eqn:Hvk; simpl in E; [|discriminate].
    assert (Hv : Forall vbyte v) by exact (hap_value_vbyte hd v Hvk).
    assert (Hnk : matchb field_name n = true)
      by (apply (hap_name_token hd); [exact Hnm|intros ->; discriminate Hn0]).
    destruct (hap_deleted hd n); [injection E as <-; split; auto|].
    set (st1 := if st_none st then st else _) in E.
    assert (I1 : inv2 hap_req_hidden st1).
    { unfold st1. destruct (st_none st); [split; auto|].
      destruct (hp_auth (st_ps st)) as [a|] eqn:Ea; (split; [|split]); cbn [st_out st_ck st_ps]; auto;
        try (intros a0 E0; rewrite Ea in E0; first [discriminate E0 | exact (Ha a0 E0)]).
      apply Forall_app; split; [exact Ho|]. constructor; [|constructor]. apply host_kok, (Ha a eq_refl). }
    clearbody st1. destruct I1 as (Ho1 & Hc1 & Ha1).
    destruct (bytes_eqb n HapH2.s_host) eqn:Eh.
    + cbn [st_host st_ps st_none st_hcnt st_cl st_ck st_out] in E.
      destruct (st_host st1).
      { destruct (_ && _); [discriminate|]. injection E as <-. split; auto. }
      destruct (hap_auth_ok v); [|discriminate]. injection E as <-. split; [|split; auto].
      cbn. apply Forall_app; split; [exact Ho1|]. constructor; [|constructor]. right. split; [exact Hnk|].
      apply Forall_trim, Hv.
    + destruct (bytes_eqb n HapH2.s_content_length) eqn:Ecl.
      * destruct (hap_cl hd (st_cl st1) v) as [[[cl w] first]|]; [|discriminate].
        destruct first; injection E as <-; split; auto; cbn.
        apply Forall_app; split; [exact Ho1|]. constructor; [|constructor]. left.
        apply bytes_eqb_eq in Ecl. subst n. reflexivity.
      * destruct (hap_forbidden_name n); [discriminate|].
        destruct (_ && _); [discriminate|].
        destruct (bytes_eqb n s_cookie).
        { injection E as <-. split; [exact Ho1|]. split; [|exact Ha1]. cbn.
          apply Forall_app; split; [exact Hc1|]. constructor; [exact Hv|constructor]. }
        injection E as <-. split; [|split; auto]. cbn.
        apply Forall_app; split; [exact Ho1|]. constructor; [|constructor]. right. split; [exact Hnk|].
        apply Forall_trim, Hv.
Qed.

Lemma h2_fields_inv hd fs st st' : h2_fields hd fs st = Some st' -> inv2 hap_req_hidden st -> inv2 hap_req_hidden st'.
Proof.
  revert st. induction fs as [|f fs IH]; intros st E I; cbn [h2_fields] in E.
  - injection E as <-. exact I.
  - destruct (h2_field hd f st) as [s1|] eqn:E1; [|discriminate].
    exact (IH s1 E (h2_field_inv hd f st s1 E1 I)).
Qed.

Lemma h2_reqline_meth hd body p m t : h2_reqline hd body p = Some (Some (m, t)) ->
  hap_method_ok hd m = true /\ bytes_eqb m s_CONNECT = false.
Proof.
  intros E. unfold h2_reqline in E. cbv zeta in E.
  destruct (hp_meth p) as [m0|] eqn:Em.
  - destruct (bytes_eqb m0 s_connect) eqn:Ec.
    + simpl in E.
      match type of E with (match ?x with Some _ => _ | None => None end = _) => destruct x as [[ext msl]|]; [|discriminate] end.
      match type of E with context [if ?c then Some None else None] => destruct c; discriminate end.
    + simpl in E.
      destruct (hp_schm p) as [s|]; [|discriminate]. destruct (hp_path p) as [pa|]; [|discriminate].
      destruct (hp_prot p); [discriminate|]. simpl in E.
      match type of E with context [if ?c then _ else None] => destruct c eqn:Hc; [|discriminate] end.
      rewrite !andb_true_iff in Hc.
      assert (Hm : hap_method_ok hd m0 = true) by tauto.
      destruct (hp_auth p); [destruct (is_http_scheme s)|]; injection E as <- _; split; auto.
  - simpl in E. destruct (hp_schm p), (hp_path p), (hp_prot p); discriminate.
Qed.

Lemma inv2_0 : inv2 hap_req_hidden h2st0.
Proof. split; [constructor|split; [constructor|intros a E; discriminate E]]. Qed.

Lemma strip_hosts_hk s a out : Forall vbyte a -> Forall (hk hap_req_hidden) out ->
  Forall (hk hap_req_hidden)
    (map (fun f => if bytes_eqb (fst f) HapH2.s_host then (HapH2.s_host, strip_default_port s a) else f) out).
Proof.
  intros Ha H. apply Forall_map. eapply Forall_impl; [|exact H]. intros f Hf.
  destruct (bytes_eqb (fst f) HapH2.s_host); [apply host_kok, strip_default_port_vbyte, Ha|exact Hf].
Qed.

(** What a HAProxy reader hands the HTTP/1.1 writer. *)
Definition hap_rd_out (m : bytes) (fs : list field) : Prop :=
  matchb method_r m = true /\ bytes_eqb m s_CONNECT = false /\ Forall (hk hap_req_hidden) fs.

Lemma hap_h2_out hd body hs m t fs cl : hap_h2 hd body hs = HReq m t fs cl -> hap_rd_out m fs.
Proof.
  unfold hap_h2. intros E.
  destruct (h2_fields hd hs h2st0) as [st|] eqn:Ef; [|discriminate].
  destruct (hp_stat (st_ps st)); [discriminate|].
  destruct (h2_reqline hd body (st_ps st)) as [[[m0 t0]|]|] eqn:Er; try discriminate.
  destruct (h2_reqline_meth _ _ _ _ _ Er) as [Hm Hc].
  destruct (h2_fields_inv hd hs h2st0 st Ef inv2_0) as (Ho & Hck & Ha).
  cbv zeta in E.
  assert (H0 : Forall (hk hap_req_hidden)
            (st_out st ++ match hp_auth (st_ps st) with
                          | Some a => if st_host st then [] else [(HapH2.s_host, a)]
                          | None => [] end ++ cookie_fields (st_ck st))).
  { apply Forall_app; split; [exact Ho|]. apply Forall_app; split; [|apply cookie_fields_hk, Hck].
    destruct (hp_auth (st_ps st)) as [a|] eqn:Ea; [|constructor].
    destruct (st_host st); [constructor|]. constructor; [|constructor]. apply host_kok, (Ha a eq_refl). }
  revert E. set (o := st_out st ++ _). intros E.
  assert (H1 : Forall (hk hap_req_hidden)
             (match hp_schm (st_ps st), hp_auth (st_ps st) with
              | Some s, Some a =>
                  map (fun f => if bytes_eqb (fst f) HapH2.s_host then (HapH2.s_host, strip_default_port s a) else f) o
              | _, _ => o end)).
  { destruct (hp_schm (st_ps st)) as [s|]; [|exact H0].
    destruct (hp_auth (st_ps st)) as [a|] eqn:Ea; [|exact H0].
    apply strip_hosts_hk; [apply (Ha a eq_refl)|exact H0]. }
  destruct (st_cl st) as [n|]; [destruct (negb body && negb (N.eqb n 0)); [discriminate|]|];
    injection E as <- <- <- _; (split; [apply (hap_method_token hd); exact Hm|split; [exact Hc|exact H1]]).
Qed.

(** *** HTTP/3 *)

Definition ps3_ok (hd : hhard) (p : h3ps) : Prop :=
  (forall m, h3_meth p = Some m -> hap_method_ok hd m = true) /\
  (forall a, h3_auth p = Some a -> Forall vbyte a).

Lemma ps3_ok_0 hd : ps3_ok hd (mkH3Ps None None None None).
Proof. split; intros x E; discriminate E. Qed.

Lemma h3_pseudos_ok hd fs p p' rest : h3_pseudos hd p fs = Some (p', rest) -> ps3_ok hd p -> ps3_ok hd p'.
Proof.
  revert p. induction fs as [|[n v] fs IH]; intros p E [Hm Ha]; cbn [h3_pseudos] in E.
  - injection E as <- _. split; assumption.
  - destruct n as [|b n']; [injection E as <- _; split; assumption|].
    destruct (negb (byte_eqb b COLON)); [injection E as <- _; split; assumption|].
    destruct (hap_value_ok hd v) eqn:Hv; cbn [negb] in E; [|discriminate].
    destruct (bytes_eqb (b :: n') _).
    { destruct (h3_meth p); [discriminate|]. destruct (hap_method_ok hd v) eqn:Hmv; [|discriminate].
      apply (IH _ E). split; cbn; [intros m Em; injection Em as <-; exact Hmv|exact Ha]. }
    destruct (bytes_eqb (b :: n') _).
    { destruct (h3_path p); [discriminate|]. destruct (hap_path_chars_ok v); [|discriminate].
      apply (IH _ E). split; cbn; [exact Hm|exact Ha]. }
    destruct (bytes_eqb (b :: n') _).
    { destruct (h3_schm p); [discriminate|]. destruct (_ || _); [|discriminate].
      apply (IH _ E). split; cbn; [exact Hm|exact Ha]. }
    destruct (bytes_eqb (b :: n') _); [|discriminate].
    destruct (h3_auth p); [discriminate|]. destruct (Nat.eqb (length v) 0); [discriminate|].
    apply (IH _ E). split; cbn; [exact Hm|intros a Ea; injection Ea as <-; exact (hap_value_vbyte hd v Hv)].
Qed.

Definition inv3 (st : h3st) : Prop :=
  Forall (hk hap_req_hidden) (s3_out st) /\ Forall (Forall vbyte) (s3_ck st).

Lemma h3_field_inv hd fin f st st' : h3_field hd fin f st = Some st' -> inv3 st -> inv3 st'.
Proof.
  destruct f as [n v]. unfold h3_field. intros E (Ho & Hc).
  destruct (Nat.eqb (length n) 0) eqn:Hn0; [discriminate|].
  destruct (match n with b :: _ => byte_eqb b COLON | [] => false end); [discriminate|].
  destruct (hap_name_bytes_ok hd n) eqn:Hnm; cbn [negb] in E; [|discriminate].
  destruct (hap_value_ok hd v) eqn:Hvk; cbn [negb] in E; [|discriminate].
  assert (Hv : Forall vbyte v) by exact (hap_value_vbyte hd v Hvk).
  assert (Hnk : matchb field_name n = true)
    by (apply (hap_name_token hd); [exact Hnm|intros ->; discriminate Hn0]).
  assert (Hadd : forall l, Forall (hk hap_req_hidden) l -> Forall (hk hap_req_hidden) (l ++ [(n, trim v)])).
  { intros l Hl. apply Forall_app; split; [exact Hl|]. constructor; [|constructor].
    right. split; [exact Hnk|apply Forall_trim, Hv]. }
  destruct (hap_deleted hd n); [injection E as <-; split; assumption|].
  cbv zeta in E.
  destruct (bytes_eqb n HapH2.s_host).
  - destruct (hap_auth_ok v); cbn [negb] in E; [|discriminate].
    destruct (s3_auth st).
    + destruct (negb _); [discriminate|]. destruct (_ && _); [discriminate|].
      injection E as <-. split; assumption.
    + destruct (Nat.eqb (length v) 0); [discriminate|]. injection E as <-. split; cbn; auto.
  - destruct (bytes_eqb n s_cookie).
    { injection E as <-. split; cbn; [exact Ho|]. apply Forall_app; split; [exact Hc|constructor; [exact Hv|constructor]]. }
    destruct (bytes_eqb n HapH2.s_content_length) eqn:Ecl.
    + destruct (hap_cl hd (s3_cl st) v) as [[[cl w] first]|]; [|discriminate].
      destruct first; cbn [negb] in E; [|injection E as <-; split; assumption].
      destruct (fin && negb (N.eqb cl 0)); [discriminate|]. injection E as <-. split; cbn; [|exact Hc].
      apply Forall_app; split; [exact Ho|]. constructor; [|constructor]. left.
      apply bytes_eqb_eq in Ecl. subst n. reflexivity.
    + destruct (hap_forbidden_name n); [discriminate|].
      destruct (_ && _); [discriminate|]. injection E as <-. split; cbn; auto.
Qed.

Lemma h3_fields_inv hd fin fs st st' : h3_fields hd fin fs st = Some st' -> inv3 st -> inv3 st'.
Proof.
  revert st. induction fs as [|f fs IH]; intros st E I; cbn [h3_fields] in E.
  - injection E as <-. exact I.
  - destruct (h3_field hd fin f st) as [s1|] eqn:E1; [|discriminate].
    exact (IH s1 E (h3_field_inv hd fin f st s1 E1 I)).
Qed.

Lemma not_connect_of_prefix m : starts_with s_connect m = false -> bytes_eqb m s_CONNECT = false.
Proof.
  intros H. destruct (bytes_eqb m s_CONNECT) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. subst m. discriminate H.
Qed.

Lemma hap_h3_out hd fin hs m t fs cl : hap_h3 hd fin hs = HReq m t fs cl -> hap_rd_out m fs.
Proof.
  unfold hap_h3. intros E.
  destruct (h3_pseudos hd (mkH3Ps None None None None) hs) as [[p regular]|] eqn:Ep; [|discriminate].
  destruct (h3_pseudos_ok _ _ _ _ _ Ep (ps3_ok_0 hd))
    as [Hpm Hpa].
  destruct (h3_meth p) as [m0|] eqn:Em; [|discriminate].
  destruct (h3_schm p) as [s|]; [|discriminate]. destruct (h3_path p) as [pth|]; [|discriminate].
  destruct (starts_with s_connect m0) eqn:Ec; [discriminate|].
  cbv zeta in E.
  match type of E with (if ?c then _ else HRefused) = _ => destruct c; [|discriminate] end.
  destruct (h3_fields hd fin regular _) as [st|] eqn:Ef; [|discriminate].
  assert (I0 : inv3 (mkH3St (h3_auth p) 0 None [] (match h3_auth p with Some a => [(HapH2.s_host, a)] | None => [] end))).
  { split; cbn; [|constructor]. destruct (h3_auth p) as [a|] eqn:Ea; [|constructor].
    constructor; [|constructor]. apply host_kok, (Hpa a eq_refl). }
  destruct (h3_fields_inv _ _ _ _ _ Ef I0) as [Ho Hck].
  destruct (s3_auth st); [|discriminate].
  injection E as <- _ <- _. split; [apply (hap_method_token hd), (Hpm m0 eq_refl)|].
  split; [exact (not_connect_of_prefix m0 Ec)|].
  apply Forall_app; split; [exact Ho|apply cookie_fields_hk, Hck].
Qed.

(** *** The HTTP/1.1 write *)

(** What a HAProxy reader must hand the writer, for every request it
    accepts. *)
Definition hap_rd_ok {A} (rd : A -> hres) : Prop :=
  forall x m t fs cl, rd x = HReq m t fs cl -> hap_rd_out m fs.

Lemma hap_h2_rd_ok hd : hap_rd_ok (fun x : bool * list field => hap_h2 hd (fst x) (snd x)).
Proof. intros x m t fs cl E. exact (hap_h2_out _ _ _ _ _ _ _ E). Qed.

Lemma hap_h3_rd_ok hd : hap_rd_ok (fun x : bool * list field => hap_h3 hd (fst x) (snd x)).
Proof. intros x m t fs cl E. exact (hap_h3_out _ _ _ _ _ _ _ E). Qed.

(** The two conditions the readers do not give, checked on the write:
    a target that is a path (or the asterisk of OPTIONS), and one valid
    Host. *)
Definition hap_side (w : qwrite) : bool :=
  ((matchb request_target (qw_t w) && target_ok strict (qw_m w) (qw_t w)) || slash_safe (qw_t w))
  && host_ok 1 (map trimf (qw_fs w)).

(** HAProxy as the HTTP/2 or HTTP/3 front end: a request [rd] accepted,
    written by [mux_h1] with Content-Length or chunked framing, and
    trailers (chunked only) of strict fields. *)
Definition hap_v2_front {A} (rd : A -> hres) (w : qwrite) : Prop :=
  exists x m t fs cl part chunked body tr,
    rd x = HReq m t fs cl /\ w = hap_fwd_req part m t fs chunked body tr /\
    (chunked = true -> concat (part body) = body) /\
    negb chunked || forallb field_ok tr = true /\ hap_side w = true.

Definition hap_h2_front (hd : hhard) : qwrite -> Prop :=
  hap_v2_front (fun x : bool * list field => hap_h2 hd (fst x) (snd x)).
Definition hap_h3_front (hd : hhard) : qwrite -> Prop :=
  hap_v2_front (fun x : bool * list field => hap_h3 hd (fst x) (snd x)).

Lemma hap_fwd_trim part m t fs chunked body tr :
  hap_fwd_req part m t (map trimf fs) chunked body tr = qw_trim (hap_fwd_req part m t fs chunked body tr).
Proof.
  unfold hap_fwd_req, qw_trim. rewrite drop_names_trim.
  destruct chunked; cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body]; rewrite map_app; cbn [map];
    [rewrite (trim_fixed_field_ok te_hdr eq_refl)|rewrite (trim_fixed_field_ok _ (cl_hdr_ok _))]; reflexivity.
Qed.

Theorem hap_v2_front_ws {A} (rd : A -> hres) w : hap_rd_ok rd -> hap_v2_front rd w -> qw_ok_ws w.
Proof.
  intros Hrd (x & m & t & fs & cl & part & chunked & body & tr & Er & -> & Hp & Htr & Hs).
  destruct (Hrd _ _ _ _ _ Er) as (Hm & Hc & Hk).
  destruct (drop_hk_ok hap_req_hidden fs eq_refl Hk) as [Hd1 Hd2].
  unfold hap_side in Hs. rewrite andb_true_iff in Hs. destruct Hs as [Ht Hh].
  assert (Hmt : qw_m (hap_fwd_req part m t fs chunked body tr) = m /\ qw_t (hap_fwd_req part m t fs chunked body tr) = t)
    by (destruct chunked; split; reflexivity).
  destruct Hmt as [Em Et]. rewrite Em, Et in Ht.
  apply qw_ok_ws_of_trim.
  - rewrite <- hap_fwd_trim. apply (hap_fwd_dev_is_qser part m t (map trimf fs) chunked body tr); [|exact Hp].
    assert (Hh' : host_ok 1 (drop_names hap_req_hidden (map trimf fs)) = true).
    { rewrite drop_names_trim. unfold hap_fwd_req in Hh.
      destruct chunked; cbn [qw_fs] in Hh; rewrite map_app in Hh; cbn [map] in Hh;
        [rewrite (trim_fixed_field_ok te_hdr eq_refl) in Hh|rewrite (trim_fixed_field_ok _ (cl_hdr_ok _)) in Hh];
        rewrite host_ok_app in Hh by reflexivity; exact Hh. }
    unfold hap_fwd_ok_dev. rewrite Hm, Ht, Hc, Hd1, Hh', Htr. reflexivity.
  - unfold hap_fwd_req. destruct chunked; cbn [qw_fs]; rewrite forallb_app, Hd2; cbn [forallb];
      [reflexivity|rewrite (field_ok_flr _ (cl_hdr_ok _)); reflexivity].
Qed.

(** *** Pair theorems *)

Theorem pair_v2_hap_ngx {A} (rd : A -> hres) lim fuel ws : hap_rd_ok rd ->
  Forall (hap_v2_front rd) ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hrd H. apply (be_stream_prefix_on qw_ok_ws); [apply faithful_ws_ngx|].
  eapply Forall_impl; [|exact H]. intros w. exact (hap_v2_front_ws rd w Hrd).
Qed.

Theorem pair_v2_hap_hap {A} (rd : A -> hres) fuel ws : hap_rd_ok rd ->
  Forall (hap_v2_front rd) ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hrd H. apply (be_stream_prefix_on qw_ok_ws); [apply faithful_ws_hap|].
  eapply Forall_impl; [|exact H]. intros w. exact (hap_v2_front_ws rd w Hrd).
Qed.

Theorem pair_v2_hap_rfc {A} (rd : A -> hres) q fuel ws : hap_rd_ok rd ->
  Forall (fun w => hap_v2_front rd w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hrd H. apply (be_stream_prefix_on qw_ok_ws_rt); [apply faithful_ws_spec|].
  eapply Forall_impl; [|exact H]. intros w [Hw Ht]. exact (conj (hap_v2_front_ws rd w Hrd Hw) Ht).
Qed.

Theorem pair_v2_hap_tomcat {A} (rd : A -> hres) be fuel ws : hap_rd_ok rd -> NgxTomcat.tomcat_be be ->
  Forall (fun w => hap_v2_front rd w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hrd Hb H. apply (Expect.be_stream_prefix_close qw_ok_ws_rt); [apply tomcat_faithful_ws; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w [Hw Ht]. exact (conj (hap_v2_front_ws rd w Hrd Hw) Ht).
Qed.

Theorem pair_v2_hap_abort_rfc {A} (rd : A -> hres) q fuel ws w a s : hap_rd_ok rd ->
  Forall (fun w => hap_v2_front rd w /\ rt_target w = true) ws ->
  hap_v2_front rd w -> rt_target w = true -> qw_bytes w = a ++ s -> s <> [] ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws ++ a) = map qw_view (firstn k ws).
Proof.
  intros Hrd Hws Hw Ht Ha Hs.
  apply (EnvoyPair.abort_then_close_on qw_ok_ws_rt q fuel ws w a s (faithful_ws_spec q)).
  - eapply Forall_impl; [|exact Hws]. intros w' [Hw' Ht']. exact (conj (hap_v2_front_ws rd w' Hrd Hw') Ht').
  - exact (conj (hap_v2_front_ws rd w Hrd Hw) Ht).
  - exact Ha.
  - exact Hs.
Qed.

(** The HTTP/2 and HTTP/3 forms, under any hardening profile. *)
Corollary pair_h2_hap_ngx hd lim fuel ws : Forall (hap_h2_front hd) ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_hap_ngx, hap_h2_rd_ok. Qed.

Corollary pair_h3_hap_ngx hd lim fuel ws : Forall (hap_h3_front hd) ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_hap_ngx, hap_h3_rd_ok. Qed.

Corollary pair_h2_hap_hap hd fuel ws : Forall (hap_h2_front hd) ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_hap_hap, hap_h2_rd_ok. Qed.

Corollary pair_h3_hap_hap hd fuel ws : Forall (hap_h3_front hd) ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_hap_hap, hap_h3_rd_ok. Qed.

Corollary pair_h2_hap_rfc hd q fuel ws : Forall (fun w => hap_h2_front hd w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_hap_rfc, hap_h2_rd_ok. Qed.

Corollary pair_h3_hap_rfc hd q fuel ws : Forall (fun w => hap_h3_front hd w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_hap_rfc, hap_h3_rd_ok. Qed.

Corollary pair_h2_hap_tomcat hd be fuel ws : NgxTomcat.tomcat_be be ->
  Forall (fun w => hap_h2_front hd w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_hap_tomcat, hap_h2_rd_ok. Qed.

Corollary pair_h3_hap_tomcat hd be fuel ws : NgxTomcat.tomcat_be be ->
  Forall (fun w => hap_h3_front hd w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_hap_tomcat, hap_h3_rd_ok. Qed.
End Hap.

(** ** Envoy *)

(** *** The writer, without [EnvReq]

    [EnvoyPair.env_fwd_is_qser] took the content from an HTTP/1.1
    reading ([EnvReq]).  Here the content is the DATA frames, and what
    ties it to a Content-Length passed on is the HTTP/2 / HTTP/3 layer's
    own check (the stream is reset otherwise). *)
Definition env_dev_ok (hostv : bytes) (upg : bool) (ns : list bytes) (ex : list field)
  (m u : bytes) (fs : list field) (body : bytes) : Prop :=
  let f0 := EnvoyPair.env_fields0 hostv upg ns ex fs in
  matchb method_r m && ((matchb request_target u && target_ok strict m u) || slash_safe u) &&
  negb (bytes_eqb m s_CONNECT) && forallb field_ok_ctl f0 && host_ok 1 f0 && NgxTomcat.set_ok ex = true /\
  match field_values s_content_length f0 with
  | [] => True
  | [v] => matchb content_length v = true /\ length body = decimal_value v
  | _ => False
  end.

Lemma env_fwd_dev hostv upg ns ex bodiless te part m u fs body :
  env_dev_ok hostv upg ns ex m u fs body -> (upg = true -> body = []) ->
  (EnvoyPair.env_chunk_out upg te (EnvoyPair.env_fields0 hostv upg ns ex fs) body = true -> concat (part body) = body) ->
  qw_ok_dev (EnvoyPair.env_fwd hostv upg ns ex bodiless te part m u fs body).
Proof.
  intros [Hok Hcl] Hup Hpart.
  unfold env_dev_ok in Hok, Hcl. set (f0 := EnvoyPair.env_fields0 hostv upg ns ex fs) in *.
  rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Hu] Hcn] Hf0] Hho] Hset].
  apply negb_true_iff in Hcn.
  assert (Hte0 : field_values s_transfer_encoding f0 = []) by (apply EnvoyPair.fv0_te; exact Hset).
  unfold EnvoyPair.env_fwd. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  split; [exact hex_hx_ok|].
  unfold EnvoyPair.env_fields. fold f0.
  assert (Hext : forall e, field_ok_ctl e = true -> bytes_eqb (lower (fst e)) s_host = false ->
            qser_ok_dev m u (f0 ++ [e]) = true).
  { intros e He Hh. unfold qser_ok_dev. rewrite Hm, Hu, forallb_app, Hf0. cbn [forallb]. rewrite He.
    assert (Eh : field_values s_host (f0 ++ [e]) = field_values s_host f0).
    { rewrite EnvoyPair.fv_app. unfold field_values at 2. cbn [filter]. rewrite Hh. cbn [map]. apply app_nil_r. }
    unfold host_ok in *. rewrite Eh, Hho, Hcn. reflexivity. }
  assert (Hplain : qser_ok_dev m u f0 = true).
  { unfold qser_ok_dev. rewrite Hm, Hu, Hf0, Hho, Hcn. reflexivity. }
  destruct (EnvoyPair.env_chunk_out upg te f0 body) eqn:Ech.
  - split; [apply Hext; reflexivity|]. cbn [qfr_ok qw_fs qw_fr qw_body qw_m qw_t qw_hx].
    unfold EnvoyPair.env_chunk_out in Ech. rewrite !andb_true_iff in Ech. destruct Ech as [[_ Hcl0] _].
    apply is_nil_list_true in Hcl0.
    rewrite !EnvoyPair.fv_app, Hte0, Hcl0. split; [reflexivity|]. split; [reflexivity|].
    split; [apply Hpart; reflexivity|reflexivity].
  - destruct (field_values s_content_length f0) as [|v [|v' vs]] eqn:Ecl; [| |destruct Hcl].
    + assert (Hb : body = []).
      { destruct upg; [exact (Hup eq_refl)|].
        unfold EnvoyPair.env_chunk_out in Ech. rewrite Ecl in Ech. cbn [negb is_nil_list andb] in Ech.
        apply orb_false_iff in Ech as [_ Hb]. destruct body; [reflexivity|discriminate Hb]. }
      cbn [is_nil_list andb].
      destruct (negb bodiless && negb upg).
      * split; [apply Hext; reflexivity|]. cbn [qfr_ok qw_fs qw_fr qw_body qw_m qw_t qw_hx].
        rewrite !EnvoyPair.fv_app, Hte0, ?Ecl, Hb. split; [reflexivity|]. unfold cl_ok. rewrite EnvoyPair.fv_app, ?Ecl. reflexivity.
      * split; [exact Hplain|]. cbn [qfr_ok qw_fs qw_fr qw_body qw_m qw_t qw_hx]. rewrite Hte0. split; [reflexivity|].
        unfold cl_ok. rewrite ?Ecl, Hb. reflexivity.
    + cbn [is_nil_list andb]. split; [exact Hplain|]. cbn [qfr_ok qw_fs qw_fr qw_body qw_m qw_t qw_hx]. rewrite Hte0. split; [reflexivity|].
      destruct Hcl as [Hc Hl].
      unfold cl_ok. rewrite ?Ecl, Hc, Hl, Nat.eqb_refl. reflexivity.
Qed.

Lemma fv_trim nm l : field_values nm (map trimf l) = map trim (field_values nm l).
Proof.
  unfold field_values. induction l as [|[n v] l IH]; [reflexivity|].
  cbn [map filter fst snd trimf]. destruct (bytes_eqb (lower n) nm); cbn [map]; rewrite IH; reflexivity.
Qed.

Lemma map_trimf_ok ex : forallb field_ok_ctl ex = true -> map trimf ex = ex.
Proof.
  induction ex as [|e ex IH]; [reflexivity|]. cbn [forallb map]. rewrite andb_true_iff. intros [He Hex].
  rewrite (field_ok_ctl_trim e He), (IH Hex). reflexivity.
Qed.

Lemma env_fields0_trim hostv upg ns ex fs : trim hostv = hostv -> NgxTomcat.set_ok ex = true ->
  EnvoyPair.env_fields0 hostv upg ns ex (map trimf fs) = map trimf (EnvoyPair.env_fields0 hostv upg ns ex fs).
Proof.
  intros Hh Hs. unfold EnvoyPair.env_fields0. cbn [map]. rewrite map_app, drop_names_trim.
  unfold NgxTomcat.set_ok in Hs. apply andb_true_iff in Hs as [Hs _]. rewrite (map_trimf_ok ex Hs).
  unfold host_hdr, trimf. cbn [fst snd]. rewrite Hh. reflexivity.
Qed.

Lemma env_fwd_trim hostv upg ns ex bodiless te part m u fs body :
  trim hostv = hostv -> NgxTomcat.set_ok ex = true ->
  EnvoyPair.env_fwd hostv upg ns ex bodiless te part m u (map trimf fs) body =
  qw_trim (EnvoyPair.env_fwd hostv upg ns ex bodiless te part m u fs body).
Proof.
  intros Hh Hs. unfold EnvoyPair.env_fwd, qw_trim, EnvoyPair.env_fields, EnvoyPair.env_chunk_out.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  rewrite (env_fields0_trim _ _ _ _ _ Hh Hs), fv_trim.
  set (f0 := EnvoyPair.env_fields0 hostv upg ns ex fs).
  destruct (field_values s_content_length f0) as [|v vs]; cbn [map is_nil_list];
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; rewrite ?map_app; reflexivity.
Qed.

Section Env.
Import EnvoyH2.

(** What the readers hand the writer. *)
Definition cl_inv (out : list field) (cl : option nat) : Prop :=
  match field_values Grammar.s_content_length out with
  | [] => cl = None
  | [v] => digits v = true /\ cl = Some (decimal_value v)
  | _ => False
  end.

Definition env_rd_out (m a : bytes) (fs : list field) (cl : option nat) : Prop :=
  matchb method_r m = true /\ bytes_eqb m s_CONNECT = false /\
  Forall vbyte a /\ trim a = a /\ Forall kok fs /\ cl_inv fs cl.

Lemma auth_vbyte : forall b, env_auth_byte b = true -> vbyte_b b = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma auth_nows : forall b, env_auth_byte b = true -> is_sp_htab b = false.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma ng_value_vbyte : forall b, ng_value_byte b = true -> vbyte_b b = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma q_value_vbyte : forall b, byte_eqb b HTAB || rng 32 126 b = true -> vbyte_b b = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma hcm_out m p a fs cl m' p' a' fs' cl' : hcm m p a fs cl = EReq m' p' a' fs' cl' ->
  m' = m /\ p' = p /\ a' = a /\ fs' = fs /\ cl' = cl /\ matchb method_r m = true /\ Forall vbyte a /\ trim a = a.
Proof.
  unfold hcm. destruct (env_auth_ok a && env_token_ok m) eqn:H; [|discriminate].
  apply andb_true_iff in H as [Ha Hm].
  destruct p as [|b p]; [discriminate|]. destruct (byte_eqb b x2f); [|discriminate].
  intros E; injection E as <- <- <- <- <-. split; [reflexivity|]. do 4 (split; [reflexivity|]).
  split; [|split].
  - unfold env_token_ok in Hm. rewrite andb_true_iff in Hm. destruct Hm as [Hne Hm].
    unfold method_r, token. apply (plus_forallb _ ng_method_byte); [exact tchar_of_ng_method| |exact Hm].
    intros ->. discriminate Hne.
  - exact (vbyte_of _ _ auth_vbyte Ha).
  - apply trim_nows. apply Forall_forall. intros b' Hb'. apply auth_nows.
    exact (proj1 (forallb_forall _ _) Ha b' Hb').
Qed.

Lemma ng_regular_kok n v : forallb ng_name_byte n = true -> n <> [] -> Forall vbyte v ->
  kok (n, v) /\ lower n = n.
Proof.
  intros Hn Hne Hv. split; [split; [|exact Hv]|].
  - cbn [fst]. unfold field_name, token. apply (plus_forallb _ ng_name_byte); [exact tchar_of_ng_name|exact Hne|exact Hn].
  - unfold lower. rewrite <- (map_id n) at 2. apply map_ext_in. intros b Hb.
    apply lower_ng_name. exact (proj1 (forallb_forall _ _) Hn b Hb).
Qed.

Lemma cl_inv_add out cl n v cl' : cl_inv out cl -> lower n = n ->
  (bytes_eqb n Grammar.s_content_length = true -> cl = None /\ digits v = true /\ cl' = Some (decimal_value v)) ->
  (bytes_eqb n Grammar.s_content_length = false -> cl' = cl) ->
  cl_inv (out ++ [(n, v)]) cl'.
Proof.
  unfold cl_inv. intros Hi Hl Hc Hnc. rewrite EnvoyPair.fv_app. unfold field_values at 2. cbn [filter fst]. rewrite Hl.
  destruct (bytes_eqb n Grammar.s_content_length) eqn:E.
  - destruct (Hc eq_refl) as (-> & Hd & ->). destruct (field_values _ out) as [|x [|y r]]; [|destruct Hi as [_ Hi]; discriminate Hi|destruct Hi].
    cbn. auto.
  - rewrite (Hnc eq_refl). cbn [map]. rewrite app_nil_r. exact Hi.
Qed.

(** *** HTTP/2 *)

Definition inve (st : est) : Prop := Forall kok (e_out st) /\ cl_inv (e_out st) (e_cl st).

Lemma env_cl_eq : EnvoyH2.s_content_length = Grammar.s_content_length.
Proof. reflexivity. Qed.

Lemma ps_name_pseudo n s : is_pseudo_n n = false -> is_pseudo_n (s2b s) = true -> ps_name s n = false.
Proof.
  intros Hp Hs. unfold ps_name. destruct (bytes_eqb n (s2b s)) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. subst n. rewrite Hs in Hp. discriminate Hp.
Qed.

Lemma ng_name_regular n : ng_name_ok n = true -> is_pseudo_n n = false -> forallb ng_name_byte n = true /\ n <> [].
Proof.
  destruct n as [|b n]; [discriminate|]. cbn [ng_name_ok is_pseudo_n]. intros H Hp. rewrite Hp in H.
  split; [exact H|discriminate].
Qed.

Import String.StringSyntax.
Open Scope string_scope.

Lemma eh2_field_inv ua f st st' : h2_field ua f st = Some st' -> inve st -> inve st'.
Proof.
  destruct f as [n v]. unfold h2_field. intros E [Ho Hc].
  destruct (ng_name_ok n) eqn:Hn; cbn [negb] in E.
  2:{ destruct (_ || _); [discriminate|]. injection E as <-. split; assumption. }
  cbv zeta in E.
  destruct (is_pseudo_n n) eqn:Hp.
  { repeat match type of E with context [if ?c then _ else _] => destruct c; try discriminate E end;
      try (injection E as <-; split; assumption). }
  rewrite (ps_name_pseudo n ":method" Hp eq_refl), (ps_name_pseudo n ":path" Hp eq_refl),
    (ps_name_pseudo n ":authority" Hp eq_refl), (ps_name_pseudo n ":scheme" Hp eq_refl) in E.
  cbn [orb andb negb] in E.
  destruct (ng_name_regular n Hn Hp) as [Hnb Hne].
  destruct (bytes_eqb n s_host) eqn:Hh.
  { repeat match type of E with context [if ?c then _ else _] => destruct c; try discriminate E end;
      try (injection E as <-; split; assumption);
      destruct (e_auth st); injection E as <-; split; assumption. }
  destruct (ng_value_ok v) eqn:Hv; cbn [negb] in E.
  2:{ injection E as <-. split; assumption. }
  destruct (ng_forbidden n); [discriminate|].
  destruct (_ && _); [discriminate|].
  assert (Hv' : Forall vbyte v) by exact (vbyte_of _ _ ng_value_vbyte Hv).
  destruct (ng_regular_kok n v Hnb Hne Hv') as [Hk Hl].
  destruct (bytes_eqb n s_content_length) eqn:Ecl; rewrite env_cl_eq in Ecl.
  - destruct (e_cl st) as [k|] eqn:Ek; [discriminate|].
    destruct (digits v) eqn:Hd; [|discriminate].
    assert (Hu : has_uscore n = false) by (apply bytes_eqb_eq in Ecl; subst n; reflexivity).
    rewrite Hu in E. injection E as <-. cbn [e_out e_cl with_dis]. split.
    + apply Forall_app; split; [exact Ho|constructor; [exact Hk|constructor]].
    + apply (cl_inv_add (e_out st) None); [exact Hc|exact Hl| |].
      * intros _. split; [reflexivity|split; [exact Hd|reflexivity]].
      * intros E'. rewrite Ecl in E'. discriminate E'.
  - assert (Hadd : cl_inv (e_out st ++ [(n, v)]) (e_cl st)).
    { apply (cl_inv_add (e_out st) (e_cl st)); [exact Hc|exact Hl| |reflexivity]. intros E'. rewrite Ecl in E'. discriminate E'. }
    destruct (has_uscore n); [destruct ua; try discriminate E|]; injection E as <-; cbn [e_out e_cl with_dis];
      (split; [|assumption]); first [exact Ho | apply Forall_app; split; [exact Ho|constructor; [exact Hk|constructor]]].
Qed.

Lemma eh2_fields_inv ua fs st st' : h2_fields ua fs st = Some st' -> inve st -> inve st'.
Proof.
  revert st. induction fs as [|f fs IH]; intros st E I; cbn [h2_fields] in E.
  - injection E as <-. exact I.
  - destruct (h2_field ua f st) as [s1|] eqn:E1; [|discriminate].
    exact (IH s1 E (eh2_field_inv ua f st s1 E1 I)).
Qed.

Lemma env_h2_out ua body hs m p a fs cl : env_h2 ua body hs = EReq m p a fs cl -> env_rd_out m a fs cl.
Proof.
  unfold env_h2. intros E.
  destruct (h2_fields ua hs est0) as [st|] eqn:Ef; [|discriminate].
  destruct (eh2_fields_inv ua hs est0 st Ef (conj (Forall_nil _) eq_refl)) as [Ho Hc].
  destruct (e_meth st) as [m0|]; [|discriminate].
  destruct (bytes_eqb m0 s_connect) eqn:Ec.
  { destruct (e_schm st), (e_path st), (e_auth st); discriminate. }
  destruct (e_schm st), (e_path st) as [p0|], (e_auth st) as [a0|]; try discriminate.
  destruct (negb _); [discriminate|]. destruct (negb body && _); [discriminate|].
  destruct (hcm_out _ _ _ _ _ _ _ _ _ _ E) as (-> & -> & -> & -> & -> & Hm & Ha & Ht).
  repeat split; assumption.
Qed.

(** *** HTTP/3 *)

Definition invq (st : qst) : Prop := Forall kok (q_out st) /\ cl_inv (q_out st) (q_cl st).

Lemma eh3_field_inv ua f st st' : EnvoyH2.h3_field ua f st = Some st' -> invq st -> invq st'.
Proof.
  destruct f as [n v]. unfold EnvoyH2.h3_field. intros E [Ho Hc].
  destruct (Nat.eqb (length n) 0) eqn:Hn0; [discriminate|].
  destruct (q_value_ok v) eqn:Hv; cbn [negb] in E; [|discriminate].
  destruct (is_pseudo_n n).
  { repeat match type of E with
           | context [if ?c then _ else _] => destruct c; try discriminate E
           | context [match ?x with Some _ => _ | None => _ end] => destruct x; try discriminate E
           end;
      try (injection E as <-; split; assumption). }
  destruct (q_name_ok n) eqn:Hn; cbn [negb] in E; [|discriminate].
  cbv zeta in E.
  assert (Hne : n <> []) by (intros ->; discriminate Hn0).
  assert (Hv' : Forall vbyte v) by exact (vbyte_of _ _ q_value_vbyte Hv).
  destruct (ng_regular_kok n v Hn Hne Hv') as [Hk Hl].
  destruct (bytes_eqb n s_host).
  { destruct (q_set_auth v _); [injection E as <-; split; assumption|discriminate]. }
  destruct (bytes_eqb n s_content_length) eqn:Ecl; rewrite env_cl_eq in Ecl.
  - destruct (q_cl st) eqn:Ek; [discriminate|]. destruct (digits v) eqn:Hd; [|discriminate].
    injection E as <-. cbn [q_out q_cl]. split.
    + apply Forall_app; split; [exact Ho|constructor; [exact Hk|constructor]].
    + apply (cl_inv_add (q_out st) None); [exact Hc|exact Hl| |].
      * intros _. split; [reflexivity|split; [exact Hd|reflexivity]].
      * intros E'. rewrite Ecl in E'. discriminate E'.
  - destruct (_ && _); [discriminate|]. destruct (ng_forbidden n); [discriminate|].
    destruct (_ && _); [discriminate|].
    destruct (_ || _); [injection E as <-; split; assumption|].
    injection E as <-. cbn [q_out q_cl]. split.
    + apply Forall_app; split; [exact Ho|constructor; [exact Hk|constructor]].
    + apply (cl_inv_add (q_out st) (q_cl st)); [exact Hc|exact Hl| |reflexivity].
      intros E'. rewrite Ecl in E'. discriminate E'.
Qed.

Lemma eh3_fields_inv ua fs st st' : EnvoyH2.h3_fields ua fs st = Some st' -> invq st -> invq st'.
Proof.
  revert st. induction fs as [|f fs IH]; intros st E I; cbn [EnvoyH2.h3_fields] in E.
  - injection E as <-. exact I.
  - destruct (EnvoyH2.h3_field ua f st) as [s1|] eqn:E1; [|discriminate].
    exact (IH s1 E (eh3_field_inv ua f st s1 E1 I)).
Qed.

Lemma env_h3_out ua fin hs m p a fs cl : env_h3 ua fin hs = EReq m p a fs cl -> env_rd_out m a fs cl.
Proof.
  unfold env_h3. intros E.
  destruct (negb _); [discriminate|].
  destruct (EnvoyH2.h3_fields ua hs qst0) as [st|] eqn:Ef; [|discriminate].
  destruct (eh3_fields_inv ua hs qst0 st Ef (conj (Forall_nil _) eq_refl)) as [Ho Hc].
  destruct (q_meth st) as [m0|]; [|discriminate].
  destruct (bytes_eqb m0 s_connect) eqn:Ec.
  { destruct (q_schm st), (q_path st), (q_auth st); try discriminate. destruct (q_extra st); discriminate. }
  destruct (q_schm st), (q_path st) as [p0|], (q_auth st) as [a0|]; try discriminate.
  cbv zeta in E.
  destruct (_ || _ || _); [discriminate|]. destruct (fin && _); [discriminate|].
  destruct (hcm_out _ _ _ _ _ _ _ _ _ _ E) as (-> & -> & -> & -> & -> & Hm & Ha & Ht).
  repeat split; assumption.
Qed.

(** *** The HTTP/1.1 write *)

Definition env_rd_ok {A} (rd : A -> eres) : Prop :=
  forall x m p a fs cl, rd x = EReq m p a fs cl -> env_rd_out m a fs cl.

Lemma env_h2_rd_ok ua : env_rd_ok (fun x : bool * list field => env_h2 ua (fst x) (snd x)).
Proof. intros x m p a fs cl E. exact (env_h2_out _ _ _ _ _ _ _ _ E). Qed.

Lemma env_h3_rd_ok ua : env_rd_ok (fun x : bool * list field => env_h3 ua (fst x) (snd x)).
Proof. intros x m p a fs cl E. exact (env_h3_out _ _ _ _ _ _ _ _ E). Qed.

(** As for HAProxy: a target that is a path (or the asterisk of
    OPTIONS), and one valid Host, checked on the write. *)
Definition env_side (w : qwrite) : bool :=
  ((matchb request_target (qw_t w) && target_ok strict (qw_m w) (qw_t w)) || slash_safe (qw_t w))
  && host_ok 1 (map trimf (qw_fs w)).

(** Envoy as the HTTP/2 or HTTP/3 front end: a request [rd] accepted,
    written by [RequestEncoderImpl] with Host the [:authority], the
    target the [:path], configured additions [ex] that are not framing
    fields, names [ns] removed, and the "content to come" flag [open].
    The content is the DATA frames; a Content-Length passed on is their
    length (the stream is reset otherwise). *)
Definition env_v2_front {A} (rd : A -> eres) (w : qwrite) : Prop :=
  exists x m p a fs cl ns ex bodiless open part body,
    rd x = EReq m p a fs cl /\
    w = EnvoyPair.env_fwd a false ns ex bodiless open part m p fs body /\
    NgxTomcat.set_ok ex = true /\
    (forall k, cl = Some k -> length body = k) /\
    (EnvoyPair.env_chunk_out false open (EnvoyPair.env_fields0 a false ns ex fs) body = true ->
     concat (part body) = body) /\
    env_side w = true.

Definition env_h2_front (ua : uact) : qwrite -> Prop :=
  env_v2_front (fun x : bool * list field => env_h2 ua (fst x) (snd x)).
Definition env_h3_front (ua : uact) : qwrite -> Prop :=
  env_v2_front (fun x : bool * list field => env_h3 ua (fst x) (snd x)).

Lemma ctl_flr f : field_ok_ctl f = true -> flr_ok f = true.
Proof. destruct f as [n v]. unfold field_ok_ctl, flr_ok. cbn [fst snd]. rewrite !andb_true_iff. tauto. Qed.

Lemma chunk_out_trim upg te f0 body :
  EnvoyPair.env_chunk_out upg te (map trimf f0) body = EnvoyPair.env_chunk_out upg te f0 body.
Proof. unfold EnvoyPair.env_chunk_out. rewrite fv_trim. destruct (field_values _ f0); reflexivity. Qed.

Lemma host_kok_env a : Forall vbyte a -> kok (host_hdr a).
Proof. intros H. split; [reflexivity|exact H]. Qed.

Lemma digits_cl v : digits v = true -> matchb content_length v = true /\ trim v = v.
Proof.
  unfold digits. rewrite andb_true_iff. intros [Hne Hd]. split.
  - unfold content_length. apply (plus_forallb _ H2Msg.is_digit); [exact digit_of_is_digit| |exact Hd].
    intros ->. discriminate Hne.
  - apply trim_nows. apply Forall_forall. intros b Hb. pose proof (proj1 (forallb_forall _ _) Hd b Hb) as H.
    revert H. destruct b; vm_compute; intros H; first [discriminate H | reflexivity].
Qed.

Theorem env_v2_front_ws {A} (rd : A -> eres) w : env_rd_ok rd -> env_v2_front rd w -> qw_ok_ws w.
Proof.
  intros Hrd (x & m & p & a & fs & cl & ns & ex & bodiless & open & part & body & Er & -> & Hset & Hbody & Hpart & Hs).
  destruct (Hrd _ _ _ _ _ _ Er) as (Hm & Hc & Hav & Hat & Hk & Hcl).
  set (hidden := EnvoyPair.env_hidden false ++ ns).
  assert (Hk' : Forall (hk hidden) fs) by (eapply Forall_impl; [|exact Hk]; intros f Hf; right; exact Hf).
  destruct (drop_hk_ok hidden fs eq_refl Hk') as [Hd1 Hd2].
  destruct (kok_field_ok (host_hdr a) (host_kok_env a Hav) eq_refl) as [Hh1 Hh2].
  assert (Hht : trimf (host_hdr a) = host_hdr a) by (unfold trimf, host_hdr; cbn [fst snd]; rewrite Hat; reflexivity).
  rewrite Hht in Hh1.
  assert (Hset' := Hset). unfold NgxTomcat.set_ok in Hset'. apply andb_true_iff in Hset' as [Hex _].
  unfold env_side in Hs. rewrite andb_true_iff in Hs. destruct Hs as [Ht Hh].
  cbn [EnvoyPair.env_fwd qw_m qw_t qw_fs] in Ht, Hh.
  set (f0 := EnvoyPair.env_fields0 a false ns ex fs) in *.
  set (f0' := EnvoyPair.env_fields0 a false ns ex (map trimf fs)).
  assert (E0 : f0' = map trimf f0) by (apply env_fields0_trim; assumption).
  apply qw_ok_ws_of_trim.
  - rewrite <- env_fwd_trim by assumption. apply env_fwd_dev; [|discriminate|].
    2:{ fold f0'. rewrite E0, chunk_out_trim. exact Hpart. }
    split.
    + fold f0'. rewrite !andb_true_iff. repeat split.
      * exact Hm.
      * exact Ht.
      * rewrite Hc. reflexivity.
      * unfold f0', EnvoyPair.env_fields0. cbn [forallb]. rewrite Hh1, forallb_app, Hex.
        unfold hidden in Hd1. rewrite Hd1. reflexivity.
      * rewrite E0. unfold EnvoyPair.env_fields in Hh. fold f0 in Hh.
        repeat match type of Hh with context [if ?c then _ else _] => destruct c end;
          rewrite ?map_app in Hh; cbn [map] in Hh; rewrite ?host_ok_app in Hh by reflexivity; exact Hh.
      * exact Hset.
    + fold f0'. unfold f0'. rewrite (EnvoyPair.fv0_cl _ _ _ _ _ Hset).
      destruct (existsb _ _); [exact I|]. rewrite fv_trim.
      unfold cl_inv in Hcl.
      destruct (field_values Grammar.s_content_length fs) as [|v [|v' r]]; [exact I| |destruct Hcl].
      destruct Hcl as [Hd ->]. destruct (digits_cl v Hd) as [Hv Htv]. cbn [map]. rewrite Htv.
      split; [exact Hv|apply Hbody; reflexivity].
  - unfold EnvoyPair.env_fwd, EnvoyPair.env_fields. cbn [qw_fs]. fold f0.
    assert (Hf0 : forallb flr_ok f0 = true).
    { unfold f0, EnvoyPair.env_fields0. cbn [forallb]. rewrite Hh2, forallb_app.
      replace (forallb flr_ok ex) with true
        by (symmetry; apply forallb_forall; intros e He; apply ctl_flr; exact (proj1 (forallb_forall _ _) Hex e He)).
      unfold hidden in Hd2. rewrite Hd2. reflexivity. }
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      rewrite ?forallb_app, Hf0; reflexivity.
Qed.

(** *** Pair theorems *)

Theorem pair_v2_env_ngx {A} (rd : A -> eres) lim fuel ws : env_rd_ok rd ->
  Forall (env_v2_front rd) ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hrd H. apply (be_stream_prefix_on qw_ok_ws); [apply faithful_ws_ngx|].
  eapply Forall_impl; [|exact H]. intros w. exact (env_v2_front_ws rd w Hrd).
Qed.

Theorem pair_v2_env_hap {A} (rd : A -> eres) fuel ws : env_rd_ok rd ->
  Forall (env_v2_front rd) ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hrd H. apply (be_stream_prefix_on qw_ok_ws); [apply faithful_ws_hap|].
  eapply Forall_impl; [|exact H]. intros w. exact (env_v2_front_ws rd w Hrd).
Qed.

Theorem pair_v2_env_rfc {A} (rd : A -> eres) q fuel ws : env_rd_ok rd ->
  Forall (fun w => env_v2_front rd w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hrd H. apply (be_stream_prefix_on qw_ok_ws_rt); [apply faithful_ws_spec|].
  eapply Forall_impl; [|exact H]. intros w [Hw Ht]. exact (conj (env_v2_front_ws rd w Hrd Hw) Ht).
Qed.

Theorem pair_v2_env_tomcat {A} (rd : A -> eres) be fuel ws : env_rd_ok rd -> NgxTomcat.tomcat_be be ->
  Forall (fun w => env_v2_front rd w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hrd Hb H. apply (Expect.be_stream_prefix_close qw_ok_ws_rt); [apply tomcat_faithful_ws; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w [Hw Ht]. exact (conj (env_v2_front_ws rd w Hrd Hw) Ht).
Qed.

Theorem pair_v2_env_abort_rfc {A} (rd : A -> eres) q fuel ws w a s : env_rd_ok rd ->
  Forall (fun w => env_v2_front rd w /\ rt_target w = true) ws ->
  env_v2_front rd w -> rt_target w = true -> qw_bytes w = a ++ s -> s <> [] ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws ++ a) = map qw_view (firstn k ws).
Proof.
  intros Hrd Hws Hw Ht Ha Hs.
  apply (EnvoyPair.abort_then_close_on qw_ok_ws_rt q fuel ws w a s (faithful_ws_spec q)).
  - eapply Forall_impl; [|exact Hws]. intros w' [Hw' Ht']. exact (conj (env_v2_front_ws rd w' Hrd Hw') Ht').
  - exact (conj (env_v2_front_ws rd w Hrd Hw) Ht).
  - exact Ha.
  - exact Hs.
Qed.

Corollary pair_h2_env_ngx ua lim fuel ws : Forall (env_h2_front ua) ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_env_ngx, env_h2_rd_ok. Qed.

Corollary pair_h3_env_ngx ua lim fuel ws : Forall (env_h3_front ua) ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_env_ngx, env_h3_rd_ok. Qed.

Corollary pair_h2_env_hap ua fuel ws : Forall (env_h2_front ua) ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_env_hap, env_h2_rd_ok. Qed.

Corollary pair_h3_env_hap ua fuel ws : Forall (env_h3_front ua) ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_env_hap, env_h3_rd_ok. Qed.

Corollary pair_h2_env_rfc ua q fuel ws : Forall (fun w => env_h2_front ua w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_env_rfc, env_h2_rd_ok. Qed.

Corollary pair_h3_env_rfc ua q fuel ws : Forall (fun w => env_h3_front ua w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_env_rfc, env_h3_rd_ok. Qed.

Corollary pair_h2_env_tomcat ua be fuel ws : NgxTomcat.tomcat_be be ->
  Forall (fun w => env_h2_front ua w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_env_tomcat, env_h2_rd_ok. Qed.

Corollary pair_h3_env_tomcat ua be fuel ws : NgxTomcat.tomcat_be be ->
  Forall (fun w => env_h3_front ua w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_env_tomcat, env_h3_rd_ok. Qed.
End Env.
