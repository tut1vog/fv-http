(** * VST proof of ngx_http_parse_request_line, part 5: the states after the
    URI ([sw_http_09], [sw_http_HTTP], [sw_minor_digit],
    [sw_spaces_after_digit], [sw_almost_done]). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecRequestLine VerifLib ngx_http_parse_request_line
  Verif_request_line_defs.

Section Cases.
Context {Espec : OracleKind}.
Variables (shr shb shs shu : share) (r b buf : val) (s : list byte) (cap pos : Z)
          (m0 : st) (fx : fixed) (gv : globals).
Local Notation n := (Zlength s).
Local Notation bs := (bytes s).
Local Notation Delta0 := (func_tycontext f_ngx_http_parse_request_line Vprog Gprog nil).
Local Notation fnret := (FNRET shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation preg := (PREG shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation brka := (BRKA shr shb shs shu r b buf s cap pos m0 fx gv).

Hypothesis Wshr : writable_share shr.
Hypothesis Wshb : writable_share shb.
Hypothesis Rshs : readable_share shs.
Hypothesis Rshu : readable_share shu.
Hypothesis FCb : field_compatible (tarray tuchar n) [] buf.
Hypothesis Hcap : n <= cap.
Hypothesis Hcap0 : 0 < cap.

Ltac start_case :=
  intros Hk Hkn Hc Hsafe Hq Hstop;
  assert (Pbuf : isptr buf) by (destruct FCb; auto);
  use_safe Hsafe;
  unfold SWP, PREG, FNRET, rl_post_f; rl_simpl.

Ltac jd md := jump_done constr:(DONEA shr shb shs shu r b buf s cap pos m0 fx gv) md.

Lemma case_http_09 k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QHttp09 ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 16) cs_http_09 (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_http_09. abbreviate_semax.
  forward_if (brka k (step bs k m c)).
  - (* ' ' *) cont m.
  - (* CR *) forward. norm16. forward. cont (set_q (set_minor m 9) QAlmost).
  - (* LF *) forward. norm16. jd (set_minor m 9).
  - (* 'H' *) forward. forward. cont (set_q (set_hp m (PAt k)) QH).
  - stop (RErr INVALID_REQUEST m).
  - after_inner.
Qed.

Lemma case_http_HTTP k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QHTTP ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 20) cs_http_HTTP (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_http_HTTP. abbreviate_semax.
  forward_if (brka k (step bs k m c)).
  - (* '/' *)
    forward.
    destruct (Z.eq_dec (s_method m) M_CONNECT) as [Em|Em].
    + forward_if (preg k (set_ue (set_us m (PAt k)) (PAt (k + 1))) 47 20).
      * forward. forward. unfold PREG. rl_simpl.
        rewrite ?add_pi_buf by (auto; rep_lia). entailer!!.
      * exfalso; zhyps; unfold M_CONNECT in Em; lia.
      * unfold PREG. rl_simpl. forward.
        cont (set_q (set_ue (set_us m (PAt k)) (PAt (k + 1))) QFirstMajor).
    + forward_if (preg k m 47 20).
      * exfalso; zhyps; unfold M_CONNECT in Em; lia.
      * forward. unfold PREG. rl_simpl. entailer!!.
      * unfold PREG. rl_simpl. forward. cont (set_q m QFirstMajor).
  - stop (RErr INVALID_REQUEST m).
  - after_inner.
Qed.

Lemma case_minor k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QMinor ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 24) cs_minor (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_minor. abbreviate_semax.
  forward_if.
  { forward. cont (set_q m QAlmost). }
  forward_if.
  { jd m. }
  forward_if.
  { forward. cont (set_q m QSpAfterDigit). }
  fb ((c <? 48) || (57 <? c))%bool.
  forward_if.
  { bool_branch. stop (RErr INVALID_REQUEST m). }
  bool_branch.
  load16.
  forward_if.
  { stop (RErr INVALID_REQUEST m). }
  load16. zhyps. forward. norm16.
  cont (set_minor m (s_minor m * 10 + (c - 48))).
Qed.

Lemma case_sp_after_digit k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QSpAfterDigit ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 25) cs_sp_after_digit (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_sp_after_digit. abbreviate_semax.
  forward_if (brka k (step bs k m c)).
  - (* ' ' *) cont m.
  - (* CR *) forward. cont (set_q m QAlmost).
  - (* LF *) jd m.
  - stop (RErr INVALID_REQUEST m).
  - after_inner.
Qed.

Lemma case_almost k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QAlmost ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 26) cs_almost (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_almost. abbreviate_semax.
  specialize (Hal Hq).
  forward. rewrite sub_pi_buf by (auto; rep_lia).
  forward_if (brka k (step bs k m c)).
  - (* LF *) jd (set_re m (PAt (k - 1))).
  - stop (RErr INVALID_REQUEST (set_re m (PAt (k - 1)))).
Qed.

End Cases.
