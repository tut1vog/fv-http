(** * VST proof of ngx_http_parse_request_line, part 4: the three URI
    states ([sw_after_slash_in_uri], [sw_check_uri], [sw_uri]), each with a
    [goto done]. *)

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

Lemma case_uri k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QUri ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 15) cs_uri (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_uri. abbreviate_semax.
  usual_if c Hc.
  { cont m. }
  forward_if (brka k (step bs k m c)).
  - (* ' ' *) forward. forward. cont (set_q (set_ue m (PAt k)) QHttp09).
  - (* CR *) forward. forward. norm16. forward.
    cont (set_q (set_minor (set_ue m (PAt k)) 9) QAlmost).
  - (* LF *) forward. forward. norm16.
    jd (set_minor (set_ue m (PAt k)) 9).
  - (* '#' *) forward. cont (set_cx m).
  - (* default *)
    fb ((c <? 32) || (c =? 127))%bool.
    forward_if.
    { bool_branch. stop (RErr INVALID_REQUEST m). }
    bool_branch. cont m.
  - after_inner.
Qed.

Lemma case_after_slash k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QAfterSlash ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 13) cs_after_slash (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_after_slash. abbreviate_semax.
  usual_if c Hc.
  { forward. cont (set_q m QCheckUri). }
  forward_if (brka k (step bs k m c)).
  - (* ' ' *) forward. forward. cont (set_q (set_ue m (PAt k)) QHttp09).
  - (* CR *) forward. forward. norm16. forward.
    cont (set_q (set_minor (set_ue m (PAt k)) 9) QAlmost).
  - (* LF *) forward. forward. norm16.
    jd (set_minor (set_ue m (PAt k)) 9).
  - (* '.' *) forward. forward. cont (set_q (set_cx m) QUri).
  - (* '%' *) forward. forward. cont (set_q (set_qu m) QUri).
  - (* '/' *) forward. forward. cont (set_q (set_cx m) QUri).
  - (* '?' *) forward. forward. cont (set_q (set_as m (PAt (k + 1))) QUri).
  - (* '#' *) forward. forward. cont (set_q (set_cx m) QUri).
  - (* '+' *) forward. cont (set_pl m).
  - (* default *)
    fb ((c <? 32) || (c =? 127))%bool.
    forward_if.
    { bool_branch. stop (RErr INVALID_REQUEST m). }
    bool_branch. forward. cont (set_q m QCheckUri).
  - after_inner.
Qed.

Lemma case_check_uri k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QCheckUri ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 14) cs_check_uri (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_check_uri. abbreviate_semax.
  usual_if c Hc.
  { cont m. }
  forward_if (brka k (step bs k m c)).
  - (* '/' *) forward. forward. cont (set_q (set_ux m PNull) QAfterSlash).
  - (* '.' *) forward. cont (set_ux m (PAt (k + 1))).
  - (* ' ' *) forward. forward. cont (set_q (set_ue m (PAt k)) QHttp09).
  - (* CR *) forward. forward. norm16. forward.
    cont (set_q (set_minor (set_ue m (PAt k)) 9) QAlmost).
  - (* LF *) forward. forward. norm16.
    jd (set_minor (set_ue m (PAt k)) 9).
  - (* '%' *) forward. forward. cont (set_q (set_qu m) QUri).
  - (* '?' *) forward. forward. cont (set_q (set_as m (PAt (k + 1))) QUri).
  - (* '#' *) forward. forward. cont (set_q (set_cx m) QUri).
  - (* '+' *) forward. cont (set_pl m).
  - (* default *)
    fb ((c <? 32) || (c =? 127))%bool.
    forward_if.
    { bool_branch. stop (RErr INVALID_REQUEST m). }
    bool_branch. cont m.
  - after_inner.
Qed.

End Cases.
