(** * VST proof of ngx_http_parse_request_line, part 2: the states without
    [goto done] and without fall-through. *)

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

Lemma case_start k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QStart ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 0) cs_start (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_start. abbreviate_semax.
  forward.
  fb ((c =? 13) || (c =? 10))%bool.
  forward_if.
  { bool_branch. cont (set_rs m (PAt k)). }
  bool_branch.
  fb ((c <? 65) || (90 <? c))%bool.
  fb (((c <? 65) || (90 <? c)) && negb (c =? 95))%bool.
  fb (((c <? 65) || (90 <? c)) && negb (c =? 95) && negb (c =? 45))%bool.
  forward_if.
  { bool_branch. stop (RErr INVALID_METHOD (set_rs m (PAt k))). }
  bool_branch. forward.
  cont (set_q (set_rs m (PAt k)) QMethod).
Qed.

Lemma case_sp_uri k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QSpUri ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 2) cs_sp_uri (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_sp_uri. abbreviate_semax.
  forward_if.
  { forward. forward. cont (set_q (set_us m (PAt k)) QAfterSlash). }
  fwd_lor c Hc.
  fb ((97 <=? Z.lor c 32) && (Z.lor c 32 <=? 122))%bool.
  forward_if.
  { alpha_branch c Hc. forward. forward. cont (set_q (set_ss m (PAt k)) QSchema). }
  alpha_branch c Hc.
  forward_if (brka k (step bs k m c)).
  - cont m.
  - stop (RErr INVALID_REQUEST m).
  - after_inner.
Qed.

Lemma case_schema k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QSchema ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 3) cs_schema (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_schema. abbreviate_semax.
  fwd_lor c Hc.
  fb ((97 <=? Z.lor c 32) && (Z.lor c 32 <=? 122))%bool.
  forward_if.
  { alpha_branch c Hc. cont m. }
  alpha_branch c Hc.
  fb ((48 <=? c) && (c <=? 57))%bool.
  fb (((48 <=? c) && (c <=? 57)) || (c =? 43))%bool.
  fb (((48 <=? c) && (c <=? 57)) || (c =? 43) || (c =? 45))%bool.
  fb (((48 <=? c) && (c <=? 57)) || (c =? 43) || (c =? 45) || (c =? 46))%bool.
  forward_if.
  { bool_branch. cont m. }
  bool_branch.
  forward_if (brka k (step bs k m c)).
  - forward. forward. cont (set_q (set_se m (PAt k)) QSchemaSl).
  - stop (RErr INVALID_REQUEST m).
  - after_inner.
Qed.

(** [switch (ch) { case x: state = q'; break; default: return 11; } break;] *)
Ltac one_char q' :=
  lazymatch goal with Hstop : STOP _ _ _ ?k ?rr, Hq : s_q ?m = _ |- _ =>
    forward_if (brka k rr);
    [ forward; cont (set_q m q') | stop (RErr INVALID_REQUEST m) | after_inner ]
  end.

Lemma case_schema_sl k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QSchemaSl ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 4) cs_schema_sl (SWP FF (brka k (step bs k m c)) fnret).
Proof. start_case. unfold cs_schema_sl. abbreviate_semax. one_char QSchemaSlSl. Qed.

Lemma case_schema_slsl k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QSchemaSlSl ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 5) cs_schema_slsl (SWP FF (brka k (step bs k m c)) fnret).
Proof. start_case. unfold cs_schema_slsl. abbreviate_semax. one_char QHostStart. Qed.

Lemma case_http_H k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QH ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 17) cs_http_H (SWP FF (brka k (step bs k m c)) fnret).
Proof. start_case. unfold cs_http_H. abbreviate_semax. one_char QHT. Qed.

Lemma case_http_HT k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QHT ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 18) cs_http_HT (SWP FF (brka k (step bs k m c)) fnret).
Proof. start_case. unfold cs_http_HT. abbreviate_semax. one_char QHTT. Qed.

Lemma case_http_HTT k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QHTT ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 19) cs_http_HTT (SWP FF (brka k (step bs k m c)) fnret).
Proof. start_case. unfold cs_http_HTT. abbreviate_semax. one_char QHTTP. Qed.

Lemma case_ip_lit k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QIpLit ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 10) cs_ip_lit (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_ip_lit. abbreviate_semax.
  fb ((48 <=? c) && (c <=? 57))%bool.
  forward_if.
  { bool_branch. cont m. }
  bool_branch.
  fwd_lor c Hc.
  fb ((97 <=? Z.lor c 32) && (Z.lor c 32 <=? 122))%bool.
  forward_if.
  { alpha_branch c Hc. cont m. }
  alpha_branch c Hc.
  (* ':', ']', four unreserved, eleven sub-delims, default *)
  forward_if (brka k (step bs k m c));
    [ cont m | forward; cont (set_q m QHostEnd)
    | cont m | cont m | cont m | cont m
    | cont m | cont m | cont m | cont m | cont m | cont m | cont m | cont m | cont m | cont m
    | cont m
    | stop (RErr INVALID_REQUEST m) | after_inner ].
Qed.

Lemma case_first_major k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QFirstMajor ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 21) cs_first_major (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_first_major. abbreviate_semax.
  fb ((c <? 49) || (57 <? c))%bool.
  forward_if.
  { bool_branch. stop (RErr INVALID_REQUEST m). }
  bool_branch.
  forward. norm16.
  load16.
  forward_if.
  { stop (RErr INVALID_VERSION (set_major m (c - 48))). }
  forward. cont (set_q (set_major m (c - 48)) QMajor).
Qed.

Lemma case_major k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QMajor ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 22) cs_major (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_major. abbreviate_semax.
  forward_if.
  { forward. cont (set_q m QFirstMinor). }
  fb ((c <? 48) || (57 <? c))%bool.
  forward_if.
  { bool_branch. stop (RErr INVALID_REQUEST m). }
  bool_branch.
  load16. forward. norm16.
  pose proof (Z.mod_pos_bound (s_major m * 10 + (c - 48)) 65536 ltac:(lia)) as Hmod.
  load16.
  forward_if.
  { stop (RErr INVALID_VERSION (set_major m ((s_major m * 10 + (c - 48)) mod 65536))). }
  cont (set_major m ((s_major m * 10 + (c - 48)) mod 65536)).
Qed.

Lemma case_first_minor k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QFirstMinor ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 23) cs_first_minor (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_first_minor. abbreviate_semax.
  fb ((c <? 48) || (57 <? c))%bool.
  forward_if.
  { bool_branch. stop (RErr INVALID_REQUEST m). }
  bool_branch. zhyps.
  forward. norm16. forward. cont (set_q (set_minor m (c - 48)) QMinor).
Qed.


End Cases.
