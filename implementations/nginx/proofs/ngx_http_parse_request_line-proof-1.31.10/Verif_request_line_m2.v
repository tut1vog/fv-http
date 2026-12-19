(** * VST proof of ngx_http_parse_request_line, part 8: [sw_method], the
    methods of 6, 7, 8 and 9 letters. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecRequestLine VerifLib ngx_http_parse_request_line
  Verif_request_line_defs Verif_request_line_m.

Section Lens.
Context {Espec : OracleKind}.
Variables (shr shb shs shu : share) (r b buf : val) (s : list byte) (cap pos : Z)
          (m0 : st) (fx : fixed) (gv : globals) (F : mpred).
Local Notation n := (Zlength s).
Local Notation Delta0 := (func_tycontext f_ngx_http_parse_request_line Vprog Gprog nil).
Local Notation fnret := (FNRET shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation premp := (fun P => PREMP P shr shs r b buf m0 fx gv F).
Local Notation brkm := (BRKM shr shs r b buf m0 fx gv F).
(** After a piece of the chain: on to the code after the chain, with no
    method recognised, or [break]. *)
Local Notation mpost k m1 a xs :=
  (SWP (premp (method_of xs = None) k m1 a xs 2) (brkm k (mres m1 xs) a xs) fnret).

Hypothesis Wshr : writable_share shr.
Hypothesis Rshs : readable_share shs.
Hypothesis FCb : field_compatible (tarray tuchar n) [] buf.

Ltac start_len :=
  assert (Pbuf : isptr buf) by (destruct FCb; auto);
  unfold PREMP, SWP, FNRET, rl_post_f; m_simpl.

Lemma m_len6 k m1 a x0 x1 x2 x3 x4 x5 :
  0 <= x0 <= 255 -> 0 <= x1 <= 255 -> 0 <= x2 <= 255 -> 0 <= x3 <= 255 -> 0 <= x4 <= 255 ->
  0 <= x5 <= 255 ->
  semax Delta0 (premp True k m1 a [x0; x1; x2; x3; x4; x5] 2) m_b6
    (mpost k m1 a [x0; x1; x2; x3; x4; x5]).
Proof.
  intros R0 R1 R2 R3 R4 R5.
  assert (HR : RRM (mres m1 [x0; x1; x2; x3; x4; x5])) by exact I.
  start_len. unfold m_b6. abbreviate_semax. Intros.
  mload.
  cmp_steps (x0 =? 68) [(x1, 69); (x2, 76); (x3, 69); (x4, 84); (x5, 69)].
  forward_if.
  { bool_branch. forward. mcont (set_q (set_method m1 M_DELETE) QSpUri). }
  bool_branch.
  mload.
  cmp_steps (x0 =? 85) [(x1, 78); (x2, 76); (x3, 79); (x4, 67); (x5, 75)].
  forward_if.
  { bool_branch. forward. mcont (set_q (set_method m1 M_UNLOCK) QSpUri). }
  bool_branch.
  mcont_none.
Qed.

(** Seven letters: OPTIONS, then CONNECT, without [break] in between;
    CONNECT also sets [state = sw_spaces_before_host]. *)
Lemma m_len7 k m1 a x0 x1 x2 x3 x4 x5 x6 :
  0 <= x0 <= 255 -> 0 <= x1 <= 255 -> 0 <= x2 <= 255 -> 0 <= x3 <= 255 -> 0 <= x4 <= 255 ->
  0 <= x5 <= 255 -> 0 <= x6 <= 255 ->
  semax Delta0 (premp True k m1 a [x0; x1; x2; x3; x4; x5; x6] 2) m_b7
    (mpost k m1 a [x0; x1; x2; x3; x4; x5; x6]).
Proof.
  intros R0 R1 R2 R3 R4 R5 R6.
  assert (HR : RRM (mres m1 [x0; x1; x2; x3; x4; x5; x6])) by exact I.
  start_len. unfold m_b7. abbreviate_semax. Intros.
  mload.
  cmp_steps (x0 =? 79) [(x1, 80); (x2, 84); (x3, 73); (x4, 79); (x5, 78); (x6, 83)].
  split_cmp EO.
  - (* OPTIONS *)
    forward_if (premp True k (set_method m1 M_OPTIONS) a [x0; x1; x2; x3; x4; x5; x6] 2).
    { forward. to_premp. }
    { dead_branch. }
    unfold PREMP; m_simpl. Intros.
    mload.
    cmp_steps (x0 =? 67) [(x1, 79); (x2, 78); (x3, 78); (x4, 69); (x5, 67); (x6, 84)].
    forward_if (premp True k (set_method m1 M_OPTIONS) a [x0; x1; x2; x3; x4; x5; x6] 2).
    { bool_branch. exfalso. zhyps. lia. }
    { forward. to_premp. }
    unfold PREMP; m_simpl. Intros.
    mcont (set_q (set_method m1 M_OPTIONS) QSpUri).
  - forward_if (premp True k m1 a [x0; x1; x2; x3; x4; x5; x6] 2).
    { dead_branch. }
    { forward. to_premp. }
    unfold PREMP; m_simpl. Intros.
    mload.
    cmp_steps (x0 =? 67) [(x1, 79); (x2, 78); (x3, 78); (x4, 69); (x5, 67); (x6, 84)].
    split_cmp EC.
    + (* CONNECT *)
      forward_if (premp True k (set_method m1 M_CONNECT) a [x0; x1; x2; x3; x4; x5; x6] 6).
      { forward. forward. to_premp. }
      { dead_branch. }
      unfold PREMP; m_simpl. Intros.
      mcont (set_q (set_method m1 M_CONNECT) QSpHost).
    + forward_if (premp True k m1 a [x0; x1; x2; x3; x4; x5; x6] 2).
      { dead_branch. }
      { forward. to_premp. }
      unfold PREMP; m_simpl. Intros.
      mcont_none.
Qed.

Lemma m_len8 k m1 a x0 x1 x2 x3 x4 x5 x6 x7 :
  0 <= x0 <= 255 -> 0 <= x1 <= 255 -> 0 <= x2 <= 255 -> 0 <= x3 <= 255 -> 0 <= x4 <= 255 ->
  0 <= x5 <= 255 -> 0 <= x6 <= 255 -> 0 <= x7 <= 255 ->
  semax Delta0 (premp True k m1 a [x0; x1; x2; x3; x4; x5; x6; x7] 2) m_b8
    (mpost k m1 a [x0; x1; x2; x3; x4; x5; x6; x7]).
Proof.
  intros R0 R1 R2 R3 R4 R5 R6 R7.
  assert (HR : RRM (mres m1 [x0; x1; x2; x3; x4; x5; x6; x7])) by exact I.
  start_len. unfold m_b8. abbreviate_semax. Intros.
  mload.
  cmp_steps (x0 =? 80) [(x1, 82); (x2, 79); (x3, 80); (x4, 70); (x5, 73); (x6, 78); (x7, 68)].
  split_cmp EP.
  - forward_if (premp True k (set_method m1 M_PROPFIND) a [x0; x1; x2; x3; x4; x5; x6; x7] 2).
    { forward. to_premp. }
    { dead_branch. }
    unfold PREMP; m_simpl. Intros.
    mcont (set_q (set_method m1 M_PROPFIND) QSpUri).
  - forward_if (premp True k m1 a [x0; x1; x2; x3; x4; x5; x6; x7] 2).
    { dead_branch. }
    { forward. to_premp. }
    unfold PREMP; m_simpl. Intros.
    mcont_none.
Qed.

Lemma m_len9 k m1 a x0 x1 x2 x3 x4 x5 x6 x7 x8 :
  0 <= x0 <= 255 -> 0 <= x1 <= 255 -> 0 <= x2 <= 255 -> 0 <= x3 <= 255 -> 0 <= x4 <= 255 ->
  0 <= x5 <= 255 -> 0 <= x6 <= 255 -> 0 <= x7 <= 255 -> 0 <= x8 <= 255 ->
  semax Delta0 (premp True k m1 a [x0; x1; x2; x3; x4; x5; x6; x7; x8] 2) m_b9
    (mpost k m1 a [x0; x1; x2; x3; x4; x5; x6; x7; x8]).
Proof.
  intros R0 R1 R2 R3 R4 R5 R6 R7 R8.
  assert (HR : RRM (mres m1 [x0; x1; x2; x3; x4; x5; x6; x7; x8])) by exact I.
  start_len. unfold m_b9. abbreviate_semax. Intros.
  mload.
  cmp_steps (x0 =? 80)
    [(x1, 82); (x2, 79); (x3, 80); (x4, 80); (x5, 65); (x6, 84); (x7, 67); (x8, 72)].
  split_cmp EP.
  - forward_if
      (premp True k (set_method m1 M_PROPPATCH) a [x0; x1; x2; x3; x4; x5; x6; x7; x8] 2).
    { forward. to_premp. }
    { dead_branch. }
    unfold PREMP; m_simpl. Intros.
    mcont (set_q (set_method m1 M_PROPPATCH) QSpUri).
  - forward_if (premp True k m1 a [x0; x1; x2; x3; x4; x5; x6; x7; x8] 2).
    { dead_branch. }
    { forward. to_premp. }
    unfold PREMP; m_simpl. Intros.
    mcont_none.
Qed.

End Lens.
