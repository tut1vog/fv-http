(** * VST proof of ngx_http_parse_request_line, part 7: [sw_method], the
    methods of 3, 4 and 5 letters, and the [if (p - m == ..)] step. *)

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

(** [if (p - m == L) .. else ..] *)
Lemma if_len k m1 a xs stv L Bthen Belse R :
  0 <= a <= k -> k <= n -> 0 <= L <= 100 ->
  semax Delta0 (premp (k - a = L) k m1 a xs stv) Bthen R ->
  semax Delta0 (premp (k - a <> L) k m1 a xs stv) Belse R ->
  semax Delta0 (premp True k m1 a xs stv)
    (Sifthenelse
       (Ebinop Oeq
          (Ebinop Osub (Etempvar _p (tptr tuchar)) (Etempvar _m (tptr tuchar)) tlong)
          (Econst_int (Int.repr L) tint) tint)
       Bthen Belse) R.
Proof.
  intros Ha Hk HL Hthen Helse.
  start_len. Intros.
  forward_if.
  { entailer!!. apply sameblock_buf; auto. }
  { match goal with H : typed_true _ _ |- _ => rewrite (len_test n) in H by (auto; lia);
      destruct (Z.eqb_spec (k - a) L) as [E|E]; [clear H | discriminate H] end.
    eapply semax_pre; [ | exact Hthen]. unfold PREMP; m_simpl. entailer!!. }
  { match goal with H : typed_false _ _ |- _ => rewrite (len_test n) in H by (auto; lia);
      destruct (Z.eqb_spec (k - a) L) as [E|E]; [discriminate H | clear H] end.
    eapply semax_pre; [ | exact Helse]. unfold PREMP; m_simpl. entailer!!. }
Qed.

Lemma m_len3 k m1 a x0 x1 x2 :
  0 <= x0 <= 255 -> 0 <= x1 <= 255 -> 0 <= x2 <= 255 ->
  semax Delta0 (premp True k m1 a [x0; x1; x2] 2) m_b3 (mpost k m1 a [x0; x1; x2]).
Proof.
  intros R0 R1 R2.
  assert (HR : RRM (mres m1 [x0; x1; x2])) by exact I.
  start_len. unfold m_b3. abbreviate_semax. Intros.
  mload.
  cmp_steps (x0 =? 71) [(x1, 69); (x2, 84)].
  forward_if.
  { bool_branch. forward. mcont (set_q (set_method m1 M_GET) QSpUri). }
  bool_branch.
  mload.
  cmp_steps (x0 =? 80) [(x1, 85); (x2, 84)].
  forward_if.
  { bool_branch. forward. mcont (set_q (set_method m1 M_PUT) QSpUri). }
  bool_branch.
  mcont_none.
Qed.

Lemma m_len5 k m1 a x0 x1 x2 x3 x4 :
  0 <= x0 <= 255 -> 0 <= x1 <= 255 -> 0 <= x2 <= 255 -> 0 <= x3 <= 255 -> 0 <= x4 <= 255 ->
  semax Delta0 (premp True k m1 a [x0; x1; x2; x3; x4] 2) m_b5
    (mpost k m1 a [x0; x1; x2; x3; x4]).
Proof.
  intros R0 R1 R2 R3 R4.
  assert (HR : RRM (mres m1 [x0; x1; x2; x3; x4])) by exact I.
  start_len. unfold m_b5. abbreviate_semax. Intros.
  mload.
  cmp_steps (x0 =? 77) [(x1, 75); (x2, 67); (x3, 79); (x4, 76)].
  forward_if.
  { bool_branch. forward. mcont (set_q (set_method m1 M_MKCOL) QSpUri). }
  bool_branch.
  mload.
  cmp_steps (x0 =? 80) [(x1, 65); (x2, 84); (x3, 67); (x4, 72)].
  forward_if.
  { bool_branch. forward. mcont (set_q (set_method m1 M_PATCH) QSpUri). }
  bool_branch.
  mload.
  cmp_steps (x0 =? 84) [(x1, 82); (x2, 65); (x3, 67); (x4, 69)].
  forward_if.
  { bool_branch. forward. mcont (set_q (set_method m1 M_TRACE) QSpUri). }
  bool_branch.
  mcont_none.
Qed.

(** Four letters: [if (m[1] == 'O')] POST, COPY, MOVE, LOCK (compared in
    bytes 0, 2, 3), [else] HEAD. *)
Lemma m_len4 k m1 a x0 x1 x2 x3 :
  0 <= x0 <= 255 -> 0 <= x1 <= 255 -> 0 <= x2 <= 255 -> 0 <= x3 <= 255 ->
  semax Delta0 (premp True k m1 a [x0; x1; x2; x3] 2) m_b4 (mpost k m1 a [x0; x1; x2; x3]).
Proof.
  intros R0 R1 R2 R3.
  assert (HR : RRM (mres m1 [x0; x1; x2; x3])) by exact I.
  start_len. unfold m_b4. abbreviate_semax. Intros.
  mload.
  forward_if (premp (method_of [x0; x1; x2; x3] = None) k m1 a [x0; x1; x2; x3] 2).
  { mload.
    cmp_steps (x0 =? 80) [(x2, 83); (x3, 84)].
    forward_if.
    { bool_branch. forward. mcont (set_q (set_method m1 M_POST) QSpUri). }
    bool_branch.
    mload.
    cmp_steps (x0 =? 67) [(x2, 80); (x3, 89)].
    forward_if.
    { bool_branch. forward. mcont (set_q (set_method m1 M_COPY) QSpUri). }
    bool_branch.
    mload.
    cmp_steps (x0 =? 77) [(x2, 86); (x3, 69)].
    forward_if.
    { bool_branch. forward. mcont (set_q (set_method m1 M_MOVE) QSpUri). }
    bool_branch.
    mload.
    cmp_steps (x0 =? 76) [(x2, 67); (x3, 75)].
    forward_if.
    { bool_branch. forward. mcont (set_q (set_method m1 M_LOCK) QSpUri). }
    bool_branch.
    mjoin_none. }
  { mload.
    cmp_steps (x0 =? 72) [(x1, 69); (x2, 65); (x3, 68)].
    forward_if.
    { bool_branch. forward. mcont (set_q (set_method m1 M_HEAD) QSpUri). }
    bool_branch.
    mjoin_none. }
  unfold PREMP; m_simpl. Intros.
  mcont_hn.
Qed.

End Lens.
