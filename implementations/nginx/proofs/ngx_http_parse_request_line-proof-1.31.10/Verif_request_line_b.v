(** * VST proof of ngx_http_parse_request_line, part 3: the host states,
    which fall through from one [case] into the next
    ([sw_spaces_before_host] -> [sw_host_start] -> [sw_host] -> [sw_host_end]),
    and [sw_port_start], which falls through into [sw_port]. *)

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
Local Notation pregp := (fun P => PREGP P shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation brka := (BRKA shr shb shs shu r b buf s cap pos m0 fx gv).

Hypothesis Wshr : writable_share shr.
Hypothesis Wshb : writable_share shb.
Hypothesis Rshs : readable_share shs.
Hypothesis Rshu : readable_share shu.
Hypothesis FCb : field_compatible (tarray tuchar n) [] buf.
Hypothesis Hcap : n <= cap.
Hypothesis Hcap0 : 0 < cap.

Ltac start_code :=
  assert (Pbuf : isptr buf) by (destruct FCb; auto);
  unfold SWP, PREG, FNRET, rl_post_f; rl_simpl.

(** After [r->host_end = p]: [switch (ch) { case '/': .. case '?': ..
    case ' ': .. default: return 11; }], the same code in [sw_host_end] and
    [sw_port].  [e] is the offset of [r->schema_end]. *)
Ltac after_host_switch k m e :=
  lazymatch goal with Hstop : STOP _ _ _ _ ?rr |- _ =>
    forward_if (brka k rr);
    [ forward; forward;
      cont (set_q (set_us (set_he m (PAt k)) (PAt k)) QAfterSlash)
    | forward; forward; forward; forward;
      cont (set_q (set_em (set_as (set_us (set_he m (PAt k)) (PAt k)) (PAt (k + 1)))) QUri)
    | forward; forward; forward; forward; forward;
      cont (set_q (set_ue (set_us (set_he m (PAt k)) (PAt (e + 1))) (PAt (e + 2))) QHttp09)
    | stop (RErr INVALID_REQUEST (set_he m (PAt k)))
    | after_inner ]
  end.

(** The code of [case sw_host_end], entered with any value of [state]. *)
Lemma code_host_end k m c stv rr :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 ->
  0 <= s_method m <= Int64.max_unsigned ->
  (s_method m = M_CONNECT \/ exists e, s_se m = PAt e /\ 0 <= e < k) ->
  rr = host_end k m c -> STOP s pos m0 k rr ->
  semax Delta0 (preg k m c stv) cs_host_end (SWP FF (brka k rr) fnret).
Proof.
  intros Hk Hkn Hc Hmt Hse Hrr Hstop. subst rr.
  start_code. unfold cs_host_end. abbreviate_semax.
  forward_if.
  { forward. cont (set_q m QPortStart). }
  forward.
  forward.
  forward_if.
  { stop (RErr INVALID_REQUEST (set_he m (PAt k))). }
  destruct Hse as [Hc'|(e & Ee & He)].
  { exfalso; zhyps; unfold M_CONNECT in Hc'; lia. }
  rewrite Ee. cbn [pval].
  after_host_switch k m e.
Qed.

(** The code of [case sw_host], which falls through into [sw_host_end]. *)
Lemma code_host k m c rr :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 ->
  rr = host k m c -> STOP s pos m0 k rr ->
  semax Delta0 (preg k m c 8) cs_host
    (SWP (pregp (rr = host_end k m c) k m c 8) (brka k rr) fnret).
Proof.
  intros Hk Hkn Hc Hrr Hstop. subst rr.
  start_code. unfold cs_host. abbreviate_semax.
  fwd_lor c Hc.
  fb ((97 <=? Z.lor c 32) && (Z.lor c 32 <=? 122))%bool.
  forward_if.
  { alpha_branch c Hc. cont (set_q m QHost). }
  alpha_branch c Hc.
  fb ((48 <=? c) && (c <=? 57))%bool.
  fb (((48 <=? c) && (c <=? 57)) || (c =? 46))%bool.
  fb (((48 <=? c) && (c <=? 57)) || (c =? 46) || (c =? 45))%bool.
  forward_if.
  { bool_branch. cont (set_q m QHost). }
  bool_branch.
  forward.
  unfold PREGP. rl_simpl. entailer!!.
  unfold host; unfold is_alpha, is_upper, is_digit in *; zhyps; use_ne; sdec.
Qed.

(** The code of [case sw_host_start], which falls through into [sw_host]. *)
Lemma code_host_start k m c stv rr :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 ->
  rr = host_start k m c -> STOP s pos m0 k rr ->
  semax Delta0 (preg k m c stv) cs_host_start
    (SWP (pregp (rr = host k (set_hs m (PAt k)) c) k (set_hs m (PAt k)) c 8) (brka k rr) fnret).
Proof.
  intros Hk Hkn Hc Hrr Hstop. subst rr.
  start_code. unfold cs_host_start. abbreviate_semax.
  forward.
  forward_if.
  { forward. cont (set_q (set_hs m (PAt k)) QIpLit). }
  forward.
  unfold PREGP. rl_simpl. entailer!!.
  unfold host_start; zhyps; use_ne; sdec.
Qed.

(** The code of [case sw_spaces_before_host], which falls through into
    [sw_host_start]. *)
Lemma code_sp_host k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> s_q m = QSpHost ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 6) cs_sp_host
    (SWP (pregp (step bs k m c = host_start k m c) k m c 6) (brka k (step bs k m c)) fnret).
Proof.
  intros Hk Hkn Hc Hq Hstop.
  start_code. unfold cs_sp_host. abbreviate_semax.
  forward_if.
  { cont m. }
  forward.
  unfold PREGP. rl_simpl. entailer!!.
  unfold step; rewrite Hq; zhyps; use_ne; sdec.
Qed.

Lemma case_port k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QPort ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 12) cs_port (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  intros Hk Hkn Hc Hsafe Hq Hstop. use_safe Hsafe.
  start_code. unfold cs_port. abbreviate_semax.
  fb ((48 <=? c) && (c <=? 57))%bool.
  forward_if.
  { bool_branch. cont m. }
  bool_branch.
  forward.
  forward.
  forward_if.
  { (* CONNECT *)
    forward_if.
    { forward. cont (set_q (set_he m (PAt k)) QHttp09). }
    stop (RErr INVALID_REQUEST (set_he m (PAt k))). }
  rewrite Hq in Hse. destruct (Hse eq_refl) as [Hc'|(e & Ee & He)].
  { exfalso; zhyps; unfold M_CONNECT in Hc'; lia. }
  rewrite Ee. cbn [pval].
  after_host_switch k m e.
Qed.

(** The code of [case sw_port_start]: [state = sw_port], then a digit
    ([break]) or, for CONNECT, [return 11]; otherwise it falls through into
    [sw_port] with [state = sw_port], where the step of the model is the
    one from [sw_port]. *)
Lemma code_port_start k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QPortStart ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 11) cs_port_start
    (SWP (pregp (step bs k m c = step bs k (set_q m QPort) c) k (set_q m QPort) c 12)
         (brka k (step bs k m c)) fnret).
Proof.
  intros Hk Hkn Hc Hsafe Hq Hstop. use_safe Hsafe.
  start_code. unfold cs_port_start. abbreviate_semax.
  forward.
  fb ((48 <=? c) && (c <=? 57))%bool.
  forward_if.
  { bool_branch. cont (set_q m QPort). }
  bool_branch.
  forward.
  forward_if.
  { stop (RErr INVALID_REQUEST (set_q m QPort)). }
  forward.
  unfold PREGP. rl_simpl. entailer!!.
  unfold step. rewrite Hq. cbn [s_q set_q].
  apply port_start_port.
  - unfold is_digit. exact Eb.
  - intro E. match goal with H : Int64.repr (s_method m) <> _ |- _ => apply H end.
    rewrite E. reflexivity.
Qed.

End Cases.
