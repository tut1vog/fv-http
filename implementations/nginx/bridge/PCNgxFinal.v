(** * PC-F10–PC-F12, PC61–PC70: waits, body errors, and the caller decisions by stage

    [PCNgxCover] left four gaps that PR 449's review named:

    - PC-F10: [CallerDec]'s waits were not tied to the stream: [CWaitLine]
      and [CWaitBody] did not mention [s], and [caller_graph] only read
      decisions with an output, so a wait was "covered" without entering
      any proof.  Here ([CallerDec2]) every wait names the stream it waits
      on, and [wait_line_more] and [wait_hdr_more] prove that [c_req] on
      that stream answers [CMore]: the reference also waits.  A chunked
      body wait stays silent (see PC66 and [wait_silent]).
    - PC-F11: [CAcc11] and [CAcc09] took an [IDec] decision as premise.
      Here [CAcc11'] and [CAcc09'] take the caller runs and final returns
      themselves (the same premises as [DAcc] and [DAcc09]: definition
      reuse, which [docs/pc.md] states and the evidence table no longer
      counts as independent coverage).
    - PC61: [CallerBody.KRef] has only done endings, and [kcall] never
      returns [OEnd rc] with [rc] other than [NGX_OK] or [NGX_AGAIN]
      ([kcall_rc]): [PCNgxCover.CRejBody] cannot fire
      ([crejbody_vacuous]).  The chunked parser refuses with [OInval].
    - PC62–PC64: [KRefE], the reference for a body the parser refuses;
      [KLoopE] carried by every body caller step ([kloope_step]) through
      reads, waits, partial takes and reused buffers; [body_err] and
      [chunked_err_at]: when a call returns [OInval], [c_read_body] on
      the stream (the buffer's bytes after the header, then what the
      body caller read, then any later bytes) answers [BErr].
    - PC65: [IDecY] adds the body refusal [YRejBody] to [IDecX];
      [idecy_graph]: [IDecY ⊆ graph c_req] under [LocalContracts].
    - PC67: [limit_abs_close]: if the profile's abstraction maps the
      resource limit to a close ([LimitAsClose], a parameter left to P3),
      the limit decision is one [NLClose] step; without it no theorem
      here says how a limit is observed.
    - PC68: [caller_classify]: every [CallerDec2] decision is a [c_req]
      output, a wait on which [c_req] waits, a silent body wait, or a
      limit, by name.
    - PC69: [ngx_caller_profile2].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecRequestLine SpecProcessLine SpecLineCaller SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller SpecPrhHeader.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace INVCore INVEvent PCCore PCChain PCComp PCEvid.
From FvHttp Require NgxReq.
From FvNgxBridge Require BridgeHeaders BridgeChunked HeaderReads ParseResume CallerBody CallerHeader CallerCompose CallerHandoff ImplDecide ImplConn
  PCNginxComp PCEvidNginx PCNgxDecide PCNgxCover.
Import ListNotations.

Module RL := NginxFV.SpecRequestLine.
Module PL := NginxFV.SpecProcessLine.
Module C := NginxFV.SpecHeader.
Module K := NginxFV.SpecChunked.
Module P := NginxFV.SpecPrhHeader.
Module CL := NginxFV.SpecLineCaller.
Module HSC := NginxFV.SpecHeaderCaller.
Module BSC := NginxFV.SpecBodyCaller.
Module BH := FvNgxBridge.BridgeHeaders.
Module BC := FvNgxBridge.BridgeChunked.
Module HR := FvNgxBridge.HeaderReads.
Module PR := FvNgxBridge.ParseResume.
Module CB := FvNgxBridge.CallerBody.
Module CH := FvNgxBridge.CallerHeader.
Module CC := FvNgxBridge.CallerCompose.
Module CHo := FvNgxBridge.CallerHandoff.
Module D := FvNgxBridge.ImplDecide.
Module R := FvHttp.NgxReq.
Module NC := FvNgxBridge.PCNginxComp.
Module EN := FvNgxBridge.PCEvidNginx.
Module ND := FvNgxBridge.PCNgxDecide.
Module NV := FvNgxBridge.PCNgxCover.

Local Open Scope Z_scope.

(** ** PC61: what the body caller's call can return *)

Theorem kcall_rc c : K.bytes_ok (BSC.k_w c) -> K.wf (K.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c) ->
  forall rc k q1 sz1, BSC.kcall c = K.OEnd rc k q1 sz1 -> rc = K.NGX_OK \/ rc = K.NGX_AGAIN.
Proof.
  intros Hb Hw rc k q1 sz1 E.
  pose proof (K.run_wf false (BSC.k_p c) _ _ _
    (K.bytes_ok_skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c) (K.bytes_ok_skipn (Z.to_nat (BSC.k_d c)) _ Hb)) Hw) as Wf.
  fold (BSC.kcall c) in Wf. rewrite E in Wf. exact (proj2 (proj2 Wf)).
Qed.

(** [PCNgxCover.CRejBody]'s premises cannot hold together. *)
Theorem crejbody_vacuous w o c3 rc k q1 sz1 : 0 <= o <= PL.blen w -> K.bytes_ok w ->
  BSC.KStar (BSC.KC w 0 o K.CStart 0 []) c3 -> BSC.kcall c3 = K.OEnd rc k q1 sz1 ->
  rc <> K.NGX_OK -> rc <> K.NGX_AGAIN -> False.
Proof.
  intros Ho Hb S E N1 N2. pose proof (CB.kinv_star o _ c3 (CB.kinv_init o w Ho Hb) S) as (_ & _ & Bw & Hw & _).
  destruct (kcall_rc c3 Bw Hw rc k q1 sz1 E); contradiction.
Qed.

(** ** PC62: the reference for a refused body *)

(** From offset [p], state [q], [ctx->size = sz]: [n] whole chunks, then
    the parser refuses ([OInval]). *)
Inductive KRefE (W : list Z) : Z -> K.cst -> Z -> nat -> Prop :=
  | KEInv p q sz sz1 : 0 <= p ->
      K.run false p (skipn (Z.to_nat p) W) (K.adjust q sz) sz = K.OInval sz1 -> KRefE W p q sz 0
  | KEData p q sz k q1 sz1 n : 0 <= p ->
      K.run false p (skipn (Z.to_nat p) W) (K.adjust q sz) sz = K.OEnd K.NGX_OK k q1 sz1 ->
      k + sz1 <= PL.blen W -> KRefE W (k + sz1) K.CData 0 n -> KRefE W p q sz (S n).

Lemma krefe_same W p q sz p' q' sz' n : 0 <= p' ->
  K.run false p' (skipn (Z.to_nat p') W) (K.adjust q' sz') sz' = K.run false p (skipn (Z.to_nat p) W) (K.adjust q sz) sz ->
  KRefE W p q sz n -> KRefE W p' q' sz' n.
Proof.
  intros Hp E Rf. destruct Rf as [p q sz sz1 _ Er|p q sz k q1 sz1 n _ Er Hk Rf].
  - apply (KEInv W p' q' sz' sz1 Hp). rewrite E. exact Er.
  - apply (KEData W p' q' sz' k q1 sz1 n Hp); [rewrite E; exact Er|exact Hk|exact Rf].
Qed.

Lemma krefe_data_inv W p sz n : 0 <= p -> sz <> 0 -> KRefE W p K.CData sz n ->
  exists n0, n = S n0 /\ p + sz <= PL.blen W /\ KRefE W (p + sz) K.CData 0 n0.
Proof.
  intros Hp Hs Rf. inversion Rf as [p1 q1 sz2 sz1 _ Er|p1 q1 sz2 k q2 sz1 n0 _ Er Hk R']; subst;
    unfold K.adjust in Er; rewrite (proj2 (Z.eqb_neq _ _) Hs) in Er;
    destruct (skipn (Z.to_nat p) W) as [|x l]; cbn [K.run K.step] in Er; try discriminate Er.
  injection Er as <- <- <-. exists n0. repeat split; assumption.
Qed.

(** What is left from the caller's position refuses: then from the body's
    start, on every extension of the stream. *)
Definition KLoopE (o : Z) (c : BSC.kcfg) : Prop :=
  forall rest n, KRefE (BSC.k_w c ++ rest) (BSC.k_d c + BSC.k_p c) (BSC.k_q c) (BSC.k_sz c) n ->
    exists n', KRefE (BSC.k_w c ++ rest) o K.CStart 0 n'.

Theorem kloope_step o c c' : CB.KInv o c -> KLoopE o c -> BSC.KStep c c' -> KLoopE o c'.
Proof.
  intros I Lp St. pose proof I as (Hd & Hp & Hb & Hw & Ho & _).
  assert (Lb : PL.blen (BSC.kbuf c) = PL.blen (BSC.k_w c) - BSC.k_d c) by (apply CL.blen_skipn; lia).
  destruct St as [c more Bm|c k q1 sz1 A|c k q1 sz1 A|c t Q Ht Hpt|c Pf];
    rewrite ?CB.blen_L, ?CB.seg_L in *; unfold KLoopE in *; cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out] in *.
  - (* read *)
    intros rest n Rf. rewrite <- app_assoc in Rf |- *. exact (Lp (more ++ rest) n Rf).
  - (* NGX_AGAIN *)
    pose proof (CB.krun_pos (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c)) (BSC.k_p c) (K.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c)) as Ps.
    fold (BSC.kcall c) in Ps. rewrite A in Ps. rewrite length_skipn in Ps.
    destruct Ps as (_ & [(X & _)|(_ & Ek)]); [discriminate X|].
    pose proof (K.run_wf false (BSC.k_p c) _ _ _ (K.bytes_ok_skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c) (K.bytes_ok_skipn (Z.to_nat (BSC.k_d c)) _ Hb)) Hw) as Wf.
    fold (BSC.kcall c) in Wf. rewrite A in Wf. destruct Wf as (W1 & _).
    unfold BSC.kbuf in *. unfold PL.blen in *.
    intros rest n Rf. apply (Lp rest n). revert Rf. apply krefe_same; [lia|].
    rewrite (CB.kstream c rest) by (unfold PL.blen, BSC.kbuf; lia). rewrite A. cbn [CB.kshift].
    change (K.NGX_AGAIN =? K.NGX_AGAIN) with true. cbv iota.
    rewrite (CB.adjust_id _ _ W1).
    replace (skipn (Z.to_nat (BSC.k_d c + k)) (BSC.k_w c ++ rest)) with rest.
    + f_equal. lia.
    + rewrite skipn_app. replace (Z.to_nat (BSC.k_d c + k) - length (BSC.k_w c))%nat with 0%nat by lia.
      rewrite skipn_all2 by lia. reflexivity.
  - (* NGX_OK *)
    pose proof (CB.krun_pos (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c)) (BSC.k_p c) (K.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c)) as Ps.
    fold (BSC.kcall c) in Ps. rewrite A in Ps. rewrite length_skipn in Ps.
    destruct Ps as (P1 & [(_ & Pk)|(X & _)]); [|discriminate X].
    pose proof (K.run_wf false (BSC.k_p c) _ _ _ (K.bytes_ok_skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c) (K.bytes_ok_skipn (Z.to_nat (BSC.k_d c)) _ Hb)) Hw) as Wf.
    fold (BSC.kcall c) in Wf. rewrite A in Wf. destruct Wf as ((W1 & W2) & W3 & _). specialize (W3 eq_refl). subst q1.
    specialize (W2 (or_intror (or_intror eq_refl))).
    unfold BSC.kbuf in *. unfold PL.blen in *.
    intros rest n Rf. apply (Lp rest n). revert Rf. apply krefe_same; [lia|].
    rewrite (CB.kstream c rest) by (unfold PL.blen, BSC.kbuf; lia). rewrite A. cbn [CB.kshift].
    change (K.NGX_OK =? K.NGX_AGAIN) with false. cbv iota.
    replace (k + BSC.k_d c) with (BSC.k_d c + k) by lia.
    symmetry. apply CB.run_data; [unfold PL.blen; rewrite length_app; lia|lia].
  - (* taking data *)
    subst. unfold BSC.kbuf in *.
    rewrite Q in Hw. intros rest n Rf. rewrite Q in Lp.
    assert (Lr : PL.blen (BSC.k_w c) <= PL.blen (BSC.k_w c ++ rest)) by (rewrite CL.blen_app; unfold PL.blen; lia).
    assert (Ex : exists n0, KRefE (BSC.k_w c ++ rest) (BSC.k_d c + BSC.k_p c) K.CData (BSC.k_sz c) n0).
    { destruct (Z.eq_dec (BSC.k_sz c - t) 0) as [Z0|Z0].
      - exists (S n). replace (BSC.k_d c + (BSC.k_p c + t)) with (BSC.k_d c + BSC.k_p c + BSC.k_sz c) in Rf by lia.
        apply (KEData _ (BSC.k_d c + BSC.k_p c) K.CData (BSC.k_sz c) (BSC.k_d c + BSC.k_p c) K.CData (BSC.k_sz c)); [lia| |lia|].
        + apply CB.run_data; lia.
        + rewrite Z0 in Rf. exact Rf.
      - destruct (krefe_data_inv (BSC.k_w c ++ rest) (BSC.k_d c + (BSC.k_p c + t)) (BSC.k_sz c - t) n ltac:(lia) Z0 Rf)
          as (n0 & -> & Hk & R0).
        exists (S n0).
        replace (BSC.k_d c + (BSC.k_p c + t) + (BSC.k_sz c - t)) with (BSC.k_d c + BSC.k_p c + BSC.k_sz c) in * by lia.
        apply (KEData _ (BSC.k_d c + BSC.k_p c) K.CData (BSC.k_sz c) (BSC.k_d c + BSC.k_p c) K.CData (BSC.k_sz c)); [lia| |lia|exact R0].
        apply CB.run_data; lia. }
    destruct Ex as (n0 & R0). exact (Lp rest n0 R0).
  - (* the buffer reused *)
    rewrite Z.add_0_r. exact Lp.
Qed.

Theorem kloope_star o c c' : CB.KInv o c -> KLoopE o c -> BSC.KStar c c' -> KLoopE o c'.
Proof.
  intros I L S. induction S as [c|c c1 c2 St _ IH]; [exact L|].
  exact (IH (CB.kinv_step o c c1 I St) (kloope_step o c c1 I L St)).
Qed.

Lemma kloope_init o w : KLoopE o (BSC.KC w 0 o K.CStart 0 []).
Proof. intros rest n Rf. exists n. exact Rf. Qed.

(** ** PC63: a call that refuses, through the caller *)
Theorem body_err o w c sz1 : 0 <= o <= PL.blen w -> K.bytes_ok w ->
  BSC.KStar (BSC.KC w 0 o K.CStart 0 []) c -> BSC.kcall c = K.OInval sz1 ->
  forall rest, exists n, KRefE (BSC.k_w c ++ rest) o K.CStart 0 n.
Proof.
  intros H Hb S Iv rest. pose proof (CB.kinv_star o _ c (CB.kinv_init o w H Hb) S) as I.
  pose proof (kloope_star o _ c (CB.kinv_init o w H Hb) (kloope_init o w) S) as Lp.
  pose proof I as (Hd & Hp & _). apply (Lp rest 0%nat).
  apply (KEInv _ _ _ _ sz1); [lia|].
  rewrite (CB.kstream c rest) by assumption. rewrite Iv. reflexivity.
Qed.

(** From an offset of the stream. *)
Lemma krefe_skipn W a : K.bytes_ok W -> forall p q sz n, KRefE W p q sz n ->
  K.wf (K.adjust q sz) sz -> 0 <= a <= p -> KRefE (skipn (Z.to_nat a) W) (p - a) q sz n.
Proof.
  intros Hb p q sz n Rf. induction Rf as [p q sz sz1 Hp Er|p q sz k q1 sz1 n Hp Er Hk Rf IH]; intros Hw Ha.
  - apply KEInv with (sz1 := sz1); [lia|].
    rewrite CL.skipn_skipn_z by lia. replace (a + (p - a)) with p by lia.
    pose proof (CB.krun_shift a (skipn (Z.to_nat p) W) (p - a) (K.adjust q sz) sz) as Sh.
    replace (p - a + a) with p in Sh by lia. rewrite Er in Sh.
    destruct (K.run false (p - a) (skipn (Z.to_nat p) W) (K.adjust q sz) sz) as [rc' k' q' s'|k' s'|s'];
      cbn [CB.kshift] in Sh; try discriminate Sh. injection Sh as ->. reflexivity.
  - pose proof (CB.krun_pos (skipn (Z.to_nat p) W) p (K.adjust q sz) sz) as Ps. rewrite Er in Ps.
    rewrite length_skipn in Ps. destruct Ps as (Ps1 & [[_ Ps2]|[Ps2 _]]); [|discriminate Ps2].
    pose proof (K.run_wf false p _ _ _ (K.bytes_ok_skipn (Z.to_nat p) W Hb) Hw) as Wf. rewrite Er in Wf.
    destruct Wf as ((W1 & _) & _ & _).
    replace (k + sz1 - a) with ((k - a) + sz1) in IH by lia.
    apply KEData with (k := k - a) (q1 := q1) (sz1 := sz1); [lia| |unfold PL.blen in *; rewrite length_skipn; lia|].
    + rewrite CL.skipn_skipn_z by lia. replace (a + (p - a)) with p by lia.
      pose proof (CB.krun_shift a (skipn (Z.to_nat p) W) (p - a) (K.adjust q sz) sz) as Sh.
      replace (p - a + a) with p in Sh by lia. rewrite Er in Sh.
      destruct (K.run false (p - a) (skipn (Z.to_nat p) W) (K.adjust q sz) sz) as [rc' k' q' s'|k' s'|s'];
        cbn [CB.kshift] in Sh; try discriminate Sh.
      injection Sh as E1 E2 E3 E4. subst. f_equal. lia.
    + apply IH; [exact CB.wf_after|lia].
Qed.

(** Each chunk has a byte. *)
Lemma krefe_count W p q sz n : K.bytes_ok W -> K.wf (K.adjust q sz) sz -> KRefE W p q sz n ->
  Z.of_nat n + p <= PL.blen W.
Proof.
  intros Hb Hw Rf. revert Hw.
  induction Rf as [p q sz sz1 Hp Er|p q sz k q1 sz1 n Hp Er Hk Rf IH]; intros Hw.
  - destruct (skipn (Z.to_nat p) W) as [|x l] eqn:Es; [discriminate Er|].
    apply (f_equal (@length Z)) in Es. rewrite length_skipn in Es. cbn in Es. unfold PL.blen. lia.
  - pose proof (CB.krun_pos (skipn (Z.to_nat p) W) p (K.adjust q sz) sz) as Ps. rewrite Er in Ps.
    pose proof (K.run_wf false p _ _ _ (K.bytes_ok_skipn (Z.to_nat p) W Hb) Hw) as Wf. rewrite Er in Wf.
    destruct Wf as ((W1 & W2) & W3 & _). specialize (W3 eq_refl). subst q1.
    specialize (W2 (or_intror (or_intror eq_refl))). specialize (IH CB.wf_after). lia.
Qed.

(** [BridgeChunked.caller] refuses. *)
Theorem krefe_caller W p q sz n : K.bytes_ok W -> PL.blen W <= K.MAXOFF - 9 ->
  K.wf (K.adjust q sz) sz -> KRefE W p q sz n ->
  forall f body, (n <= f)%nat -> BC.caller (S f) W p q sz body = BC.CErr.
Proof.
  intros Hb Hm Hw Rf. revert Hw.
  induction Rf as [p q sz sz1 Hp Er|p q sz k q1 sz1 n Hp Er Hk Rf IH]; intros Hw f body Hf.
  - rewrite CB.caller_S. cbv zeta. unfold K.chunked. rewrite Er. reflexivity.
  - destruct f as [|f]; [lia|].
    pose proof (CB.krun_pos (skipn (Z.to_nat p) W) p (K.adjust q sz) sz) as Ps. rewrite Er in Ps.
    pose proof (K.run_wf false p _ _ _ (K.bytes_ok_skipn (Z.to_nat p) W Hb) Hw) as Wf. rewrite Er in Wf.
    destruct Wf as ((W1 & W2) & W3 & _). specialize (W3 eq_refl). subst q1.
    specialize (W2 (or_intror (or_intror eq_refl))).
    destruct Ps as (P1 & _).
    assert (Hs : (sz1 >? K.MAXOFF - 9) = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
    rewrite CB.caller_S. cbv zeta. unfold K.chunked. rewrite Er. unfold K.finish. rewrite Hs.
    cbn [K.r_rc K.r_pos K.r_size]. rewrite Z.eqb_refl.
    assert (Hl : (Z.of_nat (length W) - k <? sz1) = false) by (apply Z.ltb_ge; unfold PL.blen in Hk; lia).
    rewrite Hl. apply (IH CB.wf_after f). lia.
Qed.

(** ** PC64: [c_read_body] on the stream, whatever the buffers did *)
Theorem chunked_err_at w o c sz1 z ob : K.bytes_ok w -> 0 <= o <= PL.blen w ->
  BSC.KStar (BSC.KC w 0 o K.CStart 0 []) c -> BSC.kcall c = K.OInval sz1 ->
  K.bytes_ok z -> PL.blen (BSC.k_w c ++ z) <= K.MAXOFF - 9 -> P.out_chunked ob = 1 ->
  D.c_read_body (skipn (Z.to_nat o) (BSC.k_w c ++ z)) ob = D.BErr.
Proof.
  intros Hb Ho S Iv Bz Hm Ch.
  assert (Bw : K.bytes_ok (BSC.k_w c)) by exact (proj1 (proj2 (proj2 (CB.kinv_star o _ c (CB.kinv_init o w Ho Hb) S)))).
  assert (Bwz : K.bytes_ok (BSC.k_w c ++ z)) by exact (CB.bytes_app _ _ Bw Bz).
  destruct (body_err o w c sz1 Ho Hb S Iv z) as (n & Rf).
  pose proof (krefe_skipn _ o Bwz _ _ _ _ Rf CB.wf_start ltac:(lia)) as R'.
  rewrite Z.sub_diag in R'.
  assert (Bs : K.bytes_ok (skipn (Z.to_nat o) (BSC.k_w c ++ z))) by exact (K.bytes_ok_skipn _ _ Bwz).
  assert (Ms : PL.blen (skipn (Z.to_nat o) (BSC.k_w c ++ z)) <= K.MAXOFF - 9)
    by (unfold PL.blen in *; rewrite length_skipn; lia).
  pose proof (krefe_count _ _ _ _ _ Bs CB.wf_start R') as Cn.
  unfold D.c_read_body. rewrite Ch, Z.eqb_refl.
  rewrite (krefe_caller _ _ _ _ _ Bs Ms CB.wf_start R'); [reflexivity|unfold PL.blen in Cn; lia].
Qed.

(** ** PC-F10: the request-line caller's return code is the stream's, NGX_AGAIN included

    [SpecLineCaller.line_stream] needs a code other than NGX_AGAIN; its
    proof also covers NGX_AGAIN (no byte left: both calls wait). *)
Module LW.
Import ListNotations.
Import NginxFV.SpecRequestLine NginxFV.SpecProcessLine NginxFV.SpecProcessLineMove NginxFV.SpecLineCaller.
Local Open Scope Z_scope.
Theorem line_rc o c : Inv o c ->
  r_rc (parse (cbuf c) (c_pos c) (c_m c)) = r_rc (parse (c_w c) o fresh).
Proof.
  intros I. pose proof I as (Hd & R0 & Ho & y & B). pose proof (reach_bound _ _ _ _ _ R0) as (Hp & Hpb).
  assert (Lb : blen (cbuf c) = blen (c_w c) - c_d c) by (apply blen_skipn; lia).
  rewrite (line_buffer o c I) in *. unfold parse in *.
  assert (Es : skipn (Z.to_nat (c_p0 c)) (cbuf c) = skipn (Z.to_nat (c_d c + c_p0 c)) (c_w c))
    by (unfold cbuf; apply skipn_skipn_z; lia).
  rewrite Es in *.
  assert (Eo : skipn (Z.to_nat o) (c_w c) = seg (c_w c) o (c_d c + c_p0 c) ++ skipn (Z.to_nat (c_d c + c_p0 c)) (c_w c))
    by (apply skipn_seg; lia).
  rewrite Eo, run_app, B.
  destruct (skipn (Z.to_nat (c_d c + c_p0 c)) (c_w c)) as [|b l] eqn:El.
  - cbn. reflexivity.
  - rewrite (run_start_any _ _ _ (c_x c) (pshift (c_d c) y)) by discriminate.
    unfold cbuf. rewrite run_stream by lia. apply finish_shift_rc.
Qed.
End LW.

Lemma hn_step o c c' : CH.HInv o c -> Z.of_nat (HSC.h_n c) <= HSC.h_d c + HSC.h_p0 c - o -> HSC.HStep c c' ->
  Z.of_nat (HSC.h_n c') <= HSC.h_d c' + HSC.h_p0 c' - o.
Proof.
  intros I Hn St. pose proof I as (Hd & Hp & Hpb & _ & Dm & Ho & _).
  destruct St as [c more|c m1 A|c Pf Sm|c a Pf Sm Ha|c k m1 Dn Fd]; cbn [HSC.h_w HSC.h_d HSC.h_p0 HSC.h_pos HSC.h_n] in *; try lia.
  - destruct Dm as [(Em & _)|(_ & Hb)].
    + exfalso. apply Sm. rewrite Em. reflexivity.
    + rewrite Ha in Hb. injection Hb as ->. lia.
  - assert (Kp : HSC.h_pos c <= k) by (unfold C.parse in Dn; exact (HR.run_done_ge _ _ _ _ _ _ Dn)). lia.
Qed.

Lemma hn_bound o w c : 0 <= o <= PL.blen w -> HSC.HStar (HSC.HC w 0 o o C.fresh 0 []) c ->
  Z.of_nat (HSC.h_n c) <= HSC.h_d c + HSC.h_p0 c - o.
Proof.
  intros H S. pose proof (CH.hinv_init o w H) as I0.
  assert (B0 : Z.of_nat (HSC.h_n (HSC.HC w 0 o o C.fresh 0 [])) <= HSC.h_d (HSC.HC w 0 o o C.fresh 0 []) + HSC.h_p0 (HSC.HC w 0 o o C.fresh 0 []) - o)
    by (cbn; lia).
  revert I0 B0. induction S as [c|c c1 c2 St _ IH]; intros I0 B0; [exact B0|].
  exact (IH (CH.hinv_step o c c1 I0 St) (hn_step o c c1 I0 B0 St)).
Qed.

(** A header call that returns NGX_AGAIN: [hcaller] on the bytes read so
    far waits too, with any fuel past the lines done. *)
Theorem header_caller_more o w c m1 : 0 <= o <= PL.blen w -> HSC.HStar (HSC.HC w 0 o o C.fresh 0 []) c ->
  C.parse false false (HSC.hbuf c) (HSC.h_pos c) (HSC.h_m c) = C.OAgain m1 ->
  forall g, (HSC.h_n c < g)%nat -> BH.hcaller g (HSC.h_w c) o = BH.HCMore.
Proof.
  intros H St A g Hg. pose proof (CH.hinv_star o _ c (CH.hinv_init o w H) St) as I.
  pose proof (CH.hline_eq o c I) as Eq. rewrite A in Eq. pose proof I as (_ & _ & _ & _ & _ & _ & Lp). unfold CH.Loop in Lp.
  destruct (C.parse false false (HSC.h_w c) (HSC.h_d c + HSC.h_p0 c) C.fresh) as [mG|kG mG|kG mG|mG] eqn:G;
    cbn in Eq; try discriminate Eq.
  pose proof (Lp [] (g - HSC.h_n c)%nat) as L1. rewrite app_nil_r in L1.
  replace (HSC.h_n c + (g - HSC.h_n c))%nat with g in L1 by lia. rewrite L1.
  destruct (g - HSC.h_n c)%nat as [|f] eqn:Ef; [lia|]. cbn [BH.hcaller]. rewrite G. reflexivity.
Qed.

(** The Content-Length loop with nothing left in its buffer and bytes still
    to come: [c_read_body] on the bytes read so far waits too. *)
Theorem length_wait_at w o c ob : P.out_chunked ob <> 1 -> 0 <= P.out_content_length_n ob -> 0 <= o <= PL.blen w ->
  BSC.LStarB (BSC.LC w 0 o (P.out_content_length_n ob) []) c -> 0 < BSC.l_rest c ->
  BSC.l_d c + BSC.l_p c = PL.blen (BSC.l_w c) ->
  D.c_read_body (skipn (Z.to_nat o) (BSC.l_w c)) ob = D.BMore.
Proof.
  intros Ch Hn Ho S Hr Ex. set (n := P.out_content_length_n ob) in *.
  assert (I : CHo.LInvO o n c).
  { refine (CHo.linvo_star o n _ c _ S).
    unfold CHo.LInvO, BSC.lbuf; cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out Z.to_nat skipn].
    split; [unfold PL.blen; lia|]. split; [exact Ho|]. split; [lia|]. split; [lia|].
    unfold PL.seg. rewrite Z.sub_diag. reflexivity. }
  destruct I as (Hd & Hp & Hoo & Hr2 & _).
  unfold D.c_read_body. fold n. rewrite (proj2 (Z.eqb_neq _ _) Ch), (proj2 (Z.ltb_ge _ _) Hn).
  rewrite length_skipn. unfold PL.blen in *. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Section Final.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> RL.st -> bool -> Prop.
  Variable HandR : list field -> option R.nix -> Prop.
  Variable PrhR : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> R.nix -> bool -> Prop.

  Abbreviation IDec := (ND.IDec early HostR HandR PrhR TgtR CloseR).
  Abbreviation IDecX := (NV.IDecX early HostR HandR PrhR TgtR CloseR).
  Abbreviation LC := (ND.LocalContracts HostR HandR PrhR TgtR CloseR).
  Abbreviation LineHost := (NV.LineHost HostR).

  (** The header section ended, the handlers and
      [ngx_http_process_request_header] accepted: where every body
      decision starts. *)
  Definition HeadOk (s : list Z) (c1 : CL.cfg) (k1 ver : Z) (c2 : HSC.hcfg) (z : list Z) (kh : Z) (o : P.prh_out) : Prop :=
    LineHost s c1 k1 ver c2 z /\
    (exists m1, C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1) /\
    (exists st, HandR (map D.bpair (HSC.h_fs c2)) (Some st) /\
       PrhR (D.c_prh_in (RL.s_method (RL.r_st (RL.parse s 0 RL.fresh))) ver st) o) /\
    P.out_ret o = P.NGX_OK.

  (** [c_req] up to the body, after an accepted header. *)
  Lemma c_req_body s c1 k1 ver c2 z kh o : LC -> HeadOk s c1 k1 ver c2 z kh o ->
    exists X, D.c_req early s =
      match D.c_read_body (skipn (Z.to_nat (kh + 1)) (HSC.hbuf c2 ++ z)) o with
      | D.BErr => D.CRej | D.BMore => D.CMore | D.BDone b r2 => X b r2 end /\
    0 <= kh + 1 <= PL.blen (HSC.hbuf c2).
  Proof.
    intros L (Lh & (m1 & Dn) & (st & Hd & Po) & Ro).
    pose proof (NV.c_req_hdr early HostR HandR PrhR TgtR CloseR s c1 k1 ver c2 z L Lh) as E. cbv zeta in E.
    pose proof L as [_ Ld Lp _ _]. apply Ld in Hd. apply Lp in Po.
    pose proof Lh as ((w1 & S1) & Ok & Pk & _ & _ & S2 & Es & _).
    destruct (NV.lh_split w1 c1 k1 c2 z S1 Ok Pk S2) as (_ & _ & _ & Es1 & Hk1).
    pose proof (CH.hinv_star k1 _ c2 (CH.hinv_init k1 (CL.cbuf c1) Hk1) S2) as (Hd2 & (Hp0 & Hp2) & Hpb & _).
    assert (Kh : HSC.h_pos c2 <= kh < PL.blen (HSC.hbuf c2)).
    { pose proof Dn as Dn'. unfold C.parse in Dn'. pose proof (CHo.run_hdone _ _ _ _ _ _ Dn') as Q. rewrite length_skipn in Q.
      unfold PL.blen in *. lia. }
    assert (Eh : BH.hcaller (S (S (length (skipn (Z.to_nat (k1 + CL.c_d c1)) s)))) (skipn (Z.to_nat (k1 + CL.c_d c1)) s) 0 =
                 BH.HCDone (HSC.h_fs c2) (skipn (Z.to_nat (kh + 1)) (HSC.hbuf c2 ++ z))).
    { pose proof (CH.header_caller k1 (CL.cbuf c1) c2 kh m1 Hk1 S2 Dn z) as Hc.
      rewrite <- (CHo.hcaller_skipn (HSC.h_w c2 ++ z) k1 _ k1 ltac:(lia)), Z.sub_diag in Hc.
      rewrite <- Es1, <- Es in Hc.
      rewrite (CC.hcaller_fuel _ _ 0 _ _ (Z.le_refl 0) Hc) by lia. f_equal.
      replace (HSC.h_d c2 + kh + 1) with (HSC.h_d c2 + (kh + 1)) by lia. rewrite <- CL.skipn_skipn_z by lia.
      f_equal. unfold HSC.hbuf. rewrite skipn_app. unfold PL.blen in Hd2.
      replace (Z.to_nat (HSC.h_d c2) - length (HSC.h_w c2))%nat with 0%nat by lia. rewrite skipn_O. reflexivity. }
    rewrite Eh, <- Hd in E. rewrite <- Po, Ro, Z.eqb_refl in E. cbn [negb] in E.
    eexists. split; [rewrite E; reflexivity|]. unfold PL.blen in *. lia.
  Qed.

  (** ** PC65: the body refusal *)
  Inductive IDecY (s : list Z) : D.cout -> Prop :=
  | YOld y : IDecX s y -> IDecY s y
  | YRejBody c1 k1 ver c2 z kh o c3 sz1 z3 : HeadOk s c1 k1 ver c2 z kh o ->
      P.out_chunked o = 1 -> K.bytes_ok (HSC.hbuf c2) ->
      BSC.KStar (BSC.KC (HSC.hbuf c2) 0 (kh + 1) K.CStart 0 []) c3 -> BSC.kcall c3 = K.OInval sz1 ->
      HSC.hbuf c2 ++ z = BSC.k_w c3 ++ z3 -> K.bytes_ok z3 -> PL.blen (BSC.k_w c3 ++ z3) <= K.MAXOFF - 9 ->
      IDecY s D.CRej.

  Theorem idecy_graph : LC -> forall s y, IDecY s y -> y = D.c_req early s.
  Proof.
    intros L s y H. destruct H as [y Hy|c1 k1 ver c2 z kh o c3 sz1 z3 Ho Ch Hb S3 Iv Ez Bz Hm].
    - exact (NV.idecx_graph early HostR HandR PrhR TgtR CloseR L s y Hy).
    - destruct (c_req_body s c1 k1 ver c2 z kh o L Ho) as (X & E & Hk). rewrite E, Ez.
      rewrite (chunked_err_at (HSC.hbuf c2) (kh + 1) c3 sz1 z3 o Hb Hk S3 Iv Bz Hm Ch). reflexivity.
  Qed.

  (** ** PC-F10, PC66: waits, on the stream they wait on *)

  Theorem wait_line_more w1 c1 : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
    RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_AGAIN -> D.c_req early (CL.c_w c1) = D.CMore.
  Proof.
    intros S1 A. assert (H0 : 0 <= 0 <= PL.blen w1) by (unfold PL.blen; lia).
    pose proof (LW.line_rc 0 c1 (CL.inv_star 0 _ c1 (CL.inv_init 0 w1 H0) S1)) as E. rewrite A in E.
    unfold D.c_req. cbv zeta. rewrite <- E. reflexivity.
  Qed.

  Theorem wait_hdr_more s c1 k1 ver c2 m1 : LC -> LineHost s c1 k1 ver c2 [] ->
    C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OAgain m1 -> D.c_req early s = D.CMore.
  Proof.
    intros L Lh A. rewrite (NV.c_req_hdr early HostR HandR PrhR TgtR CloseR s c1 k1 ver c2 [] L Lh). cbv zeta.
    pose proof Lh as ((w1 & S1) & Ok & Pk & _ & _ & S2 & Es & _).
    destruct (NV.lh_split w1 c1 k1 c2 [] S1 Ok Pk S2) as (_ & _ & _ & Es1 & Hk1).
    rewrite <- Es, app_nil_r in Es1. rewrite Es1.
    pose proof (CH.hinv_star k1 _ c2 (CH.hinv_init k1 (CL.cbuf c1) Hk1) S2) as (Hd2 & (Hp0 & Hp2) & Hpb & _).
    assert (Lb : PL.blen (HSC.hbuf c2) = PL.blen (HSC.h_w c2) - HSC.h_d c2) by (apply CL.blen_skipn; lia).
    pose proof (hn_bound k1 (CL.cbuf c1) c2 Hk1 S2) as Bn.
    assert (Sk : forall g, BH.hcaller g (skipn (Z.to_nat k1) (HSC.h_w c2)) 0 = BH.hcaller g (HSC.h_w c2) k1).
    { intros g. rewrite <- (CHo.hcaller_skipn (HSC.h_w c2) k1 g k1) by lia. rewrite Z.sub_diag. reflexivity. }
    rewrite Sk.
    rewrite (header_caller_more k1 (CL.cbuf c1) c2 m1 Hk1 S2 A); [reflexivity|].
    rewrite length_skipn. unfold PL.blen in *. lia.
  Qed.

  Theorem wait_len_more s c1 k1 ver c2 kh o c3 : LC -> HeadOk s c1 k1 ver c2 [] kh o ->
    P.out_chunked o <> 1 -> 0 <= P.out_content_length_n o ->
    BSC.LStarB (BSC.LC (HSC.hbuf c2) 0 (kh + 1) (P.out_content_length_n o) []) c3 -> 0 < BSC.l_rest c3 ->
    BSC.l_d c3 + BSC.l_p c3 = PL.blen (BSC.l_w c3) -> HSC.hbuf c2 = BSC.l_w c3 -> D.c_req early s = D.CMore.
  Proof.
    intros L Ho Ch Hn S3 Hr Ex Ew. destruct (c_req_body s c1 k1 ver c2 [] kh o L Ho) as (X & E & Hk).
    rewrite E, app_nil_r, Ew. rewrite Ew in Hk.
    rewrite (length_wait_at (BSC.l_w c3) (kh + 1) c3 o Ch Hn Hk); [reflexivity|rewrite <- Ew; exact S3|exact Hr|exact Ex].
  Qed.

  (** ** PC-F11, PC51 revised: the callers' decisions, waits by stage *)
  Inductive stage := SLine | SHdr | SLen | SChunk.
  Inductive wdec := WAcc (q : D.creq) (r : list Z) (c : bool) | WRej (why : NV.reason) | WWait (at_ : stage) | WLimit (at_ : stage).

  Variable full : list Z -> bool.

  Inductive CallerDec2 (s : list Z) : wdec -> Prop :=
  (* forwarded: the caller runs and the returns at their end (DAcc's premises) *)
  | CAcc11' w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z t cl0 o :
      CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> 1000 <= ver ->
      HSC.HStar (CHo.head_start c1 k1) c2 ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
      s = CHo.stream c1 c2 r3 z ->
      RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt a -> RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt e ->
      HostR s (RL.r_st (RL.parse s 0 RL.fresh)) true ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) ->
      PrhR (D.c_prh_in (RL.s_method (RL.r_st (RL.parse s 0 RL.fresh))) ver st) o ->
      P.out_ret o = P.NGX_OK ->
      CHo.BodyAt o (HSC.hbuf c2) (kh + 1) r3 out e3 -> CC.BodyLater o r3 z ->
      TgtR s t -> CloseR (D.vdec ver) st cl0 ->
      CallerDec2 s (WAcc (D.CReq (D.zsl s a (e + 1)) t ver (HSC.h_fs c2) out) (skipn (Z.to_nat e3) (r3 ++ z))
        (cl0 || early (D.bs (D.zsl s a (e + 1))) (D.bs t)))
  (* HTTP/0.9: forwarded after the request line (DAcc09's premises) *)
  | CAcc09' w1 c1 z k1 ver a e t :
      CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> ver < 1000 ->
      s = CL.c_w c1 ++ z ->
      RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt a -> RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt e ->
      HostR s (RL.r_st (RL.parse s 0 RL.fresh)) true -> TgtR s t ->
      CallerDec2 s (WAcc (D.CReq (D.zsl s a (e + 1)) t ver [] []) (skipn (Z.to_nat (k1 + CL.c_d c1)) s) true)
  | CRejLine' w1 c1 z : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_OK ->
      s = CL.c_w c1 ++ z -> CallerDec2 s (WRej NV.RLine)
  | CRejHost' w1 c1 z k1 ver a e : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver ->
      s = CL.c_w c1 ++ z ->
      RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt a -> RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt e ->
      HostR s (RL.r_st (RL.parse s 0 RL.fresh)) false -> CallerDec2 s (WRej NV.RHost)
  | CRejHdr' c1 k1 ver c2 z m1 : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OInval m1 -> CallerDec2 s (WRej NV.RHdr)
  | CRejHand' c1 k1 ver c2 z kh m1 : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) None -> CallerDec2 s (WRej NV.RHand)
  | CRejPrh' c1 k1 ver c2 z kh m1 st o : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) ->
      PrhR (D.c_prh_in (RL.s_method (RL.r_st (RL.parse s 0 RL.fresh))) ver st) o -> P.out_ret o <> P.NGX_OK ->
      CallerDec2 s (WRej NV.RPrh)
  (* ngx_http_parse_chunked refuses: [OInval] (PC61: never [OEnd] with an error code) *)
  | CRejBody' c1 k1 ver c2 z kh o c3 sz1 z3 : HeadOk s c1 k1 ver c2 z kh o ->
      P.out_chunked o = 1 -> K.bytes_ok (HSC.hbuf c2) ->
      BSC.KStar (BSC.KC (HSC.hbuf c2) 0 (kh + 1) K.CStart 0 []) c3 -> BSC.kcall c3 = K.OInval sz1 ->
      HSC.hbuf c2 ++ z = BSC.k_w c3 ++ z3 -> K.bytes_ok z3 -> PL.blen (BSC.k_w c3 ++ z3) <= K.MAXOFF - 9 ->
      CallerDec2 s (WRej NV.RBody)
  (* NGX_AGAIN: wait, on the bytes read so far *)
  | CWaitLine' w1 c1 : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_AGAIN -> full (CL.cbuf c1) = false ->
      s = CL.c_w c1 -> CallerDec2 s (WWait SLine)
  | CWaitHdr' c1 k1 ver c2 m1 : LineHost s c1 k1 ver c2 [] ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OAgain m1 -> full (HSC.hbuf c2) = false ->
      CallerDec2 s (WWait SHdr)
  | CWaitLen c1 k1 ver c2 kh o c3 : HeadOk s c1 k1 ver c2 [] kh o ->
      P.out_chunked o <> 1 -> 0 <= P.out_content_length_n o ->
      BSC.LStarB (BSC.LC (HSC.hbuf c2) 0 (kh + 1) (P.out_content_length_n o) []) c3 -> 0 < BSC.l_rest c3 ->
      BSC.l_d c3 + BSC.l_p c3 = PL.blen (BSC.l_w c3) -> HSC.hbuf c2 = BSC.l_w c3 -> CallerDec2 s (WWait SLen)
  | CWaitChunk c1 k1 ver c2 kh o c3 k q1 sz1 : HeadOk s c1 k1 ver c2 [] kh o ->
      P.out_chunked o = 1 -> K.bytes_ok (HSC.hbuf c2) ->
      BSC.KStar (BSC.KC (HSC.hbuf c2) 0 (kh + 1) K.CStart 0 []) c3 -> BSC.kcall c3 = K.OEnd K.NGX_AGAIN k q1 sz1 ->
      HSC.hbuf c2 = BSC.k_w c3 -> CallerDec2 s (WWait SChunk)
  (* NGX_AGAIN on a full buffer: 414 or 494, close *)
  | CLimitLine' w1 c1 : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_AGAIN -> full (CL.cbuf c1) = true ->
      s = CL.c_w c1 -> CallerDec2 s (WLimit SLine)
  | CLimitHdr' c1 k1 ver c2 m1 : LineHost s c1 k1 ver c2 [] ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OAgain m1 -> full (HSC.hbuf c2) = true ->
      CallerDec2 s (WLimit SHdr).

  Definition wout (d : wdec) : option D.cout :=
    match d with WAcc q r c => Some (D.CAcc q r c) | WRej _ => Some D.CRej | WWait _ | WLimit _ => None end.

  (** PC-F11: the accepting constructors build [IDec] from the caller runs. *)
  Theorem caller_cover2 s d y : CallerDec2 s d -> wout d = Some y -> IDecY s y.
  Proof.
    intros H Eo. destruct H as
      [w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z t cl0 o S1 Ok Pk Vr Hv S2 Dn Es Ra Me Ho Th Po Ro B Lz Tg Cz
      |w1 c1 z k1 ver a e t S1 Ok Pk Vr Hv Es Ra Me Ho Tg
      |w1 c1 z S1 Na No Es|w1 c1 z k1 ver a e S1 Ok Pk Vr Es Ra Me Ho
      |c1 k1 ver c2 z m1 Lh Iv|c1 k1 ver c2 z kh m1 Lh Dn Hd|c1 k1 ver c2 z kh m1 st o Lh Dn Hd Po No
      |c1 k1 ver c2 z kh o c3 sz1 z3 Ho Ch Hb S3 Iv Ez Bz Hm
      | | | | | |]; cbn in Eo; try discriminate Eo; injection Eo as <-.
    - apply YOld, NV.XOld.
      exact (ND.DAcc early HostR HandR PrhR TgtR CloseR s w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z t cl0 o
        S1 Ok Pk Vr Hv S2 Dn Es Ra Me Ho Th Po Ro B Lz Tg Cz).
    - apply YOld, NV.XOld. exact (ND.DAcc09 early HostR HandR PrhR TgtR CloseR s w1 c1 z k1 ver a e t S1 Ok Pk Vr Hv Es Ra Me Ho Tg).
    - apply YOld, NV.XOld. exact (ND.DRejLine early HostR HandR PrhR TgtR CloseR s w1 c1 z S1 Na No Es).
    - apply YOld, NV.XOld. exact (ND.DRejHost early HostR HandR PrhR TgtR CloseR s w1 c1 z k1 ver a e S1 Ok Pk Vr Es Ra Me Ho).
    - apply YOld. exact (NV.XRejHdr early HostR HandR PrhR TgtR CloseR s c1 k1 ver c2 z m1 Lh Iv).
    - apply YOld. exact (NV.XRejHand early HostR HandR PrhR TgtR CloseR s c1 k1 ver c2 z kh m1 Lh Dn Hd).
    - apply YOld. exact (NV.XRejPrh early HostR HandR PrhR TgtR CloseR s c1 k1 ver c2 z kh m1 st o Lh Dn Hd Po No).
    - exact (YRejBody s c1 k1 ver c2 z kh o c3 sz1 z3 Ho Ch Hb S3 Iv Ez Bz Hm).
  Qed.

  (** ** PC68: every decision, classified *)
  Theorem caller_classify s d : LC -> CallerDec2 s d ->
    (forall y, wout d = Some y -> y = D.c_req early s) /\
    (d = WWait SLine \/ d = WWait SHdr \/ d = WWait SLen \/ d = WLimit SLine \/ d = WLimit SHdr -> D.c_req early s = D.CMore) /\
    (wout d = None -> exists g, d = WWait g \/ d = WLimit g).
  Proof.
    intros L H. split; [|split].
    - intros y Eo. exact (idecy_graph L s y (caller_cover2 s d y H Eo)).
    - intros Hw. destruct H as [| | | | | | | |w1 c1 S1 A _ Es|c1 k1 ver c2 m1 Lh A _|c1 k1 ver c2 kh o c3 Ho Ch Hn S3 Hr Ex Ew
        |c1 k1 ver c2 kh o c3 k q1 sz1 _ _ _ _ _ _|w1 c1 S1 A _ Es|c1 k1 ver c2 m1 Lh A _];
        try (destruct Hw as [X|[X|[X|[X|X]]]]; discriminate X).
      + subst s. exact (wait_line_more w1 c1 S1 A).
      + exact (wait_hdr_more s c1 k1 ver c2 m1 L Lh A).
      + exact (wait_len_more s c1 k1 ver c2 kh o c3 L Ho Ch Hn S3 Hr Ex Ew).
      + subst s. exact (wait_line_more w1 c1 S1 A).
      + exact (wait_hdr_more s c1 k1 ver c2 m1 L Lh A).
    - destruct d as [q r c|why|g|g]; cbn; intros Eo; try discriminate Eo; exists g; auto.
  Qed.

  (** What is left without a [c_req] theorem: the chunked body's wait. *)
  Theorem caller_unproved s d : CallerDec2 s d -> wout d = None ->
    d <> WWait SChunk -> d <> WLimit SLen -> d <> WLimit SChunk -> LC -> D.c_req early s = D.CMore.
  Proof.
    intros H Eo N1 N2 N3 L. destruct (caller_classify s d L H) as (_ & Hm & Hn).
    apply Hm. destruct (Hn Eo) as (g & [->| ->]); destruct g; auto 6; contradiction.
  Qed.

  (** ** PC66: a wait is matched by no decision step *)
  Variable hostv : bytes.

  Theorem wait_sim k n l x' : D.c_req early (ImplConn.cbuf n) = D.CMore ->
    NC.CNStep early hostv (k, n) l x' -> (forall a c, l <> Some (NFwd a c)) /\ l <> Some (NMid true).
  Proof.
    intros E St. apply (proj2 (EN.cnstepg_graph early hostv (k, n) l x')) in St.
    inversion St; subst; split; try (intros; discriminate); try discriminate;
      match goal with H : graph _ _ _ _ _ |- _ => unfold graph in H; rewrite E in H; discriminate H end.
  Qed.

  Corollary wait_sim_caller s d k n l x' : LC -> CallerDec2 s d -> ImplConn.cbuf n = s ->
    (d = WWait SLine \/ d = WWait SHdr \/ d = WWait SLen \/ d = WLimit SLine \/ d = WLimit SHdr) ->
    NC.CNStep early hostv (k, n) l x' -> (forall a c, l <> Some (NFwd a c)) /\ l <> Some (NMid true).
  Proof.
    intros L H Eb Hw St. apply (wait_sim k n l x'); [|exact St].
    rewrite Eb. exact (proj1 (proj2 (caller_classify s d L H)) Hw).
  Qed.

  (** ** PC67: the limit, under an abstraction P3 has to fix *)

  (** At the limit [c_req] waits ([caller_classify]): the reference
      neither forwards nor refuses.  nginx answers 414 or 494 and closes.
      How the profile observes that is P3's to decide; if the
      abstraction maps the limit to the observation [ob], and [ob] is
      [NClose], the connection model has the matching step. *)
  Definition LimitAsClose (ob : option nev) : Prop := ob = Some NClose.

  Theorem limit_abs_close s d k n ob : LC -> CallerDec2 s d -> (exists g, d = WLimit g) -> LimitAsClose ob ->
    exists x', NC.CNStep early hostv (k, n) ob x' /\ wout d = None.
  Proof.
    intros _ _ (g & ->) ->. eexists. split; [apply NC.NLClose|reflexivity].
  Qed.

  (** If the abstraction instead mapped the limit to a refusal, the
      reference could not match it on the limit's own stream. *)
  Theorem limit_not_reject s d k n x' : LC -> CallerDec2 s d -> (d = WLimit SLine \/ d = WLimit SHdr) ->
    ImplConn.cbuf n = s -> ~ NC.CNStep early hostv (k, n) (Some (NMid true)) x'.
  Proof.
    intros L H Hd Eb St. assert (Hw : d = WWait SLine \/ d = WWait SHdr \/ d = WWait SLen \/ d = WLimit SLine \/ d = WLimit SHdr)
      by (destruct Hd; auto 6).
    exact (proj2 (wait_sim_caller s d k n _ x' L H Eb Hw St) eq_refl).
  Qed.

  (** ** PC69: the connection model with the revised caller decisions *)
  Definition CallerG2 (s : list Z) (y : D.cout) : Prop := exists d, CallerDec2 s d /\ wout d = Some y.

  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.

  Theorem ngx_caller_profile2 : LC ->
    ConformsOn (ImplConn.kst * ImplConn.nst) (option nev) st nev nev NC.CNInit (EN.CNStepG hostv CallerG2)
      (obind (option nev) (option nev) nev (@Some (option nev)) (fun l => l))
      SInit (NStep D.lim early hostv) (@Some nev) (fun _ x => NC.AllFwdableN hostv x).
  Proof.
    intros L. apply (EN.ngx_contract_profile early hostv part Hh Hp CallerG2).
    intros s y (d & H & Eo). exact (proj1 (caller_classify s d L H) y Eo).
  Qed.
End Final.
