(** * CH: the three callers handed over to each other, on one stream

    CPJ09 ([CallerCompose.callers_run_c_req]) takes three caller runs,
    each from its own start, and premises that each read a prefix of what
    is left of the client's bytes.  Here the runs are linked as nginx
    hands the request over:

    - the header caller starts on the request-line caller's last buffer,
      at [b->pos] where the line ended, in sw_start ([head_start]): the
      request-line handler calls ngx_http_process_request_headers with
      [r->header_in] and [r->state = 0]
      ([Verif_process_line_hand.run_headers_state],
      [PrhHand.headers_entry]);
    - the body caller starts on the header caller's last buffer, one past
      the LF that ended the header, the chunked parser at its start
      ([KStart]) or [rb->rest] the length ([LStart])
      ([PrhHand.headers_exit], [RbHand.kcalls_proj], [lplan_proj]);
    - the client's bytes are what the callers read, in order
      ([stream]): no premise says that a caller read a prefix of
      something else.

    [unified_c_req] (CH09): such a run gives [c_req]'s acceptance on
    [stream].  The pure lemmas first: [hcaller] and the body callers at an
    offset are the same on the stream from that offset (CH06). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecRequestLine SpecProcessLine SpecProcessLineMove SpecLineCaller SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller SpecPrhHeader.
From FvHttp Require NgxPolicy.
From FvNgxBridge Require BridgeHeaders BridgeChunked HeaderReads CallerLine CallerHeader CallerBody CallerCompose ImplDecide.
Import ListNotations.

Module RL := NginxFV.SpecRequestLine.
Module PL := NginxFV.SpecProcessLine.
Module L := NginxFV.SpecProcessLine.
Module MV := NginxFV.SpecProcessLineMove.
Module C := NginxFV.SpecHeader.
Module K := NginxFV.SpecChunked.
Module P := NginxFV.SpecPrhHeader.
Module BH := FvNgxBridge.BridgeHeaders.
Module BC := FvNgxBridge.BridgeChunked.
Module HR := FvNgxBridge.HeaderReads.
Module CL := NginxFV.SpecLineCaller.
Module HSC := NginxFV.SpecHeaderCaller.
Module BSC := NginxFV.SpecBodyCaller.
Module CH := FvNgxBridge.CallerHeader.
Module CB := FvNgxBridge.CallerBody.
Module CC := FvNgxBridge.CallerCompose.
Module D := FvNgxBridge.ImplDecide.

Local Open Scope Z_scope.

(** ** CH06: the header caller from an offset *)

Lemma parse_skipn s a p m : 0 <= a <= p ->
  C.parse false false (skipn (Z.to_nat a) s) (p - a) (HSC.shiftm a m) = CH.shifto a (C.parse false false s p m).
Proof.
  intros H. unfold C.parse. rewrite CL.skipn_skipn_z by lia. replace (a + (p - a)) with p by lia.
  apply CH.run_shift.
Qed.

Lemma hcaller_skipn s a : forall f p, 0 <= a <= p ->
  BH.hcaller f (skipn (Z.to_nat a) s) (p - a) = BH.hcaller f s p.
Proof.
  induction f as [|f IH]; intros p Hp; [reflexivity|]. cbn [BH.hcaller].
  replace (C.parse false false (skipn (Z.to_nat a) s) (p - a) C.fresh) with (CH.shifto a (C.parse false false s p C.fresh))
    by (rewrite <- (parse_skipn s a p C.fresh Hp); reflexivity).
  pose proof (HR.run_bnd s p (skipn (Z.to_nat p) s) p C.fresh (Z.le_refl p) (HR.fresh_bnd p p)) as Bn.
  pose proof (HR.run_done_ge s (skipn (Z.to_nat p) s) p C.fresh) as Ge.
  pose proof (HSC.run_trk s (skipn (Z.to_nat p) s) p p C.fresh (Z.le_refl p) (HSC.trk_start p p C.fresh eq_refl)) as Tk.
  unfold C.parse in *. destruct (C.run false false s p (skipn (Z.to_nat p) s) C.fresh) as [m|k m|k m|m];
    cbn [CH.shifto]; try reflexivity.
  - cbn [HR.obnd] in Bn. specialize (Ge k m eq_refl).
    destruct m as [q h i l iv x1 x2 x3 x4]. unfold HSC.shiftm, HSC.oshift. cbn [C.hns C.hne C.hvs C.hve C.inv] in *.
    destruct Bn as (B1 & B2 & B3 & B4).
    destruct x1 as [x1|]; destruct x2 as [x2|]; destruct x3 as [x3|]; destruct x4 as [x4|]; destruct iv as [z|];
      cbn [option_map HR.ole] in *; try reflexivity.
    replace (k - a + 1) with (k + 1 - a) by lia. rewrite (IH (k + 1)) by lia.
    destruct (z =? 0); [|reflexivity].
    replace (x2 - a - (x1 - a)) with (x2 - x1) by lia. replace (x4 - a - (x3 - a)) with (x4 - x3) by lia.
    unfold HR.ole in *. cbn in B1, B2, B3, B4. rewrite !CH.slice_skipn by lia. reflexivity.
  - cbn in Tk. replace (k - a + 1) with (k + 1 - a) by lia. rewrite CL.skipn_skipn_z by lia.
    f_equal. f_equal. f_equal. lia.
Qed.

(** ** CH06: the chunked body from an offset *)

Lemma kref_skipn W a : K.bytes_ok W -> forall p q sz n out e, CB.KRef W p q sz n out e ->
  K.wf (K.adjust q sz) sz -> 0 <= a <= p ->
  CB.KRef (skipn (Z.to_nat a) W) (p - a) q sz n out (e - a) /\ p < e.
Proof.
  intros Hb p q sz n out e R. induction R as [p q sz k sz1 Hp Er|p q sz k q1 sz1 n out e Hp Er Hk R IH]; intros Hw Ha.
  - pose proof (CB.krun_pos (skipn (Z.to_nat p) W) p (K.adjust q sz) sz) as Ps. rewrite Er in Ps.
    split; [|lia].
    replace (k + 1 - a) with ((k - a) + 1) by lia. apply CB.KRDone with (sz1 := sz1); [lia|].
    rewrite CL.skipn_skipn_z by lia. replace (a + (p - a)) with p by lia.
    pose proof (CB.krun_shift a (skipn (Z.to_nat p) W) (p - a) (K.adjust q sz) sz) as Sh.
    replace (p - a + a) with p in Sh by lia. rewrite Er in Sh.
    destruct (K.run false (p - a) (skipn (Z.to_nat p) W) (K.adjust q sz) sz) as [rc' k' q' s'|k' s'|s'];
      cbn [CB.kshift] in Sh; try discriminate Sh.
    injection Sh as E1 E2. subst. f_equal. lia.
  - pose proof (CB.krun_pos (skipn (Z.to_nat p) W) p (K.adjust q sz) sz) as Ps. rewrite Er in Ps.
    rewrite length_skipn in Ps. destruct Ps as (Ps1 & [[_ Ps2]|[Ps2 _]]); [|discriminate Ps2].
    pose proof (K.run_wf false p _ _ _ (K.bytes_ok_skipn (Z.to_nat p) W Hb) Hw) as Wf. rewrite Er in Wf.
    destruct Wf as ((W1 & _) & _ & _).
    destruct (IH CB.wf_after ltac:(lia)) as (IH1 & IH2).
    split; [|unfold L.blen in Hk; lia].
    assert (Sg : L.seg (skipn (Z.to_nat a) W) (k - a) (k - a + sz1) = L.seg W k (k + sz1)).
    { rewrite CL.seg_skipn by lia. f_equal; lia. }
    rewrite <- Sg. apply CB.KRData with (q1 := q1); [lia| |unfold L.blen in *; rewrite length_skipn; lia|].
    + rewrite CL.skipn_skipn_z by lia. replace (a + (p - a)) with p by lia.
      pose proof (CB.krun_shift a (skipn (Z.to_nat p) W) (p - a) (K.adjust q sz) sz) as Sh.
      replace (p - a + a) with p in Sh by lia. rewrite Er in Sh.
      destruct (K.run false (p - a) (skipn (Z.to_nat p) W) (K.adjust q sz) sz) as [rc' k' q' s'|k' s'|s'];
        cbn [CB.kshift] in Sh; try discriminate Sh.
      injection Sh as E1 E2 E3 E4. subst. f_equal. lia.
    + replace (k - a + sz1) with (k + sz1 - a) by lia. exact IH1.
Qed.

(** The chunked body caller started at [b->pos = o] of its first buffer:
    [c_read_body] on the stream from [o]. *)
Theorem chunked_at w o c k sz1 z ob : K.bytes_ok w -> 0 <= o <= L.blen w ->
  BSC.KStar (BSC.KC w 0 o K.CStart 0 []) c -> BSC.kcall c = K.ODone k sz1 ->
  K.bytes_ok z -> L.blen (BSC.k_w c ++ z) <= K.MAXOFF - 9 -> P.out_chunked ob = 1 ->
  D.c_read_body (skipn (Z.to_nat o) (BSC.k_w c ++ z)) ob =
  D.BDone (BSC.k_out c) (skipn (Z.to_nat (BSC.k_d c + k + 1)) (BSC.k_w c ++ z)).
Proof.
  intros Hb Ho S Dn Bz Hm Ch.
  assert (Bw : K.bytes_ok (BSC.k_w c)) by exact (proj1 (proj2 (proj2 (CB.kinv_star o _ c (CB.kinv_init o w Ho Hb) S)))).
  assert (Bwz : K.bytes_ok (BSC.k_w c ++ z)) by exact (CB.bytes_app _ _ Bw Bz).
  destruct (CB.body_caller o w c k sz1 Ho Hb S Dn z) as (n & R).
  destruct (kref_skipn _ o Bwz _ _ _ _ _ _ R CB.wf_start ltac:(lia)) as (R' & Lt).
  rewrite Z.sub_diag in R'.
  assert (Bs : K.bytes_ok (skipn (Z.to_nat o) (BSC.k_w c ++ z))) by exact (K.bytes_ok_skipn _ _ Bwz).
  assert (Ms : L.blen (skipn (Z.to_nat o) (BSC.k_w c ++ z)) <= K.MAXOFF - 9)
    by (unfold L.blen in *; rewrite length_skipn; lia).
  pose proof (CB.kref_count _ _ _ _ _ _ _ Bs CB.wf_start R') as Cn.
  unfold D.c_read_body. rewrite Ch, Z.eqb_refl.
  rewrite (CB.kref_caller _ _ _ _ _ _ _ Bs Ms CB.wf_start R'); [|unfold L.blen in Cn; lia].
  cbn [app]. rewrite CL.skipn_skipn_z by lia. f_equal. f_equal. f_equal. lia.
Qed.

(** ** CH06: the Content-Length body from an offset *)

Definition LInvO (o n : Z) (c : BSC.lcfg) : Prop :=
  0 <= BSC.l_d c <= L.blen (BSC.l_w c) /\ 0 <= BSC.l_p c <= L.blen (BSC.lbuf c) /\
  0 <= o <= BSC.l_d c + BSC.l_p c /\ BSC.l_rest c = n - (BSC.l_d c + BSC.l_p c - o) /\
  BSC.l_out c = L.seg (BSC.l_w c) o (BSC.l_d c + BSC.l_p c).

Lemma linvo_step o n c c' : LInvO o n c -> BSC.LStep c c' -> LInvO o n c'.
Proof.
  intros (Hd & Hp & Ho & Hr & Hout) St.
  assert (Lb : L.blen (BSC.lbuf c) = L.blen (BSC.l_w c) - BSC.l_d c) by (apply CL.blen_skipn; lia).
  destruct St as [c more|c t Ht Hpt|c Pf]; rewrite ?CB.blen_L, ?CB.seg_L in *;
    unfold LInvO, BSC.lbuf in *; cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out] in *.
  - assert (Lw : L.blen (BSC.l_w c ++ more) = L.blen (BSC.l_w c) + L.blen more) by apply CL.blen_app.
    assert (Lm : 0 <= L.blen more) by (unfold L.blen; lia).
    assert (Lb' : L.blen (skipn (Z.to_nat (BSC.l_d c)) (BSC.l_w c ++ more)) = L.blen (BSC.l_w c ++ more) - BSC.l_d c)
      by (apply CL.blen_skipn; lia).
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hr|].
    rewrite Hout, CB.seg_app_l by lia. reflexivity.
  - split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    rewrite Hout, CL.seg_skipn by lia. rewrite <- CL.seg_split by lia. try (f_equal; lia).
  - assert (L0 : L.blen (skipn (Z.to_nat (BSC.l_d c + BSC.l_p c)) (BSC.l_w c)) = 0) by (rewrite CL.blen_skipn by lia; lia).
    rewrite L0. split; [lia|]. split; [lia|]. rewrite Z.add_0_r. split; [lia|]. split; assumption.
Qed.

Lemma linvo_star o n c c' : LInvO o n c -> BSC.LStarB c c' -> LInvO o n c'.
Proof. intros I S. induction S as [c|c c1 c2 St _ IH]; [exact I|]. exact (IH (linvo_step o n c c1 I St)). Qed.

Theorem length_at w o c z ob : P.out_chunked ob <> 1 -> 0 <= P.out_content_length_n ob -> 0 <= o <= L.blen w ->
  BSC.LStarB (BSC.LC w 0 o (P.out_content_length_n ob) []) c -> BSC.l_rest c = 0 ->
  D.c_read_body (skipn (Z.to_nat o) (BSC.l_w c ++ z)) ob =
  D.BDone (BSC.l_out c) (skipn (Z.to_nat (BSC.l_d c + BSC.l_p c)) (BSC.l_w c ++ z)).
Proof.
  intros Ch Hn Ho S Z0. set (n := P.out_content_length_n ob) in *.
  assert (I : LInvO o n c).
  { refine (linvo_star o n _ c _ S).
    unfold LInvO, BSC.lbuf; cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out Z.to_nat skipn].
    split; [unfold L.blen; lia|]. split; [exact Ho|]. split; [lia|]. split; [lia|].
    unfold L.seg. rewrite Z.sub_diag. reflexivity. }
  destruct I as (Hd & Hp & Hoo & Hr & Hout).
  assert (Lb : L.blen (BSC.lbuf c) = L.blen (BSC.l_w c) - BSC.l_d c) by (apply CL.blen_skipn; lia).
  assert (Lz : L.blen (BSC.l_w c ++ z) = L.blen (BSC.l_w c) + L.blen z) by apply CL.blen_app.
  unfold D.c_read_body. fold n. rewrite (proj2 (Z.eqb_neq _ _) Ch), (proj2 (Z.ltb_ge _ _) Hn).
  rewrite length_skipn. unfold L.blen in *. rewrite (proj2 (Z.ltb_ge _ _)) by lia.
  rewrite Hout. unfold L.seg. rewrite firstn_skipn_comm.
  f_equal.
  - rewrite firstn_app. replace (Z.to_nat o + Z.to_nat n - length (BSC.l_w c))%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r, skipn_firstn_comm. f_equal. lia.
  - rewrite skipn_skipn. f_equal. lia.
Qed.

(** ** Each caller only appends to its stream *)

Lemma lstar_grow c c' : CL.LStar c c' -> exists r, CL.c_w c' = CL.c_w c ++ r.
Proof.
  induction 1 as [c|c c1 c2 St _ (r & IH)]; [exists []; rewrite app_nil_r; reflexivity|].
  destruct St; cbn [CL.c_w] in *; rewrite IH; [exists (more ++ r); rewrite app_assoc; reflexivity|..];
    exists r; reflexivity.
Qed.

Lemma hstar_grow c c' : HSC.HStar c c' -> exists r, HSC.h_w c' = HSC.h_w c ++ r.
Proof.
  induction 1 as [c|c c1 c2 St _ (r & IH)]; [exists []; rewrite app_nil_r; reflexivity|].
  destruct St; cbn [HSC.h_w] in *; rewrite IH; [exists (more ++ r); rewrite app_assoc; reflexivity|..];
    exists r; reflexivity.
Qed.

Lemma kstar_grow c c' : BSC.KStar c c' -> exists r, BSC.k_w c' = BSC.k_w c ++ r.
Proof.
  induction 1 as [c|c c1 c2 St _ (r & IH)]; [exists []; rewrite app_nil_r; reflexivity|].
  destruct St; cbn [BSC.k_w] in *; rewrite IH; [exists (more ++ r); rewrite app_assoc; reflexivity|..];
    exists r; reflexivity.
Qed.

Lemma lstarb_grow c c' : BSC.LStarB c c' -> exists r, BSC.l_w c' = BSC.l_w c ++ r.
Proof.
  induction 1 as [c|c c1 c2 St _ (r & IH)]; [exists []; rewrite app_nil_r; reflexivity|].
  destruct St; cbn [BSC.l_w] in *; rewrite IH; [exists (more ++ r); rewrite app_assoc; reflexivity|..];
    exists r; reflexivity.
Qed.

(** ** CH05: the body, started where the header ended *)

(** [BodyAt ob w o r out e]: the body caller for the framing [ob] says,
    started on the buffer [w] at [b->pos = o], read the stream [r] and took
    [out]; the body ends at [e] of [r].  No body: nothing is read.  The
    chunked parser starts in its first state with no size (the first call
    allocates [*rb->chunked]); the length filter starts with the length. *)
Inductive BodyAt (ob : P.prh_out) (w : list Z) (o : Z) : list Z -> list Z -> Z -> Prop :=
| BANone : P.out_chunked ob <> 1 -> P.out_content_length_n ob < 0 -> BodyAt ob w o w [] o
| BALength c : P.out_chunked ob <> 1 -> 0 <= P.out_content_length_n ob ->
    BSC.LStarB (BSC.LC w 0 o (P.out_content_length_n ob) []) c -> BSC.l_rest c = 0 ->
    BodyAt ob w o (BSC.l_w c) (BSC.l_out c) (BSC.l_d c + BSC.l_p c)
| BAChunked c kb sz1 : P.out_chunked ob = 1 -> K.bytes_ok w ->
    BSC.KStar (BSC.KC w 0 o K.CStart 0 []) c -> BSC.kcall c = K.ODone kb sz1 ->
    BodyAt ob w o (BSC.k_w c) (BSC.k_out c) (BSC.k_d c + kb + 1).

Lemma body_at_grow ob w o r out e : BodyAt ob w o r out e -> exists rb, r = w ++ rb.
Proof.
  destruct 1 as [_ _|c _ _ S _|c kb sz1 _ _ S _].
  - exists []. rewrite app_nil_r. reflexivity.
  - destruct (lstarb_grow _ _ S) as (rb & E). exists rb. exact E.
  - destruct (kstar_grow _ _ S) as (rb & E). exists rb. exact E.
Qed.

Theorem body_at_c_req ob w o r out e z : BodyAt ob w o r out e -> CC.BodyLater ob r z -> 0 <= o <= L.blen w ->
  D.c_read_body (skipn (Z.to_nat o) (r ++ z)) ob = D.BDone out (skipn (Z.to_nat e) (r ++ z)).
Proof.
  intros B Lt Ho. destruct B as [Ch Hn|c Ch Hn S Z0|c kb sz1 Ch Hb S Dn].
  - unfold D.c_read_body. rewrite (proj2 (Z.eqb_neq _ _) Ch), (proj2 (Z.ltb_lt _ _) Hn). reflexivity.
  - exact (length_at w o c z ob Ch Hn Ho S Z0).
  - destruct (Lt Ch) as [Bz Hm]. exact (chunked_at w o c kb sz1 z ob Hb Ho S Dn Bz Hm Ch).
Qed.

(** ** CH09: one run, handed over, to [c_req] *)

Lemma run_hdone s : forall l k m k' m', C.run false false s k l m = C.OHDone k' m' ->
  k <= k' < k + Z.of_nat (length l).
Proof.
  induction l as [|c l IH]; intros k m k' m' H; cbn [C.run] in H; [discriminate H|].
  destruct (C.step false false s k c m); try discriminate H.
  - apply IH in H. cbn [length]. lia.
  - injection H as <- _. cbn [length]. lia.
Qed.

(** The header caller's start: the request-line caller's last buffer, at
    [b->pos = k1] where the line ended, sw_start. *)
Definition head_start (c1 : CL.cfg) (k1 : Z) : HSC.hcfg := HSC.HC (CL.cbuf c1) 0 k1 k1 C.fresh 0 [].

(** The client's bytes: what the three callers read, in order, then [z]. *)
Definition stream (c1 : CL.cfg) (c2 : HSC.hcfg) (r3 z : list Z) : list Z :=
  firstn (Z.to_nat (CL.c_d c1)) (CL.c_w c1) ++ firstn (Z.to_nat (HSC.h_d c2)) (HSC.h_w c2) ++ r3 ++ z.

Theorem unified_c_req early w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> 1000 <= ver ->
  HSC.HStar (head_start c1 k1) c2 ->
  C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
  let W := stream c1 c2 r3 z in
  let r := RL.parse W 0 RL.fresh in
  RL.s_rs (RL.r_st r) = RL.PAt a -> RL.s_me (RL.r_st r) = RL.PAt e ->
  D.c_host_ok W (RL.r_st r) = true ->
  D.t_handle (map D.bpair (HSC.h_fs c2)) = Some st ->
  let o := P.spec_process_request_header (D.c_prh_in (RL.s_method (RL.r_st r)) ver st) in
  P.out_ret o = P.NGX_OK ->
  BodyAt o (HSC.hbuf c2) (kh + 1) r3 out e3 -> CC.BodyLater o r3 z ->
  D.c_req early W =
    D.CAcc (D.CReq (D.zsl W a (e + 1)) (D.t_target W) ver (HSC.h_fs c2) out) (skipn (Z.to_nat e3) (r3 ++ z))
      (D.t_close (D.vdec ver) st || early (D.bs (D.zsl W a (e + 1))) (D.bs (D.t_target W))).
Proof.
  intros S1 Ok Pk Vr Hv S2 Dn W r Ra Me Ho Th o Ro B Lt.
  (* where the line ended *)
  assert (H0 : 0 <= 0 <= PL.blen w1) by (unfold PL.blen; lia).
  pose proof (CL.inv_star 0 _ c1 (CL.inv_init 0 w1 H0) S1) as (Hd1 & (Rp1 & Rp2 & _) & _).
  assert (Hk1 : 0 <= k1 <= PL.blen (CL.cbuf c1)).
  { assert (Hp : 0 <= CL.c_pos c1 <= Z.of_nat (length (CL.cbuf c1))) by (unfold PL.blen in Rp2; lia).
    destruct (RL.parse_pos (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1) Hp) as (P1 & _).
    unfold RL.pos_after in P1. rewrite Pk in P1. unfold PL.blen. lia. }
  (* the header caller's stream starts with the line's buffer *)
  pose proof (CH.hinv_star k1 _ c2 (CH.hinv_init k1 (CL.cbuf c1) Hk1) S2) as (Hd2 & (Hp0 & Hp2) & Hpb & _).
  destruct (hstar_grow _ _ S2) as (rh & Eh). cbn [head_start HSC.h_w] in Eh.
  destruct (body_at_grow _ _ _ _ _ _ B) as (rb & Eb).
  assert (Kh : HSC.h_pos c2 <= kh < PL.blen (HSC.hbuf c2)).
  { unfold C.parse in Dn. pose proof (run_hdone _ _ _ _ _ _ Dn) as Q. rewrite length_skipn in Q.
    unfold PL.blen in *. lia. }
  set (M := rb ++ z).
  assert (EW : W = CL.c_w c1 ++ rh ++ M).
  { unfold W, stream, M. rewrite Eb. repeat rewrite <- app_assoc.
    assert (A : firstn (Z.to_nat (HSC.h_d c2)) (HSC.h_w c2) ++ HSC.hbuf c2 = HSC.h_w c2) by apply firstn_skipn.
    assert (Bc : firstn (Z.to_nat (CL.c_d c1)) (CL.c_w c1) ++ CL.cbuf c1 = CL.c_w c1) by apply firstn_skipn.
    rewrite (app_assoc (firstn _ (HSC.h_w c2)) (HSC.hbuf c2)), A, Eh. repeat rewrite <- app_assoc.
    rewrite (app_assoc (firstn _ (CL.c_w c1)) (CL.cbuf c1)), Bc. reflexivity. }
  assert (Es : skipn (Z.to_nat (CL.c_d c1)) W = HSC.h_w c2 ++ M).
  { rewrite EW, Eh. unfold CL.cbuf. rewrite skipn_app. unfold PL.blen in Hd1.
    replace (Z.to_nat (CL.c_d c1) - length (CL.c_w c1))%nat with 0%nat by lia.
    rewrite skipn_O, !app_assoc. reflexivity. }
  assert (Es2 : skipn (Z.to_nat (HSC.h_d c2)) (HSC.h_w c2 ++ M) = r3 ++ z).
  { unfold M. rewrite skipn_app. unfold PL.blen in Hd2.
    replace (Z.to_nat (HSC.h_d c2) - length (HSC.h_w c2))%nat with 0%nat by lia.
    rewrite skipn_O, Eb. unfold HSC.hbuf. rewrite <- !app_assoc. reflexivity. }
  (* the request line *)
  assert (Na : RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN)
    by (rewrite Ok; discriminate).
  destruct (CC.line_c_req w1 c1 (rh ++ M) S1 Na) as (E1 & E2 & E3 & _).
  rewrite <- EW in E1, E2, E3. rewrite Pk in E3. cbn [option_map] in E3. rewrite Vr in E2.
  (* the header *)
  set (s1 := skipn (Z.to_nat (k1 + CL.c_d c1)) W).
  assert (Es1 : s1 = skipn (Z.to_nat k1) (HSC.h_w c2 ++ M)).
  { unfold s1. rewrite <- Es, CL.skipn_skipn_z by lia. f_equal. f_equal. lia. }
  assert (Eh1 : BH.hcaller (S (S (length s1))) s1 0 = BH.HCDone (HSC.h_fs c2) (skipn (Z.to_nat (kh + 1)) (r3 ++ z))).
  { pose proof (CH.header_caller k1 (CL.cbuf c1) c2 kh m1 Hk1 S2 Dn M) as Hc.
    rewrite <- (hcaller_skipn (HSC.h_w c2 ++ M) k1 _ k1 ltac:(lia)), Z.sub_diag, <- Es1 in Hc.
    rewrite (CC.hcaller_fuel s1 _ 0 _ _ (Z.le_refl 0) Hc (S (S (length s1)))) by lia.
    f_equal. rewrite <- Es2, CL.skipn_skipn_z by lia. f_equal. f_equal. lia. }
  (* the body *)
  assert (Eb2 : D.c_read_body (skipn (Z.to_nat (kh + 1)) (r3 ++ z)) o = D.BDone out (skipn (Z.to_nat e3) (r3 ++ z))).
  { apply (body_at_c_req o (HSC.hbuf c2) (kh + 1) r3 out e3 z B Lt). unfold PL.blen in *. lia. }
  (* c_req *)
  unfold D.c_req. subst r. rewrite E1, Ok, E3, E2.
  change (RL.NGX_OK =? RL.NGX_AGAIN) with false. change (negb (RL.NGX_OK =? RL.NGX_OK)) with false.
  cbv iota. rewrite Ra, Me, Ho. cbn [negb]. rewrite (proj2 (Z.ltb_ge ver 1000) Hv).
  fold s1. rewrite Eh1, Th. fold o. rewrite Ro, Z.eqb_refl. cbn [negb]. rewrite Eb2. reflexivity.
Qed.

(** Through [c_req_enc], on the nginx model the main theorems use: when
    the client's bytes [D.zs x] are what the handed-over callers read. *)
Corollary unified_model early x w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> 1000 <= ver ->
  HSC.HStar (head_start c1 k1) c2 ->
  C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
  D.zs x = stream c1 c2 r3 z ->
  let r := RL.parse (D.zs x) 0 RL.fresh in
  RL.s_rs (RL.r_st r) = RL.PAt a -> RL.s_me (RL.r_st r) = RL.PAt e ->
  D.c_host_ok (D.zs x) (RL.r_st r) = true ->
  D.t_handle (map D.bpair (HSC.h_fs c2)) = Some st ->
  let o := P.spec_process_request_header (D.c_prh_in (RL.s_method (RL.r_st r)) ver st) in
  P.out_ret o = P.NGX_OK ->
  BodyAt o (HSC.hbuf c2) (kh + 1) r3 out e3 -> CC.BodyLater o r3 z ->
  D.cenc (NgxPolicy.ngx_full_mr_close D.lim early x) =
    D.CAcc (D.CReq (D.zsl (D.zs x) a (e + 1)) (D.t_target (D.zs x)) ver (HSC.h_fs c2) out) (skipn (Z.to_nat e3) (r3 ++ z))
      (D.t_close (D.vdec ver) st || early (D.bs (D.zsl (D.zs x) a (e + 1))) (D.bs (D.t_target (D.zs x)))).
Proof.
  intros S1 Ok Pk Vr Hv S2 Dn Ex r Ra Me Ho Th o Ro B Lt.
  rewrite <- D.c_req_enc. subst r o. rewrite Ex in *.
  exact (unified_c_req early w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z S1 Ok Pk Vr Hv S2 Dn Ra Me Ho Th Ro B Lt).
Qed.
