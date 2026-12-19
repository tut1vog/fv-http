(** * CC08: the composed caller and [c_req]

    [ImplDecide.c_req] decides a request with three calls on the client's
    bytes [s]:

    - [RL.parse s 0 RL.fresh], the request line;
    - [BH.hcaller (S (S (length s1))) s1 0] on [s1], the bytes after it;
    - [c_read_body s2 o] on [s2], the bytes after the header: a chunked
      body with [BridgeChunked.caller], else [firstn]/[skipn] of
      [Content-Length].

    The rest of [c_req] (the host check, [t_handle], the C
    [spec_process_request_header], the close decision) is a function of
    what these three return and of [s].  Here each of the three is what
    the corresponding caller state machine (CC02–CC07) returns on the
    bytes it read, extended by any later bytes:

    - [line_c_req]: the request-line caller's code, version, [b->pos] and
      the fields it saved in [*r] (moved to the buffer's offsets);
    - [header_c_req]: the header caller's names, values and rest, with
      [c_req]'s fuel ([hcaller_fuel]);
    - [body_c_req_chunked], [body_c_req_length]: the body callers'
      data and rest;
    - [callers_c_req]: the three, glued on one stream. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecRequestLine SpecProcessLine SpecProcessLineMove SpecLineCaller SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller SpecPrhHeader.
From FvHttp Require NgxPolicy.
From FvNgxBridge Require BridgeHeaders BridgeChunked HeaderReads CallerLine CallerHeader CallerBody ImplDecide.
Import ListNotations.

Module RL := NginxFV.SpecRequestLine.
Module PL := NginxFV.SpecProcessLine.
Module MV := NginxFV.SpecProcessLineMove.
Module C := NginxFV.SpecHeader.
Module K := NginxFV.SpecChunked.
Module P := NginxFV.SpecPrhHeader.
Module BH := FvNgxBridge.BridgeHeaders.
Module BC := FvNgxBridge.BridgeChunked.
Module HR := FvNgxBridge.HeaderReads.
Module CL := NginxFV.SpecLineCaller.
Module CLW := FvNgxBridge.CallerLine.
Module CH := FvNgxBridge.CallerHeader.
Module HSC := NginxFV.SpecHeaderCaller.
Module BSC := NginxFV.SpecBodyCaller.
Module CB := FvNgxBridge.CallerBody.
Module D := FvNgxBridge.ImplDecide.

Local Open Scope Z_scope.

(** ** The request line *)

(** A call that does not return NGX_AGAIN on [w] returns the same on any
    extension of [w]. *)
Lemma rl_parse_ext w z : RL.r_rc (RL.parse w 0 RL.fresh) <> RL.NGX_AGAIN ->
  RL.parse (w ++ z) 0 RL.fresh = RL.parse w 0 RL.fresh.
Proof.
  intros Na. unfold RL.parse in *. cbn [Z.to_nat skipn] in *.
  rewrite RL.run_app, RL.run_app_buf; [| lia | cbn; lia | unfold RL.mok; cbn; intros X; discriminate X].
  destruct (RL.run w 0 w RL.fresh) eqn:E; [exfalso; apply Na; reflexivity|reflexivity|reflexivity].
Qed.

Theorem line_c_req w c z : CL.LStar (CL.Cfg w 0 0 RL.PNull 0 RL.fresh) c ->
  RL.r_rc (RL.parse (CL.cbuf c) (CL.c_pos c) (CL.c_m c)) <> RL.NGX_AGAIN ->
  let R := RL.parse (CL.cbuf c) (CL.c_pos c) (CL.c_m c) in
  let G := RL.parse (CL.c_w c ++ z) 0 RL.fresh in
  RL.r_rc G = RL.r_rc R /\ RL.r_version G = RL.r_version R /\
  RL.r_pos G = option_map (fun k => k + CL.c_d c) (RL.r_pos R) /\ RL.r_st R = MV.shift (CL.c_d c) (RL.r_st G).
Proof.
  intros S Na. cbv zeta.
  assert (H0 : 0 <= 0 <= PL.blen w) by (unfold PL.blen; lia).
  destruct (CLW.line_caller 0 w c H0 S Na) as (E1 & E2 & E3). cbv zeta in E1, E2, E3.
  pose proof (CLW.line_caller_state 0 w c H0 S Na) as E4.
  rewrite rl_parse_ext by (rewrite <- E1; exact Na).
  split; [auto|]. split; [auto|]. split; [exact E3|exact E4].
Qed.

(** ** The header *)

(** [hcaller] needs at most one round per byte, and more fuel changes
    nothing. *)
Lemma hcaller_fuel s : forall f p fs r, 0 <= p -> BH.hcaller f s p = BH.HCDone fs r ->
  forall g, (Z.to_nat (Z.of_nat (length s) - p) < g)%nat -> BH.hcaller g s p = BH.HCDone fs r.
Proof.
  induction f as [|f IH]; intros p fs r Hp H g Hg; [discriminate H|].
  destruct g as [|g]; [lia|]. cbn [BH.hcaller] in H |- *.
  destruct (C.parse false false s p C.fresh) as [m|k m|k m|m] eqn:P; try exact H.
  assert (K1 : p <= k) by (unfold C.parse in P; exact (HR.run_done_ge _ _ _ _ _ _ P)).
  assert (K2 : k < Z.of_nat (length s)) by exact (HR.parse_done_lt _ _ _ _ _ Hp P).
  destruct (C.hns m) as [a|], (C.hne m) as [b|], (C.hvs m) as [v|], (C.hve m) as [t|], (C.inv m) as [z|]; try exact H.
  destruct (z =? 0).
  - destruct (BH.hcaller f s (k + 1)) as [fs' r'| |] eqn:Hf; try discriminate H.
    rewrite (IH (k + 1) fs' r' ltac:(lia) Hf g ltac:(lia)). exact H.
  - exact (IH (k + 1) fs r ltac:(lia) H g ltac:(lia)).
Qed.

Theorem header_c_req w c kh m1 z : HSC.HStar (HSC.HC w 0 0 0 C.fresh 0 []) c ->
  C.parse false false (HSC.hbuf c) (HSC.h_pos c) (HSC.h_m c) = C.OHDone kh m1 ->
  BH.hcaller (S (S (length (HSC.h_w c ++ z)))) (HSC.h_w c ++ z) 0 =
  BH.HCDone (HSC.h_fs c) (skipn (Z.to_nat (HSC.h_d c + kh + 1)) (HSC.h_w c ++ z)).
Proof.
  intros S Dn.
  pose proof (CH.header_caller 0 w c kh m1 ltac:(unfold PL.blen; lia) S Dn z) as E.
  apply (hcaller_fuel _ _ _ _ _ (Z.le_refl 0) E). lia.
Qed.

(** ** The body *)

Theorem body_c_req_chunked w c kb sz1 z o : K.bytes_ok w ->
  BSC.KStar (BSC.KC w 0 0 K.CStart 0 []) c -> BSC.kcall c = K.ODone kb sz1 ->
  K.bytes_ok z -> PL.blen (BSC.k_w c ++ z) <= K.MAXOFF - 9 -> P.out_chunked o = 1 ->
  D.c_read_body (BSC.k_w c ++ z) o = D.BDone (BSC.k_out c) (skipn (Z.to_nat (BSC.k_d c + kb + 1)) (BSC.k_w c ++ z)).
Proof.
  intros Hb S Dn Bz Hm Ch. unfold D.c_read_body. rewrite Ch, Z.eqb_refl.
  rewrite (CB.body_caller_bc w c kb sz1 z Hb S Dn Bz Hm). reflexivity.
Qed.

Theorem body_c_req_length w c z o : P.out_chunked o <> 1 -> 0 <= P.out_content_length_n o ->
  BSC.LStarB (BSC.LC w 0 0 (P.out_content_length_n o) []) c -> BSC.l_rest c = 0 ->
  D.c_read_body (BSC.l_w c ++ z) o = D.BDone (BSC.l_out c) (skipn (Z.to_nat (BSC.l_d c + BSC.l_p c)) (BSC.l_w c ++ z)).
Proof.
  intros Ch Hn S Z0. destruct (CB.length_caller _ w c Hn S Z0) as (Eo & Ep & Hl).
  unfold D.c_read_body. rewrite (proj2 (Z.eqb_neq _ _) Ch).
  rewrite (proj2 (Z.ltb_ge _ _) Hn).
  assert (Lz : PL.blen (BSC.l_w c ++ z) = PL.blen (BSC.l_w c) + PL.blen z) by apply CL.blen_app.
  unfold PL.blen in *. rewrite (proj2 (Z.ltb_ge _ _)) by lia.
  rewrite Eo, Ep, firstn_app. replace (Z.to_nat (P.out_content_length_n o) - length (BSC.l_w c))%nat with 0%nat by lia.
  rewrite firstn_O, app_nil_r. reflexivity.
Qed.

(** ** CPJ08: one body relation for the three framings

    [BodyRun o w r out e]: given the header's output [o] and the bytes
    [w] the body caller starts on, a body caller ran to completion,
    having read [r], returned [out], and consumed the first [e] bytes.
    The three cases are [c_read_body]'s three branches: no body
    (neither chunked nor a [Content-Length]: [n < 0]), a fixed length
    ([LStarB] to [l_rest = 0]) and chunked ([KStar] to NGX_DONE).  The
    [LStarB] and [KStar] steps are the ones [RbProj.ostep_proj] and
    [RbProj.kfinal_proj] in fv-nginx project the C filters onto. *)
Inductive BodyRun (o : P.prh_out) (w : list Z) : list Z -> list Z -> nat -> Prop :=
| BRNone : P.out_chunked o <> 1 -> P.out_content_length_n o < 0 ->
    BodyRun o w w [] 0
| BRLength c : P.out_chunked o <> 1 -> 0 <= P.out_content_length_n o ->
    BSC.LStarB (BSC.LC w 0 0 (P.out_content_length_n o) []) c -> BSC.l_rest c = 0 ->
    BodyRun o w (BSC.l_w c) (BSC.l_out c) (Z.to_nat (BSC.l_d c + BSC.l_p c))
| BRChunked c kb sz1 : P.out_chunked o = 1 -> K.bytes_ok w ->
    BSC.KStar (BSC.KC w 0 0 K.CStart 0 []) c -> BSC.kcall c = K.ODone kb sz1 ->
    BodyRun o w (BSC.k_w c) (BSC.k_out c) (Z.to_nat (BSC.k_d c + kb + 1)).

(** The chunked filter's contract bounds the offsets it sees; the later
    bytes [z] then need the same byte range and bound.  The other two
    framings need nothing of [z]. *)
Definition BodyLater (o : P.prh_out) (r z : list Z) : Prop :=
  P.out_chunked o = 1 -> K.bytes_ok z /\ PL.blen (r ++ z) <= K.MAXOFF - 9.

Theorem body_c_req o w r out e z : BodyRun o w r out e -> BodyLater o r z ->
  D.c_read_body (r ++ z) o = D.BDone out (skipn e (r ++ z)).
Proof.
  intros B L. destruct B as [Ch Hn | c Ch Hn S Z0 | c kb sz1 Ch Hb S Dn].
  - unfold D.c_read_body. rewrite (proj2 (Z.eqb_neq _ _) Ch).
    rewrite (proj2 (Z.ltb_lt _ _) Hn). reflexivity.
  - exact (body_c_req_length w c z o Ch Hn S Z0).
  - destruct (L Ch) as [Bz Hm]. eapply (body_c_req_chunked w c kb sz1); eassumption.
Qed.

(** ** The three, on one stream *)

(** The client sends [W].  The request-line caller read a prefix of it
    and returned NGX_OK with [b->pos] at [k1] of its buffer; the header
    caller read a prefix of what follows and returned the end of the
    header; the chunked body caller read a prefix of what follows that and
    returned NGX_DONE.  Then the three calls [c_req] makes on [W] return
    what the callers returned. *)
Theorem callers_c_req W c1 w1 k1 c2 w2 kh m1 c3 w3 kb sz1 :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  firstn (length (CL.c_w c1)) W = CL.c_w c1 ->
  let s1 := skipn (Z.to_nat (k1 + CL.c_d c1)) W in
  HSC.HStar (HSC.HC w2 0 0 0 C.fresh 0 []) c2 ->
  C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
  firstn (length (HSC.h_w c2)) s1 = HSC.h_w c2 ->
  let s2 := skipn (Z.to_nat (HSC.h_d c2 + kh + 1)) s1 in
  K.bytes_ok w3 -> BSC.KStar (BSC.KC w3 0 0 K.CStart 0 []) c3 -> BSC.kcall c3 = K.ODone kb sz1 ->
  firstn (length (BSC.k_w c3)) s2 = BSC.k_w c3 -> K.bytes_ok s2 -> PL.blen s2 <= K.MAXOFF - 9 ->
  RL.r_rc (RL.parse W 0 RL.fresh) = RL.NGX_OK /\
  RL.r_pos (RL.parse W 0 RL.fresh) = Some (k1 + CL.c_d c1) /\
  RL.r_st (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = MV.shift (CL.c_d c1) (RL.r_st (RL.parse W 0 RL.fresh)) /\
  BH.hcaller (S (S (length s1))) s1 0 = BH.HCDone (HSC.h_fs c2) s2 /\
  (forall o, P.out_chunked o = 1 ->
     D.c_read_body s2 o = D.BDone (BSC.k_out c3) (skipn (Z.to_nat (BSC.k_d c3 + kb + 1)) s2)).
Proof.
  intros S1 Ok Pk Pw1 s1 S2 Dn Pw2 s2 B3 S3 Dk Pw3 Bs2 Hm.
  assert (Na : RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN)
    by (rewrite Ok; discriminate).
  assert (EW : W = CL.c_w c1 ++ skipn (length (CL.c_w c1)) W) by (rewrite <- Pw1 at 1; symmetry; apply firstn_skipn).
  destruct (line_c_req w1 c1 (skipn (length (CL.c_w c1)) W) S1 Na) as (E1 & _ & E3 & E4).
  rewrite <- EW in E1, E3, E4. rewrite Pk in E3. cbn [option_map] in E3.
  assert (E1' : RL.r_rc (RL.parse W 0 RL.fresh) = RL.NGX_OK) by (rewrite E1; exact Ok).
  assert (Es1 : s1 = HSC.h_w c2 ++ skipn (length (HSC.h_w c2)) s1) by (rewrite <- Pw2 at 1; symmetry; apply firstn_skipn).
  assert (Es2 : s2 = BSC.k_w c3 ++ skipn (length (BSC.k_w c3)) s2) by (rewrite <- Pw3 at 1; symmetry; apply firstn_skipn).
  split; [exact E1'|]. split; [exact E3|]. split; [exact E4|]. split.
  - rewrite Es1. rewrite (header_c_req w2 c2 kh m1 _ S2 Dn). rewrite <- Es1. reflexivity.
  - intros o Ch. rewrite Es2.
    assert (Bz : K.bytes_ok (skipn (length (BSC.k_w c3)) s2)) by (apply K.bytes_ok_skipn; exact Bs2).
    rewrite (body_c_req_chunked w3 c3 kb sz1 _ o B3 S3 Dk Bz ltac:(rewrite <- Es2; exact Hm) Ch).
    rewrite <- Es2. reflexivity.
Qed.

(** ** CC09: what [c_req] accepts is what the callers returned *)

(** When [c_req] accepts a request (HTTP/1.x), its header lines are the
    header caller's, and its body and rest are what [c_read_body] returns
    on the bytes after the header caller's end; for a chunked body, the
    chunked caller's data and rest. *)
Theorem callers_accept early W c1 w1 k1 ver c2 w2 kh m1 c3 w3 kb sz1 q r cl :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> 1000 <= ver ->
  firstn (length (CL.c_w c1)) W = CL.c_w c1 ->
  let s1 := skipn (Z.to_nat (k1 + CL.c_d c1)) W in
  HSC.HStar (HSC.HC w2 0 0 0 C.fresh 0 []) c2 ->
  C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
  firstn (length (HSC.h_w c2)) s1 = HSC.h_w c2 ->
  let s2 := skipn (Z.to_nat (HSC.h_d c2 + kh + 1)) s1 in
  K.bytes_ok w3 -> BSC.KStar (BSC.KC w3 0 0 K.CStart 0 []) c3 -> BSC.kcall c3 = K.ODone kb sz1 ->
  firstn (length (BSC.k_w c3)) s2 = BSC.k_w c3 -> K.bytes_ok s2 -> PL.blen s2 <= K.MAXOFF - 9 ->
  D.c_req early W = D.CAcc q r cl ->
  D.c_fs q = HSC.h_fs c2 /\ D.c_v q = ver /\
  exists o, D.c_read_body s2 o = D.BDone (D.c_body q) r /\
    (P.out_chunked o = 1 -> D.c_body q = BSC.k_out c3 /\ r = skipn (Z.to_nat (BSC.k_d c3 + kb + 1)) s2).
Proof.
  intros S1 Ok Pk Vr Hv Pw1 s1 S2 Dn Pw2 s2 B3 S3 Dk Pw3 Bs2 Hm Acc.
  destruct (callers_c_req W c1 w1 k1 c2 w2 kh m1 c3 w3 kb sz1 S1 Ok Pk Pw1 S2 Dn Pw2 B3 S3 Dk Pw3 Bs2 Hm)
    as (E1 & E3 & _ & Eh & Eb).
  assert (Na : RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN)
    by (rewrite Ok; discriminate).
  assert (EW : W = CL.c_w c1 ++ skipn (length (CL.c_w c1)) W) by (rewrite <- Pw1 at 1; symmetry; apply firstn_skipn).
  destruct (line_c_req w1 c1 (skipn (length (CL.c_w c1)) W) S1 Na) as (_ & E2 & _ & _).
  rewrite <- EW, Vr in E2.
  unfold D.c_req in Acc. cbv zeta in Acc. rewrite E1, E3, E2 in Acc.
  change (RL.NGX_OK =? RL.NGX_AGAIN) with false in Acc. change (negb (RL.NGX_OK =? RL.NGX_OK)) with false in Acc.
  cbv iota in Acc.
  destruct (RL.s_rs (RL.r_st (RL.parse W 0 RL.fresh))) as [| |a]; try discriminate Acc.
  destruct (RL.s_me (RL.r_st (RL.parse W 0 RL.fresh))) as [| |e]; try discriminate Acc.
  destruct (negb (D.c_host_ok W (RL.r_st (RL.parse W 0 RL.fresh)))); [discriminate Acc|].
  rewrite (proj2 (Z.ltb_ge ver 1000) Hv) in Acc.
  subst s1 s2. rewrite Eh in Acc.
  destruct (D.t_handle (map D.bpair (HSC.h_fs c2))) as [st|]; [|discriminate Acc].
  match type of Acc with context [P.spec_process_request_header ?x] => set (o := P.spec_process_request_header x) in Acc end.
  destruct (negb (P.out_ret o =? P.NGX_OK)); [discriminate Acc|].
  match type of Acc with context [match D.c_read_body ?s o with _ => _ end] => destruct (D.c_read_body s o) as [b r2| |] eqn:Er end; try discriminate Acc.
  injection Acc as <- <- _. cbn [D.c_fs D.c_v D.c_body].
  split; [reflexivity|]. split; [reflexivity|]. exists o. split; [exact Er|].
  intros Ch. rewrite (Eb o Ch) in Er. injection Er as <- <-. split; reflexivity.
Qed.

(** Through [c_req_enc], the same holds of the nginx model the main
    theorems use: the header lines and body of the request it accepts are
    what the callers returned. *)
Corollary callers_model early x c1 w1 k1 ver c2 w2 kh m1 c3 w3 kb sz1 q r cl :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> 1000 <= ver ->
  firstn (length (CL.c_w c1)) (D.zs x) = CL.c_w c1 ->
  let s1 := skipn (Z.to_nat (k1 + CL.c_d c1)) (D.zs x) in
  HSC.HStar (HSC.HC w2 0 0 0 C.fresh 0 []) c2 ->
  C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
  firstn (length (HSC.h_w c2)) s1 = HSC.h_w c2 ->
  let s2 := skipn (Z.to_nat (HSC.h_d c2 + kh + 1)) s1 in
  K.bytes_ok w3 -> BSC.KStar (BSC.KC w3 0 0 K.CStart 0 []) c3 -> BSC.kcall c3 = K.ODone kb sz1 ->
  firstn (length (BSC.k_w c3)) s2 = BSC.k_w c3 -> K.bytes_ok s2 -> PL.blen s2 <= K.MAXOFF - 9 ->
  D.cenc (NgxPolicy.ngx_full_mr_close D.lim early x) = D.CAcc q r cl ->
  D.c_fs q = HSC.h_fs c2 /\ D.c_v q = ver /\
  exists o, D.c_read_body s2 o = D.BDone (D.c_body q) r /\
    (P.out_chunked o = 1 -> D.c_body q = BSC.k_out c3 /\ r = skipn (Z.to_nat (BSC.k_d c3 + kb + 1)) s2).
Proof.
  intros S1 Ok Pk Vr Hv Pw1 s1 S2 Dn Pw2 s2 B3 S3 Dk Pw3 Bs2 Hm Acc.
  rewrite <- D.c_req_enc in Acc.
  exact (callers_accept early (D.zs x) c1 w1 k1 ver c2 w2 kh m1 c3 w3 kb sz1 q r cl
           S1 Ok Pk Vr Hv Pw1 S2 Dn Pw2 B3 S3 Dk Pw3 Bs2 Hm Acc).
Qed.

(** ** CPJ09: one composed theorem, from the three caller runs to [c_req]

    The client sends [W].  The request-line caller ran from a new request
    to NGX_OK (an [LStar] run, as [Verif_process_line_proj.run_headers_stream]
    projects the VST contract of [ngx_http_process_request_line] onto); the
    header caller ran to the end of the header ([HStar], as
    [PrhProj.run_headers_sinv] projects [ngx_http_process_request_headers]);
    the body caller ran to the end of the body ([BodyRun], as
    [RbProj.kfinal_proj] and [RbProj.ostep_proj] project the two body
    filters).  Each read a prefix of what was left of [W].  Then [c_req]
    accepts the request with the request line's method and target, the
    version, the header caller's lines and the body caller's data, and
    leaves the bytes after the body.

    The premises that are not caller runs are stated as they are, on the
    values [c_req] computes from the request line and header lines:
    the Host check passes, the header handlers [t_handle] accept the
    lines, [spec_process_request_header] returns NGX_OK, and the body
    relation is for the [prh_out] it returns.  They are proved elsewhere
    (M02, M04, M07) or by hand (M11, M12: dispatch, unique headers). *)
Theorem callers_run_c_req early W c1 w1 k1 ver a e c2 w2 kh m1 st w3 r3 out e3 :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> 1000 <= ver ->
  firstn (length (CL.c_w c1)) W = CL.c_w c1 ->
  let r := RL.parse W 0 RL.fresh in
  RL.s_rs (RL.r_st r) = RL.PAt a -> RL.s_me (RL.r_st r) = RL.PAt e ->
  D.c_host_ok W (RL.r_st r) = true ->
  let s1 := skipn (Z.to_nat (k1 + CL.c_d c1)) W in
  HSC.HStar (HSC.HC w2 0 0 0 C.fresh 0 []) c2 ->
  C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
  firstn (length (HSC.h_w c2)) s1 = HSC.h_w c2 ->
  let s2 := skipn (Z.to_nat (HSC.h_d c2 + kh + 1)) s1 in
  D.t_handle (map D.bpair (HSC.h_fs c2)) = Some st ->
  let o := P.spec_process_request_header (D.c_prh_in (RL.s_method (RL.r_st r)) ver st) in
  P.out_ret o = P.NGX_OK ->
  BodyRun o w3 r3 out e3 -> firstn (length r3) s2 = r3 -> BodyLater o r3 (skipn (length r3) s2) ->
  D.c_req early W =
    D.CAcc (D.CReq (D.zsl W a (e + 1)) (D.t_target W) ver (HSC.h_fs c2) out) (skipn e3 s2)
      (D.t_close (D.vdec ver) st || early (D.bs (D.zsl W a (e + 1))) (D.bs (D.t_target W))).
Proof.
  intros S1 Ok Pk Vr Hv Pw1 r Ra Me Ho s1 S2 Dn Pw2 s2 Th o Ro B Pw3 L.
  assert (Na : RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN)
    by (rewrite Ok; discriminate).
  assert (EW : W = CL.c_w c1 ++ skipn (length (CL.c_w c1)) W) by (rewrite <- Pw1 at 1; symmetry; apply firstn_skipn).
  destruct (line_c_req w1 c1 (skipn (length (CL.c_w c1)) W) S1 Na) as (E1 & E2 & E3 & _).
  rewrite <- EW in E1, E2, E3. rewrite Pk in E3. cbn [option_map] in E3. rewrite Vr in E2.
  assert (Es1 : s1 = HSC.h_w c2 ++ skipn (length (HSC.h_w c2)) s1) by (rewrite <- Pw2 at 1; symmetry; apply firstn_skipn).
  assert (Eh : BH.hcaller (S (S (length s1))) s1 0 = BH.HCDone (HSC.h_fs c2) s2).
  { rewrite Es1. rewrite (header_c_req w2 c2 kh m1 _ S2 Dn). rewrite <- Es1. reflexivity. }
  assert (Es2 : s2 = r3 ++ skipn (length r3) s2) by (rewrite <- Pw3 at 1; symmetry; apply firstn_skipn).
  assert (Eb : D.c_read_body s2 o = D.BDone out (skipn e3 s2)).
  { rewrite Es2. rewrite (body_c_req o w3 r3 out e3 _ B L). rewrite <- Es2. reflexivity. }
  unfold D.c_req. subst r. rewrite E1, Ok, E3, E2.
  change (RL.NGX_OK =? RL.NGX_AGAIN) with false. change (negb (RL.NGX_OK =? RL.NGX_OK)) with false.
  cbv iota. rewrite Ra, Me, Ho. cbn [negb]. rewrite (proj2 (Z.ltb_ge ver 1000) Hv).
  fold s1. rewrite Eh, Th. fold o. rewrite Ro, Z.eqb_refl. cbn [negb]. rewrite Eb. reflexivity.
Qed.

(** Through [c_req_enc], the same of the nginx model the main theorems
    use: on the client's bytes [D.zs x], the model accepts the request
    the three callers returned. *)
Corollary callers_run_model early x c1 w1 k1 ver a e c2 w2 kh m1 st w3 r3 out e3 :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> 1000 <= ver ->
  firstn (length (CL.c_w c1)) (D.zs x) = CL.c_w c1 ->
  let r := RL.parse (D.zs x) 0 RL.fresh in
  RL.s_rs (RL.r_st r) = RL.PAt a -> RL.s_me (RL.r_st r) = RL.PAt e ->
  D.c_host_ok (D.zs x) (RL.r_st r) = true ->
  let s1 := skipn (Z.to_nat (k1 + CL.c_d c1)) (D.zs x) in
  HSC.HStar (HSC.HC w2 0 0 0 C.fresh 0 []) c2 ->
  C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
  firstn (length (HSC.h_w c2)) s1 = HSC.h_w c2 ->
  let s2 := skipn (Z.to_nat (HSC.h_d c2 + kh + 1)) s1 in
  D.t_handle (map D.bpair (HSC.h_fs c2)) = Some st ->
  let o := P.spec_process_request_header (D.c_prh_in (RL.s_method (RL.r_st r)) ver st) in
  P.out_ret o = P.NGX_OK ->
  BodyRun o w3 r3 out e3 -> firstn (length r3) s2 = r3 -> BodyLater o r3 (skipn (length r3) s2) ->
  D.cenc (NgxPolicy.ngx_full_mr_close D.lim early x) =
    D.CAcc (D.CReq (D.zsl (D.zs x) a (e + 1)) (D.t_target (D.zs x)) ver (HSC.h_fs c2) out) (skipn e3 s2)
      (D.t_close (D.vdec ver) st || early (D.bs (D.zsl (D.zs x) a (e + 1))) (D.bs (D.t_target (D.zs x)))).
Proof.
  intros S1 Ok Pk Vr Hv Pw1 r Ra Me Ho s1 S2 Dn Pw2 s2 Th o Ro B Pw3 L.
  rewrite <- D.c_req_enc.
  exact (callers_run_c_req early (D.zs x) c1 w1 k1 ver a e c2 w2 kh m1 st w3 r3 out e3
           S1 Ok Pk Vr Hv Pw1 Ra Me Ho S2 Dn Pw2 Th Ro B Pw3 L).
Qed.
