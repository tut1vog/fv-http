(** * IV1073: inside a chunked body (file DeltaSeqPlace)

    IV-F38 said where nginx stands in a request that it has read in part, but
    not when it is inside a chunked body (IV-O455).  Here the body is taken
    octet by octet, by the decoder of [NgxContent], which is the parser of
    nginx, beside the chunked coding of the grammar.

    - [body_over]: at the end of a chunked body of the strict grammar the
      decoder of nginx is at its end, or has refused.  No bound is asked for;
      a chunk whose size nginx cannot count is refused;
    - [chunk_place]: at each earlier place where it has not refused, what it
      marked as content is a front part of the content of the body;
    - [head_text]: nginx and the grammar end the header section at the same
      octet, and if nginx takes the body as chunked, so does the grammar.
    No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Deviation NgxChunked HFOctets.
From FvHttp Require NgxHeaders NgxReqLine NgxReq NgxFull.
From NginxFV Require SpecChunked SpecHeader SpecHeaderCaller SpecLineCaller SpecPrhCall SpecPrhHeader SpecTarget.
From FvNgxBridge Require BridgeChunked ReqLineStep BridgeReqLine BridgeHeaders BridgeConn ImplDecide CallerHeader CallerCompose CallerHandoff IVNgxHand IVNgxState.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand.
From DMNginx Require Import NgxContent.
From DMJoint Require Import NgxWire.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module BHd := FvNgxBridge.BridgeHeaders.
Module CHd := FvNgxBridge.CallerHeader.
Module CHo := FvNgxBridge.CallerHandoff.
Module HA := FvNgxBridge.IVNgxHand.
Module BC := FvNgxBridge.BridgeChunked.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation bz := ReqLineStep.bz.

(** ** The body *)
Lemma bad_stays v : after DBad v = DBad. Proof. induction v as [|z v IH]; [reflexivity|exact IH]. Qed.
Lemma fin_stays v : after DFin v = DFin. Proof. induction v as [|z v IH]; [reflexivity|exact IH]. Qed.
Definition Runs (d : dst) : Prop := match d with DRun _ _ => True | _ => False end.
(** Over [l] the decoder comes to an end, and up to there it marked a front
    part of [b]. *)
Definition Over (d : dst) (l b : list Z) : Prop := ~ Runs (after d l) /\ forall v w, l = v ++ w -> Runs (after d v) -> exists t, b = picks (marks d v) v ++ t.
Lemma over_byte d d' c l b : tick d (bz c) = (d', false) -> Over d' (zs l) b -> Over d (zs (c :: l)) b.
Proof.
  intros T (O1 & O2). change (zs (c :: l)) with (bz c :: zs l). split; [cbn [after]; rewrite T; exact O1|]. intros [|y v] w E R; [exists b; reflexivity|].
  injection E as <- E. cbn [after marks picks] in *. rewrite T in *. exact (O2 _ _ E R).
Qed.
Lemma over_bad l b : Over DBad l b.
Proof. split; [rewrite bad_stays; exact (fun H => H)|]. intros v w _ R. rewrite bad_stays in R. destruct R. Qed.
Section SIZE.
Variables (lim big : nat).
Hypotheses (Hlim : Z.of_nat lim = (CK.MAXOFF / 16)%Z) (Hbig : lim <= big).
Lemma step_less st n c : ngx_step lim st n c = SInvalid \/ ngx_step lim st n c = ngx_step big st n c.
Proof.
  destruct st; auto. cbn [ngx_step]. destruct (lim <? n) eqn:E; [auto|]. right. apply Nat.ltb_ge in E. rewrite (proj2 (Nat.ltb_ge big n)) by lia. reflexivity.
Qed.
Lemma run_over : forall f st n x b r, BC.Inv lim st n -> ngx_run big f st n x = NDone b r -> exists u, x = u ++ r /\ Over (at_state st n) (zs u) (zs b).
Proof.
  induction f as [|f IH]; intros st n x b r I E; [discriminate E|]. assert (Dn : st = StChunkData \/ st <> StChunkData) by (destruct st; auto; right; discriminate). destruct Dn as [->|Dn].
  - cbn [BC.Inv] in I. cbn [ngx_run] in E. destruct (length x <? n) eqn:Lx; [discriminate E|]. apply Nat.ltb_ge in Lx.
    destruct (ngx_run big f StAfterData 0 (skipn n x)) as [b1 r1| |] eqn:En; try discriminate E. injection E as <- <-. destruct (IH StAfterData 0 _ _ _ Logic.I En) as (u & Eu & O1 & O2).
    set (h := firstn n x) in *. assert (Lh : length h = n) by (unfold h; rewrite length_firstn; lia). exists (h ++ u). split; [rewrite <- app_assoc, <- Eu; symmetry; apply firstn_skipn|]. clearbody h.
    assert (As : at_state StChunkData n = DRun (CK.adjust CK.CData (Z.of_nat n)) (Z.of_nat n)) by (unfold at_state; cbn; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity). rewrite As.
    destruct (take_reads (zs h) (Z.of_nat n)) as (T1 & T2); [unfold PL.blen; rewrite zs_len; lia|]. unfold PL.blen in T1. rewrite zs_len, Lh, Z.sub_diag in T1. change (DRun (CK.adjust CK.CData 0) 0) with (at_state StAfterData 0) in T1.
    rewrite !zs_app. split; [rewrite after_app, T1; exact O1|]. intros v w Ev R. destruct (Nat.le_gt_cases (length v) (length (zs h))) as [G|G].
    + destruct (cut_two _ _ _ _ Ev G) as (c & Ec & _). rewrite Ec. exists (c ++ zs b1). destruct (take_reads v (Z.of_nat n)) as (_ & T3); [unfold PL.blen; rewrite zs_len in G; lia|]. rewrite T3, app_assoc. reflexivity.
    + symmetry in Ev. destruct (cut_two _ _ _ _ Ev ltac:(lia)) as (c & -> & Ec). rewrite after_app, T1 in R. destruct (O2 _ _ Ec R) as (t & Et). exists t.
      rewrite marks_app, picks_app by apply marks_len. rewrite T1, T2, Et, app_assoc. reflexivity.
  - destruct x as [|c x]; [exfalso; destruct st; cbn [ngx_run] in E; try congruence; destruct (size_cap big <? n); discriminate E|].
    rewrite (run_cons big f st n c x Dn) in E. pose proof (BC.step_corr lim Hlim st n c Dn) as C.
    assert (T : tick (at_state st n) (bz c) = (match ngx_step lim st n c with SNext st' s' => at_state st' s' | SDone => DFin | SInvalid => DBad end, false)).
    { unfold at_state. assert (Q : BC.cm st <> CK.CData) by (destruct st; discriminate || congruence). unfold tick. destruct (BC.cm st) eqn:Ec; try congruence; rewrite C; destruct (ngx_step lim st n c); reflexivity. }
    destruct (step_less st n c) as [S|S]; rewrite S in T.
    + assert (X : exists u, x = u ++ r).
      { destruct (ngx_step big st n c) as [st' s'| |]; [|injection E as _ <-; exists []; reflexivity|discriminate E]. clear - E. revert st' s' x b E. induction f as [|f IH]; intros st n x b E; [discriminate E|].
        assert (Dn : st = StChunkData \/ st <> StChunkData) by (destruct st; auto; right; discriminate). destruct Dn as [->|Dn].
        - cbn [ngx_run] in E. destruct (length x <? n); [discriminate E|]. destruct (ngx_run big f StAfterData 0 (skipn n x)) as [b1 r1| |] eqn:En; try discriminate E. injection E as _ <-. destruct (IH _ _ _ _ En) as (u & Eu). exists (firstn n x ++ u). rewrite <- app_assoc, <- Eu. symmetry. apply firstn_skipn.
        - destruct x as [|c x]; [exfalso; destruct st; cbn [ngx_run] in E; try congruence; destruct (size_cap big <? n); discriminate E|]. rewrite (run_cons big f st n c x Dn) in E.
          destruct (ngx_step big st n c) as [st' s'| |]; [destruct (IH _ _ _ _ E) as (u & ->); exists (c :: u); reflexivity|injection E as _ <-; exists [c]; reflexivity|discriminate E]. }
      destruct X as (u & ->). exists (c :: u). split; [reflexivity|]. exact (over_byte _ _ _ _ _ T (over_bad _ _)).
    + rewrite <- S in E. destruct (ngx_step big st n c) as [st' s'| |] eqn:Es; rewrite S in E; [| |discriminate E].
      * destruct (IH _ _ _ _ _ (BC.step_inv lim _ _ _ _ _ I S) E) as (u & -> & O). exists (c :: u). split; [reflexivity|]. exact (over_byte _ _ _ _ _ T O).
      * injection E as <- <-. exists [c]. split; [reflexivity|]. apply (over_byte _ _ _ _ _ T). split; [exact (fun H => H)|]. intros v w _ R. rewrite fin_stays in R. destruct R.
Qed.
End SIZE.
(** A chunked body of the strict grammar. *)
Theorem body_over x b tr r : Chunked strict x b tr r -> exists u, x = u ++ r /\ Over d0 (zs u) (zs b).
Proof.
  intros H. destruct (rfc_to_nginx strict x b tr r H eq_refl eq_refl) as (L & HL). set (lim := Z.to_nat (CK.MAXOFF / 16)). assert (Hl : Z.of_nat lim = (CK.MAXOFF / 16)%Z) by (apply Z2Nat.id; vm_compute; discriminate). clearbody lim.
  specialize (HL (Nat.max lim L) ltac:(lia)). apply (ngx_refines _ strict) in HL; [|reflexivity]. exact (run_over lim (Nat.max lim L) Hl ltac:(lia) _ StChunkStart 0 _ _ _ Logic.I HL).
Qed.

(** ** The header section *)
Local Open Scope Z_scope.
Definition Coded (a : request) : Prop := (exists v, field_values s_transfer_encoding (req_fields a) = [v]) /\ bytes_eqb (req_method a) s_CONNECT = false.
Section HEAD.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Lemma head_stream c k ver h kh m q ls z : Heading V Call Disp c k ver h q ls -> head_call h = HD.OHDone kh m ->
  let s1 := skipn (Z.to_nat (k + CL.c_d c)) (HSC.h_w h ++ z) in BHd.hcaller (S (S (length s1))) s1 0 = BHd.HCDone ls (skipn (Z.to_nat (HSC.h_d h + (kh + 1))) (HSC.h_w h ++ z)).
Proof.
  intros Hg Dn s1. pose proof (empty_in _ _ _ (heading_hi _ _ _ _ _ _ _ _ _ Hg) Dn) as (Kp & _). destruct Hg as [L _ _ St -> _ _]. destruct (loop_stream c k ver h L St) as (S1 & Eb & D & D1 & _ & (m1 & Em) & _). destruct (line_continuity c k ver [] L) as (_ & _ & _ & _ & _ & D0 & K0).
  assert (Dn' : HD.parse false false (HSC.hbuf (from (CL.c_d c) h)) (HSC.h_pos (from (CL.c_d c) h)) (HSC.h_m (from (CL.c_d c) h)) = HD.OHDone kh m) by (rewrite Eb; exact Dn).
  pose proof (CHd.header_caller k (CL.cbuf c) _ kh m K0 S1 Dn' z) as Hc. cbn [from HSC.h_w HSC.h_fs HSC.h_n HSC.h_d] in Hc.
  assert (Es : s1 = skipn (Z.to_nat k) (skipn (Z.to_nat (CL.c_d c)) (HSC.h_w h) ++ z)).
  { unfold s1. rewrite <- skipn_app_z by lia. rewrite skipn_plus by lia. do 2 f_equal. lia. }
  rewrite <- (CHo.hcaller_skipn _ k _ k ltac:(lia)), Z.sub_diag, <- Es in Hc. rewrite (CallerCompose.hcaller_fuel s1 _ 0 _ _ (Z.le_refl 0) Hc (S (S (length s1))) ltac:(lia)). f_equal.
  rewrite <- skipn_app_z by lia. rewrite skipn_plus by lia. do 2 f_equal. lia.
Qed.
(** What nginx stored of the header section, and where that ends, beside a
    request of the grammar in the same octets. *)
Theorem head_text h kh q ls z x a y b : Headed Q.conf_default V Call Disp PCall h kh q ls -> zs x = HSC.h_w h ++ z -> Req strict x a y b ->
  exists x1 body tr forced maj minor, zs x1 = skipn (Z.to_nat (HSC.h_d h + (kh + 1))) (zs x) /\ ReqBody strict (req_method a) minor (req_fields a) x1 body tr y forced /\ req_body a = body /\ req_version a = (maj, minor) /\ (Q.rq_ch q = 1 -> Coded a).
Proof.
  intros (c & k & ver & m & q3 & o & Hg & Dn & Pr & Rt) Ex Rq. pose proof (head_stream _ _ _ _ _ _ _ _ z Hg Dn) as Hc. cbv zeta in Hc. rewrite <- Ex in Hc.
  pose proof Hg as [L Hv _ St _ _ _]. destruct (loop_stream c k ver h L St) as (_ & _ & D & _ & _ & (m1 & Em) & _).
  destruct (line_continuity c k ver (m1 ++ z) L) as (Rc & Vr & Ps & _ & _ & _ & K0). rewrite app_assoc, <- Em, <- Ex in Rc, Vr, Ps.
  pose proof (BridgeReqLine.reqline_bridge x) as B. cbv zeta in B. destruct (NgxReqLine.ngx_reqline x) as [[[m0 t0] [maj mi]] x1| |] eqn:Erl.
  2:{ change NginxFV.SpecRequestLine.parse with RL.parse in B. rewrite Rc in B. destruct B as [B|[B|[B|B]]]; discriminate B. }
  2:{ change NginxFV.SpecRequestLine.parse with RL.parse in B. rewrite Rc in B. discriminate B. }
  destruct B as (_ & P1 & V1 & M1 & _). change NginxFV.SpecRequestLine.parse with RL.parse in *. change NginxFV.SpecRequestLine.fresh with RL.fresh in *.
  rewrite Ps in P1. injection P1 as P1. rewrite (Z.add_comm k), P1, Nat2Z.id in Hc.
  destruct (ImplDecide.rl_done_shape _ _ _ _ _ _ Erl) as ((p & Ep) & _). rewrite (ImplDecide.skipn_zs_suffix _ _ _ Ep) in Hc. replace (length (zs x1)) with (length x1) in Hc by (unfold ReqLineStep.zs; rewrite length_map; reflexivity). rewrite BHd.headers_bridge in Hc.
  destruct (NgxHeaders.ngx_headers x1) as [fs x2| |] eqn:Eh; try discriminate Hc. cbn [BHd.lift] in Hc. injection Hc as Hl Hr.
  apply NgxReqLine.ngx_reqline_refines in Erl. inversion Rq as [x0 mq tq maj1 minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
  destruct (NgxFull.ngx_rl_agree_ver strict _ _ _ _ _ _ _ _ _ _ Erl Hhead) as (Em0 & _ & _ & _ & HF).
  destruct (NgxHeaders.nginx_fields_agree strict _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl HF Eh) as (-> & Hw).
  exists x1q, body, trq, forced, 1%nat, minor. split; [exact Hr|]. split; [exact Hb0|]. split; [reflexivity|]. split; [reflexivity|]. intros Ch. pose proof (BridgeConn.ngx_headers_nonul _ _ _ Eh) as Nn.
  destruct (heading_fields on V Call Disp (cs_hand _ _ _ _ _ _ _ CS) c k ver h q3 _ (m1 ++ z) Hg) as (_ & _ & M3 & Lf & _ & C0 & _).
  destruct Pr as (rx & Rx & _ & Pc & ->). apply (cs_prh _ _ _ _ _ _ _ CS) in Pc. rewrite (rec_det _ _ Rx) in Pc. subst o. destruct (rec_accepts _ _ _ Rt) as (_ & _ & _ & A & Cn & _).
  change (P.out_chunked (P.spec_process_request_header (rec_of q3 (P.in_vs_ok rx) (P.in_allow_connect rx))) = 1) in Ch.
  destruct (Q.first (Q.rq_hin q3) "transfer_encoding"%string) as [v|] eqn:Ev; [|rewrite C0, Ch in A; discriminate A].
  pose proof (hg_lines _ _ _ _ _ _ _ _ _ Hg) as Ls. pose proof (HA.hand_contract on Call Disp (cs_hand _ _ _ _ _ _ _ CS) fs (Some (HA.nix_of (Q.rq_hin q3))) (ex_intro _ _ (conj Ls eq_refl))) as T.
  assert (Nc : bytes_eqb mq s_CONNECT = false).
  { apply Bool.not_true_iff_false. intros Q. apply bytes_eqb_eq in Q. rewrite app_assoc, <- Em, <- Ex in M3. rewrite M1, <- Em0, Q in M3. destruct (Cn ltac:(rewrite M3; vm_compute; reflexivity)) as (_ & _ & _ & X). rewrite X in Ch. discriminate Ch. }
  unfold ImplDecide.t_handle in T. rewrite (BridgeConn.c_handle_all_eq fs Nn) in T. unfold Coded. cbn [req_fields req_method]. split; [|exact Nc]. rewrite NgxReq.s_te_eq, (NgxReq.fv_agree NgxReq.s_te _ fs eq_refl Hw).
  destruct (NgxReq.handle_all_val0 NgxReq.s_te fs _ (or_intror eq_refl) (eq_sym T)) as [(N & _)|(u & _ & ->)]; [|eexists; reflexivity].
  exfalso. unfold Q.first in Ev. change (HA.first_val (Q.rq_hin q3) "transfer_encoding"%string = None) in N. unfold HA.first_val in N. destruct (hd_error (S.slots (Q.rq_hin q3) "transfer_encoding"%string)); discriminate.
Qed.
(** ** Where nginx stands inside a chunked body *)
Lemma kstar_text c c' : BSC.KStar c c' -> exists w, BSC.k_w c' = BSC.k_w c ++ w.
Proof.
  induction 1 as [c|c c1 c2 S _ (w & IH)]; [exists []; rewrite app_nil_r; reflexivity|]. rewrite IH. destruct S; cbn [BSC.k_w]; try (exists w; reflexivity). rewrite <- app_assoc. eauto.
Qed.
Lemma chunk_body minor a x1 body tr y f : ReqBody strict (req_method a) minor (req_fields a) x1 body tr y f -> Coded a -> exists t, Chunked strict x1 body t y.
Proof.
  intros B ((v & E) & Nc). unfold ReqBody in B. rewrite Nc in B. destruct B; [eauto|congruence..].
Qed.
Theorem chunk_place u q cl y s c : ReqOctets strict u q cl -> CallerRun Q.conf_default V Call Disp PCall KR (zs (u ++ y)) s -> c_ph s = PChunk c ->
  0 <= BSC.k_d c + BSC.k_p c < Z.of_nat (length u) /\ BSC.k_d c + BSC.k_p c <= PL.blen (BSC.k_w c) /\ exists t, zs (req_body q) = BSC.k_out c ++ t.
Proof.
  intros U Rn Ep. pose proof Rn as (w1 & q0 & F & Sr & z & Ez). pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ Sr (at_start _ _ _ _ _ _ w1 q0 F)) as I0.
  destruct s as [p q1 ls tr]. cbn [c_ph] in Ep. subst p. unfold IVNgxCallerRun.At in I0. cbn [c_ph c_rq c_ls c_tr got] in *. destruct I0 as (h & kh & (q4 & r4 & Hd & _ & Eq) & Ch & Sb & _).
  assert (C4 : Q.rq_ch q4 = 1) by (rewrite Eq in Ch; exact Ch). destruct (headed_in _ _ _ _ _ _ _ _ _ Hd) as ((D & _) & Ek). destruct (kstar_text _ _ Sb) as (w & Ew). cbn [BSC.k_w] in Ew.
  set (o := HSC.h_d h + (kh + 1)) in *. assert (Lo : 0 <= o <= PL.blen (HSC.h_w h)) by (unfold HSC.hbuf in Ek; rewrite blen_skip in Ek by exact D; unfold o; lia).
  pose proof (reads_star o _ _ (reads_start (HSC.h_w h) (HSC.h_d h) (kh + 1) D Ek) Sb) as Rd. pose proof Rd as [KIc Fr _ _ Re Ou]. change (BSC.k_d c + BSC.k_p c) with (stands_k c).
  assert (Le : stands_k c <= PL.blen (BSC.k_w c)). { pose proof (kbuf_len _ KIc) as X. pose proof (blen_pos (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c))). lia. }
  destruct (head_text h kh q4 _ (w ++ z) (u ++ y) q y cl Hd ltac:(rewrite app_assoc, <- Ew; exact Ez) (proj2 U y)) as (x1 & body & t1 & f & mj & mn & Ex & B & Eb & _ & Cd). fold o in Ex.
  destruct (chunk_body _ _ _ _ _ _ _ B (Cd C4)) as (t2 & Hc). destruct (body_over _ _ _ _ Hc) as (v & Ev & O1 & O2).
  assert (Lv : Z.of_nat (length v) = Z.of_nat (length u) - o).
  { apply (f_equal (@length _)) in Ex, Ev, Ez. rewrite length_skipn, zs_len, Ev in Ex. rewrite zs_len in Ex, Ez. rewrite Ew in Ez. rewrite !length_app in *. unfold PL.blen in Lo. lia. }
  assert (Es : zs v ++ zs y = WireBytes (BSC.k_w c) o (stands_k c) ++ (skipn (Z.to_nat (stands_k c)) (BSC.k_w c) ++ z)).
  { rewrite <- zs_app, <- Ev, Ex, Ez. unfold WireBytes, BSC.seg. rewrite skipn_app_z by (rewrite Ew, blen_app; pose proof (blen_pos w); lia). rewrite app_assoc. f_equal.
    rewrite <- (firstn_skipn (Z.to_nat (stands_k c - o)) (skipn (Z.to_nat o) (BSC.k_w c))) at 1. f_equal. rewrite skipn_skipn. f_equal. lia. }
  assert (Lw : length (WireBytes (BSC.k_w c) o (stands_k c)) = Z.to_nat (stands_k c - o)) by (apply wire_len; lia).
  destruct (Nat.le_gt_cases (length (zs v)) (length (WireBytes (BSC.k_w c) o (stands_k c)))) as [G|G].
  - exfalso. symmetry in Es. destruct (cut_two _ _ _ _ Es G) as (e & Ee & _). rewrite Ee, after_app in Re. destruct (after d0 (zs v)) as [| |]; [apply O1; exact Logic.I|rewrite fin_stays in Re; discriminate Re|rewrite bad_stays in Re; discriminate Re].
  - rewrite zs_len, Lw in G. split; [lia|]. split; [exact Le|]. destruct (cut_two _ _ _ _ Es ltac:(rewrite zs_len, Lw; lia)) as (e & Ee & _). rewrite Eb, Ou. exact (O2 _ _ Ee ltac:(rewrite Re; exact Logic.I)).
Qed.
End HEAD.
