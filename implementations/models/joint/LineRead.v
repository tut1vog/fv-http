(** * DELTA57, DELTA58: how an nginx reads the first line of a request made by nginx

    The line that the proxy writes is "m SP t SP HTTP/1.1 CRLF", where [m]
    and [t] are what its own parser had marked in the client's line.  From
    this alone:

    - [made_line]: nginx's parser takes such a line whole.  So the origin
      never refuses it as a line ([RfLine]);
    - [of_line]: a request that has its line holds [m];
    - [open_method]: where the line is still open and five octets or more of
      it are there, [r->method] is HEAD just if [m] is;
    - [refusal_method]: so whichever of its rules refuses such a request, the
      answer is framed for [m] ([hd]) and has a head (not [nine]).
    No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Pair NgxPassed.
From FvHttp Require NgxReqLine NgxReq ReqFwdDev.
From NginxFV Require SpecProcessLine SpecRequestLine SpecRequestLineProps SpecProcessLineOk SpecLineCaller.
From FvNgxBridge Require ReqLineStep BridgeReqLine ReqLineUri ImplDecide IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy.
From IVLife Require Import NgxEntry NgxLife NgxPartial.
From DMJoint Require Import NgxCorr.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module NL := FvHttp.NgxReqLine.
Module NR := DMNginx.NgxRefuse.
Module LP := NginxFV.SpecRequestLineProps.
Local Abbreviation zs := ReqLineStep.zs.

(** ** The proxy's line *)
Lemma sl_seg x u e : u <= e -> SpecProcessLine.seg (zs x) (Z.of_nat u) (Z.of_nat e) = zs (ReqLineStep.sl x u e).
Proof. intros L. unfold SpecProcessLine.seg, ReqLineStep.sl. rewrite (Nat2Z.id u). replace (Z.to_nat (Z.of_nat e - Z.of_nat u)) with (e - u) by lia. unfold ReqLineStep.zs. rewrite skipn_map, firstn_map. reflexivity. Qed.
Lemma nopq_of (P : byte -> bool) u : P x2f = false -> P x3f = false -> NL.all P u -> ReqLineStep.nopq u.
Proof. intros A B. unfold NL.all, ReqLineStep.nopq. apply Forall_impl. intros b H. split; intros ->; congruence. Qed.
Lemma ntarget_uri t ue : NL.NTarget t ue -> exists b u, ReqLineUri.uri_of t = b :: u /\ (b = x2f \/ b = x3f) /\ NL.all NL.uri_byte u.
Proof.
  intros [u U|a s h po r A S H P T]; [exists x2f, u; auto|].
  assert (N : ReqLineStep.nocs (a :: s)).
  { constructor; [split; intros ->; vm_compute in A; discriminate A|]. eapply Forall_impl; [|exact S]. intros b B. split; intros ->; vm_compute in B; discriminate B. }
  assert (Q : ReqLineStep.nopq (h ++ po)).
  { apply Forall_app. split.
    - destruct H as [h H|ip H]; [exact (nopq_of NL.reg_char _ eq_refl eq_refl H)|]. constructor; [split; discriminate|]. apply Forall_app. split; [exact (nopq_of NL.ip_char _ eq_refl eq_refl H)|repeat constructor; discriminate].
    - destruct P as [->|(ds & -> & D)]; [constructor|]. constructor; [split; discriminate|exact (nopq_of NL.is_digit _ eq_refl eq_refl D)]. }
  destruct (ReqLineUri.uri_of_abs (a :: s) (h ++ po) r ltac:(discriminate) N Q) as (E & _).
  { destruct T as [->|(b & u & -> & B & _)]; [left; reflexivity|right; eauto]. }
  replace (a :: s ++ [x3a; x2f; x2f] ++ h ++ po ++ r) with ((a :: s) ++ ReqLineStep.css ++ (h ++ po) ++ r) by (cbn; rewrite <- !app_assoc; reflexivity). rewrite E.
  destruct T as [->|(b & u & -> & B & U)]; [exists x2f, []; repeat split; auto; constructor|exists b, u; auto].
Qed.
Lemma before_bytes w : NL.all NL.uri_byte w -> exists a, NgxProxy.before_hash (zs w) = zs a /\ NL.all NL.uri_byte a.
Proof.
  induction 1 as [|b w B _ (a & E & A)]; [exists []; split; [reflexivity|constructor]|]. change (zs (b :: w)) with (ReqLineStep.bz b :: zs w). cbn [NgxProxy.before_hash]. destruct (Z.eqb (ReqLineStep.bz b) 35); [exists []; split; [reflexivity|constructor]|].
  rewrite E. exists (b :: a). split; [reflexivity|constructor; assumption].
Qed.
(** DELTA104: the method and the target that the proxy writes for a request
    line that it took, whatever the client sent. *)
Lemma line_shown_passed s l m : FromLine s -> Forall ST.isb (got (c_ph s)) -> LineShown (c_rq s) l -> lo_method l = zs m -> bytes_eqb m s_CONNECT = false ->
  m <> [] /\ NL.all NL.method_char m /\ exists u, NgxProxy.up_uri (lo_uri l) = zs (x2f :: u) /\ NL.all NL.uri_byte u.
Proof.
  intros (c & k & ver & L & El & Ep & z & Eg) Is (f & a & e & _ & ->) Em Nc. cbn [lobs_of lo_method lo_uri] in Em |- *. rewrite El, Ep in Em |- *.
  assert (Ib : Forall ST.isb (CL.cbuf c)) by (rewrite Eg in Is; apply Forall_app in Is; apply Forall_forall; intros b I; apply (proj1 (Forall_forall _ _) (proj1 Is)); unfold CL.cbuf in I; rewrite <- (firstn_skipn (Z.to_nat (CL.c_d c)) (CL.c_w c)); apply in_or_app; right; exact I).
  destruct (line_continuity c k ver [] L) as (_ & _ & _ & _ & Lb & _). pose proof (proj1 (proj2 L)) as Rc. rewrite Lb in Rc, Em |- *.
  set (x := ImplDecide.bs (CL.cbuf c)) in *. assert (Ex : CL.cbuf c = zs x) by (symmetry; apply IVNgxTarget.zs_bs; exact Ib). rewrite Ex in *. clear Ex Lb.
  pose proof (BridgeReqLine.reqline_bridge x) as Br. cbv zeta in Br. destruct (NL.ngx_reqline x) as [[[m1 t1] [maj mi]] x1| |] eqn:En; [|exfalso; repeat match type of Br with _ \/ _ => destruct Br as [Br|Br] end; pose proof (eq_trans (eq_sym Br) Rc) as X; discriminate X..].
  destruct Br as (_ & _ & _ & _ & (a1 & S1 & S2 & S3) & _).
  pose proof En as En'. apply NL.ngx_reqline_refines in En'. destruct En' as (lead & c1 & eol0 & _ & _ & Ln & _).
  assert (Mm : m1 <> [] /\ NL.all NL.method_char m1) by (inversion Ln; subst; [split; assumption|split; [discriminate|repeat constructor]]). destruct Mm as (N1 & A1).
  assert (m1 = m) as ->.
  { apply ReqLineStep.zs_inj. rewrite <- Em. unfold method_bytes. rewrite S1, S2. replace (Z.of_nat (a1 + length m1) - 1 + 1)%Z with (Z.of_nat (a1 + length m1)) by lia. rewrite sl_seg by lia. rewrite S3. reflexivity. }
  split; [exact N1|]. split; [exact A1|]. assert (Co : NL.is_connect (rev m) = false) by (rewrite ReqFwdDev.ngx_connect_rev; exact Nc).
  destruct (ReqLineUri.reqline_uri x _ _ _ _ En Co) as (u & v & U1 & U2 & U3 & _ & U5 & _).
  assert (Tu : ST.uri_bytes (zs x) (RL.r_st (RL.parse (zs x) 0 RL.fresh)) = zs (ReqLineUri.uri_of t1)).
  { unfold ST.uri_bytes. rewrite U1, U2. etransitivity; [exact (sl_seg x u v U3)|]. rewrite U5. reflexivity. }
  assert (Nt : exists ue, NL.NTarget t1 ue) by (inversion Ln; subst; [rewrite Co in *; eauto|eauto]). destruct Nt as (ue & Nt). destruct (ntarget_uri _ _ Nt) as (b & w & Eu & Hb & Uw).
  match goal with |- exists u0, NgxProxy.up_uri ?y = _ /\ _ => replace y with (zs (ReqLineUri.uri_of t1)) by (symmetry; exact Tu) end. rewrite Eu.
  destruct Hb as [-> | ->]; [exists w; split; [reflexivity|exact Uw]|]. destruct (before_bytes w Uw) as (a0 & Ea & Ua). exists (match a0 with [] => [] | _ => x3f :: a0 end).
  unfold NgxProxy.up_uri. change (zs (x3f :: w)) with (63%Z :: zs w). cbv beta iota. change (Z.eqb 63 63) with true. cbv iota. rewrite Ea. destruct a0; [split; [reflexivity|constructor]|]. split; [reflexivity|]. constructor; [reflexivity|exact Ua].
Qed.
(** A line without a version is a GET. *)
Lemma nine_method s l c k ver : Line c k ver -> Q.rq_line (c_rq s) = CL.cbuf c -> Q.rq_p (c_rq s) = RL.r_st (line_call c) -> (ver < 1000)%Z -> Forall ST.isb (CL.cbuf c) -> LineShown (c_rq s) l -> lo_method l = zs NL.get_bytes.
Proof.
  intros L El Ep Vb Ib (f & a & e & _ & ->). cbn [lobs_of lo_method]. rewrite El, Ep.
  destruct (line_continuity c k ver [] L) as (_ & _ & _ & _ & Lb & _). pose proof L as (_ & Rc & _ & Vr). rewrite Lb in Rc, Vr |- *.
  set (x := ImplDecide.bs (CL.cbuf c)) in *. assert (Ex : CL.cbuf c = zs x) by (symmetry; apply IVNgxTarget.zs_bs; exact Ib). rewrite Ex in *. clear Ex Lb.
  pose proof (BridgeReqLine.reqline_bridge x) as Br. cbv zeta in Br. destruct (NL.ngx_reqline x) as [[[m1 t1] [maj mi]] x1| |] eqn:En; [|exfalso; repeat match type of Br with _ \/ _ => destruct Br as [Br|Br] end; pose proof (eq_trans (eq_sym Br) Rc) as X; discriminate X..].
  destruct Br as (_ & _ & V1 & _ & (a1 & S1 & S2 & S3) & _). change NginxFV.SpecRequestLine.parse with RL.parse in *. change NginxFV.SpecRequestLine.fresh with RL.fresh in *. rewrite Vr in V1. injection V1 as ->.
  apply NL.ngx_reqline_refines in En. destruct En as (lead & c1 & eol0 & _ & _ & Ln & _).
  assert (m1 = NL.get_bytes) as <- by (inversion Ln; subst; [lia|reflexivity]).
  unfold method_bytes. rewrite S1, S2. replace (Z.of_nat (a1 + length m1) - 1 + 1)%Z with (Z.of_nat (a1 + length m1)) by lia. rewrite sl_seg by lia. rewrite S3. reflexivity.
Qed.

(** The line as [qser_sp] writes it, with what follows. *)
Definition wline (m t r : bytes) : bytes := sent_line m t r.
Definition Letters (m : bytes) : Prop := m <> [] /\ NL.all NL.method_char m.
Theorem made_line m t fs r : Passable m t fs -> Letters m /\ NL.ngx_reqline (wline m t r) = NL.LDone (m, t, (1, 1)) r.
Proof. intros P. split; [exact (pa_method _ _ _ P)|exact (line_text m t fs r P)]. Qed.

(** ** The origin on such a line *)
Lemma letters_first m : Letters m -> forall x, NgxPartial.Firm (zs (m ++ x)).
Proof. intros (N & A) x. destruct m as [|b m]; [congruence|]. inversion A as [|? ? B _]; subst. cbn. split; intros E; destruct b; try discriminate E; vm_compute in B; discriminate B. Qed.
Lemma head_iff m : zs m = RL.str "HEAD"%string <-> m = s_HEAD.
Proof. change (RL.str "HEAD"%string) with (zs s_HEAD). split; [apply ReqLineStep.zs_inj|intros ->; reflexivity]. Qed.
Lemma mval_head m : (ReqLineStep.mval m =? RL.M_HEAD)%Z = bytes_eqb m s_HEAD.
Proof.
  apply eq_true_iff_eq. rewrite Z.eqb_eq, bytes_eqb_eq, <- head_iff. unfold ReqLineStep.mval. split; [|intros ->; reflexivity].
  destruct (RL.method_of (zs m)) as [v|] eqn:E; [|discriminate]. intros ->. destruct (ReqLineStep.lookup_val _ _ E) as (n & H & ->). clear E. revert H. unfold RL.methods. cbn [In].
  intros H; repeat (destruct H as [H|H]; [injection H; intros; subst; first [reflexivity|discriminate]|]); contradiction.
Qed.
Lemma b_zs x i : i < length x -> LP.B (zs x) (Z.of_nat i) = ReqLineStep.bz (nth i x x00).
Proof. intros L. unfold LP.B. rewrite Nat2Z.id. unfold ReqLineStep.zs. rewrite (nth_indep _ 0%Z (ReqLineStep.bz x00)) by (rewrite length_map; exact L). apply map_nth. Qed.
Lemma letter_char b : NL.method_char b = true -> RL.is_mchar (ReqLineStep.bz b) = true /\ ReqLineStep.bz b <> 32%Z /\ ((ReqLineStep.bz b =? 13) || (ReqLineStep.bz b =? 10))%Z = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H|repeat split; discriminate]. Qed.
(** A front part of the line, of five octets or more, that the parser took
    without an end. *)
Theorem open_method m x w z : Letters m -> w ++ z = m ++ SP :: x -> 5 <= length w -> let r := RL.parse (zs w) 0 RL.fresh in
  RL.r_rc r = RL.NGX_AGAIN -> RL.s_q (RL.r_st r) <> RL.QStart -> (RL.s_method (RL.r_st r) =? RL.M_HEAD)%Z = bytes_eqb m s_HEAD.
Proof.
  intros (Nm & Am) Ew Lw r Ag Qs. subst r. unfold RL.parse in *. cbn [Z.to_nat skipn] in *.
  pose proof (LP.run_inv (zs w) (LP.Ia (zs w) 0) (fun k s s' Hk H S => LP.step_Ia (zs w) 0 k s s' Hk H S) (Z.to_nat (LP.blen (zs w))) 0 RL.fresh ltac:(f_equal; lia) ltac:(unfold LP.blen; lia) ltac:(split; [lia|]; split; [reflexivity|apply LP.allb_nil])) as I.
  cbn [Z.to_nat skipn] in I. change SpecRequestLine.run with RL.run in I. destruct (RL.run (zs w) 0 (zs w) RL.fresh) as [k s|k s|rc s] eqn:E; [|cbn [RL.finish RL.r_rc] in Ag; destruct (_ && _); discriminate Ag|apply RL.run_err_rc in E; cbn in Ag; unfold RL.NGX_AGAIN in Ag; lia].
  destruct I as (-> & I). cbn [RL.finish RL.r_st] in *. assert (Lz : LP.blen (zs w) = Z.of_nat (length w)) by (unfold LP.blen, ReqLineStep.zs; rewrite length_map; reflexivity). rewrite Lz in I.
  (* the octets of [w] are those of the line *)
  assert (At1 : forall i, i < length w -> i < length m -> exists b, NL.method_char b = true /\ LP.B (zs w) (Z.of_nat i) = ReqLineStep.bz b).
  { intros i L1 L2. exists (nth i m x00). split; [exact (proj1 (Forall_forall _ _) Am _ (nth_In _ _ L2))|]. rewrite b_zs by exact L1. f_equal. rewrite <- (app_nth1 w z) by exact L1. rewrite Ew. apply app_nth1. exact L2. }
  assert (At2 : length m < length w -> LP.B (zs w) (Z.of_nat (length m)) = 32%Z).
  { intros L. rewrite b_zs by exact L. rewrite <- (app_nth1 w z) by exact L. rewrite Ew, app_nth2, Nat.sub_diag by lia. reflexivity. }
  assert (Pm : 0 < length m) by (destruct m; [congruence|cbn; lia]).
  assert (Zr : forall a, (0 <= a)%Z -> (0 < Z.of_nat (length w))%Z -> LP.allb (fun c => (c =? 13) || (c =? 10))%Z (zs w) 0 a -> a = 0%Z).
  { intros a A0 _ H. destruct (Z.eq_dec a 0) as [|N]; [assumption|exfalso]. specialize (H 0%Z ltac:(lia)). destruct (At1 0 ltac:(lia) Pm) as (b & B1 & B2). cbn [Z.of_nat] in B2. cbv beta in H. rewrite B2 in H. destruct (letter_char b B1) as (_ & _ & C). congruence. }
  assert (Nt : bytes_eqb m s_HEAD = false \/ m = s_HEAD) by (destruct (bytes_eqb m s_HEAD) eqn:Q; [right; apply bytes_eqb_eq; exact Q|left; reflexivity]).
  assert (Dn : (exists a e, RL.s_rs s = RL.PAt a /\ RL.s_me s = RL.PAt e /\ (0 <= a <= e)%Z /\ (e + 1 < Z.of_nat (length w))%Z /\ LP.allb RL.is_mchar (zs w) a (e + 1) /\ LP.B (zs w) (e + 1) = 32%Z /\ RL.s_method s = LP.mval (LP.sub (zs w) a (e + 1)) /\ LP.allb (fun c => (c =? 13) || (c =? 10))%Z (zs w) 0 a) -> (RL.s_method s =? RL.M_HEAD)%Z = bytes_eqb m s_HEAD).
  { intros (a & e & _ & _ & A0 & Le & Al & B & M & Cr). assert (a = 0%Z) as -> by (apply Zr; [lia|lia|exact Cr]).
    assert (Q : (e + 1)%Z = Z.of_nat (length m)).
    { destruct (Z.lt_trichotomy (e + 1) (Z.of_nat (length m))) as [L|[L|L]]; [exfalso|exact L|exfalso].
      - destruct (At1 (Z.to_nat (e + 1)) ltac:(lia) ltac:(lia)) as (b & B1 & B2). rewrite Z2Nat.id in B2 by lia. destruct (letter_char b B1) as (_ & N & _). congruence.
      - specialize (Al (Z.of_nat (length m)) ltac:(lia)). rewrite At2 in Al by lia. discriminate Al. }
    rewrite M, Q. rewrite <- mval_head. f_equal. unfold LP.mval, ReqLineStep.mval, LP.sub. cbn [Z.to_nat skipn]. rewrite Z.sub_0_r, Nat2Z.id. unfold ReqLineStep.zs. rewrite firstn_map.
    replace (firstn (length m) w) with m; [reflexivity|]. pose proof (f_equal (firstn (length m)) Ew) as X. rewrite !firstn_app, firstn_all, Nat.sub_diag, app_nil_r in X. replace (length m - length w) with 0 in X by lia. rewrite app_nil_r in X. symmetry. exact X. }
  unfold LP.Ia in I. destruct (SpecRequestLine.s_q s) eqn:Sq; try exact (Dn I); [destruct (Qs eq_refl)|].
  destruct I as (a & _ & A0 & Al & M & Cr). assert (a = 0%Z) as -> by (apply Zr; [lia|lia|exact Cr]). change (RL.s_method s = RL.M_UNKNOWN) in M. rewrite M. destruct Nt as [->|Q]; [reflexivity|exfalso]. rewrite Q in At2. specialize (At2 Lw).
  specialize (Al 4%Z ltac:(lia)). change (Z.of_nat (length s_HEAD)) with 4%Z in At2. rewrite At2 in Al. discriminate Al.
Qed.

Lemma open_start w : let r := RL.parse (zs w) 0 RL.fresh in RL.r_rc r = RL.NGX_AGAIN -> RL.s_q (RL.r_st r) <> RL.QStart -> exists a, (0 <= a)%Z /\ RL.s_rs (RL.r_st r) = RL.PAt a.
Proof.
  intros r Ag Qs. subst r. unfold RL.parse in *. cbn [Z.to_nat skipn] in *.
  pose proof (LP.run_inv (zs w) (LP.Ia (zs w) 0) (fun k s s' Hk H S => LP.step_Ia (zs w) 0 k s s' Hk H S) (Z.to_nat (LP.blen (zs w))) 0 RL.fresh ltac:(f_equal; lia) ltac:(unfold LP.blen; lia) ltac:(split; [lia|]; split; [reflexivity|apply LP.allb_nil])) as I.
  cbn [Z.to_nat skipn] in I. change SpecRequestLine.run with RL.run in I. destruct (RL.run (zs w) 0 (zs w) RL.fresh) as [k s|k s|rc s] eqn:E; [|cbn [RL.finish RL.r_rc] in Ag; destruct (_ && _); discriminate Ag|apply RL.run_err_rc in E; cbn in Ag; unfold RL.NGX_AGAIN in Ag; lia].
  destruct I as (_ & I). cbn [RL.finish RL.r_st] in *. unfold LP.Ia in I. destruct (SpecRequestLine.s_q s) eqn:Sq; try (destruct I as (a & e & I1 & _ & I2 & _); exists a; split; [lia|exact I1]); [destruct (Qs eq_refl)|].
  destruct I as (a & I1 & I2 & _). exists a. split; [lia|exact I1].
Qed.

(** ** What a refusal says of the method *)
Section ORIGIN.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable cd : D.code.
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Variables (m t : bytes) (u : bytes) (u1 : bytes) (x : bytes).
Hypotheses (Lm : Letters m) (Eu : u = m ++ SP :: x) (Nu : NL.ngx_reqline u = NL.LDone (m, t, (1, 1)) u1).
Lemma whole_line g : let r := RL.parse (zs (u ++ g)) 0 RL.fresh in RL.r_rc r = RL.NGX_OK /\ RL.r_version r = Some 1001%Z /\ RL.s_method (RL.r_st r) = ReqLineStep.mval m.
Proof. pose proof (BridgeReqLine.reqline_bridge (u ++ g)) as B. cbv zeta in B. rewrite (NgxNgx.ngx_reqline_ext _ _ _ g Nu) in B. destruct B as (B1 & _ & B2 & B3 & _). auto. Qed.
Lemma line_of c : CL.Inv 0 c -> NgxPartial.Firm (CL.c_w c) -> 0 < length (CL.c_w c) -> CL.cbuf c = CL.c_w c /\ line_call c = RL.parse (CL.c_w c) 0 RL.fresh.
Proof.
  intros I F L. destruct (line_whole c I F) as [Z0|W0]; [|rewrite W0 in L; cbn in L; lia]. pose proof I as (D0 & R & _). pose proof R as (R1 & R2 & _). assert (Ed : CL.c_d c = 0%Z) by lia. assert (Ep : CL.c_p0 c = 0%Z) by lia.
  assert (Eb : CL.cbuf c = CL.c_w c) by (unfold CL.cbuf; rewrite Ed; reflexivity). split; [exact Eb|]. unfold line_call. rewrite (CL.line_buffer 0 c I), Ep, Eb. apply SpecProcessLineOk.parse_fresh_rs. unfold SpecProcessLine.blen. lia.
Qed.
Lemma waits w z g : zs (u ++ g) = w ++ z -> RL.r_rc (RL.parse w 0 RL.fresh) = RL.NGX_AGAIN \/ RL.r_rc (RL.parse w 0 RL.fresh) = RL.NGX_OK.
Proof.
  intros E. destruct (Z.eq_dec (RL.r_rc (RL.parse w 0 RL.fresh)) RL.NGX_AGAIN) as [A|A]; [left; exact A|right]. pose proof (whole_line g) as W. cbv zeta in W. rewrite E, (parse_ext w z A) in W. exact (proj1 W).
Qed.
Lemma of_line s z g : FromLine s -> zs (u ++ g) = got (c_ph s) ++ z -> RL.s_method (Q.rq_p (c_rq s)) = ReqLineStep.mval m.
Proof.
  intros (c & k & ver & L & _ & Ep & z1 & Eg) E. rewrite Eg, <- app_assoc in E. destruct (line_continuity c k ver (z1 ++ z) L) as (_ & _ & _ & S & _). rewrite Ep, S, <- E. exact (proj2 (proj2 (whole_line g))).
Qed.
Theorem refusal_method K R0 q s s2 t0 z g code hd nine : Q.Fresh q -> Star (start R0 q) t0 -> srel K s t0 -> zs (u ++ g) = got (c_ph t0) ++ z -> NR.refuses cd s s2 code hd nine ->
  hd = bytes_eqb m s_HEAD /\ nine = false /\ forall c, c_ph s = PLine c -> RL.r_rc (line_call c) = RL.NGX_AGAIN.
Proof.
  intros Fq St Rl Ew Rf. pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as I0.
  destruct Rl as [P ((j & J0 & _ & Rp) & Rv & _) _ _].
  (* the line is open *)
  assert (Ln : forall c c', c_ph s = PLine c -> c_ph t0 = PLine c' -> prel K (PLine c) (PLine c') -> RL.r_rc (line_call c) = RL.NGX_AGAIN \/ RL.r_rc (line_call c) = RL.NGX_OK).
  { intros c c' _ E' (j1 & R). destruct (line_call_same K j1 c c' R) as (Rc & _). rewrite <- Rc. unfold IVNgxCallerRun.At in I0. rewrite E' in I0, Ew. destruct I0 as ((w1 & Sl) & _). cbn [got] in Ew.
    pose proof (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold SpecProcessLine.blen; lia)) Sl) as I. assert (Fi : NgxPartial.Firm (CL.c_w c')) by (apply (firm_front _ z); rewrite <- Ew, Eu, <- app_assoc; apply letters_first; exact Lm).
    destruct (Nat.eq_dec (length (CL.c_w c')) 0) as [N|N].
    - left. apply length_zero_iff_nil in N. unfold line_call, RL.parse, CL.cbuf. rewrite N, !skipn_nil. reflexivity.
    - destruct (line_of c' I Fi ltac:(lia)) as (_ & ->). exact (waits _ _ _ Ew). }
  (* the line is behind *)
  assert (Hl : has_line (c_ph t0) = true -> NR.heads (Q.rq_p (c_rq s)) = bytes_eqb m s_HEAD).
  { intros H. pose proof (of_line t0 z g (run_has_line _ _ _ _ _ _ _ _ _ Fq St H) Ew) as M. rewrite Rp in M. unfold NR.heads. change (RL.s_method (Q.rq_p (c_rq s))) with (RL.s_method (MV.shift j (Q.rq_p (c_rq s)))). rewrite M. apply mval_head. }
  assert (Hv : forall c k, c_ph s = PHost c k -> (Q.rq_ver (c_rq s) <? 1000)%Z = false).
  { intros c k E. rewrite E in P. destruct (c_ph t0) as [|c' k'| | | | | |] eqn:E'; try contradiction P. unfold IVNgxCallerRun.At in I0. rewrite E' in I0. destruct I0 as (ver & q0 & L & _ & Eq & _). rewrite <- Rv, Eq. cbn [Q.with_line Q.rq_ver].
    cbn [got] in Ew. destruct (line_continuity c' k' ver z L) as (_ & V1 & _). rewrite <- Ew in V1. destruct (whole_line g) as (_ & V2 & _). cbv zeta in V2. rewrite V1 in V2. injection V2 as ->. reflexivity. }
  destruct Rf; cbn [c_ph c_rq] in *; destruct (c_ph t0) as [c'|c' k'|h'|h' k'|h' k'|c'|c'|e'] eqn:E'; try contradiction P;
    try (split; [apply Hl; reflexivity|split; [first [reflexivity|eapply Hv; reflexivity]|discriminate]]).
  - exfalso. destruct (Ln _ _ eq_refl eq_refl P) as [A|A]; [exact (H A)|exact (H0 A)].
  - split; [|split; [reflexivity|intros c1 [= <-]; assumption]]. destruct P as (j1 & R). pose proof R as (A & _). destruct (line_call_same K j1 c c' R) as (Rc & _ & _ & Ms & _). specialize (Ms H).
    destruct Ms as [(Ms & _)|(y1 & y2 & Ms & _)]; [|exfalso; apply H0; rewrite Ms; reflexivity].
    unfold IVNgxCallerRun.At in I0. rewrite E' in I0. destruct I0 as ((w1 & Sl) & _). cbn [got] in Ew. pose proof (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold SpecProcessLine.blen; lia)) Sl) as I.
    assert (Fi : NgxPartial.Firm (CL.c_w c')) by (apply (firm_front _ z); rewrite <- Ew, Eu, <- app_assoc; apply letters_first; exact Lm).
    pose proof (al_len _ _ _ _ _ _ A) as Al. unfold SpecProcessLine.blen in Al. change (Z.of_nat (length (CL.cbuf c)) = Z.of_nat (length (CL.cbuf c')) + j1)%Z in Al.
    rewrite <- Rc in H. assert (Qs : RL.s_q (RL.r_st (line_call c')) <> RL.QStart) by (rewrite Ms; exact H0). assert (Sr : RL.s_rs (RL.r_st (line_call c')) = RL.PAt (a - j1)) by (rewrite Ms; cbn; rewrite H1; reflexivity).
    assert (N : 0 < length (CL.c_w c')).
    { destruct (Nat.eq_dec (length (CL.c_w c')) 0) as [N|N]; [exfalso|lia]. apply length_zero_iff_nil in N. apply Qs. unfold line_call. rewrite (CL.line_buffer 0 c' I). unfold RL.parse, CL.cbuf. rewrite N, !skipn_nil. reflexivity. }
    destruct (line_of c' I Fi N) as (Eb & El). rewrite El in *. rewrite Eb in Al.
    assert (Eo : CL.c_w c' = zs (ImplDecide.bs (CL.c_w c'))) by (symmetry; apply IVNgxTarget.zs_bs; pose proof (IVNgxTarget.isb_zs (u ++ g)) as Is; rewrite Ew in Is; apply Forall_app in Is; apply Is).
    assert (Ez : z = zs (ImplDecide.bs z)) by (symmetry; apply IVNgxTarget.zs_bs; pose proof (IVNgxTarget.isb_zs (u ++ g)) as Is; rewrite Ew in Is; apply Forall_app in Is; apply Is).
    set (w := ImplDecide.bs (CL.c_w c')) in *. set (z1 := ImplDecide.bs z) in *. rewrite Eo in H, Qs, Sr. destruct (open_start w H Qs) as (a1 & A1 & A2). rewrite Sr in A2. injection A2 as A2.
    assert (Lw : length (CL.c_w c') = length w) by (rewrite Eo at 1; unfold ReqLineStep.zs; apply length_map).
    assert (Ew' : w ++ z1 = m ++ SP :: (x ++ g)). { apply ReqLineStep.zs_inj. rewrite Eu, <- app_assoc in Ew. cbn [app] in Ew. rewrite Ew. unfold ReqLineStep.zs at 1. rewrite map_app. rewrite Eo at 1. rewrite Ez at 1. reflexivity. }
    pose proof (open_method m _ w z1 Lm Ew' ltac:(unfold NR.big in H2; lia) H Qs) as Om. rewrite <- Om, <- Eo, Ms. reflexivity.
Qed.
End ORIGIN.
