(** * IV1066 (file DeltaSeqHead): the method by which nginx answers is the
      first word of the request on the connection

    [DMJoint.NgxReadsAs.origin_hand] has this for a request with a length, by
    way of the whole request.  A handler of nginx may answer a chunked
    request of which the body is not there yet, and it may refuse the body;
    so here it is said from the line alone, whatever comes behind it:

    - [line_held]: from the line on, no step changes what the request holds
      of it;
    - [method_octets]: a request that began on [R] and is behind its line: if its
      octets do not begin with an empty line, they begin with the method that
      it holds, and a space.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecProcessLine SpecRequestLine SpecRequestLineProps SpecTarget.
From FvNgxBridge Require ReqLineStep BridgeReqLine ImplDecide IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide.
From IVLife Require Import LifeHS NgxLife NgxEntry NgxPartial.
From DMJoint Require Import NgxCorr LineRead ReqMade.
From DMJoint Require RefusedReads ChunkReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation Bs := (Forall ST.isb).

Section ONE.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Local Abbreviation Step := (CStep Q.conf_default V Call Disp PCall KR).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Definition Behind_line (s : cst) : Prop := FromLine s /\ forall c, c_ph s <> PLine c.
Lemma line_held s s' : Star s s' -> Behind_line s -> Behind_line s'.
Proof.
  induction 1 as [s|s s1 s2 X _ IH]; intros H; [exact H|]. apply IH. clear IH. destruct H as ((c & k & ver & L & E1 & E2 & z & E3) & N). destruct (step_reads _ _ _ _ _ _ _ _ X) as (d & Eg & _).
  assert (Keep : Q.rq_line (c_rq s1) = Q.rq_line (c_rq s) -> Q.rq_p (c_rq s1) = Q.rq_p (c_rq s) -> FromLine s1).
  { intros F1 F2. exists c, k, ver. rewrite F1, F2. split; [exact L|]. split; [exact E1|]. split; [exact E2|]. exists (z ++ d). rewrite Eg, E3, app_assoc. reflexivity. }
  split.
  - destruct X; try (apply Keep; reflexivity); exfalso; eapply N; reflexivity.
  - destruct X; cbn [c_ph] in *; try discriminate; try (intros c1; exfalso; eapply N; reflexivity). unfold body_of. intros c1. destruct (_ =? 1)%Z; [discriminate|]. destruct (_ <? 0)%Z; discriminate.
Qed.
Lemma zoct_zs x : D.zoct (zs x) = x. Proof. exact (ImplDecide.bs_zs x). Qed.
Lemma bs_same x y : zs x = zs y -> x = y. Proof. apply ReqLineStep.zs_inj. Qed.

(** A request of which the line was read has octets. *)
Theorem octets_some K R q a s d : Q.Fresh q -> Star (start_in K R q) a -> has_line (c_ph a) = true -> Star a s -> got (c_ph s) = K ++ R ++ d -> R ++ d <> [].
Proof.
  intros Fq Sa Ch Ss G E0. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq Sa) as (ta & Ta & Ra).
  assert (Ba : Behind_line ta).
  { assert (Hl : has_line (c_ph ta) = true) by (pose proof (sr_ph _ _ _ Ra) as Pr; destruct (c_ph a) as [| | | | | | |e], (c_ph ta) as [| | | | | | |e']; cbn [prel] in Pr; try contradiction Pr; try reflexivity; [discriminate Ch|]; subst e; destruct e'; exact Ch).
    split; [exact (run_has_line _ _ _ _ _ _ _ _ _ Fq Ta Hl)|]. intros c E. rewrite E in Hl. discriminate Hl. }
  destruct (sim_star _ _ _ _ _ _ _ _ _ Ss _ (at_star _ _ _ _ _ _ _ _ Ta (at_start _ _ _ _ _ _ R q Fq)) Ra) as (t & Tt & Rt). destruct (line_held _ _ Tt Ba) as (Ft & _).
  pose proof (srel_got _ _ _ Rt) as Gt. rewrite G in Gt. apply app_inv_head in Gt. destruct Ft as (c & k & ver & L & _ & _ & z & Eg). rewrite E0, Eg in Gt. symmetry in Gt. apply app_eq_nil in Gt as (N & _).
  pose proof (proj1 (proj2 L)) as Rc. unfold line_call, RL.parse, CL.cbuf in Rc. rewrite N, !skipn_nil in Rc. discriminate Rc.
Qed.
Theorem method_octets K R q a s m d : Q.Fresh q -> Star (start_in K R q) a -> has_line (c_ph a) = true -> Star a s -> got (c_ph s) = K ++ R ++ d -> Bs (R ++ d) -> Firm (R ++ d) -> D.Meth s m ->
  exists x, R ++ d = zs (m ++ SP :: x) /\ ~ In SP m.
Proof.
  intros Fq Sa Ch Ss G B F (l & Ls & ->). destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq Sa) as (ta & Ta & Ra).
  assert (Ba : Behind_line ta).
  { assert (Hl : has_line (c_ph ta) = true) by (pose proof (sr_ph _ _ _ Ra) as Pr; destruct (c_ph a) as [| | | | | | |e], (c_ph ta) as [| | | | | | |e']; cbn [prel] in Pr; try contradiction Pr; try reflexivity; [discriminate Ch|]; subst e; destruct e'; exact Ch).
    split; [exact (run_has_line _ _ _ _ _ _ _ _ _ Fq Ta Hl)|]. intros c E. rewrite E in Hl. discriminate Hl. }
  destruct (sim_star _ _ _ _ _ _ _ _ _ Ss _ (at_star _ _ _ _ _ _ _ _ Ta (at_start _ _ _ _ _ _ R q Fq)) Ra) as (t & Tt & Rt). destruct (line_held _ _ Tt Ba) as (Ft & _). clear Ba Ra Ch.
  pose proof (srel_got _ _ _ Rt) as Gt. rewrite G in Gt. apply app_inv_head in Gt.
  destruct (RefusedReads.line_shown t Ft ltac:(rewrite <- Gt; exact B)) as (l' & Lt). pose proof (shown_same _ _ _ Ft ltac:(rewrite <- Gt; exact B) (sr_rq _ _ _ Rt) Lt) as Ls'. pose proof (shown_one _ _ _ Ls Ls') as Eql. subst l'. clear Ls Ls'.
  destruct Ft as (c & k & ver & L & El & Ep & z & Eg). destruct Lt as (f & a1 & e & _ & ->). cbn [lobs_of lo_method]. rewrite El, Ep.
  assert (Fi : Firm (CL.c_w c)) by (apply (firm_front _ z); rewrite <- Eg, <- Gt; exact F).
  pose proof (proj1 L) as (w1 & Sl). pose proof (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold SpecProcessLine.blen; lia)) Sl) as I.
  pose proof (proj1 (proj2 L)) as Rc.
  assert (Nz : 0 < length (CL.c_w c)).
  { destruct (Nat.eq_dec (length (CL.c_w c)) 0) as [N|N]; [exfalso|lia]. apply length_zero_iff_nil in N. unfold line_call, RL.parse, CL.cbuf in Rc. rewrite N, !skipn_nil in Rc. discriminate Rc. }
  destruct (line_of c I Fi Nz) as (Eb & Ec). rewrite Eb, Ec in *.
  assert (Bw : Bs (CL.c_w c)) by (rewrite Gt, Eg in B; apply Forall_app in B; apply B).
  set (x := ImplDecide.bs (CL.c_w c)) in *. assert (Ex : CL.c_w c = zs x) by (symmetry; apply IVNgxTarget.zs_bs; exact Bw). rewrite Ex in *.
  pose proof (BridgeReqLine.reqline_bridge x) as Br. cbv zeta in Br. destruct (NL.ngx_reqline x) as [[[m1 t1] [maj mi]] x1| |] eqn:En; [|exfalso; repeat match type of Br with _ \/ _ => destruct Br as [Br|Br] end; pose proof (eq_trans (eq_sym Br) Rc) as X; discriminate X..].
  destruct Br as (_ & _ & _ & _ & (a2 & S1 & S2 & S3) & _). apply NL.ngx_reqline_refines in En. destruct En as (lead & c1 & eol & E1 & Al & Ln & _).
  assert (Em : D.zoct (method_bytes (zs x) (RL.r_st (RL.parse (zs x) 0 RL.fresh))) = m1).
  { unfold method_bytes. rewrite S1, S2. replace (Z.of_nat (a2 + length m1) - 1 + 1)%Z with (Z.of_nat (a2 + length m1)) by lia. rewrite sl_seg by lia. rewrite S3. apply zoct_zs. }
  rewrite Em. assert (lead = []) as ->.
  { destruct lead as [|b lead]; [reflexivity|exfalso]. inversion Al as [|? ? Hb _]; subst. rewrite E1 in Fi. cbn in Fi. destruct Fi as (F1 & F2). destruct b; try discriminate Hb; [apply F2|apply F1]; reflexivity. }
  assert (Nsp : ~ In SP m1).
  { assert (Mc : NL.all NL.method_char m1) by (inversion Ln; subst; [assumption|repeat constructor]). intros J. unfold NL.all in Mc. rewrite Forall_forall in Mc. specialize (Mc _ J). vm_compute in Mc. discriminate Mc. }
  assert (Em1 : exists y, c1 = m1 ++ SP :: y).
  { inversion Ln as [m2 v1 t2 ue v2 mi2 v3 M1 M2 M3 M4|v1 t2 ue v3 M3 M4]; subst; destruct v1 as [|b v1]; try congruence; inversion M4 as [|? ? Hb _]; subst; assert (b = SP) as -> by (destruct b; try discriminate Hb; reflexivity); eexists; reflexivity. }
  destruct Em1 as (y & ->). cbn [app] in E1. rewrite Gt, Eg. exists (y ++ eol ++ x1 ++ ImplDecide.bs z).
  assert (Bz : z = zs (ImplDecide.bs z)) by (symmetry; apply IVNgxTarget.zs_bs; rewrite Gt, Eg in B; apply Forall_app in B; apply B).
  split; [|exact Nsp]. rewrite Bz at 1. rewrite E1. unfold ReqLineStep.zs. rewrite <- map_app. f_equal. repeat (rewrite <- app_assoc; cbn [app]). reflexivity.
Qed.
End ONE.
