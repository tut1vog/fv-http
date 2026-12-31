(** * DELTA108 (file NineLife): a request without a version, from its first
      octet

    nginx takes "GET target" with no version (HTTP/0.9) as a request with no
    header section and no body, and passes it on as HTTP/1.1.

    - [nine_line]: where it ends so, the line that it holds is one of its
      parser, with a version under 1.0, and no field and no length was read;
    - [nine_silent]: at the head of a text of [SentText.Text] it does not end
      so.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets NgxPassed.
From FvHttp Require NgxReqLine NgxFull.
From NginxFV Require SpecBodyEnd SpecJoin SpecRequestInit SpecChunked SpecTarget.
From FvNgxBridge Require ReqLineStep BridgeReqLine.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxEntry NgxPartial SentText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Abbreviation zs := ReqLineStep.zs.

Lemma text_version u a c y m t v x : Text u a c -> NL.ngx_reqline (u ++ y) = NL.LDone (m, t, v) x -> fst v = 1%nat.
Proof.
  intros [U|m0 t0 fs0 b0 P L -> _ _] E.
  - apply NL.ngx_reqline_refines in E. pose proof (proj2 U y) as Rq. cbv beta in Rq. inversion Rq as [x0 mq tq maj1 minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
    exact (proj1 (proj2 (proj2 (NgxFull.ngx_rl_agree_ver strict _ _ _ _ _ _ _ _ _ _ E Hhead)))).
  - rewrite sent_split, (line_text _ _ fs0 _ P) in E. injection E as _ _ <- _. reflexivity.
Qed.

Section NINE.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
(** The state behind such a line. *)
Record NineLine (w : list Z) (s : cst) : Prop := mkNine {
  ni_line : exists c k ver, Line c k ver /\ Q.rq_line (c_rq s) = CL.cbuf c /\ Q.rq_p (c_rq s) = RL.r_st (line_call c) /\ w = CL.c_w c /\ ver < 1000;
  ni_len : Q.rq_cl (c_rq s) = -1; ni_ch : Q.rq_ch (c_rq s) = 0; ni_ls : c_ls s = [] }.
Definition NineAt (s : cst) : Prop := match c_ph s with PEnd (E09 w) => NineLine w s | _ => True end.
Lemma nine_go s s' : Star s s' -> IVNgxCallerRun.At Q.conf_default V Call Disp PCall KR s -> NineAt s -> NineAt s'.
Proof.
  induction 1 as [s|s s1 s2 S _ IH]; intros I F; [exact F|]. apply (IH (at_step _ _ _ _ _ _ _ _ I S)). clear IH. destruct S; try exact Logic.I; [|unfold NineAt, body_of; cbn [c_ph]; destruct (_ =? 1); [exact Logic.I|]; destruct (_ <? 0); exact Logic.I].
  unfold NineAt, IVNgxCallerRun.At in *. cbn [c_ph c_rq c_ls] in *. destruct I as (ver & q0 & L & [_ _ F1 F2 _ _] & -> & -> & _).
  split; cbn; [|exact F1|exact F2|reflexivity]. exists c, k, ver. cbn in *. auto 6.
Qed.
Theorem nine_line R q t : Q.Fresh q -> Star (start R q) t -> NineAt t.
Proof. intros F St. exact (nine_go _ _ St (at_start _ _ _ _ _ _ R q F) Logic.I). Qed.
Theorem nine_silent w s z u a c y : NineLine w s -> Text u a c -> w ++ z = zs (u ++ y) -> False.
Proof.
  intros [(c0 & k & ver & L & _ & _ & -> & Vb) _ _ _] U E. destruct (line_continuity c0 k ver z L) as (Rc & Vr & _). rewrite E in Rc, Vr.
  pose proof (BridgeReqLine.reqline_bridge (u ++ y)) as B. cbv zeta in B. change NginxFV.SpecRequestLine.parse with RL.parse in B. change NginxFV.SpecRequestLine.fresh with RL.fresh in B.
  destruct (NL.ngx_reqline (u ++ y)) as [[[m0 t0] [maj mi]] x1| |] eqn:Erl; [|rewrite Rc in B; destruct B as [B|[B|[B|B]]]; discriminate B|rewrite Rc in B; discriminate B].
  destruct B as (_ & _ & V1 & _). rewrite Vr in V1. injection V1 as ->. pose proof (text_version _ _ _ _ _ _ _ _ U Erl) as M. cbn [fst] in M. subst maj. lia.
Qed.
(** The same behind other octets. *)
Theorem nine_life K R q s v : Q.Fresh q -> Star (start_in K R q) s -> c_ph s = PEnd (E09 v) -> exists t w, Star (start R q) t /\ srel K s t /\ v = K ++ w /\ c_ph t = PEnd (E09 w) /\ NineLine w t.
Proof.
  intros F St E. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ F St) as (t & St' & Rl). pose proof (nine_line _ _ _ F St') as N. unfold NineAt in N.
  pose proof (sr_ph _ _ _ Rl) as Pr. rewrite E in Pr. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | w| | | | | |]; try discriminate Pr. injection Pr as ->. exists t, w. auto 6.
Qed.
Lemma nine_blank K R q s v : Q.Fresh q -> Star (start_in K R q) s -> c_ph s = PEnd (E09 v) -> Q.rq_cl (c_rq s) = -1 /\ Q.rq_ch (c_rq s) = 0 /\ c_ls s = [].
Proof.
  intros F St E. destruct (nine_life _ _ _ _ _ F St E) as (t & w & _ & Rl & _ & _ & [_ N1 N2 N3]). destruct (sr_rq _ _ _ Rl) as (_ & _ & _ & _ & Q3 & Q4 & _). pose proof (sr_ls _ _ _ Rl). split; [congruence|]. split; congruence.
Qed.
End NINE.
