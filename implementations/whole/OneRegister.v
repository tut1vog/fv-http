(** * DELTA-IV (B4): one execution with the connection's history and the
      chain's sources

    [RefuseTaken.both_registers] has the whole chain as an execution of
    [TRLink.JRun], where each connection is one of [TRPart1].
    [NgxReal.nginx_real] has the connection to the origin as a history of
    [ConnRun.crun], and [ConnDuty.impl_registers] takes from it one clause of
    [TRLinkReal.Registers]; the other four, and an execution to hold them,
    were left (DELTA-O52).

    Here they are one, for each history of [RefuseTaken]:
    - [real_one]: the program's own facts: towards the client, what the
      execution has; of the connection to the origin, nginx's own records
      ([NgxReal.nginx_side]); of each request on it, for which request of the
      client it was sent ([sent_one]); of each octet for the client, what it
      was taken from in the step that made it ([RefuseTaken.real_took_b]);
    - [one_registers]: there is one execution, whose connection to the origin
      is the history of [NgxBook] that shows the last state; it registers
      the program in all five clauses of [Registers], and there is no desync,
      on record or in fact;
    - [one_real_source]: whatever a used octet was really taken from, the
      origin made it for the request that the proxy had sent for that very
      one, by the records of nginx.

    Of the connection to the origin nothing is asked any more: [Kept_down] is
    the half of [RefuseNgx.Kept_b] that speaks of the client's.
    What it still does not say: the sources are those of the function models;
    the connections after the first have no response in this domain, and are
    empty here; one client.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRLinkReal TRHop TRDesync TRCommon QARead QABound HFXInst HFXOctets.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree PairFacts Refused RefusedReads BothRefuse.
From DMAttr Require ConnBook ConnReal ConnDuty ConnRun.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole PartRun PartSeen PartFull PartText PartConn PartHeld RefuseRun RefuseConn RefuseTurn RefuseFirm RefuseSeen ConnDrawn PartLink RefuseNgx.
From IVPair Require ConnSide PartWhole RefuseTaken.
From IVConn Require NgxBook NgxReal.
From IVWhole Require Import OneDomain OneConnUp.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module V := FvHttp.TRPart1.
Module Hp := FvHttp.TRHop.
Module K := FvHttp.TRLink.
Module KR := FvHttp.TRLinkReal.
Module RT := IVPair.RefuseTaken.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation to_client := (Line Down ToClient).

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom cd1 cd2 hostv (h M)).
Local Abbreviation A := (Both_all c cd1 cd2 hostv h M).
Local Abbreviation srv := (RefuseTurn.srv cd1 cd2 hostv h).
Local Abbreviation jb := (jb cd1 cd2 hostv h).
Local Abbreviation px_ := (jo_px (jb M)).
Local Abbreviation rule := (rule_b cd1 cd2 hostv h M).
Local Abbreviation taken := (taken_b cd1 cd2 hostv h M).
Local Abbreviation sent := (sent_b cd1 cd2 hostv h M).

(** The client's connection alone: it could be kept while it was used. *)
Record Kept_down (cc : ccfg) (sc : scfg) (qd : list (request * bytes)) : Prop := mkKeptD {
  kd_on : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must;
  kd_asked : asked_by cd1 cd2 hostv h M Down qd;
  kd_texts : Keeps_part (k_proxy sc) qd (engaged cd1 cd2 hostv h M Down) (D.s_resp (srv M Down)) }.
Lemma kept_down cc cu sc su qd qu : Kept_b cd1 cd2 hostv h M cc cu sc su qd qu -> Kept_down cc sc qd.
Proof. intros [K1 _ (K3 & _) (K4 & _)]. constructor; assumption. Qed.

(** Request [j] on the connection, of which an octet is written, was made of
    request [i] of the client. *)
Definition sent_one (u j : nat) (o : TROrigin.Origin nat) : Prop := u = 0 /\ (exists q, On_wire px_ j q) /\ exists i, sent_for px_ 0 j = Some i /\ o = TROrigin.ClientRequest i.
Section WITH.
Variables (cc : ccfg) (sc : scfg).
Local Abbreviation EA := (V.engine_part (rule Down sc) cc sc).
Definition up_real (g : CB.snap) (u : nat) : TRRelay.side bool unit := match u with 0 => NgxReal.nginx_side cd1 cd2 hostv (jb M) g | S _ => K.g_side up_engine [] end.
Definition real_one (g : CB.snap) (t : list (K.jev EA up_engine)) : KR.real EA up_engine :=
  @KR.Real EA up_engine (K.g_side EA (K.dn EA up_engine t)) (up_real g) sent_one (RT.real_took_b c cd1 cd2 hostv h M).

Theorem one_registers qd : Kept_down cc sc qd -> exists (t : list (K.jev EA up_engine)) (g : CB.snap), let r := real_one g t in
  K.JRun EA up_engine t /\ CB.shows (K.ups EA up_engine 0 t) g /\ NgxBook.shown cd1 cd2 hostv (jb M) g /\ (forall u, K.ups EA up_engine (S u) t = []) /\
  KR.Registers EA up_engine t r /\ ~ K.Link_desync EA up_engine t /\ ~ KR.Real_desync EA up_engine r /\
  Shown_b c cd1 cd2 hostv h M cc sc Down qd (K.dn EA up_engine t) /\
  (forall x p l, K.Rec_of EA up_engine t x p l <-> p < Hp.wrote_ (V.pconn (K.dn EA up_engine t)) /\ l = taken p).
Proof.
  intros [(P1 & P2 & P3) As Ke].
  destruct (near_run c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do cc sc Down qd (or_introl eq_refl) P1 P2 P3 As Ke) as (w1 & w2 & b & R & Qd & S1 & C1 & C2 & _).
  destruct (NgxBook.nginx_book _ _ _ _ _ Ct1 Ct2 Nh Ex _ (body_at c cd1 cd2 hostv Ct1 h M H Do M (le_n M))) as (tu & g & Ru & Sh & Vw).
  set (nd := Hp.wrote_ (V.pconn (w1 ++ w2))) in *. pose proof (both_rightly c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do nd (ft_wrote _ _ _ _ _ Qd)) as Rt.
  pose proof (PartWhole.part_unmade _ _ _ _ _ _ R C1) as Um. pose proof (PartWhole.part_unasked (rule Down sc) cc sc w1 _ C2) as Ua. pose proof (V.part_lawful _ cc sc (rule_solid cd1 cd2 hostv h M Down sc)) as LA.
  pose proof (both_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do) as Lb. pose proof (up_near c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do tu g Ru Sh Vw) as Nu. pose proof (read_came c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do tu g Sh Vw) as Ar.
  assert (Rn := join_run EA up_engine LA up_lawful A w1 w2 tu nd Qd Nu Um Ua Ar taken sent Rt).
  assert (Or := join_record EA up_engine LA up_lawful A w1 w2 tu nd Qd Nu Um Ua Ar taken sent Rt).
  assert (Nd := join_quiet EA up_engine LA up_lawful A Lb w1 w2 tu nd Qd Nu Um Ua Ar taken sent Rt Logic.I).
  assert (Rc := join_rec EA up_engine LA up_lawful A w1 w2 tu nd Qd Nu Um Ua Ar taken sent Rt).
  assert (Sn := join_sent EA up_engine LA up_lawful A w1 w2 tu nd Qd Nu Um Ua Ar taken sent Rt).
  set (t := one_link EA up_engine w1 w2 tu taken sent) in *. assert (Ed : K.dn EA up_engine t = w1 ++ w2) by apply one_dn. assert (Eu : K.ups EA up_engine 0 t = tu) by apply one_up. assert (El : forall u, K.ups EA up_engine (S u) t = []) by (intros u; apply one_later).
  assert (Rg : KR.Registers EA up_engine t (real_one g t)).
  { constructor; cbn [KR.r_dn KR.r_up KR.r_sent KR.r_took real_one].
    - apply KR.same_refl.
    - intros [|u]; cbn [up_real]; [rewrite Eu; exact (up_same c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do tu g Ru Sh Vw)|rewrite El; apply KR.same_refl].
    - intros u j o. unfold K.snt_. rewrite Sn. unfold sent_one.
      assert (Aw : K.Is_asked (K.g_side up_engine tu) j <-> exists q, On_wire px_ j q).
      { split; [intros (q & X); apply (up_asked c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do tu g Ru Sh Vw) in X as (a & _ & W); eauto|intros (a & W); exists (true, a); apply (up_asked c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do tu g Ru Sh Vw); eauto]. }
      rewrite Aw. unfold sent_b. change (jo_px (WidePassed.hj cd1 cd2 hostv h M)) with px_. split.
      + intros (-> & W & i & E & ->). rewrite E. auto.
      + intros (-> & W & E). split; [reflexivity|]. split; [exact W|]. destruct (sent_for px_ 0 j) as [i|]; [|discriminate E]. injection E as ->. eauto.
    - exact Or.
    - intros x p u y q ((m & Wm) & k & b0 & y0 & f & q' & Kk & Ac & I & ->). destruct (RT.took_taken_b c cd1 cd2 hostv Ct1 h M H _ _ _ _ _ _ _ Kk Ac I) as (l & E & J). exists l. split; [|destruct y; exact J].
      apply Rc. split; [|symmetry; exact E]. exact (proj1 (ft_wrote _ _ _ _ _ Qd _) (ex_intro _ m Wm)). }
  exists t, g. cbv zeta. split; [exact Rn|]. rewrite Eu. split; [exact Sh|]. split; [exact Vw|]. split; [exact El|]. split; [exact Rg|]. split; [exact Nd|]. split; [exact (KR.registered_safe _ _ _ _ Rg Nd)|]. rewrite Ed. split; [exact S1|exact Rc].
Qed.

(** Read off for one octet that the client used. *)
Theorem one_real_source qd p i : Kept_down cc sc qd -> ConnSide.Used_c A Down tt p i -> ((exists m, A m (Written to_client (S p))) /\ exists l, taken p = Some l) /\
  forall u q, RT.real_took_b c cd1 cd2 hostv h M tt p u tt q -> u = 0 /\ exists a j, NgxReal.nx_for cd1 cd2 hostv (jb M) tt q (true, a) /\ On_wire px_ j a /\ sent_for px_ 0 j = Some i.
Proof.
  intros Ke U. destruct (one_registers qd Ke) as (t & g & R & Sh & Vw & El & Rg & N & _ & S1 & Rc). cbv zeta in Rg.
  assert (T : TRRelay.s_takes (KR.r_dn (real_one g t)) tt p i) by exact (proj2 (shown_used c cd1 cd2 hostv h M cc sc Down qd _ p i S1) U).
  assert (Gd : K.Goods EA up_engine t) by (split; [exact Logic.I|intros u; exact Logic.I]). pose proof (V.part_lawful _ cc sc (rule_solid cd1 cd2 hostv h M Down sc)) as LA.
  destruct (KR.registered_source EA up_engine LA up_lawful t _ Rg R Gd tt p i N T) as ((l & Rl) & Hl). split; [apply Rc in Rl as (Lw & E); split; [exact (proj2 (RT.shown_wrote c cd1 cd2 hostv h M cc sc Down qd _ (S p) S1) Lw)|eauto]|]. intros u q Tk.
  destruct (Hl u tt q Tk) as (q' & j & X1 & X2 & X3). cbn [KR.r_sent KR.r_up real_one] in X1, X2, X3. destruct X3 as (-> & (a & W) & i' & E & [= <-]). split; [reflexivity|]. cbn [up_real] in X1, X2.
  pose proof X1 as F. destruct X1 as (Q1 & _). destruct q' as [b a']. cbn in Q1. subst b. exists a', j. split; [exact F|]. split; [|exact E].
  apply DMAttr.ConnEngine.asked_is in X2 as (a2 & [= <-] & As). apply (begins_is _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ (body_at c cd1 cd2 hostv Ct1 h M H Do M (le_n M)) Vw). exact As.
Qed.
End WITH.

End FRONT.
