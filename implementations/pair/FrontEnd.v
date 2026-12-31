(** * IV1250 (file FrontEnd): where the proxy decides that a request will end

    When a handler of the proxy has a request whose body is still arriving, it
    holds how many octets are to come ([NgxSide.to_come]).  [ReadEnd] compares
    this with the message for the origin.  Here it is done for the proxy, that
    reads what a client wrote, and with no bound on the count
    ([BodyCount.length_ends]).

    - [end_in] (IV1250): the end that the proxy holds for its request [i] is
      the end of the text of number [i], whatever has arrived of it.

    So SD 2.1 can be told of the decision when it is made, and need not wait
    for the octets ([ConnSide.CF_bound]).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans NgxOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree PartRead PairFacts.
From IVLife Require BodyCount.
From IVPair Require Import PairPlace FrontReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Local Abbreviation got := IVNgxCaller.got.
Module D := DMNginx.NgxSide.

Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Seen := (Seen V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Variables (os : list bytes) (qs : list request).
Hypotheses (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs).
Lemma klog_ends i E z o u : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> BodyCount.Fit os (i_j i) -> BodyCount.Goes (i_j i) -> j_cur (i_j i) = Some o -> o_left o = true -> D.by_length (o_req o) ->
  nth_error os (len (j_lives (i_j i))) = Some u -> (Z.of_nat (NgxPartial.taken o) + D.to_come (o_req o))%Z = Z.of_nat (len u) /\ (0 <= D.to_come (o_req o))%Z.
Proof.
  intros R Ew Ft Go Eo Lo By Eu. set (n := len (j_lives (i_j i))) in *.
  destruct (BodyCount.at_hand on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i E z o R Ew Ft Eo Lo Go) as (K & R0 & q & d & t & a & Eb & Fq & G & Er & St & Rl & Ea & Tk & _). fold n in Er.
  pose proof (srel_got _ _ _ Rl) as Gt. rewrite G in Gt. apply app_inv_head in Gt. destruct (os_at os qs Os n u Eu) as (a3 & c3 & _ & U3).
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (concat (skipn n os))) t) by (exists R0, q; split; [exact Fq|]; split; [exact St|]; exists z; rewrite <- Gt; exact Er).
  rewrite (from_cons os n u Eu) in Rn. pose proof (reader_in V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E o (late_runs _ _ _ _ _ _ _ _ _ _ _ _ _ R) Eo Lo) as Li.
  pose proof (proj2 Ft o Eo Lo) as Su. fold n in Su. rewrite (from_cons os n u Eu) in Su. pose proof (fun A => BodyCount.fits_srel _ _ _ _ Rl (Su A)) as Sv.
  destruct Rl as [Pr _ _ _]. unfold D.by_length in By. rewrite Tk. unfold scan in Ea. destruct (o_req o) as [ph rq lh tr]. unfold D.to_come. cbn [c_ph c_rq c_ls] in *. destruct ph as [| | | | |c0| |e]; try contradiction; destruct (c_ph t) as [| | | | |c5| |e5] eqn:Et; cbn [prel] in Pr; try contradiction.
  - destruct Pr as (j & _ & _ & P0 & Pl & _). injection Ea as Ea. pose proof (BodyCount.length_ends on V Call Disp PCall KR CS u a3 c3 _ t c5 U3 Rn Et) as L. destruct Li as (Li & R1).
    pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as I0. assert (A0 : (0 <= a)%Z) by (refine (proj1 (scan_in Q.conf_default V Call Disp PCall KR t a I0 _ _)); [rewrite Et; reflexivity|unfold scan; rewrite Et; congruence]). lia.
  - destruct e; try contradiction. destruct e5; try discriminate Pr. injection Ea as ->. destruct (BodyCount.whole_fit on V Call Disp PCall KR CS u a3 c3 _ t _ _ _ U3 (Sv ltac:(unfold accepted; cbn [c_ph]; eauto)) Rn Et) as (L & _). lia.
Qed.
Lemma seen_ends s z o u : Seen s -> Fitting os s -> enc (concat os) = D.s_got s ++ z -> Phases s -> D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true ->
  nth_error os (len (D.s_lives s)) = Some u -> (Z.of_nat (taken o) + D.to_come (D.o_c o))%Z = Z.of_nat (len u) /\ (0 <= D.to_come (D.o_c o))%Z.
Proof.
  intros (x & t & X & N & A) Fh Ew Ph Eo Lo Ho Eu. pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El. pose proof (fit_of os s x t N A Fh) as Fx.
  pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N), Eo in C1. unfold x_j in C1. destruct (j_cur (i_j (x_i x))) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 Q6 _ _.
  assert (Ll : len (D.s_lives s) = len (j_lives (i_j (x_i x)))) by (rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map; reflexivity).
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & Gt & Cu). pose proof (BodyCount.fit_same os _ _ Ls Cu Fx) as Fy. rewrite E0 in Cu. destruct Cu as (o' & Eo' & B1 & B2 & B3 & B4 & _). rewrite <- Gt in Gx.
  pose proof (proj2 (Ph _ Eo) Ho) as By.
  assert (Go : BodyCount.Goes (i_j i')).
  { intros o1 X1 _. rewrite Eo' in X1. injection X1 as <-. rewrite B1, Q1. unfold D.by_length in By. unfold scan.
    destruct (c_ph (D.o_c o)) as [| | | | |c0| |e]; try contradiction; [split; [discriminate|exact Logic.I]|]. destruct e; try contradiction. split; [discriminate|exact Logic.I]. }
  pose proof (klog_ends i' E' z o' u L Gx Fy Go Eo' ltac:(congruence) ltac:(rewrite B1, Q1; exact By) ltac:(rewrite Ls, <- Ll; exact Eu)) as Y. unfold NgxPartial.taken in Y. rewrite B4, B1, Q1, Q6 in Y. exact Y.
Qed.
End OF.

(** IV1250 *)
Theorem end_in cd host p os qs z i a e : Contracts cd -> NgxProxy.prun cd host p -> Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs -> D.octz (concat os) = D.s_got (NgxProxy.p_n p) ++ z ->
  req_end cd (NgxProxy.p_n p) i = Some (a, e) -> exists u, nth_error os i = Some u /\ a = len (concat (firstn i os)) /\ e = a + len u.
Proof.
  intros Ct R Os Ew G. pose proof (span_in cd host p os qs z Ct R Os Ew) as In. pose proof (fitting_proxy os cd host p Ct R) as Fh. unfold req_end in G. unfold req_at in In. destruct (nth_error (D.s_lives (NgxProxy.p_n p)) i) as [l|] eqn:El.
  - injection G as <- <-. destruct (In i _ _ Complete true ltac:(rewrite El; reflexivity)) as (u & Eu & Ea & _ & _ & _ & _ & Q). exists u. auto.
  - destruct (Nat.eqb_spec i (len (D.s_lives (NgxProxy.p_n p)))) as [->|]; [|discriminate G]. destruct (D.s_cur (NgxProxy.p_n p)) as [o|] eqn:Eo; [|discriminate G]. destruct (half (NgxProxy.p_n p)) as [(b, e0)|] eqn:Hf; [|discriminate G]. destruct (D.o_hand o) eqn:Ho; cbn [andb] in G; [|discriminate G]. match type of G with (if ?f then _ else _) = _ => destruct f; [|discriminate G] end. injection G as <- <-.
    destruct (In (len (D.s_lives (NgxProxy.p_n p))) b e0 SoFar true ltac:(rewrite El, Nat.eqb_refl, ?Hf; reflexivity)) as (u & Eu & Ea & _). exists u. split; [exact Eu|]. split; [exact Ea|].
    pose proof Hf as Hh. unfold half in Hh. rewrite Eo in Hh. destruct (D.o_left o) eqn:Lo; [|discriminate Hh]. destruct (taken o =? 0); [discriminate Hh|]. injection Hh as Hb He.
    destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
    destruct (seen_ends on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ z o u (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R)) Fh Ew (phases_proxy _ _ _ R) Eo Lo Ho Eu) as (Y & Y0). lia.
Qed.
