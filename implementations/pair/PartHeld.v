(** * IV1321 (file PartHeld): which requests an nginx has taken

    [taken_n n]: the requests that it read whole, and the one in its hands, if
    a handler has it.  That one may be not all there, but its end is known.

    - [held_moves], [held_grows] (IV1321): each response that it has begun is
      for one of them, and none of them is given back, at every step of the
      proxy and of the origin;
    - [hand_half]: of the one in its hands the proxy has some octets, so the
      state tells its end ([PairFacts.req_end]).

    No axiom. *)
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
From DMJoint Require BodyFacts.
From IVLife Require BodyCount.
From IVPair Require Import PairPlace FrontReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Local Abbreviation got := IVNgxCaller.got.
Module NE := DMNginx.NgxEnds.
Module D := DMNginx.NgxSide.

Set Default Goal Selector "!".

(** ** Which it has *)
Definition in_hand (n : D.st) : nat := match D.s_cur n with Some o => if D.o_hand o && D.o_left o then 1 else 0 | None => 0 end.
Definition taken_n (n : D.st) : nat := len (D.s_lives n) + in_hand n.
Record Held_up (n : D.st) : Prop := {
  hu_for : forall e, In e (D.s_resp n) -> D.e_no e < taken_n n;
  hu_done : forall o, D.s_cur n = Some o -> D.o_left o = false -> 0 < len (D.s_lives n) }.
Lemma held_start : Held_up D.s0. Proof. split; [intros e []|intros o E; discriminate E]. Qed.
Lemma now_held n o : Held_up n -> D.s_cur n = Some o -> D.o_hand o = true -> D.now n < taken_n n.
Proof. intros [_ B] E Ho. unfold D.now, taken_n, in_hand. rewrite E, Ho. destruct (D.o_left o) eqn:Lo; cbn [andb]; [lia|]. pose proof (B _ E Lo). lia. Qed.
(** IV1321 *)
Theorem held_moves cd n n' : XL.moves cd n n' -> Held_up n -> Held_up n' /\ taken_n n <= taken_n n'.
Proof.
  intros Mv Hu. pose proof (now_held n) as Nw. pose proof Hu as [A B].
  assert (Go : taken_n n <= taken_n n' -> (forall e, In e (D.s_resp n') -> In e (D.s_resp n) \/ D.e_no e < taken_n n' \/ exists e0, In e0 (D.s_resp n) /\ D.e_no e0 = D.e_no e) -> (forall o, D.s_cur n' = Some o -> D.o_left o = false -> 0 < len (D.s_lives n')) -> Held_up n' /\ taken_n n <= taken_n n').
  { intros Le Rs Dn. split; [|exact Le]. split; [|exact Dn]. intros e I. destruct (Rs e I) as [I0|[L|(e0 & I0 & Q)]]; [pose proof (A _ I0); lia|exact L|pose proof (A _ I0); lia]. }
  destruct Mv as [S|h b u S|x u S].
  - destruct S; unfold taken_n, in_hand, D.now in *; cbn [D.s_cur D.s_lives D.s_resp D.o_hand D.o_left] in *; apply Go; cbn [andb]; rewrite ?length_app; cbn [List.length]; try lia; auto; try (intros o1 [= <-]; cbn; intros; try discriminate; first [lia|eapply B; [reflexivity|assumption]]); try (intros; discriminate).
    all: try (repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia).
    intros e I. apply in_app_or in I as [I|[<-|[]]]; [auto|]. right. left. cbn [D.e_no]. match goal with H : D.o_hand ?o = true |- _ => exact (Nw o Hu eq_refl H) end.
  - destruct S as [s lf kp bg at0 tb nx out g w t k ls E F Ne a]. subst a. unfold taken_n, in_hand in *; cbn [D.s_cur D.s_lives D.s_resp D.o_hand D.o_left] in *. apply Go; [lia| |intros o1 [= <-]; cbn; intros Q; eapply B; [reflexivity|exact Q]].
    intros e I. apply in_app_or in I as [I|[<-|[]]]; [auto|]. right. left. exact (Nw _ Hu eq_refl eq_refl).
  - destruct S. unfold taken_n, in_hand in *; cbn [D.s_cur D.s_lives D.s_resp D.o_hand D.o_left] in *. apply Go; [lia| |intros o1 [= <-]; cbn; intros Q; eapply B; [reflexivity|exact Q]].
    intros e I. apply in_app_or in I as [I|[<-|[]]]; [left; apply in_or_app; auto|]. right. right. eexists. split; [apply in_or_app; right; left; reflexivity|reflexivity].
Qed.
Lemma held_proxy cd host p : NgxProxy.prun cd host p -> Held_up (NgxProxy.p_n p).
Proof. induction 1 as [|p p' _ IH S]; [exact held_start|]. destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [exact IH|exact (proj1 (held_moves _ _ _ M IH))]. Qed.
Lemma held_pstep cd host p p' : NgxProxy.prun cd host p -> NgxProxy.pstep cd host p p' -> taken_n (NgxProxy.p_n p) <= taken_n (NgxProxy.p_n p').
Proof. intros R S. destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [apply le_n|exact (proj2 (held_moves _ _ _ M (held_proxy _ _ _ R)))]. Qed.
Lemma origin_moves cd s s' : NgxOrigin.origin_step cd s s' -> XL.moves cd s s'.
Proof. intros [S|h b m r S _ _ _]; [exact (XL.MSide _ _ _ S)|exact (XL.MAnswer _ _ _ _ _ _ S)]. Qed.
Lemma held_origin cd s : NgxOrigin.origin_run cd s -> Held_up s.
Proof. induction 1 as [|s s' _ IH S]; [exact held_start|exact (proj1 (held_moves _ _ _ (origin_moves _ _ _ S) IH))]. Qed.
Lemma held_ostep cd s s' : NgxOrigin.origin_run cd s -> NgxOrigin.origin_step cd s s' -> taken_n s <= taken_n s'.
Proof. intros R S. exact (proj2 (held_moves _ _ _ (origin_moves _ _ _ S) (held_origin _ _ R))). Qed.

(** ** The state tells the end of each *)
Lemma req_taken cd n i a z : req_at cd n i = Some (a, z, Complete, true) \/ req_end cd n i = Some (a, z) -> i < taken_n n.
Proof.
  unfold taken_n, in_hand. intros [G|G]; [unfold req_at in G|unfold req_end in G]; (destruct (nth_error (D.s_lives n) i) eqn:El; [assert (i < len (D.s_lives n)) by (apply nth_error_Some; congruence); lia|]); (destruct (Nat.eqb_spec i (len (D.s_lives n))) as [->|]; [|discriminate G]).
  - destruct (half n) as [(b, e)|]; discriminate G.
  - destruct (D.s_cur n) as [o|] eqn:Eo; [|discriminate G]. destruct (half n) as [(b, e)|] eqn:Hf; [|discriminate G]. destruct (D.o_hand o) eqn:Ho; [|discriminate G]. destruct (BodyFacts.foreseen (D.o_c o)); [|discriminate G]. unfold half in Hf. rewrite Eo in Hf. destruct (D.o_left o); [cbn; lia|discriminate Hf].
Qed.
(** No body here comes in chunks, so a handler knows the end. *)
Lemma hand_foresees n o : Phases n -> D.s_cur n = Some o -> D.o_hand o = true -> BodyFacts.foreseen (D.o_c o) = true.
Proof. intros Ph Eo Ho. pose proof (proj2 (Ph _ Eo) Ho) as By. unfold D.by_length in By. unfold BodyFacts.foreseen. destruct (c_ph (D.o_c o)); auto. Qed.
Lemma taken_req cd n i : Phases n -> (forall o, D.s_cur n = Some o -> D.o_left o = true -> D.o_hand o = true -> half n <> None) -> i < taken_n n -> exists a z, req_at cd n i = Some (a, z, Complete, true) \/ req_end cd n i = Some (a, z).
Proof.
  intros Ph Hh. unfold taken_n, in_hand. intros Li. unfold req_at, req_end. destruct (nth_error (D.s_lives n) i) as [l|] eqn:El; [do 2 eexists; left; reflexivity|]. apply nth_error_None in El.
  destruct (D.s_cur n) as [o|] eqn:Eo; [|lia]. destruct (D.o_hand o) eqn:Ho; [|cbn in Li; lia]. destruct (D.o_left o) eqn:Lo; [|cbn in Li; lia]. cbn in Li. assert (i = len (D.s_lives n)) as -> by lia. rewrite Nat.eqb_refl.
  destruct (half n) as [(b, e)|] eqn:Hf; [rewrite (hand_foresees n o Ph Eo Ho); do 2 eexists; right; reflexivity|]. destruct (Hh o eq_refl Lo Ho eq_refl).
Qed.
Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Seen := (Seen V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation cdx := (ocd V Call Disp PCall KR IR BR CR K0 Expects).
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Variables (s : D.st) (z : list Z).
Hypotheses (Sn : Seen s) (Ew : enc (concat os) = D.s_got s ++ z) (Fh : Fitting os s).
Lemma seen_hand o : Phases s -> D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> half s <> None.
Proof.
  intros Ph Eo Lo Ho. pose proof (proj2 (Ph _ Eo) Ho) as By.
  assert (Go : Reads_len s). { intros o1 E1 _. rewrite Eo in E1. injection E1 as <-. unfold D.by_length in By. unfold scan. destruct (c_ph (D.o_c o)) as [| | | | |c0| |e]; try contradiction; [split; [discriminate|exact Logic.I]|]. destruct e; try contradiction. split; [discriminate|exact Logic.I]. }
  destruct Sn as (x & t & X & N & A). pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fit_of os s x t N A Fh) as Fx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El.
  pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N) in C1. unfold x_j in C1. assert (Lg : j_got (i_j (x_i x)) = D.s_got s) by (rewrite <- (al_got _ _ A), (nr_got _ _ N); reflexivity).
  assert (Q : NgxPartial.ngx_ip (i_j (x_i x)) = half s /\ BodyCount.Goes (i_j (x_i x))).
  { unfold NgxPartial.ngx_ip, BodyCount.Goes, half, Reads_len, NgxPartial.taken, NgxPartial.given, taken in *. rewrite Lg. destruct (j_cur (i_j (x_i x))) as [o0|], (D.s_cur s) as [o2|]; try discriminate C1; [|split; [reflexivity|discriminate]].
    cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 Q6 Q7 Q8. rewrite Q1, Q3, Q6. split; [reflexivity|]. intros o1 [= <-]. rewrite Q1, Q3. exact (Go o2 eq_refl). }
  destruct Q as (Q & Gi). rewrite <- Q. rewrite Eo in C1. destruct (j_cur (i_j (x_i x))) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 Q6 Q7 Q8.
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & Gt & Cu). destruct (BodyCount.ip_same _ _ Gt Cu) as (Ip & Gj). pose proof Cu as Cu0. rewrite E0 in Cu. destruct Cu as (o' & Eo' & _ & A2 & A3 & _). rewrite <- Ip. rewrite <- Gt in Gx.
  exact (BodyCount.begun_read on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i' E' z o' L Gx (BodyCount.fit_same os _ _ Ls Cu0 Fx) (Gj Gi) Eo' ltac:(congruence) ltac:(congruence)).
Qed.
End OF.
Theorem hand_half cd host p os qs z o : Contracts cd -> NgxProxy.prun cd host p -> Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs -> D.octz (concat os) = D.s_got (NgxProxy.p_n p) ++ z ->
  D.s_cur (NgxProxy.p_n p) = Some o -> D.o_left o = true -> D.o_hand o = true -> half (NgxProxy.p_n p) <> None.
Proof.
  intros Ct R Os Ew Eo Lo Ho. pose proof (fitting_proxy os cd host p Ct R) as Fh. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  exact (seen_hand on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ z (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R)) Ew Fh o (phases_proxy _ _ _ R) Eo Lo Ho).
Qed.
