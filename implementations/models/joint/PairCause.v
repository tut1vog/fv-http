(** * DELTA37: which request each response is for, on the older domain

    The chain of [BodyCause] for the joint executions of [ReuseAgree.Domain].
    There a request may be refused, and then [Quit] stands where the origin
    would hold the end of the request; here the origin refuses none, so
    [Taken] and [cause_moments] always have the end ([Decided]), and [There]
    has two cases.  Each statement comes from the one of [BodyCause].
    What is outside is said there.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds NgxOctets.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require RespHead PassOn.
From DMJoint Require Import NgxCorr PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ChunkPass BodyPair BodyAgree OldPair PairFacts.
From DMJoint Require BodyFacts BodyCause.
Module PO := DMJoint.PassOn.
Module NE := DMNginx.NgxEnds.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XL := DMNgxProxy.NgxProxyLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Notation modelled := BodyCause.modelled (only parsing).
Definition There (n : D.st) (i : nat) : Prop := i < len (D.s_lives n) \/ (i = len (D.s_lives n) /\ exists o, D.s_cur n = Some o /\ D.o_hand o = true /\ D.o_left o = true).
Lemma final_there n e : XL.Turns n -> In e (D.s_resp n) -> D.e_final e = true -> There n (D.e_no e).
Proof.
  intros T I Fe. assert (L : D.e_no e < XL.given n).
  { assert (J : In (D.e_no e) (map D.e_no (XL.finals n))) by (apply in_map; apply filter_In; auto). rewrite (XL.tu_no _ T) in J. apply in_seq in J. lia. }
  unfold There, XL.given, D.now in *. destruct (D.s_cur n) as [o|] eqn:Eo; [|left; exact L]. destruct (XL.tu_hand _ T o Eo) as (Hs & Hh & _). destruct (D.o_left o) eqn:Lo.
  - destruct (D.o_sent o) eqn:So; [|left; exact L]. destruct (Nat.eq_dec (D.e_no e) (len (D.s_lives n))) as [E|N]; [right|left; lia]. split; [exact E|]. exists o. split; [reflexivity|]. split; [|exact Lo]. destruct (D.o_hand o); [reflexivity|discriminate (Hs eq_refl)].
  - left. destruct (XL.tu_held _ T o Eo) as (_ & Hl). destruct (Hl (Hh eq_refl) Lo) as (ls & l & E & _). rewrite E, length_app in *. cbn in *. destruct (D.o_sent o); lia.
Qed.
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Record Asked (j : Jt) (m n a z a0 z0 : nat) : Prop := mkAsked {
  as_put : jsays j (Put asking m a z Complete true); as_from : jsays j (Behalf 0 m n); as_client : jsays j (Got from_client n a0 z0 Complete true) }.
Lemma old_asked j m n a z a0 z0 : BodyCause.Asked cd1 cd2 hostv (old_as cd1 cd2 hostv j) m n a z a0 z0 -> Asked j m n a z a0 z0.
Proof. intros [P Q R]. split; assumption. Qed.
Record Taken (j : Jt) (m a z : nat) : Prop := mkTaken { tk_end : jsays j (Decided asking m a z); tk_got : exists z1 g, jsays j (Got asking m a z1 g true) /\ a < z1 /\ z1 <= z /\ (g = Complete -> z1 = z) }.
Theorem answer_there j i n b y g : Dom j -> (jsays j (Answer Down i n) -> jsays j (Put to_client i b y g true) -> There (X.p_n (jo_px j)) n) /\ (jsays j (Answer (Up 0) i n) -> jsays j (Put answering i b y g true) -> There (jo_or j) n).
Proof.
  intros Do. pose proof (sized_joined _ _ _ _ _ _ (proj1 Do)) as Jj. destruct (roles_run _ _ _ _ _ _ Jj) as (_ & R2). cbn [jo_or] in R2.
  assert (G : forall s, XL.Turns s -> option_map D.e_no (nth_error (D.s_resp s) i) = Some n -> resp_at s i = Some (b, y, g, true) -> There s n).
  { intros s T A P. unfold resp_at in P. destruct (nth_error (D.s_resp s) i) as [e|] eqn:Ee; [|discriminate A]. injection A as <-. injection P as _ _ _ Fe. exact (final_there s e T (nth_error_In _ _ Ee) Fe). }
  split; intros A P; unfold jsays, PairFacts.jsays in A, P; cbn [says gave_for put] in A, P; (apply G; [|exact A|exact P]).
  - exact (XL.px_turns _ _ _ (px_of _ _ _ _ _ _ (proj1 Do))).
  - exact (origin_turns _ _ R2).
Qed.
Theorem gave_cause j m q : Dom j -> jsays j (Answer (Up 0) m q) -> q = m /\ exists n a z a0 z0 b y, Asked j m n a z a0 z0 /\ Taken j m a z /\ jsays j (Put answering m b y Complete true).
Proof.
  intros Do A. pose proof (old_domain_body _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do) as Dn. destruct (BodyCause.gave_cause cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex _ m q Dn A) as (Q & n & a & z & a0 & z0 & b & y & As & Tk & Pt). split; [exact Q|]. exists n, a, z, a0, z0, b, y. split; [exact (old_asked _ _ _ _ _ _ _ As)|]. split; [|exact Pt].
  destruct Tk as [D1 G1|Qt]; [exact (mkTaken _ _ _ _ D1 G1)|]. (* no request is refused here *)
  destruct (proj2 (answer_there j m q b y Complete Do) A Pt) as [L|(E & o & Eo & Ho & Lo)]; destruct Qt as (E1 & _); cbn [old_as jo_or] in E1; [lia|]. rewrite Q in E.
  pose proof (BodyCause.as_put _ _ _ _ _ _ _ _ _ _ As) as Pa. unfold BodyFacts.jsays in Pa. cbn [BodyFacts.says BodyFacts.put jo_px jo_or old_as] in Pa. unfold BodyFacts.on_conn in Pa. destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|] eqn:Eu; [|discriminate Pa]. unfold BodyFacts.att_at in Pa. destruct (nth_error (X.u_att u) m) as [a1|] eqn:Ea; [|discriminate Pa]. injection Pa as <- <-.
  assert (Ek : nth_error (asked (jo_px j)) m = Some a1) by (unfold asked; destruct (X.p_cs (jo_px j)) as [|u0 cs]; [discriminate Eu|]; injection Eu as ->; exact Ea).
  destruct (BodyCause.handed_read cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex _ o m a1 Dn Eo Ho Lo E Ek) as (D1 & G1). exact (mkTaken _ _ _ _ D1 G1).
Qed.
Record Cause (j : Jt) (i m n : nat) : Prop := mkCause {
  cu_client : exists a z a0 z0, Asked j m n a z a0 z0 /\ Taken j m a z;
  cu_gave : jsays j (Answer (Up 0) m m);
  cu_took : jsays j (Paired (Up 0) m m);
  cu_resp : exists b y y1 g, jsays j (Put answering m b y Complete true) /\ jsays j (Got answering m b y1 g true) /\ b <= y1 /\ y1 <= y /\ (g = Complete -> y1 = y);
  cu_for : jsays j (Answer Down i n);
  cu_down : exists b y g, jsays j (Put to_client i b y g true) /\ (g = Complete <-> exists b1 y1, jsays j (Got answering m b1 y1 Complete true)) }.
Theorem passed_cause j i k m : Dom j -> jsays j (Source i k m) -> k = 0 /\ exists n, Cause j i m n.
Proof.
  intros Do S. destruct (BodyCause.passed_cause cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex _ i k m (old_domain_body _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do) S) as (E & n & [(a & z & a0 & z0 & As & _) Ga To Re Fo Dw]). split; [exact E|]. exists n.
  destruct (gave_cause j m m Do Ga) as (_ & n1 & a1 & z1 & a2 & z2 & _ & _ & As1 & Tk & _).
  assert (n1 = n) as -> by (pose proof (BodyCause.as_from _ _ _ _ _ _ _ _ _ _ As) as X; pose proof (as_from _ _ _ _ _ _ _ As1) as X1; unfold jsays, PairFacts.jsays in X1; unfold BodyFacts.jsays in X; cbn [old_as jo_px jo_or jo_net jo_client] in X; cbn [BodyFacts.says] in X, X1; congruence).
  split; [exists a1, z1, a2, z2; auto|exact Ga|exact To|exact Re|exact Fo|exact Dw].
Qed.
Theorem own_cause j i : Dom j -> jsays j (SelfMade i) -> exists n b y, jsays j (Answer Down i n) /\ jsays j (Put to_client i b y Complete true) /\ forall k m, ~ jsays j (Source i k m).
Proof. intros. pose proof (BodyCause.own_cause cd1 cd2 hostv Cl B (old_as cd1 cd2 hostv j) i) as H_. old_by H_. Qed.
Theorem all_caused j i b y g : Dom j -> jsays j (Put to_client i b y g true) -> (exists k m, jsays j (Source i k m)) \/ jsays j (SelfMade i).
Proof. intros. pose proof (BodyCause.all_caused cd1 cd2 hostv Cl B (old_as cd1 cd2 hostv j) i b y g) as H_. old_by H_. Qed.
Theorem gave_got j m q : Dom j -> jsays j (Answer (Up 0) m q) -> exists a z g, jsays j (Got asking q a z g true) /\ a < z.
Proof. intros Do A. destruct (gave_cause j m q Do A) as (-> & n & a & z & a0 & z0 & b & y & _ & [_ (z1 & g & G & L & _)] & _). eauto. Qed.
Theorem passed_got j i k m n : Dom j -> jsays j (Source i k m) -> jsays j (Answer Down i n) -> exists a z, jsays j (Got from_client n a z Complete true).
Proof. intros. pose proof (BodyCause.passed_got cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) i k m n) as H_. old_by H_. Qed.
Theorem cause_moments h M i m n : History h M -> Dom (h M) -> jsays (h M) (Source i 0 m) -> jsays (h M) (Behalf 0 m n) -> exists a0 z0 a z b y kc kq kd kg kt ks,
  kc <= kq /\ kq <= kd /\ kd <= kg /\ kg <= kt /\ kt <= ks /\ ks <= M /\
  Since jsays h kc (Got from_client n a0 z0 Complete true) /\ Since jsays h kq (Put asking m a z Complete true) /\ Since jsays h kd (Decided asking m a z) /\
  Since jsays h kg (Put answering m b y Complete true) /\ Since jsays h kt (Paired (Up 0) m m) /\ Since jsays h ks (Source i 0 m).
Proof.
  intros H Do Sr Bh. pose proof (hist_dom _ _ _ _ _ h M H Do) as Ds.
  destruct (BodyCause.cause_moments cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M i m n (old_hist _ _ _ _ _ _ _ H) (old_domain_body _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do) Sr Bh)
    as (a0 & z0 & a & z & b & y & kc & kq & kg & kt & ks & L1 & L2 & L3 & L4 & L5 & Sc & Sq & Sd & Sg & St & Ss).
  assert (Dd : jsays (h kg) (Decided asking m a z)).
  { pose proof (proj1 Sg) as Pg. cbv beta in Pg. assert (A : exists q, jsays (h kg) (Answer (Up 0) m q)).
    { unfold jsays, PairFacts.jsays, BodyFacts.jsays in *. cbn [BodyFacts.says BodyFacts.put BodyFacts.gave_for jo_or old_as] in *. unfold BodyFacts.resp_at in Pg. destruct (nth_error (D.s_resp (jo_or (h kg))) m) as [e|]; [|discriminate Pg]. exists (D.e_no e). reflexivity. }
    destruct A as (q & A). destruct (gave_cause _ _ _ (Ds kg ltac:(lia)) A) as (_ & n2 & a2 & z2 & a3 & z3 & b2 & y2 & As2 & [D2 _] & _).
    pose proof (as_put _ _ _ _ _ _ _ As2) as P2. pose proof (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Put asking m a z Complete true) kq kg H Do eq_refl L2 ltac:(lia) (proj1 Sq)) as P3.
    unfold jsays, PairFacts.jsays, BodyFacts.jsays in *. cbn [BodyFacts.says] in *. cbn [old_as jo_px jo_or] in P2. rewrite P2 in P3. injection P3 as -> ->. exact D2. }
  destruct (since_some jsays h kg _ (fun s => says_dec _ _ _ _ _ _ _) (ex_intro _ kg (conj (le_n _) Dd))) as (kd & Kd & Sd').
  assert (Lq : kq <= kd).
  { destruct (Nat.le_gt_cases kq kd) as [L|L]; [exact L|]. destruct (proj2 Sq kd L). destruct (decided_right _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ _ (Ds kd ltac:(lia)) (proj1 Sd')) as (fin & P).
    pose proof (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Put asking m a z Complete fin) kd kq H Do eq_refl ltac:(lia) ltac:(lia) P) as P1. pose proof (proj1 Sq) as P2. cbv beta in P2. unfold jsays, PairFacts.jsays, BodyFacts.jsays in *. cbn [BodyFacts.says] in *. cbn [old_as jo_px jo_or] in P2. rewrite P1 in P2. injection P2 as ->. exact P. }
  exists a0, z0, a, z, b, y, kc, kq, kd, kg, kt, ks. do 6 (split; [assumption|]). split; [exact Sc|]. split; [exact Sq|]. split; [exact Sd'|]. auto.
Qed.
Theorem body_read j i m : Dom j -> In (i, Some (0, m)) (X.p_src (jo_px j)) -> exists u cs q r r' e t, X.p_cs (jo_px j) = u :: cs /\ PO.PassAs hostv (jo_px j) (D.s_resp (jo_or j)) i m q r r' e t /\ upto (D.s_resp (jo_or j)) m + len (RH.resp_head r) + t <= X.u_used u.
Proof. intros. pose proof (BodyCause.body_read cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) i m) as H_. old_by H_. Qed.
Theorem body_consumed j i m : Dom j -> In (i, Some (0, m)) (X.p_src (jo_px j)) -> exists b q r r' e t, jsays j (Put answering m b (upto (D.s_resp (jo_or j)) (S m)) Complete true) /\ PO.PassAs hostv (jo_px j) (D.s_resp (jo_or j)) i m q r r' e t /\
  forall x, x < len (RH.resp_head r) + t -> jsays j (Consumed answering (b + x)).
Proof. intros. pose proof (BodyCause.body_consumed cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) i m) as H_. old_by H_. Qed.
Theorem start_one h M l i k k' a z g fin a' z' g' fin' : History h M -> modelled l -> k <= M -> k' <= M -> jsays (h k) (Put l i a z g fin) -> jsays (h k') (Put l i a' z' g' fin') -> a' = a /\ fin' = fin.
Proof. intros. pose proof (BodyCause.start_one cd1 cd2 hostv Cl B (fun k0 => old_as cd1 cd2 hostv (h k0)) M l i k k' a z g fin a' z' g' fin') as H_. old_by H_. Qed.
Theorem spans_apart j l i m a z g fin a' z' g' fin' : Dom j -> modelled l -> i < m -> jsays j (Put l i a z g fin) -> jsays j (Put l m a' z' g' fin') -> z <= a'.
Proof. intros. pose proof (BodyCause.spans_apart cd1 cd2 hostv Cl B (old_as cd1 cd2 hostv j) l i m a z g fin a' z' g' fin') as H_. old_by H_. Qed.
Theorem request_fate h M n k : History h M -> k <= M -> n < len (D.s_lives (X.p_n (jo_px (h k)))) -> let N := fun i => X.p_n (jo_px (h i)) in
  (forall i, k <= i -> i <= M -> XL.one_of (XL.Completed (N i) n) (XL.Active (N i) n) (XL.Abandoned (N i) n)) /\
  (forall i i', k <= i -> i <= i' -> i' <= M -> (XL.Completed (N i) n -> XL.Completed (N i') n) /\ (XL.Abandoned (N i) n -> XL.Abandoned (N i') n)).
Proof. intros. pose proof (BodyCause.request_fate cd1 cd2 hostv Cl B (fun k0 => old_as cd1 cd2 hostv (h k0)) M n k) as H_. old_by H_. Qed.
End PAIR.
