(** * IV1393-IV1395 (file RefuseInstance): where both nginx may refuse, each
      octet with its real sources is in one response of the origin

    [SameHead] and [SameInstance] are of executions in which the proxy refuses
    nothing.  [SameHead.wrote_row] is of one step of [NgxProxy], so it serves
    here as it is; what is new is the way along the execution ([Lies_b]),
    across the refusal of the proxy and what comes behind it: there the rows
    that were read stay as they are ([Kept_rows]).

    - [row_of] (IV1393): for each octet with a real source, made at any
      moment, there is the row [m] that is on record for its response; the
      source lies in it, and the octet was read by the head of that row;
    - [one_instance] (IV1394): for two octets of one response, whether of its
      head or its body, and whenever they were made, row and head are the
      same;
    - [row_at_origin] (IV1395): that row is response [m] of the origin: the
      source lies in its text, and an octet that was copied is the octet that
      the origin has at that place.  Where the origin refused the request,
      this is its error page: so the page as it was passed on is, octet by
      octet, from that page and from no other response (IV-F610).

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRLinkReal TRHop TRDesync QARead QABound HFXInst HFXOctets.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole ConnSide PledgeSame OneConn OverConn OverText OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld RefuseRun RefuseConn RefuseTurn RefuseFirm RefuseSeen ConnDrawn PartLink RefuseNgx TakenFrom.
From IVPair Require PartWhole.
From DMNgxProxy Require NgxProxyChunk.
From IVPair Require Import SameHead RefuseTaken.
Module X := DMNgxProxy.NgxProxy.
Module W := DMNgxProxy.NgxProxyWide.
Module NR := DMNginx.NgxRefuse.
Module XO := DMNgxProxy.NgxProxyOctets.
Module V := FvHttp.TRPart1.
Module Hp := FvHttp.TRHop.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation to_client := (Line Down ToClient).


Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Local Abbreviation Pstep := (X.pstep cd1 (zs hostv)).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Holds := XO.Holds.
Local Abbreviation octz := D.octz.
Definition Lies_b (p : X.pst) (j u m : nat) (v : X.uconn) (r : X.rd) (hd : X.uhead) : Prop :=
  In (j, Some (u, m)) (X.p_src p) /\ nth_error (X.p_cs p) u = Some v /\ nth_error (X.u_rd v) m = Some r /\ Head_of v r hd.
Lemma lies_same p j u m v r hd u' m' v' r' hd' : NoDup (map fst (X.p_src p)) -> Lies_b p j u m v r hd -> Lies_b p j u' m' v' r' hd' -> u = u' /\ m = m' /\ v = v' /\ r = r' /\ hd = hd'.
Proof.
  intros Nd (I & V & Er & Hd) (I' & V' & Er' & Hd'). pose proof (XL.fst_unique _ _ _ _ Nd I I') as Q. injection Q as <- <-. rewrite V in V'. injection V' as <-. rewrite Er in Er'. injection Er' as <-. unfold Head_of in *. rewrite Hd in Hd'. injection Hd' as <-. auto.
Qed.
Lemma lies_pstep p p' j u m v r hd : Prun p -> Pstep p p' -> Lies_b p j u m v r hd -> exists v' r', Lies_b p' j u m v' r' hd /\ (forall a, Holds v r a -> Holds v' r' a) /\ X.r_beg r' = X.r_beg r /\ exists x, X.u_got v' = X.u_got v ++ x.
Proof.
  intros R S (I & V & Er & Hd). destruct (XO.step_moved0 _ _ _ _ (NgxProxyLife.px_runs _ _ _ R) S _ _ V) as (v' & V' & Mv). pose proof (XO.px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ R) _ _ V) as Rw.
  assert (Lb : X.r_beg r <= len (X.u_got v)) by (pose proof (XO.ro_beg _ Rw _ _ Er); pose proof (XO.px_reach _ _ _ (NgxProxyChunk.old_is_body _ _ _ R) _ _ V); lia).
  destruct (row_moved _ _ _ _ _ Mv Lb Er Rw) as (r' & Er' & Be & Ho & (x & Gx)). exists v', r'. split; [|split; [exact Ho|split; [exact Be|exists x; exact Gx]]].
  split; [|split; [exact V'|split; [exact Er'|exact (head_grow _ _ _ _ _ _ Lb Gx Be Hd)]]]. destruct (NgxProxyFacts.pstep_onward _ _ _ _ S) as (_ & _ & (z & ->)). apply in_or_app. left. exact I.
Qed.
Lemma lies_rests p p' j u m v r hd : W.Rests (X.p_cs p) (X.p_cs p') -> (exists x, X.p_src p' = X.p_src p ++ x) -> Lies_b p j u m v r hd -> exists v' r', Lies_b p' j u m v' r' hd /\ (forall a, Holds v r a -> Holds v' r' a) /\ X.r_beg r' = X.r_beg r /\ exists x, X.u_got v' = X.u_got v ++ x.
Proof.
  intros (_ & Rs) (x & Sr) (I & V & Er & Hd). destruct (Rs _ _ V) as (v' & V' & _ & _ & Gv & Uv & Rv & _). exists v', r. split; [|split; [|split; [reflexivity|exists []; rewrite Gv; symmetry; apply app_nil_r]]].
  - split; [rewrite Sr; apply in_or_app; left; exact I|]. split; [exact V'|]. split; [rewrite Rv; exact Er|]. unfold Head_of in *. rewrite Gv. exact Hd.
  - intros a Ha. unfold XO.Holds, XO.rd_to in *. rewrite Uv. exact Ha.
Qed.

Section HISTORY.
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M).
Local Abbreviation px_ k := (jo_px (WidePassed.hj cd1 cd2 hostv h k)).
Local Abbreviation nx k := (X.p_n (px_ k)).
Local Abbreviation nine := (wide_no_nine c cd1 cd2 hostv Ct1 h M H).
Lemma b_step k : k < M -> px_ (S k) = px_ k \/ (Prun (px_ k) /\ Pstep (px_ k) (px_ (S k))) \/
  (W.Rests (X.p_cs (px_ k)) (X.p_cs (px_ (S k))) /\ (exists x, X.p_src (px_ (S k)) = X.p_src (px_ k) ++ x) /\ exists x, D.s_resp (nx (S k)) = D.s_resp (nx k) ++ x).
Proof.
  intros K. destruct (px_step c cd1 cd2 hostv h M H k K) as [E|St]; [left; exact E|right]. destruct (either c cd1 cd2 hostv Ct1 h M H k ltac:(lia)) as [R|(k0 & _ & _ & _ & Rf & _)].
  - destruct (refuse_or cd1 hostv _ _ R (nine k ltac:(lia) R) St) as [P|Af]; [left; auto|right]. split; [exact (tw_conns _ _ (af_twin _ _ _ _ Af))|]. split; [eexists; exact (af_src _ _ _ _ Af)|]. destruct (af_page _ _ _ _ Af) as (e & Er & _). eexists. exact Er.
  - right. destruct (W.refusal_stays _ _ _ _ St Rf) as (_ & Sr & Fr & Cs). split; [destruct Cs as [->|(k1 & u & E & ->)]; [apply W.rests_refl|exact (W.rests_set _ _ _ E)]|]. split; [exists []; rewrite app_nil_r; exact Sr|exists []; rewrite app_nil_r; exact (NR.fr_resp _ _ Fr)].
Qed.
Lemma in_resp_app n n' x j a : D.s_resp n' = D.s_resp n ++ x -> In_resp n j a -> In_resp n' j a.
Proof. unfold In_resp. intros -> (L & B). rewrite length_app, !upto_more by lia. split; [lia|exact B]. Qed.
Lemma lies_later_b k j a u m v r hd : k <= M -> Lies_b (px_ k) j u m v r hd -> In_resp (nx k) j a -> forall k', k <= k' -> k' <= M ->
  exists v' r', Lies_b (px_ k') j u m v' r' hd /\ In_resp (nx k') j a /\ (forall q, Holds v r q -> Holds v' r' q) /\ X.r_beg r' = X.r_beg r /\ exists x, X.u_got v' = X.u_got v ++ x.
Proof.
  intros K Li Ir. induction 1 as [|k' L IH]; intros K'; [exists v, r; split; [exact Li|]; split; [exact Ir|]; split; [auto|]; split; [reflexivity|]; exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (v1 & r1 & Li1 & Ir1 & Ho1 & Be1 & (x1 & G1)).
  assert (Q : In_resp (nx (S k')) j a /\ exists v' r', Lies_b (px_ (S k')) j u m v' r' hd /\ (forall q, Holds v1 r1 q -> Holds v' r' q) /\ X.r_beg r' = X.r_beg r1 /\ exists x, X.u_got v' = X.u_got v1 ++ x).
  { destruct (b_step k' ltac:(lia)) as [E|[(R & Sp)|(Rs & Sr & (x & Er))]].
    - rewrite E. split; [exact Ir1|]. exists v1, r1. split; [exact Li1|]. split; [auto|]. split; [reflexivity|]. exists []. symmetry. apply app_nil_r.
    - split; [exact (in_resp_step _ _ _ _ _ _ Sp Ir1)|]. exact (lies_pstep _ _ _ _ _ _ _ _ R Sp Li1).
    - split; [exact (in_resp_app _ _ _ _ _ Er Ir1)|]. exact (lies_rests _ _ _ _ _ _ _ _ Rs Sr Li1). }
  destruct Q as (Ir2 & v2 & r2 & Li2 & Ho2 & Be2 & (x2 & G2)). exists v2, r2. split; [exact Li2|]. split; [exact Ir2|]. split; [auto|]. split; [congruence|]. exists (x1 ++ x2). rewrite G2, G1. symmetry. apply app_assoc.
Qed.
Definition Read_by_b (k u : nat) (v : X.uconn) (r : X.rd) (hd : X.uhead) (b : nat) : Prop := match k with 0 => False | S k' => By_head (px_ k') u v r hd b end.
(** A step that takes something is one of [NgxProxy] before any refusal. *)
Lemma taking k u b t i y f q : k < M -> wide_wrote cd1 hostv (px_ k) (px_ (S k)) u b t -> nth_error t i = Some (y, f) -> In q (srcs f) -> Prun (px_ k) /\ Pstep (px_ k) (px_ (S k)) /\ wrote cd1 (px_ k) (px_ (S k)) u b t.
Proof.
  intros K Wr E I. pose proof (wide_text _ _ _ _ _ _ _ Wr) as Tx. pose proof (wide_in _ _ _ _ _ _ _ _ _ _ _ Wr E I) as Dr. destruct (either c cd1 cd2 hostv Ct1 h M H k ltac:(lia)) as [R|(k0 & _ & _ & _ & Rf & _)].
  - split; [exact R|]. inversion Wr as [p0 p0' k1 b1 t1 St Wo|n n' cs sr e Ls Er E1 E2|n cs sr a b0 E1 E2]; subst; [auto| |destruct i; discriminate E]. exfalso. rewrite (own_at _ _ _ _ E) in I. destruct I.
  - exfalso. destruct (px_step c cd1 cd2 hostv h M H k K) as [Q|St]; [rewrite drawn_same in Dr by (rewrite Q; reflexivity); exact Dr|]. destruct (W.refusal_stays _ _ _ _ St Rf) as (_ & _ & Fr & _). rewrite (NR.fr_resp _ _ Fr) in Tx.
    apply (f_equal (@length _)) in Tx. rewrite length_app in Tx. unfold plain in Tx. rewrite length_map in Tx. assert (i < len t) by (apply nth_error_Some; congruence). lia.
Qed.
Lemma srcs_apart : NoDup (map fst (X.p_src (px_ M))).
Proof.
  destruct (either c cd1 cd2 hostv Ct1 h M H M (le_n _)) as [R|(k0 & _ & R & Af & _ & _ & Es & _)]; [exact (XL.so_nd _ _ _ (proj1 (XL.px_src _ _ _ R)))|]. pose proof (proj1 (XL.px_src _ _ _ R)) as Sr. rewrite Es, (af_src _ _ _ _ Af), map_app. cbn [map fst].
  apply NoDup_app; [exact (XL.so_nd _ _ _ Sr)|constructor; [intros []|constructor]|]. intros x I [<-|[]]. apply in_map_iff in I as ((i & [(u & m)|]) & Q & I); cbn in Q; subst i.
  - destruct (XL.so_of _ _ _ Sr _ _ _ I) as (e & _ & (E & _) & _). assert (Lt : len (D.s_resp (nx k0)) < len (D.s_resp (nx k0))) by (apply nth_error_Some; rewrite E; discriminate). lia.
  - destruct (XL.so_own _ _ _ Sr _ I) as (e & (E & _) & _). assert (Lt : len (D.s_resp (nx k0)) < len (D.s_resp (nx k0))) by (apply nth_error_Some; rewrite E; discriminate). lia.
Qed.
(** IV1393 *)
Theorem row_of k p u b y f q : k <= M -> Account_b cd1 cd2 hostv h k p u b y f -> In q (srcs f) ->
  exists j m v r hd, Lies_b (px_ M) j u m v r hd /\ In_resp (nx M) j p /\ Holds v r (b + q) /\ Read_by_b k u v r hd b /\ (forall q', f = Copy q' -> exists z, nth_error (X.u_got v) (b + q') = Some z /\ zo z = y).
Proof.
  destruct k as [|k]; [intros _ []|]. intros K (t & i & Wr & -> & E) I. destruct (taking k _ _ _ _ _ _ _ K Wr E I) as (R & Sp & Wo).
  destruct (wrote_row _ _ _ _ _ _ _ _ _ _ _ R Sp Wo E I) as (j & m & v & r & hd & Is & Ir & Ev & Er & Ho & Hd & Bh).
  destruct (lies_later_b (S k) j _ u m v r hd K (conj Is (conj Ev (conj Er Hd))) Ir M K (le_n _)) as (v' & r' & Li & Ir' & Ho' & Be & (x & Gx)). exists j, m, v', r', hd. split; [exact Li|]. split; [exact Ir'|]. split; [auto|]. pose proof (X.PRS _ _ _ _ R Sp) as R'. split.
  - cbn [Read_by_b]. destruct Bh as [->|(tx0 & f0 & c0 & cl0 & Et & Ph & Fb)]; [left; symmetry; exact Be|right]. exists tx0, f0, c0, cl0. split; [exact Et|]. split; [exact Ph|]. refine (framed_grow _ _ _ _ _ _ _ _ _ _ _ Hd Gx Be Fb).
    pose proof (XO.ro_beg _ (XO.px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ R') _ _ Ev) _ _ Er). pose proof (XO.px_reach _ _ _ (NgxProxyChunk.old_is_body _ _ _ R') _ _ Ev). lia.
  - intros q' ->. destruct (wrote_copy _ _ _ _ _ _ _ _ _ Wo E) as (v0 & z & V0 & Z & Y). exists z. split; [|exact Y]. rewrite Gx. destruct (NgxProxyFacts.pstep_onward _ _ _ _ Sp) as (_ & Co & _). destruct (Co _ _ V0) as (v1 & V1 & On). rewrite Ev in V1. injection V1 as <-. destruct (XF.uo_got _ _ On) as (x1 & ->).
    rewrite <- app_assoc, nth_error_app1; [exact Z|]. apply nth_error_Some. congruence.
Qed.
(** IV1394 *)
Theorem one_instance j k1 p1 u1 b1 y1 f1 q1 k2 p2 u2 b2 y2 f2 q2 : In_resp (nx M) j p1 -> In_resp (nx M) j p2 ->
  k1 <= M -> Account_b cd1 cd2 hostv h k1 p1 u1 b1 y1 f1 -> In q1 (srcs f1) -> k2 <= M -> Account_b cd1 cd2 hostv h k2 p2 u2 b2 y2 f2 -> In q2 (srcs f2) ->
  u1 = u2 /\ exists m v r hd, Lies_b (px_ M) j u1 m v r hd /\ Holds v r (b1 + q1) /\ Holds v r (b2 + q2) /\ Read_by_b k1 u1 v r hd b1 /\ Read_by_b k2 u1 v r hd b2.
Proof.
  intros J1 J2 K1 A1 I1 K2 A2 I2. destruct (row_of _ _ _ _ _ _ _ K1 A1 I1) as (j1 & m1 & v1 & r1 & hd1 & L1 & R1 & H1 & B1 & _). destruct (row_of _ _ _ _ _ _ _ K2 A2 I2) as (j2 & m2 & v2 & r2 & hd2 & L2 & R2 & H2 & B2 & _).
  assert (j1 = j) as -> by exact (in_resp_one _ _ _ _ R1 J1). assert (j2 = j) as -> by exact (in_resp_one _ _ _ _ R2 J2). destruct (lies_same _ _ _ _ _ _ _ _ _ _ _ _ srcs_apart L1 L2) as (<- & <- & <- & <- & <-).
  split; [reflexivity|]. exists m1, v1, r1, hd1. auto.
Qed.

Hypothesis Do : BDom cd1 cd2 hostv (h M).
Local Abbreviation ox k := (jo_or (WidePassed.hj cd1 cd2 hostv h k)).
Local Abbreviation Al := (Both_all c cd1 cd2 hostv h M).
(** What the proxy has of the first connection is a front part of what the
    origin gave there; of the others it has nothing. *)
Lemma got_front : (forall v, nth_error (X.p_cs (px_ M)) 0 = Some v -> exists z, octz (texts (D.s_resp (ox M))) = X.u_got v ++ z) /\ forall u v, nth_error (X.p_cs (px_ M)) (S u) = Some v -> X.u_got v = [].
Proof.
  destruct (beside_dom cd1 cd2 hostv [] _ M (hj_hist c cd1 cd2 hostv h M H) (wide_no_nine c cd1 cd2 hostv Ct1 h M H) Do) as (h1 & M1 & at_ & T & D1).
  pose proof (dom1 cd1 cd2 hostv h M h1 M1 at_ T D1 M (le_n _)) as Dk. pose proof (be cd1 cd2 hostv [] _ M h1 M1 at_ T M (le_n _)) as Be. pose proof (bs_or _ _ _ _ _ Be) as Eo.
  assert (Rs : W.Rests (X.p_cs (jo_px (h1 (at_ M)))) (X.p_cs (px_ M))) by (destruct (bs_px _ _ _ _ _ Be) as [(-> & _)|Af]; [apply W.rests_refl|exact (tw_conns _ _ (af_twin _ _ _ _ Af))]).
  pose proof (rd_fed _ _ _ _ _ _ Dk) as Fd. destruct Rs as (Ln & Rs). split.
  - intros v Ev. unfold Fed in Fd. destruct (X.p_cs (jo_px (h1 (at_ M)))) as [|w cs]; [cbn in Ln; destruct (X.p_cs (px_ M)); [discriminate Ev|discriminate Ln]|]. destruct Fd as ((z & Ez) & _). destruct (Rs 0 w eq_refl) as (v' & Ev' & _ & _ & Gv & _). rewrite Ev in Ev'. injection Ev' as <-. exists z. rewrite Gv, <- Eo. exact Ez.
  - intros u v Ev. exact (later_none cd1 cd2 hostv h M h1 M1 at_ T D1 M u v (le_n _) Ev).
Qed.
(** IV1395 *)
Theorem row_at_origin k p u b y f q : k <= M -> Account_b cd1 cd2 hostv h k p u b y f -> In q (srcs f) ->
  u = 0 /\ exists j m eo, In (j, Some (0, m)) (X.p_src (px_ M)) /\ In_resp (nx M) j p /\ nth_error (D.s_resp (ox M)) m = Some eo /\ upto (D.s_resp (ox M)) m <= b + q < upto (D.s_resp (ox M)) (S m) /\
    (forall q', f = Copy q' -> nth_error (texts (D.s_resp (ox M))) (b + q') = Some y).
Proof.
  intros K Ac I. destruct (row_of _ _ _ _ _ _ _ K Ac I) as (j & m & v & r & hd & (Is & Ev & Er & _) & Ir & Ho & _ & Cp). destruct got_front as (G0 & G1).
  assert (Lg : b + q < len (X.u_got v)).
  { destruct k as [|k]; [destruct Ac|]. destruct Ac as (t & i & Wr & _ & E). destruct (taking k _ _ _ _ _ _ _ K Wr E I) as (R & Sp & Wo). destruct (wrote_came _ _ _ _ _ _ _ _ _ _ _ R Sp Wo E I) as (v0 & V0 & L0).
    assert (Gr : forall k', k <= k' -> k' <= M -> exists w, nth_error (X.p_cs (px_ k')) u = Some w /\ len (X.u_got v0) <= len (X.u_got w)).
    { induction 1 as [|k' L IH]; intros K'; [eauto|]. destruct (IH ltac:(lia)) as (w & Ew & Lw). destruct (b_step k' ltac:(lia)) as [Q|[(_ & St)|((_ & Rs) & _)]].
      - rewrite Q. eauto.
      - destruct (NgxProxyFacts.pstep_onward _ _ _ _ St) as (_ & Co & _). destruct (Co _ _ Ew) as (w' & Ew' & On). destruct (XF.uo_got _ _ On) as (x1 & Gx). exists w'. split; [exact Ew'|]. rewrite Gx, length_app. lia.
      - destruct (Rs _ _ Ew) as (w' & Ew' & _ & _ & Gw & _). exists w'. split; [exact Ew'|]. rewrite Gw. exact Lw. }
    destruct (Gr M ltac:(lia) (le_n _)) as (w & Ew & Lw). rewrite Ev in Ew. injection Ew as <-. lia. }
  assert (u = 0) as -> by (destruct u as [|u]; [reflexivity|rewrite (G1 u v Ev) in Lg; cbn in Lg; lia]). split; [reflexivity|].
  assert (Gt : Al M (Got (Line (Up 0) ToClient) m (X.r_beg r) (XO.rd_to v r) (match X.r_end r with Some _ => Complete | None => if X.u_open v then SoFar else GivenUp end) (X.r_fin r))).
  { apply (lift_f c cd1 cd2 hostv h M H). split; [apply le_n|]. unfold wsays. cbn [says got]. unfold on_conn, rd_at. rewrite Ev, Er. cbn [option_map]. unfold XO.rd_to. destruct (X.r_end r); reflexivity. }
  destruct (li_got _ (both_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do) _ _ _ _ _ _ _ Gt) as [(X0 & _)|(z' & g' & Pu & Lz & _)]; [discriminate X0|]. apply (resp_is c cd1 cd2 hostv h M H _ _ _ _ _ _ _ (or_intror eq_refl)) in Pu as (_ & Pu). cbn [RefuseTurn.srv] in Pu. unfold resp_at in Pu.
  destruct (nth_error (D.s_resp (ox M)) m) as [eo|] eqn:Eo; [|discriminate Pu]. injection Pu as Ba Bz _ _. exists j, m, eo. split; [exact Is|]. split; [exact Ir|]. split; [exact Eo|]. split; [unfold XO.Holds in Ho; lia|].
  intros q' Eq. destruct (Cp _ Eq) as (z & Z & Yz). destruct (G0 v Ev) as (x & Ez). assert (Q : nth_error (octz (texts (D.s_resp (ox M)))) (b + q') = Some z) by (rewrite Ez, nth_error_app1; [exact Z|apply nth_error_Some; congruence]).
  unfold D.octz in Q. rewrite nth_error_map in Q. destruct (nth_error (texts (D.s_resp (ox M))) (b + q')) as [w|]; [|discriminate Q]. injection Q as <-. f_equal. rewrite <- Yz. destruct w; reflexivity.
Qed.
End HISTORY.
End FRONT.
