(** * IV1341, IV1342 (file SameInstance): one response of the client, one
      response upstream, along a whole execution

    [SameHead] speaks of one step of the proxy.  Here the steps lie apart:
    the head can have been passed on long before the last octets of the body
    came, and an octet can be written long after it was made.

    - [Lies]: at the moment [M], the octets of response [j] of the client
      that were taken from upstream come from the row [m] of connection [u],
      which begins at [r_beg r] with the head [hd];
    - [account_row] (IV1341): for each octet with a source, made at any
      moment [k], there is such a row, the source lies in it, and the octet
      was read by the head of that row;
    - [same_instance] (IV1342): for two octets of one response, whether of
      its head or its body, and whenever they were made, row and head are the
      same.

    So the head that says how the body ends and the octets of the body are
    never of two responses, also where both would be for one request.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined ConnRun ConnDrawn WholeConn LinkRun WholeLinks TakenFrom TakenLink SameHead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation to_client := (Line Down ToClient).

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation px w := (jo_px (w_j (w : whole))).
Local Abbreviation Pstep := (X.pstep cd1 (zs hostv)).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Holds := NgxProxyOctets.Holds.

(** Response [j] of the client is from row [m] on [u], which is [r] of [v]
    and begins with [hd]. *)
Definition Lies (p : X.pst) (j u m : nat) (v : X.uconn) (r : X.rd) (hd : X.uhead) : Prop :=
  In (j, Some (u, m)) (X.p_src p) /\ nth_error (X.p_cs p) u = Some v /\ nth_error (X.u_rd v) m = Some r /\ Head_of v r hd.
Definition Read_by (h : nat -> whole) (k u : nat) (v : X.uconn) (r : X.rd) (hd : X.uhead) (b : nat) : Prop := match k with 0 => False | S k' => By_head (px (h k')) u v r hd b end.
Lemma lies_one p j u m v r hd u' m' v' r' hd' : Prun p -> Lies p j u m v r hd -> Lies p j u' m' v' r' hd' -> u = u' /\ m = m' /\ v = v' /\ r = r' /\ hd = hd'.
Proof.
  intros R (I & V & Er & Hd) (I' & V' & Er' & Hd'). pose proof (src_one _ _ _ _ _ _ R I I') as [= <- <-]. rewrite V in V'. injection V' as <-. rewrite Er in Er'. injection Er' as <-. unfold Head_of in *. rewrite Hd in Hd'. injection Hd' as <-. auto.
Qed.
Lemma lies_step p p' j u m v r hd : Prun p -> Pstep p p' -> Lies p j u m v r hd -> exists v' r', Lies p' j u m v' r' hd /\ (forall a, Holds v r a -> Holds v' r' a) /\ X.r_beg r' = X.r_beg r /\ exists x, X.u_got v' = X.u_got v ++ x.
Proof.
  intros R S (I & V & Er & Hd). destruct (NgxProxyOctets.step_moved0 _ _ _ _ (NgxProxyLife.px_runs _ _ _ R) S _ _ V) as (v' & V' & M). pose proof (NgxProxyOctets.px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ R) _ _ V) as Rw.
  assert (Lb : X.r_beg r <= len (X.u_got v)) by (pose proof (NgxProxyOctets.ro_beg _ Rw _ _ Er); pose proof (NgxProxyOctets.px_reach _ _ _ (NgxProxyChunk.old_is_body _ _ _ R) _ _ V); lia).
  destruct (row_moved _ _ _ _ _ M Lb Er Rw) as (r' & Er' & Be & Ho & (x & G)). exists v', r'. split; [|split; [exact Ho|split; [exact Be|exists x; exact G]]].
  split; [|split; [exact V'|split; [exact Er'|exact (head_grow _ _ _ _ _ _ Lb G Be Hd)]]]. destruct (NgxProxyFacts.pstep_onward _ _ _ _ S) as (_ & _ & (z & ->)). apply in_or_app. left. exact I.
Qed.

Section HISTORY.
Variables (h : nat -> whole) (M : nat).
Hypothesis H : whist c cd1 cd2 hostv h M.
Lemma run_at k : k <= M -> Prun (px (h k)).
Proof. intros K. exact (px_of _ _ _ _ _ _ (hist_run _ _ _ _ _ _ (wrun_joint c cd1 cd2 hostv h M H) k K)). Qed.
Lemma lies_later k j a u m v r hd : k <= M -> Lies (px (h k)) j u m v r hd -> In_resp (X.p_n (px (h k))) j a -> forall k', k <= k' -> k' <= M ->
  exists v' r', Lies (px (h k')) j u m v' r' hd /\ In_resp (X.p_n (px (h k'))) j a /\ (forall q, Holds v r q -> Holds v' r' q) /\ X.r_beg r' = X.r_beg r /\ exists x, X.u_got v' = X.u_got v ++ x.
Proof.
  intros K Li Ir. induction 1 as [|k' L IH]; intros K'; [exists v, r; repeat split; try apply Li; try apply Ir; try apply H0; exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (v1 & r1 & Li1 & Ir1 & Ho1 & Be1 & (x1 & G1)).
  destruct (step_px _ _ _ _ _ _ (hi_step _ _ _ _ H k' ltac:(lia))) as [E|(Sp & _)]; [rewrite E; exists v1, r1; eauto 9|].
  destruct (lies_step _ _ _ _ _ _ _ _ (run_at k' ltac:(lia)) Sp Li1) as (v2 & r2 & Li2 & Ho2 & Be2 & (x2 & G2)). exists v2, r2. split; [exact Li2|]. split; [exact (in_resp_step _ _ _ _ _ _ Sp Ir1)|]. split; [auto|]. split; [congruence|]. exists (x1 ++ x2). rewrite G2, G1. symmetry. apply app_assoc.
Qed.
Lemma in_resp_later k j a : In_resp (X.p_n (px (h k))) j a -> forall k', k <= k' -> k' <= M -> In_resp (X.p_n (px (h k'))) j a.
Proof.
  intros Ir. induction 1 as [|k' L IH]; intros K'; [exact Ir|]. destruct (step_px _ _ _ _ _ _ (hi_step _ _ _ _ H k' ltac:(lia))) as [E|(Sp & _)]; [rewrite E; apply IH; lia|]. exact (in_resp_step _ _ _ _ _ _ Sp (IH ltac:(lia))).
Qed.
(** IV1341 *)
Theorem account_row k p u b y f q : k <= M -> Account cd1 cd2 hostv h k p u b y f -> In q (srcs f) ->
  exists j m v r hd, Lies (px (h M)) j u m v r hd /\ In_resp (X.p_n (px (h M))) j p /\ Holds v r (b + q) /\ Read_by h k u v r hd b.
Proof.
  destruct k as [|k]; [intros _ []|]. intros K (t & i & W & -> & E) I. destruct (step_px _ _ _ _ _ _ (hi_step _ _ _ _ H k ltac:(lia))) as [Q|(Sp & _)].
  { exfalso. pose proof (wrote_in _ _ _ _ _ _ _ _ _ _ W E I) as D. rewrite drawn_same in D by (rewrite Q; reflexivity). exact D. }
  destruct (wrote_row _ _ _ _ _ _ _ _ _ _ _ (run_at k ltac:(lia)) Sp W E I) as (j & m & v & r & hd & Is & Ir & V & Er & Ho & Hd & Bh).
  destruct (lies_later (S k) j _ u m v r hd K (conj Is (conj V (conj Er Hd))) Ir M K (le_n _)) as (v' & r' & Li & Ir' & Ho' & Be & (x & G)). exists j, m, v', r', hd. split; [exact Li|]. split; [exact Ir'|]. split; [auto|].
  cbn [Read_by]. destruct Bh as [->|(tx0 & f0 & c0 & cl0 & Et & Ph & Fb)]; [left; symmetry; exact Be|right]. exists tx0, f0, c0, cl0. split; [exact Et|]. split; [exact Ph|]. refine (framed_grow _ _ _ _ _ _ _ _ _ _ _ Hd G Be Fb).
  pose proof (NgxProxyOctets.ro_beg _ (NgxProxyOctets.px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ (run_at (S k) K)) _ _ V) _ _ Er). pose proof (NgxProxyOctets.px_reach _ _ _ (NgxProxyChunk.old_is_body _ _ _ (run_at (S k) K)) _ _ V). lia.
Qed.
(** IV1342 *)
Theorem same_instance j k1 p1 u1 b1 y1 f1 q1 k2 p2 u2 b2 y2 f2 q2 : In_resp (X.p_n (px (h M))) j p1 -> In_resp (X.p_n (px (h M))) j p2 ->
  k1 <= M -> Account cd1 cd2 hostv h k1 p1 u1 b1 y1 f1 -> In q1 (srcs f1) -> k2 <= M -> Account cd1 cd2 hostv h k2 p2 u2 b2 y2 f2 -> In q2 (srcs f2) ->
  u1 = u2 /\ exists m v r hd, Lies (px (h M)) j u1 m v r hd /\ Holds v r (b1 + q1) /\ Holds v r (b2 + q2) /\ Read_by h k1 u1 v r hd b1 /\ Read_by h k2 u1 v r hd b2.
Proof.
  intros J1 J2 K1 A1 I1 K2 A2 I2. destruct (account_row _ _ _ _ _ _ _ K1 A1 I1) as (j1 & m1 & v1 & r1 & hd1 & L1 & R1 & H1 & B1). destruct (account_row _ _ _ _ _ _ _ K2 A2 I2) as (j2 & m2 & v2 & r2 & hd2 & L2 & R2 & H2 & B2).
  assert (j1 = j) as -> by exact (in_resp_one _ _ _ _ R1 J1). assert (j2 = j) as -> by exact (in_resp_one _ _ _ _ R2 J2). destruct (lies_one _ _ _ _ _ _ _ _ _ _ _ _ (run_at M (le_n _)) L1 L2) as (<- & <- & <- & <- & <-).
  split; [reflexivity|]. exists m1, v1, r1, hd1. auto.
Qed.
End HISTORY.
End WHOLE.
