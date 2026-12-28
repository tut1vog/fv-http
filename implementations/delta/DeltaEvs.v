(** * IV-XI, IV935 to IV938 (file DeltaEvs): lists of events as tables

    Facts on lists only.  IV-X gives the responses on a connection as a list
    of [ev] (number, final or not, place); [DeltaRows.table] asks for
    functions of a position.  [evs_table]: a list whose places follow each
    other, whose numbers count the final ones, and each event of which is a
    response text, is one side of a table.  [q_rows], [r_rows]: what the
    observation of IV-X lists for such a side is what [DeltaRows] lists.

    No program is here.  No axiom. *)

From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets RResp5 RField5.
From FvHttp Require SNTarget HFTargetUri HFNegotiate Ambiguity.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdKeeps HapRelay HapRespSrc HapRespObs HccView.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire HccWhose HccEarlyRun HccXSeen NgxOctets HccOctets HccXLook HapSpans NgxSpans.
From FvHttp Require Import XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView.
From FvHapBridge Require HeadStop.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst.
From FvHttp Require Import RHop4 Response XTwo.
From FvHttp Require Sender HFExact.
From IVLife Require Import HccTwoSafe.
From FvHttp Require Import RRole HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops XTwoEx UHfx UHfx2.
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial DeltaObs DeltaPict.
From IVDelta Require Import DeltaRows DeltaSem.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition ev0 : ev := Ev 0 false (0, 0).
Section Side.
Variable L : list ev.
Definition e_no (k : nat) : nat := ev_no (nth k L ev0).
Definition e_fin (k : nat) : bool := ev_fin (nth k L ev0).
Definition e_at (k : nat) : nat * nat := ev_at (nth k L ev0).
Lemma e_is k x : nth_error L k = Some x -> e_no k = ev_no x /\ e_fin k = ev_fin x /\ e_at k = ev_at x.
Proof. intros E. unfold e_no, e_fin, e_at. rewrite (nth_error_nth _ _ ev0 E). auto. Qed.
Lemma map_all {T : Type} (f : ev -> T) : map (fun k => f (nth k L ev0)) (seq 0 (length L)) = map f L.
Proof. rewrite <- (map_map (fun k => nth k L ev0) f). f_equal. apply map_nth_all. Qed.
Lemma nfin_is k : k <= length L -> nfin e_fin (seq 0 k) = length (finals (firstn k L)).
Proof.
  induction k as [|k IH]; intros Le; [reflexivity|]. destruct (nth_some L k ltac:(lia)) as (x & E). rewrite seq_S, (firstn_at _ _ _ E), finals_app, length_app. unfold nfin in *. rewrite filter_app, length_app, IH by lia. f_equal.
  cbn [plus]. unfold finals. cbn [filter]. rewrite (proj1 (proj2 (e_is k x E))). destruct (ev_fin x); reflexivity.
Qed.
End Side.

Lemma counted_low L N : Counted L -> (forall x, In x L -> ev_no x < N) -> length (finals L) <= N.
Proof.
  induction L as [|x L IH] using rev_ind; intros C Lo; [cbn; lia|]. assert (C' : Counted L) by (intros m y E; pose proof (C m y ltac:(rewrite nth_error_app1 by exact (nth_lt _ _ _ E); exact E)) as Q; rewrite firstn_app in Q; replace (m - length L) with 0 in Q by (pose proof (nth_lt _ _ _ E); lia); rewrite app_nil_r in Q; exact Q).
  rewrite finals_app, length_app. unfold finals at 2. cbn [filter]. specialize (IH C' (fun y I => Lo y (in_or_app _ _ _ (or_introl I)))). destruct (ev_fin x); cbn [length]; [|lia].
  pose proof (C (length L) x ltac:(rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity)) as Q. rewrite firstn_app, Nat.sub_diag, firstn_all in Q. cbn [firstn] in Q. rewrite app_nil_r in Q. pose proof (Lo x ltac:(apply in_or_app; right; left; reflexivity)). lia.
Qed.
Lemma counted_all L N : Counted L -> (forall x, In x L -> ev_no x < N) -> (forall k, k < N -> exists x, In x L /\ ev_fin x = true /\ ev_no x = k) -> length (finals L) = N.
Proof.
  intros C Lo Al. apply Nat.le_antisymm; [exact (counted_low L N C Lo)|]. destruct N as [|N]; [lia|]. destruct (Al N ltac:(lia)) as (x & I & F & K). apply In_nth_error in I as (m & E). pose proof (C m x E) as Q.
  rewrite <- (firstn_skipn (S m) L), finals_app, length_app, (firstn_at _ _ _ E), finals_app, length_app. unfold finals at 2. cbn [filter]. rewrite F. cbn [length]. lia.
Qed.
Lemma counted_once L i j x y : Counted L -> nth_error L i = Some x -> nth_error L j = Some y -> ev_fin x = true -> ev_fin y = true -> ev_no x = ev_no y -> i = j.
Proof.
  intros C.
  assert (H : forall i j x y, nth_error L i = Some x -> nth_error L j = Some y -> ev_fin x = true -> i < j -> ev_no x < ev_no y).
  { clear i j x y. intros i j x y X Y Fx Lt. rewrite (C _ _ X), (C _ _ Y). replace (firstn i L) with (firstn i (firstn j L)) by (rewrite firstn_firstn; f_equal; lia). rewrite <- (firstn_skipn (S i) (firstn j L)) at 2.
    assert (X' : nth_error (firstn j L) i = Some x) by (rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lt); exact X). rewrite (firstn_at _ _ _ X'), !finals_app, !length_app. unfold finals at 3. cbn [filter]. rewrite Fx. cbn [length]. lia. }
  intros X Y Fx Fy Q. destruct (Nat.lt_trichotomy i j) as [Lt|[Eq|Lt]]; [pose proof (H _ _ _ _ X Y Fx Lt); lia|exact Eq|pose proof (H _ _ _ _ Y X Fy Lt); lia].
Qed.
Lemma run_chain l : forall a z, HapRelay.Run a l z -> Chain a l.
Proof. induction l as [|[p q] l IH]; intros a z R; [exact Logic.I|]. destruct R as (-> & Lt & R). cbn. split; [reflexivity|]. split; [lia|exact (IH _ _ R)]. Qed.

Theorem evs_table L N z (kp : nat -> bool) (it : nat -> item) (me : nat -> bytes) : HapRelay.Run 0 (map ev_at L) z -> Counted L -> (forall x, In x L -> ev_no x < N) -> (forall k, k < N -> exists x, In x L /\ ev_fin x = true /\ ev_no x = k) ->
  (forall k x, nth_error L k = Some x -> seen_as (ev_fin x) (kp k) (me (ev_no x)) (it k) /\ (kp k = false -> S k = length L) /\ length (snd (it k)) = snd (ev_at x) - fst (ev_at x)) ->
  evs_ok N (length L) (e_no L) (e_fin L) kp (e_at L) it me.
Proof.
  intros R C Lo Al It. pose proof (counted_all L N C Lo Al) as Fn.
  assert (At : forall k, k < length L -> exists x, nth_error L k = Some x /\ e_no L k = ev_no x /\ e_fin L k = ev_fin x /\ e_at L k = ev_at x) by (intros k Lk; destruct (nth_some L k Lk) as (x & E); exists x; split; [exact E|exact (e_is L k x E)]).
  split.
  - intros k Lk. destruct (At k Lk) as (x & E & -> & _). rewrite nfin_is by lia. exact (C k x E).
  - rewrite nfin_is, firstn_all by lia. exact Fn.
  - intros k Lk. destruct (At k Lk) as (x & E & -> & _). exact (Lo x (nth_error_In _ _ E)).
  - intros k Lk. destruct (At k Lk) as (x & E & -> & -> & _). exact (proj1 (It k x E)).
  - intros k Lk Ls. destruct (At k Lk) as (x & E & Q & _). rewrite Q in Ls. destruct (kp k) eqn:Kp; [reflexivity|]. exfalso. destruct (It k x E) as ((_ & _ & Sn) & La & _). rewrite Kp in Sn. specialize (La Kp). destruct (ev_fin x) eqn:Fx; [|destruct Sn as (_ & _ & Sn); discriminate Sn].
    pose proof (C k x E) as Cx. rewrite <- (firstn_all L), <- La, (firstn_at _ _ _ E), finals_app, length_app in Fn. unfold finals at 2 in Fn. cbn [filter] in Fn. rewrite Fx in Fn. cbn [length] in Fn. lia.
  - unfold e_at. rewrite (map_all L ev_at). exact (run_chain _ _ _ R).
  - intros k Lk. destruct (At k Lk) as (x & E & _ & _ & ->). symmetry. exact (proj2 (proj2 (It k x E))).
Qed.

(** ** The rows of an observation *)
Lemma indexed_map {T U : Type} (f : T -> U) l : indexed (map f l) = map (fun p => (fst p, f (snd p))) (indexed l).
Proof. unfold indexed. rewrite length_map. generalize 0. induction l as [|x l IH]; intros o; [reflexivity|]. cbn. f_equal. apply IH. Qed.
Lemma indexed_seq n : indexed (seq 0 n) = map (fun k => (k, k)) (seq 0 n).
Proof. unfold indexed. rewrite length_seq. generalize 0. induction n as [|n IH]; intros o; [reflexivity|]. cbn. f_equal. apply IH. Qed.
Lemma indexed_nths {T : Type} (d : T) l : indexed l = map (fun k => (k, nth k l d)) (seq 0 (length l)).
Proof. rewrite <- (map_nth_all d l) at 1. rewrite indexed_map, indexed_seq, map_map. reflexivity. Qed.
Lemma r_rows (L : list ev) (f : nat -> hv) (it : nat -> item) (me : nat -> bytes) (vr : option bytes -> response -> hv) : (forall k x, nth_error L k = Some x -> f k = vr (Some (me (ev_no x))) (fst (it k))) ->
  map (fun x => (ev_at (snd x), Some (ev_no (snd x)), f (fst x))) (indexed L) = tr vr (length L) (e_no L) (e_at L) it me.
Proof.
  intros H. rewrite (indexed_nths ev0 L), map_map. unfold tr. apply map_ext_in. intros k I. apply in_seq in I. cbn [fst snd]. destruct (nth_some L k ltac:(lia)) as (x & E). rewrite (H k x E). destruct (e_is L k x E) as (-> & _). unfold e_at. rewrite (nth_error_nth _ _ ev0 E). reflexivity.
Qed.
(** The places of the first [n] texts. *)
Lemma texts_place (ts : list bytes) (u : nat -> bytes) n : (forall k, k < n -> nth_error ts k = Some (u k)) -> forall k, k <= n -> length (concat (map u (seq 0 k))) = xlen k ts.
Proof.
  intros H. induction k as [|k IH]; intros L; [reflexivity|]. rewrite seq_S, map_app, concat_app, length_app, IH by lia. cbn [plus map concat]. rewrite app_nil_r, (xlen_next _ _ _ (H k ltac:(lia))). reflexivity.
Qed.
Lemma q_rows cx n (ts : list bytes) (u : nat -> bytes) (q : nat -> request) (f : nat -> RField5.qview) : (forall k, k < n -> nth_error ts k = Some (u k) /\ f k = qv_of cx (place ts k) (q k)) ->
  map (fun k => (place ts k, Some k, HQ (f k))) (seq 0 n) = tq n (vqD cx) q u.
Proof.
  intros H. unfold tq. apply map_ext_in. intros k I. apply in_seq in I. destruct (H k ltac:(lia)) as (E & ->). pose proof (texts_place ts u n (fun k L => proj1 (H k L))) as P. rewrite !P by lia. unfold place at 1. f_equal. symmetry. apply vq_at. unfold place. cbn [fst snd]. rewrite (xlen_next _ _ _ E). lia.
Qed.
Lemma list_is {T : Type} (g : nat -> T) l n : length l = n -> (forall k, k < n -> nth_error l k = Some (g k)) -> l = map g (seq 0 n).
Proof.
  revert g n. induction l as [|x l IH]; intros g [|n] L H; try discriminate L; [reflexivity|]. injection L as L. cbn [seq map]. pose proof (H 0 ltac:(lia)) as H0. cbn in H0. injection H0 as ->. f_equal. rewrite <- seq_shift, map_map. apply IH; [exact L|]. intros k Lk. exact (H (S k) ltac:(lia)).
Qed.
Lemma ended_all (g : nat -> st) n : (forall k, k < n -> g k = XOne.Ended) -> map (fun k => (k, g k)) (seq 0 n) = all_ended n.
Proof. intros H. unfold all_ended. apply map_ext_in. intros k I. apply in_seq in I. rewrite H by lia. reflexivity. Qed.
