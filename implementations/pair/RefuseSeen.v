(** * IV1375 (file RefuseSeen): the two connections of nginx + nginx with
      refusals, as [RefuseConn.conn_refused] asks for them

    - [asked_by]: the requests of a connection, in the view of who sends them:
      what the client made, or what the proxy sent upstream;
    - [near_seen] (IV1375): at any moment, either connection has just the facts
      that [PartConn.Seen_so] names, for the requests that its server took; or
      its server refused the next one, whose response is final, and then it has
      them for that one too, with the end of it held ([Held_for]).
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyOctets NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole ConnSide PledgeSame OneConn OverConn OverText OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld RefuseConn RefuseTurn RefuseFirm.
From IVPair Require PairInst PairCover PartNgx ClientTold WholeConn ClientTexts.
From DMNgxProxy Require NgxProxyWide.
From IVDelta Require Import DeltaSerial.
Module X := DMNgxProxy.NgxProxy.
Module XO := DMNgxProxy.NgxProxyOctets.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).


(** ** One look of the client *)
Section LOOK.
Variables (c : ccfg) (t : list xev) (k : cconn) (n : D.st).
Hypotheses (Rd : Reads t k n) (Ro : Rows n) (Tx : exists w, texts (D.s_resp n) = D.s_wire n ++ w) (Wt : exists done, c_sent k = done ++ c_wait k).
Lemma half_or : (exists a z g fin, Halfway c k a z g fin) \/ forall a z g fin, ~ Halfway c k a z g fin.
Proof.
  assert (Dn : c_in k = [] \/ c_in k <> []) by (destruct (c_in k); [left; reflexivity|right; discriminate]). destruct Dn as [Z|Ne]; [right; intros a z g fin (q & os & v & mi & st & rs & fs & x1 & _ & Ne & _); contradiction|].
  destruct (ClientTold.headed_dec (c_in k)) as [(minor & st & rs & fs & x1 & Hd)|Nd]; [|right; intros a z g fin (q & os & v & mi & st & rs & fs & x1 & _ & _ & _ & _ & _ & Hd & _); apply Nd; do 5 eexists; exact Hd].
  destruct (look t k n Rd Ro Tx Wt Ne) as (e & q & os & _ & Ew & _ & full & code & Tf & _ & V). pose proof (client_says_ok (c_role c) (c_end k) (req_method q) (c_in k)) as Cs.
  destruct V as [(y & _ & -> & Ey)|(y & y1 & Ny & Ey & _)].
  - right. intros a z g fin (q' & os' & v & mi & st' & rs' & fs' & x1' & Ew' & _ & Cs' & Hv & _). rewrite Ew in Ew'. injection Ew' as <- <-. rewrite Ey in Cs'. destruct (ClientTexts.read_whole _ _ _ _ _ Tf y _ Cs') as (r & ck & Q & _). destruct Hv as [Hv|Hv]; congruence.
  - left. set (v := client_says _ _ _ _) in *. assert (U : v = CWait \/ v = CIncomplete) by exact (ClientTexts.read_part _ _ _ _ _ Tf _ y _ Ey Ne Ny Cs). pose proof (rr_mode _ _ _ Rd) as Nm.
    assert (Cl : c_mode k = MClosed \/ c_mode k <> MClosed) by (destruct (c_mode k); auto; right; discriminate).
    assert (B : exists g, g = GivenUp /\ (v = CIncomplete \/ c_mode k = MClosed) \/ g = SoFar /\ v = CWait /\ c_mode k <> MClosed) by (destruct U as [Q|Q]; [destruct Cl as [Cl|Cl]; [exists GivenUp; auto|exists SoFar; auto]|exists GivenUp; auto]).
    destruct B as (g & B). do 2 eexists. exists g. eexists. exists q, os, v, minor, st, rs, fs, x1. split; [exact Ew|]. split; [exact Ne|]. split; [exact Cs|]. split; [exact U|]. split; [exact Nm|]. split; [exact Hd|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact B.
Qed.
Lemma half_to a z g fin : Halfway c k a z g fin -> z = len (c_all k) /\ g <> Complete.
Proof. intros (q & os & v & mi & st & rs & fs & x1 & _ & _ & _ & _ & _ & _ & _ & _ & Ez & [(-> & _)|(-> & _)]); (split; [exact Ez|discriminate]). Qed.
End LOOK.

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom cd1 cd2 hostv (h M)).
Local Abbreviation hj := (WidePassed.hj cd1 cd2 hostv h).
Local Abbreviation Hj := (hj_hist c cd1 cd2 hostv h M H).
Local Abbreviation px k := (jo_px (hj k)).
Local Abbreviation ox k := (jo_or (hj k)).
Local Abbreviation nx k := (X.p_n (px k)).
Local Abbreviation tr k := (f_t (h k)).
Local Abbreviation cl k := (f_k (h k)).
Local Abbreviation own k K := (front_owns c Ws Os h M k H K).
Local Abbreviation A := (Both_all c cd1 cd2 hostv h M).
Local Abbreviation G := (Front_upto c Ws Os cd1 cd2 h M).
Local Abbreviation F := (WUpto cd1 cd2 hostv hj M).
Local Abbreviation Lb := (both_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation srv := (RefuseTurn.srv cd1 cd2 hostv h).
Local Abbreviation whose := (put_is c cd1 cd2 hostv h M H).
Local Abbreviation mine := (put_mine c cd1 cd2 hostv h M).
Local Abbreviation lift := (lift_f c cd1 cd2 hostv h M H).
Local Abbreviation resp := (resp_is c cd1 cd2 hostv h M H).
Local Abbreviation numb k := (len (taken_of (tr k))).
(** The requests of a connection, in the view of who sends them. *)
Definition asked_by (u : conn) (qu : list (request * bytes)) : Prop := match u with
  | Down => qu = map (fun x => (asked_at x, text_at x)) (starts_of (tr M))
  | Up 0 => Forall2 (fun a x => snd x = X.a_text a /\ MadeOf hostv (px M) a (fst x)) (asked (px M)) qu
  | Up _ => qu = [] end.
Lemma back_g k (u : conn) f : match f with Written (Line _ ToClient) _ | Shuts (Line _ ToClient) => True | _ => False end -> A k f -> F k f.
Proof.
  intros B [X|[(_ & X & _)|(_ & X & _)]]; [|rewrite X in B; destruct B|rewrite X in B; destruct B]. destruct X as (K & [Q|Q]); [exact (proj1 (b_same c cd1 cd2 hostv h M H k f) (conj K Q))|].
  destruct f; try destruct B; destruct l as [[|?] []]; try destruct B; destruct Q.
Qed.

Lemma got_g k u i a z fin : u = Down \/ u = Up 0 -> A k (Got (Line u ToServer) i a z Complete fin) -> k <= M /\ req_at (cdu cd1 cd2 u) (srv k u) i = Some (a, z, Complete, true).
Proof.
  intros Nu [(K & [Q|Q])|[(_ & X & _)|(_ & X & _)]]; [|destruct Nu as [-> | ->]; destruct Q|discriminate X|discriminate X]. split; [exact K|].
  assert (Q' : req_at (cdu cd1 cd2 u) (srv k u) i = Some (a, z, Complete, fin)) by (destruct Nu as [-> | ->]; exact Q). rewrite Q'. pose proof (PartNgx.req_fin _ _ _ _ _ _ _ Q') as ->. reflexivity.
Qed.

Section TWIN.
Variables (h1 : nat -> joint (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2)) (M1 : nat) (at_ : nat -> nat).
Hypotheses (T : Twins cd1 cd2 hostv [] hj M h1 M1 at_) (D1 : RDom cd1 cd2 hostv Free [] (h1 M1)).
Local Abbreviation bes k K := (be cd1 cd2 hostv [] hj M h1 M1 at_ T k K).
Local Abbreviation runs k K := (run1 cd1 cd2 hostv [] hj M h1 M1 at_ T D1 k K).
Local Abbreviation up_to k K := (at_in cd1 cd2 hostv [] hj M h1 M1 at_ T k K).
Local Abbreviation shows := (w_shows cd1 cd2 hostv [] hj M Hj (wide_no_nine c cd1 cd2 hostv Ct1 h M H) h1 M1 at_ T).
Local Abbreviation along := (r_along cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex h1 M1 (tw_hist _ _ _ _ _ _ _ _ _ T) D1).
Lemma to_last k f : k <= M -> Lasting f = true -> rsays cd1 cd2 hostv (h1 (at_ k)) f -> rsays cd1 cd2 hostv (h1 (at_ M)) f.
Proof. intros K La X. rewrite (tw_last _ _ _ _ _ _ _ _ _ T). exact (along f (at_ k) M1 La (up_to k K) (le_n M1) X). Qed.

(** ** What a server gave stays *)
Lemma stays_put u : u = Down \/ u = Up 0 -> forall k i a z g fin, k <= M -> resp_at (srv k u) i = Some (a, z, g, fin) -> exists z' g', resp_at (srv M u) i = Some (a, z', g', fin) /\ z <= z' /\ (g = Complete -> z' = z /\ g' = Complete).
Proof.
  intros [-> | ->] k i a z g fin K Q; cbn [RefuseTurn.srv] in *.
  - destruct (at_last (fun k => X.p_n (px k)) M shows k i a z g fin K Q) as (z' & g' & Q' & L & S). exists z', g'. split; [exact Q'|]. split; [exact L|]. intros ->. apply S. discriminate.
  - pose proof (bs_or _ _ _ _ _ (bes k K)) as Eo. pose proof (bs_or _ _ _ _ _ (bes M (le_n M))) as Em. rewrite <- Eo in Q. rewrite <- Em.
    destruct (r_put_to cd1 cd2 hostv Free [] h1 M1 (tw_hist _ _ _ _ _ _ _ _ _ T) (at_ k) (at_ M) (Line (Up 0) ToClient) i a z g fin (tw_up _ _ _ _ _ _ _ _ _ T k M K (le_n M)) (up_to M (le_n M)) Q) as (z' & g' & Q' & L). exists z', g'. split; [exact Q'|]. split; [exact L|]. intros ->.
    pose proof (to_last k (Put (Line (Up 0) ToClient) i a z Complete fin) K eq_refl Q) as Q2. assert (E : Some (a, z', g', fin) = Some (a, z, Complete, fin)) by (transitivity (resp_at (jo_or (h1 (at_ M))) i); [symmetry; exact Q'|exact Q2]). injection E as -> ->. auto.
Qed.
Lemma stays_wire u : u = Down \/ u = Up 0 -> forall k, k <= M -> len (D.s_wire (srv k u)) <= len (D.s_wire (srv M u)).
Proof.
  intros [-> | ->] k K; cbn [RefuseTurn.srv].
  - destruct (sh_wire _ _ (shows_all (fun k => X.p_n (px k)) M shows k M K (le_n M))) as (w & ->). rewrite length_app. lia.
  - pose proof (bs_or _ _ _ _ _ (bes k K)) as Eo. pose proof (bs_or _ _ _ _ _ (bes M (le_n M))) as Em. rewrite <- Eo, <- Em. exact (to_last k (Written (Line (Up 0) ToClient) (len (D.s_wire (jo_or (h1 (at_ k)))))) K eq_refl (le_n _)).
Qed.
Lemma stays_shut u : u = Down \/ u = Up 0 -> forall k, k <= M -> D.s_shut (srv k u) = true -> D.s_shut (srv M u) = true.
Proof.
  intros [-> | ->] k K; cbn [RefuseTurn.srv]; intros Q.
  - rewrite (sh_shut _ _ (shows_all (fun k => X.p_n (px k)) M shows k M K (le_n M)) Q). exact Q.
  - pose proof (bs_or _ _ _ _ _ (bes k K)) as Eo. pose proof (bs_or _ _ _ _ _ (bes M (le_n M))) as Em. rewrite <- Eo in Q. rewrite <- Em. exact (to_last k (Shuts (Line (Up 0) ToClient)) K eq_refl Q).
Qed.
Lemma or_gave : forall i e, nth_error (D.s_resp (jo_or (hj M))) i = Some e -> Gave hostv (jo_px (h1 (at_ M))) i e.
Proof. rewrite <- (bs_or _ _ _ _ _ (bes M (le_n M))). exact (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex _ (dom1 cd1 cd2 hostv h M h1 M1 at_ T D1 M (le_n M))). Qed.
Lemma srv_rows u : u = Down \/ u = Up 0 -> Rows (srv M u).
Proof.
  intros [-> | ->]; cbn [RefuseTurn.srv]; [exact (w_rows cd1 cd2 hostv h M h1 M1 at_ T M (le_n M))|]. pose proof or_gave as Gi. set (E := D.s_resp (jo_or (hj M))) in *.
  assert (Al : forall l, l <= len E -> nfin (firstn l E) = l).
  { induction l as [|j IH]; intros Li; [reflexivity|]. destruct (nth_error E j) as [x|] eqn:Nx; [|apply nth_error_None in Nx; lia]. rewrite (NgxFacts.firstn_snoc _ _ _ Nx), nfin_app, IH by lia. destruct (Gi _ _ Nx) as (_ & Fe & _). unfold nfin. cbn. rewrite Fe. cbn. lia. }
  split; fold E; intros i e N; destruct (Gi _ _ N) as (No & _ & W & _); [rewrite Al by (apply Nat.lt_le_incl, nth_error_Some; congruence); exact No|intros Q; destruct (Q W)].
Qed.
Lemma srv_wire u : u = Down \/ u = Up 0 -> len (D.s_wire (srv M u)) <= len (texts (D.s_resp (srv M u))).
Proof.
  assert (W : forall n w, texts (D.s_resp n) = D.s_wire n ++ w -> len (D.s_wire n) <= len (texts (D.s_resp n))) by (intros n w ->; rewrite length_app; lia).
  intros [-> | ->]; cbn [RefuseTurn.srv]; [destruct (w_text cd1 cd2 hostv h M h1 M1 at_ T M (le_n M)) as (w & Q); exact (W _ _ Q)|].
  rewrite <- (bs_or _ _ _ _ _ (bes M (le_n M))). pose proof (proj2 (refusing_roles _ _ _ _ _ _ (rd_run _ _ _ _ _ _ (dom1 cd1 cd2 hostv h M h1 M1 at_ T D1 M (le_n M))))) as R. exact (W _ _ (NR.wide_text cd2 _ (sized_wide cd2) _ R)).
Qed.

(** ** Any account with these facts of the other end *)
Section SIDE.
Variables (F0 : nat -> cfact -> Prop) (u : conn) (qu : list (request * bytes)) (N m : nat) (pa : option (nat * bool)).
Hypotheses (Nu : u = Down \/ u = Up 0) (Sa : forall k f, (forall i a z, f <> Decided (Line u ToServer) i a z) -> F0 k f <-> A k f).
Lemma side_so : (forall i a z, (exists k, A k (Put (Line u ToServer) i a z Complete true)) <-> exists q w, nth_error qu i = Some (q, w) /\ a = len (qtext (firstn i qu)) /\ z = a + len w) ->
  (forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl) ->
  (forall e, In e (D.s_resp (srv M u)) -> Fine (map (@fst request bytes) qu) e) -> N <= len qu ->
  (forall k i a z, (exists fin, F0 k (Got (Line u ToServer) i a z Complete fin)) \/ F0 k (Decided (Line u ToServer) i a z) -> i < N) ->
  (forall i, i < N -> exists k a z, (exists fin, F0 k (Got (Line u ToServer) i a z Complete fin)) \/ F0 k (Decided (Line u ToServer) i a z)) ->
  (forall e, In e (D.s_resp (srv M u)) -> D.e_no e < N) ->
  (forall k i a z fin, A k (Got (Line u ToClient) i a z Complete fin) -> i < m) ->
  (forall i, i < m -> exists k a z fin, A k (Got (Line u ToClient) i a z Complete fin)) ->
  (forall k i a z g f, A k (Got (Line u ToClient) i a z g f) -> a < z -> i < m \/ i = m /\ exists z', z <= z' /\ pa = Some (z', f)) ->
  (forall z f, pa = Some (z, f) -> exists k a g, A k (Got (Line u ToClient) m a z g f) /\ a < z) ->
  Seen_so F0 u M qu (D.s_resp (srv M u)) N (len (D.s_wire (srv M u))) m (D.s_shut (srv M u)) pa.
Proof.
  intros Ask Tex Fi Mo Tk Tt Fo R1 R2 R3 R4. set (E := D.s_resp (srv M u)).
  assert (Pt : forall i a z g fin, resp_at (srv M u) i = Some (a, z, g, fin) -> exists e, nth_error E i = Some e /\ a = upto E i /\ z = upto E (S i) /\ g = grade_of (D.e_upto e) /\ fin = D.e_final e).
  { intros i a z g fin P. unfold resp_at in P. fold E in P. destruct (nth_error E i) as [e|]; [|discriminate P]. injection P as <- <- <- <-. eauto 6. }
  assert (Sp : forall k l i a z g fin, F0 k (Put l i a z g fin) <-> A k (Put l i a z g fin)) by (intros; apply Sa; discriminate). assert (Sg : forall k l i a z g fin, F0 k (Got l i a z g fin) <-> A k (Got l i a z g fin)) by (intros; apply Sa; discriminate).
  constructor; try assumption.
  - intros i a z. setoid_rewrite Sp. apply Ask.
  - intros k i a z g fin P. apply Sp, (resp _ _ _ _ _ _ _ Nu) in P as (K & P). destruct (stays_put u Nu _ _ _ _ _ _ K P) as (z' & g' & P' & Le & _). apply Pt in P' as (e & Ne & _ & -> & _). split; [apply nth_error_Some; congruence|exact Le].
  - intros i e Ne. split; [|split].
    + apply Sp, (resp _ _ _ _ _ _ _ Nu). split; [apply le_n|]. unfold resp_at. fold E. now rewrite Ne.
    + apply Sa; [discriminate|]. apply lift. split; [apply le_n|]. destruct Nu as [-> | ->]; unfold wsays; cbn [says gave_for]; unfold E in Ne; cbn [RefuseTurn.srv] in Ne; now rewrite Ne.
    + intros a z g fin P. apply Sp, (resp _ _ _ _ _ _ _ Nu) in P as (_ & P). apply Pt in P as (e' & N' & _ & _ & -> & _). rewrite Ne in N'. now injection N' as <-.
  - intros k i a z fin P. apply Sp, (resp _ _ _ _ _ _ _ Nu) in P as (K & P). destruct (stays_put u Nu _ _ _ _ _ _ K P) as (z' & g' & P' & _ & Q). destruct (Q eq_refl) as (-> & ->). apply Sp, (resp _ _ _ _ _ _ _ Nu). auto.
  - exact (rw_no _ (srv_rows u Nu)).
  - exact (rw_last _ (srv_rows u Nu)).
  - intros q. split.
    + intros (k & W). apply Sa in W; [|discriminate]. apply (back_g _ u) in W as (K & W); [|exact Logic.I]. pose proof (stays_wire u Nu k K) as Q. assert (W' : q <= len (D.s_wire (srv k u))) by (destruct Nu as [-> | ->]; exact W). lia.
    + intros Q. exists M. apply Sa; [discriminate|]. apply lift. split; [apply le_n|]. destruct Nu as [-> | ->]; exact Q.
  - exact (srv_wire u Nu).
  - split.
    + intros (k & W). apply Sa in W; [|discriminate]. apply (back_g _ u) in W as (K & W); [|exact Logic.I]. apply (stays_shut u Nu k K). destruct Nu as [-> | ->]; exact W.
    + intros Q. exists M. apply Sa; [discriminate|]. apply lift. split; [apply le_n|]. destruct Nu as [-> | ->]; exact Q.
  - intros k i a z fin X. apply Sg in X. eauto.
  - intros i Li. destruct (R2 i Li) as (k & a & z & fin & X). apply Sg in X. eauto.
  - intros k i a z g f X. apply Sg in X. eauto.
  - intros z f X. destruct (R4 z f X) as (k & a & g & Y & L). apply Sg in Y. eauto.
Qed.
End SIDE.

(** ** The client, reading *)
Local Abbreviation reads k K := (wide_reads c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H h1 M1 at_ T D1 k K).
Lemma client_got k i a z g fin : A k (Got to_client i a z g fin) <-> k <= M /\ took_msg c (tr k) (cl k) i a z g fin.
Proof. split; [intros [(K & [Q|Q])|[(_ & X & _)|(_ & X & _)]]; [discriminate Q|auto|discriminate X|discriminate X]|intros (K & Q); left; split; [exact K|right; exact Q]]. Qed.
Lemma client_reads : exists pa, (forall k i a z fin, A k (Got to_client i a z Complete fin) -> i < numb M) /\ (forall i, i < numb M -> exists k a z fin, A k (Got to_client i a z Complete fin)) /\
  (forall k i a z g f, A k (Got to_client i a z g f) -> a < z -> i < numb M \/ i = numb M /\ exists z', z <= z' /\ pa = Some (z', f)) /\ (forall z f, pa = Some (z, f) -> exists k a g, A k (Got to_client (numb M) a z g f) /\ a < z).
Proof.
  assert (Up1 : forall k, k <= M -> numb k <= numb M).
  { apply (PartNgx.grown (fun k => numb k) M). intros j J. destruct (goes c cd1 cd2 hostv h M H j J) as [(-> & _)|(e & _ & -> & _)]; [apply le_n|]. rewrite taken_snoc, length_app. lia. }
  set (R := fun k z f => numb k = numb M /\ exists a g, Halfway c (cl k) a z g f).
  assert (Rg : forall k z f, k <= M -> R k z f -> exists a g, A k (Got to_client (numb M) a z g f) /\ a < z).
  { intros k z f K (En & a & g & Hf). exists a, g. split; [apply client_got; split; [exact K|right; split; [symmetry; exact En|exact Hf]]|]. destruct Hf as (q & os & v & mi & st & rs & fs & x1 & _ & Ne & _ & _ & _ & _ & _ & -> & -> & _).
    destruct (rr_in _ _ _ (reads k K)) as (u & Al & _). unfold kpos. rewrite Al, length_app. destruct (c_in (cl k)); [destruct (Ne eq_refl)|cbn; lia]. }
  destruct (PartNgx.farthest (fun k z f => k <= M /\ R k z f) M) as (pa & A1 & B1).
  - intros k K. destruct (Nat.eq_dec (numb k) (numb M)) as [En|Ne]; [|right; intros (z & f & _ & Q & _); contradiction].
    destruct (half_or c _ _ _ (reads k K) (w_rows cd1 cd2 hostv h M h1 M1 at_ T k K) (w_text cd1 cd2 hostv h M h1 M1 at_ T k K) (ow_waits _ _ (fo_own _ _ _ (own k K)))) as [(a & z & g & f & Hf)|Nh1]; [left; exists z, f; split; [exact K|]; split; [exact En|]; eauto|right; intros (z & f & _ & _ & a & g & Hf); exact (Nh1 _ _ _ _ Hf)].
  - intros k z f z' f' (K & _ & a & g & Hf) (_ & _ & a' & g' & Hf'). rewrite (proj1 (half_to _ _ _ _ _ _ Hf)), (proj1 (half_to _ _ _ _ _ _ Hf')). reflexivity.
  - intros k k' z f z' f' (K & Q) (K' & Q'). destruct (Rg _ _ _ K Q) as (a & g & Gt & _), (Rg _ _ _ K' Q') as (a' & g' & Gt' & _).
    destruct (li_got _ Lb _ _ _ _ _ _ _ Gt) as [(X0 & _)|(z1 & g1 & P1 & _)]; [discriminate X0|]. destruct (li_got _ Lb _ _ _ _ _ _ _ Gt') as [(X0 & _)|(z2 & g2 & P2 & _)]; [discriminate X0|]. exact (proj2 (li_start _ Lb _ _ _ _ _ _ _ _ _ _ _ _ P1 P2)).
  - exists pa. split; [|split; [|split]].
    + intros k i a z fin Gt. apply client_got in Gt as (K & [(_ & j & N)|(_ & Hf)]); [|destruct (proj2 (half_to _ _ _ _ _ _ Hf) eq_refl)]. assert (i < numb k) by (apply nth_error_Some; congruence). pose proof (Up1 k K). lia.
    + intros i Li. destruct (nth_error (taken_of (tr M)) i) as [[[[j a] z] fin]|] eqn:N; [|apply nth_error_None in N; lia]. exists M, a, z, fin. apply client_got. split; [apply le_n|]. left. split; [reflexivity|]. eauto.
    + intros k i a z g f Gt Lz. apply client_got in Gt as (K & [(_ & j & N)|(-> & Hf)]); [left; assert (i < numb k) by (apply nth_error_Some; congruence); pose proof (Up1 k K); lia|]. destruct (Nat.eq_dec (numb k) (numb M)) as [En|Ne]; [right; split; [exact En|]|left; pose proof (Up1 k K); lia].
      apply (A1 k z f K). split; [exact K|]. split; [exact En|]. eauto.
    + intros z f E. destruct (B1 z f E) as (k & K & _ & Q). destruct (Rg _ _ _ K Q) as (a & g & Gt). eauto.
Qed.
Lemma down_ask i a z qu : asked_by Down qu -> (exists k, A k (Put from_client i a z Complete true)) <-> exists q w, nth_error qu i = Some (q, w) /\ a = len (qtext (firstn i qu)) /\ z = a + len w.
Proof.
  cbn [asked_by]. intros ->. set (st := starts_of (tr M)). pose proof (fo_own _ _ _ (own M (le_n M))) as Ow. set (qu := map (fun x => (asked_at x, text_at x)) st).
  assert (Pl : forall i, len (concat (map text_at (firstn i st))) = len (qtext (firstn i qu))) by (intros i0; unfold qtext, qu; now rewrite firstn_map, map_map).
  split.
  - intros (k & P). apply whose in P as [(_ & Q)|(_ & _ & _ & _ & x & N & -> & ->)]; [destruct (Q eq_refl)|]. exists (asked_at x), (text_at x). fold st in N. unfold qu at 1. rewrite nth_error_map, N. split; [reflexivity|]. split; [|reflexivity]. rewrite (ow_place _ _ Ow _ _ N). apply Pl.
  - intros (q & w & N & -> & ->). unfold qu in N. rewrite nth_error_map in N. destruct (nth_error st i) as [x|] eqn:Nx; [|discriminate N]. injection N as <- <-. exists M. pose proof (ow_place _ _ Ow _ _ Nx) as Qp. fold st in Qp. rewrite <- Pl, <- Qp. exact (mine M i x (le_n M) Nx).
Qed.
Lemma down_text qu : asked_by Down qu -> forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl.
Proof.
  cbn [asked_by]. intros -> j q w N. rewrite nth_error_map in N. destruct (nth_error (starts_of (tr M)) j) as [x|] eqn:Nx; [|discriminate N]. injection N as <- <-. pose proof (ow_text _ _ (fo_own _ _ _ (own M (le_n M)))) as Tx. rewrite Forall_forall in Tx. exact (Tx _ (nth_error_In _ _ Nx)).
Qed.
Lemma down_fine qu : asked_by Down qu -> forall e, In e (D.s_resp (srv M Down)) -> Fine (map (@fst request bytes) qu) e.
Proof.
  cbn [asked_by RefuseTurn.srv]. intros -> e I. apply In_nth_error in I as (i & N). rewrite map_map. pose proof (rr_fine _ _ _ (reads M (le_n M)) i e N) as Q. rewrite <- (ow_sent _ _ (fo_own _ _ _ (own M (le_n M)))) in Q. exact Q.
Qed.

(** ** The proxy, reading *)
Lemma rests_at k : k <= M -> W.Rests (X.p_cs (jo_px (h1 (at_ k)))) (X.p_cs (px k)).
Proof. intros K. destruct (bs_px _ _ _ _ _ (bes k K)) as [(-> & _)|Af]; [apply W.rests_refl|exact (tw_conns _ _ (af_twin _ _ _ _ Af))]. Qed.
Lemma rests_back cs cs' u' : W.Rests cs cs' -> nth_error cs' 0 = Some u' -> exists u, nth_error cs 0 = Some u /\ X.u_att u' = X.u_att u /\ X.u_used u' = X.u_used u /\ X.u_rd u' = X.u_rd u.
Proof. intros (L & R) E. destruct (nth_error cs 0) as [u|] eqn:Eu; [|exfalso; apply nth_error_None in Eu; assert (0 < len cs') by (apply nth_error_Some; congruence); lia]. destruct (R 0 u Eu) as (v & Ev & X1 & _ & _ & X2 & X3 & _). rewrite E in Ev. injection Ev as <-. eauto. Qed.
Lemma proxy_got k i a z g fin : A k (Got (Line (Up 0) ToClient) i a z g fin) <-> k <= M /\ exists u r, nth_error (X.p_cs (jo_px (hj k))) 0 = Some u /\ nth_error (X.u_rd u) i = Some r /\ a = X.r_beg r /\ z = XO.rd_to u r /\ fin = X.r_fin r /\ (g = Complete <-> X.r_end r <> None) /\ (g <> Complete -> g = if X.u_open u then SoFar else GivenUp).
Proof.
  assert (Ig : A k (Got (Line (Up 0) ToClient) i a z g fin) <-> F k (Got (Line (Up 0) ToClient) i a z g fin)) by (split; [intros [(K & [Q|[]])|[(_ & X & _)|(_ & X & _)]]; [exact (proj1 (b_same c cd1 cd2 hostv h M H k _) (conj K Q))|discriminate X|discriminate X]|apply lift]).
  rewrite Ig. split.
  - intros (K & Q). split; [exact K|]. unfold wsays in Q. cbn [says got] in Q. unfold on_conn, rd_at in Q. destruct (nth_error (X.p_cs (jo_px (hj k))) 0) as [u|]; [|discriminate Q]. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate Q]. exists u, r. split; [reflexivity|]. split; [exact Er|]. injection Q as <- <- <- <-. unfold XO.rd_to.
    destruct (X.r_end r); [|destruct (X.u_open u)]; repeat split; intros; congruence.
  - intros (K & u & r & Eu & Er & -> & -> & -> & Ec & Eg). split; [exact K|]. unfold wsays. cbn [says got]. unfold on_conn, rd_at, XO.rd_to in *. rewrite Eu, Er. cbn [option_map]. destruct (X.r_end r) as [e|]; [rewrite (proj2 Ec ltac:(discriminate)); reflexivity|]. rewrite Eg; [reflexivity|]. intros Q. apply (proj1 Ec Q). reflexivity.
Qed.
Lemma whole_last k i a z fin : A k (Got (Line (Up 0) ToClient) i a z Complete fin) -> A M (Got (Line (Up 0) ToClient) i a z Complete fin).
Proof.
  intros Gt. assert (Gf : F k (Got (Line (Up 0) ToClient) i a z Complete fin)) by (destruct Gt as [(K & [Q|[]])|[(_ & X & _)|(_ & X & _)]]; [exact (proj1 (b_same c cd1 cd2 hostv h M H k _) (conj K Q))|discriminate X|discriminate X]).
  destruct Gf as (K & Q). destruct (WideLined.b_got _ _ _ _ _ (bes k K) _ _ _ _ _ _ Q) as (g0 & Q0 & Eg). rewrite (Eg eq_refl) in Q0. apply (to_last k (Got (Line (Up 0) ToClient) i a z Complete fin) K eq_refl) in Q0. unfold RefusedFacts.rsays in Q0. cbn [says got] in Q0. unfold on_conn, rd_at in Q0.
  destruct (nth_error (X.p_cs (jo_px (h1 (at_ M)))) 0) as [u|] eqn:Eu; [|discriminate Q0]. destruct (proj2 (rests_at M (le_n M)) 0 u Eu) as (u' & Eu' & _ & _ & _ & _ & E5 & _). destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate Q0].
  apply proxy_got. split; [apply le_n|]. exists u', r. rewrite E5. split; [exact Eu'|]. split; [exact Er|]. injection Q0 as <- Z0 G0 <-. unfold XO.rd_to. destruct (X.r_end r) as [e|]; [|destruct (X.u_open u); discriminate G0]. cbn in *. repeat split; intros; congruence.
Qed.
Lemma proxy_reads : exists m pa, (forall k i a z fin, A k (Got (Line (Up 0) ToClient) i a z Complete fin) -> i < m) /\ (forall i, i < m -> exists k a z fin, A k (Got (Line (Up 0) ToClient) i a z Complete fin)) /\
  (forall k i a z g f, A k (Got (Line (Up 0) ToClient) i a z g f) -> a < z -> i < m \/ i = m /\ exists z', z <= z' /\ pa = Some (z', f)) /\ (forall z f, pa = Some (z, f) -> exists k a g, A k (Got (Line (Up 0) ToClient) m a z g f) /\ a < z).
Proof.
  set (W := fun i => exists a z fin, A M (Got (Line (Up 0) ToClient) i a z Complete fin)).
  assert (Wn : forall k i a z fin, A k (Got (Line (Up 0) ToClient) i a z Complete fin) -> W i) by (intros k i a z fin Gt; exists a, z, fin; exact (whole_last _ _ _ _ _ Gt)).
  assert (Ro : forall k u, k <= M -> nth_error (X.p_cs (jo_px (hj k))) 0 = Some u -> XO.Rows u).
  { intros k u K Eu. destruct (rests_back _ _ _ (rests_at k K) Eu) as (u0 & E0 & _ & E2 & E3). pose proof (XO.px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ (runs k K)) 0 u0 E0) as [A1 A2 A3]. split; rewrite ?E2, E3; assumption. }
  assert (Bf : forall k i j a z g fin, j < i -> A k (Got (Line (Up 0) ToClient) i a z g fin) -> W j).
  { intros k i j a z g fin Lj Gt. apply proxy_got in Gt as (K & u & r & Eu & Er & _). destruct (nth_error (X.u_rd u) j) as [r'|] eqn:Er'; [|apply nth_error_None in Er'; assert (i < len (X.u_rd u)) by (apply nth_error_Some; congruence); lia].
    destruct (XO.ro_ord _ (Ro k u K Eu) j i r' r Lj Er' Er) as (e & Ee & _). apply (Wn k j (X.r_beg r') (XO.rd_to u r') (X.r_fin r')). apply proxy_got. split; [exact K|]. exists u, r'. repeat (split; [assumption||reflexivity|]). split; [split; [congruence|reflexivity]|intros Q; destruct (Q eq_refl)]. }
  set (N := match nth_error (X.p_cs (jo_px (hj M))) 0 with Some u => len (X.u_rd u) | None => 0 end).
  assert (WN : forall i, W i -> i < N) by (intros i (a & z & fin & Gt); apply proxy_got in Gt as (_ & u & r & Eu & Er & _); unfold N; rewrite Eu; apply nth_error_Some; congruence).
  destruct (down_set W N) as (m & Lm & Dm).
  { intros i. unfold W. destruct (nth_error (X.p_cs (jo_px (hj M))) 0) as [u|] eqn:Eu; [|right; intros (a & z & fin & Gt); apply proxy_got in Gt as (_ & u & r & Eu' & _); congruence].
    destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|right; intros (a & z & fin & Gt); apply proxy_got in Gt as (_ & u' & r & Eu' & Er' & _); congruence].
    destruct (X.r_end r) as [e|] eqn:Ee; [left|right; intros (a & z & fin & Gt); apply proxy_got in Gt as (_ & u' & r' & Eu' & Er' & _ & _ & _ & Q & _); rewrite Eu in Eu'; injection Eu' as <-; rewrite Er in Er'; injection Er' as <-; exact (proj1 Q eq_refl Ee)].
    do 3 eexists. apply proxy_got. split; [apply le_n|]. exists u, r. repeat (split; [eassumption||reflexivity|]). split; [split; [congruence|reflexivity]|intros Q; destruct (Q eq_refl)]. }
  { intros i j Le _ Wj. destruct (Nat.eq_dec i j) as [->|Ne]; [exact Wj|]. destruct Wj as (a & z & fin & Gt). exact (Bf M j i a z _ _ ltac:(lia) Gt). }
  assert (Wm : forall i, W i <-> i < m) by (intros i; split; [intros Q; exact (proj1 (Dm i (WN i Q)) Q)|intros Q; apply Dm; lia]).
  assert (Mo : forall k i a z g fin, A k (Got (Line (Up 0) ToClient) i a z g fin) -> i <= m).
  { intros k i a z g fin Gt. destruct (Nat.le_gt_cases i m) as [Q|Q]; [exact Q|]. pose proof (proj1 (Wm m) (Bf k i m a z g fin Q Gt)). lia. }
  destruct (PartNgx.farthest (fun k z f => exists a g, A k (Got (Line (Up 0) ToClient) m a z g f) /\ a < z) M) as (pa & A1 & B1).
  - intros k K. destruct (nth_error (X.p_cs (jo_px (hj k))) 0) as [u|] eqn:Eu; [|right; intros (z & f & a & g & Gt & _); apply proxy_got in Gt as (_ & u & r & Eu' & _); congruence].
    destruct (nth_error (X.u_rd u) m) as [r|] eqn:Er; [|right; intros (z & f & a & g & Gt & _); apply proxy_got in Gt as (_ & u' & r & Eu' & Er' & _); congruence].
    destruct (Nat.lt_ge_cases (X.r_beg r) (XO.rd_to u r)) as [Lt|Ge]; [left|right; intros (z & f & a & g & Gt & Lz); apply proxy_got in Gt as (_ & u' & r' & Eu' & Er' & -> & -> & _); rewrite Eu in Eu'; injection Eu' as <-; rewrite Er in Er'; injection Er' as <-; lia].
    exists (XO.rd_to u r), (X.r_fin r), (X.r_beg r), (match X.r_end r with Some _ => Complete | None => if X.u_open u then SoFar else GivenUp end). split; [|exact Lt]. apply proxy_got. split; [exact K|]. exists u, r. repeat (split; [assumption||reflexivity|]). destruct (X.r_end r); [|destruct (X.u_open u)]; repeat split; intros; congruence.
  - intros k z f z' f' (a & g & Gt & _) (a' & g' & Gt' & _). apply proxy_got in Gt as (_ & u & r & Eu & Er & _ & -> & _). apply proxy_got in Gt' as (_ & u' & r' & Eu' & Er' & _ & -> & _). rewrite Eu in Eu'. injection Eu' as <-. rewrite Er in Er'. injection Er' as <-. reflexivity.
  - intros k k' z f z' f' (a & g & Gt & _) (a' & g' & Gt' & _).
    destruct (li_got _ Lb _ _ _ _ _ _ _ Gt) as [(X0 & _)|(z1 & g1 & P1 & _)]; [discriminate X0|]. destruct (li_got _ Lb _ _ _ _ _ _ _ Gt') as [(X0 & _)|(z2 & g2 & P2 & _)]; [discriminate X0|]. exact (proj2 (li_start _ Lb _ _ _ _ _ _ _ _ _ _ _ _ P1 P2)).
  - exists m, pa. split; [|split; [|split]].
    + intros k i a z fin Gt. apply Wm. exact (Wn _ _ _ _ _ Gt).
    + intros i Li. apply Wm in Li as (a & z & fin & Gt). eauto.
    + intros k i a z g f Gt Lz. pose proof (Mo _ _ _ _ _ _ Gt) as Li. destruct (Nat.eq_dec i m) as [->|Ne]; [right; split; [reflexivity|]|left; lia]. apply (A1 k z f (proj1 (proj1 (proxy_got _ _ _ _ _ _) Gt))). eauto.
    + intros z f E. destruct (B1 z f E) as (k & _ & a & g & Gt). eauto.
Qed.
Lemma up_all qu : asked_by (Up 0) qu -> (forall i a z, (exists k, A k (Put asking i a z Complete true)) <-> exists q w, nth_error qu i = Some (q, w) /\ a = len (qtext (firstn i qu)) /\ z = a + len w) /\
  (forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl) /\ (forall e, In e (D.s_resp (srv M (Up 0))) -> Fine (map (@fst request bytes) qu) e).
Proof.
  intros As0. cbn [asked_by RefuseTurn.srv] in *. pose proof or_gave as Gi. set (p := jo_px (h1 (at_ M))) in *. pose proof (runs M (le_n M)) as Rp. fold p in Rp. pose proof (rd_reach _ _ _ _ _ _ (dom1 cd1 cd2 hostv h M h1 M1 at_ T D1 M (le_n M))) as Ri. fold p in Ri.
  assert (Tw : Twin p (px M)) by (destruct (bs_px _ _ _ _ _ (bes M (le_n M))) as [(<- & _)|Af]; [apply twin_refl|exact (af_twin _ _ _ _ Af)]).
  assert (As : Forall2 (fun a x => snd x = X.a_text a /\ MadeOf hostv p a (fst x)) (asked p) qu).
  { rewrite (twin_asked _ _ Tw) in As0. clear - As0 Tw. induction As0 as [|a x l1 l2 (Q1 & [Q2 Q3]) _ IH]; constructor; [|exact IH]. split; [exact Q1|]. split; [|exact Q3]. rewrite <- (tw_lives _ _ Tw). exact Q2. }
  assert (Tq : forall l1 l2, Forall2 (fun a x => snd x = X.a_text a /\ MadeOf hostv p a (fst x)) l1 l2 -> XF.whole_of l1 = qtext l2) by (intros l1 l2 Fo; unfold XF.whole_of, qtext; f_equal; induction Fo as [|a x l1 l2 (Q & _) _ IH]; [reflexivity|]; cbn; now rewrite Q, IH).
  assert (Pu : forall i a z, rsays cd1 cd2 hostv (h1 (at_ M)) (Put asking i a z Complete true) <-> exists b, nth_error (asked p) i = Some b /\ a = X.a_beg b /\ z = a + len (X.a_text b)).
  { intros i a z. unfold RefusedFacts.rsays. cbn [says put]. fold p. unfold on_conn, asked. destruct (X.p_cs p) as [|v cs]; [split; [discriminate|intros (b & N & _); destruct i; discriminate N]|]. cbn. unfold att_at. split.
    - intros Q. destruct (nth_error (X.u_att v) i) as [b|]; [|discriminate Q]. injection Q as <- <-. eauto.
    - intros (b & N & -> & ->). now rewrite N. }
  assert (Pm : forall k i a z, A k (Put asking i a z Complete true) -> rsays cd1 cd2 hostv (h1 (at_ M)) (Put asking i a z Complete true)).
  { intros k i a z P. apply whose in P as [((K & P) & _)|(Q & _)]; [|discriminate Q]. apply (b_put _ _ _ _ _ (bes k K)) in P; [|discriminate]. exact (to_last k (Put asking i a z Complete true) K eq_refl P). }
  assert (Pl : forall i b, nth_error (asked p) i = Some b -> X.a_beg b = len (qtext (firstn i qu))).
  { intros i b N. rewrite <- (Tq _ _ (forall2_first _ _ _ As i)). unfold asked in *. destruct (X.p_cs p) as [|v cs] eqn:Ec; [destruct i; discriminate N|]. exact (proj2 (XF.px_request _ _ _ 0 v i b Rp ltac:(rewrite Ec; reflexivity) N)). }
  assert (Fl : forall i b, nth_error (asked p) i = Some b -> exists x, nth_error qu i = Some x /\ snd x = X.a_text b /\ MadeOf hostv p b (fst x)).
  { clear - As. induction As as [|b0 x0 l1 l2 Q _ IH]; intros [|i] b N; try discriminate N; [injection N as <-; exists x0; auto|exact (IH _ _ N)]. }
  split; [|split].
  - intros i a z. split.
    + intros (k & P). apply Pm, Pu in P as (b & N & -> & ->). destruct (Fl _ _ N) as ([q w] & Nq & Tx & _). cbn in Tx. subst w. exists q, (X.a_text b). split; [exact Nq|]. split; [exact (Pl _ _ N)|reflexivity].
    + intros (q & w & N & -> & ->). destruct (forall2_nth _ _ _ As _ _ N) as (b & Nb & Tx & _). cbn in Tx. subst w. exists M. apply lift. split; [apply le_n|]. apply (b_put _ _ _ _ _ (bes M (le_n M))); [discriminate|]. apply Pu. exists b. split; [exact Nb|]. split; [symmetry; exact (Pl _ _ Nb)|reflexivity].
  - intros j q w N. destruct (forall2_nth _ _ _ As _ _ N) as (b & Nb & Tx & Mo). cbn in Tx, Mo. subst w. exact (mo_text _ _ _ _ Mo).
  - intros e I. apply In_nth_error in I as (i & N). destruct (Gi _ _ N) as (En & Fe & Wn & b & q & r & Nb & Mo & Ok & _ & Tx). destruct (Fl _ _ Nb) as (x & Nx & _ & Mx).
    assert (q = fst x) as ->.
    { destruct Mo as [(l & m0 & t & fs & lo & A1 & A2 & A3 & A4 & A5 & A6) _], Mx as [(l' & m' & t' & fs' & lo' & B1 & B2 & B3 & B4 & B5 & B6) _]. rewrite A1 in B1. injection B1 as <-. rewrite (shown_one _ _ _ A2 B2) in B3, B4. rewrite A3 in B3. rewrite A4 in B4. apply (f_equal D.zoct) in B3, B4. rewrite !zoct_zs in B3, B4. subst m' t'. cbv zeta in *. rewrite A6, B6.
      assert (fs = fs') as <-; [|reflexivity]. rewrite A5 in B5. clear - B5. revert fs' B5. induction fs as [|[n v] fs IH]; intros [|[n' v'] fs'] E; try discriminate E; [reflexivity|]. cbn in E. injection E as E1 E2 E. apply (f_equal D.zoct) in E1, E2. rewrite !zoct_zs in E1, E2. subst. f_equal. exact (IH _ E). }
    exists (fst x). split; [rewrite En, nth_error_map, Nx; reflexivity|]. rewrite Fe. exists r, []. rewrite app_nil_r.
    assert (Nc : req_method (fst x) <> s_CONNECT).
    { destruct Mx as [(l & m0 & t & fs & lo & A1 & A2 & A3 & _ & _ & A6) _]. cbv zeta in A6. unfold Reach in Ri. rewrite Forall_forall in Ri. destruct (Ri _ (nth_error_In _ _ A1)) as (m1 & t1 & fs1 & (l1 & Ln1 & Lm1 & _) & _ & Okk). rewrite (shown_one _ _ _ A2 Ln1), A3 in Lm1. apply (f_equal D.zoct) in Lm1. rewrite !zoct_zs in Lm1. subst m1. rewrite A6. cbn [req_method made]. unfold ngx_fwd_ok in Okk. rewrite !andb_true_iff in Okk.
      destruct Okk as ((((_ & Nn) & _) & _) & _). intros Q. apply negb_true_iff in Nn. rewrite Q in Nn. vm_compute in Nn. discriminate Nn. }
    split; [exact Ok|]. split; [apply no_tunnel; [exact (proj1 (O.ro_code _ Ok))|right; exact Nc]|]. split; [symmetry; exact Tx|]. split; [reflexivity|]. intros Nw. contradiction.
Qed.

(** ** Either connection *)
Lemma near_all u qu : u = Down \/ u = Up 0 -> asked_by u qu -> exists m pa, forall F0 N, (forall k f, (forall i a z, f <> Decided (Line u ToServer) i a z) -> F0 k f <-> A k f) -> N <= len qu ->
  (forall k i a z, (exists fin, F0 k (Got (Line u ToServer) i a z Complete fin)) \/ F0 k (Decided (Line u ToServer) i a z) -> i < N) ->
  (forall i, i < N -> exists k a z, (exists fin, F0 k (Got (Line u ToServer) i a z Complete fin)) \/ F0 k (Decided (Line u ToServer) i a z)) ->
  (forall e, In e (D.s_resp (srv M u)) -> D.e_no e < N) -> Seen_so F0 u M qu (D.s_resp (srv M u)) N (len (D.s_wire (srv M u))) m (D.s_shut (srv M u)) pa.
Proof.
  intros Nu As. assert (Rs : exists m pa, (forall k i a z fin, A k (Got (Line u ToClient) i a z Complete fin) -> i < m) /\ (forall i, i < m -> exists k a z fin, A k (Got (Line u ToClient) i a z Complete fin)) /\
    (forall k i a z g f, A k (Got (Line u ToClient) i a z g f) -> a < z -> i < m \/ i = m /\ exists z', z <= z' /\ pa = Some (z', f)) /\ (forall z f, pa = Some (z, f) -> exists k a g, A k (Got (Line u ToClient) m a z g f) /\ a < z)) by (destruct Nu as [-> | ->]; [exists (numb M); exact client_reads|exact proxy_reads]).
  destruct Rs as (m & pa & R1 & R2 & R3 & R4). exists m, pa. intros F0 N Sa Mo Tk Tt Fo.
  assert (Al : (forall i a z, (exists k, A k (Put (Line u ToServer) i a z Complete true)) <-> exists q w, nth_error qu i = Some (q, w) /\ a = len (qtext (firstn i qu)) /\ z = a + len w) /\
    (forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl) /\ (forall e, In e (D.s_resp (srv M u)) -> Fine (map (@fst request bytes) qu) e)).
  { destruct Nu as [-> | ->]; [|exact (up_all qu As)]. split; [intros i a z; exact (down_ask i a z qu As)|]. split; [exact (down_text qu As)|exact (down_fine qu As)]. }
  destruct Al as (A1 & A2 & A3). exact (side_so F0 u qu N m pa Nu Sa A1 A2 A3 Mo Tk Tt Fo R1 R2 R3 R4).
Qed.
End TWIN.

(** IV1375 *)
Theorem near_seen u qu : u = Down \/ u = Up 0 -> asked_by u qu -> let n := taken_n (srv M u) in let E := D.s_resp (srv M u) in let w0 := len (D.s_wire (srv M u)) in let sh := D.s_shut (srv M u) in exists m pa,
  ((forall e, In e E -> D.e_no e < n) /\ Seen_so A u M qu E n w0 m sh pa) \/
  (n = len (D.s_lives (srv M u)) /\ (exists i e, nth_error E i = Some e /\ D.e_no e = n) /\ (forall e, In e E -> D.e_no e = n -> D.e_final e = true) /\
   exists q w, nth_error qu n = Some (q, w) /\ Seen_so (Held_for A u n (len (qtext (firstn n qu))) (len (qtext (firstn n qu)) + len w)) u M qu E (S n) w0 m sh pa).
Proof.
  intros Nu As n E w0 sh. destruct (beside_dom cd1 cd2 hostv [] hj M Hj (wide_no_nine c cd1 cd2 hostv Ct1 h M H) Do) as (h1 & M1 & at_ & T & D1). destruct (near_all h1 M1 at_ T D1 u qu Nu As) as (m & pa & So).
  destruct (near_turn c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u Nu) as (rf & [T1 T2 T3 T4]). pose proof (both_firm c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u Nu) as Fm. exists m, pa.
  assert (Srv : forall k i a z, (exists fin, A k (Got (Line u ToServer) i a z Complete fin)) \/ A k (Decided (Line u ToServer) i a z) -> i < n).
  { intros k i a z Q. assert (X : k <= M /\ i < taken_n (srv k u)).
    { destruct Q as [(fin & Q)|Q]; [|destruct (decided_g c cd1 cd2 hostv h M k u i a z Nu Q) as (K & Q'); split; [exact K|exact (req_taken _ _ _ _ _ (or_intror Q'))]].
      destruct (got_g k u i a z fin Nu Q) as (K & Q'). split; [exact K|exact (req_taken _ _ _ _ _ (or_introl Q'))]. }
    destruct X as (K & X). pose proof (T1 k K). unfold n. lia. }
  assert (Tt : forall i, i < n -> exists k a z, (exists fin, A k (Got (Line u ToServer) i a z Complete fin)) \/ A k (Decided (Line u ToServer) i a z)).
  { intros i Li. destruct (T2 i Li) as (a & z & Q). exists M, a, z. destruct Q as [Q|Q]; [left; exists true|right]; apply lift; (split; [apply le_n|]); destruct Nu as [-> | ->]; exact Q. }
  assert (Put_of : forall k i a z, (exists fin, A k (Got (Line u ToServer) i a z Complete fin)) \/ A k (Decided (Line u ToServer) i a z) -> exists k' z', A k' (Put (Line u ToServer) i a z' Complete true)).
  { intros k i a z [(fin & Q)|Q]; [destruct (fm_read _ _ Fm _ _ _ _ _ _ Q) as (z' & P & _); eauto|destruct (fm_bound _ _ Fm _ _ _ _ Q) as (k' & P); eauto]. }
  assert (Ask : forall i a z, (exists k, A k (Put (Line u ToServer) i a z Complete true)) <-> exists q w, nth_error qu i = Some (q, w) /\ a = len (qtext (firstn i qu)) /\ z = a + len w) by (destruct Nu as [-> | ->]; [intros i a z; exact (down_ask i a z qu As)|exact (proj1 (up_all h1 M1 at_ T D1 qu As))]).
  assert (Li0 : forall i k a z, A k (Put (Line u ToServer) i a z Complete true) -> i < len qu) by (intros i k a z P; destruct (proj1 (Ask i a z) (ex_intro _ k P)) as (q & w & N & _); apply nth_error_Some; congruence).
  assert (Mo : n <= len qu) by (destruct n as [|n'] eqn:En; [lia|]; destruct (Tt n' (le_n _)) as (k & a & z & Q); destruct (Put_of _ _ _ _ Q) as (k' & z' & P); exact (Li0 _ _ _ _ P)).
  destruct rf.
  - right. destruct (T4 eq_refl) as (En & i & e & Ne & No). fold n in En. split; [exact En|]. split; [exists i, e; split; [exact Ne|congruence]|]. split; [intros e0 I Q; destruct (T3 e0 I) as [X|(_ & _ & X)]; [unfold n in Q; lia|exact X]|].
    assert (P : exists k a z, A k (Put (Line u ToServer) n a z Complete true)).
    { assert (An : A M (Answer u i n)) by (apply lift; split; [apply le_n|]; rewrite En, <- No; destruct Nu as [-> | ->]; unfold wsays; cbn [says gave_for]; cbn [RefuseTurn.srv] in Ne; now rewrite Ne).
      destruct (fm_stands _ _ Fm _ _ _ An) as (a & k & z & g & fin & Q). destruct (fm_read _ _ Fm _ _ _ _ _ _ Q) as (z' & P & _). eauto. }
    destruct P as (k & a & z & P). destruct (proj1 (Ask n a z) (ex_intro _ k P)) as (q & w & N & -> & ->). exists q, w. split; [exact N|].
    apply So.
    + intros k0 f Q. apply held_same. apply Q.
    + exact (Li0 _ _ _ _ P).
    + intros k0 i0 a z [(fin & Q)|[Q|Q]]; [apply held_same in Q; [|discriminate]; assert (i0 < n) by (apply (Srv k0 i0 a z); eauto); lia|assert (i0 < n) by (apply (Srv k0 i0 a z); eauto); lia|injection Q as -> _ _; lia].
    + intros i0 L0. destruct (Nat.eq_dec i0 n) as [->|Q]; [exists M; do 2 eexists; right; right; reflexivity|]. destruct (Tt i0 ltac:(lia)) as (k0 & a & z & [(fin & X)|X]); exists k0, a, z; [left; exists fin; left; exact X|right; left; exact X].
    + intros e0 I. destruct (T3 e0 I) as [X|(_ & X & _)]; unfold n; lia.
  - left. assert (Fo : forall e, In e E -> D.e_no e < n) by (intros e I; destruct (T3 e I) as [X|(X & _)]; [exact X|discriminate X]). split; [exact Fo|]. apply So; auto. reflexivity.
Qed.
End FRONT.
