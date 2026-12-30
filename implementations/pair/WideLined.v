(** * IV1303, IV1304 (file WideLined): two nginx that may both refuse have no
      desync in the sense of SD 2.0

    The account is that of the program with its refusals ([WUpto]: the facts
    of [PairFacts.says], read off its own state).  It is compared with the
    execution beside it ([WideTwin.twins]), where nothing is refused by the
    proxy, only line by line:

    - the two lines to the origin and the books: [WideTwin.same_*];
    - the line to the client: from what the proxy itself does there
      ([PageAfter.wide_shows]); the page is one message more, and nothing
      comes behind it ([Given]);
    - a connection to the origin may be closed behind the refusal, and then
      nothing is written on it any more.

    [wide_lined] (IV1303): so the account is [PairLined.Lined]; and
    [wide_core], [wide_backed], [wide_safe] (IV1304).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead PairFacts PairStop PairSD Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined PairInst RefusedFacts RefusedLined PageAfter WideTwin.
From IVPair Require ClientRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** ** What a client is given, along the states of a server *)
Section GIVEN.
Variables (n : nat -> D.st) (M : nat).
Hypotheses (Sh : forall k, k < M -> Shows (n k) (n (S k))) (Fu : forall k, k <= M -> Full (n k)).
Lemma shows_trans a b c : Shows a b -> Shows b c -> Shows a c.
Proof.
  intros [[A1 A2 A3] (w & A4) A5 A6] [[B1 B2 B3] (v & B4) B5 B6]. split; [split; [lia| |auto]|exists (w ++ v); rewrite B4, A4, app_assoc; reflexivity| |].
  - intros m e E. destruct (A2 _ _ E) as (e' & E' & N & S). destruct (B2 _ _ E') as (e2 & E2 & N' & S'). exists e2. split; [exact E2|]. split; [congruence|]. intros Q. destruct (S Q) as (-> & U). destruct (S' Q) as (-> & U'). split; [reflexivity|congruence].
  - intros Q. pose proof (A5 Q) as ->. exact (B5 Q).
  - intros i x z g fin Q. destruct (A6 _ _ _ _ _ Q) as (z1 & g1 & Q1 & L1). destruct (B6 _ _ _ _ _ Q1) as (z2 & g2 & Q2 & L2). exists z2, g2. split; [exact Q2|lia].
Qed.
Lemma shows_all k k' : k <= k' -> k' <= M -> Shows (n k) (n k').
Proof. induction 1 as [|k' L IH]; intros K; [split; [apply resp_refl|exists []; symmetry; apply app_nil_r|auto|eauto]|]. exact (shows_trans _ _ _ (IH ltac:(lia)) (Sh k' ltac:(lia))). Qed.
Lemma given_stays a b i x z g fin : Shows a b -> g <> SoFar -> resp_at a i = Some (x, z, g, fin) -> resp_at b i = Some (x, z, g, fin).
Proof.
  intros [[_ E _] _ _ _] Ng Q. unfold resp_at in *. destruct (nth_error (D.s_resp a) i) as [e|] eqn:Ee; [|discriminate Q]. injection Q as <- <- <- <-. destruct (E _ _ Ee) as (e' & Ee' & _ & S). destruct (S ltac:(intros U; rewrite U in Ng; destruct (Ng eq_refl))) as (-> & U).
  rewrite Ee'. cbn [option_map]. rewrite (upto_next _ _ _ Ee'), (upto_next _ _ _ Ee), U. reflexivity.
Qed.
(** At the end of the execution. *)
Lemma at_last k i a z g fin : k <= M -> resp_at (n k) i = Some (a, z, g, fin) -> exists z' g', resp_at (n M) i = Some (a, z', g', fin) /\ z <= z' /\ (g <> SoFar -> z' = z /\ g' = g).
Proof.
  intros K Q. pose proof (shows_all k M K (le_n M)) as S. destruct (sh_long _ _ S _ _ _ _ _ Q) as (z' & g' & Q' & L). exists z', g'. split; [exact Q'|]. split; [exact L|]. intros Ng. rewrite (given_stays _ _ _ _ _ _ _ S Ng Q) in Q'. injection Q' as <- <-. auto.
Qed.
Lemma given_start k k' i a z g fin a' z' g' fin' : k <= M -> k' <= M -> resp_at (n k) i = Some (a, z, g, fin) -> resp_at (n k') i = Some (a', z', g', fin') -> a = a' /\ fin = fin'.
Proof. intros K K' Q Q'. destruct (at_last _ _ _ _ _ _ K Q) as (z1 & g1 & E & _), (at_last _ _ _ _ _ _ K' Q') as (z2 & g2 & E' & _). rewrite E in E'. injection E' as -> _ _ ->. auto. Qed.
Lemma given_apart k k' i m a z g fin a' z' g' fin' : k <= M -> k' <= M -> i < m -> resp_at (n k) i = Some (a, z, g, fin) -> resp_at (n k') m = Some (a', z', g', fin') -> z <= a'.
Proof.
  intros K K' L Q Q'. destruct (at_last _ _ _ _ _ _ K Q) as (z1 & g1 & E & L1 & _), (at_last _ _ _ _ _ _ K' Q') as (z2 & g2 & E' & _). unfold resp_at in E, E'. destruct (nth_error (D.s_resp (n M)) i); [|discriminate E]. destruct (nth_error (D.s_resp (n M)) m); [|discriminate E']. injection E as _ <- _ _. injection E' as <- _ _ _.
  pose proof (upto_le (D.s_resp (n M)) (S i) m ltac:(lia)). lia.
Qed.
Lemma given_full k k' i a z fin a' z' g' fin' : k <= M -> k' <= M -> resp_at (n k) i = Some (a, z, Complete, fin) -> resp_at (n k') i = Some (a', z', g', fin') -> z' <= z /\ g' <> GivenUp.
Proof.
  intros K K' Q Q'. destruct (at_last _ _ _ _ _ _ K Q) as (z1 & g1 & E & _ & S), (at_last _ _ _ _ _ _ K' Q') as (z2 & g2 & E' & L2 & S'). destruct (S ltac:(discriminate)) as (-> & ->). rewrite E in E'. injection E' as _ <- <- _. split; [exact L2|]. intros U. destruct (S' ltac:(rewrite U; discriminate)) as (_ & X). congruence.
Qed.
Lemma given_broke k k' i a z g fin a' z' fin' : k <= M -> k' <= M -> resp_at (n k) i = Some (a, z, g, fin) -> g = GivenUp \/ (D.s_shut (n k) = true /\ (g = SoFar \/ ~ z <= len (D.s_wire (n k)))) ->
  resp_at (n k') i = Some (a', z', Complete, fin') -> ~ z' <= len (D.s_wire (n k')).
Proof.
  intros K K' Q [->|(Sh0 & Br)] Q' W; [exact (proj2 (given_full _ _ _ _ _ _ _ _ _ _ K' K Q' Q) eq_refl)|]. destruct (Nat.le_ge_cases k k') as [L|L].
  - rewrite (sh_shut _ _ (shows_all k k' L K') Sh0) in *. rewrite Q in Q'. injection Q' as _ <- -> _. destruct Br as [X|X]; [discriminate X|exact (X W)].
  - pose proof (shows_all k' k L K) as S. assert (Nc : Complete <> SoFar) by discriminate. pose proof (given_stays _ _ _ _ _ _ _ S Nc Q') as Q2. rewrite Q in Q2. injection Q2 as _ <- -> _. destruct Br as [X|X]; [discriminate X|]. apply X. destruct (sh_wire _ _ S) as (w & ->). rewrite length_app. lia.
Qed.
Lemma given_no k k' i j j' : k <= M -> k' <= M -> option_map D.e_no (nth_error (D.s_resp (n k)) i) = Some j -> option_map D.e_no (nth_error (D.s_resp (n k')) i) = Some j' -> j = j'.
Proof.
  assert (G : forall q x, q <= M -> option_map D.e_no (nth_error (D.s_resp (n q)) i) = Some x -> option_map D.e_no (nth_error (D.s_resp (n M)) i) = Some x).
  { intros q x Kq E. destruct (nth_error (D.s_resp (n q)) i) as [e|] eqn:Ee; [|discriminate E]. injection E as <-. destruct (ro_each _ _ (sh_resp _ _ (shows_all q M Kq (le_n M))) _ _ Ee) as (e' & -> & N & _). cbn. rewrite N. reflexivity. }
  intros K K' E E'. apply (G _ _ K) in E. apply (G _ _ K') in E'. congruence.
Qed.
End GIVEN.

(** ** The account *)
Section WIDE.
Variables (cd1 cd2 : D.code) (hostv : bytes) (B : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Cl := ClientRun.Free.
Local Abbreviation PW := (wide_proxy cd1 (zs hostv)).
Local Abbreviation PX := (X.nginx_proxy cd1 (zs hostv)).
Local Abbreviation ORG := (refusing_origin cd2).
Local Abbreviation Jw := (joint PW ORG).
Local Abbreviation Jt := (joint PX ORG).
Local Abbreviation After := (After cd1 hostv).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Beside := (Beside cd1 cd2 hostv).
Local Abbreviation Dom := (RDom cd1 cd2 hostv Cl B).
Local Abbreviation rsays := (rsays cd1 cd2 hostv).
Definition wsays (j : Jw) : cfact -> Prop := says cd1 cd2 (jo_client j) (jo_px j) (jo_net j) (jo_or j).
Lemma line_split (l : line) : l = to_client \/ l <> to_client.
Proof. destruct l as [[|u] []]; [right; discriminate|left; reflexivity|right; discriminate|right; discriminate]. Qed.

(** One state, and the one beside it. *)
Section ONE.
Variables (j : Jt) (w : Jw).
Hypothesis Be : Beside j w.
Local Abbreviation p := (jo_px j).
Local Abbreviation p' := (jo_px w).
Lemma b_put l i a z g fin : l <> to_client -> wsays w (Put l i a z g fin) <-> rsays j (Put l i a z g fin).
Proof. intros N. destruct Be as [_ _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says]; rewrite Eo; [rewrite Ep; reflexivity|]. rewrite (same_put _ _ _ _ _ A) by exact N. reflexivity. Qed.
Lemma b_written l n : l <> to_client -> wsays w (Written l n) <-> rsays j (Written l n).
Proof. intros N. destruct Be as [Ec _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says]; rewrite Eo, Ec; [rewrite Ep; reflexivity|]. rewrite (same_wrote _ _ _ _ _ A) by exact N. reflexivity. Qed.
Lemma b_generated l n : l <> to_client -> wsays w (Generated l n) <-> rsays j (Generated l n).
Proof. intros N. destruct Be as [Ec _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says]; rewrite Eo, Ec; [rewrite Ep; reflexivity|]. rewrite (same_gen _ _ _ _ _ A) by exact N. reflexivity. Qed.
Lemma b_arrived l n : wsays w (Arrived l n) <-> rsays j (Arrived l n).
Proof. destruct Be as [_ _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says]; rewrite Eo; [rewrite Ep; reflexivity|]. rewrite (same_arrived _ _ _ _ _ A). reflexivity. Qed.
Lemma b_got l i a z g fin : wsays w (Got l i a z g fin) -> exists g0, rsays j (Got l i a z g0 fin) /\ (g = Complete -> g0 = Complete).
Proof. destruct Be as [_ _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says]; rewrite Eo; [rewrite Ep; eauto|]. exact (same_got cd1 cd2 _ _ _ _ A l i a z g fin). Qed.
Lemma b_answer u i m : wsays w (Answer (Up u) i m) <-> rsays j (Answer (Up u) i m).
Proof. destruct Be as [_ _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says]; rewrite Eo; [rewrite Ep|]; destruct u; reflexivity. Qed.
Lemma b_paired c i m : wsays w (Paired c i m) <-> rsays j (Paired c i m).
Proof. destruct Be as [_ _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says]; [rewrite Ep; reflexivity|]. rewrite (same_took _ _ _ _ A). reflexivity. Qed.
Lemma b_behalf u i m : wsays w (Behalf u i m) <-> rsays j (Behalf u i m).
Proof. destruct Be as [_ _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says]; [rewrite Ep; reflexivity|]. rewrite (same_sent _ _ _ _ A). reflexivity. Qed.
Lemma b_source i u m : wsays w (Source i u m) <-> rsays j (Source i u m).
Proof. destruct Be as [_ _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says]; [rewrite Ep; reflexivity|]. exact (same_source _ _ _ _ A i (u, m)). Qed.
(** What the client was given beside is given here. *)
Lemma b_down i m : rsays j (Answer Down i m) -> wsays w (Answer Down i m).
Proof.
  destruct Be as [_ _ Eo [(Ep & _)|A]]; unfold wsays, RefusedFacts.rsays; cbn [says gave_for]; [rewrite Ep; auto|]. destruct (af_page _ _ _ _ A) as (e & -> & _). intros E. destruct (nth_error (D.s_resp (X.p_n p)) i) as [e0|] eqn:Ee; [|discriminate E]. rewrite nth_error_app1 by (apply nth_error_Some; congruence). rewrite Ee. exact E.
Qed.
Lemma b_full : Prun p -> Full (X.p_n p').
Proof.
  intros R. pose proof (full_proxy _ _ _ R) as Fu. destruct Be as [_ _ _ [(Ep & _)|A]]; [rewrite <- Ep; exact Fu|]. destruct (af_page _ _ _ _ A) as (e & E & Pg). unfold Full. rewrite E. apply Forall_app. split; [exact Fu|]. constructor; [exact (pg_some _ _ _ Pg)|constructor].
Qed.
End ONE.

Section HISTORY.
Variables (h : nat -> Jw) (M : nat).
Hypotheses (H : jo_hist PW ORG Cl B h M) (Nn : forall k, k <= M -> Prun (jo_px (h k)) -> NoNine (X.p_n (jo_px (h k)))).
Definition WUpto (k : nat) (f : cfact) : Prop := k <= M /\ wsays (h k) f.
Section TWIN.
Variables (h1 : nat -> Jt) (M1 : nat) (at_ : nat -> nat).
Hypotheses (T : Twins cd1 cd2 hostv B h M h1 M1 at_) (Do : Dom (h1 M1)).
Local Abbreviation F1 := (RUpto cd1 cd2 hostv h1 M1).
Local Abbreviation Ln := (refused_lined cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex h1 M1 (tw_hist _ _ _ _ _ _ _ _ _ T) Do).
Local Abbreviation dom k K := (r_dom_at cd1 cd2 hostv Cl B h1 M1 (tw_hist _ _ _ _ _ _ _ _ _ T) Do k K).
Local Abbreviation n k := (X.p_n (jo_px (h k))).
Lemma at_in k : k <= M -> at_ k <= M1.
Proof. intros K. rewrite <- (tw_last _ _ _ _ _ _ _ _ _ T). exact (tw_up _ _ _ _ _ _ _ _ _ T k M K (le_n M)). Qed.
Lemma be k : k <= M -> Beside (h1 (at_ k)) (h k). Proof. exact (tw_beside _ _ _ _ _ _ _ _ _ T k). Qed.
Lemma run1 k : k <= M -> Prun (jo_px (h1 (at_ k))). Proof. intros K. exact (rd_px _ _ _ _ _ _ (dom (at_ k) (at_in k K))). Qed.
Lemma w_shows k : k < M -> Shows (n k) (n (S k)).
Proof.
  intros K. assert (P : (Prun (jo_px (h k)) /\ NoNine (n k)) \/ W.Refusal (jo_px (h k))).
  { destruct (bs_px _ _ _ _ _ (be k ltac:(lia))) as [(_ & R)|A]; [left; split; [exact R|exact (Nn k ltac:(lia) R)]|right; exact (af_ref _ _ _ _ A)]. }
  assert (Rf : Shows (n k) (n k)) by (split; [apply resp_refl|exists []; symmetry; apply app_nil_r|auto|eauto]).
  pose proof (hi_step _ _ _ _ H k K) as St. destruct St; cbn [jo_px] in *; try exact Rf. exact (wide_shows cd1 hostv _ _ P H0).
Qed.
Lemma w_fulls k : k <= M -> Full (n k). Proof. intros K. exact (b_full _ _ (be k K) (run1 k K)). Qed.
Lemma to_one k f : k <= M -> rsays (h1 (at_ k)) f -> F1 (at_ k) f. Proof. intros K X. split; [exact (at_in k K)|exact X]. Qed.
Lemma f_put k l i a z g fin : l <> to_client -> WUpto k (Put l i a z g fin) -> F1 (at_ k) (Put l i a z g fin).
Proof. intros N (K & P). apply (to_one k _ K). apply (b_put _ _ (be k K)); assumption. Qed.
Lemma f_got k l i a z g fin : WUpto k (Got l i a z g fin) -> exists g0, F1 (at_ k) (Got l i a z g0 fin) /\ (g = Complete -> g0 = Complete).
Proof. intros (K & G). destruct (b_got _ _ (be k K) _ _ _ _ _ _ G) as (g0 & G0 & E). exists g0. split; [exact (to_one k _ K G0)|exact E]. Qed.
(** A read message was put, but on the line of the client. *)
Lemma w_got k l i a z g fin : WUpto k (Got l i a z g fin) -> l = from_client \/ l <> to_client /\ exists z', WUpto k (Put l i a z' Complete fin) /\ z <= z' /\ WUpto k (Written l z) /\ (g = Complete -> z = z').
Proof.
  intros G. pose proof G as (K & G0). destruct (line_split l) as [->|Nl]; [discriminate G0|]. destruct (f_got _ _ _ _ _ _ _ G) as (g0 & (K1 & G1) & E). destruct (r_got_put cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex _ _ _ _ _ _ _ (dom _ K1) G1) as [X|(z' & P & L & W & E1)]; [auto|right].
  split; [exact Nl|]. exists z'. split; [split; [exact K|apply (b_put _ _ (be k K)); assumption]|]. split; [exact L|]. split; [split; [exact K|apply (b_written _ _ (be k K)); assumption]|auto].
Qed.
(** A connection to the origin that is closed behind the refusal: nothing is
    written on it any more. *)
Lemma w_asked_broke k k' u i a z fin a' z' fin' : let l := Line (Up u) ToServer in WUpto k (Put l i a z Complete fin) -> After (jo_px (h1 (at_ k))) (jo_px (h k)) -> ~ WUpto k (Written l z) -> WUpto k' (Put l i a' z' Complete fin') -> ~ WUpto k' (Written l z').
Proof.
  intros l P A Nw P' W'. assert (Nl : l <> to_client) by discriminate. pose proof (f_put _ _ _ _ _ _ _ Nl P) as Q. pose proof (f_put _ _ _ _ _ _ _ Nl P') as Q'.
  assert (z' = z) as -> by (pose proof (proj1 (li_full _ Ln _ _ _ _ _ _ _ _ _ _ _ Q Q')); pose proof (proj1 (li_full _ Ln _ _ _ _ _ _ _ _ _ _ _ Q' Q)); lia).
  destruct P as (K & _), W' as (K' & W'). apply Nw. split; [exact K|]. apply (b_written _ _ (be k K)); [exact Nl|]. apply (b_written _ _ (be k' K')) in W'; [|exact Nl].
  destruct (Nat.le_ge_cases k k') as [L|L].
  - destruct (tw_still _ _ _ _ _ _ _ _ _ T k k' L K' A) as (E & _). unfold l in *. revert W'. unfold RefusedFacts.rsays. cbn [says wrote]. rewrite E. auto.
  - exact (r_along cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex h1 M1 (tw_hist _ _ _ _ _ _ _ _ _ T) Do (Written l z) (at_ k') (at_ k) eq_refl (tw_up _ _ _ _ _ _ _ _ _ T k' k L K) (at_in k K) W').
Qed.
Lemma asked_whole k u i a z g fin : WUpto k (Put (Line (Up u) ToServer) i a z g fin) -> g = Complete.
Proof. intros (_ & P). assert (P1 : on_conn (jo_px (h k)) u None (fun v => att_at v i) = Some (a, z, g, fin)) by (destruct u; exact P). clear P. rename P1 into P. unfold on_conn, att_at in P. destruct (nth_error (X.p_cs _) u) as [v|]; [|discriminate P]. destruct (nth_error (X.u_att v) i); [|discriminate P]. injection P as _ _ <- _. reflexivity. Qed.
Lemma w_broke k k' l i a z g fin a' z' fin' : Broke WUpto k l i a z g fin -> WUpto k' (Put l i a' z' Complete fin') -> ~ WUpto k' (Written l z').
Proof.
  intros (P & Br) P' W'. destruct (line_split l) as [->|Nl].
  - destruct P as (K & P), P' as (K' & P'), W' as (_ & W'). refine (given_broke (fun k => X.p_n (jo_px (h k))) M w_shows k k' i a z g fin a' z' fin' K K' P _ P' W'). destruct Br as [E|((_ & Sh) & Br)]; [auto|right]. split; [exact Sh|]. destruct Br as [E|N]; [auto|right]. intros X. apply N. split; [exact K|exact X].
  - pose proof (f_put _ _ _ _ _ _ _ Nl P) as Q. pose proof (f_put _ _ _ _ _ _ _ Nl P') as Q'. destruct Br as [->|((K & Sh) & Br)]; [exact (proj2 (li_full _ Ln _ _ _ _ _ _ _ _ _ _ _ Q' Q) eq_refl)|].
    assert (Go : rsays (h1 (at_ k)) (Shuts l) -> False).
    { intros S1. destruct W' as (K' & W'). refine (li_broke _ Ln (at_ k) (at_ k') l i a z g fin a' z' fin' (conj Q (or_intror (conj (to_one k _ K S1) _))) Q' (to_one k' _ K' (proj1 (b_written _ _ (be k' K') l z' Nl) W'))).
      destruct Br as [E|N]; [auto|right]. intros (_ & X). apply N. split; [exact K|]. apply (b_written _ _ (be k K)); assumption. }
    destruct (bs_px _ _ _ _ _ (be k K)) as [(Ep & _)|A].
    + apply Go. unfold RefusedFacts.rsays, wsays in *. cbn [says] in *. rewrite Ep, (bs_or _ _ _ _ _ (be k K)). exact Sh.
    + destruct l as [[|u] []].
      * destruct P as (_ & P). discriminate P.
      * destruct (Nl eq_refl).
      * pose proof (asked_whole _ _ _ _ _ _ _ P) as ->. destruct Br as [E|N]; [discriminate E|]. exact (w_asked_broke k k' u i a z fin a' z' fin' P A N P' W').
      * destruct u as [|u]; [|destruct P as (_ & P); discriminate P]. apply Go. unfold RefusedFacts.rsays, wsays in *. cbn [says shuts] in *. rewrite (bs_or _ _ _ _ _ (be k K)). exact Sh.
Qed.
Lemma bare_one : Bare F1 from_client. Proof. intros k i a z g fin (_ & P). discriminate P. Qed.
Lemma w_lined : Lined WUpto.
Proof.
  constructor.
  - intros k k' l i a z g fin a' z' g' fin' P P'. destruct (line_split l) as [->|Nl]; [destruct P as (K & P), P' as (K' & P'); exact (given_start (fun k => X.p_n (jo_px (h k))) M w_shows k k' _ _ _ _ _ _ _ _ _ K K' P P')|]. exact (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ (f_put _ _ _ _ _ _ _ Nl P) (f_put _ _ _ _ _ _ _ Nl P')).
  - intros k k' l i m a z g fin a' z' g' fin' L P P'. destruct (line_split l) as [->|Nl]; [destruct P as (K & P), P' as (K' & P'); exact (given_apart (fun k => X.p_n (jo_px (h k))) M w_shows k k' _ _ _ _ _ _ _ _ _ _ K K' L P P')|]. exact (li_apart _ Ln _ _ _ _ _ _ _ _ _ _ _ _ _ L (f_put _ _ _ _ _ _ _ Nl P) (f_put _ _ _ _ _ _ _ Nl P')).
  - intros k l i a z g fin P. destruct (line_split l) as [->|Nl]; [destruct P as (K & P); exact (full_span _ _ _ _ _ _ (w_fulls k K) P)|]. exact (li_some _ Ln _ _ _ _ _ _ _ (f_put _ _ _ _ _ _ _ Nl P)).
  - intros k k' l i a z fin a' z' g' fin' P P'. destruct (line_split l) as [->|Nl]; [destruct P as (K & P), P' as (K' & P'); exact (given_full (fun k => X.p_n (jo_px (h k))) M w_shows k k' _ _ _ _ _ _ _ _ K K' P P')|]. exact (li_full _ Ln _ _ _ _ _ _ _ _ _ _ _ (f_put _ _ _ _ _ _ _ Nl P) (f_put _ _ _ _ _ _ _ Nl P')).
  - exact w_broke.
  - intros k l i a z g fin G. destruct (w_got _ _ _ _ _ _ _ G) as [->|(_ & z' & P & L & W & E)]; [left; split; [reflexivity|]; intros k0 i0 a0 z0 g0 f0 (_ & P); discriminate P|]. right. exists z', Complete. split; [exact P|]. split; [exact L|]. split; [exact W|]. intros Q. split; [reflexivity|exact (E Q)].
  - intros k k' l i a z g fin i' a' z' g' fin' Ba G G' Mt. destruct (w_got _ _ _ _ _ _ _ G) as [->|(_ & z1 & P & _)]; [|destruct (Ba _ _ _ _ _ _ P)].
    destruct (f_got _ _ _ _ _ _ _ G) as (g0 & Q & E), (f_got _ _ _ _ _ _ _ G') as (g1 & Q' & _). destruct (li_bare _ Ln _ _ _ _ _ _ _ _ _ _ _ _ _ bare_one Q Q' Mt) as (E1 & E2 & E3 & E4). split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. intros Q0. exact (E4 (E Q0)).
  - intros k k' l i a z g fin a' z' g' fin' G G'. destruct (f_got _ _ _ _ _ _ _ G) as (g0 & Q & _), (f_got _ _ _ _ _ _ _ G') as (g1 & Q' & _). exact (li_from _ Ln _ _ _ _ _ _ _ _ _ _ _ _ Q Q').
  - intros k k' [|u] i j j' (K & A) (K' & A'); [exact (given_no (fun k => X.p_n (jo_px (h k))) M w_shows k k' _ _ _ K K' A A')|]. apply (b_answer _ _ (be k K)) in A. apply (b_answer _ _ (be k' K')) in A'. exact (li_answer _ Ln _ _ _ _ _ _ (to_one k _ K A) (to_one k' _ K' A')).
  - intros k c i a z g fin (K & P). assert (Re : forall s, resp_at s i = Some (a, z, g, fin) -> exists j, option_map D.e_no (nth_error (D.s_resp s) i) = Some j) by (intros s Q; unfold resp_at in Q; destruct (nth_error (D.s_resp s) i); [cbn; eauto|discriminate Q]).
    destruct c as [|[|c]]; [destruct (Re _ P) as (j & E)|destruct (Re _ P) as (j & E)|discriminate P]; exists j; (split; [exact K|exact E]).
  - intros k c i a z g fin G. pose proof G as (K & G0). destruct (f_got _ _ _ _ _ _ _ G) as (g0 & Q & _). destruct (li_took _ Ln _ _ _ _ _ _ _ Q) as (j & (_ & P)). exists j. split; [exact K|]. apply (b_paired _ _ (be k K)). exact P.
  - intros k [|u] i j (K & P); [discriminate P|]. split; [exact K|]. apply (b_paired _ _ (be k K)) in P. apply (b_answer _ _ (be k K)). exact (proj2 (li_paired _ Ln _ _ _ _ (to_one k _ K P))).
  - intros k k1 k2 k3 i u m j x x' (K & S) (K1 & A) (K2 & Bh) (K3 & A'). apply (b_source _ _ (be k K)) in S. apply (b_answer _ _ (be k1 K1)) in A. apply (b_behalf _ _ (be k2 K2)) in Bh.
    assert (Dn : exists y, rsays (h1 (at_ k)) (Answer Down i y)).
    { unfold RefusedFacts.rsays in *. cbn [says gave_for] in *. destruct (XF.iv_src _ _ (XF.px_inv _ _ _ (run1 k K)) _ _ _ S) as (e & _ & _ & _ & E & _). rewrite E. cbn. eauto. }
    destruct Dn as (y & Dn). rewrite (li_chain _ Ln _ _ _ _ _ _ _ _ _ _ (to_one k _ K S) (to_one k1 _ K1 A) (to_one k2 _ K2 Bh) (to_one k _ K Dn)). exact (given_no (fun k => X.p_n (jo_px (h k))) M w_shows k k3 _ _ _ K K3 (b_down _ _ (be k K) _ _ Dn) A').
  - intros k l x m (K & W) L. split; [exact K|]. unfold wsays in *. cbn [says] in *. lia.
  - intros k l x (K & A). split; [exact K|]. destruct (line_split l) as [->|Nl]; [unfold wsays in *; cbn [says arrived] in *; lia|]. apply (b_arrived _ _ (be k K)) in A. apply (b_generated _ _ (be k K)); [exact Nl|]. exact (proj2 (li_made _ Ln _ _ _ (to_one k _ K A))).
Qed.
End TWIN.

(** The domain is that of one state, the last. *)
Record WDom (w : Jw) : Prop := mkWDom { wd_reach : Reach hostv (jo_px w); wd_paged : Paged (jo_or w) }.
Hypothesis Do : WDom (h M).
Lemma beside_dom : exists h1 M1 at_, Twins cd1 cd2 hostv B h M h1 M1 at_ /\ Dom (h1 M1).
Proof.
  destruct (twins cd1 cd2 hostv B h M H Nn) as (h1 & M1 & at_ & T). exists h1, M1, at_. split; [exact T|]. pose proof (tw_beside _ _ _ _ _ _ _ _ _ T M (le_n M)) as Be. rewrite (tw_last _ _ _ _ _ _ _ _ _ T) in Be. destruct Be as [_ _ Eo Ep]. destruct Do as [Rc Pg].
  split; [exact (hist_run _ _ _ _ _ _ (tw_hist _ _ _ _ _ _ _ _ _ T) M1 (le_n M1))| |rewrite Eo; exact Pg]. destruct Ep as [(-> & _)|A]; [exact Rc|exact (twin_reach _ _ _ (af_twin _ _ _ _ A) Rc)].
Qed.
(** IV1303 *)
Theorem wide_lined : Lined WUpto.
Proof. destruct beside_dom as (h1 & M1 & at_ & T & D1). exact (w_lined h1 M1 at_ T D1). Qed.
(** IV1304 *)
Theorem wide_core : TRCommon.Core (Said WUpto). Proof. exact (core_lined _ wide_lined). Qed.
Theorem wide_backed : TRTwice.Backed (Said WUpto) (Did WUpto). Proof. exact (backed_lined _ wide_lined). Qed.
Theorem wide_safe : ~ TRUnits.Desync_u (Did WUpto) (Took_all WUpto) (Unsent_all WUpto). Proof. exact (no_desync_lined _ wide_lined). Qed.
End HISTORY.
End WIDE.
