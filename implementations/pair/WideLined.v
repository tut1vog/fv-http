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
