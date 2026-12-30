(** * IV1233 (file WholeBound): the deeds of the whole are each of its own
      message (IV-F600)

    [PairBound] for client, nginx and nginx.  The facts that tie a response to
    its source and to its request are all the proxy's; the client's say
    nothing of them, and it does not have to know.  And the request that they
    name is one that the client itself put, at the place where it put it.

    - [whole_sourced]: [PairBound.Sourced] holds of the facts of all three, so
      [passed_only], [passed_apart], [own_only] and [behalf_only] do;
    - [behalf_bound], [source_bound], [own_bound]: the deed of each [Behalf],
      [Source] and [SelfMade], with the messages at the places it names, by
      number, and the client's own request, by its number and its text;
    - [whole_apart]: two responses that were passed on to the client are of
      two sources and for two requests, whatever their octets are.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync.
From FvHttp Require Import Bytes HFContext HFClientConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined PairBound ClientRun ClientOwn WholeLined WholeSafe.
From IVPair Require PairCover PairSafe.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Local Abbreviation asks u := (Line (Up u) ToServer).
Local Abbreviation gives u := (Line (Up u) ToClient).

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Variables (h : nat -> whole cd1 cd2 hostv) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Domain_w cd1 cd2 hostv (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv (fun k => w_j (h k)) M).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation Ln := (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation Hj := (wrun_joint c cd1 cd2 hostv h M H).
Local Abbreviation up := (lift c cd1 cd2 hostv h M).
Lemma own_whose k i : G k (SelfMade i) -> F k (SelfMade i). Proof. intros (K & [J|[]]). split; assumption. Qed.
Lemma whole_sourced : Sourced G.
Proof.
  destruct (pair_sourced cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (fun k => w_j (h k)) M Hj (proj1 Do)) as [A B C D E _].
  pose proof (source_whose c cd1 cd2 hostv h M) as S. pose proof (answer_whose c cd1 cd2 hostv h M) as W. pose proof (behalf_whose c cd1 cd2 hostv h M) as V. pose proof own_whose as O. constructor; eauto.
  - intros k k' i u m X Y. exact (C _ _ _ _ _ (O _ _ X) (S _ _ _ _ Y)).
  - intros k k' k1 k2 i i' u m u' m' n X Y Q R. exact (D _ _ _ _ _ _ _ _ _ _ _ (S _ _ _ _ X) (S _ _ _ _ Y) (W _ _ _ _ Q) (W _ _ _ _ R)).
  - intros k l i a z g fin X. destruct (got_was_put c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do _ _ _ _ _ _ _ X) as (_ & _ & _ & L & _). exact L.
Qed.
(** The request that a place on the client's line is of. *)
Definition Asked_whole (n q : nat) : Prop := Stands G Down n q /\ exists k x, nth_error (starts_of (w_t (h k))) n = Some x /\ q = snd x /\ G k (Put from_client n q (q + len (text_at x)) Complete true).
Lemma asked_whole n q : Stands F Down n q -> Asked_whole n q.
Proof.
  intros St. split; [exact (stands_into c cd1 cd2 hostv h M _ _ _ St)|]. destruct St as (k & z & g & fin & K & J).
  destruct (asked_is cd1 cd2 hostv Ct1 (h k) (jo_k c cd1 cd2 hostv h M H k K) (do_k c cd1 cd2 hostv h M H Do k K) _ _ _ _ _ J) as (x & Ei & -> & _).
  exists k, x. split; [exact Ei|]. split; [reflexivity|]. exact (put_client c cd1 cd2 hostv h M k n x K Ei).
Qed.
Lemma shown k f : F k f -> PairCover.Shown cd1 cd2 hostv (fun k => w_j (h k)) M k f.
Proof. exact (PairSafe.pair_seen cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (fun k => w_j (h k)) M Hj (proj1 Do) k f). Qed.
Theorem behalf_bound k u j n : G k (Behalf u j n) -> exists a z q, G k (Put (asks u) j a z Complete true) /\ Asked_whole n q /\
  Did G (TRDesync.Behalf (asks u, a) (from_client, q)) /\ forall q0, Did G (TRDesync.Behalf (asks u, a) q0) -> q0 = (from_client, q).
Proof.
  intros B. destruct (shown _ _ (behalf_whose _ _ _ _ _ _ _ _ _ _ B)) as (a & z & q & P & St & _ & D). exists a, z, q. split; [exact (up _ _ P)|]. split; [exact (asked_whole _ _ St)|]. split; [exact (did_into c cd1 cd2 hostv h M H _ D)|].
  intros q0 D0. destruct (behalf_only G Ln whole_sourced _ _ _ _ _ _ _ _ _ _ B (up _ _ P) D0) as (q1 & -> & _ & U). rewrite (U q (stands_into c cd1 cd2 hostv h M _ _ _ St)). reflexivity.
Qed.
Theorem source_bound k i u m : G k (Source i u m) -> exists n a z g a' z' g' q, G k (Put to_client i a z g true) /\ G k (Put (gives u) m a' z' g' true) /\ G k (Answer Down i n) /\ Asked_whole n q /\
  Did G (TRDesync.Passed (to_client, a) (gives u, a') (from_client, q)) /\ forall r q0, Did G (TRDesync.Passed (to_client, a) r q0) -> r = (gives u, a') /\ q0 = (from_client, q).
Proof.
  intros S. destruct (shown _ _ (source_whose _ _ _ _ _ _ _ _ _ _ S)) as (n & a & z & g & a' & z' & g' & q & P & R & A & St & _ & D). exists n, a, z, g, a', z', g', q. split; [exact (up _ _ P)|]. split; [exact (up _ _ R)|]. split; [exact (up _ _ A)|]. split; [exact (asked_whole _ _ St)|].
  pose proof (did_into c cd1 cd2 hostv h M H _ D) as D1. split; [exact D1|]. intros r q0 D0. destruct (passed_apart G Ln whole_sourced _ _ _ _ _ _ D1 D0) as ((E1 & _) & (E2 & _)). split; symmetry; auto.
Qed.
Theorem own_bound k i : G k (SelfMade i) -> exists n a z q, G k (Put to_client i a z Complete true) /\ G k (Answer Down i n) /\ Asked_whole n q /\
  Said G (TRCommon.Own (to_client, a)) /\ Said G (TRCommon.Answers (to_client, a) (from_client, q)) /\ Did G (TRDesync.Made_at (to_client, a) (from_client, q)) /\ forall r q0, ~ Did G (TRDesync.Passed (to_client, a) r q0).
Proof.
  intros S. destruct (shown _ _ (own_whose _ _ S)) as (n & a & z & q & P & A & St & _ & S1 & S2 & D). exists n, a, z, q. split; [exact (up _ _ P)|]. split; [exact (up _ _ A)|]. split; [exact (asked_whole _ _ St)|].
  split; [exact (said_into c cd1 cd2 hostv h M H _ S1)|]. split; [exact (said_into c cd1 cd2 hostv h M H _ S2)|]. split; [exact (did_into c cd1 cd2 hostv h M H _ D)|]. exact (proj1 (own_only G Ln whole_sourced _ _ _ _ _ _ S (up _ _ P))).
Qed.
Theorem whole_apart p r q p' r' q' : Did G (TRDesync.Passed p r q) -> Did G (TRDesync.Passed p' r' q') -> (p = p' <-> r = r') /\ (p = p' <-> q = q').
Proof. exact (passed_apart G Ln whole_sourced p r q p' r' q'). Qed.
End WHOLE.
