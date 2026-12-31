(** * IV1270 (file OverLink): with an intermediary between connections of both
      interfaces, the verdict is the same

    SD 2.1 has the verdict of all connections together as
    [TRRelay.Relay_desync], from one [side] of each, from what each request to
    an origin was sent for, and from what each octet was taken from.
    [TRLink.Link_desync] is this one, of an execution.

    - [same_relay] (IV1270): let each connection have an account and an
      execution of [TRMade1.RRun] that have seen the same.  Then for any two
      records, right or wrong, there is a desync by the [conn_side]s exactly if
      there is one by the [pledge1]s.  A wrong taking is one by both.

    It is about the sides.  That the executions of [RRun] can be put into one
    order as [TRLink.JRun] asks is not shown.  No implementation is named here.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync TRUnits TRSpots TRRelay TRLink TRLinks TRMade1 TROrigin QARead QABound HFClientConn HFServerConn HFConn.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import PairLined ConnSide PledgeSame.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** Two accounts of the same facts are the same to [Same_seen]. *)
Lemma seen_ext r cc sc F F' c t : (forall k f, F k f <-> F' k f) -> Same_seen r cc sc F c t -> Same_seen r cc sc F' c t.
Proof.
  intros E Q. assert (Br : forall w i a z g fin k, Broke F' k w i a z g fin <-> Broke F k w i a z g fin) by (intros; unfold Broke; setoid_rewrite E; reflexivity).
  assert (St : forall j q, Stands F' c j q <-> Stands F c j q) by (intros; unfold Stands; setoid_rewrite E; reflexivity).
  destruct Q. constructor; unfold In_put, Unasked_c, Used_c, Loose_c, Unasked_c, In_put in *; try setoid_rewrite Br; try setoid_rewrite St; try setoid_rewrite <- E; assumption.
Qed.

Section TWO.
Variables (rd ru : QARead.rule) (cd cu : HFClientConn.ccfg) (sd su : HFServerConn.scfg).
Hypotheses (Sd : QABound.Solid rd) (Su : QABound.Solid ru).
(** An account of the connection of the client, and one of each to an origin. *)
Variables (F : nat -> cfact -> Prop) (E : nat -> nat -> cfact -> Prop) (d : conn) (cn : nat -> conn).
Hypotheses (L : Lined F) (Le : forall u, Lined (E u)).
Hypotheses (Wd : Firm F d) (Wu : forall u, Firm (E u) (cn u)).
Variables (A : TRRelay.side way unit) (B : nat -> TRRelay.side way unit).
Hypotheses (Ea : A = conn_side F d) (Eb : forall u, B u = conn_side (E u) (cn u)).
Variables (td : list TRMade1.rev1) (tu : nat -> list TRMade1.rev1).
Hypothesis Rd : exists b, TRMade1.RRun rd cd sd td b.
Hypothesis Ru : forall u, exists b, TRMade1.RRun ru cu su (tu u) b.
Hypothesis Qd : Same_seen rd cd sd F d td.
Hypothesis Qu : forall u, Same_seen ru cu su (E u) (cn u) (tu u).
Variables (snt : nat -> nat -> TROrigin.Origin nat -> Prop) (drew : unit -> nat -> nat -> unit -> nat -> Prop).
Local Abbreviation A' := (TRLinks.pledge1 rd cd sd td).
Local Abbreviation B' := (fun u => TRLinks.pledge1 ru cu su (tu u)).
Hypothesis Sh : forall u q j i, TRRelay.s_deeds (B u) (TRDesync.Asked q j) -> snt u j (TROrigin.ClientRequest i) -> exists a, TRRelay.s_deeds A (TRDesync.Asked a i).
Lemma shown' u q j i : TRRelay.s_deeds (B' u) (TRDesync.Asked q j) -> snt u j (TROrigin.ClientRequest i) -> exists a, TRRelay.s_deeds A' (TRDesync.Asked a i).
Proof.
  intros H S. rewrite Ea in Sh. setoid_rewrite Eb in Sh. apply (b_asked ru cu su (tu u)) in H as (y & N & _). destruct (Sh u _ j i (a_asked _ _ _ _ _ _ (Qu u) _ _ N) S) as (a & H). destruct (asked_a _ _ _ _ _ _ Qd _ _ H) as (y' & N' & _). eexists. apply (b_asked rd cd sd td). eauto.
Qed.
Lemma loud G l : TRDesync.D_message (Conn_deeds G l) -> TRRelay.Desync_on (conn_side G l).
Proof. intros D. unfold TRRelay.Desync_on. apply (TRSpots.spots_desync _ _ _ _ (a_all G l)). left. apply TRUnits.desync_u_is. left. left. exact D. Qed.
(** IV1270 *)
Theorem same_relay : TRRelay.Relay_desync A B snt drew <-> TRRelay.Relay_desync A' B' snt drew.
Proof.
  destruct Rd as (bd & Rd1). assert (Fu' : forall u, TRRelay.Fair (B' u)) by (intros u; destruct (Ru u) as (b & R); exact (TRLinks.fair1p _ _ _ Su _ _ R)).
  assert (fa : TRRelay.Fair A) by (rewrite Ea; exact (conn_fair F d L Wd)). assert (fb : forall u, TRRelay.Fair (B u)) by (intros u; rewrite Eb; exact (conn_fair (E u) (cn u) (Le u) (Wu u))).
  rewrite (TRRelay.relay_is A B snt fa fb Sh drew), (TRRelay.relay_is A' B' snt (TRLinks.fair1p _ _ _ Sd _ _ Rd1) Fu' shown' drew).
  assert (V0 : TRRelay.Desync_on A <-> TRRelay.Desync_on A') by (rewrite Ea; exact (same_verdict rd cd sd F d td Sd bd Rd1 Qd)). assert (V : forall u, TRRelay.Desync_on (B u) <-> TRRelay.Desync_on (B' u)) by (intros u; rewrite Eb; destruct (Ru u) as (b & R); exact (same_verdict ru cu su (E u) (cn u) (tu u) Su b R (Qu u))).
  split; (intros [D|[(u & D)|(x & p & q & i & u & y & p' & Fo & As & Dr & H)]]; [left; apply V0; exact D|right; left; exists u; apply V; exact D|]); destruct x, y; rewrite ?Eb in H; rewrite ?Ea in Fo, As.
  - right. right. destruct (same_made rd cd sd F d td Sd bd Rd1 Qd _ _ _ Fo As) as (q1 & Fo1 & As1). exists tt, p, q1, i, u, tt, p'. repeat (split; [assumption|]). destruct H as [N|(q2 & j & o & Fo2 & As2 & S & Ne)]; [left; exact (proj1 (ss_none _ _ _ _ _ _ (Qu u) p') N)|right].
    destruct (Ru u) as (b & R). destruct (same_made ru cu su (E u) (cn u) (tu u) Su b R (Qu u) _ _ _ Fo2 As2) as (q3 & Fo3 & As3). exists q3, j, o. auto.
  - destruct (made_same rd cd sd F d td Sd bd Rd1 Qd _ _ _ Fo As) as [(q1 & Fo1 & As1)|D]; [|left; rewrite Ea; exact (loud F d D)]. destruct H as [N|(q2 & j & o & Fo2 & As2 & S & Ne)].
    + right. right. exists tt, p, q1, i, u, tt, p'. rewrite Ea, Eb. repeat (split; [assumption|]). left. exact (proj2 (ss_none _ _ _ _ _ _ (Qu u) p') N).
    + destruct (Ru u) as (b & R). destruct (made_same ru cu su (E u) (cn u) (tu u) Su b R (Qu u) _ _ _ Fo2 As2) as [(q3 & Fo3 & As3)|D]; [|right; left; exists u; rewrite Eb; exact (loud (E u) (cn u) D)].
      right. right. exists tt, p, q1, i, u, tt, p'. rewrite Ea, Eb. repeat (split; [assumption|]). right. exists q3, j, o. auto.
Qed.
End TWO.
