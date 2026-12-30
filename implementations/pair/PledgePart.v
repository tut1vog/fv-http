(** * IV1312, IV1313 (file PledgePart): what [TRLinks.pledge1] has no word
      for, a response that is used before it is all there

    [TRMade1.RTake p n], the use of an octet of an HTTP/1.1 response, may only
    follow when the client has filed a response in which the octet is, that
    is, when it has read one to its end ([TRMade1.Filed_as]).  Of HTTP/2 less
    is asked: there [TRMade2.RTake] may follow when the frame with the octet
    has come.  A client that passes the content on while it comes uses octets
    of a response that is not over, and may never be: the connection can break.

    - [used_filed] (IV1312): if an account and an execution of [RRun] have
      seen the same ([PledgeSame.Same_seen]), each octet that is used is in a
      response that the client read to its end;
    - [used_written]: and this does not hang on [Same_seen]: in an execution
      in which [pledge1] finds no desync, an octet that is used is of a
      response that is all written, if its text says where it ends;
    - [part_blind] (IV1313): an account of one connection with two requests:
      the response to the first breaks off, and the client used what it had
      of it for the second.  By [conn_side] that is a desync, and no execution
      of [RRun], with any rule of reading, has seen the same.

    So the second step of IV-O605 can not be done for these connections with
    [pledge1] as it is.  The account of [part_blind] is written down, and is
    not that of a program.  No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync TRUnits TRSpots TRRelay TRLinks TRMade1 TRHop TRShape HFXRun QABound.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import ConnSide PledgeSame.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section ANY.
Variables (r : FvHttp.QARead.rule) (cc : FvHttp.HFClientConn.ccfg) (sc : FvHttp.HFServerConn.scfg).
(** IV1312 *)
Theorem used_filed F c t b : M.RRun r cc sc t b -> Same_seen r cc sc F c t -> forall p n, Used_c F c tt p n ->
  exists k i a z f, F k (Got (Line c ToClient) i a z Complete f) /\ a <= p < z.
Proof.
  intros R Q p n U. apply (ss_used _ _ _ _ _ _ Q) in U. destruct (M.takes_ok _ _ _ _ _ _ _ R U) as ((i & a & z & f & s & I & L) & _).
  destruct (ss_file _ _ _ _ _ _ Q _ _ _ _ _ I ltac:(lia)) as (k & j & G). exists k, j, a, z, f. auto.
Qed.
Theorem used_written t b : FvHttp.QABound.Solid r -> M.RRun r cc sc t b -> ~ TRRelay.Desync_on (FvHttp.TRLinks.pledge1 r cc sc t) -> forall p n, M.Takes t p n ->
  exists g l s, In (g, l, s) (Hp.gives_ (M.conn t)) /\ E.ri_at g <= p < Hp.stop g /\ (Hp.Framed g -> Hp.stop g <= Hp.wrote_ (M.conn t)).
Proof.
  intros So R N p n U. pose proof (M.shape_ _ _ _ So _ _ R) as Sh. destruct (M.takes_ok _ _ _ _ _ _ _ R U) as ((i & a & z & f & s' & If & L) & _).
  destruct (TRShape.h_file _ Sh _ _ _ _ _ If) as (_ & Lz). assert (At : exists g l s, In (g, l, s) (Hp.gives_ (M.conn t)) /\ E.ri_at g <= p < Hp.stop g) by (exact (TRShape.sh_at M.no_for _ Sh p ltac:(lia))). destruct At as (g & l & s & Ig & Lg). exists g, l, s. split; [exact Ig|]. split; [exact Lg|]. intros Fr.
  assert (Sa : TRSpots.plain (T.Put false (E.ri_at g) (Hp.stop g) T.Over)) by exact I. assert (Sb : TRSpots.plain (T.Got false a z true)) by exact I.
  pose proof (proj2 (b_plain r cc sc t _ Sa) (or_introl (T.H_reply _ _ _ _ Ig Fr))) as P. pose proof (proj2 (b_plain r cc sc t _ Sb) (or_introl (T.H_read _ _ _ _ _ _ If ltac:(lia)))) as G.
  destruct (Nat.le_gt_cases (Hp.stop g) z) as [Q|Q]; [lia|exfalso; apply N].
  unfold TRRelay.Desync_on. rewrite (TRSpots.spots_desync _ _ _ _ (b_all r cc sc t)), TRUnits.desync_u_is. left. left. left.
  destruct (Nat.lt_trichotomy (E.ri_at g) a) as [Ne|[Eq|Ne]].
  - refine (T.DM_inside _ _ _ _ _ _ _ _ P G _). lia.
  - rewrite <- Eq in G. exact (T.DM_short _ _ _ _ _ _ P G Q).
  - refine (T.DM_across _ _ _ _ _ _ _ _ P G _ _); lia.
Qed.
End ANY.

(** ** An account that shows it *)
(** Two requests of ten octets, both read.  The response to the first is given
    up after five octets, and the client, which holds them for a part of the
    response to its second request, has used them. *)
Definition part_says (_ : nat) (f : cfact) : Prop := match f with
  | Put (Line Down ToServer) i a z Complete true | Got (Line Down ToServer) i a z Complete true => i < 2 /\ a = 10 * i /\ z = 10 * i + 10
  | Put (Line Down ToClient) 0 0 30 GivenUp true => True
  | Generated (Line Down ToClient) n | Written (Line Down ToClient) n | Arrived (Line Down ToClient) n => n <= 5
  | Shuts (Line Down ToClient) => True
  | Answer Down 0 0 => True
  | Got (Line Down ToClient) 0 0 5 SoFar true => True
  | Paired Down 0 1 => True
  | _ => False end.
Lemma part_used : Used_c part_says Down tt 0 1.
Proof. exists 0, 0, 0, 5, SoFar, true. cbn. repeat split; lia. Qed.
Theorem part_desync : TRRelay.Desync_on (conn_side part_says Down).
Proof.
  unfold TRRelay.Desync_on. rewrite (TRSpots.spots_desync _ _ _ _ (a_all part_says Down)). right. exists tt, 0, 1. split; [exact part_used|]. right. exists (ToServer, 0), 0. split; [|split; [|discriminate]].
  - exists 0, 0, 0, 0. split; [exists 0, 30, GivenUp, true; cbn; split; [exact I|lia]|]. split; [exact I|]. split; [|reflexivity]. exists 0, 10, Complete, true. cbn. repeat split; lia.
  - refine (CD_asked _ _ 0 0 0 10 _). cbn. repeat split; lia.
Qed.
(** IV1313 *)
Theorem part_blind : TRRelay.Desync_on (conn_side part_says Down) /\ forall r cc sc t b, M.RRun r cc sc t b -> ~ Same_seen r cc sc part_says Down t.
Proof.
  split; [exact part_desync|]. intros r cc sc t b R Q. destruct (used_filed r cc sc _ _ _ _ R Q _ _ part_used) as (k & i & a & z & f & G & _). cbn in G. destruct i as [|i]; [|exact G]. destruct a as [|a]; [|exact G]. do 6 (destruct z as [|z]; [exact G|]). exact G.
Qed.
