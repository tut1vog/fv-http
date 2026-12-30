(** * IV1247, IV1248 (file ConnRun): the connections of an implementation, as
      SD 2.1 takes them

    [TRLink.engine] is a kind of connection: its events, the lists of them
    that are executions, and what is read off each.  Here the events are the
    states that the implementation goes through, each with the name of the
    connection that is looked at; an execution is what the steps of the
    implementation allow, and what is read off is [ConnSide.conn_side] of all
    that was said at the moments until then.

    Which request a response was made for, what an octet was taken from, or
    whether any of it is right, is not among the conditions on an execution
    ([Goes_on]).  A wrong taking or a wrong sending is an execution of
    [TRLink.JRun] too ([LinkWit]).

    - [conn_engine], [conn_lawful] (IV1247): the engine, and that it has all
      that [TRLink.Lawful] asks.  So [TRLink] and [TRLinkDuty] can be used
      with it on either side of an intermediary, or both;
    - [engine_quiet]: nothing is wrong on one such connection by itself;
    - [bound_settled] (IV1248): the end that a server holds for a request is
      settled.  In each execution that goes on from there, that request is
      taken whole to that end or not at all, and no other end is ever held.
      This is what [TRPledge.Pledged] asks of a pledge.

    No implementation is named here: [says], [first], [next] and [allowed]
    are its states, and what is asked of them is in the hypotheses.  No
    axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync TRRelay TRLink.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import PairLined ConnSide.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma empty_grows {L X} (s s' : TRRelay.side L X) : (forall f, ~ TRRelay.s_facts s f) -> (forall d, ~ TRRelay.s_deeds s d) -> (forall x p n, ~ TRRelay.s_takes s x p n) -> (forall x p q, ~ TRRelay.s_for s x p q) -> (forall x p, ~ TRRelay.s_none s x p) ->
  (forall l p n, ~ TRRelay.s_took s l p n) -> (forall l p, ~ TRRelay.s_unsent s l p) -> TRLink.Grows s s'.
Proof. intros A B C D E G H. constructor; intros; exfalso; first [eapply A; eassumption|eapply B; eassumption|eapply C; eassumption|eapply D; eassumption|eapply E; eassumption|eapply G; eassumption|eapply H; eassumption]. Qed.

Section RUN.
Variable S : Type.
Variables (says : S -> cfact -> Prop) (first : S -> Prop) (next : S -> S -> Prop) (allowed : S -> Prop).
(** What was said, and when. *)
Definition told (l : list S) (k : nat) (f : cfact) : Prop := exists s, nth_error l k = Some s /\ says s f.
Record Goes_on (l : list S) : Prop := mkGoesOn {
  go_first : forall s, nth_error l 0 = Some s -> first s;
  go_next : forall k s s', nth_error l k = Some s -> nth_error l (Datatypes.S k) = Some s' -> next s s';
  go_in : forall s, In s l -> allowed s }.
Lemma nth_app {T : Type} (l l' : list T) k x : nth_error l k = Some x -> nth_error (l ++ l') k = Some x.
Proof. intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.
Lemma goes_front l l' : Goes_on (l ++ l') -> Goes_on l.
Proof. intros [A B C]. constructor; [intros s E; apply A; exact (nth_app _ _ _ _ E)|intros k s s' E E'; exact (B k s s' (nth_app _ _ _ _ E) (nth_app _ _ _ _ E'))|intros s I; apply C, in_or_app; auto]. Qed.
Lemma goes_none : Goes_on []. Proof. constructor; [discriminate|intros [|k]; discriminate|intros s []]. Qed.
Lemma told_goes l l' : Goes (told l) (told (l ++ l')).
Proof.
  split; [intros k f (s & E & X); exists s; split; [exact (nth_app _ _ _ _ E)|exact X]|]. intros k f g (s & E & _) (s' & E' & X). rewrite (nth_app _ _ _ _ E) in E'. injection E' as <-. exists s. auto.
Qed.
Lemma told_none k f : ~ told [] k f. Proof. intros (s & E & _). destruct k; discriminate E. Qed.

Variable ok : conn -> Prop.
Definition conn_of (t : list (conn * S)) : conn := match t with (c, _) :: _ => c | [] => Down end.
Definition states (t : list (conn * S)) : list S := map snd t.
Definition conn_run (t : list (conn * S)) : Prop := Goes_on (states t) /\ forall e, In e t -> fst e = conn_of t /\ ok (fst e).
Definition read_side (t : list (conn * S)) : TRRelay.side way unit := conn_side (told (states t)) (conn_of t).
Definition conn_engine : TRLink.engine := TRLink.Engine (conn * S) way unit conn_run (fun _ => True) read_side
  (fun t _ p => exists k, told (states t) k (Arrived (Line (conn_of t) ToClient) (Datatypes.S p))) (conn * S) (fun t => t) conn_run.

Hypothesis Lin : forall l, Goes_on l -> Lined (told l).
Hypothesis Fir : forall l c, Goes_on l -> ok c -> Firm (told l) c.
Hypothesis Dask : forall s c j, (exists a z, says s (Put (Line c ToServer) j a z Complete true)) \/ ~ exists a z, says s (Put (Line c ToServer) j a z Complete true).
Hypothesis Dgen : forall s l n, says s (Generated l n) \/ ~ says s (Generated l n).

Lemma ever_dec (l : list S) (Q : S -> Prop) : (forall s, Q s \/ ~ Q s) -> (exists k s, nth_error l k = Some s /\ Q s) \/ ~ exists k s, nth_error l k = Some s /\ Q s.
Proof.
  intros D. induction l as [|a l IH]; [right; intros ([|k] & s & E & _); discriminate E|]. destruct (D a) as [Y|N]; [left; exists 0, a; auto|]. destruct IH as [(k & s & E & Y)|N']; [left; exists (Datatypes.S k), s; auto|].
  right. intros ([|k] & s & E & Y); [injection E as ->; exact (N Y)|exact (N' (ex_intro _ k (ex_intro _ s (conj E Y))))].
Qed.
Lemma conn_app t t' : t <> [] -> conn_of (t ++ t') = conn_of t. Proof. destruct t as [|[c s] t]; [congruence|reflexivity]. Qed.
Lemma states_app t t' : states (t ++ t') = states t ++ states t'. Proof. apply map_app. Qed.
Lemma run_front t t' : conn_run (t ++ t') -> conn_run t.
Proof.
  intros (A & B). rewrite states_app in A. split; [exact (goes_front _ _ A)|]. intros e I. destruct (B e (in_or_app _ _ _ (or_introl I))) as (X & Y). split; [|exact Y]. rewrite X. apply conn_app. intros ->. destruct I.
Qed.
Lemma run_ok t : conn_run t -> t = [] \/ ok (conn_of t).
Proof. intros (_ & B). destruct t as [|[c s] t]; [left; reflexivity|right]. exact (proj2 (B _ (or_introl eq_refl))). Qed.
Lemma none_grows s' : TRLink.Grows (read_side []) s'.
Proof.
  pose proof told_none as N. apply empty_grows; cbn [read_side conn_side TRRelay.s_facts TRRelay.s_deeds TRRelay.s_takes TRRelay.s_for TRRelay.s_none TRRelay.s_took TRRelay.s_unsent states map conn_of].
  - intros f H. destruct H; eapply N; first [eassumption|exact (proj1 H)].
  - intros f H. destruct H; eapply N; first [eassumption|exact (proj1 H)].
  - intros x p n (k & i & a & z & g & fin & H & _). eapply N; eassumption.
  - intros x p q (k & i & j & a & _ & H & _). eapply N; eassumption.
  - intros x p (k & i & (a & z & g & fin & H & _) & _). eapply N; eassumption.
  - intros [] p n; cbn; [intros (k & a & z & g & fin & H & _)|intros (k & i & a & z & g & fin & H & _)]; eapply N; eassumption.
  - intros l p (k & H & _). eapply N; eassumption.
Qed.
Lemma side_grows t t' : TRLink.Grows (read_side t) (read_side (t ++ t')).
Proof. destruct t as [|e t]; [apply none_grows|]. unfold read_side. rewrite states_app, conn_app by discriminate. apply conn_grows, told_goes. Qed.
Lemma side_lined t : conn_run t -> t <> [] -> Lined (told (states t)) /\ Firm (told (states t)) (conn_of t).
Proof. intros R N. pose proof (proj1 R) as G. split; [exact (Lin _ G)|]. apply Fir; [exact G|]. destruct (run_ok _ R); [contradiction|assumption]. Qed.
Lemma firm_none c : Firm (told []) c.
Proof. constructor; intros; exfalso; eapply told_none; eassumption. Qed.
Lemma side_ready t : conn_run t -> Lined (told (states t)) /\ Firm (told (states t)) (conn_of t).
Proof. intros R. destruct t as [|e t]; [split; [exact (Lin _ goes_none)|apply firm_none]|]. apply side_lined; [exact R|discriminate]. Qed.
Theorem engine_quiet t : conn_run t -> ~ TRRelay.Desync_on (read_side t).
Proof. intros R. destruct (side_ready _ R) as (A & B). exact (conn_right _ _ A B). Qed.
Lemma asked_is t j : TRLink.Is_asked (read_side t) j <-> exists k a z, told (states t) k (Put (Line (conn_of t) ToServer) j a z Complete true).
Proof.
  split; [intros (q & H); destruct (asked_put _ _ _ _ H) as (k & a & z & _ & P); eauto|]. intros (k & a & z & P). eexists. exact (CD_asked _ _ _ _ _ _ P).
Qed.
Lemma made_is t x p : conn_run t -> (TRLink.Is_made (read_side t) x p <-> exists k, told (states t) k (Generated (Line (conn_of t) ToClient) (Datatypes.S p))).
Proof.
  intros R. destruct (side_ready _ R) as (A & B). rewrite <- (made_gen _ _ A B). destruct x. split; [|intros (q & H); left; exists q; exact H]. intros [H|H]; [exact H|destruct (unasked_no _ _ A _ H)].
Qed.
(** IV1247 *)
Theorem conn_lawful : TRLink.Lawful conn_engine.
Proof.
  constructor; cbn [conn_engine TRLink.g_ev TRLink.g_L TRLink.g_X TRLink.g_run TRLink.g_good TRLink.g_side TRLink.g_came TRLink.g_base TRLink.g_conn TRLink.g_base_run].
  - split; [exact goes_none|intros e []].
  - intros j H. apply asked_is in H as (k & a & z & H). exact (told_none _ _ H).
  - intros x p H. apply made_is in H as (k & H); [exact (told_none _ _ H)|]. split; [exact goes_none|intros e []].
  - exact run_front.
  - auto.
  - intros t R _. destruct (side_ready _ R) as (A & B). exact (conn_fair _ _ A B).
  - intros t t' _. apply side_grows.
  - intros t j _. rewrite asked_is. destruct (ever_dec (states t) _ (fun s => Dask s (conn_of t) j)) as [(k & s & E & a & z & P)|N]; [left; exists k, a, z, s; auto|right]. intros (k & a & z & s & E & P). apply N. eauto 6.
  - intros t x p R. rewrite (made_is _ _ _ R). destruct (ever_dec (states t) _ (fun s => Dgen s (Line (conn_of t) ToClient) (Datatypes.S p))) as [(k & s & E & P)|N]; [left; exists k, s; auto|right]. intros (k & s & E & P). apply N. eauto.
  - intros t x p R _ _ (k & A). apply (made_is _ _ _ R). exists k. exact (li_made _ (proj1 (side_ready _ R)) _ _ _ A).
  - intros t t' _ p _ (k & A). exists k. destruct t as [|e t]; [destruct (told_none _ _ A)|]. rewrite states_app, conn_app by discriminate. exact (proj1 (told_goes _ _) _ _ A).
  - intros t t' R _ D. exfalso. pose proof (run_front _ _ R) as R0. destruct (side_ready _ R0) as (A & B). exact (conn_quiet _ _ A B D).
  - auto.
  - reflexivity.
  - intros t e _ R. exists [e]. auto.
Qed.
(** IV1248 *)
Theorem bound_settled t t' k i a z : conn_run (t ++ t') -> t <> [] -> told (states t) k (Decided (Line (conn_of t) ToServer) i a z) -> forall k', 
  (forall a' z' fin, told (states (t ++ t')) k' (Got (Line (conn_of t) ToServer) i a' z' Complete fin) -> a' = a /\ z' = z) /\ (forall a' z', told (states (t ++ t')) k' (Decided (Line (conn_of t) ToServer) i a' z') -> a' = a /\ z' = z) /\
  forall a' z' g fin, told (states (t ++ t')) k' (Got (Line (conn_of t) ToServer) i a' z' g fin) -> a' = a /\ z' <= z.
Proof.
  intros R N D k'. destruct (side_lined _ R) as (A & B); [destruct t; [congruence|discriminate]|]. rewrite conn_app in B by exact N. rewrite states_app in *. apply (proj1 (told_goes _ (states t'))) in D. destruct (fm_bound _ _ B _ _ _ _ D) as (k1 & P).
  assert (Ge : forall a' z' g fin, told (states t ++ states t') k' (Got (Line (conn_of t) ToServer) i a' z' g fin) -> a' = a /\ z' <= z /\ (g = Complete -> z' = z)).
  { intros a' z' g fin G. destruct (fm_read _ _ B _ _ _ _ _ _ G) as (z1 & P1 & Le & _ & Ew). destruct (ask_one _ _ A _ _ _ _ _ _ _ P P1) as (<- & <-). auto. }
  split; [intros a' z' fin G; destruct (Ge _ _ _ _ G) as (X & _ & Y); auto|]. split; [|intros a' z' g fin G; destruct (Ge _ _ _ _ G) as (X & Y & _); auto].
  intros a' z' D'. destruct (fm_bound _ _ B _ _ _ _ D') as (k2 & P'). destruct (ask_one _ _ A _ _ _ _ _ _ _ P P') as (<- & <-). auto.
Qed.
End RUN.
