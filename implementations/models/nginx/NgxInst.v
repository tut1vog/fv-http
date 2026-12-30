(** * DELTA52, DELTA-F09: a request number, and a request that is there

    [NgxEnds] speaks of the *place* [i] in the order of requests.  A place is
    open, or closed for good, also if no request was ever begun there.  So
    from [OriginRequestAbandoned] it does not follow that the origin had a
    request which it abandoned.  Here is the difference.

    [OriginRequestStarted]: nginx made an object for request [i] and took its
    first octets ([NgxFacts.begun]).  Then
    - [RequestNotStarted], [RequestActive], [RequestCompleted],
      [RequestAbandoned]: the state of the request, not of the place;
    - [one_state]: of the four exactly one holds, of each number in each state;
    - [completed_started]: a request that was read to its end was begun;
    - [started_stays], [abandoned_for_good], [completed_for_good];
    - [next_state]: which state follows on which: a request is never abandoned
      without having been active, and does not go back;
    - [never_started]: where the connection is over and no request was begun,
      none will be: this is what is left of [OriginRequestAbandoned] there;
    - [response_started]: each response, a refusal too, is for a request that
      was begun.  The other way is not so.

    That the sender has a request [i] does not give that the receiver has one:
    [OriginRequestStarted] is only on the origin's own state.  A fact on a
    request at the receiver needs it as a premise.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition OriginRequestStarted (s : st) (i : nat) : Prop := i < length (begun s).
Definition RequestNotStarted (s : st) (i : nat) : Prop := ~ OriginRequestStarted s i.
Definition RequestActive (s : st) (i : nat) : Prop := OriginRequestStarted s i /\ OriginRequestOpen s i.
Definition RequestCompleted (s : st) (i : nat) : Prop := OriginRequestStarted s i /\ OriginRequestCompleted s i.
Definition RequestAbandoned (s : st) (i : nat) : Prop := OriginRequestStarted s i /\ OriginRequestAbandoned s i.

(** The number is a place: requests that were read whole, and perhaps one. *)
Lemma started_iff s i : OriginRequestStarted s i <-> i < length (s_lives s) \/ (i = length (s_lives s) /\ exists o, s_cur s = Some o /\ o_left o = true).
Proof.
  unfold OriginRequestStarted, begun. rewrite length_app, length_map. destruct (s_cur s) as [o|]; [destruct (o_left o) eqn:L|]; cbn [length].
  - split; [intros H; destruct (Nat.eq_dec i (length (s_lives s))); [right; eauto|left; lia]|intros [H|(-> & _)]; lia].
  - split; [lia|]. intros [H|(-> & o1 & [= <-] & H)]; [lia|congruence].
  - split; [lia|]. intros [H|(-> & o1 & H & _)]; [lia|discriminate H].
Qed.
Theorem completed_started s i : OriginRequestCompleted s i -> OriginRequestStarted s i.
Proof. intros [C|(-> & o & v & E & L & _)]; apply started_iff; [auto|right; eauto]. Qed.
Theorem one_state s i :
  (RequestNotStarted s i /\ ~ RequestActive s i /\ ~ RequestCompleted s i /\ ~ RequestAbandoned s i) \/ (~ RequestNotStarted s i /\ RequestActive s i /\ ~ RequestCompleted s i /\ ~ RequestAbandoned s i) \/
  (~ RequestNotStarted s i /\ ~ RequestActive s i /\ RequestCompleted s i /\ ~ RequestAbandoned s i) \/ (~ RequestNotStarted s i /\ ~ RequestActive s i /\ ~ RequestCompleted s i /\ RequestAbandoned s i).
Proof.
  unfold RequestNotStarted, RequestActive, RequestCompleted, RequestAbandoned. destruct (lt_dec i (length (begun s))) as [H|H]; fold (OriginRequestStarted s i) in H; [|tauto]. pose proof (one_end s i). tauto.
Qed.
(** The place and the request agree where the request is there. *)
Theorem of_place s i : (OriginRequestCompleted s i <-> RequestCompleted s i) /\ (OriginRequestAbandoned s i <-> RequestAbandoned s i \/ (RequestNotStarted s i /\ Over s)) /\ (OriginRequestOpen s i <-> RequestActive s i \/ (RequestNotStarted s i /\ ~ Over s)).
Proof.
  unfold RequestNotStarted, RequestActive, RequestCompleted, RequestAbandoned, OriginRequestAbandoned, OriginRequestOpen. pose proof (completed_started s i) as C.
  destruct (lt_dec i (length (begun s))) as [H|H]; fold (OriginRequestStarted s i) in H; tauto.
Qed.

Section WIDE.
Variables (cd : code) (base : st -> st -> Prop).
Hypothesis Base : forall s s', base s s' -> side cd s s' \/ exists h b u, answer h b u s s'.
Local Abbreviation Wide := (wide cd base).
Theorem started_stays s s' i : Wide s s' -> OriginRequestStarted s i -> OriginRequestStarted s' i.
Proof. intros S H. unfold OriginRequestStarted in *. pose proof (more_len _ _ (on_begun _ _ (wide_onward _ _ Base _ _ S))). lia. Qed.
Theorem completed_for_good s s' i : Wide s s' -> RequestCompleted s i -> RequestCompleted s' i.
Proof. intros S (A & C). split; [exact (started_stays _ _ _ S A)|exact (completed_stays _ _ Base _ _ _ S C)]. Qed.
Theorem abandoned_for_good s s' i : Wide s s' -> RequestAbandoned s i -> RequestAbandoned s' i.
Proof. intros S (A & C). split; [exact (started_stays _ _ _ S A)|exact (abandoned_stays _ _ Base _ _ _ S C)]. Qed.
(** Behind the end no request begins. *)
Lemma over_begun s s' : Wide s s' -> Over s -> length (begun s') = length (begun s).
Proof.
  intros S O. destruct (over_stays _ _ Base _ _ S O) as (_ & Q). pose proof (more_len _ _ (on_begun _ _ (wide_onward _ _ Base _ _ S))) as G. unfold begun in *. rewrite Q in *. rewrite !length_app in *. rewrite !length_map in *.
  enough (H : (exists o, s_cur s' = Some o /\ o_left o = true) -> exists o, s_cur s = Some o /\ o_left o = true).
  { destruct (s_cur s') as [o'|]; [destruct (o_left o') eqn:L'|]; cbn [length] in *; try (destruct (s_cur s) as [o|]; [destruct (o_left o)|]; cbn [length] in *; lia).
    destruct (H ltac:(eauto)) as (o & E & L). rewrite E, L in *. reflexivity. }
  clear G. intros (o' & E' & L'). destruct S as [B|L|a b _ _ _ _ _ ->]; [destruct (Base _ _ B) as [S|(h & b & u & A)]| |exists o'; auto].
  - destruct S; cbn [s_cur s_ctl s_shut] in *; try (injection E' as <-); cbn [o_left] in *; try discriminate; try (eexists; split; [first [reflexivity|eassumption]|assumption]).
    all: try (eexists; split; [reflexivity|reflexivity]).
    exfalso. unfold Over in O. cbn in O. subst. destruct O as [O|[O|(o & O & _)]]; discriminate O.
  - destruct A. subst a. cbn in *. injection E' as <-. eexists. split; [reflexivity|exact L'].
  - destruct L; cbn in *; eexists; split; reflexivity.
Qed.
Theorem never_started s s' i : Wide s s' -> RequestNotStarted s i /\ Over s -> RequestNotStarted s' i /\ Over s'.
Proof. intros S (N & O). split; [|exact (proj1 (over_stays _ _ Base _ _ S O))]. unfold RequestNotStarted, OriginRequestStarted in *. rewrite (over_begun _ _ S O). exact N. Qed.
(** A request is not abandoned in the step in which it is begun. *)
Theorem next_state s s' i : Wide s s' ->
  (RequestNotStarted s i -> RequestNotStarted s' i \/ RequestActive s' i) /\ (RequestActive s i -> ~ RequestNotStarted s' i) /\ (RequestCompleted s i -> RequestCompleted s' i) /\ (RequestAbandoned s i -> RequestAbandoned s' i).
Proof.
  intros S. split; [|split; [intros (A & _) N; exact (N (started_stays _ _ _ S A))|split; [exact (completed_for_good _ _ _ S)|exact (abandoned_for_good _ _ _ S)]]].
  intros N. destruct (over_dec s) as [O|O]; [left; exact (proj1 (never_started _ _ _ S (conj N O)))|]. destruct (lt_dec i (length (begun s'))) as [H|H]; [right|left; exact H].
  assert (New : exists o c, s_cur s' = Some o /\ o_left o = true /\ c_ph (o_c o) = PLine c /\ s_ctl s' = c0 /\ s_shut s' = false /\ i = length (s_lives s')).
  { unfold RequestNotStarted in N. rewrite started_iff in N. fold (OriginRequestStarted s' i) in H. rewrite started_iff in H. destruct S as [B|L|a b _ _ _ _ _ ->]; [destruct (Base _ _ B) as [S|(h & b & u & A)]| |exfalso; tauto].
    - destruct S; cbn [s_cur s_ctl s_shut s_lives] in *;
        try (exfalso; apply N; destruct H as [H|(Hi & o1 & E1 & L1)]; [left; exact H|right; split; [exact Hi|]; first [injection E1 as <-; cbn [o_left] in *; first [discriminate L1|eexists; split; [reflexivity|first [exact L1|reflexivity]]]|discriminate E1|exists o1; auto]]; fail).
      + destruct (starts_line _ _ _ _ H0) as (c & P). subst. destruct H as [H|(Hi & _)]; [exfalso; tauto|]. eexists. exists c. split; [reflexivity|]. cbn. repeat (split; [first [reflexivity|exact P]|]). exact Hi.
      + exfalso. apply N. destruct H as [H|(Hi & o1 & [= <-] & L1)]; [|discriminate L1]. rewrite length_app in H. cbn in H. destruct (Nat.eq_dec i (length ls)) as [->|Ne]; [right; split; [reflexivity|]; eexists; split; reflexivity|left; lia].
    - exfalso. apply N. destruct A. subst a. cbn in *. destruct H as [H|(Hi & o1 & [= <-] & L1)]; [left; exact H|right; split; [exact Hi|]; eexists; split; [reflexivity|exact L1]].
    - exfalso. apply N. destruct L; cbn in *; (destruct H as [H|(Hi & _)]; [left; exact H|right; split; [exact Hi|]; eexists; split; reflexivity]). }
  split; [exact H|]. destruct New as (o & c & E & L & P & K & Sh & ->). split.
  - intros [X|(_ & o1 & v & E1 & _ & P1)]; [lia|]. rewrite E in E1. injection E1 as <-. congruence.
  - unfold Over. rewrite Sh, K. cbn. intros [X|[X|(o1 & E1 & _ & [X|(e & P1 & _)])]]; try discriminate X. rewrite E in E1. injection E1 as <-. congruence.
Qed.
(** Each response is for a request that was begun. *)
Lemma now_started s o : s_cur s = Some o -> (o_left o = false -> s_lives s <> []) -> OriginRequestStarted s (now s).
Proof. intros E N. apply started_iff. unfold now. rewrite E. destruct (o_left o) eqn:L; [right; eauto|left]. destruct (s_lives s); [destruct (N eq_refl eq_refl)|cbn; lia]. Qed.
Theorem response_started s : wide_run cd base s -> (forall e, In e (s_resp s) -> OriginRequestStarted s (e_no e)) /\ forall o, s_cur s = Some o -> o_left o = false -> s_lives s <> [].
Proof.
  induction 1 as [|s s' _ (A & Lv) S]; [split; [intros e []|discriminate]|]. pose proof (fun i => started_stays _ _ i S) as St.
  assert (Old : s_resp s' = s_resp s -> forall e, In e (s_resp s') -> OriginRequestStarted s' (e_no e)) by (intros -> e I; exact (St _ (A e I))).
  assert (New : forall e o, s_resp s' = s_resp s ++ [e] -> e_no e = now s -> s_cur s = Some o -> forall e, In e (s_resp s') -> OriginRequestStarted s' (e_no e)).
  { intros e o E Q Eo e1 I. rewrite E in I. apply in_app_or in I as [I|[<-|[]]]; [exact (St _ (A _ I))|]. rewrite Q. apply St. exact (now_started _ _ Eo (Lv _ Eo)). }
  destruct S as [B|L|a b _ _ _ _ _ ->]; [destruct (Base _ _ B) as [S|(h & b & u & An)]| |split; [exact (Old eq_refl)|exact Lv]].
  - split.
    + destruct S; try exact (Old eq_refl). refine (New _ _ eq_refl eq_refl eq_refl).
    + destruct S; cbn [s_cur s_lives] in *; intros o1 E1 L1; try discriminate E1; try (injection E1 as <-); cbn [o_left] in *; try discriminate L1; try exact (Lv _ eq_refl L1); try exact (Lv _ E1 L1).
      destruct ls; discriminate.
  - destruct An. subst a. split; [exact (New _ _ eq_refl eq_refl eq_refl)|]. intros o1 [= <-] L1. exact (Lv _ eq_refl L1).
  - destruct L; (split; [exact (New _ _ eq_refl eq_refl eq_refl)|]); intros o1 [= <-] L1; discriminate L1.
Qed.
End WIDE.
