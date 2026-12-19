(** * ES55-ES56 tools (file ESRetrySim): multi-step paths of the identity model

    [RStarN s h s']: a path of [ESRetry.RStep] from [s] to [s'] with its
    history [h]; [rrun_ext]: a run followed by a path is a run.

    [es_sync]: two states with the same logical requests and commits,
    and the same attempts up to their states and read sides, are joined
    by a path without retries, provided every attempt's state only
    moves forward ([ESClose.adv]), no attempt becomes committed, and no
    read side reopens.  It is the bridge used by the execution-level
    simulations ([ESRetryExec], [ESRetryConc]): one concrete step may
    change the states of several attempts at once (one delivery covers
    several requests; one close of the read side affects every request
    on the connection), and [es_sync] spells it out as single abstract
    steps. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import ESClose ESRetry.
Import ListNotations.

Lemma rstat_eq_dec (a b : rstat) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Qed.

Section Sim.
  Variables (Q Q' : Type).
  Local Abbreviation rs := (rs Q Q').
  Local Abbreviation RStep := (RStep Q Q').
  Local Abbreviation RRun := (RRun Q Q').

  Inductive RStarN : rs -> list (rs * rev Q Q') -> rs -> Prop :=
  | RN0 s : RStarN s [] s
  | RNS s h s' e s'' : RStarN s h s' -> RStep s' e s'' -> RStarN s (h ++ [(s', e)]) s''.

  Definition NoRetryH (h : list (rs * rev Q Q')) : Prop := forall x l, ~ In (x, RRetry Q Q' l) h.

  Lemma rrun_ext s h h' s' : RRun s h -> RStarN s h' s' -> RRun s' (h ++ h').
  Proof.
    intros R P. induction P as [s|s h0 s1 e s2 P IH St]; [rewrite app_nil_r; exact R|].
    rewrite app_assoc. exact (RRS _ _ _ _ _ _ (IH R) St).
  Qed.

  Lemma rstar_trans s h s' h' s'' : RStarN s h s' -> RStarN s' h' s'' -> RStarN s (h ++ h') s''.
  Proof.
    intros P P'. induction P' as [s'|s' h0 s1 e s2 P' IH St]; [rewrite app_nil_r; exact P|].
    rewrite app_assoc. exact (RNS _ _ _ _ _ (IH P) St).
  Qed.

  Lemma rstar_one s e s' : RStep s e s' -> RStarN s [(s, e)] s'.
  Proof. intros St. exact (RNS _ _ _ _ _ (RN0 s) St). Qed.

  Lemma noretry_app h h' : NoRetryH h -> NoRetryH h' -> NoRetryH (h ++ h').
  Proof. intros A B x l I. apply in_app_or in I as [I|I]; [exact (A x l I)|exact (B x l I)]. Qed.

  Lemma noretry_nil : NoRetryH [].
  Proof. intros x l []. Qed.

  Lemma noretry_one x e : (forall l, e <> RRetry Q Q' l) -> NoRetryH [(x, e)].
  Proof. intros N y l [E|[]]. injection E as _ E. exact (N l E). Qed.

  Lemma authorized_noretry P h : NoRetryH h -> Authorized Q Q' P h.
  Proof. intros N s l I. exfalso. exact (N s l I). Qed.

  (** ** Updating attempts one by one *)
  Lemma firstn_S_nth {A} (l : list A) k x : nth_error l k = Some x -> firstn (S k) l = firstn k l ++ [x].
  Proof.
    revert l. induction k as [|k IH]; intros [|y l] E; try discriminate.
    - cbn in E. injection E as ->. reflexivity.
    - change (y :: firstn (S k) l = y :: firstn k l ++ [x]). f_equal. apply IH. exact E.
  Qed.

  Lemma upd_mid {A} (l' l : list A) k x : k < length l -> length l' = length l -> nth_error l' k = Some x ->
    upd (firstn k l' ++ skipn k l) k x = firstn (S k) l' ++ skipn (S k) l.
  Proof.
    intros Lk Le E. unfold upd.
    assert (F : firstn k (firstn k l' ++ skipn k l) = firstn k l').
    { rewrite firstn_app, length_firstn. replace (k - Init.Nat.min k (length l')) with 0 by lia. rewrite firstn_O, app_nil_r.
      rewrite firstn_firstn, Nat.min_id. reflexivity. }
    assert (S1 : skipn (S k) (firstn k l' ++ skipn k l) = skipn (S k) l).
    { rewrite skipn_app, length_firstn. replace (S k - Init.Nat.min k (length l')) with 1 by lia.
      rewrite skipn_all2 by (rewrite length_firstn; lia). cbn [app]. rewrite skipn_skipn. try (f_equal; lia). }
    rewrite F, S1. rewrite (firstn_S_nth l' k x E). rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma firstn_skipn_nth {A} (l' l : list A) k j : length l' = length l ->
    nth_error (firstn k l' ++ skipn k l) j = if Nat.ltb j k then nth_error l' j else nth_error l j.
  Proof.
    intros Le. destruct (Nat.ltb_spec j k).
    - destruct (Nat.ltb_spec j (length l')).
      + rewrite nth_error_app1 by (rewrite length_firstn; lia). rewrite nth_error_firstn. destruct (Nat.ltb_spec j k); [reflexivity|lia].
      + rewrite !(proj2 (nth_error_None _ _)); try reflexivity; try lia. rewrite length_app, length_firstn, length_skipn. lia.
    - destruct (Nat.leb_spec k (length l')).
      + rewrite nth_error_app2 by (rewrite length_firstn; lia). rewrite length_firstn, nth_error_skipn. f_equal. lia.
      + rewrite !(proj2 (nth_error_None _ _)); try reflexivity; try lia. rewrite length_app, length_firstn, length_skipn. lia.
  Qed.

  Definition AttSame (P : att -> att -> Prop) (s s' : rs) : Prop :=
    rc _ _ s' = rc _ _ s /\ rk _ _ s' = rk _ _ s /\ length (ra _ _ s') = length (ra _ _ s) /\
    forall i x x', nth_error (ra _ _ s) i = Some x -> nth_error (ra _ _ s') i = Some x' -> P x x'.

  Definition AdvOK (x x' : att) : Prop :=
    a_lid x' = a_lid x /\ a_kind x' = a_kind x /\ a_rcl x' = a_rcl x /\ adv (a_st x) (a_st x') /\
    (a_st x' = SCommitted -> a_st x = SCommitted).

  Definition CloseOK (x x' : att) : Prop :=
    a_lid x' = a_lid x /\ a_kind x' = a_kind x /\ a_st x' = a_st x /\ (a_rcl x = true -> a_rcl x' = true).

  Lemma rs_eta (s : rs) : s = RS _ _ (rc _ _ s) (ra _ _ s) (rk _ _ s).
  Proof. destruct s; reflexivity. Qed.

  Lemma att_eq x x' : a_lid x' = a_lid x -> a_kind x' = a_kind x -> a_st x' = a_st x -> a_rcl x' = a_rcl x -> x' = x.
  Proof. destruct x, x'; cbn; intros -> -> -> ->. reflexivity. Qed.

  Lemma multi_upd (P : att -> att -> Prop)
    (Hs : forall c a k i x x', nth_error a i = Some x -> P x x' -> x' = x \/
            (exists e, RStep (RS _ _ c a k) e (RS _ _ c (upd a i x') k) /\ forall l, e <> RRetry Q Q' l)) :
    forall s s', AttSame P s s' -> exists h, RStarN s h s' /\ NoRetryH h.
  Proof.
    intros s s' (Ec & Ek & Le & HP).
    set (m := fun k => RS Q Q' (rc _ _ s) (firstn k (ra _ _ s') ++ skipn k (ra _ _ s)) (rk _ _ s)).
    assert (M : forall k, k <= length (ra _ _ s) -> exists h, RStarN s h (m k) /\ NoRetryH h).
    { induction k as [|k IH]; intros Lk.
      - exists []. split; [|exact noretry_nil]. unfold m. cbn. rewrite <- rs_eta. constructor.
      - destruct (IH ltac:(lia)) as (h & Pm & N).
        destruct (nth_error (ra _ _ s) k) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia].
        destruct (nth_error (ra _ _ s') k) as [x'|] eqn:Ex'; [|apply nth_error_None in Ex'; lia].
        assert (Mk : nth_error (firstn k (ra _ _ s') ++ skipn k (ra _ _ s)) k = Some x)
          by (rewrite firstn_skipn_nth by exact Le; rewrite Nat.ltb_irrefl; exact Ex).
        assert (U : upd (firstn k (ra _ _ s') ++ skipn k (ra _ _ s)) k x' = firstn (S k) (ra _ _ s') ++ skipn (S k) (ra _ _ s))
          by (apply upd_mid; [lia|exact Le|exact Ex']).
        destruct (Hs (rc _ _ s) _ (rk _ _ s) k x x' Mk (HP k x x' Ex Ex')) as [->|(e & St & Ne)].
        + exists h. split; [|exact N]. unfold m in *. rewrite <- U.
          assert (upd (firstn k (ra _ _ s') ++ skipn k (ra _ _ s)) k x = firstn k (ra _ _ s') ++ skipn k (ra _ _ s)) as ->.
          { apply nth_error_ext. intros j. rewrite nth_upd by (rewrite length_app, length_firstn, length_skipn; lia).
            destruct (Nat.eqb_spec j k); [subst; symmetry; exact Mk|reflexivity]. }
          exact Pm.
        + exists (h ++ [(m k, e)]). split; [|apply noretry_app; [exact N|exact (noretry_one _ _ Ne)]].
          apply (RNS _ _ _ _ _ Pm). unfold m. rewrite <- U. exact St. }
    destruct (M (length (ra _ _ s)) (le_n _)) as (h & Pm & N). exists h. split; [|exact N].
    unfold m in Pm. rewrite <- Le, firstn_all in Pm. rewrite skipn_all2 in Pm by lia. rewrite app_nil_r, <- Ec, <- Ek in Pm. rewrite (rs_eta s'). exact Pm.
  Qed.

  Lemma multi_adv s s' : AttSame AdvOK s s' -> exists h, RStarN s h s' /\ NoRetryH h.
  Proof.
    apply multi_upd. intros c a k i x x' Ex (L & K & R & A & C).
    destruct (rstat_eq_dec (a_st x') (a_st x)) as [E|N].
    - left. apply att_eq; assumption.
    - right. exists (RAdv Q Q' i (a_st x')). split; [|discriminate].
      replace x' with (At (a_lid x) (a_kind x) (a_st x') (a_rcl x)) by (destruct x'; cbn in *; subst; reflexivity).
      apply (SAdv _ _ c a k i x (a_st x') Ex A). intros Cm. apply N. rewrite Cm. symmetry. exact (C Cm).
  Qed.

  Lemma multi_close s s' : AttSame CloseOK s s' -> exists h, RStarN s h s' /\ NoRetryH h.
  Proof.
    apply multi_upd. intros c a k i x x' Ex (L & K & S & R).
    destruct (Bool.bool_dec (a_rcl x') (a_rcl x)) as [E|N].
    - left. apply att_eq; assumption.
    - right. exists (RClose Q Q' i). split; [|discriminate].
      assert (a_rcl x' = true) by (destruct (a_rcl x); [exact (R eq_refl)|destruct (a_rcl x'); [reflexivity|congruence]]).
      replace x' with (At (a_lid x) (a_kind x) (a_st x) true) by (destruct x'; cbn in *; subst; reflexivity).
      exact (SClose _ _ c a k i x Ex).
  Qed.

  Definition SyncOK (x x' : att) : Prop :=
    a_lid x' = a_lid x /\ a_kind x' = a_kind x /\ (a_rcl x = true -> a_rcl x' = true) /\ adv (a_st x) (a_st x') /\
    (a_st x' = SCommitted -> a_st x = SCommitted).

  (** ES56 bridge. *)
  Theorem es_sync s s' : AttSame SyncOK s s' -> exists h, RStarN s h s' /\ NoRetryH h.
  Proof.
    intros (Ec & Ek & Le & HP).
    set (mid := RS Q Q' (rc _ _ s) (map (fun p => At (a_lid (fst p)) (a_kind (fst p)) (a_st (snd p)) (a_rcl (fst p)))
                                       (combine (ra _ _ s) (ra _ _ s'))) (rk _ _ s)).
    assert (Nm : forall i, nth_error (ra _ _ mid) i =
                   match nth_error (ra _ _ s) i, nth_error (ra _ _ s') i with
                   | Some x, Some x' => Some (At (a_lid x) (a_kind x) (a_st x') (a_rcl x)) | _, _ => None end).
    { intros i. unfold mid. cbn [ra]. rewrite nth_error_map. generalize (ra _ _ s) (ra _ _ s') i. clear.
      induction l as [|x l IH]; intros [|x' l'] [|j]; cbn; try reflexivity; [destruct (nth_error l j); reflexivity|apply IH]. }
    assert (Lm : length (ra _ _ mid) = length (ra _ _ s)) by (unfold mid; cbn [ra]; rewrite length_map, length_combine; lia).
    destruct (multi_adv s mid) as (h1 & P1 & N1).
    { split; [reflexivity|]. split; [reflexivity|]. split; [exact Lm|].
      intros i x y E Ey. rewrite Nm, E in Ey. destruct (nth_error (ra _ _ s') i) as [x'|] eqn:E'; [|discriminate Ey].
      injection Ey as <-. destruct (HP i x x' E E') as (L & K & R & A & C). unfold AdvOK. cbn. auto. }
    destruct (multi_close mid s') as (h2 & P2 & N2).
    { split; [exact Ec|]. split; [exact Ek|]. split; [lia|].
      intros i y x' Ey E'. rewrite Nm in Ey. destruct (nth_error (ra _ _ s) i) as [x|] eqn:E; [|discriminate Ey].
      rewrite E' in Ey. injection Ey as <-. destruct (HP i x x' E E') as (L & K & R & A & C). unfold CloseOK. cbn. auto. }
    exists (h1 ++ h2). split; [exact (rstar_trans _ _ _ _ _ P1 P2)|exact (noretry_app _ _ N1 N2)].
  Qed.
End Sim.
