(** * SD-II-R-V (R106–R110): the 408 exception, termination and per-instance relay in one candidate

    [RHop4] judged each hop with [RHccI.HCCIx]; [RResolve] fixed, on one
    connection, the connection-level 408 that resolves a pending request.
    The review asked to put them together, keeping three relations apart:

    - [GeneratedFor]: the request a response was generated for, the
      reader's own record ([ig]: [Some k], or [None] at connection level);
    - [Resolves]: the pending request it ends for the writer
      ([RResolve.Resolves0], per hop, with the hop's end decision and
      status record);
    - [RelayedFrom]: the upstream instance the proxy wrote as a client
      response ([fr]).

    Each hop is judged by [HCCIxR]: [HCCIx], or the exception of
    [RResolve] with the hop's other components.  The source guarantee of
    a relay is [Proc] (the origin read, or was reading, the request) for
    an ordinary upstream response; it is waived only for a
    connection-level upstream instance ([ConnInst]), which on a hop judged
    by [HCCIxR] can only be the resolving 408.  An upstream 408 for an
    idle connection may so end the proxy's transaction although the origin
    never read the request; ordinary responses keep [Proc].

    Completeness adds the status of every connection-level response, so
    on a complete observation the exception needs a known 408. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHccI RHop4 RResolve.
From FvHttp Require RHop3.
Import ListNotations.

Section Hop5.
  Context {V : Type} (ok1 ok2 fwdok : V -> V -> Prop) (full : V -> Prop).

  Notation wof := (@RHop3.wof V).
  Notation Proc := (@RHop3.Proc V).

  Record hop5 := Hop5 { h4 : @hop4 V; crs : list (bool * list (span * nat)); urs : bool * list (span * nat) }.

  Definition crs_at (e : hop5) (c : nat) : bool * list (span * nat) := nth c (crs e) (false, []).

  Definition HCCIxR (ok : V -> V -> Prop) (o : @iobs V) (xs : list cobs) (rend : bool) (rst : list (span * nat)) : Prop :=
    HCCIx ok o xs \/ exists c i s, Resolves0 o rend c i s /\ HCCIx ok (strip o c) xs /\ StatOK rst s /\ FinalOK c i rst.

  Definition FunR (rst : list (span * nat)) : Prop := forall x s1 s2, In (x, s1) rst -> In (x, s2) rst -> s1 = s2.

  Definition WF5 (e : hop5) : Prop := WF4 (h4 e) /\ (forall c, FunR (snd (crs_at e c))) /\ FunR (snd (urs e)).

  Definition ConnInst (e : hop5) (k n : nat) : Prop :=
    exists s, nth_error (uinst (h4 e) k) n = Some s /\ In (s, None) (ig (up (h4 e))).

  Definition Cons5 (e : hop5) : Prop :=
    let x := h4 e in
    (forall c o xs, nth_error (cs x) c = Some (o, xs) -> HCCIxR ok1 o xs (fst (crs_at e c)) (snd (crs_at e c))) /\
    HCCIxR ok2 (up x) (ux x) (fst (urs e)) (snd (urs e)) /\
    (forall c i k v v', In ((c, i), k) (fq x) -> cval x c i = Some v -> pval x k = Some v' -> fwdok v v') /\
    (fqc x = true -> forall a m k n, In (a, m, (k, n)) (fr x) -> In (a, k) (fq x)) /\
    (forall a m s s', In (a, m, s) (fr x) -> In (a, m, s') (fr x) -> s = s') /\
    (forall a m m' s, In (a, m, s) (fr x) -> In (a, m', s) (fr x) -> m = m') /\
    (forall a m m' k n k' n', In (a, m, (k, n)) (fr x) -> In (a, m', (k', n')) (fr x) -> m < m' -> k < k' \/ (k = k' /\ n < n')) /\
    (frc x = true -> forall a m k n, In (a, m, (k, n)) (fr x) -> forall n', n' < length (uinst x k) -> Ended x a k n' ->
       (exists m', In (a, m', (k, n')) (fr x)) \/ (In k (pexp x) /\ forall st, In ((k, n'), st) (ust x) -> st = 100)) /\
    (forall a m s, In (a, m, s) (fr x) -> ~ In a (fl x)) /\
    (forall a m k n sp v, In (a, m, (k, n)) (fr x) -> nth_error (wof (up x)) k = Some (sp, v) -> Proc (up x) k sp \/ ConnInst e k n).

  Definition Complete5 (e : hop5) : Prop :=
    Complete4 full (h4 e) /\
    (forall c o xs s, nth_error (cs (h4 e)) c = Some (o, xs) -> In (s, None) (ig o) -> exists st, In (s, st) (snd (crs_at e c))) /\
    (forall s, In (s, None) (ig (up (h4 e))) -> exists st, In (s, st) (snd (urs e))) /\
    (** F175: where the exception is invoked, the statuses of the earlier
        requests' last responses are known. *)
    (forall c o xs c' i s, nth_error (cs (h4 e)) c = Some (o, xs) -> Resolves0 o (fst (crs_at e c)) c' i s ->
       forall j, j < i -> exists s' st, lastr (recs_at c' j) = Some s' /\ In (s', st) (snd (crs_at e c))) /\
    (forall c' i s, Resolves0 (up (h4 e)) (fst (urs e)) c' i s ->
       forall j, j < i -> exists s' st, lastr (recs_at c' j) = Some s' /\ In (s', st) (snd (urs e))).

  Definition Safe5 e : Prop := WF5 e /\ Complete5 e /\ Cons5 e.
  Definition Viol5 e : Prop := WF5 e /\ ~ Cons5 e.
  Definition Gap5 e : Prop := WF5 e /\ ~ Complete5 e /\ Cons5 e.
  Definition Ill5 e : Prop := ~ WF5 e.

  Theorem verdicts5_disjoint e :
    ~ (Safe5 e /\ Viol5 e) /\ ~ (Safe5 e /\ Gap5 e) /\ ~ (Viol5 e /\ Gap5 e) /\ ~ (Ill5 e /\ (Safe5 e \/ Viol5 e \/ Gap5 e)).
  Proof.
    split; [intros ((_ & _ & C) & (_ & N)); exact (N C)|].
    split; [intros ((_ & K & _) & (_ & N & _)); exact (N K)|].
    split; [intros ((_ & N) & (_ & _ & C)); exact (N C)|].
    intros (I & [(W & _)|[(W & _)|(W & _)]]); exact (I W).
  Qed.

  (** On a complete observation the exception needs a known 408. *)
  Theorem complete_408 e : Complete5 e -> forall c i s, Resolves0 (up (h4 e)) (fst (urs e)) c i s -> StatOK (snd (urs e)) s ->
    In (s, 408) (snd (urs e)).
  Proof.
    intros (_ & _ & U & _) c i s (_ & (g & Eg) & _) S.
    destruct (U s) as (st & I); [rewrite Eg; apply in_or_app; right; left; reflexivity|].
    rewrite <- (S st I). exact I.
  Qed.

  (** F175: on a complete observation the earlier requests' final
      responses are known (RFC 9112 §9.2). *)
  Theorem complete_final e : Complete5 e -> forall c i s, Resolves0 (up (h4 e)) (fst (urs e)) c i s -> FinalOK c i (snd (urs e)) ->
    FinalKnown c i (snd (urs e)).
  Proof. intros (_ & _ & _ & _ & U) c i s R F. split; [exact F|exact (U c i s R)]. Qed.

  (** The source guarantee of a relay: [Proc], or a connection-level
      upstream instance. *)
  Theorem relay_source e : Cons5 e -> forall a m k n sp v, In (a, m, (k, n)) (fr (h4 e)) -> nth_error (wof (up (h4 e))) k = Some (sp, v) ->
    Proc (up (h4 e)) k sp \/ ConnInst e k n.
  Proof. intros C. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 C))))))))). Qed.

  (** ** The fourth round is the case without resolution data *)
  (** ** R-V-6: a connection-level instance is the resolving one

      On one connection a response span is generated once ([ObsWF]), so
      a consistent writer never takes a connection-level response for a
      request ([conn_unrecorded]).  Hence the only connection-level
      instance a relay may use is the response that resolves the pending
      request by the exception, and its known status is 408
      ([conn_inst_resolves]). *)
  Lemma seq_span_fun (g : list (span * option nat)) s a b : Seq (map fst g) -> In (s, a) g -> In (s, b) g -> a = b.
  Proof.
    intros (Ex & Ne) Ia Ib. apply In_nth_error in Ia as (j1 & J1). apply In_nth_error in Ib as (j2 & J2).
    assert (L1 : j1 < length g) by (apply nth_error_Some; congruence).
    assert (L2 : j2 < length g) by (apply nth_error_Some; congruence).
    assert (M : forall j x, nth_error g j = Some x -> nth j (map fst g) (0, 0) = fst x).
    { intros j x E. rewrite nth_indep with (d' := fst ((0, 0), @None nat)) by (rewrite length_map; apply nth_error_Some; congruence).
      rewrite map_nth. apply nth_error_nth with (d := ((0, 0), @None nat)) in E. rewrite E. reflexivity. }
    pose proof (M _ _ J1) as M1. pose proof (M _ _ J2) as M2. cbn in M1, M2.
    destruct (Nat.lt_trichotomy j1 j2) as [Lt|[->|Gt]].
    - pose proof (Ex j1 j2 Lt ltac:(rewrite length_map; exact L2)) as X. rewrite M1, M2 in X.
      pose proof (Ne j1 ltac:(rewrite length_map; exact L1)) as Y. rewrite M1 in Y. lia.
    - rewrite J1 in J2. injection J2 as E. exact E.
    - pose proof (Ex j2 j1 Gt ltac:(rewrite length_map; exact L1)) as X. rewrite M1, M2 in X.
      pose proof (Ne j2 ltac:(rewrite length_map; exact L2)) as Y. rewrite M2 in Y. lia.
  Qed.

  Lemma in_recs c k s : In (k, s) c -> In s (recs_at c k).
  Proof. intros I. unfold recs_at. apply in_map_iff. exists (k, s). split; [reflexivity|apply filter_In; split; [exact I|apply Nat.eqb_refl]]. Qed.

  Lemma in_inst g k s : In s (inst_at g k) -> In (s, Some k) g.
  Proof.
    unfold inst_at. intros I. apply in_map_iff in I as ((s', a) & E & I). cbn in E. subst s'. apply filter_In in I as (I & F).
    destruct a as [k'|]; [apply Nat.eqb_eq in F; subst k'; exact I|discriminate F].
  Qed.

  Lemma prefix_in' (a b : list span) x : Prefix a b -> In x a -> In x b.
  Proof.
    unfold Prefix. intros E I. rewrite <- E in I. clear E. remember (length a) as m eqn:Em. clear Em. revert b I. induction m as [|m IH]; intros b I; [destruct I|].
    destruct b as [|y b]; [destruct I|]. destruct I as [<-|I]; [left; reflexivity|right; exact (IH b I)].
  Qed.

  Theorem conn_unrecorded ok (o : @iobs V) k s : Seq (map fst (ig o)) -> HCCI ok o -> In (k, s) (ic o) -> ~ In (s, None) (ig o).
  Proof.
    intros Sg (H & _ & (_ & W2 & _) & (_ & _ & R3)) I N.
    assert (Ir : In s (recs_at (ic o) k)) by exact (in_recs _ _ _ I).
    destruct (W2 k ltac:(intros E; rewrite E in Ir; destruct Ir)) as (_ & P).
    pose proof (prefix_in' _ _ _ P Ir) as Iq. rewrite <- R3 in Iq. apply in_inst in Iq.
    pose proof (seq_span_fun _ _ _ _ Sg Iq N) as E. discriminate E.
  Qed.

  Theorem conn_inst_resolves e : WF5 e -> Cons5 e -> forall k n s, nth_error (uinst (h4 e) k) n = Some s -> In (s, None) (ig (up (h4 e))) ->
    exists c, Resolves0 (up (h4 e)) (fst (urs e)) c k s /\ StatOK (snd (urs e)) s.
  Proof.
    intros ((_ & ((_ & _ & Sg & _) & _) & _) & _) (_ & U & _) k n s Nk Ns.
    assert (Ic : In (k, s) (ic (up (h4 e)))).
    { apply nth_error_In in Nk. unfold uinst, recs_at in Nk. apply in_map_iff in Nk as ((k', s') & E & I).
      apply filter_In in I as (I & F). cbn in E, F. apply Nat.eqb_eq in F. subst. exact I. }
    destruct U as [X|(c & i & s0 & R & X & S & _)].
    - exfalso. destruct X as (H & Vh & W & Rr & _). exact (conn_unrecorded ok2 _ k s Sg (ex_intro _ H (conj Vh (conj W Rr))) Ic Ns).
    - pose proof R as (_ & _ & Ec & _). rewrite Ec in Ic. apply in_app_or in Ic as [Ic|[E|[]]].
      + exfalso. destruct X as (H & Vh & W & Rr & _).
        exact (conn_unrecorded ok2 (strip (up (h4 e)) c) k s Sg (ex_intro _ H (conj Vh (conj W Rr))) Ic Ns).
      + injection E as <- <-. exists c. split; [exact R|exact S].
  Qed.

  Definition lift (x : @hop4 V) : hop5 := Hop5 x [] (false, []).

  Definition NoConn (x : @hop4 V) : Prop :=
    (forall c o xs s, nth_error (cs x) c = Some (o, xs) -> ~ In (s, None) (ig o)) /\ forall s, ~ In (s, None) (ig (up x)).

  Lemma hccixr_no_conn ok (o : @iobs V) xs rend rst : (forall s, ~ In (s, None) (ig o)) -> HCCIxR ok o xs rend rst <-> HCCIx ok o xs.
  Proof.
    intros N. split; [|intros H; left; exact H]. intros [H|(c & i & s & (_ & (g & Eg) & _) & _)]; [exact H|].
    exfalso. apply (N s). rewrite Eg. apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma crs_nil e c : crs e = [] -> crs_at e c = (false, []).
  Proof. intros E. unfold crs_at. rewrite E. destruct c; reflexivity. Qed.

  Theorem lift_cons x : NoConn x -> (Cons5 (lift x) <-> Cons4 ok1 ok2 fwdok x).
  Proof.
    intros (Nc & Nu). unfold Cons5, Cons4. cbn [h4 lift].
    assert (Cc : forall c o xs, nth_error (cs x) c = Some (o, xs) ->
      (HCCIxR ok1 o xs (fst (crs_at (lift x) c)) (snd (crs_at (lift x) c)) <-> HCCIx ok1 o xs)).
    { intros c o xs N. apply hccixr_no_conn. intros s; exact (Nc c o xs s N). }
    assert (Ci : forall k n, ~ ConnInst (lift x) k n).
    { intros k n (s & Ns & I). cbn in I. exact (Nu s I). }
    split.
    - intros (A & B & R). split; [intros c o xs N; apply (Cc c o xs N), A, N|].
      split; [apply (proj1 (hccixr_no_conn ok2 (up x) (ux x) false [] Nu)); exact B|].
      destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8). repeat (split; [assumption|]).
      intros a m k n sp v I W. destruct (R8 a m k n sp v I W) as [P|P]; [exact P|destruct (Ci k n P)].
    - intros (A & B & R). split; [intros c o xs N; apply (Cc c o xs N); exact (A c o xs N)|].
      split; [left; exact B|].
      destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8). repeat (split; [assumption|]).
      intros a m k n sp v I W. left. exact (R8 a m k n sp v I W).
  Qed.

  Theorem lift_wf x : WF5 (lift x) <-> WF4 x.
  Proof.
    split; [intros (W & _); exact W|]. intros W. split; [exact W|].
    split; [intros c; unfold crs_at; destruct c; intros y s1 s2 []|intros y s1 s2 []].
  Qed.

  Theorem lift_complete x : NoConn x -> (Complete5 (lift x) <-> Complete4 full x).
  Proof.
    intros (Nc & Nu). split; [intros (C & _); exact C|]. intros C. split; [exact C|].
    split; [intros c o xs s N I; destruct (Nc c o xs s N I)|split; [intros s I; destruct (Nu s I)|split]].
    - intros c o xs c' i s N (_ & (g & Eg) & _). exfalso. apply (Nc c o xs s N). rewrite Eg. apply in_or_app. right. left. reflexivity.
    - intros c' i s (_ & (g & Eg) & _). exfalso. apply (Nu s). cbn in Eg. rewrite Eg. apply in_or_app. right. left. reflexivity.
  Qed.

  Theorem lift_verdicts x : NoConn x ->
    (Safe5 (lift x) <-> Safe4 ok1 ok2 fwdok full x) /\ (Viol5 (lift x) <-> Viol4 ok1 ok2 fwdok x) /\
    (Gap5 (lift x) <-> Gap4 ok1 ok2 fwdok full x) /\ (Ill5 (lift x) <-> Ill4 x).
  Proof.
    intros N. unfold Safe5, Viol5, Gap5, Ill5, Safe4, Viol4, Gap4, Ill4.
    rewrite (lift_wf x), (lift_cons x N), (lift_complete x N). tauto.
  Qed.
End Hop5.
