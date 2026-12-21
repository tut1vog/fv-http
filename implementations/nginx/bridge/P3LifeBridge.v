(** * P3-II-B (P329): the incremental P3 semantics and [ImplLifecycle.lstep]

    [P3Inc] (in [theories/]) gives every stateful HTTP profile an
    incremental semantics.  This file relates it, for an embedded reader
    [of_parser P], to the connection lifecycle [ImplLifecycle.lstep]
    (BL07), which stays where it is: the general theory does not depend
    on the bridge.

    - [stmap], [reqs_of]: statuses and read requests in [lstep]'s terms.
    - [inc_to_life]: every incremental path of [of_parser P] from the
      start is an [lstep] run: the bytes delivered so far are the wire,
      the buffer is the pending bytes, the accepted requests are the
      requests read, the status corresponds.
    - [life_to_inc]: every reachable [lstep] state that has not ended is
      reached by an incremental path, for the chunks [lstep] received and
      any chunks still to come.
    - [life_ended_iff]: a reachable ended [lstep] state is reached
      incrementally exactly when the reader waits on the pending bytes;
      [life_eof_early]: [lstep] may also end the input where the reader
      would refuse, which the incremental semantics excludes (it ends
      only where the reader waits, as the complete-input observation
      does).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun Coverage P3Core P3Embed P3Inc.
From FvNgxBridge Require ImplEA2 ImplLifecycle.
Import ListNotations.

Module E2 := FvNgxBridge.ImplEA2.
Module L := FvNgxBridge.ImplLifecycle.

Definition stmap (s : ist) : L.status :=
  match s with IOpen => L.Open | IClosed => L.Closed | IFailed k => L.Failed k | IEnded => L.Ended end.

Definition unmap (s : L.status) : ist :=
  match s with L.Open => IOpen | L.Closed => IClosed | L.Failed k => IFailed k | L.Ended => IEnded end.

Definition reqs_of (os : list outcome) : list request :=
  flat_map (fun o => match o with OAccept r _ _ => [r] | _ => [] end) os.

Lemma reqs_of_app os os' : reqs_of (os ++ os') = reqs_of os ++ reqs_of os'.
Proof. unfold reqs_of. apply flat_map_app. Qed.

Theorem inc_to_life P xs os c : IPath (of_parser P) (IC tt [] xs IOpen) os c ->
  exists w, w ++ concat (i_todo c) = concat xs /\
    E2.IR L.lst L.linit (L.lstep P) (L.LS w (i_buf c) (reqs_of os) (stmap (i_stat c))).
Proof.
  intros H. remember (IC tt [] xs IOpen) as c0 eqn:E0.
  induction H as [c|c os c' e c'' _ IH0 St].
  - subst c. exists []. split; [reflexivity|exact (E2.IR0 _ _ _)].
  - destruct (IH0 E0) as (w & Ew & IH). clear IH0.
    destruct St as [s b y t|s b t r rest cl s' Sp|s b t k s' Sp|s b s' Sp]; cbn in Ew, IH |- *.
    + exists (w ++ y). split; [rewrite <- Ew, <- app_assoc; reflexivity|].
      rewrite app_nil_r. exact (E2.IR1 _ _ _ _ _ IH (L.L_in P w b (reqs_of os) y)).
    + exists w. split; [exact Ew|]. rewrite reqs_of_app. cbn.
      replace (stmap (if cl then IClosed else IOpen)) with (if cl then L.Closed else L.Open) by (destruct cl; reflexivity).
      exact (E2.IR1 _ _ _ _ _ IH (L.L_read P w b (reqs_of os) r rest cl Sp)).
    + exists w. split; [exact Ew|]. rewrite reqs_of_app. cbn. rewrite app_nil_r.
      exact (E2.IR1 _ _ _ _ _ IH (L.L_refuse P w b (reqs_of os) k Sp)).
    + exists w. split; [exact Ew|]. rewrite reqs_of_app. cbn. rewrite app_nil_r.
      exact (E2.IR1 _ _ _ _ _ IH (L.L_eof P w b (reqs_of os))).
Qed.

Lemma ipath_cons P c os c' e c'' : IPath P c os c' -> IStep P c' e c'' -> IPath P c (os ++ outs e) c''.
Proof. exact (IPSnoc P c os c' e c''). Qed.

Theorem life_to_inc P w p rs st : E2.IR L.lst L.linit (L.lstep P) (L.LS w p rs st) -> st <> L.Ended ->
  exists xs os, concat xs = w /\ reqs_of os = rs /\
    forall t, IPath (of_parser P) (IC tt [] (xs ++ t) IOpen) os (IC tt p t (unmap st)).
Proof.
  remember (L.LS w p rs st) as x eqn:Ex. intros R. revert w p rs st Ex.
  induction R as [|x x' R IH St]; intros w p rs st Ex Ne.
  - injection Ex as <- <- <- <-. exists [], []. split; [reflexivity|split; [reflexivity|]]. intros t. apply IPRefl.
  - destruct St as [w1 p1 rs1 y|w1 p1 rs1 r rest c E|w1 p1 rs1 k E|w1 p1 rs1];
      injection Ex as E1 E2 E3 E4; subst w p rs st.
    + destruct (IH w1 p1 rs1 L.Open eq_refl ltac:(discriminate)) as (xs & os & Ew & Er & H).
      exists (xs ++ [y]), os. split; [rewrite concat_app, Ew; cbn; rewrite app_nil_r; reflexivity|split; [exact Er|]].
      intros t. rewrite <- app_assoc. cbn. rewrite <- (app_nil_r os).
      exact (IPSnoc _ _ _ _ (EIn y) _ (H (y :: t)) (I_in (of_parser P) tt p1 y t)).
    + destruct (IH w1 p1 rs1 L.Open eq_refl ltac:(discriminate)) as (xs & os & Ew & Er & H).
      exists xs, (os ++ [OAccept r rest c]). split; [exact Ew|split; [rewrite reqs_of_app, Er; reflexivity|]].
      intros t. replace (unmap (if c then L.Closed else L.Open)) with (if c then IClosed else IOpen) by (destruct c; reflexivity).
      exact (IPSnoc _ _ _ _ (EOut (OAccept r rest c)) _ (H t) (I_read (of_parser P) tt p1 t r rest c tt E)).
    + destruct (IH w1 p1 rs1 L.Open eq_refl ltac:(discriminate)) as (xs & os & Ew & Er & H).
      exists xs, (os ++ [OReject k]). split; [exact Ew|split; [rewrite reqs_of_app, Er; cbn; apply app_nil_r|]].
      intros t. exact (IPSnoc _ _ _ _ (EOut (OReject k)) _ (H t) (I_rej (of_parser P) tt p1 t k tt E)).
    + contradiction.
Qed.

Lemma life_ended_pred P w p rs : E2.IR L.lst L.linit (L.lstep P) (L.LS w p rs L.Ended) ->
  E2.IR L.lst L.linit (L.lstep P) (L.LS w p rs L.Open).
Proof.
  remember (L.LS w p rs L.Ended) as x eqn:Ex. intros R. destruct R as [|x0 x' R St].
  - discriminate Ex.
  - destruct St as [w1 p1 rs1 y|w1 p1 rs1 r rest c E|w1 p1 rs1 k E|w1 p1 rs1];
      injection Ex; intros; subst; try discriminate; try (destruct c; discriminate).
    exact R.
Qed.

Theorem life_ended_iff P w p rs : E2.IR L.lst L.linit (L.lstep P) (L.LS w p rs L.Ended) ->
  (P p = ONeedMore <->
   exists xs os, concat xs = w /\ reqs_of os = rs /\ IPath (of_parser P) (IC tt [] xs IOpen) (os ++ [ONeedMore]) (IC tt p [] IEnded)).
Proof.
  intros R. split.
  - intros Wt.
    destruct (life_to_inc P w p rs L.Open (life_ended_pred P w p rs R) ltac:(discriminate)) as (xs & os & Ew & Er & H).
    exists xs, os. split; [exact Ew|split; [exact Er|]].
    specialize (H []). rewrite app_nil_r in H.
    exact (IPSnoc _ _ _ _ (EOut ONeedMore) _ H (I_end (of_parser P) tt p tt Wt)).
  - intros (xs & os & _ & _ & H). destruct (ended_waits _ _ _ _ H eq_refl eq_refl) as ([] & Sp). exact Sp.
Qed.

(** [lstep] may end the input on bytes the reader refuses. *)
Theorem life_eof_early :
  E2.IR L.lst L.linit (L.lstep onebyte) (L.LS [] [] [] L.Ended) /\
  ~ exists xs os, IPath (of_parser onebyte) (IC tt [] xs IOpen) os (IC tt [] [] IEnded).
Proof.
  split; [exact (E2.IR1 _ _ _ _ _ (E2.IR0 _ _ _) (L.L_eof onebyte [] [] []))|].
  intros (xs & os & H). destruct (ended_waits _ _ _ _ H eq_refl eq_refl) as ([] & Sp). discriminate Sp.
Qed.

(** The P329 correspondence in one statement. *)
Definition P3LifeBaseline : Prop :=
  (forall P xs os c, IPath (of_parser P) (IC tt [] xs IOpen) os c ->
     exists w, w ++ concat (i_todo c) = concat xs /\
       E2.IR L.lst L.linit (L.lstep P) (L.LS w (i_buf c) (reqs_of os) (stmap (i_stat c)))) /\
  (forall P w p rs st, E2.IR L.lst L.linit (L.lstep P) (L.LS w p rs st) -> st <> L.Ended ->
     exists xs os, concat xs = w /\ reqs_of os = rs /\
       forall t, IPath (of_parser P) (IC tt [] (xs ++ t) IOpen) os (IC tt p t (unmap st))) /\
  (forall P w p rs, E2.IR L.lst L.linit (L.lstep P) (L.LS w p rs L.Ended) ->
     (P p = ONeedMore <->
      exists xs os, concat xs = w /\ reqs_of os = rs /\
        IPath (of_parser P) (IC tt [] xs IOpen) (os ++ [ONeedMore]) (IC tt p [] IEnded))) /\
  (E2.IR L.lst L.linit (L.lstep onebyte) (L.LS [] [] [] L.Ended) /\
   ~ exists xs os, IPath (of_parser onebyte) (IC tt [] xs IOpen) os (IC tt [] [] IEnded)).

Theorem p3_life_baseline : P3LifeBaseline.
Proof. exact (conj inc_to_life (conj life_to_inc (conj life_ended_iff life_eof_early))). Qed.
