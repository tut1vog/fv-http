(** * F1: early forwarding on one hop: a write sent while it is still open

    [CompTrace] lets the front end send a write whole ([EWrite]) or abort
    one and close ([EAbort]).  A front end that forwards early sends the
    bytes of a request as they come: for a while the connection carries
    a prefix of a write that is not finished, and the connection is open.
    This file adds that, on the same state:

    - [TPart w k]: the pending bytes become [firstn k (wbytes w)], an
      extension of the bytes already pending, for some write [w] of the
      class ([P w]) -- the front end does not have to know which [w] the
      request will end as, only that the bytes so far begin one;
    - [TDone w]: the request is finished as [w], whose bytes extend the
      pending ones; it becomes a committed write;
    - [TAbort]: the front end gives up the pending request and closes
      the connection (the stream was reset, the client went away);
    - the back end's events are [CompTrace]'s.

    [stream_safe]: in every reachable state, the back end's requests are
    an [R]-prefix of the finished writes and, while it keeps the
    connection open, it stands at the end of the [|got|]-th one; the back
    end never takes a request out of the pending bytes.  The proof maps a
    state to the [CompTrace] state in which pending bytes count as an
    aborted tail ([phi]): [CompTrace]'s back-end steps do not look at
    [s_fclosed], and its invariant is what is needed.

    [CompTrace.abort_reuse_breaks] is the other side: a front end that
    drops pending bytes and keeps using the connection makes a faithful,
    stable back end take a request no one wrote.  [TAbort] closes. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompAgree CompRefine CompTrace.
Import ListNotations.

Section Stream.
  Variables (A W Q Q' : Type).
  Variable wbytes : W -> list A.
  Variable view : W -> Q.
  Variable R : Q' -> Q -> Prop.
  Variable P : W -> Prop.
  Variable mr : mreader Q' A.

  Abbreviation st := (CompTrace.st A W Q').
  Abbreviation Step := (CompTrace.Step A W Q' wbytes P mr).
  Abbreviation Inv := (CompTrace.Inv A W Q Q' wbytes view R P).

  Definition is_prefix (x y : list A) : Prop := exists z, y = x ++ z.

  (** The front end's events on an early-forwarding hop, and the back
      end's ([CompTrace.ev]). *)
  Inductive tev := TEPart (w : W) (k : nat) | TEDone (w : W) | TEAbort | TEBack (e : ev W).

  Definition back_e (e : ev W) : Prop :=
    match e with EDeliver _ _ | ERead _ | EBClose _ => True | _ => False end.

  Inductive TStep : st -> tev -> st -> Prop :=
  | TPart s w k : P w -> s_fclosed _ _ _ s = false -> k < length (wbytes w) ->
      is_prefix (s_tail _ _ _ s) (firstn k (wbytes w)) ->
      TStep s (TEPart w k) (St _ _ _ (s_fwd _ _ _ s) (firstn k (wbytes w)) false (s_dlv _ _ _ s) (s_got _ _ _ s)
                                 (s_pos _ _ _ s) (s_bclosed _ _ _ s))
  | TDone s w : P w -> s_fclosed _ _ _ s = false -> is_prefix (s_tail _ _ _ s) (wbytes w) ->
      TStep s (TEDone w) (St _ _ _ (s_fwd _ _ _ s ++ [w]) [] false (s_dlv _ _ _ s) (s_got _ _ _ s)
                               (s_pos _ _ _ s) (s_bclosed _ _ _ s))
  | TAbort s : s_fclosed _ _ _ s = false ->
      TStep s TEAbort (St _ _ _ (s_fwd _ _ _ s) (s_tail _ _ _ s) true (s_dlv _ _ _ s) (s_got _ _ _ s)
                              (s_pos _ _ _ s) (s_bclosed _ _ _ s))
  | TBack s e s' : back_e e -> Step s e s' -> TStep s (TEBack e) s'.

  Inductive TReach : st -> Prop :=
  | TR0 : TReach (init _ _ _)
  | TRS s e s' : TReach s -> TStep s e s' -> TReach s'.

  (** Pending bytes, seen as an aborted tail. *)
  Definition nonempty (x : list A) : bool := match x with [] => false | _ => true end.

  Definition phi (s : st) : st :=
    St _ _ _ (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s || nonempty (s_tail _ _ _ s))
       (s_dlv _ _ _ s) (s_got _ _ _ s) (s_pos _ _ _ s) (s_bclosed _ _ _ s).

  Lemma back_phi s e s' : back_e e -> Step s e s' -> Step (phi s) e (phi s').
  Proof.
    intros B St. destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d D1 D2|s q r c Bc E|s Bc E|s|s Bc E];
      cbn in B; try contradiction; unfold phi; cbn [s_fwd s_tail s_fclosed s_dlv s_got s_pos s_bclosed].
    - apply SDeliver; assumption.
    - exact (SReadAcc A W Q' wbytes P mr (phi s) q r c Bc E).
    - apply SReadRej; assumption.
    - apply SBClose.
    - exact (SReadMore _ _ _ _ _ _ (phi s) Bc E).
  Qed.

  Hypothesis Hf : faithful_tr wbytes view R P mr.
  Hypothesis Hs : accept_stable mr.

  Lemma prefix_firstn (x : list A) k l : is_prefix x (firstn k l) -> length x <= k.
  Proof. intros (z & E). apply (f_equal (@length A)) in E. rewrite length_app, length_firstn in E. lia. Qed.

  Theorem tinv_step s e s' : Inv (phi s) -> TStep s e s' -> Inv (phi s').
  Proof.
    intros I St.
    destruct St as [s w k Pw Fc Lk' Pre|s w Pw Fc Pre|s Fc|s e s' B St];
      [| | |exact (inv_step _ _ _ _ _ _ _ _ _ Hf Hs _ _ _ I (back_phi _ _ _ B St))];
      pose proof I as (I0 & I1 & I2 & I3);
      pose proof (prefix_by_length _ _ _ I1) as Lk; rewrite length_map in Lk;
      unfold Inv, CompTrace.Inv, phi in *; cbn [s_fwd s_tail s_fclosed s_got s_pos s_bclosed s_dlv] in *.
    - split; [exact I0|]. split; [exact I1|]. split; [exact I2|].
      destruct (nonempty (firstn k (wbytes w))) eqn:Ne; [right; split; [apply orb_true_r|exists w, k; auto]|].
      left. destruct (firstn k (wbytes w)); [reflexivity|discriminate].
    - split; [apply Forall_app; split; [exact I0|constructor; [exact Pw|constructor]]|].
      split; [rewrite map_app; apply prefix_by_extend, I1|].
      split; [|left; reflexivity].
      intros B. rewrite (I2 B), firstn_app. replace (length (s_got _ _ _ s) - length (s_fwd _ _ _ s)) with 0 by lia.
      rewrite firstn_O, app_nil_r. reflexivity.
    - split; [exact I0|]. split; [exact I1|]. split; [exact I2|].
      destruct I3 as [T|(_ & X)]; [left; exact T|right; split; [reflexivity|exact X]].
  Qed.

  (** The back end's requests are an [R]-prefix of the finished writes,
      and it stands at a write boundary while it keeps the connection. *)
  Theorem stream_safe s : TReach s ->
    Forall P (s_fwd _ _ _ s) /\ prefix_by R (s_got _ _ _ s) (map view (s_fwd _ _ _ s)) /\
    (s_bclosed _ _ _ s = false -> s_pos _ _ _ s = length (carrier wbytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s)))).
  Proof.
    intros H. assert (I : Inv (phi s)).
    { induction H as [|s e s' _ IH St]; [|exact (tinv_step _ _ _ IH St)].
      split; [constructor|]. split; [exists 0; split; [lia|constructor]|]. split; [intros _; reflexivity|left; reflexivity]. }
    destruct I as (I0 & I1 & I2 & _). auto.
  Qed.

  (** In particular the back end never takes more requests than were
      finished: pending bytes yield none. *)
  Corollary stream_no_pending_commit s : TReach s -> length (s_got _ _ _ s) <= length (s_fwd _ _ _ s).
  Proof.
    intros H. destruct (stream_safe s H) as (_ & P1 & _). pose proof (prefix_by_length _ _ _ P1) as L.
    rewrite length_map in L. exact L.
  Qed.
End Stream.
