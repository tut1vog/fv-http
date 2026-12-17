(** * Multiplexed connections: identity by stream

    On HTTP/1.1 a request is named by its position on the connection, so
    [CompSpec.Identity] compares the receiver's list with the sender's
    position by position.  On HTTP/2 and HTTP/3 that is the wrong name:
    frames of different streams interleave freely, and a receiver that
    reads every stream correctly may still commit the requests in an
    order unrelated to the sender's.  A request there is named by its
    stream ([CompSpec.IdH2], [CompSpec.IdH3]).

    This file states agreement for a multiplexed connection stream by
    stream ([MuxAgree]) and proves:

    - [mux_safe]: a per-stream reader that is faithful to the sender's
      writes ([CompRefine.faithful_mr]) gives agreement on every stream,
      for *every* interleaving of the frames;
    - [mux_positional_fails]: the positional statement fails for such a
      correct receiver, so the stream-keyed one is not a weakening but
      the right statement;
    - [mux_trans]: per-stream agreement composes along a chain;
    - [one_per_stream_id], [rq_one_per_stream]: a downgrade that gives
      each committed request a position on an HTTP/1.1 connection keeps
      identity (positions name streams injectively) exactly when no
      stream yields two requests, which the stream layer guarantees when
      its per-stream reader returns at most one request;
    - [two_per_stream_breaks]: a per-stream reader that returns two
      requests on one stream breaks it;
    - [h3_downgrade_id]: the HTTP/3 instance, from
      [H3Wire.h3_at_most_one_request]. *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine.
From FvHttp Require H3Wire.
Import ListNotations.

(** The entries of stream [sid], in order. *)
Definition pick {X} (sid : nat) (l : list (nat * X)) : list X :=
  map snd (filter (fun p => Nat.eqb (fst p) sid) l).

(** Agreement on a multiplexed connection: on every stream, the
    receiver's requests are related to a prefix of the sender's. *)
Definition MuxAgree {X Y} (R : X -> Y -> Prop) (r : list (nat * X)) (s : list (nat * Y)) : Prop :=
  forall sid, prefix_by R (pick sid r) (pick sid s).

Theorem mux_trans {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) r s t :
  MuxAgree R r s -> MuxAgree S s t -> MuxAgree (fun a c => exists b, R a b /\ S b c) r t.
Proof. intros H1 H2 sid. exact (prefix_by_trans R S _ _ _ (H1 sid) (H2 sid)). Qed.

Section Mux.
  Variables (A W Q : Type).
  Variable wbytes : W -> list A.
  Variable view : W -> Q.

  (** The bytes a receiver sees on stream [sid]: the payloads of that
      stream's frames, in order. *)
  Definition demux (sid : nat) (fr : list (nat * list A)) : list A := concat (pick sid fr).

  (** The sender's frames carry, on each stream, exactly that stream's
      writes.  Nothing is said about how streams interleave. *)
  Definition framed (ws : list (nat * W)) (fr : list (nat * list A)) : Prop :=
    forall sid, demux sid fr = carrier wbytes (pick sid ws).

  Definition tag_views (ws : list (nat * W)) : list (nat * Q) :=
    map (fun p => (fst p, view (snd p))) ws.

  (** The receiver reads the streams [sids], in that order, each with the
      per-stream reader [rq], and tags each request with its stream. *)
  Definition mux_recv {Q'} (rq : list A -> list Q') (sids : list nat) (fr : list (nat * list A))
    : list (nat * Q') :=
    flat_map (fun sid => map (pair sid) (rq (demux sid fr))) sids.

  Lemma pick_map_pair {X} sid sid' (l : list X) :
    pick sid (map (pair sid') l) = if Nat.eqb sid' sid then l else [].
  Proof.
    unfold pick. induction l as [|x l IH]; cbn; [destruct (Nat.eqb sid' sid); reflexivity|].
    destruct (Nat.eqb sid' sid); cbn; rewrite IH; reflexivity.
  Qed.

  Lemma pick_app {X} sid (l1 l2 : list (nat * X)) : pick sid (l1 ++ l2) = pick sid l1 ++ pick sid l2.
  Proof. unfold pick. rewrite filter_app, map_app. reflexivity. Qed.

  Lemma pick_recv {Q'} (rq : list A -> list Q') sids fr sid :
    NoDup sids -> pick sid (mux_recv rq sids fr) = if existsb (Nat.eqb sid) sids then rq (demux sid fr) else [].
  Proof.
    induction sids as [|s sids IH]; intros N; [reflexivity|].
    inversion N as [|? ? Hn N']; subst.
    change (mux_recv rq (s :: sids) fr) with (map (pair s) (rq (demux s fr)) ++ mux_recv rq sids fr).
    rewrite pick_app, pick_map_pair, (IH N'). cbn [existsb].
    destruct (Nat.eqb s sid) eqn:E.
    - apply Nat.eqb_eq in E. subst s. rewrite Nat.eqb_refl. cbn.
      destruct (existsb (Nat.eqb sid) sids) eqn:E2; [|apply app_nil_r].
      exfalso. apply existsb_exists in E2 as (x & Hx & Ex). apply Nat.eqb_eq in Ex. subst x. exact (Hn Hx).
    - rewrite Nat.eqb_sym, E. reflexivity.
  Qed.

  Lemma pick_tag ws sid : pick sid (tag_views ws) = map view (pick sid ws).
  Proof.
    induction ws as [|[s w] ws IH]; [reflexivity|]. unfold pick, tag_views in *. cbn.
    destruct (Nat.eqb s sid); cbn; rewrite IH; reflexivity.
  Qed.

  Variable R : Q -> Q -> Prop.
  Variable P : W -> Prop.
  Variable mr : mreader Q A.

  (** A faithful per-stream reader agrees on every stream, whatever the
      interleaving of frames. *)
  Theorem mux_safe fuel sids ws fr :
    faithful_mr wbytes view R P mr -> Forall (fun p => P (snd p)) ws -> framed ws fr -> NoDup sids ->
    MuxAgree R (mux_recv (mstream mr fuel) sids fr) (tag_views ws).
  Proof.
    intros Hf Hws Hfr N sid. rewrite pick_recv by exact N. rewrite pick_tag.
    destruct (existsb (Nat.eqb sid) sids); [|apply prefix_by_nil].
    rewrite Hfr. apply (hop_safe _ _ _ wbytes view R P mr Hf fuel).
    unfold pick. apply Forall_map. apply Forall_forall. intros x Hx.
    apply filter_In in Hx as [Hx _]. rewrite Forall_forall in Hws. exact (Hws x Hx).
  Qed.
End Mux.

(** ** Positional identity is the wrong statement

    Two streams, one byte-request each; the sender writes stream 1 then
    stream 3, the receiver happens to read stream 3 first.  The receiver
    is faithful and agrees on every stream, yet its list is not a prefix
    of the sender's, position by position. *)
Definition one_mr : mreader nat nat := fun x =>
  match x with [] => MMore | a :: r => MAcc a r false end.

Theorem mux_positional_fails :
  exists ws fr sids,
    faithful_mr (fun w : nat => [w]) (fun w => w) eq (fun _ => True) one_mr /\
    framed nat nat (fun w => [w]) ws fr /\ NoDup sids /\
    MuxAgree eq (mux_recv nat (mstream one_mr 2) sids fr) (tag_views nat nat (fun w => w) ws) /\
    ~ prefix_by eq (mux_recv nat (mstream one_mr 2) sids fr) (tag_views nat nat (fun w => w) ws).
Proof.
  exists [(1, 7); (3, 8)], [(1, [7]); (3, [8])], [3; 1].
  assert (Hf : faithful_mr (fun w : nat => [w]) (fun w => w) eq (fun _ => True) one_mr).
  { split; [intros q r c E; discriminate E|].
    intros w y q r c _ E. cbn in E. injection E as <- <- _. auto. }
  assert (Hfr : framed nat nat (fun w => [w]) [(1, 7); (3, 8)] [(1, [7]); (3, [8])]).
  { intros sid. unfold demux, pick, carrier. cbn.
    destruct sid as [|[|[|[|sid]]]]; reflexivity. }
  assert (N : NoDup [3; 1]) by (repeat constructor; cbn; intuition discriminate).
  split; [exact Hf|]. split; [exact Hfr|]. split; [exact N|]. split.
  - apply (mux_safe nat nat nat (fun w => [w]) (fun w => w) eq (fun _ => True) one_mr 2 _ _ _ Hf);
      [repeat constructor|exact Hfr|exact N].
  - intros (k & Hk & F). cbn in F, Hk.
    destruct k as [|[|k]]; cbn in F; inversion F; subst;
      match goal with H : (_, _) = (_, _) |- _ => discriminate H end.
Qed.

(** ** Downgrade: positions on an HTTP/1.1 connection name streams

    A proxy that forwards the requests it committed, in commit order, on
    one HTTP/1.1 connection names the [i]-th one by position [i].  That
    keeps identity when positions determine streams injectively, which
    is exactly that no stream occurs twice. *)
Theorem one_per_stream_id {X} (r : list (nat * X)) :
  NoDup (map fst r) <->
  IdPreserving (fun i => i < length r) (fun i => nth i (map fst r) 0).
Proof.
  rewrite (NoDup_nth (map fst r) 0), length_map. unfold IdPreserving. split; intros H i j; apply H.
Qed.

Section OnePer.
  Variables (A Q : Type).
  Variable rq : list A -> list Q.

  Lemma map_fst_recv sids fr :
    map fst (mux_recv A rq sids fr) = flat_map (fun sid => repeat sid (length (rq (demux A sid fr)))) sids.
  Proof.
    induction sids as [|s sids IH]; [reflexivity|].
    change (mux_recv A rq (s :: sids) fr) with (map (pair s) (rq (demux A s fr)) ++ mux_recv A rq sids fr).
    cbn [flat_map]. rewrite map_app, IH, map_map. f_equal.
    generalize (rq (demux A s fr)). intros l. induction l as [|x l IHl]; [reflexivity|].
    cbn [map repeat length]. f_equal. exact IHl.
  Qed.

  (** A per-stream reader that returns at most one request per stream
      (HTTP/2 and HTTP/3: a stream carries one request) gives each stream
      at most one position. *)
  Theorem rq_one_per_stream sids fr :
    (forall x, length (rq x) <= 1) -> NoDup sids -> NoDup (map fst (mux_recv A rq sids fr)).
  Proof.
    intros H1 N. rewrite map_fst_recv. induction N as [|s sids Hn N IH]; [constructor|].
    cbn [flat_map]. specialize (H1 (demux A s fr)).
    destruct (length (rq (demux A s fr))) as [|[|n]]; [exact IH| |lia].
    cbn. constructor; [|exact IH].
    intros Hin. apply in_flat_map in Hin as (s' & Hs' & Hr). apply repeat_spec in Hr. subst. exact (Hn Hs').
  Qed.
End OnePer.

(** A per-stream reader that finds two requests on one stream (an
    HTTP/1.1 parser run on a stream's bytes) gives two positions the same
    stream: identity by stream is lost. *)
Theorem two_per_stream_breaks :
  exists fr, ~ IdPreserving (fun i => i < length (mux_recv nat (mstream one_mr 2) [1] fr))
                            (fun i => nth i (map fst (mux_recv nat (mstream one_mr 2) [1] fr)) 0).
Proof.
  exists [(1, [7; 8])]. intros H. apply one_per_stream_id in H. cbn in H.
  inversion H as [|? ? Hn]; subst. apply Hn. left. reflexivity.
Qed.

(** HTTP/3: [H3Wire.h3_requests] returns at most one request per stream,
    so a downgrade by commit order keeps identity. *)
Theorem h3_downgrade_id reject ended sids fr :
  NoDup sids ->
  let r := mux_recv _ (H3Wire.h3_requests reject ended) sids fr in
  IdPreserving (fun i => i < length r) (fun i => nth i (map fst r) 0).
Proof.
  intros N r. apply one_per_stream_id. apply rq_one_per_stream; [|exact N].
  intros x. apply H3Wire.h3_at_most_one_request.
Qed.
