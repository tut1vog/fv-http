(** * The HTTP results as instances of the composition theory

    Phase three.  The connection-level theorems of this repository were
    proved one protocol at a time.  Here they are derived again from the
    generic theorems of [CompAgree], [CompRefine], [CompCompose] and
    [CompTrace], with only the per-implementation premises (faithfulness,
    prefix stability, boundary uniqueness) supplied by the HTTP files.

    Re-derived: the connection-level inductions of
    [ReqFwd.be_stream_prefix], [ReqFwdDev.be_stream_prefix_on],
    [Expect.be_stream_prefix_close], [TwoHop.fbe_stream_prefix] and
    [Stream.stream_fuel_comparable] are replaced, in those files, by
    [CompRefine.hop_safe] and [CompStream.mstream_comparable];
    [pair_step_is_hop_safe] and [stream_is_mstream] state the reduction,
    [accept_subset_nosmuggle] is [Refine]'s back-end refinement law read
    through [CompRefine.hop_refine_back].

    New, available only through the generic theory:

    - [h1_trace_safe], [ngx_trace_safe]: for an RFC back end of any profile,
      and for nginx, no smuggling at every moment of every interleaving of
      writes, aborts, deliveries and reads ([CompTrace.trace_prefix]),
      with the boundary invariant;
    - [h1_chain]: an HTTP/1.1 chain front -> B -> back end in which B
      passes on, in order, the requests it took is safe end to end
      ([CompCompose.safe_trans]); [h1_chain_ngx_hap] instantiates it with
      nginx as B and HAProxy behind it.

    The count of protocol-specific proofs these replace is in
    [docs/composition.md], section 3. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Prefix SpRun Ambiguity Stream ReqFwd ReqFwdDev Expect
  NgxNgx TwoHop Refine CompSpec CompStream CompAgree CompRefine CompCompose CompTrace.
Import ListNotations.

(** ** The re-derived lemmas

    [ReqFwd.be_stream_prefix], [ReqFwdDev.be_stream_prefix_on],
    [Expect.be_stream_prefix_close] and [TwoHop.fbe_stream_prefix] are now
    proved from [CompRefine.hop_safe] (through [ReqFwd.be_stream_prefix_gen]
    for the first three), and [Stream.stream_fuel_comparable] from
    [CompStream.mstream_comparable]: their own inductions over the
    connection are gone.  [Refine.compose] rests on
    [Expect.be_stream_prefix_close] and so on [hop_safe] too.  The lemmas
    below record the reduction: each original is the generic theorem with
    its premise supplied. *)
Lemma faithful_close_cl P be : faithful_close_on P be -> faithful_cl P be.
Proof. exact (fun H => H). Qed.

Theorem pair_step_is_hop_safe P be fuel ws :
  faithful_close_on P be -> Forall P ws ->
  prefix_by eq (be_stream be fuel (qstream ws)) (map qw_view ws).
Proof.
  intros H Hws. rewrite be_stream_mstream.
  exact (hop_safe _ _ _ qw_bytes qw_view eq P (be_mr be) (faithful_cl_mr P be H) fuel ws Hws).
Qed.

Theorem stream_is_mstream p x : fst (stream p x) = mstream (spec_mr p) (S (length x)) x.
Proof. apply stream_fuel_mstream. Qed.

Lemma accept_subset_mr be' be :
  Refine.accept_subset be' be -> CompRefine.accept_subset (be_mr be') (be_mr be).
Proof.
  intros H x q r c E. unfold be_mr in *.
  destruct (be' x) as [[[[m t] b] r']|] eqn:E'; [|discriminate E].
  rewrite (H _ _ E'). exact E.
Qed.

(** A back end that refines a safe one is safe: [Refine.gamma_accept_subset]
    read through the generic [CompRefine.hop_refine_back]. *)
Theorem accept_subset_nosmuggle W be be' :
  Refine.accept_subset be' be -> gamma W be -> NoSmuggle W be'.
Proof.
  intros Hs Hg fuel ws Hws.
  pose proof (pair_step_is_hop_safe W be fuel ws Hg Hws) as P. rewrite be_stream_mstream in P.
  pose proof (hop_refine_back eq _ _ fuel _ _ (accept_subset_mr be' be Hs) P) as P'.
  rewrite <- be_stream_mstream in P'.
  destruct (prefix_eq_firstn qw_view _ ws P') as (k & Hk & E).
  exists k. split; [unfold forwarded; rewrite length_map; exact Hk|].
  unfold observed, forwarded. rewrite E, firstn_map. reflexivity.
Qed.

(** ** No smuggling at every moment, for real HTTP/1.1 back ends *)
Lemma faithful_tr_of be : faithful be -> faithful_tr qw_bytes qw_view eq qw_ok (be_mr be).
Proof.
  intros [Hn Hf]. split.
  - intros q r c E. unfold be_mr in E. rewrite Hn in E. discriminate E.
  - intros w y q r c Hw E. specialize (Hf w y Hw). unfold be_mr in E.
    destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r']|]; [|discriminate E].
    injection E as <- <- <-. destruct Hf as (-> & -> & -> & ->). auto.
Qed.

Lemma spec_accept_stable q : accept_stable (be_mr (be_spec q)).
Proof.
  intros x z v r c E. unfold be_mr, be_spec in *.
  destruct (spec q x) as [rq rest c0| |] eqn:S; [|discriminate E|discriminate E].
  rewrite (spec_prefix_accept _ _ _ _ _ _ S). injection E as <- <- <-. reflexivity.
Qed.

(** The HTTP/1.1 back end as a trace reader keeps the parser's three
    answers and its close flag: [ONeedMore] is a wait ([MMore], the
    trace's [SReadMore]), [OReject] closes, and an accepted request
    closes the connection exactly when the parser says so. *)
Definition spec_view_mr (q : Profile) : CompStream.mreader (bytes * bytes * bytes) byte := fun x =>
  match spec q x with
  | OAccept r rest c => MAcc (req_method r, req_target r, req_body r) rest c
  | OReject _ => MRej
  | ONeedMore => MMore
  end.

(** On a whole string it is the RFC stream function [Stream.stream_fuel]. *)
Lemma spec_view_mstream q fuel x :
  mstream (spec_view_mr q) fuel x =
  map (fun r => (req_method r, req_target r, req_body r)) (fst (stream_fuel q fuel x)).
Proof.
  rewrite stream_fuel_mstream. revert x. induction fuel as [|f IH]; intros x; [reflexivity|].
  cbn [mstream]. unfold spec_view_mr at 1, spec_mr at 1.
  destruct (spec q x) as [r rest c| |]; [|reflexivity|reflexivity].
  destruct c; cbn [map]; [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma spec_view_faithful q : faithful_tr qw_bytes qw_view eq qw_ok (spec_view_mr q).
Proof.
  destruct (faithful_spec q) as [Hn Hf]. split.
  - intros v r c E. unfold spec_view_mr in E. unfold be_spec in Hn.
    destruct (spec q []); discriminate.
  - intros w y v r c Hw E. specialize (Hf w y Hw). unfold spec_view_mr in E. unfold be_spec in Hf.
    destruct (spec q (qw_bytes w ++ y)) as [rq rest c0| |]; try discriminate E.
    injection E as <- <- _. destruct Hf as (-> & -> & -> & ->). auto.
Qed.

Lemma spec_view_stable q : accept_stable (spec_view_mr q).
Proof.
  intros x z v r c E. unfold spec_view_mr in *.
  destruct (spec q x) as [rq rest c0| |] eqn:S; try discriminate E.
  rewrite (spec_prefix_accept _ _ _ _ _ _ S). injection E as <- <- <-. reflexivity.
Qed.

Theorem h1_trace_safe q s :
  Reach byte qwrite (bytes * bytes * bytes) qw_bytes qw_ok (spec_view_mr q) s ->
  prefix_by eq (s_got _ _ _ s) (map qw_view (s_fwd _ _ _ s)) /\
  (s_bclosed _ _ _ s = false ->
   s_pos _ _ _ s = length (carrier qw_bytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s)))).
Proof.
  intros H. pose proof (spec_view_faithful q) as F.
  split; [exact (trace_prefix _ _ _ _ _ _ _ _ _ F (spec_view_stable q) s H)|].
  exact (trace_boundary _ _ _ _ _ _ _ _ _ F (spec_view_stable q) s H).
Qed.

(** Execution correspondence: however the bytes were delivered and
    whenever the back end read, what it has committed is what the RFC
    stream function returns first on the whole wire. *)
Theorem h1_trace_batch q s N :
  Reach byte qwrite (bytes * bytes * bytes) qw_bytes qw_ok (spec_view_mr q) s ->
  length (s_got _ _ _ s) <= N ->
  s_got _ _ _ s = firstn (length (s_got _ _ _ s))
    (map (fun r => (req_method r, req_target r, req_body r)) (fst (stream_fuel q N (wire _ _ _ qw_bytes s)))).
Proof.
  intros H L. rewrite <- spec_view_mstream.
  exact (trace_batch _ _ _ _ _ _ _ _ _ (spec_view_faithful q) (spec_view_stable q) s N H L).
Qed.

(** nginx: [NgxNgx.ngx_mr] keeps NMore as a wait and the close flag
    ([Connection: close], or an early answer [early]). *)
Lemma ngx_mr_faithful lim early : faithful_tr qw_bytes qw_view eq qw_ok (NgxNgx.ngx_mr lim early).
Proof.
  destruct (faithful_ngx lim) as [Hn Hf]. split.
  - intros v r c E. unfold NgxNgx.ngx_mr in E. unfold be_ngx in Hn.
    destruct (NgxReq.ngx_req lim []); discriminate.
  - intros w y v r c Hw E. specialize (Hf w y Hw). unfold NgxNgx.ngx_mr in E. unfold be_ngx in Hf.
    destruct (NgxReq.ngx_req lim (qw_bytes w ++ y)) as [m t vv fs b rest c0| |]; try discriminate E.
    injection E as <- <- _. destruct Hf as (-> & -> & -> & ->). auto.
Qed.

Lemma ngx_accept_stable lim early : accept_stable (NgxNgx.ngx_mr lim early).
Proof.
  intros x z v r c E. unfold NgxNgx.ngx_mr in *.
  destruct (NgxReq.ngx_req lim x) as [m t vv fs b rest c0| |] eqn:S; try discriminate E.
  rewrite (ngx_req_ext _ _ _ _ _ _ _ _ _ z S). injection E as <- <- <-. reflexivity.
Qed.

Theorem ngx_trace_safe lim early s :
  Reach byte qwrite (bytes * bytes * bytes) qw_bytes qw_ok (NgxNgx.ngx_mr lim early) s ->
  prefix_by eq (s_got _ _ _ s) (map qw_view (s_fwd _ _ _ s)) /\
  (s_bclosed _ _ _ s = false ->
   s_pos _ _ _ s = length (carrier qw_bytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s)))).
Proof.
  intros H. pose proof (ngx_mr_faithful lim early) as F.
  split; [exact (trace_prefix _ _ _ _ _ _ _ _ _ F (ngx_accept_stable lim early) s H)|].
  exact (trace_boundary _ _ _ _ _ _ _ _ _ F (ngx_accept_stable lim early) s H).
Qed.

(** nginx's incremental reads are its read loop on the whole wire. *)
Theorem ngx_trace_batch lim early s N :
  Reach byte qwrite (bytes * bytes * bytes) qw_bytes qw_ok (NgxNgx.ngx_mr lim early) s ->
  length (s_got _ _ _ s) <= N ->
  s_got _ _ _ s = firstn (length (s_got _ _ _ s)) (mstream (NgxNgx.ngx_mr lim early) N (wire _ _ _ qw_bytes s)).
Proof.
  intros H L. exact (trace_batch _ _ _ _ _ _ _ _ _ (ngx_mr_faithful lim early) (ngx_accept_stable lim early) s N H L).
Qed.

(** ** Two HTTP/1.1 hops

    A front end writes [ws1] to B; B takes requests off that connection
    and passes them on, in order, as its own writes [ws2] (a relay in the
    sense of [CompCompose]); C reads B's connection.  If both back ends
    are faithful for the writes they get, C takes a prefix of what the
    front end wrote. *)
Theorem h1_chain P1 P2 be1 be2 fuel ws1 ws2 :
  faithful_close_on P1 be1 -> faithful_close_on P2 be2 -> Forall P1 ws1 -> Forall P2 ws2 ->
  Relay (fun v => v) (be_stream be1 fuel (qstream ws1)) (map qw_view ws2) ->
  prefix_by eq (be_stream be2 fuel (qstream ws2)) (map qw_view ws1).
Proof.
  intros F1 F2 H1 H2 Hr.
  pose proof (pair_step_is_hop_safe P1 be1 fuel ws1 F1 H1) as S1.
  pose proof (pair_step_is_hop_safe P2 be2 fuel ws2 F2 H2) as S2.
  refine (safe_trans eq (fun v => v) eq eq _ _ _ _ S1 Hr S2 _).
  intros a b c -> ->. reflexivity.
Qed.

(** nginx in the middle, HAProxy behind, any strict front end. *)
Corollary h1_chain_ngx_hap lim fuel ws1 ws2 :
  Forall qw_ok ws1 -> Forall qw_ok ws2 ->
  Relay (fun v => v) (be_stream (be_ngx lim) fuel (qstream ws1)) (map qw_view ws2) ->
  prefix_by eq (be_stream be_hap fuel (qstream ws2)) (map qw_view ws1).
Proof.
  apply h1_chain; apply faithful_close_wider; [destruct (faithful_ngx lim) as [Hn Hf]|destruct faithful_hap as [Hn Hf]];
    (split; [exact Hn|exact Hf]).
Qed.
