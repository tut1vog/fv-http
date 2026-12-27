(** * SD-II-T-I, HTTP/2 executions from HF (T01-T04, T06, T09)

    Real executions of [HFH2AuditSession.run] (client side, decoded
    fields): two requests on streams 1 and 3 of one connection, answered
    in request order ([inorder]) and in the other order ([reverse]).
    Each stream's exchange is an [HFH2AuditSession.session_exchange]
    on the same execution. *)
From Stdlib Require Import List ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Examples
  HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2StateErrors HFH2StateEx
  HFH2EnvelopeSignals HFH2Audit HFH2AuditSession HFH2AuditEx.
Import ListNotations String.StringSyntax.

Definition q (i : nat) := Frame Local i (Fields (HFH2Frames.Headers true) get).
Definition h (i : nat) := Frame Remote i (Fields (HFH2Frames.Headers false) ok).
Definition d (i : nat) (b : bytes) := Frame Remote i (Payload true b 2).

Definition b1 := write blank 1 HalfLocal.
Definition b13 := write b1 3 HalfLocal.

Ltac take t := apply (Take _ _ _ _ _ _ t); [reflexivity| |];
  [split; [unfold in_range; lia|try discriminate]|try (intros _; exact I)].

Lemma open1 : move normal start (q 1) (Snap b1 None []).
Proof.
  apply (Ordinary normal start Local 1 _ (Headers true) b1); [reflexivity|reflexivity|].
  split; [|intros t _ _; exact I].
  apply (Take _ _ _ _ _ _ HalfLocal); [reflexivity| |intros _; exact I].
  split; [unfold in_range; lia|]. intros _.
  split; [split; [unfold in_range; lia|reflexivity]|]. intros j I. contradiction.
Qed.

Lemma open3 : move normal (Snap b1 None []) (q 3) (Snap b13 None []).
Proof.
  change (Snap b13 None []) with (advance_book (Snap b1 None []) b13).
  apply (Ordinary normal _ Local 3 _ (Headers true) b13); [reflexivity|reflexivity|].
  split; [|intros t _ _; exact I].
  apply (Take _ _ _ _ _ _ HalfLocal); [reflexivity| |intros _; exact I].
  split; [unfold in_range; lia|]. intros _.
  split; [split; [unfold in_range; lia|reflexivity]|]. intros j [<-|[]]. lia.
Qed.

Lemma head_on (b : book) i : in_range i -> view b i = HalfLocal -> move normal (Snap b None []) (h i) (Snap (write b i HalfLocal) None []).
Proof.
  intros R V. change (Snap (write b i HalfLocal) None []) with (advance_book (Snap b None []) (write b i HalfLocal)).
  apply (Ordinary normal _ Remote i _ (Headers false) (write b i HalfLocal)); [reflexivity|discriminate|].
  split; [|intros t _ E; exfalso; destruct E as (E & _); cbn in E; rewrite V in E; discriminate E].
  apply (Take _ _ _ _ _ _ HalfLocal); cbn [streams]; [rewrite V; reflexivity| |intros (E & _); rewrite V in E; discriminate E].
  split; [exact R|]. unfold allocate. rewrite V. discriminate.
Qed.

Lemma data_on (b : book) i x : in_range i -> view b i = HalfLocal -> move normal (Snap b None []) (d i x) (Snap (write b i Closed) None []).
Proof.
  intros R V. change (Snap (write b i Closed) None []) with (advance_book (Snap b None []) (write b i Closed)).
  apply (Ordinary normal _ Remote i _ (Data true) (write b i Closed)); [reflexivity|discriminate|].
  split; [|exact I].
  apply (Take _ _ _ _ _ _ Closed); cbn [streams]; [rewrite V; reflexivity| |intros (E & _); rewrite V in E; discriminate E].
  split; [exact R|]. unfold allocate. rewrite V. discriminate.
Qed.

Lemma r1 : in_range 1. Proof. unfold in_range; lia. Qed.
Lemma r3 : in_range 3. Proof. unfold in_range; lia. Qed.

Ltac vw := cbn [view write b13 b1 blank allocate]; reflexivity.

(** Responses: stream 1 gets [hi], stream 3 gets [yo]; both [ok]
    (content-length 2). *)
Definition inorder := [q 1; q 3; h 1; d 1 (B "hi"); h 3; d 3 (B "yo")].
Definition reverse := [q 1; q 3; h 3; d 3 (B "yo"); h 1; d 1 (B "hi")].

Definition t_in := write (write (write (write b13 1 HalfLocal) 1 Closed) 3 HalfLocal) 3 Closed.
Definition t_rev := write (write (write (write b13 3 HalfLocal) 3 Closed) 1 HalfLocal) 1 Closed.

Lemma run_in : run normal start inorder (Snap t_in None []).
Proof.
  eapply Next; [exact open1|]. eapply Next; [exact open3|].
  eapply Next; [apply head_on; [exact r1|vw]|]. eapply Next; [apply data_on; [exact r1|vw]|].
  eapply Next; [apply head_on; [exact r3|vw]|]. eapply Next; [apply data_on; [exact r3|vw]|]. constructor.
Qed.

Lemma run_rev : run normal start reverse (Snap t_rev None []).
Proof.
  eapply Next; [exact open1|]. eapply Next; [exact open3|].
  eapply Next; [apply head_on; [exact r3|vw]|]. eapply Next; [apply data_on; [exact r3|vw]|].
  eapply Next; [apply head_on; [exact r1|vw]|]. eapply Next; [apply data_on; [exact r1|vw]|]. constructor.
Qed.

Lemma resp2 (x : bytes) : length x = 2 -> response base (B "GET") 200 ok [Head false ok; Chunk true x].
Proof.
  intros L. split; [exact valid_ok|]. split; [lia|].
  split; [reflexivity|]. exists [],false,[Chunk true x].
  split; [reflexivity|]. split; [constructor|]. split; [constructor|].
  split; [unfold trailer_free; lia|].
  change (check_length ok [Chunk true x]).
  intros n [_ [_ F]]. inversion F; subst. cbn [octets fold_right content]. rewrite L. reflexivity.
Qed.

Ltac exch := split; [reflexivity|]; split; [cbn [limit_of received]; lia|];
  split; [split; [cbn; intros H; intuition discriminate|discriminate]|];
  split; [exact complete_get|apply resp2; reflexivity].

(** T03, T04: both streams of each execution complete, in either order. *)
Theorem in_1 : session_exchange normal base [] 1 (B "GET") 200 get ok inorder (Snap t_in None []).
Proof.
  exists start. split; [constructor|]. split; [reflexivity|]. split; [eexists _, _; reflexivity|].
  split; [exact run_in|]. exch.
Qed.

Lemma run_tail (os : list observation) t : run normal start (q 1 :: os) t -> run normal (Snap b1 None []) os t.
Proof.
  intros R. inversion R as [|s o t1 os' u M R' E1 E2]; subst.
  assert (E : t1 = Snap b1 None []).
  { inversion M as [d0 i e op n O _ T| | | |]; subst. cbn in O. injection O as <-.
    destruct T as (S & _). inversion S as [t0 A _ _]; subst. cbn in A. injection A as <-. reflexivity. }
  subst t1. exact R'.
Qed.

Lemma pre1 : run normal start [q 1] (Snap b1 None []).
Proof. eapply Next; [exact open1|constructor]. Qed.

Theorem in_3 : session_exchange normal base [q 1] 3 (B "GET") 200 get ok (tl inorder) (Snap t_in None []).
Proof.
  exists (Snap b1 None []). split; [exact pre1|]. split; [vw|]. split; [eexists _, _; reflexivity|].
  split; [exact (run_tail _ _ run_in)|]. exch.
Qed.

Theorem rev_1 : session_exchange normal base [] 1 (B "GET") 200 get ok reverse (Snap t_rev None []).
Proof.
  exists start. split; [constructor|]. split; [reflexivity|]. split; [eexists _, _; reflexivity|].
  split; [exact run_rev|]. exch.
Qed.

Theorem rev_3 : session_exchange normal base [q 1] 3 (B "GET") 200 get ok (tl reverse) (Snap t_rev None []).
Proof.
  exists (Snap b1 None []). split; [exact pre1|]. split; [vw|]. split; [eexists _, _; reflexivity|].
  split; [exact (run_tail _ _ run_rev)|]. exch.
Qed.

(** ** From an HF execution to the attribution observation (T05, T06)

    HF's client-side audit gives the client's written requests and, per
    stream, the events it received.  The server side is not in
    [HFH2AuditSession] (it fixes [Client]); on one connection with
    in-order delivery the server reads the frames the client wrote and
    writes the frames the client received.  That is an assumption of
    this extraction, named here, not an HF theorem (T1-5).

    The client attributes the events of stream [i] to the request of
    stream [i]: [HFH2AuditSession.associated] projects both halves by
    the same identifier.  So an HF execution gives a consistent
    observation by construction ([hf_cons]): HF guarantees the
    attribution of a compliant endpoint, and a misattribution can only
    come from a component that does not attribute by stream, such as an
    intermediary mapping streams ([order_proxy]). *)
From FvHttp Require XStream.

Definition evs := list event.
Definition sreq os i : evs := project i (half Local os).
Definition srsp os i : evs := project i (half Remote os).

Definition xobs_of (ks : list nat) os : @XStream.xobs evs :=
  XStream.XObs (map (fun i => (i, sreq os i)) ks) (map (fun i => (i, sreq os i)) ks)
    (map (fun i => (i, srsp os i)) ks) (map (fun i => (i, srsp os i)) ks) [].

Definition full (_ : evs) : Prop := True.

Theorem hf_cons ks os : XStream.XCons eq (xobs_of ks os).
Proof. split; intros k v I; exists v; split; [exact I|reflexivity|exact I|reflexivity]. Qed.

Lemma keys_map (f : nat -> evs) ks : XStream.keys (map (fun i => (i, f i)) ks) = ks.
Proof. unfold XStream.keys. rewrite map_map. apply map_id. Qed.

(** F201: [hf_safe] is a structural fact of the mirrored observation,
    not a safety result about an execution.  It asks nothing of [os]
    (not even that it is a run of HF), nothing of [ks] (not that the
    streams occur), and [full] is [True]: the server side copies the
    client side.  [mirror_empty] is the control: no event at all, two
    keys, safe.  The verdicts that use HCC-X0's own [XCand.mfull]
    ([XRun]) are not trivial in this way ([XRun.x0_empty_gap]), but the
    consistency half is still mirrored. *)
Theorem hf_safe ks os : NoDup ks -> XStream.XSafe eq full (xobs_of ks os).
Proof.
  intros D. split; [|split; [|exact (hf_cons ks os)]].
  - unfold XStream.XWF, xobs_of. cbn [XStream.wq XStream.rq XStream.wr XStream.rr XStream.cx]. rewrite !keys_map.
    split; [exact D|split; [exact D|split; [exact D|split; [exact D|split; [intros k K; exact K|intros k []]]]]].
  - unfold XStream.XComplete, xobs_of. cbn [XStream.wq XStream.rq XStream.wr XStream.rr XStream.cx]. rewrite !keys_map.
    split; [intros k K; exact K|split; [intros k K; left; exact K|intros x _; exact I]].
Qed.

Theorem mirror_empty : XStream.XSafe eq full (xobs_of [1; 3] []).
Proof. apply hf_safe. repeat constructor; cbn; intuition discriminate. Qed.

(** T03, T04 on the two HF executions: safe in either completion order. *)
Theorem inorder_safe : XStream.XSafe eq full (xobs_of [1; 3] inorder).
Proof. apply hf_safe. repeat constructor; cbn; intuition discriminate. Qed.

Theorem reverse_safe : XStream.XSafe eq full (xobs_of [1; 3] reverse).
Proof. apply hf_safe. repeat constructor; cbn; intuition discriminate. Qed.

(** The two executions carry the same per-stream messages: only the
    order of completion differs. *)
Theorem same_streams i : sreq inorder i = sreq reverse i /\ srsp inorder i = srsp reverse i.
Proof.
  unfold sreq, srsp, inorder, reverse, q, h, d, project, for_stream. cbn [half flat_map app fst snd].
  destruct (Nat.eqb i 1) eqn:E1, (Nat.eqb i 3) eqn:E3; cbn [app]; try (split; reflexivity).
  apply Nat.eqb_eq in E1, E3. lia.
Qed.

(** A component that attributes the responses of [reverse] by their
    order of completion (as an HTTP/1.1 reader does) takes [yo] as the
    answer to stream 1: a violation, on the same HF execution. *)
Definition order_proxy : @XStream.xobs evs :=
  let o := xobs_of [1; 3] reverse in
  XStream.XObs (XStream.wq o) (XStream.rq o) (XStream.wr o) [(1, srsp reverse 3); (3, srsp reverse 1)] [].

Theorem order_proxy_viol : XStream.XViol eq order_proxy.
Proof.
  apply XStream.misattributed_viol.
  - cbn. split; [repeat constructor; cbn; intuition discriminate|].
    split; [repeat constructor; cbn; intuition discriminate|].
    split; [repeat constructor; cbn; intuition discriminate|].
    split; [repeat constructor; cbn; intuition discriminate|].
    split; [intros k K; exact K|intros k []].
  - exists 1, (srsp reverse 3), (srsp reverse 1). split; [left; reflexivity|split; [left; reflexivity|]].
    vm_compute. intros E. discriminate E.
Qed.

(** F200 on HF: the same execution with the same content [hi] on both
    streams.  Attribution by order of completion takes stream 3's
    response for stream 1 and stream 1's for stream 3, and the
    observation it gives is the correct one, literally: HCC-X0 accepts
    it ([XRun.h2_same_proxy]).  [order_proxy_viol] holds only because
    [hi] and [yo] differ. *)
Definition same_rev := [q 1; q 3; h 3; d 3 (B "hi"); h 1; d 1 (B "hi")].

Lemma run_same : run normal start same_rev (Snap t_rev None []).
Proof.
  eapply Next; [exact open1|]. eapply Next; [exact open3|].
  eapply Next; [apply head_on; [exact r3|vw]|]. eapply Next; [apply data_on; [exact r3|vw]|].
  eapply Next; [apply head_on; [exact r1|vw]|]. eapply Next; [apply data_on; [exact r1|vw]|]. constructor.
Qed.

Definition same_proxy : @XStream.xobs evs :=
  let o := xobs_of [1; 3] same_rev in
  XStream.XObs (XStream.wq o) (XStream.rq o) (XStream.wr o) [(1, srsp same_rev 3); (3, srsp same_rev 1)] [].

Theorem same_proxy_correct : same_proxy = xobs_of [1; 3] same_rev /\ XStream.XSafe eq full same_proxy.
Proof.
  assert (E : same_proxy = xobs_of [1; 3] same_rev) by (vm_compute; reflexivity).
  split; [exact E|]. rewrite E. apply hf_safe. repeat constructor; cbn; intuition discriminate.
Qed.

(** The keys of the HTTP/2 instances come from the executions: a stream
    has a request and a response in the run exactly when it is 1 or 3. *)
Theorem keys_of_runs os : In os [inorder; reverse; same_rev] -> forall i,
  (sreq os i <> [] /\ srsp os i <> []) <-> In i [1; 3].
Proof.
  intros O i. destruct (Nat.eq_dec i 1) as [->|N1].
  { destruct O as [<-|[<-|[<-|[]]]]; vm_compute; (split; [intros _; auto|intros _; split; discriminate]). }
  destruct (Nat.eq_dec i 3) as [->|N3].
  { destruct O as [<-|[<-|[<-|[]]]]; vm_compute; (split; [intros _; auto|intros _; split; discriminate]). }
  assert (B1 : (i =? 1) = false) by (apply Nat.eqb_neq; exact N1). assert (B3 : (i =? 3) = false) by (apply Nat.eqb_neq; exact N3).
  split; [|intros [E|[E|[]]]; lia]. intros (A & _). exfalso; apply A.
  destruct O as [<-|[<-|[<-|[]]]]; unfold sreq, project, inorder, reverse, same_rev, q, h, d; cbn [half flat_map app fst snd]; unfold for_stream; cbn [fst]; rewrite ?B1, ?B3; reflexivity.
Qed.

(** ** T08, T09: an early response and a cancelled stream

    A frame on a stream that is already active: no identifier is
    allocated and no stream starts. *)
Lemma on_active (b : book) dd i e op t : in_range i -> message_op e = Some op -> active_state (view b i) = true ->
  advance Client (view b i) dd op = Some t ->
  move normal (Snap b None []) (Frame dd i e) (Snap (write b i t) None []).
Proof.
  intros R O A V. change (Snap (write b i t) None []) with (advance_book (Snap b None []) (write b i t)).
  apply (Ordinary normal _ dd i e op (write b i t)); [exact O|intros _ E; cbn in E; rewrite E in A; discriminate A|].
  split.
  - apply (Take _ _ _ _ _ _ t); cbn [streams]; [exact V| |intros (E & _); rewrite A in E; discriminate E].
    split; [exact R|]. unfold allocate. destruct (view b i); try discriminate; reflexivity.
  - destruct op; try exact I. intros t' _ (E & _). cbn in E. rewrite A in E. discriminate E.
Qed.

(** The request headers without END_STREAM (more request content
    would follow); the server answers completely; the client then resets
    the stream.  A legal early response (RFC 9113 §8.1). *)
Definition qopen := Frame Local 1 (Fields (HFH2Frames.Headers false) get).
Definition early := [qopen; h 1; d 1 (B "hi"); Control Local 1 Reset].

Definition e1 := write blank 1 Open.
Definition e2 := write e1 1 Open.
Definition e3 := write e2 1 HalfRemote.
Definition e4 := write e3 1 Closed.

Lemma run_early : run normal start early (Snap e4 None [1]).
Proof.
  eapply Next.
  { apply (Ordinary normal start Local 1 _ (Headers false) e1); [reflexivity|reflexivity|].
    split; [|intros t _ _; exact I].
    apply (Take _ _ _ _ _ _ Open); [reflexivity| |intros _; exact I].
    split; [unfold in_range; lia|]. intros _.
    split; [split; [unfold in_range; lia|reflexivity]|]. intros j I. contradiction. }
  eapply Next; [apply (on_active _ _ _ _ (Headers false) Open); [exact r1|reflexivity|vw|vw]|].
  eapply Next; [apply (on_active _ _ _ _ (Data true) HalfRemote); [exact r1|reflexivity|vw|vw]|].
  eapply Next.
  { apply (Manage normal _ Local 1 Reset e4); [auto|]. split; [|exact I].
    apply (Take _ _ _ _ _ _ Closed); cbn [streams]; [vw| |intros (E & _); discriminate E].
    split; [exact r1|]. intros E; discriminate E. }
  constructor.
Qed.

(** The early response is attributed to its stream; the request is
    recorded as far as it was sent.  Safe: no complete request is needed
    to attribute a response. *)
Theorem early_safe : XStream.XSafe eq full (xobs_of [1] early).
Proof. apply hf_safe. repeat constructor; intros []. Qed.

Theorem early_request_open : sreq early 1 = [Head false get] /\ srsp early 1 = [Head false ok; Chunk true (B "hi")].
Proof. split; reflexivity. Qed.

(** F205: the same execution without the final reset.  The request
    stream is still half-open on the client's side (more request content
    may follow); the response is complete. *)
Definition early_open := [qopen; h 1; d 1 (B "hi")].

Lemma run_early_open : run normal start early_open (Snap e3 None []).
Proof.
  eapply Next.
  { apply (Ordinary normal start Local 1 _ (Headers false) e1); [reflexivity|reflexivity|].
    split; [|intros t _ _; exact I].
    apply (Take _ _ _ _ _ _ Open); [reflexivity| |intros _; exact I].
    split; [unfold in_range; lia|]. intros _.
    split; [split; [unfold in_range; lia|reflexivity]|]. intros j I. contradiction. }
  eapply Next; [apply (on_active _ _ _ _ (Headers false) Open); [exact r1|reflexivity|vw|vw]|].
  eapply Next; [apply (on_active _ _ _ _ (Data true) HalfRemote); [exact r1|reflexivity|vw|vw]|].
  constructor.
Qed.

(** The two executions give the same per-stream messages: the reset is
    a control event, not part of either half's message. *)
Theorem early_same_streams : sreq early 1 = sreq early_open 1 /\ srsp early 1 = srsp early_open 1 /\
  view e3 1 = HalfRemote /\ view e4 1 = Closed.
Proof. repeat split; reflexivity. Qed.

(** T09: HF's cancelled request ([HFH2AuditEx.cancelled_request]): the
    request on stream 3, then a local reset, no response.  With the
    cancellation recorded, safe. *)
Definition cancel_obs : @XStream.xobs evs :=
  XStream.XObs [(3, sreq [outbound; Control Local 3 Reset] 3)] [(3, sreq [outbound; Control Local 3 Reset] 3)] [] [] [3].

Theorem cancel_safe : run normal start [outbound; Control Local 3 Reset] cancelled /\ XStream.XSafe eq full cancel_obs.
Proof.
  split; [exact cancelled_request|].
  split; [|split].
  - split; [repeat constructor; intros []|]. split; [repeat constructor; intros []|].
    split; [constructor|]. split; [constructor|]. split; [intros k []|intros k _ []].
  - split; [intros k K; exact K|split; [intros k [<-|[]]; right; left; reflexivity|intros x _; exact I]].
  - split; [intros k v I; exists v; split; [exact I|reflexivity]|intros k r []].
Qed.

(** Without the cancellation in the observation, the same execution is a
    gap. *)
Theorem cancel_unrecorded_gap : XStream.XGap eq full (XStream.XObs (XStream.wq cancel_obs) (XStream.rq cancel_obs) [] [] []).
Proof.
  split; [|split].
  - split; [repeat constructor; intros []|]. split; [repeat constructor; intros []|].
    split; [constructor|]. split; [constructor|]. split; [intros k []|intros k []].
  - intros (_ & C & _). destruct (C 3 (or_introl eq_refl)) as [[]|[]].
  - split; [intros k v I; exists v; split; [exact I|reflexivity]|intros k r []].
Qed.

(** ** T07: an interim response (103) before the final one, on one stream *)
Definition hint (i : nat) := Frame Remote i (Fields (HFH2Frames.Headers false) hints).
Definition interim := [q 1; hint 1; h 1; d 1 (B "hi")].
Definition t_int := write (write (write b1 1 HalfLocal) 1 HalfLocal) 1 Closed.

Lemma hint_on (b : book) i : in_range i -> view b i = HalfLocal -> move normal (Snap b None []) (hint i) (Snap (write b i HalfLocal) None []).
Proof.
  intros R V. apply (on_active b Remote i _ (Headers false) HalfLocal R); [reflexivity|rewrite V; reflexivity|rewrite V; reflexivity].
Qed.

Lemma run_int : run normal start interim (Snap t_int None []).
Proof.
  eapply Next; [exact open1|]. eapply Next; [apply hint_on; [exact r1|vw]|].
  eapply Next; [apply head_on; [exact r1|vw]|]. eapply Next; [apply data_on; [exact r1|vw]|]. constructor.
Qed.

Theorem int_1 : session_exchange normal base [] 1 (B "GET") 200 get ok interim (Snap t_int None []).
Proof.
  exists start. split; [constructor|]. split; [reflexivity|]. split; [eexists _, _; reflexivity|].
  split; [exact run_int|]. split; [reflexivity|]. split; [cbn [limit_of received]; lia|].
  split; [split; [cbn; intros H; intuition discriminate|discriminate]|].
  split; [exact complete_get|].
  split; [exact valid_ok|]. split; [lia|]. split; [reflexivity|].
  exists [Head false hints],false,[Chunk true (B "hi")].
  split; [reflexivity|]. split.
  - constructor; [|constructor]. exists 103,hints. split; [reflexivity|]. split; [exact valid_hints|lia].
  - split; [constructor|]. split; [unfold trailer_free; lia|].
    change (check_length ok [Chunk true (B "hi")]).
    intros n [_ [_ F]]. inversion F; subst. reflexivity.
Qed.

(** The interim and the final response travel on the request's stream;
    attribution does not distinguish them, and the observation is safe. *)
Theorem interim_safe : XStream.XSafe eq full (xobs_of [1] interim) /\ srsp interim 1 = [Head false hints; Head false ok; Chunk true (B "hi")].
Proof. split; [apply hf_safe; repeat constructor; intros []|reflexivity]. Qed.
