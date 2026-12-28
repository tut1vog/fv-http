(** * HS644: the stream a response is delivered on, and where it came from

    HS640 paired the instances of a stream; this file asks what that
    pairing does and does not say about the origin of a response.

    - [resp_origin]: in every wire run, a response message delivered
      whole to the client on stream [i] as its [k]-th is the message the
      server generated on stream [i] as its [k]-th.  This is the
      response direction of HF-X's [HFXH2Msg.delivered_said], and it is
      general: no example, no extra hypothesis;
    - [req_origin]: the same in the request direction;
    - the converse fails: [lost_undelivered] is a run where the server
      generated the response whole and wrote it whole, and the client
      never has it whole - generation is not delivery;
    - [AfterRequest] is a necessary condition for a response to be an
      answer: by some point of the run the server had the whole request
      of that stream and had said nothing on that stream yet.
      [one_after] shows HS641's run meets it;
    - [early_no_request]: on HF-X's [early] the server never has a whole
      request on stream 1 at all, while the client has the response
      whole ([HFXH2Ex.answered_early]).  So "generated on the stream the
      request came on" does not give "generated in answer to that
      request".

    What this leaves open (P3).  [AfterRequest] is necessary, not
    sufficient: that the server's response was computed from that
    request is a fact about the server's own processing, which HF-X does
    not model - it belongs to a server model (SD-TR's transaction
    refinement), not to the protocol's framing.  This file states the
    protocol-level part and registers the rest.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Ex XOne XOneView XOneDec XOneH2 HSH2Origin HSH2Pair HSH2One HSH2Two HSH2Proj.
From FvHttp Require XH2.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** Delivery names the generator *)

Theorem resp_origin pol limit t s i k m :
  WRun pol limit t s -> Delivered t Client i k m -> Generated t Server i k m.
Proof. intros R D. exact (delivered_said _ _ _ _ Client i k m R D). Qed.

Theorem req_origin pol limit t s i k m :
  WRun pol limit t s -> Delivered t Server i k m -> Generated t Client i k m.
Proof. intros R D. exact (delivered_said _ _ _ _ Server i k m R D). Qed.

(** ** The converse fails: generated and written is not delivered *)

(** In [HFXH2Ex.lost] the server generated the response whole and wrote
    it whole, ten of the twelve octets of its last frame arrived, and
    that frame is never read ([HFXH2Ex.cut_short]).  The client has no
    whole message on stream 1. *)
Theorem lost_undelivered :
  Generated (told lost) Server 1 0 (said_units Server 1 (told lost)) /\
  forall m, ~ Delivered (told lost) Client 1 0 m.
Proof.
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
  intros m (N & W). vm_compute in N. injection N as <-.
  destruct W as (m0 & u & E & H). symmetry in E.
  apply app_eq_unit in E as [(_ & E)|(_ & E)]; [|discriminate E].
  injection E as E'. subst u. destruct H as [F|(_ & F)]; vm_compute in F; discriminate F.
Qed.

(** ** A necessary condition for being an answer *)

(** By some point of the run the server had the whole request of that
    stream, and had said nothing on that stream up to then. *)
Definition AfterRequest (t : list wev) (i k : nat) (q r : list uinst) : Prop :=
  Delivered t Server i 0 q /\ Generated t Server i k r /\
  exists t1 t2, t = t1 ++ t2 /\ kept_units Server i t1 = q /\ said_units Server i t1 = [].

Theorem one_after :
  AfterRequest (told one) 1 0 (kept_units Server 1 (told one)) (said_units Server 1 (told one)).
Proof.
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
  exists (firstn 4 (told one)), (skipn 4 (told one)).
  split; [symmetry; apply firstn_skipn|]. split; vm_compute; reflexivity.
Qed.

(** On [HFXH2Ex.early] the client has the response whole while the server
    never has a whole request on that stream, so no [AfterRequest] can
    hold there: the stream of a response does not make it an answer. *)
Theorem early_no_request : forall m, ~ Delivered (told early) Server 1 0 m.
Proof.
  intros m (N & W). vm_compute in N. injection N as <-.
  destruct W as (m0 & u & E & H). symmetry in E.
  apply app_eq_unit in E as [(_ & E)|(_ & E)]; [|discriminate E].
  injection E as E'. subst u. destruct H as [F|(_ & F)]; vm_compute in F; discriminate F.
Qed.

Theorem early_not_after : forall q r k, ~ AfterRequest (told early) 1 k q r.
Proof. intros q r k (D & _ & _). exact (early_no_request q D). Qed.

(** ** F289: one request, several response instances

    [HSH2Pair.Exchange] asks for the same stream and the same place on
    both sides, which fits a request answered once.  With an interim
    response the places part company: the request is instance [(i, 0)],
    the 1xx is response instance [(i, 0)] and the final response is
    [(i, 1)].  [again] is such a run - a 103 before the 200 - and on it
    [Exchange] cannot pair the final response with the request at all,
    because there is no request instance at place 1.

    In SD-TR's vocabulary ([docs/sd-tr-v-d.md]) this is the part of
    [TRSync.ProtocolState] that keeps the kind of a response: what the
    interim answer must not do is end the transaction. *)

Definition again : list act :=
  pass_ Client magic_len (head_ 1 5 (get_ ++ auth (B "a"))) ++
  pass_ Server 0 (head_ 1 4 ([o 72; o 3] ++ B "103")) ++
  pass_ Server 0 (head_ 1 4 ok_) ++
  pass_ Server 0 (data_ 1 1 (B "hi")).

Theorem again_goes : goes again = true.
Proof. vm_compute. reflexivity. Qed.

(** The request instance [(1, 0)] against the two response instances. *)
Definition Answers (t : list wev) (i j : nat) (q r : list uinst) : Prop :=
  ReqInst t i 0 q /\ RspInst t i j r.
Definition FinalKind (r : list uinst) : bool :=
  match rev r with u :: _ => fin_of (u_item u) | [] => false end.

Theorem again_answers :
  exists q r0 r1,
    Answers (told again) 1 0 q r0 /\ Answers (told again) 1 1 q r1 /\
    FinalKind r0 = false /\ FinalKind r1 = true /\
    interim_unit (hd (mkUnit 0 0 0 Rst) r0) = true.
Proof.
  pose proof (told_runs again ltac:(vm_compute; reflexivity)) as R.
  exists (said_units Client 1 (told again)),
         (hd [] (parts (said_units Server 1 (told again)))),
         (hd [] (tl (parts (said_units Server 1 (told again))))).
  assert (Q : ReqInst (told again) 1 0 (said_units Client 1 (told again)))
    by (split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]).
  (* the interim answer is whole by being interim, not by ending the stream *)
  assert (W0 : Whole_ (hd [] (parts (said_units Server 1 (told again))))).
  { eexists [], _. split; [vm_compute; reflexivity|].
    right. split; [reflexivity|vm_compute; reflexivity]. }
  split; [split; [exact Q|split; [vm_compute; reflexivity|exact W0]]|].
  split; [split; [exact Q|split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]]|].
  split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.

(** [Exchange] cannot pair them: there is no request instance at place 1. *)
Theorem again_no_exchange : forall q r, ~ Exchange (told again) 1 1 q r.
Proof.
  intros q r ((N & _) & _). vm_compute in N. discriminate N.
Qed.

(** [Exchange] is the one-answer case of [Answers]. *)
Theorem exchange_answers t i q r : Exchange t i 0 q r <-> Answers t i 0 q r.
Proof. split; intros H; exact H. Qed.

(** ** F290: what the identity attribution rests on

    [h2obs aid] files each response the client read under the stream it
    came on.  That key is not the projection's invention: in the audit
    observation every response frame carries its stream, and
    [XOneH2.rw_id] says each write of [rw] has that stream both as its
    key and as the carrier of its instance identity.  What the key
    cannot do is make the response an answer: that is [TransactionLink]
    in SD-TR's sense, which asks for the response written for that very
    request, and [early_not_after] shows the stream does not give it.

    On HS642's run no other attribution survives: moving the key of any
    write away from its stream is judged a violation. *)

Theorem aid_reads_the_record y :
  In y (rw (obs_chrono (told two)) [1; 3]) ->
  exists s, In s [1; 3] /\ wk y = Some s /\ fst (wi y) = s.
Proof.
  intros I. destruct (rw_id (obs_chrono (told two)) [1; 3] y I) as (s & S & K & F & _).
  exists s. split; [exact S|split; [exact K|exact F]].
Qed.

Theorem aid_not_free att :
  wfb (h2obs att (obs_chrono (told two)) [1; 3] (srv_of (told two) [1; 3])) = true ->
  att (Some 1) <> Some 1 ->
  X1Viol (h2obs att (obs_chrono (told two)) [1; 3] (srv_of (told two) [1; 3])).
Proof.
  intros W N.
  destruct (rw (obs_chrono (told two)) [1; 3]) as [|y l] eqn:E; [vm_compute in E; discriminate E|].
  assert (K : wk y = Some 1) by (vm_compute in E; injection E as <- _; reflexivity).
  apply (viol_of att _ _ _ 0 y W).
  - vm_compute. reflexivity.
  - rewrite E. unfold indexed. cbn [length seq combine]. left. reflexivity.
  - rewrite K. exact N.
Qed.
