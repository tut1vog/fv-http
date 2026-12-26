(** Completed and drained ordinary HTTP/1.1 transactions. The initial
    buffer may contain bytes left by a previous pipelined request. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFServerRead
  HFH1Detail HFProxy HFSeq HFIngress HFIngressRun HFIngressDecisionRun
  HFIngressReview HFIngressChecked HFIngressLines HFIngressExpect.
Import ListNotations.

Fixpoint later (h : list tick) : bytes :=
  match h with
  | [] => []
  | Receive part :: t => later t ++ part
  | _ :: t => later t end.

Lemma collected x h : HFIngressExpect.input x h = x ++ later h.
Proof.
  induction h as [|e t IH]; [now rewrite app_nil_r|].
  destruct e; cbn; rewrite IH; try reflexivity; now rewrite app_assoc.
Qed.

Record exchange := Exchange {
  before_head : list bytes;
  recognized_at : bytes;
  ticks : list tick;
  message : request;
  treatment : handling;
  remainder : bytes;
  must_close : bool
}.
Definition arrived a := concat (before_head a) ++ later (ticks a).
Definition actor (who : option proxy) := match who with Some _ => true | _ => false end.

Section Run.
Variable decode : list field -> bytes -> bytes -> Prop.
Variable stays : nat -> exchange -> Prop.
Variable refuse : request -> Prop.
Variable established : request -> handling -> Prop.
Variable declines : nat -> Prop.
Variable lim : limits.
Variable lv : level.
Variable who : option proxy.
Variable old : bool.
Variable by_head : request -> resp -> Prop.

Definition complete b a :=
  let q := message a in
  let h := ticks a in
  let x := recognized_at a in
  recognition q b (before_head a) x /\
  settled lv who old by_head x q h /\
  In Processed h /\ ~ In Interrupted h /\ answered h /\
  lines_checked lenient_req declines lim lv EOpen
    (HFIngressExpect.input x h) (SRead q (remainder a) (must_close a)) /\
  eligible decode refuse q (treatment a).

Definition permits i a m :=
  m = Ended \/ (m = Open /\ MayGoOn (actor who) (message a) (must_close a) /\
      stays i a).

Definition record_of a := (message a,treatment a).
Definition advance s a m := State (HFIngressRun.input s ++ arrived a)
  (log s ++ [record_of a]) (remainder a) m.

Inductive commits : state -> exchange -> state -> Prop :=
| commit s a m :
    phase s = Open -> complete (buffer s) a -> permits (length (log s)) a m ->
    commits s a (advance s a m).

Theorem frame b a :
  complete b a ->
  FramedRequest lenient_req (b ++ arrived a) (message a) (remainder a) (must_close a).
Proof.
  intros (R & _ & _ & _ & _ & L & _).
  destruct L as [[_ V]|[_ [C _]]]; [discriminate|].
  apply HFIngressChecked.read in C. rewrite collected, (proj1 (first_complete _ _ _ _ R)) in C.
  unfold arrived. now rewrite app_assoc.
Qed.

Definition any_position q how := exists i a, stays i a /\ message a = q /\ treatment a = how.
Definition live := HFIngressRun.reachable decode any_position (actor who) refuse established.

Theorem preserves s a t : commits s a t -> live s -> live t.
Proof.
  intros C L. inversion C as [u w m P F N]; subst.
  destruct s as [all log b phase]. cbn in P. subst phase.
  unfold advance. cbn. eapply Advance.
  - eapply Advance; [exact L|apply Feed].
  - eapply Commit with (p:=lenient_req) (c:=must_close a).
    + reflexivity.
    + exact (frame _ _ F).
    + destruct F as (_ & _ & _ & _ & _ & _ & H). exact H.
    + destruct N as [->|[-> [G A]]]; [exact I|]. split; [exact G|]. exists (length log),a. auto.
Qed.

Inductive session : state -> list exchange -> state -> Prop :=
| nil_session s : session s [] s
| extend_session s a t rest u : commits s a t -> session t rest u ->
    session s (a::rest) u.

Theorem run_live s es t : session s es t -> live s -> live t.
Proof. induction 1; [auto|]. intros L. apply IHsession. eapply preserves; eauto. Qed.

Theorem logged s es t :
  session s es t -> log t = log s ++ map record_of es.
Proof.
  induction 1; [now rewrite app_nil_r|]. inversion H; subst.
  rewrite IHsession. cbn [advance log map]. now rewrite <- app_assoc.
Qed.

Theorem observed_frames es t : session fresh es t ->
  HFIngress.prefix decode any_position (actor who) refuse
    (HFIngressRun.input t) (map record_of es) (buffer t).
Proof.
  intros S. pose proof (logged _ _ _ S) as E. cbn in E. rewrite <- E.
  eapply consumed with (established:=established). eapply run_live; [exact S|constructor].
Qed.

Theorem reuse_at s a next rest t :
  session s (a :: next :: rest) t ->
  stays (length (log s)) a /\ must_close a = false.
Proof.
  inversion 1; subst. match goal with H : session _ (_ :: _) _ |- _ =>
    inversion H; subst end.
  match goal with E : commits s a _ |- _ => inversion E; subst end.
  match goal with E : commits (advance _ _ _) _ _ |- _ => inversion E; subst end.
  unfold permits in *. cbn [phase advance] in *. unfold MayGoOn in *. intuition congruence.
Qed.
End Run.

From FvHttp Require Import HFAssoc HFClientRead HFClientConn HFServerConn HFIngressReuse.
Definition agrees (content : response -> bytes -> Prop) r (reply : resp) :=
  status reply = rsp_status r /\ rfields reply = rsp_fields r /\
  content r (rbody reply).

Definition paired c d (client_at : nat -> cconn) (server_at : nat -> sconn)
    allow content i a :=
  exists r, HFIngressReuse.permit c d (client_at i) (server_at i) i allow
                  (message a) (treatment a) r /\
    (forall f plan notice, In (SendFinal f plan notice) (ticks a) -> agrees content r f).

Theorem paired_final c d k s allow content i a :
  paired c d k s allow content i a -> answered (ticks a) ->
  exists ws r f plan notice,
    nth_error (s_said (s i)) i = Some ws /\ last ws none_yet = r /\
    In (SendFinal f plan notice) (ticks a) /\ agrees content r f /\
    says_close (req_fields (message a)) = false /\ says_close (rfields f) = false.
Proof.
  intros (r & P & A) (f & plan & notice & F).
  pose proof (HFIngressReuse.no_close _ _ _ _ _ _ _ _ _ P) as [U V].
  specialize (A _ _ _ F).
  destruct P as (_&_&_&_&_&_&_&_&(ws&N&E)&_).
  exists ws,r,f,plan,notice. rewrite (proj1 (proj2 A)). auto 8.
Qed.
