(** RFC 9112 §§9.2–9.3, RFC 9113 §8.1 and RFC 9114 §4.
    One HTTP/1.1 client connection, multiple independent upstream streams.
    This projection records final replies, not informational responses.
    Enqueue order is downstream request order, not upstream wire order. *)
From Stdlib Require Import List Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response H1Ser RSer
  HFTargetUri HFH2Control HFH2State HFH2Fields HFH2Message
  HFH3Fields HFH3Message HFTranslateTarget HFLengthPolicy.
Import ListNotations.

Record key := Key { protocol : version; connection : nat; stream : nat }.
Definition proper k :=
  match protocol k with
  | H2 => HFH2State.proper HFH2Control.Client (stream k)
  | H3 => stream k mod 4 = 0 /\ (Z.of_nat (stream k) < 2^62)%Z
  end.
Record slot := Slot { channel : key; verb : bytes }.
Definition routed cx q s fs :=
  req_method q = verb s /\ from_one cx q (protocol (channel s)) fs.

(** A terminal upstream observation either carries the verified message
    or documents failure. An error response selected locally has to pass
    a separate policy. There is no rule silently removing an active slot. *)
Inductive result :=
| Complete (status : nat) (content : bytes)
| Failed.
Inductive verified (s : slot) : result -> Prop :=
| from_two c n fs es :
    protocol (channel s) = H2 -> 200 <= n <= 599 ->
    HFH2Message.response c (verb s) n fs es ->
    verified s (Complete n (body es))
| from_three ext hop n fs pieces tr :
    protocol (channel s) = H3 -> 200 <= n <= 599 ->
    initial_response ext hop n fs -> trailers ext hop tr -> valid_end n tr ->
    response_content (verb s) n fs pieces ->
    verified s (Complete n (concat pieces)).

Definition represents (local : slot -> Response.response -> Prop) s outcome r :=
  match outcome with
  | Complete n data => rsp_status r = n /\ rsp_body r = data
  | Failed => local s r
  end.
(** RFC 9110 §15. A received three-digit code can be invalid. Neither
    a copied final response nor a locally generated failure may emit it. *)
Definition framed s r :=
  200 <= rsp_status r <= 599 /\
  forall eof tail, Resp rstrict eof (verb s) (rser r ++ tail) r tail CKeep.

Definition arrivals := list (key * result).
Theorem verified_final s n d : verified s (Complete n d) -> 200 <= n <= 599.
Proof. intros V. inversion V; assumption. Qed.

Definition history := list (slot * Response.response).
Definition waiting := list slot.
Section Route.
Variable terminal : key -> result -> Prop.
Variable local : slot -> Response.response -> Prop.

Inductive run : waiting -> arrivals -> history -> Prop :=
| start : run [] [] []
| bind q a h s : run q a h -> proper (channel s) ->
    ~In (channel s) (map channel (map fst h ++ q)) ->
    run (q ++ [s]) a h
| arrive q a h s v : run q a h -> In s q ->
    ~In (channel s) (map fst a) -> terminal (channel s) v ->
    (v = Failed \/ verified s v) -> run q ((channel s,v)::a) h
| release s q a h v r : run (s::q) a h ->
    In (channel s,v) a -> represents local s v r -> framed s r ->
    run q a (h ++ [(s,r)]).

Theorem unique_channels q a h :
  run q a h -> NoDup (map channel (map fst h ++ q)).
Proof.
  intros H. induction H; [constructor| |assumption|].
  - rewrite app_assoc,map_app. cbn. rewrite <- (rev_involutive (_ ++ _)). apply NoDup_rev.
    rewrite rev_app_distr. cbn. constructor.
    + now rewrite <- in_rev.
    + now apply NoDup_rev.
  - rewrite (map_app fst),<-app_assoc. exact IHrun.
Qed.

Theorem one_result q a h : run q a h -> NoDup (map fst a).
Proof. intros H. induction H; auto using NoDup. cbn. constructor; assumption. Qed.

Lemma distinct xs : NoDup (map channel xs) ->
  forall s t, In s xs -> In t xs -> channel s = channel t -> s = t.
Proof.
  induction xs as [|x xs IH]; [intros _ s t I; contradiction|].
  intros N s t S T E. inversion N as [|? ? F D]; subst.
  destruct S as [<-|S], T as [<-|T]; [reflexivity| | |eauto].
  - exfalso. apply F. rewrite E. now apply in_map.
  - exfalso. apply F. rewrite <- E. now apply in_map.
Qed.

Theorem origin q a h : run q a h ->
  forall s v, In s (map fst h ++ q) -> In (channel s,v) a ->
    terminal (channel s) v /\ (v = Failed \/ verified s v).
Proof.
  intros H. induction H; intros t w I J; [contradiction| | |].
  - rewrite app_assoc in I. apply in_app_or in I as [I|[E|[]]]; [eauto|].
    subst t. exfalso. apply H1. clear H1.
    assert (A : forall k v, In (k,v) a -> In k (map channel (map fst h ++ q))).
    { clear IHrun J H0. induction H; intros k z I; [contradiction| | |].
      - rewrite app_assoc,map_app. apply in_or_app. left. eauto.
      - destruct I as [E|I]; [injection E as <- _|eauto].
        apply in_map. apply in_or_app. right. assumption.
      - rewrite (map_app fst),<-app_assoc. eauto. }
    eauto.
  - destruct J as [E|J]; [|eauto]. injection E as K <-.
    assert (N := unique_channels _ _ _ H).
    assert (S : In s (map fst h ++ q)) by (apply in_or_app; auto).
    assert (s = t) by (exact (distinct _ N _ _ S I K)). subst t. auto.
  - rewrite (map_app fst),<-app_assoc in I. eauto.
Qed.

Theorem sent q a h : run q a h ->
  forall s r, In (s,r) h -> framed s r /\
    exists v, In (channel s,v) a /\ represents local s v r.
Proof.
  intros H. induction H; intros t u I; [contradiction|eauto| |].
  - destruct (IHrun _ _ I) as (F & w & J & R).
    split; [exact F|exists w; split; [right|]; assumption].
  - apply in_app_or in I as [I|[E|[]]]; [eauto|].
    injection E as <- <-. split; [assumption|eauto].
Qed.

Theorem emitted_final q a h s r : run q a h -> In (s,r) h ->
  200 <= rsp_status r <= 599.
Proof. intros H I. exact (proj1 (proj1 (sent _ _ _ H s r I))). Qed.

Theorem provenance q a h s r : run q a h -> In (s,r) h ->
  (terminal (channel s) Failed /\ local s r) \/
  (terminal (channel s) (Complete (rsp_status r) (rsp_body r)) /\
    verified s (Complete (rsp_status r) (rsp_body r))).
Proof.
  intros H I. destruct (sent _ _ _ H _ _ I) as (_ & v & J & R).
  assert (A : In s (map fst h ++ q)).
  { apply in_or_app. left. apply in_map_iff. exists (s,r). auto. }
  destruct (origin _ _ _ H _ _ A J) as [T V].
  destruct v as [n d|]; [right|now left]. destruct R as [<- <-]; intuition discriminate.
Qed.

Theorem disjoint q a h s r : run q a h -> In (s,r) h ->
  forall t, In t q -> channel t <> channel s.
Proof.
  intros H I t J. pose proof (unique_channels _ _ _ H) as N. rewrite map_app in N.
  assert (P : In (channel s) (map channel (map fst h))).
  { apply in_map. apply in_map_iff. exists (s,r). auto. }
  assert (Q : In (channel t) (map channel q)) by now apply in_map.
  generalize dependent (map channel (map fst h)). intros l N P E. rewrite E in Q.
  induction l as [|x l IH]; [contradiction|]. inversion N as [|? ? F D]; subst.
  destruct P as [->|P]; [apply F; apply in_or_app; now right|eauto].
Qed.

Definition wire (h : history) := flat_map (fun item => rser (snd item)) h.
Inductive reads (eof : bool) : bytes -> history -> bytes -> Prop :=
| stop tail : reads eof tail [] tail
| more s r h input rest tail :
    Resp rstrict eof (verb s) input r rest CKeep -> reads eof rest h tail ->
    reads eof input ((s,r)::h) tail.

Lemma read_all h eof tail :
  (forall s r, In (s,r) h -> framed s r) ->
  reads eof (wire h ++ tail) h tail.
Proof.
  induction h as [|[s r] h IH]; intros F; [constructor|].
  change (reads eof ((rser r ++ wire h) ++ tail) ((s,r)::h) tail).
  rewrite <-app_assoc. econstructor.
  - exact (proj2 (F s r (or_introl eq_refl)) _ _).
  - apply IH. intros t v I. apply F. now right.
Qed.
Theorem ordered_read q a h eof tail : run q a h ->
  reads eof (wire h ++ tail) h tail.
Proof.
  intros H. apply read_all. intros s r I. exact (proj1 (sent _ _ _ H _ _ I)).
Qed.
End Route.
