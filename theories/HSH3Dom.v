(** * HS655 (file HSH3Dom): the pure HTTP/3 execution domain, and what a
      stream identifier settles in it

    HS-VI-C has so far worked on HTTP/2.  This file opens the HTTP/3 part
    of the line with the two things every later result needs: the domain
    the results are about, and the identity of a stream inside it.

    The executions are [HFXH3Free.XRun]: one HTTP/3 connection on the
    octets of its QUIC streams, two ends and no third party, each end
    saying for itself what the octets it writes or reads mean.  A lane is
    a writer and a stream ID; a request stream is two lanes, one for each
    end.  The domain [H3Dom] adds only that every stream the execution
    touches has a legal identifier ([HFH3Transport.in_range]); it does not
    ask that an end be conforming, that a stream carry a message, or that
    the two ends agree on anything.  [sid_of] reads the identifier off a
    transport event and gives [None] for [XDec]: a QPACK operation can
    name a stream of its own (an abandoned stream, say), so [d_ids]
    reaches only the identifiers written on the transport events
    themselves.  Tying a QPACK operation's stream to the execution's
    streams is an obligation of HS660, not a fact of this domain.

    - [ident_self], [ident_forced], [index_forced]: a stream identifier
      settles, by itself, who may open the stream and in which direction,
      and nothing else can be read into it: if anyone at all is entitled
      to [i] as a stream of a kind, that one is [HFH3Transport.initiator
      i] and that kind is [HFH3Transport.direction_of i] (RFC 9000 §2.1);
    - [request_client_bidi], [request_numbered], [request_index_inj],
      [number_is_request]: the request streams of HTTP/3 are exactly the
      client-initiated bidirectional ones, and [i |-> i / 4] is injective
      on them, with [HFH3Transport.number AtClient Bidi] as its inverse.
      That is the arithmetic of the identifier and nothing more: [H3Dom]
      carries no ordering of events, so **it is not proved here that the
      index agrees with the order in which the execution opened the
      streams**;
    - [read_is_prefix], [request_directions]: on an execution, what an end
      has read on a stream is the start of what the *other* end has
      written on *that* stream.  Nothing written on another stream, and
      nothing the reader itself wrote there, enters it: the identity of
      the stream is carried by the transport, unconditionally;
    - [units_carried]: where the stream's identity is carried, the cut
      into units is carried too - but only once each end is held to read
      with HF's readers ([HFXH3Units.Units]).  This is HF's
      [HFXH3Units.same_units] put on an execution.

    What is *not* carried is the reading itself.  [reading_not_carried]
    and [writer_and_reader_differ] are two executions, and one execution,
    of this domain in which the same octets of the same stream are held by
    the writer to be one unit and by the reader to be another.  The
    transport excludes neither: no step of [XRun] looks at a meaning.
    [wrong_not_read] says where the exclusion does come from - the
    reader's own reader refuses that reading of those octets - which is
    why every later result of this line will carry each end's conformance
    as a premise, and not read it into the domain.

    The domain's three fixed items are all **OPEN** here, and
    deliberately so: no safety verdict is defined on [XRun] yet, so
    neither Safe nor Viol nor Gap can be decided.  What the two executions
    above do establish is weaker and of another kind: the transport
    *permits* one byte sequence to be read two ways, and a legal
    identifier *may* carry no whole message.  Those are facts about what
    the domain can express and about conformance, not a gap in a safety
    judgement; which of Gap, Viol or unsettled they turn into depends on
    the safety definition and the projection that HS656 onwards builds.

    What is settled is the division of labour: carried without any
    premise, the stream identity ([read_is_prefix]); carried under the two
    ends' own conformance, the units ([units_carried]); carried by
    neither, the reading itself. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFXH3Free HFXH3Units.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The domain *)

Definition sid_of (e : xev) : option nat :=
  match e with
  | XSay _ i _ _ _ => Some i
  | XArrive _ i _ => Some i
  | XRead _ i _ _ => Some i
  | XFin _ i => Some i
  | XReset _ i => Some i
  | XStop _ i => Some i
  | XDec _ _ _ => None
  | XRefuse _ _ => None
  | XLeave _ => None
  end.

Definition sids (t : list xev) : list nat :=
  flat_map (fun e => match sid_of e with Some i => [i] | None => [] end) t.

Lemma sids_app t t' : sids (t ++ t') = sids t ++ sids t'.
Proof. apply flat_map_app. Qed.

Record H3Dom (t : list xev) (s : ist) : Prop := {
  d_run : XRun t s;
  d_ids : forall i, In i (sids t) -> in_range i }.

Lemma legal_small n : n < 4 -> in_range n.
Proof.
  intros H. unfold in_range. change (2 ^ 62)%Z with 4611686018427387904%Z. lia.
Qed.

(** ** What a stream identifier settles *)

Lemma mod4 i : i mod 4 = 0 \/ i mod 4 = 1 \/ i mod 4 = 2 \/ i mod 4 = 3.
Proof. pose proof (Nat.mod_upper_bound i 4 ltac:(lia)). lia. Qed.

Lemma residue_of i : residue (initiator i) (direction_of i) = i mod 4.
Proof.
  unfold initiator, direction_of.
  destruct (mod4 i) as [E|[E|[E|E]]]; rewrite E; reflexivity.
Qed.

Theorem ident_self i : in_range i -> identifiers (initiator i) (direction_of i) i.
Proof. intros H. split; [exact H|symmetry; apply residue_of]. Qed.

(** Only one end and one direction can claim a stream identifier. *)
Theorem ident_forced w d i : identifiers w d i -> w = initiator i /\ d = direction_of i.
Proof.
  intros H. exact (unique_type _ _ _ _ _ H (ident_self i (proj1 H))).
Qed.

(** And the identifier says where the stream stands among those of its
    kind (RFC 9000 §2.1: the identifier is the kind and the index). *)
Theorem index_forced i : HFH3Transport.number (initiator i) (direction_of i) (i / 4) = i.
Proof. apply recover. Qed.

(** ** Request streams *)

Definition Request (i : nat) : Prop := in_range i /\ i mod 4 = 0.

Theorem request_client_bidi i : Request i -> initiator i = AtClient /\ direction_of i = Bidi.
Proof. intros [_ M]. unfold initiator, direction_of. rewrite M. split; reflexivity. Qed.

Theorem request_numbered i : Request i -> i = HFH3Transport.number AtClient Bidi (i / 4).
Proof.
  intros Rq. destruct (request_client_bidi i Rq) as [A B].
  rewrite <- A, <- B. symmetry. apply index_forced.
Qed.

Theorem request_index_inj i j : Request i -> Request j -> i / 4 = j / 4 -> i = j.
Proof.
  intros Ri Rj E.
  rewrite (request_numbered i Ri), (request_numbered j Rj), E. reflexivity.
Qed.

Theorem number_is_request n :
  in_range (HFH3Transport.number AtClient Bidi n) ->
  Request (HFH3Transport.number AtClient Bidi n) /\ HFH3Transport.number AtClient Bidi n / 4 = n.
Proof.
  intros H. split; [split; [exact H|exact (classified AtClient Bidi n)]|].
  unfold HFH3Transport.number, residue. rewrite Nat.add_0_r. apply Nat.div_mul. lia.
Qed.

(** ** The three groups of stream identifiers *)

(** The identifiers with residue 2 and 3 are the unidirectional streams
    of the two ends.  Each end's control stream and its two QPACK streams
    are among them (RFC 9114 §6.2, RFC 9204 §4.2), and so is any push
    stream (RFC 9114 §4.6): *which* of these a lane is follows from the
    stream type, the first integer on the lane
    ([HFH3Transport.first_uni]), and not from the identifier, so this
    predicate says only that the stream is unidirectional.  No
    unidirectional stream is a request stream, so nothing read on one is
    read on a request stream. *)
Definition UniStream (i : nat) : Prop := in_range i /\ (i mod 4 = 2 \/ i mod 4 = 3).

Theorem request_not_uni i : Request i -> ~ UniStream i.
Proof. intros [_ M] [_ [E|E]]; rewrite M in E; discriminate E. Qed.

Theorem uni_direction i : UniStream i -> direction_of i = Uni.
Proof. intros [_ [E|E]]; unfold direction_of; rewrite E; reflexivity. Qed.

(** And there is a third group: the server-initiated bidirectional
    streams, which HTTP/3 does not use (RFC 9114 §6.1).  The domain does
    not forbid them; it only says they are neither of the other two. *)
Theorem stream_kinds i :
  in_range i ->
  Request i \/ UniStream i \/ (initiator i = AtServer /\ direction_of i = Bidi).
Proof.
  intros H. destruct (mod4 i) as [E|[E|[E|E]]].
  - left. split; assumption.
  - right. right. unfold initiator, direction_of. rewrite E. split; reflexivity.
  - right. left. split; [exact H|left; exact E].
  - right. left. split; [exact H|right; exact E].
Qed.

(** ** The identity of a stream is carried by the transport *)

(** What an end has read on a stream is the start of what the other end
    has written there.  No other lane enters it. *)
Theorem read_is_prefix t s who i :
  XRun t s ->
  octets (heard who i t)
  = firstn (length (octets (heard who i t))) (octets (said (opposite who) i t)).
Proof.
  intros R. destruct (read_octets t s (opposite who) i R) as [z Z].
  rewrite opposite_twice in Z. rewrite Z, firstn_app, firstn_all, Nat.sub_diag.
  cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

(** A request stream is two lanes, and each end reads the other's. *)
Corollary request_directions t s i :
  XRun t s ->
  octets (heard AtServer i t)
  = firstn (length (octets (heard AtServer i t))) (octets (said AtClient i t))
  /\ octets (heard AtClient i t)
     = firstn (length (octets (heard AtClient i t))) (octets (said AtServer i t)).
Proof.
  intros R. split; [exact (read_is_prefix t s AtServer i R)|exact (read_is_prefix t s AtClient i R)].
Qed.

(** ** The cut into units is carried once both ends read with HF's readers *)

Theorem units_carried t s w sid p1 p2 k :
  XRun t s ->
  Units p1 k (said w sid t) ->
  Units p2 k (heard (opposite w) sid t) ->
  heard (opposite w) sid t
  = firstn (length (heard (opposite w) sid t)) (said w sid t).
Proof.
  intros R A B. destruct (read_octets t s w sid R) as [z Z].
  exact (same_units p1 p2 _ _ k z A B Z).
Qed.

(** ** What is not carried: the reading *)

Definition g_say := XSay AtClient 2 [x02] (UType 2) None.
Definition g_come := XArrive AtClient 2 1.
Definition g_right := XRead AtServer 2 [x02] (UType 2).
Definition g_wrong := XRead AtServer 2 [x02] (UIns (SetCapacity 64)).
Definition t_right : list xev := [g_say; g_come; g_right].
Definition t_wrong : list xev := [g_say; g_come; g_wrong].

Theorem both_are_runs :
  (exists s, H3Dom t_right s) /\ (exists s, H3Dom t_wrong s).
Proof.
  assert (L : forall t : list xev, sids t = [2; 2; 2] -> forall i, In i (sids t) -> in_range i).
  { intros t E i I. rewrite E in I. cbn in I.
    destruct I as [<-|[<-|[<-|[]]]]; apply legal_small; lia. }
  split.
  - eexists. split; [|apply L; reflexivity].
    apply xgo_ok. vm_compute. reflexivity.
  - eexists. split; [|apply L; reflexivity].
    apply xgo_ok. vm_compute. reflexivity.
Qed.

(** The same writing, the same octets read, two readings. *)
Theorem reading_not_carried :
  said AtClient 2 t_right = said AtClient 2 t_wrong
  /\ octets (heard AtServer 2 t_right) = octets (heard AtServer 2 t_wrong)
  /\ map snd (heard AtServer 2 t_right) <> map snd (heard AtServer 2 t_wrong).
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  vm_compute. intros E. discriminate E.
Qed.

(** In one execution: the writer's reading and the reader's differ. *)
Theorem writer_and_reader_differ :
  map snd (said AtClient 2 t_wrong) <> map snd (heard AtServer 2 t_wrong).
Proof. vm_compute. intros E. discriminate E. Qed.

(** The exclusion comes from the reader's own reader, not the transport. *)
Theorem right_is_read : Units unlimited Untyped (heard AtServer 2 t_right).
Proof.
  vm_compute (heard AtServer 2 t_right).
  apply Un_one with (k := Untyped); [vm_compute; reflexivity|].
  vm_compute (next_kind Untyped (UType 2)). apply Un_none.
Qed.

Theorem wrong_not_read p : ~ Units p Untyped (heard AtServer 2 t_wrong).
Proof.
  vm_compute (heard AtServer 2 t_wrong). intros H.
  inversion H as [|k txt u l R _ E]. subst.
  apply free_unit in R. vm_compute in R. discriminate R.
Qed.
