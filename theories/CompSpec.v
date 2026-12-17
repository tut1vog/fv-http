(** * What "no request smuggling" means, stated once for every protocol

    Phase one of the composition theory (see [docs/composition.md]).  The
    pair theorems of this repository ([Refine.NoSmuggle] and its
    instances) compare, on one back-end connection, the list of requests
    the back end took with the list the front end forwarded.  This file
    takes that comparison apart, independently of HTTP/1.1, HTTP/2,
    HTTP/3, QPACK or gRPC:

    - a *logical request* on a hop ([lreq]): its identity, its origin,
      where it ends on the carrier, and its meaning split into content,
      authority and field section;
    - the *preservation properties* of a hop, each its own definition:
      [Cardinality], [Boundary], [Order], [Content], [Authority],
      [Field], [Identity]; [Semantic] is the conjunction of the meaning
      parts, [Full] adds the boundary;
    - which of them imply which ([boundary_cardinality],
      [identity_order], [full_iff], ...) and which do not: every meaning
      part is independent of the boundary and of the other parts
      ([boundary_not_content], [boundary_not_authority],
      [boundary_not_field], [boundary_not_identity],
      [boundary_not_semantic]), the boundary is independent of the meaning
      ([semantic_not_boundary]), order is weaker than identity
      ([order_not_identity]: a request dropped in the middle keeps the
      order and shifts every later identity), and counting is weaker than
      order ([cardinality_not_order]);
    - request identities across protocols ([rid]) and when a translation
      of identities preserves them ([IdPreserving]); a field-section
      binding that is a function of the section's bytes alone cannot be
      identity preserving ([content_binding_not_injective]), one keyed by
      stream and ordinal is ([stream_binding_injective]);
    - the lifecycle of a request on a connection ([fate]) and the events
      of one component ([cev]), with the difference between *accepting*
      a request (provisional) and *committing* it (irrevocable): every
      property is stated over committed requests ([committed]), and
      accepted work that is dropped, or a stream reset, does not change
      them ([committed_ignores_provisional]).

    Nothing here mentions bytes of HTTP: the carrier offset is a [nat]
    and the meaning parts are type parameters.  The protocol instances are
    in [CompInst]. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

(** ** Positional prefix up to a relation

    [prefix_by R l1 l2]: [l1] is, position by position and up to [R], a
    prefix of [l2].  This is the order of the pair theorems: the receiver
    may stop early, never take a request the sender did not send, and
    never take one out of place. *)
Definition prefix_by {X Y} (R : X -> Y -> Prop) (l1 : list X) (l2 : list Y) : Prop :=
  exists k, k <= length l2 /\ Forall2 R l1 (firstn k l2).

Lemma Forall2_length' {X Y} (R : X -> Y -> Prop) l1 l2 : Forall2 R l1 l2 -> length l1 = length l2.
Proof. induction 1; cbn; congruence. Qed.

Lemma prefix_by_length {X Y} (R : X -> Y -> Prop) l1 l2 :
  prefix_by R l1 l2 -> length l1 <= length l2.
Proof.
  intros (k & Hk & F). apply Forall2_length' in F. rewrite F, length_firstn. lia.
Qed.

Lemma prefix_by_k {X Y} (R : X -> Y -> Prop) l1 l2 :
  prefix_by R l1 l2 -> Forall2 R l1 (firstn (length l1) l2).
Proof.
  intros (k & Hk & F). pose proof (Forall2_length' _ _ _ F) as L.
  rewrite length_firstn in L. replace (length l1) with k by lia. exact F.
Qed.

Lemma prefix_by_intro {X Y} (R : X -> Y -> Prop) l1 l2 :
  length l1 <= length l2 -> Forall2 R l1 (firstn (length l1) l2) -> prefix_by R l1 l2.
Proof. intros H F. exists (length l1). split; assumption. Qed.

Lemma Forall2_and {X Y} (R S : X -> Y -> Prop) l1 l2 :
  Forall2 R l1 l2 -> Forall2 S l1 l2 -> Forall2 (fun a b => R a b /\ S a b) l1 l2.
Proof. induction 1 as [|a b l1 l2 Hab _ IH]; intros HS; inversion HS; subst; constructor; auto. Qed.

Lemma Forall2_impl' {X Y} (R S : X -> Y -> Prop) l1 l2 :
  (forall a b, R a b -> S a b) -> Forall2 R l1 l2 -> Forall2 S l1 l2.
Proof. intros H. induction 1; constructor; auto. Qed.

Lemma prefix_by_and {X Y} (R S : X -> Y -> Prop) l1 l2 :
  prefix_by (fun a b => R a b /\ S a b) l1 l2 <-> prefix_by R l1 l2 /\ prefix_by S l1 l2.
Proof.
  split.
  - intros (k & Hk & F). split; exists k; (split; [exact Hk|]);
      refine (Forall2_impl' _ _ _ _ _ F); cbn; tauto.
  - intros [H1 H2]. apply prefix_by_intro; [exact (prefix_by_length _ _ _ H1)|].
    apply Forall2_and; apply prefix_by_k; assumption.
Qed.

Lemma prefix_by_impl {X Y} (R S : X -> Y -> Prop) l1 l2 :
  (forall a b, R a b -> S a b) -> prefix_by R l1 l2 -> prefix_by S l1 l2.
Proof. intros H (k & Hk & F). exists k. split; [exact Hk|]. exact (Forall2_impl' _ _ _ _ H F). Qed.

Lemma prefix_by_nil {X Y} (R : X -> Y -> Prop) l : prefix_by R [] l.
Proof. exists 0. split; [lia|constructor]. Qed.

(** ** Logical requests on a hop

    A hop is one connection between two components: the sender writes a
    carrier (bytes, frames, or the events of one stream), the receiver
    reads it.  A logical request on the hop has

    - [lr_id]: its identity on the hop -- connection and sequence number
      for HTTP/1.1, connection and stream for HTTP/2 and HTTP/3, stream
      and ordinal for a QPACK field section, stream and message number
      for gRPC (see [rid]);
    - [lr_org]: its origin -- whose request it is (the client connection
      or principal it was received from, before this hop);
    - [lr_end]: its boundary -- the offset on the carrier right after it;
    - [lr_content]: method, target and content;
    - [lr_auth]: scheme and authority;
    - [lr_fields]: the field section, by name (header and trailer). *)
Section Logical.
  Variables (TId TOrg TCont TAuth TName TVal : Type).

  Record lreq := LReq {
    lr_id : TId;
    lr_org : TOrg;
    lr_end : nat;
    lr_content : TCont;
    lr_auth : TAuth;
    lr_fields : TName -> list TVal;
  }.

  (** The legal rewrites a sender may apply to a request it passes on,
      one relation per part (e.g. SP runs in field values, an added
      Via, a normalised target).  The properties compare up to them; the
      equality rewrites [rw_none] are the strictest choice. *)
  Record rewrites := Rw {
    rw_content : TCont -> TCont -> Prop;
    rw_auth : TAuth -> TAuth -> Prop;
    rw_field : TName -> list TVal -> list TVal -> Prop;
  }.

  Definition rw_none : rewrites := Rw eq eq (fun _ => eq).

  Variable W : rewrites.

  (** *** The preservation properties

      [r] is what the receiver committed, [s] what the sender committed
      (forwarded), on the same hop, in carrier order. *)
  Definition Cardinality (r s : list lreq) : Prop := length r <= length s.

  Definition Boundary (r s : list lreq) : Prop :=
    prefix_by (fun a b => lr_end a = lr_end b) r s.

  (** Order: the identities the receiver committed occur, in the same
      relative order, among those the sender committed (requests may be
      missing, none is invented or moved). *)
  Inductive subseq {X} : list X -> list X -> Prop :=
  | sub_nil l : subseq [] l
  | sub_take x l1 l2 : subseq l1 l2 -> subseq (x :: l1) (x :: l2)
  | sub_skip x l1 l2 : subseq l1 l2 -> subseq l1 (x :: l2).

  Definition Order (r s : list lreq) : Prop := subseq (map lr_id r) (map lr_id s).

  Definition Content (r s : list lreq) : Prop :=
    prefix_by (fun a b => rw_content W (lr_content b) (lr_content a)) r s.

  Definition Authority (r s : list lreq) : Prop :=
    prefix_by (fun a b => rw_auth W (lr_auth b) (lr_auth a)) r s.

  Definition Field (N : TName -> Prop) (r s : list lreq) : Prop :=
    prefix_by (fun a b => forall n, N n -> rw_field W n (lr_fields b n) (lr_fields a n)) r s.

  (** Identity: the i-th request the receiver committed is the i-th the
      sender committed, from the same origin. *)
  Definition Identity (r s : list lreq) : Prop :=
    prefix_by (fun a b => lr_id a = lr_id b /\ lr_org a = lr_org b) r s.

  Definition same_meaning (N : TName -> Prop) (a b : lreq) : Prop :=
    rw_content W (lr_content b) (lr_content a) /\ rw_auth W (lr_auth b) (lr_auth a) /\
    (forall n, N n -> rw_field W n (lr_fields b n) (lr_fields a n)) /\
    lr_id a = lr_id b /\ lr_org a = lr_org b.

  Definition Semantic (N : TName -> Prop) (r s : list lreq) : Prop :=
    prefix_by (same_meaning N) r s.

  Definition Full (N : TName -> Prop) (r s : list lreq) : Prop :=
    prefix_by (fun a b => lr_end a = lr_end b /\ same_meaning N a b) r s.

  (** *** What implies what *)
  Theorem boundary_cardinality r s : Boundary r s -> Cardinality r s.
  Proof. apply prefix_by_length. Qed.

  Theorem content_cardinality r s : Content r s -> Cardinality r s.
  Proof. apply prefix_by_length. Qed.

  Theorem identity_cardinality r s : Identity r s -> Cardinality r s.
  Proof. apply prefix_by_length. Qed.

  Lemma subseq_refl {X} (l : list X) : subseq l l.
  Proof. induction l; constructor; auto. Qed.

  Lemma subseq_app_r {X} (l1 l2 t : list X) : subseq l1 l2 -> subseq l1 (l2 ++ t).
  Proof. induction 1; cbn; constructor; auto. Qed.

  Lemma subseq_length {X} (l1 l2 : list X) : subseq l1 l2 -> length l1 <= length l2.
  Proof. induction 1; cbn; lia. Qed.

  Theorem order_cardinality r s : Order r s -> Cardinality r s.
  Proof.
    unfold Order, Cardinality. intros H. apply subseq_length in H. rewrite !length_map in H. exact H.
  Qed.

  Theorem identity_order r s : Identity r s -> Order r s.
  Proof.
    intros H. apply prefix_by_k in H. unfold Order.
    rewrite <- (firstn_skipn (length r) s), map_app. apply subseq_app_r.
    assert (E : map lr_id r = map lr_id (firstn (length r) s)).
    { induction H as [|a b l1 l2 [Hi _] _ IH]; cbn; [reflexivity|]. rewrite Hi, IH. reflexivity. }
    rewrite E. apply subseq_refl.
  Qed.

  Theorem semantic_iff N r s :
    Semantic N r s <-> Content r s /\ Authority r s /\ Field N r s /\ Identity r s.
  Proof.
    unfold Semantic, same_meaning, Content, Authority, Field, Identity.
    rewrite !prefix_by_and. tauto.
  Qed.

  Theorem full_iff N r s : Full N r s <-> Boundary r s /\ Semantic N r s.
  Proof. unfold Full, Boundary, Semantic. rewrite prefix_by_and. tauto. Qed.

  (** The receiver stopping early (rejecting, closing, waiting) keeps
      every property: they are all closed under taking a prefix of the
      receiver's list. *)
  Theorem prefix_closed {X Y} (R : X -> Y -> Prop) l1 l2 k :
    prefix_by R l1 l2 -> prefix_by R (firstn k l1) l2.
  Proof.
    intros H. pose proof (prefix_by_k _ _ _ H) as F. apply prefix_by_intro.
    - pose proof (prefix_by_length _ _ _ H). rewrite length_firstn. lia.
    - rewrite length_firstn.
      assert (G : forall n (a : list X) (b : list Y), Forall2 R a b -> Forall2 R (firstn n a) (firstn n b)).
      { induction n as [|n IH]; intros a b F'; [constructor|]. destruct F'; cbn; constructor; auto. }
      pose proof (G k _ _ F) as F'. rewrite firstn_firstn in F'.
      replace (Nat.min k (length l1)) with (Nat.min k (length l1)) in F' by reflexivity.
      exact F'.
  Qed.
End Logical.

Arguments LReq {TId TOrg TCont TAuth TName TVal}.
Arguments lr_id {TId TOrg TCont TAuth TName TVal}.
Arguments lr_org {TId TOrg TCont TAuth TName TVal}.
Arguments lr_end {TId TOrg TCont TAuth TName TVal}.
Arguments lr_content {TId TOrg TCont TAuth TName TVal}.
Arguments lr_auth {TId TOrg TCont TAuth TName TVal}.
Arguments lr_fields {TId TOrg TCont TAuth TName TVal}.
Arguments rw_none {TCont TAuth TName TVal}.

(** ** The properties are independent

    Witnesses over [nat] for every part, with no rewriting allowed.  Each
    one changes exactly one part of one request and keeps every other
    property. *)
Module Independence.
Definition L := lreq nat nat nat nat nat nat.
Definition W := @rw_none nat nat nat nat.
Definition all (_ : nat) := True.

Definition base : L := LReq 0 0 10 0 0 (fun _ => [0]).

Definition with_content (c : nat) (q : L) : L :=
  LReq (lr_id q) (lr_org q) (lr_end q) c (lr_auth q) (lr_fields q).
Definition with_auth (a : nat) (q : L) : L :=
  LReq (lr_id q) (lr_org q) (lr_end q) (lr_content q) a (lr_fields q).
Definition with_fields (f : nat -> list nat) (q : L) : L :=
  LReq (lr_id q) (lr_org q) (lr_end q) (lr_content q) (lr_auth q) f.
Definition with_org (o : nat) (q : L) : L :=
  LReq (lr_id q) o (lr_end q) (lr_content q) (lr_auth q) (lr_fields q).
Definition with_end (e : nat) (q : L) : L :=
  LReq (lr_id q) (lr_org q) e (lr_content q) (lr_auth q) (lr_fields q).

Lemma Forall2_cons_inv {X Y} (R : X -> Y -> Prop) a l1 b l2 :
  Forall2 R (a :: l1) (b :: l2) -> R a b /\ Forall2 R l1 l2.
Proof. intros H. inversion H; subst. auto. Qed.

Ltac one := exists 1; split; [cbn; lia|]; cbn; repeat constructor.

Lemma not_one {X Y} (R : X -> Y -> Prop) a b : ~ R a b -> ~ prefix_by R [a] [b].
Proof.
  intros N (k & Hk & F). destruct k as [|k]; cbn in F; inversion F; subst. contradiction.
Qed.

(** Same boundary, different content: the receiver took a request that
    ends where the sender's ended and means something else. *)
Theorem boundary_not_content :
  exists r s : list L, Boundary _ _ _ _ _ _ r s /\ Authority _ _ _ _ _ _ W r s
    /\ Field _ _ _ _ _ _ W all r s /\ Identity _ _ _ _ _ _ r s
    /\ ~ Content _ _ _ _ _ _ W r s.
Proof.
  exists [with_content 1 base], [base]. split; [one|]. split; [one|]. split; [one; intros; reflexivity|].
  split; [one|]. apply not_one. cbn. discriminate.
Qed.

Theorem boundary_not_authority :
  exists r s : list L, Boundary _ _ _ _ _ _ r s /\ Content _ _ _ _ _ _ W r s
    /\ Field _ _ _ _ _ _ W all r s /\ Identity _ _ _ _ _ _ r s
    /\ ~ Authority _ _ _ _ _ _ W r s.
Proof.
  exists [with_auth 1 base], [base]. split; [one|]. split; [one|]. split; [one; intros; reflexivity|].
  split; [one|]. apply not_one. cbn. discriminate.
Qed.

Theorem boundary_not_field :
  exists r s : list L, Boundary _ _ _ _ _ _ r s /\ Content _ _ _ _ _ _ W r s
    /\ Authority _ _ _ _ _ _ W r s /\ Identity _ _ _ _ _ _ r s
    /\ ~ Field _ _ _ _ _ _ W all r s.
Proof.
  exists [with_fields (fun _ => [1]) base], [base]. split; [one|]. split; [one|]. split; [one|].
  split; [one|]. apply not_one. cbn. intros H. specialize (H 0 I). discriminate.
Qed.

Theorem boundary_not_identity :
  exists r s : list L, Boundary _ _ _ _ _ _ r s /\ Content _ _ _ _ _ _ W r s
    /\ Authority _ _ _ _ _ _ W r s /\ Field _ _ _ _ _ _ W all r s
    /\ ~ Identity _ _ _ _ _ _ r s.
Proof.
  exists [with_org 1 base], [base]. split; [one|]. split; [one|]. split; [one|].
  split; [one; intros; reflexivity|]. apply not_one. cbn. intros [_ H]. discriminate.
Qed.

(** The headline: equal boundaries do not give equal meaning. *)
Theorem boundary_not_semantic :
  ~ (forall r s : list L, Boundary _ _ _ _ _ _ r s -> Semantic _ _ _ _ _ _ W all r s).
Proof.
  intros H. destruct boundary_not_content as (r & s & B & _ & _ & _ & N).
  apply N. apply (semantic_iff _ _ _ _ _ _ W all r s), H, B.
Qed.

(** And equal meaning does not give equal boundaries: the receiver read
    the same request but stopped at a different offset (the rest of
    the carrier is then read differently). *)
Theorem semantic_not_boundary :
  exists r s : list L, Semantic _ _ _ _ _ _ W all r s /\ ~ Boundary _ _ _ _ _ _ r s.
Proof.
  exists [with_end 11 base], [base]. split.
  - exists 1. split; [cbn; lia|]. constructor; [|constructor].
    repeat split; reflexivity.
  - apply not_one. cbn. discriminate.
Qed.

(** Order is weaker than identity: the receiver missed the second of
    three requests and took the third in its place.  No identity is
    invented or reordered, yet the second position now holds another
    request -- the shape of response-queue poisoning. *)
Definition req_id (i : nat) : L := LReq i 0 (10 * (S i)) 0 0 (fun _ => [0]).

Theorem order_not_identity :
  exists r s : list L, Order _ _ _ _ _ _ r s /\ Cardinality _ _ _ _ _ _ r s
    /\ ~ Identity _ _ _ _ _ _ r s.
Proof.
  exists [req_id 0; req_id 2], [req_id 0; req_id 1; req_id 2]. split; [|split].
  - unfold Order. cbn. repeat constructor.
  - unfold Cardinality. cbn. lia.
  - intros H. apply prefix_by_k in H. cbn in H.
    apply Forall2_cons_inv in H as [_ H]. apply Forall2_cons_inv in H as [[E _] _].
    cbn in E. discriminate E.
Qed.

(** Counting is weaker than order: the same number of requests, two of
    them swapped. *)
Theorem cardinality_not_order :
  exists r s : list L, Cardinality _ _ _ _ _ _ r s /\ ~ Order _ _ _ _ _ _ r s.
Proof.
  exists [req_id 1; req_id 0], [req_id 0; req_id 1]. split; [unfold Cardinality; cbn; lia|].
  unfold Order. cbn. intros H.
  repeat match goal with HH : subseq (_ :: _) _ |- _ => inversion HH; clear HH; subst end.
Qed.
End Independence.

(** ** Request identities across protocols

    The natural identity of a request differs by layer: HTTP/1.1 orders
    requests by position on a connection, HTTP/2 and HTTP/3 name them by
    stream, a QPACK field section is the n-th section on its stream, a
    gRPC message the n-th message on its stream. *)
Inductive rid :=
| IdH1 (conn seq : nat)
| IdH2 (conn sid : nat)
| IdH3 (conn sid : nat)
| IdSec (conn sid ord : nat)
| IdGrpc (conn sid msg : nat).

(** A translation of identities (a downgrading proxy maps an HTTP/2
    stream to a position on an HTTP/1.1 connection; a connection pool
    maps requests of many client connections to one upstream connection)
    preserves identity when it is injective on the identities it is used
    on: no two incoming requests are given the same outgoing identity. *)
Definition IdPreserving {A B} (dom : A -> Prop) (f : A -> B) : Prop :=
  forall a1 a2, dom a1 -> dom a2 -> f a1 = f a2 -> a1 = a2.

Theorem id_preserving_compose {A B C} (dom : A -> Prop) (f : A -> B) (g : B -> C) :
  IdPreserving dom f -> IdPreserving (fun b => exists a, dom a /\ f a = b) g ->
  IdPreserving dom (fun a => g (f a)).
Proof.
  intros Hf Hg a1 a2 D1 D2 E. apply Hf; [exact D1|exact D2|].
  apply Hg; [exists a1; auto|exists a2; auto|exact E].
Qed.

(** *** Field-section identity

    A field section on a QPACK connection is the [ord]-th section on
    stream [sid].  HTTP/3's request reader has to know which section a
    field-section byte string it reads *is*, to look up its decoding
    (in [QpackH3] this is the parameter [bind : bytes -> nat]).  A binding
    that sees only the bytes cannot tell two sections apart that carry
    the same bytes, on different streams or at different positions of
    one stream, and so cannot be identity preserving.  A binding keyed by
    connection, stream and ordinal is. *)
Record section := Sec { sec_conn : nat; sec_sid : nat; sec_ord : nat; sec_bytes : list nat }.

Definition section_id (s : section) : rid := IdSec (sec_conn s) (sec_sid s) (sec_ord s).

(** All sections of one connection have distinct (stream, ordinal): two
    sections with the same name are the same section. *)
Definition well_named (dom : section -> Prop) : Prop :=
  forall s1 s2, dom s1 -> dom s2 -> section_id s1 = section_id s2 -> s1 = s2.

Theorem stream_binding_injective dom : well_named dom -> IdPreserving dom section_id.
Proof. intros H. exact H. Qed.

Theorem content_binding_not_injective {T} (bind : list nat -> T) :
  exists s1 s2, s1 <> s2 /\ bind (sec_bytes s1) = bind (sec_bytes s2)
    /\ well_named (fun s => s = s1 \/ s = s2)
    /\ ~ IdPreserving (fun s => s = s1 \/ s = s2) (fun s => bind (sec_bytes s)).
Proof.
  set (s1 := Sec 0 0 0 [1]). set (s2 := Sec 0 4 0 [1]).
  exists s1, s2. split; [discriminate|]. split; [reflexivity|]. split.
  - intros a b [->| ->] [->| ->] E; cbn in E; try reflexivity; discriminate.
  - intros H. assert (E : s1 = s2) by (apply H; auto). discriminate E.
Qed.

(** ** Lifecycle: accepted, committed, and how a request can end

    A request on a connection ends in one of these ways.  Only
    [FCommitted] passes it on (forwarded, or delivered to the
    application); every other fate is an allowed loss -- the receiver may
    reject, reset a stream, close the connection or keep waiting, and the
    properties above, which all allow the receiver's list to stop early,
    remain true. *)
Inductive fate := FCommitted | FRejected | FStreamReset | FConnClosed | FPending.

Definition allowed_loss (f : fate) : bool :=
  match f with FCommitted => false | _ => true end.

(** The events of one component on one connection.  [CAccept] records a
    request read but not yet passed on: it may still be dropped (a
    connection error discards pending work, a blocked HTTP/3 stream is
    cancelled).  [CCommit] is the irrevocable observation point: the
    front end has written it to its back end, or the back end has handed
    it to the application. *)
Inductive cev (Q I : Type) :=
| CAccept (q : Q)
| CCommit (q : Q)
| CDrop
| CReset (i : I)
| CClose.

Arguments CAccept {Q I}. Arguments CCommit {Q I}. Arguments CDrop {Q I}.
Arguments CReset {Q I}. Arguments CClose {Q I}.

Definition committed {Q I} (tr : list (cev Q I)) : list Q :=
  flat_map (fun e => match e with CCommit q => [q] | _ => [] end) tr.

(** A connection is done after [CClose]: nothing is committed on it
    afterwards.  This is what keeps a request's identity on one
    connection from being given to bytes that arrive after a
    connection-level error ([CompTrace.abort_reuse_breaks] shows what
    goes wrong without it). *)
Definition CloseFinal {Q I} (tr : list (cev Q I)) : Prop :=
  forall t1 t2, (exists q, In (CCommit q) t2) -> ~ (exists m, tr = t1 ++ CClose :: m ++ t2).

Definition provisional {Q I} (e : cev Q I) : Prop :=
  match e with CCommit _ | CClose => False | _ => True end.

(** The properties are stated over committed requests, so accepting,
    dropping and resetting do not change them. *)
Theorem committed_ignores_provisional {Q I} (tr1 tr2 : list (cev Q I)) e :
  provisional e -> committed (tr1 ++ e :: tr2) = committed (tr1 ++ tr2).
Proof.
  intros P. unfold committed. rewrite !flat_map_app. destruct e; cbn in *; try reflexivity; contradiction.
Qed.

(** ** Scope of a statement

    Every safety statement in the composition theory fixes four choices,
    recorded here so that a theorem can say which it makes. *)
Inductive scope_unit := OneConnection | OneStream | WholeSystem.
Inductive scope_time := FinalInput | EveryPrefix | EveryInterleaving.
Inductive scope_obs := ObsBoundary | ObsContent | ObsSemantic | ObsFull.
Inductive scope_point := AtAccept | AtCommit.

Record scope := Scope {
  sc_unit : scope_unit; sc_time : scope_time; sc_obs : scope_obs; sc_point : scope_point }.
