(** * SD02: a protocol-independent execution model for request smuggling

    The existing definitions of "no smuggling" ([Refine.NoSmuggle],
    [CompSpec.Boundary], [XSpec.XSecure], [ChainSecure]) are each stated
    over one concrete system: HTTP/1.1 writes and a back-end reader, or
    nginx's joint traces for HTTP/1.1, HTTP/2 and HTTP/3.  This file
    states the vocabulary the SD definitions are written in, without any
    protocol encoding, implementation or profile:

    - an *upstream request event* ([ureq]): a request the intermediary
      accepted, with its event identity [u_id], its provenance label
      [u_org] (which client connection or principal it came from) and
      its semantic content [u_sem];
    - a *downstream commitment* ([dreq]): a request the receiver
      committed to (will act on), with its own identity [d_id], its
      semantic content [d_sem] (of a possibly different type: the
      downstream protocol need not be the upstream one), and its
      *provenance* [d_src]: which upstream events it was built from, and
      in which role ([KMsg]: it realizes that request's message;
      [KData]: it took bytes, frames or fields that were *data* of that
      request -- its content -- as its own message structure), and the
      origin the receiver attributes to it, if it records one ([d_org]:
      e.g. a forwarded client-identity field, or the connection's
      principal);
    - a *trace* ([ev]): acceptance ([EAccept]), forwarding authorization
      ([EForward]), refusal ([ERefuse]), downstream commitment
      ([ECommit]) and the two closes, in execution order;
    - a *declared transformation policy* ([policy]): which semantic
      rewrites are legal ([p_rel]), whether one upstream request may be
      committed more than once (retries, mirroring: [p_fanout]), whether
      one commitment may realize several upstream requests (declared
      batching: [p_fanin]), whether order must be preserved
      ([p_order]), and which requests the intermediary may originate on
      its own (health checks: [p_self]).

    Identity, content and provenance are three different fields: two
    accepted requests with the same content and different identities are
    different events ([same_content_distinct]), and nothing in the model
    derives provenance from content.  The *ground truth* of provenance is
    an input of the model: an instance has to compute it from its own
    execution (for a byte carrier: which write a commit's consumed range
    overlaps, [SDCorrespondence.Carrier]; for HTTP/2 and HTTP/3: the
    stream).  Whether an observer can recover it is a separate question
    ([SDRelations.no_content_definition]).

    Single executions and systems are kept apart: a property of one trace
    is a [trace -> Prop]; a system is a set of traces ([system]); a system
    satisfies a trace property when every one of its traces does
    ([SysSat]).  [PrefixClosed] is the safety shape: a property that holds
    of a run holds of every earlier moment of it.

    The model reuses the split of [CompSpec] (identity [lr_id], origin
    [lr_org], meaning) and of [CompSpec.cev] (provisional acceptance
    vs. irrevocable commitment); it does not import the byte-level
    machinery of [CompTrace].  [SDRelations] connects it to
    [XSpec.XSecure], [Refine.NoSmuggle] and [ChainSecure]. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

(** ** Provenance roles *)
Inductive role := KMsg | KData.

Definition role_eqb (a b : role) : bool :=
  match a, b with KMsg, KMsg | KData, KData => true | _, _ => false end.

Section Exec.
  Context {I O S K T : Type}.

  (** ** Requests on the two sides *)
  Record ureq := UReq { u_id : I; u_org : O; u_sem : S }.
  Record dreq := DReq { d_id : K; d_sem : T; d_src : list (I * role); d_org : option O }.

  (** ** Events and traces *)
  Inductive ev :=
  | EAccept (u : ureq)       (** the intermediary accepted [u] from upstream *)
  | EForward (u : ureq)      (** it authorized forwarding [u] downstream *)
  | ERefuse (i : I)          (** it refused the request with identity [i] *)
  | ECommit (d : dreq)       (** the receiver committed [d] *)
  | EUClose                  (** the upstream connection was closed *)
  | EDClose.                 (** the downstream connection was closed *)

  Definition trace := list ev.

  Definition acc_of (e : ev) : list ureq := match e with EAccept u => [u] | _ => [] end.
  Definition fwd_of (e : ev) : list ureq := match e with EForward u => [u] | _ => [] end.
  Definition com_of (e : ev) : list dreq := match e with ECommit d => [d] | _ => [] end.

  Definition accepted (tr : trace) : list ureq := flat_map acc_of tr.
  Definition forwarded (tr : trace) : list ureq := flat_map fwd_of tr.
  Definition commits (tr : trace) : list dreq := flat_map com_of tr.

  (** [i] was authorized for forwarding within [tr]. *)
  Definition authorized (tr : trace) (i : I) : Prop :=
    exists u, In (EForward u) tr /\ u_id u = i.

  (** [i] was accepted at trace position [a]. *)
  Definition accepted_at (tr : trace) (a : nat) (i : I) : Prop :=
    exists u, nth_error tr a = Some (EAccept u) /\ u_id u = i.

  (** ** Well-formed traces

      Identities of accepted requests are unique (event identity, not
      content, is what is unique); a request is forwarded only after it
      was accepted, and unchanged; commitment identities are unique. *)
  Definition WF (tr : trace) : Prop :=
    NoDup (map u_id (accepted tr)) /\
    (forall k u, nth_error tr k = Some (EForward u) -> exists a, a < k /\ nth_error tr a = Some (EAccept u)) /\
    NoDup (map d_id (commits tr)).

  (** ** Event identity is not content *)
  Theorem same_content_distinct (tr : trace) u v :
    WF tr -> In u (accepted tr) -> In v (accepted tr) -> u_sem u = u_sem v -> u_id u <> u_id v -> u <> v.
  Proof. intros _ _ _ _ N E. subst. exact (N eq_refl). Qed.

  (** ** Single executions and systems *)
  Definition system := trace -> Prop.
  Definition SysSat (Sys : system) (P : trace -> Prop) : Prop := forall tr, Sys tr -> P tr.
  Definition PrefixClosed (P : trace -> Prop) : Prop := forall tr n, P tr -> P (firstn n tr).

  (** The prefix-closure of a system: every moment of every run. *)
  Definition prefixes (Sys : system) : system := fun tr => exists tr' n, Sys tr' /\ tr = firstn n tr'.

  Theorem syssat_prefixes Sys P : PrefixClosed P -> SysSat Sys P -> SysSat (prefixes Sys) P.
  Proof. intros Pc H tr (tr' & n & Hs & ->). apply Pc, H, Hs. Qed.

  Theorem syssat_antitone (Sys Sys' : system) P : (forall tr, Sys' tr -> Sys tr) -> SysSat Sys P -> SysSat Sys' P.
  Proof. intros H Hs tr Ht. apply Hs, H, Ht. Qed.

  (** ** Declared transformation policy *)
  Record policy := Pol {
    p_rel : S -> T -> Prop;   (** legal semantic transformation *)
    p_fanout : bool;          (** one upstream request may be committed more than once *)
    p_fanin : bool;           (** one commitment may realize several upstream requests *)
    p_order : bool;           (** commitments must follow acceptance order *)
    p_self : T -> Prop;       (** requests the intermediary may originate itself *)
  }.

  (** The strict one-to-one forwarding policy for a given rewrite relation. *)
  Definition one_to_one (rel : S -> T -> Prop) : policy := Pol rel false false true (fun _ => False).

  (** ** Facts about the projections *)
  Lemma flat_map_firstn_prefix {X} (f : ev -> list X) tr n j x :
    nth_error (flat_map f (firstn n tr)) j = Some x -> nth_error (flat_map f tr) j = Some x.
  Proof.
    rewrite <- (firstn_skipn n tr) at 2. rewrite flat_map_app. intros E.
    rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence.
  Qed.

  Lemma nth_error_firstn_some' {X} (l : list X) n k x : nth_error (firstn n l) k = Some x -> nth_error l k = Some x.
  Proof.
    revert l k. induction n as [|n IH]; intros [|y l] [|k]; cbn; try discriminate; auto.
  Qed.

  Lemma nth_error_firstn_lt {X} (l : list X) n k x : nth_error (firstn n l) k = Some x -> k < n.
  Proof.
    intros E. assert (k < length (firstn n l)) by (apply nth_error_Some; congruence).
    rewrite length_firstn in H. lia.
  Qed.

  Lemma In_firstn {X} (l : list X) n x : In x (firstn n l) -> In x l.
  Proof. rewrite <- (firstn_skipn n l) at 2. intros H. apply in_or_app. auto. Qed.

  Lemma authorized_firstn tr n i : authorized (firstn n tr) i -> authorized tr i.
  Proof. intros (u & H & E). exists u. split; [exact (In_firstn _ _ _ H)|exact E]. Qed.

  Lemma accepted_at_firstn tr n a i : accepted_at (firstn n tr) a i -> accepted_at tr a i.
  Proof. intros (u & H & E). exists u. split; [exact (nth_error_firstn_some' _ _ _ _ H)|exact E]. Qed.

  Lemma accepted_at_firstn_back tr n a i : a < n -> accepted_at tr a i -> accepted_at (firstn n tr) a i.
  Proof.
    intros L (u & H & E). exists u. split; [|exact E].
    rewrite nth_error_firstn. destruct (Nat.ltb_spec a n); [exact H|lia].
  Qed.

  Lemma In_flat_map_ev {X} (f : ev -> list X) tr x : In x (flat_map f tr) -> exists e, In e tr /\ In x (f e).
  Proof. intros H. apply in_flat_map in H. exact H. Qed.

  Lemma commits_In tr d : In d (commits tr) -> In (ECommit d) tr.
  Proof.
    intros H. destruct (In_flat_map_ev _ _ _ H) as (e & He & Hd).
    destruct e; cbn in Hd; try contradiction. destruct Hd as [<-|[]]. exact He.
  Qed.

  Lemma accepted_In tr u : In u (accepted tr) <-> In (EAccept u) tr.
  Proof.
    split.
    - intros H. destruct (In_flat_map_ev _ _ _ H) as (e & He & Hu).
      destruct e; cbn in Hu; try contradiction. destruct Hu as [<-|[]]. exact He.
    - intros H. apply in_flat_map. exists (EAccept u). split; [exact H|left; reflexivity].
  Qed.

  Lemma forwarded_In tr u : In u (forwarded tr) <-> In (EForward u) tr.
  Proof.
    split.
    - intros H. destruct (In_flat_map_ev _ _ _ H) as (e & He & Hu).
      destruct e; cbn in Hu; try contradiction. destruct Hu as [<-|[]]. exact He.
    - intros H. apply in_flat_map. exists (EForward u). split; [exact H|left; reflexivity].
  Qed.

  (** Upstream-only events (accept, forward, refuse, closes) leave the
      commitments unchanged. *)
  Definition upstream_ev (e : ev) : Prop := match e with ECommit _ => False | _ => True end.

  Lemma commits_app tr1 tr2 : commits (tr1 ++ tr2) = commits tr1 ++ commits tr2.
  Proof. apply flat_map_app. Qed.

  Lemma commits_upstream tr e : upstream_ev e -> commits (tr ++ [e]) = commits tr.
  Proof. intros H. rewrite commits_app. destruct e; cbn in H |- *; try contradiction; apply app_nil_r. Qed.
  (** Unique identities give unique acceptance positions. *)
  Lemma acc_pos_unique (tr : trace) p q v v' :
    NoDup (map u_id (accepted tr)) -> nth_error tr p = Some (EAccept v) -> nth_error tr q = Some (EAccept v') ->
    u_id v = u_id v' -> p = q.
  Proof.
    revert p q. induction tr as [|e tr IH]; intros p q Nd Ep Eq Ei; [destruct p; discriminate|].
    unfold accepted in Nd. cbn in Nd. rewrite map_app in Nd.
    destruct p as [|p], q as [|q]; cbn in Ep, Eq; try reflexivity.
    - injection Ep as ->. cbn in Nd. inversion Nd as [|? ? Hn _]; subst. exfalso. apply Hn.
      rewrite Ei. apply in_map. apply accepted_In. exact (nth_error_In _ _ Eq).
    - injection Eq as ->. cbn in Nd. inversion Nd as [|? ? Hn _]; subst. exfalso. apply Hn.
      rewrite <- Ei. apply in_map. apply accepted_In. exact (nth_error_In _ _ Ep).
    - f_equal. apply IH; [|exact Ep|exact Eq|exact Ei]. exact (NoDup_app_remove_l _ _ Nd).
  Qed.
End Exec.

Arguments ureq : clear implicits.
Arguments dreq : clear implicits.
Arguments ev : clear implicits.
Arguments trace : clear implicits.
Arguments policy : clear implicits.
Arguments system : clear implicits.

(** ** Enumerating a concrete list by position (used by the sanity proofs) *)
Lemma nth_error_enum {X} (l : list X) j d : nth_error l j = Some d -> In (j, d) (combine (seq 0 (length l)) l).
Proof.
  assert (G : forall s, nth_error l j = Some d -> In (s + j, d) (combine (seq s (length l)) l)).
  { revert j. induction l as [|x l IH]; intros [|j] s E; cbn in E; try discriminate.
    - injection E as ->. cbn. left. f_equal. lia.
    - cbn. right. replace (s + S j) with (S s + j) by lia. exact (IH j (S s) E). }
  exact (G 0).
Qed.

(** Authorization is decidable when identities are numbers. *)
Definition authb {O S K T} (tr : trace nat O S K T) (i : nat) : bool :=
  existsb (fun e => match e with EForward u => Nat.eqb (u_id u) i | _ => false end) tr.

Lemma authb_sound {O S K T} (tr : trace nat O S K T) i : authb tr i = true -> authorized tr i.
Proof.
  unfold authb. intros H. apply existsb_exists in H. destruct H as (e & He & Hb).
  destruct e; try discriminate. apply Nat.eqb_eq in Hb. exists u. auto.
Qed.
