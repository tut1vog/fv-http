(** * Request identity: uniqueness from the generator

    [CompSpec.Identity] compares identities position by position; it does
    not say that identities are unique.  A sender that committed the
    same identity twice, [F = [r; r]], and a receiver with [B = [r; r]]
    satisfy [Identity], [Order], [Semantic] and [Full]
    ([identity_allows_duplicates]).  Uniqueness is a separate property,
    [UniqueIds], and this file proves it of the way identities are
    generated rather than assuming it:

    - [Gen] is the generator of identities on one component, across
      protocols: an HTTP/1.1 request is the next sequence number on its
      connection, an HTTP/2 or HTTP/3 request opens a stream whose id is
      above every stream already used on that connection (RFC 9113
      §5.1.1, RFC 9000 §2.1), a QPACK field section is the next ordinal
      on its stream, a gRPC message the next number on its stream;
    - [generated_ids_unique]: every reachable state has unique
      identities, so one identity is never produced by two commits
      ([commit_once]);
    - [same_content_distinct_ids]: two commits with identical content,
      origin and fields still get different identities;
    - [stream_reuse_refused]: an HTTP/2 stream id at or below one already
      used is not given out;
    - [origin_functional]: with unique identities, an identity determines
      the request, so its origin;
    - [identity_preserves_unique]: a receiver whose list is related to the
      sender's by [Identity] inherits uniqueness. *)

From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import CompSpec.
Import ListNotations.

Section Unique.
  Variables (TId TOrg TCont TAuth TName TVal : Type).

  Definition UniqueIds (rs : list (lreq TId TOrg TCont TAuth TName TVal)) : Prop := NoDup (map lr_id rs).

  (** With unique identities an identity names one request: its origin
      (and everything else) is a function of it. *)
  Theorem origin_functional (rs : list (lreq TId TOrg TCont TAuth TName TVal)) a b :
    UniqueIds rs -> In a rs -> In b rs -> lr_id a = lr_id b -> a = b.
  Proof.
    unfold UniqueIds. intros N Ia Ib E.
    destruct (In_nth _ _ a Ia) as (i & Li & Ei). destruct (In_nth _ _ a Ib) as (j & Lj & Ej).
    rewrite (NoDup_nth (map lr_id rs) (lr_id a)) in N. rewrite length_map in N.
    assert (i = j) as <-.
    { apply N; [exact Li|exact Lj|]. rewrite !map_nth, Ei, Ej. exact E. }
    congruence.
  Qed.

  Corollary origin_of_id (rs : list (lreq TId TOrg TCont TAuth TName TVal)) a b :
    UniqueIds rs -> In a rs -> In b rs -> lr_id a = lr_id b -> lr_org a = lr_org b.
  Proof. intros N Ia Ib E. rewrite (origin_functional rs a b N Ia Ib E). reflexivity. Qed.

  Lemma NoDup_firstn {X} k (l : list X) : NoDup l -> NoDup (firstn k l).
  Proof.
    intros N. rewrite <- (firstn_skipn k l) in N. apply NoDup_app_remove_r in N. exact N.
  Qed.

  Theorem identity_preserves_unique (r s : list (lreq TId TOrg TCont TAuth TName TVal)) :
    Identity _ _ _ _ _ _ r s -> UniqueIds s -> UniqueIds r.
  Proof.
    intros (k & _ & F) N. unfold UniqueIds in *.
    assert (E : map lr_id r = map lr_id (firstn k s)).
    { clear N. induction F as [|a b l1 l2 [Hi _] _ IH]; cbn; [reflexivity|]. rewrite Hi, IH. reflexivity. }
    rewrite E, <- firstn_map. apply NoDup_firstn. exact N.
  Qed.
End Unique.

(** The reviewer's example: the same request twice on both sides. *)
Theorem identity_allows_duplicates :
  exists r s : list (lreq nat nat nat nat nat nat),
    Identity _ _ _ _ _ _ r s /\ Order _ _ _ _ _ _ r s
    /\ Semantic _ _ _ _ _ _ rw_none (fun _ => True) r s /\ Full _ _ _ _ _ _ rw_none (fun _ => True) r s
    /\ ~ UniqueIds _ _ _ _ _ _ s.
Proof.
  set (x := LReq 0 0 0 0 0 (fun _ => []) : lreq nat nat nat nat nat nat).
  exists [x; x], [x; x].
  assert (P : forall R : lreq nat nat nat nat nat nat -> lreq nat nat nat nat nat nat -> Prop,
             R x x -> prefix_by R [x; x] [x; x]).
  { intros R H. exists 2. split; [cbn; lia|]. cbn. repeat constructor; exact H. }
  split; [apply P; split; reflexivity|].
  split; [unfold Order; cbn; repeat constructor|].
  split; [apply P; repeat split; reflexivity|].
  split; [apply P; repeat split; reflexivity|].
  unfold UniqueIds. cbn. intros N. inversion N as [|? ? Hn]. apply Hn. left. reflexivity.
Qed.

(** ** The generator *)

(** Counters: an HTTP/1.1 sequence number counts per connection, a
    section ordinal per (connection, stream), a gRPC message number per
    (connection, stream).  [cls] says which counter an identity uses and
    its value; HTTP/2 and HTTP/3 identities use none. *)
Definition key := (nat * nat * nat)%type.

Definition key_eqb (a b : key) : bool :=
  let '(a1, a2, a3) := a in let '(b1, b2, b3) := b in
  Nat.eqb a1 b1 && Nat.eqb a2 b2 && Nat.eqb a3 b3.

Lemma key_eqb_eq a b : key_eqb a b = true <-> a = b.
Proof.
  destruct a as [[a1 a2] a3], b as [[b1 b2] b3]. cbn.
  rewrite !andb_true_iff, !Nat.eqb_eq. split; [intros [[-> ->] ->]; reflexivity|].
  intros E. injection E as -> -> ->. auto.
Qed.

Definition cls (i : rid) : option (key * nat) :=
  match i with
  | IdH1 c n => Some ((0, c, 0), n)
  | IdSec c s o => Some ((1, c, s), o)
  | IdGrpc c s m => Some ((2, c, s), m)
  | _ => None
  end.

Definition on_key (k : key) (i : rid) : bool :=
  match cls i with Some (k', _) => key_eqb k k' | None => false end.

Definition next (k : key) (ids : list rid) : nat := length (filter (on_key k) ids).

(** HTTP/2 (kind 0) and HTTP/3 (kind 1) streams. *)
Definition mux (i : rid) : option (nat * nat * nat) :=
  match i with
  | IdH2 c s => Some (0, c, s)
  | IdH3 c s => Some (1, c, s)
  | _ => None
  end.

Definition stream_free (kind c sid : nat) (ids : list rid) : bool :=
  forallb (fun i => match mux i with
                    | Some (k', c', s') => negb (Nat.eqb k' kind && Nat.eqb c' c) || Nat.ltb s' sid
                    | None => true
                    end) ids.

(** Counter-named requests are named when they are committed.  A
    multiplexed stream is named when it is opened ([GOpen]): opening is
    ordered (stream ids increase on a connection), committing is not --
    streams finish in any order ([GCommitStream]).  The generator keeps
    the identities it allocated apart from those it committed. *)
Inductive gev := GH1 (c : nat) | GSec (c sid : nat) | GGrpc (c sid : nat).

Definition assign (ids : list rid) (g : gev) : rid :=
  match g with
  | GH1 c => IdH1 c (next (0, c, 0) ids)
  | GSec c s => IdSec c s (next (1, c, s) ids)
  | GGrpc c s => IdGrpc c s (next (2, c, s) ids)
  end.

Definition stream_id (kind c s : nat) : rid := match kind with 0 => IdH2 c s | _ => IdH3 c s end.

Section Gen.
  Variables (TOrg TCont TAuth TName TVal : Type).

  (** [Gen al st]: [al] the streams opened, [st] the requests committed. *)
  Inductive Gen : list rid -> list (lreq rid TOrg TCont TAuth TName TVal) -> Prop :=
  | GInit : Gen [] []
  | GCommit al st g o e ct au fs : Gen al st ->
      Gen al (st ++ [LReq (assign (map lr_id st) g) o e ct au fs])
  | GOpen al st kind c s : Gen al st -> kind <= 1 -> stream_free kind c s al = true ->
      Gen (al ++ [stream_id kind c s]) st
  | GCommitStream al st i o e ct au fs : Gen al st -> In i al -> ~ In i (map lr_id st) ->
      Gen al (st ++ [LReq i o e ct au fs]).

  Definition CInv (ids : list rid) : Prop :=
    forall i k n, In i ids -> cls i = Some (k, n) -> n < next k ids.

  Lemma next_app k ids x : next k (ids ++ [x]) = next k ids + (if on_key k x then 1 else 0).
  Proof. unfold next. rewrite filter_app, length_app. cbn. destruct (on_key k x); reflexivity. Qed.

  Lemma cinv_fresh ids i k n : CInv ids -> cls i = Some (k, n) -> n = next k ids -> ~ In i ids.
  Proof. intros C Ci -> I. pose proof (C i k _ I Ci). lia. Qed.

  Lemma cinv_add ids x : CInv ids -> (forall k n, cls x = Some (k, n) -> n = next k ids) -> CInv (ids ++ [x]).
  Proof.
    intros C Hx i k n I Ci. rewrite next_app. apply in_app_or in I as [I|[<-|[]]].
    - pose proof (C i k n I Ci). lia.
    - rewrite (Hx k n Ci). unfold on_key. rewrite Ci. rewrite (proj2 (key_eqb_eq k k) eq_refl). lia.
  Qed.

  Lemma stream_free_fresh kind c s ids i :
    stream_free kind c s ids = true -> mux i = Some (kind, c, s) -> ~ In i ids.
  Proof.
    unfold stream_free. rewrite forallb_forall. intros F M I. specialize (F i I). rewrite M in F.
    rewrite !Nat.eqb_refl, Nat.ltb_irrefl in F. discriminate F.
  Qed.

  Lemma assign_fresh ids g : CInv ids -> ~ In (assign ids g) ids /\ CInv (ids ++ [assign ids g]).
  Proof.
    intros C. destruct g as [c|c s|c s]; cbn [assign];
      (split; [eapply cinv_fresh; [exact C|reflexivity|reflexivity]|]);
      (apply cinv_add; [exact C|]); intros k n E; injection E as <- <-; reflexivity.
  Qed.

  Lemma stream_id_mux kind c s : kind <= 1 -> mux (stream_id kind c s) = Some (kind, c, s).
  Proof. intros L. destruct kind as [|[|k]]; [reflexivity|reflexivity|lia]. Qed.

  Definition GInv (al : list rid) (st : list (lreq rid TOrg TCont TAuth TName TVal)) : Prop :=
    NoDup al /\ NoDup (map lr_id st) /\ CInv (map lr_id st) /\
    (forall i, In i al -> mux i <> None) /\
    (forall i, In i (map lr_id st) -> mux i <> None -> In i al).

  Lemma mux_cls i : mux i <> None -> cls i = None.
  Proof. destruct i; cbn; congruence. Qed.

  Lemma gen_inv al st : Gen al st -> GInv al st.
  Proof.
    induction 1 as [|al st g o e ct au fs G (N1 & N2 & C & M & Sb)
                   |al st kind c s G (N1 & N2 & C & M & Sb) Lk F
                   |al st i o e ct au fs G (N1 & N2 & C & M & Sb) Ia Ni]; unfold GInv.
    - split; [constructor|]. split; [constructor|]. split; [intros i k n []|]. split; intros i [].
    - destruct (assign_fresh _ g C) as [Fr C']. rewrite map_app. cbn [map lr_id].
      split; [exact N1|]. split; [|split; [exact C'|split; [exact M|]]].
      + apply NoDup_app; [exact N2|repeat constructor; intros []|]. intros x Ix [<-|[]]. exact (Fr Ix).
      + intros j Ij Mj. apply in_app_or in Ij as [Ij|[<-|[]]]; [exact (Sb j Ij Mj)|].
        exfalso. destruct g; cbn in Mj; congruence.
    - split; [|split; [exact N2|split; [exact C|split]]].
      + apply NoDup_app; [exact N1|repeat constructor; intros []|]. intros x Ix [<-|[]].
        exact (stream_free_fresh _ _ _ _ _ F (stream_id_mux _ _ _ Lk) Ix).
      + intros j Ij. apply in_app_or in Ij as [Ij|[<-|[]]]; [exact (M j Ij)|].
        rewrite (stream_id_mux _ _ _ Lk). discriminate.
      + intros j Ij Mj. apply in_or_app. left. exact (Sb j Ij Mj).
    - rewrite map_app. cbn [map lr_id]. split; [exact N1|]. split; [|split; [|split; [exact M|]]].
      + apply NoDup_app; [exact N2|repeat constructor; intros []|]. intros x Ix [<-|[]]. exact (Ni Ix).
      + apply cinv_add; [exact C|]. intros k n E. rewrite (mux_cls i (M i Ia)) in E. discriminate E.
      + intros j Ij Mj. apply in_app_or in Ij as [Ij|[<-|[]]]; [exact (Sb j Ij Mj)|exact Ia].
  Qed.

  Theorem generated_ids_unique al st : Gen al st -> UniqueIds _ _ _ _ _ _ st.
  Proof. intros G. exact (proj1 (proj2 (gen_inv al st G))). Qed.

  (** Allocated stream identities are unique, and every committed stream
      identity was allocated. *)
  Theorem allocated_unique al st : Gen al st -> NoDup al.
  Proof. intros G. exact (proj1 (gen_inv al st G)). Qed.

  Theorem committed_allocated al st i : Gen al st -> In i (map lr_id st) -> mux i <> None -> In i al.
  Proof. intros G. exact (proj2 (proj2 (proj2 (proj2 (gen_inv al st G)))) i). Qed.

  (** One identity is never committed twice. *)
  Corollary commit_once al (st : list (lreq rid TOrg TCont TAuth TName TVal)) d i j : Gen al st ->
    i < length st -> j < length st -> lr_id (nth i st d) = lr_id (nth j st d) -> i = j.
  Proof.
    intros G Li Lj E. pose proof (generated_ids_unique al st G) as N. unfold UniqueIds in N.
    rewrite (NoDup_nth (map lr_id st) (lr_id d)), length_map in N.
    apply N; [exact Li|exact Lj|]. rewrite !map_nth. exact E.
  Qed.

  (** Opening an HTTP/2 stream id at or below one already opened on the
      connection is refused. *)
  Theorem stream_reuse_refused al c s s' :
    In (IdH2 c s') al -> s <= s' -> stream_free 0 c s al = false.
  Proof.
    intros I L. destruct (stream_free 0 c s al) eqn:F; [|reflexivity].
    unfold stream_free in F. rewrite forallb_forall in F. specialize (F _ I). cbn in F.
    rewrite Nat.eqb_refl in F. cbn in F. apply Nat.ltb_lt in F. lia.
  Qed.

  (** Opened streams may be committed in any order: from any reachable
      state, any duplicate-free list of opened, uncommitted streams can be
      committed in the order of the list. *)
  Theorem commit_any_order al st (l : list rid) o e ct au fs :
    Gen al st -> NoDup l -> (forall i, In i l -> In i al /\ ~ In i (map lr_id st)) ->
    Gen al (st ++ map (fun i => LReq i o e ct au fs) l).
  Proof.
    revert st. induction l as [|i l IH]; intros st G N H; [rewrite app_nil_r; exact G|].
    inversion N as [|? ? Hn N']; subst. destruct (H i (or_introl eq_refl)) as [Ia Ni].
    cbn [map]. replace (st ++ LReq i o e ct au fs :: map (fun i => LReq i o e ct au fs) l)
      with ((st ++ [LReq i o e ct au fs]) ++ map (fun i => LReq i o e ct au fs) l)
      by (rewrite <- app_assoc; reflexivity).
    apply IH; [apply GCommitStream; assumption|exact N'|].
    intros j Ij. destruct (H j (or_intror Ij)) as [Ja Nj]. split; [exact Ja|].
    rewrite map_app. cbn. intros Ij'. apply in_app_or in Ij' as [Ij'|[<-|[]]]; [exact (Nj Ij')|exact (Hn Ij)].
  Qed.
End Gen.

(** The reviewer's execution: open stream 1, open stream 3, commit 3,
    then commit 1.  It is reachable, and its identities are unique. *)
Theorem out_of_order_commit_reachable (o : nat) :
  let mk i := LReq i o 0 0 0 (fun _ : nat => @nil nat) in
  Gen nat nat nat nat nat [IdH2 0 1; IdH2 0 3] [mk (IdH2 0 3); mk (IdH2 0 1)] /\
  UniqueIds _ _ _ _ _ _ [mk (IdH2 0 3); mk (IdH2 0 1)].
Proof.
  intros mk.
  assert (G0 : Gen nat nat nat nat nat [IdH2 0 1; IdH2 0 3] []).
  { change [IdH2 0 1; IdH2 0 3] with (([] ++ [stream_id 0 0 1]) ++ [stream_id 0 0 3]).
    apply GOpen; [|lia|reflexivity]. apply GOpen; [apply GInit|lia|reflexivity]. }
  assert (G : Gen nat nat nat nat nat [IdH2 0 1; IdH2 0 3] [mk (IdH2 0 3); mk (IdH2 0 1)]).
  { apply (commit_any_order _ _ _ _ _ _ [] [IdH2 0 3; IdH2 0 1] o 0 0 0 (fun _ => []) G0).
    - repeat constructor; cbn; intuition discriminate.
    - intros i Ii. split; [cbn in *; intuition congruence|intros []]. }
  split; [exact G|exact (generated_ids_unique _ _ _ _ _ _ _ G)].
Qed.

(** Identity is not content: two HTTP/1.1 requests on one connection,
    identical in everything they carry, get sequence numbers 0 and 1. *)
Theorem same_content_distinct_ids (o : nat) (ct : nat) :
  exists a b, Gen nat nat nat nat nat [] [a; b] /\
    lr_org a = lr_org b /\ lr_end a = lr_end b /\ lr_content a = lr_content b /\
    lr_auth a = lr_auth b /\ lr_fields a = lr_fields b /\ lr_id a <> lr_id b.
Proof.
  set (a := LReq (IdH1 0 0) o 0 ct 0 (fun _ : nat => @nil nat)).
  set (b := LReq (IdH1 0 1) o 0 ct 0 (fun _ : nat => @nil nat)).
  exists a, b. split.
  - exact (GCommit _ _ _ _ _ _ _ (GH1 0) o 0 ct 0 (fun _ => [])
             (GCommit _ _ _ _ _ _ _ (GH1 0) o 0 ct 0 (fun _ => []) (GInit _ _ _ _ _))).
  - repeat split; discriminate.
Qed.
