(** * I04: gRPC across layers -- HTTP request, RPC call, message

    Protocol instantiation, item I04.  A gRPC exchange has three
    identities that the composition theory must not confuse:

    - the HTTP request: one HTTP/2 stream on one connection,
      [CompSpec.IdH2 conn sid] -- local to a hop, renumbered by every
      proxy;
    - the RPC call: what the application calls; one per HTTP request
      ([Grpc.grpc_read_req] is a function of the request), named here by
      the hop-local stream on each hop ([call_id]) and carried across
      hops by the proxy's stream map;
    - the message: the i-th Length-Prefixed-Message of the call,
      [CompSpec.IdGrpc conn sid i] -- many per call, and not one per
      DATA frame.

    Results:

    - [grpc_ids_distinct]: on one call the HTTP identity, and the
      message identities, pairwise different and all different from the
      HTTP identity; every message identity projects back to its call
      ([msg_call]);
    - [grpc_msgs_gen]: committing messages of several calls in any
      interleaving that keeps each call's own order is a run of
      [CompIdent.Gen]; the k-th message of stream [s] gets
      [IdGrpc conn s k] ([grpc_msgs_ids]), and identities are unique;
    - [grpc_msgs_rechunk]: message identities and contents depend on the
      call's body bytes only, not on how they were cut into DATA frames;
      [grpc_frame_not_message] computes one DATA frame carrying two
      messages and one message spread over three frames;
    - [grpc_proxy_msg_ids]: a proxy that maps calls to upstream streams
      preserves message identity exactly when it preserves call identity
      (is injective on calls); [grpc_merge_breaks]: two calls put on one
      upstream stream give two messages one identity;
    - [grpc_same_content_distinct]: two calls with identical path,
      metadata and messages on two streams have distinct call and
      message identities (identity is not content).

    What stays outside: that a real gRPC stack reads a call with
    [Grpc.grpc_read_req], and that a real gRPC proxy keeps an injective
    stream map (I05, [docs/assurance-e2e.md] row E5). *)

From Stdlib Require Import List Bool Arith Lia FinFun.
From FvHttp Require Import Bytes Spec Grpc CompSpec CompIdent.
Import ListNotations.

(** ** The three identities *)
Definition http_id (conn sid : nat) : rid := IdH2 conn sid.
Definition call_id (conn sid : nat) : nat * nat := (conn, sid).
Definition msg_ids (conn sid : nat) (ms : list gmsg) : list rid :=
  map (fun i => IdGrpc conn sid i) (seq 0 (length ms)).

Definition msg_call (i : rid) : option (nat * nat) :=
  match i with IdGrpc c s _ => Some (c, s) | _ => None end.

Theorem grpc_ids_distinct conn sid (g : gcall) :
  NoDup (msg_ids conn sid (g_msgs g)) /\
  ~ In (http_id conn sid) (msg_ids conn sid (g_msgs g)) /\
  (forall i, In i (msg_ids conn sid (g_msgs g)) -> msg_call i = Some (call_id conn sid)) /\
  length (msg_ids conn sid (g_msgs g)) = length (g_msgs g).
Proof.
  unfold msg_ids. split; [|split; [|split]].
  - apply Injective_map_NoDup; [intros a b E; injection E; auto|apply seq_NoDup].
  - intros I. apply in_map_iff in I as (i & E & _). discriminate E.
  - intros i I. apply in_map_iff in I as (j & <- & _). reflexivity.
  - rewrite length_map, length_seq. reflexivity.
Qed.

(** ** Message identities come from the generator

    [ss] is the order in which messages are committed, by stream: the
    k-th entry says "the next message of stream [ss_k]".  Any
    interleaving of streams is allowed; within one stream messages are
    in order, which is what the byte stream of one HTTP/2 stream gives. *)
Section Msgs.
  Variables (TOrg TCont TAuth TName TVal : Type).
  Variable conn : nat.
  Variable dat : nat -> nat -> lreq rid TOrg TCont TAuth TName TVal.

  Fixpoint commit_msgs (st : list (lreq rid TOrg TCont TAuth TName TVal)) (ss : list nat)
    : list (lreq rid TOrg TCont TAuth TName TVal) :=
    match ss with
    | [] => st
    | s :: ss' =>
        let i := assign (map lr_id st) (GGrpc conn s) in
        let d := dat s (next (2, conn, s) (map lr_id st)) in
        commit_msgs (st ++ [LReq i (lr_org d) (lr_end d) (lr_content d) (lr_auth d) (lr_fields d)]) ss'
    end.

  Theorem grpc_msgs_gen al st ss : Gen _ _ _ _ _ al st -> Gen _ _ _ _ _ al (commit_msgs st ss).
  Proof.
    revert st. induction ss as [|s ss IH]; intros st G; [exact G|]. cbn [commit_msgs].
    apply IH. apply GCommit. exact G.
  Qed.

  Corollary grpc_msgs_unique ss : UniqueIds _ _ _ _ _ _ (commit_msgs [] ss).
  Proof. exact (generated_ids_unique TOrg TCont TAuth TName TVal [] (commit_msgs [] ss) (grpc_msgs_gen [] [] ss (GInit _ _ _ _ _))). Qed.

  Definition count (s : nat) (l : list nat) : nat := length (filter (Nat.eqb s) l).

  Lemma next_grpc (l : list rid) s :
    (forall i, In i l -> exists s' k, i = IdGrpc conn s' k) ->
    next (2, conn, s) l = count s (map (fun i => match i with IdGrpc _ s' _ => s' | _ => 0 end) l).
  Proof.
    unfold next, count. induction l as [|i l IH]; intros H; [reflexivity|].
    destruct (H i (or_introl eq_refl)) as (s' & k & ->).
    specialize (IH (fun j Ij => H j (or_intror Ij))).
    cbn [filter map length]. unfold on_key at 1. cbn [cls key_eqb]. rewrite !Nat.eqb_refl. cbn [andb].
    destruct (Nat.eqb s s'); cbn [length]; rewrite IH; reflexivity.
Qed.

  (** The identities: entry k is [IdGrpc conn ss_k n] where n counts the
      earlier messages of the same stream. *)
  Fixpoint ids_of (seen : list nat) (ss : list nat) : list rid :=
    match ss with
    | [] => []
    | s :: ss' => IdGrpc conn s (count s seen) :: ids_of (seen ++ [s]) ss'
    end.

  Lemma commit_msgs_ids (st : list (lreq rid TOrg TCont TAuth TName TVal)) ss :
    (forall i, In i (map lr_id st) -> exists s' k, i = IdGrpc conn s' k) ->
    map lr_id (commit_msgs st ss) =
      map lr_id st ++ ids_of (map (fun i => match i with IdGrpc _ s' _ => s' | _ => 0 end) (map lr_id st)) ss.
  Proof.
    revert st. induction ss as [|s ss IH]; intros st H; cbn [commit_msgs ids_of]; [rewrite app_nil_r; reflexivity|].
    rewrite IH.
    - rewrite !map_app. cbn [map lr_id assign]. rewrite <- app_assoc. cbn [app].
      rewrite next_grpc by exact H. reflexivity.
    - intros i Ii. rewrite map_app in Ii. apply in_app_or in Ii as [Ii|[<-|[]]]; [exact (H i Ii)|].
      cbn. eauto.
  Qed.

  Theorem grpc_msgs_ids ss : map lr_id (commit_msgs [] ss) = ids_of [] ss.
  Proof. rewrite (commit_msgs_ids [] ss) by (intros i []). reflexivity. Qed.
End Msgs.

(** Two calls interleaved: stream 1's first message, stream 3's first,
    stream 1's second. *)
Example grpc_interleave_ids : ids_of 0 [] [1; 3; 1] = [IdGrpc 0 1 0; IdGrpc 0 3 0; IdGrpc 0 1 1].
Proof. reflexivity. Qed.

(** ** Message identity does not follow DATA frames *)
Definition msgs_of_chunks (lim : nat -> bool) (chunks : list bytes) : option (list gmsg) :=
  match feed lim [] [] chunks with DOk ms [] => Some ms | _ => None end.

Theorem grpc_msgs_rechunk lim ch1 ch2 conn sid :
  concat ch1 = concat ch2 ->
  msgs_of_chunks lim ch1 = msgs_of_chunks lim ch2 /\
  option_map (msg_ids conn sid) (msgs_of_chunks lim ch1) = option_map (msg_ids conn sid) (msgs_of_chunks lim ch2).
Proof.
  intros E. unfold msgs_of_chunks. rewrite (feed_split_free lim ch1 ch2 E). split; reflexivity.
Qed.

(** The body of [Grpc.ex_body] (two messages) in one DATA frame, and in
    three frames that cut the first message: two messages, two message
    identities, either way. *)
Theorem grpc_frame_not_message :
  msgs_of_chunks no_lim [ex_body] = Some [mkGMsg false [x68; x69]; mkGMsg true []] /\
  msgs_of_chunks no_lim [[x00; x00]; [x00; x00; x02; x68; x69; x01]; [x00; x00; x00; x00]]
    = Some [mkGMsg false [x68; x69]; mkGMsg true []] /\
  msg_ids 0 1 [mkGMsg false [x68; x69]; mkGMsg true []] = [IdGrpc 0 1 0; IdGrpc 0 1 1].
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|reflexivity]. Qed.

(** ** A proxy: call identity and message identity

    A gRPC proxy maps each call it reads -- (connection, stream) on its
    client side -- to an upstream (connection, stream), and forwards the
    call's messages in order, so the i-th message of a call is the i-th
    message of the upstream call. *)
Definition msg_map (f : nat * nat -> nat * nat) (i : rid) : rid :=
  match i with IdGrpc c s k => let '(c', s') := f (c, s) in IdGrpc c' s' k | _ => i end.

Definition msgs_on (dom : nat * nat -> Prop) (i : rid) : Prop :=
  exists c s k, i = IdGrpc c s k /\ dom (c, s).

Theorem grpc_proxy_msg_ids (dom : nat * nat -> Prop) f :
  IdPreserving dom f <-> IdPreserving (msgs_on dom) (msg_map f).
Proof.
  split.
  - intros H a b (c1 & s1 & k1 & -> & D1) (c2 & s2 & k2 & -> & D2) E. cbn in E.
    destruct (f (c1, s1)) as [c1' s1'] eqn:F1. destruct (f (c2, s2)) as [c2' s2'] eqn:F2.
    injection E as -> -> ->. assert (P : (c1, s1) = (c2, s2)) by (apply H; [exact D1|exact D2|congruence]).
    injection P as -> ->. reflexivity.
  - intros H [c1 s1] [c2 s2] D1 D2 E.
    assert (M : IdGrpc c1 s1 0 = IdGrpc c2 s2 0).
    { apply H; [exists c1, s1, 0; auto|exists c2, s2, 0; auto|]. cbn. rewrite E. reflexivity. }
    injection M as -> ->. reflexivity.
Qed.

(** Two client calls put on one upstream stream: their first messages
    get one identity. *)
Theorem grpc_merge_breaks :
  let f := fun (cs : nat * nat) => (9, 1) in
  let dom := fun (cs : nat * nat) => cs = (0, 1) \/ cs = (0, 3) in
  msg_map f (IdGrpc 0 1 0) = msg_map f (IdGrpc 0 3 0) /\ ~ IdPreserving (msgs_on dom) (msg_map f).
Proof.
  intros f dom. split; [reflexivity|]. intros H.
  assert (E : IdGrpc 0 1 0 = IdGrpc 0 3 0).
  { apply H; [exists 0, 1, 0; split; [reflexivity|left; reflexivity]
             |exists 0, 3, 0; split; [reflexivity|right; reflexivity]|reflexivity]. }
  discriminate E.
Qed.

(** ** Identity is not content *)
Theorem grpc_same_content_distinct conn s1 s2 (g : gcall) :
  s1 <> s2 -> g_msgs g <> [] ->
  call_id conn s1 <> call_id conn s2 /\ http_id conn s1 <> http_id conn s2 /\
  (forall i, In i (msg_ids conn s1 (g_msgs g)) -> ~ In i (msg_ids conn s2 (g_msgs g))).
Proof.
  intros N _. split; [unfold call_id; congruence|]. split; [unfold http_id; congruence|].
  intros i I1 I2. unfold msg_ids in *. apply in_map_iff in I1 as (a & <- & _). apply in_map_iff in I2 as (b & E & _).
  injection E as E _. exact (N (eq_sym E)).
Qed.

(** ** The call as a logical request, and its messages

    At the RPC layer a call is a logical request named by its stream,
    with the path as content and the custom metadata as fields; at the
    message layer each message is one, named [IdGrpc].  Two readers of
    the same body bytes -- however framed -- commit the same message
    requests: message-layer [Full] with no rewriting. *)
Definition msg_lreqs (conn sid : nat) (ms : list gmsg) : list (lreq rid unit gmsg unit unit unit) :=
  map (fun p => LReq (IdGrpc conn sid (fst p)) tt (fst p) (snd p) tt (fun _ => [])) (combine (seq 0 (length ms)) ms).

Theorem grpc_msgs_full lim ch1 ch2 conn sid ms1 ms2 :
  concat ch1 = concat ch2 -> msgs_of_chunks lim ch1 = Some ms1 -> msgs_of_chunks lim ch2 = Some ms2 ->
  Full _ _ _ _ _ _ rw_none (fun _ => True) (msg_lreqs conn sid ms1) (msg_lreqs conn sid ms2).
Proof.
  intros E M1 M2. destruct (grpc_msgs_rechunk lim ch1 ch2 conn sid E) as [Em _].
  rewrite M1, M2 in Em. injection Em as <-.
  exists (length (msg_lreqs conn sid ms1)). split; [lia|]. rewrite firstn_all.
  induction (msg_lreqs conn sid ms1) as [|a l IH]; constructor; [|exact IH].
  repeat split; intros; reflexivity.
Qed.
