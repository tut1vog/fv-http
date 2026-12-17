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
    - [grpc_proxy_msg_id_space]: on the potential message-identity
      space ([msgs_on]: every index of every call), a proxy that maps
      calls to upstream streams preserves message identity exactly when
      it preserves call identity; [grpc_proxy_obs_msg_ids]: on the
      messages actually observed ([obs_msgs]) the forward direction
      holds, [grpc_obs_converse_fails] the converse does not (a call
      with no message), [grpc_obs_iff] it does when every call carried a
      message; [grpc_merge_breaks]: two calls put on one upstream stream
      give two messages one identity;
    - [grpc_same_content_distinct]: two calls with identical path,
      metadata and messages on two streams have distinct call and
      message identities (identity is not content);
    - [grpc_msgs_full], [grpc_msg_ends_body]: message-layer [Full]
      across reframing, with [lr_end] a byte offset in the call body
      whose last value is the body length.

    What stays outside: that a real gRPC stack reads a call with
    [Grpc.grpc_read_req], and that a real gRPC proxy keeps an injective
    stream map (I05, [docs/assurance-e2e.md] row E5). *)

From Stdlib Require Import List Bool Arith Lia FinFun.
From FvHttp Require Import Bytes Spec H2Wire Grpc CompSpec CompIdent.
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
    message of the upstream call.

    Two message domains (round 8, P03).  [msgs_on dom] is the potential
    message-identity space: every [IdGrpc c s k] of a call in [dom], for
    every [k], whether or not the call ever sends a k-th message.
    [obs_msgs dom nm] is what was observed: [k < nm (c, s)], [nm] the
    number of messages each call actually carried.

    - [grpc_proxy_msg_id_space]: on the potential space, message
      identity is preserved exactly when call identity is (the converse
      uses the potential message [k = 0]);
    - [grpc_proxy_obs_msg_ids]: an injective call map preserves the
      identity of every observed message;
    - [grpc_obs_converse_fails]: the converse fails on observed
      messages: a call with no message can share an upstream stream with
      another without any observed message identity colliding;
    - [grpc_obs_iff]: it holds again when every call in [dom] carried at
      least one message. *)
Definition msg_map (f : nat * nat -> nat * nat) (i : rid) : rid :=
  match i with IdGrpc c s k => let '(c', s') := f (c, s) in IdGrpc c' s' k | _ => i end.

Definition msgs_on (dom : nat * nat -> Prop) (i : rid) : Prop :=
  exists c s k, i = IdGrpc c s k /\ dom (c, s).

Definition obs_msgs (dom : nat * nat -> Prop) (nm : nat * nat -> nat) (i : rid) : Prop :=
  exists c s k, i = IdGrpc c s k /\ dom (c, s) /\ k < nm (c, s).

Theorem grpc_proxy_msg_id_space (dom : nat * nat -> Prop) f :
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

Lemma id_preserving_sub {A B} (d1 d2 : A -> Prop) (f : A -> B) :
  (forall a, d2 a -> d1 a) -> IdPreserving d1 f -> IdPreserving d2 f.
Proof. intros S H a b Da Db. apply H; auto. Qed.

Theorem grpc_proxy_obs_msg_ids (dom : nat * nat -> Prop) nm f :
  IdPreserving dom f -> IdPreserving (obs_msgs dom nm) (msg_map f).
Proof.
  intros H. apply (id_preserving_sub (msgs_on dom)); [|exact (proj1 (grpc_proxy_msg_id_space dom f) H)].
  intros i (c & s & k & -> & D & _). exists c, s, k. auto.
Qed.

Theorem grpc_obs_converse_fails :
  let f := fun (cs : nat * nat) => (9, 1) in
  let dom := fun (cs : nat * nat) => cs = (0, 1) \/ cs = (0, 3) in
  let nm := fun (cs : nat * nat) => if Nat.eqb (snd cs) 1 then 2 else 0 in
  IdPreserving (obs_msgs dom nm) (msg_map f) /\ ~ IdPreserving dom f.
Proof.
  intros f dom nm. split.
  - intros a b (c1 & s1 & k1 & -> & D1 & L1) (c2 & s2 & k2 & -> & D2 & L2) E.
    cbn in E. injection E as ->.
    destruct D1 as [E1|E1]; injection E1 as -> ->; [|cbn in L1; lia].
    destruct D2 as [E2|E2]; injection E2 as -> ->; [reflexivity|cbn in L2; lia].
  - intros H. assert (E : (0, 1) = (0, 3)) by (apply H; [left|right|]; reflexivity). discriminate E.
Qed.

Theorem grpc_obs_iff (dom : nat * nat -> Prop) nm f :
  (forall cs, dom cs -> 0 < nm cs) ->
  IdPreserving dom f <-> IdPreserving (obs_msgs dom nm) (msg_map f).
Proof.
  intros P. split; [apply grpc_proxy_obs_msg_ids|].
  intros H [c1 s1] [c2 s2] D1 D2 E.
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
    message layer each message is one, named [IdGrpc].  The message's
    [lr_end] is a byte offset in the call's body (round 8, P03): the
    offset right after its 5-byte prefix and payload, as for HTTP/1.1's
    [lr_end].  Two readers of the same body bytes -- however framed --
    commit the same message requests: message-layer [Full] with no
    rewriting; and the last message ends where the body ends. *)
Definition msg_size (m : gmsg) : nat := 5 + length (gm_payload m).

Fixpoint msg_ends (o : nat) (ms : list gmsg) : list nat :=
  match ms with [] => [] | m :: ms' => (o + msg_size m) :: msg_ends (o + msg_size m) ms' end.

Definition msgs_total (ms : list gmsg) : nat := fold_right (fun m n => msg_size m + n) 0 ms.

Definition msg_lreqs (conn sid : nat) (ms : list gmsg) : list (lreq rid unit gmsg unit unit unit) :=
  map (fun p => LReq (IdGrpc conn sid (fst p)) tt (fst (snd p)) (snd (snd p)) tt (fun _ => []))
    (combine (seq 0 (length ms)) (combine (msg_ends 0 ms) ms)).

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

Lemma msg_ends_length o ms : length (msg_ends o ms) = length ms.
Proof. revert o. induction ms as [|m ms IH]; intros o; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma msg_ends_last o ms : last (msg_ends o ms) o = o + msgs_total ms.
Proof.
  revert o. induction ms as [|m ms IH]; intros o; [cbn; lia|].
  assert (S : forall d, last (msg_ends o (m :: ms)) d = last (msg_ends (o + msg_size m) ms) (o + msg_size m)).
  { intros d. destruct ms as [|m2 ms2]; [reflexivity|].
    change (msg_ends o (m :: m2 :: ms2)) with ((o + msg_size m) :: msg_ends (o + msg_size m) (m2 :: ms2)).
    change (msg_ends (o + msg_size m) (m2 :: ms2))
      with ((o + msg_size m + msg_size m2) :: msg_ends (o + msg_size m + msg_size m2) ms2).
    generalize (msg_ends (o + msg_size m + msg_size m2) ms2). intros l.
    change (last (o + msg_size m :: o + msg_size m + msg_size m2 :: l) d)
      with (last (o + msg_size m + msg_size m2 :: l) d).
    generalize (o + msg_size m + msg_size m2). induction l as [|y l IHl]; intros x; [reflexivity|].
    change (last (x :: y :: l) d) with (last (y :: l) d).
    change (last (x :: y :: l) (o + msg_size m)) with (last (y :: l) (o + msg_size m)). apply IHl. }
  rewrite S, IH. cbn [msgs_total fold_right]. fold (msgs_total ms). lia.
Qed.

Lemma drain_fuel_total lim f : forall x ms t, drain_fuel lim f x = DOk ms t -> length x = msgs_total ms + length t.
Proof.
  induction f as [|f IH]; intros x ms t H.
  - cbn in H. injection H as <- <-. reflexivity.
  - cbn [drain_fuel] in H.
    destruct x as [|fl [|a [|b [|c [|d rest]]]]]; try (injection H as <- <-; reflexivity).
    destruct (1 <? bnat fl); [discriminate|].
    destruct (negb (lim (be32 a b c d))); [discriminate|].
    destruct (take (be32 a b c d) rest) as [[pl rest']|] eqn:T; [|injection H as <- <-; reflexivity].
    destruct (drain_fuel lim f rest') as [ms' t'|e] eqn:E; [|discriminate].
    injection H as <- <-. pose proof (IH _ _ _ E) as L.
    destruct (take_length _ _ _ _ T) as [_ Hx]. subst rest.
    cbn [length msgs_total fold_right]. rewrite length_app. fold (msgs_total ms'). unfold msg_size. cbn [gm_payload]. lia.
Qed.

Lemma lr_end_msg_lreqs conn sid ms : map lr_end (msg_lreqs conn sid ms) = msg_ends 0 ms.
Proof.
  unfold msg_lreqs. rewrite map_map. cbn.
  assert (G : forall n o, map (fun p : nat * (nat * gmsg) => fst (snd p)) (combine (seq n (length ms)) (combine (msg_ends o ms) ms)) = msg_ends o ms).
  { induction ms as [|m ms IH]; intros n o; cbn; [reflexivity|]. f_equal. apply IH. }
  apply G.
Qed.

(** The message ends are byte offsets: the last one is the length of
    the body (the whole body, as [msgs_of_chunks] leaves no tail). *)
Theorem grpc_msg_ends_body lim ch ms conn sid :
  msgs_of_chunks lim ch = Some ms ->
  last (map lr_end (msg_lreqs conn sid ms)) 0 = length (concat ch).
Proof.
  unfold msgs_of_chunks. rewrite feed_concat. unfold drain.
  destruct (drain_fuel lim (S (length (concat ch))) (concat ch)) as [ms' [|x t]|e] eqn:D; try discriminate.
  intros H. injection H as <-. rewrite lr_end_msg_lreqs, msg_ends_last.
  rewrite (drain_fuel_total _ _ _ _ _ D). cbn. lia.
Qed.

(** On [Grpc.ex_body]: two messages, ending at bytes 7 and 12. *)
Example grpc_msg_ends_ex : map lr_end (msg_lreqs 0 1 [mkGMsg false [x68; x69]; mkGMsg true []]) = [7; 12].
Proof. reflexivity. Qed.
