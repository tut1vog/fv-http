(** HF-III-H2, HF-R5. Content at the two write boundaries.
    A span begins at the first octet of a message on each connection.
    Offsets are fixed for the whole trace, supplied by the association
    layer. Part reads the first message, not the bytes of its successor. *)
From Stdlib Require Import List Arith.
From FvHttp Require Import Bytes Spec Response HFOctets HFGiven HFSend HFFlow
  HFClientConn HFServerConn HFConn HFExpectConn HFRoles HFInterleave.
Import ListNotations.

Inductive direction := RequestFlow | ResponseFlow (method : bytes).
Record span := Span { way : direction; incoming_at : nat; outgoing_at : nat }.

Definition available w x d :=
  match w with
  | RequestFlow => exists h, ReqPart x h d
  | ResponseFlow m => exists h, RspPart m x h d
  end.

(** A content-preserving relay may buffer any amount. Quantifying over
    *every* exposable prefix prevents just choosing the empty prefix.
    No equality of wire offsets, field lists or chunk boundaries. *)
Definition copied w x y := forall d, available w y d -> available w x d.

Definition input f a b :=
  skipn (incoming_at f) (match way f with
    | RequestFlow => s_all (writer a)
    | ResponseFlow _ => c_all (reader b)
    end).
Definition output f a b :=
  skipn (outgoing_at f) (match way f with
    | RequestFlow => c_out (reader b)
    | ResponseFlow _ => s_out (writer a)
    end).

Lemma available_more w x y d : Begins x y -> available w x d -> available w y d.
Proof.
  intros [z ->]. destruct w; intros [h H]; exists h.
  - exact (req_part_more _ _ _ z H).
  - exact (rsp_part_more _ _ _ _ z H).
Qed.

Lemma available_less w x d e : available w x (d ++ e) -> available w x d.
Proof.
  destruct w; intros [h H]; exists h.
  - exact (req_part_less _ _ _ _ H).
  - exact (rsp_part_less _ _ _ _ _ H).
Qed.

Lemma available_nil w d : ~ available w [] d.
Proof.
  destruct w.
  - intros ([[[m t] v] fs] & x & f & H & _).
    destruct (head_cut _ _ _ _ _ H) as (u & E & N & _).
    apply N. exact (proj1 (app_eq_nil _ _ (eq_sym E))).
  - intros ([[[v st] rs] fs] & x & H & _).
    destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & E & N & _).
    apply N. exact (proj1 (app_eq_nil _ _ (eq_sym E))).
Qed.

(** At a sender boundary the universal test is equivalent to checking
    just the content actually emitted. Between boundaries it also
    covers partial chunks, by Gives and Decodes. *)
Theorem request_cut h y d x : ReqSent h y d ->
  (copied RequestFlow x y <-> available RequestFlow x d).
Proof.
  intros S. split.
  - intros C. apply C. exists h. exact (req_sent_gives _ _ _ S).
  - intros A e [g P].
    destruct (flow_request_bound _ _ _ _ [] _ _ S (eq_sym (app_nil_r _)) P) as [z E].
    rewrite E in A. exact (available_less _ _ _ _ A).
Qed.

Theorem response_cut m h y d x : RspSent m h y d ->
  (copied (ResponseFlow m) x y <-> available (ResponseFlow m) x d).
Proof.
  intros S. split.
  - intros C. apply C. exists h. exact (rsp_sent_gives _ _ _ _ S).
  - intros A e [g P].
    destruct (flow_bound _ _ _ _ _ [] _ _ S (eq_sym (app_nil_r _)) P) as [z E].
    rewrite E in A. exact (available_less _ _ _ _ A).
Qed.

Theorem request_completion x y z q rest cl d :
  copied RequestFlow x y -> available RequestFlow y d ->
  Req lenient_req (x ++ z) q rest cl -> Starts d (req_body q).
Proof.
  intros C A R. destruct (C _ A) as [[[[m t] v] fs] P].
  destruct (req_part_final _ _ _ _ _ _ _ _ _ _ P R) as (_ & _ & _ & _ & B). exact B.
Qed.

Theorem response_completion eof m x y z r rest cl d :
  copied (ResponseFlow m) x y -> available (ResponseFlow m) y d ->
  Resp rlenient eof m (x ++ z) r rest cl -> Starts d (rsp_body r).
Proof.
  intros C A R. destruct (C _ A) as [[[[v st] rs] fs] P].
  destruct (rsp_part_final _ _ _ _ _ _ _ _ _ _ _ _ P R) as (_ & _ & _ & _ & B). exact B.
Qed.

Lemma drop_grows n x y : Begins x y -> Begins (skipn n x) (skipn n y).
Proof. intros [z ->]. rewrite skipn_app. eexists. reflexivity. Qed.

Lemma move_grows l a b : move l a b ->
  Begins (s_all (writer a)) (s_all (writer b)) /\
  Begins (c_all (reader a)) (c_all (reader b)).
Proof.
  destruct 1 as [k k' s ss J|k s s' ss J S]; cbn.
  - split; [exists []; symmetry; apply app_nil_r|].
    inversion J; subst; [eapply kstep_out; eassumption|exists []; symmetry; apply app_nil_r].
  - split; [exact (proj2 (sstep_out _ _ _ S))|exists []; symmetry; apply app_nil_r].
Qed.

(** The application supplies a causal contract for transformations.
    Persisting a contract across additional input requires monotonicity.
    This is not a restriction on the choice of a transformation. *)
Definition contract := span -> bytes -> bytes -> Prop.
Definition identity_flow : contract := fun f => copied (way f).
Definition stable (C : contract) := forall f x x' y, Begins x x' -> C f x y -> C f x' y.
Lemma identity_stable : stable identity_flow.
Proof. intros f x x' y B C d A. exact (available_more _ _ _ _ B (C d A)). Qed.

Section Trace.
Variable p : link.
Variable spans : list span.
Variable C : contract.
Variable admit_state : point -> point -> Prop.

Definition on_write a b a' b' := forall f, In f spans ->
  output f a' b' <> output f a b -> C f (input f a' b') (output f a' b').

(** The state predicate is separate from the byte rule. In particular
    aligned requires a complete read, so it is only for buffered replies.
    No endpoint can receive and relay on another connection in one step. *)
Inductive stream : point -> point -> Prop :=
| begin_stream : roles p -> admit_state start start -> stream start start
| down_step a b a' : stream a b -> move (down p) a a' ->
    admit_state a' b -> on_write a b a' b -> stream a' b
| up_step a b b' : stream a b -> move (up p) b b' ->
    admit_state a b' -> on_write a b a b' -> stream a b'.

Theorem both_paths a b : stream a b -> valid (down p) a /\ valid (up p) b.
Proof.
  induction 1 as [|a b a' _ [D U] M|a b b' _ [D U] M].
  - split; apply EJ_one.
  - exact (conj (extend _ _ _ M D) U).
  - exact (conj D (extend _ _ _ M U)).
Qed.

Theorem kept a b : stable C -> (forall f, C f [] []) -> stream a b ->
  forall f, In f spans -> C f (input f a b) (output f a b).
Proof.
  intros St Z R f I. induction R as [|a b a' _ IH M A W|a b b' _ IH M A W].
  - unfold input, output. destruct (way f); rewrite !skipn_nil; apply Z.
  - destruct (list_eq_dec Byte.byte_eq_dec (output f a' b) (output f a b)) as [E|N].
    + rewrite E. eapply St; [|exact IH]. unfold input. apply drop_grows.
      destruct (way f); [exact (proj1 (move_grows _ _ _ M))|exists []; symmetry; apply app_nil_r].
    + exact (W _ I N).
  - destruct (list_eq_dec Byte.byte_eq_dec (output f a b') (output f a b)) as [E|N].
    + rewrite E. eapply St; [|exact IH]. unfold input. apply drop_grows.
      destruct (way f); [exists []; symmetry; apply app_nil_r|exact (proj2 (move_grows _ _ _ M))].
    + exact (W _ I N).
Qed.
End Trace.

Theorem streamed p spans A a b f : stream p spans identity_flow A a b ->
  In f spans -> copied (way f) (input f a b) (output f a b).
Proof. intros R I. exact (kept _ _ _ _ _ _ identity_stable (fun _ _ H => H) R _ I). Qed.

Theorem buffered p spans C a b : stream p spans C (aligned p) a b -> run p a b.
Proof.
  induction 1; [apply initial|eapply downstream|eapply upstream]; eassumption.
Qed.

(** A prospective response is a witness, not an observation of future
    bytes. The head must already be available on the current request.
    After K_interim/K_final, only the actual read may discharge that slot.
    The independent byte rule must still be checked at the write boundary. *)
Definition pending p a b i j n r :=
  route p j = i /\ c_owner (reader b) = j /\ length (c_got (reader b)) = n /\
  exists q q' tail u,
    observed a i q /\ nth_error (c_sent (reader b)) j = Some q' /\
    c_wait (reader b) = q' :: tail /\
    RspPart (req_method q') (c_in (reader b))
      (snd (rsp_version u), rsp_status u, rsp_reason u, rsp_fields u) [] /\
    forward p AtClient AtServer MResp (q,q') (u,r).

Definition live_reply p a b i h r :=
  reply p a b i h r \/
  exists j n, origin p i h = Relayed j n /\ pending p a b i j n r.

Record live p a b : Prop := {
  live_requests : forall j q', nth_error (c_sent (reader b)) j = Some q' -> linked p a j q';
  live_replies : forall i g h r, nth_error (vgroups (writer a)) i = Some g ->
    nth_error g h = Some r -> live_reply p a b i h r
}.

Lemma buffered_live p a b : aligned p a b -> live p a b.
Proof.
  intros [Q R]. constructor; [exact Q|]. intros i g h r G H. left. exact (R i g h r G H).
Qed.

Theorem actual_read p a b i h r j n e :
  live_reply p a b i h r -> origin p i h = Relayed j n ->
  nth_error (c_got (reader b)) n = Some e -> reply p a b i h r.
Proof.
  intros [A|(k & l & O & _ & _ & L & _)] E N; [exact A|].
  rewrite E in O. injection O as <- <-. rewrite <- L in N. rewrite (proj2 (nth_error_None _ _) (Nat.le_refl _)) in N.
  discriminate.
Qed.

Theorem stream_state p spans C A a b : stream p spans C A a b -> A a b.
Proof. destruct 1; assumption. Qed.

(** Once every referenced slot exists, all message duties are checked
    against actual reads. This conclusion concerns the current state;
    earlier states can still have been genuinely streaming. *)
Theorem resolved p spans C a b :
  stream p spans C (live p) a b ->
  (forall i g h r j n, nth_error (vgroups (writer a)) i = Some g ->
    nth_error g h = Some r -> origin p i h = Relayed j n ->
    n < length (c_got (reader b))) ->
  aligned p a b.
Proof.
  intros R Full. destruct (stream_state _ _ _ _ _ _ R) as [Q A].
  constructor; [exact Q|]. intros i g h r G H.
  destruct (A _ _ _ _ G H) as [D|(j & n & E & _ & _ & L & _)]; [exact D|].
  specialize (Full _ _ _ _ _ _ G H E). rewrite L in Full.
  exfalso. exact (Nat.lt_irrefl _ Full).
Qed.
