(** * SD-II-T-I, F202: two HTTP/3 transactions on one connection, from HF's audit

    [HFH3Audit.endpoint] is one receiving endpoint of one connection: its
    QPACK decoder journal, shared across the HTTP streams of the
    connection.  Here the server's journal receives the request field
    sections of streams 0 and 4, the client's journal receives the
    response field sections of streams 4 and 0 (stream 4 first), each a
    real [HFH3Audit.trace] from the initial decoder: the sections are
    the QPACK wire bytes of the requests and responses (static table
    only), parsed and decoded by HF.  [rows] is a
    [HFH3Audit.completed_set] on these two endpoints: two transactions,
    two stream identities, one connection's logs, each response
    completed independently.

    What HF guarantees and what HCC-X0 judges are kept apart.
    [HFH3Audit.paired] includes [HFH3Lifecycle.exchange], which fixes the
    response stream to the request stream ([HFH3Audit.same_carrier]); so
    on these logs the attribution is correct by HF's construction.  The
    observation keeps the two sides' own records: the requests the
    server's journal decoded and the responses the client's journal
    decoded, each keyed by its stream; the written sides are the rows.
    HCC-X0's verdict ([XRun.h3_joint]) compares them; it is not derived
    from [paired]. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackDecode
  HFQpackWire HFQpackBridge HFH3ControlSettings HFH3Control HFH3Transport HFH3Fields HFH3Frames
  HFH3Lifecycle HFH3Audit HFH3Examples.
From FvHttp Require XStream XH3.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** QPACK wire form (RFC 9204 §4.5): prefix 0, 0; [:method GET] static
    17, [:scheme https] static 23, [:authority a] and [:path //] literal
    with static name 0 and 1; [:status 200] static 25,
    [content-length 2] literal with static name 4. *)
Definition qwire : bytes := [x00; x00; xd1; xd7; x50; x01] ++ B "a" ++ [x51; x02] ++ B "//".
Definition awire : bytes := [x00; x00; xd9; x54; x01] ++ B "2".

Definition qsec (id : nat) : section := SectionData id 0 0 [Indexed (Static 17); Indexed (Static 23); Named false (Static 0) (B "a"); Named false (Static 1) (B "//")].
Definition asec (id : nat) : section := SectionData id 0 0 [Indexed (Static 25); Named false (Static 4) (B "2")].

Example wire_ok id : parse_section unlimited (start 0) id qwire = Some (qsec id) /\ parse_section unlimited (start 0) id awire = Some (asec id) /\
  decode_section (start 0) false (qsec id) = Decoded query /\ decode_section (start 0) false (asec id) = Decoded answer.
Proof. repeat split; reflexivity. Qed.

(** ** The two journals *)
Definition d0 : decoder := from_local default_value.
Definition dq (s : section) : decoder := HFQpackDecode.Decoder (start 0) 0 [s] 0.

Definition sjournal : log :=
  [(Block 0 None qwire, Begin (qsec 0)); (Local, Deliver (qsec 0) query None);
   (Block 4 None qwire, Begin (qsec 4)); (Local, Deliver (qsec 4) query None)].
Definition cjournal : log :=
  [(Block 4 None awire, Begin (asec 4)); (Local, Deliver (asec 4) answer None);
   (Block 0 None awire, Begin (asec 0)); (Local, Deliver (asec 0) answer None)].

Lemma carrier_bidi who id : in_range id -> id mod 4 = 0 -> carrier who [] id.
Proof. intros R M. left. split; [exact R|exact M]. Qed.

Lemma one_section who id w s fs tail final : in_range id -> id mod 4 = 0 ->
  parse_section unlimited (start 0) id w = Some s -> stream s = id -> ric s = 0 -> decode_section (start 0) false s = Decoded fs ->
  trace unlimited who [] d0 tail final ->
  trace unlimited who [] d0 ((Block id None w, Begin s) :: (Local, Deliver s fs None) :: tail) final.
Proof.
  intros Rg M P St R D T.
  assert (E : enqueue d0 s = Some (dq s)).
  { unfold enqueue, d0, dq. cbn. unfold blocked_count. cbn. rewrite R. reflexivity. }
  apply (more _ _ _ _ _ _ (dq s)).
  { split; [apply begin_section; exact E|]. split; [exact (carrier_bidi who id Rg M)|split; [intros pid X; discriminate X|]].
    split; [exact P|apply begin_section; exact E]. }
  { intros i f X; discriminate X. }
  apply (more _ _ _ _ _ _ d0).
  { split; [|exact I]. replace None with (acknowledge s) by (unfold acknowledge; rewrite R; reflexivity).
    replace d0 with (HFQpackDecode.Decoder (resident_table (dq s)) (Nat.max (reported (dq s)) (ric s)) [] (allowance (dq s))) by (rewrite R; reflexivity).
    apply (deliver _ s [] fs false); [cbn; rewrite St, Nat.eqb_refl; reflexivity|exact D]. }
  { intros i f X; discriminate X. }
  exact T.
Qed.

Lemma r0 : in_range 0. Proof. unfold in_range. cbn. lia. Qed.
Lemma r4 : in_range 4. Proof. unfold in_range. cbn. lia. Qed.

Lemma strace : trace unlimited AtServer [] d0 sjournal d0.
Proof.
  apply one_section; [exact r0|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|].
  apply one_section; [exact r4|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|]. constructor.
Qed.

Lemma ctrace : trace unlimited AtClient [] d0 cjournal d0.
Proof.
  apply one_section; [exact r4|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|].
  apply one_section; [exact r0|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|]. constructor.
Qed.

Definition server : endpoint AtServer := Endpoint AtServer unlimited [] default_value sjournal d0 (conj (streams_nil _) strace).
Definition client : endpoint AtClient := Endpoint AtClient unlimited [] default_value cjournal d0 (conj (streams_nil _) ctrace).

(** ** Two transactions on the connection *)
Definition rows : list transaction :=
  [Transaction 0 0 qstream XH3.rs0 get; Transaction 4 4 qstream XH3.rs4 get].

Definition nocheck : nat -> list field -> Prop := fun _ _ => False.

Ltac completed_by s fs :=
  split; [intros s' []|split; [intros f I; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I|]];
  exists [Item None s fs None]; split; [split; reflexivity|];
  repeat first [apply header_frame; [reflexivity|] | apply data_frame | apply end_message].

Theorem two_rows : completed_set server client unextended no_hop no_extra nocheck rows.
Proof.
  split; [repeat constructor; cbn; intuition discriminate|].
  apply Forall_cons; [|apply Forall_cons; [|constructor]].
  - split; [exact r0|split; [exact XH3.stream0|split]].
    + cbn [journal last_state server request_id request_events]. completed_by (qsec 0) query.
    + cbn [journal last_state client response_id response_events]. completed_by (asec 0) answer.
  - split; [exact r4|split; [exact XH3.stream4|split]].
    + cbn [journal last_state server request_id request_events]. completed_by (qsec 4) query.
    + cbn [journal last_state client response_id response_events]. completed_by (asec 4) answer.
Qed.

(** The observation: per stream, the request the server's journal
    completed and the response the client's journal completed; the
    written sides are the rows.  It is the observation of [XH3.xh3] with
    the two streams finishing in the order of the client's journal. *)
Definition obs : @XStream.xobs XH3.sev :=
  XStream.XObs (map (fun r => (request_id r, request_events r)) rows) (map (fun r => (request_id r, request_events r)) rows)
    [(4, XH3.rs4); (0, XH3.rs0)] [(4, XH3.rs4); (0, XH3.rs0)] [].

Theorem obs_rows : obs = XH3.xh3 [(4, XH3.rs4); (0, XH3.rs0)] /\
  (forall k v, In (k, v) (XStream.rq obs) -> completed k (journal server) (last_state server) nocheck v) /\
  (forall k v, In (k, v) (XStream.rr obs) -> completed k (journal client) (last_state client) nocheck v).
Proof.
  split; [reflexivity|]. destruct two_rows as (_ & F). inversion F as [|x l P0 F']; subst. inversion F' as [|y l' P4 _]; subst.
  destruct P0 as (_ & _ & S0 & C0), P4 as (_ & _ & S4 & C4).
  split; intros k v I; cbn in I; repeat (destruct I as [E|I]; [injection E as <- <-; assumption|]); destruct I.
Qed.
