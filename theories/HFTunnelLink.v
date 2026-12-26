(** HF-R7. Blind forwarding after two HTTP/1.1 handshakes.
    The protocol of either hop is independent. Only the blind relay
    case is covered here, not application-level translation. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFDuplex HFSeq HFServerRead
  HFServerConn HFClientConn HFConn HFExpectConn HFSwitch HFCut HFRoles
  HFInterleave HFRelayFlow HFPositions.
Import ListNotations.

Definition lift a := mkGst (reader a) (writer a) [] [] false.
Definition path l p g := GRun p (cli l) (srv l) gfresh g.
Definition on_http l p a := path l p (lift a).

Theorem hop_paths p pos C a b : chain p pos C a b ->
  on_http (down p) loose a /\ on_http (up p) loose b.
Proof.
  intros H. destruct (chain_paths _ _ _ _ _ H) as [D U].
  split; apply jrun_grun; [exact (ejpath_jrun _ _ _ _ _ _ D)|exact (ejpath_jrun _ _ _ _ _ _ U)].
Qed.

(** An anchor in the HTTP run, before any post-switch writes. An
    application contract selects the protocols that can be joined.
    The response on the downstream hop is the one attributed to the
    switching read upstream, not just any two successful switches. *)
Definition pair_at p a b :=
  exists i j h n g r u,
    S i = length (s_log (writer a)) /\ S j = c_owner (reader b) /\
    nth_error (s_said (writer a)) i = Some g /\
    nth_error g h = Some r /\ S h = length g /\
    origin p i h = Relayed j n /\ route p j = i /\
    nth_error (c_got (reader b)) n = Some (j,u) /\ S n = length (c_got (reader b)).

Definition joined p pos C (compatible : point -> point -> Prop) a b :=
  chain p pos C a b /\ pair_at p a b /\ compatible a b /\
  s_write (writer a) = WSwitched /\ s_left (writer a) = [] /\
  c_mode (reader b) = MSwitched /\ c_left (reader b) = [].

(** The linkage is checked after each transition. Reads may have
    arrived in the same packet as the final HTTP message. They are
    accounted for as tunnel input, never implicitly discarded. *)
Record tied (d u : gst) (t : tun) : Prop := {
  down_in : t_din t = s_in (g_s d);
  up_in : t_uin t = c_in (g_k u);
  up_out : t_uout t = g_cu u;
  down_out : t_dout t = g_su d;
  down_end : t_dend t = s_end (g_s d);
  up_end : t_uend t = c_end (g_k u)
}.

Section Relay.
Variable dl ul : line.
Variable dp up_p : proto.

Definition hop l p g g' := g' = g \/ GStep p (cli l) (srv l) g g'.
Definition tick t t' := t' = t \/ TStep t t'.

Inductive bridge : gst -> gst -> tun -> Prop :=
| attach d u t : path dl dp d -> path ul up_p u ->
    s_write (g_s d) = WSwitched -> s_left (g_s d) = [] ->
    c_mode (g_k u) = MSwitched -> c_left (g_k u) = [] ->
    g_su d = [] -> g_cu u = [] -> TRun tfresh t -> tied d u t -> bridge d u t
| pass d u t d' u' t' : bridge d u t ->
    hop dl dp d d' -> hop ul up_p u u' -> tick t t' ->
    tied d' u' t' -> bridge d' u' t'.

Lemma hop_path l p g g' : path l p g -> hop l p g g' -> path l p g'.
Proof. intros R [->|S]; [exact R|exact (GR_step _ _ _ _ _ _ R S)]. Qed.

Theorem bridge_runs d u t : bridge d u t ->
  path dl dp d /\ path ul up_p u /\ TRun tfresh t /\ tied d u t.
Proof.
  induction 1 as [|d u t d' u' t' _ (D & U & T & _) A B F X]; [auto|].
  split; [exact (hop_path _ _ _ _ D A)|]. split; [exact (hop_path _ _ _ _ U B)|].
  split; [destruct F as [->|S]; [exact T|exact (TR_step _ _ _ T S)]|exact X].
Qed.

Theorem byte_sources d u t : bridge d u t ->
  Begins (g_cu u) (s_in (g_s d)) /\ Begins (g_su d) (c_in (g_k u)).
Proof.
  intros B. destruct (bridge_runs _ _ _ B) as (_ & _ & R & X).
  destruct X as [D U Y Z _ _]. rewrite <- D,<- U,<- Y,<- Z. exact (tunnel_blind _ R).
Qed.

Theorem through d u t : bridge d u t ->
  (forall a, In a (s_log (g_s d)) -> exists q, a = Took q) ->
  length (s_log (g_s d)) = length (c_sent (g_k d)) ->
  SwitchedOn (g_s u) -> s_left (g_s u) = [] ->
  (forall a, In a (s_log (g_s u)) -> exists q, a = Took q) ->
  length (s_log (g_s u)) <= length (c_sent (g_k u)) ->
  retained (cli ul) (g_k u) -> c_mode (g_k u) = MSwitched ->
  Begins (g_cu u) (g_cu d) /\ Begins (g_su d) (g_su u).
Proof.
  intros B DA DL S L UA UL K M.
  destruct (bridge_runs _ _ _ B) as (D & U & _).
  destruct (byte_sources _ _ _ B) as [A F].
  destruct (up_cut _ _ _ _ D DA DL) as [z Z].
  destruct (client_boundary _ _ _ _ U S L UA UL K M) as (_ & V & _).
  split; [eapply begins_trans; [exact A|exists z; symmetry; exact Z]|exact (begins_trans _ _ _ F V)].
Qed.

Theorem shut_bytes d u t d' u' t' :
  bridge d u t -> t_shut t = true -> TRun t t' -> tied d' u' t' ->
  g_cu u' = g_cu u /\ g_su d' = g_su d /\
  s_in (g_s d') = s_in (g_s d) /\ c_in (g_k u') = c_in (g_k u).
Proof.
  intros B S R X. destruct (bridge_runs _ _ _ B) as (_ & _ & _ & Y).
  destruct (tunnel_closed _ _ R S) as (_ & E & F & G & H).
  destruct X. destruct Y. repeat split; congruence.
Qed.
End Relay.

Definition initial_tunnel a b :=
  mkTun (s_in (writer a)) [] (c_in (reader b)) [] EOpen EOpen false false false false.

Theorem start_bridge p pos C compatible a b :
  joined p pos C compatible a b ->
  s_end (writer a) = EOpen -> c_end (reader b) = EOpen ->
  bridge (down p) (up p) loose loose (lift a) (lift b) (initial_tunnel a b).
Proof.
  intros (H & _ & _ & W & L & M & K) D U.
  destruct (hop_paths _ _ _ _ _ H) as [P Q].
  apply attach; try assumption; try reflexivity.
  - unfold initial_tunnel.
    set (t := mkTun (s_in (writer a)) [] [] [] EOpen EOpen false false false false).
    eapply TR_step with (t1 := t).
    + eapply TR_step; [apply TR_here|exact (T_down_in tfresh (s_in (writer a)) eq_refl eq_refl)].
    + exact (T_up_in t (c_in (reader b)) eq_refl eq_refl).
  - constructor; cbn; auto.
Qed.
