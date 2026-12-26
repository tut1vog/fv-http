(** RFC 9110 §9.3.6. The next connection is a transport endpoint, not
    another HTTP request. The external connector exposes a successful
    open, input/output prefixes and EOF or failure for that endpoint. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Server HFContext
  HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFExpectConn
  HFInterleave HFSwitch HFTunnelLink HFSwitchPath HFJoinedRelay.
Import ListNotations.

Definition destination a :=
  matches connect_authority a /\ host_of a <> [] /\ port_ok a = true.

Theorem target_check policy a :
  target_ok policy s_CONNECT a = true <-> destination a.
Proof.
  unfold target_ok, destination. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl).
  rewrite !andb_true_iff, matchb_spec, negb_true_iff.
  destruct (host_of a); cbn [is_nil]; intuition discriminate.
Qed.

Theorem no_default a : target_port a = 0 -> ~ destination a.
Proof.
  intros E [_ [_ H]]. unfold port_ok in H. rewrite E in H. discriminate.
Qed.

Theorem bounded a : destination a -> 1 <= target_port a <= 65535.
Proof.
  intros [_ [_ H]]. unfold port_ok in H. rewrite andb_true_iff, !Nat.leb_le in H. exact H.
Qed.

Theorem ignore_lengths p eof st minor fs data :
  200 <= st < 300 -> RBody p eof s_CONNECT st minor fs data [] [] data CTunnel.
Proof.
  intros [A B]. apply RB_tunnel. unfold tunnel.
  rewrite (proj2 (bytes_eqb_eq _ _) eq_refl), (proj2 (Nat.leb_le _ _) A),
    (proj2 (Nat.ltb_lt _ _) B). reflexivity.
Qed.

Inductive restriction :=
| KnownPorts (ports : list nat)
| SafeTargets (permitted : bytes -> Prop).

Definition permitted policy a :=
  match policy with
  | KnownPorts ps => In (target_port a) ps
  | SafeTargets allow => allow a
  end.

(** The operator vouches for the known ports or configured safe set.
    Proxy restrictions have SHOULD strength. Origin support is optional. *)
Definition accepts l policy a (implements exception : Prop) :=
  implements /\ destination a /\
  (k_proxy (srv l) = true -> permitted policy a \/ exception).

Lemma unsupported l policy a exc : ~ accepts l policy a False exc.
Proof. intros [F _]. contradiction. Qed.

Lemma proxy_restricted l policy a supports : k_proxy (srv l) = true ->
  accepts l policy a supports False -> permitted policy a.
Proof. intros P [_ [_ H]]. destruct (H P); auto. contradiction. Qed.

Lemma no_origin_requirement l policy a : k_proxy (srv l) = false ->
  destination a -> accepts l policy a True False.
Proof. intros H D. split; [exact I|]. split; [exact D|congruence]. Qed.

(** [opened] attests a fresh connected handle with the specified target
    between the completed downstream request and the 2xx decision.
    [allows] is a prefix-closed transport trace contract on that handle. *)
Section Direct.
Context {handle : Type}.
Variable opened : point -> bytes -> handle -> Prop.
Variable allows : handle -> bytes -> bytes -> ending -> bool -> Prop.
Variables (l : line) (z : plan) (who : handle).
Variables (policy : restriction) (supports excuse : Prop).

Definition success :=
  ready l z /\ req_method (request_of z) = s_CONNECT /\
  accepts l policy (req_target (request_of z)) supports excuse /\
  200 <= rsp_status (response_of z) < 300 /\
  opened (a4 z) (req_target (request_of z)) who.

Definition connected g t :=
  t_din t = s_in (g_s g) /\ t_dout t = g_su g /\
  t_dend t = s_end (g_s g) /\
  allows who (t_uout t) (t_uin t) (t_uend t) (t_shut t).

Inductive direct : gst -> tun -> Prop :=
| established : success -> connected (lift (a8 z)) tfresh ->
    direct (lift (a8 z)) tfresh
| progress g t g' t' : direct g t ->
    hop l loose g g' -> tick t t' -> connected g' t' -> direct g' t'.

Theorem handshaken : success ->
  valid l (a4 z) /\ s_out (writer (a4 z)) = [] /\
  move l (a4 z) (a5 z) /\ valid l (a8 z).
Proof.
  intros [R _]. assert (P : valid l (a4 z)).
  { eapply extend; [exact (m4 _ _ R)|]. eapply extend; [apply m3|].
    eapply extend; [apply m2|]. eapply extend; [exact (m1 _ _ R)|].
    apply EJ_one. }
  split; [exact P|]. split; [reflexivity|]. split; [exact (m5 _ _ R)|].
  eapply extend; [exact (m8 _ _ R)|]. eapply extend; [apply m7|].
  eapply extend; [apply m6|]. exact (extend _ _ _ (m5 _ _ R) P).
Qed.

Theorem endpoints g t : direct g t ->
  success /\ path l loose g /\ TRun tfresh t /\ connected g t.
Proof.
  induction 1 as [S C|g t g' t' _ [S [P [T _]]] H X C].
  - split; [exact S|]. split.
    + destruct (handshaken S) as (_ & _ & _ & V). apply jrun_grun.
      exact (ejpath_jrun _ _ _ _ _ _ V).
    + split; [constructor|exact C].
  - split; [exact S|]. split; [exact (hop_path _ _ _ _ P H)|].
    split; [destruct X as [->|X]; [exact T|exact (TR_step _ _ _ T X)]|exact C].
Qed.

Theorem blind g t : direct g t ->
  Begins (t_uout t) (s_in (g_s g)) /\ Begins (g_su g) (t_uin t).
Proof.
  intros D. destruct (endpoints _ _ D) as (_ & _ & R & E & F & _).
  rewrite <- E, <- F. exact (tunnel_blind _ R).
Qed.

Theorem flushed g t t' : direct g t -> TStep t t' ->
  t_shut t = false -> t_shut t' = true -> t_uend t' <> EOpen ->
  t_uin t' = t_dout t' \/ t_dfail t' = true.
Proof.
  intros D S F X U. destruct (tunnel_flushed _ _ S F X) as [[_ [_ Y]]|[_ Y]]; [|contradiction].
  destruct (Y U) as [R|R]; [|auto].
  destruct (endpoints _ _ D) as (_ & _ & T & _).
  pose proof (rest_down_eq _ (proj2 (tunnel_blind _ (TR_step _ _ _ T S)))) as E.
  rewrite R, app_nil_r in E. auto.
Qed.
End Direct.
