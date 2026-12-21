(** * PC21–PC28, PC30: HAProxy 3.5.0 as a back-end component

    [PCNginxComp.nginx_any_backend] takes any back end that simulates the
    back-end profile [PCComp.BStep mr2].  [PCNginxComp.nginx_hap_backend]
    only put HAProxy's reader [HapFull.hap_full_mr] into the profile
    itself.  This file gives HAProxy a connection-level model of its own,
    [HBStep], and proves that it conforms to [BStep hap_full_mr].

    PC21, what exists (see docs/pc.md): [HapReq.hap_req] is HAProxy's
    request reader on a byte string (request line, header loop, the
    checks after the header section, Content-Length or chunked body),
    and [HapFull.hap_full_mr] wraps it as a reader of whole requests; the
    VST proofs under implementations/haproxy cover the chunk-size line,
    [hex2i], chunk extensions, Content-Length and the run of
    [h1_headers_to_hdr_list]; [HapTrace] proves that [hap_full_mr] is
    [faithful_tr] and [accept_stable] on the bytes nginx writes.  None
    of these has a connection: no socket, no buffer, no keep-alive loop,
    no close.

    PC22 [hst]: the request side of one HAProxy front connection
    (mux_h1 on a raw socket):
    - [h_ws]: what the peer has written into the TCP stream, write by
      write (a ghost of the stream's history; the bytes are
      [hwire x]);
    - [h_net]: how much of the stream the kernel holds for the socket;
    - [h_rcvd]: how much [raw_sock_to_buf] has copied into the input
      buffer, and [h_buf] the input buffer itself ([b_data] bytes from
      [b_head]); a parsed request is removed from it ([b_del]);
    - [h_reqs]: the requests handed to a stream, in order;
    - [h_closed]: the connection is closed for reading (after a request
      with close semantics, an error, a shutdown);
    - [h_gave]: HAProxy gave up waiting with an incomplete request in a
      full buffer.

    PC23 [HBStep]: the peer writes ([HRecv]); the kernel queues bytes
    ([HKernel], not observed); [rcv_buf] copies queued bytes into the
    buffer while the connection is open ([HRcv]); the demux parses the
    buffer: a request is accepted and deleted from the buffer, the
    connection kept or closed as the request says ([HAcc]), or the
    request is invalid and HAProxy answers 400 and closes ([HRej]), or
    the buffer is full with an incomplete request and HAProxy closes
    ([HGive], with [hfull] the size condition, a parameter); any close
    ([HClose]).  The parse decision is [hap_req], which is what the
    existing model and its VST pieces are about; the connection
    structure around it (byte stream, kernel queue, buffer with
    deletion, guard on closed, giving up on a full buffer) is not in
    the profile.  HAProxy forwards a body while it streams; [HAcc]
    commits at the end of the message, which is where the profile
    observes a request.

    PC24 [HBStep]'s label is the observation ([PCComp.bev]): [HRecv w]
    is [BRecv w] (the port), [HRcv d] is [BDlv d], a parse is [BRead]
    with the committed list and the close flag, [HClose] is [BClose].
    Hidden: the kernel queue only ([hap_keeps]).

    PC25 [RelH], [hap_init]: the abstraction to hop 2: the stream is the
    profile's wire, [h_rcvd] its delivery count, the buffer its [avail].
    PC26 [rel_recv], [rel_kernel], [rel_rcv]; PC27 [rel_acc], [rel_rej],
    [rel_close]: each step keeps it.  [hap_giveup_unmatched]: giving up
    has no profile counterpart (the profile waits), so it is excluded by
    the domain, not hidden.

    PC28 [hap_backend_obs_sim], [hap_backend_conforms]: on the runs in
    [DomH] (every write received is [qw_ok], HAProxy never gave up),
    HAProxy's connection model conforms to [BStep hap_full_mr].  The
    first half of [DomH] is the profile's own precondition on writes; in
    the composition with nginx it is discharged
    ([PCNginxHap.hap_writes_ok]).  The second half is a real
    restriction: requests must fit in HAProxy's buffer.

    PC30 [hap_backend_inv]: [HapTrace.hap_trace_safe] transfers: on every
    such run, HAProxy's requests are an [R_hap] prefix of the writes it
    received.  [hap_witness]: a reachable run in [DomH] that receives two
    requests and commits both, the second with close (non-vacuity;
    PCCore.conforms_stop shows a system that stops conforms to anything).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompSpec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp InstH1 RelayClose ChainTrace ChainRun
  INVCore INVEvent PCCore PCChain PCComp HapReq HapFull HapTrace.
Import ListNotations.

Lemma firstn_add {A} a b (l : list A) : firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  revert l. induction a as [|a IH]; intros l; [reflexivity|]. destruct l as [|x l]; [cbn; rewrite firstn_nil; reflexivity|].
  cbn. f_equal. apply IH.
Qed.

Definition hreq_of (m u v : bytes) (fs : list field) (b : bytes) (tr : list field) : request :=
  mkRequest m u (version_of v) fs b tr.

(** ** PC22 *)
Record hst := HS {
  h_ws : list qwrite;
  h_net : nat;
  h_rcvd : nat;
  h_buf : bytes;
  h_reqs : list request;
  h_closed : bool;
  h_gave : bool }.

Definition hinit : hst := HS [] 0 0 [] [] false false.
Definition HInitP (x : hst) : Prop := x = hinit.
Definition hwire (x : hst) : bytes := flat_map qw_bytes_sp (h_ws x).

Section Hap.
  (** HAProxy gives up on this buffer: an incomplete request that fills
      it ([tune.bufsize] less [tune.maxrewrite]). *)
  Variable hfull : bytes -> bool.

  (** ** PC23, PC24 *)
  Inductive HBStep : hst -> option bev -> hst -> Prop :=
  | HRecv x w :
      HBStep x (Some (BRecv w)) (HS (h_ws x ++ [w]) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) (h_gave x))
  | HKernel x d : h_net x <= d -> d <= length (hwire x) ->
      HBStep x None (HS (h_ws x) d (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) (h_gave x))
  | HRcv x d : h_closed x = false -> h_rcvd x <= d -> d <= h_net x ->
      HBStep x (Some (BDlv d))
        (HS (h_ws x) (h_net x) d (h_buf x ++ firstn (d - h_rcvd x) (skipn (h_rcvd x) (hwire x))) (h_reqs x) (h_closed x) (h_gave x))
  | HAcc x m u v fs b tr r c : h_closed x = false -> hap_req (h_buf x) = RAccept m u v fs b tr r c ->
      HBStep x (Some (BRead (h_reqs x ++ [hreq_of m u v fs b tr]) c))
        (HS (h_ws x) (h_net x) (h_rcvd x) (skipn (length (h_buf x) - length r) (h_buf x))
            (h_reqs x ++ [hreq_of m u v fs b tr]) c (h_gave x))
  | HRej x : h_closed x = false -> hap_req (h_buf x) = RErr ->
      HBStep x (Some (BRead (h_reqs x) true)) (HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true (h_gave x))
  | HGive x : h_closed x = false -> hap_req (h_buf x) = RMore -> hfull (h_buf x) = true ->
      HBStep x (Some (BRead (h_reqs x) true)) (HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true true)
  | HClose x :
      HBStep x (Some BClose) (HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true (h_gave x)).

  Theorem hap_keeps : Keeps (option bev) bev (fun l => l) (fun l => l <> None).
  Proof. intros l H. exact H. Qed.

  Theorem hap_hidden x x' : HBStep x None x' -> h_ws x' = h_ws x /\ h_rcvd x' = h_rcvd x /\ h_buf x' = h_buf x /\
    h_reqs x' = h_reqs x /\ h_closed x' = h_closed x.
  Proof. intros H. inversion H; subst. cbn. repeat split. Qed.

  (** ** PC25: the abstraction *)
  Abbreviation Step2 := (CompTrace.Step byte qwrite request qw_bytes_sp qw_ok hap_full_mr).
  Abbreviation BStepH := (BStep hap_full_mr).

  Definition RelH (x : hst) (s : st) : Prop :=
    s_fwd _ _ _ s = h_ws x /\ s_tail _ _ _ s = [] /\ s_fclosed _ _ _ s = false /\
    s_dlv _ _ _ s = h_rcvd x /\ s_got _ _ _ s = h_reqs x /\ s_bclosed _ _ _ s = h_closed x /\
    s_pos _ _ _ s <= h_rcvd x /\ h_buf x = avail _ _ _ qw_bytes_sp s /\
    h_rcvd x <= h_net x /\ h_net x <= length (hwire x).

  Lemma wire_rel x s : RelH x s -> wire _ _ _ qw_bytes_sp s = hwire x.
  Proof.
    intros (F & T & _). unfold wire, hwire, carrier. rewrite F, T, app_nil_r. reflexivity.
  Qed.

  Theorem hap_init : RelH hinit (init _ _ _).
  Proof. unfold RelH. cbn. repeat split; lia. Qed.

  Definition mkst (x : hst) (p : nat) : st :=
    St byte qwrite request (h_ws x) [] false (h_rcvd x) (h_reqs x) p (h_closed x).

  Lemma rel_shape x s : RelH x s -> s = mkst x (s_pos _ _ _ s).
  Proof.
    destruct s as [f t fc d g p bc]. intros (F & T & Fc & D & G & B & _). cbn in *. subst. reflexivity.
  Qed.

  (** ** PC26: the peer, the kernel, the copy into the buffer *)
  Theorem rel_recv_step x s w : RelH x s -> qw_ok w ->
    exists s', BStepH s (BRecv w) s' /\
      RelH (HS (h_ws x ++ [w]) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) (h_gave x)) s'.
  Proof.
    intros Hr Pw. pose proof (wire_rel x s Hr) as Ew.
    destruct Hr as (F & T & Fc & D & G & B & Lp & Ab & L1 & L2).
    eexists. split; [apply BSRecv; apply SWrite; [exact Pw|exact Fc]|].
    unfold RelH, hwire in *. cbn [s_fwd s_tail s_fclosed s_dlv s_got s_pos s_bclosed h_ws h_net h_rcvd h_buf h_reqs h_closed].
    rewrite F. repeat split; try assumption; try reflexivity.
    - rewrite Ab. unfold avail, wire, carrier. cbn [s_fwd s_tail s_dlv s_pos]. rewrite F, T, D.
      unfold wire, carrier in Ew. rewrite F, T, app_nil_r in Ew. rewrite !app_nil_r, flat_map_app.
      rewrite skipn_app. rewrite firstn_app.
      assert (Ls : h_rcvd x - s_pos _ _ _ s - length (skipn (s_pos _ _ _ s) (flat_map qw_bytes_sp (h_ws x))) = 0)
        by (rewrite length_skipn; lia).
      rewrite Ls, firstn_O, app_nil_r.
      replace (s_pos _ _ _ s - length (flat_map qw_bytes_sp (h_ws x))) with 0 by lia.
      reflexivity.
    - rewrite flat_map_app, length_app. lia.
  Qed.

  Theorem rel_kernel x s d : RelH x s -> h_net x <= d -> d <= length (hwire x) ->
    RelH (HS (h_ws x) d (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) (h_gave x)) s.
  Proof. intros (F & T & Fc & D & G & B & Lp & Ab & L1 & L2) H1 H2. unfold RelH. cbn. repeat split; try assumption; lia. Qed.

  Theorem rel_rcv x s d : RelH x s -> h_rcvd x <= d -> d <= h_net x ->
    exists s', BStepH s (BDlv d) s' /\
      RelH (HS (h_ws x) (h_net x) d (h_buf x ++ firstn (d - h_rcvd x) (skipn (h_rcvd x) (hwire x)))
               (h_reqs x) (h_closed x) (h_gave x)) s'.
  Proof.
    intros Hr H1 H2. pose proof (wire_rel x s Hr) as Ew.
    destruct Hr as (F & T & Fc & D & G & B & Lp & Ab & L1 & L2).
    eexists. split; [apply BSDlv; apply SDeliver; [rewrite D; exact H1|rewrite Ew; lia]|].
    unfold RelH. cbn [s_fwd s_tail s_fclosed s_dlv s_got s_pos s_bclosed h_ws h_net h_rcvd h_buf h_reqs h_closed].
    repeat split; try assumption; try lia.
    rewrite Ab. unfold avail. cbn [s_dlv s_pos]. rewrite D.
    change (wire byte qwrite request qw_bytes_sp
      (St byte qwrite request (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) d (s_got _ _ _ s) (s_pos _ _ _ s) (s_bclosed _ _ _ s)))
      with (wire byte qwrite request qw_bytes_sp s).
    rewrite Ew.
    replace (d - s_pos _ _ _ s) with ((h_rcvd x - s_pos _ _ _ s) + (d - h_rcvd x)) by lia.
    rewrite firstn_add, skipn_skipn. replace (h_rcvd x - s_pos _ _ _ s + s_pos _ _ _ s) with (h_rcvd x) by lia.
    reflexivity.
  Qed.

  (** ** PC27: parse, consume, commit, close *)
  Theorem rel_acc x s m u v fs b tr r c : RelH x s -> h_closed x = false ->
    hap_req (h_buf x) = RAccept m u v fs b tr r c ->
    exists s', BStepH s (BRead (h_reqs x ++ [hreq_of m u v fs b tr]) c) s' /\
      RelH (HS (h_ws x) (h_net x) (h_rcvd x) (skipn (length (h_buf x) - length r) (h_buf x))
               (h_reqs x ++ [hreq_of m u v fs b tr]) c (h_gave x)) s'.
  Proof.
    intros Hr Cl E. pose proof (wire_rel x s Hr) as Ew. pose proof Hr as (F & T & Fc & D & G & B & Lp & Ab & L1 & L2).
    assert (M : hap_full_mr (avail _ _ _ qw_bytes_sp s) = MAcc (hreq_of m u v fs b tr) r c)
      by (rewrite <- Ab; unfold hap_full_mr; rewrite E; reflexivity).
    assert (Hb : s_bclosed _ _ _ s = false) by (rewrite B; exact Cl).
    pose proof (BSRead hap_full_mr s _ (SReadAcc _ _ _ _ _ _ s _ r c Hb M)) as St.
    cbn [s_got s_bclosed] in St. rewrite G in St.
    eexists. split; [exact St|].
    assert (La : length (avail _ _ _ qw_bytes_sp s) <= s_dlv _ _ _ s - s_pos _ _ _ s)
      by (unfold avail; apply firstn_le_length).
    unfold RelH. cbn [s_fwd s_tail s_fclosed s_dlv s_got s_pos s_bclosed h_ws h_net h_rcvd h_buf h_reqs h_closed].
    repeat split; try assumption; try reflexivity; try lia.
    rewrite Ab. unfold avail. cbn [s_dlv s_pos]. unfold wire. cbn [s_fwd s_tail].
    rewrite skipn_firstn_comm, skipn_skipn. f_equal; [lia|f_equal; lia].
  Qed.

  Theorem rel_rej x s : RelH x s -> h_closed x = false -> hap_req (h_buf x) = RErr ->
    exists s', BStepH s (BRead (h_reqs x) true) s' /\
      RelH (HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true (h_gave x)) s'.
  Proof.
    intros Hr Cl E. pose proof Hr as (F & T & Fc & D & G & B & Lp & Ab & L1 & L2).
    assert (M : hap_full_mr (avail _ _ _ qw_bytes_sp s) = MRej) by (rewrite <- Ab; unfold hap_full_mr; rewrite E; reflexivity).
    assert (Hb : s_bclosed _ _ _ s = false) by (rewrite B; exact Cl).
    pose proof (BSRead hap_full_mr s _ (SReadRej _ _ _ _ _ _ s Hb M)) as St. cbn [s_got s_bclosed] in St. rewrite G in St.
    eexists. split; [exact St|]. unfold RelH in *. cbn. repeat split; assumption.
  Qed.

  Theorem rel_close x s : RelH x s ->
    exists s', BStepH s BClose s' /\ RelH (HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true (h_gave x)) s'.
  Proof.
    intros Hr. pose proof Hr as (F & T & Fc & D & G & B & Lp & Ab & L1 & L2).
    eexists. split; [apply BSClose; apply SBClose|]. unfold RelH in *. cbn. repeat split; assumption.
  Qed.

  (** Giving up: the profile reads [MMore] and waits, it does not close. *)
  Theorem hap_giveup_unmatched x s g s' : RelH x s -> h_closed x = false -> hap_req (h_buf x) = RMore ->
    ~ BStepH s (BRead g true) s'.
  Proof.
    intros Hr Cl E St. pose proof Hr as (F & T & Fc & D & G & B & Lp & Ab & L1 & L2).
    assert (M : hap_full_mr (avail _ _ _ qw_bytes_sp s) = MMore) by (rewrite <- Ab; unfold hap_full_mr; rewrite E; reflexivity).
    inversion St as [| |s0 s1 St2 Eg|]; subst.
    inversion St2; subst; congruence.
  Qed.

  (** ** PC28 *)
  Definition DomH (x : hst) : Prop := Forall qw_ok (h_ws x) /\ h_gave x = false.

  Lemma domh_back x l x' : HBStep x l x' -> DomH x' -> DomH x.
  Proof.
    intros St (Fw & Gv). inversion St; subst; cbn in *; split; try assumption; try discriminate.
    apply Forall_app in Fw. exact (proj1 Fw).
  Qed.

  Theorem hap_backend_obs_sim :
    ObsFwdSim st bev hst (option bev) bev SInit BStepH HInitP (fun x l x' => HBStep x l x' /\ DomH x')
      (@Some bev) (fun l => l) RelH.
  Proof.
    split.
    - intros x Ix. unfold HInitP in Ix. subst x. exists (init _ _ _). split; [reflexivity|exact hap_init].
    - intros x s l x' _ Hr (St & Dx). destruct St as [x w|x d L1 L2|x d Cl L1 L2|x m u v fs b tr r c Cl E|x Cl E|x Cl E Hf|x].
      + destruct Dx as (Fw & _). cbn in Fw. apply Forall_app in Fw as [_ Fw]. inversion Fw as [|? ? Pw _]; subst.
        destruct (rel_recv_step x s w Hr Pw) as (s' & St & Hr'). exists [BRecv w], s'.
        split; [eapply STStep; [exact St|apply STRefl]|split; [exact Hr'|reflexivity]].
      + exists [], s. split; [apply STRefl|split; [exact (rel_kernel x s d Hr L1 L2)|reflexivity]].
      + destruct (rel_rcv x s d Hr L1 L2) as (s' & St & Hr'). exists [BDlv d], s'.
        split; [eapply STStep; [exact St|apply STRefl]|split; [exact Hr'|reflexivity]].
      + destruct (rel_acc x s m u v fs b tr r c Hr Cl E) as (s' & St & Hr'). eexists [_], s'.
        split; [eapply STStep; [exact St|apply STRefl]|split; [exact Hr'|reflexivity]].
      + destruct (rel_rej x s Hr Cl E) as (s' & St & Hr'). eexists [_], s'.
        split; [eapply STStep; [exact St|apply STRefl]|split; [exact Hr'|reflexivity]].
      + destruct Dx as (_ & Gv). discriminate Gv.
      + destruct (rel_close x s Hr) as (s' & St & Hr'). eexists [_], s'.
        split; [eapply STStep; [exact St|apply STRefl]|split; [exact Hr'|reflexivity]].
  Qed.

  Theorem hap_backend_conforms :
    ConformsOn hst (option bev) st bev bev HInitP HBStep (fun l => l) SInit BStepH (@Some bev) (fun _ x => DomH x).
  Proof.
    apply (conforms_on_sim hst (option bev) st bev bev HInitP HBStep (fun l => l) SInit BStepH (@Some bev) DomH RelH).
    - exact domh_back.
    - exact hap_backend_obs_sim.
  Qed.

  (** ** PC30: what transfers *)
  Lemma bstep_reach h s : HReach st bev SInit BStepH h s -> CompTrace.Reach byte qwrite request qw_bytes_sp qw_ok hap_full_mr s.
  Proof.
    induction 1 as [s Is|h s e s' _ IH St]; [unfold SInit in Is; subst; apply CompTrace.RInit|].
    inversion St; subst; eapply CompTrace.RStep; eassumption.
  Qed.

  Theorem hap_backend_inv h x : HReach hst (option bev) HInitP HBStep h x -> DomH x ->
    prefix_by R_hap (h_reqs x) (map qw_full (h_ws x)).
  Proof.
    intros Hx Dx.
    assert (Hx' : HReach hst (option bev) HInitP (fun x l x' => HBStep x l x' /\ DomH x') h x).
    { clear -Hx Dx. induction Hx as [x Ix|h x l x' Hx IH St]; [apply HInit; exact Ix|].
      apply HNext; [exact (IH (domh_back x l x' St Dx))|split; [exact St|exact Dx]]. }
    destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ _ hap_backend_obs_sim h x Hx') as (h' & s & Hs & Hr & _).
    destruct (hap_trace_safe s (bstep_reach h' s Hs)) as (_ & Hp & _).
    destruct Hr as (F & _ & _ & _ & G & _). rewrite <- F, <- G. exact Hp.
  Qed.
End Hap.

(** ** PC30: a run that does something *)
Inductive hcmd := CRecv (w : qwrite) | CKern (d : nat) | CRcv (d : nat) | CRead | CClose.

Definition hexec (x : hst) (k : hcmd) : option (option bev * hst) :=
  match k with
  | CRecv w => Some (Some (BRecv w), HS (h_ws x ++ [w]) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) (h_gave x))
  | CKern d => if Nat.leb (h_net x) d && Nat.leb d (length (hwire x))
               then Some (None, HS (h_ws x) d (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) (h_gave x)) else None
  | CRcv d => if negb (h_closed x) && Nat.leb (h_rcvd x) d && Nat.leb d (h_net x)
              then Some (Some (BDlv d), HS (h_ws x) (h_net x) d (h_buf x ++ firstn (d - h_rcvd x) (skipn (h_rcvd x) (hwire x)))
                                           (h_reqs x) (h_closed x) (h_gave x)) else None
  | CRead => if h_closed x then None else
             match hap_req (h_buf x) with
             | RAccept m u v fs b tr r c =>
                 Some (Some (BRead (h_reqs x ++ [hreq_of m u v fs b tr]) c),
                       HS (h_ws x) (h_net x) (h_rcvd x) (skipn (length (h_buf x) - length r) (h_buf x))
                          (h_reqs x ++ [hreq_of m u v fs b tr]) c (h_gave x))
             | RErr => Some (Some (BRead (h_reqs x) true), HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true (h_gave x))
             | RMore => None
             end
  | CClose => Some (Some BClose, HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true (h_gave x))
  end.

Lemma hexec_sound hfull x k l x' : hexec x k = Some (l, x') -> HBStep hfull x l x'.
Proof.
  destruct k as [w|d|d| |]; cbn.
  - intros H. injection H as <- <-. apply HRecv.
  - destruct (Nat.leb (h_net x) d) eqn:E1; destruct (Nat.leb d (length (hwire x))) eqn:E2; cbn; intros H; try discriminate H.
    injection H as <- <-. apply Nat.leb_le in E1, E2. apply HKernel; assumption.
  - destruct (h_closed x) eqn:C; cbn; [discriminate|].
    destruct (Nat.leb (h_rcvd x) d) eqn:E1; destruct (Nat.leb d (h_net x)) eqn:E2; cbn; intros H; try discriminate H.
    injection H as <- <-. apply Nat.leb_le in E1, E2. rewrite <- C. apply HRcv; assumption.
  - destruct (h_closed x) eqn:C; [discriminate|].
    destruct (hap_req (h_buf x)) as [m u v fs b tr r c| |] eqn:E; intros H; try discriminate H; injection H as <- <-.
    + apply HAcc; assumption.
    + apply HRej; assumption.
  - intros H. injection H as <- <-. apply HClose.
Qed.

Fixpoint hrun (h : list (tr hst (option bev))) (x : hst) (ks : list hcmd) : option (list (tr hst (option bev)) * hst) :=
  match ks with
  | [] => Some (h, x)
  | k :: ks' => match hexec x k with Some (l, x') => hrun (h ++ [(x, l, x')]) x' ks' | None => None end
  end.

Lemma hrun_sound hfull ks h x h' x' : HReach hst (option bev) HInitP (HBStep hfull) h x -> hrun h x ks = Some (h', x') ->
  HReach hst (option bev) HInitP (HBStep hfull) h' x'.
Proof.
  revert h x. induction ks as [|k ks IH]; intros h x H E; cbn in E; [injection E as <- <-; exact H|].
  destruct (hexec x k) as [[l x1]|] eqn:Ek; [|discriminate E].
  exact (IH _ _ (HNext _ _ _ _ h x l x1 H (hexec_sound hfull x k l x1 Ek)) E).
Qed.

Definition hcmds_ex : list hcmd :=
  [CRecv w_post; CRecv w_close; CKern (length (qw_bytes_sp w_post ++ qw_bytes_sp w_close));
   CRcv (length (qw_bytes_sp w_post)); CRead;
   CRcv (length (qw_bytes_sp w_post ++ qw_bytes_sp w_close)); CRead].

Definition hrun_ex := hrun [] hinit hcmds_ex.

Lemma hrun_ex_some : exists h x, hrun_ex = Some (h, x).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.

(** Two writes received, the first delivered alone and committed, then
    the second delivered and committed with close; nothing was given up
    on, and HAProxy's view of both requests is [qw_full] of the writes. *)
Theorem hap_witness hfull : exists h x,
  HReach hst (option bev) HInitP (HBStep hfull) h x /\ DomH x /\
  length (h_reqs x) = 2 /\ h_closed x = true /\
  proj bev (fun l => l) (evs h) =
    [BRecv w_post; BRecv w_close; BDlv (length (qw_bytes_sp w_post)); BRead (firstn 1 (h_reqs x)) false;
     BDlv (length (qw_bytes_sp w_post ++ qw_bytes_sp w_close)); BRead (h_reqs x) true].
Proof.
  destruct hrun_ex_some as (h & x & E). exists h, x.
  split; [exact (hrun_sound hfull hcmds_ex [] hinit h x (HInit _ _ _ _ hinit eq_refl) E)|].
  unfold hrun_ex in E. vm_compute in E. injection E as <- <-.
  split; [split; [cbn; pose proof qw_ok_ex as K; inversion K as [|? ? K1 K']; inversion K' as [|? ? K2 _];
                   constructor; [exact K1|constructor; [exact K2|constructor]]|reflexivity]|].
  vm_compute. repeat split; reflexivity.
Qed.
