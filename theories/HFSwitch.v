(** * HF-III-G: switching away from HTTP/1.1, and tunnels

    RFC 9110 §7.8 (Upgrade), §9.3.6 (CONNECT), §15.2.2 (101); RFC 9112
    §6.1, §6.3 (the end of HTTP's framing on a 2xx to CONNECT), §9.

    - §1, the switch on each side.  A server switches only on the last
      request it took, with a group that [HFDuplex.SwitchOk] allows: a 101
      to a request that offered Upgrade, or a 2xx to CONNECT
      ([server_switch]).  A client switches only when it reads such an
      answer to its own request ([client_switch]).
    - §2, no way back.  Once switched, neither side takes, writes or reads
      HTTP again on the connection ([server_over], [client_over]).
    - §3, the octets of the new protocol.  [GStep] is HF-III-C's joint
      execution with one more stream in each direction: what the client
      sends that is not HTTP ([g_cu]), and what the server sends after it
      switched ([g_su]).  It takes the new protocol's contract [proto]:
      when the client may begin early, whether HTTP requests may follow
      the request that asks for the switch, whether the protocol can
      honour the request, and its layering.  [loose] is the abstract
      domain.  Every [JRun] is a [GRun] for [loose] ([jrun_grun]); a
      [GRun] with no new-protocol octets is a [JRun] ([grun_jrun]); in
      general the ends of a [GRun] are runs of each end ([grun_ends]) but
      not a [JRun] ([HFSwitchEx.grun_not_jrun]).
    - §4, the boundary.  The server's input past the requests it took is
      the text of the client's later requests and then the client's
      new-protocol octets ([up_split], [switch_boundary]; where every log
      entry is a request taken).  The server's output is the text of its
      replies and then its new-protocol octets ([down_server]); where the
      client cuts that stream is HF-R6.
    - §5, a tunnel intermediary (§9.3.6): blind forwarding in both
      directions ([tunnel_blind]), and the close: detection, attempt,
      success or failure, close ([TStep], [tunnel_flushed],
      [tunnel_closed], [tunnel_settle_any]).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFIncr HFServerConn HFClientConn HFConn.
Import ListNotations.

(** ** 1. The switch on each side *)

Lemma wrote_nonempty m up ws w d k : Wrote m up ws w d k -> ws <> [].
Proof. destruct 1; discriminate. Qed.
Lemma last_cons_ne {A : Type} (a d : A) l : l <> [] -> last (a :: l) d = last l d.
Proof. destruct l; [intros N; destruct (N eq_refl)|reflexivity]. Qed.

(** A group that ends in a tunnel: its last response is a 101 the client
    asked for, or a 2xx to CONNECT. *)
Lemma wrote_tunnel m up ws w d : Wrote m up ws w d CTunnel ->
  tunnel m (rsp_status (last ws none_yet)) = true /\ (rsp_status (last ws none_yet) = 101 -> up = true).
Proof.
  remember CTunnel as k eqn:Ek. induction 1 as [r u k U I0 Up|r u|r u k0 ws w d k U I0 _ W IH]; subst.
  - cbn [last]. split; [exact (tunnel_status _ _ _ _ _ _ (proj2 (U false) []))|exact Up].
  - discriminate.
  - rewrite (last_cons_ne _ _ _ (wrote_nonempty _ _ _ _ _ _ W)). exact (IH eq_refl).
Qed.

Lemma refused_not_tunnel c s st m ws w : SRun c sfresh s -> In (Refused st m) (s_log s) -> ~ Replied (Refused st m) ws w CTunnel.
Proof.
  intros R I0 (r & d & -> & St & W). destruct (log_refused _ _ _ _ R I0) as (e & x & H & _).
  pose proof (proj1 (refused_framing m _ (refused_status _ _ _ _ _ H))) as T. destruct (wrote_tunnel _ _ _ _ _ W) as [T' _].
  cbn [last] in T'. rewrite St in T'. rewrite T' in T. discriminate T.
Qed.

Definition Switched (q : request) (ws : list response) : Prop :=
  SwitchOk q ws /\ tunnel (req_method q) (rsp_status (last ws none_yet)) = true /\ (rsp_status (last ws none_yet) = 101 -> offers_upgrade q = true).

(** The server's switch: on the last request it took, which it has
    answered with a group [SwitchOk] allows; nothing comes after it in
    the log. *)
Definition SwitchedOn (s : sconn) : Prop :=
  exists l q l' ws, s_log s = l ++ [Took q] /\ s_done s = length (s_log s) /\ s_said s = l' ++ [ws] /\ Switched q ws /\ s_pre s = [].
Lemma switched_on_keep s s' : s_log s' = s_log s -> s_done s' = s_done s -> s_said s' = s_said s -> s_pre s' = s_pre s -> SwitchedOn s -> SwitchedOn s'.
Proof. intros E1 E2 E3 E4 (l & q & l' & ws & A & B & C & D & P). exists l, q, l', ws. rewrite E1, E2, E3, E4. auto. Qed.

Lemma wmode_eq_dec (a b : wmode) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition WOver (w : wmode) : Prop := w = WSwitched \/ w = WShut \/ w = WGone.

(** ** 2. No way back: the server *)
Lemma over_step c s s' : WOver (s_write s) -> SStep c s s' ->
  WOver (s_write s') /\ s_log s' = s_log s /\ s_said s' = s_said s /\ s_done s' = s_done s /\ s_out s' ++ s_left s' = s_out s ++ s_left s /\
  (s_write s = WSwitched -> s_write s' = WSwitched \/ s_write s' = WShut) /\ s_pre s' = s_pre s.
Proof.
  intros Ov H. destruct H as [y E G|e E Ne|a m z b O R En|m z O R|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sw Sk|q_ r_ t_ k_ cl O|v u L O|G|G];
    cbn [s_write s_log s_said s_done s_out s_left s_pre]; try (destruct Ov as [X|[X|X]]; rewrite O in X; discriminate X).
  - auto 8.
  - auto 8.
  - rewrite L, app_assoc. destruct O as [X|[X|X]]; [destruct Ov as [Y|[Y|Y]]; rewrite X in Y; discriminate Y|..]; auto 8.
  - split; [right; left; reflexivity|]. auto 8.
  - split; [right; right; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros X; rewrite X in G; discriminate G|reflexivity].
Qed.
Theorem server_over c s s' : WOver (s_write s) -> SRun c s s' ->
  WOver (s_write s') /\ s_log s' = s_log s /\ s_said s' = s_said s /\ s_done s' = s_done s /\ s_out s' ++ s_left s' = s_out s ++ s_left s /\ s_pre s' = s_pre s.
Proof.
  intros Ov. induction 1 as [|s1 s2 _ IH H]; [auto 6|]. destruct IH as (O1 & E1 & E2 & E3 & E4 & E5).
  destruct (over_step _ _ _ O1 H) as (O2 & F1 & F2 & F3 & F4 & _ & F5). split; [exact O2|]. rewrite F1, F2, F3, F4, F5. auto.
Qed.

Lemma switch_step c s s' : SRun c sfresh s -> s_write s <> WSwitched -> s_write s' = WSwitched -> SStep c s s' -> SwitchedOn s'.
Proof.
  intros R Nw Ew H. destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sw Sk|q_ r_ t_ k_ cl O|v u L O|G|G];
    cbn [s_write] in Ew; try (contradiction || discriminate Ew || (destruct cl; discriminate Ew)).
  cbn [s_log s_done s_said]. pose proof (nth_error_In _ _ N) as Ia.
    assert (Ea : exists l, s_log s = l ++ [a]).
    { destruct (nth_error_split _ _ N) as (l1 & l2 & El & Ll). exists l1. rewrite El in Ls |- *. rewrite length_app in Ls. cbn [length] in Ls. destruct l2; [reflexivity|cbn [length] in Ls; lia]. }
    destruct Ea as (l & El). destruct a as [q|st m|m].
    + exists l, q, (s_said s), (map fst (s_pre s) ++ ws). split; [exact El|]. split; [exact Ls|]. split; [reflexivity|].
      destruct Rp as (d & W). destruct (wrote_tunnel _ _ _ _ _ W) as [T1 U1]. split; [split; [exact (Sk q eq_refl)|auto]|reflexivity].
    + destruct (refused_not_tunnel _ _ _ _ _ _ R Ia Rp).
    + exfalso. destruct (log_idled _ _ _ R Ia) as (x & B & _ & Am).
      exact (idled_no_tunnel _ _ _ (proj2 (idle_framed _ _ B Am)) Rp).
Qed.

(** HF151: a server switches only on the last request it took, with a
    101 to a request that offered Upgrade or a 2xx to CONNECT, and the
    group is one [SwitchOk] allows (RFC 9110 §7.8, §9.3.6, §15.2.2).
    From then on its log, its answers and the text it owes stay as they
    were ([server_over]). *)
Theorem server_switch c s : SRun c sfresh s -> s_write s = WSwitched -> SwitchedOn s.
Proof.
  revert s. induction 1 as [|s1 s2 R1 IH H]; [intros X; discriminate X|]. intros W2.
  destruct (wmode_eq_dec (s_write s1) WSwitched) as [W1|W1].
  - destruct (over_step _ _ _ (or_introl W1) H) as (_ & E1 & E2 & E3 & _ & _ & E5). exact (switched_on_keep _ _ E1 E3 E2 E5 (IH W1)).
  - exact (switch_step _ _ _ R1 W1 W2 H).
Qed.
Corollary server_switched c s0 s : SRun c sfresh s0 -> s_write s0 = WSwitched -> SRun c s0 s -> SwitchedOn s /\ WOver (s_write s).
Proof.
  intros R0 W0 R1. destruct (server_over _ _ _ (or_introl W0) R1) as (Ov & E1 & E2 & E3 & _ & E5).
  split; [exact (switched_on_keep _ _ E1 E3 E2 E5 (server_switch _ _ R0 W0))|exact Ov].
Qed.

(** ** 2. No way back: the client *)
Lemma cmode_eq_dec (a b : cmode) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition MOver (m : cmode) : Prop := m = MSwitched \/ m = MClosed.
Lemma client_over_step c k k' : MOver (c_mode k) -> KStep c k k' ->
  MOver (c_mode k') /\ c_sent k' = c_sent k /\ c_wait k' = c_wait k /\ c_got k' = c_got k /\ c_out k' = c_out k /\ c_left k' = c_left k /\
  (c_mode k = MClosed -> c_mode k' = MClosed).
Proof.
  intros Ov H. assert (NR : ~ reads k) by (destruct Ov as [X|X]; intros [Y|Y]; rewrite X in Y; discriminate Y).
  destruct H as [y E M|e E Ne|q u cl M L E V Sa Wt|v u Rd L|q os r x' k0 Rd W Cs F|q os r x' k0 Rd W Cs F|q os st x' Rd W Cs Sk|n Rd W U Nn|M|];
    cbn [c_mode c_sent c_wait c_got c_out c_left]; try (exfalso; apply NR; assumption); try (exfalso; apply NR; left; assumption).
  - split; [exact Ov|]. repeat split. intros X. contradiction.
  - split; [exact Ov|]. repeat split. auto.
  - split; [right; reflexivity|]. repeat split.
Qed.
Theorem client_over c k k' : MOver (c_mode k) -> KRun c k k' ->
  MOver (c_mode k') /\ c_sent k' = c_sent k /\ c_wait k' = c_wait k /\ c_got k' = c_got k /\ c_out k' = c_out k /\ c_left k' = c_left k.
Proof.
  intros Ov. induction 1 as [|k1 k2 _ IH H]; [auto 7|]. destruct IH as (O1 & E1 & E2 & E3 & E4 & E5).
  destruct (client_over_step _ _ _ O1 H) as (O2 & F1 & F2 & F3 & F4 & F5 & _). rewrite F1, F2, F3, F4, F5. auto 7.
Qed.

Lemma skipn_nth {A : Type} (l : list A) n a l' : skipn n l = a :: l' -> nth_error l n = Some a.
Proof. revert l. induction n as [|n IH]; intros [|b l] E; cbn in *; try discriminate E; [injection E as -> _; reflexivity|exact (IH l E)]. Qed.

(** The client's switch: it read, as the final answer to its request at
    [i], a 101 to a request that offered Upgrade, or a 2xx to CONNECT. *)
Definition CSwitchedOn (k : cconn) : Prop :=
  exists l i r q, c_got k = l ++ [(i, r)] /\ nth_error (c_sent k) i = Some q /\ S i = c_owner k /\
    tunnel (req_method q) (rsp_status r) = true /\ (rsp_status r = 101 -> offers_upgrade q = true).

(** HF152: a client switches only on its own request's answer: a 101 it
    asked for with Upgrade, or a 2xx to its CONNECT (RFC 9110 §7.8,
    §9.3.6).  From then on it sends no HTTP request, reads no HTTP
    response and writes no more of one ([client_over]). *)
Theorem client_switch c k : KRun c cfresh k -> c_mode k = MSwitched -> CSwitchedOn k.
Proof.
  revert k. induction 1 as [|k1 k2 R1 IH H]; [intros X; discriminate X|]. intros M2.
  destruct (cmode_eq_dec (c_mode k1) MSwitched) as [M1|M1].
  - destruct (client_over_step _ _ _ (or_introl M1) H) as (_ & E1 & E2 & E3 & _). destruct (IH M1) as (l & i & r & q & G & N & O & T & U).
    exists l, i, r, q. unfold c_owner. rewrite E1, E2, E3. unfold c_owner in O. auto.
  - destruct (krun_inv _ _ _ (cfresh_inv c) R1) as [_ (done & Wd) _ _ _ _ _ _].
    pose proof (proj1 (client_waits _ _ R1)) as Ws.
    destruct H as [y E M|e E Ne|q u cl M L E V Sa Wt|v u Rd L|q os r x' k0 Rd W Cs F|q os r x' k0 Rd W Cs F|q os st x' Rd W Cs Sk|n Rd W U Nn|M|];
      cbn [c_mode] in M2; try contradiction; try discriminate M2.
    + destruct (says_close (req_fields q)); discriminate M2.
    + destruct (says_close (rsp_fields r)); [discriminate M2|contradiction].
    + destruct k0; [unfold after_final in M2; destruct (says_close (req_fields q)); [discriminate M2|contradiction]|discriminate M2|].
      exists (c_got k1), (c_owner k1), r, q. cbn [c_got c_sent]. split; [reflexivity|]. split; [rewrite W in Ws; exact (skipn_nth _ _ _ _ (eq_sym Ws))|].
      split; [unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, W, !length_app; cbn [length]; lia|].
      inversion Cs as [r1 x1 c1 Rs| | | | |]; subst. split; [exact (tunnel_status _ _ _ _ _ _ Rs)|].
      intros S1. unfold is_final, interim_up in F. rewrite S1 in F. destruct (offers_upgrade q); [reflexivity|discriminate F].
    + destruct (interim_up (offers_upgrade q) st); cbn [c_mode] in M2; [contradiction|unfold after_final in M2; destruct (says_close (req_fields q)); [discriminate M2|contradiction]].
Qed.

(** ** 3. The octets of the new protocol

    HTTP says when a client may not yet use the new protocol (§7.8: "A
    client cannot begin using an upgraded protocol on the connection until
    it has completely sent the request message"), but not when it may:
    that, whether HTTP requests may follow the one that asks for the
    switch, whether the new protocol can honour the request (§7.8), and
    the layering of protocols are the new protocol's.  They are a
    contract [proto] that the joint execution takes as a parameter.
    Upgrade and CONNECT have separate permissions to send early.
    [loose] allows everything HTTP does not forbid: its runs are the
    abstract domain; a run is compliant for a new protocol when it is a
    run for that protocol's contract.

    The switch on the client's side is one of three things, for the last
    request it sent when that asks for a switch: still pending (the
    request waits for its answer), done ([MSwitched]: it read the 101 or
    2xx, [client_switch]), or refused (the request was answered and the
    client did not switch).

    [g_cu]: what the client sends that is not HTTP.  It may begin once
    the client switched, whatever it sent behind the request that
    switched; or, while the switch is pending, if the request is
    completely sent and the protocol permits it ([EarlyPermitted]).  Never
    once the switch is refused.  Once it has begun the client sends no
    more HTTP requests.  [g_su]: what the server sends after it switched
    and wrote out the switching response.  [g_cfin]: the client has ended
    its sending in the new protocol (a half-close; the server's is
    [WShut]).  The FIN conditions of HS-O44a read the whole of each
    stream. *)
Record gst := mkGst { g_k : cconn; g_s : sconn; g_cu : bytes; g_su : bytes; g_cfin : bool }.
Definition gfresh : gst := mkGst cfresh sfresh [] [] false.
Definition g_cw (g : gst) : bytes := c_out (g_k g) ++ g_cu g.
Definition g_sw (g : gst) : bytes := s_out (g_s g) ++ g_su g.

Record proto := mkProto {
  p_up_early : request -> Prop;   (* may send before the answer, on an Upgrade request *)
  p_cn_early : request -> Prop;   (* the same, on a CONNECT request *)
  p_pipe : request -> Prop;       (* may send HTTP requests behind it while it is pending *)
  p_honor : request -> Prop;      (* the new protocol can honour it (§7.8) *)
  p_below : bytes -> bytes -> Prop }.  (* the first protocol is a lower layer than the second *)
Definition loose : proto := mkProto (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ _ => False).

Definition AsksSwitch (q : request) : Prop := offers_upgrade q = true \/ req_method q = s_CONNECT.
Definition EarlyPermitted (p : proto) (q : request) : Prop :=
  (req_method q = s_CONNECT /\ p_cn_early p q) \/ (req_method q <> s_CONNECT /\ offers_upgrade q = true /\ p_up_early p q).
Lemma permitted_asks p q : EarlyPermitted p q -> AsksSwitch q.
Proof. intros [[E _]|(_ & U & _)]; [right|left]; assumption. Qed.

Definition SwPending (k : cconn) (q : request) : Prop := (exists l, c_sent k = l ++ [q]) /\ c_wait k <> [] /\ reads k.
Definition SwRefused (k : cconn) (q : request) : Prop := (exists l, c_sent k = l ++ [q]) /\ c_wait k = [] /\ reads k.

(** The three are apart, and one of them holds while the connection is
    open. *)
Lemma sw_cases k q l : c_sent k = l ++ [q] -> c_mode k <> MClosed -> SwPending k q \/ SwRefused k q \/ c_mode k = MSwitched.
Proof.
  intros E M. assert (Rd : c_mode k = MSwitched \/ reads k) by (unfold reads; destruct (c_mode k); auto; destruct (M eq_refl)).
  destruct Rd as [X|Rd]; [right; right; exact X|]. destruct (c_wait k) eqn:W.
  - right; left. split; [exists l; exact E|]. auto.
  - left. split; [exists l; exact E|]. split; [rewrite W; discriminate|exact Rd].
Qed.
Lemma sw_apart k q : (SwPending k q -> ~ SwRefused k q) /\ (SwPending k q \/ SwRefused k q -> c_mode k <> MSwitched).
Proof.
  split; [intros (_ & W & _) (_ & W' & _); exact (W W')|].
  intros [(_ & _ & Rd)|(_ & _ & Rd)] E; unfold reads in Rd; rewrite E in Rd; destruct Rd as [X|X]; discriminate X.
Qed.

Definition EarlyOk (p : proto) (g : gst) : Prop :=
  c_left (g_k g) = [] /\ g_cfin g = false /\ s_end (g_s g) = EOpen /\
  (c_mode (g_k g) = MSwitched \/ exists q, SwPending (g_k g) q /\ EarlyPermitted p q).

(** The 101's protocols in the order of layers (§7.8: "listed in
    layer-ascending order"): none is below one listed before it. *)
Definition Layered (p : proto) (ws : list response) : Prop :=
  forall i j a b, i < j -> nth_error (protos (rsp_fields (last ws none_yet))) i = Some a ->
    nth_error (protos (rsp_fields (last ws none_yet))) j = Some b -> ~ p_below p b a.
Definition PipeOk (p : proto) (k k' : cconn) : Prop := c_sent k' <> c_sent k -> forall q, SwPending k q -> AsksSwitch q -> p_pipe p q.
Definition SwitchFits (p : proto) (s s' : sconn) : Prop :=
  s_write s <> WSwitched -> s_write s' = WSwitched ->
    (forall l q, s_log s' = l ++ [Took q] -> p_honor p q) /\ Layered p (last (s_said s') []).

Inductive GStep (p : proto) (c : ccfg) (d : scfg) (g : gst) : gst -> Prop :=
| G_client k' : KStep c (g_k g) k' -> (g_cu g <> [] -> c_sent k' = c_sent (g_k g)) -> Begins (c_all k') (g_sw g) ->
    FinFrom (c_end (g_k g)) (c_end k') (WriteEnded (g_s g)) (c_all k') (g_sw g) -> PipeOk p (g_k g) k' ->
    GStep p c d g (mkGst k' (g_s g) (g_cu g) (g_su g) (g_cfin g))
| G_server s' : SStep d (g_s g) s' -> Begins (s_all s') (g_cw g) ->
    FinFrom (s_end (g_s g)) (s_end s') (SendEnded (g_k g) \/ g_cfin g = true) (s_all s') (g_cw g) -> SwitchFits p (g_s g) s' ->
    GStep p c d g (mkGst (g_k g) s' (g_cu g) (g_su g) (g_cfin g))
| G_cu v : EarlyOk p g -> GStep p c d g (mkGst (g_k g) (g_s g) (g_cu g ++ v) (g_su g) (g_cfin g))
| G_cfin : c_mode (g_k g) = MSwitched -> GStep p c d g (mkGst (g_k g) (g_s g) (g_cu g) (g_su g) true)
| G_su v : s_write (g_s g) = WSwitched -> s_left (g_s g) = [] -> s_end (g_s g) <> ELost ->
    GStep p c d g (mkGst (g_k g) (g_s g) (g_cu g) (g_su g ++ v) (g_cfin g)).

Inductive GRun (p : proto) (c : ccfg) (d : scfg) (g : gst) : gst -> Prop :=
| GR_here : GRun p c d g g
| GR_step g1 g2 : GRun p c d g g1 -> GStep p c d g1 g2 -> GRun p c d g g2.

(** HF-F91: once the switch is refused, the client does not begin the
    new protocol on that request; and while it is pending, only with the
    protocol's permission. *)
Theorem refused_no_early p g q : SwRefused (g_k g) q -> ~ EarlyOk p g.
Proof.
  intros Rf (_ & _ & _ & [M|(q' & (El & W & _) & _)]).
  - exact (proj2 (sw_apart _ _) (or_intror Rf) M).
  - destruct Rf as (_ & W' & _). exact (W W').
Qed.
Theorem pending_needs_permit p g q l : c_sent (g_k g) = l ++ [q] -> c_mode (g_k g) <> MSwitched -> EarlyOk p g -> EarlyPermitted p q.
Proof.
  intros E M (_ & _ & _ & [X|(q' & ((l' & E') & _ & _) & P)]); [destruct (M X)|].
  rewrite E in E'. apply app_inj_tail in E' as [_ <-]. exact P.
Qed.
(** And once it switched, it may, whatever HTTP request it sent behind the
    one that switched. *)
Theorem switched_early p g : c_mode (g_k g) = MSwitched -> c_left (g_k g) = [] -> g_cfin g = false -> s_end (g_s g) = EOpen -> EarlyOk p g.
Proof. intros M L F E. repeat split; auto. Qed.

(** HF153: HF-III-C's joint execution is the part without new-protocol
    octets: every one of its runs is a run here, in the abstract domain. *)
Theorem jrun_grun c d k0 s0 k s : JRun c d (k0, s0) (k, s) -> GRun loose c d (mkGst k0 s0 [] [] false) (mkGst k s [] [] false).
Proof.
  intros R. remember (k0, s0) as a eqn:Ea. remember (k, s) as b eqn:Eb. revert k s Eb.
  induction R as [|b1 b2 R IH H]; intros k s Eb; subst.
  - injection Eb as <- <-. apply GR_here.
  - destruct b1 as [k1 s1]. specialize (IH k1 s1 eq_refl). eapply GR_step; [exact IH|].
    inversion H as [ka kb sa Ks B F|ka sa sb Ss B F]; subst.
    + apply (G_client loose c d (mkGst k1 s [] [] false) k); unfold g_sw; cbn [g_k g_s g_cu g_su]; rewrite ?app_nil_r; [exact Ks|intros X; destruct (X eq_refl)|exact B|exact F|intros _ q _ _; exact I].
    + apply (G_server loose c d (mkGst k s1 [] [] false) s); unfold g_cw; cbn [g_k g_s g_cu g_su g_cfin]; rewrite ?app_nil_r; auto.
      * intros E1 E2. destruct (F E1 E2) as [S1 S2]. auto.
      * intros _ _. split; [intros; exact I|intros i j a b0 _ _ _ X; exact X].
Qed.

(** The two ends of a run here are runs of each end. *)
Theorem grun_ends p c d g g' : GRun p c d g g' -> KRun c (g_k g) (g_k g') /\ SRun d (g_s g) (g_s g') /\
  Begins (g_cu g) (g_cu g') /\ Begins (g_su g) (g_su g').
Proof.
  induction 1 as [|g1 g2 _ IH H]; [repeat split; try constructor; exists []; symmetry; apply app_nil_r|]. destruct IH as (K & S & U & V).
  destruct H as [k' Ks _ _ _ _|s' Ss _ _ _|v _|_|v _ _ _]; cbn [g_k g_s g_cu g_su]; repeat split; auto;
    try exact (KR_step _ _ _ _ K Ks); try exact (SR_step _ _ _ _ S Ss); apply begins_more; assumption.
Qed.

(** HF-F95: the converse holds where nothing of a new protocol was sent and
    the client did not end it: such a run here is a run of HF-III-C.  In
    general the two ends of a run here are runs of each end
    ([grun_ends]) but the pair is not a [JRun]
    ([HFSwitchEx.grun_not_jrun]). *)
Theorem grun_jrun p c d k0 s0 g : GRun p c d (mkGst k0 s0 [] [] false) g -> g_cu g = [] -> g_su g = [] -> g_cfin g = false ->
  JRun c d (k0, s0) (g_k g, g_s g).
Proof.
  induction 1 as [|g1 g2 R IH H]; intros U V F; [apply JR_here|].
  destruct H as [k' Ks _ B Fc _|s' Ss B Fs _|v _|M|v _ _ _]; cbn [g_k g_s g_cu g_su g_cfin] in *.
  - eapply JR_step; [exact (IH U V F)|]. unfold g_sw in *. rewrite V, app_nil_r in *. exact (J_client c d _ _ _ Ks B Fc).
  - eapply JR_step; [exact (IH U V F)|]. unfold g_cw in *. rewrite U, app_nil_r in *.
    apply (J_server c d _ _ _ Ss B). intros E1 E2. destruct (Fs E1 E2) as [[X|X] Y]; [auto|rewrite F in X; discriminate X].
  - apply app_eq_nil in U as [U _]. exact (IH U V F).
  - discriminate F.
  - apply app_eq_nil in V as [V _]. exact (IH U V F).
Qed.

Lemma kstep_frozen c k k' : KStep c k k' -> c_left k = [] -> c_sent k' = c_sent k -> c_out k' = c_out k /\ c_left k' = [].
Proof.
  intros H L Es. destruct H as [y E M|e E Ne|q u cl M L' E V Sa Wt|v u Rd L'|q os r x' k0 Rd W Cs F|q os r x' k0 Rd W Cs F|q os st x' Rd W Cs Sk|n Rd W U Nn|M|];
    cbn [c_out c_left c_sent] in *; auto.
  - exfalso. apply (f_equal (@length _)) in Es. rewrite length_app in Es. cbn in Es. lia.
  - rewrite L in L'. symmetry in L'. apply app_eq_nil in L' as [-> ->]. rewrite app_nil_r. auto.
  - destruct (interim_up (offers_upgrade q) st); cbn [c_out c_left]; auto.
Qed.
Lemma sstep_frozen d s s' : SStep d s s' -> s_left s = [] -> WOver (s_write s) -> s_out s' = s_out s /\ s_left s' = [] /\ WOver (s_write s').
Proof.
  intros H L Ov. destruct (over_step _ _ _ Ov H) as (O' & _ & _ & _ & _ & _). split; [|split; [|exact O']];
  destruct H as [y E0 G|e E0 Ne|a m z b O R En|m z O R|a ws w k0 cl O L0 N Rp T Cc Cd To Sa|a ws w O L0 N Ls Rp Sw Sk|q_ r_ t_ k_ cl O|v u L0 O|G|G]; cbn [s_out s_left];
    try (destruct Ov as [X|[X|X]]; rewrite O in X; discriminate X); auto;
    rewrite L in L0; symmetry in L0; apply app_eq_nil in L0 as [-> ->]; rewrite ?app_nil_r; reflexivity.
Qed.

(** What holds of every run here: each end has received the beginning of
    what the other sent; a client that has begun the new protocol has
    its last request out, and that request asks for a switch; a server
    that has, has switched and written out its HTTP text. *)
Definition GInv (g : gst) : Prop :=
  Begins (s_all (g_s g)) (g_cw g) /\ Begins (c_all (g_k g)) (g_sw g) /\
  (g_cu g <> [] -> c_left (g_k g) = []) /\
  (g_su g <> [] -> s_left (g_s g) = [] /\ WOver (s_write (g_s g))).
Lemma ginv_step p c d g g' : GInv g -> GStep p c d g g' -> GInv g'.
Proof.
  intros (A & B & U & V) H. destruct H as [k' Ks Cs Bc Fc _|s' Ss Bs Fs _|v Ok|M|v W L Ne]; unfold GInv, g_cw, g_sw in *; cbn [g_k g_s g_cu g_su] in *.
  - split; [|split; [exact Bc|split; [|exact V]]].
    + destruct (list_eq_dec Byte.byte_eq_dec (g_cu g) []) as [E|E].
      * rewrite E, app_nil_r in *. exact (begins_trans _ _ _ A (proj1 (kstep_out _ _ _ Ks))).
      * rewrite (proj1 (kstep_frozen _ _ _ Ks (U E) (Cs E))). exact A.
    + intros E. exact (proj2 (kstep_frozen _ _ _ Ks (U E) (Cs E))).
  - split; [exact Bs|split; [|split; [exact U|]]].
    + destruct (list_eq_dec Byte.byte_eq_dec (g_su g) []) as [E|E].
      * rewrite E, app_nil_r in *. exact (begins_trans _ _ _ B (proj1 (sstep_out _ _ _ Ss))).
      * destruct (V E) as [L Ov]. rewrite (proj1 (sstep_frozen _ _ _ Ss L Ov)). exact B.
    + intros E. destruct (V E) as [L Ov]. destruct (sstep_frozen _ _ _ Ss L Ov) as (_ & L' & O'). auto.
  - destruct Ok as (L & _ & _ & _). split; [rewrite app_assoc; apply begins_more; exact A|]. split; [exact B|]. split; [intros _; exact L|exact V].
  - auto.
  - split; [exact A|]. split; [rewrite app_assoc; apply begins_more; exact B|]. split; [exact U|]. intros _. split; [exact L|left; exact W].
Qed.
Theorem grun_inv p c d g : GRun p c d gfresh g -> GInv g.
Proof.
  induction 1 as [|g1 g2 _ IH H]; [|exact (ginv_step _ _ _ _ _ IH H)].
  split; [exists []; reflexivity|]. split; [exists []; reflexivity|]. split; intros X; destruct (X eq_refl).
Qed.

(** ** 4. The boundary: what the server reads as HTTP, and as the new protocol

    On the client's stream, the server has read its first [n] requests
    as HTTP; what it has not read as HTTP, [s_in], is the beginning of
    the texts of the client's later requests and then of the client's
    new-protocol octets. *)
Lemma seq_cut px lim lv x l m z qs v b cu : Sequence px lim lv x l m z -> (forall a, In a l -> exists q, a = Took q) -> Texts qs v ->
  length l <= length qs -> x ++ b = v ++ cu ->
  exists v1 v2, v = v1 ++ v2 /\ Texts (firstn (length l) qs) v1 /\ Texts (skipn (length l) qs) v2 /\ z ++ b = v2 ++ cu.
Proof.
  intros H A T. revert x l m z b H A. induction T as [|q u0 c qs v U T IH]; intros x l m z b H A Ln E.
  - destruct l; [|cbn in Ln; lia]. exists [], []. split; [reflexivity|]. split; [constructor|]. split; [constructor|].
    inversion H; subst; exact E.
  - destruct l as [|a0 l].
    { exists [], (u0 ++ v). split; [reflexivity|]. split; [constructor|]. split; [exact (X_cons _ _ _ _ _ U T)|]. inversion H; subst; exact E. }
    destruct (A a0 (or_introl eq_refl)) as (q0 & ->). cbn [length] in Ln.
    pose proof (proj2 U (v ++ cu)) as R0. cbv beta in R0. rewrite <- app_assoc in E. rewrite <- E in R0.
    inversion H as [ | | x1 q1 r c' l1 m1 z1 Rq G Hs | x1 q1 r c' Rq | | | | | ]; subst.
    + destruct (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b Rq)) as [Er _].
      destruct (IH r l m z b Hs (fun a I0 => A a (or_intror I0)) ltac:(lia) (eq_sym Er)) as (v1 & v2 & Ev & T1 & T2 & Z).
      exists (u0 ++ v1), v2. rewrite Ev, app_assoc. split; [reflexivity|]. split; [exact (X_cons _ _ _ _ _ U T1)|]. auto.
    + destruct (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b Rq)) as [Er _].
      exists (u0 ++ []), v. rewrite app_nil_r. split; [reflexivity|]. split; [cbn; pose proof (X_cons _ _ _ _ _ U X_none) as X; rewrite app_nil_r in X; exact X|]. split; [exact T|]. exact (eq_sym Er).
Qed.

(** HF154: the server's input past its HTTP requests.  If every entry is
    a request it took, what it has not read as HTTP is the beginning of
    the texts of the client's later requests (the client's unsent part
    included), then of the client's new-protocol octets. *)
Theorem up_split p c d g : GRun p c d gfresh g -> (forall a, In a (s_log (g_s g)) -> exists q, a = Took q) -> length (s_log (g_s g)) <= length (c_sent (g_k g)) ->
  exists v2 b, Texts (skipn (length (s_log (g_s g))) (c_sent (g_k g))) v2 /\ s_in (g_s g) ++ b = v2 ++ g_cu g.
Proof.
  intros R A Ln. destruct (grun_inv _ _ _ _ R) as ((b & Eb) & _ & U & _). destruct (grun_ends _ _ _ _ _ R) as (K & S & _ & _).
  pose proof (client_texts _ _ K) as T. pose proof (server_log _ _ S) as Q. unfold g_cw in Eb.
  destruct (list_eq_dec Byte.byte_eq_dec (g_cu g) []) as [E|E].
  - rewrite E, app_nil_r in Eb. rewrite E.
    destruct (seq_cut _ _ _ _ _ _ _ _ _ (b ++ c_left (g_k g)) [] Q A T Ln ltac:(rewrite app_assoc, <- Eb, app_nil_r; reflexivity)) as (v1 & v2 & Ev & T1 & T2 & Z).
    exists v2, (b ++ c_left (g_k g)). split; [exact T2|]. exact Z.
  - rewrite (U E), app_nil_r in T.
    destruct (seq_cut _ _ _ _ _ _ _ _ _ b (g_cu g) Q A T Ln (eq_sym Eb)) as (v1 & v2 & Ev & T1 & T2 & Z).
    exists v2, b. split; [exact T2|]. exact Z.
Qed.

(** HF155: where the server has read every request the client sent as
    HTTP, what it has not read as HTTP is the beginning of the client's
    new-protocol octets: the two ends cut the client's stream at the same
    place.  After a switch ([server_switch]) that is what the server
    reads as the new protocol. *)
Corollary up_cut p c d g : GRun p c d gfresh g -> (forall a, In a (s_log (g_s g)) -> exists q, a = Took q) -> length (s_log (g_s g)) = length (c_sent (g_k g)) ->
  exists b, s_in (g_s g) ++ b = g_cu g.
Proof.
  intros R A Ln. destruct (up_split _ _ _ _ R A ltac:(lia)) as (v2 & b & T2 & Z). rewrite Ln, skipn_all in T2.
  inversion T2; subst. exists b. exact Z.
Qed.

Lemma nth_skipn_cons {A : Type} (l : list A) n a : nth_error l n = Some a -> skipn n l = a :: skipn (S n) l.
Proof. revert l. induction n as [|n IH]; intros [|b l] E; cbn in *; try discriminate E; [injection E as ->; reflexivity|exact (IH l E)]. Qed.

(** HF156: and where the client sent HTTP requests behind the one the
    server switched on, the server reads their text as the new protocol:
    what it has not read as HTTP begins with the text of the next one. *)
Corollary pipelined_cut p c d g q : GRun p c d gfresh g -> (forall a, In a (s_log (g_s g)) -> exists q, a = Took q) ->
  nth_error (c_sent (g_k g)) (length (s_log (g_s g))) = Some q ->
  exists u v2 b cl, ReqOctets strict u q cl /\ s_in (g_s g) ++ b = u ++ v2 ++ g_cu g.
Proof.
  intros R A N. assert (Ln : length (s_log (g_s g)) <= length (c_sent (g_k g))) by (apply Nat.lt_le_incl; apply nth_error_Some; congruence).
  destruct (up_split _ _ _ _ R A Ln) as (v2 & b & T2 & Z).
  rewrite (nth_skipn_cons _ _ _ N) in T2. inversion T2 as [|q0 u cl qs v U T E1 E2]; subst. exists u, v, b, cl. rewrite <- app_assoc in Z. auto.
Qed.

(** HF-F96: the boundary at a switch, in one statement.  Where the server
    has switched and every entry of its log is a request it took (a
    premise: a run with a refusal before the switch is not covered), what
    it has not read as HTTP, and so reads as the new protocol, is the
    beginning of the client's new-protocol octets if the client sent no
    HTTP request behind the one it switched on, and otherwise begins with
    the text of the next one. *)
Theorem switch_boundary p c d g : GRun p c d gfresh g -> SwitchedOn (g_s g) -> (forall a, In a (s_log (g_s g)) -> exists q, a = Took q) ->
  (length (s_log (g_s g)) = length (c_sent (g_k g)) -> exists b, s_in (g_s g) ++ b = g_cu g) /\
  (forall q, nth_error (c_sent (g_k g)) (length (s_log (g_s g))) = Some q -> exists u v2 b cl, ReqOctets strict u q cl /\ s_in (g_s g) ++ b = u ++ v2 ++ g_cu g).
Proof. intros R _ A. split; [exact (up_cut _ _ _ _ R A)|intros q; exact (pipelined_cut _ _ _ _ q R A)]. Qed.

(** HF155 (the other direction, the server's side): once the server
    sends the new protocol, its stream is the texts of all its response
    groups, the switching one last, and then exactly that protocol's
    octets.  Where the client cuts it is the client's reading of those
    groups (HF-III-D's response correspondence); see the report. *)
Theorem down_server p c d g : GRun p c d gfresh g -> g_su g <> [] ->
  SwitchedOn (g_s g) /\ s_left (g_s g) = [] /\ g_sw g = s_out (g_s g) ++ g_su g /\ exists k, Replies (s_log (g_s g)) (s_said (g_s g)) (s_out (g_s g)) k.
Proof.
  intros R Ne. destruct (grun_inv _ _ _ _ R) as (_ & _ & _ & V). destruct (V Ne) as [L Ov]. destruct (grun_ends _ _ _ _ _ R) as (_ & S & _ & _).
  assert (Sw : SwitchedOn (g_s g)).
  { clear V L Ov S. induction R as [|g1 g2 R1 IH H]; [destruct (Ne eq_refl)|].
    destruct (grun_inv _ _ _ _ R1) as (_ & _ & _ & V1). destruct (grun_ends _ _ _ _ _ R1) as (_ & S1 & _ & _).
    destruct H as [k' Ks _ _ _ _|s' Ss _ _ _|v _|_|v W L N]; cbn [g_s g_su] in *; try exact (IH Ne).
    - destruct (list_eq_dec Byte.byte_eq_dec (g_su g1) []) as [E|E]; [destruct (Ne E)|].
      destruct (V1 E) as [L1 O1]. destruct (over_step _ _ _ O1 Ss) as (_ & E1 & E2 & E3 & _ & _ & E5). exact (switched_on_keep _ _ E1 E3 E2 E5 (IH E)).
    - exact (server_switch _ _ S1 W). }
  split; [exact Sw|]. split; [exact L|]. split; [reflexivity|].
  destruct (si_said _ _ (run_inv _ _ _ (fresh_inv d) S)) as (k & u & U & Rp & _). destruct Sw as (l & q & l' & ws & El & Ed & _ & _ & Ep).
  rewrite Ep, L in U. cbn in U. rewrite !app_nil_r in U. rewrite Ed, firstn_all, <- U in Rp. exists k. exact Rp.
Qed.

(** ** 5. A tunnel intermediary (RFC 9110 §9.3.6)

    Once a tunnel is formed, the intermediary "restrict[s] its behavior to
    blind forwarding of data, in both directions": what it sends to one
    side is, in order, what came from the other.  "A tunnel is closed when
    a tunnel intermediary detects that either side has closed its
    connection: the intermediary MUST attempt to send any outstanding data
    that came from the closed side to the other side, close both
    connections, and then discard any remaining data left undelivered."

    The close is in four parts.  The intermediary detects that a side has
    ended ([T_detect], [t_closing]); the data from that side it has not
    sent on is [rest_up] or [rest_down].  It attempts to send it: a send
    is [T_up] or [T_down], and a failed attempt is an event of its own
    ([T_ufail], [T_dfail]), possible only in the close, once the side the
    data came from has ended, and while some of that data is outstanding;
    after it, nothing more is sent that way.  Since nothing more comes
    from an ended side, a failure covers all the data from it there will
    be ([fail_covers]): a failure before the close cannot release data
    that came later (HF-F94-R1).  It closes both
    connections ([T_close]) once, for each side that has ended, the data
    from it has all gone on or the attempt to send it failed; what is
    left is discarded: nothing moves after the close ([tunnel_closed]).
    That the intermediary closes is required by a completion contract
    ([TSettled]); every run has an extension that meets it
    ([tunnel_settle_any]), which is not a proof that every execution
    closes.  It may
    also close for its own reasons while both sides are open
    ([T_drop]); the RFC says nothing of that case. *)
Record tun := mkTun { t_din : bytes; t_uout : bytes; t_uin : bytes; t_dout : bytes; t_dend : ending; t_uend : ending;
  t_ufail : bool; t_dfail : bool; t_closing : bool; t_shut : bool }.
Definition tfresh : tun := mkTun [] [] [] [] EOpen EOpen false false false false.
Definition rest_up (t : tun) : bytes := skipn (length (t_uout t)) (t_din t).
Definition rest_down (t : tun) : bytes := skipn (length (t_dout t)) (t_uin t).

Inductive TStep (t : tun) : tun -> Prop :=
| T_down_in y : t_dend t = EOpen -> t_shut t = false ->
    TStep t (mkTun (t_din t ++ y) (t_uout t) (t_uin t) (t_dout t) (t_dend t) (t_uend t) (t_ufail t) (t_dfail t) (t_closing t) (t_shut t))
| T_up_in y : t_uend t = EOpen -> t_shut t = false ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t ++ y) (t_dout t) (t_dend t) (t_uend t) (t_ufail t) (t_dfail t) (t_closing t) (t_shut t))
| T_up v : t_shut t = false -> t_ufail t = false -> Begins (t_uout t ++ v) (t_din t) ->
    TStep t (mkTun (t_din t) (t_uout t ++ v) (t_uin t) (t_dout t) (t_dend t) (t_uend t) (t_ufail t) (t_dfail t) (t_closing t) (t_shut t))
| T_down v : t_shut t = false -> t_dfail t = false -> Begins (t_dout t ++ v) (t_uin t) ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t ++ v) (t_dend t) (t_uend t) (t_ufail t) (t_dfail t) (t_closing t) (t_shut t))
| T_dend e : t_dend t = EOpen -> e <> EOpen ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) e (t_uend t) (t_ufail t) (t_dfail t) (t_closing t) (t_shut t))
| T_uend e : t_uend t = EOpen -> e <> EOpen ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) (t_dend t) e (t_ufail t) (t_dfail t) (t_closing t) (t_shut t))
| T_ufail : t_shut t = false -> t_closing t = true -> t_dend t <> EOpen -> t_ufail t = false -> rest_up t <> [] ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) (t_dend t) (t_uend t) true (t_dfail t) (t_closing t) (t_shut t))
| T_dfail : t_shut t = false -> t_closing t = true -> t_uend t <> EOpen -> t_dfail t = false -> rest_down t <> [] ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) (t_dend t) (t_uend t) (t_ufail t) true (t_closing t) (t_shut t))
| T_detect : t_shut t = false -> t_closing t = false -> (t_dend t <> EOpen \/ t_uend t <> EOpen) ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) (t_dend t) (t_uend t) (t_ufail t) (t_dfail t) true (t_shut t))
| T_close : t_shut t = false -> t_closing t = true ->
    (t_dend t <> EOpen -> rest_up t = [] \/ t_ufail t = true) -> (t_uend t <> EOpen -> rest_down t = [] \/ t_dfail t = true) ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) (t_dend t) (t_uend t) (t_ufail t) (t_dfail t) (t_closing t) true)
| T_drop : t_shut t = false -> t_closing t = false -> t_dend t = EOpen -> t_uend t = EOpen ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) (t_dend t) (t_uend t) (t_ufail t) (t_dfail t) (t_closing t) true).

Inductive TRun (t : tun) : tun -> Prop :=
| TR_here : TRun t t
| TR_step t1 t2 : TRun t t1 -> TStep t1 t2 -> TRun t t2.
Lemma trun_trans t t1 t2 : TRun t t1 -> TRun t1 t2 -> TRun t t2.
Proof. intros H. induction 1 as [|t2 t3 _ IH S]; [exact H|exact (TR_step _ _ _ IH S)]. Qed.

(** HF159: blind forwarding: what the intermediary sent each way is the
    beginning of what came from the other side, unchanged and in order. *)
Theorem tunnel_blind t : TRun tfresh t -> Begins (t_uout t) (t_din t) /\ Begins (t_dout t) (t_uin t).
Proof.
  induction 1 as [|t1 t2 _ IH H]; [split; exists []; reflexivity|]. destruct IH as [A B].
  destruct H; cbn [t_din t_uout t_uin t_dout]; split; auto using begins_more.
Qed.
Lemma rest_up_eq t : Begins (t_uout t) (t_din t) -> t_din t = t_uout t ++ rest_up t.
Proof. intros (b & E). unfold rest_up. rewrite E, skipn_app, Nat.sub_diag, skipn_all; reflexivity. Qed.
Lemma rest_down_eq t : Begins (t_dout t) (t_uin t) -> t_uin t = t_dout t ++ rest_down t.
Proof. intros (b & E). unfold rest_down. rewrite E, skipn_app, Nat.sub_diag, skipn_all; reflexivity. Qed.

(** HF160: the close.  Once closed, nothing moves: what was left
    undelivered is discarded. *)
Theorem tunnel_closed t t' : TRun t t' -> t_shut t = true ->
  t_shut t' = true /\ t_uout t' = t_uout t /\ t_dout t' = t_dout t /\ t_din t' = t_din t /\ t_uin t' = t_uin t.
Proof.
  intros R S. induction R as [|t1 t2 _ IH H]; [auto|]. destruct IH as (S1 & E1 & E2 & E3 & E4).
  destruct H; cbn [t_shut t_din t_uout t_uin t_dout] in *; try congruence; auto.
Qed.
(** And it closes, after detecting that a side ended, only once for each
    side that ended, the data from it went on or the attempt to send it
    failed with some of it outstanding; or for its own reasons while both
    are open. *)
Theorem tunnel_flushed t t' : TStep t t' -> t_shut t = false -> t_shut t' = true ->
  (t_closing t' = true /\ (t_dend t' <> EOpen -> rest_up t' = [] \/ t_ufail t' = true) /\ (t_uend t' <> EOpen -> rest_down t' = [] \/ t_dfail t' = true)) \/
  (t_dend t' = EOpen /\ t_uend t' = EOpen).
Proof.
  intros H S S'. destruct H; cbn [t_shut t_closing t_dend t_uend t_ufail t_dfail] in *; try congruence.
  - left. unfold rest_up, rest_down in *. cbn [t_din t_uout t_uin t_dout] in *. auto.
  - right. auto.
Qed.
Theorem fail_basis t t' : TStep t t' -> t_ufail t = false -> t_ufail t' = true ->
  rest_up t <> [] /\ t_shut t = false /\ t_closing t = true /\ t_dend t <> EOpen.
Proof. intros H F F'. destruct H; cbn [t_ufail] in *; try congruence. auto. Qed.

(** HF-F94-R1: a failure covers all the data that will be pending at the
    close.  On every run, a failed attempt upstream comes after the
    downstream side ended (and downstream after upstream), and from then
    on no more data comes from that side: what is outstanding at the
    close is what was outstanding, or less, when the attempt failed. *)
Lemma fail_ended t : TRun tfresh t -> (t_ufail t = true -> t_dend t <> EOpen) /\ (t_dfail t = true -> t_uend t <> EOpen).
Proof.
  induction 1 as [|t1 t2 _ IH H]; [split; intros X; discriminate X|]. destruct IH as [A B].
  destruct H; cbn [t_ufail t_dfail t_dend t_uend] in *; split; intros X; auto; try congruence.
Qed.
Lemma ended_frozen t t' : TRun t t' -> (t_dend t <> EOpen -> t_din t' = t_din t /\ t_dend t' <> EOpen) /\ (t_uend t <> EOpen -> t_uin t' = t_uin t /\ t_uend t' <> EOpen).
Proof.
  induction 1 as [|t1 t2 _ IH H]; [split; auto|]. destruct IH as [A B].
  split; intros E; [destruct (A E) as [D1 N1]|destruct (B E) as [D1 N1]]; destruct H; cbn [t_din t_uin t_dend t_uend] in *; try congruence; auto.
Qed.
Theorem fail_covers t t' : TRun tfresh t -> TRun t t' ->
  (t_ufail t = true -> t_din t' = t_din t) /\ (t_dfail t = true -> t_uin t' = t_uin t).
Proof.
  intros R R'. destruct (fail_ended _ R) as [A B]. destruct (ended_frozen _ _ R') as [C D].
  split; intros F; [exact (proj1 (C (A F)))|exact (proj1 (D (B F)))].
Qed.
(** So at the close, for each side that ended, every octet that came from
    it was sent on, or the attempt failed after the last of it had come. *)
Theorem close_covers t t' t'' : TRun tfresh t -> TStep t t' -> t_ufail t = false -> t_ufail t' = true -> TRun t' t'' ->
  t_din t'' = t_din t /\ rest_up t <> [].
Proof.
  intros R S F F' R'. destruct (fail_basis _ _ S F F') as (Ne & _ & _ & E).
  assert (D : t_din t' = t_din t /\ t_dend t' <> EOpen) by (exact (proj1 (ended_frozen _ _ (TR_step _ _ _ (TR_here t) S)) E)).
  destruct (proj1 (ended_frozen _ _ R') (proj2 D)) as [D2 _]. split; [rewrite D2; exact (proj1 D)|exact Ne].
Qed.

(** The completion contract: once a side has ended, the intermediary has
    closed.  Every run can be carried on to meet it. *)
Lemma ending_eq_dec (a b : ending) : {a = b} + {a <> b}.
Proof. decide equality. Qed.
Definition TSettled (t : tun) : Prop := t_dend t <> EOpen \/ t_uend t <> EOpen -> t_shut t = true.
Lemma begins_self (x : bytes) : Begins x x.
Proof. exists []. symmetry. apply app_nil_r. Qed.
Theorem tunnel_settle_any t : TRun tfresh t -> exists t', TRun t t' /\ TSettled t'.
Proof.
  intros R. destruct (tunnel_blind _ R) as [Bu Bd]. pose proof (rest_up_eq _ Bu) as Eu. pose proof (rest_down_eq _ Bd) as Ed.
  destruct t as [din uout uin dout de ue uf df cl sh]. unfold rest_up, rest_down in *. cbn [t_din t_uout t_uin t_dout] in *.
  set (ru := skipn (length uout) din) in *. set (rd := skipn (length dout) uin) in *.
  destruct sh; [exists (mkTun din uout uin dout de ue uf df cl true); split; [apply TR_here|intros _; reflexivity]|].
  destruct (ending_eq_dec de EOpen) as [Xd|Xd]; [destruct (ending_eq_dec ue EOpen) as [Xu|Xu]|].
  1: { eexists; split; [apply TR_here|]. intros [X|X]; cbn in X; contradiction. }
  all: assert (En : de <> EOpen \/ ue <> EOpen) by auto.
  all: assert (R1 : TRun (mkTun din uout uin dout de ue uf df cl false) (mkTun din uout uin dout de ue uf df true false))
         by (destruct cl; [apply TR_here|exact (TR_step _ _ _ (TR_here _) (T_detect (mkTun din uout uin dout de ue uf df false false) eq_refl eq_refl En))]).
  all: assert (R2 : TRun (mkTun din uout uin dout de ue uf df true false) (mkTun din (if uf then uout else din) uin dout de ue uf df true false))
         by (destruct uf; [apply TR_here|];
             pose proof (T_up (mkTun din uout uin dout de ue false df true false) ru eq_refl eq_refl ltac:(cbn; rewrite <- Eu; apply begins_self)) as St;
             cbn in St; rewrite <- Eu in St; exact (TR_step _ _ _ (TR_here _) St)).
  all: assert (R3 : TRun (mkTun din (if uf then uout else din) uin dout de ue uf df true false) (mkTun din (if uf then uout else din) uin (if df then dout else uin) de ue uf df true false))
         by (destruct df; [apply TR_here|];
             pose proof (T_down (mkTun din (if uf then uout else din) uin dout de ue uf false true false) rd eq_refl eq_refl ltac:(cbn; rewrite <- Ed; apply begins_self)) as St;
             cbn in St; rewrite <- Ed in St; exact (TR_step _ _ _ (TR_here _) St)).
  all: assert (C : TStep (mkTun din (if uf then uout else din) uin (if df then dout else uin) de ue uf df true false) (mkTun din (if uf then uout else din) uin (if df then dout else uin) de ue uf df true true))
         by (apply T_close; [reflexivity|reflexivity| |]; unfold rest_up, rest_down; cbn [t_din t_uout t_uin t_dout t_ufail t_dfail t_dend t_uend]; intros _;
             [destruct uf; [right; reflexivity|left; apply skipn_all]|destruct df; [right; reflexivity|left; apply skipn_all]]).
  all: eexists; split; [exact (trun_trans _ _ _ R1 (trun_trans _ _ _ R2 (TR_step _ _ _ R3 C)))|intros _; reflexivity].
Qed.
