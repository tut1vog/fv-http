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
      sends that is not HTTP ([g_cu]: data of the protocol it hopes for,
      also before the answer has come, as §7.8 allows once the request is
      completely sent), and what the server sends after it switched
      ([g_su]).  Every [JRun] is a [GRun] ([jrun_grun]).
    - §4, the boundary.  The server's input past the requests it took is
      the text of the client's later requests and then the client's
      new-protocol octets ([up_split]); it is those octets alone if the
      client sent no HTTP request behind the one that switched
      ([up_cut]).  The server's output is the text of its replies and then
      its new-protocol octets ([down_server]); where the client cuts that
      stream is not proved here (HF-R6 in the report).  Otherwise
      the octets do not belong where their sender meant them: an HTTP
      request read as the new protocol ([HFSwitchEx.pipelined_into]),
      and early new-protocol octets read as HTTP when the server does not
      switch ([HFSwitchEx.early_read_as_http]).
    - §5, a tunnel intermediary (§9.3.6): blind forwarding in both
      directions, and the close ([TStep], [tunnel_blind], [tunnel_closed]).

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
  exists l q l' ws, s_log s = l ++ [Took q] /\ s_done s = length (s_log s) /\ s_said s = l' ++ [ws] /\ Switched q ws.
Lemma switched_on_keep s s' : s_log s' = s_log s -> s_done s' = s_done s -> s_said s' = s_said s -> SwitchedOn s -> SwitchedOn s'.
Proof. intros E1 E2 E3 (l & q & l' & ws & A & B & C & D). exists l, q, l', ws. rewrite E1, E2, E3. auto. Qed.

Lemma wmode_eq_dec (a b : wmode) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition WOver (w : wmode) : Prop := w = WSwitched \/ w = WShut \/ w = WGone.

(** ** 2. No way back: the server *)
Lemma over_step c s s' : WOver (s_write s) -> SStep c s s' ->
  WOver (s_write s') /\ s_log s' = s_log s /\ s_said s' = s_said s /\ s_done s' = s_done s /\ s_out s' ++ s_left s' = s_out s ++ s_left s /\
  (s_write s = WSwitched -> s_write s' = WSwitched \/ s_write s' = WShut).
Proof.
  intros Ov H. destruct H as [y E G|e E Ne|a m z b O R En|m z O R|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sw Sk|v u L O|G|G];
    cbn [s_write s_log s_said s_done s_out s_left]; try (destruct Ov as [X|[X|X]]; rewrite O in X; discriminate X).
  - auto 8.
  - auto 8.
  - rewrite L, app_assoc. destruct O as [X|[X|X]]; [destruct Ov as [Y|[Y|Y]]; rewrite X in Y; discriminate Y|..]; auto 8.
  - split; [right; left; reflexivity|]. auto 8.
  - split; [right; right; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros X. rewrite X in G. discriminate G.
Qed.
Theorem server_over c s s' : WOver (s_write s) -> SRun c s s' ->
  WOver (s_write s') /\ s_log s' = s_log s /\ s_said s' = s_said s /\ s_done s' = s_done s /\ s_out s' ++ s_left s' = s_out s ++ s_left s.
Proof.
  intros Ov. induction 1 as [|s1 s2 _ IH H]; [auto 6|]. destruct IH as (O1 & E1 & E2 & E3 & E4).
  destruct (over_step _ _ _ O1 H) as (O2 & F1 & F2 & F3 & F4 & _). split; [exact O2|]. rewrite F1, F2, F3, F4. auto.
Qed.

Lemma switch_step c s s' : SRun c sfresh s -> s_write s <> WSwitched -> s_write s' = WSwitched -> SStep c s s' -> SwitchedOn s'.
Proof.
  intros R Nw Ew H. destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sw Sk|v u L O|G|G];
    cbn [s_write] in Ew; try (contradiction || discriminate Ew || (destruct cl; discriminate Ew)).
  cbn [s_log s_done s_said]. pose proof (nth_error_In _ _ N) as Ia.
    assert (Ea : exists l, s_log s = l ++ [a]).
    { destruct (nth_error_split _ _ N) as (l1 & l2 & El & Ll). exists l1. rewrite El in Ls |- *. rewrite length_app in Ls. cbn [length] in Ls. destruct l2; [reflexivity|cbn [length] in Ls; lia]. }
    destruct Ea as (l & El). destruct a as [q|st m|m].
    + exists l, q, (s_said s), ws. split; [exact El|]. split; [exact Ls|]. split; [reflexivity|].
      destruct Rp as (d & W). destruct (wrote_tunnel _ _ _ _ _ W) as [T1 U1]. split; [exact (Sk q eq_refl)|]. auto.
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
  - destruct (over_step _ _ _ (or_introl W1) H) as (_ & E1 & E2 & E3 & _). exact (switched_on_keep _ _ E1 E3 E2 (IH W1)).
  - exact (switch_step _ _ _ R1 W1 W2 H).
Qed.
Corollary server_switched c s0 s : SRun c sfresh s0 -> s_write s0 = WSwitched -> SRun c s0 s -> SwitchedOn s /\ WOver (s_write s).
Proof.
  intros R0 W0 R1. destruct (server_over _ _ _ (or_introl W0) R1) as (Ov & E1 & E2 & E3 & _).
  split; [exact (switched_on_keep _ _ E1 E3 E2 (server_switch _ _ R0 W0))|exact Ov].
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

    [g_cu]: what the client sends that is not HTTP, behind its last
    request.  It may begin once that request asks for a switch and is
    completely sent (§7.8: "A client cannot begin using an upgraded
    protocol on the connection until it has completely sent the request
    message"), before or after the answer; and once it has begun the
    client sends no more HTTP requests.  [g_su]: what the server sends
    after it switched and wrote out the switching response.  [g_cfin]:
    the client has ended its sending in the new protocol (a half-close;
    the server's is [WShut]).  The FIN conditions of HS-O44a read the
    whole of each stream. *)
Record gst := mkGst { g_k : cconn; g_s : sconn; g_cu : bytes; g_su : bytes; g_cfin : bool }.
Definition gfresh : gst := mkGst cfresh sfresh [] [] false.
Definition g_cw (g : gst) : bytes := c_out (g_k g) ++ g_cu g.
Definition g_sw (g : gst) : bytes := s_out (g_s g) ++ g_su g.

Definition AsksSwitch (q : request) : Prop := offers_upgrade q = true \/ req_method q = s_CONNECT.
Definition EarlyOk (g : gst) : Prop :=
  (exists l q, c_sent (g_k g) = l ++ [q] /\ AsksSwitch q) /\ c_left (g_k g) = [] /\ c_mode (g_k g) <> MClosed /\
  g_cfin g = false /\ s_end (g_s g) = EOpen.

Inductive GStep (c : ccfg) (d : scfg) (g : gst) : gst -> Prop :=
| G_client k' : KStep c (g_k g) k' -> (g_cu g <> [] -> c_sent k' = c_sent (g_k g)) -> Begins (c_all k') (g_sw g) ->
    FinFrom (c_end (g_k g)) (c_end k') (WriteEnded (g_s g)) (c_all k') (g_sw g) ->
    GStep c d g (mkGst k' (g_s g) (g_cu g) (g_su g) (g_cfin g))
| G_server s' : SStep d (g_s g) s' -> Begins (s_all s') (g_cw g) ->
    FinFrom (s_end (g_s g)) (s_end s') (SendEnded (g_k g) \/ g_cfin g = true) (s_all s') (g_cw g) ->
    GStep c d g (mkGst (g_k g) s' (g_cu g) (g_su g) (g_cfin g))
| G_cu v : EarlyOk g -> GStep c d g (mkGst (g_k g) (g_s g) (g_cu g ++ v) (g_su g) (g_cfin g))
| G_cfin : c_mode (g_k g) = MSwitched -> GStep c d g (mkGst (g_k g) (g_s g) (g_cu g) (g_su g) true)
| G_su v : s_write (g_s g) = WSwitched -> s_left (g_s g) = [] -> s_end (g_s g) <> ELost ->
    GStep c d g (mkGst (g_k g) (g_s g) (g_cu g) (g_su g ++ v) (g_cfin g)).

Inductive GRun (c : ccfg) (d : scfg) (g : gst) : gst -> Prop :=
| GR_here : GRun c d g g
| GR_step g1 g2 : GRun c d g g1 -> GStep c d g1 g2 -> GRun c d g g2.

(** HF153: HF-III-C's joint execution is the part without new-protocol
    octets: every one of its runs is a run here. *)
Theorem jrun_grun c d k0 s0 k s : JRun c d (k0, s0) (k, s) -> GRun c d (mkGst k0 s0 [] [] false) (mkGst k s [] [] false).
Proof.
  intros R. remember (k0, s0) as a eqn:Ea. remember (k, s) as b eqn:Eb. revert k s Eb.
  induction R as [|b1 b2 R IH H]; intros k s Eb; subst.
  - injection Eb as <- <-. apply GR_here.
  - destruct b1 as [k1 s1]. specialize (IH k1 s1 eq_refl). eapply GR_step; [exact IH|].
    inversion H as [ka kb sa Ks B F|ka sa sb Ss B F]; subst.
    + apply (G_client c d (mkGst k1 s [] [] false) k); unfold g_sw; cbn [g_k g_s g_cu g_su]; rewrite ?app_nil_r; [exact Ks|intros X; destruct (X eq_refl)|exact B|exact F].
    + apply (G_server c d (mkGst k s1 [] [] false) s); unfold g_cw; cbn [g_k g_s g_cu g_su g_cfin]; rewrite ?app_nil_r; auto.
      intros E1 E2. destruct (F E1 E2) as [S1 S2]. auto.
Qed.

(** The two ends of a run here are runs of each end. *)
Theorem grun_ends c d g g' : GRun c d g g' -> KRun c (g_k g) (g_k g') /\ SRun d (g_s g) (g_s g') /\
  Begins (g_cu g) (g_cu g') /\ Begins (g_su g) (g_su g').
Proof.
  induction 1 as [|g1 g2 _ IH H]; [repeat split; try constructor; exists []; symmetry; apply app_nil_r|]. destruct IH as (K & S & U & V).
  destruct H as [k' Ks _ _ _|s' Ss _ _|v _|_|v _ _ _]; cbn [g_k g_s g_cu g_su]; repeat split; auto;
    try exact (KR_step _ _ _ _ K Ks); try exact (SR_step _ _ _ _ S Ss); apply begins_more; assumption.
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
  destruct H as [y E0 G|e E0 Ne|a m z b O R En|m z O R|a ws w k0 cl O L0 N Rp T Cc Cd To Sa|a ws w O L0 N Ls Rp Sw Sk|v u L0 O|G|G]; cbn [s_out s_left];
    try (destruct Ov as [X|[X|X]]; rewrite O in X; discriminate X); auto;
    rewrite L in L0; symmetry in L0; apply app_eq_nil in L0 as [-> ->]; rewrite ?app_nil_r; reflexivity.
Qed.

(** What holds of every run here: each end has received the beginning of
    what the other sent; a client that has begun the new protocol has
    its last request out, and that request asks for a switch; a server
    that has, has switched and written out its HTTP text. *)
Definition GInv (g : gst) : Prop :=
  Begins (s_all (g_s g)) (g_cw g) /\ Begins (c_all (g_k g)) (g_sw g) /\
  (g_cu g <> [] -> c_left (g_k g) = [] /\ exists l q, c_sent (g_k g) = l ++ [q] /\ AsksSwitch q) /\
  (g_su g <> [] -> s_left (g_s g) = [] /\ WOver (s_write (g_s g))).
Lemma ginv_step c d g g' : GInv g -> GStep c d g g' -> GInv g'.
Proof.
  intros (A & B & U & V) H. destruct H as [k' Ks Cs Bc Fc|s' Ss Bs Fs|v Ok|M|v W L Ne]; unfold GInv, g_cw, g_sw in *; cbn [g_k g_s g_cu g_su] in *.
  - split; [|split; [exact Bc|split; [|exact V]]].
    + destruct (list_eq_dec Byte.byte_eq_dec (g_cu g) []) as [E|E].
      * rewrite E, app_nil_r in *. exact (begins_trans _ _ _ A (proj1 (kstep_out _ _ _ Ks))).
      * destruct (U E) as [L _]. rewrite (proj1 (kstep_frozen _ _ _ Ks L (Cs E))). exact A.
    + intros E. destruct (U E) as [L (l & q & El & Aq)]. destruct (kstep_frozen _ _ _ Ks L (Cs E)) as [_ L']. split; [exact L'|]. exists l, q. rewrite (Cs E). auto.
  - split; [exact Bs|split; [|split; [exact U|]]].
    + destruct (list_eq_dec Byte.byte_eq_dec (g_su g) []) as [E|E].
      * rewrite E, app_nil_r in *. exact (begins_trans _ _ _ B (proj1 (sstep_out _ _ _ Ss))).
      * destruct (V E) as [L Ov]. rewrite (proj1 (sstep_frozen _ _ _ Ss L Ov)). exact B.
    + intros E. destruct (V E) as [L Ov]. destruct (sstep_frozen _ _ _ Ss L Ov) as (_ & L' & O'). auto.
  - destruct Ok as (Lq & L & _ & _ & _). split; [rewrite app_assoc; apply begins_more; exact A|]. split; [exact B|]. split; [intros _; auto|exact V].
  - auto.
  - split; [exact A|]. split; [rewrite app_assoc; apply begins_more; exact B|]. split; [exact U|]. intros _. split; [exact L|left; exact W].
Qed.
Theorem grun_inv c d g : GRun c d gfresh g -> GInv g.
Proof.
  induction 1 as [|g1 g2 _ IH H]; [|exact (ginv_step _ _ _ _ IH H)].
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
    inversion H as [ | | x1 q1 r c' l1 m1 z1 Rq G Hs | x1 q1 r c' Rq | | | | ]; subst.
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
Theorem up_split c d g : GRun c d gfresh g -> (forall a, In a (s_log (g_s g)) -> exists q, a = Took q) -> length (s_log (g_s g)) <= length (c_sent (g_k g)) ->
  exists v2 b, Texts (skipn (length (s_log (g_s g))) (c_sent (g_k g))) v2 /\ s_in (g_s g) ++ b = v2 ++ g_cu g.
Proof.
  intros R A Ln. destruct (grun_inv _ _ _ R) as ((b & Eb) & _ & U & _). destruct (grun_ends _ _ _ _ R) as (K & S & _ & _).
  pose proof (client_texts _ _ K) as T. pose proof (server_log _ _ S) as Q. unfold g_cw in Eb.
  destruct (list_eq_dec Byte.byte_eq_dec (g_cu g) []) as [E|E].
  - rewrite E, app_nil_r in Eb. rewrite E.
    destruct (seq_cut _ _ _ _ _ _ _ _ _ (b ++ c_left (g_k g)) [] Q A T Ln ltac:(rewrite app_assoc, <- Eb, app_nil_r; reflexivity)) as (v1 & v2 & Ev & T1 & T2 & Z).
    exists v2, (b ++ c_left (g_k g)). split; [exact T2|]. exact Z.
  - destruct (U E) as [L _]. rewrite L, app_nil_r in T.
    destruct (seq_cut _ _ _ _ _ _ _ _ _ b (g_cu g) Q A T Ln (eq_sym Eb)) as (v1 & v2 & Ev & T1 & T2 & Z).
    exists v2, b. split; [exact T2|]. exact Z.
Qed.

(** HF155: where the server has read every request the client sent as
    HTTP, what it has not read as HTTP is the beginning of the client's
    new-protocol octets: the two ends cut the client's stream at the same
    place.  After a switch ([server_switch]) that is what the server
    reads as the new protocol. *)
Corollary up_cut c d g : GRun c d gfresh g -> (forall a, In a (s_log (g_s g)) -> exists q, a = Took q) -> length (s_log (g_s g)) = length (c_sent (g_k g)) ->
  exists b, s_in (g_s g) ++ b = g_cu g.
Proof.
  intros R A Ln. destruct (up_split _ _ _ R A ltac:(lia)) as (v2 & b & T2 & Z). rewrite Ln, skipn_all in T2.
  inversion T2; subst. exists b. exact Z.
Qed.

Lemma nth_skipn_cons {A : Type} (l : list A) n a : nth_error l n = Some a -> skipn n l = a :: skipn (S n) l.
Proof. revert l. induction n as [|n IH]; intros [|b l] E; cbn in *; try discriminate E; [injection E as ->; reflexivity|exact (IH l E)]. Qed.

(** HF156: and where the client sent HTTP requests behind the one the
    server switched on, the server reads their text as the new protocol:
    what it has not read as HTTP begins with the text of the next one. *)
Corollary pipelined_cut c d g q : GRun c d gfresh g -> (forall a, In a (s_log (g_s g)) -> exists q, a = Took q) ->
  nth_error (c_sent (g_k g)) (length (s_log (g_s g))) = Some q ->
  exists u v2 b cl, ReqOctets strict u q cl /\ s_in (g_s g) ++ b = u ++ v2 ++ g_cu g.
Proof.
  intros R A N. assert (Ln : length (s_log (g_s g)) <= length (c_sent (g_k g))) by (apply Nat.lt_le_incl; apply nth_error_Some; congruence).
  destruct (up_split _ _ _ R A Ln) as (v2 & b & T2 & Z).
  rewrite (nth_skipn_cons _ _ _ N) in T2. inversion T2 as [|q0 u cl qs v U T E1 E2]; subst. exists u, v, b, cl. rewrite <- app_assoc in Z. auto.
Qed.

(** HF155 (the other direction, the server's side): once the server
    sends the new protocol, its stream is the texts of all its response
    groups, the switching one last, and then exactly that protocol's
    octets.  Where the client cuts it is the client's reading of those
    groups (HF-III-D's response correspondence); see the report. *)
Theorem down_server c d g : GRun c d gfresh g -> g_su g <> [] ->
  SwitchedOn (g_s g) /\ s_left (g_s g) = [] /\ g_sw g = s_out (g_s g) ++ g_su g /\ exists k, Replies (s_log (g_s g)) (s_said (g_s g)) (s_out (g_s g)) k.
Proof.
  intros R Ne. destruct (grun_inv _ _ _ R) as (_ & _ & _ & V). destruct (V Ne) as [L Ov]. destruct (grun_ends _ _ _ _ R) as (_ & S & _ & _).
  assert (Sw : SwitchedOn (g_s g)).
  { clear V L Ov S. induction R as [|g1 g2 R1 IH H]; [destruct (Ne eq_refl)|].
    destruct (grun_inv _ _ _ R1) as (_ & _ & _ & V1). destruct (grun_ends _ _ _ _ R1) as (_ & S1 & _ & _).
    destruct H as [k' Ks _ _ _|s' Ss _ _|v _|_|v W L N]; cbn [g_s g_su] in *; try exact (IH Ne).
    - destruct (list_eq_dec Byte.byte_eq_dec (g_su g1) []) as [E|E]; [destruct (Ne E)|].
      destruct (V1 E) as [L1 O1]. destruct (over_step _ _ _ O1 Ss) as (_ & E1 & E2 & E3 & _). exact (switched_on_keep _ _ E1 E3 E2 (IH E)).
    - exact (server_switch _ _ S1 W). }
  split; [exact Sw|]. split; [exact L|]. split; [reflexivity|].
  destruct (si_said _ _ (run_inv _ _ _ (fresh_inv d) S)) as (k & Rp & _). destruct Sw as (l & q & l' & ws & El & Ed & _).
  rewrite Ed, firstn_all, L, app_nil_r in Rp. exists k. exact Rp.
Qed.

(** ** 5. A tunnel intermediary (RFC 9110 §9.3.6)

    Once a tunnel is formed, the intermediary "restrict[s] its behavior to
    blind forwarding of data, in both directions": what it sends to one
    side is, in order, what came from the other.  "A tunnel is closed when
    a tunnel intermediary detects that either side has closed its
    connection: the intermediary MUST attempt to send any outstanding data
    that came from the closed side to the other side, close both
    connections, and then discard any remaining data left undelivered."
    The attempt can fail only where the other side is gone too: the
    condition on [T_close] is for a side that closed normally while the
    other is still open.  Nothing is said of when it closes otherwise. *)
Record tun := mkTun { t_din : bytes; t_uout : bytes; t_uin : bytes; t_dout : bytes; t_dend : ending; t_uend : ending; t_shut : bool }.
Definition tfresh : tun := mkTun [] [] [] [] EOpen EOpen false.

Inductive TStep (t : tun) : tun -> Prop :=
| T_down_in y : t_dend t = EOpen -> t_shut t = false -> TStep t (mkTun (t_din t ++ y) (t_uout t) (t_uin t) (t_dout t) (t_dend t) (t_uend t) (t_shut t))
| T_up_in y : t_uend t = EOpen -> t_shut t = false -> TStep t (mkTun (t_din t) (t_uout t) (t_uin t ++ y) (t_dout t) (t_dend t) (t_uend t) (t_shut t))
| T_up v : t_shut t = false -> Begins (t_uout t ++ v) (t_din t) -> TStep t (mkTun (t_din t) (t_uout t ++ v) (t_uin t) (t_dout t) (t_dend t) (t_uend t) (t_shut t))
| T_down v : t_shut t = false -> Begins (t_dout t ++ v) (t_uin t) -> TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t ++ v) (t_dend t) (t_uend t) (t_shut t))
| T_dend e : t_dend t = EOpen -> e <> EOpen -> TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) e (t_uend t) (t_shut t))
| T_uend e : t_uend t = EOpen -> e <> EOpen -> TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) (t_dend t) e (t_shut t))
| T_close : (t_dend t = EFin -> t_uend t = EOpen -> t_uout t = t_din t) -> (t_uend t = EFin -> t_dend t = EOpen -> t_dout t = t_uin t) ->
    TStep t (mkTun (t_din t) (t_uout t) (t_uin t) (t_dout t) (t_dend t) (t_uend t) true).

Inductive TRun (t : tun) : tun -> Prop :=
| TR_here : TRun t t
| TR_step t1 t2 : TRun t t1 -> TStep t1 t2 -> TRun t t2.

(** HF159: blind forwarding: what the intermediary sent each way is the
    beginning of what came from the other side, unchanged and in order. *)
Theorem tunnel_blind t : TRun tfresh t -> Begins (t_uout t) (t_din t) /\ Begins (t_dout t) (t_uin t).
Proof.
  induction 1 as [|t1 t2 _ IH H]; [split; exists []; reflexivity|]. destruct IH as [A B].
  destruct H as [y E S|y E S|v S Bv|v S Bv|e E N|e E N|F1 F2]; cbn [t_din t_uout t_uin t_dout]; split; auto using begins_more.
Qed.

(** HF160: the close.  Once closed, the intermediary forwards nothing
    more; and if it closed after a side ended normally, while the other
    was still there, all that came from that side had gone to the other. *)
Theorem tunnel_closed t t' : TRun t t' -> t_shut t = true ->
  t_shut t' = true /\ t_uout t' = t_uout t /\ t_dout t' = t_dout t /\ t_din t' = t_din t /\ t_uin t' = t_uin t.
Proof.
  intros R S. induction R as [|t1 t2 _ IH H]; [auto|]. destruct IH as (S1 & E1 & E2 & E3 & E4).
  destruct H as [y E S0|y E S0|v S0 Bv|v S0 Bv|e E N|e E N|F1 F2]; cbn [t_shut t_din t_uout t_uin t_dout] in *; try (rewrite S1 in S0; discriminate S0); auto.
Qed.
Theorem tunnel_flushed t t' : TStep t t' -> t_shut t = false -> t_shut t' = true ->
  (t_dend t' = EFin -> t_uend t' = EOpen -> t_uout t' = t_din t') /\ (t_uend t' = EFin -> t_dend t' = EOpen -> t_dout t' = t_uin t').
Proof.
  intros H S S'. destruct H as [y E S0|y E S0|v S0 Bv|v S0 Bv|e E N|e E N|F1 F2]; cbn [t_shut t_din t_uout t_uin t_dout t_dend t_uend] in *;
    try (rewrite S in S'; discriminate S'). auto.
Qed.
