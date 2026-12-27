(** Every execution of the reference programs, in the supported domain and
    under the stated conditions on its surroundings, meets those of HF's
    final entries that are collected in [ProvedConformance].

    [ProvedConformance] is not all that HF asks of these roles.  It is the
    part with a proof.  The entries that apply to these programs and have
    no proof, or only part of one, are listed in ref/CONFORMANCE.md under
    their own heading, and scripts/ref-conformance.py keeps that list equal
    to the verdicts; the theorem below says nothing about them.

    An execution is a run of one connection controller: any octets from
    the peer, cut and delayed in any way, ended at any point, and any
    division of the writes. The entries collected here are those of
    docs/hf-role-entry.md that apply and are proved; ref/CONFORMANCE.md goes
    through that list, name by name. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require HFSwitch HFIngress HFIngressDecision HFIngressLines HFH1Receive HFClientStream HFResource HFOrigin HFTargetUri HFH3Session HFUri HFH2Control HFH2State RefH2
  RefH2Run RefH2Conform RefH3 RefH3Audit RefH3Run RefH3Conform RefH2Watch.
From FvHttp Require RefServer RefCore RefLife RefTimed RefTrace RefConform RefOutcome RefSwitch RefIngress RefVerdict RefDesk.
From FvHttp Require RefOutbound RefSend RefUser RefUserLife RefUserText RefUserWait RefUserSend RefEndpoint RefTransport RefClient.
From FvHttp Require RefRelay RefProxy HFInterleave.
From FvHttp Require Import Bytes Spec Exec Response RSer SpRun Mono HFOctets HFContext HFAuthority.
Import ListNotations.

(** ** HTTP/1.1 origin server *)
Module Origin1.
Import HFServerConn HFServerRead HFDuplex HFLimits HFH1Lifetime RefServer RefCore RefLife RefTimed RefTrace RefConform RefDesk.
(** Each verdict on the input. *)
Definition judged e x :=
  (match server_says reader e x with
   | SRead q z c => HFIngress.compatible q -> HFIngressDecision.decision no_limits Should e x (SRead q z c) /\
       HFIngressLines.lines_checked lenient_req (fun _ => False) no_limits Should e x (SRead q z c)
   | v => HFIngressDecision.decision no_limits Should e x v end) /\
  forall q r w n, server e x = Send (Some q) r w n ->
    ServerActs no_limits Should e x (Some q) [r] w false n /\ (exists z, RefEndpoint.Answered e x q z r n) /\
    HFH1Receive.after_request q (match n with Stop => true | _ => false end) (RefEndpoint.ends n).
(** The output that ends the connection, or HTTP on it. *)
Definition last_output d evs e x p w n rs t ps qs :=
  RefOutcome.ending_with (timestamp d) t e x p ps qs w n /\
  (n = Last -> exists a, last_ok d e x w a /\ server_lifetime Should (life rs ++ last_events a)) /\
  ((n = Last \/ exists z, n = Handoff z) ->
    match server_says reader e x with
    | SRefuse (Some st) => p = None -> forall m, AnswersFor x m -> RefusalEntry x (Refused st m) ->
        exists s ss l, RfcRefusalPath origin (s :: ss) /\ s_all s = got evs /\ s_log s = l ++ [Refused st m] /\ only_taken l /\ s_write s = WLast
    | _ => exists s ss, RfcRefusalPath origin (s :: ss) /\ s_all s = got evs /\ s_out s = put evs ++ w /\ represents e n s end) /\
  (forall z, n = Handoff z -> p = None /\ exists u q cl r v, x = u ++ z /\ ReqOctets lenient_req u q cl /\
    RefSwitch.authorized q r /\ w = wire (timestamp d) r v /\ HFSwitch.Switched q [RefRender.message (timestamp d) r]).
Definition conforms i o := exists evs e x p xs ws t ps qs s ss rs,
  Run clocked evs e x p /\ server_conforms evs e x p xs ws t ps qs s ss rs /\ judged e x /\
  ((got evs = i /\ put evs = o) \/
   exists d w n more sent rest, drive_with (timestamp d) e x p = Output w n /\ last_output d evs e x p w n rs t ps qs /\
     got evs ++ more = i /\ put evs ++ sent = o /\ whole e x n w ++ more = sent ++ rest /\
     (more <> [] -> exists z, n = Handoff z)).
Lemma judges e x : judged e x.
Proof.
  split; [|intros; now apply RefEndpoint.serve_checked].
  pose proof (RefIngress.verdict_decided no_limits Should e x) as V. pose proof (RefIngress.read_checked_lines (fun _ => False) no_limits Should e x) as L.
  destruct (server_says reader e x) as [q z c|a| |]; try exact V. intros K. split; [exact (V K)|exact (L _ _ _ eq_refl K)].
Qed.
Lemma last_right d evs e x p w n xs ws t ps qs s ss rs : Run clocked evs e x p -> server_conforms evs e x p xs ws t ps qs s ss rs ->
  drive_with (timestamp d) e x p = Output w n -> last_output d evs e x p w n rs t ps qs.
Proof.
  intros R C D. pose proof (RefOutcome.next_action _ _ _ _ _ _ _ _ _ (tr_pending _ _ _ _ _ _ _ _ _ (sc_session _ _ _ _ _ _ _ _ _ _ _ _ C)) D) as N.
  split; [exact N|]. split; [|split].
  - intros ->. exact (proj2 (server_last _ _ _ _ _ _ _ _ _ _ _ _ _ _ R C D)).
  - intros E. destruct (server_says reader e x) as [q z c|[st|]| |] eqn:S; try (eapply last_path; eauto; congruence).
    intros -> m A F. destruct (refused_path (timestamp d) _ _ _ _ _ _ (run_running _ _ _ _ _ R) S A F) as (s' & ss' & l & P1 & P2 & P3 & P4 & _ & P6). eauto 10.
  - intros z ->. destruct (RefSwitch.drive_switch _ _ _ _ _ _ D) as (P & u & q & cl & r & v & X & Q & _ & A & W & S & _).
    split; [exact P|]. exists u,q,cl,r,v. auto.
Qed.
Theorem holds t k : attends t k -> conforms (in_of t) (out_of t).
Proof.
  intros A. destruct (desk_attended _ _ A) as [evs e x p R G P|evs e x p d w n sent rest R D G W P|evs e x p d w z more sent rest [R D] G M P];
    destruct (server_running _ _ _ _ R) as (xs & ws & t' & ps & qs & s & ss & rs & C);
    exists evs,e,x,p,xs,ws,t',ps,qs,s,ss,rs; (split; [exact R|]); (split; [exact C|]); (split; [apply judges|]).
  - left. auto.
  - right. exists d,w,n,[],sent,rest. split; [exact D|]. split; [eapply last_right; eauto|]. rewrite !app_nil_r. repeat split; auto. congruence.
  - right. exists d,w,(Handoff z),more,((w ++ RefServer.opening e x ++ z) ++ sent),rest. split; [exact D|]. split; [eapply last_right; eauto|].
    split; [exact G|]. split; [exact P|]. split; [cbn [whole]; now rewrite M, <- !app_assoc|eauto].
Qed.
End Origin1.

(** ** HTTP/1.1 client *)
Module User1.
Import HFServerRead HFClientConn HFH1Lifetime HFPipe HFClientStream HFExpect RefClient RefOutbound RefUser RefUserLife RefUserText RefUserWait RefUserSend.
Record conforms m t h b chunk expect up count (u0 u : user) : Prop := {
  (** The request: role conditions, framing, target and Host. *)
  u1_request : exists w n p, build_safe m t h b chunk expect up = Some (w,n) /\ x_q p = cli_req m t h b chunk expect up /\ x_all p = w /\
    PlanOk p /\ (exists w' v, w = w' ++ v /\ outgoing Should cli_user chunk (negb chunk) (cli_req m t h b chunk expect up) w' v) /\
    (exists z j, j <= count /\ c_sent (u_conn u) = repeat (cli_req m t h b chunk expect up) j /\ c_out (u_conn u) ++ z = copies w j);
  u1_target : exists v, HFTargetUri.target_of clear_conn (cli_req m t h b chunk expect up) = Some v /\
    HFRequestFields.TargetSaid (about (cli_req m t h b chunk expect up) v expect) (cli_req m t h b chunk expect up);
  (** The connection, with the pace and the lifetime of its requests. *)
  u1_run : PRun ua (fun _ => None) false false cfresh (u_conn u);
  u1_life : exists evs, Trace ua (u_conn u) evs /\ client_lifetime (evs ++ [Closed]);
  (** The next reading, with what must follow a suspect response. *)
  u1_reading : RefEndpoint.PollOk (u_conn u) (fst (RefTransport.guarded_poll (u_conn u)));
  (** One request, together with any server: waiting for 100 and early answers. *)
  u1_exchange : count = 1 -> forall by_ relay, let c := client_cfg expect by_ relay in
    exists p, x_q p = cli_req m t h b chunk expect up /\
    forall v s, Joint c p (snd (user_next u0)) v s -> c_end (u_conn v) = EOpen ->
      exchange cli_user c p s chunk (negb chunk) /\ s = view v (c_timed s) s }.
Theorem holds m t h b chunk expect up count serial u0 u :
  user_session m t h b chunk expect up count serial = Some u0 -> URun u0 u -> conforms m t h b chunk expect up count u0 u.
Proof.
  unfold user_session. destruct (build_safe m t h b chunk expect up) as [[w n]|] eqn:B; [|discriminate].
  destruct (_ && _) eqn:G; [|discriminate]. intros O R.
  destruct (client_sends _ _ _ _ _ _ _ _ _ B) as (p & P1 & P2 & P3 & P4 & P5 & w' & v & P6 & P7).
  assert (F : u_conn u0 = cfresh).
  { unfold user_open in O. destruct (if expect then Some n else None); [destruct (repeat w count) as [|? [|]]; try discriminate|]; injection O as <-; reflexivity. }
  constructor.
  - exists w,n,p. split; [exact B|]. split; [exact P1|]. split; [exact P2|]. split; [exact P5|]. split; [exists w',v; split; [congruence|exact P7]|].
    destruct (user_text _ _ _ P4 _ _ _ _ O R) as (j & z & J & S & T). exists z,j. auto.
  - assert (K : target_check (cli_req m t h b chunk expect up) = true).
    { unfold build_safe in B. cbv zeta in B. destruct (_ && target_check _) eqn:K; [|discriminate]. now apply andb_true_iff in K. }
    destruct (target_check_ok _ expect K) as (a & A1 & _ & A3). eauto.
  - rewrite <- F. exact (user_paced _ _ R).
  - exact (user_life _ _ _ _ _ O R).
  - apply RefEndpoint.poll_checked.
  - intros -> by_ relay. cbn [repeat] in O.
    destruct (client_exchange _ _ _ _ _ _ _ _ _ (serial || negb (can_pipeline m)) by_ relay B) as (p' & u' & Q1 & _ & _ & Q4 & _ & Q6).
    rewrite Q4 in O. injection O as <-. exists p'. split; [exact Q1|exact Q6].
Qed.
End User1.

(** ** HTTP/1.1 proxy *)
Module Relay1.
Import HFContext HFServerRead HFClientRead HFServerConn HFClientConn HFInterleave HFProxy RefProxy RefRelay.
Record conforms (t : list event) (r : relay) : Prop := {
  (** Both sides are runs of HF's connections; each request goes upstream
      once at most, on a connection of its own, and each answer comes from
      there or is one of the proxy's own. The connections of this world
      carried the octets of [t], which is all that happened. *)
  p1_world : exists w, relays w /\ Corresponds t r w /\ SRun hop sfresh (w_srv w) /\
    (forall c i k, nth_error (w_ups w) c = Some (i,k) -> KRun upc cfresh k) /\ Linked w /\
    forall below above, srv below = hop -> cli above = upc -> forall c i k peer past, nth_error (w_ups w) c = Some (i,k) ->
      roles (link_to below above w c i) /\ aligned (link_to below above w c i) (here w) (Pt k peer past);
  (** The same from the octets alone: the requests as they are read from
      what came, the connection each was sent on, and the source of every
      response in what was written. *)
  p1_history : ProxyHistory (ledger t) (r_out r);
  (** Reading downstream, and what is made of a request. *)
  p1_request : forall q u z cl, proxy_in (r_dend r) (r_down r) = Forward q u z cl ->
    (exists c, HFIngressDecision.decision no_limits Should (r_dend r) (r_down r) (SRead q z c) /\
      HFIngressLines.lines_checked lenient_req (fun _ => False) no_limits Should (r_dend r) (r_down r) (SRead q z c)) /\
    HFH1Receive.after_request q cl (if cl then HFIngressRun.Ended else HFIngressRun.Open) /\
    exists a c, FwdReq Should gateway q a /\ ReqOctets strict u a c;
  (** Reading upstream, and what is made of a response. *)
  p1_response : forall q tail last e x w z again, r_phase r = Hearing q tail last e x -> proxy_out q last e x = Deliver w z again ->
    exists s a k c, ClientSays RoleProxy e (req_method q) x (CRead s z k) /\ ~ HFH1Receive.old_transfer (rsp_version s) (rsp_fields s) /\
      FwdResp Should gateway (req_method q) s a /\ RspOctets rstrict (req_method q) (rser a) a c }.
Theorem holds t r : RelayExec t r -> conforms t r.
Proof.
  intros R. constructor.
  - destruct (relay_history _ _ R) as (w & W & T). exists w. split; [exact W|]. split; [exact T|]. split; [now apply relays_down|]. split; [now apply relays_up|].
    split; [now apply relays_linked|]. intros below above B A c i k peer past N. now apply upstream_aligned.
  - now apply proxy_history.
  - intros q u z cl E. destruct (proxy_read_checked _ _ _ _ _ _ E) as [A B]. split; [exact A|]. split; [exact B|].
    destruct (proxy_forward _ _ _ _ _ _ E) as (_ & _ & a & c & F & O & _). eauto.
  - intros q tail last e x w z again _ E. destruct (proxy_back _ _ _ _ _ _ _ E) as (s & a & k & c & _ & F & _ & _ & _ & O & _ & _ & _ & S & U).
    exists s,a,k,c. split; [exact S|]. split; [|auto]. intros X. unfold unusable in U. rewrite (RefEndpoint.old_unsafe _ X), orb_true_r in U. discriminate.
Qed.
End Relay1.

(** ** The programs, one connection at a time *)
Inductive execution :=
| Server1 (t : list RefDesk.desk_event) (k : RefDesk.desk)
| Client1 (m t h b : bytes) (chunk expect up : bool) (count : nat) (serial : bool) (u : RefUser.user)
| Proxy1 (t : list RefRelay.event) (r : RefRelay.relay)
| Mux2 (m0 : RefH2Run.mux) (t : list RefH2Run.act) (m : RefH2Run.mux)
| Quic3 (server : bool) (name : bytes) (jobs : list RefH3Run.job3) (t : RefH3Run.trace3) (c : RefH3Run.conn3).
Definition RefExec e :=
  match e with
  | Server1 t k => RefDesk.attends t k
  | Client1 m t h b chunk expect up count serial u =>
      exists u0, RefUser.user_session m t h b chunk expect up count serial = Some u0 /\ RefUser.URun u0 u
  | Proxy1 t r => RefRelay.RelayExec t r
  | Mux2 m0 t m => RefH2Run.opened m0 /\ RefH2Run.runs m0 t m
  | Quic3 server name jobs t c => RefH3Run.runs3 (RefH3Run.conn3_open server name jobs) t c end.
(** Over HTTP/1.1 every input and every accepted command is supported.
    The two others give up on a connection that uses what they do not
    support; [unsupported] below says what that leaves. *)
Definition Supported e :=
  match e with
  | Mux2 _ _ m => RefH2Run.m_phase m <> RefH2Run.Failed
  | Quic3 _ _ _ _ c => RefH3Run.c_dead c = false
  | _ => True end.

Section Surroundings.
Context {Addr Cert : Type} (W : world Addr Cert) (ch : channel Addr Cert) (o : HFOrigin.origin).
Definition plain_client := HFOrigin.o_scheme o = HFResource.Http /\ Located W ch o.
(** What the program relies on and cannot see: where the connection goes,
    and whom the certificate names. *)
Definition EnvOK e :=
  match e with
  | Client1 m t h b chunk expect up _ _ _ => plain_client /\
      forall v, HFTargetUri.target_of RefOutbound.clear_conn (RefOutbound.cli_req m t h b chunk expect up) = Some v -> HFOrigin.origin_of v = Some o
  | Mux2 _ _ m => RefH2Run.m_who m = HFH2Control.Client -> plain_client
  | Quic3 server _ _ _ _ => HFOrigin.o_scheme o = HFResource.Https /\ Verified W ch o /\ (server = false -> Located W ch o /\ ch_host ch = HFOrigin.o_host o)
  | _ => True end.
Definition may_ask := MaySend Should W UserAgent (mkStep true false false false) ch o /\ Authoritative W ch o.
Definition ProvedConformance e :=
  match e with
  | Server1 t _ => Origin1.conforms (RefDesk.in_of t) (RefDesk.out_of t)
  | Client1 m t h b chunk expect up count serial u => may_ask /\
      exists u0, RefUser.user_session m t h b chunk expect up count serial = Some u0 /\ User1.conforms m t h b chunk expect up count u0 u
  | Proxy1 t r => Relay1.conforms t r
  | Mux2 _ t m =>
      (exists l, RefH2Conform.H2Conforms (RefH2Run.m_who m) (RefH2Run.wrote t ++ RefH2Run.k_left (RefH2Run.m_link m)) (RefH2Run.came t) l) /\
      (RefH2Run.m_who m = HFH2Control.Client -> may_ask /\ forall rs, RefH2Run.mux_next m = RefH2Run.H2Report rs ->
        Forall2 (fun ij r => RefH2Conform.answered_as ij r (RefH2Watch.w_seen (RefH2Run.k_watch (RefH2Run.m_link m)))) (RefH2.numbered 1 (RefH2Run.m_jobs m)) rs)
  | Quic3 server name jobs t c =>
      RefH3Conform.H3Conforms server t (RefH3Run.c_rows c) /\
      (server = true -> Forall (fun r => RefH3Run.addressed name (RefH3Audit.asked_events r) = true) (RefH3Run.c_rows c) /\ Verified W ch o) /\
      (server = false -> may_ask /\ HFH3Session.request_on W ch o True /\
        forall e bs, In (RefH3Run.H3Give bs) (snd (RefH3Run.conn3_did c e)) ->
          Forall2 (fun (j : RefH3Run.job3) b => exists r, In r (RefH3Run.c_rows (fst (RefH3Run.conn3_did c e))) /\ RefH3Audit.r_method r = RefH3.ref3_method (fst j) /\
            RefH3Audit.contents (RefH3Audit.asked_events r) = snd j /\ RefH3Audit.contents (RefH3Audit.answered_events r) = b) jobs bs) end.

Lemma plain_asks : plain_client -> may_ask.
Proof. intros [S L]. split; [intros E; congruence|]. unfold Authoritative. rewrite S. now left. Qed.
Lemma secure_asks : HFOrigin.o_scheme o = HFResource.Https -> Verified W ch o -> Located W ch o -> ch_host ch = HFOrigin.o_host o ->
  may_ask /\ HFH3Session.request_on W ch o True.
Proof.
  intros S V L H. assert (A : Acceptable W ch o) by (destruct V as (k & K & i & I); exists k; split; [exact K|left; exists i; exact I]).
  split; [split|].
  - intros _. split; [destruct V as (k & K & _); congruence|]. split; [now left|reflexivity].
  - unfold Authoritative. rewrite S. split; [exact V|now left].
  - split; [left; split; [exact S|exact L]|]. split; [intros _; exact I|intros _; exact A].
Qed.
Theorem ref_conforms e : RefExec e -> Supported e -> EnvOK e -> ProvedConformance e.
Proof.
  destruct e as [t k|m t h b chunk expect up count serial u|t r|m0 t m|server name jobs t c]; cbn [RefExec Supported EnvOK ProvedConformance].
  - intros A _ _. now apply (Origin1.holds t k).
  - intros (u0 & O & R) _ [P _]. split; [now apply plain_asks|]. exists u0. split; [exact O|]. exact (User1.holds _ _ _ _ _ _ _ _ _ _ _ O R).
  - intros R _ _. now apply Relay1.holds.
  - intros [O R] S P. split; [now apply (RefH2Conform.mux_conforms m0)|]. intros C. split; [now apply plain_asks, P|].
    intros rs N. now apply (RefH2Conform.mux_reports m0 t).
  - intros R _ (S & V & L). split; [exact (RefH3Conform.h3_conforms _ _ _ _ _ R)|]. split.
    + intros ->. split; [exact (RefH3Conform.h3_addressed _ _ _ _ R)|exact V].
    + intros ->. destruct (L eq_refl) as [L1 L2]. destruct (secure_asks S V L1 L2) as [A B]. split; [exact A|]. split; [exact B|].
      intros e bs I. exact (RefH3Conform.h3_reports _ _ _ _ _ _ R I).
Qed.
End Surroundings.

(** Outside the supported domain the connection is given up: nothing more
    is sent, and what was sent before is still in order. *)
Theorem unsupported e : RefExec e -> ~ Supported e ->
  match e with
  | Mux2 _ t m => RefH2Run.mux_next m = RefH2Run.H2Broken /\ (forall x, RefH2Run.mux_did m x = m) /\
      exists l x w, RefH2Watch.Kept (RefH2Run.m_who m) (RefH2Run.judge (RefH2Run.m_who m)) l w /\
        RefH2Run.wrote t ++ RefH2Run.k_left (RefH2Run.m_link m) = HFH2Control.prefix (RefH2Run.m_who m) ++ x /\ RefH2Run.carried x (RefH2Run.side HFH2State.Local l) []
  | Quic3 server _ _ t c => RefH3Conform.H3Conforms server t (RefH3Run.c_rows c) /\ forall x, RefH3Run.conn3_did c x = (c,[])
  | _ => False end.
Proof.
  destruct e as [t k|m t h b chunk expect up count serial u|t r|m0 t m|server name jobs t c]; cbn [RefExec Supported]; try tauto.
  - intros [O R] N. assert (F : RefH2Run.m_phase m = RefH2Run.Failed) by (destruct (RefH2Run.m_phase m); try reflexivity; exfalso; apply N; discriminate).
    split; [exact (proj2 (RefH2Conform.mux_stops m RefH2Run.H2Gone F))|]. split; [intros x; exact (proj1 (RefH2Conform.mux_stops m x F))|].
    exact (RefH2Conform.mux_failed _ _ _ O R F).
  - intros R N. split; [exact (RefH3Conform.h3_conforms _ _ _ _ _ R)|]. apply (RefH3Conform.dead_forever _ _ _ R). destruct (RefH3Run.c_dead c); [reflexivity|now destruct N].
Qed.

