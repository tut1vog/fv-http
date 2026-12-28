(** Every execution of the reference programs, under the stated conditions
    on its surroundings, meets those of HF's final entries that are
    collected in [ProvedConformance], unless the program has given up the
    connection; and then [PermittedAbort] says why.  Over HTTP/2 and
    HTTP/3 they are met even then ([http2_conforms], [http3_conforms]).
    [SupportedInput] is known in advance; with it no connection is given up.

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
From FvHttp Require Sound HFSwitch HFIngress HFIngressDecision HFIngressLines HFH1Receive HFClientStream HFResource HFOrigin HFTargetUri HFH3Session HFUri HFH2Control HFH2State RefH2
  RefH2Run RefH2Conform RefH2Abort RefH3Run RefH3App RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH2Watch HFTranslateTarget RefAim RefH2Message HFH2AuditSession H2Enc.
From FvHttp Require HFH2StartCompletion RefH2Pair RefH2Origin RefH2Closed RefH2Support RefH3Pair RefH3Closed RefH3Wide RefH3Life RefH3Through RefH3Dynamic RefH3Twin RefH3Finish RefH3Lone RefH3Writes RefH3Tried RefH3Any RefH3Fair.
From FvHttp Require RefServer RefCore RefLife RefTimed RefTrace RefConform RefOutcome RefSwitch RefIngress RefVerdict RefDesk RefOriginConform.
From FvHttp Require RefOutbound RefSend RefUser RefUserLife RefUserText RefUserWait RefUserSend RefEndpoint RefTransport RefClient.
From FvHttp Require RefRelay RefProxy RefRelayJoint RefRelayConform HFInterleave HFExpectConn.
From FvHttp Require RefIncomplete RefClosing RefEntries RefClosed.
From FvHttp Require Import Bytes Grammar Spec Exec Response RSer SpRun Mono HFOctets HFContext HFAuthority.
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
(** A request that breaks off: no request is taken out of it, and the
    connection closes, after an error response. *)
Definition breaks_off p := forall d x m t minor fs data reason, Head lenient_req x (m,t,(1,minor)) fs data -> m <> s_CONNECT ->
  HFH1Receive.partial lenient_req (HFH1Detail.request_kind fs) fs data ->
  HFH1Receive.record_end lenient_req (HFH1Detail.request_kind fs) fs data reason (RefIncomplete.desk_does (server (HFH1Receive.ending_of reason) x)) /\
  exists w, desk_decide d (Look (HFH1Receive.ending_of reason) x p) = Putting w Leave.
(** A change of protocol: what the request asked for and what was allowed. *)
Definition changes e x p := forall d w z, drive_with (timestamp d) e x p = Output w (Handoff z) ->
  p = None /\ exists u q cl r v, x = u ++ z /\ ReqOctets lenient_req u q cl /\
    RefSwitch.authorized q r /\ w = wire (timestamp d) r v /\ HFSwitch.Switched q [RefRender.message (timestamp d) r] /\
    (** the exchange of a CONNECT, or the terms of an Upgrade *)
    (req_method q = s_CONNECT /\ HFExchange.Exchange RefSwitch.service_app (RefDuty.choices 200) Should tt q tt (HFStatus.to_resp (RefRender.message (timestamp d) r)) \/
     req_method q <> s_CONNECT /\ HFRenegotiate.accepted RefObligations.ref_proto q [] (RefRender.message (timestamp d) r)).
(** The answer to the request at hand: its target is one that may be
    served, and conditions are judged for registered methods only. Those
    given before are in [RefOriginConform.dutiful]. *)
Definition serves e x := forall d q z c r w k, server_says reader e x = SRead q z c -> reply q (connection_close q c) = (r,w,k) -> k <> CTunnel ->
  RefEntries.entry_duties q (RefCalendar.dated d r).
(** A request that says "close", whatever its method: once it is answered,
    the program only writes that answer and stops. It reads nothing more,
    and what came after the request is not in what it writes. *)
Definition closes e x p := forall d q z c, server_says reader e x = SRead q z c -> HFClientRead.says_close (req_fields q) = true -> owes_100 q p = false ->
  exists r u, reply q true = (r,u,CClose) /\ HFClientRead.says_close (rsp_fields r) = true /\ (req_method q = s_CONNECT -> 300 <= rsp_status r) /\
    desk_decide d (Look e x p) = Putting (wire (timestamp d) r u) Leave /\
    (forall k, RefClosing.Goes (Putting (wire (timestamp d) r u) Leave) k -> k = Over \/ exists done rest, k = Putting rest Leave /\ wire (timestamp d) r u = done ++ rest) /\
    exists k, RefClosing.Goes (Putting (wire (timestamp d) r u) Leave) k /\ desk_next k = DStop.
(** One run of the program with its session and with HF's server machine
    ([RefOriginConform.origin_run]); [over]: it has closed. *)
Definition conforms i o over := exists evs e x p xs ws t ps qs s ss rs last,
  RefOriginConform.origin_run i o over evs e x p xs ws t ps qs s ss rs last /\ judged e x /\ changes e x p /\ breaks_off p /\ closes e x p /\ serves e x.
Lemma judges e x : judged e x.
Proof.
  split; [|intros; now apply RefEndpoint.serve_checked].
  pose proof (RefIngress.verdict_decided no_limits Should e x) as V. pose proof (RefIngress.read_checked_lines (fun _ => False) no_limits Should e x) as L.
  destruct (server_says reader e x) as [q z c|a| |]; try exact V. intros K. split; [exact (V K)|exact (L _ _ _ eq_refl K)].
Qed.
Theorem holds t k : attends t k -> conforms (in_of t) (out_of t) (RefOriginConform.over_now k).
Proof.
  intros A. destruct (RefOriginConform.origin_holds _ _ A) as (evs & e & x & p & xs & ws & t' & ps & qs & s & ss & rs & last & C).
  exists evs,e,x,p,xs,ws,t',ps,qs,s,ss,rs,last. split; [exact C|]. split; [apply judges|].
  split; [|split; [intros d x' m t0 minor fs data reason H M I; exact (RefIncomplete.desk_cut d x' p m t0 minor fs data reason H M I)|split]].
  3: { intros d q z c' r w n _ Rp K. exact (RefEntries.entries_met d _ _ _ _ _ Rp K). }
  2: { intros d q z c' E S O. destruct (RefClosing.close_decided d e x p q z c' E S O) as (r & u & R & Cl & M & D). exists r,u. do 4 (split; [assumption|]).
    split; [intros k' G; exact (RefClosing.leaves_only _ _ G)|apply RefClosing.leaves_stops]. }
  intros d w z D. destruct (RefSwitch.drive_switch _ _ _ _ _ _ D) as (P & u & q & cl & r & v & X & Q & _ & A' & W & S & _).
  split; [exact P|]. exists u,q,cl,r,v. do 5 (split; [assumption|]). exact (RefEntries.switch_entries d _ _ A').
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
  (** Its Content-Length, and the offer of another protocol. *)
  u1_length : HFLengthPolicy.ua_length (SenderRules.anticipates_content m = true \/ b <> []) (SenderRules.anticipates_content m = true) b
      (req_fields (cli_req m t h b chunk expect up)) False False /\
    HFRenegotiate.invitation (fun _ _ => False) (cli_req m t h b chunk expect up);
  u1_target : exists v, HFTargetUri.target_of clear_conn (cli_req m t h b chunk expect up) = Some v /\
    HFRequestFields.TargetSaid (about (cli_req m t h b chunk expect up) v expect) (cli_req m t h b chunk expect up);
  (** The connection: one run, with the pace and the lifetime of its
      requests, both about the same steps. *)
  u1_life : exists evs, Lived ua (fun _ => None) false false (u_conn u) evs /\ PRun ua (fun _ => None) false false cfresh (u_conn u) /\
    client_lifetime (evs ++ [Closed]) /\ (c_mode (u_conn u) = MClosed -> client_lifetime evs);
  (** The next reading, with what must follow a suspect response. *)
  u1_reading : RefEndpoint.PollOk (u_conn u) (fst (RefTransport.guarded_poll (u_conn u)));
  (** A response that breaks off: it is recorded as incomplete, is not
      reported, and the connection is closed. *)
  u1_cut : forall st minor rs fs data reason, RefIncomplete.user_cut_off u st minor rs fs data reason ->
    (let (c,v) := user_next u in
      writable u = [] /\ c = Broken /\ c_mode (u_conn v) = MClosed /\ c_got (u_conn v) = c_got (u_conn u) \/
      writable u <> [] /\ c = Write (writable u) /\ v = u /\ forall n, RefIncomplete.user_cut_off (user_did v (Wrote n)) st minor rs fs data reason) /\
    forall q os, c_wait (u_conn u) = q :: os -> writable u = [] ->
      HFH1Receive.recorded (req_method q) (c_in (u_conn u)) st minor rs fs data reason (RefIncomplete.user_does (fst (user_next u)));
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
  constructor.
  - exists w,n,p. split; [exact B|]. split; [exact P1|]. split; [exact P2|]. split; [exact P5|]. split; [exists w',v; split; [congruence|exact P7]|].
    destruct (user_text _ _ _ P4 _ _ _ _ O R) as (j & z & J & S & T). exists z,j. auto.
  - split; [apply RefEntries.client_length|apply RefEntries.upgrade_invited].
  - assert (K : target_check (cli_req m t h b chunk expect up) = true).
    { unfold build_safe in B. cbv zeta in B. destruct (_ && target_check _) eqn:K; [|discriminate]. now apply andb_true_iff in K. }
    destruct (target_check_ok _ expect K) as (a & A1 & _ & A3). eauto.
  - exact (user_life _ _ _ _ _ O R).
  - apply RefEndpoint.poll_checked.
  - intros st minor rs fs data reason C. split; [exact (RefIncomplete.user_cut _ _ _ _ _ _ _ C)|]. intros q os W Wr. exact (RefIncomplete.user_records _ _ _ _ _ _ _ _ _ C W Wr).
  - intros -> by_ relay. cbn [repeat] in O.
    destruct (client_exchange _ _ _ _ _ _ _ _ _ (serial || negb (can_pipeline m)) by_ relay B) as (p' & u' & Q1 & _ & _ & Q4 & _ & Q6).
    rewrite Q4 in O. injection O as <-. exists p'. split; [exact Q1|exact Q6].
Qed.
End User1.

(** ** HTTP/1.1 proxy *)
Module Relay1.
Import HFContext HFServerRead HFClientRead HFServerConn HFClientConn HFInterleave HFProxy RefProxy RefRelay RefRelayJoint RefRelayConform.
Record conforms (t : list event) (r : relay) : Prop := {
  (** One state of the connections on both sides, with the octets of [t]
      and nothing else ([RefRelayConform.relay_run]): downstream one
      careful run of HF's server with the order of its requests, responses
      and closing, its processing, its refusals and its answers to
      [Expect]; the requests as one session of exchanges, each with the
      connection upstream that has its number; upstream runs of HF's
      client with their lives. And when the program is through, the
      server's life is a whole one. *)
  p1_run : exists w, relay_run t r w /\
    (fst (relay_next r) = Quit -> s_write (w_srv w) = WShut /\ HFH1Lifetime.server_lifetime Should (RefWalk.events (w_srv w :: w_past w))) /\
    Linked w /\ forall below above, srv below = hop -> cli above = upc -> forall c i k peer past, nth_error (w_ups w) c = Some (i,k) ->
      roles (link_to below above w c i) /\ aligned (link_to below above w c i) (here w) (Pt k peer past);
  (** Together with any client and any servers upstream that are runs of
      HF's machines: the same state again, and to each upstream connection
      a run of the joint relation over the one downstream connection. *)
  p1_joint : forall cd sd dd lv kd svs, Joint cd sd dd lv t r kd svs -> length svs = length (d_ups (ledger t)) /\ exists w, relay_run t r w /\
    HFExpectConn.EJPath cd hop relay_dec HFExpectConn.BySent (kd,w_srv w) (w_srv w :: w_past w) /\
    forall c i k, nth_error (w_ups w) c = Some (i,k) -> exists s past, (nth_error svs c = Some (s,past) \/ c = length svs /\ s = sfresh /\ past = []) /\
      HFInterleave.run (link_to (line_down cd) (line_up sd dd lv) w c i) (Pt kd (w_srv w) (w_past w)) (Pt k s past);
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
      FwdResp Should gateway (req_method q) s a /\ RspOctets rstrict (req_method q) (rser a) a c;
  (** The target of what is forwarded, and both field sections without the
      hop; the same for a response, whose trailers are dropped as the
      request allows, and which is still readable if it is a 206. *)
  p1_sections : (forall q u z cl, proxy_in (r_dend r) (r_down r) = Forward q u z cl -> exists a, relay_req gateway q = Some a /\ u = H1Ser.ser a /\
      RefEntries.taken q = true /\ HFFieldPolicyRoute.OriginAdmission false true (RefEntries.https_target q) false (RefEntries.taken q) /\ RefEntries.request_sections q a) /\
    forall q tail last e x w z again, r_phase r = Hearing q tail last e x -> proxy_out q last e x = Deliver w z again -> exists s out k,
      client_says RoleProxy e (req_method q) x = CRead s z k /\ w = (if again && (snd (req_version q) =? 0) then [] else rser out) /\
      RefEntries.response_sections s out /\ RefEntries.part_kept s out /\
      forall a, relay_req gateway q = Some a -> RefEntries.trailers_relayed a s out;
  (** A response that breaks off is not passed on: 502 in its place, and
      the connection is closed. Nor is a request that breaks off: on every
      course the controller takes from there on it writes an error answer
      and nothing else, and where it quits it has recorded the request as
      incomplete and closed; and there is such a course. *)
  p1_cut : (forall q tail last x st minor rs fs data reason, r_phase r = Hearing q tail last (HFH1Receive.ending_of reason) x -> r_out r = [] ->
      RHead rlenient x (1,minor) st rs fs data -> HFH1Receive.interrupted (rp_base rlenient) (rsp_kind (req_method q) st fs) fs data reason ->
      relay_next r = (Release, mkRelay (r_down r) (r_dend r) (unavailable q) Finishing) /\
      HFH1Receive.recorded (req_method q) x st minor rs fs data reason (RefIncomplete.relay_does q (relay_next r))) /\
    forall m tg minor fs data reason, r_phase r = Listening -> r_out r = [] -> r_dend r = HFH1Receive.ending_of reason ->
      Head lenient_req (r_down r) (m,tg,(1,minor)) fs data -> m <> s_CONNECT -> HFH1Receive.partial lenient_req (HFH1Detail.request_kind fs) fs data ->
      (exists st, relay_next r = (Proceed, mkRelay (r_down r) (r_dend r) (proxy_error st) Finishing) /\ server_says RefCore.reader (r_dend r) (r_down r) = SRefuse (Some st) /\
        forall acts v, RefIncomplete.Course r acts v ->
          (v = r /\ acts = [] \/ r_phase v = Finishing /\ (exists done, proxy_error st = done ++ r_out v) /\ In HFH1CoverageTransfer.MarkIncomplete acts) /\
          (fst (relay_next v) = Quit -> HFH1Receive.record_end lenient_req (HFH1Detail.request_kind fs) fs data reason (acts ++ RefIncomplete.down_does v))) /\
      exists acts v, RefIncomplete.Course r acts v /\ fst (relay_next v) = Quit }.
Theorem holds t r : RelayExec t r -> conforms t r.
Proof.
  intros R. constructor.
  - destruct (relay_holds _ _ R) as (w & W & Q). exists w. split; [exact W|]. split; [exact Q|]. pose proof (rr_world _ _ _ W) as V.
    split; [now apply relays_linked|]. intros below above B A c i k peer past N. now apply upstream_aligned.
  - intros cd sd dd lv kd svs J. exact (joint_holds _ _ _ _ _ _ _ _ J).
  - now apply proxy_history.
  - intros q u z cl E. destruct (proxy_read_checked _ _ _ _ _ _ E) as [A B]. split; [exact A|]. split; [exact B|].
    destruct (proxy_forward _ _ _ _ _ _ E) as (_ & _ & a & c & F & O & _). eauto.
  - intros q tail last e x w z again _ E. destruct (proxy_back _ _ _ _ _ _ _ E) as (s & a & k & c & _ & F & _ & _ & _ & O & _ & _ & _ & S & U & _).
    exists s,a,k,c. split; [exact S|]. split; [|auto]. intros X. unfold unusable in U. rewrite (RefEndpoint.old_unsafe _ X), orb_true_r in U. discriminate.
  - split.
    + intros q u z cl E. destruct (RefEntries.forwarded_from _ _ _ _ _ _ E) as (a & A & U & T). exists a. do 3 (split; [assumption|]).
      split; [exact (proj1 (RefEntries.admission q))|now apply RefEntries.request_cleaned].
    + intros q tail last e x w z again _ E. destruct (RefEntries.delivered_from _ _ _ _ _ _ _ E) as (s & a & k & S & U & A & _ & W).
      exists s,(relayed_as last a),k. split; [exact S|]. split; [exact W|]. split; [exact (RefEntries.response_cleaned _ _ _ last A)|].
      split; [exact (RefEntries.part_described _ _ _ last A U)|]. intros b B. exact (RefEntries.trailers_dropped _ _ _ _ _ last B A).
  - split; [intros; eapply RefIncomplete.relay_cut; eassumption|].
    intros m tg minor fs data reason P O E H M I. assert (K : RefIncomplete.down_cut_off r m tg minor fs data reason) by (repeat split; assumption).
    split; [|exact (RefIncomplete.relay_down_quits _ _ _ _ _ _ _ K)]. destruct (RefIncomplete.relay_down_course _ _ _ _ _ _ _ K) as (st & V & X).
    exists st. split; [|split; [exact V|exact X]]. unfold relay_next. rewrite O, P. unfold proxy_in. now rewrite V.
Qed.
End Relay1.

(** ** The programs, one connection at a time *)
Inductive execution :=
| Server1 (t : list RefDesk.desk_event) (k : RefDesk.desk)
| Client1 (m t h b : bytes) (chunk expect up : bool) (count : nat) (serial : bool) (u : RefUser.user)
| Proxy1 (t : list RefRelay.event) (r : RefRelay.relay)
| Mux2 (m0 : RefH2Run.mux) (t : list RefH2Run.act) (m : RefH2Run.mux)
| Quic3 (c0 : RefH3Run.conn3) (t : RefH3Run.trace3) (c : RefH3Run.conn3).
Definition RefExec e :=
  match e with
  | Server1 t k => RefDesk.attends t k
  | Client1 m t h b chunk expect up count serial u =>
      exists u0, RefUser.user_session m t h b chunk expect up count serial = Some u0 /\ RefUser.URun u0 u
  | Proxy1 t r => RefRelay.RelayExec t r
  | Mux2 m0 t m => RefH2Run.opened m0 /\ RefH2Run.runs m0 t m
  | Quic3 c0 t c => RefH3Run.opened3 c0 /\ RefH3Run.runs3 c0 t c end.
(** ** Giving up *)
(** The connection has been given up. Over HTTP/1.1 this does not happen:
    what cannot be served is refused by a response or by the end of the
    connection that HF asks for, and that is part of the conformance. *)
Definition Aborted e :=
  match e with
  | Mux2 _ _ m => exists r, RefH2Run.m_phase m = RefH2Run.Failed r
  | Quic3 _ _ c => exists w, RefH3Run.c_life c = RefH3Run.Failed3 w
  | _ => False end.
(** What is supported, by the input alone and before anything has run.
    HTTP/1.1: every input. For HTTP/2: the client's batch of jobs is
    one of [RefH2Support.served_jobs], which is a computed test, and the
    peer is the other of the two reference programs, over a transport that
    delays, cuts and breaks off as it likes. This names the peer and not
    its octets, for they depend on what it is sent. Of other HTTP/2 peers
    no such family is claimed.
    For HTTP/3, on both sides: the messages [msgs] that the peer writes
    pass the computed test [RefH3Support.script_ok], and the events are
    [RefH3Support.supplied]: the octets of these messages and of the peer's
    control and decoder streams, cut and interleaved in any way. This
    names octets and no peer. Outside the family are a peer that uses its
    dynamic table, GOAWAY, resets and other settings; for them the rest of
    this file holds, without the promise that the connection goes on. *)
Definition paired2 m0 t m := exists jobs c0 s0 z c s, RefH2Support.served_jobs jobs = true /\ RefH2Run.mux_client jobs = Some c0 /\ RefH2Run.mux_server = Some s0 /\
  RefH2Pair.closed true c0 s0 z c s /\ ((m0,t,m) = (c0,RefH2Pair.by_side HFH2Control.Client z,c) \/ (m0,t,m) = (s0,RefH2Pair.by_side HFH2Control.Server z,s)).
Definition SupportedInput e :=
  match e with
  | Mux2 m0 t m => paired2 m0 t m
  | Quic3 c0 t _ => exists msgs, RefH3Support.script_ok c0 msgs = true /\ RefH3Support.supplied (RefH3Run.c_server c0) msgs (RefH3Safe.events3 t)
  | _ => True end.
(** The step at which it was given up, its ground, and that nothing is
    sent or done afterwards. Over HTTP/2 the last thing sent is a GOAWAY
    with the error of that ground ([RefH2Abort.last_step]), unless the
    peer does not speak HTTP/2 at all.

    "Permitted" is not "caused by the peer". Each ground falls in one of
    three classes ([RefH2Abort.classed]): a fault of the peer that HF
    shows without the audit; a bound or a missing feature of this endpoint
    against something that HF admits; or a refusal of the audit, of which
    nothing more is known, since the audit is not proved complete. In the
    last two the GOAWAY says INTERNAL_ERROR.

    Over HTTP/3 the classes are those of [RefH3Fault.blame3]: a violation,
    a bound of this endpoint, or an event that QUIC excludes. Refusals of
    the audit without a further reason do not occur there. *)
Definition PermittedAbort e :=
  match e with
  | Mux2 _ _ m => exists k r, RefH2Abort.last_step (RefH2Run.m_who m) (RefH2Run.m_jobs m) k (RefH2Run.m_link m) (RefH2Run.Failed r) /\
      r <> RefH2Run.Stuck /\ RefH2Abort.ground (RefH2Run.m_who m) k r /\ RefH2Abort.classed (RefH2Run.m_who m) k r
  | Quic3 c0 t c => exists t1 c1 ev w t2, RefH3Verdict.up_at c0 t c t1 c1 ev w t2
  | _ => False end.

Section Surroundings.
Context {Addr Cert : Type} (W : world Addr Cert) (ch : channel Addr Cert) (o : HFOrigin.origin).
(** The origins that the user knows, from elsewhere, to speak HTTP/2 in
    the clear (RFC 9113 §3.3). *)
Context (h2c : HFOrigin.origin -> Prop).
Definition plain_client := HFOrigin.o_scheme o = HFResource.Http /\ Located W ch o.
(** What the program relies on and cannot see: where the connection goes,
    and whom the certificate names. And that the user's configuration is
    for one origin, [o]: the target of the command, the authority of every
    job, the name given for an HTTP/3 connection. The HTTP/2 client has no
    way to find out whether [o] speaks HTTP/2; the user has to know it. *)
Definition EnvOK e :=
  match e with
  | Client1 m t h b chunk expect up _ _ _ => plain_client /\
      forall v, HFTargetUri.target_of RefOutbound.clear_conn (RefOutbound.cli_req m t h b chunk expect up) = Some v -> HFOrigin.origin_of v = Some o
  | Mux2 _ _ m => RefH2Run.m_who m = HFH2Control.Client -> plain_client /\ h2c o /\
      forall mt a p b, In (mt,a,p,b) (RefH2Run.m_jobs m) -> RefAim.site H2Enc.http_s a = Some o
  | Quic3 c0 _ _ => HFOrigin.o_scheme o = HFResource.Https /\ Verified W ch o /\ RefAim.site RefH3App.https (RefH3Run.c_name c0) = Some o /\
      (RefH3Run.c_server c0 = false -> Located W ch o /\ ch_host ch = HFOrigin.o_host o)
  | _ => True end.
Definition may_ask := MaySend Should W UserAgent (mkStep true false false false) ch o /\ Authoritative W ch o.
(** Every request the client puts on the wire, as it is read back from
    the octets, is for [o]: the origin of [may_ask], which is the one the
    location and the certificate are about. *)
Definition asks_o e :=
  match e with
  | Client1 m t h b chunk expect up _ _ _ => exists v, HFTargetUri.target_of RefOutbound.clear_conn (RefOutbound.cli_req m t h b chunk expect up) = Some v /\ HFOrigin.origin_of v = Some o
  | Mux2 _ t m => exists l x, let k := RefH2Run.k_watch (RefH2Run.m_link m) in
      RefH2Watch.Kept (RefH2Run.m_who m) (RefH2Run.judge (RefH2Run.m_who m)) l k /\
      RefH2Run.wrote t ++ RefH2Run.k_left (RefH2Run.m_link m) = HFH2Control.prefix (RefH2Run.m_who m) ++ x /\ RefH2Run.carried x (RefH2Run.side HFH2State.Local l) [] /\
      forall i f, In (i,f) (HFH2AuditSession.half HFH2State.Local (RefH2Watch.w_seen k)) -> exists mt a p b, In (mt,a,p,b) (RefH2Run.m_jobs m) /\
        let fs := RefH2Watch.head_fields (RefH2Watch.request_of HFH2Control.Client i (RefH2Watch.w_seen k)) in
        HFTranslateTarget.projected HFTranslateTarget.H2 mt (RefAim.web_ref H2Enc.http_s a p) fs /\ RefAim.request_origin fs = Some o
  | Quic3 c0 t _ => RefH3Verdict.asks_for c0 t o
  | _ => True end.
Definition ProvedConformance e :=
  match e with
  | Server1 t k => Origin1.conforms (RefDesk.in_of t) (RefDesk.out_of t) (RefOriginConform.over_now k)
  | Client1 m t h b chunk expect up count serial u => may_ask /\ asks_o e /\
      exists u0, RefUser.user_session m t h b chunk expect up count serial = Some u0 /\ User1.conforms m t h b chunk expect up count u0 u
  | Proxy1 t r => Relay1.conforms t r
  | Mux2 _ t m =>
      RefH2Conform.Http2 t m /\
      (RefH2Run.m_who m = HFH2Control.Client -> may_ask /\ asks_o e /\
        (** The connection starts as HF asks, for the URI of any request,
            by the knowledge about [o]; and the server reads the preface out
            of the octets written, with server push switched off. *)
        (forall mt a p b uri, In (mt,a,p,b) (RefH2Run.m_jobs m) -> HFUri.parse_ref uri = RefAim.web_ref H2Enc.http_s a p ->
          HFH2StartCompletion.start uri (HFH2Control.Clear (h2c o)) o) /\
        exists rest, HFH2Control.read_preface HFH2Control.Client false (RefH2Run.wrote t ++ RefH2Run.k_left (RefH2Run.m_link m)) = HFH2Control.Read RefH2Conform.client_settings rest)
  | Quic3 c0 t c =>
      RefH3Acts.Http3 c0 t c /\
      (RefH3Run.c_server c0 = true -> Verified W ch o /\ RefH3Verdict.serves_for c0 t c o) /\
      (RefH3Run.c_server c0 = false -> may_ask /\ HFH3Session.request_on W ch o True /\ asks_o e) end.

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
Lemma mux_asks_o m0 t m : RefH2Run.opened m0 -> RefH2Run.runs m0 t m -> RefH2Run.m_who m = HFH2Control.Client ->
  (forall mt a p b, In (mt,a,p,b) (RefH2Run.m_jobs m) -> RefAim.site H2Enc.http_s a = Some o) -> asks_o (Mux2 m0 t m).
Proof.
  intros O R C S. destruct (RefH2Run.he_link _ _ (RefH2Run.runs_held _ _ _ O R)) as [(l & K & (x & X & Y) & _)]. exists l,x. split; [exact K|].
  split; [now rewrite (RefH2Run.he_out _ _ (RefH2Run.runs_held _ _ _ O R))|]. split; [exact Y|].
  intros i f I. destruct (RefH2Conform.client_targets _ _ _ _ _ O R C I) as (mt & a & p & b & J & P & Q). exists mt,a,p,b. split; [exact J|]. split; [exact P|]. refine (eq_trans Q _). eauto.
Qed.
Lemma mux_holds m0 t m : RefExec (Mux2 m0 t m) -> EnvOK (Mux2 m0 t m) -> ProvedConformance (Mux2 m0 t m).
Proof.
  intros [O R] P. split; [now apply (RefH2Conform.http2_holds m0)|]. intros C. destruct (P C) as (P1 & Kn & P2). split; [now apply plain_asks|]. split; [now apply mux_asks_o|].
  split; [|destruct (RefH2Conform.client_preface _ _ _ O R C) as (rest & _ & X & _); eauto].
  intros mt a p b uri J U. refine (RefH2Conform.client_start _ _ _ _ _ _ O R C Kn (proj1 P1) _). exists mt,a,p,b. split; [exact J|]. split; [exact U|exact (P2 _ _ _ _ J)].
Qed.
Lemma quic_holds c0 t c : RefExec (Quic3 c0 t c) -> EnvOK (Quic3 c0 t c) -> ProvedConformance (Quic3 c0 t c).
Proof.
  intros [O R] (S & V & N & L). split; [now apply RefH3Acts.http3_holds|]. split.
  - intros Sv. split; [exact V|]. now apply RefH3Verdict.served_origin.
  - intros Sv. destruct (L Sv) as [L1 L2]. destruct (secure_asks S V L1 L2) as [A B]. split; [exact A|]. split; [exact B|]. now apply RefH3Verdict.asked_origin with (c := c).
Qed.
Theorem ref_conforms e : RefExec e -> ~ Aborted e -> EnvOK e -> ProvedConformance e.
Proof.
  destruct e as [t k|m t h b chunk expect up count serial u|t r|m0 t m|c0 t c]; cbn [RefExec Aborted EnvOK ProvedConformance].
  - intros A _ _. now apply (Origin1.holds t k).
  - intros (u0 & O & R) _ [P T]. pose proof (User1.holds _ _ _ _ _ _ _ _ _ _ _ O R) as H. split; [now apply plain_asks|]. split; [|now exists u0].
    destruct (User1.u1_target _ _ _ _ _ _ _ _ _ _ H) as (v & V & _). exists v. auto.
  - intros R _ _. now apply Relay1.holds.
  - intros X _ P. now apply mux_holds with (m0 := m0).
  - intros X _ P. now apply quic_holds.
Qed.
(** Whatever happens, the requests that were sent are for [o]. *)
Theorem asked_right m0 t m : RefExec (Mux2 m0 t m) -> EnvOK (Mux2 m0 t m) -> RefH2Run.m_who m = HFH2Control.Client -> asks_o (Mux2 m0 t m).
Proof. intros [O R] P C. exact (mux_asks_o _ _ _ O R C (proj2 (proj2 (P C)))). Qed.
End Surroundings.

(** The connection is given up only on a ground. *)
Theorem ref_aborts e : RefExec e -> Aborted e -> PermittedAbort e.
Proof.
  destruct e as [t k|m t h b chunk expect up count serial u|t r|m0 t m|c0 t c]; cbn [RefExec Aborted PermittedAbort]; try tauto.
  - intros [O R] [r F]. destruct (RefH2Abort.runs_end _ _ _ O R) as [(k & L)|(_ & X & _)]; [rewrite F; discriminate| |congruence]. rewrite F in L. exists k,r.
    split; [exact L|]. destruct (RefH2Abort.ls_how _ _ _ _ _ L) as (_ & _ & G & _). split; [intros ->; exact G|split; [exact G|now apply RefH2Abort.ground_classed]].
  - intros [O R] [w F]. destruct (RefH3Verdict.given_up _ _ _ _ O R F) as (t1 & c1 & ev & t2 & U). exists t1,c1,ev,w,t2. exact U.
Qed.
(** On supported input it is not given up. *)
Theorem ref_lives e : RefExec e -> SupportedInput e -> ~ Aborted e.
Proof.
  destruct e as [t k|m t h b chunk expect up count serial u|t r|m0 t m|c0 t c]; cbn [RefExec Aborted SupportedInput]; try tauto.
  - intros _ (jobs & c0 & s0 & z & c & s & _ & Oc & Os & C & H). pose proof (RefH2Closed.cl_never _ _ _ _ (RefH2Closed.closed_holds _ _ _ _ Oc Os _ _ _ C)) as Nv.
    intros [r F]. destruct (Nv r) as [A B]. destruct H as [H|H]; injection H as _ _ ->; contradiction.
  - intros [O R] (msgs & Ok & S) [w F]. destruct (RefH3Support.supported_lives _ _ _ _ O Ok R S) as [[_ ->]|[(_ & L)|[(_ & _ & L)|(_ & L & _)]]]; [rewrite (proj1 (RefH3Acts.opened_fresh _ O)) in F; discriminate|congruence..].
Qed.
Corollary ref_supported {Addr Cert : Type} (W : world Addr Cert) ch o h2c e : RefExec e -> SupportedInput e -> EnvOK W ch o h2c e -> ProvedConformance W ch o h2c e.
Proof. intros R S E. apply ref_conforms; [exact R|exact (ref_lives _ R S)|exact E]. Qed.

(** ** HTTP/1.1, as a stage
    The client, the origin server and the proxy, in every execution: no
    condition on the input, nothing given up, and the conclusions of each
    program about one and the same run. The client's condition on its
    surroundings is only that the connection goes where the target says. *)
Definition over_http1 e := match e with Server1 _ _ | Client1 _ _ _ _ _ _ _ _ _ _ | Proxy1 _ _ => True | _ => False end.
Theorem http1_conforms {Addr Cert : Type} (W : world Addr Cert) ch o h2c e : RefExec e -> over_http1 e ->
  (match e with Client1 _ _ _ _ _ _ _ _ _ _ => EnvOK W ch o h2c e | _ => True end) -> ProvedConformance W ch o h2c e /\ ~ Aborted e.
Proof.
  intros R H E. assert (S : SupportedInput e) by (destruct e; try exact I; contradiction).
  assert (V : EnvOK W ch o h2c e) by (destruct e; try exact I; try contradiction; exact E).
  split; [now apply ref_supported|exact (ref_lives _ R S)].
Qed.

(** ** HTTP/2, as a stage
    The client and the origin server, in every execution and at each of
    its moments, whether the connection goes on, is through or was given
    up. There is no condition on what the peer sends. The client's
    condition is that the connection goes to [o] and that [o] is known to
    speak HTTP/2. [Http2] collects the conclusions; when the connection was
    given up, [PermittedAbort] has the ground and its class, which need not
    be a fault of the peer. *)
Theorem http2_conforms {Addr Cert : Type} (W : world Addr Cert) ch o h2c m0 t m : let e := Mux2 m0 t m in
  RefExec e -> EnvOK W ch o h2c e -> ProvedConformance W ch o h2c e /\ (Aborted e -> PermittedAbort e).
Proof. intros e R E. split; [now apply mux_holds|exact (ref_aborts e R)]. Qed.

(** The two HTTP/2 programs among themselves ([RefH2Pair]), over a
    transport that carries any number of octets at a time and may break.
    What each has done is one of its own executions, so all of the above
    holds of it; no connection is given up; and [RefH2Closed.Closed2] binds
    the two together: the requests and answers read are those written, by
    stream and place, and each job has the answer of the origin server to
    it, or no answer. Where the transport does not break, every way to go
    on comes to an end, and then the client has reported the answer of
    every job. *)
Theorem http2_closed {Addr Cert : Type} (W : world Addr Cert) ch o h2c jobs c0 s0 : RefH2Run.mux_client jobs = Some c0 -> RefH2Run.mux_server = Some s0 ->
  (forall cuts z c s, RefH2Pair.closed cuts c0 s0 z c s -> let mine := Mux2 c0 (RefH2Pair.by_side HFH2Control.Client z) c in let theirs := Mux2 s0 (RefH2Pair.by_side HFH2Control.Server z) s in
    (EnvOK W ch o h2c mine -> ProvedConformance W ch o h2c mine) /\ ProvedConformance W ch o h2c theirs /\ ~ Aborted mine /\ ~ Aborted theirs /\ RefH2Closed.Closed2 jobs z c s) /\
  (forall z c s, RefH2Pair.closed false c0 s0 z c s -> Acc (fun y x => RefH2Closed.onward false x y) (z,c,s) /\
    ((exists y, RefH2Closed.onward false (z,c,s) y) \/ RefH2Closed.finished jobs z c s)).
Proof.
  intros Oc Os. split.
  - intros cuts z c s C mine theirs. destruct (RefH2Pair.closed_runs _ _ _ _ _ _ C) as [Rc Rs]. pose proof (RefH2Closed.closed_holds _ _ _ _ Oc Os _ _ _ C) as H.
    assert (Pc : RefH2Run.opened c0) by (right; exists jobs; exact Oc). assert (Ps : RefH2Run.opened s0) by (left; exact Os).
    assert (Xc : RefExec mine) by exact (conj Pc Rc). assert (Xs : RefExec theirs) by exact (conj Ps Rs).
    split; [intros E; exact (proj1 (http2_conforms W ch o h2c c0 _ c Xc E))|]. split; [|split; [|split; [|exact H]]].
    + apply (http2_conforms W ch o h2c s0 _ s Xs). cbn [EnvOK]. intros X. exfalso. rewrite (proj1 (RefH2Run.runs_role _ _ _ Rs)) in X. unfold RefH2Run.mux_server, RefH2Run.mux_open in Os.
      destruct (RefH2Run.say _ _ _ _); [|discriminate Os]. injection Os as <-. discriminate X.
    + intros [r F]. exact (proj1 (RefH2Closed.cl_never _ _ _ _ H r) F).
    + intros [r F]. exact (proj2 (RefH2Closed.cl_never _ _ _ _ H r) F).
  - intros z c s C. split; [exact (RefH2Closed.closed_ends _ _ _ _ Oc Os _ _ _ C)|exact (RefH2Closed.closed_done _ _ _ Oc Os _ _ _ C)].
Qed.

(** ** HTTP/3, as a stage
    The client and the origin server, in every execution and at each of
    its moments, whatever comes from the peer and from the transport. The
    condition on the surroundings: the connection is an authenticated one
    for [o], and the client's goes there. What QUIC has to do is listed in
    ref/TRUST.md; an event that it excludes is no exception here, for the
    program then gives up, and [PermittedAbort] says that the transport is
    the cause. *)
Theorem http3_conforms {Addr Cert : Type} (W : world Addr Cert) ch o h2c c0 t c : let e := Quic3 c0 t c in
  RefExec e -> EnvOK W ch o h2c e -> ProvedConformance W ch o h2c e /\ (Aborted e -> PermittedAbort e).
Proof. intros e R E. split; [now apply quic_holds|exact (ref_aborts e R)]. Qed.
(** Progress on the supported family. A server has answered every request
    of [msgs] that has come to its end, with the answer of the service and
    the end of the stream. A client that has got all of [msgs] to their
    ends is through, and has reported the answer to every job. Whether the
    octets come is up to the transport and the peer. *)
Theorem http3_progress c0 t c msgs : RefH3Run.opened3 c0 -> RefH3Run.runs3 c0 t c -> RefH3Support.script_ok c0 msgs = true -> RefH3Support.supplied (RefH3Run.c_server c0) msgs (RefH3Safe.events3 t) ->
  let ended k := exists d, In (RefH3Run.H3Came d) (RefH3Safe.events3 t) /\ RefH3.r3_sid d = RefH3Safe.stream_of k /\ RefH3.r3_fin d = true in
  (RefH3Run.c_server c0 = true -> forall k ps, nth_error msgs k = Some ps -> ended k ->
    let r := RefH3App.decide3 (RefH3Run.c_name c0) (RefH3Message.opening (RefH3Support.meant ps)) (RefH3Support.body_of (RefH3Support.meant ps)) in
    exists i, (i = [] \/ i = [RefH2App.go_ahead]) /\ RefH3Safe.sent (RefH3Safe.acts3 t) (RefH3Safe.stream_of k) = RefH3Safe.put_notes i ++ RefH3App.put_message (RefH2App.section_of r) (rsp_body r) /\
      RefH3Safe.shut (RefH3Safe.acts3 t) (RefH3Safe.stream_of k) = true) /\
  (RefH3Run.c_server c0 = false -> t <> [] -> (forall k, k < length msgs -> ended k) ->
    RefH3Run.c_life c = RefH3Run.Finished3 /\ forall k j ps, nth_error (RefH3Run.c_jobs c0) k = Some j -> nth_error msgs k = Some ps ->
      exists i h bs tr st, RefH3Message.settled (HFH3Frames.scan (HFH3Frames.Reply (RefH3App.job_method j)) (RefH3Support.meant ps)) = Some (i,h,bs,tr) /\ RefH3Message.replies h = Some st /\
        In (RefH3Safe.stream_of k,RefH3Run.Answered3 st (concat bs)) (RefH3Run.outcomes c)).
Proof.
  intros O R Ok S ended. split.
  - intros Sv k ps N (d & D & E & F). rewrite Sv in S. exact (proj2 (RefH3Support.server_serves _ _ _ _ _ _ _ O Sv Ok R S N D E F)).
  - intros Sv Ne G. rewrite Sv in S. exact (RefH3Support.client_done _ _ _ _ O Sv Ok R S Ne G).
Qed.

(** The two HTTP/3 programs among themselves ([RefH3Pair]), over a QUIC
    connection that keeps the order of each stream and nothing else, and
    that may break. What each has done is one of its own executions, so all
    of the above holds of it. No connection is given up, and
    [RefH3Closed.Closed3] binds the two together: on every stream the one
    has read the start of what the other has written, instance for
    instance; an answer is that of the origin server to the request on its
    stream; and each job has this answer or none. A run cannot go on for
    ever. Where the connection does not break, a run that can go no further
    has reported the answer of every job and is closed on both sides; no
    order among the streams is asked for ([RefH3Closed.fair_schedule]). *)
Theorem http3_closed {Addr Cert : Type} (W : world Addr Cert) ch o h2c here there jobs c0 : let s0 := RefH3Run.conn3_server here in RefH3Run.conn3_client there jobs = Some c0 ->
  (forall cuts z c s, RefH3Pair.closed3 cuts c0 s0 z c s -> let mine := Quic3 c0 (RefH3Pair.of3 false z) c in let theirs := Quic3 s0 (RefH3Pair.of3 true z) s in
    (EnvOK W ch o h2c mine -> ProvedConformance W ch o h2c mine) /\ (EnvOK W ch o h2c theirs -> ProvedConformance W ch o h2c theirs) /\ ~ Aborted mine /\ ~ Aborted theirs /\
    RefH3Closed.Closed3 here there jobs c0 s0 z c s /\ Acc (fun y x => RefH3Closed.onward3 cuts x y) (z,c,s)) /\
  (forall z c s, RefH3Pair.closed3 false c0 s0 z c s -> (exists y, RefH3Closed.onward3 false (z,c,s) y) \/ RefH3Closed.finished3 here there jobs z c s) /\
  forall f, RefH3Closed.fair_schedule here c0 f -> exists n, let '(z,c,s) := f n in RefH3Pair.closed3 false c0 s0 z c s /\ RefH3Closed.finished3 here there jobs z c s.
Proof.
  intros s0 Oc. split; [|split].
  - intros cuts z c s C mine theirs. destruct (RefH3Pair.closed3_runs _ _ _ _ _ _ C) as [Rc Rs]. pose proof (RefH3Closed.closed3_holds _ _ _ _ Oc _ _ _ _ C) as H.
    assert (Xc : RefExec mine) by (split; [right; eauto|exact Rc]). assert (Xs : RefExec theirs) by (split; [left; eexists; reflexivity|exact Rs]).
    split; [intros E; exact (proj1 (http3_conforms W ch o h2c c0 _ c Xc E))|]. split; [intros E; exact (proj1 (http3_conforms W ch o h2c s0 _ s Xs E))|].
    split; [intros [w F]; exact (proj1 (RefH3Closed.c3_never _ _ _ _ _ _ _ _ H w) F)|]. split; [intros [w F]; exact (proj2 (RefH3Closed.c3_never _ _ _ _ _ _ _ _ H w) F)|]. split; [exact H|]. exact (RefH3Closed.closed3_ends _ _ _ _ Oc _ _ _ _ C).
  - intros z c s C. exact (RefH3Closed.closed3_done _ _ _ _ Oc _ _ _ C).
  - intros f F. exact (RefH3Closed.fair_finishes _ _ _ _ Oc f F).
Qed.

(** The same two programs when the user of the client takes requests back
    and the operator of the server declines them or has it send a GOAWAY,
    each whenever they like ([RefH3Wide]); so streams are reset and no
    longer read. All that is said above of the one and of the other alone
    holds, and still neither gives up the connection. [RefH3Life.Wide3]
    says what becomes of each request: its whole right answer, or an
    outcome that says that it has none, which goes back to an act of the
    user or the operator; and for a request that was refused, or that lies
    past the GOAWAY, the server has written nothing. The transport has only
    so many events to bring; and where the connection does not break, a run
    in which none is left has an outcome for every job, and the right
    answer to each that nobody has given up. The runs of [http3_closed] are
    among these ([RefH3Wide.closed3_wide]). *)
Theorem http3_wide {Addr Cert : Type} (W : world Addr Cert) ch o h2c here there jobs c0 : let s0 := RefH3Run.conn3_server here in RefH3Run.conn3_client there jobs = Some c0 ->
  (forall cuts z c s, RefH3Wide.wide3 cuts c0 s0 z c s -> let mine := Quic3 c0 (RefH3Pair.of3 false z) c in let theirs := Quic3 s0 (RefH3Pair.of3 true z) s in
    (EnvOK W ch o h2c mine -> ProvedConformance W ch o h2c mine) /\ (EnvOK W ch o h2c theirs -> ProvedConformance W ch o h2c theirs) /\ ~ Aborted mine /\ ~ Aborted theirs /\
    RefH3Life.Wide3 here there jobs c0 s0 z c s /\ RefH3Through.all_moves z <= RefH3Through.wide_limit here there jobs) /\
  (forall z c s, RefH3Wide.wide3 false c0 s0 z c s -> (exists y, RefH3Through.moved3 false (z,c,s) y) \/ RefH3Through.finished_well here there jobs z c s) /\
  (forall f, RefH3Through.wide_schedule here c0 f -> exists n, let '(z,c,s) := f n in RefH3Wide.wide3 false c0 s0 z c s /\ RefH3Through.finished_well here there jobs z c s) /\
  forall z c s k j, RefH3Wide.wide3 false c0 s0 z c s -> RefH3Run.c_life c = RefH3Run.Finished3 -> nth_error jobs k = Some j -> ~ RefH3Wide.cause z s (RefH3Safe.stream_of k) ->
    nth_error (RefH3Run.outcomes c) k = Some (RefH3Safe.stream_of k,RefH3Speak.right3 here there j).
Proof.
  intros s0 Oc. split; [|split; [|split]].
  - intros cuts z c s C mine theirs. destruct (RefH3Wide.wide3_runs _ _ _ _ _ _ C) as [Rc Rs]. pose proof (RefH3Life.wide3_holds _ _ _ _ Oc _ _ _ _ C) as H.
    assert (Xc : RefExec mine) by (split; [right; eauto|exact Rc]). assert (Xs : RefExec theirs) by (split; [left; eexists; reflexivity|exact Rs]).
    split; [intros E; exact (proj1 (http3_conforms W ch o h2c c0 _ c Xc E))|]. split; [intros E; exact (proj1 (http3_conforms W ch o h2c s0 _ s Xs E))|].
    split; [intros [w F]; exact (proj1 (RefH3Life.w3_never _ _ _ _ _ _ _ _ H w) F)|]. split; [intros [w F]; exact (proj2 (RefH3Life.w3_never _ _ _ _ _ _ _ _ H w) F)|]. split; [exact H|]. exact (RefH3Through.wide3_bounded _ _ _ _ Oc _ _ _ _ C).
  - intros z c s C. exact (RefH3Through.wide3_done _ _ _ _ Oc _ _ _ C).
  - intros f F. exact (RefH3Through.wide_finishes _ _ _ _ Oc f F).
  - intros z c s k j C. exact (RefH3Through.wide3_served _ _ _ _ Oc _ _ _ _ _ C).
Qed.

(** The two HTTP/3 programs once more, now with the dynamic table in both
    directions ([RefH3Dynamic]): each allows a table and a number of
    waiting streams of its own choice, and the user and the operator act as
    in [http3_wide]. To every run there is a run of [http3_wide] for the
    controllers inside, with the same acts and the same ended streams, so
    that all that is said there of the controllers holds; neither gives up
    the connection; and [RefH3Finish.Deep3] says how the wires of the two
    runs belong together, and that encoder, encoder stream and decoder of
    each direction keep to an HF history. The transport cannot go on for
    ever; where the connection does not break, a run in which it has
    nothing left to bring is through, however the insertions and the
    sections have overtaken each other; and there is such an end to every
    run. A request that nobody has given up has its right answer in it.
    That a fair run ends well while the user and the operator go on acting
    is [http3_dynamic_fair]. *)
Theorem http3_dynamic here there jobs c0 room wait : let s0 := RefH3Run.conn3_server here in RefH3Run.conn3_client there jobs = Some c0 -> (forall w, room w < RefH3Wire.vlimit /\ wait w < RefH3Wire.vlimit) ->
  let cd := RefH3Dynamic.dyn3_open c0 (room false) (wait false) in let sd := RefH3Dynamic.dyn3_open s0 (room true) (wait true) in
  (forall cuts z c s, RefH3Twin.deep3 cuts cd sd z c s ->
    (forall w, RefH3Run.c_life (RefH3Dynamic.y_base c) <> RefH3Run.Failed3 w /\ RefH3Run.c_life (RefH3Dynamic.y_base s) <> RefH3Run.Failed3 w) /\
    (exists t, RefH3Finish.Deep3 here there jobs c0 room wait cuts z c s t /\ RefH3Life.Wide3 here there jobs c0 s0 t (RefH3Dynamic.y_base c) (RefH3Dynamic.y_base s)) /\
    Acc (fun y x => RefH3Finish.brought3 cuts x y) (z,c,s)) /\
  (forall z c s, RefH3Twin.deep3 false cd sd z c s -> (exists y, RefH3Finish.brought3 false (z,c,s) y) \/ RefH3Finish.deep_well here there jobs c0 room wait z c s) /\
  (forall z c s, RefH3Twin.deep3 false cd sd z c s -> exists z' c' s', RefH3Twin.deep3 false cd sd (z ++ z') c' s' /\ RefH3Finish.deep_well here there jobs c0 room wait (z ++ z') c' s') /\
  forall z c s k j, RefH3Twin.deep3 false cd sd z c s -> RefH3Run.c_life (RefH3Dynamic.y_base c) = RefH3Run.Finished3 -> nth_error jobs k = Some j -> ~ RefH3Finish.given_up z s (RefH3Safe.stream_of k) ->
    nth_error (RefH3Run.outcomes (RefH3Dynamic.y_base c)) k = Some (RefH3Safe.stream_of k,RefH3Speak.right3 here there j).
Proof.
  intros s0 Oc Sm cd sd. split; [|split; [|split]].
  - intros cuts z c s D. destruct (RefH3Finish.deep3_holds here there jobs c0 room wait Oc Sm cuts z c s D) as (t & H). pose proof (RefH3Life.wide3_holds here _ _ _ Oc _ _ _ _ (RefH3Finish.d3_wide _ _ _ _ _ _ _ _ _ _ _ H)) as W.
    split; [exact (RefH3Life.w3_never _ _ _ _ _ _ _ _ W)|]. split; [exists t; auto|]. exact (RefH3Finish.deep3_ends here there jobs c0 cuts room wait Oc Sm z c s D).
  - intros z c s. exact (RefH3Finish.deep3_through here there jobs c0 room wait Oc Sm z c s).
  - intros z c s. exact (RefH3Finish.deep3_completes here there jobs c0 room wait Oc Sm z c s).
  - intros z c s k j. exact (RefH3Finish.deep3_served here there jobs c0 room wait Oc Sm z c s k j).
Qed.

(** The same two programs in a schedule without end, in which the user and
    the operator act as often as they like ([RefH3Fair.deep_schedule]). All
    that is asked is that the transport is not held up for ever while it
    has something to bring; which stream it serves, in what pieces, and how
    insertions, sections and acknowledgments overtake each other is open.
    At some point both sides are through, every request has an outcome that
    says what became of it, and one that nobody has given up has its right
    answer. *)
Theorem http3_dynamic_fair here there jobs c0 room wait f : RefH3Run.conn3_client there jobs = Some c0 -> (forall w, room w < RefH3Wire.vlimit /\ wait w < RefH3Wire.vlimit) ->
  RefH3Fair.deep_schedule here c0 room wait f -> exists n, let '(z,c,s) := f n in
    RefH3Twin.deep3 false (RefH3Dynamic.dyn3_open c0 (room false) (wait false)) (RefH3Dynamic.dyn3_open (RefH3Run.conn3_server here) (room true) (wait true)) z c s /\ RefH3Finish.deep_well here there jobs c0 room wait z c s /\
    forall k j, nth_error jobs k = Some j -> ~ RefH3Finish.given_up z s (RefH3Safe.stream_of k) -> nth_error (RefH3Run.outcomes (RefH3Dynamic.y_base c)) k = Some (RefH3Safe.stream_of k,RefH3Speak.right3 here there j).
Proof.
  intros Oc Sm F. destruct (RefH3Fair.deep3_finishes here there jobs c0 room wait Oc Sm f F) as (n & H). exists n. destruct (f n) as [[z c] s]. destruct H as [D W]. split; [exact D|]. split; [exact W|].
  intros k j. exact (RefH3Finish.deep3_served here there jobs c0 room wait Oc Sm z c s k j D (proj1 W)).
Qed.

(** An HTTP/3 program with the dynamic table, as a client or a server and
    by itself, against any peer and any transport: in every execution [T]
    and at each of its moments. There is a run [t] of the controller
    inside, of which all of [http3_conforms] holds under the same
    condition; and [RefH3Any.Dynamic3] puts the layer around it: what the
    controller has been told is what HF reads out of the peer's octets,
    with the table that the peer's instructions make, and what is written
    are the controller's messages, of which only the field sections may be
    written with the table ([RefH3Any.sections_read] says what a peer reads
    in them). Every request of a client is for [o].

    When the connection has been given up, that was at one event, for a
    reason on the octets of the peer, and never for a failure of this
    program; nothing is done afterwards. Two things are set apart here:
    octets after the end of a stream, which QUIC excludes; and [modest]
    leaves out field sections, field lines and contents of 2^62 octets and
    more, which no frame of the controller could carry. *)
Theorem http3_dynamic_conforms {Addr Cert : Type} (W : world Addr Cert) ch o h2c c0 room wait T y : RefH3Run.opened3 c0 -> RefH3Lone.lone (RefH3Dynamic.dyn3_open c0 room wait) T y ->
  exists t c, let e := Quic3 c0 t c in
    RefH3Any.Dynamic3 c0 room wait T y t c /\ RefExec e /\ (EnvOK W ch o h2c e -> ProvedConformance W ch o h2c e) /\ (Aborted e -> PermittedAbort e) /\
    (EnvOK W ch o h2c e -> RefH3Run.c_server c0 = false -> forall id, HFH3Transport.identifiers HFH3Control.AtClient HFH3Transport.Bidi id -> RefH3Safe.sent (RefH3Safe.acts3 T) id <> [] ->
      exists k j cap l, id = RefH3Safe.stream_of k /\ nth_error (RefH3Run.c_jobs c0) k = Some j /\ RefH3Conform.asked3 (RefH3Safe.acts3 t) (RefH3Run.c_name c0) k j /\
        RefAim.request_origin (RefH3App.ask3 (RefH3Run.c_name c0) j) = Some o /\ RefH3Writes.restates cap l id (RefH3Safe.sent (RefH3Safe.acts3 t) id) (RefH3Safe.sent (RefH3Safe.acts3 T) id)) /\
    forall w, RefH3Run.c_life (RefH3Dynamic.y_base y) = RefH3Run.Failed3 w -> RefH3Fault.blame3 w <> RefH3Fault.OfThisSide /\ (RefH3Tried.modest (RefH3Dynamic.y_in y) -> RefH3Any.Given_up c0 room wait T y w).
Proof.
  intros Op Lo. destruct (RefH3Any.dynamic3_holds _ _ _ _ _ Op Lo) as (t & c & N & D). exists t,c. cbv zeta. assert (X : RefExec (Quic3 c0 t c)) by exact (conj Op (proj1 (RefH3Any.dy_inner _ _ _ _ _ _ _ D))).
  split; [exact D|]. split; [exact X|]. split; [intros E; now apply http3_conforms|]. split; [exact (ref_aborts _ X)|]. split.
  - intros (_ & _ & St & _) Sv. exact (RefH3Any.dynamic3_asks _ _ _ _ _ _ _ _ Op D Sv St).
  - intros w F. split; [exact (RefH3Any.dynamic3_sound _ _ _ _ _ _ Op Lo F)|]. intros Mo. exact (RefH3Any.dynamic3_given_up _ _ _ _ _ _ Op Lo Mo F).
Qed.

(** The three programs among themselves ([RefClosed]). What each of them has
    done is one of its own executions, and so all of the above holds of it;
    and [RefClosed.closed_joint] and [RefClosed.closed_answers] speak of the
    same system from this very start. *)
Lemma session_fresh m t h b chunk expect up count serial u0 : RefUser.user_session m t h b chunk expect up count serial = Some u0 -> RefUser.u_conn u0 = HFClientConn.cfresh.
Proof.
  unfold RefUser.user_session, RefUser.user_open. destruct (RefOutbound.build_safe _ _ _ _ _ _ _) as [[w n]|]; [|discriminate]. destruct (_ && _); [|discriminate].
  destruct (if expect then _ else _), (repeat _ _) as [|? []]; intros [= <-]; reflexivity.
Qed.
Theorem closed_conforms {Addr Cert : Type} (W : world Addr Cert) ch o h2c m t h b chunk expect up count serial u0 y :
  RefUser.user_session m t h b chunk expect up count serial = Some u0 -> RefClosed.Closed u0 y -> let mine := Client1 m t h b chunk expect up count serial (RefClosed.y_user y) in
  RefUser.u_conn u0 = HFClientConn.cfresh /\ (EnvOK W ch o h2c mine -> ProvedConformance W ch o h2c mine) /\ ProvedConformance W ch o h2c (Proxy1 (RefClosed.y_trace y) (RefClosed.y_relay y)) /\
  forall d k, In (d,k) (RefClosed.y_desks y) -> ProvedConformance W ch o h2c (Server1 d k).
Proof.
  intros O C mine. destruct (RefClosed.closed_runs _ _ C) as (R1 & R2 & R3). split; [exact (session_fresh _ _ _ _ _ _ _ _ _ _ O)|]. split; [|split].
  - intros E. exact (proj1 (http1_conforms W ch o h2c mine (ex_intro _ u0 (conj O R1)) I E)).
  - exact (proj1 (http1_conforms W ch o h2c (Proxy1 _ _) R2 I I)).
  - intros d k J. exact (proj1 (http1_conforms W ch o h2c (Server1 d k) (proj1 (Forall_forall _ _) R3 _ J) I I)).
Qed.

(** What still holds of a connection that was given up: nothing more is
    sent, and what was sent before is in order. *)
Theorem aborted_order e : RefExec e -> Aborted e ->
  match e with
  | Mux2 _ t m => RefH2Conform.Http2 t m /\ RefH2Run.mux_next m <> RefH2Run.H2Read /\
      forall x, RefH2Run.k_said (RefH2Run.m_link (RefH2Run.mux_did m x)) = RefH2Run.k_said (RefH2Run.m_link m) /\ Aborted (Mux2 m t (RefH2Run.mux_did m x))
  | Quic3 c0 t c => RefH3Acts.Http3 c0 t c /\ forall x, RefH3Run.conn3_did c x = (c,[])
  | _ => False end.
Proof.
  destruct e as [t k|m t h b chunk expect up count serial u|t r|m0 t m|c0 t c]; cbn [RefExec Aborted]; try tauto.
  - intros [O R] [r F]. split; [now apply (RefH2Conform.http2_holds m0)|]. assert (L : RefH2Run.m_phase m <> RefH2Run.Live) by (rewrite F; discriminate).
    split; [exact (proj1 (RefH2Abort.ended_stays m RefH2Run.H2Gone L))|]. intros x. destruct (RefH2Abort.ended_stays m x L) as (_ & A & B & _). split; [exact B|]. exists r. now rewrite A.
  - intros [O R] [w F]. split; [now apply RefH3Acts.http3_holds|]. intros x. unfold RefH3Run.conn3_did. now rewrite F.
Qed.
