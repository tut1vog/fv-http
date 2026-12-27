(** Runs of the two HTTP/2 programs against each other and against a peer
    that breaks the protocol, computed: the theorems of [RefH2Conform]
    speak of runs that exist and come to an end. *)
From Stdlib Require Import List Bool Arith ZArith.
From Stdlib Require String.
From FvHttp Require HFH2Control HFH2StartCompletion HFHpack HFH2Message Response RefH2 RefH2App.
From FvHttp Require Import Bytes Spec HFUri HFH2State HFH2Push HFH2StateErrors RefH2Watch RefH2Fault RefH2Wire RefH2Run.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** One program does what it can: write all of what it has, or report. *)
Fixpoint speak fuel m : list act * mux :=
  match fuel, mux_next m with
  | S n, H2Write w => let (t,m') := speak n (mux_did m (H2Wrote (length w))) in (Out w :: t,m')
  | S n, H2Report rs => let (t,m') := speak n (mux_shown m) in (Show rs :: t,m')
  | _, _ => ([],m) end.
Lemma speak_runs m0 fuel : forall t m, runs m0 t m -> let (u,m') := speak fuel m in runs m0 (t ++ u) m'.
Proof.
  induction fuel as [|n IH]; intros t m R; cbn [speak]; [now rewrite app_nil_r|].
  destruct (mux_next m) as [w| |rs| |r] eqn:N; try now rewrite app_nil_r.
  - specialize (IH _ _ (R_write _ _ _ _ _ R N (le_n _))). rewrite firstn_all in IH. destruct (speak n _) as [u m']. now rewrite <- app_assoc in IH.
  - specialize (IH _ _ (R_show _ _ _ _ R N)). destruct (speak n _) as [u m']. now rewrite <- app_assoc in IH.
Qed.
(** It says what it has, hears [y], and goes on. *)
Definition turn fuel y m : list act * mux :=
  let (t,m1) := speak fuel m in
  match y, mux_next m1 with
  | _ :: _, H2Read => let (u,m2) := speak fuel (mux_did m1 (H2Came y)) in (t ++ Inn y :: u,m2)
  | _, _ => (t,m1) end.
Lemma turn_runs m0 fuel y t m : runs m0 t m -> let (u,m') := turn fuel y m in runs m0 (t ++ u) m'.
Proof.
  intros R. unfold turn. pose proof (speak_runs m0 fuel _ _ R) as A. destruct (speak fuel m) as [v m1].
  destruct y as [|c y]; [exact A|]. destruct (mux_next m1) eqn:N; try exact A.
  pose proof (speak_runs m0 fuel _ _ (R_read _ _ _ (c :: y) A N)) as H. destruct (speak fuel _) as [u m2]. now rewrite <- !app_assoc in H.
Qed.

(** The client and the server by turns, each hearing all that the other
    has just said. *)
Fixpoint play rounds fuel y (tc ts : list act) c s : list act * mux * (list act * mux) :=
  match rounds with
  | 0 => (tc,c,(ts,s))
  | S n => let (u,c') := turn fuel y c in let (v,s') := turn fuel (wrote u) s in
           play n fuel (wrote v) (tc ++ u) (ts ++ v) c' s' end.
Lemma play_runs c0 s0 rounds fuel : forall y tc ts c s, runs c0 tc c -> runs s0 ts s ->
  let '(tc',c',(ts',s')) := play rounds fuel y tc ts c s in runs c0 tc' c' /\ runs s0 ts' s'.
Proof.
  induction rounds as [|n IH]; intros y tc ts c s A B; cbn [play]; [auto|].
  pose proof (turn_runs c0 fuel y _ _ A) as A'. destruct (turn fuel y c) as [u c'].
  pose proof (turn_runs s0 fuel (wrote u) _ _ B) as B'. destruct (turn fuel (wrote u) s) as [v s']. now apply IH.
Qed.

(** A GET and a POST on two streams of one connection: both are answered,
    each side has read all that the other wrote, the client stops, and the
    server waits for more. *)
Definition two_jobs : list job := [(B "GET",B "a",B "/",[]);(B "POST",B "a",B "/",B "hello")].
Theorem two_streams_served : exists c0 s0 tc c ts s, mux_client two_jobs = Some c0 /\ mux_server = Some s0 /\
  runs c0 tc c /\ runs s0 ts s /\ came ts = wrote tc /\ came tc = wrote ts /\
  In (Show [(1,Answered 200 (B "REF"));(3,Answered 200 (B "hello"))]) tc /\ mux_next c = H2Finished /\ mux_next s = H2Read.
Proof.
  destruct (mux_client two_jobs) as [c0|] eqn:C; [|vm_compute in C; discriminate]. destruct mux_server as [s0|] eqn:S; [|vm_compute in S; discriminate].
  pose proof (play_runs c0 s0 4 40 [] [] [] c0 s0 (R_open _) (R_open _)) as H.
  destruct (play 4 40 [] [] [] c0 s0) as [[tc c] [ts s]] eqn:P. destruct H as [Hc Hs]. exists c0,s0,tc,c,ts,s.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hc|]. split; [exact Hs|].
  assert (Q : let '(tc,c,(ts,s)) := match mux_client two_jobs, mux_server with Some c0, Some s0 => play 4 40 [] [] [] c0 s0 | _,_ => ([],c0,([],s0)) end in
    (came ts,came tc,filter (fun a => match a with Show _ => true | _ => false end) tc,mux_next c,mux_next s) =
    (wrote tc,wrote ts,[Show [(1,Answered 200 (B "REF"));(3,Answered 200 (B "hello"))]],H2Finished,H2Read)) by (vm_compute; reflexivity).
  rewrite C, S, P in Q. injection Q as Q1 Q2 Q3 Q4 Q5. repeat split; try assumption.
  assert (I : In (Show [(1,Answered 200 (B "REF"));(3,Answered 200 (B "hello"))]) (filter (fun a => match a with Show _ => true | _ => false end) tc)) by (rewrite Q3; now left).
  exact (proj1 (proj1 (filter_In _ _ _) I)).
Qed.

(** DATA on a stream that was never opened: the server stops, and its last
    word is a GOAWAY with PROTOCOL_ERROR. *)
Definition unopened := HFH2Control.magic ++ octets_of (4,0,0,[])%Z ++ octets_of (0,0,1,[])%Z.
Theorem refused_with_goaway : exists s0 ts s c, mux_server = Some s0 /\ runs s0 ts s /\ came ts = unopened /\
  mux_next s = H2Broken (Refused State c Violation) /\ exists w, wrote ts = w ++ octets_of (7,0,0,put32 0 ++ put32 1)%Z.
Proof.
  destruct mux_server as [s0|] eqn:S; [|vm_compute in S; discriminate].
  pose proof (turn_runs s0 9 unopened _ _ (R_open _)) as B. destruct (turn 9 unopened s0) as [v s] eqn:T.
  assert (Q : match mux_server with Some s0 => let (v,s) := turn 9 unopened s0 in (came v,mux_next s,skipn 18 (wrote v)) | None => ([],H2Read,[]) end =
    (unopened,H2Broken (Refused State ProtocolError Violation),octets_of (7,0,0,put32 0 ++ put32 1)%Z)) by (vm_compute; reflexivity).
  rewrite S, T in Q. injection Q as Q1 Q2 Q3. exists s0,v,s. eexists.
  split; [reflexivity|]. split; [exact B|]. split; [exact Q1|]. split; [exact Q2|]. exists (firstn 18 (wrote v)).
  rewrite <- (firstn_skipn 18 (wrote v)) at 1. f_equal. exact Q3.
Qed.

(** ** CONNECT
    A lawful CONNECT is turned down on its stream as soon as its head has
    come, and the connection goes on (RFC 9113 §8.5). *)
Definition head_of i (fin : bool) fs : bytes := octets_of (heading HFHpack.initial fin i fs).
Definition get_fields := ask_fields (B "GET",B "a",B "/",[]).
Definition connect_fields := [(B ":method",B "CONNECT");(B ":authority",B "a:443")].
Definition hello : bytes := HFH2StartCompletion.preface HFH2Control.Client.
Definition data_of i (fin : bool) d : bytes := octets_of (0, if fin then 1 else 0, Z.of_nat i, d)%Z.
(** The server hears [xs], one after the other. *)
Fixpoint hears (xs : list bytes) m : list act * mux :=
  match xs with [] => speak 40 m | x :: l => let (t,m1) := turn 40 x m in let (u,m2) := hears l m1 in (t ++ u,m2) end.
Lemma hears_runs m0 xs : forall t m, runs m0 t m -> let (u,m') := hears xs m in runs m0 (t ++ u) m'.
Proof.
  induction xs as [|x l IH]; intros t m R; cbn [hears]; [now apply speak_runs|]. pose proof (turn_runs m0 40 x _ _ R) as A. destruct (turn 40 x m) as [v m1].
  specialize (IH _ _ A). destruct (hears l m1) as [u m2]. now rewrite <- app_assoc in IH.
Qed.
Definition stream_now m i := let w := k_watch (m_link m) in (view (streams_of w) i,
  field_values (B ":status") (head_fields (reply_of HFH2Control.Server i (w_seen w))),HFH2Message.body (reply_of HFH2Control.Server i (w_seen w))).
Definition forbidden_now m i s := stream_now m i = (s,[B "403"],B "403").
Definition got_ref m i := stream_now m i = (HFH2Push.Closed,[B "200"],B "REF").
(** One client, one connection. A CONNECT whose stream stays open comes
    with a GET. The CONNECT is answered 403 while its client has not ended
    the stream, and the GET is answered. Then come octets for the tunnel
    that there is not, and the end of the stream; and one more GET, which
    is answered as well. *)
Definition with_get := hello ++ head_of 1 false connect_fields ++ head_of 3 true get_fields.
Definition late_octets := data_of 1 true (B "client hello") ++ head_of 5 true get_fields.
Theorem connect_beside_get : exists s0 t1 m1 t2 m2, mux_server = Some s0 /\
  runs s0 t1 m1 /\ came t1 = with_get /\ forbidden_now m1 1 HalfLocal /\ got_ref m1 3 /\ mux_next m1 = H2Read /\
  runs s0 t2 m2 /\ came t2 = with_get ++ late_octets /\ forbidden_now m2 1 HFH2Push.Closed /\ got_ref m2 3 /\ got_ref m2 5 /\ mux_next m2 = H2Read.
Proof.
  destruct mux_server as [s0|] eqn:S; [|vm_compute in S; discriminate].
  pose proof (hears_runs s0 [with_get] _ _ (R_open _)) as A. pose proof (hears_runs s0 [with_get;late_octets] _ _ (R_open _)) as A2.
  destruct (hears [with_get] s0) as [t1 m1] eqn:E1. destruct (hears [with_get;late_octets] s0) as [t2 m2] eqn:E2.
  assert (Q : match mux_server with Some s0 => let (t1,m1) := hears [with_get] s0 in let (t2,m2) := hears [with_get;late_octets] s0 in
      (came t1 = with_get /\ forbidden_now m1 1 HalfLocal /\ got_ref m1 3 /\ mux_next m1 = H2Read) /\
      came t2 = with_get ++ late_octets /\ forbidden_now m2 1 HFH2Push.Closed /\ got_ref m2 3 /\ got_ref m2 5 /\ mux_next m2 = H2Read | None => False end) by (vm_compute; repeat split; reflexivity).
  rewrite S, E1, E2 in Q. destruct Q as ((Q1 & Q2 & Q3 & Q4) & Q5). exists s0,t1,m1,t2,m2.
  exact (conj eq_refl (conj A (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj A2 Q5))))))).
Qed.

(** ** The three classes of [RefH2Fault], each with an input *)
Definition server_end xs := match mux_server with Some s0 => mux_next (snd (hears xs s0)) | None => H2Read end.
Theorem connect_with_path : server_end [hello ++ head_of 1 false (connect_fields ++ [(B ":path",B "/")])] = H2Broken (Refused Meaning ProtocolError Violation).
Proof. vm_compute. reflexivity. Qed.
Theorem extended_connect : server_end [hello ++ head_of 1 false (connect_fields ++ [(B ":protocol",B "websocket")])] = H2Broken (Refused Meaning ProtocolError Violation).
Proof. vm_compute. reflexivity. Qed.
(** A request for another scheme is lawful, and not served here. *)
Theorem other_scheme : server_end [hello ++ head_of 1 true [(B ":method",B "GET");(B ":scheme",B "ftp");(B ":authority",B "a");(B ":path",B "/")]] = H2Broken (Refused Meaning InternalError LocalLimit).
Proof. vm_compute. reflexivity. Qed.
(** HF has no rule that shows a second acknowledgement to be a fault. *)
Theorem second_ack : server_end [hello ++ octets_of (4,1,0,[])%Z ++ octets_of (4,1,0,[])%Z] = H2Broken (Refused Settings InternalError AuditOnly).
Proof. vm_compute. reflexivity. Qed.

(** ** A connection that fails keeps what was finished
    The first of two requests is answered, then the server breaks the
    protocol. The client reports both and then says why it stops. *)
Definition two_gets : list job := [(B "GET",B "a",B "/",[]);(B "GET",B "a",B "/x",[])].
Definition one_answer := octets_of (4,0,0,[])%Z ++ head_of 1 false [(B ":status",B "200")] ++ data_of 1 true (B "done") ++ octets_of (0,0,0,[])%Z.
Theorem failure_keeps_results : exists c0 t m, mux_client two_gets = Some c0 /\ runs c0 t m /\ came t = one_answer /\
  In (Show [(1,Answered 200 (B "done"));(3,Lost)]) t /\ mux_next m = H2Broken (BadFrame (Connection,ProtocolError)).
Proof.
  destruct (mux_client two_gets) as [c0|] eqn:C; [|vm_compute in C; discriminate]. pose proof (hears_runs c0 [firstn 9 one_answer;skipn 9 one_answer] _ _ (R_open _)) as A.
  destruct (hears _ c0) as [t m] eqn:E. exists c0,t,m.
  assert (Q : match mux_client two_gets with Some c0 => let (t,m) := hears [firstn 9 one_answer;skipn 9 one_answer] c0 in (came t,filter (fun a => match a with Show _ => true | _ => false end) t,mux_next m) | None => ([],[],H2Read) end =
    (one_answer,[Show [(1,Answered 200 (B "done"));(3,Lost)]],H2Broken (BadFrame (Connection,ProtocolError)))) by (vm_compute; reflexivity).
  rewrite C, E in Q. injection Q as Q1 Q2 Q3. split; [reflexivity|]. split; [exact A|]. split; [exact Q1|]. split; [|exact Q3].
  assert (I : In (Show [(1,Answered 200 (B "done"));(3,Lost)]) (filter (fun a => match a with Show _ => true | _ => false end) t)) by (rewrite Q2; now left).
  exact (proj1 (proj1 (filter_In _ _ _) I)).
Qed.

(** ** Supported input, a duty that is stated and not proved
    REF-F21, due in REF-X36 to X45. [family] is known in advance, and
    takes a GET with a POST of any content up to a bound. Under one plain
    schedule, in which each side in turn writes all it has and the other
    side hears all of it, both requests on the one connection get the
    answer of the origin server, nothing fails, and the client reports and
    is through. [two_streams_served] is one instance. Until this is proved
    [RefHFConforms.SupportedInput] stays false for HTTP/2. *)
Definition support_duty : Prop := exists family : list job -> bool,
  (forall b, length b <= 1000 -> family [(B "GET",B "a",B "/",[]);(B "POST",B "a",B "/",b)] = true) /\
  forall jobs, family jobs = true -> exists c0 s0 rounds fuel, mux_client jobs = Some c0 /\ mux_server = Some s0 /\
    let '(tc,c,(_,s)) := play rounds fuel [] [] [] c0 s0 in
    mux_next c = H2Finished /\ (forall r, m_phase c <> Failed r /\ m_phase s <> Failed r) /\
    exists rs, In (Show rs) tc /\ Forall2 (fun ij r => let a := RefH2App.decide (ask_fields (snd ij)) (snd (snd ij)) in
      r = (fst ij,Answered (Response.rsp_status a) (Response.rsp_body a))) (RefH2.numbered 1 jobs) rs.
