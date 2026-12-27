(** Runs of the HTTP/2 programs in which something gets in the way,
    computed: a window that is used up, SETTINGS that change it, answers
    out of order and with the same content, streams that are reset, a
    GOAWAY, and a connection that breaks. The general statements are in
    [RefH2Closed] for the two programs together and in [RefH2Conform] for
    each against any peer; these runs show that they speak of something. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From Stdlib Require String.
From FvHttp Require HFHpack HFH2StateFlow HFH2DebtHistory RefH2Duo HFH2Message Response RefH2 RefH2App XOne.
From FvHttp Require Import Bytes Spec HFUri HFH2Frames HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession HFH2StateErrors
  RefH2Message RefH2Watch RefH2Fault RefH2Wire RefH2Run RefH2Safe RefH2Conform RefH2Ex RefH2Pair RefH2Origin RefH2Closed.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** The closed system, step by step *)
(** What is chosen for one side: to write, or to read, at most [n]
    octets, to show a report, or to find the connection gone. *)
Inductive choice := Say (n : nat) | Hear (n : nat) | Tell | Cut.
Definition choose cuts (v : bytes) (over : bool) m (x : choice) : option (act * mux) :=
  match x, mux_next m with
  | Say (S n), H2Write w => let k := Nat.min (S n) (length w) in Some (Out (firstn k w),mux_did m (H2Wrote k))
  | Hear n, H2Read => match firstn n v with [] => None | y => Some (Inn y,mux_did m (H2Came y)) end
  | Tell, H2Report rs => Some (Show rs,mux_shown m)
  | Cut, H2Read => if cuts || over then Some (End,mux_did m H2Gone) else None
  | _,_ => None end.
(** A choice that is not open at its turn is passed over. *)
Definition done_with m := match mux_next m with H2Finished => true | _ => false end.
Fixpoint drive cuts (l : list (endpoint * choice)) t c s : option (list (endpoint * act) * mux * mux) :=
  match l with
  | [] => Some (t,c,s)
  | (Client,x) :: l => match choose cuts (unread Client t) false c x with Some (a,c') => drive cuts l (t ++ [(Client,a)]) c' s | None => drive cuts l t c s end
  | (Server,x) :: l => match choose cuts (unread Server t) (done_with c && match unread Server t with [] => true | _ => false end) s x with Some (a,s') => drive cuts l (t ++ [(Server,a)]) c s' | None => drive cuts l t c s end
  end.
Lemma choose_does cuts v over (gone : Prop) m x a m' : (cuts || over = true -> gone) -> choose cuts v over m x = Some (a,m') -> does gone v m a m'.
Proof.
  intros G E. unfold choose in E. destruct x as [[|n]|n| |]; destruct (mux_next m) as [w| |rs| |r] eqn:N; try discriminate.
  - injection E as <- <-. assert (0 < length w); [|apply D_write; [exact N|destruct (length w); cbn; lia|exact (Nat.le_min_r (Datatypes.S n) _)]]. unfold mux_next in N. destruct (k_left (m_link m)); [destruct (m_phase m); try discriminate; destruct (m_show m); discriminate|]. injection N as <-. cbn. lia.
  - destruct (firstn n v) as [|b y] eqn:F; [discriminate|]. injection E as <- <-. apply (D_read _ _ _ (b :: y) (skipn n v) N); [discriminate|]. now rewrite <- F, firstn_skipn.
  - injection E as <- <-. now apply D_show.
  - destruct (cuts || over); [|discriminate]. injection E as <- <-. apply D_gone; auto.
Qed.
Theorem drive_closed cuts c0 s0 l : forall t c s x, closed cuts c0 s0 t c s -> drive cuts l t c s = Some x -> closed cuts c0 s0 (fst (fst x)) (snd (fst x)) (snd x).
Proof.
  induction l as [|[[] ch] l IH]; intros t c s x C E; cbn [drive] in E; [injection E as <-; exact C|..]; destruct (choose _ _ _ _ _) as [[a m]|] eqn:H; try (exact (IH _ _ _ _ C E)); apply (IH _ _ _ _) in E; auto.
  - econstructor; [exact C|]. apply (choose_does _ _ _ _ _ _ _ _) with (2 := H). now rewrite orb_false_r.
  - econstructor 3; [exact C|]. apply (choose_does _ _ _ _ _ _ _ _) with (2 := H). intros G. apply orb_true_iff in G as [->|G]; [now left|right]. apply andb_true_iff in G as [G1 G2].
    unfold done_with in G1. destruct (mux_next c); try discriminate. destruct (unread Server t); [auto|discriminate].
Qed.
Definition driven cuts jobs l := match mux_client jobs, mux_server with Some c0, Some s0 => drive cuts l [] c0 s0 | _,_ => None end.
Lemma driven_closed cuts jobs l t c s : driven cuts jobs l = Some (t,c,s) -> exists c0 s0, mux_client jobs = Some c0 /\ mux_server = Some s0 /\ closed cuts c0 s0 t c s.
Proof.
  unfold driven. destruct (mux_client jobs) as [c0|]; [|discriminate]. destruct mux_server as [s0|]; [|discriminate]. intros E. exists c0,s0. repeat (split; [reflexivity|]). exact (drive_closed _ _ _ _ _ _ _ _ (J_open _ _ _) E).
Qed.

(** ** A window that is used up
    A POST of 70000 octets, and a GET on the next stream. The POST uses up
    the window of the connection; the GET, which needs none, goes out and
    is answered first; then the window is given back, and the POST is sent
    to its end and answered. *)
Definition long : bytes := repeat x61 (Z.to_nat 70000).
Definition long_jobs : list job := [(B "POST",B "a",B "/",long);(B "GET",B "a",B "/",[])].
Definition sent (i : nat) (n : Z) (last : bool) := (i,(n,last)).
Definition sizes (U : list (nat * unit_event)) := map (fun p => match snd p with Payload f d _ => sent (fst p) (Z.of_nat (length d)) f | _ => sent (fst p) 0 false end) U.
Definition said_of m := half Local (seen_of m).
Definition heard_of m := half Remote (seen_of m).
Definition played jobs r := match mux_client jobs, mux_server with Some c0, Some s0 => Some (play r 60 [] [] [] c0 s0) | _,_ => None end.
Lemma played_runs jobs r tc c ts s : played jobs r = Some (tc,c,(ts,s)) -> exists c0 s0, mux_client jobs = Some c0 /\ mux_server = Some s0 /\ runs c0 tc c /\ runs s0 ts s.
Proof.
  unfold played. destruct (mux_client jobs) as [c0|]; [|discriminate]. destruct mux_server as [s0|]; [|discriminate]. intros E. injection E as E. pose proof (play_runs c0 s0 r 60 [] [] [] c0 s0 (R_open _) (R_open _)) as H. rewrite E in H. eauto 7.
Qed.
Theorem window_used_up : exists c0 s0 tc c ts s tc' c' ts' s', mux_client long_jobs = Some c0 /\ mux_server = Some s0 /\ runs c0 tc c /\ runs s0 ts s /\ runs c0 tc' c' /\ runs s0 ts' s' /\
  (** The client waits: the POST is not all out, and no octet more may go. *)
  mux_next c = H2Read /\ room (k_watch (m_link c)) 1 = 0 /\ sizes (said_of c) = [sent 1 0 false;sent 1 16384 false;sent 1 16384 false;sent 1 16384 false;sent 1 16383 false;sent 3 0 false] /\
  (** The later request has been answered, the earlier one not. *)
  sizes (said_of s) = [sent 3 0 false;sent 3 3 true] /\
  (** It ends with both answered, in the other order. *)
  mux_next c' = H2Finished /\ sizes (said_of c') = sizes (said_of c) ++ [sent 1 4465 true] /\
  map (fun r => XOne.rs r) (took (said_of s') (heard_of c')) = [Some (3,0);Some (1,0)] /\
  map (fun r => (fst r,match snd r with Answered st b => (st,Z.of_nat (length b)) | _ => (0,0%Z) end)) (List.concat (shows tc')) = [(1,(200,70000%Z));(3,(200,3%Z))].
Proof.
  assert (Q : match played long_jobs 2, played long_jobs 9 with Some (tc,c,(ts,s)), Some (tc',c',(ts',s')) =>
      (mux_next c,room (k_watch (m_link c)) 1,sizes (said_of c),sizes (said_of s)) = (H2Read,0,[sent 1 0 false;sent 1 16384 false;sent 1 16384 false;sent 1 16384 false;sent 1 16383 false;sent 3 0 false],[sent 3 0 false;sent 3 3 true]) /\
      (mux_next c',sizes (said_of c'),map (fun r => XOne.rs r) (took (said_of s') (heard_of c')),map (fun r => (fst r,match snd r with Answered st b => (st,Z.of_nat (length b)) | _ => (0,0%Z) end)) (List.concat (shows tc'))) =
      (H2Finished,[sent 1 0 false;sent 1 16384 false;sent 1 16384 false;sent 1 16384 false;sent 1 16383 false;sent 3 0 false;sent 1 4465 true],[Some (3,0);Some (1,0)],[(1,(200,70000%Z));(3,(200,3%Z))]) | _,_ => False end) by (vm_compute; split; reflexivity).
  destruct (played long_jobs 2) as [[[tc c] [ts s]]|] eqn:E1; [|destruct Q]. destruct (played long_jobs 9) as [[[tc' c'] [ts' s']]|] eqn:E2; [|destruct Q].
  destruct (played_runs _ _ _ _ _ _ E1) as (c0 & s0 & Oc & Os & Rc & Rs). destruct (played_runs _ _ _ _ _ _ E2) as (c1 & s1 & Oc' & Os' & Rc' & Rs'). assert (c1 = c0) as -> by congruence. assert (s1 = s0) as -> by congruence.
  exists c0,s0,tc,c,ts,s,tc',c',ts',s'. repeat (split; [assumption|]).
  destruct Q as [Q Q']. injection Q as Q1 Q2 Q3 Q4. injection Q' as Q5 Q6 Q7 Q8. rewrite Q3. auto 9.
Qed.

(** ** One program against a peer that is not one of ours *)
Definition at_client jobs xs (P : list act -> mux -> Prop) := exists c0 t m, mux_client jobs = Some c0 /\ runs c0 t m /\ came t = List.concat xs /\ P t m.
Definition at_server xs (P : list act -> mux -> Prop) := exists s0 t m, mux_server = Some s0 /\ runs s0 t m /\ came t = List.concat xs /\ P t m.
Lemma at_client_by jobs xs P : match mux_client jobs with Some c0 => let (t,m) := hears xs c0 in came t = List.concat xs /\ P t m | None => False end -> at_client jobs xs P.
Proof. destruct (mux_client jobs) as [c0|] eqn:O; [|intros []]. intros H. pose proof (hears_runs c0 xs _ _ (R_open _)) as R. destruct (hears xs c0) as [t m]. exists c0,t,m. auto. Qed.
Lemma at_server_by xs P : match mux_server with Some s0 => let (t,m) := hears xs s0 in came t = List.concat xs /\ P t m | None => False end -> at_server xs P.
Proof. destruct mux_server as [s0|] eqn:O; [|intros []]. intros H. pose proof (hears_runs s0 xs _ _ (R_open _)) as R. destruct (hears xs s0) as [t m]. exists s0,t,m. auto. Qed.

(** ** Nothing that may go is held back
    When a program asks for input, whatever the peer has sent, DATA that
    is still to go waits for one of three things: the GOAWAY left its
    stream out, a flow-control debt is marked on the stream, or there is
    no octet of window. As soon as SETTINGS or a WINDOW_UPDATE makes room,
    the program is no longer at rest and goes on. *)
Definition held_back w i := HFH2DebtHistory.mark (w_flow w) i = true \/ room w i = 0.
Lemma chunk_none w i rest : chunk w i rest = None -> held_back w i.
Proof. unfold chunk, held_back. cbv zeta. destruct (HFH2DebtHistory.mark _ i); [auto|]. cbn [orb]. destruct (Nat.eqb_spec (room w i) 0); [auto|discriminate]. Qed.
Lemma first_none {A} (f : A -> option out) l x : first_of f l = None -> In x l -> f x = None.
Proof. induction l as [|y l IH]; [intros _ []|]. cbn [first_of]. destruct (f y) eqn:X; [discriminate|]. intros H [<-|I]; auto. Qed.
Theorem client_prompt m0 t m i j : opened m0 -> runs m0 t m -> m_who m = Client -> mux_next m = H2Read -> In (i,j) (RefH2.numbered 1 (m_jobs m)) -> let w := k_watch (m_link m) in
  match view (streams_of w) i with
  | Idle => may_open w = false
  | Open | HalfRemote => disowned w i = true \/ held_back w i
  | _ => True end.
Proof.
  intros O R C N I w. pose proof (reads_when_quiet _ _ _ O R N) as [Q _]. fold w in Q. rewrite C in Q. unfold next_out in Q. destruct (w_due w); [|discriminate].
  pose proof (first_none _ _ _ Q I) as H. unfold client_piece in H. destruct j as [[[m' a] p] b].
  destruct (view (streams_of w) i); try exact Logic.I; [destruct (may_open w); [discriminate|reflexivity]|..]; (destruct (disowned w i); [now left|right; exact (chunk_none _ _ _ H)]).
Qed.
Theorem server_goes_on m0 t m i : opened m0 -> runs m0 t m -> m_who m = Server -> mux_next m = H2Read -> let w := k_watch (m_link m) in
  view (streams_of w) i = HalfRemote -> held_back w i.
Proof.
  intros O R C N w V. pose proof (reads_when_quiet _ _ _ O R N) as [Q _]. fold w in Q. rewrite C in Q.
  pose proof (runs_fit _ _ _ O R) as F. assert (P : m_phase m = Live) by (unfold mux_next in N; destruct (k_left _); [|discriminate]; destruct (m_phase m); [reflexivity|destruct (m_show m); discriminate..]).
  destruct (fi_well _ F P) as [W _]. fold w in W. unfold next_out in Q. destruct (w_due w); [|discriminate].
  assert (I : In i (rev (seen (streams_of w)))) by (apply in_rev; rewrite rev_involutive; apply (we_seen _ _ _ W); rewrite V; discriminate).
  pose proof (first_none _ _ _ Q I) as H. unfold server_piece in H. rewrite V in H. unfold answer_piece in H. destruct (skim _); [discriminate|]. exact (chunk_none _ _ _ H).
Qed.

(** ** SETTINGS that change the window
    The peer allows the client nothing on a stream at first, then four
    octets. It takes the window back when they have gone, so that the
    client is four octets in debt (RFC 9113 §6.9.2), gives seven back, and
    raises the window once more. The client sends what it may each time,
    and the whole content in the end. *)
Definition window_of (n : nat) : bytes := octets_of (4,0,0,[x00;x04;x00;x00;x00;RefH2Wire.oct (Z.of_nat n)])%Z.
Definition give i n : bytes := octets_of (8,0,Z.of_nat i,put32 n)%Z.
Definition ok_head i fin := head_of i fin [(B ":status",B "200")].
Definition one_post : list job := [(B "POST",B "a",B "/",B "abcdefgh")].
Definition credit_now m i := HFH2StateFlow.credit (HFH2DebtHistory.window (w_flow (k_watch (m_link m)))) i.
Definition stands i credit out m := (mux_next m,credit_now m i,HFH2Message.body (project i (said_of m))) = (H2Read,credit,out).
Theorem settings_change_window : let a := [window_of 0] in let b := a ++ [window_of 4] in let c := b ++ [window_of 0] in let d := c ++ [give 1 7] in let e := d ++ [window_of 2] in
  at_client one_post a (fun _ m => stands 1 0%Z [] m /\ view (streams_of (k_watch (m_link m))) 1 = Open) /\
  at_client one_post b (fun _ m => stands 1 0%Z (B "abcd") m) /\ at_client one_post c (fun _ m => stands 1 (-4)%Z (B "abcd") m) /\
  at_client one_post d (fun _ m => stands 1 0%Z (B "abcdefg") m) /\ at_client one_post e (fun _ m => stands 1 1%Z (B "abcdefgh") m /\ view (streams_of (k_watch (m_link m))) 1 = HalfLocal) /\
  at_client one_post (e ++ [ok_head 1 true]) (fun t m => shows t = [[(1,Answered 200 [])]] /\ mux_next m = H2Finished).
Proof. cbv zeta. repeat split; (apply at_client_by; vm_compute; repeat split; reflexivity). Qed.

(** ** RST_STREAM
    The peer resets the first of two requests and answers the second. The
    client tells the two apart, and the connection stays in order. *)
Definition reset i code : bytes := octets_of (3,0,Z.of_nat i,put32 code)%Z.
Definition done_body i b : bytes := data_of i true b.
Theorem reset_beside_answer : at_client two_gets [window_of 100;reset 1 7;ok_head 3 false;done_body 3 (B "done")] (fun t m =>
  shows t = [[(1,WasReset);(3,Answered 200 (B "done"))]] /\ mux_next m = H2Finished).
Proof. apply at_client_by. vm_compute. repeat split. Qed.
(** The server drops a request that its client resets, half sent, and
    answers the next. *)
Theorem reset_at_server : at_server [hello;head_of 1 false (ask_fields (B "POST",B "a",B "/",B "abcdefgh"));reset 1 8;head_of 3 true get_fields] (fun _ m =>
  view (streams_of (k_watch (m_link m))) 1 = HFH2Push.Closed /\ project 1 (said_of m) = [] /\ got_ref m 3 /\ mux_next m = H2Read).
Proof. apply at_server_by. vm_compute. repeat split. Qed.

(** ** GOAWAY
    The peer will handle nothing above stream 1. The client waits for that
    one answer, reports the other request as not processed, and is through.
    Where the peer has allowed no stream so far, a GOAWAY leaves all the
    requests unsent. *)
Definition goaway l code : bytes := octets_of (7,0,0,put32 l ++ put32 code)%Z.
Definition no_stream : bytes := octets_of (4,0,0,[x00;x03;x00;x00;x00;x00])%Z.
Theorem goaway_leaves_out : at_client two_gets [window_of 100;goaway 1 0;ok_head 1 false;done_body 1 (B "done")] (fun t m =>
    shows t = [[(1,Answered 200 (B "done"));(3,Unprocessed)]] /\ mux_next m = H2Finished) /\
  at_client two_gets [no_stream;goaway 0 0] (fun t m => shows t = [[(1,Unprocessed);(3,Unprocessed)]] /\ said_of m = [] /\ mux_next m = H2Finished).
Proof. split; apply at_client_by; vm_compute; repeat split; reflexivity. Qed.

(** ** The same content from two requests *)
Definition twins : list job := [(B "GET",B "a",B "/",[]);(B "GET",B "a",B "/",[])].
Definition all := 5000.
Definition says n who : list (endpoint * choice) := repeat (who,Say all) n.
Definition served := says 9 Client ++ says 9 Server ++ [(Client,Hear all);(Server,Hear all)] ++ says 9 Client ++ says 9 Server ++ [(Server,Hear all)] ++ says 9 Server.
Definition to_the_end := served ++ [(Client,Hear all)] ++ says 9 Client ++ [(Client,Tell);(Server,Hear all);(Server,Cut)] ++ says 9 Server ++ [(Server,Hear all);(Server,Cut)].
(** The two answers with their streams exchanged. *)
Definition cross (U : list (nat * unit_event)) := map (fun p => (if fst p =? 1 then 3 else if fst p =? 3 then 1 else fst p,snd p)) U.
(** Where the messages read come from: the stream each is taken on, and
    the instance (stream and position in it) that wrote the frames. *)
Definition origins W R := map (fun r => (XOne.rk r,XOne.rs r)) (took W R).
Lemma crossed_is_not_traced jobs head whole W R i k n l : (k =? i) = false -> origins W R = (Some k,Some (i,n)) :: l -> ~ traced jobs head whole W R.
Proof.
  intros N E T. pose proof (tr_takes _ _ _ _ _ T) as H. unfold origins in E. destruct (took W R) as [|r t]; [discriminate|]. injection E as K1 K2 _.
  destruct (H r (or_introl eq_refl)) as (i' & j & w & _ & _ & A & B & _). assert (k = i') as <- by congruence. assert (k = i) as -> by congruence. now rewrite Nat.eqb_refl in N.
Qed.
(** The answers to two equal requests are equal. In the run each has its
    own source, on the stream of its request. A reader that gave each of
    them to the other request would see the same content on both streams,
    so no comparison of content could tell. Its records name the wrong
    instances, and [traced] does not hold of them. *)
Theorem content_is_no_origin : exists c0 s0 t c s, mux_client twins = Some c0 /\ mux_server = Some s0 /\ closed false c0 s0 t c s /\ mux_next c = H2Finished /\ mux_next s = H2Finished /\
  shows (by_side Client t) = [[(1,Answered 200 (B "REF"));(3,Answered 200 (B "REF"))]] /\
  let W := said_of s in let R := heard_of c in
  origins W R = [(Some 1,Some (1,0));(Some 3,Some (3,0))] /\
  project 1 (cross R) = project 1 R /\ project 3 (cross R) = project 3 R /\
  origins W (cross R) = [(Some 3,Some (1,0));(Some 1,Some (3,0))] /\
  forall head whole, ~ traced twins head whole W (cross R).
Proof.
  assert (Q : match driven false twins to_the_end with Some (t,c,s) =>
      (mux_next c,mux_next s,shows (by_side Client t)) = (H2Finished,H2Finished,[[(1,Answered 200 (B "REF"));(3,Answered 200 (B "REF"))]]) /\
      let W := said_of s in let R := heard_of c in
      (origins W R,project 1 (cross R),project 3 (cross R),origins W (cross R)) = ([(Some 1,Some (1,0));(Some 3,Some (3,0))],project 1 R,project 3 R,[(Some 3,Some (1,0));(Some 1,Some (3,0))])
    | None => False end) by (vm_compute; split; reflexivity).
  destruct (driven false twins to_the_end) as [[[t c] s]|] eqn:E; [|destruct Q]. destruct (driven_closed _ _ _ _ _ _ E) as (c0 & s0 & Oc & Os & C). exists c0,s0,t,c,s. do 3 (split; [assumption|]).
  cbv zeta in Q. destruct Q as [Q Q']. injection Q as Q1 Q2 Q3. injection Q' as Q4 Q5 Q6 Q7. do 3 (split; [assumption|]). cbv zeta. do 4 (split; [assumption|]).
  intros head whole T. exact (crossed_is_not_traced twins head whole _ _ 1 3 0 _ eq_refl Q7 T).
Qed.

(** ** The connection breaks
    The server has read both requests and written both answers when the
    connection breaks. The client has read the first answer and the start
    of the second: it reports the second as lost. It does not say that
    the request was not processed, for it was. *)
Theorem lost_though_answered : exists c0 s0 t c s, mux_client twins = Some c0 /\ mux_server = Some s0 /\ closed true c0 s0 t c s /\ mux_next c = H2Finished /\
  shows (by_side Client t) = [[(1,Answered 200 (B "REF"));(3,Lost)]] /\
  sizes (heard_of s) = [sent 1 0 false;sent 3 0 false] /\ sizes (said_of s) = [sent 1 0 false;sent 1 3 true;sent 3 0 false;sent 3 3 true] /\
  sizes (heard_of c) = [sent 1 0 false;sent 1 3 true;sent 3 0 false].
Proof.
  assert (Q : match driven true twins (served ++ [(Client,Hear 105)] ++ says 9 Client ++ [(Client,Cut);(Client,Tell)]) with Some (t,c,s) =>
      (mux_next c,shows (by_side Client t),sizes (heard_of s),sizes (said_of s),sizes (heard_of c)) = (H2Finished,[[(1,Answered 200 (B "REF"));(3,Lost)]],[sent 1 0 false;sent 3 0 false],
        [sent 1 0 false;sent 1 3 true;sent 3 0 false;sent 3 3 true],[sent 1 0 false;sent 1 3 true;sent 3 0 false]) | None => False end) by (vm_compute; reflexivity).
  destruct (driven true twins _) as [[[t c] s]|] eqn:E in Q; [|destruct Q]. destruct (driven_closed _ _ _ _ _ _ E) as (c0 & s0 & Oc & Os & C). injection Q as Q1 Q2 Q3 Q4 Q5. exists c0,s0,t,c,s. auto 9.
Qed.
