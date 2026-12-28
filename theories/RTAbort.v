(** * RT-III-A: the round trip, with streams given up and the upstream connection closed

    [RTSys]'s system runs to the end on two connections that never break.
    Here a stream may be reset by either end at any time (RFC 9113
    §5.4.2, §8.1), and the origin may close its connection at any time
    (RFC 9112 §9.5, §9.6).  What is new, and what is not:

    - the HTTP/1.1 connection, the requests sent on and the answers
      settled are [RTSys]'s: [act]'s [AStep m] is [RTSys.step m], for the
      moves [upward].  So all that [RTGen], [RTConv] and [RTHops] prove of
      them over [RTSys.Reach] holds here ([run_reach]);
    - the HTTP/2 connection is modelled by its frames HEADERS, DATA and
      RST_STREAM, in order in each direction ([x_up], [x_down]).  Each end
      keeps HF's audit of what it wrote and read: [take] is
      [RefH2Watch.go], which lets no endpoint reset a stream itself, and
      with it HF's two further moves of a session
      ([HFH2AuditSession.move]): an endpoint's own RST_STREAM, and a frame
      that was under way when it was sent ([InFlight]), which is dropped.
      [client_audit]: the client's log is a run of HF's session.
    - an end may write its message in any pieces, stop anywhere, and
      never go on.

    Left out on the HTTP/2 connection: octets, header compression,
    settings, flow control and GOAWAY, and with them connection errors and
    the state that decoding depends on.  No refinement between this model
    and the octets of [RTSys]'s HTTP/2 connection is proved.

    The origin's close is a fact apart from the octets: [AClose] stops the
    origin, with any part of its last answer unsent; [ASeeEnd] is the
    gateway reading the end, after all octets before it.  After that it
    neither sends nor reads on that connection.  Its responses all have a
    Content-Length or no content, so none is ended by the close. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Spec Response HFUri HFH2Frames HFH2State HFH2Push HFH2Control HFH2AuditSession HFClientConn HFServerConn RefH2Watch RefH2Run RTSys RTObs RTGen RTConv RTProxy RTWay RTHops.
From FvHttp Require HFH2StateErrors HFH2Message RefH2 RefH2Duo RefH2Safe RefH2App RefBridge XOneView.
Import ListNotations String.StringSyntax.
Local Abbreviation content_of := RefH2Safe.content_of.
Local Abbreviation event_of := RefH2Safe.event_of.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Local Abbreviation length := List.length.

(** ** One end of the HTTP/2 connection *)
Inductive unit_ := Piece (e : unit_event) | Rst.
Definition wire := list (nat * unit_).
Definition member (i : nat) l := existsb (Nat.eqb i) l.
(** The least that is owed to a frame that comes too late (RFC 9113 §5.1):
    its field section is decoded, its octets count for flow control. *)
Definition owed : HFH2StateErrors.effects := HFH2StateErrors.Effects True (fun _ => False) (fun _ => True).
Definition take who s o : option snapshot :=
  match o with
  | Control Local i Reset => option_map (fun n => Snap n (received s) (i :: resets s)) (book_move who Local i Reset (streams s))
  | InFlight i (Fields (HFH2Frames.Headers _) _ | Payload _ _ _) _ => if member i (resets s) && shut (streams s) i then Some s else None
  | InFlight _ _ _ => None
  | _ => go who s o end.
(** What an end notes of a unit that it writes, and of one that it reads.
    A reset for a stream that is over already is none for this end. *)
Definition sends (i : nat) (u : unit_) : list observation := match u with Piece e => [Frame Local i e] | Rst => [Control Local i Reset] end.
Definition reads_ (s : snapshot) (i : nat) (u : unit_) : list observation :=
  match u with
  | Piece e => if member i (resets s) then [InFlight i e owed] else [Frame Remote i e]
  | Rst => if shut (streams s) i then [] else [Control Remote i Reset] end.
Fixpoint takes_ who s os : option snapshot := match os with [] => Some s | o :: l => match take who s o with Some t => takes_ who t l | None => None end end.
Definition noted who (w : watch) (os : list observation) : option watch :=
  match takes_ who (w_snap w) os with
  | Some s => Some (Watch s (w_seen w ++ os) (w_flow w) (w_ctl w) (w_in w) (w_out w) (w_part_in w) (w_part_out w) (w_due w))
  | None => None end.
Definition with_watch (k : link) (w : watch) := Link w (k_heard k) (k_magic k) (k_rest k) (k_said k) (k_left k).

(** The next unit of a message: its head, then its content in pieces. *)
Definition next_unit (head : list field) (b : bytes) (es : list HFH2Frames.event) (n : nat) : option unit_event :=
  match es with
  | [] => Some (Fields (HFH2Frames.Headers (is_nil b)) head)
  | _ => if RefH2Duo.ended es || (n =? 0) then None else
           let rest := skipn (length (HFH2Message.body es)) b in Some (Payload (length rest <=? n) (firstn n rest) (length (firstn n rest))) end.

(** ** The system *)
Definition answer := (list field * bytes)%type.
Record cut := Cut {
  x_core : core;                  (* RTSys's state; its two watches hold the logs of the two ends *)
  x_up : wire;                    (* under way from the client to the gateway *)
  x_down : wire;                  (* and back *)
  x_shut : bool;                  (* the origin has closed the connection *)
  x_end : bool;                   (* and the gateway has read that *)
  x_fail : list (nat * answer) }. (* answers that the gateway gives because of it *)
Definition c_watch (y : core) := k_watch (m_link (y_c y)).
Definition g_watch (y : core) := watch_of (y_g y).
Definition put_c (y : core) (w : watch) := let c := y_c y in Core (Mux (m_who c) (m_jobs c) (with_watch (m_link c) w) (m_show c) (m_phase c)) (y_g y) (y_o y).
Definition put_g (y : core) (w : watch) := let g := y_g y in Core (y_c y) (Gate (with_watch (g_dn g) w) (g_up g) (g_ans g)) (y_o y).
Definition failed (x : cut) i := option_map snd (find (fun p => fst p =? i) (x_fail x)).
(** The answer that the gateway has for stream i. *)
Definition answer_of (x : cut) i : option answer := match slot (y_g (x_core x)) i with Some (_, a) => Some a | None => failed x i end.
Definition job_of (jobs : list job) i := option_map snd (find (fun p => fst p =? i) (asks jobs)).

Inductive act :=
| AStep (m : move)
| AAsk (i n : nat) | ACancel (i : nat) | AHearC           (* the client: writes a unit of request i, resets, reads *)
| AAnswer (i n : nat) | AReset (i : nat) | AHearG         (* the gateway: the same *)
| AClose | ASeeEnd
| AFail (i st : nat)                                      (* stream i answered by the gateway since the connection is closed *)
| ADrop (i n : nat).                                      (* the n-th response read is given up, with stream i *)
(** What the gateway does because of an end, for the proxy's records. *)
Inductive note := NFail (i : nat) | NDrop (i n : nat).
Definition outcome := option (cut * list RTSys.event * list note).

Definition upward (m : move) : bool :=
  match m with GFwd _ | GUpWrite _ | GUpRead _ | GPoll | GRelay _ _ | GOwn _ _ | GReplace _ _ _ | OServe | OWrite _ | ORead _ => true | _ => false end.
(** What the closed connection still allows. *)
Definition allowed (x : cut) (m : move) : bool :=
  match m with
  | OServe | OWrite _ | ORead _ => negb (x_shut x)
  | GFwd _ | GUpWrite _ | GUpRead _ => negb (x_end x)
  | GRelay i _ | GOwn i _ | GReplace i _ _ => match failed x i with None => true | Some _ => false end
  | GPoll => true
  | _ => false end.
Definition on_core (x : cut) (y : core) := Cut y (x_up x) (x_down x) (x_shut x) (x_end x) (x_fail x).
Definition c_does (x : cut) os (up down : wire) : outcome :=
  match noted Client (c_watch (x_core x)) os with Some w => Some (Cut (put_c (x_core x) w) up down (x_shut x) (x_end x) (x_fail x), [], []) | None => None end.
Definition g_does (x : cut) os (up down : wire) : outcome :=
  match noted Server (g_watch (x_core x)) os with Some w => Some (Cut (put_g (x_core x) w) up down (x_shut x) (x_end x) (x_fail x), [], []) | None => None end.
Definition c_said (y : core) i := project i (half Local (w_seen (c_watch y))).
Definition c_read (y : core) i := project i (half Remote (w_seen (c_watch y))).
Definition g_said (y : core) i := project i (half Local (w_seen (g_watch y))).
Definition g_read (y : core) i := project i (half Remote (w_seen (g_watch y))).

Definition acts (jobs : list job) (a : act) (x : cut) : outcome :=
  let y := x_core x in let g := y_g y in let k := g_up g in
  match a with
  | AStep m => if allowed x m then match step m y with Some (y', es) => Some (on_core x y', es, []) | None => None end else None
  | AAsk i n => match job_of jobs i with
      | Some j => if job_ok j then
          match next_unit (ask_fields j) (content_of j) (c_said y i) n with Some e => c_does x (sends i (Piece e)) (x_up x ++ [(i, Piece e)]) (x_down x) | None => None end else None
      | None => None end
  | ACancel i => c_does x (sends i Rst) (x_up x ++ [(i, Rst)]) (x_down x)
  | AHearC => match x_down x with (i, u) :: l => c_does x (reads_ (w_snap (c_watch y)) i u) (x_up x) l | [] => None end
  | AAnswer i n => match whole g i, answer_of x i with
      | Some _, Some (fs, b) => match next_unit fs b (g_said y i) n with Some e => g_does x (sends i (Piece e)) (x_up x) (x_down x ++ [(i, Piece e)]) | None => None end
      | _, _ => None end
  | AReset i => g_does x (sends i Rst) (x_up x) (x_down x ++ [(i, Rst)])
  | AHearG => match x_up x with (i, u) :: l => g_does x (reads_ (w_snap (g_watch y)) i u) l (x_down x) | [] => None end
  | AClose => if x_shut x then None else Some (Cut y (x_up x) (x_down x) true (x_end x) (x_fail x), [], [])
  | ASeeEnd => if x_shut x && negb (x_end x) && (length (c_all k) =? length (s_out (y_o y))) then Some (Cut y (x_up x) (x_down x) (x_shut x) true (x_fail x), [], []) else None
  | AFail i st => match whole g i, answer_of x i with
      | Some (fs, _), None => if x_end x && match up_poll k with None => true | Some _ => false end then
          Some (Cut y (x_up x) (x_down x) (x_shut x) (x_end x) (x_fail x ++ [(i, own_of (RefH2App.the (HFUri.B ":method") fs) st)]), [], [NFail i]) else None
      | _, _ => None end
  | ADrop i n => match answer_of x i, fetched k n with None, Some _ => Some (x, [], [NDrop i n]) | _, _ => None end
  end.

Definition begin (jobs : list job) : option cut := option_map (fun y => Cut y [] [] false false []) (start jobs).
Inductive Run (jobs : list job) : list RTSys.event -> list note -> cut -> Prop :=
| R_start x : begin jobs = Some x -> Run jobs [] [] x
| R_act t u x a x' es ns : Run jobs t u x -> acts jobs a x = Some (x', es, ns) -> Run jobs (t ++ es) (u ++ ns) x'.

(** ** Each log is an audit *)
Definition ran who (w : watch) := takes_ who HFH2AuditSession.start (w_seen w) = Some (w_snap w).
Lemma takes_app who a : forall s b, takes_ who s (a ++ b) = match takes_ who s a with Some t => takes_ who t b | None => None end.
Proof. induction a as [|o a IH]; intros s b; [reflexivity|]. cbn [Datatypes.app takes_]. destruct (take who s o); [apply IH|reflexivity]. Qed.
Lemma noted_ran who w os w' : ran who w -> noted who w os = Some w' -> ran who w' /\ w_seen w' = w_seen w ++ os.
Proof. unfold ran, noted. intros R. destruct (takes_ who (w_snap w) os) as [s|] eqn:T; [|discriminate]. intros [= <-]. cbn [w_seen w_snap]. split; [now rewrite takes_app, R|reflexivity]. Qed.
Theorem took s o t : (forall i e a, o = InFlight i e a -> a = owed) -> take Client s o = Some t -> HFH2AuditSession.move open_limits s o t.
Proof.
  intros W H. destruct o as [d i e|d i op|g|i e a]; try exact (went _ _ _ H).
  - destruct d; [|exact (went _ _ _ H)]. destruct op; try exact (went _ _ _ H). cbn [take] in H. destruct (book_move _ _ _ _ _) as [n|] eqn:M; [|discriminate]. injection H as <-.
    apply (Manage open_limits s Local i Reset n); [now left|]. eapply book_moved; [|exact M]. unfold bound. now destruct (owner i).
  - rewrite (W _ _ _ eq_refl) in *.
    assert (K : (if member i (resets s) && shut (streams s) i then Some s else None) = Some t -> HFH2StateErrors.minimal e owed -> match e with Fields (Promise id) _ => False | _ => True end -> HFH2AuditSession.move open_limits s (InFlight i e owed) t).
    { destruct (member i (resets s)) eqn:M; [|discriminate]. unfold shut. destruct (view (streams s) i) eqn:V; try discriminate. intros [= <-] Mn P. apply existsb_exists in M as (j & J & M). apply Nat.eqb_eq in M as <-.
      replace s with (advance_book s (streams s)) at 2 by (now destruct s). apply DiscardLate; [exact J|exact V|exact Mn|]. destruct e as [[|]| |]; try reflexivity. destruct P. }
    cbn [take] in H. destruct e as [[f|id] fs|f c n|]; try discriminate H; apply (K H); cbn; auto.
Qed.
Lemma takes_run s0 : forall os l s t, (forall i e a, In (InFlight i e a) os -> a = owed) -> HFH2AuditSession.run open_limits s0 l s -> takes_ Client s os = Some t -> HFH2AuditSession.run open_limits s0 (l ++ os) t.
Proof.
  induction os as [|o os IH]; intros l s t W R G; cbn [takes_] in G; [injection G as <-; now rewrite app_nil_r|].
  destruct (take _ _ _) as [u|] eqn:E; [|discriminate]. replace (l ++ o :: os) with ((l ++ [o]) ++ os) by (now rewrite <- app_assoc).
  apply (IH _ u); [intros i e a I; apply (W i e a); now right| |exact G]. eapply run_snoc; [exact R|]. apply took; [|exact E]. intros i e a ->. apply (W i e a). now left.
Qed.
Lemma sends_owed i u j e a : In (InFlight j e a) (sends i u) -> a = owed.
Proof. destruct u; intros [H|[]]; discriminate H. Qed.
Lemma reads_owed s i u j e a : In (InFlight j e a) (reads_ s i u) -> a = owed.
Proof. destruct u; cbn [reads_]; [destruct (member _ _)|destruct (shut _ _)]; intros I; try (destruct I as [H|[]]; try discriminate H; now injection H as _ _ <-); destruct I. Qed.

(** ** What a move does to the two halves of the state *)
Lemma upward_h2 m y y' es : upward m = true -> step m y = Some (y', es) -> y_c y' = y_c y /\ g_dn (y_g y') = g_dn (y_g y).
Proof. destruct m; try discriminate; intros _ S; stepped S; split; reflexivity. Qed.
Lemma allowed_up x m : allowed x m = true -> upward m = true.
Proof. destruct m; auto. Qed.
Lemma whole_same g g' i : g_dn g = g_dn g' -> whole g i = whole g' i.
Proof. unfold whole, asked, watch_of. now intros ->. Qed.
Lemma put_c_same y : forall w, y_g (put_c y w) = y_g y /\ c_watch (put_c y w) = w.
Proof. intros w. split; reflexivity. Qed.

(** ** What each end has said and read on a stream *)
Definition of_unit (u : unit_) : list HFH2Frames.event := match u with Piece e => event_of e | Rst => [] end.
Definition under_way (l : wire) i := flat_map (fun x => if i =? fst x then of_unit (snd x) else []) l.
Lemma way_app a b i : under_way (a ++ b) i = under_way a i ++ under_way b i.
Proof. apply flat_map_app. Qed.
Lemma project_log d j os new : project j (half d (os ++ new)) = project j (half d os) ++ project j (half d new).
Proof. unfold half, project. now rewrite !flat_map_app. Qed.
Lemma project_sends j i u : project j (half Local (sends i u)) = (if j =? i then of_unit u else []) /\ project j (half Remote (sends i u)) = [].
Proof. destruct u; cbn; unfold for_stream; cbn; [destruct (Nat.eqb_spec j i); cbn; [rewrite app_nil_r|]; auto|destruct (_ =? _); auto]. Qed.
Lemma project_reads j s i u : project j (half Local (reads_ s i u)) = [] /\ project j (half Remote (reads_ s i u)) = (if (j =? i) && negb (match u with Piece _ => member i (resets s) | Rst => false end) then of_unit u else []).
Proof.
  destruct u; cbn [reads_]; [destruct (member _ _)|destruct (shut _ _)]; cbn; unfold for_stream; cbn; destruct (Nat.eqb_spec j i); cbn; rewrite ?app_nil_r; auto.
Qed.
(** One direction: what one end [said], the other [read], and the units
    between them.  Until the reader has reset the stream itself nothing is
    lost; and at all times it has read a beginning of what was said. *)
Record joined (said read between : list HFH2Frames.event) (dropped : bool) : Prop := {
  jo_all : dropped = false -> said = read ++ between; jo_part : exists z, said = read ++ z }.
Lemma joined_say a r b d e : joined a r b d -> joined (a ++ e) r (b ++ e) d.
Proof. intros [A (z & Z)]. split; [intros D; now rewrite (A D), app_assoc|exists (z ++ e); now rewrite Z, app_assoc]. Qed.
Lemma joined_read a r e b : joined a r (e ++ b) false -> joined a (r ++ e) b false.
Proof. intros [A _]. pose proof (A eq_refl) as E. rewrite app_assoc in E. split; [auto|eauto]. Qed.
Lemma joined_drop a r b b' d : joined a r b d -> joined a r b' true.
Proof. intros [_ P]. split; [discriminate|exact P]. Qed.

(** *** An end's own resets are never taken back *)
Lemma take_resets who s o t j : take who s o = Some t -> member j (resets s) = true -> member j (resets t) = true.
Proof.
  assert (G : go who s o = Some t -> resets t = resets s).
  { destruct o as [d i e|d i op|g|]; cbn [go]; try discriminate.
    - destruct (message_op e); [|discriminate]. destruct (_ && _); [discriminate|]. destruct (book_move _ _ _ _ _); [|discriminate]. now intros [= <-].
    - assert (K : forall op, option_map (advance_book s) (book_move who d i op (streams s)) = Some t -> resets t = resets s) by (intros op'; destruct (book_move _ _ _ _ _); [|discriminate]; now intros [= <-]).
      destruct op; try discriminate; try apply K. destruct (remote d); [apply K|discriminate].
    - destruct (_ && _); [|discriminate]. now intros [= <-]. }
  destruct o as [d i e|d i op|g|i e a]; try (intros H M; now rewrite (G H)).
  - destruct d; [|intros H M; now rewrite (G H)]. destruct op; try (intros H M; now rewrite (G H)). cbn [take]. destruct (book_move _ _ _ _ _); [|discriminate]. intros [= <-] M. cbn [resets member existsb]. unfold member in M. rewrite M. apply orb_true_r.
  - cbn [take]. destruct e as [[]| |]; try discriminate; (destruct (_ && _); [|discriminate]; now intros [= <-]).
Qed.
Lemma takes_resets who j : forall os s t, takes_ who s os = Some t -> member j (resets s) = true -> member j (resets t) = true.
Proof. induction os as [|o os IH]; intros s t; cbn [takes_]; [now intros [= <-]|]. destruct (take who s o) eqn:E; [|discriminate]. intros H M. eauto using take_resets. Qed.
Lemma noted_resets who w os w' j : noted who w os = Some w' -> member j (resets (w_snap w')) = false -> member j (resets (w_snap w)) = false.
Proof. unfold noted. destruct (takes_ _ _ _) as [s|] eqn:T; [|discriminate]. intros [= <-] M. cbn [w_snap] in M. destruct (member j (resets (w_snap w))) eqn:N; [|reflexivity]. rewrite (takes_resets _ _ _ _ _ T N) in M. discriminate M. Qed.

(** *** The next unit continues the message *)
Lemma next_script h b es n e : RefH2Duo.Script h b es -> next_unit h b es n = Some e -> RefH2Duo.Script h b (es ++ event_of e).
Proof.
  intros S. unfold next_unit. destruct es as [|u z] eqn:Q.
  - intros [= <-]. exact (proj1 (RefH2Duo.script_top h b)).
  - rewrite <- Q in *. destruct (RefH2Duo.ended es) eqn:E; [discriminate|]. destruct (Nat.eqb_spec n 0) as [|N]; [discriminate|]. intros [= <-].
    assert (B : RefH2Safe.begun h b es) by (destruct S as [S|[S|S]]; [rewrite S in Q; discriminate|exact S|rewrite (RefH2Duo.full_ended _ _ _ S) in E; discriminate]).
    exact (proj1 (RefH2Duo.script_chunk _ _ _ _ B N)).
Qed.

(** ** What holds at every moment *)
Record Held (jobs : list job) (t : list RTSys.event) (x : cut) : Prop := {
  hd_reach : Reach jobs t (x_core x);
  hd_client : HFH2AuditSession.run open_limits HFH2AuditSession.start (w_seen (c_watch (x_core x))) (w_snap (c_watch (x_core x)));
  hd_gate : ran Server (g_watch (x_core x));
  hd_asks : forall i, joined (c_said (x_core x) i) (g_read (x_core x) i) (under_way (x_up x) i) (member i (resets (w_snap (g_watch (x_core x)))));
  hd_answers : forall i, joined (g_said (x_core x) i) (c_read (x_core x) i) (under_way (x_down x) i) (member i (resets (w_snap (c_watch (x_core x)))));
  hd_job : forall i, c_said (x_core x) i = [] \/ exists j, In (i, j) (asks jobs) /\ job_ok j = true /\ RefH2Duo.Script (ask_fields j) (content_of j) (c_said (x_core x) i);
  hd_answer : forall i, g_said (x_core x) i = [] \/ exists fs b, answer_of x i = Some (fs, b) /\ RefH2Duo.ended (g_read (x_core x) i) = true /\ RefH2Duo.Script fs b (g_said (x_core x) i) }.

Lemma whole_ended y i v : whole (y_g y) i = Some v -> RefH2Duo.ended (g_read y i) = true.
Proof. unfold whole. change (asked (y_g y) i) with (g_read y i). now destruct (RefH2Duo.ended _). Qed.
(** A request that the gateway has whole is whole at the client. *)
Lemma read_full jobs t x i : Held jobs t x -> RefH2Duo.ended (g_read (x_core x) i) = true -> exists j, In (i, j) (asks jobs) /\ job_ok j = true /\ RefH2Duo.full (ask_fields j) (content_of j) (g_read (x_core x) i) /\ c_said (x_core x) i = g_read (x_core x) i.
Proof.
  intros H E. destruct (hd_asks _ _ _ H i) as [_ (z & Z)]. destruct (hd_job _ _ _ H i) as [N|(j & I & J & S)]; [rewrite N in Z; symmetry in Z; apply app_eq_nil in Z as [Z _]; rewrite Z in E; discriminate E|].
  exists j. split; [exact I|]. split; [exact J|]. rewrite Z in S. pose proof (RefH2Duo.script_ended _ _ _ (RefH2Duo.script_prefix _ _ _ _ S) E) as F. split; [exact F|]. rewrite Z, (RefH2Duo.full_stops _ _ _ _ F S). apply app_nil_r.
Qed.
Lemma reach_c jobs t y w : Reach jobs t y -> Reach jobs t (put_c y w).
Proof. intros X. pose proof (reach_no_zero _ _ _ X) as N. destruct y as [c [dn up an] o]. apply (Re_h2 jobs t _ (y_c (put_c (Core c (Gate dn up an) o) w)) dn X); [intros i v; exact (fun W => W)|exact N]. Qed.
Lemma reach_g jobs t y w : Reach jobs t y -> keeps_whole y (put_g y w) -> no_zero (put_g y w) -> Reach jobs t (put_g y w).
Proof. intros X K N. destruct y as [c [dn up an] o]. exact (Re_h2 jobs t _ c (with_watch dn w) X K N). Qed.
Lemma job_of_in jobs i j : job_of jobs i = Some j -> In (i, j) (asks jobs).
Proof. unfold job_of. destruct (find _ _) as [[k j']|] eqn:Q; [|discriminate]. intros [= <-]. apply find_some in Q as [I E]. apply Nat.eqb_eq in E. cbn in E. now subst. Qed.

Lemma answer_kept x m y' es i a : allowed x m = true -> step m (x_core x) = Some (y', es) -> answer_of x i = Some a -> answer_of (on_core x y') i = Some a.
Proof.
  intros U S A. pose proof (upward_h2 _ _ _ _ (allowed_up _ _ U) S) as [_ D].
  assert (G : grows (x_core x) y') by (apply (step_grows m _ _ es); [intros k v W; now rewrite <- (whole_same _ _ k (eq_sym D))|exact S]).
  unfold answer_of in *. change (x_core (on_core x y')) with y'. destruct (slot (y_g (x_core x)) i) as [[i' a']|] eqn:Q; [rewrite (slot_grows _ _ _ _ G Q); exact A|].
  change (failed (on_core x y') i) with (failed x i). destruct (slot (y_g y') i) as [[i' a']|] eqn:Q'; [exfalso|exact A].
  assert (K : forall k v, failed x k = None -> slot (y_g (settle_with (x_core x) k v)) i = Some (i', a') -> False).
  { intros k v N. unfold slot, settle_with. cbn [y_g g_ans]. rewrite find_more. fold (slot (y_g (x_core x)) i). rewrite Q. cbn [find fst]. destruct (Nat.eqb_spec k i) as [->|]; [intros _; congruence|discriminate]. }
  destruct m; try discriminate U; cbn [allowed] in U; stepped S; try (cbn in Q'; unfold slot in *; cbn in Q'; congruence); destruct (failed x i0) eqn:N; try discriminate U; exact (K _ _ N Q').
Qed.
Lemma way_one i u j : under_way [(i, u)] j = if j =? i then of_unit u else [].
Proof. unfold under_way. cbn. destruct (j =? i); [apply app_nil_r|reflexivity]. Qed.
Lemma way_cons i u l j : under_way ((i, u) :: l) j = (if j =? i then of_unit u else []) ++ under_way l j.
Proof. reflexivity. Qed.
Ltac same_rest H := first [exact (hd_client _ _ _ H)|exact (hd_gate _ _ _ H)|exact (hd_asks _ _ _ H)|exact (hd_answers _ _ _ H)|exact (hd_job _ _ _ H)|exact (hd_answer _ _ _ H)].
Section Moves.
Variables (jobs : list job) (t : list RTSys.event) (x : cut).
Hypothesis H : Held jobs t x.
Local Abbreviation y := (x_core x).

Lemma client_writes i u w : noted Client (c_watch y) (sends i u) = Some w -> (forall e, u = Piece e -> c_said y i ++ event_of e = [] \/ exists j, In (i, j) (asks jobs) /\ job_ok j = true /\ RefH2Duo.Script (ask_fields j) (content_of j) (c_said y i ++ event_of e)) ->
  Held jobs t (Cut (put_c y w) (x_up x ++ [(i, u)]) (x_down x) (x_shut x) (x_end x) (x_fail x)).
Proof.
  intros N Sc. pose proof N as N0. unfold noted in N0. destruct (takes_ _ _ _) as [s|] eqn:T; [|discriminate]. injection N0 as Ew.
  assert (Se : w_seen w = w_seen (c_watch y) ++ sends i u) by (now rewrite <- Ew).
  assert (Q : forall j, c_said (put_c y w) j = c_said y j ++ if j =? i then of_unit u else []) by (intros j; unfold c_said; rewrite (proj2 (put_c_same y w)), Se, project_log, (proj1 (project_sends j i u)); reflexivity).
  assert (R : forall j, c_read (put_c y w) j = c_read y j) by (intros j; unfold c_read; rewrite (proj2 (put_c_same y w)), Se, project_log, (proj2 (project_sends j i u)); apply app_nil_r).
  constructor; cbn [x_core x_up x_down].
  - exact (reach_c _ _ _ w (hd_reach _ _ _ H)).
  - rewrite (proj2 (put_c_same y w)), <- Ew. cbn [w_seen w_snap]. exact (takes_run _ _ _ _ _ (sends_owed i u) (hd_client _ _ _ H) T).
  - exact (hd_gate _ _ _ H).
  - intros j. rewrite Q, way_app, way_one. exact (joined_say _ _ _ _ _ (hd_asks _ _ _ H j)).
  - intros j. rewrite R, (proj2 (put_c_same y w)). change (g_said (put_c y w) j) with (g_said y j). pose proof (hd_answers _ _ _ H j) as J. destruct (member j (resets (w_snap w))) eqn:M; [exact (joined_drop _ _ _ _ _ J)|]. now rewrite (noted_resets _ _ _ _ _ N M) in J.
  - intros j. rewrite Q. destruct (Nat.eqb_spec j i) as [->|]; [|rewrite app_nil_r; exact (hd_job _ _ _ H j)]. destruct u as [e|]; [exact (Sc _ eq_refl)|cbn [of_unit]; rewrite app_nil_r; exact (hd_job _ _ _ H i)].
  - exact (hd_answer _ _ _ H).
Qed.
Lemma client_reads i u l w : x_down x = (i, u) :: l -> noted Client (c_watch y) (reads_ (w_snap (c_watch y)) i u) = Some w -> Held jobs t (Cut (put_c y w) (x_up x) l (x_shut x) (x_end x) (x_fail x)).
Proof.
  intros D N. pose proof N as N0. unfold noted in N0. destruct (takes_ _ _ _) as [s|] eqn:T; [|discriminate]. injection N0 as Ew.
  assert (Se : w_seen w = w_seen (c_watch y) ++ reads_ (w_snap (c_watch y)) i u) by (now rewrite <- Ew).
  assert (Q : forall j, c_said (put_c y w) j = c_said y j) by (intros j; unfold c_said; rewrite (proj2 (put_c_same y w)), Se, project_log, (proj1 (project_reads j _ i u)); apply app_nil_r).
  constructor; cbn [x_core x_up x_down].
  - exact (reach_c _ _ _ w (hd_reach _ _ _ H)).
  - rewrite (proj2 (put_c_same y w)), <- Ew. cbn [w_seen w_snap]. exact (takes_run _ _ _ _ _ (reads_owed _ i u) (hd_client _ _ _ H) T).
  - exact (hd_gate _ _ _ H).
  - intros j. rewrite Q. exact (hd_asks _ _ _ H j).
  - intros j. unfold c_read. rewrite (proj2 (put_c_same y w)), Se, project_log, (proj2 (project_reads j _ i u)). fold (c_read y j). change (g_said (put_c y w) j) with (g_said y j).
    pose proof (hd_answers _ _ _ H j) as J. rewrite D, way_cons in J. destruct (member j (resets (w_snap (c_watch y)))) eqn:M.
    + assert (M' : member j (resets (w_snap w)) = true) by (destruct (member j (resets (w_snap w))) eqn:M'; [reflexivity|]; rewrite (noted_resets _ _ _ _ _ N M') in M; discriminate M). rewrite M'.
      destruct (Nat.eqb_spec j i) as [->|]; [|cbn [andb]; rewrite app_nil_r; exact (joined_drop _ _ _ _ _ J)]. destruct u as [e|]; [rewrite M|]; cbn [negb andb of_unit]; rewrite app_nil_r; exact (joined_drop _ _ _ _ _ J).
    + replace ((if (j =? i) && negb (match u with Piece _ => member i (resets (w_snap (c_watch y))) | Rst => false end) then of_unit u else [])) with (if j =? i then of_unit u else []) by (destruct (Nat.eqb_spec j i) as [->|]; [destruct u; [rewrite M|]|]; reflexivity).
      apply joined_read in J. destruct (member j (resets (w_snap w))); [exact (joined_drop _ _ _ _ _ J)|exact J].
  - intros j. rewrite Q. exact (hd_job _ _ _ H j).
  - exact (hd_answer _ _ _ H).
Qed.
Lemma gate_writes i u w : noted Server (g_watch y) (sends i u) = Some w -> (forall e, u = Piece e -> exists fs b, answer_of x i = Some (fs, b) /\ RefH2Duo.ended (g_read y i) = true /\ RefH2Duo.Script fs b (g_said y i ++ event_of e)) ->
  Held jobs t (Cut (put_g y w) (x_up x) (x_down x ++ [(i, u)]) (x_shut x) (x_end x) (x_fail x)).
Proof.
  intros N Sc. destruct (noted_ran _ _ _ _ (hd_gate _ _ _ H) N) as [Ra Se].
  assert (Q : forall j, g_said (put_g y w) j = g_said y j ++ if j =? i then of_unit u else []) by (intros j; unfold g_said; change (g_watch (put_g y w)) with w; rewrite Se, project_log, (proj1 (project_sends j i u)); reflexivity).
  assert (R : forall j, g_read (put_g y w) j = g_read y j) by (intros j; unfold g_read; change (g_watch (put_g y w)) with w; rewrite Se, project_log, (proj2 (project_sends j i u)); apply app_nil_r).
  assert (Wh : forall j, whole (y_g (put_g y w)) j = whole (y_g y) j) by (intros j; unfold whole; change (asked (y_g (put_g y w)) j) with (g_read (put_g y w) j); now rewrite R).
  constructor; cbn [x_core x_up x_down].
  - apply reach_g; [exact (hd_reach _ _ _ H)|intros j v; now rewrite Wh|unfold no_zero; rewrite Wh; exact (reach_no_zero _ _ _ (hd_reach _ _ _ H))].
  - exact (hd_client _ _ _ H).
  - exact Ra.
  - intros j. rewrite R. change (g_watch (put_g y w)) with w. pose proof (hd_asks _ _ _ H j) as J. destruct (member j (resets (w_snap w))) eqn:M; [exact (joined_drop _ _ _ _ _ J)|]. now rewrite (noted_resets _ _ _ _ _ N M) in J.
  - intros j. rewrite Q, way_app, way_one. exact (joined_say _ _ _ _ _ (hd_answers _ _ _ H j)).
  - exact (hd_job _ _ _ H).
  - intros j. rewrite Q, R. destruct (Nat.eqb_spec j i) as [->|]; [|rewrite app_nil_r; exact (hd_answer _ _ _ H j)]. destruct u as [e|]; [right; exact (Sc _ eq_refl)|cbn [of_unit]; rewrite app_nil_r; exact (hd_answer _ _ _ H i)].
Qed.
Lemma gate_reads i u l w : x_up x = (i, u) :: l -> noted Server (g_watch y) (reads_ (w_snap (g_watch y)) i u) = Some w -> Held jobs t (Cut (put_g y w) l (x_down x) (x_shut x) (x_end x) (x_fail x)).
Proof.
  intros D N. destruct (noted_ran _ _ _ _ (hd_gate _ _ _ H) N) as [Ra Se].
  assert (Q : forall j, g_said (put_g y w) j = g_said y j) by (intros j; unfold g_said; change (g_watch (put_g y w)) with w; rewrite Se, project_log, (proj1 (project_reads j _ i u)); apply app_nil_r).
  assert (R : forall j, g_read (put_g y w) j = g_read y j ++ if (j =? i) && negb (match u with Piece _ => member i (resets (w_snap (g_watch y))) | Rst => false end) then of_unit u else []) by (intros j; unfold g_read; change (g_watch (put_g y w)) with w; rewrite Se, project_log, (proj2 (project_reads j _ i u)); reflexivity).
  assert (J' : forall j, joined (c_said y j) (g_read (put_g y w) j) (under_way l j) (member j (resets (w_snap w)))).
  { intros j. rewrite R. pose proof (hd_asks _ _ _ H j) as J. rewrite D, way_cons in J. destruct (member j (resets (w_snap (g_watch y)))) eqn:M.
    + assert (M' : member j (resets (w_snap w)) = true) by (destruct (member j (resets (w_snap w))) eqn:M'; [reflexivity|]; rewrite (noted_resets _ _ _ _ _ N M') in M; discriminate M). rewrite M'.
      destruct (Nat.eqb_spec j i) as [->|]; [|cbn [andb]; rewrite app_nil_r; exact (joined_drop _ _ _ _ _ J)]. destruct u as [e|]; [rewrite M|]; cbn [negb andb of_unit]; rewrite app_nil_r; exact (joined_drop _ _ _ _ _ J).
    + replace ((if (j =? i) && negb (match u with Piece _ => member i (resets (w_snap (g_watch y))) | Rst => false end) then of_unit u else [])) with (if j =? i then of_unit u else []) by (destruct (Nat.eqb_spec j i) as [->|]; [destruct u; [rewrite M|]|]; reflexivity).
      apply joined_read in J. destruct (member j (resets (w_snap w))); [exact (joined_drop _ _ _ _ _ J)|exact J]. }
  assert (K : forall j, RefH2Duo.ended (g_read y j) = true -> g_read (put_g y w) j = g_read y j).
  { intros j E. destruct (read_full _ _ _ _ H E) as (_ & _ & _ & _ & S). destruct (J' j) as [_ (z & Z)]. rewrite S, R, <- app_assoc in Z. rewrite R. rewrite <- (app_nil_r (g_read y j)) in Z at 1. apply app_inv_head in Z. symmetry in Z. apply app_eq_nil in Z as [Z _]. now rewrite Z, app_nil_r. }
  constructor; cbn [x_core x_up x_down].
  - apply reach_g; [exact (hd_reach _ _ _ H)| |].
    + intros j v W. pose proof (K _ (whole_ended _ _ _ W)) as E. unfold whole in *. change (asked (y_g (put_g y w)) j) with (g_read (put_g y w) j). rewrite E. exact W.
    + unfold no_zero, whole. change (asked (y_g (put_g y w)) 0) with (g_read (put_g y w) 0). destruct (J' 0) as [_ (z & Z)]. destruct (hd_job _ _ _ H 0) as [E|(j & I & _)]; [|apply RefH2Safe.numbered_in in I as (_ & I & _); lia].
      rewrite E in Z. symmetry in Z. apply app_eq_nil in Z as [Z _]. now rewrite Z.
  - exact (hd_client _ _ _ H).
  - exact Ra.
  - exact J'.
  - intros j. rewrite Q. exact (hd_answers _ _ _ H j).
  - exact (hd_job _ _ _ H).
  - intros j. rewrite Q. destruct (hd_answer _ _ _ H j) as [E|(fs & b & A & E & S)]; [now left|right]. exists fs, b. split; [exact A|]. split; [now rewrite (K _ E)|exact S].
Qed.
End Moves.

Lemma begin_held jobs x : begin jobs = Some x -> Held jobs [] x.
Proof.
  unfold begin. destruct (start jobs) as [y|] eqn:S; [|discriminate]. intros [= <-]. pose proof (Re_start _ _ S) as X. unfold start in S. destruct (mux_client jobs) as [c|] eqn:M; [|discriminate]. destruct gate_link as [k|] eqn:G; [|discriminate]. injection S as <-.
  vm_compute in G. injection G as <-. unfold mux_client in M. destruct (_ && _); [|discriminate]. vm_compute in M. injection M as <-.
  constructor; [exact X|constructor|reflexivity|..]; try (intros i; now left); intros i; (split; [reflexivity|now exists []]).
Qed.
Lemma failed_more (l z : list (nat * answer)) k a : option_map snd (find (fun p => fst p =? k) l) = Some a -> option_map snd (find (fun p => fst p =? k) (l ++ z)) = Some a.
Proof. rewrite find_more. now destruct (find _ l). Qed.
Theorem run_held jobs t u x : Run jobs t u x -> Held jobs t x.
Proof.
  induction 1 as [x B|t u x a x' es ns _ H A]; [exact (begin_held _ _ B)|]. destruct a as [m|i n|i| |i n|i| | | |i st|i n]; cbn [acts] in A.
  - destruct (allowed x m) eqn:U; [|discriminate]. destruct (step m _) as [[y' es']|] eqn:S; [|discriminate]. injection A as <- <- <-. pose proof (allowed_up _ _ U) as Up. destruct (upward_h2 _ _ _ _ Up S) as [Ec Eg].
    assert (Wc : c_watch y' = c_watch (x_core x)) by (unfold c_watch; now rewrite Ec). assert (Wg : g_watch y' = g_watch (x_core x)) by (unfold g_watch, watch_of; now rewrite Eg).
    assert (W : forall i, whole (y_g y') i = whole (y_g (x_core x)) i) by (intros i; now apply whole_same).
    constructor; cbn [on_core x_core x_up x_down]; unfold c_said, c_read, g_said, g_read; rewrite ?Wc, ?Wg.
    + eapply Re_step; [exact (hd_reach _ _ _ H)|exact S|intros i v; now rewrite W|unfold no_zero; rewrite W; exact (reach_no_zero _ _ _ (hd_reach _ _ _ H))].
    + exact (hd_client _ _ _ H).
    + exact (hd_gate _ _ _ H).
    + exact (hd_asks _ _ _ H).
    + exact (hd_answers _ _ _ H).
    + exact (hd_job _ _ _ H).
    + intros i. destruct (hd_answer _ _ _ H i) as [E|(fs & b & An & R)]; [now left|right; exists fs, b]. split; [exact (answer_kept _ _ _ _ _ _ U S An)|exact R].
  - destruct (job_of jobs i) as [j|] eqn:Jb; [|discriminate]. destruct (job_ok j) eqn:J; [|discriminate]. destruct (next_unit _ _ _ _) as [e|] eqn:Nx; [|discriminate]. unfold c_does in A. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection A as <- <- <-. rewrite app_nil_r.
    apply (client_writes _ _ _ H _ _ _ N). intros e' [= <-]. right. exists j. split; [exact (job_of_in _ _ _ Jb)|]. split; [exact J|]. apply (next_script _ _ _ n); [|exact Nx].
    destruct (hd_job _ _ _ H i) as [E|(j' & I & _ & S)]; [left; exact E|]. now rewrite (RefH2Safe.numbered_one _ _ _ _ _ (job_of_in _ _ _ Jb) I).
  - unfold c_does in A. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection A as <- <- <-. rewrite app_nil_r. apply (client_writes _ _ _ H _ _ _ N). intros e E. discriminate E.
  - destruct (x_down x) as [|[i u'] l] eqn:D; [discriminate|]. unfold c_does in A. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection A as <- <- <-. rewrite app_nil_r. exact (client_reads _ _ _ H _ _ _ _ D N).
  - destruct (whole _ i) as [v|] eqn:W; [|discriminate]. destruct (answer_of x i) as [[fs b]|] eqn:An; [|discriminate]. destruct (next_unit _ _ _ _) as [e|] eqn:Nx; [|discriminate]. unfold g_does in A. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection A as <- <- <-. rewrite app_nil_r.
    apply (gate_writes _ _ _ H _ _ _ N). intros e' [= <-]. exists fs, b. split; [exact An|]. split; [exact (whole_ended _ _ _ W)|]. apply (next_script _ _ _ n); [|exact Nx].
    destruct (hd_answer _ _ _ H i) as [E|(fs' & b' & An' & _ & S)]; [left; exact E|]. rewrite An in An'. now injection An' as <- <-.
  - unfold g_does in A. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection A as <- <- <-. rewrite app_nil_r. apply (gate_writes _ _ _ H _ _ _ N). intros e E. discriminate E.
  - destruct (x_up x) as [|[i u'] l] eqn:D; [discriminate|]. unfold g_does in A. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection A as <- <- <-. rewrite app_nil_r. exact (gate_reads _ _ _ H _ _ _ _ D N).
  - destruct (x_shut x); [discriminate|]. injection A as <- <- <-. rewrite app_nil_r. destruct H; constructor; assumption.
  - destruct (_ && _); [|discriminate]. injection A as <- <- <-. rewrite app_nil_r. destruct H; constructor; assumption.
  - destruct (whole _ i) as [[fs b]|] eqn:W; [|discriminate]. destruct (answer_of x i) eqn:An; [discriminate|]. destruct (_ && _); [|discriminate]. injection A as <- <- <-. rewrite app_nil_r. destruct H as [H1 H2 H3 H4 H5 H6 H7]. constructor; try assumption.
    intros k. destruct (H7 k) as [E|(fs' & b' & An' & R)]; [now left|right; exists fs', b'; split; [|exact R]]. unfold answer_of in *. cbn [x_core]. destruct (slot _ k) as [[? ?]|]; [exact An'|]. exact (failed_more _ _ _ _ An').
  - destruct (answer_of x i); [discriminate|]. destruct (fetched _ n); [|discriminate]. injection A as <- <- <-. now rewrite app_nil_r.
Qed.
Theorem run_reach jobs t u x : Run jobs t u x -> Reach jobs t (x_core x).
Proof. intros R. exact (hd_reach _ _ _ (run_held _ _ _ _ R)). Qed.
(** The client's log is a run of HF's HTTP/2 session, resets and late
    frames included; the gateway's is one of the same rules read from the
    server's side. *)
Theorem client_audit jobs t u x : Run jobs t u x -> HFH2AuditSession.run open_limits HFH2AuditSession.start (w_seen (c_watch (x_core x))) (w_snap (c_watch (x_core x))).
Proof. intros R. exact (hd_client _ _ _ (run_held _ _ _ _ R)). Qed.

(** ** A stream that was reset stays as it is
    Once an end has written or read
    the reset of a stream, nothing is added to what it said and read on
    it, however long the connection goes on: a message cut short stays
    cut short ([cut_stays]). *)
Definition given_up (os : list observation) (i : nat) : bool := existsb (fun o => match o with Control _ j Reset => j =? i | _ => false end) os.
Lemma book_closed who d i op b n j : book_move who d i op b = Some n -> view b j = Closed -> view n j = Closed /\ (i = j -> op = Priority).
Proof.
  intros M V. apply moved_view in M as (v & A & E & O). destruct (Nat.eq_dec i j) as [->|N]; [|rewrite O by congruence; split; [exact V|intros; contradiction]].
  rewrite V in A. rewrite E. destruct op as [f|f| | | |]; cbn [HFH2State.advance] in A; try (destruct d; try destruct (HFH2State.initiator _ _); discriminate A); try discriminate A. injection A as <-. auto.
Qed.
Lemma take_over who s o t j : take who s o = Some t -> view (streams s) j = Closed -> view (streams t) j = Closed /\ forall d, project j (half d [o]) = [].
Proof.
  intros T V.
  assert (B : forall d i op (f : book -> snapshot), option_map f (book_move who d i op (streams s)) = Some t -> (forall n, streams (f n) = n) -> view (streams t) j = Closed /\ (i = j -> op = Priority)).
  { intros d i op f M Hf. destruct (book_move _ _ _ _ _) as [n|] eqn:E; [|discriminate M]. injection M as <-. rewrite Hf. exact (book_closed _ _ _ _ _ _ _ E V). }
  assert (E0 : forall d i op, forall e, project j (half e [Control d i op]) = []) by (intros d i op []; reflexivity).
  destruct o as [d i e|d i op|g|i e a].
  - cbn [take go] in T. destruct (message_op e) as [op|] eqn:M; [|discriminate]. destruct (_ && _); [discriminate|]. destruct (B _ _ _ _ T (fun _ => eq_refl)) as [V' P]. split; [exact V'|].
    assert (N : i <> j) by (intros ->; specialize (P eq_refl); subst op; destruct e as [[]| |]; discriminate M). intros e'. destruct d, e'; cbn; try reflexivity; unfold for_stream; cbn; (destruct (Nat.eqb_spec j i) as [->|]; [now destruct N|reflexivity]).
  - split; [|exact (E0 d i op)]. destruct op; cbn [take go remote] in T; try (destruct d; discriminate T); try (destruct d; exact (proj1 (B _ _ _ _ T (fun _ => eq_refl)))).
  - cbn [take go] in T. destruct (_ && _); [|discriminate T]. injection T as <-. split; [exact V|intros []; reflexivity].
  - split; [|intros []; reflexivity]. cbn [take] in T. destruct e as [[]| |]; try discriminate T; (destruct (_ && _); [|discriminate T]; injection T as <-; exact V).
Qed.
Lemma takes_over who j d : forall os s t, takes_ who s os = Some t -> view (streams s) j = Closed -> view (streams t) j = Closed /\ project j (half d os) = [].
Proof.
  induction os as [|o os IH]; intros s t T V; cbn [takes_] in T; [injection T as <-; split; [exact V|now destruct d]|]. destruct (take who s o) as [v|] eqn:E; [|discriminate]. destruct (take_over _ _ _ _ _ E V) as [V1 P1]. destruct (IH _ _ T V1) as [V2 P2].
  split; [exact V2|]. change (o :: os) with ([o] ++ os). now rewrite project_log, P1, P2.
Qed.
Lemma reset_over who j : forall os s t, takes_ who s os = Some t -> given_up os j = true -> view (streams t) j = Closed.
Proof.
  induction os as [|o os IH]; intros s t T G; [discriminate G|]. cbn [takes_] in T. destruct (take who s o) as [v|] eqn:E; [|discriminate]. cbn [given_up existsb] in G. apply orb_true_iff in G as [G|G]; [|exact (IH _ _ T G)].
  destruct o as [|d i op| |]; try discriminate G. destruct op; try discriminate G. apply Nat.eqb_eq in G as ->. refine (proj1 (takes_over who j Local os v t T _)).
  assert (K : forall f, option_map f (book_move who d j Reset (streams s)) = Some v -> (forall n, streams (f n) = n) -> view (streams v) j = Closed).
  { intros f M Hf. destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate M]. injection M as <-. rewrite Hf. apply moved_view in B as (z & A & Ez & _). rewrite Ez. cbn [HFH2State.advance] in A. destruct (view _ _); congruence. }
  destruct d; cbn [take go remote] in E; exact (K _ E (fun _ => eq_refl)).
Qed.

(** [x'] is reached from [x]. *)
Inductive After (jobs : list job) (x : cut) : cut -> Prop :=
| Af_here : After jobs x x
| Af_act a x' x'' es ns : After jobs x x' -> acts jobs a x' = Some (x'', es, ns) -> After jobs x x''.
Definition logs_on (y y' : core) := exists os os', w_seen (c_watch y') = w_seen (c_watch y) ++ os /\ takes_ Client (w_snap (c_watch y)) os = Some (w_snap (c_watch y')) /\
  w_seen (g_watch y') = w_seen (g_watch y) ++ os' /\ takes_ Server (w_snap (g_watch y)) os' = Some (w_snap (g_watch y')).
Lemma noted_on who w os w' : noted who w os = Some w' -> w_seen w' = w_seen w ++ os /\ takes_ who (w_snap w) os = Some (w_snap w').
Proof. unfold noted. destruct (takes_ _ _ _); [|discriminate]. intros [= <-]. auto. Qed.
Lemma act_logs jobs a x x' es ns : acts jobs a x = Some (x', es, ns) -> logs_on (x_core x) (x_core x').
Proof.
  intros A. assert (Z : logs_on (x_core x) (x_core x)) by (exists [], []; rewrite !app_nil_r; auto).
  assert (Cd : forall os up down, c_does x os up down = Some (x', es, ns) -> logs_on (x_core x) (x_core x')) by (intros os up down D; unfold c_does in D; destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]; injection D as <- _ _; apply noted_on in N as [N1 N2]; exists os, []; rewrite app_nil_r; auto).
  assert (Gd : forall os up down, g_does x os up down = Some (x', es, ns) -> logs_on (x_core x) (x_core x')) by (intros os up down D; unfold g_does in D; destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]; injection D as <- _ _; apply noted_on in N as [N1 N2]; exists [], os; rewrite app_nil_r; auto).
  destruct a as [m|i n|i| |i n|i| | | |i st|i n]; cbn [acts] in A.
  - destruct (allowed x m) eqn:U; [|discriminate]. destruct (step m _) as [[y' es']|] eqn:S; [|discriminate]. injection A as <- _ _. destruct (upward_h2 _ _ _ _ (allowed_up _ _ U) S) as [Ec Eg]. cbn [on_core x_core].
    exists [], []. unfold c_watch, g_watch, watch_of. rewrite Ec, Eg, !app_nil_r. auto.
  - destruct (job_of _ _); [|discriminate]. destruct (job_ok _); [|discriminate]. destruct (next_unit _ _ _ _); [|discriminate]. exact (Cd _ _ _ A).
  - exact (Cd _ _ _ A).
  - destruct (x_down x) as [|[i u] l]; [discriminate|]. exact (Cd _ _ _ A).
  - destruct (whole _ _); [|discriminate]. destruct (answer_of _ _) as [[? ?]|]; [|discriminate]. destruct (next_unit _ _ _ _); [|discriminate]. exact (Gd _ _ _ A).
  - exact (Gd _ _ _ A).
  - destruct (x_up x) as [|[i u] l]; [discriminate|]. exact (Gd _ _ _ A).
  - destruct (x_shut x); [discriminate|]. now injection A as <- _ _.
  - destruct (_ && _); [|discriminate]. now injection A as <- _ _.
  - destruct (whole _ _) as [[? ?]|]; [|discriminate]. destruct (answer_of _ _); [discriminate|]. destruct (_ && _); [|discriminate]. now injection A as <- _ _.
  - destruct (answer_of _ _); [discriminate|]. destruct (fetched _ _); [|discriminate]. now injection A as <- _ _.
Qed.
Lemma after_logs jobs x x' : After jobs x x' -> logs_on (x_core x) (x_core x').
Proof.
  induction 1 as [|a x' x'' es ns _ (o1 & o2 & A1 & A2 & A3 & A4) A]; [exists [], []; rewrite !app_nil_r; auto|]. destruct (act_logs _ _ _ _ _ _ A) as (p1 & p2 & B1 & B2 & B3 & B4).
  exists (o1 ++ p1), (o2 ++ p2). rewrite B1, B3, A1, A3, <- !app_assoc, !takes_app, A2, A4. auto.
Qed.
Lemma client_ran jobs t u x : Run jobs t u x -> ran Client (c_watch (x_core x)).
Proof.
  induction 1 as [x B|t u x a x' es ns _ IH A].
  - unfold begin, start in B. destruct (mux_client jobs) as [c|] eqn:M; [|discriminate]. destruct gate_link; [|discriminate]. injection B as <-. unfold mux_client in M. destruct (_ && _); [|discriminate]. vm_compute in M. injection M as <-. reflexivity.
  - destruct (act_logs _ _ _ _ _ _ A) as (o1 & _ & A1 & A2 & _). unfold ran in *. now rewrite A1, takes_app, IH.
Qed.
Theorem cut_stays jobs t u x x' i d : Run jobs t u x -> After jobs x x' ->
  (given_up (w_seen (c_watch (x_core x))) i = true -> project i (half d (w_seen (c_watch (x_core x')))) = project i (half d (w_seen (c_watch (x_core x))))) /\
  (given_up (w_seen (g_watch (x_core x))) i = true -> project i (half d (w_seen (g_watch (x_core x')))) = project i (half d (w_seen (g_watch (x_core x))))).
Proof.
  intros R A. destruct (after_logs _ _ _ A) as (o1 & o2 & A1 & A2 & A3 & A4). pose proof (client_ran _ _ _ _ R) as Rc. pose proof (hd_gate _ _ _ (run_held _ _ _ _ R)) as Rg. unfold ran in *.
  split; intros G; [rewrite A1|rewrite A3]; rewrite project_log; [rewrite (proj2 (takes_over _ i d _ _ _ A2 (reset_over _ _ _ _ _ Rc G)))|rewrite (proj2 (takes_over _ i d _ _ _ A4 (reset_over _ _ _ _ _ Rg G)))]; apply app_nil_r.
Qed.
