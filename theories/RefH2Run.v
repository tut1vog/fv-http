(** An HTTP/2 endpoint as a controller. It orders the socket operations
    and decides everything else.

    There is one state, the watch of [RefH2Watch]: what HF makes of the
    frames that went by. Each frame from the peer has to pass [observe],
    and what the program says next is computed from that state alone: the
    acknowledgements that are due, then the next piece of a message for a
    stream that may be written to. So nothing is parsed twice. The program
    reads on only when it has nothing to say, and it says one frame at a
    time; the log of the frames is in the order of the connection.

    [Stuck] stands for a frame of its own that [observe] does not take.
    [RefH2Safe.never_stuck] proves that no run gets there. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H2Enc HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Fault RefH2Wire RefH2App RefAim.
From FvHttp Require HFH2Envelope HFH2StateErrors HFH2ControlSync HFH2DebtHistory HFH2StateFlow HFHpack HFTranslateTarget SenderRules H1Ser RefH2.
Import ListNotations String.StringSyntax.

(** ** Frames on the wire *)
Fixpoint say_frames fuel who app (x : bytes) w : option watch :=
  match x, fuel with
  | [], _ => Some w
  | _, 0 => None
  | _, S n =>
      match HFH2Envelope.extract 16384 x with
      | HFH2Envelope.Packet h pl rest => if tidy x then match observe who app Local h pl w with Some v => say_frames n who app rest v | None => None end else None
      | _ => None end
  end.

Inductive carried : bytes -> list (HFH2Envelope.header * bytes) -> bytes -> Prop :=
| Ca_none x : carried x [] x
| Ca_next x h pl rest ps y : HFH2Envelope.extract 16384 x = HFH2Envelope.Packet h pl rest -> carried rest ps y -> carried x ((h,pl) :: ps) y.
Definition side d (l : list packet) := flat_map (fun p => let '(e,h,pl) := p in
  match d,e with Local,Local | Remote,Remote => [(h,pl)] | _,_ => [] end) l.
Lemma side_app d a b : side d (a ++ b) = side d a ++ side d b.
Proof. apply flat_map_app. Qed.

Lemma extract_more x y h pl rest : HFH2Envelope.extract 16384 x = HFH2Envelope.Packet h pl rest -> HFH2Envelope.extract 16384 (x ++ y) = HFH2Envelope.Packet h pl (rest ++ y).
Proof.
  destruct x as [|a [|b [|c [|t [|f [|i [|j [|k [|l x]]]]]]]]]; try discriminate. cbn [app HFH2Envelope.extract].
  destruct (HFH2Envelope.check _ _); [discriminate|]. cbv zeta. rewrite length_app. set (n := Z.to_nat _).
  destruct (Nat.ltb (length x) n) eqn:L; [discriminate|]. apply Nat.ltb_ge in L.
  assert (L' : Nat.ltb (length x + length y) n = false) by (apply Nat.ltb_ge; lia). rewrite L'. intros [= <- <- <-].
  rewrite firstn_app, skipn_app. replace (n - length x) with 0 by lia. cbn [firstn skipn]. now rewrite app_nil_r.
Qed.
Lemma carried_more x ps r y : carried x ps r -> carried (x ++ y) ps (r ++ y).
Proof. induction 1; [constructor|]. eapply Ca_next; [apply extract_more; eassumption|assumption]. Qed.
Lemma carried_app x ps r qs s : carried x ps r -> carried r qs s -> carried x (ps ++ qs) s.
Proof. induction 1; intros C; [exact C|]. econstructor; eauto. Qed.

Lemma said_frames who app fuel : forall x w v, say_frames fuel who app x w = Some v -> forall l, Kept who app l w ->
  exists ps, carried x ps [] /\ Kept who app (l ++ map (fun p => (Local,fst p,snd p)) ps) v.
Proof.
  induction fuel as [|n IH]; intros x w v H l K; destruct x as [|b x]; cbn [say_frames] in H; try discriminate.
  1,2: injection H as <-; exists []; split; [constructor|cbn; now rewrite app_nil_r].
  destruct (HFH2Envelope.extract _ _) as [| |h pl rest] eqn:X; try discriminate. destruct (tidy _); [|discriminate].
  destruct (observe _ _ _ _ _ _) as [u|] eqn:O; [|discriminate]. apply observed in O.
  destruct (IH _ _ _ H _ (K_step _ _ _ _ _ _ _ _ K O)) as (ps & C & K').
  exists ((h,pl) :: ps). split; [econstructor; eauto|]. rewrite <- app_assoc in K'. exact K'.
Qed.

(** ** One connection *)
Record link := Link {
  k_watch : watch;
  k_heard : bytes;   (* everything received *)
  k_magic : bool;    (* the client's fixed preface is still expected *)
  k_rest : bytes;    (* received, not yet a whole frame *)
  k_said : bytes;    (* everything released for writing *)
  k_left : bytes     (* released, not yet written *)
}.
Definition say who app (y : bytes) k : option link :=
  match say_frames (length y) who app y (k_watch k) with
  | Some w => Some (Link w (k_heard k) (k_magic k) (k_rest k) (k_said k ++ y) (k_left k ++ y))
  | None => None end.

(** ** Why a connection is given up *)
(** The first check of the audit that a frame of the peer does not pass.
    That alone is not a fault of the peer; see [RefH2Fault]. *)
Inductive cause :=
| Block     (* not a frame of its kind, out of place in a field block, or not decodable *)
| Settings  (* SETTINGS, the acknowledgement of them, or what comes before the first *)
| Unhandled (* a promise, or a GOAWAY that cannot be read *)
| Credit    (* flow control *)
| State     (* the stream does not allow it *)
| Meaning.  (* the message that it completes is not one *)
Inductive reason :=
| NotHttp2 | BadFrame (f : HFH2StateErrors.fault) | Refused (c : cause) (e : HFH2StateErrors.code) (v : verdict) | Stuck.
Definition stopped who (h : HFH2Envelope.header) (pl : bytes) (w : watch) : cause * HFH2StateErrors.code :=
  match HFH2Envelope.to_block true h pl with
  | inl f => pair Block (snd f)
  | inr f =>
      match HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f with
      | HFH2Frames.Advanced ctx' _ item =>
          match settle who Remote h pl (w_ctl w) ctx' (w_out w) (w_due w) with
          | None => pair Settings
              (match parameters pl with
               | Some ps => match apply_all (other who) (HFH2ControlSync.effective (w_ctl w)) ps with
                            | ConnectionFailure HFH2Control.FlowControl => HFH2StateErrors.FlowError | _ => HFH2StateErrors.ProtocolError end
               | None => HFH2StateErrors.ProtocolError end)
          | Some _ =>
          match seen_as who Remote h pl item (streams_of w) with
          | None => pair Unhandled HFH2StateErrors.ProtocolError
          | Some os =>
          match HFH2DebtHistory.run (w_flow w) (opens h (streams_of w) ++ [HFH2DebtHistory.Frame (way Remote) h pl]) with
          | HFH2DebtHistory.Fine u =>
              if keeps Remote h (w_flow w) u then
              match goes who (w_snap w) os with
              | Some s => pair Meaning HFH2StateErrors.ProtocolError
              | None => pair State (match view (streams_of w) (Z.to_nat (HFH2Envelope.sid h)) with
                                       | HalfRemote | HFH2Push.Closed => HFH2StateErrors.StreamClosed | _ => HFH2StateErrors.ProtocolError end) end
              else pair Credit (if (credit_of pl =? 0)%Z then HFH2StateErrors.ProtocolError else HFH2StateErrors.FlowError)
          | _ => pair Credit (if (HFH2Envelope.kind h =? 8)%Z && (credit_of pl =? 0)%Z then HFH2StateErrors.ProtocolError else HFH2StateErrors.FlowError) end end end
      | HFH2Frames.ConnectionError HFH2Frames.CompressionError => pair Block (HFH2StateErrors.OtherCode 9)
      | HFH2Frames.ConnectionError _ => pair Block HFH2StateErrors.ProtocolError end
  end.
(** The code in the GOAWAY says INTERNAL_ERROR unless the peer is known to
    have broken a rule. RFC 9113 §7 has no code for a doubt, and HF's
    [covers] lets it stand for any error. *)
Definition refusal who h pl w : reason :=
  let v := verdict_of who h pl w in
  Refused (fst (stopped who h pl w)) (match v with Violation => snd (stopped who h pl w) | _ => HFH2StateErrors.InternalError end) v.
(** What is said of a reason: a fault of the peer is claimed only where
    HF shows one ([RefH2Abort.blame_shown]). *)
Definition blame r := match r with NotHttp2 | BadFrame _ => Violation | Refused _ _ v => v | Stuck => AuditOnly end.
(** RFC 9113 §7. *)
Definition code_number (c : HFH2StateErrors.code) : Z :=
  match c with
  | HFH2StateErrors.NoError => 0 | HFH2StateErrors.ProtocolError => 1 | HFH2StateErrors.InternalError => 2 | HFH2StateErrors.FlowError => 3
  | HFH2StateErrors.StreamClosed => 5 | HFH2StateErrors.FrameSizeError => 6 | HFH2StateErrors.Refused => 7
  | HFH2StateErrors.OtherCode n => Z.of_nat n mod 256 end.
Definition reason_number r :=
  match r with BadFrame f => code_number (snd f) | Refused _ c _ => code_number c | Stuck => 2%Z | NotHttp2 => 1%Z end.
Definition reason_code r := Z.to_nat (reason_number r).

(** ** What to say next *)
Definition out := (Z * Z * Z * bytes)%type.
Definition octets_of (f : out) := let '(ty,fl,i,pl) := f in frame_octets ty fl i pl.
Definition due_frame (x : debt) : out :=
  match x with
  | AckSettings _ => (4,1,0,[])%Z
  | Pong p => (6,1,0,p)%Z
  | Refill i n => (8,0,Z.of_nat i,put32 n)%Z end.
Definition heading (c : HFHpack.context) (fin : bool) (i : nat) (fs : list field) : out :=
  (1, if fin then 5 else 4, Z.of_nat i, put_fields c fs)%Z.
(** As much of the content as the windows, the frame size and the debt of
    the stream allow. *)
Definition room (w : watch) i :=
  Z.to_nat (Z.min 16384 (Z.min (HFH2StateFlow.total (HFH2DebtHistory.window (w_flow w))) (HFH2StateFlow.credit (HFH2DebtHistory.window (w_flow w)) i))).
Definition chunk (w : watch) i (rest : bytes) : option out :=
  let n := room w i in
  if HFH2DebtHistory.mark (w_flow w) i || (n =? 0) then None
  else Some (0, if (length rest <=? n)%nat then 1 else 0, Z.of_nat i, firstn n rest)%Z.

Definition answer_piece (w : watch) i : option out :=
  let rq := request_of Server i (w_seen w) in let rp := reply_of Server i (w_seen w) in
  let r := decide (head_fields rq) (body rq) in
  match skim rp with
  | [] => Some (heading (w_out w) (is_nil (rsp_body r)) i (section_of r))
  | _ => chunk w i (skipn (length (body rp)) (rsp_body r)) end.
(** A request is answered when it is whole, a CONNECT on its head. *)
Definition server_piece (w : watch) i : option out :=
  let rq := request_of Server i (w_seen w) in
  match view (streams_of w) i with
  | Open => if is_connect (head_fields rq) then answer_piece w i
            else if awaits (head_fields rq) && is_nil_list (reply_of Server i (w_seen w)) then Some (heading (w_out w) false i go_ahead) else None
  | HalfRemote => answer_piece w i
  | _ => None end.

Definition http_s := H2Enc.http_s.
Definition job := RefH2.h2_job.
Definition ask_fields (j : job) : list field :=
  let '(m,a,p,b) := j in
  [(B ":method",m);(B ":scheme",http_s);(B ":authority",a);(B ":path",p)] ++
  if negb (is_nil b) || SenderRules.anticipates_content m then [(s_content_length,H1Ser.dec (length b))] else [].
(** A GOAWAY from the server leaves this stream out. *)
Definition disowned (w : watch) i := negb (Z.of_nat i <=? limit_of (received (w_snap w)))%Z.
(** The first request waits for the SETTINGS of the server.  RFC 9113 §3.4
    lets it go earlier, but then a low limit is found out only by refusals. *)
Definition may_open (w : watch) :=
  match received (w_snap w) with Some _ => false | None =>
    HFH2ControlSync.received (w_ctl w) && match concurrent (peer (HFH2ControlSync.effective (w_ctl w))) with
    | None => true | Some n => (Z.of_nat (count_for Client (streams_of w)) <? n)%Z end end.
Definition client_piece (w : watch) (ij : nat * job) : option out :=
  let '(i,(m,a,p,b)) := ij in
  match view (streams_of w) i with
  | Idle => if may_open w then Some (heading (w_out w) (is_nil b) i (ask_fields (m,a,p,b))) else None
  | Open | HalfRemote => if disowned w i then None else chunk w i (skipn (length (body (request_of Client i (w_seen w)))) b)
  | _ => None end.
Fixpoint first_of {A} (f : A -> option out) (l : list A) :=
  match l with [] => None | x :: l => match f x with Some y => Some y | None => first_of f l end end.
Definition next_out who (jobs : list job) (w : watch) : option out :=
  match w_due w with
  | x :: _ => Some (due_frame x)
  | [] => match who with
          | Server => first_of (server_piece w) (rev (seen (streams_of w)))
          | Client => first_of (client_piece w) (RefH2.numbered 1 jobs) end end.

(** ** What came of the requests *)
Inductive result :=
| Answered (st : nat) (c : bytes) | WasReset | Unprocessed | Lost.
Definition over_with w i := shut (streams_of w) i || disowned w i || (idle (streams_of w) i && match received (w_snap w) with Some _ => true | None => false end).
Definition result_of (w : watch) (ij : nat * job) : nat * result :=
  let i := fst ij in
  (i, let rp := answer_of Client i (w_seen w) in
      if sound Client i (w_seen w) then
        Answered (match only (field_values (B ":status") (head_fields rp)) with Some c => decimal_value c | None => 0 end) (body rp)
      else if shut (streams_of w) i then WasReset
      else if disowned w i || idle (streams_of w) i then Unprocessed else Lost).
Definition through who (jobs : list job) w :=
  match who with Server => false | Client => forallb (fun ij => over_with w (fst ij)) (RefH2.numbered 1 jobs) end.

(** ** The controller *)
Inductive order := H2Write (w : bytes) | H2Read | H2Report (rs : list (nat * result)) | H2Finished | H2Broken (r : reason).
Inductive outcome := H2Wrote (n : nat) | H2Came (y : bytes) | H2Gone.
Inductive phase := Live | Done | Failed (r : reason).
Record mux := Mux { m_who : endpoint; m_jobs : list job; m_link : link; m_show : list (nat * result); m_phase : phase }.

Definition judge who : service := match who with Client => fun _ _ _ _ => true | Server => origin end.

(** One step on what has come. *)
Inductive heard := Waiting | Stop (r : reason) | Took (k : link).
Definition hear who app k : heard :=
  if k_magic k then
    match expect false magic (k_rest k) with
    | Wait => Waiting
    | HFH2Control.Failed _ => Stop NotHttp2
    | Read _ z => Took (Link (k_watch k) (k_heard k) false z (k_said k) (k_left k)) end
  else
    match HFH2Envelope.extract 16384 (k_rest k) with
    | HFH2Envelope.Incomplete => Waiting
    | HFH2Envelope.Error f => Stop (BadFrame f)
    | HFH2Envelope.Packet h pl rest =>
        match observe who app Remote h pl (k_watch k) with
        | Some v => Took (Link v (k_heard k) false rest (k_said k) (k_left k))
        | None => Stop (refusal who h pl (k_watch k)) end
    end.
(** The last word: a GOAWAY that names the highest stream of the peer that
    was seen (RFC 9113 §6.8). A peer that speaks no HTTP/2 gets none. *)
Definition last_seen who b := Z.of_nat (list_max (filter (fun j => negb (same_end (owner j) who)) (seen b))).
Definition farewell who (n : Z) (w : watch) : out := (7, 0, 0, put32 (last_seen who (streams_of w)) ++ put32 n)%Z.
Definition leave who n k := match say who (judge who) (octets_of (farewell who n (k_watch k))) k with Some k' => k' | None => k end.
Definition give_up who r k := match r with NotHttp2 => k | _ => leave who (reason_number r) k end.
Fixpoint pump fuel who jobs k : link * phase :=
  match next_out who jobs (k_watch k) with
  | Some f => match say who (judge who) (octets_of f) k with
              | Some k' => (k',Live) | None => (give_up who Stuck k,Failed Stuck) end
  | None =>
      if through who jobs (k_watch k) then (leave who 0 k,Done)
      else match hear who (judge who) k, fuel with
      | Waiting, _ => (k,Live)
      | Stop r, _ => (give_up who r k,Failed r)
      | Took k', S n => pump n who jobs k'
      | Took _, 0 => (give_up who Stuck k,Failed Stuck) end
  end.
Definition fuel_for k := (if k_magic k then 1 else 0) + S (length (k_rest k)).
Definition results who jobs w := match who with Client => map (result_of w) (RefH2.numbered 1 jobs) | Server => [] end.
Definition go_forward m k : mux :=
  let (k',ph) := pump (fuel_for k) (m_who m) (m_jobs m) k in
  Mux (m_who m) (m_jobs m) k' (match ph with Live => [] | _ => results (m_who m) (m_jobs m) (k_watch k') end) ph.
Definition written n k := Link (k_watch k) (k_heard k) (k_magic k) (k_rest k) (k_said k) (skipn n (k_left k)).
Definition came_in y k := Link (k_watch k) (k_heard k ++ y) (k_magic k) (k_rest k ++ y) (k_said k) (k_left k).
Definition mux_did m (o : outcome) : mux :=
  match o, m_phase m, k_left (m_link m) with
  | H2Wrote n, ph, _ =>
      let k := written n (m_link m) in
      match ph, k_left k with
      | Live, [] => go_forward m k
      | _, _ => Mux (m_who m) (m_jobs m) k (m_show m) ph end
  | H2Came y, Live, [] => go_forward m (came_in y (m_link m))
  | H2Gone, Live, [] => Mux (m_who m) (m_jobs m) (m_link m) (results (m_who m) (m_jobs m) (k_watch (m_link m))) Done
  | _, _, _ => m end.
Definition mux_next m : order :=
  match k_left (m_link m), m_phase m with
  | (_ :: _) as w, _ => H2Write w
  | [], Live => H2Read
  | [], ph => match m_show m, ph with
              | (_ :: _) as rs, _ => H2Report rs | [], Failed r => H2Broken r | [], _ => H2Finished end
  end.
(** The report is shown once, however the connection ends: what was
    answered before a failure is not lost with it. *)
Definition mux_shown m := Mux (m_who m) (m_jobs m) (m_link m) [] (m_phase m).

Definition blank_link who (magic : bool) := Link watch0 [] magic [] (prefix who) (prefix who).
(** The client switches off server push; all else stays at the defaults. *)
Definition settings_frame who : out :=
  match who with Client => (4,0,0,[x00;x02;x00;x00;x00;x00])%Z | Server => (4,0,0,[])%Z end.
Definition mux_open who jobs : option mux :=
  option_map (fun k => Mux who jobs k [] Live) (say who (judge who) (octets_of (settings_frame who)) (blank_link who (match who with Server => true | Client => false end))).
Definition mux_server : option mux := mux_open Server [].
(** The jobs that can be sent: an http URI for its method, no longer than
    the encoder takes, and content only where the method has a use for it. *)
Definition job_ok (j : job) :=
  let '(m,a,p,b) := j in let fs := ask_fields j in
  aimed m http_s a p fs && section_ok (Request m) fs && negb (bytes_eqb m s_CONNECT) && forallb brief fs &&
  (is_nil b || SenderRules.anticipates_content m).
Definition mux_client jobs : option mux :=
  if forallb job_ok jobs && (Z.of_nat (length jobs) <? 1073741824)%Z then mux_open Client jobs else None.

(** ** Runs *)
Inductive act := Out (w : bytes) | Inn (y : bytes) | End | Show (rs : list (nat * result)).
Inductive runs m0 : list act -> mux -> Prop :=
| R_open : runs m0 [] m0
| R_write t m w n : runs m0 t m -> mux_next m = H2Write w -> n <= length w -> runs m0 (t ++ [Out (firstn n w)]) (mux_did m (H2Wrote n))
| R_read t m y : runs m0 t m -> mux_next m = H2Read -> runs m0 (t ++ [Inn y]) (mux_did m (H2Came y))
| R_gone t m : runs m0 t m -> mux_next m = H2Read -> runs m0 (t ++ [End]) (mux_did m H2Gone)
| R_show t m rs : runs m0 t m -> mux_next m = H2Report rs -> runs m0 (t ++ [Show rs]) (mux_shown m).
Definition opened m := mux_server = Some m \/ exists jobs, mux_client jobs = Some m.
Definition wrote (t : list act) := flat_map (fun a => match a with Out w => w | _ => [] end) t.
Definition came (t : list act) := flat_map (fun a => match a with Inn y => y | _ => [] end) t.

(** The octets of both directions are the frames of one kept log. *)
Record linked who app k : Prop := {
  li_log : exists l, Kept who app l (k_watch k) /\
    (exists x, k_said k = prefix who ++ x /\ carried x (side Local l) []) /\
    (if k_magic k then who = Server /\ k_rest k = k_heard k /\ side Remote l = []
     else exists x, k_heard k = prefix (other who) ++ x /\ carried x (side Remote l) (k_rest k)) }.

Lemma side_same d ps : side d (map (fun p => (d,fst p,snd p)) ps) = ps.
Proof. induction ps as [|[h pl] ps IH]; [reflexivity|]. unfold side in *. cbn [map flat_map fst snd]. rewrite IH. now destruct d. Qed.
Lemma side_other d e ps : d <> e -> side d (map (fun p => (e,fst p,snd p)) ps) = [].
Proof. intros N. induction ps as [|[h pl] ps IH]; [reflexivity|]. unfold side in *. cbn [map flat_map fst snd]. rewrite IH. now destruct d, e. Qed.

Theorem say_linked who app y k k' : linked who app k -> say who app y k = Some k' ->
  linked who app k' /\ k_heard k' = k_heard k /\ k_said k' = k_said k ++ y /\ k_left k' = k_left k ++ y.
Proof.
  intros [(l & K & (x & X & C) & H)] E. unfold say in E.
  destruct (say_frames _ _ _ _ _) as [w|] eqn:Q; [|discriminate]. injection E as <-. split; [|auto].
  destruct (said_frames _ _ _ _ _ _ Q _ K) as (qs & C' & K'). constructor. eexists. split; [exact K'|].
  cbn [k_said k_magic k_heard k_rest]. rewrite !side_app, side_same, side_other by discriminate. rewrite app_nil_r.
  split; [|exact H]. exists (x ++ y). split; [now rewrite X, app_assoc|].
  eapply carried_app; [|exact C']. exact (carried_more _ _ _ y C).
Qed.


(** ** What every run keeps *)
Lemma say_fields who app y k k' : say who app y k = Some k' -> k_heard k' = k_heard k /\ k_said k' = k_said k ++ y /\ k_left k' = k_left k ++ y /\ k_magic k' = k_magic k /\ k_rest k' = k_rest k.
Proof. unfold say. destruct (say_frames _ _ _ _ _); [|discriminate]. intros [= <-]. auto. Qed.
Theorem hear_linked who app k k' : linked who app k -> hear who app k = Took k' ->
  linked who app k' /\ k_heard k' = k_heard k /\ k_said k' = k_said k /\ k_left k' = k_left k.
Proof.
  intros [(l & K & S & H)] E. unfold hear in E. destruct (k_magic k) eqn:M.
  - destruct H as (W & R & N). destruct (expect _ _ _) as [|e|[] z] eqn:P; try discriminate. injection E as <-. split; [|auto].
    constructor. exists l. cbn. split; [exact K|]. split; [exact S|]. exists z. rewrite N, <- R. subst who. split; [now apply expect_exact in P|constructor].
  - destruct H as (x & X & C). destruct (HFH2Envelope.extract _ _) as [| |h pl rest] eqn:Q; try discriminate.
    destruct (observe _ _ _ _ _ _) as [v|] eqn:O; [|discriminate]. injection E as <-. split; [|auto]. apply observed in O.
    constructor. exists (l ++ [(Remote,h,pl)]). cbn [k_watch k_said k_magic k_heard k_rest]. split; [econstructor; eauto|].
    rewrite !side_app. cbn [side flat_map Datatypes.app]. rewrite app_nil_r. split; [exact S|]. exists x. split; [exact X|].
    eapply carried_app; [exact C|]. econstructor; [exact Q|constructor].
Qed.
Lemma leave_linked who n k : linked who (judge who) k -> linked who (judge who) (leave who n k) /\ k_heard (leave who n k) = k_heard k /\
  exists u, k_said (leave who n k) = k_said k ++ u /\ k_left (leave who n k) = k_left k ++ u.
Proof.
  intros L. unfold leave. destruct (say _ _ _ _) as [k'|] eqn:S.
  - destruct (say_linked _ _ _ _ _ L S) as (A & B & C & D). eauto 6.
  - split; [exact L|]. split; [reflexivity|]. exists []. now rewrite !app_nil_r.
Qed.
Lemma give_linked who r k : linked who (judge who) k -> linked who (judge who) (give_up who r k) /\ k_heard (give_up who r k) = k_heard k /\
  exists u, k_said (give_up who r k) = k_said k ++ u /\ k_left (give_up who r k) = k_left k ++ u.
Proof.
  intros L. destruct r; cbn [give_up]; try (now apply leave_linked).
  split; [exact L|]. split; [reflexivity|]. exists []. now rewrite !app_nil_r.
Qed.
Theorem pump_linked fuel who jobs : forall k k' ph, linked who (judge who) k -> pump fuel who jobs k = (k',ph) ->
  linked who (judge who) k' /\ k_heard k' = k_heard k /\ exists u, k_said k' = k_said k ++ u /\ k_left k' = k_left k ++ u.
Proof.
  induction fuel as [|n IH]; intros k k' ph L E; cbn [pump] in E.
  all: destruct (next_out _ _ _) as [f|];
    [destruct (say _ _ _ _) as [k2|] eqn:S; injection E as <- _; [destruct (say_linked _ _ _ _ _ L S) as (A & B & C & D); eauto 6|now apply (give_linked who Stuck)]|].
  all: destruct (through _ _ _); [injection E as <- _; now apply leave_linked|].
  all: destruct (hear _ _ _) as [|r|k2] eqn:H;
    [injection E as <- _; split; [exact L|]; split; [reflexivity|]; exists []; now rewrite !app_nil_r|injection E as <- _; now apply give_linked|].
  - injection E as <- _. now apply (give_linked who Stuck).
  - destruct (hear_linked _ _ _ _ L H) as (A & B & C & D). apply IH in E as (A' & B' & u & C' & D'); [|exact A].
    split; [exact A'|]. split; [congruence|]. exists u. now rewrite C', D', C, D.
Qed.

Record held t m : Prop := {
  he_link : linked (m_who m) (judge (m_who m)) (m_link m);
  he_out : wrote t ++ k_left (m_link m) = k_said (m_link m);
  he_in : came t = k_heard (m_link m) }.
Lemma blank_linked who app : linked who app (blank_link who (match who with Server => true | Client => false end)).
Proof.
  constructor. exists []. split; [constructor|]. destruct who; cbn.
  - split; exists []; (split; [reflexivity|constructor]).
  - split; [exists []; split; [reflexivity|constructor]|auto].
Qed.
Lemma opened_as m : opened m -> mux_open (m_who m) (m_jobs m) = Some m /\ (m_who m = Client -> forallb job_ok (m_jobs m) = true /\ (Z.of_nat (length (m_jobs m)) < 1073741824)%Z).
Proof.
  assert (R : forall who jobs, mux_open who jobs = Some m -> m_who m = who /\ m_jobs m = jobs).
  { intros who jobs E. unfold mux_open in E. destruct (say _ _ _ _); [|discriminate]. injection E as <-. auto. }
  intros [E|(jobs & E)].
  - destruct (R _ _ E) as [-> ->]. split; [exact E|discriminate].
  - unfold mux_client in E. destruct (_ && _) eqn:G; [|discriminate]. destruct (R _ _ E) as [-> ->]. apply andb_true_iff in G as [G N]. apply Z.ltb_lt in N. auto.
Qed.
Lemma opened_held m : opened m -> held [] m.
Proof.
  intros O. destruct (opened_as _ O) as [E _]. revert E. unfold mux_open. generalize (m_who m) (m_jobs m). intros who jobs E.
  destruct (say _ _ _ _) as [k|] eqn:S; [|discriminate]. injection E as <-.
  destruct (say_linked _ _ _ _ _ (blank_linked _ _) S) as (L & H & A & B). constructor; cbn [m_who m_link]; [exact L| |now rewrite H].
  rewrite A, B. reflexivity.
Qed.
Lemma did_role m o : m_who (mux_did m o) = m_who m /\ m_jobs (mux_did m o) = m_jobs m.
Proof.
  assert (F : forall k, m_who (go_forward m k) = m_who m /\ m_jobs (go_forward m k) = m_jobs m) by (intros k; unfold go_forward; destruct (pump _ _ _ _); auto).
  unfold mux_did. destruct o as [n|y|].
  - cbv zeta. destruct (m_phase m), (k_left (written n (m_link m))); auto.
  - destruct (m_phase m), (k_left (m_link m)); auto.
  - destruct (m_phase m), (k_left (m_link m)); auto.
Qed.
Lemma runs_role m0 t m : runs m0 t m -> m_who m = m_who m0 /\ m_jobs m = m_jobs m0.
Proof. induction 1 as [|t m w n R [A B] N L|t m y R [A B] N|t m R [A B] N|t m rs R [A B] N]; [auto|..]; try (destruct (did_role m (H2Wrote n)) as [-> ->]); try (destruct (did_role m (H2Came y)) as [-> ->]); try (destruct (did_role m H2Gone) as [-> ->]); auto. Qed.
Lemma forward_held t m k : linked (m_who m) (judge (m_who m)) k -> wrote t ++ k_left k = k_said k -> came t = k_heard k -> held t (go_forward m k).
Proof.
  intros L A B. unfold go_forward. destruct (pump _ _ _ _) as [k' ph] eqn:E. destruct (pump_linked _ _ _ _ _ _ L E) as (L' & H & u & C & D).
  constructor; cbn [m_who m_link]; [exact L'| |congruence]. rewrite C, D, app_assoc. now rewrite A.
Qed.
Lemma written_linked who app n k : linked who app k -> linked who app (written n k).
Proof. intros [(l & K & S)]. constructor. exists l. auto. Qed.
Lemma came_linked who app y k : linked who app k -> linked who app (came_in y k).
Proof.
  intros [(l & K & S & H)]. constructor. exists l. split; [exact K|]. split; [exact S|]. cbn [came_in k_magic k_rest k_heard]. destruct (k_magic k).
  - destruct H as (A & B & C). rewrite B. auto.
  - destruct H as (x & X & C). exists (x ++ y). split; [now rewrite X, app_assoc|now apply carried_more].
Qed.

Theorem runs_held m0 t m : opened m0 -> runs m0 t m -> held t m.
Proof.
  intros O. induction 1 as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N]; [now apply opened_held|..].
  all: destruct IH as [K A B].
  - assert (E : k_left (m_link m) = w) by (unfold mux_next in N; destruct (k_left (m_link m)); [destruct (m_phase m); try destruct (m_show m); discriminate|now injection N as <-]).
    assert (A' : wrote (t ++ [Out (firstn n w)]) ++ k_left (written n (m_link m)) = k_said (written n (m_link m))).
    { unfold wrote. rewrite flat_map_app. cbn [flat_map written k_left k_said]. rewrite app_nil_r, <- app_assoc, E, firstn_skipn, <- E. exact A. }
    assert (B' : came (t ++ [Out (firstn n w)]) = k_heard (written n (m_link m))) by (unfold came; rewrite flat_map_app; cbn [flat_map]; rewrite app_nil_r; exact B).
    pose proof (written_linked _ _ n _ K) as K'.
    assert (G : held (t ++ [Out (firstn n w)]) (Mux (m_who m) (m_jobs m) (written n (m_link m)) (m_show m) (m_phase m))) by (constructor; assumption).
    unfold mux_did. destruct (m_phase m); [|exact G|exact G]. destruct (k_left (written n (m_link m))) eqn:Q; [|exact G].
    apply forward_held; [exact K'|rewrite Q; exact A'|exact B'].
  - assert (E : k_left (m_link m) = [] /\ m_phase m = Live) by (unfold mux_next in N; destruct (k_left (m_link m)); [destruct (m_phase m); try destruct (m_show m); try discriminate; auto|discriminate]).
    destruct E as [E P]. unfold mux_did. rewrite P, E. apply forward_held; [now apply came_linked| |]; unfold wrote, came; rewrite flat_map_app; cbn [flat_map came_in k_left k_said k_heard]; rewrite app_nil_r.
    + rewrite E. rewrite E in A. exact A.
    + now rewrite <- B.
  - assert (E : k_left (m_link m) = [] /\ m_phase m = Live) by (unfold mux_next in N; destruct (k_left (m_link m)); [destruct (m_phase m); try destruct (m_show m); try discriminate; auto|discriminate]).
    destruct E as [E P]. unfold mux_did. rewrite P, E. constructor; cbn [m_who m_link]; [exact K| |]; unfold wrote, came; rewrite flat_map_app; cbn [flat_map]; now rewrite app_nil_r.
  - constructor; cbn [mux_shown m_who m_link]; [exact K| |]; unfold wrote, came; rewrite flat_map_app; cbn [flat_map]; rewrite app_nil_r; auto.
Qed.
