(** One HTTP/3 connection as a controller over QUIC.

    The transport names streams and delivers octets in order, and says when
    a stream or the connection ends and how.  What each stream is for, what
    the octets mean, what is answered, and what every ending means is
    decided here.

    The state holds two readings of the request streams ([RefH3Mind.mind]):
    [c_in], what the peer has sent, and [c_out], what this side has sent, as
    a prompt peer reads it.  Both are states of HF's own audit.  Each event
    changes them in steps that keep the audit; an event that has no such
    step ends the connection with its reason ([why3]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Response HFUri H3Stream2 HFH3ControlWire HFH3Control HFH3Message HFH3Frames
  HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say.
From FvHttp Require Server RefH2App HFH3Fields.
Import ListNotations String.StringSyntax.

(** [H3Reset]: the peer ends a stream without the rest of its octets
    (RESET_STREAM). [H3Stopped]: it no longer reads one of ours
    (STOP_SENDING). [H3Leave]: the operator wants the server to take no
    more requests. [H3Ends]: the connection is over. [H3Cancel]: the user
    of the client takes a request back, or the operator of the server
    declines one that has no answer yet. *)
Inductive event3 := H3Begin (protocol : bytes) | H3Came (d : ref3_delivery) | H3Reset (id code : nat) | H3Stopped (id code : nat) | H3Leave | H3Ends | H3Cancel (id : nat).
Inductive outcome3 :=
| Answered3 (status : nat) (b : bytes)
| WasReset3 (code : nat)         (* the server gave up its response *)
| Unprocessed3                   (* a GOAWAY says that it was not looked at *)
| Malformed3                     (* a response that HTTP/3 calls malformed *)
| Lost3                          (* no response: as yet, or, in a report, before the connection ended *)
| Cancelled3.                    (* the user took the request back *)
(** [H3Drop]: this side ends its part of a stream without the rest
    (RESET_STREAM). [H3Quit]: it reads no more of the peer's part
    (STOP_SENDING). [H3Give]: the outcome of every request of the user. *)
Inductive action3 := H3Send (id : nat) (b : bytes) (fin : bool) | H3Drop (id code : nat) | H3Quit (id code : nat) | H3Give (rs : list (nat * outcome3)) | H3Close (code : nat).

(** ** Why a connection is given up *)
Inductive why3 :=
| Breach (id : nat) (b : breach)     (* on a unidirectional stream, or its frames *)
| BadInstruction                     (* no encoder instruction, or one that the table does not allow *)
| LongInstruction                    (* an encoder instruction past the bounds [lim] *)
| BadFeedback                        (* a decoder instruction about something that this side never sent *)
| Flawed (id : nat) (f : flaw3)      (* on a request stream *)
| Choked (id : nat)                  (* the peer stops reading a critical stream *)
| Theirs (id : nat)                  (* a bidirectional stream opened by the server *)
| Misused                            (* what the transport never reports *)
| Stuck.                             (* this side has written what it cannot read: never, see [RefH3Safe] *)
Definition flaw_code f :=
  match f with
  | Torn => wire_code Layout | Misplaced => wire_code UnexpectedFrame | Promised => wire_code Identifier
  | Disordered => wire_code UnexpectedFrame
  | Unreadable _ | Overlong _ | Crowded | Undecodable => error_code DecompressionFailed end.
Definition code3 w :=
  match w with
  | Breach _ b => breach_code b
  | BadInstruction | LongInstruction => error_code EncoderStreamError
  | BadFeedback => error_code DecoderStreamError
  | Flawed _ f => flaw_code f
  | Choked _ => wire_code Critical
  | Theirs _ => wire_code StreamType
  | Misused | Stuck => wire_code Internal end.
Definition finished_code := wire_code Normal.
Definition rejected_code := wire_code HFH3SessionPolicy.Rejected.
Definition cancelled_code := wire_code HFH3SessionPolicy.Cancelled.
Definition malformed_code := wire_code HFH3SessionPolicy.Malformed.
Definition incomplete_code := wire_code HFH3SessionPolicy.Incomplete.

(** ** The state *)
Inductive life := Waiting3 | Running3 | Finished3 | Failed3 (w : why3).
Record conn3 := Conn3 {
  c_server : bool;
  c_name : bytes;                         (* the authority of the connection *)
  c_jobs : list job3;                     (* a client's requests *)
  c_door : door;                          (* the peer's unidirectional streams *)
  c_ins : bytes;                          (* an encoder instruction that has begun *)
  c_ack : bytes;                          (* a decoder instruction that has begun *)
  c_in : mind;                            (* the peer's part of the request streams *)
  c_out : mind;                           (* this side's part *)
  c_gone : list nat;                      (* a server's requests that get no response *)
  c_got : list (nat * outcome3);          (* a client's outcomes *)
  c_cut : option nat;                     (* the number in this side's GOAWAY *)
  c_life : life }.
Definition with_door c dr := Conn3 (c_server c) (c_name c) (c_jobs c) dr (c_ins c) (c_ack c) (c_in c) (c_out c) (c_gone c) (c_got c) (c_cut c) (c_life c).
Definition with_ins c x := Conn3 (c_server c) (c_name c) (c_jobs c) (c_door c) x (c_ack c) (c_in c) (c_out c) (c_gone c) (c_got c) (c_cut c) (c_life c).
Definition with_ack c x := Conn3 (c_server c) (c_name c) (c_jobs c) (c_door c) (c_ins c) x (c_in c) (c_out c) (c_gone c) (c_got c) (c_cut c) (c_life c).
Definition with_in c m := Conn3 (c_server c) (c_name c) (c_jobs c) (c_door c) (c_ins c) (c_ack c) m (c_out c) (c_gone c) (c_got c) (c_cut c) (c_life c).
Definition with_out c m := Conn3 (c_server c) (c_name c) (c_jobs c) (c_door c) (c_ins c) (c_ack c) (c_in c) m (c_gone c) (c_got c) (c_cut c) (c_life c).
Definition with_gone c id := Conn3 (c_server c) (c_name c) (c_jobs c) (c_door c) (c_ins c) (c_ack c) (c_in c) (c_out c) (id :: c_gone c) (c_got c) (c_cut c) (c_life c).
Definition with_got c x := Conn3 (c_server c) (c_name c) (c_jobs c) (c_door c) (c_ins c) (c_ack c) (c_in c) (c_out c) (c_gone c) (c_got c ++ [x]) (c_cut c) (c_life c).
Definition with_cut c n := Conn3 (c_server c) (c_name c) (c_jobs c) (c_door c) (c_ins c) (c_ack c) (c_in c) (c_out c) (c_gone c) (c_got c) (Some n) (c_life c).
Definition with_life c l := Conn3 (c_server c) (c_name c) (c_jobs c) (c_door c) (c_ins c) (c_ack c) (c_in c) (c_out c) (c_gone c) (c_got c) (c_cut c) l.
Inductive result3 := Goes (c : conn3) (a : list action3) | Stops (w : why3).

Definition side3 (server : bool) := if server then AtServer else AtClient.
Definition me c := side3 (c_server c).
Definition peer c := opposite (me c).
Definition my_control server := HFH3Transport.number (side3 server) Uni 0.
Definition my_decoder server := HFH3Transport.number (side3 server) Uni 1.
Definition my_streams server : registry := [(my_decoder server,HFH3Control.Decoder); (my_control server,Control)].
(** SETTINGS_QPACK_MAX_TABLE_CAPACITY and SETTINGS_QPACK_BLOCKED_STREAMS
    (RFC 9204 §5): what the peer's encoder may use. This side's own encoder
    never inserts, so it opens no encoder stream (§4.2). *)
Definition table_room := 4096.
Definition blocked_room := 16.
Definition my_settings : list (nat * nat) := [(1,table_room);(7,blocked_room)].
Definition my_hello : bytes := vint 0 ++ put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) my_settings).
Definition fresh_in := Mind (init_decoder table_room blocked_room) [] [].
(** The peer may have announced any limits. None is relied on. *)
Definition fresh_out := Mind (init_decoder 0 0) [] [].
Definition conn3_open server name jobs := Conn3 server name jobs shut_door [] [] fresh_in fresh_out [] [] None Waiting3.
Definition conn3_server name := conn3_open true name [].
Definition conn3_client name jobs := if forallb (job3_ok name) jobs && (Z.of_nat (length jobs) <? 2 ^ 32)%Z then Some (conn3_open false name jobs) else None.

(** ** The QPACK streams of the peer *)
Fixpoint instruct fuel (m : mind) sid (x : bytes) : (mind * bytes) + why3 :=
  match fuel with
  | 0 => inl (m,x)
  | S n =>
      match read_instruction lim x with
      | Some (cmd,rest) =>
          match apply_instruction (resident_table (m_dec m)) cmd with
          | Some t => instruct n (instructed m sid x rest cmd t) sid rest
          | None => inr BadInstruction end
      | None => if short x then inl (m,x) else inr match read_instruction HFHpackWire.unlimited x with Some _ => LongInstruction | None => BadInstruction end end end.
(** This side's sections refer to nothing in the dynamic table and it never
    inserts, so there is nothing to acknowledge; a stream may be cancelled
    all the same (RFC 9204 §§2.1.4, 2.2.2.2, 4.4). *)
Fixpoint attend fuel (x : bytes) : option bytes :=
  match fuel with
  | 0 => Some x
  | S n => match read_feedback HFHpackWire.unlimited x with
      | None => Some x
      | Some (Cancel _,rest) => attend n rest
      | Some _ => None end end.
(** What comes on a stream after its type. *)
Definition payload dr id (data : bytes) : bytes :=
  match kind_of (d_kinds dr) id with
  | Some _ => data
  | None => match read_type (fun _ => false) Open (part_of (d_part dr) id ++ data) with Typed _ rest => rest | _ => [] end end.

(** ** Writing *)
Definition say c id dir data fin : result3 :=
  let out := match lane_of (m_lanes (c_out c)) id with Some _ => c_out c | None => enroll (c_out c) id dir end in
  match swept (peer c) (pour out id data fin) with
  | inl m => Goes (with_out c m) [H3Send id data fin]
  | inr _ => Stops Stuck end.
Definition and_then r (k : conn3 -> result3) := match r with Stops w => Stops w | Goes c a => match k c with Stops w => Stops w | Goes c' a' => Goes c' (a ++ a') end end.
Fixpoint each {A} (k : conn3 -> A -> result3) (l : list A) c := match l with [] => Goes c [] | x :: l => and_then (k c x) (each k l) end.

(** ** The server *)
Definition replied c id := match lane_of (m_lanes (c_out c)) id with Some o => l_fin o | None => false end.
Definition noted3 c id := match lane_of (m_lanes (c_out c)) id with Some _ => true | None => false end.
Definition over3 c id := existsb (Nat.eqb id) (c_gone c) || replied c id.
Definition method3 (fs : list field) := RefH2App.the (HFUri.B ":method") fs.
Definition head_of l := match l_phase l with Content _ h _ | Ended _ h _ _ => Some h | Await _ => None end.
Definition content_of l := match l_phase l with Content _ _ bs | Ended _ _ bs _ => concat bs | Await _ => [] end.
(** What a request stream calls for. A CONNECT is refused on its head, for
    this server opens no tunnel, and what follows is not read. One that
    HTTP/3 calls malformed ([RefH3Message.tunnel_ok]) gets no answer: it
    is refused like every other malformed request. *)
Inductive move3 := Nothing | GoAhead (m : bytes) | Answer (h : list field) (b : bytes) (stop : option nat) | Refuse (code : nat).
Definition well_begun h := layout_ok HFH3Fields.RequestHead h && asks (method3 h) h && willing h.
Definition due c l : move3 :=
  if l_quit l || over3 c (l_id l) then Nothing else
  match head_of l with
  | None => if whole l then Refuse incomplete_code else Nothing
  | Some h =>
      if RefH2App.is_connect h && tunnel_ok h then Answer h [] (if whole l then None else Some finished_code)
      else if whole l then
        if request_ok (method3 h) (l_events l) && willing h then Answer h (content_of l) None
        else Refuse (if request_ok (method3 h) (l_events l) || (strange h && negb (RefH2App.is_connect h)) then rejected_code else malformed_code)
      else if well_begun h && Server.expects_continue (as3 [] h []) && negb (noted3 c (l_id l)) then GoAhead (method3 h) else Nothing end.
(** No more is read of a stream. *)
Definition leave c id code : result3 := Goes (with_in c (cease (c_in c) id)) [H3Quit id code].
Definition serve3 c id : result3 :=
  match lane_of (m_lanes (c_in c)) id with
  | None => Goes c []
  | Some l =>
      match due c l with
      | Nothing => Goes c []
      | GoAhead m => say c id (Reply m) (put_frame 1 (block_of RefH2App.go_ahead)) false
      | Refuse code => Goes (with_gone c id) [H3Drop id code]
      | Answer h b stop =>
          let r := decide3 (c_name c) h b in
          and_then (say c id (Reply (method3 h)) (put_message (RefH2App.section_of r) (rsp_body r)) true)
            (fun c => match stop with Some code => leave c id code | None => Goes c [] end) end end.

(** ** The client *)
Definition got c id := existsb (fun x => fst x =? id) (c_got c).
Definition outcome_of m l := if reply_ok m (l_events l) then
  match head_of l with Some h => match replies h with Some st => Answered3 st (content_of l) | None => Malformed3 end | None => Malformed3 end else Malformed3.
Definition peer_cut c := match d_st (c_door c) with Active _ (Some n) _ => Some n | _ => None end.
Definition collect3 c id : result3 :=
  match lane_of (m_lanes (c_in c)) id with
  | None => Goes c []
  | Some l =>
      if got c id then Goes c [] else
      if whole l then Goes (with_got c (id,outcome_of (match l_dir l with Reply m => m | _ => [] end) l)) []
      else match peer_cut c with
           | Some n => if n <=? id then leave (with_got c (id,Unprocessed3)) id cancelled_code else Goes c []
           | None => Goes c [] end end.
Definition lane_ids m := map l_id (m_lanes m).
Definition outcomes c := map (fun id => (id,match find (fun x => fst x =? id) (c_got c) with Some x => snd x | None => Lost3 end)) (map (fun p => HFH3Transport.number AtClient Bidi (fst p)) (combine (seq 0 (length (c_jobs c))) (c_jobs c))).
Definition finish c : result3 :=
  if forallb (got c) (lane_ids (c_in c)) then Goes (with_life c Finished3) [H3Give (outcomes c); H3Close finished_code] else Goes c [].

(** ** One event *)
(** Whatever can be read now is read, what is new in the dynamic table is
    counted, and then every stream gets its due. *)
Definition settle c : result3 :=
  match swept (me c) (c_in c) with
  | inr (id,f) => Stops (Flawed id f)
  | inl m => let c := with_in c (counted m) in
      if c_server c then each serve3 (lane_ids (c_in c)) c else and_then (each collect3 (lane_ids (c_in c)) c) finish end.
(** A request that the server does not look at. *)
Definition refuse3 c id (stop : bool) : result3 :=
  let c := match lane_of (m_lanes (c_in c)) id with Some _ => c | None => with_in c (enroll (c_in c) id Request) end in
  Goes (with_gone (with_in c (cease (c_in c) id)) id) (H3Drop id rejected_code :: if stop then [H3Quit id rejected_code] else []).
Definition known c id := match lane_of (m_lanes (c_in c)) id with Some _ => true | None => false end.
Definition late c id := match c_cut c with Some n => n <=? id | None => false end.
Definition request_id id := (Z.of_nat id <? 2 ^ 62)%Z && client_bidi id.
Definition request_step c (d : ref3_delivery) : result3 :=
  let id := r3_sid d in
  if known c id then settle (with_in c (pour (c_in c) id (r3_data d) (r3_fin d)))
  else if negb (c_server c) then Stops Misused
  else if late c id then refuse3 c id (negb (r3_fin d))
  else settle (with_in c (pour (enroll (c_in c) id Request) id (r3_data d) (r3_fin d))).
Definition peer_uni server id := (Z.of_nat id <? 2 ^ 62)%Z && (id mod 4 =? residue (opposite (side3 server)) Uni).
Definition uni_came c (d : ref3_delivery) : result3 :=
  let id := r3_sid d in let x := payload (c_door c) id (r3_data d) in
  match uni_step (me c) (c_door c) id (r3_data d) (r3_fin d) with
  | inr b => Stops (Breach id b)
  | inl dr => let c := with_door c dr in
      match kind_of (d_kinds dr) id with
      | Some HFH3Control.Encoder =>
          let y := c_ins c ++ x in
          match instruct (S (length y)) (c_in c) id y with
          | inr w => Stops w
          | inl (m,rest) => settle (with_ins (with_in c m) rest) end
      | Some HFH3Control.Decoder =>
          let y := c_ack c ++ x in
          match attend (S (length y)) y with None => Stops BadFeedback | Some rest => Goes (with_ack c rest) [] end
      | _ => settle c end end.
(** The requests go out at once: the limits on streams are QUIC's, and
    until SETTINGS come the peer has set no other (RFC 9114 §7.2.4.2). *)
Definition ask_one c (p : nat * job3) : result3 :=
  let '(k,j) := p in let id := HFH3Transport.number AtClient Bidi k in
  let c := with_in c (enroll (c_in c) id (Reply (job_method j))) in
  say c id Request (put_message (ask3 (c_name c) j) (job_body j)) true.
Definition begin3 c : result3 :=
  let hello := [H3Send (my_control (c_server c)) my_hello false; H3Send (my_decoder (c_server c)) (vint 3) false] in
  and_then (Goes (with_life c Running3) hello) (fun c =>
    if c_server c then Goes c [] else and_then (each ask_one (combine (seq 0 (length (c_jobs c))) (c_jobs c)) c) finish).
Definition last_id c := fold_right Nat.max 0 (map (fun id => id + 4) (lane_ids (c_in c))).
Definition leave3 c : result3 :=
  match c_server c, c_cut c with
  | true,None => let n := last_id c in
      if (Z.of_nat n <? 2 ^ 62)%Z then Goes (with_cut c n) [H3Send (my_control true) (put_frame 7 (vint62 n)) false]
      else Goes c []      (* every stream that a client can open has been opened *)
  | _,_ => Goes c [] end.
(** The client's part of the stream has been handed over whole, so only the
    direction that is still open is given up (RFC 9114 §4.1.1).  What has
    come of the response is not shown to the user as one. *)
Definition cancel3 c id : result3 :=
  if negb (known c id) then Goes c []
  else if c_server c then if over3 c id then Goes c [] else refuse3 c id true
  else if got c id then Goes c [] else and_then (leave (with_got c (id,Cancelled3)) id cancelled_code) finish.
Definition my_critical c id := (id =? my_control (c_server c)) || (id =? my_decoder (c_server c)).
Definition running_step c e : result3 :=
  match e with
  | H3Begin _ | H3Ends => Stops Misused
  | H3Leave => leave3 c
  | H3Cancel id => cancel3 c id
  | H3Came d => let id := r3_sid d in
      if peer_uni (c_server c) id then uni_came c d
      else if request_id id then request_step c d
      else if negb (c_server c) && (id mod 4 =? 1) then Stops (Theirs id) else Stops Misused
  | H3Reset id code =>
      if peer_uni (c_server c) id then match uni_reset (c_door c) id with Some b => Stops (Breach id b) | None => Goes c [] end
      else if request_id id then
        if c_server c then if over3 c id then Goes c [] else refuse3 c id false
        else if known c id then
          if got c id then Goes c [] else finish (with_got (with_in c (cease (c_in c) id)) (id,WasReset3 code))
        else Stops Misused
      else if negb (c_server c) && (id mod 4 =? 1) then Stops (Theirs id) else Stops Misused
  | H3Stopped id _ =>
      if my_critical c id then Stops (Choked id)
      else if c_server c && request_id id && negb (over3 c id) then refuse3 c id true else Goes c [] end.
(** What the steps on the peer's part have to tell its encoder goes out
    first (RFC 9204 §4.4). *)
Definition tell_back c c' : list action3 :=
  match flat_map write_feedback (reports (skipn (length (m_log (c_in c))) (m_log (c_in c')))) with
  | [] => [] | x => [H3Send (my_decoder (c_server c)) x false] end.
Definition live_step c e := match running_step c e with Goes c' a => Goes c' (tell_back c c' ++ a) | r => r end.
Definition lost c := if c_server c then [] else [H3Give (outcomes c)].
Definition ends3 c w := (with_life c (Failed3 w),lost c ++ [H3Close (code3 w)]).
Definition conn3_did c e : conn3 * list action3 :=
  match c_life c with
  | Finished3 | Failed3 _ => (c,[])
  | Waiting3 => match e with
      | H3Begin p => if bytes_eqb p alpn_h3 then match begin3 c with Goes c' a => (c',a) | Stops w => ends3 c w end else ends3 c Misused
      | H3Ends => (with_life c Finished3,lost c)
      | H3Leave | H3Cancel _ => (c,[])
      | _ => ends3 c Misused end
  | Running3 => match e with
      | H3Ends => (with_life c Finished3,lost c)
      | _ => match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end end end.

(** ** Runs *)
Definition trace3 := list (event3 * list action3).
Inductive runs3 c0 : trace3 -> conn3 -> Prop :=
| R3_open : runs3 c0 [] c0
| R3_step t c e : runs3 c0 t c -> runs3 c0 (t ++ [(e,snd (conn3_did c e))]) (fst (conn3_did c e)).
Definition opened3 c0 := (exists name, c0 = conn3_server name) \/ exists name jobs, conn3_client name jobs = Some c0.
