(** The HTTP/3 programs with the dynamic table in both directions.

    [RefH3Run]'s controller writes its field sections with the static table
    alone.  Here is a layer between it and the connection.  On the way out
    the head of each message is written anew by [RefH3Press.press], and the
    instructions go out on an encoder stream of this side's own.  On the way
    in, [RefH3Mind] reads the request streams with the table that the peer's
    instructions fill; a stream whose section came before its insertions
    waits, and no other does (RFC 9204 §2.1.2).  What has been read is
    passed on in the controller's own terms.  So the controller sees the
    same messages, neither the QPACK streams nor the SETTINGS that govern
    them, and [RefH3Twin] shows that whatever has been proved of two
    controllers holds of two such programs.

    Each side says in its SETTINGS how large a table it keeps and how many
    streams may wait; the two need not agree.  Before the SETTINGS of the
    peer have come nothing is inserted (§3.2.3), which leaves the requests
    that go out with the opening of the connection as they were. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Press.
Import ListNotations.

(** ** The state *)
(** What a unidirectional stream of the peer is for. *)
Inductive way :=
| Untyped (b : bytes)        (* its type has not come whole *)
| Greeting (b : bytes)       (* the control stream before the end of its first frame *)
| Straight                   (* passed on as it comes *)
| Instructions (b : bytes)   (* the encoder stream; [b] has begun an instruction *)
| Feedback (b : bytes).      (* the decoder stream *)
Record dyn3 := Dyn3 {
  y_base : conn3;
  y_room : nat;                 (* the table that this side keeps for the peer *)
  y_wait : nat;                 (* how many streams of the peer may wait *)
  y_ways : list (nat * way);
  y_in : mind;                  (* the peer's part of the request streams *)
  y_enc : option encoder;       (* this side's encoder, once the SETTINGS have come *)
  y_deaf : list nat }.          (* streams that the peer no longer reads *)
Definition set_base y c := Dyn3 c (y_room y) (y_wait y) (y_ways y) (y_in y) (y_enc y) (y_deaf y).
Definition set_ways y w := Dyn3 (y_base y) (y_room y) (y_wait y) w (y_in y) (y_enc y) (y_deaf y).
Definition set_in y m := Dyn3 (y_base y) (y_room y) (y_wait y) (y_ways y) m (y_enc y) (y_deaf y).
Definition set_enc y e := Dyn3 (y_base y) (y_room y) (y_wait y) (y_ways y) (y_in y) e (y_deaf y).
Definition set_deaf y l := Dyn3 (y_base y) (y_room y) (y_wait y) (y_ways y) (y_in y) (y_enc y) l.
Definition dyn3_open c room wait := Dyn3 c room wait [] (Mind (init_decoder room wait) [] []) None [].
Definition way_of (l : list (nat * way)) id := match find (fun p => fst p =? id) l with Some p => snd p | None => Untyped [] end.
Definition is_instructions (p : nat * way) := match snd p with Instructions _ => true | _ => false end.
Definition is_feedback (p : nat * way) := match snd p with Feedback _ => true | _ => false end.
Definition is_control (p : nat * way) := match snd p with Greeting _ => true | _ => false end.

Definition my_encoder server := HFH3Transport.number (side3 server) Uni 2.
Definition settings_of room wait : bytes := put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) [(1,room);(7,wait)]).

(** ** The way in *)
(** A peer's frame can be longer than any that this program writes; the
    controller gets it as one frame still. *)
Definition long_frame ty (pl : bytes) := vint ty ++ vint62 (length pl) ++ pl.
Lemma long_short ty pl : length pl < vlimit -> long_frame ty pl = put_frame ty pl.
Proof. intros L. unfold long_frame, put_frame, vint62. now rewrite (proj2 (Nat.ltb_lt _ _) L). Qed.
Lemma long_back ty pl r : ty < vlimit -> length pl < 64 * top -> envelope (long_frame ty pl ++ r) = Some (Raw ty pl,r).
Proof.
  intros T L. unfold envelope, long_frame. rewrite <- !app_assoc, (vint_read _ _ T), (vint62_read _ _ L).
  rewrite (proj2 (Nat.leb_le _ _)) by (rewrite length_app; lia). now rewrite firstn_app, skipn_app, firstn_all, skipn_all, Nat.sub_diag, app_nil_r.
Qed.
Definition retell (e : event) : bytes := match e with Headers h => long_frame 1 (block_of h) | Data b => long_frame 0 b | _ => [] end.
(** Whatever the peer has sent, however long, comes back as it was. *)
Theorem retell_back role e r :
  match e with
  | Headers h => length (block_of h) < 64 * top -> read_one role (retell e ++ r) = Next (FHeaders (block_of h)) r
  | Data b => length b < 64 * top -> read_one role (retell e ++ r) = Next (FData b) r
  | _ => True end.
Proof. destruct e; try exact I; intros L; cbn [retell]; unfold read_one; rewrite long_back by (exact L || (unfold vlimit; lia)); reflexivity. Qed.
Definition read_out l := l_fin l && match l_halt l, l_rest l with None,[] => true | _,_ => false end.
(** What the lanes have got to say since they were as in [m]. *)
Definition news1 (m : mind) (l' : lane) : list event3 :=
  let old := lane_of (m_lanes m) (l_id l') in
  let b := flat_map retell (skipn (match old with Some l => length (l_events l) | None => 0 end) (l_events l')) in
  let f := read_out l' && negb (match old with Some l => read_out l | None => false end) in
  match b, f with [],false => [] | _,_ => [H3Came (mkDelivery (l_id l') b f)] end.
Definition news m m' := flat_map (news1 m) (m_lanes m').
(** The reading goes on: with what [m] has got. *)
Inductive inlet3 := Halts (w : why3) | Brings (y : dyn3) (pre : list action3) (es : list event3).
Definition refresh y m : inlet3 :=
  match swept (me (y_base y)) m with
  | inr (id,f) => Halts (Flawed id f)
  | inl m1 => Brings (set_in y (counted m1)) [] (news (y_in y) (counted m1)) end.
Definition came_request y (d : ref3_delivery) : inlet3 :=
  let id := r3_sid d in
  match lane_of (m_lanes (y_in y)) id with
  | Some l => if l_quit l then Brings y [] [] else refresh y (pour (y_in y) id (r3_data d) (r3_fin d))
  | None => if c_server (y_base y) then refresh y (pour (enroll (y_in y) id Request) id (r3_data d) (r3_fin d)) else Brings y [] [H3Came d] end.
(** The peer's acknowledgments (RFC 9204 §4.4). *)
Fixpoint hear fuel e (deaf : list nat) (x : bytes) : option (encoder * list nat * bytes) :=
  match fuel with
  | 0 => Some (e,deaf,x)
  | S n => match read_feedback HFHpackWire.unlimited x with
      | None => Some (e,deaf,x)
      | Some (f,rest) => match respond e f with
          | None => None
          | Some e' => hear n e' (match f with Cancel i => i :: deaf | _ => deaf end) rest end end end.
Definition feedback_came y id b : inlet3 :=
  match hear (S (length b)) (match y_enc y with Some e => e | None => fresh 0 0 end) (y_deaf y) b with
  | None => Halts BadFeedback
  | Some (e,deaf,rest) => Brings (set_ways (set_deaf (set_enc y (match y_enc y with Some _ => Some e | None => None end)) deaf) ((id,Feedback rest) :: y_ways y)) [] [] end.
(** The peer's insertions; then the streams that waited for them go on. *)
Definition instructions_came y id b : inlet3 :=
  match instruct (S (length b)) (y_in y) id b with
  | inr w => Halts w
  | inl (m,rest) => refresh (set_ways y ((id,Instructions rest) :: y_ways y)) m end.
(** The SETTINGS of the peer: from now on there is an encoder. The stream is
    passed on as it comes, but stays known as the control stream, so that a
    second one is a fault from its type on (RFC 9114 §6.2.1). *)
Definition own_room := 4096.
Definition setting_in (ps : settings_list) i := match values ps i with v :: _ => v | [] => 0 end.
Definition adopt room wait : encoder * bytes :=
  let e := fresh room wait in
  if room =? 0 then (e,[]) else (Encoder (resize (dynamic e) (Nat.min room own_room)) (HFQpackState.known e) (outstanding e) (budget e),put_instruction (SetCapacity (Nat.min room own_room))).
Definition straight y id (b : bytes) (fin : bool) : inlet3 := Brings (set_ways y ((id,Straight) :: y_ways y)) [] [H3Came (mkDelivery id b fin)].
Definition greeting_came y id b (fin : bool) : inlet3 :=
  match read_one Open b with
  | Next (FSettings ps) rest =>
      match enter (me (y_base y)) NeedSettings (FSettings ps) with
      | Live _ =>
          let '(e,x) := adopt (setting_in ps 1) (setting_in ps 7) in
          Brings (set_enc (set_ways y ((id,Straight) :: (id,Greeting []) :: y_ways y)) (Some e))
            (match x with [] => [] | _ => [H3Send (my_encoder (c_server (y_base y))) x false] end) [H3Came (mkDelivery id (my_hello ++ rest) fin)]
      | Fatal _ => straight y id (vint 0 ++ b) fin end
  | Next _ _ | FrameError => straight y id (vint 0 ++ b) fin
  | _ => if fin then straight y id (vint 0 ++ b) fin else Brings (set_ways y ((id,Greeting b) :: y_ways y)) [] [] end.
Definition came_typed y id (w : way) (fin : bool) : inlet3 :=
  match w with
  | Greeting b => greeting_came y id b fin
  | Instructions b => if fin then Halts (Breach id (Broke ClosedCritical)) else instructions_came y id b
  | Feedback b => if fin then Halts (Breach id (Broke ClosedCritical)) else feedback_came y id b
  | _ => Brings y [] [] end.
Definition came_uni y (d : ref3_delivery) : inlet3 :=
  let id := r3_sid d in let data := r3_data d in let fin := r3_fin d in
  match way_of (y_ways y) id with
  | Straight => Brings y [] [H3Came d]
  | Greeting b => came_typed y id (Greeting (b ++ data)) fin
  | Instructions b => came_typed y id (Instructions (b ++ data)) fin
  | Feedback b => came_typed y id (Feedback (b ++ data)) fin
  | Untyped b =>
      match read_type (fun _ => false) Open (b ++ data) with
      | Typed HFH3Control.Encoder rest => if existsb is_instructions (y_ways y) then Halts (Breach id (Broke StreamCreation)) else came_typed y id (Instructions rest) fin
      | Typed HFH3Control.Decoder rest => if existsb is_feedback (y_ways y) then Halts (Breach id (Broke StreamCreation)) else came_typed y id (Feedback rest) fin
      | Typed Control rest => if existsb is_control (y_ways y) then Halts (Breach id (Broke StreamCreation)) else came_typed y id (Greeting rest) fin
      | Typed _ _ => straight y id (b ++ data) fin
      | _ => if fin then straight y id (b ++ data) fin else Brings (set_ways y ((id,Untyped (b ++ data)) :: y_ways y)) [] [] end end.
Definition inlet y e : inlet3 :=
  match e with
  | H3Came d => if peer_uni (c_server (y_base y)) (r3_sid d) then came_uni y d else if request_id (r3_sid d) then came_request y d else Brings y [] [e]
  | H3Reset id _ => match way_of (y_ways y) id with Greeting _ | Instructions _ | Feedback _ => Halts (Breach id (Broke ClosedCritical)) | _ => Brings y [] [e] end
  | H3Stopped id _ => if id =? my_encoder (c_server (y_base y)) then Halts (Choked id) else Brings y [] [e]
  | _ => Brings y [] [e] end.

(** ** The controller *)
Fixpoint feed c (es : list event3) : conn3 * list action3 :=
  match es with [] => (c,[]) | e :: es => let '(c1,a) := conn3_did c e in let '(c2,b) := feed c1 es in (c2,a ++ b) end.
(** Streams that it has opened, and those that it no longer reads. *)
Definition follow1 (m : mind) (l : lane) : mind :=
  let m := match lane_of (m_lanes m) (l_id l) with Some _ => m | None => enroll m (l_id l) (l_dir l) end in
  match lane_of (m_lanes m) (l_id l) with Some l' => if l_quit l && negb (l_quit l') then cease m (l_id l) else m | None => m end.
Definition follow m (ls : list lane) := fold_left follow1 ls m.

(** ** The way out *)
Definition openings y : list action3 := let sv := c_server (y_base y) in
  [H3Send (my_control sv) (vint 0 ++ settings_of (y_room y) (y_wait y)) false; H3Send (my_decoder sv) (vint 3) false; H3Send (my_encoder sv) (vint 2) false].
Definition press_out y e id (b : bytes) fin : dyn3 * list action3 :=
  match read_one Open b with
  | Next (FHeaders x) rest =>
      match decompress lim (HFQpackTable.start 0) id x false with
      | Decoded fs => if fits fs then
          let '(e',cmds,s) := press e id fs in
          (set_enc y (Some e'),match cmds with [] => [] | _ => [H3Send (my_encoder (c_server (y_base y))) (flat_map put_instruction cmds) false] end ++
            [H3Send id (put_frame 1 (block_in (maximum (dynamic e)) s) ++ rest) fin])
        else (y,[H3Send id b fin])
      | _ => (y,[H3Send id b fin]) end
  | _ => (y,[H3Send id b fin]) end.
(** The openings of the controller give way to those of this layer, and so
    does what it says on the decoder stream. *)
Definition write1 y a : dyn3 * list action3 :=
  match a with
  | H3Send id b fin =>
      if id =? my_decoder (c_server (y_base y)) then (y,[])
      else if id =? my_control (c_server (y_base y)) then (y,if bytes_eqb b my_hello then [] else [a])
      else match y_enc y with
           | Some e => if existsb (Nat.eqb id) (y_deaf y) then (y,[a]) else press_out y e id b fin
           | None => (y,[a]) end
  | _ => (y,[a]) end.
Fixpoint writes y (acts : list action3) : dyn3 * list action3 :=
  match acts with [] => (y,[]) | a :: acts => let '(y1,b) := write1 y a in let '(y2,d) := writes y1 acts in (y2,b ++ d) end.

(** ** One event *)
(** What the reading has to tell the peer's encoder goes out first, after
    the types of the streams. *)
Definition report_out y0 m : list action3 :=
  match flat_map write_feedback (reports (skipn (length (m_log (y_in y0))) (m_log m))) with
  | [] => [] | x => [H3Send (my_decoder (c_server (y_base y0))) x false] end.
Definition carry_on y0 y1 pre es : dyn3 * list action3 :=
  let '(c,acts) := feed (y_base y1) es in
  let m := follow (y_in y1) (m_lanes (c_in c)) in
  let '(y2,out) := writes (set_in (set_base y1 c) m) acts in
  (y2,pre ++ report_out y0 m ++ out).
Definition dyn3_did y e : dyn3 * list action3 :=
  match c_life (y_base y) with
  | Finished3 | Failed3 _ => (y,[])
  | Waiting3 => match e with
      | H3Begin p => if bytes_eqb p alpn_h3 then carry_on y y (openings y) [e] else carry_on y y [] [e]
      | _ => carry_on y y [] [e] end
  | Running3 => match inlet y e with
      | Halts w => let '(c,a) := ends3 (y_base y) w in (set_base y c,a)
      | Brings y1 pre es => carry_on y y1 pre es end end.

(** ** Two of them *)
Definition dyn3_server name room wait := dyn3_open (conn3_server name) room wait.
Definition dyn3_client name jobs room wait := option_map (fun c => dyn3_open c room wait) (conn3_client name jobs).
