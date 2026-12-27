(** One HTTP/3 connection as a controller over QUIC. The transport names
    streams and delivers octets in order, and says when a stream or the
    connection ends and how; what each stream is for, when a request may
    go out, what answers it, and what every ending means is decided here. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Exec HFTranslateTarget.
From FvHttp Require Import Bytes Grammar Spec Response HFUri H3Stream2 HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Fields HFH3Frames
  HFH3Lifecycle HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH2 RefH3 RefH3Message RefH3Audit RefAim RefH3Door.
Import ListNotations String.StringSyntax.

(** [H3Reset]: the peer ends a stream without the rest of its octets
    (RESET_STREAM). [H3Stopped]: it no longer reads one of ours
    (STOP_SENDING). [H3Ends]: the connection is over. *)
Inductive event3 := H3Begin (protocol : bytes) | H3Came (d : ref3_delivery) | H3Reset (id code : nat) | H3Stopped (id code : nat) | H3Ends.
(** [H3Drop]: this side ends its part of a stream without an answer. *)
Inductive action3 := H3Send (id : nat) (b : bytes) (fin : bool) | H3Drop (id code : nat) | H3Give (answers : list bytes) | H3Close (code : nat).

(** ** Why a connection is given up *)
Inductive why3 :=
| Breach (id : nat) (b : breach)          (* on one of the peer's unidirectional streams *)
| Choked                                  (* the peer stops reading our control stream *)
| Theirs (id : nat)                       (* a bidirectional stream opened by the server *)
| Garbled (id : nat) (r : option failure) (* frames of a request stream; [None]: a field section *)
| Disordered (id : nat)                   (* HEADERS and DATA in an order that means nothing *)
| Malformed3 (id : nat)                   (* a response that HTTP/3 calls malformed *)
| Unwelcome (id : nat)                    (* a response other than one final 200 *)
| Dropped (id : nat)                      (* the server resets a response *)
| Disowned                                (* GOAWAY leaves a request without an answer *)
| Unasked                                 (* the jobs of the user cannot be sent *)
| Left3                                   (* the connection is over *)
| Misused.                                (* what the transport never reports *)
(** H3_NO_ERROR where nobody broke a rule (RFC 9114 §8.1). *)
Definition finished_code := wire_code Normal.
Definition code3 w :=
  match w with
  | Breach _ b => breach_code b
  | Choked => wire_code Critical
  | Theirs _ => wire_code StreamType
  | Garbled _ (Some r) => wire_code (control_reason r)
  | Garbled _ None => HFQpackBridge.error_code HFQpackTable.DecompressionFailed
  | Disordered _ => wire_code UnexpectedFrame
  | Malformed3 _ => wire_code Malformed
  | Misused => wire_code Internal
  | _ => finished_code end.
Definition closing w := match w with Left3 => [] | _ => [H3Close (code3 w)] end.
Definition rejected_code := wire_code Rejected.
Definition malformed_code := wire_code Malformed.
Definition incomplete_code := wire_code Incomplete.

Definition job3 := (bool * bytes)%type.
Record own3 := Own { o_id : nat; o_job : job3; o_wire : bytes }.
Record conn3 := Conn3 {
  c_server : bool; c_name : bytes; c_jobs : list job3;
  c_started : bool; c_door : door; c_in : list (nat * bytes);
  c_own : list own3; c_rows : list row;
  c_gone : list nat;                      (* request streams that get no answer *)
  c_dead : bool }.
Definition conn3_open server name jobs := Conn3 server name jobs false shut_door [] [] [] [] false.
Inductive result3 := Goes (c : conn3) (a : list action3) | Stops (w : why3).

Definition side3 (server : bool) := if server then AtServer else AtClient.
Definition my_control server := number (side3 server) Uni 0.
Definition peer_uni server id := (Z.of_nat id <? 2 ^ 62)%Z && (id mod 4 =? residue (opposite (side3 server)) Uni).

(** The service of the origin, on methods and contents. A client takes
    whatever a well-formed answer says. *)
Definition serve3 (server : bool) (m asked answered : bytes) :=
  negb server || (if bytes_eqb m (ref3_method true) then bytes_eqb answered asked
                  else bytes_eqb m (ref3_method false) && bytes_eqb answered (HFUri.B "REF")).
Definition answer3 (m asked : bytes) :=
  if bytes_eqb m (ref3_method true) then ref3_response asked
  else if bytes_eqb m (ref3_method false) then ref3_response (HFUri.B "REF") else None.
Definition head3 := opening.
Definition addressed name (es : list event) :=
  Exec.bytes_list_eqb (field_values authority_name (head3 es)) [name] && Exec.bytes_list_eqb (field_values HFH3Fields.scheme_name (head3 es)) [HFUri.B "https"].
Definition method3 (es : list event) := match field_values method_name (head3 es) with [m] => m | _ => [] end.
Definition taken rows id := existsb (fun r => r_id r =? id) rows.
Definition over3 c id := taken (c_rows c) id || existsb (Nat.eqb id) (c_gone c).
Definition with_door c dr := Conn3 (c_server c) (c_name c) (c_jobs c) (c_started c) dr (c_in c) (c_own c) (c_rows c) (c_gone c) (c_dead c).
Definition with_in c id x := Conn3 (c_server c) (c_name c) (c_jobs c) (c_started c) (c_door c) ((id,x) :: c_in c) (c_own c) (c_rows c) (c_gone c) (c_dead c).
Definition with_row c r := Conn3 (c_server c) (c_name c) (c_jobs c) (c_started c) (c_door c) (c_in c) (c_own c) (c_rows c ++ [r]) (c_gone c) (c_dead c).
Definition with_gone c id := Conn3 (c_server c) (c_name c) (c_jobs c) (c_started c) (c_door c) (c_in c) (c_own c) (c_rows c) (id :: c_gone c) (c_dead c).
Definition answers3 own rows := h2_map (fun o => option_map r_content (find (fun r => r_id r =? o_id o) rows)) own.

(** ** A request stream that has ended *)
(** Why the frames of [x] cannot be read. *)
Fixpoint flaw fuel who id (x : bytes) : option (option failure) :=
  match fuel with
  | 0 => None
  | S n => match read_one Fin x with
      | FrameError => Some (Some BadFrame)
      | Next f rest =>
          if placement who Requested f then
            match f with
            | FPromise _ _ => Some (Some BadID)       (* no push ID is allowed *)
            | FHeaders b => match section_of id b with None => Some None | Some _ => flaw n who id rest end
            | _ => flaw n who id rest end
          else Some (Some Unexpected)
      | _ => None end
  end.
Definition garbled who id x := match flaw (S (length x)) who id x with Some r => Garbled id r | None => Misused end.
(** A well-formed request that is not served here is refused, and so is
    one with a scheme that is not known; one that is malformed is reported
    as that. *)
Definition refusal q := if bytes_eqb (method3 q) s_CONNECT || request_ok (method3 q) q || strange (head3 q) then rejected_code else malformed_code.
Definition part3 d (es : list event) : option bool :=
  match scan d es with None => None | Some (Await _) => Some false | Some _ => Some true end.
Definition serve_step c id x : result3 :=
  match heard id x with
  | None => Stops (garbled AtServer id x)
  | Some (_,q,_) =>
    match part3 Request q with
    | None => Stops (Disordered id)
    | Some false => Goes (with_gone c id) [H3Drop id incomplete_code]
    | Some true =>
      let no := Goes (with_gone c id) [H3Drop id (refusal q)] in
      if addressed (c_name c) q && request_ok (method3 q) q then
        match answer3 (method3 q) (contents q) with
        | Some w =>
            let r := Row id (method3 q) x w match heard id w with Some (_,a,_) => contents a | None => [] end in
            if row_ok (serve3 true) r then Goes (with_row c r) [H3Send id w true] else no
        | None => no end
      else no end end.
(** One final response, whatever it says, with none before it. *)
Definition single3 m a := match RefH3Message.settled (scan (Reply m) a) with Some ([],_,_,_) => true | _ => false end.
Definition is_200 (a : list event) := Exec.bytes_list_eqb (field_values status_name (head3 a)) [H2Resp.n200].
Definition take_step c o x : result3 :=
  let id := o_id o in let m := ref3_method (fst (o_job o)) in
  match heard id x with
  | None => Stops (garbled AtClient id x)
  | Some (_,a,_) =>
    match part3 (Reply m) a with None => Stops (Disordered id) | Some _ =>
      let r := Row id m (o_wire o) x (contents a) in
      if reply_ok m a then
        if is_200 a && row_ok (serve3 false) r then
          let c' := with_row c r in
          Goes c' (if length (c_rows c') =? length (c_own c) then
                     match answers3 (c_own c) (c_rows c') with Some bs => [H3Give bs; H3Close finished_code] | None => [] end else [])
        else Stops (Unwelcome id)
      else Stops (if single3 m a then Malformed3 id else Unwelcome id) end end.
Definition request_step c d : result3 :=
  let id := r3_sid d in let x := part_of (c_in c) id ++ r3_data d in
  if over3 c id then Goes c [] else
  if c_server c then (if r3_fin d then serve_step c id x else Goes (with_in c id x) [])
  else match find (fun o => o_id o =? id) (c_own c) with
       | None => Stops Misused
       | Some o => if r3_fin d then take_step c o x else Goes (with_in c id x) [] end.

(** Requests go out on streams 0, 4, ... First a part of each, then the
    ends in the other order. Each is for the authority the connection was
    made for. *)
Fixpoint prepare name n (jobs : list job3) : option (list own3) :=
  match jobs with
  | [] => Some []
  | (post,body) :: l =>
      let id := number AtClient Bidi n in
      match ref3_request post name body with
      | Some u =>
          match heard id u with
          | Some (_,q,_) =>
              if request_stream id && request_ok (ref3_method post) q && bytes_eqb (contents q) body && aimed (ref3_method post) (HFUri.B "https") name (HFUri.B "/") (head3 q)
              then option_map (cons (Own id (post,body) u)) (prepare name (S n) l) else None
          | None => None end
      | None => None end
  end.
Definition half (o : own3) := Nat.div (length (o_wire o)) 2.
Definition sends own :=
  map (fun o => H3Send (o_id o) (firstn (half o) (o_wire o)) false) own ++
  rev (map (fun o => H3Send (o_id o) (skipn (half o) (o_wire o)) true) own).

(** ** The controller *)
Definition begin3 c : result3 :=
  let hello := H3Send (my_control (c_server c)) ref3_control false in
  let up own := Conn3 (c_server c) (c_name c) (c_jobs c) true (c_door c) (c_in c) own (c_rows c) (c_gone c) (c_dead c) in
  if c_server c then Goes (up []) [hello]
  else match prepare (c_name c) 0 (c_jobs c) with
       | Some (o :: l) => Goes (up (o :: l)) (hello :: sends (o :: l))
       | _ => Stops Unasked end.
(** The requests at or above the number of a GOAWAY get no answer
    (RFC 9114 §5.2). *)
Definition disowns c :=
  match d_st (c_door c) with
  | Active _ (Some n) _ => negb (c_server c) && existsb (fun o => (n <=? o_id o) && negb (taken (c_rows c) (o_id o))) (c_own c)
  | _ => false end.
Definition conn3_step c e : result3 :=
  let who := side3 (c_server c) in
  if negb (c_started c) then
    match e with
    | H3Begin p => if bytes_eqb p alpn_h3 then begin3 c else Stops Misused
    | H3Ends => Stops Left3
    | _ => Stops Misused end
  else match e with
  | H3Begin _ => Stops Misused
  | H3Ends => Stops Left3
  | H3Came d => let id := r3_sid d in
      if peer_uni (c_server c) id then
        match uni_step who (c_door c) id (r3_data d) (r3_fin d) with
        | inl dr => if disowns (with_door c dr) then Stops Disowned else Goes (with_door c dr) []
        | inr b => Stops (Breach id b) end
      else if client_bidi id then request_step c d
      else if negb (c_server c) && (id mod 4 =? 1) then Stops (Theirs id) else Stops Misused
  | H3Reset id _ =>
      if peer_uni (c_server c) id then match uni_reset (c_door c) id with Some b => Stops (Breach id b) | None => Goes c [] end
      else if client_bidi id then
        if over3 c id then Goes c [] else if c_server c then Goes (with_gone c id) [H3Drop id rejected_code]
        else Stops (if existsb (fun o => o_id o =? id) (c_own c) then Dropped id else Misused)
      else if negb (c_server c) && (id mod 4 =? 1) then Stops (Theirs id) else Stops Misused
  | H3Stopped id _ =>
      if id =? my_control (c_server c) then Stops Choked
      else if c_server c && client_bidi id && negb (over3 c id) then Goes (with_gone c id) [] else Goes c []
  end.
Definition kill c := Conn3 (c_server c) (c_name c) (c_jobs c) (c_started c) (c_door c) [] (c_own c) (c_rows c) (c_gone c) true.
Definition conn3_did c e : conn3 * list action3 :=
  if c_dead c then (c,[]) else match conn3_step c e with Goes c' a => (c',a) | Stops w => (kill c, closing w) end.

(** ** Runs *)
Definition trace3 := list (event3 * list action3).
Inductive runs3 c0 : trace3 -> conn3 -> Prop :=
| R3_open : runs3 c0 [] c0
| R3_step t c e : runs3 c0 t c -> runs3 c0 (t ++ [(e, snd (conn3_did c e))]) (fst (conn3_did c e)).

Definition sent_by id (acts : list action3) :=
  flat_map (fun a => match a with H3Send i b _ => if i =? id then b else [] | _ => [] end) acts.
Definition came_in id e := match e with H3Came d => if r3_sid d =? id then r3_data d else [] | _ => [] end.
Definition sent id (t : trace3) := flat_map (fun p => sent_by id (snd p)) t.
Definition arrived id (t : trace3) := flat_map (fun p => came_in id (fst p)) t.
Definition ids c := map r_id (c_rows c).

(** [arr] and [out] are the octets of each stream so far. *)
Record Good (arr out : nat -> bytes) c : Prop := {
  g_rows : Forall (good_row (serve3 (c_server c))) (c_rows c);
  g_once : NoDup (ids c);
  g_row : forall r, In r (c_rows c) -> if c_server c
    then out (r_id r) = r_answered r /\ exists z, arr (r_id r) = r_asked r ++ z
    else out (r_id r) = r_asked r /\ exists z, arr (r_id r) = r_answered r ++ z;
  g_named : if c_server c then Forall (fun r => addressed (c_name c) (asked_events r) = true) (c_rows c)
    else forall r, In r (c_rows c) -> exists o, In o (c_own c) /\ r_id r = o_id o /\ r_method r = ref3_method (fst (o_job o)) /\ r_asked r = o_wire o;
  g_buffer : forall id, client_bidi id = true -> over3 c id = false -> arr id = part_of (c_in c) id;
  g_silent : c_server c = true -> forall id, client_bidi id = true -> ~ In id (ids c) -> out id = [];
  g_door : doored (side3 (c_server c)) arr (c_door c);
  g_mine : c_started c = true -> out (my_control (c_server c)) = ref3_control;
  g_own : c_server c = false -> c_started c = true -> prepare (c_name c) 0 (c_jobs c) = Some (c_own c) /\ forall o, In o (c_own c) -> out (o_id o) = o_wire o;
  g_else : c_server c = false -> forall id, client_bidi id = true -> ~ In id (map o_id (c_own c)) -> out id = [];
  g_start : c_started c = false -> c_rows c = [] /\ c_own c = [] /\ c_in c = [] /\ (forall id, arr id = []) /\ forall id, out id = [] }.
Definition same3 c c' := c_server c' = c_server c /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c /\ c_dead c' = c_dead c.

Lemma not_taken rows id : taken rows id = false -> ~ In id (map r_id rows).
Proof.
  unfold taken. intros T I. apply in_map_iff in I as (r & E & I). assert (X : existsb (fun r => r_id r =? id) rows = true).
  { apply existsb_exists. exists r. split; [exact I|now apply Nat.eqb_eq]. } congruence.
Qed.
Lemma not_over c id : over3 c id = false -> ~ In id (ids c).
Proof. unfold over3. intros O. apply orb_false_iff in O as [O _]. now apply not_taken. Qed.
Lemma bidi_not_uni server id : client_bidi id = true -> ~ identifiers (opposite (side3 server)) Uni id.
Proof. unfold client_bidi. rewrite Nat.eqb_eq. intros E [_ F]. rewrite E in F. destruct server; discriminate. Qed.
Lemma peer_uni_ok server id : peer_uni server id = true <-> identifiers (opposite (side3 server)) Uni id.
Proof. unfold peer_uni, identifiers, in_range. now rewrite andb_true_iff, Z.ltb_lt, Nat.eqb_eq. Qed.
Lemma mine_apart server : client_bidi (my_control server) = false /\ ~ identifiers (opposite (side3 server)) Uni (my_control server).
Proof. destruct server; (split; [reflexivity|]); intros [_ E]; discriminate. Qed.
Lemma doored_same who arr arr' dr : (forall id, identifiers (opposite who) Uni id -> arr' id = arr id) -> doored who arr dr -> doored who arr' dr.
Proof.
  intros H [S N P T C]. constructor; auto.
  - intros id K I. rewrite (H _ I). auto.
  - intros id k I. rewrite (H _ (N _ _ I)). auto.
Qed.
Lemma good_ext arr arr' out out' c : (forall id, arr id = arr' id) -> (forall id, out id = out' id) -> Good arr out c -> Good arr' out' c.
Proof.
  intros H1 H2 [A B C D E F G M O L S]. constructor; auto.
  - intros r I. rewrite <- H1, <- H2. exact (C _ I).
  - intros id X Y. rewrite <- H1. auto.
  - intros V id X Y. rewrite <- H2. auto.
  - eapply doored_same; [|exact G]. auto.
  - intros X. rewrite <- H2. auto.
  - intros X Y. destruct (O X Y) as [O1 O2]. split; [exact O1|]. intros o I. rewrite <- H2. auto.
  - intros V id X Y. rewrite <- H2. auto.
  - intros X. destruct (S X) as (S1 & S2 & S3 & S4 & S5). repeat split; auto; intros id; now rewrite <- ?H1, <- ?H2.
Qed.
Lemma sent_give id (c : bool) l : sent_by id (if c then match l with Some bs => [H3Give bs; H3Close finished_code] | None => [] end else []) = [].
Proof. destruct c, l; reflexivity. Qed.
Lemma part_same l id x j : part_of ((id,x) :: l) j = if id =? j then x else part_of l j.
Proof. unfold part_of. cbn [find fst]. now destruct (id =? j). Qed.
Lemma over_row c r id : over3 (with_row c r) id = (r_id r =? id) || over3 c id.
Proof. unfold over3, taken. cbn [with_row c_rows c_gone]. rewrite existsb_app. cbn. rewrite orb_false_r. destruct (existsb _ (c_rows c)), (r_id r =? id); reflexivity. Qed.

(** A part [data] of request stream [id] has come, and the stream is not
    over: what the state can become. *)
Section Came.
Variables (arr out : nat -> bytes) (c : conn3) (id : nat) (data : bytes).
Hypothesis G : Good arr out c.
Hypothesis CB : client_bidi id = true.
Let arr' j := arr j ++ (if id =? j then data else []).
Let x := part_of (c_in c) id ++ data.
Lemma came_doored : doored (side3 (c_server c)) arr' (c_door c).
Proof.
  eapply doored_same; [|exact (g_door _ _ _ G)]. intros j J. unfold arr'. destruct (Nat.eqb_spec id j) as [<-|]; [|apply app_nil_r].
  destruct (bidi_not_uni _ _ CB J).
Qed.
Lemma came_row r : In r (c_rows c) -> if c_server c
    then out (r_id r) = r_answered r /\ exists z, arr' (r_id r) = r_asked r ++ z
    else out (r_id r) = r_asked r /\ exists z, arr' (r_id r) = r_answered r ++ z.
Proof.
  intros I. pose proof (g_row _ _ _ G _ I) as H. unfold arr'. destruct (c_server c); destruct H as [H (z & Z)]; (split; [exact H|]); rewrite Z, <- app_assoc; eauto.
Qed.
Hypothesis St : c_started c = true.
Lemma came_over : over3 c id = true -> Good arr' out c.
Proof.
  intros O. destruct G as [g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11]. constructor; auto; [exact came_row| |exact came_doored|congruence].
  intros j J K. unfold arr'. destruct (Nat.eqb_spec id j) as [<-|]; [congruence|]. rewrite app_nil_r. auto.
Qed.
Hypothesis O : over3 c id = false.
Lemma came_all : arr' id = x.
Proof. unfold arr', x. rewrite Nat.eqb_refl. now rewrite (g_buffer _ _ _ G _ CB O). Qed.
Lemma came_kept : Good arr' out (with_in c id x).
Proof.
  destruct G as [g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11].
  constructor; cbn [with_in c_server c_name c_jobs c_started c_door c_in c_own c_rows c_gone c_dead]; auto; [exact came_row| |exact came_doored|congruence].
  intros j J K. rewrite part_same. destruct (Nat.eqb_spec id j) as [<-|N]; [exact came_all|]. unfold arr'. rewrite (proj2 (Nat.eqb_neq _ _) N), app_nil_r. exact (g5 _ J K).
Qed.
Lemma came_gone : Good arr' out (with_gone c id).
Proof.
  destruct G as [g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11].
  constructor; cbn [with_gone c_server c_name c_jobs c_started c_door c_in c_own c_rows c_gone c_dead]; auto; [exact came_row| |exact came_doored|congruence].
  intros j J K. unfold over3 in K. cbn [with_gone c_rows c_gone existsb] in K. rewrite !orb_false_iff in K. destruct K as (K1 & K2 & K3).
  unfold arr'. rewrite Nat.eqb_sym in K2. rewrite K2, app_nil_r. apply g5; [exact J|]. unfold over3. now rewrite K1, K3.
Qed.
Lemma came_answer r acts : r_id r = id -> good_row (serve3 (c_server c)) r -> (forall j, j <> id -> sent_by j acts = []) -> (c_server c = false -> forall j, sent_by j acts = []) ->
  (if c_server c then sent_by id acts = r_answered r /\ r_asked r = x /\ addressed (c_name c) (asked_events r) = true
   else r_answered r = x /\ exists o, In o (c_own c) /\ r_id r = o_id o /\ r_method r = ref3_method (fst (o_job o)) /\ r_asked r = o_wire o) ->
  Good arr' (fun j => out j ++ sent_by j acts) (with_row c r).
Proof.
  intros I Gr Q U H. destruct G as [g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11]. pose proof (not_over _ _ O) as F.
  constructor; cbn [with_row c_server c_name c_jobs c_started c_door c_in c_own c_rows c_gone c_dead]; auto; try congruence.
  - apply Forall_app. split; [exact g1|]. constructor; [exact Gr|constructor].
  - unfold ids in *. cbn [with_row c_rows]. rewrite map_app. cbn [map]. rewrite I. apply NoDup_app; [exact g2|constructor; [intros []|constructor]|].
    intros a Ia [<-|[]]. contradiction.
  - intros q Iq. apply in_app_or in Iq as [Iq|[<-|[]]].
    + assert (NE : r_id q <> id) by (intros Z; apply F; rewrite <- Z; now apply in_map). rewrite (Q _ NE), app_nil_r. exact (came_row _ Iq).
    + rewrite I. destruct (c_server c) eqn:V.
      * destruct H as (H1 & H2 & _). rewrite (g6 eq_refl _ CB F), H1. split; [reflexivity|]. exists []. rewrite app_nil_r, H2. exact came_all.
      * destruct H as (H1 & o & H2 & H3 & _ & H4). rewrite (U eq_refl), app_nil_r. destruct (g9 eq_refl St) as [_ W].
        split; [rewrite <- I, H3, H4; auto|]. exists []. rewrite app_nil_r, H1. exact came_all.
  - destruct (c_server c).
    + apply Forall_app. split; [exact g4|]. constructor; [tauto|constructor].
    + intros q Iq. apply in_app_or in Iq as [Iq|[<-|[]]]; [auto|tauto].
  - intros j J K. rewrite over_row, orb_false_iff in K. destruct K as [K1 K2]. rewrite I in K1. unfold arr'. rewrite K1, app_nil_r. auto.
  - intros V j J K. unfold ids in *. cbn [with_row c_rows] in K. rewrite map_app, in_app_iff in K. cbn [map In] in K. rewrite I in K. rewrite (Q j) by (intros ->; tauto).
    rewrite app_nil_r. apply g6; tauto.
  - exact came_doored.
  - intros _. destruct (mine_apart (c_server c)) as [M _]. rewrite Q, app_nil_r by (intros E; congruence). auto.
  - intros V _. destruct (g9 V St) as [W1 W2]. split; [exact W1|]. intros o Io. now rewrite (U V), app_nil_r, W2.
  - intros V j J K. now rewrite (U V), app_nil_r, g10.
Qed.
End Came.

Lemma request_good arr out c d c' acts : Good arr out c -> c_started c = true -> client_bidi (r3_sid d) = true -> request_step c d = Goes c' acts ->
  Good (fun j => arr j ++ (if r3_sid d =? j then r3_data d else [])) (fun j => out j ++ sent_by j acts) c' /\ same3 c c' /\ c_started c' = true.
Proof.
  intros G St CB E. assert (Q : forall c1, Good (fun j => arr j ++ (if r3_sid d =? j then r3_data d else [])) out c1 ->
    Good (fun j => arr j ++ (if r3_sid d =? j then r3_data d else [])) (fun j => out j ++ sent_by j []) c1).
  { intros c1. apply good_ext; [reflexivity|]. intros j. cbn. now rewrite app_nil_r. }
  assert (Q' : forall c1 k, Good (fun j => arr j ++ (if r3_sid d =? j then r3_data d else [])) out c1 ->
    Good (fun j => arr j ++ (if r3_sid d =? j then r3_data d else [])) (fun j => out j ++ sent_by j [H3Drop (r3_sid d) k]) c1) by (intros c1 k; exact (Q c1)).
  unfold request_step in E. cbv zeta in E. destruct (over3 c (r3_sid d)) eqn:O.
  { injection E as <- <-. split; [|split; [repeat split|exact St]]. apply Q. now apply came_over. }
  destruct (c_server c) eqn:V.
  - destruct (r3_fin d); [|injection E as <- <-; split; [apply Q; now apply came_kept|split; [repeat split|exact St]]].
    unfold serve_step in E. destruct (heard _ _) as [[[fs q] ps]|] eqn:H; [|discriminate]. cbv zeta in E.
    assert (No : forall k, Goes (with_gone c (r3_sid d)) [H3Drop (r3_sid d) k] = Goes c' acts -> Good (fun j => arr j ++ (if r3_sid d =? j then r3_data d else [])) (fun j => out j ++ sent_by j acts) c' /\ same3 c c' /\ c_started c' = true).
    { intros k [= <- <-]. split; [apply Q'; now apply came_gone|split; [repeat split|exact St]]. }
    destruct (part3 _ q) as [[|]|]; [|exact (No _ E)|discriminate].
    destruct (_ && _) eqn:K; [|exact (No _ E)]. apply andb_true_iff in K as [K _]. destruct (answer3 _ _) as [w|]; [|exact (No _ E)].
    destruct (row_ok _ _) eqn:R; [|exact (No _ E)]. injection E as <- <-. split; [|split; [repeat split|exact St]].
    apply came_answer; auto; rewrite ?V; auto; try discriminate.
    + intros j N. cbn. now rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym N)).
    + cbn [sent_by flat_map r_answered r_asked]. rewrite Nat.eqb_refl, app_nil_r. split; [reflexivity|]. split; [reflexivity|].
      unfold asked_events. cbn [r_id r_asked]. now rewrite H.
  - destruct (find _ _) as [o|] eqn:F; [|discriminate]. apply find_some in F as [Io F]. apply Nat.eqb_eq in F.
    destruct (r3_fin d); [|injection E as <- <-; split; [apply Q; now apply came_kept|split; [repeat split|exact St]]].
    unfold take_step in E. cbv zeta in E. destruct (heard _ _) as [[[fs a] ps]|] eqn:H; [|discriminate].
    destruct (part3 _ a); [|discriminate]. destruct (reply_ok _ _); [|discriminate]. destruct (_ && _) eqn:R; [|discriminate]. apply andb_true_iff in R as [_ R]. injection E as <- <-.
    split; [|split; [repeat split|exact St]]. apply came_answer; auto; rewrite ?V; auto; try (intros; apply sent_give).
    cbn [r_id r_method r_asked r_answered]. split; [reflexivity|]. exists o. auto.
Qed.

(** *** Opening the requests *)
Lemma prepared name jobs : forall n own, prepare name n jobs = Some own ->
  Forall2 (fun j o => o_job o = j /\ ref3_request (fst j) name (snd j) = Some (o_wire o) /\ request_stream (o_id o) = true /\
    exists fs q ps, heard (o_id o) (o_wire o) = Some (fs,q,ps) /\ request_ok (ref3_method (fst j)) q = true /\ contents q = snd j /\
      aimed (ref3_method (fst j)) (HFUri.B "https") name (HFUri.B "/") (head3 q) = true) jobs own /\
  NoDup (map o_id own) /\ (forall o, In o own -> number AtClient Bidi n <= o_id o) /\ map o_id own = map (number AtClient Bidi) (seq n (length jobs)).
Proof.
  induction jobs as [|[post body] l IH]; intros n own E; cbn [prepare] in E.
  - injection E as <-. repeat split; try constructor. intros o [].
  - destruct (ref3_request _ _ _) as [u|] eqn:R; [|discriminate]. destruct (heard _ u) as [[[fs q] ps]|] eqn:H; [|discriminate].
    destruct (_ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[K1 K2] K3] K4]. apply bytes_eqb_eq in K3.
    destruct (prepare _ _ _) as [own'|] eqn:P; [|discriminate]. injection E as <-. destruct (IH _ _ P) as (A & B & C & D).
    split; [constructor; [|exact A]|split; [|split]].
    + cbn [o_job o_wire o_id fst snd]. split; [reflexivity|]. split; [exact R|]. split; [exact K1|]. exists fs,q,ps. auto.
    + cbn [map o_id]. constructor; [|exact B]. intros I. apply in_map_iff in I as (o & E & I). specialize (C _ I). unfold number in *. lia.
    + intros o [<-|I]; [cbn; lia|]. specialize (C _ I). unfold number in *. lia.
    + cbn [map o_id length seq]. now rewrite D.
Qed.
Lemma sent_by_app id a b : sent_by id (a ++ b) = sent_by id a ++ sent_by id b.
Proof. apply flat_map_app. Qed.
Lemma sent_none id own f fin : ~ In id (map o_id own) -> sent_by id (map (fun o => H3Send (o_id o) (f o) fin) own) = [].
Proof.
  induction own as [|o own IH]; intros N; [reflexivity|]. cbn [map In] in N. cbn [map sent_by flat_map].
  rewrite (proj2 (Nat.eqb_neq _ _)) by tauto. apply IH. tauto.
Qed.
Lemma sent_one own f fin : NoDup (map o_id own) -> forall o, In o own -> sent_by (o_id o) (map (fun o => H3Send (o_id o) (f o) fin) own) = f o.
Proof.
  induction own as [|p own IH]; intros N o []; cbn [map] in N; inversion N as [|? ? X Y]; subst; cbn [map sent_by flat_map].
  - rewrite Nat.eqb_refl. fold (sent_by (o_id o) (map (fun o => H3Send (o_id o) (f o) fin) own)). rewrite sent_none by exact X. apply app_nil_r.
  - rewrite (proj2 (Nat.eqb_neq _ _)); [now apply IH|]. intros E. apply X. rewrite E. now apply in_map.
Qed.
Lemma sends_wire own o : NoDup (map o_id own) -> In o own -> sent_by (o_id o) (sends own) = o_wire o.
Proof.
  intros N I. unfold sends. rewrite sent_by_app, (sent_one own (fun o => firstn (half o) (o_wire o)) false N o I), <- map_rev.
  rewrite (sent_one (rev own) (fun o => skipn (half o) (o_wire o)) true).
  - apply firstn_skipn.
  - rewrite map_rev. now apply NoDup_rev.
  - now apply -> in_rev.
Qed.
Lemma sends_other own id : ~ In id (map o_id own) -> sent_by id (sends own) = [].
Proof.
  intros N. unfold sends. rewrite sent_by_app, <- map_rev, sent_none by exact N. apply sent_none. rewrite map_rev. intros I. apply N. now apply in_rev.
Qed.
Lemma own_bidi name n jobs own id : prepare name n jobs = Some own -> In id (map o_id own) -> client_bidi id = true.
Proof.
  intros P I. destruct (prepared _ _ _ _ P) as (_ & _ & _ & D). rewrite D in I. apply in_map_iff in I as (k & <- & _).
  unfold client_bidi. rewrite classified. reflexivity.
Qed.

Lemma begin_good arr out c c' acts : Good arr out c -> c_started c = false -> begin3 c = Goes c' acts ->
  Good arr (fun id => out id ++ sent_by id acts) c' /\ same3 c c' /\ c_started c' = true.
Proof.
  intros [g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11] S E. destruct (g11 S) as (A & B & C & D & F). destruct (mine_apart (c_server c)) as [M1 M2].
  assert (He : forall l, sent_by (my_control (c_server c)) (H3Send (my_control (c_server c)) ref3_control false :: l) = ref3_control ++ sent_by (my_control (c_server c)) l)
    by (intros l; cbn [sent_by flat_map]; now rewrite Nat.eqb_refl).
  assert (Ho : forall id l, client_bidi id = true -> sent_by id (H3Send (my_control (c_server c)) ref3_control false :: l) = sent_by id l).
  { intros id l K. cbn [sent_by flat_map]. rewrite (proj2 (Nat.eqb_neq _ _)) by (intros <-; congruence). reflexivity. }
  unfold begin3 in E. cbv zeta in E. destruct (c_server c) eqn:V.
  - injection E as <- <-. split; [|split; [repeat split; cbn; congruence|reflexivity]].
    constructor; cbn [c_server c_name c_jobs c_started c_door c_in c_own c_rows c_gone c_dead]; try discriminate; rewrite ?A; auto.
    + constructor.
    + intros r [].
    + intros id _ _. now rewrite C, D.
    + intros _ id K _. now rewrite (Ho _ [] K), F.
    + intros _. now rewrite He, F, app_nil_r.
  - destruct (prepare _ _ _) as [[|o l]|] eqn:P; try discriminate. injection E as <- <-. destruct (prepared _ _ _ _ P) as (_ & P2 & _ & _).
    set (own := o :: l) in *. split; [|split; [repeat split; cbn; congruence|reflexivity]].
    constructor; cbn [c_server c_name c_jobs c_started c_door c_in c_own c_rows c_gone c_dead]; try discriminate; rewrite ?A; auto.
    + constructor.
    + intros r [].
    + intros r [].
    + intros id _ _. now rewrite C, D.
    + intros _. rewrite He, sends_other, F, app_nil_r; [reflexivity|]. intros I. rewrite (own_bidi _ _ _ _ _ P I) in M1. discriminate.
    + intros _ _. split; [exact P|]. intros q I. rewrite Ho by (eapply own_bidi; [exact P|now apply in_map]). now rewrite F, (sends_wire _ _ P2 I).
    + intros _ id K N. now rewrite (Ho _ _ K), F, sends_other.
Qed.

(** ** One step *)
Lemma door_good arr out c id data dr : Good arr out c -> c_started c = true -> identifiers (opposite (side3 (c_server c))) Uni id ->
  doored (side3 (c_server c)) (fun j => arr j ++ (if id =? j then data else [])) dr -> Good (fun j => arr j ++ (if id =? j then data else [])) out (with_door c dr).
Proof.
  intros [g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11] S N D.
  constructor; cbn [with_door c_server c_name c_jobs c_started c_door c_in c_own c_rows c_gone c_dead]; auto; [| |congruence].
  - intros r I. specialize (g3 _ I). destruct (c_server c); destruct g3 as [X (z & Z)]; (split; [exact X|]); rewrite Z, <- app_assoc; eauto.
  - intros j J K. destruct (Nat.eqb_spec id j) as [<-|]; [destruct (bidi_not_uni _ _ J N)|]. rewrite app_nil_r. exact (g5 _ J K).
Qed.
Lemma came_quiet id e : (forall d, e = H3Came d -> r3_sid d <> id) -> came_in id e = [].
Proof. destruct e as [p|d|i k|i k|]; intros H; try reflexivity. cbn. now rewrite (proj2 (Nat.eqb_neq _ _) (H _ eq_refl)). Qed.
Theorem step_good arr out c e c' acts : Good arr out c -> conn3_step c e = Goes c' acts ->
  Good (fun id => arr id ++ came_in id e) (fun id => out id ++ sent_by id acts) c' /\ same3 c c' /\ c_started c' = true.
Proof.
  intros G E. unfold conn3_step in E. cbv zeta in E. destruct (c_started c) eqn:S; cbn [negb] in E.
  - assert (Nil : forall c1 a, (forall j, came_in j e = []) -> (forall j, sent_by j a = []) -> Good arr out c1 -> Good (fun id => arr id ++ came_in id e) (fun id => out id ++ sent_by id a) c1).
    { intros c1 a A B. apply good_ext; intros j; rewrite ?A, ?B; now rewrite app_nil_r. }
    assert (Gone : forall id, client_bidi id = true -> over3 c id = false -> Good arr out (with_gone c id)).
    { intros id CB O. eapply good_ext; [| |exact (came_gone arr out c id [] G CB S)]; [|reflexivity]. intros j. cbn beta. destruct (id =? j); apply app_nil_r. }
    destruct e as [p|d|id k|id k|]; try discriminate.
    + destruct (peer_uni _ _) eqn:U.
      * apply peer_uni_ok in U. pose proof (uni_right _ _ _ _ (r3_data d) (r3_fin d) (g_door _ _ _ G) U) as R. destruct (uni_step _ _ _ _ _) as [dr|b]; [|discriminate].
        destruct (disowns _); [discriminate|]. injection E as <- <-. destruct R as [R _]. split; [|split; [repeat split|exact S]].
        eapply good_ext; [| |exact (door_good _ _ _ _ _ _ G S U R)]; intros j; [reflexivity|cbn; now rewrite app_nil_r].
      * destruct (client_bidi _) eqn:CB; [exact (request_good _ _ _ _ _ _ G S CB E)|]. destruct (_ && _); discriminate.
    + destruct (peer_uni _ _); [destruct (uni_reset _ _); [discriminate|]; injection E as <- <-; split; [now apply Nil|split; [repeat split|exact S]]|].
      destruct (client_bidi _) eqn:CB; [|destruct (_ && _); discriminate]. destruct (over3 c id) eqn:O; [injection E as <- <-; split; [now apply Nil|split; [repeat split|exact S]]|].
      destruct (c_server c); [|discriminate]. injection E as <- <-. split; [|split; [repeat split|exact S]]. apply Nil; auto.
    + destruct (_ =? _); [discriminate|]. destruct (_ && _) eqn:Q; injection E as <- <-; (split; [|split; [repeat split|exact S]]); [|now apply Nil].
      rewrite !andb_true_iff in Q. destruct Q as [[_ CB] O]. apply negb_true_iff in O. apply Nil; auto.
  - destruct e as [p|d|id k|id k|]; try discriminate. destruct (bytes_eqb _ _); [|discriminate].
    destruct (begin_good _ _ _ _ _ G S E) as (A & B & C). split; [|auto]. eapply good_ext; [| |exact A]; intros j; [cbn; now rewrite app_nil_r|reflexivity].
Qed.

(** ** Whole runs *)
Lemma sent_snoc id t e a : sent id (t ++ [(e,a)]) = sent id t ++ sent_by id a.
Proof. unfold sent. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma arrived_snoc id t e a : arrived id (t ++ [(e,a)]) = arrived id t ++ came_in id e.
Proof. unfold arrived. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma sent_closing id w : sent_by id (closing w) = []. Proof. destruct w; reflexivity. Qed.

(** What stays true after the connection has been given up. *)
Record Kept3 (arr out : nat -> bytes) c : Prop := {
  k_rows : Forall (good_row (serve3 (c_server c))) (c_rows c);
  k_once : NoDup (ids c);
  k_row : forall r, In r (c_rows c) -> if c_server c
    then out (r_id r) = r_answered r /\ exists z, arr (r_id r) = r_asked r ++ z
    else out (r_id r) = r_asked r /\ exists z, arr (r_id r) = r_answered r ++ z;
  k_named : if c_server c then Forall (fun r => addressed (c_name c) (asked_events r) = true) (c_rows c)
    else forall r, In r (c_rows c) -> exists o, In o (c_own c) /\ r_id r = o_id o /\ r_method r = ref3_method (fst (o_job o)) /\ r_asked r = o_wire o;
  k_silent : c_server c = true -> forall id, client_bidi id = true -> ~ In id (ids c) -> out id = [];
  k_mine : c_started c = true -> out (my_control (c_server c)) = ref3_control;
  k_own : c_server c = false -> c_started c = true -> prepare (c_name c) 0 (c_jobs c) = Some (c_own c) /\ forall o, In o (c_own c) -> out (o_id o) = o_wire o;
  k_else : c_server c = false -> forall id, client_bidi id = true -> ~ In id (map o_id (c_own c)) -> out id = [];
  k_start : c_started c = false -> c_rows c = [] /\ forall id, out id = [] }.
Lemma good_kept arr out c : Good arr out c -> Kept3 arr out c.
Proof. intros [g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11]. constructor; auto. intros S. destruct (g11 S) as (A & _ & _ & _ & B). auto. Qed.
Lemma kept_more arr out arr' out' c c' : (forall id, exists z, arr' id = arr id ++ z) -> (forall id, out' id = out id) ->
  c_server c' = c_server c /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c /\ c_started c' = c_started c /\ c_own c' = c_own c /\ c_rows c' = c_rows c ->
  Kept3 arr out c -> Kept3 arr' out' c'.
Proof.
  intros A O (E1 & E2 & E3 & E4 & E5 & E6) [k1 k2 k3 k4 k5 k6 k7 k8 k9].
  constructor; unfold ids in *; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6; auto; try (intros; rewrite ?O; auto; fail).
  - intros r I. specialize (k3 _ I). rewrite O. destruct (A (r_id r)) as [w ->]. destruct (c_server c); destruct k3 as [X (z & Z)]; (split; [exact X|]); rewrite Z, <- app_assoc; eauto.
  - intros V S. destruct (k7 V S) as [X Y]. split; [exact X|]. intros o I. rewrite O. auto.
  - intros S. destruct (k9 S) as [X Y]. split; [exact X|]. intros id. now rewrite O.
Qed.
Lemma open_good server name jobs : Good (fun _ => []) (fun _ => []) (conn3_open server name jobs).
Proof.
  constructor; cbn; try discriminate; auto; try (now constructor); try (intros r []; fail).
  - destruct server; [constructor|intros r []].
  - constructor; cbn; try (intros id k []; fail); auto; [constructor|]. intros id _ _. split; [reflexivity|]. intros k r H. discriminate.
Qed.
Theorem run3_state server name jobs t c : runs3 (conn3_open server name jobs) t c ->
  Kept3 (fun id => arrived id t) (fun id => sent id t) c /\ c_server c = server /\ c_name c = name /\ c_jobs c = jobs /\
  (c_dead c = false -> Good (fun id => arrived id t) (fun id => sent id t) c).
Proof.
  intros R. induction R as [|t c e R (K & S & N & J & L)].
  - pose proof (open_good server name jobs) as G. split; [exact (good_kept _ _ _ G)|]. do 3 (split; [reflexivity|]). intros _. exact G.
  - assert (M : forall a, forall id, exists z, arrived id (t ++ [(e,a)]) = arrived id t ++ z) by (intros a id; exists (came_in id e); apply arrived_snoc).
    unfold conn3_did. destruct (c_dead c) eqn:D.
    + cbn [fst snd]. split; [|do 3 (split; [assumption|]); congruence]. eapply kept_more; [apply M| | |exact K]; [|repeat split]. intros id. rewrite sent_snoc. apply app_nil_r.
    + destruct (conn3_step c e) as [c' a|w] eqn:E; cbn [fst snd].
      * destruct (step_good _ _ _ _ _ _ (L eq_refl) E) as (G & (X1 & X2 & X3 & X4) & _).
        assert (G' : Good (fun id => arrived id (t ++ [(e,a)])) (fun id => sent id (t ++ [(e,a)])) c').
        { eapply good_ext; [| |exact G]; intros id; cbn beta; now rewrite ?arrived_snoc, ?sent_snoc. }
        split; [exact (good_kept _ _ _ G')|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. intros _. exact G'.
      * split; [|do 3 (split; [assumption|]); discriminate]. eapply kept_more; [apply M| | |exact K]; [|repeat split]. intros id. rewrite sent_snoc, sent_closing. apply app_nil_r.
Qed.
