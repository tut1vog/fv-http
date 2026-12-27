(** One HTTP/3 connection as a controller over QUIC. The transport names
    streams and delivers octets in order; which stream may carry what, when
    a request may go out and what answers it is decided here. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Exec.
From FvHttp Require Import Bytes Grammar Spec Response HFUri H3Stream2 HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Fields HFH3Frames
  HFH3Transport HFH3Audit HFH3Session RefH2 RefH3 RefMuxPolicy RefH3Message RefH3Audit.
Import ListNotations String.StringSyntax.

Inductive event3 := H3Begin (protocol : bytes) | H3Came (d : ref3_delivery) | H3Ends.
Inductive action3 := H3Send (id : nat) (b : bytes) (fin : bool) | H3Give (answers : list bytes) | H3Close (code : nat).
(** H3_NO_ERROR when all answers are in, H3_GENERAL_PROTOCOL_ERROR for
    everything the controller does not accept. *)
Definition finished_code := 256.
Definition fault_code := 257.

Definition job3 := (bool * bytes)%type.
Record own3 := Own { o_id : nat; o_job : job3; o_wire : bytes }.
Record conn3 := Conn3 {
  c_server : bool; c_name : bytes; c_jobs : list job3;
  c_started : bool; c_ready : bool; c_ctl : bytes; c_early : list ref3_delivery;
  c_mux : ref3_mux; c_own : list own3; c_rows : list row; c_dead : bool }.
Definition conn3_open server name jobs := Conn3 server name jobs false false [] [] ref3_empty [] [] false.

Definition side3 (server : bool) := if server then AtServer else AtClient.
Definition my_control server := number (side3 server) Uni 0.
Definition peer_control server := number (opposite (side3 server)) Uni 0.

(** The service of the origin, on methods and contents. A client takes
    whatever a well-formed answer says. *)
Definition serve3 (server : bool) (m asked answered : bytes) :=
  negb server || (if bytes_eqb m (ref3_method true) then bytes_eqb answered asked
                  else bytes_eqb m (ref3_method false) && bytes_eqb answered (HFUri.B "REF")).
Definition addressed name (es : list event) :=
  match es with
  | Headers h :: _ => Exec.bytes_list_eqb (field_values authority_name h) [name] && Exec.bytes_list_eqb (field_values scheme_name h) [HFUri.B "https"]
  | _ => false end.
(** The method of a request for this server, by its own https URI. *)
Definition named name (es : list event) :=
  if addressed name es then
    match es with Headers h :: _ => match field_values method_name h with [m] => Some m | _ => None end | _ => None end
  else None.
Definition taken rows id := existsb (fun r => r_id r =? id) rows.
Definition seen_by c d := match ref3_buffer (c_mux c) (r3_sid d) with Some pre => pre ++ r3_data d | None => [] end.
Definition with_mux c m := Conn3 (c_server c) (c_name c) (c_jobs c) (c_started c) (c_ready c) (c_ctl c) (c_early c) m (c_own c) (c_rows c) (c_dead c).
Definition with_row c m r := Conn3 (c_server c) (c_name c) (c_jobs c) (c_started c) (c_ready c) (c_ctl c) (c_early c) m (c_own c) (c_rows c ++ [r]) (c_dead c).
Definition answers3 own rows := h2_map (fun o => option_map r_content (find (fun r => r_id r =? o_id o) rows)) own.

Definition request_step c d : option (conn3 * list action3) :=
  let id := r3_sid d in
  let '(m,act) := scoped_step (c_server c) (c_name c) (c_mux c) id (r3_data d) (r3_fin d) in
  if taken (c_rows c) id then None else
  if c_server c then
    match act with
    | H3Wait => Some (with_mux c m, [])
    | H3Write w =>
        match heard id (seen_by c d), heard id w with
        | Some (_,q,_), Some (_,a,_) =>
            match named (c_name c) q with
            | Some meth => let r := Row id meth (seen_by c d) w (contents a) in
                if row_ok (serve3 true) r then Some (with_row c m r, [H3Send id w true]) else None
            | None => None end
        | _,_ => None end
    | _ => None end
  else
    match find (fun o => o_id o =? id) (c_own c) with
    | None => None
    | Some o =>
      match act with
      | H3Wait => Some (with_mux c m, [])
      | H3Done b => let r := Row id (ref3_method (fst (o_job o))) (o_wire o) (seen_by c d) b in
          if row_ok (serve3 false) r then
            let c' := with_row c m r in
            Some (c', if length (c_rows c') =? length (c_own c) then
                        match answers3 (c_own c) (c_rows c') with Some bs => [H3Give bs; H3Close finished_code] | None => [H3Close fault_code] end else [])
          else None
      | _ => None end
    end.

(** Requests go out on streams 0, 4, ... First a part of each, then the
    ends in the other order. *)
Fixpoint prepare name n (jobs : list job3) : option (list own3) :=
  match jobs with
  | [] => Some []
  | (post,body) :: l =>
      let id := number AtClient Bidi n in
      match ref3_request post name body with
      | Some u =>
          match heard id u with
          | Some (_,q,_) =>
              if request_stream id && request_ok (ref3_method post) q && bytes_eqb (contents q) body
              then option_map (cons (Own id (post,body) u)) (prepare name (S n) l) else None
          | None => None end
      | None => None end
  end.
Definition half (o : own3) := Nat.div (length (o_wire o)) 2.
Definition sends own :=
  map (fun o => H3Send (o_id o) (firstn (half o) (o_wire o)) false) own ++
  rev (map (fun o => H3Send (o_id o) (skipn (half o) (o_wire o)) true) own).

Fixpoint catch_up c (ds : list ref3_delivery) : option (conn3 * list action3) :=
  match ds with
  | [] => Some (c,[])
  | d :: l => match request_step c d with
              | Some (c',a) => option_map (fun p => (fst p, a ++ snd p)) (catch_up c' l)
              | None => None end
  end.
Definition greeted c x : option (conn3 * list action3) :=
  let c' := Conn3 (c_server c) (c_name c) (c_jobs c) true true x [] (c_mux c) (c_own c) (c_rows c) false in
  if c_server c then catch_up c' (c_early c)
  else match c_early c, prepare (c_name c) 0 (c_jobs c) with
       | [], Some (o :: l) => Some (Conn3 false (c_name c) (c_jobs c) true true x [] (c_mux c) (o :: l) (c_rows c) false, sends (o :: l))
       | _,_ => None end.

Definition conn3_step c e : option (conn3 * list action3) :=
  match e with
  | H3Ends => None
  | H3Begin p =>
      if bytes_eqb p alpn_h3 && negb (c_started c)
      then Some (Conn3 (c_server c) (c_name c) (c_jobs c) true false [] [] (c_mux c) (c_own c) (c_rows c) false, [H3Send (my_control (c_server c)) ref3_control false])
      else None
  | H3Came d =>
      if negb (c_started c) then None else
      if r3_sid d =? peer_control (c_server c) then
        let x := c_ctl c ++ r3_data d in
        if r3_fin d then None                       (* the control stream never ends *)
        else if ref3_control_ok x then
          if c_ready c then Some (c,[]) else greeted c x
        else if negb (c_ready c) && bytes_eqb x (firstn (length x) ref3_control)
        then Some (Conn3 (c_server c) (c_name c) (c_jobs c) true false x (c_early c) (c_mux c) (c_own c) (c_rows c) false, [])
        else None
      else if client_bidi (r3_sid d) then
        if c_ready c then request_step c d
        else Some (Conn3 (c_server c) (c_name c) (c_jobs c) true false (c_ctl c) (c_early c ++ [d]) (c_mux c) (c_own c) (c_rows c) false, [])
      else None
  end.
Definition kill c := Conn3 (c_server c) (c_name c) (c_jobs c) (c_started c) (c_ready c) (c_ctl c) [] [] (c_own c) (c_rows c) true.
Definition conn3_did c e : conn3 * list action3 :=
  if c_dead c then (c,[]) else match conn3_step c e with Some p => p | None => (kill c, [H3Close fault_code]) end.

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

(** [arr] and [out] are the octets of each stream so far; [pend] are
    deliveries that have arrived and are not yet looked at. *)
Record Good (arr out : nat -> bytes) (pend : list ref3_delivery) c : Prop := {
  g_rows : Forall (good_row (serve3 (c_server c))) (c_rows c);
  g_once : NoDup (map r_id (c_rows c));
  g_row : forall r, In r (c_rows c) -> if c_server c
    then out (r_id r) = r_answered r /\ exists z, arr (r_id r) = r_asked r ++ z
    else out (r_id r) = r_asked r /\ exists z, arr (r_id r) = r_answered r ++ z;
  g_buffer : forall id, client_bidi id = true -> ~ In id (map r_id (c_rows c)) ->
    exists pre, ref3_buffer (c_mux c) id = Some pre /\ arr id = pre ++ ref3_prefix id pend;
  g_silent : c_server c = true -> forall id, client_bidi id = true -> ~ In id (map r_id (c_rows c)) -> out id = [];
  g_own : c_server c = false -> forall o, In o (c_own c) -> out (o_id o) = o_wire o /\ ref3_request (fst (o_job o)) (c_name c) (snd (o_job o)) = Some (o_wire o) }.

Lemma not_taken rows id : taken rows id = false -> ~ In id (map r_id rows).
Proof.
  unfold taken. intros T I. apply in_map_iff in I as (r & E & I). assert (X : existsb (fun r => r_id r =? id) rows = true).
  { apply existsb_exists. exists r. split; [exact I|now apply Nat.eqb_eq]. } congruence.
Qed.
Lemma scoped_state_is server a st i data fin m act : scoped_step server a st i data fin = (m,act) ->
  m = fst (ref3_step server st i data fin).
Proof. intros E. rewrite <- (scoped_state server a). now rewrite E. Qed.
Lemma scoped_wait server a st i data fin m : scoped_step server a st i data fin = (m,H3Wait) ->
  fin = false /\ client_bidi i = true /\ exists pre, ref3_buffer st i = Some pre /\ ref3_buffer m i = Some (pre ++ data).
Proof.
  unfold scoped_step, ref3_step. destruct (client_bidi i); [|discriminate]. destruct (ref3_buffer st i) as [pre|]; [|discriminate].
  destruct fin.
  - unfold ref3_finish. destruct server; [destruct (ref3_read _) as [q|]; [destruct (ref3_answer q)|]; try discriminate; destruct (destination_ok _ _ _ _); discriminate|].
    destruct (ref3_result _); discriminate.
  - intros [= <-]. split; [reflexivity|]. split; [reflexivity|]. exists pre. split; [reflexivity|apply ref3_updated].
Qed.
Lemma step_elsewhere server a st i data fin m act j : scoped_step server a st i data fin = (m,act) -> i <> j -> ref3_buffer m j = ref3_buffer st j.
Proof. intros E N. rewrite (scoped_state_is _ _ _ _ _ _ _ _ E). now apply ref3_isolation. Qed.
Lemma prefix_cons id d l : ref3_prefix id (d :: l) = (if r3_sid d =? id then r3_data d else []) ++ ref3_prefix id l.
Proof. unfold ref3_prefix, ref3_parts. cbn [filter]. now destruct (r3_sid d =? id). Qed.
Lemma prefix_snoc id d l : ref3_prefix id (l ++ [d]) = ref3_prefix id l ++ (if r3_sid d =? id then r3_data d else []).
Proof. unfold ref3_prefix, ref3_parts. rewrite filter_app, map_app, concat_app. cbn [filter]. destruct (r3_sid d =? id); cbn; now rewrite ?app_nil_r. Qed.
Lemma sent_give id c l : sent_by id (if (c : bool) then match l with Some bs => [H3Give bs; H3Close finished_code] | None => [H3Close fault_code] end else []) = [].
Proof. destruct c, l; reflexivity. Qed.

Lemma request_good arr out d pend c c' acts : client_bidi (r3_sid d) = true -> Good arr out (d :: pend) c -> request_step c d = Some (c',acts) ->
  Good arr (fun id => out id ++ sent_by id acts) pend c' /\ c_server c' = c_server c /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c /\
    c_own c' = c_own c /\ c_ready c' = c_ready c /\ c_started c' = c_started c /\ c_early c' = c_early c /\ c_ctl c' = c_ctl c /\ c_dead c' = c_dead c.
Proof.
  intros CB [Gr Go Gw Gb Gs Gn] E. unfold request_step in E. destruct (scoped_step _ _ _ _ _ _) as [m act] eqn:S.
  destruct (taken _ _) eqn:T; [discriminate|]. pose proof (not_taken _ _ T) as F.
  destruct (Gb _ CB F) as (pre & B1 & B2). rewrite prefix_cons, Nat.eqb_refl in B2.
  assert (X : seen_by c d = pre ++ r3_data d) by (unfold seen_by; now rewrite B1).
  assert (W : act = H3Wait -> Good arr (fun id => out id ++ sent_by id []) pend (with_mux c m)).
  { intros ->. destruct (scoped_wait _ _ _ _ _ _ _ S) as (_ & _ & p & P1 & P2). rewrite B1 in P1. injection P1 as <-.
    constructor; cbn [with_mux c_server c_rows c_own c_name c_mux]; auto.
    - intros r I. specialize (Gw _ I). destruct (c_server c); destruct Gw as [A Z]; (split; [cbn; now rewrite app_nil_r|exact Z]).
    - intros id C N. destruct (Nat.eq_dec (r3_sid d) id) as [<-|NE].
      + exists (pre ++ r3_data d). split; [exact P2|]. now rewrite <- app_assoc.
      + destruct (Gb _ C N) as (q & Q1 & Q2). exists q. rewrite (step_elsewhere _ _ _ _ _ _ _ _ _ S NE). split; [exact Q1|].
        rewrite prefix_cons, (proj2 (Nat.eqb_neq _ _) NE) in Q2. exact Q2.
    - intros V id C N. cbn. rewrite app_nil_r. auto.
    - intros V o I. destruct (Gn V o I). cbn. rewrite app_nil_r. auto. }
  assert (R : forall r ac, r_id r = r3_sid d -> good_row (serve3 (c_server c)) r ->
     (forall id, id <> r3_sid d -> sent_by id ac = []) -> (c_server c = false -> forall id, sent_by id ac = []) ->
     (if c_server c then out (r_id r) ++ sent_by (r_id r) ac = r_answered r /\ r_asked r = seen_by c d
      else out (r_id r) ++ sent_by (r_id r) ac = r_asked r /\ r_answered r = seen_by c d) ->
     Good arr (fun id => out id ++ sent_by id ac) pend (with_row c m r)).
  { intros r ac I G Q U O. constructor; cbn [with_row c_server c_rows c_own c_name c_mux].
    - apply Forall_app. split; [exact Gr|]. constructor; [exact G|constructor].
    - rewrite map_app. cbn [map]. rewrite I. apply NoDup_app; [exact Go|constructor; [intros []|constructor]|].
      intros a Ia [<-|[]]. contradiction.
    - intros q Iq. apply in_app_or in Iq as [Iq|[<-|[]]].
      + assert (NE : r_id q <> r3_sid d) by (intros Z; apply F; rewrite <- Z; now apply in_map).
        rewrite (Q _ NE), app_nil_r. exact (Gw _ Iq).
      + destruct (c_server c); destruct O as [O1 O2]; (split; [exact O1|]); exists (ref3_prefix (r3_sid d) pend); rewrite O2, X, I, B2; now rewrite app_assoc.
    - intros id C N. rewrite map_app, in_app_iff in N. cbn [map In] in N. rewrite I in N.
      assert (NE : r3_sid d <> id) by tauto. destruct (Gb _ C ltac:(tauto)) as (q & Q1 & Q2). exists q.
      rewrite (step_elsewhere _ _ _ _ _ _ _ _ _ S NE). split; [exact Q1|]. rewrite prefix_cons, (proj2 (Nat.eqb_neq _ _) NE) in Q2. exact Q2.
    - intros V id C N. rewrite map_app, in_app_iff in N. cbn [map In] in N. rewrite I in N. rewrite (Q id) by (intros ->; tauto).
      rewrite app_nil_r. apply Gs; tauto.
    - intros V o Io. destruct (Gn V o Io) as [O1 O2]. split; [|exact O2]. now rewrite (U V), app_nil_r. }
  assert (Z0 : forall m1, c_server (with_mux c m1) = c_server c /\ c_name (with_mux c m1) = c_name c /\ c_jobs (with_mux c m1) = c_jobs c /\
    c_own (with_mux c m1) = c_own c /\ c_ready (with_mux c m1) = c_ready c /\ c_started (with_mux c m1) = c_started c /\ c_early (with_mux c m1) = c_early c /\ c_ctl (with_mux c m1) = c_ctl c /\ c_dead (with_mux c m1) = c_dead c) by (intros; repeat split).
  assert (Z1 : forall m1 r1, c_server (with_row c m1 r1) = c_server c /\ c_name (with_row c m1 r1) = c_name c /\ c_jobs (with_row c m1 r1) = c_jobs c /\
    c_own (with_row c m1 r1) = c_own c /\ c_ready (with_row c m1 r1) = c_ready c /\ c_started (with_row c m1 r1) = c_started c /\ c_early (with_row c m1 r1) = c_early c /\ c_ctl (with_row c m1 r1) = c_ctl c /\ c_dead (with_row c m1 r1) = c_dead c) by (intros; repeat split).
  destruct (c_server c) eqn:V.
  - destruct act as [|w|b|]; try discriminate.
    + injection E as <- <-. split; [exact (W eq_refl)|]. apply Z0.
    + destruct (heard _ (seen_by c d)) as [[[f1 q] p1]|]; [|discriminate]. destruct (heard _ w) as [[[f2 a] p2]|]; [|discriminate].
      destruct (named _ q) as [meth|]; [|discriminate]. cbv zeta in E. destruct (row_ok _ _) eqn:K; [|discriminate]. injection E as <- <-.
      split; [|apply Z1]. apply R; try reflexivity; [exact K| |discriminate|].
      * intros id N. cbn. now rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym N)).
      * cbn [r_id r_asked r_answered sent_by flat_map]. rewrite Nat.eqb_refl, (Gs eq_refl _ CB F), app_nil_r. split; reflexivity.
  - destruct (find _ _) as [o|] eqn:Q; [|discriminate]. apply find_some in Q as [Io Q]. apply Nat.eqb_eq in Q.
    destruct act as [|w|b|]; try discriminate.
    + injection E as <- <-. split; [exact (W eq_refl)|]. apply Z0.
    + cbv zeta in E. destruct (row_ok _ _) eqn:K; [|discriminate]. injection E as <- <-.
      split; [|apply Z1]. apply R; try reflexivity; [exact K|intros; apply sent_give|intros; apply sent_give|].
      cbn [r_id r_asked r_answered]. rewrite sent_give, app_nil_r, <- Q. split; [exact (proj1 (Gn eq_refl _ Io))|reflexivity].
Qed.
Lemma request_quiet c d c' acts id : request_step c d = Some (c',acts) -> id <> r3_sid d -> sent_by id acts = [].
Proof.
  unfold request_step. destruct (scoped_step _ _ _ _ _ _) as [m act]. destruct (taken _ _); [discriminate|]. intros E N.
  destruct (c_server c).
  - destruct act as [|w|b|]; try discriminate; [now injection E as _ <-|].
    destruct (heard _ (seen_by c d)) as [[[f1 q] p1]|]; [|discriminate]. destruct (heard _ w) as [[[f2 a] p2]|]; [|discriminate].
    destruct (named _ q); [|discriminate]. cbv zeta in E. destruct (row_ok _ _); [|discriminate]. injection E as _ <-.
    cbn. now rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym N)).
  - destruct (find _ _); [|discriminate]. destruct act; try discriminate; [now injection E as _ <-|].
    cbv zeta in E. destruct (row_ok _ _); [|discriminate]. injection E as _ <-. apply sent_give.
Qed.
Lemma sent_by_app id a b : sent_by id (a ++ b) = sent_by id a ++ sent_by id b.
Proof. apply flat_map_app. Qed.
Lemma good_ext arr out out' p c : (forall id, out id = out' id) -> Good arr out p c -> Good arr out' p c.
Proof.
  intros H [A B C D E F]. constructor; auto.
  - intros r I. rewrite <- H. exact (C _ I).
  - intros V id X N. rewrite <- H. auto.
  - intros V o I. rewrite <- H. auto.
Qed.
Definition fixed c c' := c_server c' = c_server c /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c /\
    c_own c' = c_own c /\ c_ready c' = c_ready c /\ c_started c' = c_started c /\ c_early c' = c_early c /\ c_ctl c' = c_ctl c /\ c_dead c' = c_dead c.
Lemma catch_good arr ds : forall out c c' acts, Forall (fun d => client_bidi (r3_sid d) = true) ds -> Good arr out ds c -> catch_up c ds = Some (c',acts) ->
  Good arr (fun id => out id ++ sent_by id acts) [] c' /\ fixed c c' /\ forall id, client_bidi id = false -> sent_by id acts = [].
Proof.
  induction ds as [|d ds IH]; intros out c c' acts F G E; cbn [catch_up] in E.
  - injection E as <- <-. split; [|split; [repeat split|reflexivity]]. eapply good_ext; [|exact G]. intros id. cbn. now rewrite app_nil_r.
  - inversion F as [|? ? F1 F2]; subst. destruct (request_step c d) as [[c1 a]|] eqn:R; [|discriminate].
    destruct (catch_up c1 ds) as [[c2 b]|] eqn:K; [|discriminate]. injection E as <- <-. cbn [fst snd].
    destruct (request_good _ _ _ _ _ _ _ F1 G R) as [G1 X1]. destruct (IH _ _ _ _ F2 G1 K) as (G2 & X2 & Q).
    split; [|split].
    + eapply good_ext; [|exact G2]. intros id. cbn beta. now rewrite sent_by_app, app_assoc.
    + unfold fixed in *. intuition congruence.
    + intros id N. rewrite sent_by_app, (Q _ N), app_nil_r. eapply request_quiet; [exact R|]. intros ->. congruence.
Qed.

(** *** Opening the requests *)
Lemma prepared name jobs : forall n own, prepare name n jobs = Some own ->
  Forall2 (fun j o => o_job o = j /\ ref3_request (fst j) name (snd j) = Some (o_wire o) /\ request_stream (o_id o) = true /\
    exists fs q ps, heard (o_id o) (o_wire o) = Some (fs,q,ps) /\ request_ok (ref3_method (fst j)) q = true /\ contents q = snd j) jobs own /\
  NoDup (map o_id own) /\ (forall o, In o own -> number AtClient Bidi n <= o_id o) /\ map o_id own = map (number AtClient Bidi) (seq n (length jobs)).
Proof.
  induction jobs as [|[post body] l IH]; intros n own E; cbn [prepare] in E.
  - injection E as <-. repeat split; try constructor. intros o [].
  - destruct (ref3_request _ _ _) as [u|] eqn:R; [|discriminate]. destruct (heard _ u) as [[[fs q] ps]|] eqn:H; [|discriminate].
    destruct (_ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[K1 K2] K3]. apply bytes_eqb_eq in K3.
    destruct (prepare _ _ _) as [own'|] eqn:P; [|discriminate]. injection E as <-. destruct (IH _ _ P) as (A & B & C & D).
    split; [constructor; [|exact A]|split; [|split]].
    + cbn [o_job o_wire o_id fst snd]. split; [reflexivity|]. split; [exact R|]. split; [exact K1|]. exists fs,q,ps. auto.
    + cbn [map o_id]. constructor; [|exact B]. intros I. apply in_map_iff in I as (o & E & I). specialize (C _ I). unfold number in *. lia.
    + intros o [<-|I]; [cbn; lia|]. specialize (C _ I). unfold number in *. lia.
    + cbn [map o_id length seq]. now rewrite D.
Qed.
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
Lemma own_bidi name n jobs own o : prepare name n jobs = Some own -> In o own -> client_bidi (o_id o) = true.
Proof.
  intros P I. destruct (prepared _ _ _ _ P) as (_ & _ & _ & D). apply (in_map o_id) in I. rewrite D in I. apply in_map_iff in I as (k & <- & _).
  unfold client_bidi. rewrite classified. reflexivity.
Qed.

(** *** The invariant *)
Record Live3 arr out c : Prop := {
  l_good : Good arr out (c_early c) c;
  l_early : Forall (fun d => client_bidi (r3_sid d) = true) (c_early c) /\ (c_ready c = true -> c_early c = []);
  l_fresh : c_started c = false -> c_ready c = false /\ c_early c = [] /\ (forall id, arr id = []) /\ (forall id, out id = []);
  l_wait : c_ready c = false -> c_rows c = [] /\ c_own c = [] /\ (forall id, client_bidi id = true -> out id = []);
  l_peer : arr (peer_control (c_server c)) = c_ctl c /\ (c_ready c = true -> ref3_control_ok (c_ctl c) = true);
  l_mine : c_started c = true -> out (my_control (c_server c)) = ref3_control;
  l_open : c_ready c = true -> c_server c = false -> prepare (c_name c) 0 (c_jobs c) = Some (c_own c) }.

Lemma controls_apart server : client_bidi (my_control server) = false /\ client_bidi (peer_control server) = false /\ my_control server <> peer_control server.
Proof. destruct server; repeat split; discriminate. Qed.
Lemma good_arrives arr out p c d : Good arr out p c -> client_bidi (r3_sid d) = true ->
  Good (fun id => arr id ++ (if r3_sid d =? id then r3_data d else [])) out (p ++ [d]) c.
Proof.
  intros [A B C D E F] K. constructor; auto.
  - intros r I. specialize (C _ I). destruct (c_server c); destruct C as [C1 (z & C2)]; (split; [exact C1|]); rewrite C2, <- app_assoc; eauto.
  - intros id X N. destruct (D _ X N) as (pre & D1 & D2). exists pre. split; [exact D1|]. now rewrite prefix_snoc, D2, <- app_assoc.
Qed.
Lemma good_elsewhere arr arr' out p c : (forall id, client_bidi id = true -> arr' id = arr id) ->
  Good arr out p c -> Good arr' out p c.
Proof.
  intros H [A B C D E F]. constructor; auto.
  - intros r I. specialize (C _ I). rewrite Forall_forall in A. destruct (row_facts _ _ (A _ I)) as (_ & [_ K] & _).
    rewrite H; [exact C|]. now apply Nat.eqb_eq.
  - intros id X N. rewrite (H _ X). auto.
Qed.
Lemma good_quiet arr out out' p c : (forall id, client_bidi id = true -> out' id = out id) -> (c_server c = false -> forall o, In o (c_own c) -> client_bidi (o_id o) = true) ->
  Good arr out p c -> Good arr out' p c.
Proof.
  intros H O [A B C D E F]. constructor; auto.
  - intros r I. specialize (C _ I). rewrite Forall_forall in A. destruct (row_facts _ _ (A _ I)) as (_ & [_ K] & _).
    rewrite H; [exact C|]. now apply Nat.eqb_eq.
  - intros V id X N. rewrite (H _ X). auto.
  - intros V o I. rewrite (H _ (O V _ I)). auto.
Qed.

Lemma arrives_quiet e id : (forall d, e = H3Came d -> r3_sid d <> id) -> came_in id e = [].
Proof. destruct e as [p|d|]; intros H; try reflexivity. cbn. now rewrite (proj2 (Nat.eqb_neq _ _) (H _ eq_refl)). Qed.

Lemma live_step arr out c e c' acts : Live3 arr out c -> c_dead c = false -> conn3_step c e = Some (c',acts) ->
  Live3 (fun id => arr id ++ came_in id e) (fun id => out id ++ sent_by id acts) c' /\ c_dead c' = false /\
  c_server c' = c_server c /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c.
Proof.
  intros [G [E1 E2] F W [P1 P2] M O] D E. destruct (controls_apart (c_server c)) as (Q1 & Q2 & Q3).
  destruct e as [p|d|]; cbn [conn3_step] in E; [| |discriminate].
  - destruct (bytes_eqb p _); [|discriminate]. destruct (c_started c) eqn:S; [discriminate|]. injection E as <- <-.
    destruct (F eq_refl) as (F1 & F2 & F3 & F4). destruct (W F1) as (W1 & W2 & W3).
    split; [|repeat split]. constructor; cbn [c_server c_early c_ready c_started c_rows c_own c_ctl c_name c_jobs]; try discriminate.
    + rewrite F2 in G. apply (good_elsewhere arr); [intros; cbn; apply app_nil_r|].
      eapply good_quiet; [|cbn; rewrite W2; intros _ o []|].
      * intros id K. cbn [sent_by flat_map]. rewrite (proj2 (Nat.eqb_neq _ _)) by (intros <-; congruence). cbn. apply app_nil_r.
      * destruct G as [A B C X Y Z]. constructor; assumption.
    + split; [constructor|reflexivity].
    + intros _. split; [exact W1|]. split; [exact W2|]. intros id K. cbn [sent_by flat_map].
      rewrite (proj2 (Nat.eqb_neq _ _)) by (intros <-; congruence). cbn. now rewrite app_nil_r, F4.
    + split; [cbn; now rewrite F3|discriminate].
    + intros _. cbn [sent_by flat_map]. now rewrite Nat.eqb_refl, F4, app_nil_r.
  - destruct (c_started c) eqn:S; [|discriminate]. cbn [negb] in E. destruct (r3_sid d =? peer_control (c_server c)) eqn:K.
    + apply Nat.eqb_eq in K. cbv zeta in E. destruct (r3_fin d); [discriminate|].
      assert (A : forall id, client_bidi id = true -> arr id ++ came_in id (H3Came d) = arr id).
      { intros id C. rewrite arrives_quiet; [apply app_nil_r|]. intros d' [= <-]. rewrite K. intros <-. congruence. }
      assert (B : arr (peer_control (c_server c)) ++ came_in (peer_control (c_server c)) (H3Came d) = c_ctl c ++ r3_data d).
      { cbn [came_in]. now rewrite K, Nat.eqb_refl, P1. }
      destruct (ref3_control_ok (c_ctl c ++ r3_data d)) eqn:Y.
      * destruct (c_ready c) eqn:R.
        -- injection E as <- <-. split; [|auto]. constructor; rewrite ?R, ?S; try discriminate; auto.
           ++ apply (good_elsewhere arr); [exact A|]. eapply good_ext; [|exact G]. intros. cbn. now rewrite app_nil_r.
           ++ split; [|auto]. rewrite B. specialize (P2 eq_refl). unfold ref3_control_ok in P2, Y. apply bytes_eqb_eq in P2, Y. congruence.
           ++ intros _. cbn. rewrite app_nil_r. auto.
        -- unfold greeted in E. cbv zeta in E. destruct (W eq_refl) as (W1 & W2 & W3). destruct (c_server c) eqn:V.
           ++ set (c1 := Conn3 true _ _ _ _ _ _ _ _ _ _) in E.
              assert (G1 : Good (fun id => arr id ++ came_in id (H3Came d)) out (c_early c) c1).
              { apply (good_elsewhere arr); [exact A|]. destruct G as [g1 g2 g3 g4 g5 g6]. rewrite V in *. constructor; assumption. }
              destruct (catch_good _ _ _ _ _ _ E1 G1 E) as (G2 & X & Z). unfold fixed in X. cbn [c1 c_server c_name c_jobs c_own c_ready c_started c_early c_ctl c_dead] in X.
              destruct X as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9).
              split; [|auto]. constructor; rewrite ?X1, ?X5, ?X6, ?X7, ?X8; try discriminate.
              ** exact G2.
              ** split; [constructor|reflexivity].
              ** split; [|auto]. try rewrite V in B. exact B.
              ** intros _. rewrite Z by exact Q1. rewrite app_nil_r. auto.
           ++ destruct (c_early c) eqn:Ea; [|discriminate]. destruct (prepare _ _ _) as [[|o l]|] eqn:Pr; try discriminate. injection E as <- <-.
              destruct (prepared _ _ _ _ Pr) as (R1 & R2 & R3 & R4). set (own := o :: l) in *.
              split; [|auto]. constructor; cbn [c_server c_early c_ready c_started c_rows c_own c_ctl c_name c_jobs]; try discriminate; auto.
              ** apply (good_elsewhere arr); [exact A|]. destruct G as [g1 g2 g3 g4 g5 g6]. rewrite W1 in *.
                 constructor; cbn [c_server c_rows c_own c_name c_mux]; auto; try discriminate.
                 --- intros r [].
                 --- intros _ q I. pose proof (own_bidi _ _ _ _ _ Pr I) as C. rewrite W3 by exact C. split; [exact (sends_wire _ _ R2 I)|].
                     clear -R1 I. induction R1 as [|j x js xs (H1 & H2 & _) _ IH]; [destruct I|]; destruct I as [->|I]; [rewrite H1; exact H2|exact (IH I)].
              ** intros _. rewrite sends_other; [rewrite app_nil_r; auto|]. intros I. apply in_map_iff in I as (q & U & I).
                 rewrite <- U in Q1. rewrite (own_bidi _ _ _ _ _ Pr I) in Q1. discriminate.
      * destruct (c_ready c) eqn:R; [discriminate|]. destruct (bytes_eqb _ (firstn _ _)); [|discriminate]. injection E as <- <-.
        split; [|repeat split]. constructor; cbn [c_server c_early c_ready c_started c_rows c_own c_ctl c_name c_jobs]; try discriminate; auto.
        -- apply (good_elsewhere arr); [exact A|]. apply (good_ext arr out); [intros; cbn; now rewrite app_nil_r|]. destruct G; constructor; try assumption.
        -- intros _. destruct (W eq_refl) as (W1 & W2 & W3). repeat split; auto. intros. cbn. rewrite app_nil_r. auto.
        -- split; [exact B|discriminate].
        -- intros _. cbn. rewrite app_nil_r. auto.
    + apply Nat.eqb_neq in K. destruct (client_bidi (r3_sid d)) eqn:C; [|discriminate].
      assert (B : arr (peer_control (c_server c)) ++ came_in (peer_control (c_server c)) (H3Came d) = c_ctl c).
      { rewrite arrives_quiet; [now rewrite app_nil_r|]. now intros d' [= <-]. }
      pose proof (good_arrives _ _ _ _ _ G C) as G1. destruct (c_ready c) eqn:R.
      * rewrite (E2 eq_refl) in G1. destruct (request_good _ _ _ _ _ _ _ C G1 E) as (G2 & X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9).
        assert (Dd : c_dead c' = false) by congruence.
        rewrite (E2 eq_refl) in X7. split; [|auto]. constructor; rewrite ?X1, ?X2, ?X3, ?X4, ?X5, ?X6, ?X7, ?X8, ?R, ?S; try discriminate; auto.
        -- intros _. rewrite (request_quiet _ _ _ _ _ E) by (intros U; rewrite U in Q1; congruence). rewrite app_nil_r. auto.
      * injection E as <- <-. split; [|repeat split]. constructor; cbn [c_server c_early c_ready c_started c_rows c_own c_ctl c_name c_jobs]; try discriminate; auto.
        -- apply (good_ext _ out); [intros; cbn; now rewrite app_nil_r|]. destruct G1; constructor; assumption.
        -- split; [|discriminate]. apply Forall_app. split; [exact E1|]. constructor; [exact C|constructor].
        -- intros _. destruct (W eq_refl) as (W1 & W2 & W3). repeat split; auto. intros. cbn. rewrite app_nil_r. auto.
        -- intros _. cbn. rewrite app_nil_r. auto.
Qed.

(** *** Whole runs *)
Lemma sent_snoc id t e a : sent id (t ++ [(e,a)]) = sent id t ++ sent_by id a.
Proof. unfold sent. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma arrived_snoc id t e a : arrived id (t ++ [(e,a)]) = arrived id t ++ came_in id e.
Proof. unfold arrived. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma sent_kill id : sent_by id [H3Close fault_code] = []. Proof. reflexivity. Qed.

(** What stays true of the finished exchanges even after a failure. *)
Definition rows_kept (arr out : nat -> bytes) c :=
  Forall (good_row (serve3 (c_server c))) (c_rows c) /\ NoDup (map r_id (c_rows c)) /\
  forall r, In r (c_rows c) -> if c_server c
    then out (r_id r) = r_answered r /\ exists z, arr (r_id r) = r_asked r ++ z
    else out (r_id r) = r_asked r /\ exists z, arr (r_id r) = r_answered r ++ z.
Lemma kept_grows arr out c id' b : rows_kept arr out c ->
  rows_kept (fun id => arr id ++ (if id' =? id then b else [])) out c.
Proof.
  intros (A & B & C). split; [exact A|]. split; [exact B|]. intros r I. specialize (C _ I).
  destruct (c_server c); destruct C as [C (z & Z)]; (split; [exact C|]); rewrite Z, <- app_assoc; eauto.
Qed.
Lemma kept_same arr arr' out out' c c' : (forall id, arr id = arr' id) -> (forall id, out id = out' id) ->
  c_server c' = c_server c -> c_rows c' = c_rows c -> rows_kept arr out c -> rows_kept arr' out' c'.
Proof.
  intros H1 H2 S R (A & B & C). unfold rows_kept. rewrite S, R. split; [exact A|]. split; [exact B|]. intros r I. rewrite <- H1, <- H2. exact (C _ I).
Qed.
Lemma kept_event arr out c c' e : c_server c' = c_server c -> c_rows c' = c_rows c -> rows_kept arr out c ->
  rows_kept (fun id => arr id ++ came_in id e) (fun id => out id ++ []) c'.
Proof.
  intros S R K. destruct e as [p|d|].
  - eapply kept_same; [| |exact S|exact R|exact K]; intros; cbn; now rewrite app_nil_r.
  - eapply kept_same; [| |exact S|exact R|exact (kept_grows _ _ _ (r3_sid d) (r3_data d) K)]; intros; cbn; now rewrite ?app_nil_r.
  - eapply kept_same; [| |exact S|exact R|exact K]; intros; cbn; now rewrite app_nil_r.
Qed.
Lemma live_kept arr out c : Live3 arr out c -> rows_kept arr out c.
Proof. intros [[A B C _ _ _] _ _ _ _ _ _]. repeat split; auto. Qed.
Lemma live_ext arr arr' out out' c : (forall id, arr id = arr' id) -> (forall id, out id = out' id) -> Live3 arr out c -> Live3 arr' out' c.
Proof.
  intros H1 H2 [G E F W P M O]. constructor; auto.
  - eapply good_ext; [exact H2|]. eapply good_elsewhere; [|exact G]. intros. now rewrite H1.
  - intros S. destruct (F S) as (A & B & C & D). repeat split; auto; intros; now rewrite <- ?H1, <- ?H2.
  - intros R. destruct (W R) as (A & B & C). repeat split; auto. intros. rewrite <- H2. auto.
  - rewrite <- H1. exact P.
  - rewrite <- H2. exact M.
Qed.
Lemma open_live server name jobs : Live3 (fun _ => []) (fun _ => []) (conn3_open server name jobs).
Proof.
  constructor; cbn; try discriminate; auto.
  - constructor; cbn; [constructor|constructor|intros r []| |auto|intros _ o []].
    intros id C _. exists []. split; reflexivity.
Qed.
Theorem run3_state server name jobs t c : runs3 (conn3_open server name jobs) t c ->
  rows_kept (fun id => arrived id t) (fun id => sent id t) c /\
  c_server c = server /\ c_name c = name /\ c_jobs c = jobs /\
  (c_dead c = false -> Live3 (fun id => arrived id t) (fun id => sent id t) c).
Proof.
  intros R. induction R as [|t c e R (K & S & N & J & L)].
  - pose proof (open_live server name jobs) as L. split; [exact (live_kept _ _ _ L)|]. do 3 (split; [reflexivity|]). intros _. exact L.
  - unfold conn3_did. destruct (c_dead c) eqn:D.
    + cbn [fst snd]. split; [|do 3 (split; [assumption|]); intros; congruence]. eapply kept_same; [| |reflexivity|reflexivity|exact (kept_event _ _ c c e eq_refl eq_refl K)];
        intros; cbn beta; now rewrite ?arrived_snoc, ?sent_snoc.
    + destruct (conn3_step c e) as [[c' a]|] eqn:E; cbn [fst snd].
      * destruct (live_step _ _ _ _ _ _ (L eq_refl) D E) as (L' & D' & X1 & X2 & X3).
        assert (L2 : Live3 (fun id => arrived id (t ++ [(e,a)])) (fun id => sent id (t ++ [(e,a)])) c').
        { eapply live_ext; [| |exact L']; intros; cbn beta; now rewrite ?arrived_snoc, ?sent_snoc. }
        split; [exact (live_kept _ _ _ L2)|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. intros _. exact L2.
      * split; [|do 3 (split; [assumption|]); discriminate]. eapply kept_same; [| |reflexivity|reflexivity|exact (kept_event _ _ c (kill c) e eq_refl eq_refl K)];
          intros; cbn beta; now rewrite ?arrived_snoc, ?sent_snoc.
Qed.

(** Every finished exchange ended with FIN in both directions. *)
Definition ended id (t : trace3) := exists d a, In (H3Came d,a) t /\ r3_sid d = id /\ r3_fin d = true.
Definition closed id (t : trace3) := exists e a b, In (e,a) t /\ In (H3Send id b true) a.
Definition ends server (seen : ref3_delivery -> Prop) (out : nat -> Prop) c :=
  (forall r, In r (c_rows c) -> (exists d, seen d /\ r3_sid d = r_id r /\ r3_fin d = true) /\ out (r_id r)) /\
  (server = false -> forall o, In o (c_own c) -> out (o_id o)).
Lemma scoped_ends a b st i data fin m act : scoped_step a b st i data fin = (m,act) -> (exists w, act = H3Write w \/ act = H3Done w) -> fin = true.
Proof.
  unfold scoped_step, ref3_step. intros E (w & X). destruct (client_bidi i); [|injection E as _ <-; destruct X; discriminate].
  destruct (ref3_buffer st i); [|injection E as _ <-; destruct X; discriminate]. destruct fin; [reflexivity|].
  injection E as _ <-. destruct X; discriminate.
Qed.
Definition puts id (acts : list action3) := exists b, In (H3Send id b true) acts.
Lemma request_ends c d c' acts (seen : ref3_delivery -> Prop) (out : nat -> Prop) : request_step c d = Some (c',acts) -> seen d ->
  ends (c_server c) seen out c -> ends (c_server c) seen (fun id => out id \/ puts id acts) c'.
Proof.
  intros E Sd [H1 H2]. unfold request_step in E. destruct (scoped_step _ _ _ _ _ _) as [m act] eqn:S. destruct (taken _ _); [discriminate|].
  assert (W : ends (c_server c) seen (fun id => out id \/ puts id []) (with_mux c m)).
  { split; cbn [with_mux c_rows c_own]; [intros r I; destruct (H1 _ I); auto|intros V o I; left; auto]. }
  assert (R : forall r ac, r_id r = r3_sid d -> r3_fin d = true -> out (r_id r) \/ puts (r_id r) ac -> ends (c_server c) seen (fun id => out id \/ puts id ac) (with_row c m r)).
  { intros r ac I F O. split; cbn [with_row c_rows c_own]; [|intros V o Io; left; auto]. intros q Iq. apply in_app_or in Iq as [Iq|[<-|[]]].
    - destruct (H1 _ Iq). auto.
    - split; [|exact O]. exists d. auto. }
  destruct (c_server c) eqn:V.
  - destruct act as [|w|b|]; try discriminate; [injection E as <- <-; exact W|].
    destruct (heard _ (seen_by c d)) as [[[f1 q] p1]|]; [|discriminate]. destruct (heard _ w) as [[[f2 a] p2]|]; [|discriminate].
    destruct (named _ q); [|discriminate]. cbv zeta in E. destruct (row_ok _ _); [|discriminate]. injection E as <- <-.
    apply R; [reflexivity|eapply scoped_ends; eauto|]. right. exists w. now left.
  - destruct (find _ _) as [o|] eqn:Q; [|discriminate]. apply find_some in Q as [Io Q]. apply Nat.eqb_eq in Q.
    destruct act as [|w|b|]; try discriminate; [injection E as <- <-; exact W|].
    cbv zeta in E. destruct (row_ok _ _); [|discriminate]. injection E as <- <-.
    apply R; [reflexivity|eapply scoped_ends; eauto|]. left. cbn [r_id]. rewrite <- Q. auto.
Qed.
Lemma ends_more server (seen seen' : ref3_delivery -> Prop) (out out' : nat -> Prop) c : (forall d, seen d -> seen' d) -> (forall i, out i -> out' i) ->
  ends server seen out c -> ends server seen' out' c.
Proof. intros S O [A B]. split; [|auto]. intros r I. destruct (A _ I) as [(d & D & X) Y]. eauto 6. Qed.
Lemma catch_ends seen ds : forall c c' acts (out : nat -> Prop), Forall seen ds -> Forall (fun d => client_bidi (r3_sid d) = true) ds ->
  catch_up c ds = Some (c',acts) -> ends (c_server c) seen out c -> ends (c_server c) seen (fun id => out id \/ puts id acts) c'.
Proof.
  induction ds as [|d ds IH]; intros c c' acts out F C E H; cbn [catch_up] in E.
  - injection E as <- <-. eapply ends_more; [| |exact H]; auto.
  - inversion F as [|? ? F1 F2]; subst. inversion C as [|? ? C1 C2]; subst. destruct (request_step c d) as [[c1 a]|] eqn:R; [|discriminate].
    destruct (catch_up c1 ds) as [[c2 b]|] eqn:K; [|discriminate]. injection E as <- <-. cbn [fst snd].
    assert (V : c_server c1 = c_server c).
    { unfold request_step in R. destruct (scoped_step _ _ _ _ _ _) as [m act]. destruct (taken _ _); [discriminate|].
      destruct (c_server c) eqn:V; [destruct act as [|w|w|]; try discriminate; [injection R as <- _; exact V|]|].
      - destruct (heard _ (seen_by c d)) as [[[f1 q] p1]|]; [|discriminate]. destruct (heard _ w) as [[[f2 a2] p2]|]; [|discriminate].
        destruct (named _ q); [|discriminate]. cbv zeta in R. destruct (row_ok _ _); [|discriminate]. injection R as <- _. exact V.
      - destruct (find _ _); [|discriminate]. destruct act as [|w|w|]; try discriminate; [injection R as <- _; exact V|].
        cbv zeta in R. destruct (row_ok _ _); [|discriminate]. injection R as <- _. exact V. }
    pose proof (request_ends _ _ _ _ _ _ R F1 H) as H'. rewrite <- V in H'.
    pose proof (IH _ _ _ _ F2 C2 K H') as H2. rewrite V in H2. eapply ends_more; [| |exact H2]; [auto|].
    cbn beta. intros i [[X|(w & X)]|(w & X)]; [now left| |]; right; exists w; apply in_or_app; auto.
Qed.
Lemma sends_put own o : In o own -> puts (o_id o) (sends own).
Proof.
  intros I. exists (skipn (half o) (o_wire o)). unfold sends. apply in_or_app. right. apply -> in_rev.
  exact (in_map (fun o => H3Send (o_id o) (skipn (half o) (o_wire o)) true) _ _ I).
Qed.
Lemma step_ends arr out0 c e c' acts (seen : ref3_delivery -> Prop) (out : nat -> Prop) : Live3 arr out0 c -> c_dead c = false -> conn3_step c e = Some (c',acts) ->
  (forall d, e = H3Came d -> seen d) -> Forall seen (c_early c) -> ends (c_server c) seen out c ->
  Forall seen (c_early c') /\ ends (c_server c) seen (fun id => out id \/ puts id acts) c'.
Proof.
  intros L D E Se Fe H. assert (W : ends (c_server c) seen (fun id => out id \/ puts id []) c) by (eapply ends_more; [| |exact H]; auto).
  assert (Q : forall c1 ac, c_rows c1 = c_rows c -> c_own c1 = c_own c -> ends (c_server c) seen (fun id => out id \/ puts id ac) c1).
  { intros c1 ac R O. destruct H as [A B]. split; rewrite ?R, ?O; [intros r I; destruct (A _ I); auto|intros V o I; left; auto]. }
  destruct e as [p|d|]; cbn [conn3_step] in E; [| |discriminate].
  - destruct (_ && _); [|discriminate]. injection E as <- <-. split; [constructor|]. apply Q; reflexivity.
  - destruct (negb (c_started c)); [discriminate|]. destruct (r3_sid d =? peer_control (c_server c)).
    + cbv zeta in E. destruct (r3_fin d); [discriminate|]. destruct (ref3_control_ok _).
      * destruct (c_ready c) eqn:R; [injection E as <- <-; split; [exact Fe|exact W]|].
        unfold greeted in E. cbv zeta in E. destruct (c_server c) eqn:V.
        -- pose proof (catch_ends seen _ _ _ _ out Fe (proj1 (l_early _ _ _ L)) E) as X. cbn [c_server] in X.
           set (c1 := Conn3 true _ _ _ _ _ _ _ _ _ _) in E.
           assert (G1 : Good arr out0 (c_early c) c1).
           { destruct L as [G _ _ _ _ _ _]. destruct G as [g1 g2 g3 g4 g5 g6]. rewrite V in *. constructor; assumption. }
           destruct (catch_good _ _ _ _ _ _ (proj1 (l_early _ _ _ L)) G1 E) as (_ & Y & _). unfold c1 in Y.
           unfold fixed in Y. cbn [c_early] in Y. destruct Y as (_ & _ & _ & _ & _ & _ & Y & _). rewrite Y. split; [constructor|]. apply X. exact H.
        -- destruct (c_early c); [|discriminate]. destruct (prepare _ _ _) as [[|o l]|]; try discriminate. injection E as <- <-.
           split; [constructor|]. destruct (l_wait _ _ _ L R) as (Z & _). split; cbn [c_rows c_own]; [rewrite Z; intros r []|].
           intros _ q I. right. now apply sends_put.
      * destruct (_ && _); [|discriminate]. injection E as <- <-. split; [exact Fe|]. apply Q; reflexivity.
    + destruct (client_bidi (r3_sid d)) eqn:C; [|discriminate]. destruct (c_ready c) eqn:R.
      * pose proof (proj2 (l_early _ _ _ L) R) as Ea. destruct L as [G _ _ _ _ _ _]. rewrite Ea in G.
        destruct (request_good _ _ _ _ _ _ _ C (good_arrives _ _ _ _ _ G C) E) as (_ & X). destruct X as (_ & _ & _ & _ & _ & _ & X & _).
        rewrite X, Ea. split; [constructor|]. eapply request_ends; [exact E|auto|exact H].
      * injection E as <- <-. split; [apply Forall_app; split; [exact Fe|constructor; [auto|constructor]]|]. apply Q; reflexivity.
Qed.
Theorem run3_ends server name jobs t c : runs3 (conn3_open server name jobs) t c ->
  (forall r, In r (c_rows c) -> ended (r_id r) t /\ closed (r_id r) t).
Proof.
  intros R. assert (H : ends server (fun d => exists a, In (H3Came d,a) t) (fun id => closed id t) c /\ (c_dead c = false -> Forall (fun d => exists a, In (H3Came d,a) t) (c_early c))).
  { induction R as [|t c e R [IH1 IH2]].
    - split; [split; [intros r []|intros _ o []]|constructor].
    - destruct (run3_state _ _ _ _ _ R) as (_ & V & _ & _ & L).
      assert (M : forall a, ends server (fun d => exists b, In (H3Came d,b) (t ++ [(e,a)])) (fun id => closed id (t ++ [(e,a)])) c).
      { intros a. eapply ends_more; [| |exact IH1]; cbn beta.
        - intros d (b & I). exists b. apply in_or_app. auto.
        - intros i (x & y & z & I & J). exists x,y,z. split; [apply in_or_app; auto|exact J]. }
      unfold conn3_did. destruct (c_dead c) eqn:D; cbn [fst snd]; [split; [apply M|intros; congruence]|].
      destruct (conn3_step c e) as [[c' a]|] eqn:E; cbn [fst snd]; [|split; [exact (M _)|discriminate]].
      rewrite <- V in M |- *.
      destruct (step_ends _ _ _ _ _ _ (fun d => exists b, In (H3Came d,b) (t ++ [(e,a)])) (fun id => closed id (t ++ [(e,a)])) (L eq_refl) D E) as [A B].
      + intros d ->. exists a. apply in_or_app. right. now left.
      + eapply Forall_impl; [|exact (IH2 eq_refl)]. intros d (b & I). exists b. apply in_or_app. auto.
      + apply M.
      + split; [|auto]. eapply ends_more; [| |exact B]; [auto|]. cbn beta. intros i [X|(b & X)]; [exact X|].
        exists e,a,b. split; [apply in_or_app; right; now left|exact X]. }
  destruct H as [[H _] _]. intros r I. destruct (H _ I) as [(d & (a & X) & Y & Z) C]. split; [exists d,a; auto|exact C].
Qed.
