(** * RT-I: the two-hop observation of an execution

    From the events [t] and the state [y] of an execution ([RTSys.Exec])
    to an observation of HCC-X v0.1 ([XTwo.two]).  Nothing is an input
    here but [t] and [y]:

    - hop A (HTTP/2): the client's records from its own audit, the
      gateway's from its own, each of the frames that it wrote and read
      itself, and only messages that are whole ([wholes]).  [mirror] turns
      the gateway's record round, so that [XOneH2]'s functions apply to
      it.  This supplies what [XOneH2] lists as E1 to E5 for the server's
      side.
    - hop B (HTTP/1.1): the messages of the two ends' records, each at the
      interval of octets that the execution measured ([ETake], [EGot] and
      so on), not at an interval computed from the length of a canonical
      text (F226).
    - forwarding: one pair for each request that the gateway sent
      upstream ([EFwd]).
    - the source of a response on A: the instance on B whose octets the
      gateway read as the response that it relayed ([ERelay] through
      [EGot] to [ESaid]), or the gateway itself ([EOwn], [EReplace]).
    - disposition: a response that the gateway read and replaced
      ([EReplace]).

    A written message is one that its writer has decided on and put in
    line, sent or not yet; a read message is one that its reader has
    consumed as a message, not one whose octets have only arrived.
    [RTRight.nothing_waits]: when no request waits for its response, the
    messages written, sent, received and consumed on hop B are the same.

    The completeness flags are computed: each says that the records of the
    two ends hold no message without its event. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn
  XOne XOneView XOneH1B XOneH2 XTwo RefH2Watch RefH2Run RTSys.
From FvHttp Require HFMulti XH2 XOneH13 XOneH1Ex XTwoHF RefH2Duo.
Import ListNotations.

(** ** Hop A *)
Definition turned (d : direction) := match d with HFH2State.Local => Remote | Remote => HFH2State.Local end.
Definition mirror (os : list observation) : list observation :=
  map (fun o => match o with Frame d i e => Frame (turned d) i e | Control d i op => Control (turned d) i op | o => o end) os.
(** The messages that are whole.  A frame of a message whose end has not
    gone by, on the side that keeps this record, is left out: a message
    under way is no instance yet, and its first half is not its content
    ([RTRightEx.half_way]). *)
Definition done_on (os : list observation) (d : direction) (i : nat) := RefH2Duo.ended (project i (half d os)).
Definition wholes (os : list observation) := filter (fun o => match o with Frame d i _ => done_on os d i | _ => true end) os.
Lemma half_wholes os d : half d (wholes os) = filter (fun x => done_on os d (fst x)) (half d os).
Proof.
  unfold wholes. generalize (done_on os) as f. intros f. unfold half. induction os as [|o os IH]; [reflexivity|]. cbn [filter flat_map]. rewrite filter_app, <- IH.
  destruct o as [e i u|e i u|g|? ? ?]; destruct d; try destruct e; cbn [filter fst snd Datatypes.app]; try (destruct (f _ i)); reflexivity.
Qed.
Theorem wholes_on os d i : project i (half d (wholes os)) = if done_on os d i then project i (half d os) else [].
Proof.
  rewrite half_wholes. unfold project. induction (half d os) as [|[j u] l IH]; [now destruct (done_on _ _ _)|]. cbn [filter flat_map fst].
  destruct (done_on os d j) eqn:E; cbn [flat_map]; rewrite IH; unfold for_stream; cbn [fst snd]; destruct (Nat.eqb_spec i j) as [<-|]; rewrite ?E; destruct (done_on os d i); reflexivity || congruence.
Qed.
Definition cl_seen (y : core) := w_seen (k_watch (m_link (y_c y))).
Definition gw_seen (y : core) := mirror (w_seen (watch_of (y_g y))).
Definition ones (os : list observation) := nodup Nat.eq_dec (astreams os).
(** No message of one direction is in progress: each stream with a unit in
    that direction has its message to the end. *)
Definition none_partial (os : list observation) (d : direction) : bool := forallb (fun x => done_on os d (fst x)) (half d os).
(** The record of one direction is complete only if it covers every stream
    and leaves out no message in progress. *)
Definition told (os : list observation) (d : direction) : bool := covers os (ones (wholes os)) && none_partial os d.
Definition gw_srv (y : core) : srv :=
  let all := gw_seen y in let os := wholes all in let ks := ones os in
  Srv (delivered (creq os ks)) (rw os ks) (ccq os ks) (ccr os ks) (told all HFH2State.Remote) (told all HFH2State.Local) FromHF.
Definition hopA (y : core) : @obs view1 :=
  let all := cl_seen y in let os := wholes all in let ks := ones os in let o := h2obs aid os ks (gw_srv y) in
  Obs (Dir (w (rqs o)) (r (rqs o)) (told all HFH2State.Local) (rc (rqs o))) (Dir (w (rsp o)) (r (rsp o)) (wc (rsp o)) (told all HFH2State.Remote)) (cq o) (cr o) (sq o) (sr o) (pc o) (ps o).

(** ** Hop B *)
Definition row (s : span) (k : nat) (v : hv) := (s, Some k, v).
Definition sentq (t : list event) (k : cconn) :=
  flat_map (fun e => match e with EFwd _ j a b => match nth_error (c_sent k) j with Some q => [row (a, b) j (XOneH1Ex.reqv q)] | None => [] end | _ => [] end) t.
Definition tookq (t : list event) (s : sconn) :=
  flat_map (fun e => match e with ETake j a b => match nth_error (s_log s) j with Some (HFSeq.Took q) => [row (a, b) j (XOneH1Ex.reqv q)] | _ => [] end | _ => [] end) t.
Definition saidr (t : list event) (s : sconn) :=
  flat_map (fun e => match e with ESaid j a b =>
    match nth_error (s_log s) j, nth_error (s_said s) j with Some (HFSeq.Took q), Some [r] => [row (a, b) j (XOneH1Ex.rspv (Some (req_method q)) r)] | _, _ => [] end | _ => [] end) t.
Definition gotr (t : list event) (k : cconn) :=
  flat_map (fun e => match e with EGot n a b =>
    match nth_error (c_got k) n with Some (j, r) => [row (a, b) j (XOneH1Ex.rspv (option_map req_method (nth_error (c_sent k) j)) r)] | None => [] end | _ => [] end) t.
Definition all_in {A B} (l : list A) (m : list B) := length l =? length m.
Definition hopB (t : list event) (y : core) : hobs :=
  let k := g_up (y_g y) in let s := y_o y in
  HObs (BDir (sentq t k) (tookq t s) None (all_in (sentq t k) (c_sent k)) (all_in (tookq t s) (s_log s)))
       (BDir (saidr t s) (gotr t k) None (all_in (saidr t s) (s_said s)) (all_in (gotr t k) (c_got k)))
       [] (XOneH13.h1_cq k) (XOneH13.h1_crs k)
       (map (fun x => (fst x, Ended)) (takes t))
       (map (fun x => (fst x, if XOneH13.has_final (nth (fst x) (s_said s) []) then Ended else Going)) (takes t))
       FromHF FromHF (match c_mode k with MClosed => true | _ => false end).

(** ** The proxy's records *)
Definition fwd_pairs (t : list event) := flat_map (fun e => match e with EFwd i j _ _ => [(i, j)] | _ => [] end) t.
(** The instance on B that the gateway read as its n-th response: the one
    that the origin wrote at the octets that the gateway read. *)
Definition read_at (t : list event) (n : nat) : option span := option_map snd (find (fun x => fst x =? n) (gots t)).
Definition origin_of (t : list event) (y : core) (n : nat) : option iid :=
  match read_at t n with Some s => srcof (saidr t (y_o y)) s | None => None end.
Definition settled_by (i : nat) (e : event) := match e with ERelay k _ | EOwn k | EReplace k _ => k =? i | _ => false end.
Definition src_of (t : list event) (y : core) (i : nat) : option src :=
  match find (settled_by i) t with
  | Some (ERelay _ n) => option_map Relayed (origin_of t y n)
  | Some (EOwn _ | EReplace _ _) => Some Local
  | _ => None end.
(** The gateway writes one response on a stream, ordinal 0. *)
Definition provenance (t : list event) (y : core) : list (iid * src) :=
  flat_map (fun w => match wi w with (i, 0) => match src_of t y i with Some s => [((i, 0), s)] | None => [] end | _ => [] end) (swrites (gw_srv y)).
Definition fates (t : list event) (y : core) : list (iid * disp) :=
  flat_map (fun e => match e with EReplace _ n => match origin_of t y n with Some b => [(b, Replaced)] | None => [] end | _ => [] end) t.

Definition observed_as (t : list event) (y : core) : two (@obs view1) hobs :=
  Two (hopA y) (hopB t y) (fwd_pairs t) (all_in (fwd_pairs t) (c_sent (g_up (y_g y)))) []
      (provenance t y) (all_in (provenance t y) (swrites (gw_srv y))) [] (fates t y).
