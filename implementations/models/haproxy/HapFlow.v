(** * DELTA-O97 (file HapFlow): HAProxy sends a response on while it arrives

    In [HapProxy] and [HapPool] a final response is read in one step, when all
    of it is there ([HFinal]), and written in one step ([HPut]).  HAProxy 3.5.0
    does not wait: it reads the head as soon as it is there, hands on the
    content as it comes, and writes to the client what it has.  This file adds
    that, and changes no rule of the pool.

    The state is one of [HapPool] and two things more:
    - [f_rd c]: the response that is being read from connection [c]: for whom it
      is, its head, and how many octets of its content were read;
    - [f_wr k]: the response that is being written to client [k]: where it
      stands (connection, number, first octet), its head and the mode when the
      head was made, and how many octets were written, those of the head too.
    The state [f_m] of the pool has such a response only when the reading, or
    the writing, is at its end.  What the client was given is [out_at]: what
    [f_m] says, and a front of the response under way.

    The steps, with their place in the source (docs/delta-o97.md):
    - [FPool]: a step of the pool as it was, if on a connection where a response
      is being read nothing else is read, and if nothing else is written to a
      client to which one is being written ([Quiet]).  So requests, other
      clients, octets that arrive, and the ends go on meanwhile;
    - [FOpen]: h1_process_demux, h1_handle_headers: the head;
    - [FMore]: h1_handle_data, h1_fastfwd: more of the content, of what has
      arrived and not behind the length;
    - [FLast]: the content is whole: the step [HFinal] of the pool;
    - [FHead]: h1_make_stline, h1_make_headers, h1_make_eoh: the head of the
      response is made for the client, of one that is being read or was read;
    - [FPass]: h1_make_data, h1_send: more octets go to the client, not more
      than the head and the content that was read;
    - [FEnd]: all was read and written: the step [HPut] of the pool.  Nothing
      is written by it ([HapFlowSays.end_silent]).

    A response that does not come to its end needs no rule of its own:
    - the connection to the server ends, or HAProxy gives it up: the pool lets
      go of it ([EDetach], not done), and so what was read stays as it is, and
      the connection is not used again;
    - then the client may still get what was read, and nothing else: no answer
      of HAProxy's own, and no other response.  Its connection can only end
      ([HEnd]).  This is http_response_forward_body: no error message "as we're
      in the body", and close;
    - the client goes away: [HEnd], and nothing more is written.
    A response that is delimited by the end of the connection ([BEnd]) is never
    whole by its octets: it ends like this too, and the client is told so by
    the mode ([FHead]: h1_set_cli_conn_mode).

    Open, so that there are more executions than the program has: how much is
    read and written at a time, when a connection is given up and why (the
    timeouts, the server, the client), and whether the rest is still given to
    the client.  Outside: responses in chunks (DELTA-O102), and all that
    [HapProxy] and [HapPool] leave out.  That the C code makes only these steps
    was read, not proved.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMHaproxy Require Import HapProxy HapPool HapPart.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** What is under way *)
Record reading := Rdg { r_cl : nat; r_no : nat; r_head : ohead; r_k : nat }.
Record writing := Wrg { w_no : nat; w_on : nat; w_rd : nat; w_at : nat; w_head : ohead; w_ka : bool; w_n : nat }.
Definition size_of (h : ohead) : nat := match oh_bound h with BLen n => n | BEnd => 0 end.
(** The heads for which [final_text] was read to be what is written. *)
Definition may_write (h : ohead) : Prop :=
  match oh_bound h with
  | BLen n => forall b, length b = n -> out_ok (whole h b)
  | BEnd => oh_vsn h = s_HTTP11 /\ (200 <= oh_code h < 600 /\ oh_code h <> 204) /\ forallb kept_field (oh_fs h) = true
  end.

Section RUN.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Local Abbreviation Mstep := (mstep K Sg kf cap thr tries).
Record flow := Flow { f_m : mst K; f_rd : nat -> option reading; f_wr : nat -> option writing }.

(** What has arrived from the beginning of the response on. *)
Definition came (m : mst K) (c at_ : nat) : bytes := skipn at_ (u_in (m_up m c)).
(** How much of its content HAProxy has read; [o] is what is being read on its
    connection. *)
Definition got (m : mst K) (o : option reading) (w : writing) : nat :=
  match o with Some r => if w_rd w =? length (u_rd (m_up m (w_on w))) then r_k r else size_of (w_head w) | None => size_of (w_head w) end.
(** What was written of it. *)
Definition given (m : mst K) (w : writing) : bytes := firstn (w_n w) (full_out (w_ka w) (w_head w) (came m (w_on w) (w_at w))).
(** All that client [k] was given. *)
Definition out_at (f : flow) (k : nat) : bytes := to_client K (f_m f) k ++ match f_wr f k with Some w => given (f_m f) w | None => [] end.
(** How far the octets of connection [c] are read. *)
Definition read_at (f : flow) (c : nat) : nat := u_pos (m_up (f_m f) c) + match f_rd f c with Some r => oh_len (r_head r) + r_k r | None => 0 end.

(** ** The steps *)
Record Quiet (f : flow) (m' : mst K) : Prop := mkQuiet {
  qt_rd : forall c r, f_rd f c = Some r -> u_rd (m_up m' c) = u_rd (m_up (f_m f) c);
  qt_wr : forall k w, f_wr f k = Some w -> cs_out (m_cl m' k) = cs_out (m_cl (f_m f) k) /\ cs_keep (m_cl m' k) = cs_keep (m_cl (f_m f) k) }.
(** The response of which the head can be made for the stream [s] of client
    [k]: on [c], number [j], from octet [p] on. *)
Inductive Ready (f : flow) (k : nat) (s : stream) : nat -> nat -> nat -> ohead -> Prop :=
| RyNow c r : f_rd f c = Some r -> r_cl r = k -> r_no r = so_no s ->
    Ready f k s c (length (u_rd (m_up (f_m f) c))) (u_pos (m_up (f_m f) c)) (r_head r)
| RyRead j e h n q : let c := m_src (f_m f) k (so_no s) in let x := came (f_m f) c (fst (rv_at e)) in
    so_fin s = Some j -> nth_error (u_rd (m_up (f_m f) c)) j = Some e -> opens q x = Some h -> oh_bound h = BLen n -> n <= length (content h x) ->
    so_resp s = Some (whole h (firstn n (content h x)), oh_why h) -> Ready f k s c j (fst (rv_at e)) h.
Definition with_n (w : writing) (n : nat) : writing := Wrg (w_no w) (w_on w) (w_rd w) (w_at w) (w_head w) (w_ka w) n.
Inductive fstep (f : flow) : flow -> Prop :=
| FPool m' : Mstep (f_m f) m' -> Quiet f m' -> fstep f (Flow m' (f_rd f) (f_wr f))
(** *** From the server *)
| FOpen c k a s sv h : let u := m_up (f_m f) c in f_rd f c = None -> u_own u = Some (k, a) -> cs_heap (m_cl (f_m f) k) a = Some s -> b_cur (u_back u) = Some sv -> s_put sv <> [] -> u_res u = false ->
    opens (meth_of (s_h sv)) (came (f_m f) c (u_pos u)) = Some h ->
    fstep f (Flow (f_m f) (put c (Some (Rdg k (so_no s) h 0)) (f_rd f)) (f_wr f))
| FMore c r n : let u := m_up (f_m f) c in f_rd f c = Some r -> u_own u <> None -> r_k r < n -> n <= length (content (r_head r) (came (f_m f) c (u_pos u))) -> in_bound (r_head r) n ->
    fstep f (Flow (f_m f) (put c (Some (Rdg (r_cl r) (r_no r) (r_head r) n)) (f_rd f)) (f_wr f))
| FLast c r n a s' m' : let u := m_up (f_m f) c in f_rd f c = Some r -> oh_bound (r_head r) = BLen n -> r_k r = n -> u_own u = Some (r_cl r, a) -> Mstep (f_m f) m' ->
    u_rd (m_up m' c) = u_rd u ++ [RdEv (no_msg (u_back u)) true (u_pos u, u_pos u + (oh_len (r_head r) + n))] ->
    cs_heap (m_cl m' (r_cl r)) a = Some s' -> so_resp s' = Some (whole (r_head r) (firstn n (content (r_head r) (came (f_m f) c (u_pos u)))), oh_why (r_head r)) ->
    fstep f (Flow m' (put c None (f_rd f)) (f_wr f))
(** *** To the client *)
| FHead k a s c j p h : let x := m_cl (f_m f) k in f_wr f k = None -> cs_cur x = Some a -> cs_sent x = false -> cs_heap x a = Some s -> so_int s = [] -> Ready f k s c j p h -> may_write h ->
    (oh_bound h = BEnd -> cs_keep x = false) ->
    fstep f (Flow (f_m f) (f_rd f) (put k (Some (Wrg (so_no s) c j p h (cs_keep x) 0)) (f_wr f)))
| FPass k w n : f_wr f k = Some w -> cs_cur (m_cl (f_m f) k) <> None -> w_n w < n -> n <= length (head_out (w_ka w) (w_head w)) + got (f_m f) (f_rd f (w_on w)) w ->
    fstep f (Flow (f_m f) (f_rd f) (put k (Some (with_n w n)) (f_wr f)))
| FEnd k w m' : let z := length (to_client K (f_m f) k) in f_wr f k = Some w -> Mstep (f_m f) m' -> w_n w = length (head_out (w_ka w) (w_head w)) + size_of (w_head w) ->
    cs_wr (m_cl m' k) = cs_wr (m_cl (f_m f) k) ++ [WrEv (w_no w) true (z, z + w_n w) (Some (w_rd w))] ->
    fstep f (Flow m' (f_rd f) (put k None (f_wr f))).

(** Nothing is under way. *)
Definition still (m : mst K) : flow := Flow m (fun _ => None) (fun _ => None).
Definition finit (f : flow) : Prop := exists m, minit K Sg m /\ f = still m.
Definition fhist : (nat -> flow) -> nat -> Prop := Hist.Hist finit fstep.
Inductive frun : flow -> Prop :=
| FR0 f : finit f -> frun f
| FRS f f' : frun f -> fstep f f' -> frun f'.
Lemma flow_hist_run h M n : fhist h M -> n <= M -> frun (h n).
Proof. intros [I St]. induction n as [|n IH]; intros L; [exact (FR0 _ I)|exact (FRS _ _ (IH ltac:(lia)) (St n L))]. Qed.

(** ** What the pool sees of it *)
(** Each step is one of the pool, or none of its business. *)
Theorem pool_sees f f' : fstep f f' -> f_m f' = f_m f \/ Mstep (f_m f) (f_m f').
Proof. intros S. destruct S; cbn; auto. Qed.
(** So each theorem about [mrun] holds of [f_m]. *)
Theorem pool_under f : frun f -> mrun K Sg kf cap thr tries (f_m f).
Proof. induction 1 as [f (m & I & ->)|f f' _ IH S]; [exact (MR0 _ _ _ _ _ _ _ I)|]. destruct (pool_sees _ _ S) as [->|X]; [exact IH|exact (MRS _ _ _ _ _ _ _ _ IH X)]. Qed.
(** And each execution of the pool is one of these, without anything under
    way. *)
Theorem pool_in h M : mhist K Sg kf cap thr tries h M -> fhist (fun n => still (h n)) M.
Proof. intros [I St]. split; [exists (h 0); auto|]. intros n L. apply FPool; [exact (St n L)|]. split; discriminate. Qed.
End RUN.
Arguments Flow {K}. Arguments f_m {K}. Arguments f_rd {K}. Arguments f_wr {K}.
