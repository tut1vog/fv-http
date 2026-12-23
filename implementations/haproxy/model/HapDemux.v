(** * IV132 to IV138: the caller of the parsing stages, h1_process_demux

    src/mux_h1.c, [h1_process_demux] (2251), with what surrounds it for a
    request: [h1_recv] (4193) puts octets in [h1c->ibuf]; [h1_process] and
    [h1_rcv_buf] call it; [h1_fastfwd] (5487) hands payload on without it.
    The state is that of the C program ([dst]): the input buffer, the
    fields of [h1s->req], what the HTX message was given, and how the
    demultiplexer stands.  One call is a loop over the stages at an offset
    [total] into the buffer ([dloc]); octets leave the buffer when the call
    returns ([XLeave], b_del), and do not when it fails.

    The stages are parameters or contracts: the header calls of [istages],
    the trailer calls of [is_tlr], the body calls as [h1_parse_msg_data] is
    specified ([BodyRun], [BStop]; Verif/BodySpecs.v).  This relation is
    read from the C code, no proof connects the two (H8j).  It does not
    mention [HapInc.IncRun] nor [HapState.HapRun]; that its runs are runs
    of a request is a theorem (HapDemuxSem.v).

    Ends are kept apart ([dstat], IV138), each with its condition:
    - [DBlk]: the request is complete, the input side blocks;
    - [DRefuse]: a stage or the checks after it refused the octets;
    - [DLimit]: an element fills the whole input buffer, or what was parsed
      does not fit an empty HTX message.  Not a verdict on the format;
    - [DCut]: the environment: the peer closed before the end of the
      message, or the connection failed;
    - [DOther]: no stream could be created for a parsed header section.
    A call that has begun always has a next step that is none of the
    abstract exits ([HapDemuxSem.call_next]) and comes back after at most
    five ([call_decr]).  That does not exclude the abstract ones: [DRoom]
    and [DNoStream] can be possible in the same state.  Every other step
    of a call has its ground in the state or in what a stage answered
    ([step_ground]).

    Fixed: a request on a frontend connection, in the configuration of
    HapState.v; not the HTTP/2 preface, not a TCP connection upgraded to
    HTTP. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapInc HapBody.
Import ListNotations.

(** Where the room in the HTX message decides.  The message is not part of
    the state, so each of these is an abstraction: the step is possible
    whenever its stage is reached (for the last call of a section: whenever
    the section is read), beside the step that the stage itself takes.
    They over-approximate these branches of the C code (H8k4):
    - [RmHead]: h1_parse_msg_hdrs, [!max];
    - [RmUndo]: h1_postparse_req_hdrs, the section larger than [max] and
      the message not empty (output_full);
    - [RmHeadBig]: the same with an empty message (431), or a failure of
      htx_add_stline or htx_add_all_headers;
    - [RmTlr]: h1_parse_msg_tlrs, [!max], or trailers larger than [max]
      with a message that is not empty (output_full);
    - [RmTlrBig]: the same with an empty message, or the message refuses
      the trailers for want of room.
    For the body the room shows in the contract: [BStop] with [BFull]. *)
Inductive room := RmHead | RmUndo | RmHeadBig | RmTlr | RmTlrBig.

Inductive dstat := DGo | DBlk | DRefuse (s : hmst) (pos : nat) | DLimit | DCut | DOther.

(** [LOut]: between two calls.  [LLoop t]: at the head of the loop, [t]
    octets used by this call.  [LLeave t c]: after the loop, without error;
    [c]: H1S_F_RX_CONGESTED, input was left for want of room. *)
Inductive dloc := LOut | LLoop (t : nat) | LLeave (t : nat) (c : bool).

Section DEMUX.
Variable K : Type.
Variable C : istages K.
(** What an output-full reset keeps of the flags of the parse it undoes
    (h1_postparse_req_hdrs, output_full: h1m_init_req, then the flags of
    Connection again).  [None]: the message always had room for a header
    section. *)
Variable rk : N -> option K.
(** How many octets the input buffer takes ([buf_room_for_htx_data] = 0
    from there on). *)
Variable cap : nat.

Record dst := DSt {
  d_buf : octs;           (* h1c->ibuf, from its head *)
  d_st : hmst;            (* h1s->req.state *)
  d_next : nat;           (* req.next, written by the header parser *)
  d_keep : K;             (* req.flags, while in the header section *)
  d_flags : N; d_curr : N; d_body : N;       (* the same field afterwards, req.curr_len, req.body_len *)
  d_line : option hline; d_hdrs : list hfield; d_data : octs; d_tlrs : list hfield;   (* handed on *)
  d_sc : bool;            (* the stream exists: h1c->state is H1_CS_RUNNING *)
  d_eos : bool;           (* H1C_F_EOS *)
  d_stat : dstat
}.

Definition dst0 : dst := DSt [] (MHdr (sv_st K (is_first K C))) (sv_next K (is_first K C)) (sv_keep K (is_first K C)) 0 0 0 None [] [] [] false false DGo.

Definition set_buf (w : dst) (b : octs) : dst :=
  DSt b (d_st w) (d_next w) (d_keep w) (d_flags w) (d_curr w) (d_body w) (d_line w) (d_hdrs w) (d_data w) (d_tlrs w) (d_sc w) (d_eos w) (d_stat w).
Definition set_stat (w : dst) (s : dstat) : dst :=
  DSt (d_buf w) (d_st w) (d_next w) (d_keep w) (d_flags w) (d_curr w) (d_body w) (d_line w) (d_hdrs w) (d_data w) (d_tlrs w) (d_sc w) (d_eos w) s.
Definition set_eos (w : dst) : dst :=
  DSt (d_buf w) (d_st w) (d_next w) (d_keep w) (d_flags w) (d_curr w) (d_body w) (d_line w) (d_hdrs w) (d_data w) (d_tlrs w) (d_sc w) true (d_stat w).
Definition set_sc (w : dst) : dst :=
  DSt (d_buf w) (d_st w) (d_next w) (d_keep w) (d_flags w) (d_curr w) (d_body w) (d_line w) (d_hdrs w) (d_data w) (d_tlrs w) true (d_eos w) (d_stat w).
(** The parser's state after a header call that did not finish. *)
Definition set_hdr (w : dst) (s : isave K) (b : octs) : dst :=
  DSt b (MHdr (sv_st K s)) (sv_next K s) (sv_keep K s) (d_flags w) (d_curr w) (d_body w) (d_line w) (d_hdrs w) (d_data w) (d_tlrs w) (d_sc w) (d_eos w) (d_stat w).
(** After one that did: h1_postparse_req_hdrs has filled the message. *)
Definition set_req (w : dst) (n : nat) (st : hmst) (fl len : N) (l : hline) (hs : list hfield) (b : octs) : dst :=
  DSt b st n (d_keep w) fl len len (Some l) hs [] [] (d_sc w) (d_eos w) (d_stat w).
(** After a body call that left [st], [curr], [body], and handed on [d]. *)
Definition set_body (w : dst) (st : hmst) (curr body : N) (d b : octs) : dst :=
  DSt b st (d_next w) (d_keep w) (d_flags w) curr body (d_line w) (d_hdrs w) d (d_tlrs w) (d_sc w) (d_eos w) (d_stat w).
Definition set_tlr (w : dst) (ts : list hfield) : dst :=
  DSt (d_buf w) MDone (d_next w) (d_keep w) (d_flags w) (d_curr w) (d_body w) (d_line w) (d_hdrs w) (d_data w) ts (d_sc w) (d_eos w) (d_stat w).

(** The header parser's saved state. *)
Definition d_sv (k : nat) (w : dst) : isave K := ISave K k (d_next w) (d_keep w).
Definition isfull (b : octs) : Prop := cap <= length b.
Definition inbody (s : hmst) : Prop := s = MSize \/ s = MData \/ s = MCrlf.

(** The request as a body function finds it: [h1m], and the octets from the
    offset on. *)
Definition d_view (w : dst) (t : nat) : hapreq :=
  HReq (d_st w) (d_flags w) (d_curr w) (d_body w) (d_next w) None (skipn t (d_buf w)) (d_line w) (d_hdrs w) (d_data w) (d_tlrs w).

(** A call of [h1_parse_msg_data] at the offset [t] (BodySpecs.data_post).
    Afterwards the buffer has the same length and, from the octets used
    on, the content that the events left; before that nothing is said of
    it.  A failed call says nothing of what the message holds.  A size line
    that has not ended when it is alone in a full buffer is [RdLimit] and
    not a wait. *)
Inductive bdret := RdOk (used : nat) | RdErr (s : hmst) (pos : nat) | RdLimit.
Definition BodyCall (w : dst) (t : nat) (r : bdret) (ev : list hapev) (w' : dst) : Prop :=
  exists q', BodyRun (whole K C (sv_keep K (is_first K C))) (d_view w t) ev q' /\
    length (d_buf w') = length (d_buf w) /\ skipn (t + length (b_used ev)) (d_buf w') = q_buf q' /\
    (exists d, w' = set_body w (q_state q') (q_curr q') (q_body q') d (d_buf w') /\ (q_err q' = None -> d = d_data w ++ b_pay ev)) /\
    match r with
    | RdOk u => q_err q' = None /\ u = length (b_used ev) /\
        (BStop (whole K C (sv_keep K (is_first K C))) q' \/ q_state q' = MData /\ q_curr q' = 0%N /\ q_buf q' = []) /\
        ~ (u = 0 /\ t = 0 /\ isfull (d_buf w) /\ q_state q' = MSize)
    | RdErr s p => q_err q' = Some (s, p)
    | RdLimit => q_err q' = None /\ t = 0 /\ isfull (d_buf w) /\ b_used ev = [] /\ q_state q' = MSize /\ BWait (whole K C (sv_keep K (is_first K C))) q'
    end.

Inductive dev :=
| DRecv (d : octs)            (* h1_recv: octets from the connection *)
| DEos | DReset               (* the peer closed; the connection failed *)
| DFwd (d x : octs)           (* h1_fastfwd: [d] received, [x] handed on *)
| DEnter | DReturn            (* h1_process_demux *)
| DNoStream                   (* h1s_new_sc failed *)
| DHead (k : nat) (r : incret K)     (* h1_handle_headers, from the state [k] *)
| DBody (r : bdret) (ev : list hapev)
| DTlr (r : tlrret)
| DRoom (c : room)            (* a stage could not start or not keep its result: no room in the HTX message *)
| DIdle                       (* nothing to parse *)
| DDone.                      (* H1_MSG_DONE: block the input side *)

Definition dev_recv (e : dev) : octs := match e with DRecv d | DFwd d _ => d | _ => [] end.
Definition d_recvd (tr : list dev) : octs := flat_map dev_recv tr.

Inductive DStep : dloc * dst -> dev -> dloc * dst -> Prop :=
(* the connection *)
| XRecv w d : d_stat w = DGo \/ d_stat w = DBlk -> d_eos w = false -> d <> [] -> length (d_buf w) + length d <= cap ->
    DStep (LOut, w) (DRecv d) (LOut, set_buf w (d_buf w ++ d))
| XEos w : d_eos w = false -> DStep (LOut, w) DEos (LOut, set_eos w)
| XReset w : d_stat w = DGo -> DStep (LOut, w) DReset (LOut, set_stat w DCut)
(* payload that does not go through a call: what the buffer holds first, then what arrives *)
| XFwd w d x y : d_stat w = DGo -> d_eos w = false -> d_sc w = true -> d_st w = MData -> x <> [] -> d_buf w ++ d = x ++ y ->
    d = [] \/ y = [] -> (N.of_nat (length x) <= d_curr w)%N ->
    DStep (LOut, w) (DFwd d x)
      (LOut, set_body w (if (d_curr w - N.of_nat (length x) =? 0)%N then (if hflag F_CHNK (d_flags w) then MCrlf else MDone) else MData)
               (d_curr w - N.of_nat (length x)) (d_body w) (d_data w ++ x) y)
(* a call begins, unless the request is complete or has failed *)
| XEnter w : d_stat w = DGo -> DStep (LOut, w) DEnter (LLoop 0, w)
(* the header section *)
| XHeadIdle w t k : d_st w = MHdr k -> d_buf w = [] -> DStep (LLoop t, w) DIdle (LLeave t false, w)
| XHeadRoom w t k : d_st w = MHdr k -> DStep (LLoop t, w) (DRoom RmHead) (LLeave t false, w)
| XHeadWait w t k s b : d_st w = MHdr k -> d_buf w <> [] -> is_call K C (d_sv k w) (skipn t (d_buf w)) (InWait K s b) ->
    ~ (t = 0 /\ isfull (d_buf w)) ->
    DStep (LLoop t, w) (DHead k (InWait K s b)) (LLeave t false, set_hdr w s (firstn t (d_buf w) ++ b))
| XHeadLimit w t k s b : d_st w = MHdr k -> d_buf w <> [] -> is_call K C (d_sv k w) (skipn t (d_buf w)) (InWait K s b) ->
    t = 0 -> isfull (d_buf w) ->
    DStep (LLoop t, w) (DHead k (InWait K s b)) (LOut, set_stat (set_hdr w s (firstn t (d_buf w) ++ b)) DLimit)
| XHeadErr w t k j p : d_st w = MHdr k -> d_buf w <> [] -> is_call K C (d_sv k w) (skipn t (d_buf w)) (InErr K j p) ->
    DStep (LLoop t, w) (DHead k (InErr K j p)) (LOut, set_stat w (DRefuse (MHdr j) p))
| XHead w t k n st fl len l hs b : d_st w = MHdr k -> d_buf w <> [] ->
    is_call K C (d_sv k w) (skipn t (d_buf w)) (InDone K n st fl len l hs b) ->
    DStep (LLoop t, w) (DHead k (InDone K n st fl len l hs b)) (LLoop (t + n), set_req w n st fl len l hs (firstn t (d_buf w) ++ b))
(* the section was read but the message has no room: undone, the rewritten octets excepted *)
| XHeadUndo w t k n st fl len l hs b k' : rk fl = Some k' -> d_st w = MHdr k -> d_buf w <> [] ->
    is_call K C (d_sv k w) (skipn t (d_buf w)) (InDone K n st fl len l hs b) ->
    DStep (LLoop t, w) (DRoom RmUndo) (LLeave t true, set_hdr w (ISave K 0 0 k') (firstn t (d_buf w) ++ b))
(* and the message is empty *)
| XHeadBig w t k n st fl len l hs b : d_st w = MHdr k -> d_buf w <> [] ->
    is_call K C (d_sv k w) (skipn t (d_buf w)) (InDone K n st fl len l hs b) ->
    DStep (LLoop t, w) (DRoom RmHeadBig) (LOut, set_stat w DLimit)
(* the body *)
| XBody w t u ev w' : inbody (d_st w) -> BodyCall w t (RdOk u) ev w' ->
    DStep (LLoop t, w) (DBody (RdOk u) ev)
      (match d_st w' with
       | MTlr | MDone => LLoop (t + u)
       | MData => LLeave (t + u) (negb (Nat.eqb (t + u) (length (d_buf w'))))
       | _ => LLeave (t + u) false
       end, w')
| XBodyErr w t s p ev w' : inbody (d_st w) -> BodyCall w t (RdErr s p) ev w' ->
    DStep (LLoop t, w) (DBody (RdErr s p) ev) (LOut, set_stat w' (DRefuse s p))
| XBodyLimit w t ev w' : inbody (d_st w) -> BodyCall w t RdLimit ev w' ->
    DStep (LLoop t, w) (DBody RdLimit ev) (LOut, set_stat w' DLimit)
(* the trailers: each call reads them from their start *)
| XTlrIdle w t : d_st w = MTlr -> skipn t (d_buf w) = [] -> DStep (LLoop t, w) DIdle (LLeave t false, w)
| XTlrRoom w t : d_st w = MTlr -> skipn t (d_buf w) <> [] -> DStep (LLoop t, w) (DRoom RmTlr) (LLeave t true, w)
| XTlrWait w t : d_st w = MTlr -> skipn t (d_buf w) <> [] -> is_tlr K C (skipn t (d_buf w)) TrWait -> ~ (t = 0 /\ isfull (d_buf w)) ->
    DStep (LLoop t, w) (DTlr TrWait) (LLeave t false, w)
| XTlrLimit w t : d_st w = MTlr -> skipn t (d_buf w) <> [] -> is_tlr K C (skipn t (d_buf w)) TrWait -> t = 0 -> isfull (d_buf w) ->
    DStep (LLoop t, w) (DTlr TrWait) (LOut, set_stat w DLimit)
| XTlrErr w t p : d_st w = MTlr -> skipn t (d_buf w) <> [] -> is_tlr K C (skipn t (d_buf w)) (TrErr p) ->
    DStep (LLoop t, w) (DTlr (TrErr p)) (LOut, set_stat w (DRefuse MTlr p))
| XTlr w t n ts : d_st w = MTlr -> skipn t (d_buf w) <> [] -> is_tlr K C (skipn t (d_buf w)) (TrDone n ts) ->
    DStep (LLoop t, w) (DTlr (TrDone n ts)) (LLoop (t + n), set_tlr w ts)
| XTlrBig w t n ts : d_st w = MTlr -> skipn t (d_buf w) <> [] -> is_tlr K C (skipn t (d_buf w)) (TrDone n ts) ->
    DStep (LLoop t, w) (DRoom RmTlrBig) (LOut, set_stat w DLimit)
(* the end of the message *)
| XDone w t : d_st w = MDone -> DStep (LLoop t, w) DDone (LLeave t false, set_stat w DBlk)
(* the return: the octets used are deleted, the stream is created once the header section is read,
   and a message that the peer cut short is reported *)
| XLeave w t c : (d_eos w = true -> c = true \/ d_st w = MDone) ->
    DStep (LLeave t c, w) DReturn
      (LOut, let w1 := set_buf w (skipn t (d_buf w)) in match d_st w with MHdr _ => w1 | _ => set_sc w1 end)
| XLeaveCut w t : d_eos w = true -> d_st w <> MDone ->
    DStep (LLeave t false, w) DReturn (LOut, set_stat (set_buf w (skipn t (d_buf w))) DCut)
| XNoStream w t c : (forall k, d_st w <> MHdr k) -> d_sc w = false ->
    DStep (LLeave t c, w) DNoStream (LOut, set_stat (set_buf w (skipn t (d_buf w))) DOther).

(** Runs from the start of a request, the latest step last.  [b]: what the
    previous request left in the buffer. *)
Inductive DRun (b : octs) : list dev -> dloc * dst -> Prop :=
| DRun0 : length b <= cap -> DRun b [] (LOut, set_buf dst0 b)
| DRunS tr x e y : DRun b tr x -> DStep x e y -> DRun b (tr ++ [e]) y.

(** The environment's events, and the call's own. *)
Definition dev_env (e : dev) : bool := match e with DRecv _ | DEos | DReset | DFwd _ _ => true | _ => false end.
End DEMUX.
