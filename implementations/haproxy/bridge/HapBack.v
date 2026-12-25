(** * One back connection of HAProxy (IV395 to IV402)

    What the HTTP/1 multiplexer keeps of one connection to a server and how
    it changes, for the direction from HAProxy to the server (HAProxy
    3.5.0, src/mux_h1.c), written by reading the code.  That the C code
    makes only these steps is IV-O387; it is not proved.

    Three things are kept apart (IV397, IV398):
    - the text of a message, [HapEmit.W]: what its stream writes if it
      writes all of it.  A value of the model; the code never has it in one
      place;
    - [b_put]: the octets that entered the output buffer h1c->obuf, for all
      streams so far.  The functions h1_make_* write into that buffer
      directly;
    - [b_sent]: the octets that [snd_buf] took from it, that is, that the
      kernel accepted.  Not what the server received.
    [b_put], [b_sent], [b_lost] and [b_log] are records of the past; no
    step looks at them.

    The steps and where they are in the code:
    - [BAttach]: [h1_init] with [h1c_bck_stream_new] for the first stream,
      [h1_attach] for a later one.  The caller takes a connection only when
      [h1_avail_streams] is not 0, that is, in state H1_CS_IDLE;
      [h1_attach] refuses when an error is noted.  The output buffer may
      still hold octets of the stream before;
    - [BPut]: [h1_snd_buf], [h1_process_mux]: one piece, [HapEmit.wstep],
      at the end of the buffer.  Nothing once an error is noted;
    - [BSent]: [h1_send]: octets leave at the front;
    - [BErr], [BDrop]: an error is noted (H1C_F_ERR_PENDING, H1C_F_ERROR),
      or the connection is given up (timeout, taken from the pool); the
      buffer is then emptied ([b_reset] in [h1_send], [h1_release]);
    - [BShut]: [h1_shut] with [h1s_must_shut_conn];
    - [BDetach]: [h1_detach], [h1s_destroy]: the connection is kept only
      under [keeps], the condition of [h1s_destroy];
    - [BClose]: an idle connection is closed: the server closed it, sent
      octets that nobody asked for, or there is no room in the pool;
    - [BFin]: [h1_shutw_conn] once the buffer is empty.

    What the server answers is not modelled; the stream's end takes from it
    the two facts that the code looks at ([rsp]).  A protocol switch (101)
    and CONNECT are outside: see docs/iv-viii-b2.md.

    Nothing here says that messages follow each other whole, or in what
    order: these are theorems ([lifecycle/HapBackConn.v]).  No axiom. *)
From Stdlib Require Import List Bool NArith.
From FvHttp Require Import Bytes.
From FvHapBridge Require Import HapHtx HapEmit.
Import ListNotations.
Local Open Scope list_scope.

(** h1c->state, back side. *)
Inductive cph := CIdle | CRun | CClosing | CClosed.

(** A stream: its message with the connection options that hold for it, how
    far it is written, and what it has written. *)
Record strm := Strm { s_p : phi; s_h : htx; s_c : wcfg; s_put : bytes }.

Record bst := Bst {
  b_ph : cph;
  b_cur : option strm;           (* h1c->h1s *)
  b_buf : bytes;                 (* h1c->obuf *)
  b_err : bool;                  (* H1C_F_ERR_PENDING or H1C_F_ERROR *)
  b_put : bytes;                 (* all that entered the buffer *)
  b_sent : bytes;                (* all that the kernel accepted *)
  b_lost : bytes;                (* all that was dropped from the buffer *)
  b_log : list (phi * htx)       (* the messages of the streams, by attachment *)
}.
Definition b0 : bst := Bst CIdle None [] false [] [] [] [].

(** What a stream's end takes from the response: it was read to its end
    (state H1_MSG_DONE, no octet missing), and neither it nor the
    connection's input speaks against another request. *)
Record rsp := Rsp { rs_done : bool; rs_kal : bool }.

(** The condition of [h1s_destroy] to set H1_CS_IDLE.  About the request
    side it looks at the parser state, at the length still to be written,
    and at the mode. *)
Definition is_run (c : cph) : bool := match c with CRun => true | _ => false end.
Definition is_done (w : wph) : bool := match w with PDone => true | _ => false end.
Definition keeps (b : bst) (s : strm) (r : rsp) : bool :=
  let w := fst (s_c s) in
  is_run (b_ph b) && negb (b_err b) && is_done (w_ph w) && ((w_curr w =? 0)%N || w_less w) && negb (w_want_clo w) && rs_done r && rs_kal r.
Definition closing (c : cph) : cph := match c with CClosed => CClosed | _ => CClosing end.

(** What can be observed of a step. *)
Inductive bev := EAttach (p : phi) (h : htx) | EPut (o : bytes) | ESent (x : bytes) | EErr | EDrop (x : bytes) | EShut | EDetach (r : rsp) | EClose | EFin.

Inductive bstep : bst -> bev -> bst -> Prop :=
| BAttach b p h : b_ph b = CIdle -> b_cur b = None -> b_err b = false ->
    bstep b (EAttach p h) (Bst CRun (Some (Strm p h (w0, hx_blks h) [])) (b_buf b) false (b_put b) (b_sent b) (b_lost b) (b_log b ++ [(p, h)]))
| BPut b s o c : b_cur b = Some s -> b_err b = false -> b_ph b <> CClosed -> wstep (s_p s) (hx_eom (s_h s)) (s_c s) o c ->
    bstep b (EPut o) (Bst (b_ph b) (Some (Strm (s_p s) (s_h s) c (s_put s ++ o))) (b_buf b ++ o) false (b_put b ++ o) (b_sent b) (b_lost b) (b_log b))
| BSent b x y : b_buf b = x ++ y -> x <> [] -> b_err b = false -> b_ph b <> CClosed ->
    bstep b (ESent x) (Bst (b_ph b) (b_cur b) y false (b_put b) (b_sent b ++ x) (b_lost b) (b_log b))
| BErr b : bstep b EErr (Bst (b_ph b) (b_cur b) (b_buf b) true (b_put b) (b_sent b) (b_lost b) (b_log b))
| BDrop b : b_err b = true ->
    bstep b (EDrop (b_buf b)) (Bst (b_ph b) (b_cur b) [] true (b_put b) (b_sent b) (b_lost b ++ b_buf b) (b_log b))
| BShut b s : b_cur b = Some s ->
    bstep b EShut (Bst (closing (b_ph b)) (b_cur b) (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) (b_log b))
| BDetach b s r : b_cur b = Some s ->
    bstep b (EDetach r) (Bst (if keeps b s r then CIdle else closing (b_ph b)) None (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) (b_log b))
| BClose b : b_ph b = CIdle ->
    bstep b EClose (Bst CClosing (b_cur b) (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) (b_log b))
| BFin b : b_ph b = CClosing -> b_buf b = [] -> b_err b = false ->
    bstep b EFin (Bst CClosed (b_cur b) [] false (b_put b) (b_sent b) (b_lost b) (b_log b)).

Inductive brun (b : bst) : list bev -> bst -> Prop :=
| BR0 : brun b [] b
| BRS es b1 e b2 : brun b es b1 -> bstep b1 e b2 -> brun b (es ++ [e]) b2.
