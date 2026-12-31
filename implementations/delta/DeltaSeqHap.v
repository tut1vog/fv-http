(** * IV1063, IV1064 (file DeltaSeqHap): HAProxy on one server connection,
      any number of requests, by length or chunked

    [DeltaChunkRun.C_ch] has one chunked request, and no way on from it.
    Here the steps of a chunked request stand beside those of the role
    [DMHaproxy.HapProxy], which has the client connection, the streams, the
    server connection and its end, and does not change:

    - [XStream]: a stream is made for a chunked request ([chunk_dom]).  From
      there on the steps of before hold for it: it waits, it is given the
      connection ([HTake]), its response is read ([HFinal]) and passed on
      ([HPut]), also when the request is not all there yet;
    - [XHead], [XBody]: a piece of its header section, or of its body
      ([DeltaChunkOut.cstep]), enters the output buffer.  The reader of the
      client must have the content ([Given]);
    - at the last piece the stream's writer is at its end, as one by length
      is ([wdone]).  So the condition of [h1s_destroy] ([HapBack.keeps]) is
      the same for both, and with it if the connection is used again.
      Giving up is the end of the stream before that: then [keeps] is false;
    - [XPutC] (IV1098): a response in chunks is passed on in chunks.

    [hx_t]: a record, no step looks at it: the text of each request of which
    the length is decided, by length when it is attached, in chunks when its
    last piece is made.  Of a body by length what is still to come stands
    there as zeros.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HapReqLine HapHeaders HapReq HapFwd.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From IVLife Require HapWire.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
From IVDelta Require Import DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead DeltaRespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** The message of a chunked request, for the stream: its lines. *)
Definition chk_msg (r : hrec) : htx := shape (front_of r) [] false.
Definition is_chk (h : htx) : bool := match hx_blks h with BSl _ _ _ f :: _ => sl_chnk f | _ => false end.
(** The writer at the end of a message; [c]: the connection is not kept. *)
Definition wdone (c : bool) : HapEmit.wst := WSt PDone true false false false false 0 0 true true false false c.

(** How far the header section and the body are written. *)
Record cw := Cw { cw_r : hrec; cw_h : bytes; cw_o : bytes; cw_d : bytes; cw_t : list field; cw_s : xst }.
Definition Front_of {A : Type} (a b : list A) : Prop := exists z, b = a ++ z.

Section RUN.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat).
Local Abbreviation Hstep := (hstep K Sg kf cap).
Local Abbreviation cur c := (snd (c_at c)).
Record hx := HX { hx_b : HapProxy.st K; hx_w : option cw; hx_t : list bytes }.
Definition Given (w : dst K) (d : bytes) (t : list field) (s : xst) : Prop :=
  Front_of d (d_data K w) /\ Front_of t (d_tlrs K w) /\ (s = XTlr \/ s = XDone -> d_st K w = MDone /\ d = d_data K w) /\ (s = XDone -> t = d_tlrs K w).
(** What stands for the body of a request by length: what was read, and
    zeros where it is to come ([DeltaAnyText.pad_now]). *)
Definition pad_of (w : dst K) : bytes := d_data K w ++ repeat x00 (N.to_nat (d_curr K w)).
Definition put_in (o : bytes) (c : wcfg) (s : strm) (b : bst) : bst :=
  Bst (b_ph b) (Some (Strm (s_p s) (s_h s) c (s_put s ++ o))) (b_buf b ++ o) false (b_put b ++ o) (b_sent b) (b_lost b) (b_log b).
Definition with_back (s : HapProxy.st K) (b : bst) : HapProxy.st K := let p := h_p s in
  HapProxy.H (h_c s) (Pr (p_heap p) (p_wait p) (p_fcur p) (p_bcur p) (p_fsent p) (p_fend p) (p_keep p) b (p_res p) (p_in p) (p_pos p) (p_got p) (p_out p)) (h_log s).
Local Abbreviation back s := (p_back (h_p s)).
(** The stream on the server connection is that of the client's request at
    hand, it is chunked, and nothing stands against writing. *)
Record Writes (s : HapProxy.st K) (sv : strm) : Prop := mkWrites {
  wr_here : exists a, p_bcur (h_p s) = Some a /\ p_fcur (h_p s) = Some a;
  wr_got : p_got (h_p s) = S (c_n (h_c s));
  wr_cur : b_cur (back s) = Some sv; wr_err : b_err (back s) = false; wr_ph : b_ph (back s) <> CClosed;
  wr_chk : is_chk (s_h sv) = true; wr_ok : w_ph (fst (s_c sv)) = PReq }.
Definition logged (s : HapProxy.st K) : nat := length (b_log (back s)).

Inductive hxstep : hx -> hx -> Prop :=
| XBase s s' w t : Hstep s s' -> logged s' = logged s -> hxstep (HX s w t) (HX s' w t)
(* the server connection is taken by a request by length, or a chunked one *)
| XLen s s' w t sv : Hstep s s' -> logged s' = S (logged s) -> b_cur (back s') = Some sv -> is_chk (s_h sv) = false -> hxstep (HX s w t) (HX s' None (t ++ [HapWire.whole_text (pad_of (cur (h_c s))) (s_p sv, s_h sv)]))
| XChk s s' w t sv : Hstep s s' -> logged s' = S (logged s) -> b_cur (back s') = Some sv -> is_chk (s_h sv) = true -> hxstep (HX s w t) (HX s' None t)
| XStream c p g a kp l t w : p_got p = c_n c -> p_wait p = None -> p_fcur p = None -> p_fend p = false -> p_heap p a = None -> (forall k, d_st K (cur c) <> MHdr k) ->
    d_line K (cur c) = Some l -> chunk_dom (rec_now K (cur c) l) = true -> refused (rec_now K (cur c) l) = false ->
    hxstep (HX (HapProxy.H c p g) w t) (HX (HapProxy.H c (open_stream p a (Some (chk_msg (rec_now K (cur c) l))) kp) g) w t)
| XHead0 s sv l x z t : Writes s sv -> d_line K (cur (h_c s)) = Some l -> chunk_head (s_p sv) (rec_now K (cur (h_c s)) l) = x ++ z -> x <> [] ->
    hxstep (HX s None t) (HX (with_back s (put_in x (s_c sv) sv (back s))) (Some (Cw (rec_now K (cur (h_c s)) l) z [] [] [] XSize)) t)
| XHead s sv r x z t : Writes s sv -> x <> [] ->
    hxstep (HX s (Some (Cw r (x ++ z) [] [] [] XSize)) t) (HX (with_back s (put_in x (s_c sv) sv (back s))) (Some (Cw r z [] [] [] XSize)) t)
| XBody s sv r o0 d0 t0 q0 o d tl q t : Writes s sv -> cstep q0 o d tl q -> Given (cur (h_c s)) (d0 ++ d) (t0 ++ tl) q -> q <> XDone ->
    hxstep (HX s (Some (Cw r [] o0 d0 t0 q0)) t) (HX (with_back s (put_in o (s_c sv) sv (back s))) (Some (Cw r [] (o0 ++ o) (d0 ++ d) (t0 ++ tl) q)) t)
| XLast s sv r o0 d0 t0 q0 o d tl c t : Writes s sv -> cstep q0 o d tl XDone -> Given (cur (h_c s)) (d0 ++ d) (t0 ++ tl) XDone ->
    hxstep (HX s (Some (Cw r [] o0 d0 t0 q0)) t) (HX (with_back s (put_in o (wdone c, []) sv (back s))) (Some (Cw r [] (o0 ++ o) (d0 ++ d) (t0 ++ tl) XDone)) (t ++ [s_put sv ++ o]))
(* a response that was read whole, in chunks, is written, in chunks of its own ([HapProxy.HPut] has those with a length) *)
| XPutC c hp wt bc fe kp bk rs i pos got z g a s r why o w t : hp a = Some s -> so_int s = [] -> so_resp s = Some (r, why) -> chk_ok r -> crun XSize o (rp_body r) [] XDone ->
    hxstep (HX (HapProxy.H c (Pr hp wt (Some a) bc false fe kp bk rs i pos got z) g) w t)
      (HX (HapProxy.H c (Pr (upd hp a (Some (Stream (so_req s) [] None (so_lab s) None (so_no s)))) wt (Some a) bc true fe kp bk rs i pos got (z ++ chk_text kp why r ++ o))
        (Log (g_for g) (g_put g) (g_whole g) (g_rd g) (g_wr g ++ [WrEv (pred got) true (length z, length z + length (chk_text kp why r ++ o)) (so_fin s)]))) w t).
End RUN.
