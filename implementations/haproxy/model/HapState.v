(** * IV95: HAProxy's own state of one HTTP/1 request, and its stage calls

    HAProxy 3.5.0 reads a request with one buffer and one [struct h1m].
    [h1_process_demux] (src/mux_h1.c) calls a stage function by
    [h1m->state] on what the input buffer [ibuf] holds, deletes what the
    call consumed ([b_del]), and hands the result to the stream.  This file
    is that state and those calls, for one request, in HAProxy's terms:
    it is not nginx's request state, and it does not follow the shape of a
    candidate theory.

    - The message state is the enumeration [h1m_state], the header states
      included: a header call that runs out of input writes the state and
      the position it reached ([h1m->state], [h1m->next]) although it
      consumes nothing.
    - [h1m->flags] is kept as the word it is, with the masks of
      include/haproxy/h1.h; what a later stage reads from it ([H1_MF_CHNK],
      [H1_MF_CLEN]) is read from the word.
    - [curr_len] and [body_len] are the two counters of the body stages.
    - Payload goes to the stream as it arrives.  A call may hand on less
      than the buffer holds (the room in the HTX buffer decides), so the
      size of a piece is not determined here ([SData]).
    - An error records a position.  For the header and trailer stages it is
      the one the stage gives: the parser's own for a parse error, that of
      the checks after the parser for a refusal by them (H8f).  For the size line and the CRLF it is read
      from the negative return value, and [SizeRet] and [CrlfRet] only say
      that this value is negative: the position there is an
      over-approximation, any that the return value can encode (H8k6).
      A wait records the stage only.

    Two stage functions are parameters ([hstages]): the header section
    ([h1_parse_msg_hdrs]) and the trailer section ([h1_parse_msg_tlrs]).
    What this line needs of them is in [StagesOk]; what of that is proved
    of the C code, and what is not, is the table of docs/iv-hap-v1.md.
    The size line and the CRLF are the interfaces of [HapChunk].

    Read from the source, not proved: that the loop of
    [h1_process_demux] makes these calls in this order (H8j), and the
    assignments of the body stages (H8g).

    Fixed here (H15 in docs/pc-evidence.tsv): HAProxy 3.5.0, a request on a
    plain TCP bind in mode http, [HTTP_HRD_UNTRUSTED_DEFAULT], no
    accept-unsafe-violations-in-http-request ([err_pos = -2]), no upgrade
    to HTTP/2, no http-request rules, tune.bufsize and tune.http.maxhdr
    constant. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk.
Import ListNotations.

(** ** The state *)

(** [enum h1m_state]: [MHdr k] is one of [H1_MSG_RQBEFORE] (0) to
    [H1_MSG_LAST_LF] (25); after an error of the header section also 27,
    since the C code has stored [H1_MSG_DATA] when it refuses the
    Transfer-Encoding and Content-Length fields. *)
Inductive hmst := MHdr (k : nat) | MSize | MData | MCrlf | MTlr | MDone.

Definition F_CLEN : N := 1.       (* H1_MF_CLEN *)
Definition F_CHNK : N := 2.       (* H1_MF_CHNK *)
Definition hflag (m fl : N) : bool := negb (N.land fl m =? 0)%N.

(** The start line as the C code delimits it, and an entry of [hdr[]]. *)
Record hline := HLine { hl_m : octs; hl_u : octs; hl_v : octs }.
Definition hfield := (octs * octs)%type.

Record hapreq := HReq {
  q_state : hmst;             (* h1m->state *)
  q_flags : N;                (* h1m->flags *)
  q_curr : N;                 (* h1m->curr_len *)
  q_body : N;                 (* h1m->body_len *)
  q_next : nat;               (* h1m->next, written by the header parser *)
  q_err : option (hmst * nat);(* h1m->err_state, h1m->err_pos; [None]: no error *)
  q_buf : octs;               (* the octets of h1c->ibuf *)
  q_line : option hline;      (* the start line given to the stream *)
  q_hdrs : list hfield;       (* the header section given to the stream *)
  q_data : octs;              (* the payload given to the stream so far *)
  q_tlrs : list hfield        (* the trailers given to the stream *)
}.

(** [h1m_init_req] on a new h1s; the buffer may hold octets already. *)
Definition hapreq0 (b : octs) : hapreq := HReq (MHdr 0) 0 0 0 0 None b None [] [] [].

(** ** What the header and trailer stages return *)
Inductive headret :=
| HrWait (k next : nat)                                            (* 0; state and position reached *)
| HrErr (k pos : nat)                                              (* negative *)
| HrDone (n : nat) (st : hmst) (fl len : N) (l : hline) (hs : list hfield).
    (* [n] octets consumed; the next state, the flags, [curr_len = body_len = len] *)
Inductive tlrret := TrWait | TrErr (pos : nat) | TrDone (n : nat) (ts : list hfield).

Record hstages := HStages { st_head : octs -> headret -> Prop; st_tlr : octs -> tlrret -> Prop }.

(** The body stages that the header section can lead to. *)
Definition head_next (st : hmst) (fl len : N) : Prop :=
  match st with
  | MSize => hflag F_CHNK fl = true /\ len = 0%N
  | MData => hflag F_CHNK fl = false /\ hflag F_CLEN fl = true
  | MDone => hflag F_CHNK fl = false /\ len = 0%N
  | _ => False
  end.

(** The contracts of the two stages: a call that finishes consumes
    something, leads to a body stage that its flags allow, and depends on
    the octets it consumed only, whatever follows them. *)
Record StagesOk (C : hstages) : Prop := {
  head_bound : forall x n st fl len l hs, st_head C x (HrDone n st fl len l hs) -> 0 < n <= length x;
  head_state : forall x n st fl len l hs, st_head C x (HrDone n st fl len l hs) -> head_next st fl len;
  head_own : forall c x y st fl len l hs r, st_head C (c ++ x) (HrDone (length c) st fl len l hs) -> st_head C (c ++ y) r ->
    r = HrDone (length c) st fl len l hs;
  tlr_bound : forall x n ts, st_tlr C x (TrDone n ts) -> 0 < n <= length x;
  tlr_own : forall c x y ts r, st_tlr C (c ++ x) (TrDone (length c) ts) -> st_tlr C (c ++ y) r -> r = TrDone (length c) ts
}.

(** [StagesOk] is about the results a stage gives, so a stage that never
    gives one meets it ([HapWit.mute_ok]).  Whether it gives results is
    said apart, and none of the theorems on finished runs uses it:
    - [StageLive]: both stages can finish (the relations are not empty);
    - [StageTotal]: both give a result on every buffer;
    - [StageFun]: they give at most one.
    None of these is about the termination of a C function. *)
Definition StageLive (C : hstages) : Prop :=
  (exists x n st fl len l hs, st_head C x (HrDone n st fl len l hs)) /\ (exists x n ts, st_tlr C x (TrDone n ts)).
Definition StageTotal (C : hstages) : Prop :=
  (forall x, exists r, st_head C x r) /\ (forall x, exists r, st_tlr C x r).
Definition StageFun (C : hstages) : Prop :=
  (forall x r r', st_head C x r -> st_head C x r' -> r = r') /\ (forall x r r', st_tlr C x r -> st_tlr C x r' -> r = r').

(** ** IV98: the result of one stage call *)

(** Every result names the stage, what it consumed from the buffer, and
    what it gave to the stream; a wait says which stage, an error also a
    position. *)
Inductive hapev :=
| EvRecv (d : octs)                          (* the socket: octets appended to ibuf *)
| EvHead (c : octs) (l : hline) (hs : list hfield)    (* the stream starts here *)
| EvSize (c : octs) (n : N)
| EvData (d : octs)                          (* consumed and handed on *)
| EvCrlf (c : octs)
| EvTlr (c : octs) (ts : list hfield)
| EvEnd                                      (* a counted body that is complete: no octet *)
| EvWait (s : hmst)
| EvErr (s : hmst) (pos : nat).

Definition hev_recv (e : hapev) : octs := match e with EvRecv d => d | _ => [] end.
Definition hev_used (e : hapev) : octs :=
  match e with EvHead c _ _ | EvSize c _ | EvCrlf c | EvTlr c _ => c | EvData d => d | _ => [] end.

Definition q_eat (q : hapreq) (st : hmst) (n : nat) : hapreq :=
  HReq st (q_flags q) (q_curr q) (q_body q) (q_next q) (q_err q) (skipn n (q_buf q)) (q_line q) (q_hdrs q) (q_data q) (q_tlrs q).
Definition q_fail (q : hapreq) (pos : nat) : hapreq :=
  HReq (q_state q) (q_flags q) (q_curr q) (q_body q) (q_next q) (Some (q_state q, pos)) (q_buf q) (q_line q) (q_hdrs q)
       (q_data q) (q_tlrs q).

Section Steps.
  Variable C : hstages.

  (** One arrival or one stage call. *)
  Inductive HStage : hapreq -> hapev -> hapreq -> Prop :=
  | SRecv q d : q_err q = None ->
      HStage q (EvRecv d)
        (HReq (q_state q) (q_flags q) (q_curr q) (q_body q) (q_next q) None (q_buf q ++ d) (q_line q) (q_hdrs q) (q_data q) (q_tlrs q))
  | SHeadWait q k k' p : q_err q = None -> q_state q = MHdr k -> st_head C (q_buf q) (HrWait k' p) ->
      HStage q (EvWait (MHdr k'))
        (HReq (MHdr k') (q_flags q) (q_curr q) (q_body q) p None (q_buf q) (q_line q) (q_hdrs q) (q_data q) (q_tlrs q))
  | SHeadErr q k k' p : q_err q = None -> q_state q = MHdr k -> st_head C (q_buf q) (HrErr k' p) ->
      HStage q (EvErr (MHdr k') p)
        (HReq (MHdr k') (q_flags q) (q_curr q) (q_body q) p (Some (MHdr k', p)) (q_buf q) (q_line q) (q_hdrs q) (q_data q) (q_tlrs q))
  | SHead q k n st fl len l hs : q_err q = None -> q_state q = MHdr k -> st_head C (q_buf q) (HrDone n st fl len l hs) ->
      HStage q (EvHead (firstn n (q_buf q)) l hs)
        (HReq st fl len len n None (skipn n (q_buf q)) (Some l) hs [] [])
  | SData q k : q_err q = None -> q_state q = MData -> 0 < k -> k <= length (q_buf q) -> (N.of_nat k <= q_curr q)%N ->
      HStage q (EvData (firstn k (q_buf q)))
        (HReq (if (q_curr q - N.of_nat k =? 0)%N then (if hflag F_CHNK (q_flags q) then MCrlf else MDone) else MData)
              (q_flags q) (q_curr q - N.of_nat k) (q_body q) (q_next q) None (skipn k (q_buf q)) (q_line q) (q_hdrs q)
              (q_data q ++ firstn k (q_buf q)) (q_tlrs q))
  | SDataEnd q : q_err q = None -> q_state q = MData -> q_curr q = 0%N -> hflag F_CHNK (q_flags q) = false ->
      HStage q EvEnd (q_eat q MDone 0)
  | SDataWait q : q_err q = None -> q_state q = MData -> q_curr q <> 0%N -> q_buf q = [] ->
      HStage q (EvWait MData) q
  | SSize q r n : q_err q = None -> q_state q = MSize -> SizeRet (q_buf q) r n -> (0 < r)%Z ->
      HStage q (EvSize (firstn (Z.to_nat r) (q_buf q)) n)
        (HReq (if (n =? 0)%N then MTlr else MData) (q_flags q) n (q_body q + n) (q_next q) None (skipn (Z.to_nat r) (q_buf q))
              (q_line q) (q_hdrs q) (q_data q) (q_tlrs q))
  | SSizeWait q r n : q_err q = None -> q_state q = MSize -> SizeRet (q_buf q) r n -> r = 0%Z ->
      HStage q (EvWait MSize) q
  | SSizeErr q r n : q_err q = None -> q_state q = MSize -> SizeRet (q_buf q) r n -> (r < 0)%Z ->
      HStage q (EvErr MSize (length (q_buf q) - Z.to_nat (- r))) (q_fail q (length (q_buf q) - Z.to_nat (- r)))
  | SCrlf q r : q_err q = None -> q_state q = MCrlf -> CrlfRet (q_buf q) r -> (0 < r)%Z ->
      HStage q (EvCrlf (firstn (Z.to_nat r) (q_buf q))) (q_eat q MSize (Z.to_nat r))
  | SCrlfWait q r : q_err q = None -> q_state q = MCrlf -> CrlfRet (q_buf q) r -> r = 0%Z ->
      HStage q (EvWait MCrlf) q
  | SCrlfErr q r : q_err q = None -> q_state q = MCrlf -> CrlfRet (q_buf q) r -> (r < 0)%Z ->
      HStage q (EvErr MCrlf (length (q_buf q) - Z.to_nat (- r))) (q_fail q (length (q_buf q) - Z.to_nat (- r)))
  | STlr q n ts : q_err q = None -> q_state q = MTlr -> st_tlr C (q_buf q) (TrDone n ts) ->
      HStage q (EvTlr (firstn n (q_buf q)) ts)
        (HReq MDone (q_flags q) (q_curr q) (q_body q) (q_next q) None (skipn n (q_buf q)) (q_line q) (q_hdrs q) (q_data q) ts)
  | STlrWait q : q_err q = None -> q_state q = MTlr -> st_tlr C (q_buf q) TrWait ->
      HStage q (EvWait MTlr) q
  | STlrErr q p : q_err q = None -> q_state q = MTlr -> st_tlr C (q_buf q) (TrErr p) ->
      HStage q (EvErr MTlr p) (q_fail q p).

  (** Finite runs, the latest step last. *)
  Inductive HapRun : hapreq -> list hapev -> hapreq -> Prop :=
  | HRun0 q : HapRun q [] q
  | HRunS q h q1 e q2 : HapRun q h q1 -> HStage q1 e q2 -> HapRun q (h ++ [e]) q2.

  Lemma hrun_app q h1 q1 h2 q2 : HapRun q h1 q1 -> HapRun q1 h2 q2 -> HapRun q (h1 ++ h2) q2.
  Proof.
    intros H1 H2. induction H2 as [q1|q1 h2 q2 e q3 H2 IH St]; [rewrite app_nil_r; exact H1|].
    rewrite app_assoc. exact (HRunS _ _ _ _ _ (IH H1) St).
  Qed.
End Steps.
