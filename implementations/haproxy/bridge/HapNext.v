(** * IV296 to IV298: from one request to the next on a connection, as src/mux_h1.c does it

    [HapDemux] describes one request on an [h1c].  What follows is the path
    from there to the first call for the next request, for a frontend
    connection, read from HAProxy 3.5.0 (the file's hash is in
    pc-source/fingerprints.tsv):

    - [h1s_destroy] (1092), called by [h1s_finish_detach] (1199) when the
      stream is gone: it releases the [h1s] and decides between
      [H1_CS_IDLE] and closing;
    - [Idle]: [h1_recv] (4193) on a connection without a stream: octets
      are added to [ibuf], or the peer's end is noted;
    - [h1s_new] (958), called by [h1_process] (4377) through
      [h1c_frt_stream_new] (1005): a new [h1s], with [h1m_init_req]
      (include/haproxy/h1.h 511).

    Each of the three functions is written here as what it does to the
    fields that the path reads or writes, statement by statement; that the
    C code does so is read, not proved (IV-O300-1).  None of them says anything of
    [HapDemux]: that the next request starts in [dst0], on the octets that
    the last one left, is [next_start].

    [At] says which fields of the C structures the state [dst] of the
    semantics stands for.

    Not covered, each with its place in the code: [h1s_new] fails for want
    of memory (the buffer is emptied and the connection ends); the buffer
    begins with the HTTP/2 preface ([prefaced]: an error 405 on a
    connection that had a request before); a connection error; a tunnel; a
    backend connection; "option accept-unsafe-violations-in-http-request"
    ([err_pos] is then -1).  No HTTP here and no axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapDemux HapDemuxSem.
Import ListNotations.

(** ** The C structures *)

(** [struct h1m].  Of [state], [HapState.hmst] has the values that a
    request takes; [MHdr 0] is [H1_MSG_RQBEFORE]. *)
Record h1m := H1m { m_state : hmst; m_next : nat; m_flags : N; m_curr : N; m_body : N; m_ecode : N; m_epos : Z; m_estate : N }.

(** What the stages of a request have put into HTX messages so far: the
    start line, the fields, the data, the trailers.  Not a field of the C
    structure, but what its [rxbuf] and its stream were given. *)
Definition given := (option hline * list hfield * octs * list hfield)%type.

(** [struct h1s].  [s_blk]: [H1S_F_RX_BLK]; [s_kal]: [H1S_F_WANT_KAL];
    [s_bodyless]: [H1S_F_BODYLESS_REQ]; [s_rdone]: [res.state] is
    [H1_MSG_DONE]; [s_rshort]: octets of the response's Content-Length
    were not sent. *)
Record h1s := H1s { s_req : h1m; s_blk : bool; s_kal : bool; s_bodyless : bool; s_rdone : bool; s_rshort : bool; s_given : given }.

(** [enum h1_cs]; [COver]: [H1_CS_CLOSING] or [H1_CS_CLOSED]. *)
Inductive cstate := CIdle | CEmbryonic | CUpgrading | CRunning | CDraining | COver.
(** [struct h1c].  [c_err]: one of [H1C_F_ERR_PENDING], [H1C_F_ERROR],
    [H1C_F_ABRT_PENDING], [H1C_F_ABRTED]. *)
Record h1c := H1c { c_ibuf : octs; c_state : cstate; c_eos : bool; c_err : bool; c_h1s : option h1s }.

(** ** The functions *)

(** [h1m_init_req]: every field is assigned, whatever the memory held. *)
Definition h1m_init_req (_ : h1m) : h1m := H1m (MHdr 0) 0 0 0 0 0 (-2) 0.
(** [H1_MF_NO_PHDR | H1_MF_CLEAN_CONN_HDR] *)
Definition INIT_FL : N := 5120.
Definition or_flags (m : h1m) (f : N) : h1m := H1m (m_state m) (m_next m) (N.lor (m_flags m) f) (m_curr m) (m_body m) (m_ecode m) (m_epos m) (m_estate m).

(** [old]: what the memory from the pool held. *)
Definition h1s_new (old : h1m) (c : h1c) : h1c :=
  H1c (c_ibuf c) CEmbryonic (c_eos c) (c_err c) (Some (H1s (or_flags (h1m_init_req old) INIT_FL) false true false false false (None, [], [], []))).

Definition alive (s : cstate) : bool := match s with COver => false | _ => true end.
Definition is_done (s : hmst) : bool := match s with MDone => true | _ => false end.
Definition short_clen (s : h1s) : bool := (negb (m_curr (s_req s) =? 0)%N && negb (s_bodyless s)) || s_rshort s.
(** The condition under which the connection waits for another request. *)
Definition keeps (c : h1c) (s : h1s) : bool :=
  negb (c_eos c || c_err c) && negb (short_clen s) && alive (c_state c) && s_kal s && is_done (m_state (s_req s)) && s_rdone s.
Definition h1s_destroy (c : h1c) (s : h1s) : h1c := H1c (c_ibuf c) (if keeps c s then CIdle else COver) (c_eos c) (c_err c) None.

(** "PRI * HTTP/2.0", an empty line, "SM", an empty line, all there. *)
Definition preface : octs := map (fun n => match Byte.of_N n with Some b => b | None => Byte.x00 end)
  [80;82;73;32;42;32;72;84;84;80;47;50;46;48;13;10;13;10;83;77;13;10;13;10]%N.
Definition prefaced (b : octs) : Prop := exists z, b = preface ++ z.

(** ** The path *)
Section PATH.
Variable cap : nat.

(** The connection has no stream: [d] arrives, in any pieces; [e]: the
    peer's end was seen, after them. *)
Inductive Idle (c : h1c) : octs -> bool -> h1c -> Prop :=
| Idle0 : Idle c [] false c
| IdleRecv d c1 d1 : Idle c d false c1 -> c_state c1 = CIdle -> c_err c1 = false -> d1 <> [] -> length (c_ibuf c1) + length d1 <= cap ->
    Idle c (d ++ d1) false (H1c (c_ibuf c1 ++ d1) CIdle (c_eos c1) false (c_h1s c1))
| IdleEos d c1 : Idle c d false c1 -> c_state c1 = CIdle -> Idle c d true (H1c (c_ibuf c1) CIdle true (c_err c1) (c_h1s c1)).

(** The stream of [c] is detached; [d] and [e] while the connection waits;
    then [h1_process] finds octets and no stream. *)
Inductive Next (c : h1c) (d : octs) (e : bool) : h1c -> Prop :=
| NextNew s c2 old : c_h1s c = Some s -> Idle (h1s_destroy c s) d e c2 ->
    c_state c2 = CIdle -> c_h1s c2 = None -> c_err c2 = false -> c_ibuf c2 <> [] -> ~ prefaced (c_ibuf c2) ->
    Next c d e (h1s_new old c2).

Lemma idle_buf c d e c2 : Idle c d e c2 -> c_ibuf c2 = c_ibuf c ++ d /\ c_eos c2 = (e || c_eos c) /\ (d <> [] -> length (c_ibuf c ++ d) <= cap) /\ (c_state c2 = CIdle -> c_state c = CIdle).
Proof.
  induction 1 as [|d c1 d1 I (B & E & L & S) G Er N Lb|d c1 I (B & E & L & S) G]; cbn [c_ibuf c_eos c_state].
  - rewrite app_nil_r. repeat split; auto. contradiction.
  - rewrite app_assoc, <- B, E, length_app. repeat split; auto.
  - rewrite B. repeat split; auto.
Qed.

(** What the path needs of the state it begins in, and what it does with
    the octets: they are kept, and what arrives comes after them. *)
Theorem next_c c d e c' : Next c d e c' -> exists s old, c_h1s c = Some s /\ keeps c s = true /\ c_eos c = false /\ c_ibuf c' = c_ibuf c ++ d /\ c_eos c' = e /\
  (d <> [] -> length (c_ibuf c ++ d) <= cap) /\ c_state c' = CEmbryonic /\ c_h1s c' = c_h1s (h1s_new old c).
Proof.
  intros [s c2 old Es I G _ _ _ _]. exists s, old. destruct (idle_buf _ _ _ _ I) as (B & E & L & S). specialize (S G). cbn [h1s_destroy c_ibuf c_state c_eos] in *.
  destruct (keeps c s) eqn:Ke; [|discriminate S]. pose proof Ke as Ke'. unfold keeps in Ke'. rewrite !andb_true_iff in Ke'. destruct Ke' as [[[[[Ke' _] _] _] _] _].
  apply negb_true_iff, orb_false_iff in Ke' as [Eo _]. rewrite Eo, orb_false_r in E. cbn [h1s_new c_ibuf c_eos c_state c_h1s]. auto 10.
Qed.
End PATH.

(** ** The state of the semantics *)
Section AT.
Variable K : Type.
Variable C : istages K.
(** [h1m->flags] for what the header parser saves. *)
Variable kf : K -> N.

(** [d_flags] stands for [req.flags] after the header section, [d_keep]
    within it. *)
Definition msg_at (m : h1m) (w : dst K) : Prop :=
  m_state m = d_st K w /\ m_next m = d_next K w /\ m_curr m = d_curr K w /\ m_body m = d_body K w /\
  match d_st K w with MHdr _ => m_flags m = kf (d_keep K w) /\ d_flags K w = 0%N | _ => m_flags m = d_flags K w end.
Definition runs (s : cstate) : bool := match s with CRunning | CDraining => true | _ => false end.
Record At (c : h1c) (w : dst K) : Prop := {
  at_buf : c_ibuf c = d_buf K w;
  at_eos : c_eos c = d_eos K w;
  at_sc : runs (c_state c) = d_sc K w;
  at_h1s : exists s, c_h1s c = Some s /\ msg_at (s_req s) w /\ d_stat K w = (if s_blk s then DBlk else DGo) /\
    s_given s = (d_line K w, d_hdrs K w, d_data K w, d_tlrs K w)
}.

(** The parser's first state is the one of [h1m_init_req] and the two
    flags. *)
Record InitOk : Prop := {
  io_st : sv_st K (is_first K C) = 0;
  io_next : sv_next K (is_first K C) = 0;
  io_keep : kf (sv_keep K (is_first K C)) = INIT_FL;
  io_only : forall k, kf k = INIT_FL -> k = sv_keep K (is_first K C)
}.
Hypothesis IO : InitOk.

(** IV297: every field of the next request's state, from the functions
    above.  Nothing of the last request is left but its octets. *)
Theorem next_start cap c w d e c' w' : At c w -> Next cap c d e c' -> At c' w' ->
  d_st K w = MDone /\ (d_stat K w = DGo \/ d_stat K w = DBlk) /\ d_eos K w = false /\ (d <> [] -> length (d_buf K w ++ d) <= cap) /\
  w' = (if e then set_eos K (set_buf K (dst0 K C) (d_buf K w ++ d)) else set_buf K (dst0 K C) (d_buf K w ++ d)).
Proof.
  intros [B E S (s & Es & (M1 & _) & G & _)] N [B' E' S' (s' & Es' & (M1' & M2' & M3' & M4' & M5') & G' & Gv')].
  destruct (next_c _ _ _ _ _ N) as (s0 & old & Es0 & Ke & Eo & Eb & Ee & L & Cs & Hs).
  rewrite Es in Es0. injection Es0 as <-. rewrite Hs in Es'. cbn [h1s_new c_h1s] in Es'. injection Es' as <-. cbn [s_req s_blk s_given or_flags h1m_init_req m_state m_next m_flags m_curr m_body] in *.
  unfold keeps in Ke. rewrite !andb_true_iff in Ke. destruct Ke as [[_ D] _]. rewrite M1 in D.
  split; [destruct (d_st K w); try discriminate D; reflexivity|]. split; [rewrite G; destruct (s_blk s); auto|]. split; [congruence|]. rewrite <- B. split; [exact L|].
  rewrite Cs in S'. cbn [runs] in S'. rewrite <- M1' in M5'. destruct M5' as (M5' & M6'). symmetry in M5'. apply (io_only IO) in M5'. destruct IO as [I1 I2 _ _].
  destruct w' as [b st nx kp fl cu bo li hs da tl sc eo sta]. cbn [d_buf d_st d_next d_keep d_flags d_curr d_body d_line d_hdrs d_data d_tlrs d_sc d_eos d_stat] in *. injection Gv' as <- <- <- <-.
  unfold dst0. rewrite I1, I2. rewrite Eb in B'. rewrite Ee in E'. subst. destruct (c_eos c'); reflexivity.
Qed.
End AT.
