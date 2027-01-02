(** * DELTA-D3-A (file HapPool): HAProxy with many clients and a pool

    [HapProxy] is one client connection and one connection to a server.  Here
    is HAProxy 3.5.0 with any number of both.  Each step but two is a step of
    [HapProxy.hstep], of one client [k] and one connection [c]: [as_one] shows
    the two as a state of that model, and [after] puts the result back.  So the
    parser, the writer and the octets are as they were.  New is what decides
    which connection a request gets, and what becomes of one afterwards.

    Nothing here says who is behind a connection, or what a client sends:
    both only bring octets ([HRecv], [HFeed]), and any.

    The state has beside the clients and the connections:
    - [l_line t]: the connections without a request that thread [t] keeps for
      everybody, the one that was given back first at the head, each with the
      mark "safe" (srv->per_thr[t].idle_conns, .safe_conns and
      .idle_conn_list.  The two trees and the list are filled together, always
      at the end, and one server with one address has one key, so a lookup
      finds the oldest of its tree);
    - [l_sess k], [l_priv c]: a connection on which the server asked for NTLM
      or Negotiate belongs to the session of one client (CO_FL_PRIVATE), and
      waits there.

    The rules ([turn]), with their place in the source (docs/delta-d3-a.md):
    - [may_take]: be_reuse_connection, conn_backend_get.  http-reuse is "safe":
      the first request of a client connection ([so_no] is 0) gets a new
      connection.  A later one takes one of its session; or else the oldest
      unsafe one of its own thread, or if there is none the oldest safe one; or,
      if its own thread has none at all, one of another thread, any of them
      (the search there passes over one whose lock or takeover fails).  A new
      one is always possible;
    - [gives]: h1s_finish_detach, srv_add_to_idle_list: a connection that may be
      kept goes to the end of the line of the thread of its client, "safe" if
      it had a request before this one; or it is not wanted there (too many
      descriptors, more than were needed lately), and is not used again;
    - [Why]: when one without a request is closed;
    - [marks]: http_wait_for_response: who makes a connection private;
    - [MAgain]: back_handle_st_cer: another try, three at most, and only if
      nothing of the request was written (CF_WROTE_DATA); "retry-on" is
      "conn-failure";
    - [MMove]: h1_io_cb takes a connection out of the line while it looks at it,
      and puts it back at the end.

    Left open, so that there are more executions than the program has: a new
    connection while there is one to take, and when one is not wanted or is
    closed by the server.  There is no time.  That the C code makes only these
    steps was read, not proved.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMHaproxy Require Import HapProxy.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition put {T : Type} (k : nat) (v : T) (f : nat -> T) : nat -> T := fun j => if j =? k then v else f j.
Lemma put_at {T : Type} k (v : T) f : put k v f k = v. Proof. unfold put. now rewrite Nat.eqb_refl. Qed.
Lemma put_off {T : Type} k (v : T) f j : j <> k -> put k v f j = f j. Proof. unfold put. intros N. destruct (Nat.eqb_spec j k); [contradiction|reflexivity]. Qed.

(** ** The pool *)
Inductive cause :=
| Heard                                     (* octets came, and nobody had asked for any *)
| Ended                                     (* the server closed it, or it failed *)
| Oldest                                    (* srv_cleanup_idle_conns; too many descriptors *)
| Alone_ (k : nat)                          (* it was of this client's session, which is over *)
| Unwanted.                                 (* it was not taken into the pool *)
Record pool := Pool { l_line : nat -> list (nat * bool); l_sess : nat -> list nat; l_priv : nat -> option nat; l_gone : nat -> option cause }.
Definition pool0 : pool := Pool (fun _ => []) (fun _ => []) (fun _ => None) (fun _ => None).
Definition lacks (c : nat) (l : list (nat * bool)) : list (nat * bool) := filter (fun x => negb (fst x =? c)) l.
Definition leave (c : nat) (L : pool) : pool := Pool (fun t => lacks c (l_line L t)) (fun k => filter (fun d => negb (d =? c)) (l_sess L k)) (l_priv L) (l_gone L).
Definition lost (c : nat) (w : cause) (L : pool) : pool := let L' := leave c L in Pool (l_line L') (l_sess L') (l_priv L') (put c (Some w) (l_gone L')).
Definition join (t c : nat) (b : bool) (L : pool) : pool := Pool (put t (l_line L t ++ [(c, b)]) (l_line L)) (l_sess L) (l_priv L) (l_gone L).
Definition join_sess (k c : nat) (L : pool) : pool := Pool (l_line L) (put k (l_sess L k ++ [c]) (l_sess L)) (l_priv L) (l_gone L).
Definition seize (k c : nat) (L : pool) : pool := Pool (l_line L) (l_sess L) (put c (Some k) (l_priv L)) (l_gone L).
Definition Kept (L : pool) (c : nat) : Prop := (exists t b, In (c, b) (l_line L t)) \/ exists k, In c (l_sess L k).
Definition none_of (b : bool) (l : list (nat * bool)) : Prop := forall c, ~ In (c, b) l.

Section RULES.
(** The thread of each client connection.  It never changes: only
    connections to a server move (h1_takeover). *)
Variable thr : nat -> nat.

(** Client [k] may have [c] for its request number [no]. *)
Inductive may_take (L : pool) (k c no : nat) (used : bool) : Prop :=
| TkNew : used = false -> may_take L k c no used
| TkSess : no <> 0 -> In c (l_sess L k) -> may_take L k c no used
| TkOwn l b r : no <> 0 -> l_sess L k = [] -> l_line L (thr k) = l ++ (c, b) :: r -> none_of b l -> (b = true -> none_of false (l_line L (thr k))) -> may_take L k c no used
| TkOther t b : no <> 0 -> l_sess L k = [] -> t <> thr k -> l_line L (thr k) = [] -> In (c, b) (l_line L t) -> may_take L k c no used.
(** [n]: the requests that [c] had, this one counted. *)
Inductive gives (L : pool) (k c n : nat) : pool -> Prop :=
| GvNot : gives L k c n L
| GvLine : l_priv L c = None -> gives L k c n (join (thr k) c (2 <=? n) L)
| GvSess : l_priv L c = Some k -> gives L k c n (join_sess k c L).
Inductive Why (L : pool) (over : nat -> Prop) (c : nat) : cause -> Prop :=
| WyEnd : Why L over c Ended
| WyOld t b l : l_line L t = (c, b) :: l -> Why L over c Oldest
| WyAlone k : In c (l_sess L k) -> over k -> Why L over c (Alone_ k)
| WyNot : ~ Kept L c -> Why L over c Unwanted.

(** The answer names a scheme that is bound to a connection: 401 with
    WWW-Authenticate or 407 with Proxy-Authenticate, and an element of the
    value that begins with "Nego" or "NTLM".  [must]: the first one does;
    [may]: the field is there.  The source is between the two. *)
Definition asks_auth (r : resp) (f : field) : bool :=
  ((rp_code r =? 401) && bytes_eqb (lower (fst f)) (HapReqLine.s2b "www-authenticate")) || ((rp_code r =? 407) && bytes_eqb (lower (fst f)) (HapReqLine.s2b "proxy-authenticate")).
Definition bound_scheme (v : bytes) : bool := let w := lower (firstn 4 v) in bytes_eqb w (HapReqLine.s2b "nego") || bytes_eqb w (HapReqLine.s2b "ntlm").
Definition may_bind (r : resp) : bool := existsb (asks_auth r) (rp_fields r).
Definition must_bind (r : resp) : bool := existsb (fun f => asks_auth r f && bound_scheme (snd f)) (rp_fields r).
Inductive marks (L : pool) (k c : nat) (r : resp) : pool -> Prop :=
| MkNot : must_bind r = false -> marks L k c r L
| MkBound : may_bind r = true -> marks L k c r (seize k c L).
End RULES.

(** ** The state *)
(** [u_own]: the client and the stream that have the connection (h1c->h1s).
    [u_for]: for each message on it the client and the number of the request
    there.  The other records are those of [HapProxy.log]. *)
Record uside := US { u_own : option (nat * nat); u_back : bst; u_res : bool; u_in : bytes; u_pos : nat; u_for : list (nat * nat); u_put : list nat; u_whole : list (nat * nat); u_rd : list rd_ev }.
Definition us0 : uside := US None b0 false [] 0 [] [] [] [].
Definition free (b : bst) : bool := match b_ph b with CIdle => true | _ => false end.
Definition used (u : uside) : bool := match u_for u with [] => false | _ => true end.
Definition mine (u : uside) (k : nat) : option nat := match u_own u with Some (j, a) => if j =? k then Some a else None | None => None end.

Section RUN.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Record cside := CS { cs_cl : client K; cs_heap : heap; cs_wait : option nat; cs_cur : option nat; cs_sent : bool; cs_end : bool; cs_keep : bool; cs_got : nat; cs_out : bytes; cs_wr : list wr_ev }.
(** [m_src k n]: where request [n] of client [k] was last sent; [m_try k n]:
    how often it was tried again. *)
Record mst := M { m_cl : nat -> cside; m_up : nat -> uside; m_pool : pool; m_src : nat -> nat -> nat; m_try : nat -> nat -> nat }.

Definition pair_of (x : cside) (u : uside) (k : nat) : st K :=
  H (cs_cl x) (Pr (cs_heap x) (cs_wait x) (cs_cur x) (mine u k) (cs_sent x) (cs_end x) (cs_keep x) (u_back u) (u_res u) (u_in u) (u_pos u) (cs_got x) (cs_out x))
    (Log (map snd (u_for u)) (u_put u) (u_whole u) (u_rd u) (cs_wr x)).
Definition as_one (m : mst) (k c : nat) : st K := pair_of (m_cl m k) (m_up m c) k.
Definition cl_of (y : st K) : cside :=
  let p := h_p y in CS (h_c y) (p_heap p) (p_wait p) (p_fcur p) (p_fsent p) (p_fend p) (p_keep p) (p_got p) (p_out p) (g_wr (h_log y)).
(** The requests that were sent by this step. *)
Definition news (u : uside) (y : st K) : list nat := skipn (length (u_for u)) (g_for (h_log y)).
Definition up_of (u : uside) (k : nat) (y : st K) : uside :=
  let p := h_p y in let g := h_log y in
  US (option_map (pair k) (p_bcur p)) (p_back p) (p_res p) (p_in p) (p_pos p) (u_for u ++ map (pair k) (news u y)) (g_put g) (g_whole g) (g_rd g).
Definition set2 {T : Type} (k n : nat) (v : T) (f : nat -> nat -> T) : nat -> nat -> T := put k (put n v (f k)) f.
Definition src_of (m : mst) (k c : nat) (y : st K) : nat -> nat -> nat := match news (m_up m c) y with n :: _ => set2 k n c (m_src m) | [] => m_src m end.
Definition after (m : mst) (k c : nat) (y : st K) (L : pool) : mst := M (put k (cl_of y) (m_cl m)) (put c (up_of (m_up m c) k y) (m_up m)) L (src_of m k c y) (m_try m).

(** Nobody else has the connection. *)
Definition Mine (u : uside) (k : nat) : Prop := forall j a, u_own u = Some (j, a) -> j = k.
(** A connection that is there only in name does nothing. *)
Definition Still (u : uside) (y : st K) : Prop :=
  p_bcur (h_p y) = None /\ p_back (h_p y) = u_back u /\ p_res (h_p y) = u_res u /\ p_in (h_p y) = u_in u /\ p_pos (h_p y) = u_pos u /\ g_put (h_log y) = u_put u /\ g_whole (h_log y) = u_whole u /\ g_rd (h_log y) = u_rd u.
Record Plain (u : uside) (k : nat) (y : st K) : Prop := mkPlain {
  pn_own : mine u k = None -> p_bcur (h_p y) = None;
  pn_free : free (p_back (h_p y)) = free (u_back u);
  pn_in : free (u_back u) = true -> p_in (h_p y) = u_in u;
  pn_res : u_res u = false -> p_res (h_p y) = false }.
(** What a step of [k] on [c], from [m] to [y], does to the pool. *)
Inductive turn (m : mst) (k c : nat) (y : st K) : pool -> Prop :=
| TnTake a s : mine (m_up m c) k = None -> p_bcur (h_p y) = Some a -> cs_heap (m_cl m k) a = Some s -> may_take thr (m_pool m) k c (so_no s) (used (m_up m c)) ->
    turn m k c y (leave c (m_pool m))
| TnBack L : free (u_back (m_up m c)) = false -> free (p_back (h_p y)) = true -> gives thr (m_pool m) k c (length (u_for (m_up m c))) L -> turn m k c y L
| TnShut w : used (m_up m c) = true -> free (u_back (m_up m c)) = true -> free (p_back (h_p y)) = false -> p_bcur (h_p y) = None -> Why (m_pool m) (fun j => cs_end (m_cl m j) = true) c w ->
    turn m k c y (lost c w (m_pool m))
| TnHear : used (m_up m c) = true -> free (u_back (m_up m c)) = true -> p_bcur (h_p y) = None -> p_in (h_p y) <> u_in (m_up m c) -> turn m k c y (lost c Heard (m_pool m))
| TnRead a s r why L : mine (m_up m c) k = Some a -> u_res (m_up m c) = false -> p_res (h_p y) = true -> p_heap (h_p y) a = Some s -> so_resp s = Some (r, why) -> marks (m_pool m) k c r L ->
    turn m k c y L
| TnKeep : Plain (m_up m c) k y -> (used (m_up m c) = false -> Still (m_up m c) y) -> turn m k c y (m_pool m).
(** No pointer to a stream that is gone (stream_free lets go of the server
    connection first). *)
Definition Held (m : mst) (k : nat) : Prop := forall c a, u_own (m_up m c) = Some (k, a) -> cs_heap (m_cl m k) a <> None.

Definition set_wait (x : cside) (a : nat) (s : stream) (h : htx) : cside :=
  CS (cs_cl x) (upd (cs_heap x) a (Some (Stream (Some h) (so_int s) (so_resp s) (so_lab s) (so_fin s) (so_no s)))) (Some a) (cs_cur x) (cs_sent x) (cs_end x) (cs_keep x) (cs_got x) (cs_out x) (cs_wr x).
Definition let_go (u : uside) (b' : bst) : uside := US None b' (u_res u) (u_in u) (u_pos u) (u_for u) (u_put u) (u_whole u) (u_rd u).
Inductive mstep (m : mst) : mst -> Prop :=
| MRun k c y L : Mine (m_up m c) k -> hstep K Sg kf cap (as_one m k c) y -> turn m k c y L -> Held (after m k c y L) k -> mstep m (after m k c y L)
| MAgain k c a s sv r b' : u_own (m_up m c) = Some (k, a) -> cs_wait (m_cl m k) = None -> cs_cur (m_cl m k) = Some a -> cs_heap (m_cl m k) a = Some s -> b_cur (u_back (m_up m c)) = Some sv -> s_put sv = [] ->
    m_try m k (so_no s) < tries -> bstep (u_back (m_up m c)) (EDetach r) b' -> free b' = false ->
    mstep m (M (put k (set_wait (m_cl m k) a s (s_h sv)) (m_cl m)) (put c (let_go (m_up m c) b') (m_up m)) (m_pool m) (m_src m) (set2 k (so_no s) (S (m_try m k (so_no s))) (m_try m)))
| MMove t l c b r : l_line (m_pool m) t = l ++ (c, b) :: r ->
    mstep m (M (m_cl m) (m_up m) (Pool (put t (l ++ r ++ [(c, b)]) (l_line (m_pool m))) (l_sess (m_pool m)) (l_priv (m_pool m)) (l_gone (m_pool m))) (m_src m) (m_try m)).

(** [B k]: what the first read of client [k] gives; nothing, if it is not
    there yet. *)
Definition mstart_of (B : nat -> octs) : mst := M (fun k => cl_of (start K Sg (B k))) (fun _ => us0) pool0 (fun _ _ => 0) (fun _ _ => 0).
Definition minit (m : mst) : Prop := exists B, m = mstart_of B.
Definition mhist : (nat -> mst) -> nat -> Prop := Hist.Hist minit mstep.
Inductive mrun : mst -> Prop :=
| MR0 m : minit m -> mrun m
| MRS m m' : mrun m -> mstep m m' -> mrun m'.
Lemma hist_run h M n : mhist h M -> n <= M -> mrun (h n).
Proof. intros [I St]. induction n as [|n IH]; intros L; [exact (MR0 _ I)|exact (MRS _ _ (IH ltac:(lia)) (St n L))]. Qed.

(** ** The ports: each line by itself *)
Definition to_client (m : mst) (k : nat) : bytes := cs_out (m_cl m k).
Definition from_client (m : mst) (k : nat) : bytes := c_had (cs_cl (m_cl m k)).
Definition to_server (m : mst) (c : nat) : bytes := b_sent (u_back (m_up m c)).
Definition from_server (m : mst) (c : nat) : bytes := u_in (m_up m c).

(** ** What the definitions say *)
Lemma seen_one x u k : Mine u k -> forall y, y = pair_of x u k -> cl_of y = x /\ up_of u k y = u.
Proof.
  intros A y ->. split; [destruct x; reflexivity|]. destruct u as [o b rs i pos g1 g2 g3 g4]. unfold up_of, pair_of, news. cbn. rewrite <- (length_map snd g1), skipn_all. cbn. rewrite app_nil_r. f_equal. unfold mine, Mine in *. cbn in *.
  destruct o as [(j, a)|]; [|reflexivity]. rewrite (A _ _ eq_refl), Nat.eqb_refl. reflexivity.
Qed.
End RUN.
Arguments CS {K}. Arguments M {K}. Arguments m_cl {K}. Arguments m_up {K}. Arguments m_pool {K}. Arguments m_src {K}. Arguments m_try {K}.
Arguments cs_cl {K}. Arguments cs_heap {K}. Arguments cs_wait {K}. Arguments cs_cur {K}. Arguments cs_sent {K}. Arguments cs_end {K}. Arguments cs_keep {K}. Arguments cs_got {K}. Arguments cs_out {K}. Arguments cs_wr {K}.
