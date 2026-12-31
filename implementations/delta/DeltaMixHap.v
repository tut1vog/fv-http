(** * IV1077 (file DeltaMixHap): HAProxy on one server connection, with
      responses that it passes on while they come, and refusals of its own

    [DeltaSeqHap.hxstep] has any number of requests, by length or chunked,
    but reads a response whole before it writes any of it, and has no answer
    to what the parser of the client connection refuses.  [fxstep] has both,
    beside every step of [hxstep], and in one run.

    A state [fx] is one of [hx], and what the client was given behind the
    octets of that one ([fx_tail]):

    - [TNow n]: the response under way ([now]): its head as it was read
      ([RplyPart.opens]), how much of its content was passed on, and the
      octets that this made ([n_t]).  In [fx_x] it is not yet read;
    - [TOwn i e]: the response [e] of HAProxy's own, for a request [i] of
      which the parser refused the octets.

    The steps:
    - [FBase]: a step of before, while no response is under way;
    - [FOpen], [FMore]: the head is passed on (h1_make_headers), then content
      (h1_make_data), each as far as it has come;
    - [FUnder]: a step of before while a response is under way: more of the
      request is read, or written, by length or in chunks; the request need
      not be whole;
    - [FDone]: all of it is passed on.  Now [fx_x] has read and written it
      ([finish]), and the connection may go on to the next request;
    - [FStop], [FAfter]: the client's side ends while the response is under
      way: what was passed on stays, and no more comes.  The server's side
      goes on by itself;
    - [FRefuse], [FOwn]: h1_handle_bad_req: a response of HAProxy's own, and
      the client's side ends.  Of [e] nothing is asked but that it is not
      empty, so there are more runs here than HAProxy has.

    [fx_two]: each step is one of before on [fx_x], or two, or none.  So what
    was shown of [hxstep] holds of [fx_x] here.

    A response under way has a known length here: content in chunks, and
    content that ends with the connection, are not in it.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HapReqLine HapHeaders HapReq HapFwd.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From IVLife Require HapWire HapInterim HapRespOut RplyLook.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From DMJoint Require HapCorr.
From IVLife Require Import RplyPart.
From IVDelta Require Import DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead DeltaSeqHap.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The response under way *)
(** [n_a]: the stream.  Records, which no step looks at: the number of the
    read that it will be, of the request on the server connection, where it
    begins there, and the number of the client's request.  [n_up]: no more of
    it will be passed on. *)
Record now := Now { n_m : bytes; n_h : ohead; n_ka : bool; n_a : nat; n_k : nat; n_t : bytes; n_rd : nat; n_no : nat; n_at : nat; n_for : nat; n_up : bool }.
Definition given (n : now) (x : bytes) (k : nat) : now := Now (n_m n) (n_h n) (n_ka n) (n_a n) k (part (n_ka n) (n_h n) x k) (n_rd n) (n_no n) (n_at n) (n_for n) (n_up n).
Definition stopped (n : now) : now := Now (n_m n) (n_h n) (n_ka n) (n_a n) (n_k n) (n_t n) (n_rd n) (n_no n) (n_at n) (n_for n) true.
Inductive tail := TNone | TNow (n : now) | TOwn (i : nat) (e : bytes).
Definition tail_text (t : tail) : bytes := match t with TNone => [] | TNow n => n_t n | TOwn _ e => e end.
(** The head can be written as [HapProxy.HPut] has it. *)
Definition Sendable (h : ohead) : Prop := exists n, oh_bound h = BLen n /\ forall b, length b = n -> out_ok (HapCorr.mr (whole h b)).

Definition waits_in (p : prog) : bytes := skipn (p_pos p) (p_in p).
(** The server connection is in the answer to [m] for the stream [a], the
    client connection is at [a] too, and nothing of that answer was read or
    written, and nothing waits to be written before it. *)
Record Ready (p : prog) (a : nat) (m : bytes) : Prop := mkReady {
  rd_open : p_res p = false; rd_put : exists sv, b_cur (p_back p) = Some sv /\ s_put sv <> [] /\ meth_of (s_h sv) = m;
  rd_back : p_bcur p = Some a; rd_front : p_fcur p = Some a /\ p_fsent p = false /\ p_fend p = false;
  rd_obj : exists s, p_heap p a = Some s /\ so_int s = [] /\ so_resp s = None }.
Record Same_out (p p' : prog) : Prop := mkSameOut { sm_pos : p_pos p' = p_pos p; sm_out : p_out p' = p_out p; sm_keep : p_keep p' = p_keep p }.

Section RUN.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat).
Local Abbreviation Hstep := (hstep K Sg kf cap).
Local Abbreviation Xstep := (hxstep K Sg kf cap).
Local Abbreviation Hx := (hx K).
Local Abbreviation hp x := (h_p (hx_b K x)).
Local Abbreviation hg x := (h_log (hx_b K x)).
Local Abbreviation hc x := (h_c (hx_b K x)).
Record fx := FX { fx_x : Hx; fx_tail : tail }.
Definition fx_out (f : fx) : bytes := h_out K (hx_b K (fx_x f)) ++ tail_text (fx_tail f).

(** The response is read, and written, whole. *)
Definition read_it (s : HapProxy.st K) (a : nat) (s0 : stream) (r : resp) (why : bytes) (l : nat) : HapProxy.st K := let p := h_p s in let g := h_log s in
  HapProxy.H (h_c s) (Pr (upd (p_heap p) a (Some (Stream (so_req s0) (so_int s0) (Some (r, why)) (so_lab s0) (Some (length (g_rd g))) (so_no s0)))) (p_wait p) (p_fcur p) (p_bcur p) (p_fsent p) (p_fend p) (p_keep p) (p_back p) true (p_in p) (p_pos p + l) (p_got p) (p_out p))
    (Log (g_for g) (g_put g) (g_whole g) (g_rd g ++ [RdEv (no_msg (p_back p)) true (p_pos p, p_pos p + l)]) (g_wr g)).
Definition put_it (s : HapProxy.st K) (a : nat) (s0 : stream) (r : resp) (why : bytes) : HapProxy.st K := let p := h_p s in let g := h_log s in
  HapProxy.H (h_c s) (Pr (upd (p_heap p) a (Some (Stream (so_req s0) [] None (so_lab s0) None (so_no s0)))) (p_wait p) (p_fcur p) (p_bcur p) true (p_fend p) (p_keep p) (p_back p) (p_res p) (p_in p) (p_pos p) (p_got p) (p_out p ++ final_text (p_keep p) why r))
    (Log (g_for g) (g_put g) (g_whole g) (g_rd g) (g_wr g ++ [WrEv (pred (p_got p)) true (length (p_out p), length (p_out p) + length (final_text (p_keep p) why r)) (so_fin s0)])).
Definition reply_of (n : now) (p : prog) : resp := HapCorr.mr (whole (n_h n) (firstn (n_k n) (content (n_h n) (waits_in p)))).
Definition half_done (s : HapProxy.st K) (n : now) (s0 : stream) : HapProxy.st K := read_it s (n_a n) s0 (reply_of n (h_p s)) (oh_why (n_h n)) (oh_len (n_h n) + n_k n).
Definition finish (s : HapProxy.st K) (n : now) (s0 : stream) : HapProxy.st K := let r := reply_of n (h_p s) in let s1 := half_done s n s0 in
  put_it s1 (n_a n) (Stream (so_req s0) (so_int s0) (Some (r, oh_why (n_h n))) (so_lab s0) (Some (length (g_rd (h_log s)))) (so_no s0)) r (oh_why (n_h n)).

(** The parser of the client connection refused what comes next, or it does
    not fit into the buffer; the requests before it are answered. *)
Definition Refuses (x : Hx) : Prop := p_got (hp x) = c_n (hc x) /\ p_fcur (hp x) = None /\ p_fend (hp x) = false /\
  ((exists s i, d_stat K (snd (c_at (hc x))) = HapDemux.DRefuse s i) \/ d_stat K (snd (c_at (hc x))) = HapDemux.DLimit).

Inductive fxstep : fx -> fx -> Prop :=
| FBase x x' : Xstep x x' -> fxstep (FX x TNone) (FX x' TNone)
| FOpen x a m h : Ready (hp x) a m -> opens m (waits_in (hp x)) = Some h -> Sendable h ->
    fxstep (FX x TNone) (FX x (TNow (Now m h (p_keep (hp x)) a 0 (part (p_keep (hp x)) h (waits_in (hp x)) 0) (length (g_rd (hg x))) (no_msg (p_back (hp x))) (p_pos (hp x)) (pred (p_got (hp x))) false)))
| FMore x n k : n_up n = false -> n_k n < k -> fits (n_h n) (waits_in (hp x)) k -> fxstep (FX x (TNow n)) (FX x (TNow (given n (waits_in (hp x)) k)))
| FUnder x x' n : n_up n = false -> Xstep x x' -> Ready (hp x') (n_a n) (n_m n) -> Same_out (hp x) (hp x') -> fxstep (FX x (TNow n)) (FX x' (TNow n))
| FDone s w t n s0 : n_up n = false -> oh_bound (n_h n) = BLen (n_k n) -> p_heap (h_p s) (n_a n) = Some s0 -> fxstep (FX (HX K s w t) (TNow n)) (FX (HX K (finish s n s0) w t) TNone)
| FStop x x' n : n_up n = false -> Xstep x x' -> p_fend (hp x') = true -> fxstep (FX x (TNow n)) (FX x' (TNow (stopped n)))
| FAfter x x' n : n_up n = true -> Xstep x x' -> fxstep (FX x (TNow n)) (FX x' (TNow n))
| FRefuse x x' e : Refuses x -> e <> [] -> Xstep x x' -> p_fend (hp x') = true -> fxstep (FX x TNone) (FX x' (TOwn (p_got (hp x)) e))
| FOwn x x' i e : Xstep x x' -> fxstep (FX x (TOwn i e)) (FX x' (TOwn i e)).

(** ** What holds of what the client was given last *)
Record Now_ok (x : Hx) (n : now) : Prop := mkNowOk {
  nk_at : n_at n <= length (p_in (hp x));
  nk_head : opens (n_m n) (skipn (n_at n) (p_in (hp x))) = Some (n_h n);
  nk_fits : fits (n_h n) (skipn (n_at n) (p_in (hp x))) (n_k n);
  nk_text : n_t n = part (n_ka n) (n_h n) (skipn (n_at n) (p_in (hp x))) (n_k n);
  nk_send : Sendable (n_h n);
  nk_for : nth_error (g_for (hg x)) (n_no n) = Some (n_for n);
  nk_live : n_up n = false -> Ready (hp x) (n_a n) (n_m n) /\ n_at n = p_pos (hp x) /\ n_ka n = p_keep (hp x) /\ n_rd n = length (g_rd (hg x)) /\ n_no n = no_msg (p_back (hp x)) /\ n_for n = pred (p_got (hp x));
  nk_up : n_up n = true -> p_fend (hp x) = true }.
Definition Tail_ok (f : fx) : Prop := match fx_tail f with TNone => Logic.True | TNow n => Now_ok (fx_x f) n | TOwn i e => e <> [] /\ p_fend (hp (fx_x f)) = true end.

Lemma more_len {T : Type} (a b : list T) : More a b -> length b = length a -> b = a.
Proof. intros (z & ->) L. rewrite length_app in L. destruct z; [apply app_nil_r|cbn in L; lia]. Qed.
(** What a step of before leaves as it is while a response is under way. *)
Lemma under_same x x' a m : Xstep x x' -> Ready (hp x) a m -> Ready (hp x') a m -> Same_out (hp x) (hp x') ->
  g_rd (hg x') = g_rd (hg x) /\ g_wr (hg x') = g_wr (hg x) /\ no_msg (p_back (hp x')) = no_msg (p_back (hp x)) /\ p_got (hp x') = p_got (hp x).
Proof.
  intros S R R' [E1 E2 _]. destruct R as [_ (sv0 & C0 & _) _ (F0 & _) _]. destruct R' as [_ (sv1 & C1 & P1 & _) _ _ _].
  assert (G : forall s s', Hstep s s' -> p_pos (h_p s') = p_pos (h_p s) -> p_out (h_p s') = p_out (h_p s) -> p_fcur (h_p s) <> None -> b_cur (p_back (h_p s)) <> None ->
    g_rd (h_log s') = g_rd (h_log s) /\ g_wr (h_log s') = g_wr (h_log s) /\ no_msg (p_back (h_p s')) = no_msg (p_back (h_p s)) /\ p_got (h_p s') = p_got (h_p s)).
  { intros s s' T Q1 Q2 Q3 Q4. destruct T; cbn [h_p h_log p_pos p_out p_fcur p_back p_got g_rd g_wr open_stream with_heap] in *; auto; try congruence.
    - unfold no_msg, more_back. cbn [b_log]. rewrite HapFacts.last_len. auto.
    - exfalso. match goal with X : bstep _ _ _ |- _ => inversion X; subst end. congruence.
    - unfold no_msg. match goal with X : bstep _ _ _, Y : ~ attaches _ |- _ => rewrite (proj2 (proj2 (HapFacts.back_onward _ _ _ X)) Y) end. auto.
    - exfalso. match goal with X : _ <> [] |- _ => destruct t; [congruence|cbn in Q1; lia] end.
    - exfalso. match goal with X : reads_100 _ _ _ |- _ => pose proof (HapInterim.reads100_some _ _ _ X) end. destruct t; [congruence|cbn in Q1; lia].
    - exfalso. rewrite <- (app_nil_r z) in Q2 at 2. apply app_inv_head in Q2. discriminate Q2.
    - exfalso. rewrite <- (app_nil_r z) in Q2 at 2. apply app_inv_head in Q2. discriminate Q2.
    - exfalso. rewrite <- (app_nil_r z) in Q2 at 2. apply app_inv_head in Q2. congruence. }
  destruct S; cbn [hx_b with_back h_p h_log p_pos p_out p_fcur p_back p_got g_rd g_wr open_stream] in *; try (apply G; auto; congruence); try congruence; unfold no_msg, put_in; cbn [b_log]; auto.
Qed.
(** The step at which the client's side ends writes nothing. *)
Lemma end_out x x' : Xstep x x' -> p_fend (hp x) = false -> p_fend (hp x') = true -> p_out (hp x') = p_out (hp x).
Proof.
  intros S F F'. destruct S; cbn [hx_b with_back h_p p_out p_fend open_stream] in *; try congruence; match goal with X : hstep _ _ _ _ _ _ |- _ => destruct X; cbn [h_p p_out p_fend open_stream with_heap] in *; congruence end.
Qed.
Lemma in_on x x' : Xstep x x' -> More (p_in (hp x)) (p_in (hp x')) /\ More (g_for (hg x)) (g_for (hg x')) /\ More (g_rd (hg x)) (g_rd (hg x')) /\ More (g_wr (hg x)) (g_wr (hg x')).
Proof.
  assert (R : forall {T : Type} (l : list T), More l l) by (intros T l; exists []; symmetry; apply app_nil_r).
  intros S. destruct S; cbn [hx_b with_back h_p h_log open_stream p_in]; try (match goal with X : hstep _ _ _ _ _ _ |- _ => destruct (HapFacts.hstep_onward _ _ _ _ _ _ X); auto end); auto.
Qed.
(** What does not speak of now stays, whatever comes. *)
Lemma now_later x x' n : Xstep x x' -> Now_ok x n -> n_up n = true \/ Ready (hp x') (n_a n) (n_m n) /\ Same_out (hp x) (hp x') -> (n_up n = true -> p_fend (hp x') = true) -> Now_ok x' n.
Proof.
  intros S [A1 A2 A3 A4 A5 A6 A7 A8] C U. destruct (in_on _ _ S) as ((z & Ez) & (y & Ey) & _). pose proof (RplyLook.skipn_less (p_in (hp x)) z (n_at n) A1) as Sk. destruct (opens_more _ _ _ z A2) as (O1 & O2 & _). split; rewrite ?Ez, ?Sk.
  - rewrite length_app. lia.
  - exact O1.
  - apply fits_more; [lia|exact A3].
  - rewrite part_more; [exact A4|lia|exact (proj1 A3)].
  - exact A5.
  - rewrite Ey. rewrite nth_error_app1; [exact A6|apply nth_error_Some; congruence].
  - intros Q. destruct C as [C|(R' & Sm)]; [congruence|]. destruct (A7 Q) as (R & B1 & B2 & B3 & B4 & B5). destruct (under_same _ _ _ _ S R R' Sm) as (E1 & _ & E2 & E3). destruct Sm as [M1 _ M3]. rewrite M1, M3, E1, E2, E3. auto 8.
  - exact U.
Qed.
Lemma stop_later x x' n : Xstep x x' -> Now_ok x n -> p_fend (hp x') = true -> Now_ok x' (stopped n).
Proof.
  intros S [A1 A2 A3 A4 A5 A6 A7 A8] F. destruct (in_on _ _ S) as ((z & Ez) & (y & Ey) & _). pose proof (RplyLook.skipn_less (p_in (hp x)) z (n_at n) A1) as Sk. destruct (opens_more _ _ _ z A2) as (O1 & O2 & _).
  split; cbn [stopped n_at n_m n_h n_k n_t n_ka n_no n_for n_up n_a n_rd]; rewrite ?Ez, ?Sk.
  - rewrite length_app. lia.
  - exact O1.
  - apply fits_more; [lia|exact A3].
  - rewrite part_more; [exact A4|lia|exact (proj1 A3)].
  - exact A5.
  - rewrite Ey, nth_error_app1; [exact A6|apply nth_error_Some; congruence].
  - discriminate.
  - auto.
Qed.

(** ** All of it is there: the two steps (the way of [HapProxy]) *)
Theorem finishes s w t n s0 : Now_ok (HX K s w t) n -> n_up n = false -> oh_bound (n_h n) = BLen (n_k n) -> p_heap (h_p s) (n_a n) = Some s0 ->
  Xstep (HX K s w t) (HX K (half_done s n s0) w t) /\ Xstep (HX K (half_done s n s0) w t) (HX K (finish s n s0) w t) /\
  p_out (h_p (finish s n s0)) = p_out (h_p s) ++ n_t n /\
  g_wr (h_log (finish s n s0)) = g_wr (h_log s) ++ [WrEv (n_for n) true (length (p_out (h_p s)), length (p_out (h_p s)) + length (n_t n)) (Some (n_rd n))] /\
  g_rd (h_log (finish s n s0)) = g_rd (h_log s) ++ [RdEv (n_no n) true (n_at n, n_at n + (oh_len (n_h n) + n_k n))].
Proof.
  intros [A1 A2 (A3 & _) A4 A5 A6 A7 A8] Up Eb Hs. destruct (A7 Up) as ([R1 (sv & R2 & R3 & R4) R5 (R6 & R7 & R8) (s1 & R9 & R10 & R11)] & B1 & B2 & B3 & B4 & B5). cbn [hx_b] in *. rewrite Hs in R9. injection R9 as <-.
  destruct s as [c p g]. destruct p as [hp0 wt fc bc fs fe kp bk rs i pos got z]. cbn [h_c h_p h_log p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out] in *. subst rs bc fc fs fe.
  assert (Ew : waits_in (h_p (HapProxy.H c (Pr hp0 wt (Some (n_a n)) (Some (n_a n)) false false kp bk false i pos got z) g)) = skipn (n_at n) i) by (rewrite B1; reflexivity).
  unfold finish, half_done, reply_of. rewrite Ew. set (x := skipn (n_at n) i) in *. set (h := n_h n) in *. set (k := n_k n) in *.
  destruct (opens_whole _ _ _ _ A2 Eb A3) as (Rd & Lt & Tx). cbv zeta in Rd, Lt, Tx. set (t0 := firstn (oh_len h + k) x) in *. set (rst := skipn (oh_len h + k) x) in *. set (b := firstn k (content h x)) in *.
  destruct (opens_more _ _ _ [] A2) as (_ & Lh & _). assert (Ex : x = t0 ++ rst) by (symmetry; apply firstn_skipn).
  assert (Lb : length b = k) by (unfold b; rewrite length_firstn; lia). destruct A5 as (n1 & Eb1 & A5). rewrite Eb in Eb1. injection Eb1 as <-. specialize (A5 b Lb).
  destruct (opens_cut _ _ _ A2) as (_ & _ & _ & _ & _ & _ & (v & x1 & Pr0)).
  assert (Ft : final_text kp (oh_why h) (HapCorr.mr (whole h b)) = n_t n) by (rewrite HapCorr.same_text, (Tx kp), A4, B2; reflexivity).
  unfold read_it, put_it. cbn [h_c h_p h_log p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out g_for g_put g_whole g_rd g_wr so_req so_int so_resp so_lab so_fin so_no]. rewrite Ft.
  split; [|split; [|split; [reflexivity|split; [rewrite B3, B5; reflexivity|rewrite B1, B4; reflexivity]]]].
  - apply XBase; [|reflexivity]. rewrite <- Lt. eapply (HFinal K Sg kf cap c hp0 wt (Some (n_a n)) false false kp bk i pos got z g (n_a n) s0 sv true t0 rst); [exact Hs|exact R2|exact R3|rewrite <- B1; exact Ex|intros Q; rewrite Q in Lt; cbn in Lt; lia|rewrite R4; apply HapCorr.same_reads; exact Rd|rewrite <- Ex; exact Pr0].
  - apply XBase; [|reflexivity]. rewrite <- Ft. set (r := HapCorr.mr (whole h b)) in *. set (s1 := Stream (so_req s0) (so_int s0) (Some (r, oh_why h)) (so_lab s0) (Some (length (g_rd g))) (so_no s0)).
    exact (HPut K Sg kf cap c (upd hp0 (n_a n) (Some s1)) wt (Some (n_a n)) false kp bk true i (pos + (oh_len h + k)) got z (Log (g_for g) (g_put g) (g_whole g) (g_rd g ++ [RdEv (no_msg bk) true (pos, pos + (oh_len h + k))]) (g_wr g)) (n_a n) s1 r (oh_why h) (HapFacts.upd_at _ _ _) R10 eq_refl A5).
Qed.
Lemma finish_same s n s0 : let s' := finish s n s0 in h_c s' = h_c s /\ p_in (h_p s') = p_in (h_p s) /\ p_back (h_p s') = p_back (h_p s) /\ p_fend (h_p s') = p_fend (h_p s) /\ g_for (h_log s') = g_for (h_log s).
Proof. repeat split. Qed.
Lemma half_same s n s0 : let s' := half_done s n s0 in h_c s' = h_c s /\ p_in (h_p s') = p_in (h_p s) /\ p_back (h_p s') = p_back (h_p s).
Proof. repeat split. Qed.

(** ** Each step on the state of before *)
Inductive Two (x x' : Hx) : Prop :=
| Tw0 : x' = x -> Two x x'
| Tw1 : Xstep x x' -> Two x x'
| Tw2 x1 : Xstep x x1 -> Xstep x1 x' -> hc x1 = hc x -> p_in (hp x1) = p_in (hp x) -> p_back (hp x1) = p_back (hp x) -> hx_w K x1 = hx_w K x -> hx_t K x1 = hx_t K x ->
    hc x' = hc x -> p_in (hp x') = p_in (hp x) -> p_back (hp x') = p_back (hp x) -> hx_w K x' = hx_w K x -> hx_t K x' = hx_t K x -> Two x x'.
Theorem fx_two f f' : fxstep f f' -> Tail_ok f -> Two (fx_x f) (fx_x f').
Proof.
  intros S O. destruct S; cbn [fx_x]; try (apply Tw0; reflexivity); try (apply Tw1; assumption).
  destruct (finishes s w t n s0 O H H0 H1) as (S1 & S2 & _). apply (Tw2 _ _ _ S1 S2); reflexivity.
Qed.
End RUN.
