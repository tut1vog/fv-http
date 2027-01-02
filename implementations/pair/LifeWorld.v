(** * DELTA-D2-C2-B, DELTA-O90 (file LifeWorld): who runs each end, and when

    [TcpWorld.lhist] says what happens at one end of a connection and what the
    other end has of it.  It has no processes and no clock.  Both are put
    beside its state here; no step is added to it and none is changed
    ([life_under]), so what can be reached with them could be reached before.

    Processes.  A program is its workers: [Px g] of the proxy, [Or g] of the
    origin.  A worker accepts connections ([t_acc]) and, in the proxy, opens
    connections to the origin for its own clients only ([t_own]); nginx hands
    no connection from one worker to another.  A worker is [Off], runs ([Run]),
    winds up ([Quit]: ngx_exiting) or is no more ([Dead]).  A reload starts
    workers and lets the old ones wind up.

    Time.  [t_now] is the one clock of the system: it never goes back, and a
    step may take no time at all, so the order of steps is no physical
    duration.  [t_clk W] is ngx_current_msec of worker [W]: what it read when it
    last came out of its wait for events.

    Timers.  [t_ent q]: the timer that is set at slot [q] (the read event or the
    write event of one end of one connection): what for, when it was last set,
    and its deadline, both by the clock of the worker.  Three things are apart:
    - the deadline passes: [t_now] is beyond it, and nobody knows;
    - the worker reads the clock ([TsClock]);
    - the worker handles the timer ([Fires]), a step of the program.
    Before the last one, the worker may find that data or an end has arrived,
    and delete the timer.

    Within one worker the timers that have passed are handled in the order of
    their deadlines, and all of them before the clock is read again
    (ngx_event_expire_timers, ngx_event_timer.c; ngx_process_events_and_timers,
    ngx_event.c).  Between two workers, or two programs, nothing is said.

    Read by hand from nginx 1.31.10 (docs/delta-d2-c2-b.md has the lines).

    - [life_under]: each execution is one of [lhist];
    - [tidy_all]: what holds of owners, clocks and timers in each state;
    - [user_has]: the client that a connection is charged to is the one that has it;
    - [kind_armed], [kind_armed_up]: a timer that is set is one that [TcpWorld]
      allows.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** ** Workers *)
Inductive wid := Px (g : nat) | Or (g : nat).
Inductive phase := Off | Run | Quit | Dead.
Definition wid_eqb (a b : wid) : bool := match a, b with Px g, Px h | Or g, Or h => g =? h | _, _ => false end.
Lemma wid_is a b : wid_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; rewrite ?Nat.eqb_eq; split; congruence. Qed.
Lemma wid_dec (a b : wid) : {a = b} + {a <> b}. Proof. destruct (wid_eqb a b) eqn:E; [left; now apply wid_is|right; intros H; apply wid_is in H; congruence]. Qed.
Definition set_w {A : Type} (W : wid) (a : A) (f : wid -> A) : wid -> A := fun V => if wid_eqb V W then a else f V.
Lemma set_w_at {A : Type} W (a : A) f : set_w W a f W = a. Proof. unfold set_w. now rewrite (proj2 (wid_is W W) eq_refl). Qed.
Lemma set_w_off {A : Type} W (a : A) f V : V <> W -> set_w W a f V = f V.
Proof. unfold set_w. intros N. destruct (wid_eqb V W) eqn:E; [apply wid_is in E; congruence|reflexivity]. Qed.
Definition alive (p : phase) : bool := match p with Run | Quit => true | _ => false end.

(** ** The timers of nginx *)
(** [KReply]: the head of a response is awaited; [KMore]: more of its body;
    [KIdle]: a connection to the origin that no request uses. *)
Inductive tkind := KHead | KKeep | KBody | KDrain | KLinger | KOut | KConnect | KSend | KReply | KMore | KIdle.
Definition tkind_eqb (a b : tkind) : bool := match a, b with
  | KHead, KHead | KKeep, KKeep | KBody, KBody | KDrain, KDrain | KLinger, KLinger | KOut, KOut | KConnect, KConnect | KSend, KSend | KReply, KReply | KMore, KMore | KIdle, KIdle => true | _, _ => false end.
Lemma tkind_is a b : tkind_eqb a b = true <-> a = b. Proof. destruct a, b; cbn; split; congruence. Qed.
(** Its name in [TcpWorld], which has none for [KIdle]: no attempt and no client
    ends by it. *)
Definition tm (k : tkind) : option timer := match k with
  | KHead => Some TmHead | KKeep => Some TmKeep | KBody => Some TmBody | KDrain => Some TmDrain | KLinger => Some TmLinger | KOut => Some TmOut
  | KConnect => Some TmConnect | KSend => Some TmSend | KReply | KMore => Some TmRead | KIdle => None end.
(** The defaults, in milliseconds.  While a client is drained the source takes
    what is left of 30 s, at most 5 s, and at least 1 s. *)
Definition lo (k : tkind) : nat := match k with KKeep => 75 * 1000 | KDrain | KLinger => 1000 | _ => 60 * 1000 end.
Definition hi (k : tkind) : nat := match k with KKeep => 75 * 1000 | KDrain | KLinger => 5 * 1000 | _ => 60 * 1000 end.
(** Set again while it is set: by each call that reads or writes.  The others
    are set once: a client that sends its head octet by octet, or an origin
    that does, gains no time. *)
Definition again_set (k : tkind) : bool := match k with KBody | KDrain | KLinger | KOut | KSend | KMore => true | _ => false end.

Record slot := Slot { q_i : conn; q_s : endp; q_wr : bool }.
Record ent := Ent { e_kind : tkind; e_set : nat; e_due : nat }.
Definition slot_eqb (p q : slot) : bool := conn_eqb (q_i p) (q_i q) && endp_eqb (q_s p) (q_s q) && Bool.eqb (q_wr p) (q_wr q).
Lemma slot_is p q : slot_eqb p q = true <-> p = q.
Proof.
  destruct p as [i s w], q as [j t v]. unfold slot_eqb. cbn. rewrite !andb_true_iff, conn_is, endp_is, eqb_true_iff. split; [intros ((-> & ->) & ->); reflexivity|intros [= -> -> ->]; auto].
Qed.
Definition set_e (q : slot) (e : option ent) (f : slot -> option ent) : slot -> option ent := fun p => if slot_eqb p q then e else f p.
Lemma set_e_at q e f : set_e q e f q = e. Proof. unfold set_e. now rewrite (proj2 (slot_is q q) eq_refl). Qed.
Lemma set_e_off q e f p : p <> q -> set_e q e f p = f p.
Proof. unfold set_e. intros N. destruct (slot_eqb p q) eqn:E; [apply slot_is in E; congruence|reflexivity]. Qed.

(** *** Which timer is set, read from the state of the program *)
Definition side_read (n : D.st) : option tkind := if D.s_shut n then None else if D.k_ling (D.s_ctl n) then Some KLinger else if D.k_read (D.s_ctl n) then Some KBody
  else if D.k_disc (D.s_ctl n) && negb (D.k_resp (D.s_ctl n)) then Some KDrain
  else match D.s_cur n with Some o => if D.o_hand o || D.o_sent o then None else Some KHead | None => match D.s_next n with Some _ => Some KKeep | None => Some KHead end end.
Definition side_write (n : D.st) : option tkind := if D.s_shut n then None else match D.s_out n with [] => None | _ => Some KOut end.
(** The client that has connection [c]: the last one it was lent to, if that one
    still has it. *)
Definition user (w : oworld) (c : nat) : option nat := match rev (m_who (o_px w) c) with
  | k :: _ => match X.tx_on (tx_of w k) with Some d => if d =? c then Some k else None | None => None end | [] => None end.
Definition up_read (x : X.tx) : option tkind := match X.t_ph x with
  | X.THead _ _ => if X.t_put x =? len (X.t_text x) then Some KReply else None | X.TBody _ _ _ _ => Some KMore | _ => None end.
Definition up_write (sent : bool) (x : X.tx) : option tkind := match X.t_ph x with
  | X.THead _ ca => if sent then (if X.t_put x <? len (X.t_text x) then Some KSend else None) else if ca then None else Some KConnect
  | X.TBody _ _ _ _ => if sent && (X.t_put x <? len (X.t_text x)) then Some KSend else None | _ => None end.
Definition up_kind (l : lworld) (c : nat) (wr : bool) : option tkind := if quit (l_w l) (Up c) Front then None else match user (l_w l) c with
  | Some k => match tx_of (l_w l) k with Some x => if wr then up_write (l_sent l k) x else up_read x | None => None end
  | None => match con_o (l_w l) c with Some _ => if wr then None else Some KIdle | None => None end end.
Definition kind_of (l : lworld) (q : slot) : option tkind := match q_i q, q_s q with
  | i, Back => if q_wr q then side_write (back (l_w l) i) else side_read (back (l_w l) i) | Up c, Front => up_kind l c (q_wr q) | Dn _, Front => None end.

(** *** Setting one *)
(** ngx_event_add_timer on an event whose timer is still set keeps the old
    deadline if the new one is less than 300 ms away from it
    (NGX_TIMER_LAZY_DELAY).  [goes_over]: the timer of [a] is not deleted before
    that of [b] is set on the same event. *)
Definition lazy_ms : nat := 300.
Definition goes_over (a b : tkind) : bool := tkind_eqb a b || match a, b with KConnect, KSend | KReply, KMore | KBody, KLinger | KDrain, KLinger => true | _, _ => false end.
Definition near (a b : nat) : bool := (a <? b + lazy_ms) && (b <? a + lazy_ms).
Definition put_due (clk : nat) (e : option ent) (k : tkind) (d : nat) : nat := match e with
  | Some x => if goes_over (e_kind x) k && near (clk + d) (e_due x) then e_due x else clk + d | None => clk + d end.
Inductive Reset (clk : nat) (e : option ent) : option tkind -> option ent -> Prop :=
| RsNone : Reset clk e None None
| RsSame x : e = Some x -> Reset clk e (Some (e_kind x)) (Some x)
| RsPut k d : (forall x, e = Some x -> e_kind x <> k) -> lo k <= d -> d <= hi k -> Reset clk e (Some k) (Some (Ent k clk (put_due clk e k d))).

(** ** The state *)
Record tworld := TW { t_l : lworld; t_now : nat; t_clk : wid -> nat; t_ph : wid -> phase; t_acc : conn -> option wid; t_own : nat -> option wid; t_ent : slot -> option ent }.
Definition t_w (t : tworld) : oworld := l_w (t_l t).
(** The worker at an end; clients are no workers. *)
Definition at_end (acc : conn -> option wid) (own : nat -> option wid) (i : conn) (s : endp) : option wid := match i, s with
  | _, Back => acc i | Up c, Front => own c | Dn _, Front => None end.
Definition owner (t : tworld) (i : conn) (s : endp) : option wid := at_end (t_acc t) (t_own t) i s.
Definition qowner (t : tworld) (q : slot) : option wid := owner t (q_i q) (q_s q).
Definition has (t : tworld) (q : slot) : option tkind := match qowner t q with Some W => if alive (t_ph t W) then kind_of (t_l t) q else None | None => None end.
Definition clk_at (t : tworld) (q : slot) : nat := match qowner t q with Some W => t_clk t W | None => 0 end.
(** After a step the timers are those that the program sets. *)
Definition Ents (t t' : tworld) : Prop := forall q, Reset (clk_at t' q) (t_ent t q) (has t' q) (t_ent t' q).
Definition serves (W : wid) (i : conn) : Prop := match W, i with Px _, Dn _ | Or _, Up _ => True | _, _ => False end.
(** A connection to the origin belongs to the worker that opens it. *)
Definition own_next (own : nat -> option wid) (W : wid) (w' : oworld) (c : nat) : option wid := match own c with Some V => Some V | None => match con_o w' c with Some _ => Some W | None => None end end.

(** ** What a worker may do *)
(** While it winds up: no connection is kept, toward a client or toward the
    origin; none that was kept is used; the heads of responses say so; and a
    connection with nothing on it is only closed
    (ngx_close_idle_connections, ngx_http_finalize_connection, and the
    keepalive module of the upstream). *)
Record Winds (acc : conn -> option wid) (W : wid) (l l' : lworld) : Prop := mkWinds {
  wi_keep : forall i, acc i = Some W -> D.s_cur (back (l_w l) i) <> None -> D.s_cur (back (l_w l') i) <> None;
  wi_idle : forall i, acc i = Some W -> side_read (back (l_w l) i) = Some KKeep -> same_end (l_w l) (l_w l') i Back \/ away (l_w l') i Back = true;
  wi_new : forall k c, acc (Dn k) = Some W -> X.tx_on (tx_of (l_w l) k) = None -> X.tx_on (tx_of (l_w l') k) = Some c -> con_o (l_w l) c = None;
  wi_save : forall k c, acc (Dn k) = Some W -> Ends (l_w l) (l_w l') k c -> quit (l_w l') (Up c) Front = true;
  wi_says : forall i o o', acc i = Some W -> D.s_cur (back (l_w l) i) = Some o -> D.s_cur (back (l_w l') i) = Some o' -> D.o_sent o = false -> D.o_sent o' = true -> D.o_keep o' = false }.
Definition left_note (x : note) : Prop := match x with NtEnd _ _ _ _ _ q => q = None | NtShut _ r => r = ReOther end.
(** When it is no more, the system closes its sockets, one after the other.
    Nothing is read, written or decided. *)
Record Hushed (t : tworld) (W : wid) (l' : lworld) : Prop := mkHushed {
  hu_ends : forall i s, owner t i s = Some W -> wrote (l_w l') i s = wrote (t_w t) i s /\ took (l_w l') i s = took (t_w t) i s /\ (same_end (t_w t) (l_w l') i s \/ away (l_w l') i s = true);
  hu_tx : forall k, t_acc t (Dn k) = Some W -> tx_of (l_w l') k = tx_of (t_w t) k \/ tx_of (l_w l') k = None;
  hu_resp : forall i, t_acc t i = Some W -> D.s_resp (back (l_w l') i) = D.s_resp (back (t_w t) i);
  hu_calls : (forall k, l_sent l' k = true -> l_sent (t_l t) k = true) /\ (forall k, l_saw l' k = l_saw (t_l t) k);
  hu_log : exists N, l_log l' = l_log (t_l t) ++ N /\ Forall left_note N }.
Definition Obeys (t : tworld) (W : wid) (l' : lworld) : Prop := match t_ph t W with Off => False | Run => True | Quit => Winds (t_acc t) W (t_l t) l' | Dead => Hushed t W l' end.

(** *** A timer is handled *)
Definition timed (x : note) : bool := match x with NtEnd _ _ _ _ _ (Some (Timed _)) | NtShut _ (ReTimer _) => true | _ => false end.
Definition Effect (q : slot) (k : tkind) (l l' : lworld) : Prop := match q_i q, q_s q with
  | i, Back => exists t, tm k = Some t /\ l_log l' = l_log l ++ [NtShut i (ReTimer t)]
  | Up c, Front => match tm k with Some t => exists j u n f, l_log l' = l_log l ++ [NtEnd c j u n f (Some (Timed t))] | None => l_log l' = l_log l /\ quit (l_w l) (Up c) Front = false /\ quit (l_w l') (Up c) Front = true end
  | Dn _, Front => False end.
(** It has passed by the clock of the worker, and no other timer of the worker
    has an earlier deadline. *)
Definition First_due (t : tworld) (W : wid) (q : slot) (e : ent) : Prop := qowner t q = Some W /\ t_ent t q = Some e /\ e_due e <= t_clk t W /\ forall p x, qowner t p = Some W -> t_ent t p = Some x -> e_due e <= e_due x.
Definition Fires (t : tworld) (W : wid) (fire : option slot) (l' : lworld) : Prop := match fire with
  | Some q => exists e, First_due t W q e /\ Effect q (e_kind e) (t_l t) l'
  | None => exists N, l_log l' = l_log (t_l t) ++ N /\ Forall (fun x => timed x = false) N end.
Definition idle_kind (k : tkind) : bool := match k with KKeep | KIdle => true | _ => false end.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
(** What no worker does: a client acts, or something arrives, or a path fails. *)
Record Quiet (l l' : lworld) : Prop := mkQuiet {
  qu_ends : forall i s, same_end (l_w l) (l_w l') i s \/ exists k, (i, s) = (Dn k, Front);
  qu_log : l_log l' = l_log l; qu_sent : forall k, l_sent l' k = l_sent l k; qu_saw : forall k, l_saw l' k = l_saw l k }.
Inductive tstep (t : tworld) : tworld -> Prop :=
| TsQuiet l' : Lstep (t_l t) l' -> Quiet (t_l t) l' -> tstep t (TW l' (t_now t) (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t))
| TsWork W fire l' E : let t' := TW l' (t_now t) (t_clk t) (t_ph t) (t_acc t) (own_next (t_own t) W (l_w l')) E in
    Lstep (t_l t) l' -> (forall i s, same_end (t_w t) (l_w l') i s \/ owner t' i s = Some W) -> (forall k, l_sent l' k = l_sent (t_l t) k /\ l_saw l' k = l_saw (t_l t) k \/ t_acc t (Dn k) = Some W) ->
    Obeys t W l' -> Fires t W fire l' -> Ents t t' -> tstep t t'
| TsStart W : t_ph t W = Off -> tstep t (TW (t_l t) (t_now t) (set_w W (t_now t) (t_clk t)) (set_w W Run (t_ph t)) (t_acc t) (t_own t) (t_ent t))
| TsAccept W i E : let t' := TW (t_l t) (t_now t) (t_clk t) (t_ph t) (fun j => if conn_eqb j i then Some W else t_acc t j) (t_own t) E in
    t_ph t W = Run -> serves W i -> t_acc t i = None -> (forall c, i = Up c -> con_o (t_w t) c <> None) -> Ents t t' -> tstep t t'
| TsQuit W : t_ph t W = Run -> tstep t (TW (t_l t) (t_now t) (t_clk t) (set_w W Quit (t_ph t)) (t_acc t) (t_own t) (t_ent t))
(* ngx_event_no_timers_left *)
| TsExit W : t_ph t W = Quit -> (forall q, qowner t q = Some W -> t_ent t q = None) -> tstep t (TW (t_l t) (t_now t) (t_clk t) (set_w W Dead (t_ph t)) (t_acc t) (t_own t) (t_ent t))
(* it is ended: by a signal, by the system, or by a fault *)
| TsDie W E : let t' := TW (t_l t) (t_now t) (t_clk t) (set_w W Dead (t_ph t)) (t_acc t) (t_own t) E in alive (t_ph t W) = true -> Ents t t' -> tstep t t'
| TsTick n : t_now t <= n -> tstep t (TW (t_l t) n (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t))
| TsClock W : alive (t_ph t W) = true -> (forall q e, qowner t q = Some W -> t_ent t q = Some e -> t_clk t W < e_due e /\ (t_ph t W = Quit -> idle_kind (e_kind e) = false)) ->
    tstep t (TW (t_l t) (t_now t) (set_w W (t_now t) (t_clk t)) (t_ph t) (t_acc t) (t_own t) (t_ent t))
| TsRefresh q e d : t_ent t q = Some e -> again_set (e_kind e) = true -> lo (e_kind e) <= d -> d <= hi (e_kind e) ->
    tstep t (TW (t_l t) (t_now t) (t_clk t) (t_ph t) (t_acc t) (t_own t) (set_e q (Some (Ent (e_kind e) (clk_at t q) (put_due (clk_at t q) (Some e) (e_kind e) d))) (t_ent t))).
Record tstart (t : tworld) : Prop := mkTstart {
  ts_l : lstart (t_l t); ts_now : t_now t = 0; ts_clk : forall W, t_clk t W = 0; ts_ph : forall W, t_ph t W = Off; ts_acc : forall i, t_acc t i = None; ts_own : forall c, t_own t c = None; ts_ent : forall q, t_ent t q = None }.
Definition thist : (nat -> tworld) -> nat -> Prop := Hist.Hist tstart tstep.

(** ** The same executions *)
Theorem life_step t t' : tstep t t' -> star Lstep (t_l t) (t_l t').
Proof. intros S. destruct S; cbn [t_l]; try (apply star_refl); apply star_one; assumption. Qed.
Theorem life_under h M : thist h M -> exists g N f, lhist rd cd1 cd2 hostv g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ forall n, n <= M -> g (f n) = t_l (h n).
Proof.
  intros [I St]. destruct (follow Lstep (fun t l => l = t_l t) h M (t_l (h 0)) eq_refl) as (g & N & f & G0 & G & Fm & Mo & A).
  - intros n l L ->. exists (t_l (h (S n))). split; [exact (life_step _ _ (St n L))|reflexivity].
  - exists g, N, f. split; [split; [rewrite G0; exact (ts_l _ I)|exact G]|]. auto.
Qed.

(** ** Ends that did not change *)
Lemma kind_same l l' q : (forall i s, (i, s) = (q_i q, q_s q) -> same_end (l_w l) (l_w l') i s) -> (forall c, q_i q = Up c -> q_s q = Front -> (forall k, m_cl (o_px (l_w l')) k = m_cl (o_px (l_w l)) k) /\ m_who (o_px (l_w l')) c = m_who (o_px (l_w l)) c /\ forall k, l_sent l' k = l_sent l k) -> kind_of l' q = kind_of l q.
Proof.
  destruct q as [i s wr]. cbn. intros H U. specialize (H i s eq_refl). unfold kind_of. cbn [q_i q_s q_wr]. destruct i as [k|c], s; cbn [same_end back] in *; unfold side_o.
  - reflexivity.
  - now rewrite H.
  - destruct (U c eq_refl eq_refl) as (A & B & C). unfold up_kind. cbn [quit]. rewrite H. unfold user. rewrite B. destruct (rev (m_who (o_px (l_w l)) c)) as [|k r]; [reflexivity|]. unfold tx_of. rewrite A. destruct (X.tx_on _) as [d|]; [destruct (d =? c); [now rewrite A, C|reflexivity]|reflexivity].
  - now rewrite H.
Qed.

(** ** What one step does to the connections of a pool *)
Lemma asked_len cs c : asked_on cs c = len (nos cs c).
Proof. unfold asked_on, nos. destruct (nth_error cs c); [now rewrite length_map|reflexivity]. Qed.
Record Moves (w w' : oworld) : Prop := mkMoves {
  mo_who : forall c, m_who (o_px w') c = m_who (o_px w) c \/ exists k, m_who (o_px w') c = m_who (o_px w) c ++ [k] /\ ~ same_end w w' (Up c) Front /\ ~ same_end w w' (Dn k) Back;
  mo_con : forall c, con_o w c <> None -> con_o w' c <> None;
  mo_tx : forall k c, X.tx_on (tx_of w' k) = Some c -> X.tx_on (tx_of w k) = Some c \/ (~ same_end w w' (Up c) Front /\ ~ same_end w w' (Dn k) Back /\ con_o w' c <> None);
  mo_made : forall c, con_o w c = None -> con_o w' c <> None -> exists k, ~ same_end w w' (Dn k) Back }.
Lemma moves_refl w : Moves w w.
Proof. split; auto; intros; contradiction. Qed.
Lemma moves_step w w' : pstep_o rd cd1 cd2 hostv w w' -> Moves w w'.
Proof.
  intros [k e ev _ _ _ _|k p' S _ _ _|c u o' _ _ _]; [split; auto; intros; contradiction| |split; auto; intros; contradiction].
  pose proof (pbody_deal _ _ _ _ S) as De.
  assert (Side : q_tx (m_cl (o_px w) k) <> X.p_tx p' -> ~ same_end w (OWorld (o_ev w) (after (o_px w) k p') (o_or w)) (Dn k) Back).
  { intros N Q. cbn [same_end o_px] in Q. rewrite after_at in Q. apply N. rewrite <- Q. reflexivity. }
  assert (Con : forall c, con_o w c <> None -> nth_error (X.p_cs p') c <> None).
  { intros c N. pose proof (con_step cd1 hostv w k p' c S) as Q. destruct (con_o w c); [|contradiction N; reflexivity]. destruct Q as (u' & -> & _). discriminate. }
  (* only a loan lengthens a list *)
  assert (Who : forall c, asked_on (X.p_cs p') c - asked_on (m_cs (o_px w)) c = 0 \/ (asked_on (X.p_cs p') c = asked_on (m_cs (o_px w)) c + 1 /\ X.tx_on (q_tx (m_cl (o_px w) k)) = None /\ X.tx_on (X.p_tx p') = Some c)).
  { assert (Gg : forall d u v, Goes (as_one (o_px w) k) p' d u v -> forall c, asked_on (X.p_cs p') c - asked_on (m_cs (o_px w)) c = 0).
    { intros d u v [A B El At] c. cbn [as_one X.p_cs] in *. unfold asked_on. destruct (Nat.eq_dec c d) as [->|N]; [rewrite A, B, At; lia|rewrite (El _ N); lia]. }
    intros c. destruct De as [(_ & _ & [E|(d & u & v & _ & G)])|[(d & v & T & _ & T' & _ & _ & _ & El & No & _)|[(d & u & v & _ & _ & G & _)|(d & u & _ & _ & _ & G)]]]; cbn [as_one X.p_cs X.p_tx] in *; eauto.
    - left. rewrite E. lia.
    - rewrite !asked_len. destruct (Nat.eq_dec c d) as [->|N]; [right; rewrite No, length_app; cbn; auto|left; unfold nos; rewrite (El _ N); lia]. }
  split; unfold con_o, tx_of; cbn [o_px after m_who m_cs].
  - intros c. destruct (Who c) as [->|(A & T & T')]; [left; cbn; apply app_nil_r|]. right. exists k. replace (asked_on (X.p_cs p') c - asked_on (m_cs (o_px w)) c) with 1 by lia. split; [reflexivity|]. split; [|apply Side; congruence].
    cbn [same_end con_o o_px after m_cs]. intros Q. unfold con_o in Q. cbn [o_px after m_cs] in Q. unfold asked_on in A. rewrite Q in A. lia.
  - exact Con.
  - intros j c T. destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off in T by exact N; auto]. rewrite after_at in T. cbn [q_tx] in T.
    destruct De as [(E & _)|[(d & v & T0 & _ & T' & _ & V & _ & _ & No & _)|[(d & u & v & _ & E & _)|(d & u & _ & E & _)]]]; cbn [as_one X.p_cs X.p_tx] in *; try (left; congruence).
    right. assert (d = c) as -> by congruence. split; [|split; [apply Side; congruence|congruence]]. cbn [same_end]. unfold con_o. cbn [o_px after m_cs]. intros Q. unfold nos in No. rewrite Q in No. apply (f_equal (@List.length nat)) in No. rewrite length_app in No. cbn in No. lia.
  - intros c N N'. exists k. apply Side. destruct De as [(_ & _ & [E|(d & u & v & _ & G)])|[(d & v & T & _ & T' & _)|[(d & u & v & _ & _ & G & _)|(d & u & _ & _ & _ & G)]]]; cbn [as_one X.p_cs X.p_tx] in *; try congruence.
    all: exfalso; destruct G as [A B El _]; cbn [as_one X.p_cs] in *; destruct (Nat.eq_dec c d) as [->|Nd]; [congruence|rewrite (El _ Nd) in N'; contradiction].
Qed.
Lemma moves_life l l' : Lstep l l' -> Moves (l_w l) (l_w l').
Proof. intros S. destruct S as [i s d _|i _|k c _ _ _ _|k _ _ _|w' N S _ _]; cbn [l_w]; try apply moves_refl. exact (moves_step _ _ S). Qed.
Lemma same_dec_con w w' c : same_end w w' (Up c) Front -> con_o w' c = con_o w c. Proof. exact (fun H => H). Qed.

(** The one that has a connection is the last one it was lent to, so [user] is
    who has it. *)
Definition Last_user (w : oworld) : Prop := forall k c, X.tx_on (tx_of w k) = Some c -> exists r, m_who (o_px w) c = r ++ [k].
Lemma last_step w w' : pstep_o rd cd1 cd2 hostv w w' -> Last_user w -> Last_user w'.
Proof.
  intros [k e ev _ _ _ _|k p' S Al _ _|c u o' _ _ _] L; [exact L| |exact L]. pose proof (pbody_deal _ _ _ _ S) as De. intros j c. unfold tx_of. cbn [o_px after m_who].
  assert (Keep : (forall d, asked_on (X.p_cs p') d - asked_on (m_cs (o_px w)) d = 0) -> X.tx_on (X.p_tx p') = X.tx_on (q_tx (m_cl (o_px w) k)) \/ X.tx_on (X.p_tx p') = None -> X.tx_on (q_tx (m_cl (after (o_px w) k p') j)) = Some c -> exists r, m_who (o_px w) c ++ repeat k (asked_on (X.p_cs p') c - asked_on (m_cs (o_px w)) c) = r ++ [j]).
  { intros Z T E. rewrite Z. cbn [repeat]. rewrite app_nil_r. apply (L j c). unfold tx_of. destruct (Nat.eq_dec j k) as [->|N]; [rewrite after_at in E; cbn [q_tx] in E; destruct T as [T|T]; congruence|now rewrite after_off in E by exact N]. }
  assert (Gg : forall d u v, Goes (as_one (o_px w) k) p' d u v -> forall c, asked_on (X.p_cs p') c - asked_on (m_cs (o_px w)) c = 0).
  { intros d u v [A B El At] b. cbn [as_one X.p_cs] in *. unfold asked_on. destruct (Nat.eq_dec b d) as [->|N]; [rewrite A, B, At; lia|rewrite (El _ N); lia]. }
  destruct De as [(T & _ & Z)|[(d & v & T & _ & T' & _ & _ & _ & El & No & _)|[(d & u & v & _ & T & G & _)|(d & u & _ & T & _ & G)]]]; cbn [as_one X.p_cs X.p_tx] in *.
  - apply Keep; [|auto]. destruct Z as [E|(d & u & v & _ & G)]; [intros b; rewrite E; lia|exact (Gg _ _ _ G)].
  - assert (Z : forall b, asked_on (X.p_cs p') b - asked_on (m_cs (o_px w)) b = if b =? d then 1 else 0).
    { intros b. rewrite !asked_len. destruct (Nat.eqb_spec b d) as [->|N]; [rewrite No, length_app; cbn; lia|unfold nos; rewrite (El _ N); lia]. }
    rewrite Z. destruct (Nat.eq_dec j k) as [->|N].
    + rewrite after_at. cbn [q_tx]. rewrite T'. intros [= <-]. rewrite Nat.eqb_refl. exists (m_who (o_px w) d). reflexivity.
    + rewrite after_off by exact N. intros E. destruct (Al j c N E) as (_ & Nc). destruct (Nat.eqb_spec c d) as [->|]; [congruence|]. cbn [repeat]. rewrite app_nil_r. exact (L j c E).
  - apply Keep; [exact (Gg _ _ _ G)|auto].
  - apply Keep; [exact (Gg _ _ _ G)|left; now rewrite T].
Qed.
Lemma last_start w : pstart_o w -> Last_user w. Proof. intros [_ B _] k c. unfold tx_of. rewrite B. discriminate. Qed.
Theorem user_has w k c : Last_user w -> X.tx_on (tx_of w k) = Some c -> user w c = Some k.
Proof. intros L T. destruct (L k c T) as (r & E). unfold user. rewrite E, rev_app_distr. cbn [rev app]. now rewrite T, Nat.eqb_refl. Qed.

(** ** Which worker has what *)
Record Home (t : tworld) : Prop := mkHome {
  ho_own : forall c, t_own t c = None <-> con_o (t_w t) c = None;
  ho_px : forall c W, t_own t c = Some W -> exists g, W = Px g;
  ho_acc : forall i W, t_acc t i = Some W -> serves W i;
  ho_who : forall c k, In k (m_who (o_px (t_w t)) c) -> t_own t c <> None /\ t_acc t (Dn k) = t_own t c;
  ho_tx : forall k c, X.tx_on (tx_of (t_w t) k) = Some c -> t_own t c <> None /\ t_acc t (Dn k) = t_own t c }.
Lemma home_start t : tstart t -> Home t.
Proof.
  intros [[[A B C] _ _ _ _ _] _ _ _ D E _]. split; unfold t_w, con_o, tx_of; rewrite ?B; cbn.
  - intros c. rewrite E. destruct c; tauto.
  - intros c W. rewrite E. discriminate.
  - intros i W. rewrite D. discriminate.
  - intros c k [].
  - discriminate.
Qed.
Lemma home_same t t' : t_l t' = t_l t -> t_own t' = t_own t -> (forall i W, t_acc t i = Some W -> t_acc t' i = Some W) -> (forall i W, t_acc t' i = Some W -> serves W i) -> Home t -> Home t'.
Proof.
  intros El Eo A S [H1 H2 _ H4 H5]. split; unfold t_w; rewrite ?El, ?Eo; auto.
  - intros c k I. destruct (H4 c k I) as (N & E). split; [exact N|]. destruct (t_own t c) as [W|]; [exact (A _ _ E)|contradiction N; reflexivity].
  - intros k c I. destruct (H5 k c I) as (N & E). split; [exact N|]. destruct (t_own t c) as [W|]; [exact (A _ _ E)|contradiction N; reflexivity].
Qed.
Lemma own_later own W w' c : own c <> None -> own_next own W w' c = own c. Proof. unfold own_next. destruct (own c); [reflexivity|intros N; contradiction N; reflexivity]. Qed.
Lemma home_step t t' : tstep t t' -> Home t -> Home t'.
Proof.
  intros S H. destruct S as [l' S Q|W fire l' E t' S On Ca Ob Fi En|W P|W i E t' P Sv N U En|W P|W P N|W E t' P En|n L|W P N|q e d E A L L']; try (apply (home_same t); cbn; auto; exact (ho_acc _ H)).
  - destruct H as [H1 H2 H3 H4 H5]. pose proof (moves_life _ _ S) as [M1 M2 M3 M4]. destruct Q as [Q _ _ _].
    assert (Qc : forall c, con_o (l_w l') c = con_o (t_w t) c) by (intros c; destruct (Q (Up c) Front) as [E|(k & E)]; [exact E|discriminate E]).
    split; unfold t_w in *; cbn [t_l t_acc t_own]; auto.
    + intros c. rewrite Qc. apply H1.
    + intros c k I. destruct (M1 c) as [E|(j & _ & B & _)]; [rewrite E in I; exact (H4 c k I)|destruct (Q (Up c) Front) as [E|(? & E)]; [contradiction|discriminate E]].
    + intros k c T. destruct (M3 k c T) as [E|(B & _)]; [exact (H5 k c E)|destruct (Q (Up c) Front) as [E|(? & E)]; [contradiction|discriminate E]].
  - destruct H as [H1 H2 H3 H4 H5]. pose proof (moves_life _ _ S) as [M1 M2 M3 M4].
    assert (Mv : forall i s, ~ same_end (t_w t) (l_w l') i s -> owner t' i s = Some W) by (intros i s B; destruct (On i s) as [?|?]; [contradiction|assumption]).
    split; unfold t_w in *; cbn [t' t_l t_acc t_own]; auto.
    + intros c. unfold own_next. destruct (t_own t c) as [V|] eqn:Eo.
      * split; [discriminate|]. intros B. destruct (M2 c) as []; [|exact B]. intros B'. apply H1 in B'. congruence.
      * destruct (con_o (l_w l') c); split; auto; discriminate.
    + intros c V. unfold own_next. destruct (t_own t c) as [V'|] eqn:Eo; [intros [= <-]; eauto|]. destruct (con_o (l_w l') c) eqn:Ec; [|discriminate]. intros [= <-]. apply H1 in Eo. destruct (M4 c Eo) as (k & B); [congruence|]. specialize (Mv (Dn k) Back B). cbn in Mv. apply H3 in Mv. destruct W; [eauto|destruct Mv].
    + intros c k I. destruct (M1 c) as [Em|(j & Em & B & B')]; rewrite Em in I; [destruct (H4 c k I) as (X1 & X2); now rewrite (own_later _ _ _ _ X1)|]. apply in_app_iff in I as [I|[<-|[]]]; [destruct (H4 c k I) as (X1 & X2); now rewrite (own_later _ _ _ _ X1)|].
      pose proof (Mv _ _ B) as X1. pose proof (Mv _ _ B') as X2. cbn in X1, X2. rewrite X1, X2. split; [discriminate|reflexivity].
    + intros k c T. destruct (M3 k c T) as [Em|(B & B' & _)]; [destruct (H5 k c Em) as (X1 & X2); now rewrite (own_later _ _ _ _ X1)|]. pose proof (Mv _ _ B) as X1. pose proof (Mv _ _ B') as X2. cbn in X1, X2. rewrite X1, X2. split; [discriminate|reflexivity].
  - apply (home_same t); cbn [t' t_l t_own t_acc]; auto.
    + intros j V E'. destruct (conn_eqb j i) eqn:B; [|exact E']. apply conn_is in B as ->. congruence.
    + intros j V. destruct (conn_eqb j i) eqn:B; [intros [= <-]; apply conn_is in B as ->; exact Sv|apply (ho_acc _ H)].
Qed.
Theorem home_all h M n : thist h M -> n <= M -> Home (h n).
Proof. intros H L. exact (Hist.hist_all _ _ Home h M home_start (fun a b J S => home_step a b S J) H n L). Qed.

(** ** Each timer is one that the program set, within its bounds *)
Definition Sound (c : nat) (e : ent) : Prop := e_set e <= c /\ e_set e + lo (e_kind e) <= e_due e + lazy_ms /\ e_due e <= e_set e + hi (e_kind e) + lazy_ms /\ (again_set (e_kind e) = false -> e_due e = e_set e + lo (e_kind e)).
Definition Right (t : tworld) (q : slot) : Prop := match t_ent t q with Some e => has t q = Some (e_kind e) /\ Sound (clk_at t q) e | None => has t q = None end.
Lemma near_in a b : near a b = true -> a < b + lazy_ms /\ b < a + lazy_ms. Proof. unfold near. rewrite andb_true_iff, !Nat.ltb_lt. auto. Qed.
Lemma put_in c e k d : put_due c e k d = c + d \/ (exists x, e = Some x /\ put_due c e k d = e_due x /\ c + d < e_due x + lazy_ms /\ e_due x < c + d + lazy_ms /\ goes_over (e_kind x) k = true).
Proof.
  unfold put_due. destruct e as [x|]; [|auto]. destruct (goes_over (e_kind x) k && near (c + d) (e_due x)) eqn:E; [|auto]. apply andb_true_iff in E as (A & B). apply near_in in B. right. exists x. intuition.
Qed.
Lemma once_is k : again_set k = false -> lo k = hi k. Proof. destruct k; cbn; intros E; try discriminate E; reflexivity. Qed.
Lemma over_once a b : goes_over a b = true -> a <> b -> again_set b = true. Proof. destruct a, b; cbn; intros E N; try discriminate E; try reflexivity; congruence. Qed.
Lemma reset_sound c e k e' : Reset c e k e' -> (forall x, e = Some x -> Sound c x) -> match e' with Some x => k = Some (e_kind x) /\ Sound c x | None => k = None end.
Proof.
  intros [|x ->|k' d N A B] S; [reflexivity|auto|]. split; [reflexivity|]. unfold Sound. cbn [e_set e_kind e_due]. destruct (put_in c e k' d) as [->|(x & -> & -> & C & D & G)].
  - repeat split; try lia. intros O. rewrite <- (once_is _ O) in B. lia.
  - repeat split; try lia. intros O. rewrite (over_once _ _ G (N _ eq_refl)) in O. discriminate O.
Qed.
Lemma sound_later c d e : c <= d -> Sound c e -> Sound d e. Proof. intros L (A & B). split; [lia|exact B]. Qed.
Lemma right_ents t t' : Ents t t' -> (forall q, Right t q) -> (forall q, t_ent t q <> None -> clk_at t q <= clk_at t' q) -> forall q, Right t' q.
Proof.
  intros E R C q. specialize (E q). specialize (R q). pose proof (C q) as Cq. unfold Right in *. apply reset_sound in E; [destruct (t_ent t' q); exact E|]. intros x Ex. rewrite Ex in R, Cq. apply (sound_later (clk_at t q)); [apply Cq; discriminate|apply R].
Qed.
Record Tidy (t : tworld) : Prop := mkTidy { td_home :> Home t; td_right : forall q, Right t q; td_clk : forall W, t_clk t W <= t_now t; td_off : forall W, t_ph t W = Off -> forall q, qowner t q <> Some W }.
Lemma has_owned t q : Right t q -> t_ent t q <> None -> exists W, qowner t q = Some W /\ alive (t_ph t W) = true.
Proof. unfold Right, has. destruct (t_ent t q); [|intros _ N; contradiction N; reflexivity]. intros (E & _) _. destruct (qowner t q) as [W|]; [|discriminate E]. destruct (alive (t_ph t W)) eqn:A; [eauto|discriminate E]. Qed.
Lemma right_same t t' q : Right t q -> t_ent t' q = t_ent t q -> has t' q = has t q -> clk_at t q <= clk_at t' q -> Right t' q.
Proof. unfold Right. intros R -> -> L. destruct (t_ent t q); [|exact R]. destruct R as (A & B). split; [exact A|exact (sound_later _ _ _ L B)]. Qed.
Lemma quiet_has l l' : Lstep l l' -> Quiet l l' -> forall q, kind_of l' q = kind_of l q.
Proof.
  intros S [Q _ Qs _] q. destruct (q_i q) as [k|c] eqn:Ei, (q_s q) eqn:Es; try (unfold kind_of; rewrite Ei, Es; reflexivity); apply kind_same; rewrite ?Ei, ?Es; try discriminate; try (intros i s [= -> ->]; destruct (Q (Up c) Front) as [E|(? & E)]; [exact E|discriminate E]).
  - intros i s [= -> ->]. destruct (Q (Dn k) Back) as [E|(? & E)]; [exact E|discriminate E].
  - intros d [= ->] _. split; [intros k; destruct (Q (Dn k) Back) as [E|(? & E)]; [exact E|discriminate E]|]. split; [|exact Qs]. destruct (mo_who _ _ (moves_life _ _ S) d) as [E|(j & _ & B & _)]; [exact E|destruct (Q (Up d) Front) as [E|(? & E)]; [contradiction|discriminate E]].
  - intros i s [= -> ->]. destruct (Q (Up c) Back) as [E|(? & E)]; [exact E|discriminate E].
Qed.
Lemma tidy_start t : tstart t -> Tidy t.
Proof.
  intros S. pose proof (home_start _ S) as H. destruct S as [_ N C P A O E]. assert (Q : forall q, qowner t q = None) by (intros [i s w]; unfold qowner, owner; destruct i, s; cbn; auto). split; [exact H| | |].
  - intros q. unfold Right, has. now rewrite E, Q.
  - intros W. rewrite C. lia.
  - intros W _ q. rewrite Q. discriminate.
Qed.
Lemma tidy_step t t' : tstep t t' -> Tidy t -> Tidy t'.
Proof.
  intros S [H R C F]. pose proof (home_step _ _ S H) as H'. split; [exact H'| | |].
  - clear H'. destruct S as [l' S Q|W fire l' E t' S On Ca Ob Fi En|W P|W i E t' P Sv N U En|W P|W P N|W E t' P En|n L|W P N|q e d E A L L'].
    + intros q. apply (right_same t); auto. unfold has, qowner, owner. cbn [t_acc t_own t_ph t_l]. now rewrite (quiet_has _ _ S Q).
    + apply (right_ents t); auto. intros q N. destruct (has_owned _ _ (R q) N) as (V & Qo & _). unfold clk_at. assert (qowner t' q = Some V) as ->; [|rewrite Qo; cbn; lia]. revert Qo. unfold qowner, owner. destruct (q_i q) as [k|c], (q_s q); cbn; auto. intros Qo. unfold own_next. now rewrite Qo.
    + intros q. apply (right_same t); auto; unfold has, clk_at; change (qowner (TW _ _ _ _ _ _ _) q) with (qowner t q); cbn [t_ph t_l t_clk]; destruct (qowner t q) as [V|] eqn:Qo; auto; destruct (wid_dec V W) as [->|N]; try (destruct (F W P q Qo)); now rewrite set_w_off by exact N.
    + apply (right_ents t); auto. intros q Ne. destruct (has_owned _ _ (R q) Ne) as (V & Qo & _). unfold clk_at. assert (qowner t' q = Some V) as ->; [|rewrite Qo; cbn; lia]. revert Qo. unfold qowner, owner. destruct (q_i q) as [k|c], (q_s q); cbn [t' t_acc t_own at_end]; auto; intros Qo; (match goal with |- (if ?b then _ else _) = _ => destruct b eqn:B end; [apply conn_is in B; congruence|exact Qo]).
    + intros q. apply (right_same t); auto. unfold has. change (qowner (TW _ _ _ _ _ _ _) q) with (qowner t q). cbn [t_ph t_l]. destruct (qowner t q) as [V|] eqn:Qo; auto. destruct (wid_dec V W) as [->|N0]; [now rewrite set_w_at, P|now rewrite set_w_off by exact N0].
    + intros q. destruct (qowner t q) as [V|] eqn:Qo; [destruct (wid_dec V W) as [->|N0]|].
      * unfold Right. cbn [t_ent]. rewrite (N q Qo). unfold has. change (qowner (TW _ _ _ _ _ _ _) q) with (qowner t q). cbn [t_ph]. now rewrite Qo, set_w_at.
      * apply (right_same t); auto. unfold has. change (qowner (TW _ _ _ _ _ _ _) q) with (qowner t q). cbn [t_ph t_l]. now rewrite Qo, set_w_off by exact N0.
      * apply (right_same t); auto. unfold has. change (qowner (TW _ _ _ _ _ _ _) q) with (qowner t q). now rewrite Qo.
    + apply (right_ents t); auto.
    + intros q. apply (right_same t); auto.
    + intros q. apply (right_same t); auto. unfold clk_at. change (qowner (TW _ _ _ _ _ _ _) q) with (qowner t q). cbn [t_clk]. destruct (qowner t q) as [V|]; [|lia]. destruct (wid_dec V W) as [->|N0]; [rewrite set_w_at; apply C|rewrite set_w_off by exact N0; lia].
    + intros p. destruct (slot_eqb p q) eqn:B.
      * apply slot_is in B as ->. pose proof (R q) as Rq. unfold Right in *. cbn [t_ent]. rewrite set_e_at. rewrite E in Rq. destruct Rq as (K & So1 & So2 & So3 & So4). split; [exact K|]. change (clk_at (TW _ _ _ _ _ _ _) q) with (clk_at t q). unfold Sound. cbn [e_kind e_set e_due].
        destruct (put_in (clk_at t q) (Some e) (e_kind e) d) as [->|(x & [= <-] & -> & X1 & X2 & _)]; repeat split; try lia; intros Z; congruence.
      * apply (right_same t); auto. cbn [t_ent]. apply set_e_off. intros ->. rewrite (proj2 (slot_is q q) eq_refl) in B. discriminate B.
  - intros V. destruct S; cbn; auto; try (destruct (wid_dec V W) as [->|N0]; [rewrite set_w_at; lia|rewrite set_w_off by exact N0; apply C]). exact (Nat.le_trans _ _ _ (C V) H0).
  - clear H'. intros V. assert (Ph : forall W p f, p <> Off -> set_w W p f V = Off -> f V = Off /\ V <> W).
    { intros W p f Np. destruct (wid_dec V W) as [->|N0]; [rewrite set_w_at; congruence|rewrite set_w_off by exact N0; auto]. }
    destruct S as [l' S Q|W fire l' E t' S On Ca Ob Fi En|W P|W i E t' P Sv N U En|W P|W P N|W E t' P En|n L|W P N|q e d E A L L']; cbn [t_ph]; try exact (F V); try (intros Pv; refine (F V (proj1 (Ph _ _ _ _ Pv))); discriminate).
    + intros Pv q Qo. apply (F V Pv q). revert Qo. unfold qowner, owner. destruct (q_i q) as [k|c], (q_s q); cbn; auto. unfold own_next. destruct (t_own t c); [auto|]. destruct (con_o (l_w l') c); [|discriminate]. intros [= <-]. unfold Obeys in Ob. cbn [t' t_ph] in Pv. rewrite Pv in Ob. destruct Ob.
    + intros Pv q Qo. apply (F V Pv q). revert Qo. unfold qowner, owner. destruct (q_i q) as [k|c], (q_s q); cbn [t' t_acc t_own at_end]; auto; (match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:B end; [intros [= <-]; cbn [t' t_ph] in Pv; congruence|auto]).
Qed.
Theorem tidy_all h M n : thist h M -> n <= M -> Tidy (h n).
Proof. intros H L. exact (Hist.hist_all _ _ Tidy h M tidy_start (fun a b J S => tidy_step a b S J) H n L). Qed.

(** ** They are timers of [TcpWorld] *)
Theorem kind_armed l i wr k : kind_of l (Slot i Back wr) = Some k -> D.s_shut (back (l_w l) i) = false /\ exists t, tm k = Some t /\ armed_side (back (l_w l) i) t.
Proof.
  unfold kind_of. cbn [q_i q_s q_wr]. intros E. assert (Q : (if wr then side_write (back (l_w l) i) else side_read (back (l_w l) i)) = Some k) by (destruct i; exact E). clear E. set (n := back (l_w l) i) in *. destruct wr.
  - unfold side_write in Q. destruct (D.s_shut n); [discriminate Q|]. split; [reflexivity|]. destruct (D.s_out n) eqn:Eo; [discriminate Q|]. injection Q as <-. exists TmOut. split; [reflexivity|]. cbn. rewrite Eo. discriminate.
  - unfold side_read in Q. destruct (D.s_shut n); [discriminate Q|]. split; [reflexivity|]. destruct (D.k_ling (D.s_ctl n)) eqn:Ek; [injection Q as <-; exists TmLinger; auto|]. destruct (D.k_read (D.s_ctl n)) eqn:Er; [injection Q as <-; exists TmBody; auto|].
    destruct (D.k_disc (D.s_ctl n) && negb (D.k_resp (D.s_ctl n))) eqn:Ed; [injection Q as <-; exists TmDrain; split; [reflexivity|]; apply andb_true_iff in Ed as (A & B); apply negb_true_iff in B; split; assumption|].
    destruct (D.s_cur n) as [o|] eqn:Ec.
    + destruct (D.o_hand o) eqn:Eh; [discriminate Q|]. destruct (D.o_sent o); [discriminate Q|]. injection Q as <-. exists TmHead. split; [reflexivity|]. cbn. now rewrite Ec.
    + destruct (D.s_next n) eqn:Ex; injection Q as <-; [exists TmKeep|exists TmHead]; (split; [reflexivity|]); cbn; rewrite Ec, Ex; [split; [reflexivity|discriminate]|reflexivity].
Qed.
Lemma user_is w c k : user w c = Some k -> X.tx_on (tx_of w k) = Some c.
Proof. unfold user. destruct (rev (m_who (o_px w) c)) as [|j r]; [discriminate|]. destruct (X.tx_on (tx_of w j)) as [d|] eqn:T; [|discriminate]. destruct (Nat.eqb_spec d c) as [->|]; [|discriminate]. intros [= <-]. exact T. Qed.
Theorem kind_armed_up l c wr k : (forall u x, tx_of (l_w l) u = Some x -> X.t_put x <= len (X.t_text x)) -> kind_of l (Slot (Up c) Front wr) = Some k -> quit (l_w l) (Up c) Front = false /\
  ((k = KIdle /\ user (l_w l) c = None) \/ exists u x t, user (l_w l) c = Some u /\ tx_of (l_w l) u = Some x /\ X.tx_on (Some x) = Some c /\ tm k = Some t /\ armed_tx (l_sent l u) x t).
Proof.
  intros Le. unfold kind_of, up_kind. cbn [q_i q_s q_wr]. destruct (quit (l_w l) (Up c) Front); [discriminate|]. intros Q. split; [reflexivity|]. destruct (user (l_w l) c) as [u|] eqn:U.
  - pose proof (user_is _ _ _ U) as T. destruct (tx_of (l_w l) u) as [x|] eqn:E; [|discriminate Q]. right. exists u, x. specialize (Le _ _ E). destruct wr.
    + unfold up_write in Q. unfold armed_tx. destruct (X.t_ph x) as [|d ca|d f co cl|d cl]; try discriminate Q.
      * destruct (l_sent l u); [destruct (Nat.ltb_spec (X.t_put x) (len (X.t_text x))); [|discriminate Q]; injection Q as <-; exists TmSend; auto 8|]. destruct ca; [discriminate Q|]. injection Q as <-. exists TmConnect. auto 8.
      * destruct (l_sent l u); [|discriminate Q]. cbn [andb] in Q. destruct (Nat.ltb_spec (X.t_put x) (len (X.t_text x))); [|discriminate Q]. injection Q as <-. exists TmSend. auto 8.
    + unfold up_read in Q. unfold armed_tx. destruct (X.t_ph x) as [|d ca|d f co cl|d cl]; try discriminate Q.
      * destruct (Nat.eqb_spec (X.t_put x) (len (X.t_text x))); [|discriminate Q]. injection Q as <-. exists TmRead. auto 8.
      * injection Q as <-. exists TmRead. auto 8.
  - left. destruct (con_o (l_w l) c); [|discriminate Q]. destruct wr; [discriminate Q|]. injection Q as <-. auto.
Qed.
End WORLD.
