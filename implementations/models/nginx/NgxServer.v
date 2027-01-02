(** * DELTA-D3-B (file NgxServer): the server that serves files, with its workers,
      its clock, its timers, its limits and the lines to it

    [NgxFileRole.file_role] is what nginx 1.31.10 does on one connection with
    the configuration that comes with it.  Here is the whole server: any number
    of connections, each a run of that role ([server_hosts]), and around them
    what decides when a step of a role may be taken, and which.

    Whoever is at the other end is not named.  He brings octets and ends, and
    any; a system that has this server as a part says more about him.

    A connection ([line]):
    - [a_in], [a_end]: the octets that have arrived from the other side, read or
      not, and its end, as it arrived: [Fin], [Rst], or [Cut] (the path failed);
    - [a_or]: the role: what was read, chosen and written;
    - [a_out], [a_told]: how many of the octets that were written have arrived
      at the other side, and the end of nginx, as it has arrived there;
      [a_rst]: nginx closed with octets that it did not read; [a_cut]: the path
      has failed;
    - [a_acc]: the worker that accepted it; [a_rd], [a_wr]: the timers of its
      read and its write event ([NgxTimes]);
    - [a_born], [a_last], [a_ok]: the records of DELTA-O93: when it was accepted,
      when the reading of what is not used is to stop, and if the connection
      may stay open behind this request;
    - [a_why]: why nginx closed it.

    The steps: [outer], what the lines and the other side do; [works], a worker
    takes one step of the role on one of its connections, and everything that
    the step depends on is there in the same state: it reads only what has
    arrived; it writes not to an end that is known to be dead; a worker that
    winds up keeps no connection ([Winds]), one that is dead only closes; a
    timer is handled only if its deadline has passed and no earlier one of the
    worker waits; the timers are set as [NgxTimes.Reset] says; and the limits of
    DELTA-O93 hold ([Limits]).  And the steps of the workers themselves:
    start, accept, wind up, exit, die; the clock of the system and that of a
    worker; and a timer that is set again.

    - [server_hosts]: it is a host of [file_role] in the terms of
      [DMCommon.Service]; so each fact about the role holds on each connection;
    - [good_all]: what holds in each state.

    keepalive_timeout is a parameter ([NgxTimes.times]).  Read by hand from
    nginx 1.31.10 (docs/delta-d2-c2-b.md, docs/delta-o93.md).  A response
    is handed on and written as in [NgxHand]; what is proved is about the
    executions of the model.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Response.
From DMCommon Require Import MsgText Facts Compose Service Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxServe NgxFile NgxFileRun NgxHand NgxFileRole NgxTimes NgxCaps.
From DMNginx Require NgxOctets NgxBytes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** A connection *)
Inductive stop := Fin | Rst | Cut.
Inductive reason := RePeer | ReTimer (k : tkind) | ReDone | ReOther.
Record line := Line {
  a_in : bytes; a_end : option stop; a_or : role_st; a_out : nat; a_told : option stop; a_rst : bool; a_cut : bool;
  a_acc : option nat; a_rd : option ent; a_wr : option ent; a_born : option nat; a_last : option nat; a_ok : bool; a_why : option reason }.
Definition line0 : line := Line [] None role0 0 None false false None None None None None false None.
Definition side_of (a : line) : st := f_st (a_or a).
Definition wrote (a : line) : nat := len (s_wire (side_of a)).
Definition took (a : line) : nat := Z.to_nat (read_to (side_of a)).
(** No octet is written any more: closed, or the sending half is
    (ngx_http_set_lingering_close). *)
Definition no_more (n : st) : bool := s_shut n || k_ling (s_ctl n).

(** ** What the lines and the other side do *)
Definition brings (a : line) (x : bytes) : line := Line (a_in a ++ x) (a_end a) (a_or a) (a_out a) (a_told a) (a_rst a) (a_cut a) (a_acc a) (a_rd a) (a_wr a) (a_born a) (a_last a) (a_ok a) (a_why a).
Definition ends (a : line) (z : stop) : line := Line (a_in a) (Some z) (a_or a) (a_out a) (a_told a) (a_rst a) (a_cut a) (a_acc a) (a_rd a) (a_wr a) (a_born a) (a_last a) (a_ok a) (a_why a).
Definition carried (a : line) (n : nat) (t : option stop) (r c : bool) : line := Line (a_in a) (a_end a) (a_or a) n t r c (a_acc a) (a_rd a) (a_wr a) (a_born a) (a_last a) (a_ok a) (a_why a).
Inductive outer (a : line) : line -> Prop :=
| OuIn x : a_end a = None -> x <> [] -> outer a (brings a x)
| OuEnd z : a_end a = None \/ (a_end a = Some Fin /\ z <> Fin) -> (z = Cut -> a_cut a = true) -> outer a (ends a z)
| OuOut n : a_told a = None -> a_out a < n -> n <= wrote a -> outer a (carried a n None (a_rst a) (a_cut a))
| OuFin : no_more (side_of a) = true -> a_told a = None -> a_out a = wrote a -> outer a (carried a (a_out a) (Some Fin) (a_rst a) (a_cut a))
| OuAbort : s_shut (side_of a) = true -> took a < len (a_in a) -> a_rst a = false -> outer a (carried a (a_out a) (a_told a) true (a_cut a))
| OuRst : a_rst a = true -> a_told a <> Some Rst -> outer a (carried a (a_out a) (Some Rst) true (a_cut a))
| OuCut : a_cut a = false -> outer a (carried a (a_out a) (a_told a) (a_rst a) true)
| OuLost : a_cut a = true -> a_told a = None \/ a_told a = Some Fin -> outer a (carried a (a_out a) (Some Cut) (a_rst a) true).

Lemma ling_stays cd n n' : client cd n n' -> k_ling (s_ctl n) = true -> s_shut n' || k_ling (s_ctl n') = true.
Proof.
  intros C L. enough (Q : k_ling (s_ctl n') = true) by (rewrite Q; apply orb_true_r). destruct C as [S|S|[_ _ _ _ Ct _ _]|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E F _ -> ->]; [| |congruence| |exact L|discriminate L].
  - destruct S; cbn [s_ctl] in *; try congruence; subst; try discriminate L; try exact L; try reflexivity; unfold again, final; try destruct h; try destruct (_ =? _); exact L.
  - destruct S; cbn [s_ctl] in *; try congruence; subst; try discriminate L; try exact L; unfold again, spoiled; try destruct h; try destruct (k_disc k); exact L.
  - destruct S; cbn [s_ctl] in *; subst; first [discriminate L|exact L|reflexivity].
Qed.

Section SERVER.
Context {Tm : times}.
Variables (ca : caps) (ph : nat) (cd : code) (date : bytes -> Z) (page : nat -> bytes) (etag : stat -> bytes).
Local Abbreviation role := (file_role cd date page etag).
Local Abbreviation Rstep := (role_step cd date page etag).

(** ** What a worker may do on one connection *)
(** While it winds up: no connection is kept, and one that waits for a request
    is only closed; the heads of responses say so. *)
Record Winds (n n' : st) : Prop := mkWinds {
  wi_keep : s_cur n <> None -> s_cur n' <> None;
  wi_idle : side_read n = Some KKeep -> n' = n \/ s_shut n' = true;
  wi_says : forall o o', s_cur n = Some o -> s_cur n' = Some o' -> o_sent o = false -> o_sent o' = true -> o_keep o' = false }.
(** When it is no more, the system closes its sockets: nothing is read, written
    or decided. *)
Record Hushed (n n' : st) : Prop := mkHushed { hu_shut : s_shut n' = true; hu_wire : s_wire n' = s_wire n; hu_read : read_to n' = read_to n; hu_resp : s_resp n' = s_resp n; hu_cur : s_cur n' = s_cur n }.
Definition Obeys (p : phase) (n n' : st) : Prop := match p with Off => False | Run => True | Quit => Winds n n' | Dead => Hushed n n' end.
(** What it needs of the line. *)
Record Lawful (a : line) (n' : st) : Prop := mkLawful {
  la_read : covers_down n' (a_in a);
  la_write : s_wire n' = s_wire (side_of a) \/ (no_more (side_of a) = false /\ (a_end a = None \/ a_end a = Some Fin));
  la_gone : k_gone (s_ctl (side_of a)) = false -> k_gone (s_ctl n') = true -> s_cur n' = s_cur (side_of a) -> a_end a <> None }.
(** Why it closes.  [First wr e]: the timer [e] of the read or the write event
    of this connection is the one that is handled. *)
Inductive Closes (First : bool -> ent -> Prop) (a : line) (n' : st) : option reason -> Prop :=
| CsNot : s_shut n' = s_shut (side_of a) -> Closes First a n' (a_why a)
| CsPeer : s_shut (side_of a) = false -> s_shut n' = true -> a_end a <> None -> Closes First a n' (Some RePeer)
| CsTimer (wr : bool) e : s_shut (side_of a) = false -> s_shut n' = true -> (if wr then a_wr a else a_rd a) = Some e -> First wr e -> Closes First a n' (Some (ReTimer (e_kind e)))
| CsDone : s_shut (side_of a) = false -> s_shut n' = true -> k_end (s_ctl (side_of a)) = true -> Closes First a n' (Some ReDone)
| CsOther : s_shut (side_of a) = false -> s_shut n' = true -> Closes First a n' (Some ReOther).
(** The limits, with the clock [k] of the worker. *)
Definition young (k : nat) (a : line) : bool := (reqs (side_of a) <? cp_req ca) && match a_born a with Some b => k <=? b + cp_ms ca | None => false end.
Definition ok_then (k : nat) (a : line) (n' : st) : bool := ok_after (young k a) (side_of a) n' (a_ok a).
Definition last_then (k : nat) (a : line) (n' : st) : option nat := last_after ca ph k (side_of a) n' (a_last a).
Definition Waits (k : nat) (last : option nat) (e e' : option ent) : Prop := forall x y, last = Some x -> e' = Some y -> drains (e_kind y) = true -> e = e' \/ (sec ph k < x /\ e_due y = put_due k e (e_kind y) (rest ph k x)).
Record Limits (k : nat) (a : line) (n' : st) (e' : option ent) : Prop := mkLimits {
  li_says : forall o o', s_cur (side_of a) = Some o -> s_cur n' = Some o' -> o_sent o = false \/ o_hand o = false -> o_sent o' = true -> o_keep o' = true -> ok_then k a n' = true;
  li_read : forall x, a_last a = Some x -> read_to n' <> read_to (side_of a) -> sec ph k < x;
  li_wait : Waits k (last_then k a n') (a_rd a) e' }.
Definition kind_in (p : phase) (k : option tkind) : option tkind := if alive p then k else None.
Definition worked (k : nat) (a : line) (x : role_st) (e1 e2 : option ent) (w : option reason) : line :=
  Line (a_in a) (a_end a) x (a_out a) (a_told a) (a_rst a) (a_cut a) (a_acc a) e1 e2 (a_born a) (last_then k a (f_st x)) (ok_then k a (f_st x)) w.
Inductive works (k : nat) (p : phase) (First : bool -> ent -> Prop) (a : line) : line -> Prop :=
| Works x e1 e2 w : Rstep (a_or a) x -> Lawful a (f_st x) -> Obeys p (side_of a) (f_st x) -> Closes First a (f_st x) w -> Limits k a (f_st x) e1 ->
    Reset k (a_rd a) (kind_in p (side_read (f_st x))) e1 -> Reset k (a_wr a) (kind_in p (side_write (f_st x))) e2 -> works k p First a (worked k a x e1 e2 w).

(** ** The server *)
Record server := Server { w_now : nat; w_clk : nat -> nat; w_ph : nat -> phase; w_ln : nat -> line }.
Definition at_ {T : Type} (i : nat) (x : T) (f : nat -> T) : nat -> T := fun j => if j =? i then x else f j.
Lemma at_at {T : Type} i (x : T) f : at_ i x f i = x. Proof. unfold at_. now rewrite Nat.eqb_refl. Qed.
Lemma at_off {T : Type} i (x : T) f j : j <> i -> at_ i x f j = f j. Proof. unfold at_. intros N. destruct (Nat.eqb_spec j i); [contradiction|reflexivity]. Qed.
Definition ent_of (a : line) (wr : bool) : option ent := if wr then a_wr a else a_rd a.
(** The timer has passed by the clock of its worker, and no other timer of this
    worker has an earlier deadline. *)
Definition First_due (s : server) (W : nat) (e : ent) : Prop := e_due e <= w_clk s W /\ forall c wr x, a_acc (w_ln s c) = Some W -> ent_of (w_ln s c) wr = Some x -> e_due e <= e_due x.
Definition taken (k W : nat) (a : line) (e1 e2 : option ent) : line := Line (a_in a) (a_end a) (a_or a) (a_out a) (a_told a) (a_rst a) (a_cut a) (Some W) e1 e2 (Some k) (a_last a) (a_ok a) (a_why a).
Definition timers (a : line) (e1 e2 : option ent) : line := Line (a_in a) (a_end a) (a_or a) (a_out a) (a_told a) (a_rst a) (a_cut a) (a_acc a) e1 e2 (a_born a) (a_last a) (a_ok a) (a_why a).
Definition of_ (W : nat) (a : line) : bool := match a_acc a with Some V => V =? W | None => false end.
Inductive sstep (s : server) : server -> Prop :=
| SsOuter c a' : outer (w_ln s c) a' -> sstep s (Server (w_now s) (w_clk s) (w_ph s) (at_ c a' (w_ln s)))
| SsWork W c a' : a_acc (w_ln s c) = Some W -> works (w_clk s W) (w_ph s W) (fun _ => First_due s W) (w_ln s c) a' -> sstep s (Server (w_now s) (w_clk s) (w_ph s) (at_ c a' (w_ln s)))
| SsStart W : w_ph s W = Off -> sstep s (Server (w_now s) (at_ W (w_now s) (w_clk s)) (at_ W Run (w_ph s)) (w_ln s))
| SsAccept W c e1 e2 : w_ph s W = Run -> a_acc (w_ln s c) = None -> Reset (w_clk s W) None (side_read (side_of (w_ln s c))) e1 -> Reset (w_clk s W) None (side_write (side_of (w_ln s c))) e2 ->
    sstep s (Server (w_now s) (w_clk s) (w_ph s) (at_ c (taken (w_clk s W) W (w_ln s c) e1 e2) (w_ln s)))
| SsQuit W : w_ph s W = Run -> sstep s (Server (w_now s) (w_clk s) (at_ W Quit (w_ph s)) (w_ln s))
(* ngx_event_no_timers_left *)
| SsExit W : w_ph s W = Quit -> (forall c wr, a_acc (w_ln s c) = Some W -> ent_of (w_ln s c) wr = None) -> sstep s (Server (w_now s) (w_clk s) (at_ W Dead (w_ph s)) (w_ln s))
(* it is ended: by a signal, by the system, or by a fault *)
| SsDie W : alive (w_ph s W) = true -> sstep s (Server (w_now s) (w_clk s) (at_ W Dead (w_ph s)) (fun c => if of_ W (w_ln s c) then timers (w_ln s c) None None else w_ln s c))
| SsTick n : w_now s <= n -> sstep s (Server n (w_clk s) (w_ph s) (w_ln s))
(* ngx_time_update: not before each timer that has passed was handled *)
| SsClock W : alive (w_ph s W) = true -> (forall c wr e, a_acc (w_ln s c) = Some W -> ent_of (w_ln s c) wr = Some e -> w_clk s W < e_due e /\ (w_ph s W = Quit -> idle_kind (e_kind e) = false)) ->
    sstep s (Server (w_now s) (at_ W (w_now s) (w_clk s)) (w_ph s) (w_ln s))
(* a call that reads or writes sets its timer again *)
| SsAgain W c (wr : bool) e d : a_acc (w_ln s c) = Some W -> ent_of (w_ln s c) wr = Some e -> again_set (e_kind e) = true -> lo (e_kind e) <= d -> d <= hi (e_kind e) ->
    (drains (e_kind e) = true -> exists x, a_last (w_ln s c) = Some x /\ sec ph (w_clk s W) < x /\ d = rest ph (w_clk s W) x) ->
    let e' := Some (Ent (e_kind e) (w_clk s W) (put_due (w_clk s W) (Some e) (e_kind e) d)) in
    sstep s (Server (w_now s) (w_clk s) (w_ph s) (at_ c (if wr then timers (w_ln s c) (a_rd (w_ln s c)) e' else timers (w_ln s c) e' (a_wr (w_ln s c))) (w_ln s))).
Record sstart (s : server) : Prop := mkSstart { st_now : w_now s = 0; st_clk : forall W, w_clk s W = 0; st_ph : forall W, w_ph s W = Off; st_ln : forall c, w_ln s c = line0 }.
Definition shist : (nat -> server) -> nat -> Prop := Hist sstart sstep.

(** ** It hosts the role *)
Definition view (s : server) : svc role nat := Svc (O := role) (fun c => a_in (w_ln s c)) (fun c => a_or (w_ln s c)).
Lemma outer_or a a' : outer a a' -> a_or a' = a_or a /\ starts (a_in a) (a_in a') /\ a_acc a' = a_acc a /\ a_rd a' = a_rd a /\ a_wr a' = a_wr a /\ a_born a' = a_born a /\ a_last a' = a_last a /\ a_ok a' = a_ok a /\ a_why a' = a_why a.
Proof. intros O. destruct O; cbn; (split; [reflexivity|split; [first [eexists; reflexivity|apply starts_refl]|auto 10]]). Qed.
Theorem server_hosts : Hosted role nat view sstart sstep.
Proof.
  split; [intros s S c; cbn; rewrite (st_ln _ S); reflexivity|]. intros s s' S.
  assert (Q : (forall c, a_in (w_ln s' c) = a_in (w_ln s c)) -> (forall c, a_or (w_ln s' c) = a_or (w_ln s c)) -> svc_step role nat (view s) (view s')) by (intros A B; apply SvBring; intros c; cbn; [rewrite A; apply starts_refl|apply B]).
  destruct S as [c a' O|W c a' A O|W P|W c e1 e2 P A R1 R2|W P|W P N|W P|n L|W P N|W c wr e d A E G L H Dr e']; try (apply Q; intros d'; reflexivity).
  - destruct (outer_or _ _ O) as (Eo & Ei & _). apply SvBring; intros d; cbn; unfold at_; destruct (Nat.eqb_spec d c) as [->|]; auto using starts_refl.
  - destruct O as [x e1 e2 w R La Ob Cl Li R1 R2]. apply (SvMove _ _ _ _ c); cbn; rewrite ?at_at; cbn; auto.
    + exact (la_read _ _ La).
    + intros d. unfold at_. destruct (Nat.eqb_spec d c) as [->|]; reflexivity.
    + intros d. unfold at_. destruct (Nat.eqb_spec d c) as [->|]; auto.
  - apply Q; intros d; cbn; unfold at_; destruct (Nat.eqb_spec d c) as [->|]; reflexivity.
  - apply Q; intros d; cbn; destruct (of_ W (w_ln s d)); reflexivity.
  - apply Q; intros d'; cbn; unfold at_; destruct (Nat.eqb_spec d' c) as [->|]; destruct wr; reflexivity.
Qed.

(** ** One step of the role *)
Lemma shut_stuck x y : Rstep x y -> s_shut (f_st x) = false.
Proof.
  assert (Sd : forall s s', side cd s s' -> s_shut s = false) by (intros s s' S; destruct S; reflexivity).
  assert (An : forall h b u s s', answer h b u s s' -> s_shut s = false) by (intros h b u s s' A; destruct A; reflexivity).
  assert (Bo : forall s s', body_step cd s s' -> s_shut s = false).
  { intros s s' [[S|L|a b _ Sh _ _ _ _] _|S]; [|destruct L; reflexivity|exact Sh|exact (proj1 (chunk_still _ _ _ S))]. destruct (origin_base _ _ _ S) as [S1|(h & b & u & A)]; eauto. }
  intros S. destruct (role_cases _ _ _ _ _ _ S) as [O|H]; [|exact (hand_open _ _ _ H)]. clear S. apply whole_fstep in O. unfold pair_of in O. inversion O; subst; cbn [fst] in *; eauto.
  all: match goal with V : serves _ _ _ _ |- _ => exact (Bo _ _ (proj1 V)) end.
Qed.
Lemma role_deed x y : Rstep x y -> f_st y = f_st x \/ deed (f_st x) (f_st y).
Proof. intros S. destruct (fstep_cases _ _ _ _ _ _ S) as [E|C]; [auto|right; exact (deed_client _ _ _ C)]. Qed.
Lemma role_rested x y : Rstep x y -> Rested (f_st x) -> Rested (f_st y).
Proof. intros S R. destruct (fstep_cases _ _ _ _ _ _ S) as [->|C]; [exact R|exact (rested_client _ _ _ C R)]. Qed.

(** ** What holds in each state *)
Definition Counted (ok : bool) (n : st) : Prop := kepts n < cp_req ca /\ forall o, s_cur n = Some o -> (o_hand o = false -> o_keep o = false) /\ (o_sent o = true -> o_keep o = true -> ok = true) /\ (ok = true -> S (kepts n) < cp_req ca).
Definition Right (k : nat) (want : option tkind) (e : option ent) : Prop := match e with Some x => want = Some (e_kind x) /\ Sound k x | None => want = None end.
Definition has (p : phase) (a : line) (wr : bool) : option tkind := match a_acc a with None => None | Some _ => kind_in p (if wr then side_write (side_of a) else side_read (side_of a)) end.
(** [k], [p]: the clock and the phase of the worker that has it. *)
Record Fine (k : nat) (p : phase) (a : line) : Prop := mkFine {
  fn_run : or_run role (a_or a);
  fn_in : covers_down (side_of a) (a_in a);
  fn_out : a_out a <= wrote a;
  fn_told : match a_told a with None => True | Some Fin => no_more (side_of a) = true /\ a_out a = wrote a | Some Rst => a_rst a = true | Some Cut => a_cut a = true end;
  fn_rst : a_rst a = true -> s_shut (side_of a) = true /\ took a < len (a_in a);
  fn_new : a_acc a = None -> a_or a = role0 /\ a_born a = None /\ a_last a = None /\ a_why a = None;
  fn_ent : forall wr, Right k (has p a wr) (ent_of a wr);
  fn_born : a_acc a <> None -> exists b, a_born a = Some b /\ b <= k;
  fn_dn : Counted (a_ok a) (side_of a); fn_rest : Rested (side_of a);
  fn_last : match throws (side_of a) with None => a_last a = None | Some _ => a_acc a <> None -> exists x, a_last a = Some x /\ forall e, a_rd a = Some e -> drains (e_kind e) = true -> e_due e + ph < 1000 * (x + 1) + lazy_ms end;
  fn_why : s_shut (side_of a) = true <-> a_why a <> None }.
Definition clk_of (s : server) (a : line) : nat := match a_acc a with Some W => w_clk s W | None => 0 end.
Definition ph_of (s : server) (a : line) : phase := match a_acc a with Some W => w_ph s W | None => Off end.
Record Good (s : server) : Prop := mkGood { go_clk : forall W, w_clk s W <= w_now s; go_off : forall c W, a_acc (w_ln s c) = Some W -> w_ph s W <> Off; go_ln : forall c, Fine (clk_of s (w_ln s c)) (ph_of s (w_ln s c)) (w_ln s c) }.

Hypothesis One : 0 < cp_req ca.
Lemma counted0 ok : Counted ok s0. Proof. split; [exact One|discriminate]. Qed.
Lemma fine0 k p : Fine k p line0.
Proof.
  split; cbn; auto; try discriminate; try tauto.
  - exact (OrInit role role0 eq_refl).
  - split; [exists []; reflexivity|cbn; lia].
  - intros []; reflexivity.
  - exact (counted0 _).
  - split; [reflexivity|cbn; lia].
  - split; [discriminate|intros N; contradiction N; reflexivity].
Qed.
Lemma good_start s : sstart s -> Good s.
Proof. intros [N C P L]. split; [intros W; rewrite C; lia|intros c W; rewrite L; discriminate|intros c; rewrite L; apply fine0]. Qed.
Lemma right_later k k' w e : k <= k' -> Right k w e -> Right k' w e.
Proof. intros L. unfold Right. destruct e as [x|]; [|auto]. intros (A & B). split; [exact A|exact (sound_later _ _ _ L B)]. Qed.
Lemma right_reset k w w' e e' : Right k w e -> Reset k e w' e' -> Right k w' e'.
Proof.
  intros R S. pose proof (reset_sound _ _ _ _ S) as Q. unfold Right in *. destruct e as [x|]; apply Q; intros y Y; [injection Y as <-; apply R|discriminate Y].
Qed.
Lemma fine_later k k' p a : k <= k' -> Fine k p a -> Fine k' p a.
Proof.
  intros L [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12]. split; auto; [intros wr; exact (right_later _ _ _ _ L (F7 wr))|]. intros N. destruct (F8 N) as (b & B & Lb). exists b. split; [exact B|lia].
Qed.
(** The phase is only looked at for the timers. *)
Lemma fine_phase k p q a : alive p = alive q -> Fine k p a -> Fine k q a.
Proof. intros E [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12]. split; auto. intros wr. specialize (F7 wr). unfold has, kind_in in *. now rewrite <- E. Qed.
Lemma outer_fine k p a a' : outer a a' -> Fine k p a -> Fine k p a'.
Proof.
  intros O [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12]. destruct O as [x E N|z E Cz|n E L1 L2|E1 E2 E3|E1 E2 E3|E1 E2|E1|E1 E2]; split; unfold wrote, took, side_of in *; cbn [brings ends carried a_in a_end a_or a_out a_told a_rst a_cut a_acc a_rd a_wr a_born a_last a_ok a_why] in *; auto.
  - destruct F2 as ((z & E') & L'). split; [exists (z ++ octz x); unfold octz in *; rewrite map_app, E', app_assoc; reflexivity|rewrite length_app; lia].
  - intros R. destruct (F5 R) as (A & B). split; [exact A|rewrite length_app; lia].
  - destruct (a_told a) as [[]|]; auto.
  - destruct (a_told a) as [[]|]; auto.
Qed.
Lemma wire_grows x y : Rstep x y -> len (s_wire (f_st x)) <= len (s_wire (f_st y)).
Proof. intros S. destruct (on_wire _ _ (role_onward _ _ _ _ _ _ S)) as (z & ->). rewrite length_app. lia. Qed.
Lemma counted_then k a n' : (forall o o', s_cur (side_of a) = Some o -> s_cur n' = Some o' -> o_sent o = false \/ o_hand o = false -> o_sent o' = true -> o_keep o' = true -> ok_then k a n' = true) ->
  Counted (a_ok a) (side_of a) -> n' = side_of a \/ deed (side_of a) n' -> Counted (ok_then k a n') n'.
Proof.
  intros Sa (K & F) [->|De].
  - split; [exact K|]. intros o E. destruct (F o E) as (F1 & F2 & F3). unfold ok_then, ok_after. rewrite E. destruct (o_hand o) eqn:Ho; [auto|]. split; [auto|]. split; [|discriminate]. rewrite F1 by reflexivity. discriminate.
  - unfold ok_then, ok_after in *. destruct De as [E E' Q|o E E' Ha Kp _ Q|o o' E E' Ha Kp Q|o E Se Kp E' _ Q]; unfold Counted; rewrite Q; rewrite E, E' in Sa; rewrite ?E, ?E'.
    + split; [exact K|discriminate].
    + split; [exact K|]. intros x [= <-]. split; [auto|]. split; [congruence|discriminate].
    + destruct (F o E) as (F1 & F2 & F3). split; [exact K|]. intros x [= <-]. split; [|split].
      * intros H. destruct Kp as [Kp|[Kp|(_ & Kp)]]; [|exact Kp|congruence]. destruct (o_hand o) eqn:Ho; [rewrite Ha in H by reflexivity; discriminate H|]. rewrite <- Kp. auto.
      * intros S1 K1. specialize (Sa o o' eq_refl eq_refl). destruct (o_sent o) eqn:So; [|auto]. destruct (o_hand o) eqn:Ho; [|auto]. rewrite Ha by reflexivity. apply F2; [reflexivity|]. destruct Kp as [Kp|[Kp|(H0 & _)]]; congruence.
      * destruct (o_hand o'); [|discriminate]. destruct (o_hand o); [exact F3|]. unfold young, reqs. rewrite E, andb_true_iff, Nat.ltb_lt. intros (L & _). lia.
    + destruct (F o E) as (_ & F2 & F3). split; [exact (F3 (F2 Se Kp))|discriminate].
Qed.
(** A timer for what is thrown away: not later than the time that is left. *)
Lemma wait_bound k x e y : (forall z, e = Some z -> e_due z + 0 <= e_due z) -> sec ph k < x -> e_due y = put_due k e (e_kind y) (rest ph k x) -> e_due y + ph < 1000 * (x + 1) + lazy_ms.
Proof.
  intros _ L D. rewrite D. pose proof (sec_up ph k) as U. unfold rest. change (hi KLinger) with (5 * 1000). destruct (put_in k e (e_kind y) (Nat.min (5 * 1000) ((x - sec ph k) * 1000))) as [->|(z & _ & -> & _ & Z & _)]; unfold lazy_ms in *; lia.
Qed.
Lemma drain_flavour k p a e : Right k (has p a false) (a_rd a) -> a_rd a = Some e -> drains (e_kind e) = true -> throws (side_of a) = Some (tkind_eqb (e_kind e) KLinger).
Proof.
  unfold Right, has, kind_in. intros R E D. rewrite E in R. destruct R as (H & _). destruct (a_acc a); [|discriminate H]. destruct (alive p); [|discriminate H]. exact (drains_throw _ _ H D).
Qed.
Lemma works_fine k p First a a' : p <> Off -> a_acc a <> None -> works k p First a a' -> Fine k p a -> Fine k p a'.
Proof.
  intros Np Ac [x e1 e2 w St La Ob Cl Li R1 R2] F. pose proof F as [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12]. pose proof (shut_stuck _ _ St) as Sh. fold (side_of a) in Sh. pose proof (wire_grows _ _ St) as Wg.
  assert (F7' : forall wr, Right k (has p (worked k a x e1 e2 w) wr) (ent_of (worked k a x e1 e2 w) wr)).
  { intros wr. pose proof (F7 wr) as G. unfold has in *. cbn [worked a_acc]. destruct (a_acc a); [|contradiction Ac; reflexivity]. destruct wr; cbn [worked ent_of a_rd a_wr] in *; [exact (right_reset _ _ _ _ _ G R2)|exact (right_reset _ _ _ _ _ G R1)]. }
  split; try exact F7'; unfold wrote, took, side_of in *; cbn [worked a_in a_end a_or a_out a_told a_rst a_cut a_acc a_rd a_wr a_born a_last a_ok a_why] in *; auto.
  - exact (OrNext _ _ _ F1 St).
  - exact (la_read _ _ La).
  - lia.
  - destruct (a_told a) as [[]|]; auto. destruct F4 as (G1 & G2). destruct (la_write _ _ La) as [E|(E & _)]; unfold side_of in *; [|congruence]. split; [|rewrite E; exact G2].
    unfold no_more in *. rewrite Sh in G1. cbn in G1. destruct (fstep_cases _ _ _ _ _ _ St) as [->|C]; [rewrite Sh; exact G1|exact (ling_stays _ _ _ C G1)].
  - intros R. destruct (F5 R). congruence.
  - intros N. contradiction.
  - apply counted_then; [exact (li_says _ _ _ _ Li)|exact F9|]. destruct (role_deed _ _ St) as [E|D]; auto.
  - exact (role_rested _ _ St F10).
  - destruct (throws (f_st x)) as [b|] eqn:Eb; [|unfold last_then, last_after; now rewrite Eb]. intros _. assert (Ex : exists y, last_then k a (f_st x) = Some y).
    { unfold last_then, last_after, side_of. rewrite Eb. destruct (throws (f_st (a_or a))) as [b'|]; [|eauto]. destruct (Bool.eqb b b'); [|eauto]. destruct (F11 Ac) as (y & E & _). eauto. }
    destruct Ex as (y & Ey). exists y. split; [exact Ey|]. intros e Ee De. destruct (li_wait _ _ _ _ Li y e Ey Ee De) as [Same|(Lt & Du)].
    + pose proof (drain_flavour _ _ _ e (F7' false) Ee De) as A. change (throws (f_st x) = Some (tkind_eqb (e_kind e) KLinger)) in A. pose proof (drain_flavour _ _ _ e (F7 false) (eq_trans Same Ee) De) as B. unfold last_then, last_after in Ey. rewrite A, B, eqb_reflx in Ey. unfold side_of in B. rewrite B in F11.
      destruct (F11 Ac) as (y' & Ey' & Fe). assert (y' = y) as -> by congruence. exact (Fe e (eq_trans Same Ee) De).
    + exact (wait_bound _ _ _ _ (fun z _ => ltac:(lia)) Lt Du).
  - unfold side_of in Cl. destruct Cl as [E|Q Q' _|wr e Q Q' _ _|Q Q' _|Q Q']; unfold side_of in *; [rewrite E, Sh; rewrite Sh in F12; exact F12|..]; rewrite Q'; split; auto; discriminate.
Qed.

(** What one step does to one connection. *)
Inductive moved (s s' : server) (c : nat) : Prop :=
| MvNot : w_ln s' c = w_ln s c -> moved s s' c
| MvOuter : outer (w_ln s c) (w_ln s' c) -> moved s s' c
| MvWork W : a_acc (w_ln s c) = Some W -> works (w_clk s W) (w_ph s W) (fun _ => First_due s W) (w_ln s c) (w_ln s' c) -> w_clk s' = w_clk s -> w_ph s' = w_ph s -> moved s s' c
| MvTaken W e1 e2 : w_ph s W = Run -> a_acc (w_ln s c) = None -> w_ln s' c = taken (w_clk s W) W (w_ln s c) e1 e2 -> Reset (w_clk s W) None (side_read (side_of (w_ln s c))) e1 -> Reset (w_clk s W) None (side_write (side_of (w_ln s c))) e2 -> w_clk s' = w_clk s -> moved s s' c
| MvNone W : a_acc (w_ln s c) = Some W -> w_ph s' W = Dead -> w_ln s' c = timers (w_ln s c) None None -> moved s s' c
| MvAgain W (wr : bool) e x : a_acc (w_ln s c) = Some W -> ent_of (w_ln s c) wr = Some e -> again_set (e_kind e) = true -> w_ln s' c = (if wr then timers (w_ln s c) (a_rd (w_ln s c)) (Some x) else timers (w_ln s c) (Some x) (a_wr (w_ln s c))) ->
    e_kind x = e_kind e -> w_clk s' = w_clk s -> moved s s' c.
Lemma step_line s s' c : sstep s s' -> moved s s' c.
Proof.
  intros S. destruct S as [d a' O|W d a' A O|W P|W d e1 e2 P A R1 R2|W P|W P N|W P|n L|W P N|W d wr e x A E G L H Dr e']; try (apply MvNot; reflexivity).
  1,2,3: destruct (Nat.eq_dec c d) as [->|Ne]; [|apply MvNot; exact (at_off _ _ _ _ Ne)].
  5: destruct (Nat.eq_dec c d) as [->|Ne]; [|apply MvNot; exact (at_off _ _ _ _ Ne)].
  - apply MvOuter. cbn [w_ln]. rewrite at_at. exact O.
  - apply (MvWork _ _ _ W); auto. cbn [w_ln]. rewrite at_at. exact O.
  - apply (MvTaken _ _ _ W e1 e2); auto. cbn [w_ln]. now rewrite at_at.
  - destruct (of_ W (w_ln s c)) eqn:Q; [|apply MvNot; cbn; now rewrite Q]. apply (MvNone _ _ _ W); [|cbn; apply at_at|cbn; now rewrite Q]. unfold of_ in Q. destruct (a_acc (w_ln s c)) as [V|]; [|discriminate Q]. apply Nat.eqb_eq in Q. congruence.
  - eapply (MvAgain _ _ _ W wr e); try eassumption; [cbn [w_ln]; rewrite at_at; reflexivity|reflexivity|reflexivity].
Qed.
Lemma acc_stays s s' c W : sstep s s' -> a_acc (w_ln s c) = Some W -> a_acc (w_ln s' c) = Some W.
Proof.
  intros S A. destruct (step_line _ _ c S) as [->|O|V _ Wk _ _|V e1 e2 _ N _ _ _ _|V _ _ ->|V wr e x _ _ _ -> _ _]; try exact A; [destruct (outer_or _ _ O) as (_ & _ & -> & _); exact A|destruct Wk; exact A|congruence|destruct wr; exact A].
Qed.
Lemma clk_grows s s' W : Good s -> sstep s s' -> w_clk s W <= w_clk s' W.
Proof. intros G S. pose proof (go_clk _ G W). destruct S; cbn; auto; unfold at_; destruct (Nat.eqb_spec W W0) as [->|]; auto. Qed.
Lemma alive_on p : alive p = true -> p <> Off. Proof. intros A ->. discriminate A. Qed.
Theorem good_step s s' : sstep s s' -> Good s -> Good s'.
Proof.
  intros S G. pose proof G as [G1 G2 G3]. split.
  - intros V. destruct S; cbn; auto; try (unfold at_; destruct (Nat.eqb_spec V W) as [->|]; auto). specialize (G1 V). lia.
  - intros c V A. assert (Sp : w_ph s' V = Off -> w_ph s V = Off) by (destruct S; cbn; auto; unfold at_; destruct (Nat.eqb_spec V W) as [->|]; auto; discriminate). intros P. specialize (Sp P).
    destruct (step_line _ _ c S) as [E|O|U Au Wk _ _|U e1 e2 Pu N E _ _ _|U _ _ E|U wr e x _ _ _ E _ _].
    + rewrite E in A. exact (G2 _ _ A Sp).
    + destruct (outer_or _ _ O) as (_ & _ & E & _). rewrite E in A. exact (G2 _ _ A Sp).
    + assert (a_acc (w_ln s c) = Some V) by (destruct Wk; exact A). exact (G2 _ _ H Sp).
    + rewrite E in A. injection A as <-. congruence.
    + rewrite E in A. exact (G2 _ _ A Sp).
    + rewrite E in A. destruct wr; exact (G2 _ _ A Sp).
  - intros c. specialize (G3 c). destruct S as [d a' O|W d a' A O|W P|W d e1 e2 P A R1 R2|W P|W P N|W P|n L|W P N|W d wr e x A E Ag L H Dr e']; unfold clk_of, ph_of in *; cbn [w_ln w_clk w_ph w_now] in *; try exact G3.
    + unfold at_. destruct (Nat.eqb_spec c d) as [->|]; [|exact G3]. pose proof (outer_or _ _ O) as (_ & _ & -> & _). exact (outer_fine _ _ _ _ O G3).
    + unfold at_. destruct (Nat.eqb_spec c d) as [->|]; [|exact G3]. rewrite A in G3. assert (A' : a_acc a' = Some W) by (destruct O; exact A). rewrite A'. refine (works_fine _ _ _ _ _ (G2 _ _ A) _ O G3). congruence.
    + destruct (a_acc (w_ln s c)) as [V|] eqn:A; [|exact G3]. unfold at_. destruct (Nat.eqb_spec V W) as [->|]; [destruct (G2 _ _ A P)|exact G3].
    + unfold at_. destruct (Nat.eqb_spec c d) as [->|]; [|exact G3]. cbn [taken a_acc]. rewrite A in G3. rewrite P. destruct G3 as [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12]. destruct (F6 A) as (X1 & X2 & X3 & X4).
      split; unfold wrote, took, side_of in *; cbn [taken a_in a_end a_or a_out a_told a_rst a_cut a_acc a_rd a_wr a_born a_last a_ok a_why] in *; auto.
      * discriminate.
      * intros wr. unfold has. cbn [taken a_acc kind_in alive]. destruct wr; cbn [ent_of taken a_rd a_wr]; [exact (right_reset _ None _ None _ eq_refl R2)|exact (right_reset _ None _ None _ eq_refl R1)].
      * eauto.
      * rewrite X1. exact X3.
    + destruct (a_acc (w_ln s c)) as [V|] eqn:A; [|exact G3]. unfold at_. destruct (Nat.eqb_spec V W) as [->|]; [|exact G3]. refine (fine_phase _ _ _ _ _ G3). now rewrite P.
    + destruct (a_acc (w_ln s c)) as [V|] eqn:A; [|exact G3]. unfold at_. destruct (Nat.eqb_spec V W) as [->|]; [|exact G3]. destruct G3 as [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12]. split; auto.
      intros wr. rewrite (N c wr A). unfold has. rewrite A. reflexivity.
    + unfold of_. destruct (a_acc (w_ln s c)) as [V|] eqn:A; [|rewrite A; exact G3]. destruct (Nat.eqb_spec V W) as [->|Ne]; [|rewrite A; rewrite at_off by exact Ne; exact G3].
      cbn [timers a_acc]. rewrite A, at_at. destruct G3 as [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12]. split; unfold wrote, took, side_of in *; cbn [timers a_in a_end a_or a_out a_told a_rst a_cut a_acc a_rd a_wr a_born a_last a_ok a_why] in *; auto.
      * intros wr. unfold has. cbn [timers a_acc]. rewrite A. destruct wr; reflexivity.
      * destruct (throws _); [|exact F11]. intros N. destruct (F11 N) as (x & X & _). exists x. split; [exact X|discriminate].
    + destruct (a_acc (w_ln s c)) as [V|] eqn:A; [|exact G3]. unfold at_. destruct (Nat.eqb_spec V W) as [->|]; [|exact G3]. exact (fine_later _ _ _ _ (G1 W) G3).
    + unfold at_. destruct (Nat.eqb_spec c d) as [->|]; [|exact G3]. rewrite A in G3. assert (A' : a_acc (if wr then timers (w_ln s d) (a_rd (w_ln s d)) e' else timers (w_ln s d) e' (a_wr (w_ln s d))) = Some W) by (destruct wr; exact A). rewrite A'. clear A'.
      destruct G3 as [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12].
      assert (Se : Right (w_clk s W) (has (w_ph s W) (w_ln s d) wr) e').
      { pose proof (F7 wr) as R. rewrite E in R. destruct R as (Hk & Sd). split; [exact Hk|]. unfold Sound. cbn [e_set e_kind e_due]. destruct (put_in (w_clk s W) (Some e) (e_kind e) x) as [->|(z & _ & -> & Z1 & Z2 & _)]; repeat split; try lia; rewrite Ag; discriminate. }
      destruct wr; split; unfold wrote, took, side_of in *; cbn [timers a_in a_end a_or a_out a_told a_rst a_cut a_acc a_rd a_wr a_born a_last a_ok a_why] in *; auto.
      * intros []; [exact Se|exact (F7 false)].
      * intros []; [exact (F7 true)|exact Se].
      * destruct (throws _); [|exact F11]. intros N. destruct (F11 N) as (y & Y & B). exists y. split; [exact Y|]. intros z [= <-] D. cbn [e_kind e_due] in *. destruct (Dr D) as (y' & Y' & Ly & ->). assert (y' = y) as -> by congruence.
        refine (wait_bound _ _ (Some e) (Ent (e_kind e) (w_clk s W) _) (fun z _ => _) Ly eq_refl). lia.
Qed.
Theorem good_all h M n : shist h M -> n <= M -> Good (h n).
Proof. intros H L. exact (hist_all _ _ Good h M good_start (fun a b J S => good_step a b S J) H n L). Qed.
End SERVER.
