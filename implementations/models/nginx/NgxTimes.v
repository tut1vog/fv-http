(** * DELTA-D3-B (file NgxTimes): the timers of nginx on a connection

    These definitions were made for two nginx, one behind the other
    (DELTA-D2-C2-B, implementations/pair/LifeWorld.v), and need neither: they look at the state
    of one connection of one nginx ([NgxSide.st]), at the clock of its worker,
    and at the timer that is set.  So they are here, for each system that has
    an nginx in it, whatever is on the other side.

    New is that keepalive_timeout is a parameter ([times]): the configuration
    that comes with nginx 1.31.10 has 65 s ([keep65]), and without the
    directive it is 75 s ([keep75]).  No value is taken unless a file says so:
    neither is an instance here.  The other times are the defaults.

    - [side_read], [side_write]: which timer is set in a state;
    - [Reset]: what becomes of a timer after a step; [put_due] its deadline;
    - [Sound]: the bounds of a deadline, [reset_sound] that they stay.

    Read by hand from nginx 1.31.10 (docs/delta-d2-c2-b.md has the lines).
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMNginx Require NgxSide.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module D := DMNginx.NgxSide.

(** ** The phases of a worker *)
Inductive phase := Off | Run | Quit | Dead.
Definition alive (p : phase) : bool := match p with Run | Quit => true | _ => false end.

(** ** The timers of nginx *)
(** [KReply]: the head of a response is awaited; [KMore]: more of its body;
    [KIdle]: a connection to the origin that no request uses. *)
Inductive tkind := KHead | KKeep | KBody | KDrain | KLinger | KOut | KConnect | KSend | KReply | KMore | KIdle.
Definition tkind_eqb (a b : tkind) : bool := match a, b with
  | KHead, KHead | KKeep, KKeep | KBody, KBody | KDrain, KDrain | KLinger, KLinger | KOut, KOut | KConnect, KConnect | KSend, KSend | KReply, KReply | KMore, KMore | KIdle, KIdle => true | _, _ => false end.
Lemma tkind_is a b : tkind_eqb a b = true <-> a = b. Proof. destruct a, b; cbn; split; congruence. Qed.
Lemma tkind_dec (a b : tkind) : {a = b} + {a <> b}. Proof. decide equality. Defined.

(** *** How long *)
(** keepalive_timeout, in milliseconds: how long a connection of a client may
    wait for its next request.  A time of zero is another thing: it turns
    keepalive off; so at least one second. *)
Class times := Times { keep_ms : nat; keep_least : 1000 <= keep_ms }.
Section TIMES.
Context {Tm : times}.
(** The others are the defaults, in milliseconds.  While a client is drained
    the source takes what is left of 30 s, at most 5 s, and at least 1 s. *)
Definition lo (k : tkind) : nat := match k with KKeep => keep_ms | KDrain | KLinger => 1000 | _ => 60 * 1000 end.
Definition hi (k : tkind) : nat := match k with KKeep => keep_ms | KDrain | KLinger => 5 * 1000 | _ => 60 * 1000 end.
(** Set again while it is set: by each call that reads or writes.  The others
    are set once: a client that sends its head octet by octet, or an origin
    that does, gains no time. *)
Definition again_set (k : tkind) : bool := match k with KBody | KDrain | KLinger | KOut | KSend | KMore => true | _ => false end.

(** A timer: what for, when it was last set, and its deadline, both by the
    clock of the worker. *)
Record ent := Ent { e_kind : tkind; e_set : nat; e_due : nat }.

(** *** Which timer is set, read from the state of the program *)
Definition side_read (n : D.st) : option tkind := if D.s_shut n then None else if D.k_ling (D.s_ctl n) then Some KLinger else if D.k_read (D.s_ctl n) then Some KBody
  else if D.k_disc (D.s_ctl n) && negb (D.k_resp (D.s_ctl n)) then Some KDrain
  else match D.s_cur n with Some o => if D.o_hand o || D.o_sent o then None else Some KHead | None => match D.s_next n with Some _ => Some KKeep | None => Some KHead end end.
Definition side_write (n : D.st) : option tkind := if D.s_shut n then None else match D.s_out n with [] => None | _ => Some KOut end.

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
Definition idle_kind (k : tkind) : bool := match k with KKeep | KIdle => true | _ => false end.

(** It is within its bounds. *)
Definition Sound (c : nat) (e : ent) : Prop := e_set e <= c /\ e_set e + lo (e_kind e) <= e_due e + lazy_ms /\ e_due e <= e_set e + hi (e_kind e) + lazy_ms /\ (again_set (e_kind e) = false -> e_due e = e_set e + lo (e_kind e)).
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

Lemma ent_dec (a b : option ent) : {a = b} + {a <> b}. Proof. decide equality. decide equality; first [apply Nat.eq_dec|apply tkind_dec]. Defined.
Lemma lo_least k : 1000 <= lo k. Proof. destruct k; cbn [lo]; first [exact keep_least|apply Nat.leb_le; vm_compute; reflexivity]. Qed.

(** ** A way to set the timers after a step *)
Definition set_to (clk : nat) (e : option ent) (k : option tkind) : option ent := match k with
  | None => None | Some k => match e with Some x => if tkind_eqb (e_kind x) k then Some x else Some (Ent k clk (put_due clk e k (hi k))) | None => Some (Ent k clk (put_due clk e k (hi k))) end end.
Lemma lo_hi k : lo k <= hi k. Proof. destruct k; cbn [lo hi]; first [apply le_n|apply Nat.leb_le; vm_compute; reflexivity]. Qed.
Lemma set_to_reset clk e k : Reset clk e k (set_to clk e k).
Proof.
  unfold set_to. destruct k as [k|]; [|constructor]. destruct e as [x|]; [destruct (tkind_eqb (e_kind x) k) eqn:E|].
  - apply tkind_is in E as <-. now constructor.
  - constructor; [|apply lo_hi|lia]. intros y [= <-] Q. apply tkind_is in Q. congruence.
  - constructor; [discriminate|apply lo_hi|lia].
Qed.
End TIMES.

(** ** The two values *)
(** ngx_http_core_module: the default of the directive; conf/nginx.conf: what
    the configuration says that comes with the program. *)
Definition keep75 : times := Times (75 * 1000) ltac:(apply Nat.leb_le; vm_compute; reflexivity).
Definition keep65 : times := Times (65 * 1000) ltac:(apply Nat.leb_le; vm_compute; reflexivity).
