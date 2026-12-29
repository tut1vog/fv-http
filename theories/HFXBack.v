(** * HF-X-IX, HFX81 to HFX83 (file HFXBack): an intermediary, whatever is
      spoken on either side

    [HFXProxy.PRun] takes the downstream side of an intermediary through
    [front], and has HTTP/1.1 upstream.  Here the upstream side is taken
    through an interface as well, [back]: a kind of connection on which the
    intermediary is the client, by

    - its states and steps ([b_new], [b_step]);
    - the request that an event begins ([b_asks]), given what has happened
      on the connection before, and the place where it begins ([b_at]): an
      octet of the connection on HTTP/1.1, a stream on the others;
    - the responses that the connection shows the intermediary at a moment
      ([b_shows]), each with the place where it begins ([b_from]) and as
      much of it as the intermediary has read.  It need not be all there.

    [BRun] is the execution of [HFXProxy.PRun] over such connections: the
    same acts, with the same records.  As there, no act asks that the choice
    is the right one: not that a response in hand was made for the request
    that it is given to, nor that it is given on the right stream, nor that
    it has ended.  And no act on one side asks anything of the state of the
    other, so that a stream or a connection can be ended, reset or lost on
    either side with the other going on or not.

    - [erase_b], [lift_b]: the events of the connections alone are an
      execution of the connections, and every one of those, in any
      interleaving, has its history;
    - [down_part], [up_part]: each connection's part is an execution of that
      connection;
    - [sends_asked]: the requests begun on a connection are those with a
      record, in the same order; [send_once]: on a connection where no two
      requests begin at one place ([Once]) a place has one record, and so
      one source ([one_source], [made_of_one]);
    - [gives_put]: no response is generated downstream without its record;
    - [hold_before], [pick_before], [send_before], [give_before],
      [send_after_hold], [give_after_pick_b]: what a record names had
      happened before;
    - [records_stay]: later events only add to the records;
    - [down_alone], [up_goes], [up_alone]: from any state of an execution
      each side can go on by itself, with the other left as it is; a request
      that is begun needs its source and nothing else. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFXProxy.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The upstream side *)
Record back := mkBack {
  b_st : Type; b_ev : Type; b_ask : Type; b_rs : Type; b_loc : Type;
  b_new : b_st;
  b_step : b_st -> b_ev -> b_st -> Prop;
  b_asks : list b_ev -> b_ev -> option b_ask;       (* after these events, this one begins a request *)
  b_at : b_ask -> b_loc;
  b_shows : list b_ev -> b_st -> b_rs -> Prop;      (* after these events, in this state *)
  b_from : b_rs -> b_loc }.

(** An execution of one such connection, and the requests begun in it. *)
Inductive BConn (B : back) : list (b_ev B) -> b_st B -> Prop :=
| BC_here : BConn B [] (b_new B)
| BC_step l s e s' : BConn B l s -> b_step B s e s' -> BConn B (l ++ [e]) s'.
Definition opt {A : Type} (x : option A) : list A := match x with Some a => [a] | None => [] end.
Fixpoint asks_from (B : back) (past l : list (b_ev B)) : list (b_ask B) :=
  match l with [] => [] | e :: r => opt (b_asks B past e) ++ asks_from B (past ++ [e]) r end.
Definition asks_of (B : back) := asks_from B [].
Lemma asks_from_app B l l' : forall past, asks_from B past (l ++ l') = asks_from B past l ++ asks_from B (past ++ l) l'.
Proof. induction l as [|e l IH]; intros past; cbn [app asks_from]; [rewrite app_nil_r; reflexivity|]. rewrite IH, <- !app_assoc. reflexivity. Qed.
Lemma asks_snoc B l e : asks_of B (l ++ [e]) = asks_of B l ++ opt (b_asks B l e).
Proof. unfold asks_of. rewrite asks_from_app. cbn [asks_from app]. rewrite app_nil_r. reflexivity. Qed.
(** No two requests of a connection begin at one place. *)
Definition Once (B : back) : Prop := forall l s, BConn B l s -> NoDup (map (b_at B) (asks_of B l)).

(** ** What the intermediary makes of what
    A response in hand: the connection, and what was seen on it. *)
Record taken (B : back) := Taken { tk_conn : nat; tk_rs : b_rs B }.
Arguments Taken {B}. Arguments tk_conn {B}. Arguments tk_rs {B}.
Record plan (F : front) (B : back) := mkPlan {
  pl_send : f_rq F -> b_ask B -> Prop;      (* the request it sends for one received *)
  pl_ask : b_ask B -> Prop;                 (* a request of its own *)
  pl_pass : taken B -> f_rs F -> Prop;      (* the response it gives for one in hand *)
  pl_instead : taken B -> f_rs F -> Prop;   (* what it puts in the place of one in hand *)
  pl_own : f_rs F -> Prop }.                (* a response of its own *)
Arguments pl_send {F B}. Arguments pl_ask {F B}. Arguments pl_pass {F B}. Arguments pl_instead {F B}. Arguments pl_own {F B}.

Section Relay.
Variables (F : front) (B : back).

(** ** Events *)
Inductive bev :=
| BDown (e : f_ev F)                                             (* downstream, no response generated *)
| BGive (e : f_ev F) (srcs : list source)                        (* downstream, responses generated: what each is made of *)
| BOpen                                                          (* one more connection upstream *)
| BUp (c : nat) (e : b_ev B)                                     (* on connection [c], no request begun *)
| BSend (c : nat) (e : b_ev B) (a : b_ask B) (src : option nat)  (* on connection [c], request [a] begun: made of the one in hand named *)
| BHold (i : nat) (v : f_rq F)                                   (* request [i] taken in hand *)
| BPick (h : taken B).                                           (* a response taken in hand *)

Definition bev_down (e : bev) : list (f_ev F) := match e with BDown e | BGive e _ => [e] | _ => [] end.
Definition bev_up (c : nat) (e : bev) : list (b_ev B) := match e with BUp c' e | BSend c' e _ _ => if c' =? c then [e] else [] | _ => [] end.
Definition downs_b := flat_map bev_down.
Definition ups_b c := flat_map (bev_up c).

(** *** The records *)
Record sent := mkSent { sn_conn : nat; sn_ask : b_ask B; sn_src : option nat }.
Definition holds_b := flat_map (fun e => match e with BHold i v => [(i, v)] | _ => [] end).
Definition picks_b := flat_map (fun e => match e with BPick h => [h] | _ => [] end).
Definition sends_b := flat_map (fun e => match e with BSend c _ a src => [mkSent c a src] | _ => [] end).
Definition gives_b := flat_map (fun e => match e with BGive e srcs => combine (f_puts F e) srcs | _ => [] end).

(** ** The execution *)
Variable G : plan F B.
Record bst := mkBst { r_dn : f_st F; r_up : list (b_st B) }.

(** What is taken in hand is something that the connection shows. *)
Definition TakeOk (t : list bev) (ups : list (b_st B)) (h : taken B) : Prop :=
  exists b, nth_error ups (tk_conn h) = Some b /\ b_shows B (ups_b (tk_conn h) t) b (tk_rs h).
Definition SentFor (t : list bev) (src : option nat) (a : b_ask B) : Prop :=
  match src with None => pl_ask G a | Some k => exists i v, nth_error (holds_b t) k = Some (i, v) /\ pl_send G v a end.
Definition GivenFrom (t : list bev) (x : f_rs F) (src : source) : Prop :=
  match src with
  | Own => pl_own G x
  | OfHand k => exists h, nth_error (picks_b t) k = Some h /\ pl_pass G h x
  | InPlace k => exists h, nth_error (picks_b t) k = Some h /\ pl_instead G h x
  end.

Inductive BStep (t : list bev) : bst -> bev -> bst -> Prop :=
| BS_down d ups e d' : f_step F d e d' -> f_puts F e = [] -> BStep t (mkBst d ups) (BDown e) (mkBst d' ups)
| BS_give d ups e d' srcs : f_step F d e d' -> f_puts F e <> [] -> Forall2 (GivenFrom t) (f_puts F e) srcs -> BStep t (mkBst d ups) (BGive e srcs) (mkBst d' ups)
| BS_open d ups : BStep t (mkBst d ups) BOpen (mkBst d (ups ++ [b_new B]))
| BS_up d l b e b' m : b_step B b e b' -> b_asks B (ups_b (length l) t) e = None -> BStep t (mkBst d (l ++ b :: m)) (BUp (length l) e) (mkBst d (l ++ b' :: m))
| BS_send d l b e b' m a src : b_step B b e b' -> b_asks B (ups_b (length l) t) e = Some a -> SentFor t src a -> BStep t (mkBst d (l ++ b :: m)) (BSend (length l) e a src) (mkBst d (l ++ b' :: m))
| BS_hold d ups i v : f_shows F d i v -> BStep t (mkBst d ups) (BHold i v) (mkBst d ups)
| BS_pick d ups h : TakeOk t ups h -> BStep t (mkBst d ups) (BPick h) (mkBst d ups).

Inductive BRun (d0 : f_st F) : list bev -> bst -> Prop :=
| BR_here : BRun d0 [] (mkBst d0 [])
| BR_step t s e s' : BRun d0 t s -> BStep t s e s' -> BRun d0 (t ++ [e]) s'.

(** ** The connections alone *)
Inductive bcev := BCDown (e : f_ev F) | BCOpen | BCUp (c : nat) (e : b_ev B).
Definition bev_conn (e : bev) : list bcev :=
  match e with BDown e | BGive e _ => [BCDown e] | BOpen => [BCOpen] | BUp c e | BSend c e _ _ => [BCUp c e] | _ => [] end.
Definition conns_b := flat_map bev_conn.
Inductive BCStep : bst -> bcev -> bst -> Prop :=
| BCS_down d ups e d' : f_step F d e d' -> BCStep (mkBst d ups) (BCDown e) (mkBst d' ups)
| BCS_open d ups : BCStep (mkBst d ups) BCOpen (mkBst d (ups ++ [b_new B]))
| BCS_up d l b e b' m : b_step B b e b' -> BCStep (mkBst d (l ++ b :: m)) (BCUp (length l) e) (mkBst d (l ++ b' :: m)).
Inductive BCRun (d0 : f_st F) : list bcev -> bst -> Prop :=
| BCR_here : BCRun d0 [] (mkBst d0 [])
| BCR_step l s e s' : BCRun d0 l s -> BCStep s e s' -> BCRun d0 (l ++ [e]) s'.

Theorem erase_b d0 t s : BRun d0 t s -> BCRun d0 (conns_b t) s.
Proof.
  induction 1 as [|t s e s' _ IH S]; [constructor|]. unfold conns_b in *. rewrite flat_one.
  destruct S; cbn [bev_conn]; rewrite ?app_nil_r; try exact IH; (eapply BCR_step; [exact IH|]; constructor; assumption).
Qed.
Theorem down_part d0 t s : BRun d0 t s -> FRun F d0 (downs_b t) (r_dn s).
Proof.
  induction 1 as [|t s e s' _ IH S]; [constructor|]. unfold downs_b in *. rewrite flat_one.
  destruct S; cbn [bev_down r_dn] in *; rewrite ?app_nil_r; try exact IH; (eapply FR_step; eassumption).
Qed.
Theorem up_part d0 t s : BRun d0 t s ->
  (forall c b, nth_error (r_up s) c = Some b -> BConn B (ups_b c t) b) /\ (forall c, length (r_up s) <= c -> ups_b c t = []).
Proof.
  induction 1 as [|t s e s' R [IH IN] S]; [split; [intros [|c] b N; discriminate N|reflexivity]|]. unfold ups_b in *.
  assert (Mid : forall d l b0 e0 b1 m, s = mkBst d (l ++ b0 :: m) -> s' = mkBst d (l ++ b1 :: m) -> (forall c, bev_up c e = if length l =? c then [e0] else []) -> b_step B b0 e0 b1 ->
    (forall c b, nth_error (r_up s') c = Some b -> BConn B (flat_map (bev_up c) (t ++ [e])) b) /\ (forall c, length (r_up s') <= c -> flat_map (bev_up c) (t ++ [e]) = [])).
  { intros d l b0 e0 b1 m -> -> E X. cbn [r_up] in *. split; intros c.
    - intros b N. rewrite flat_one, E. destruct (Nat.eqb_spec (length l) c) as [<-|D].
      + rewrite nth_self in N. injection N as <-. exact (BC_step _ _ _ _ _ (IH _ _ (nth_self _ _ _)) X).
      + rewrite app_nil_r. apply IH. rewrite (nth_other l m b0 b1) by congruence. exact N.
    - intros L. rewrite length_app in *. cbn [length] in *. rewrite flat_one, E, IN by lia. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. reflexivity. }
  destruct S; try (eapply Mid; try reflexivity; eassumption); cbn [r_up] in *; split; intros c; rewrite ?flat_one; cbn [bev_up]; rewrite ?app_nil_r; auto.
  - intros b N. destruct (Nat.lt_ge_cases c (length ups)) as [L|L]; [rewrite nth_error_app1 in N by exact L; auto|].
    rewrite nth_error_app2 in N by exact L. rewrite IN by exact L. destruct (c - length ups) as [|[|?]]; try discriminate N. injection N as <-. constructor.
  - rewrite length_app. intros L. apply IN. lia.
Qed.
Corollary up_part_all d0 t s c : BRun d0 t s -> exists b, BConn B (ups_b c t) b.
Proof.
  intros R. destruct (up_part _ _ _ R) as [U N]. destruct (nth_error (r_up s) c) as [b|] eqn:E; [exists b; exact (U _ _ E)|].
  apply nth_error_None in E. rewrite (N _ E). eexists. constructor.
Qed.

(** ** No message without its record *)
Definition on_conn (c : nat) (t : list bev) : list sent := filter (fun x => sn_conn x =? c) (sends_b t).
Theorem sends_asked d0 t s c : BRun d0 t s -> map sn_ask (on_conn c t) = asks_of B (ups_b c t).
Proof.
  induction 1 as [|t s e s' _ IH S]; [reflexivity|]. unfold on_conn, sends_b, ups_b in *. rewrite !flat_one, filter_app, map_app, IH.
  destruct S as [| | |d l b e b' m _ A|d l b e b' m a src _ A _| |]; cbn [bev_up map filter sn_conn]; rewrite ?app_nil_r; try reflexivity.
  - destruct (Nat.eqb_spec (length l) c) as [<-|]; [|rewrite app_nil_r; reflexivity]. rewrite asks_snoc. unfold ups_b in A. rewrite A. cbn. rewrite app_nil_r. reflexivity.
  - destruct (Nat.eqb_spec (length l) c) as [<-|]; [|cbn; rewrite !app_nil_r; reflexivity]. rewrite asks_snoc. unfold ups_b in A. rewrite A. reflexivity.
Qed.
Corollary asked_sent d0 t s c n a : BRun d0 t s -> nth_error (asks_of B (ups_b c t)) n = Some a -> exists x, nth_error (on_conn c t) n = Some x /\ In x (sends_b t) /\ sn_conn x = c /\ sn_ask x = a.
Proof.
  intros R N. rewrite <- (sends_asked _ _ _ _ R), nth_error_map in N. destruct (nth_error (on_conn c t) n) as [x|] eqn:E; [|discriminate N]. injection N as <-.
  exists x. pose proof (nth_error_In _ _ E) as I. apply filter_In in I as [I Q]. apply Nat.eqb_eq in Q. auto.
Qed.
Theorem send_once d0 t s c n m x y : Once B -> BRun d0 t s -> nth_error (on_conn c t) n = Some x -> nth_error (on_conn c t) m = Some y -> b_at B (sn_ask x) = b_at B (sn_ask y) -> n = m /\ x = y.
Proof.
  intros O R N M E. destruct (up_part_all _ _ _ c R) as (b & C). specialize (O _ _ C). rewrite <- (sends_asked _ _ _ _ R) in O.
  assert (Q : n = m); [|subst; split; congruence]. apply (proj1 (NoDup_nth_error _) O).
  - rewrite !length_map. apply nth_error_Some. congruence.
  - rewrite !nth_error_map, N, M. cbn. congruence.
Qed.
Corollary one_source d0 t s x y : Once B -> BRun d0 t s -> In x (sends_b t) -> In y (sends_b t) -> sn_conn x = sn_conn y -> b_at B (sn_ask x) = b_at B (sn_ask y) -> x = y.
Proof.
  intros O R I J C E. assert (I' : In x (on_conn (sn_conn y) t)) by (apply filter_In; split; [exact I|apply Nat.eqb_eq; exact C]). assert (J' : In y (on_conn (sn_conn y) t)) by (apply filter_In; split; [exact J|apply Nat.eqb_refl]).
  apply In_nth_error in I' as (n & N). apply In_nth_error in J' as (m & M). exact (proj2 (send_once _ _ _ _ _ _ _ _ O R N M E)).
Qed.
(** The request at place [p] of connection [c] was made of request [i] of
    the downstream side. *)
Definition MadeOfRequest (t : list bev) (c : nat) (p : b_loc B) (i : nat) : Prop :=
  exists x k v, In x (sends_b t) /\ sn_conn x = c /\ b_at B (sn_ask x) = p /\ sn_src x = Some k /\ nth_error (holds_b t) k = Some (i, v).
Corollary made_of_one d0 t s c p i j : Once B -> BRun d0 t s -> MadeOfRequest t c p i -> MadeOfRequest t c p j -> i = j.
Proof.
  intros O R (x & k & v & I & C & P & Sx & N) (y & m & w & J & D & Q & Sy & M). assert (x = y) as -> by (apply (one_source _ _ _ _ _ O R I J); congruence). rewrite Sx in Sy. injection Sy as <-. congruence.
Qed.
Theorem gives_put d0 t s : BRun d0 t s -> map fst (gives_b t) = flat_map (f_puts F) (downs_b t).
Proof.
  induction 1 as [|t s e s' _ IH S]; [reflexivity|]. unfold gives_b, downs_b in *. rewrite !flat_one, map_app, flat_map_app, IH. f_equal.
  destruct S as [d ups e d' _ A|d ups e d' srcs _ _ A| | | | |]; cbn [bev_down flat_map map]; rewrite ?app_nil_r; try reflexivity; [symmetry; exact A|].
  induction A; cbn [combine map fst]; congruence.
Qed.

(** ** What a record names had happened before *)
Lemma brun_last d0 t e s : BRun d0 (t ++ [e]) s -> exists s0, BRun d0 t s0 /\ BStep t s0 e s.
Proof. intros R. inversion R as [E|t0 s0 e0 s1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Lemma brun_prefix d0 t t' s : BRun d0 (t ++ t') s -> exists s0, BRun d0 t s0.
Proof.
  revert s. induction t' as [|e t' IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|].
  rewrite app_assoc in R. destruct (brun_last _ _ _ _ R) as (s0 & R0 & _). exact (IH _ R0).
Qed.
Lemma brun_at d0 t e t' s : BRun d0 (t ++ e :: t') s -> exists s0 s1, BRun d0 t s0 /\ BStep t s0 e s1.
Proof.
  intros R. change (e :: t') with ([e] ++ t') in R. rewrite app_assoc in R. destruct (brun_prefix _ _ _ _ R) as (s1 & R1).
  destruct (brun_last _ _ _ _ R1) as (s0 & R0 & S). eauto.
Qed.
Theorem hold_before d0 t s k i v : BRun d0 t s -> nth_error (holds_b t) k = Some (i, v) ->
  exists t1 t2 s1, t = t1 ++ BHold i v :: t2 /\ k = length (holds_b t1) /\ BRun d0 t1 s1 /\ f_shows F (r_dn s1) i v.
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (brun_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct e; try (destruct j; discriminate N). destruct j as [|[|j]]; try discriminate N. injection N as -> ->.
  exists t1, t2, s1. split; [reflexivity|]. split; [unfold holds_b; lia|]. split; [exact R1|]. inversion S; subst. assumption.
Qed.
Theorem pick_before d0 t s k h : BRun d0 t s -> nth_error (picks_b t) k = Some h ->
  exists t1 t2 s1, t = t1 ++ BPick h :: t2 /\ k = length (picks_b t1) /\ BRun d0 t1 s1 /\ TakeOk t1 (r_up s1) h.
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (brun_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct e; try (destruct j; discriminate N). destruct j as [|[|j]]; try discriminate N. injection N as ->.
  exists t1, t2, s1. split; [reflexivity|]. split; [unfold picks_b; lia|]. split; [exact R1|]. inversion S; subst. assumption.
Qed.
Theorem send_before d0 t s n x : BRun d0 t s -> nth_error (sends_b t) n = Some x ->
  exists t1 e t2, t = t1 ++ BSend (sn_conn x) e (sn_ask x) (sn_src x) :: t2 /\ n = length (sends_b t1) /\ b_asks B (ups_b (sn_conn x) t1) e = Some (sn_ask x) /\ SentFor t1 (sn_src x) (sn_ask x).
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (brun_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct S as [| | | |d l b e b' m a src _ A M| |]; try (destruct j; discriminate N). destruct j as [|[|j]]; try discriminate N. injection N as <-.
  exists t1, e, t2. cbn [sn_conn sn_src sn_ask]. split; [reflexivity|]. split; [unfold sends_b; lia|]. auto.
Qed.
(** The request that another was made of had been taken in hand before,
    and stood before the intermediary then. *)
Corollary send_after_hold d0 t s n x k : BRun d0 t s -> nth_error (sends_b t) n = Some x -> sn_src x = Some k ->
  exists t1 i v t2 e t3 s1, t = t1 ++ BHold i v :: t2 ++ BSend (sn_conn x) e (sn_ask x) (Some k) :: t3 /\ k = length (holds_b t1) /\ BRun d0 t1 s1 /\ f_shows F (r_dn s1) i v /\ pl_send G v (sn_ask x).
Proof.
  intros R N K. destruct (send_before _ _ _ _ _ R N) as (ta & e & t3 & -> & _ & _ & M). rewrite K in *. destruct M as (i & v & Nh & C). destruct (brun_prefix _ _ _ _ R) as (sa & Ra).
  destruct (hold_before _ _ _ _ _ _ Ra Nh) as (t1 & t2 & s1 & -> & Ek & R1 & Sh). exists t1, i, v, t2, e, t3, s1. split; [rewrite <- app_assoc; reflexivity|auto].
Qed.
Theorem give_before d0 t s n x src : BRun d0 t s -> nth_error (gives_b t) n = Some (x, src) ->
  exists t1 e srcs t2, t = t1 ++ BGive e srcs :: t2 /\ In (x, src) (combine (f_puts F e) srcs) /\ GivenFrom t1 x src.
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (brun_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct S as [|d ups e d' srcs _ _ A| | | | |]; try (destruct j; discriminate N). cbn beta iota in N. apply nth_error_In in N.
  exists t1, e, srcs, t2. split; [reflexivity|]. split; [exact N|]. clear -A N. induction A as [|y z l l' H _ IH]; [destruct N|]. destruct N as [N|N]; [injection N as -> ->; exact H|auto].
Qed.
Corollary give_after_pick_b d0 t s n x src k : BRun d0 t s -> nth_error (gives_b t) n = Some (x, src) -> named src = Some k ->
  exists t1 h t2 e srcs t3 s1, t = t1 ++ BPick h :: t2 ++ BGive e srcs :: t3 /\ In (x, src) (combine (f_puts F e) srcs) /\ k = length (picks_b t1) /\ BRun d0 t1 s1 /\ TakeOk t1 (r_up s1) h /\
    match src with Own => False | OfHand _ => pl_pass G h x | InPlace _ => pl_instead G h x end.
Proof.
  intros R N K. destruct (give_before _ _ _ _ _ _ R N) as (ta & e & srcs & t3 & -> & I & Gv). destruct (brun_prefix _ _ _ _ R) as (sa & Ra).
  destruct src as [|k0|k0]; [discriminate K|..]; injection K as ->; destruct Gv as (h & Nh & C); destruct (pick_before _ _ _ _ _ Ra Nh) as (t1 & t2 & s1 & -> & Ek & R1 & Ok);
    exists t1, h, t2, e, srcs, t3, s1; (split; [rewrite <- app_assoc; reflexivity|auto]).
Qed.

(** ** Later events only add *)
Theorem records_stay t t' : holds_b (t ++ t') = holds_b t ++ holds_b t' /\ picks_b (t ++ t') = picks_b t ++ picks_b t' /\ sends_b (t ++ t') = sends_b t ++ sends_b t' /\ gives_b (t ++ t') = gives_b t ++ gives_b t' /\
  downs_b (t ++ t') = downs_b t ++ downs_b t' /\ forall c, ups_b c (t ++ t') = ups_b c t ++ ups_b c t'.
Proof. repeat split; intros; apply flat_map_app. Qed.
Lemma givenfrom_more t t' x src : GivenFrom t x src -> GivenFrom (t ++ t') x src.
Proof.
  destruct (records_stay t t') as (_ & E & _). destruct src as [|k|k]; cbn [GivenFrom]; [auto|..]; intros (h & N & C); exists h; rewrite E; auto using nth_kept.
Qed.
Lemma sentfor_more t t' src a : SentFor t src a -> SentFor (t ++ t') src a.
Proof. destruct (records_stay t t') as (E & _). destruct src as [k|]; cbn [SentFor]; [|auto]. intros (i & v & N & C). exists i, v. rewrite E. auto using nth_kept. Qed.

(** ** Neither side waits for the other
    Whatever has become of the connections on the one side (ended, reset,
    lost, or in the middle of a message), the other can go on, end or be
    reset as if it were alone. *)
Inductive FMore : f_st F -> list (f_ev F) -> f_st F -> Prop :=
| FM_here d : FMore d [] d
| FM_step d e d1 l d2 : f_step F d e d1 -> f_puts F e = [] -> FMore d1 l d2 -> FMore d (e :: l) d2.
Theorem down_alone d0 l d d' : FMore d l d' -> forall t ups, BRun d0 t (mkBst d ups) -> BRun d0 (t ++ map BDown l) (mkBst d' ups).
Proof.
  induction 1 as [d|d e d1 l d2 S P _ IH]; intros t ups R; cbn [map]; [rewrite app_nil_r; exact R|].
  change (BDown e :: map BDown l) with ([BDown e] ++ map BDown l). rewrite app_assoc. apply IH. exact (BR_step _ _ _ _ _ R (BS_down _ _ _ _ _ S P)).
Qed.
(** A connection upstream goes on by itself; a request that it begins needs
    its source, and nothing else. *)
Inductive Goes : b_st B -> list (b_ev B) -> b_st B -> Prop :=
| Go_here b : Goes b [] b
| Go_step b e b1 l b2 : b_step B b e b1 -> Goes b1 l b2 -> Goes b (e :: l) b2.
Fixpoint tagged (c : nat) (past l : list (b_ev B)) (srcs : list (option nat)) : list bev :=
  match l with
  | [] => []
  | e :: r =>
      match b_asks B past e, srcs with
      | None, _ => BUp c e :: tagged c (past ++ [e]) r srcs
      | Some a, src :: srcs' => BSend c e a src :: tagged c (past ++ [e]) r srcs'
      | Some a, [] => BSend c e a None :: tagged c (past ++ [e]) r [] end end.
Theorem up_goes d0 b l b' : Goes b l b' -> forall t d us vs srcs, BRun d0 t (mkBst d (us ++ b :: vs)) -> Forall2 (SentFor t) srcs (asks_from B (ups_b (length us) t) l) ->
  BRun d0 (t ++ tagged (length us) (ups_b (length us) t) l srcs) (mkBst d (us ++ b' :: vs)).
Proof.
  induction 1 as [b|b e b1 l b2 S _ IH]; intros t d us vs srcs R A; cbn [tagged]; [rewrite app_nil_r; exact R|]. cbn [asks_from] in A.
  assert (More : forall e', bev_up (length us) e' = [e] -> ups_b (length us) (t ++ [e']) = ups_b (length us) t ++ [e]) by (intros e' E; unfold ups_b; rewrite flat_one, E; reflexivity).
  assert (Keep : forall e' ss qs, Forall2 (SentFor t) ss qs -> Forall2 (SentFor (t ++ [e'])) ss qs) by (intros e' ss qs; induction 1; constructor; auto using sentfor_more).
  destruct (b_asks B (ups_b (length us) t) e) as [a|] eqn:E; cbn [opt app] in A.
  - inversion A as [|src a' srcs' qs M A' E1 E2]; subst. assert (U : ups_b (length us) (t ++ [BSend (length us) e a src]) = ups_b (length us) t ++ [e]) by (apply More; cbn; rewrite Nat.eqb_refl; reflexivity).
    rewrite <- U. match goal with |- BRun d0 (t ++ ?x :: ?q) _ => change (x :: q) with ([x] ++ q) end. rewrite app_assoc. apply IH; [exact (BR_step _ _ _ _ _ R (BS_send _ _ _ _ _ _ _ _ _ S E M))|]. rewrite U. auto.
  - assert (U : ups_b (length us) (t ++ [BUp (length us) e]) = ups_b (length us) t ++ [e]) by (apply More; cbn; rewrite Nat.eqb_refl; reflexivity).
    rewrite <- U. match goal with |- BRun d0 (t ++ ?x :: ?q) _ => change (x :: q) with ([x] ++ q) end. rewrite app_assoc. apply IH; [exact (BR_step _ _ _ _ _ R (BS_up _ _ _ _ _ _ _ S E))|]. rewrite U. auto.
Qed.
Lemma tagged_none c l : forall past, asks_from B past l = [] -> tagged c past l [] = map (BUp c) l.
Proof. induction l as [|e l IH]; intros past E; [reflexivity|]. cbn [asks_from tagged map] in *. destruct (b_asks B past e); [discriminate E|]. rewrite (IH _ E). reflexivity. Qed.
Corollary up_alone d0 b l b' t d us vs : Goes b l b' -> asks_from B (ups_b (length us) t) l = [] -> BRun d0 t (mkBst d (us ++ b :: vs)) -> BRun d0 (t ++ map (BUp (length us)) l) (mkBst d (us ++ b' :: vs)).
Proof. intros Go E R. rewrite <- (tagged_none _ _ _ E). apply (up_goes _ _ _ _ Go _ _ _ _ _ R). rewrite E. constructor. Qed.
End Relay.

Arguments BDown {F B}. Arguments BGive {F B}. Arguments BOpen {F B}. Arguments BUp {F B}. Arguments BSend {F B}. Arguments BHold {F B}. Arguments BPick {F B}.
Arguments BCDown {F B}. Arguments BCOpen {F B}. Arguments BCUp {F B}.
Arguments mkBst {F B}. Arguments r_dn {F B}. Arguments r_up {F B}.
Arguments mkSent {B}. Arguments sn_conn {B}. Arguments sn_ask {B}. Arguments sn_src {B}.
Arguments downs_b {F B}. Arguments ups_b {F B}. Arguments holds_b {F B}. Arguments picks_b {F B}. Arguments sends_b {F B}. Arguments gives_b {F B}. Arguments conns_b {F B}. Arguments on_conn {F B}.
Arguments TakeOk {F B}. Arguments SentFor {F B}. Arguments GivenFrom {F B}. Arguments BStep {F B}. Arguments BRun {F B}. Arguments BCStep {F B}. Arguments BCRun {F B}. Arguments tagged {F B}. Arguments MadeOfRequest {F B}.

(** ** Every execution of the connections has its history *)
Definition alone_b (F : front) (B : back) : plan F B := mkPlan F B (fun _ _ => False) (fun _ => True) (fun _ _ => False) (fun _ _ => False) (fun _ => True).
Theorem lift_b F B d0 l s : BCRun (F := F) (B := B) d0 l s -> exists t, BRun (alone_b F B) d0 t s /\ conns_b t = l.
Proof.
  induction 1 as [|l s e s' _ (t & R & <-) S]; [exists []; split; [constructor|reflexivity]|].
  assert (X : exists e', BStep (alone_b F B) t s e' s' /\ bev_conn F B e' = [e]).
  { destruct S as [d ups e d' H|d ups|d l b e b' m H].
    - assert (A : forall l, Forall2 (GivenFrom (alone_b F B) t) l (map (fun _ => Own) l)) by (induction l as [|x l IHl]; constructor; [exact I|exact IHl]).
      assert (D : f_puts F e = [] \/ f_puts F e <> []) by (destruct (f_puts F e); [left; reflexivity|right; discriminate]). destruct D as [E|E].
      + exists (BDown e). split; [constructor; assumption|reflexivity].
      + exists (BGive e (map (fun _ => Own) (f_puts F e))). split; [constructor; [exact H|exact E|apply A]|reflexivity].
    - exists BOpen. split; [constructor|reflexivity].
    - destruct (b_asks B (ups_b (length l) t) e) as [a|] eqn:E.
      + exists (BSend (length l) e a None). split; [constructor; [exact H|exact E|exact I]|reflexivity].
      + exists (BUp (length l) e). split; [constructor; assumption|reflexivity]. }
  destruct X as (e' & S' & E). exists (t ++ [e']). split; [exact (BR_step _ _ _ _ _ _ _ _ R S')|]. unfold conns_b in *. rewrite flat_one, E. reflexivity.
Qed.
