(** * SD-2.0-IX: the executions of an intermediary, whatever is spoken on
      either side

    HF-X's execution of an intermediary with both sides through an interface
    ([HFXBack.BRun]) has the record that [TRCross] asks for.

    - [Down_ok], [Up_ok_]: what is asked of a version before the
      intermediary and behind it: [TRCross.Talk], and where the messages
      stand.  Each is of that side alone.
    - [SentB], [GivenB]: the record, read off the events: for whom each
      request was sent, and of which response in hand a response that has
      begun was made.
    - [run_down], [run_up], [run_held]: so [TRCross] applies.  [run_is],
      [run_exact], [run_wrong], [run_unknown], [run_twice], [run_right].

    Nothing is asked of the program, nor of which response it takes and to
    whom it gives it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFXProxy HFXBack TRCommon TROrigin TRCross.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Each side *)
Section Down.
Variables (F : front) (d0 : f_st F).
Context {L : Type}.
Variable Dn : list (f_ev F) -> @fact nat L -> Prop.                  (* the facts of the client's connection *)
Variable Stood : list (f_ev F) -> f_rs F -> @spot L -> Prop.         (* something of that response was sent, and it begins there *)
Variable Asked : list (f_ev F) -> nat -> @spot L -> Prop.            (* that request begins there *)
Variable Q : @spot L -> Prop.
Record Down_ok : Prop := {
  do_talk : forall l d, FRun F d0 l d -> Talk (Dn l) Q;
  do_asked : forall l d i a, FRun F d0 l d -> Asked l i a -> Q a;
  do_place : forall l d i a a', FRun F d0 l d -> Asked l i a -> Asked l i a' -> a = a';
  do_held : forall l1 l2 d1 d i v, FRun F d0 l1 d1 -> f_shows F d1 i v -> FRun F d0 (l1 ++ l2) d -> exists a, Asked (l1 ++ l2) i a /\ forall j, Asked (l1 ++ l2) j a -> j = i;
  do_for : forall l d x m q, FRun F d0 l d -> Core (Dn l) -> In x (flat_map (f_puts F) l) -> Stood l x m -> Dn l (Answers m q) -> Asked l (fst (f_at F x)) q }.
End Down.
Section Up.
Variable B : back.
Context {L : Type}.
Variable Up : list (b_ev B) -> @fact nat L -> Prop.
Variable atq : b_loc B -> @spot L.      (* where a request begins, as a spot *)
Variable Q : @spot L -> Prop.
Record Up_ok_ : Prop := {
  uo_talk : forall l b, BConn B l b -> Talk (Up l) Q;
  uo_asks : forall l b a, BConn B l b -> In a (asks_of B l) -> Q (atq (b_at B a));
  uo_apart : forall x y, atq x = atq y -> x = y;
  uo_once : Once B }.
End Up.

(** ** The execution *)
Section Run.
Variables (F : front) (B : back) (G : plan F B) (d0 : f_st F).
Local Abbreviation Run := (BRun G d0).
Context {Ld Lu : Type}.
Variable Dn : list (f_ev F) -> @fact nat Ld -> Prop.
Variable Stood : list (f_ev F) -> f_rs F -> @spot Ld -> Prop.
Variable Asked : list (f_ev F) -> nat -> @spot Ld -> Prop.
Variable Qd : @spot Ld -> Prop.
Variable Up : list (b_ev B) -> @fact nat Lu -> Prop.
Variables (atq atp : b_loc B -> @spot Lu).   (* where a request begins, and where a response does *)
Variable Qu : @spot Lu -> Prop.
Hypothesis Dk : Down_ok F d0 Dn Stood Asked Qd.
Hypothesis Uk : Up_ok_ B Up atq Qu.

Definition origin_b (t : list (bev F B)) (src : option nat) : option (Origin nat) := match src with None => Some ProxyOwn | Some k => option_map (fun x => ClientRequest (fst x)) (nth_error (holds_b t) k) end.
Definition hand_b (t : list (bev F B)) (src : source) : option (taken B) := match src with OfHand k => nth_error (picks_b t) k | _ => None end.
Definition SentB (t : list (bev F B)) (c : nat) (q : @spot Lu) (o : Origin nat) : Prop := exists x, In x (sends_b t) /\ sn_conn x = c /\ q = atq (b_at B (sn_ask x)) /\ origin_b t (sn_src x) = Some o.
Definition GivenB (t : list (bev F B)) (m : @spot Ld) (i : nat) (src : option (nat * @spot Lu)) : Prop :=
  exists x s, In (x, s) (gives_b t) /\ Stood (downs_b t) x m /\ i = fst (f_at F x) /\ src = option_map (fun h => (tk_conn h, atp (b_from B (tk_rs h)))) (hand_b t s).
Local Abbreviation DnB t := (Dn (downs_b t)).
Local Abbreviation UpB t := (fun c => Up (ups_b c t)).
Local Abbreviation AskedB t := (Asked (downs_b t)).

Lemma sent_from t c q i : SentB t c q (ClientRequest i) -> exists k v, nth_error (holds_b t) k = Some (i, v).
Proof. intros (x & _ & _ & _ & O). destruct (sn_src x) as [k|]; [|discriminate O]. cbn in O. destruct (nth_error (holds_b t) k) as [[i' v]|] eqn:N; [|discriminate O]. injection O as ->. eauto. Qed.
Lemma held_stands t s k i v : Run t s -> nth_error (holds_b t) k = Some (i, v) -> exists a, AskedB t i a /\ forall j, AskedB t j a -> j = i.
Proof.
  intros R N. destruct (hold_before _ _ _ _ _ _ _ _ _ R N) as (t1 & t2 & s1 & E & _ & R1 & Sh). pose proof (down_part _ _ _ _ _ _ R1) as D1. pose proof (down_part _ _ _ _ _ _ R) as D.
  assert (Ed : downs_b t = downs_b t1 ++ downs_b (BHold i v :: t2)) by (rewrite E; apply flat_map_app). rewrite Ed in *. exact (do_held _ _ _ _ _ _ Dk _ _ _ _ _ _ D1 Sh D).
Qed.
Theorem run_held t s : Run t s -> Held (AskedB t) (SentB t).
Proof. intros R c q i S. destruct (sent_from _ _ _ _ S) as (k & v & N). destruct (held_stands _ _ _ _ _ R N) as (a & A & _). eauto. Qed.
Theorem run_down t s : Run t s -> Down_side (DnB t) (AskedB t) (SentB t) (GivenB t).
Proof.
  intros R. pose proof (down_part _ _ _ _ _ _ R) as D. refine (down_side _ _ _ _ Qd (do_talk _ _ _ _ _ _ Dk _ _ D) _). constructor.
  - intros i a. exact (do_asked _ _ _ _ _ _ Dk _ _ _ _ D).
  - intros i a a'. exact (do_place _ _ _ _ _ _ Dk _ _ _ _ _ D).
  - intros c q i j a S A A'. destruct (sent_from _ _ _ _ S) as (k & v & N). destruct (held_stands _ _ _ _ _ R N) as (b & Ab & One). rewrite (do_place _ _ _ _ _ _ Dk _ _ _ _ _ D A' Ab) in A. exact (One _ A).
  - intros m i src q C (x & s0 & I & S & -> & _) A. refine (do_for _ _ _ _ _ _ Dk _ _ _ _ _ D C _ S A). rewrite <- (gives_put _ _ _ _ _ _ R). exact (in_map fst _ _ I).
Qed.
Theorem run_up t s : Run t s -> Up_side (UpB t) (SentB t).
Proof.
  intros R. refine (up_side _ _ Qu _ _).
  - intros c. destruct (up_part_all _ _ _ _ _ _ c R) as (b & C). exact (uo_talk _ _ _ _ Uk _ _ C).
  - constructor.
    + intros c q o (x & I & <- & -> & _). destruct (up_part_all _ _ _ _ _ _ (sn_conn x) R) as (b & C). refine (uo_asks _ _ _ _ Uk _ _ _ C _). rewrite <- (sends_asked _ _ _ _ _ _ _ R). apply in_map. apply filter_In. split; [exact I|apply Nat.eqb_refl].
    + intros c q o o' (x & I & <- & -> & O) (y & J & C & E & O'). apply (uo_apart _ _ _ _ Uk) in E. rewrite (one_source _ _ _ _ _ _ _ _ (uo_once _ _ _ _ Uk) R J I C (eq_sym E)) in O'. congruence.
Qed.

Definition AllB (t : list (bev F B)) := Whole_run (DnB t) (UpB t) (AskedB t) (SentB t) (GivenB t).
Definition InStepB (t : list (bev F B)) := In_step (DnB t) (UpB t) (SentB t) (GivenB t).
Theorem run_is t s : Run t s -> (InStepB t <-> Core (AllB t) /\ Known (AllB t)).
Proof. intros R. exact (cross_is _ _ _ _ _ (run_down _ _ R) (run_up _ _ R) (run_held _ _ R)). Qed.
Theorem run_exact t s : Run t s -> (Core (AllB t) <-> No_clash_ (DnB t) (UpB t) (SentB t) (GivenB t)).
Proof. intros R. exact (cross_exact _ _ _ _ _ (run_down _ _ R) (run_up _ _ R) (run_held _ _ R)). Qed.
(** Made of the answer to another's request. *)
Theorem run_wrong t s x src h m q o : Run t s -> In (x, src) (gives_b t) -> Stood (downs_b t) x m -> hand_b t src = Some h -> DnB t (Answers m q) ->
  For_ (UpB t) (SentB t) (tk_conn h) (atp (b_from B (tk_rs h))) o -> o <> ClientRequest (fst (f_at F x)) -> ~ Core (AllB t).
Proof. intros R I S H A Fo N. refine (cross_wrong _ _ _ _ _ (run_down _ _ R) (run_up _ _ R) (run_held _ _ R) m _ _ _ q o _ A Fo N). exists x, src. rewrite H. auto. Qed.
(** Made of a response that was made for no request. *)
Theorem run_astray t x src h m q : In (x, src) (gives_b t) -> Stood (downs_b t) x m -> hand_b t src = Some h -> DnB t (Answers m q) -> UpB t (tk_conn h) (Stray (atp (b_from B (tk_rs h)))) -> ~ Core (AllB t).
Proof. intros I S H A St. refine (cross_stray _ _ _ _ _ m _ _ _ q _ A St). exists x, src. rewrite H. auto. Qed.
Theorem run_unknown t s x src h m q : Run t s -> In (x, src) (gives_b t) -> Stood (downs_b t) x m -> hand_b t src = Some h -> DnB t (Answers m q) ->
  (forall o, ~ For_ (UpB t) (SentB t) (tk_conn h) (atp (b_from B (tk_rs h))) o) -> ~ InStepB t /\ (Core (AllB t) -> ~ Known (AllB t)).
Proof. intros R I S H A N. refine (cross_unknown _ _ _ _ _ (run_down _ _ R) (run_up _ _ R) (run_held _ _ R) m _ _ _ q _ A N). exists x, src. rewrite H. auto. Qed.
Theorem run_twice t s x x' src src' h m m' q q' o : Run t s -> In (x, src) (gives_b t) -> Stood (downs_b t) x m -> hand_b t src = Some h -> DnB t (Answers m q) ->
  In (x', src') (gives_b t) -> Stood (downs_b t) x' m' -> hand_b t src' = Some h -> DnB t (Answers m' q') -> fst (f_at F x) <> fst (f_at F x') ->
  For_ (UpB t) (SentB t) (tk_conn h) (atp (b_from B (tk_rs h))) o -> ~ Core (AllB t).
Proof. intros R I S H A I' S' H' A' N Fo. refine (cross_twice _ _ _ _ _ (run_down _ _ R) (run_up _ _ R) (run_held _ _ R) m m' _ _ _ _ q q' o _ A _ A' N Fo); [exists x, src; rewrite H|exists x', src'; rewrite H']; auto. Qed.
(** End to end: a response to request [i], if it was made of one in hand,
    was made of one that answers a request sent for [i]; and that request
    had been taken in hand before it was sent. *)
Theorem run_right t s x src h m q : Run t s -> InStepB t -> In (x, src) (gives_b t) -> Stood (downs_b t) x m -> hand_b t src = Some h -> DnB t (Answers m q) ->
  AskedB t (fst (f_at F x)) q /\ exists y k v, In y (sends_b t) /\ sn_conn y = tk_conn h /\ UpB t (tk_conn h) (Answers (atp (b_from B (tk_rs h))) (atq (b_at B (sn_ask y)))) /\
    sn_src y = Some k /\ nth_error (holds_b t) k = Some (fst (f_at F x), v) /\ pl_send G v (sn_ask y).
Proof.
  intros R St I S H A. destruct (cross_right _ _ _ _ _ (run_down _ _ R) m (fst (f_at F x)) (tk_conn h) (atp (b_from B (tk_rs h))) q St ltac:(exists x, src; rewrite H; auto) A) as (As & q' & Au & (y & Iy & Cy & -> & Oy) & _).
  split; [exact As|]. destruct (sn_src y) as [k|] eqn:Sy; [|discriminate Oy]. cbn in Oy. destruct (nth_error (holds_b t) k) as [[i v]|] eqn:N; [|discriminate Oy]. injection Oy as ->. exists y, k, v. split; [exact Iy|]. split; [exact Cy|]. split; [exact Au|]. split; [exact Sy|]. split; [exact N|].
  apply In_nth_error in Iy as (n & Ny). destruct (send_before _ _ _ _ _ _ _ _ R Ny) as (t1 & e & t2 & E & _ & _ & M). rewrite Sy in M. destruct M as (i' & v' & N' & P). rewrite E in N. destruct (records_stay F B t1 (BSend (sn_conn y) e (sn_ask y) (sn_src y) :: t2)) as (Eh & _). rewrite Eh, (nth_kept _ _ _ _ N') in N. injection N as _ ->. exact P.
Qed.
End Run.
