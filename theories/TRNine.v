(** * SD-2.0-IX: two exchanges, whatever is spoken on either side

    A connection of any version that has carried two exchanges is a
    [Sample] if it is in step.  An intermediary has one before it and any
    number behind it.  For each request sent upstream, [of_] says for whom
    it was made; for each response given to the client, [from_] says of
    which one upstream it was made.

    - [routes]: the whole is in step exactly if each response was made of
      one that answers a request made for the same; and as every origin is
      on record here, the core alone says so.
    So one theorem has the right and the wrong records of all versions:
    - [straight]: each on the connection it was sent on, in any order;
    - [crossed]: the two responses of one connection exchanged;
    - [other_line]: the response at the same place of another connection,
      with the same number of the stream;
    - [doubled]: one response given for both;
    - [not_asked]: a response to a request of the intermediary's own. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRCross TRTalk.
Import ListNotations.
Set Default Goal Selector "!".

Record Sample {L} (K : @fact nat L -> Prop) (q m : bool -> @spot L) : Prop := {
  sa_core : Core K;
  sa_for : forall b, K (Answers (m b) (q b));
  sa_only : forall m' q', K (Answers m' q') -> exists b, m' = m b /\ q' = q b;
  sa_q : q true <> q false;
  sa_m : m true <> m false;
  sa_final : forall b, exists d, K (Says d) /\ c_at d = m b /\ Some_unit d /\ c_last d = true }.
Lemma two_apart {A} (f : bool -> A) a b : f true <> f false -> f a = f b -> a = b.
Proof. intros N E. destruct a, b; congruence. Qed.
Lemma sample_final {L} (K : @fact nat L -> Prop) q m b c : Sample K q m -> K (Says c) -> c_at c = m b -> Some_unit c -> c_last c = true.
Proof.
  intros S H E U. destruct (sa_final _ _ _ S b) as (d & D & Ed & Ud & Ld). rewrite <- Ed in E. unfold c_at in E. injection E as E1 E2. unfold Some_unit in *. destruct (k_line _ (sa_core _ _ _ S) _ _ H D) as (_ & _ & La & _); [split; [exact E1|lia]|]. congruence.
Qed.

Section Two.
Context {Ld Lu : Type}.
Variables (Kd : @fact nat Ld -> Prop) (Ku : nat -> @fact nat Lu -> Prop) (Qd : @spot Ld -> Prop) (Qu : @spot Lu -> Prop).
Hypothesis Td : Talk Kd Qd.
Hypothesis Tu : forall c, Talk (Ku c) Qu.
Variables (qd md : bool -> @spot Ld) (qu mu : bool -> @spot Lu) (n : nat).
Hypothesis Sd : Sample Kd qd md.
Hypothesis Su : forall c, c < n -> Sample (Ku c) qu mu.
Hypothesis Si : forall c, n <= c -> Core (Ku c).
Variable of_ : nat -> bool -> Origin bool.
Variable from_ : bool -> nat * bool.
Hypothesis There : forall b, fst (from_ b) < n.

Definition asked_ (b : bool) (a : @spot Ld) : Prop := a = qd b.
Definition sent_ (c : nat) (q : @spot Lu) (o : Origin bool) : Prop := c < n /\ exists b, q = qu b /\ o = of_ c b.
Definition given_ (m : @spot Ld) (b : bool) (src : option (nat * @spot Lu)) : Prop := m = md b /\ src = Some (fst (from_ b), mu (snd (from_ b))).
Definition all_ := Whole_run Kd Ku asked_ sent_ given_.
Lemma log_down : Log_down Kd asked_ sent_ given_ Qd.
Proof.
  constructor.
  - intros b a ->. exact (t_asks _ _ Td _ _ (sa_for _ _ _ Sd b)).
  - intros b a a' -> ->. reflexivity.
  - intros c q a b x _ -> E. exact (two_apart _ _ _ (sa_q _ _ _ Sd) E).
  - intros m b src q _ (-> & _) A. destruct (sa_only _ _ _ Sd _ _ A) as (b' & E & ->). now rewrite (two_apart _ _ _ (sa_m _ _ _ Sd) E).
Qed.
Lemma log_up : Log_up sent_ Qu.
Proof.
  constructor.
  - intros c q o (L & b & -> & _). exact (t_asks _ _ (Tu c) _ _ (sa_for _ _ _ (Su c L) b)).
  - intros c q o o' (L & b & -> & ->) (_ & b' & E & ->). now rewrite (two_apart _ _ _ (sa_q _ _ _ (Su c L)) E).
Qed.
Lemma held_ : Held asked_ sent_.
Proof. intros c q i _. exists (qd i). reflexivity. Qed.
Lemma for_is b o : For_ Ku sent_ (fst (from_ b)) (mu (snd (from_ b))) o <-> o = of_ (fst (from_ b)) (snd (from_ b)).
Proof.
  pose proof (There b) as L. pose proof (Su _ L) as S. split.
  - intros (q & A & _ & b' & Eq & ->). destruct (sa_only _ _ _ S _ _ A) as (b2 & Em & Eq'). rewrite Eq' in Eq. apply (two_apart _ _ _ (sa_q _ _ _ S)) in Eq. apply (two_apart _ _ _ (sa_m _ _ _ S)) in Em. now rewrite Em, Eq.
  - intros ->. exists (qu (snd (from_ b))). split; [apply (sa_for _ _ _ S)|]. split; [exact L|]. eexists. split; reflexivity.
Qed.
Theorem routes : (In_step Kd Ku sent_ given_ <-> forall b, of_ (fst (from_ b)) (snd (from_ b)) = ClientRequest b) /\ (Core all_ <-> forall b, of_ (fst (from_ b)) (snd (from_ b)) = ClientRequest b).
Proof.
  pose proof (down_side _ _ _ _ _ Td log_down) as Ds. pose proof (up_side _ _ _ Tu log_up) as Us.
  assert (Cu : forall c, Core (Ku c)) by (intros c; destruct (Nat.lt_ge_cases c n) as [L|L]; [exact (sa_core _ _ _ (Su c L))|exact (Si c L)]).
  assert (A : (forall b, of_ (fst (from_ b)) (snd (from_ b)) = ClientRequest b) -> In_step Kd Ku sent_ given_).
  { intros H. split; [exact (sa_core _ _ _ Sd)|]. split; [exact Cu|]. intros m b c p q (_ & E) _. injection E as -> ->. apply for_is. now symmetry. }
  assert (B : Core all_ -> forall b, of_ (fst (from_ b)) (snd (from_ b)) = ClientRequest b).
  { intros C b. exact (core_due _ _ _ _ _ Ds Us held_ C (md b) b _ _ (qd b) _ (conj eq_refl eq_refl) (sa_for _ _ _ Sd b) (proj2 (for_is b _) eq_refl)). }
  split; (split; [|auto]).
  - intros I. exact (B (step_core _ _ _ _ _ Ds Us I)).
  - exact B.
  - intros H. exact (step_core _ _ _ _ _ Ds Us (A H)).
Qed.
(** Whichever way they go, final ones are made of final ones: that says
    nothing of whether they are in step. *)
Theorem routes_final : Finals Kd Ku given_.
Proof. intros m b c p x y (-> & E) _ Y _ Ay _ Uy _. injection E as -> ->. exact (sample_final _ _ _ _ _ (Su _ (There b)) Y Ay Uy). Qed.
Theorem routes_wrong b : of_ (fst (from_ b)) (snd (from_ b)) <> ClientRequest b -> ~ Core all_ /\ Core Kd /\ forall c, Core (Ku c).
Proof. intros N. split; [intros C; exact (N (proj1 (proj2 routes) C b))|]. split; [exact (sa_core _ _ _ Sd)|]. intros c. destruct (Nat.lt_ge_cases c n) as [L|L]; [exact (sa_core _ _ _ (Su c L))|exact (Si c L)]. Qed.
End Two.

(** ** Records *)
Definition one_line_ : nat -> bool -> Origin bool := fun _ b => ClientRequest b.                      (* both on one connection *)
Definition two_lines : nat -> bool -> Origin bool := fun c b => if b then ProxyOwn else ClientRequest (c =? 0).  (* one on each, at the same place there; the other one there is its own *)
Definition straight1 (b : bool) : nat * bool := (0, b).
Definition crossed (b : bool) : nat * bool := (0, negb b).
Definition doubled (b : bool) : nat * bool := (0, true).
Definition straight2 (b : bool) : nat * bool := (if b then 0 else 1, false).
Definition other_line (b : bool) : nat * bool := (if b then 1 else 0, false).
Definition not_asked (b : bool) : nat * bool := (if b then 0 else 1, true).
