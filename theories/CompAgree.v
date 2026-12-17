(** * Agreement: when two well-behaved readers see the same thing

    Phase two of the composition theory, first layer above [Observe].
    [Observe.WellBehaved] is about one reader: its decisions are final.
    It says nothing about whether two readers decide *alike*:

    - [well_behaved_not_agree]: two readers over the same symbol streams,
      both well behaved, that cut the same input at different places.
      Stability is necessary for agreement, not sufficient.

    This file defines agreement between two readers ([Agree]), possibly
    of different protocols (the second reads a translation [fi] of the
    first's input), and proves:

    - [agree_from_end]: for well-behaved readers, agreement on ended
      inputs gives agreement at every earlier point where both had
      decided -- a property checked on complete inputs holds at every
      moment;
    - message readers with a remainder ([mreader]: one request taken off
      the front of a carrier), their iteration over a connection
      ([mstream]) and the lifting [mstream_comparable]: if two message
      readers agree whenever both accept (same request up to [R], same
      remainder), their request sequences on any carrier are prefix
      comparable.  [Stream.stream_comparable] is the HTTP/1.1 instance;
    - the bridge to [Observe]: a message reader that consumes a prefix
      ([mr_suffix]) is well behaved as an [Observe] reader exactly when
      it is prefix stable ([mr_stable]): [mr_well_behaved] and
      [stable_of_well_behaved]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Observe CompSpec.
Import ListNotations.

(** ** Agreement between two readers *)
Definition Agree (R1 R2 : reader) (fe : r_env R1 -> r_env R2) (fi : r_inp R1 -> r_inp R2)
    (rel : r_obs R1 -> r_obs R2 -> Prop) : Prop :=
  forall e x, r_state R1 (r_read R1 e x) = Decided -> r_state R2 (r_read R2 (fe e) (fi x)) = Decided ->
    rel (r_view R1 (r_read R1 e x)) (r_view R2 (r_read R2 (fe e) (fi x))).

(** Agreement on ended inputs only. *)
Definition AgreeAtEnd (R1 R2 : reader) fe fi rel : Prop :=
  forall e x, r_ended R1 x = true ->
    r_state R1 (r_read R1 e x) = Decided -> r_state R2 (r_read R2 (fe e) (fi x)) = Decided ->
    rel (r_view R1 (r_read R1 e x)) (r_view R2 (r_read R2 (fe e) (fi x))).

(** The translation is monotone: a longer input (a later environment) of
    the first reader is a longer input (later environment) of the
    second. *)
Definition Monotone (R1 R2 : reader) (fe : r_env R1 -> r_env R2) (fi : r_inp R1 -> r_inp R2) : Prop :=
  (forall e e', env_le R1 e e' -> env_le R2 (fe e) (fe e')) /\
  (forall x x', inp_le R1 x x' -> inp_le R2 (fi x) (fi x')).

(** Every input that has decided both readers can be completed: there is
    an ended input above it.  (Holds for byte and event streams, which
    can always be closed.) *)
Definition Completable (R : reader) : Prop := forall x, exists z, inp_le R x z /\ r_ended R z = true.

Theorem agree_from_end R1 R2 fe fi rel :
  WellBehaved R1 -> WellBehaved R2 -> Monotone R1 R2 fe fi -> Completable R1 ->
  AgreeAtEnd R1 R2 fe fi rel -> Agree R1 R2 fe fi rel.
Proof.
  intros W1 W2 [Me Mi] C A e x D1 D2.
  destruct (C x) as (z & Lz & Ez).
  pose proof W1 as ((Re1 & _ & _ & _) & _).
  pose proof W2 as ((Re2 & _ & _ & _) & _).
  destruct W1 as (O1 & V1 & S1 & _). destruct W2 as (O2 & V2 & S2 & _).
  pose proof (S1 e e x z (Re1 e) Lz D1) as E1.
  pose proof (S2 (fe e) (fe e) (fi x) (fi z) (Re2 _) (Mi _ _ Lz) D2) as E2.
  assert (D1' : r_state R1 (r_read R1 e z) = Decided) by (rewrite (V1 _ _ E1); exact D1).
  assert (D2' : r_state R2 (r_read R2 (fe e) (fi z)) = Decided) by (rewrite (V2 _ _ E2); exact D2).
  specialize (A e z Ez D1' D2'). rewrite E1, E2 in A. exact A.
Qed.

(** ** Streams with an end flag, over any symbol type *)
Definition sle {A} (a b : bool * list A) : Prop :=
  (fst a = false /\ exists z, snd b = snd a ++ z) \/ a = b.

Lemma sle_refl {A} (a : bool * list A) : sle a a.
Proof. right. reflexivity. Qed.

Lemma sle_trans {A} (a b c : bool * list A) : sle a b -> sle b c -> sle a c.
Proof.
  intros [[Fa [z Ez]]|Eab] [[Fb [w Ew]]|Ebc].
  - left. split; [exact Fa|]. exists (z ++ w). rewrite Ew, Ez, app_assoc. reflexivity.
  - subst c. left. split; [exact Fa|]. exists z. exact Ez.
  - subst b. left. split; [exact Fb|]. exists w. exact Ew.
  - right. congruence.
Qed.

Lemma sle_orders {E O V : Type} (ended : bool * list nat -> bool) rd st (vw : O -> V) :
  Orders (mkReader E (bool * list nat) O V (fun _ _ => True) sle ended rd st vw).
Proof. split; [intros; exact I|split; [intros; exact I|split; [exact sle_refl|exact sle_trans]]]. Qed.

(** ** Stability does not give agreement

    A reader of [nat] streams that cuts after the first symbol for which
    [stop] holds.  Every such reader is well behaved; two of them with
    different [stop] disagree on where the first message ends. *)
Inductive cobs := Cut (k : nat) | NoCut | CMore.

Fixpoint first_stop (stop : nat -> bool) (x : list nat) : option nat :=
  match x with
  | [] => None
  | a :: x' => if stop a then Some 1 else option_map S (first_stop stop x')
  end.

Lemma first_stop_app stop x z k : first_stop stop x = Some k -> first_stop stop (x ++ z) = Some k.
Proof.
  revert k. induction x as [|a x IH]; intros k H; cbn in *; [discriminate|].
  destruct (stop a); [exact H|]. destruct (first_stop stop x) eqn:E; [|discriminate].
  rewrite (IH _ eq_refl). exact H.
Qed.

Definition cut_read (stop : nat -> bool) (_ : unit) (i : bool * list nat) : cobs :=
  match first_stop stop (snd i) with
  | Some k => Cut k
  | None => if fst i then NoCut else CMore
  end.

Definition cut_state (o : cobs) : ostate := match o with CMore => WaitSelf | _ => Decided end.

Definition cut_reader (stop : nat -> bool) : reader :=
  mkReader unit (bool * list nat) cobs cobs (fun _ _ => True) sle fst (cut_read stop) cut_state (fun o => o).

Theorem cut_well_behaved stop : WellBehaved (cut_reader stop).
Proof.
  split; [apply sle_orders|]. split; [intros o1 o2 E; cbn in E; subst; reflexivity|].
  split; [|split].
  - intros [] [] [e x] [e' x'] _ I D. cbn in *.
    destruct I as [[F [z Ez]]|E]; [|injection E as <- <-; reflexivity].
    cbn in F, Ez. subst e x'. unfold cut_read in *. cbn [fst snd] in *.
    destruct (first_stop stop x) as [k|] eqn:S.
    + rewrite (first_stop_app _ _ _ _ S). reflexivity.
    + discriminate D.
  - intros [] [] x _ _. reflexivity.
  - intros [] [e x] En. cbn in *. subst e. unfold cut_read. cbn [fst snd].
    destruct (first_stop stop x); discriminate.
Qed.

Theorem well_behaved_not_agree :
  exists stop1 stop2, WellBehaved (cut_reader stop1) /\ WellBehaved (cut_reader stop2) /\
    ~ Agree (cut_reader stop1) (cut_reader stop2) (fun e => e) (fun x => x) (fun a b => a = b).
Proof.
  exists (fun _ => true), (Nat.eqb 0).
  split; [apply cut_well_behaved|]. split; [apply cut_well_behaved|]. intros A.
  specialize (A tt (false, [1; 0]) eq_refl eq_refl). cbn in A. discriminate A.
Qed.

(** ** Message readers: one request off the front of a carrier *)
Inductive mres (Q A : Type) := MAcc (q : Q) (rest : list A) (close : bool) | MRej | MMore.
Arguments MAcc {Q A}. Arguments MRej {Q A}. Arguments MMore {Q A}.

Definition mreader (Q A : Type) := list A -> mres Q A.

(** The requests a receiver takes from one connection, one after the
    other, until it rejects, waits, or closes after a request. *)
Fixpoint mstream {Q A} (mr : mreader Q A) (fuel : nat) (x : list A) : list Q :=
  match fuel with
  | 0 => []
  | S f =>
      match mr x with
      | MAcc q rest c => q :: (if c then [] else mstream mr f rest)
      | _ => []
      end
  end.

Definition comparable {X Y} (R : X -> Y -> Prop) (l1 : list X) (l2 : list Y) : Prop :=
  prefix_by R l1 l2 \/ prefix_by (fun b a => R a b) l2 l1.

Lemma prefix_by_cons {X Y} (R : X -> Y -> Prop) a b l1 l2 :
  R a b -> prefix_by R l1 l2 -> prefix_by R (a :: l1) (b :: l2).
Proof. intros H (k & Hk & F). exists (S k). split; [cbn; lia|]. cbn. constructor; assumption. Qed.

Lemma comparable_cons {X Y} (R : X -> Y -> Prop) a b l1 l2 :
  R a b -> comparable R l1 l2 -> comparable R (a :: l1) (b :: l2).
Proof.
  intros H [P|P]; [left|right]; apply prefix_by_cons; assumption.
Qed.

(** Two message readers agree on boundaries when, whenever both accept
    from the same carrier, they take related requests and leave the same
    remainder. *)
Definition BoundaryAgree {Q1 Q2 A} (R : Q1 -> Q2 -> Prop) (mr1 : mreader Q1 A) (mr2 : mreader Q2 A) : Prop :=
  forall x q1 r1 c1 q2 r2 c2, mr1 x = MAcc q1 r1 c1 -> mr2 x = MAcc q2 r2 c2 -> R q1 q2 /\ r1 = r2.

Theorem mstream_comparable {Q1 Q2 A} (R : Q1 -> Q2 -> Prop) (mr1 : mreader Q1 A) (mr2 : mreader Q2 A) :
  BoundaryAgree R mr1 mr2 -> forall fuel x, comparable R (mstream mr1 fuel x) (mstream mr2 fuel x).
Proof.
  intros B. induction fuel as [|f IH]; intros x; [left; apply prefix_by_nil|].
  cbn [mstream].
  destruct (mr1 x) as [q1 r1 c1| |] eqn:E1; [|left; apply prefix_by_nil|left; apply prefix_by_nil].
  destruct (mr2 x) as [q2 r2 c2| |] eqn:E2; [|right; apply prefix_by_nil|right; apply prefix_by_nil].
  destruct (B _ _ _ _ _ _ _ E1 E2) as [Hq <-].
  apply comparable_cons; [exact Hq|].
  destruct c1, c2; [left; apply prefix_by_nil|left; apply prefix_by_nil|right; apply prefix_by_nil|apply IH].
Qed.

(** ** Message readers as [Observe] readers

    The observation of an accepted request is the request, how many
    symbols it took and whether the connection closes after it; at the
    end of the carrier a reader still asking for more reports an
    incomplete message. *)
Inductive mobs (Q : Type) := MoAcc (q : Q) (took : nat) (close : bool) | MoRej | MoInc | MoMore.
Arguments MoAcc {Q}. Arguments MoRej {Q}. Arguments MoInc {Q}. Arguments MoMore {Q}.

Definition mr_read {Q A} (mr : mreader Q A) (_ : unit) (i : bool * list A) : mobs Q :=
  match mr (snd i) with
  | MAcc q r c => MoAcc q (length (snd i) - length r) c
  | MRej => MoRej
  | MMore => if fst i then MoInc else MoMore
  end.

Definition mr_state {Q} (o : mobs Q) : ostate := match o with MoMore => WaitSelf | _ => Decided end.

Definition mr_reader {Q A} (mr : mreader Q A) : reader :=
  mkReader unit (bool * list A) (mobs Q) (mobs Q) (fun _ _ => True) sle fst (mr_read mr) mr_state (fun o => o).

(** It takes a prefix of the carrier. *)
Definition mr_suffix {Q A} (mr : mreader Q A) : Prop :=
  forall x q r c, mr x = MAcc q r c -> exists p, x = p ++ r.

(** Its decisions survive more input: the HTTP/1.1 instance is
    [Prefix.spec_prefix_accept] and [Prefix.spec_prefix_reject]. *)
Definition mr_stable {Q A} (mr : mreader Q A) : Prop :=
  (forall x z q r c, mr x = MAcc q r c -> mr (x ++ z) = MAcc q (r ++ z) c) /\
  (forall x z, mr x = MRej -> mr (x ++ z) = MRej).

Lemma took_app {A} (x z r : list A) : length (x ++ z) - length (r ++ z) = length x - length r.
Proof. rewrite !length_app. lia. Qed.

Theorem mr_well_behaved {Q A} (mr : mreader Q A) : mr_stable mr -> WellBehaved (mr_reader mr).
Proof.
  intros [SA SR].
  split; [split; [intros; exact I|split; [intros; exact I|split; [exact sle_refl|exact sle_trans]]]|].
  split; [intros o1 o2 E; cbn in E; subst; reflexivity|].
  split; [|split].
  - intros [] [] [e x] [e' x'] _ I D. cbn in *.
    destruct I as [[F [z Ez]]|E]; [|injection E as <- <-; reflexivity].
    cbn in F, Ez. subst e x'. unfold mr_read in *. cbn [fst snd] in *.
    destruct (mr x) as [q r c| |] eqn:S.
    + rewrite (SA _ _ _ _ _ S), took_app. reflexivity.
    + rewrite (SR _ _ S). reflexivity.
    + discriminate D.
  - intros [] [] x _ _. reflexivity.
  - intros [] [e x] En. cbn in *. subst e. unfold mr_read. cbn [fst snd].
    destruct (mr x); discriminate.
Qed.

Lemma skipn_len_app {A} (p s : list A) : skipn (length p) (p ++ s) = s.
Proof. induction p; cbn; auto. Qed.

Theorem stable_of_well_behaved {Q A} (mr : mreader Q A) :
  mr_suffix mr -> WellBehaved (mr_reader mr) -> mr_stable mr.
Proof.
  intros Sx (_ & _ & S & _). split.
  - intros x z q r c E.
    assert (L : sle (false, x) (false, x ++ z)) by (left; split; [reflexivity|exists z; reflexivity]).
    specialize (S tt tt (false, x) (false, x ++ z) I L). cbn in S. unfold mr_read in S. cbn [fst snd] in S.
    rewrite E in S. specialize (S eq_refl).
    destruct (mr (x ++ z)) as [q' r' c'| |] eqn:E'; try discriminate S.
    injection S as -> Ht ->.
    destruct (Sx _ _ _ _ E) as [p ->]. destruct (Sx _ _ _ _ E') as [p' Hp'].
    assert (Lp : length p' = length p).
    { rewrite Hp' in Ht. rewrite !length_app in Ht. lia. }
    assert (R : r' = r ++ z).
    { rewrite <- (skipn_len_app p' r'), <- Hp', Lp, <- app_assoc, skipn_len_app. reflexivity. }
    rewrite R. reflexivity.
  - intros x z E.
    assert (L : sle (false, x) (false, x ++ z)) by (left; split; [reflexivity|exists z; reflexivity]).
    specialize (S tt tt (false, x) (false, x ++ z) I L). cbn in S. unfold mr_read in S. cbn [fst snd] in S.
    rewrite E in S. specialize (S eq_refl).
    destruct (mr (x ++ z)); try discriminate S. reflexivity.
Qed.
