(** * SD-II-T-II, T24: the attribution matrix on HCC-X1

    Requests on keys 1 and 3 (instances 1 and 2), responses written as
    instances 7 (for key 1) and 8 (for key 3), in the reverse order; all
    exchanges over on both sides.  Views are optional numbers as in
    [XStream].  The seven rows of the review's minimal matrix:

    | behaviour                                          | HCC-X1 | theorem      |
    | different contents, correct attribution            | Safe   | [m_diff_ok]  |
    | different contents, wrong attribution              | Viol   | [m_diff_bad] |
    | same contents, correct attribution                 | Safe   | [m_same_ok]  |
    | same contents, wrong attribution, delivery evident | Viol   | [m_same_bad] |
    | same contents, no delivery evidence                | Gap    | [m_same_nosrc] |
    | same instance, content changed                     | Viol, a change, not a misattribution | [m_changed] |
    | legal reverse completion (and in order)            | Safe   | [m_diff_ok], [m_inorder] |

    [x0_collapse]: the two histories of [XInst.x0_instance_gap] (same
    contents, one attribution correct, one wrong) give one HCC-X0
    observation and two HCC-X1 verdicts. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import XStream XOne.
From FvHttp Require XInst.
Import ListNotations.

Definition fin (_ : option nat) : bool := true.
Definition ends : list (nat * st) := [(1, Ended); (3, Ended)].

Definition o1 (w r : list (nat * nat * option nat)) (rr : list (nat * option nat * option nat)) : @obs (option nat) :=
  Obs (Dir [(1, 1, q1); (2, 3, q3)] [(1, Some 1, q1); (3, Some 2, q3)]) (Dir w rr) ends ends ends ends FromHF FromHF.

Definition wd := [(8, 3, r3); (7, 1, r1)].
Definition rsame := Some 30.
Definition ws := [(8, 3, rsame); (7, 1, rsame)].

Lemma lookup_ends k s : lookup ends k = Some s -> s = Ended /\ (k = 1 \/ k = 3).
Proof. intros L. apply lookup_in in L. cbn in L. destruct L as [E|[E|[]]]; injection E as <- <-; auto. Qed.

Ltac nd := cbn; repeat (apply NoDup_cons; [cbn; intuition discriminate|]); apply NoDup_nil.
Ltac stwf := split; [nd|intros k K; cbn in K |- *; intuition].
Ltac wf1 :=
  split; [unfold DirWF; nd|];
  split; [unfold DirWF; nd|];
  split; [intros a b A B; cbn in A, B;
          repeat (destruct A as [A|A]; [subst a|]); try contradiction;
          repeat (destruct B as [B|B]; [subst b|]); try contradiction; cbn; intros E _ _; first [reflexivity|discriminate E]|];
  split; [stwf|split; [stwf|split; stwf]].

(** No end conflict when the writer's record is [ends]. *)
Lemma noend (rl : list (nat * st)) : ~ EndConflict ends rl.
Proof. intros (k & s & _ & B & N). apply lookup_ends in B as (-> & _). exact (N eq_refl). Qed.

Ltac rin R := cbn in R; repeat (destruct R as [R|R]; [inversion R; subst; clear R|]); try contradiction; try discriminate.

Ltac noconf :=
  intros [C|[C|[C|C]]]; [| |exact (noend _ C)|exact (noend _ C)];
  (destruct C as [C|[C|[C|C]]];
  [ destruct C as (k & i & v & j & k' & v' & R & W & E & N); subst j; rin R; rin W; first [discriminate|exact (N eq_refl)]
  | destruct C as (k & i & v & v' & R & W & N); rin R; rin W; apply N; apply vok_refl
  | destruct C as (k & i & v & R & N); rin R; apply N; cbn; intuition
  | destruct C as (k & v & R & A); rin R;
    first [ apply (A _ _ (or_introl eq_refl)); apply vok_refl | apply (A _ _ (or_intror (or_introl eq_refl))); apply vok_refl ] ]).

Ltac each := intros x X; cbn in X; repeat (destruct X as [<-|X]; [cbn; discriminate|]); destruct X.
Ltac closed1 := intros k K; cbn in K; destruct K as [<-|[<-|[]]]; eexists; split; reflexivity.
Ltac pick := cbn [o1 rsp r]; match goal with |- exists x, In x ?l /\ _ =>
  let rec go l := match l with ?a :: ?t => first [exists a; split; [cbn; tauto|split; reflexivity] | go t] end in go l end.
Ltac ev1 := split; [split; discriminate|]; split; [each|]; split; [each|]; split; split; each.
Ltac fin1 := unfold Finished; cbv zeta; split; [closed1|]; split; [closed1|]; split; [closed1|]; split; [closed1|];
  split; [intros k K; cbn in K; left; cbn; intuition|];
  intros k L; apply lookup_ends in L as (_ & [-> | ->]); pick.
Ltac complete1 := split; [ev1|fin1].

Ltac safe1 := split; [wf1|split; [noconf|complete1]].

Theorem m_diff_ok : Safe vok vfull fin (o1 wd wd [(3, Some 8, r3); (1, Some 7, r1)]).
Proof. safe1. Qed.

Theorem m_inorder : Safe vok vfull fin (o1 [(7, 1, r1); (8, 3, r3)] [(7, 1, r1); (8, 3, r3)] [(1, Some 7, r1); (3, Some 8, r3)]).
Proof. safe1. Qed.

Theorem m_diff_bad : Viol vok fin (o1 wd wd [(1, Some 8, r3); (3, Some 7, r1)]).
Proof.
  apply misattr_viol; [wf1|]. exists 1, 8, r3, 8, 3, r3. split; [cbn; auto|split; [cbn; auto|split; [reflexivity|discriminate]]].
Qed.

Theorem m_same_ok : Safe vok vfull fin (o1 ws ws [(3, Some 8, rsame); (1, Some 7, rsame)]).
Proof. safe1. Qed.

(** Same contents, exchanged, with delivery evidence: a violation, by
    the instance alone. *)
Theorem m_same_bad : Viol vok fin (o1 ws ws [(1, Some 8, rsame); (3, Some 7, rsame)]).
Proof.
  apply misattr_viol; [wf1|]. exists 1, 8, rsame, 8, 3, rsame. split; [cbn; auto|split; [cbn; auto|split; [reflexivity|discriminate]]].
Qed.

(** Same contents, no evidence of which instance was delivered: a gap,
    neither safe nor a violation. *)
Theorem m_same_nosrc : Gap vok vfull fin (o1 ws ws [(1, None, rsame); (3, None, rsame)]).
Proof.
  split; [wf1|split; [noconf|]].
  intros (E & _). destruct E as (_ & _ & S & _). exact (S (1, None, rsame) (or_introl eq_refl) eq_refl).
Qed.

(** The right instance for each key, stream 1's content changed: a
    violation that is a change, not a misattribution. *)
Theorem m_changed : Viol vok fin (o1 wd wd [(1, Some 7, r3); (3, Some 8, r1)]) /\
  Changed vok (rsp (o1 wd wd [(1, Some 7, r3); (3, Some 8, r1)])) /\ ~ Misattr (rsp (o1 wd wd [(1, Some 7, r3); (3, Some 8, r1)])).
Proof.
  assert (C : Changed vok (rsp (o1 wd wd [(1, Some 7, r3); (3, Some 8, r1)]))).
  { exists 1, 7, r3, r1. split; [cbn; auto|split; [cbn; auto|]]. intros E. specialize (E 21 23 eq_refl eq_refl). discriminate E. }
  split; [apply changed_viol; [wf1|exact C]|split; [exact C|]].
  intros (k & i & v & j & k' & v' & R & W & E & N). subst j. rin R; rin W; exact (N eq_refl).
Qed.

(** ** HCC-X0 cannot tell them apart; HCC-X1 can *)
Definition drop1 (o : @obs (option nat)) : @XStream.xobs (option nat) :=
  let f (x : nat * nat * option nat) := (snd (fst x), snd x) in
  let g (x : nat * option nat * option nat) := (fst (fst x), snd x) in
  XStream.XObs (map f (w (rqs o))) (map g (r (rqs o))) (map f (w (rsp o))) (map g (r (rsp o))) [].

Theorem x0_collapse :
  drop1 (o1 ws ws [(1, Some 8, rsame); (3, Some 7, rsame)]) = drop1 (o1 ws ws [(1, Some 7, rsame); (3, Some 8, rsame)]) /\
  Safe vok vfull fin (o1 ws ws [(1, Some 7, rsame); (3, Some 8, rsame)]) /\ Viol vok fin (o1 ws ws [(1, Some 8, rsame); (3, Some 7, rsame)]).
Proof. split; [reflexivity|split; [safe1|exact m_same_bad]]. Qed.

