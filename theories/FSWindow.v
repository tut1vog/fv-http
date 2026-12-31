(** * FS-I-A, FS04: three readings of a repaid HTTP/2 window

    RFC 9113 §6.9.2 names one way out of a negative window: the sender
    "MUST NOT send new flow-controlled frames until it receives
    WINDOW_UPDATE frames that cause the flow-control window to become
    positive".  The default reading of this project
    ([HFH2DebtHistory.strict]) also lets a SETTINGS change repay the debt
    ([HFH2DebtHistory.settings_repay]).  This file puts the literal text
    next to it, so that the three candidates can be told apart:

    - [literal]: only a WINDOW_UPDATE that leaves the window positive ends
      a debt;
    - [literal_strict]: every history of the literal reading is one of the
      default reading, and so ([strict_history]) of the lenient one;
    - [literal_apart]: a debt that SETTINGS made and SETTINGS repaid tells
      the literal reading from the default one, with data in the frame;
    - [three_nested]: the literal reading, the default one and the lenient
      one are nested, and both inclusions are proper.

    Nothing here says which reading RFC 9113 has: that is for the ruling.
    No axiom. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import Bytes HFH2StateFlow HFH2Credit HFH2FlowHistory HFH2DebtHistory.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Goal Selector "!".

(** The debt after event [e], with the balances [u] that [e] left. *)
Definition repays (e : event) (c : Z) : bool := match e with Increase _ _ => 0 <? c | _ => false end.
Definition ltrack (m : marks) e u : marks := fun i => (credit u i <? 0) || (m i && negb (repays e (credit u i))).

Section Interval.
Variable live : list nat.
Inductive literal (w : windows) (old : Z) (m : marks) : list event -> windows -> Z -> marks -> Prop :=
| L_done : literal w old m [] w old m
| L_then e u mid rest v new n :
    permitted m e -> step live w old e u mid ->
    literal u mid (ltrack m e u) rest v new n ->
    literal w old m (e :: rest) v new n.

(** The literal debt lasts at least as long. *)
Definition covers (l m : marks) := forall i, m i = true -> l i = true.
Lemma covers_track l m e u : covers l m -> covers (ltrack l e u) (track m u).
Proof.
  intros C i H. unfold track in H. apply owes_true in H as [N|[Z B]]; unfold ltrack.
  - apply Z.ltb_lt in N. now rewrite N.
  - rewrite Z, (C _ B). destruct e; reflexivity.
Qed.
Lemma literal_in l m w old es v new n : covers l m -> literal w old l es v new n -> exists k, strict live w old m es v new k.
Proof.
  intros C H. revert m C. induction H as [w old l|w old l e u mid rest v new n P S H IH]; intros m C.
  - exists m. constructor.
  - destruct (IH (track m u) (covers_track _ _ _ _ C)) as (k & K). exists k. econstructor; [|exact S|exact K].
    destruct e; cbn in *; auto. destruct (m id) eqn:E; [rewrite (C _ E) in P; discriminate P|reflexivity].
Qed.
Theorem literal_strict w old m es v new n : literal w old m es v new n -> exists k, strict live w old m es v new k.
Proof. apply literal_in. intros i H. exact H. Qed.
Corollary literal_history w old m es v new n : literal w old m es v new n -> history live w old es v new.
Proof. intros H. destruct (literal_strict _ _ _ _ _ _ _ H) as (k & K). exact (strict_history _ _ _ _ _ _ _ _ K). Qed.
Lemma literal_first w old m e rest v new n : literal w old m (e :: rest) v new n ->
  permitted m e /\ exists u mid, step live w old e u mid /\ literal u mid (ltrack m e u) rest v new n.
Proof. intros H. inversion H as [|x u mid r v' new' n' P S R]; subst. split; [exact P|]. exists u, mid. split; [exact S|exact R]. Qed.
End Interval.

(** SETTINGS takes the window below zero and back above it, and the sender
    goes on with two octets: the default reading has it, the literal one
    waits for a WINDOW_UPDATE. *)
Definition back : list event := [Resize 0; Resize 5; Payload 1 [x00;x00] true].
Theorem literal_apart : acceptable [1%nat;3%nat] two 5 clear back /\ ~ exists v new n, literal [1%nat;3%nat] two 5 clear back v new n.
Proof.
  split.
  - destruct (audit [1%nat;3%nat] two 5 clear back) as [r|] eqn:A; [|vm_compute in A; discriminate A].
    destruct r as [[v new] n]. exists v, new, n. apply audit_iff. exact A.
  - intros (v & new & n & H). unfold back in H.
    apply literal_first in H as (_ & u1 & o1 & S1 & H). apply step_after in S1. cbn [after] in S1. injection S1 as -> ->.
    apply literal_first in H as (_ & u2 & o2 & S2 & H). apply step_after in S2. cbn [after] in S2. injection S2 as -> ->.
    apply literal_first in H as (P & _). vm_compute in P. discriminate P.
Qed.

(** From the same start: literal within default within lenient, neither
    step an equality. *)
Theorem three_nested :
  (forall live w old m es v new n, literal live w old m es v new n -> acceptable live w old m es) /\
  (forall live w old m es, acceptable live w old m es -> exists v new, history live w old es v new) /\
  (exists es, acceptable [1%nat;3%nat] two 5 clear es /\ ~ exists v new n, literal [1%nat;3%nat] two 5 clear es v new n) /\
  (exists es, (exists v new, history [1%nat;3%nat] two 5 es v new) /\ ~ acceptable [1%nat;3%nat] two 5 clear es).
Proof.
  split; [|split; [|split]].
  - intros live w old m es v new n H. destruct (literal_strict _ _ _ _ _ _ _ _ H) as (k & K). exists v, new, k. exact K.
  - intros live w old m es (v & new & n & H). exists v, new. exact (strict_history _ _ _ _ _ _ _ _ H).
  - exists back. exact literal_apart.
  - exists [Resize 0; Increase 1 3; finish]. destruct readings_differ as [(v & H) N]. split; [exists v, 0; exact H|exact N].
Qed.
