(** * FS-I-A, FS04: readings of a repaid HTTP/2 window

    RFC 9113 §6.9.2 names one way out of a negative window: the sender
    "MUST NOT send new flow-controlled frames until it receives
    WINDOW_UPDATE frames that cause the flow-control window to become
    positive".  The default reading of this project
    ([HFH2DebtHistory.strict]) also lets a SETTINGS change repay the debt
    ([HFH2DebtHistory.settings_repay]).  This file puts the literal text
    next to it.

    A debt belongs to one window.  Only a WINDOW_UPDATE for that window
    can end it: one for another stream, or for the connection, does not
    ([other_update]), and a stream in debt sends no DATA before it has
    had one of its own ([literal_waits], FS-F01).

    The text leaves open what an update does that arrives when SETTINGS
    has already made the window positive.  Both answers are here:

    - [literal]: the sender has had an update for the window, and the
      window is positive after it.  This is the candidate W-literal;
    - [caused]: the update itself has to take the window from zero or
      below to above zero.  A window that SETTINGS made positive is then
      not freed by any update until it has fallen again.  It is kept as
      the boundary of the text, and is not a candidate of its own.

    What is proved.

    - [caused_literal], [literal_strict]: each history of [caused] is one
      of [literal], and each of [literal] one of the default reading;
    - [literal_apart], [caused_apart]: both inclusions are proper;
    - [others_apart]: after SETTINGS repaid the debt, an update for
      another stream or for the connection does not let the stream go on;
    - [three_nested]: the literal reading, the default one and the lenient
      one are nested, and both inclusions are proper.

    No axiom. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import Bytes HFH2StateFlow HFH2Credit HFH2FlowHistory HFH2DebtHistory.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Goal Selector "!".

(** Does event [e] end a debt of window [i]?  [c0] and [c] are its balances
    before and after.  With [held] an update counts also when the window
    was positive already. *)
Definition repays (held : bool) (i : nat) (e : event) (c0 c : Z) : bool :=
  match e with Increase j _ => Nat.eqb j i && (0 <? c) && (held || (c0 <=? 0)) | _ => false end.
Definition ltrack held (m : marks) w e u : marks := fun i => (credit u i <? 0) || (m i && negb (repays held i e (credit w i) (credit u i))).

(** An update for another window leaves the debt as it was. *)
Theorem other_update held m w i j n u : i <> j -> m i = true -> ltrack held m w (Increase j n) u i = true.
Proof.
  intros N M. unfold ltrack, repays. replace (Nat.eqb j i) with false by (symmetry; apply Nat.eqb_neq; congruence). rewrite M. apply orb_true_r.
Qed.
(** The connection is window 0, and a stream is never 0. *)
Corollary connection_update held m w i n u : m (S i) = true -> ltrack held m w (Increase 0 n) u (S i) = true.
Proof. apply other_update. discriminate. Qed.

Section Interval.
Variable live : list nat.
Section Reading.
Variable held : bool.
Inductive reading (w : windows) (old : Z) (m : marks) : list event -> windows -> Z -> marks -> Prop :=
| L_done : reading w old m [] w old m
| L_then e u mid rest v new n :
    permitted m e -> step live w old e u mid ->
    reading u mid (ltrack held m w e u) rest v new n ->
    reading w old m (e :: rest) v new n.
Lemma reading_first w old m e rest v new n : reading w old m (e :: rest) v new n ->
  permitted m e /\ exists u mid, step live w old e u mid /\ reading u mid (ltrack held m w e u) rest v new n.
Proof. intros H. inversion H as [|x u mid r v' new' n' P S R]; subst. split; [exact P|]. exists u, mid. split; [exact S|exact R]. Qed.

(** Without an update of its own, a stream in debt sends nothing. *)
Theorem reading_waits w old m es v new n i : reading w old m es v new n -> m i = true ->
  (forall k, ~ In (Increase i k) es) -> forall pl fin, ~ In (Payload i pl fin) es.
Proof.
  intros H. induction H as [w old m|w old m e u mid rest v new n P S H IH]; intros M N pl fin I; [exact I|].
  destruct I as [->|I]; [cbn in P; congruence|]. refine (IH _ (fun k J => N k (or_intror J)) pl fin I).
  unfold ltrack. rewrite M. replace (repays held i e (credit w i) (credit u i)) with false; [apply orb_true_r|].
  destruct e as [j k| |]; try reflexivity. cbn [repays]. destruct (Nat.eqb j i) eqn:E; [|reflexivity]. apply Nat.eqb_eq in E. subst j. destruct (N k (or_introl eq_refl)).
Qed.
End Reading.
Definition literal := reading true.
Definition caused := reading false.
Corollary literal_waits w old m es v new n i : literal w old m es v new n -> m i = true ->
  (forall k, ~ In (Increase i k) es) -> forall pl fin, ~ In (Payload i pl fin) es.
Proof. apply reading_waits. Qed.

Definition covers (l m : marks) := forall i, m i = true -> l i = true.
Lemma covers_permitted l m e : covers l m -> permitted l e -> permitted m e.
Proof. intros C P. destruct e as [| |i pl fin]; cbn in *; auto. destruct (m i) eqn:E; [rewrite (C _ E) in P; discriminate P|reflexivity]. Qed.

(** The debt of the default reading lasts no longer. *)
Lemma covers_track held l m w e u : covers l m -> covers (ltrack held l w e u) (track m u).
Proof.
  intros C i H. unfold track in H. apply owes_true in H as [N|[Z B]]; unfold ltrack.
  - apply Z.ltb_lt in N. now rewrite N.
  - rewrite Z, (C _ B). destruct e; try reflexivity. cbn [repays]. change (0 <? 0) with false. rewrite andb_false_r. reflexivity.
Qed.
Lemma reading_in held l m w old es v new n : covers l m -> reading held w old l es v new n -> exists k, strict live w old m es v new k.
Proof.
  intros C H. revert m C. induction H as [w old l|w old l e u mid rest v new n P S H IH]; intros m C.
  - exists m. constructor.
  - destruct (IH (track m u) (covers_track _ _ _ _ _ _ C)) as (k & K). exists k. econstructor; [exact (covers_permitted _ _ _ C P)|exact S|exact K].
Qed.
Theorem literal_strict w old m es v new n : literal w old m es v new n -> exists k, strict live w old m es v new k.
Proof. apply reading_in. intros i H. exact H. Qed.
Corollary literal_history w old m es v new n : literal w old m es v new n -> history live w old es v new.
Proof. intros H. destruct (literal_strict _ _ _ _ _ _ _ H) as (k & K). exact (strict_history _ _ _ _ _ _ _ _ K). Qed.

(** The debt of [literal] lasts no longer than that of [caused]. *)
Lemma covers_held l m w e u : covers l m -> covers (ltrack false l w e u) (ltrack true m w e u).
Proof.
  intros C i H. unfold ltrack in *. apply orb_true_iff in H as [H|H]; [now rewrite H|]. apply andb_true_iff in H as [M R]. rewrite (C _ M).
  destruct e as [j k| |]; try (apply orb_true_r). cbn [repays orb] in *. rewrite andb_true_r in R. apply negb_true_iff in R. rewrite R. apply orb_true_r.
Qed.
Lemma caused_in l m w old es v new n : covers l m -> caused w old l es v new n -> exists k, literal w old m es v new k.
Proof.
  intros C H. revert m C. induction H as [w old l|w old l e u mid rest v new n P S H IH]; intros m C.
  - exists m. constructor.
  - destruct (IH _ (covers_held _ _ w e u C)) as (k & K). exists k. econstructor; [exact (covers_permitted _ _ _ C P)|exact S|exact K].
Qed.
Theorem caused_literal w old m es v new n : caused w old m es v new n -> exists k, literal w old m es v new k.
Proof. apply caused_in. intros i H. exact H. Qed.
End Interval.

Definition allows (r : list nat -> windows -> Z -> marks -> list event -> windows -> Z -> marks -> Prop) (es : list event) : Prop :=
  exists v new n, r [1%nat;3%nat] two 5 clear es v new n.
Local Ltac next H := apply reading_first in H as (?P & ?u & ?o & ?St & H); match goal with X : step _ _ _ _ _ _ |- _ => apply step_after in X; vm_compute in X; injection X as -> -> end.
Local Ltac stuck H := apply reading_first in H as (?P & _); match goal with X : permitted _ _ |- _ => vm_compute in X; discriminate X end.
Local Ltac runs := repeat (econstructor; [first [exact I|vm_compute; reflexivity]|apply (stepb_iff _ _ _ _ _ _); split; reflexivity|]); constructor.

(** SETTINGS takes the window below zero and back above it, and the sender
    goes on with two octets: the default reading has it, the literal one
    waits for a WINDOW_UPDATE. *)
Definition last_two : event := Payload 1 [x00;x00] true.
Definition back : list event := [Resize 0; Resize 5; last_two].
Theorem literal_apart : acceptable [1%nat;3%nat] two 5 clear back /\ ~ allows literal back.
Proof.
  split.
  - destruct (audit [1%nat;3%nat] two 5 clear back) as [r|] eqn:A; [|vm_compute in A; discriminate A].
    destruct r as [[v new] n]. exists v, new, n. apply audit_iff. exact A.
  - intros (v & new & n & H). unfold back, literal in H. next H. next H. stuck H.
Qed.
(** An update between the two: for stream 3 or for the connection it
    changes nothing, for stream 1 it frees the stream. *)
Definition back_then (j : nat) : list event := [Resize 0; Resize 5; Increase j 1; last_two].
Theorem others_apart : ~ allows literal (back_then 3) /\ ~ allows literal (back_then 0) /\ allows literal (back_then 1) /\
  forall j, In j [0;1;3]%nat -> acceptable [1%nat;3%nat] two 5 clear (back_then j).
Proof.
  split; [|split; [|split]].
  - intros (v & new & n & H). unfold back_then, literal in H. next H. next H. next H. stuck H.
  - intros (v & new & n & H). unfold back_then, literal in H. next H. next H. next H. stuck H.
  - unfold allows, literal, back_then. do 3 eexists. runs.
  - intros j I. assert (V : verdict (back_then j) = true) by (destruct I as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity).
    unfold verdict in V. destruct (audit [1%nat;3%nat] two 5 clear (back_then j)) as [r|] eqn:A; [|discriminate V].
    destruct r as [[v new] n]. exists v, new, n. apply audit_iff. exact A.
Qed.
(** The window was positive when the update for stream 1 came: this is
    where the two answers part. *)
Theorem caused_apart : allows literal (back_then 1) /\ ~ allows caused (back_then 1).
Proof.
  split; [exact (proj1 (proj2 (proj2 others_apart)))|].
  intros (v & new & n & H). unfold back_then, caused in H. next H. next H. next H. stuck H.
Qed.

(** From the same start: literal within default within lenient, neither
    step an equality. *)
Theorem three_nested :
  (forall live w old m es v new n, literal live w old m es v new n -> acceptable live w old m es) /\
  (forall live w old m es, acceptable live w old m es -> exists v new, history live w old es v new) /\
  (exists es, acceptable [1%nat;3%nat] two 5 clear es /\ ~ allows literal es) /\
  (exists es, (exists v new, history [1%nat;3%nat] two 5 es v new) /\ ~ acceptable [1%nat;3%nat] two 5 clear es).
Proof.
  split; [|split; [|split]].
  - intros live w old m es v new n H. destruct (literal_strict _ _ _ _ _ _ _ _ H) as (k & K). exists v, new, k. exact K.
  - intros live w old m es (v & new & n & H). exists v, new. exact (strict_history _ _ _ _ _ _ _ _ H).
  - exists back. exact literal_apart.
  - exists [Resize 0; Increase 1 3; finish]. destruct readings_differ as [(v & H) N]. split; [exists v, 0; exact H|exact N].
Qed.
