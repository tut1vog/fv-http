(** * SD-TR-I: what an observation settles about an execution (TR05)

    Security is a property of the execution: [OK] (no transaction has gone
    wrong so far) and [St] (nothing begun is still owed).  A verdict is what
    an observation settles about it.  [E] are the executions, [Dom] those of
    the system studied, [see] the observation of an execution.  [Compat o]
    are the executions of the domain that look like [o]; no execution is
    left out of them for being wrong.

    | [Safe o]    | some execution looks like [o], and all that do are OK and settled |
    | [Viol o]    | some does, and none that does is OK |
    | [Gap o]     | some does, and neither holds |
    | [Invalid o] | none does |

    - [verdicts_apart]; [verdicts_all] for an observation that can be
      classified (no claim that it can in general);
    - [actual], [safe_actual], [viol_actual]: an execution is among those
      that look like its own observation, so a verdict speaks about it;
    - [safe_mono], [viol_mono]: more evidence, or fewer executions, never
      turns a settled verdict round while some execution is left;
    - [pending_gap], [blind_gap]: the two ways to show a gap: all are OK and
      unfinished, or two reachable executions look alike and differ;
    - [enough], [enough_only]: an observation settles every execution if
      and only if executions that look alike have the same label;
    - [safe_upto], [viol_upto]: to prove a verdict it is enough to look at
      any larger set of executions;
    - [safe_maximal], [viol_maximal]: a sound judge that sees only [o] says
      no more than this.  The same shape as [ESObs.ks_maximal], there for
      one retry decision. *)
From Stdlib Require Import Bool Setoid.

Section Verdicts.
Context {E O : Type}.
Variables (Dom : E -> Prop) (OK St : E -> Prop) (see : E -> O).

Definition Compat (o : O) (e : E) : Prop := Dom e /\ see e = o.
Definition Some_ (o : O) : Prop := exists e, Compat o e.
Definition Safe (o : O) : Prop := Some_ o /\ forall e, Compat o e -> OK e /\ St e.
Definition Viol (o : O) : Prop := Some_ o /\ forall e, Compat o e -> ~ OK e.
Definition Gap (o : O) : Prop := Some_ o /\ ~ Safe o /\ ~ Viol o.
Definition Invalid (o : O) : Prop := ~ Some_ o.
(** Two kinds of gap. *)
Definition Pending (o : O) : Prop := Some_ o /\ forall e, Compat o e -> OK e /\ ~ St e.
Definition Blind (o : O) : Prop := (exists e, Compat o e /\ OK e /\ St e) /\ exists e, Compat o e /\ ~ OK e.

Theorem verdicts_apart o : ~ (Safe o /\ Viol o) /\ ~ (Safe o /\ Gap o) /\ ~ (Viol o /\ Gap o) /\ ~ (Invalid o /\ (Safe o \/ Viol o \/ Gap o)).
Proof.
  unfold Gap, Invalid. split; [|unfold Safe, Viol; tauto]. intros [[(e & C) S] [_ V]]. exact (V e C (proj1 (S e C))).
Qed.
Theorem verdicts_all o : {Some_ o} + {~ Some_ o} -> {Safe o} + {~ Safe o} -> {Viol o} + {~ Viol o} -> Safe o \/ Viol o \/ Gap o \/ Invalid o.
Proof. unfold Gap, Invalid. tauto. Qed.

Theorem actual e : Dom e -> Compat (see e) e.
Proof. now split. Qed.
Theorem safe_actual e : Dom e -> Safe (see e) -> OK e /\ St e.
Proof. intros D [_ S]. exact (S e (actual e D)). Qed.
Theorem viol_actual e : Dom e -> Viol (see e) -> ~ OK e.
Proof. intros D [_ V]. exact (V e (actual e D)). Qed.

Theorem pending_gap o : Pending o -> Gap o.
Proof.
  intros [(e & C) P]. split; [exists e; exact C|]. destruct (P e C) as [K N]. split; [intros [_ S]; exact (N (proj2 (S e C)))|intros [_ V]; exact (V e C K)].
Qed.
Theorem blind_gap o : Blind o -> Gap o.
Proof.
  intros [(e & C & K & _) (f & D & N)]. split; [exists e; exact C|]. split; [intros [_ S]; exact (N (proj1 (S f D)))|intros [_ V]; exact (V e C K)].
Qed.
Theorem blind_pair e f : Dom e -> Dom f -> see e = see f -> OK e -> St e -> ~ OK f -> Gap (see e).
Proof. intros D D' Q K S N. apply blind_gap. split; [exists e|exists f]; repeat split; auto. Qed.

(** A larger set of executions will do. *)
Theorem safe_upto (A : E -> Prop) o : Some_ o -> (forall e, Compat o e -> A e) -> (forall e, A e -> OK e /\ St e) -> Safe o.
Proof. intros S I H. split; auto. Qed.
Theorem viol_upto (A : E -> Prop) o : Some_ o -> (forall e, Compat o e -> A e) -> (forall e, A e -> ~ OK e) -> Viol o.
Proof. intros S I H. split; [exact S|]. intros e C. exact (H e (I e C)). Qed.

(** No sound judge of the same observation says more. *)
Theorem safe_maximal (J : O -> Prop) : (forall e, Dom e -> J (see e) -> OK e /\ St e) -> forall o, Some_ o -> J o -> Safe o.
Proof. intros H o S Jo. split; [exact S|]. intros e [D <-]. exact (H e D Jo). Qed.
Theorem viol_maximal (J : O -> Prop) : (forall e, Dom e -> J (see e) -> ~ OK e) -> forall o, Some_ o -> J o -> Viol o.
Proof. intros H o S Jo. split; [exact S|]. intros e [D <-]. exact (H e D Jo). Qed.

(** ** When the observation is enough *)
Definition alike (e f : E) : Prop := (OK e <-> OK f) /\ (St e <-> St f).
Definition Enough : Prop := forall e f, Dom e -> Dom f -> see e = see f -> alike e f.
Theorem enough e : Enough -> Dom e -> (Safe (see e) <-> OK e /\ St e) /\ (Viol (see e) <-> ~ OK e) /\ (Pending (see e) <-> OK e /\ ~ St e).
Proof.
  intros H D. assert (S : Some_ (see e)) by (exists e; exact (actual e D)).
  assert (A : forall f, Compat (see e) f -> alike e f) by (intros f [Df Q]; now apply H).
  split; [|split]; (split; [intros [_ X]; exact (X e (actual e D))|intros X; split; [exact S|intros f C; destruct (A f C); tauto]]).
Qed.
(** A judge of all executions, one relation or function of the observation,
    exists only then. *)
Theorem enough_only (J K : O -> Prop) : (forall e, Dom e -> (J (see e) <-> OK e)) -> (forall e, Dom e -> (K (see e) <-> St e)) -> Enough.
Proof. intros HJ HK e f D D' Q. split; [rewrite <- (HJ e D), <- (HJ f D'), Q|rewrite <- (HK e D), <- (HK f D'), Q]; reflexivity. Qed.
Theorem blind_no_judge e f : Dom e -> Dom f -> see e = see f -> OK e -> ~ OK f -> ~ exists J : O -> Prop, forall e, Dom e -> (J (see e) <-> OK e).
Proof. intros D D' Q K N (J & H). apply N, (H f D'). rewrite <- Q. now apply (H e D). Qed.
End Verdicts.

(** ** More evidence at the same moment
    [less] forgets part of what [see] shows, and [Dom'] may be a domain
    about which more is known. *)
Section Mono.
Context {E O O' : Type}.
Variables (Dom Dom' : E -> Prop) (OK St : E -> Prop) (see : E -> O) (less : O -> O').
Hypothesis Sub : forall e, Dom' e -> Dom e.
Theorem safe_mono o : Some_ Dom' see o -> Safe Dom OK St (fun e => less (see e)) (less o) -> Safe Dom' OK St see o.
Proof. intros S [_ H]. split; [exact S|]. intros e [D <-]. apply H. split; [exact (Sub e D)|reflexivity]. Qed.
Theorem viol_mono o : Some_ Dom' see o -> Viol Dom OK (fun e => less (see e)) (less o) -> Viol Dom' OK see o.
Proof. intros S [_ H]. split; [exact S|]. intros e [D <-]. apply H. split; [exact (Sub e D)|reflexivity]. Qed.
End Mono.
