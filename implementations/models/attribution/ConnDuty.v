(** * DELTA-IV (B3): what an implementation has to prove, and what it gets

    The duties of this stage in one record, with no implementation in it.
    [Duties]: of a system with states, for one connection between a proxy and
    a server:
    - [du_keeps]: from the first state on, what a state shows ([ConnBook.snap]), and that a
      step keeps the duties of [ConnBook.Good] and [ConnBook.Move];
    - [du_cuts]: the two lines are cut the same as far as each was read
      ([LineDuty.fit_duties] splits this into three);
    - [du_takes], [du_for], [du_none]: the records of the program itself, of
      what it used for which request and what was made for which, are those
      that the state shows.

    - [impl_conn] (B3-09): then at each state the side of SD 2.1 that the
      program's own records give is the side of a history of [crun], and
      there is no desync on it;
    - [impl_registers], [impl_safe] (B3-07): and in an intermediary with such
      connections the clause [rg_up] of [TRLinkReal.Registers] is no more a
      duty.  What is left is of the side towards the client, and of what was
      sent and taken for what.  These are kept as they are in SD 2.1, and
      nothing here says that they hold.
    [Duties] alone does not give [impl_conn].  An implementation has two
    things to prove:
    - the record [Duties];
    - that each state it speaks of has a run ([ConnBook.runs]): it is reached
      from a state that shows nothing, by steps that stay among the states
      spoken of.  No field of [Duties] says this, and for a [reach] that is a
      condition on states, and not made by steps, it can fail.  For nginx + nginx it
      is proved in implementations/conn/.
    With both, no reachable state has a desync on the connection.
    These are enough; that each is needed is not said.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRDesync TRUnits TRSpots TRRelay TRLink TRLinkReal.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe ConnEngine ConnBook ConnReal.
Import ListNotations.
Set Default Goal Selector "!".

Lemma safe_same {L X} (r s : side L X) : Same_side r s -> ~ Desync_on s -> ~ Desync_on r.
Proof.
  intros (W & _) N D. apply N. revert D. unfold Desync_on, Spot_desync. rewrite !desync_u_is. intros [D|([l|x] & p & n & T & U)].
  - left. exact (desync_more _ _ (acts_within _ _ W) D).
  - right. exists (inl l), p, n. split; [exact (wi_took _ _ W _ _ _ T)|exact (wi_unsent _ _ W _ _ U)].
  - destruct T.
Qed.

(** ** One connection *)
Record Duties (St : Type) (reach : St -> Prop) (step : St -> St -> Prop) (view : St -> snap -> Prop)
  (takes_ : St -> unit -> nat -> nat -> Prop) (for_ : St -> unit -> nat -> bool * nat -> Prop) (none_ : St -> unit -> nat -> Prop) : Prop := mkDuties {
  du_keeps : forall j j' s, reach j -> view j s -> step j j' -> reach j' -> view j' s \/ exists s', view j' s' /\ Good s' /\ Move s s';
  du_cuts : forall j s, reach j -> view j s -> cuts_ok s;
  du_takes : forall j s, reach j -> view j s -> forall m n, takes_ j tt m n <-> used_at s tt m n;
  du_for : forall j s, reach j -> view j s -> forall m q, for_ j tt m q <-> made_at s tt m q;
  du_none : forall j, reach j -> forall m, ~ none_ j tt m }.
Section Impl.
Variables (St : Type) (reach : St -> Prop) (step : St -> St -> Prop) (view : St -> snap -> Prop).
Variables (takes_ : St -> unit -> nat -> nat -> Prop) (for_ : St -> unit -> nat -> bool * nat -> Prop) (none_ : St -> unit -> nat -> Prop).
Hypothesis D : Duties St reach step view takes_ for_ none_.
Definition impl_side (j : St) (g : snap) : side bool unit := own_side g (takes_ j) (for_ j) (none_ j).
Lemma runs_reach j : runs St reach step view j -> reach j. Proof. now intros []. Qed.
Theorem impl_conn j : runs St reach step view j -> exists t g, crun turned made_once t /\ shows t g /\ view j g /\ Same_side (impl_side j g) (conn_side (px t) (sc t)) /\ ~ Desync_on (impl_side j g).
Proof.
  intros Ru. pose proof (runs_reach j Ru) as Re. destruct (book_run St reach step view (du_keeps _ _ _ _ _ _ _ D) j Ru) as (t & g & R & Sh & V). exists t, g. do 3 (split; [assumption|]).
  pose proof (du_cuts _ _ _ _ _ _ _ D j g Re V) as C. assert (S : Same_side (impl_side j g) (conn_side (px t) (sc t))); [|split; [exact S|exact (safe_same _ _ S (proj2 (book_safe t g R Sh C)))]].
  exact (side_from g _ _ _ (du_takes _ _ _ _ _ _ _ D j g Re V) (du_for _ _ _ _ _ _ _ D j g Re V) (du_none _ _ _ _ _ _ _ D j Re) t R Sh (shows_lines _ _ Sh C true)).
Qed.
End Impl.

(** ** An intermediary with such connections *)
Section Link.
Variable a : engine.
Hypothesis La : Lawful a.
Local Abbreviation b := (conn_engine turned made_once).
Variables (t : list (jev a b)) (r : real a b).
Hypothesis R : JRun a b t.
Hypothesis G : g_good a (dn a b t).
(** Each connection has the side of a history that is among the link's. *)
Hypothesis Up : forall c, Same_side (r_up r c) (side_of (ups a b c t)).
Hypotheses (Dn : Same_side (r_dn r) (g_side a (dn a b t))) (Sent : forall c j o, r_sent r c j o <-> snt_ a b t c j o)
  (Kn : On_record a b t) (Tk : forall x p c y p', r_took r x p c y p' -> drew_ a b t x p c y p').
Theorem impl_registers : Registers a b t r.
Proof. constructor; auto. Qed.
Theorem impl_safe : (forall c l, line_ok (px (ups a b c t)) (sc (ups a b c t)) l) -> ~ Desync_on (r_dn r) -> ~ misdrawn a turned made_once t -> ~ Real_desync a b r.
Proof.
  intros K Nd Nm. apply (registered_safe a b t r impl_registers). intros H. apply (upstream_once a turned made_once La turned_orderly t R G made_begun made_gives_once) in H as [H|[(c & l & H)|H]]; [exact (safe_same _ _ (conj (proj2 Dn) (proj1 Dn)) Nd H)| |exact (Nm H)].
  pose proof (sound_marks _ _ (crun_sound _ _ turned_orderly _ (up_run a turned made_once turned_orderly t R c))) as [Lq Ls]. pose proof (K c l) as F. unfold line_ok in F. apply fit_is in F; [exact (F H)|]. destruct l; assumption.
Qed.
End Link.
