(** * DELTA-I: putting a proxy and an origin on one connection

    A role model is a set of states, some of them initial, and steps.  To the
    outside it has ports.  A port says two things of a state: the octets it
    gave ([gives]), and whether a given supply covers all that it read
    ([covers]).  This is all that a composition may use of a model.

    [Joint] puts a client, a proxy and an origin together.  The conditions
    that belong to the environment are here and not in the models: a role
    reads what has arrived ([covers]), the network brings a front part of
    what was sent, and the client writes by a policy.  No condition speaks of
    the content of a message, of where one ends, or of what the two programs
    think of it.

    - [joint_order]: whatever the two roles are, if their ports are fit for a
      connection ([Fit]), then at each moment each of them has read a front
      part of what the other gave;
    - [joint_mono]: a composition with roles that begin in fewer states, or do less,
      has fewer executions.
    No implementation is named here.  No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes.
Import ListNotations.
Local Open Scope list_scope.

Definition starts (a b : bytes) : Prop := exists z, b = a ++ z.
Lemma starts_refl a : starts a a. Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma starts_app a b x : starts a b -> starts a (b ++ x). Proof. intros (z & ->). exists (z ++ x). symmetry. apply app_assoc. Qed.
Lemma starts_trans a b c : starts a b -> starts b c -> starts a c. Proof. intros (x & ->) (y & ->). exists (x ++ y). symmetry. apply app_assoc. Qed.

Record port (S : Type) := Port { covers : S -> bytes -> Prop; gives : S -> bytes }.
Arguments Port {S}. Arguments covers {S}. Arguments gives {S}.
Record origin := Origin { or_st : Type; or_init : or_st -> Prop; or_step : or_st -> or_st -> Prop; or_down : port or_st }.
Record proxy := Proxy { px_st : Type; px_init : px_st -> Prop; px_step : px_st -> px_st -> Prop; px_down : port px_st; px_up : port px_st }.

Section JOINT.
Variables (P : proxy) (O : origin).
(** What the client has sent, what came back, and what it sends now. *)
Variable Cl : bytes -> bytes -> bytes -> Prop.
(** The octets that the client has sent when we begin to look. *)
Variable B : bytes.
Record joint := Joint { jo_client : bytes; jo_px : px_st P; jo_net : bytes; jo_or : or_st O }.
Inductive jo_step : joint -> joint -> Prop :=
| JoClient c p r o x : Cl c (gives (px_down P) p) x -> jo_step (Joint c p r o) (Joint (c ++ x) p r o)
| JoProxy c p r o p' : px_step P p p' -> covers (px_down P) p' c -> covers (px_up P) p' (gives (or_down O) o) -> jo_step (Joint c p r o) (Joint c p' r o)
| JoNet c p r o x : starts (r ++ x) (gives (px_up P) p) -> jo_step (Joint c p r o) (Joint c p (r ++ x) o)
| JoOrigin c p r o o' : or_step O o o' -> covers (or_down O) o' r -> jo_step (Joint c p r o) (Joint c p r o').
Inductive jo_run : joint -> Prop :=
| JoInit p o : px_init P p -> or_init O o -> covers (px_down P) p B -> jo_run (Joint B p [] o)
| JoStep j j' : jo_run j -> jo_step j j' -> jo_run j'.
End JOINT.
Arguments Joint {P O}. Arguments jo_client {P O}. Arguments jo_px {P O}. Arguments jo_net {P O}. Arguments jo_or {P O}.

(** One step, or none. *)
Definition Maybe {S : Type} (step : S -> S -> Prop) (s s' : S) : Prop := s' = s \/ step s s'.

(** ** What a port must be for a connection *)
Definition Adds {S : Type} (step : S -> S -> Prop) (p : port S) : Prop := forall s s', step s s' -> starts (gives p s) (gives p s').
Definition Wider {S : Type} (p : port S) : Prop := forall s c x, covers p s c -> covers p s (c ++ x).
Definition Fresh {S : Type} (init : S -> Prop) (p : port S) : Prop := forall s, init s -> covers p s [].
Record Fit_origin (O : origin) : Prop := mkFitO { fo_adds : Adds (or_step O) (or_down O); fo_wide : Wider (or_down O); fo_new : Fresh (or_init O) (or_down O) }.
Record Fit_proxy (P : proxy) : Prop := mkFitP { fp_adds : Adds (px_step P) (px_up P); fp_wide : Wider (px_up P); fp_wide_down : Wider (px_down P); fp_new : Fresh (px_init P) (px_up P) }.
Theorem joint_order P O Cl B j : Fit_proxy P -> Fit_origin O -> jo_run P O Cl B j ->
  covers (px_down P) (jo_px j) (jo_client j) /\ covers (px_up P) (jo_px j) (gives (or_down O) (jo_or j)) /\ starts (jo_net j) (gives (px_up P) (jo_px j)) /\ covers (or_down O) (jo_or j) (jo_net j).
Proof.
  intros [A1 A2 A3 A4] [C1 C2 C3]. induction 1 as [p o Ip Io Co|j j' _ (I1 & I2 & I3 & I4) S].
  - cbn. split; [exact Co|]. split; [exact (A2 _ [] _ (A4 _ Ip))|]. split; [eexists; reflexivity|exact (C3 _ Io)].
  - destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *.
    + auto.
    + split; [exact H1|]. split; [exact H2|]. split; [exact (starts_trans _ _ _ I3 (A1 _ _ H))|exact I4].
    + auto 6.
    + split; [exact I1|]. split; [destruct (C1 _ _ H) as (z & ->); auto|]. auto.
Qed.
Theorem joint_mono T (ini ini' : T -> Prop) (pst : T -> T -> Prop) dn up S (init : S -> Prop) (st st' : S -> S -> Prop) d Cl B c p r (o : S) :
  (forall t, ini t -> ini' t) -> (forall s s', st s s' -> st' s s') ->
  let P := Proxy T ini pst dn up in let P' := Proxy T ini' pst dn up in let O := Origin S init st d in let O' := Origin S init st' d in
  jo_run P O Cl B (@Joint P O c p r o) -> jo_run P' O' Cl B (@Joint P' O' c p r o).
Proof.
  intros N M P P' O O'. enough (G : forall j : joint P O, jo_run P O Cl B j -> jo_run P' O' Cl B (@Joint P' O' (jo_client j) (jo_px j) (jo_net j) (jo_or j))) by (intros R; exact (G _ R)).
  induction 1 as [p0 o0 Ip Io Co|j j' _ IH H]; [apply JoInit; [apply N, Ip|exact Io|exact Co]|]. eapply JoStep; [exact IH|]. destruct H; cbn [jo_client jo_px jo_net jo_or]; [apply JoClient|apply JoProxy|apply JoNet|apply JoOrigin]; try assumption. apply M. assumption.
Qed.
