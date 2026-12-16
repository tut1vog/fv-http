(** * Observation, refinement, concretization and one composition theorem.

    The pair theorems ([pair_go_ngx], [pair_ngx_tomcat], …) are all read
    off one pattern: the front end guarantees that what it writes on the
    back-end connection lies in a class [W] of writes, and the back end
    meets an obligation stated over [W] alone.  This file names the pieces
    of that pattern, so that each security claim can say which notion of
    observation and which refinement direction it rests on
    (see [docs/assurance.md]).

    - Observation.  A back end is observed through [be_stream]: per
      position on the connection, the method, the request-target and the
      content it takes ([obs]).  Field values are not observed: the
      [backend] type does not return them.  A pair theorem therefore says
      nothing about the back end reading a different Host or a different
      field; those are separate theorems ([env_reads_hosts], the cache-key
      and WAF results) with their own observation.
    - System property.  [NoSmuggle F be]: on any connection the front end
      fills with writes from [F], the back end observes a prefix of what
      was forwarded, position by position, and never anything else.
    - Concretization.  [gamma W] is the set of back ends that are safe
      behind every front end writing in [W] (the faithful back ends, with
      the "stop after this one and close" exit allowed).  The per-
      implementation back-end classes ([go_be], [tomcat_be], [envoy_be],
      [apache_be]) are subsets of some [gamma W] by their faithful lemmas.
    - Composition.  [compose]: [F ⊆ W] and [be ∈ gamma W] give
      [NoSmuggle F be].  The obligations split, one per component, so n
      front ends and m back ends need n + m proofs, not n·m.
    - Refinement direction.  [nosmuggle_front_refine]: a front end whose
      real writes are contained in the modelled class keeps the theorem
      (over-approximating the front end is sound).
      [gamma_accept_subset]: a back end that accepts no more than the
      modelled one, and reads the same when it accepts, stays in
      [gamma W] (over-approximating the back end's accept set is sound,
      provided what it reads is exact).  [gamma_antitone]: a back end
      proved safe for wider writes is safe for narrower ones.  These three
      are the precongruence laws for this composition.
    - What is not sound: modelling a front end with fewer writes than it
      really produces, or a back end that reads differently from the
      model on some input it accepts.  [under_approx_front_unsound] gives
      a concrete witness for the first. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd ReqFwdDev Expect.
Import ListNotations.

(** ** Observation *)

Definition obs := (bytes * bytes * bytes)%type.

(** What the back end observes on a connection, and what the front end
    forwarded, both as lists of [obs]. *)
Definition observed (be : backend) (fuel : nat) (ws : list qwrite) : list obs :=
  be_stream be fuel (qstream ws).

Definition forwarded (ws : list qwrite) : list obs := map qw_view ws.

(** The order on observations: the back end's list is a prefix of the
    front end's. *)
Definition obs_prefix (a b : list obs) : Prop := exists k, k <= length b /\ a = firstn k b.

(** ** The system property *)

Definition NoSmuggle (F : qwrite -> Prop) (be : backend) : Prop :=
  forall fuel ws, Forall F ws -> obs_prefix (observed be fuel ws) (forwarded ws).

(** ** Concretization of a write class *)

Definition gamma (W : qwrite -> Prop) (be : backend) : Prop := faithful_close_on W be.

(** ** Composition *)

Theorem compose (F W : qwrite -> Prop) be :
  (forall w, F w -> W w) -> gamma W be -> NoSmuggle F be.
Proof.
  intros HFW Hg fuel ws Hws.
  destruct (be_stream_prefix_close W be fuel ws Hg (Forall_impl _ HFW Hws)) as (k & Hk & E).
  exists k. split; [unfold forwarded; rewrite length_map; exact Hk|].
  unfold observed, forwarded. rewrite E, firstn_map. reflexivity.
Qed.

(** The existing prefix theorems are the instances of [compose] with
    [F = W]. *)
Corollary compose_faithful_on W be : faithful_on W be -> NoSmuggle W be.
Proof. intros H. apply (compose W W); [auto|apply faithful_close_wider, H]. Qed.

Corollary compose_faithful be : faithful be -> NoSmuggle qw_ok be.
Proof.
  intros [Hn Hf]. apply compose_faithful_on. split; [exact Hn|]. exact Hf.
Qed.

(** ** Precongruence laws *)

(** Front-end side: shrinking the set of writes keeps the property.  A
    real front end whose writes are inside the modelled class is covered. *)
Theorem nosmuggle_front_refine (F F' : qwrite -> Prop) be :
  (forall w, F' w -> F w) -> NoSmuggle F be -> NoSmuggle F' be.
Proof. intros H Hs fuel ws Hws. apply Hs, (Forall_impl _ H Hws). Qed.

(** Back-end side, in the write class: a back end in [gamma W] is in
    [gamma W'] for every narrower [W']. *)
Theorem gamma_antitone (W W' : qwrite -> Prop) be :
  (forall w, W' w -> W w) -> gamma W be -> gamma W' be.
Proof.
  intros H [Hn Hf]. split; [exact Hn|]. intros w y Hw. apply Hf, H, Hw.
Qed.

(** Back-end side, in the implementation: a real back end [be'] that
    accepts only where the model [be] accepts, and then reads exactly what
    the model reads, is in [gamma W] whenever the model is.  This is the
    sense in which a model that accepts a superset (e.g. [NgxReq.ngx_req],
    which leaves out URI normalization and buffer limits) still gives a
    theorem about the real program. *)
Definition accept_subset (be' be : backend) : Prop :=
  forall x o, be' x = Some o -> be x = Some o.

Theorem gamma_accept_subset W be be' :
  be' [] = None -> accept_subset be' be -> gamma W be -> gamma W be'.
Proof.
  intros Hn' Hs [_ Hf]. split; [exact Hn'|]. intros w y Hw.
  specialize (Hf w y Hw).
  destruct (be' (qw_bytes w ++ y)) as [[[[m t] b] r]|] eqn:E; [|exact I].
  rewrite (Hs _ _ E) in Hf. exact Hf.
Qed.

(** And the two sides together: refining both components keeps the
    property, which is what licenses replacing each model by the real
    program one component at a time. *)
Theorem nosmuggle_refine_both (F F' W : qwrite -> Prop) be be' :
  (forall w, F' w -> F w) -> (forall w, F w -> W w) ->
  be' [] = None -> accept_subset be' be -> gamma W be -> NoSmuggle F' be'.
Proof.
  intros H1 H2 Hn Hs Hg. apply (compose F' W).
  - intros w Hw. apply H2, H1, Hw.
  - exact (gamma_accept_subset W be be' Hn Hs Hg).
Qed.

(** ** Under-approximating the front end is not sound

    A back end can be safe behind the modelled writes and unsafe behind a
    write the model left out.  The back end below reads every connection
    as one empty request with nothing left over; it is in [gamma] of the
    empty class, so [NoSmuggle] holds for a front end modelled as writing
    nothing, but a real front end that writes any request is not covered. *)
Definition be_eat : backend := fun x =>
  match x with [] => None | _ => Some ([], [], [], []) end.

Lemma be_eat_gamma_empty : gamma (fun _ => False) be_eat.
Proof. split; [reflexivity|]. intros w y []. Qed.

Theorem under_approx_front_unsound :
  NoSmuggle (fun _ => False) be_eat /\
  exists w, ~ NoSmuggle (fun w' => w' = w) be_eat.
Proof.
  split; [apply (compose _ _ _ (fun w H => H)), be_eat_gamma_empty|].
  set (w := mkQw (fun _ => []) [x47] [x2f] [] QLen []).
  exists w. intros H.
  destruct (H 1 [w] (Forall_cons _ eq_refl (Forall_nil _))) as (k & Hk & E).
  unfold observed, forwarded, qstream, w in E. cbn in E.
  destruct k as [|[|k]]; cbn in E; discriminate.
Qed.
