(** * DA02-DA06 (file DADefs): alternative definitions from independent principles

    None of these definitions mentions [Owns], [StructIntegrity],
    [Exclusive], [WellAnchored], [HopSI], [BoundaryViolation] or
    [ChainSmuggling]; [scripts/da-indep.py] checks this on the printed
    closure of every definition below.  What they share with SD v1.0 is
    the carrier only (modelling assumptions, not definitions):
    - a hop is a list of writer messages and a list of reader messages
      ([SDTrans.hop]);
    - a writer message is an id, a start point and a set of units, a
      reader message a start point and a set of units
      ([SDGeneric.wmsg], [SDGeneric.rmsg]);
    - the position of a reader message in its list is its identity.

    Two primitive relations between a send [s] and a receive [r]:
    [StartsAt s r] (the receive starts where the send starts) and
    [Within s r] (every unit the receive uses belongs to the send).

    - DA02, source authenticity: every receive has a send that starts
      where it starts and contains every unit it uses ([SrcAuth]); its two
      halves [StartAuth] and [UnitAuth] (each unit sent by some send).
    - DA03, uniqueness of authorisation: no send authorises two receives
      ([AuthUnique], authorisation = [StartsAt /\ Within]); the token form
      [TokenUnique] (the start of a send is consumed once).
    - DA04, per-unit authorisation: every unit a receive uses is
      authorised by a send starting where the receive starts ([PerUnit]).
    - DA05, event matching: an injective map from receive positions to
      send positions whose pairs are authorisations ([Matched]).
    - DA06, resource consumption: start tokens and units are resources;
      every consumed resource was produced and no unit is consumed twice
      ([ResourceSafe]).

    Composite candidates (each a full "no smuggling on this hop"):
    [DAuth], [DToken], [DUnit], [Matched], [ResourceSafe]. *)
From Stdlib Require Import List Arith.
From FvHttp Require SDGeneric SDTrans.
Import ListNotations.

Local Abbreviation wmsg := SDGeneric.wmsg.
Local Abbreviation rmsg := SDGeneric.rmsg.
Local Abbreviation w_anchor := (SDGeneric.w_anchor _).
Local Abbreviation w_foot := (SDGeneric.w_foot _).
Local Abbreviation r_anchor := (SDGeneric.r_anchor _).
Local Abbreviation r_foot := (SDGeneric.r_foot _).
Local Abbreviation hop := SDTrans.hop.
Local Abbreviation hw := SDTrans.hw.
Local Abbreviation hr := SDTrans.hr.

Section Defs.
  Variable U : Type.

  Definition StartsAt (s : wmsg U) (r : rmsg U) : Prop := w_anchor s = r_anchor r.
  Definition Within (s : wmsg U) (r : rmsg U) : Prop := forall u, r_foot r u -> w_foot s u.
  Definition Authorises (s : wmsg U) (r : rmsg U) : Prop := StartsAt s r /\ Within s r.

  (** ** DA02 *)
  Definition SrcAuth (H : hop U) : Prop := forall r, In r (hr H) -> exists s, In s (hw H) /\ Authorises s r.
  Definition StartAuth (H : hop U) : Prop := forall r, In r (hr H) -> exists s, In s (hw H) /\ StartsAt s r.
  Definition UnitAuth (H : hop U) : Prop :=
    forall r u, In r (hr H) -> r_foot r u -> exists s, In s (hw H) /\ w_foot s u.

  (** ** DA03 *)
  Definition AuthUnique (H : hop U) : Prop :=
    forall s j k a b, In s (hw H) -> nth_error (hr H) j = Some a -> nth_error (hr H) k = Some b ->
      Authorises s a -> Authorises s b -> j = k.
  Definition TokenUnique (H : hop U) : Prop :=
    forall s j k a b, In s (hw H) -> nth_error (hr H) j = Some a -> nth_error (hr H) k = Some b ->
      StartsAt s a -> StartsAt s b -> j = k.

  (** ** DA04 *)
  Definition PerUnit (H : hop U) : Prop :=
    forall r u, In r (hr H) -> r_foot r u -> exists s, In s (hw H) /\ StartsAt s r /\ w_foot s u.

  (** ** DA05 *)
  Definition Matching (H : hop U) (m : nat -> nat) : Prop :=
    (forall j a, nth_error (hr H) j = Some a -> exists s, nth_error (hw H) (m j) = Some s /\ Authorises s a) /\
    (forall j k, j < length (hr H) -> k < length (hr H) -> m j = m k -> j = k).
  Definition Matched (H : hop U) : Prop := exists m, Matching H m.

  (** ** DA06 *)
  Definition UnitLinear (H : hop U) : Prop :=
    forall j k a b u, nth_error (hr H) j = Some a -> nth_error (hr H) k = Some b -> r_foot a u -> r_foot b u -> j = k.
  Definition ResourceSafe (H : hop U) : Prop := StartAuth H /\ UnitAuth H /\ UnitLinear H.

  (** Composite candidates. *)
  Definition DAuth (H : hop U) : Prop := SrcAuth H /\ AuthUnique H.
  Definition DToken (H : hop U) : Prop := SrcAuth H /\ TokenUnique H.
  Definition DUnit (H : hop U) : Prop := StartAuth H /\ PerUnit H /\ TokenUnique H.

  (** Conditions on the sends of a hop (DA08), also stated without SD names. *)
  Definition AnchorInj (S : list (wmsg U)) : Prop :=
    forall i i' s s', nth_error S i = Some s -> nth_error S i' = Some s' -> w_anchor s = w_anchor s' -> i = i'.
  Definition PairCover (S : list (wmsg U)) : Prop :=
    forall s s', In s S -> In s' S -> w_anchor s = w_anchor s' ->
      exists t, In t S /\ w_anchor t = w_anchor s /\ (forall u, w_foot s u -> w_foot t u) /\ (forall u, w_foot s' u -> w_foot t u).
  Definition MaxAt (S : list (wmsg U)) : Prop :=
    forall s, In s S -> exists t, In t S /\ w_anchor t = w_anchor s /\
      forall s' u, In s' S -> w_anchor s' = w_anchor s -> w_foot s' u -> w_foot t u.
  Definition WDisjoint (S : list (wmsg U)) : Prop :=
    forall s s' u, In s S -> In s' S -> w_foot s u -> w_foot s' u -> w_anchor s = w_anchor s'.
  Definition AnchorIn (R : list (rmsg U)) : Prop := forall r, In r R -> r_foot r (r_anchor r).
End Defs.

Arguments StartsAt {U}. Arguments Within {U}. Arguments Authorises {U}.
Arguments SrcAuth {U}. Arguments StartAuth {U}. Arguments UnitAuth {U}. Arguments AuthUnique {U}. Arguments TokenUnique {U}.
Arguments PerUnit {U}. Arguments Matching {U}. Arguments Matched {U}. Arguments UnitLinear {U}. Arguments ResourceSafe {U}.
Arguments DAuth {U}. Arguments DToken {U}. Arguments DUnit {U}.
Arguments AnchorInj {U}. Arguments PairCover {U}. Arguments MaxAt {U}. Arguments WDisjoint {U}. Arguments AnchorIn {U}.
