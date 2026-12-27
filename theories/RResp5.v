(** * SD-II-R-V (R111–R115): the response observation

    Until the fifth round a response was a span and its attribution
    ([ig], [ic]).  The review asked the response observation to cover the
    instance identity and span, the status, the associated request
    method, the content role and boundary, the security-relevant fields,
    the termination state and the relay source.  Instance identity, span
    and attribution stay where they were; the relay source is [fr]; the
    others enter as each component's own view of each response it wrote
    or recorded ([rhop]):

    - on one connection, the recipient's view of a response must be the
      writer's ([Agree]): a disagreement on the same span is a conflict of
      protocol interpretation even where the spans happen to coincide;
    - a relayed response keeps the security-relevant part of the view the
      proxy recorded upstream ([RelayV]);
    - a component's view names the method of the request it took the
      response for ([ConnWF], tie to its own request view).

    Each field earns its place by the conflict it exposes (see
    [rview] below); the observation is not a general correctness
    specification of responses. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes RHccI RHop4 RResolve RHop5.
From FvHttp Require RHop3.
Import ListNotations.

Section Resp5.
  Context {V R : Type} (ok1 ok2 fwdok : V -> V -> Prop) (full : V -> Prop).
  Context (rok rfwd : R -> R -> Prop) (rfull : R -> Prop) (mV : V -> option bytes) (mR : R -> option bytes) (mC : R -> option bool).

  (** Per connection: the views the responder wrote, and the views the
      requester recorded. *)
  Definition vpair : Type := (list (span * R) * list (span * R))%type.

  Record rhop := RH { h5 : @hop5 V; cvw : list vpair; uvw : vpair }.

  Definition cvw_at (e : rhop) (c : nat) : vpair := nth c (cvw e) ([], []).
  Definition hx (e : rhop) : @hop4 V := h4 (h5 e).

  Definition FunV (l : list (span * R)) : Prop := forall s a b, In (s, a) l -> In (s, b) l -> a = b.

  Definition magree (x y : option bytes) : Prop := forall a b, x = Some a -> y = Some b -> a = b.

  (** A component's views refer to responses it wrote or recorded, are
      functional, and name the method of the request it took them for. *)
  Definition ConnWF (o : @iobs V) (p : vpair) : Prop :=
    FunV (fst p) /\ FunV (snd p) /\
    (forall s r, In (s, r) (fst p) -> exists j, In (s, j) (ig o)) /\
    (forall s r, In (s, r) (snd p) -> exists i, In (i, s) (ic o)) /\
    (forall s j r sp v, In (s, Some j) (ig o) -> nth_error (ir o) j = Some (sp, v) -> In (s, r) (fst p) -> magree (mR r) (mV v)) /\
    (forall i s r w sp v, In (i, s) (ic o) -> iw o = Some w -> nth_error w i = Some (sp, v) -> In (s, r) (snd p) -> magree (mR r) (mV v)).

  Definition Agree (p : vpair) : Prop := forall s a b, In (s, a) (fst p) -> In (s, b) (snd p) -> rok a b.

  (** The proxy recorded upstream instance [(k, n)] at [s] with view [ra]
      and wrote it as instance [m] of client request [a] at [s'] with view
      [rb]. *)
  Definition RelayV (e : rhop) : Prop :=
    forall a m k n s s' ra rb, In (a, m, (k, n)) (fr (hx e)) ->
      nth_error (uinst (hx e) k) n = Some s -> nth_error (cinst (hx e) (fst a) (snd a)) m = Some s' ->
      In (s, ra) (snd (uvw e)) -> In (s', rb) (fst (cvw_at e (fst a))) -> rfwd ra rb.

  (** A connection-level response was generated for no request: its
      writer's view needs no method, so it must exist but need not be
      [rfull]. *)
  Definition ConnFull (o : @iobs V) (p : vpair) : Prop :=
    (forall s j, In (s, Some j) (ig o) -> exists r, In (s, r) (fst p) /\ rfull r) /\
    (forall s, In (s, None) (ig o) -> exists r, In (s, r) (fst p)) /\
    (forall i s, In (i, s) (ic o) -> exists r, In (s, r) (snd p) /\ rfull r).

  (** R-V-1: one representation of termination.  The responder's view
      that the connection ends after a response ([mC]) is its end decision
      ([RHop5]'s [crs], [urs]) on its last response, and no earlier
      response ends the connection. *)
  Definition last_resp (o : @iobs V) : option span := match rev (ig o) with (s, _) :: _ => Some s | [] => None end.

  Definition EndWF (o : @iobs V) (wv : list (span * R)) (rend : bool) : Prop :=
    forall s a r b, In (s, a) (ig o) -> In (s, r) wv -> mC r = Some b -> (b = true <-> rend = true /\ last_resp o = Some s).

  (** R-V-9 (IV-X-B, IV-F139): a partial read is a nonempty interval
      that starts before it ends.  [RHccI.CompatRI] only places it at the
      next request; that it lies within the octets actually received is
      the implementation's, i.e. IV's, obligation. *)
  Definition IpOK (o : @iobs V) : Prop := forall sp, ip o = Some sp -> fst sp < snd sp.

  Definition WFV (e : rhop) : Prop :=
    WF5 (h5 e) /\ length (cvw e) <= length (cs (hx e)) /\
    (forall c o xs, nth_error (cs (hx e)) c = Some (o, xs) -> ConnWF o (cvw_at e c) /\ EndWF o (fst (cvw_at e c)) (fst (crs_at (h5 e) c))) /\
    (ConnWF (up (hx e)) (uvw e) /\ EndWF (up (hx e)) (fst (uvw e)) (fst (urs (h5 e)))) /\
    (forall c o xs, nth_error (cs (hx e)) c = Some (o, xs) -> IpOK o) /\ IpOK (up (hx e)).

  Definition ConsV (e : rhop) : Prop :=
    Cons5 ok1 ok2 fwdok (h5 e) /\ (forall c, Agree (cvw_at e c)) /\ Agree (uvw e) /\ RelayV e.

  Definition CompleteV (e : rhop) : Prop :=
    Complete5 full (h5 e) /\
    (forall c o xs, nth_error (cs (hx e)) c = Some (o, xs) -> ConnFull o (cvw_at e c)) /\ ConnFull (up (hx e)) (uvw e).

  Definition SafeV e : Prop := WFV e /\ CompleteV e /\ ConsV e.
  Definition ViolV e : Prop := WFV e /\ ~ ConsV e.
  Definition GapV e : Prop := WFV e /\ ~ CompleteV e /\ ConsV e.
  Definition IllV e : Prop := ~ WFV e.

  Theorem verdictsv_disjoint e :
    ~ (SafeV e /\ ViolV e) /\ ~ (SafeV e /\ GapV e) /\ ~ (ViolV e /\ GapV e) /\ ~ (IllV e /\ (SafeV e \/ ViolV e \/ GapV e)).
  Proof.
    split; [intros ((_ & _ & C) & (_ & N)); exact (N C)|].
    split; [intros ((_ & K & _) & (_ & N & _)); exact (N K)|].
    split; [intros ((_ & N) & (_ & _ & C)); exact (N C)|].
    intros (I & [(W & _)|[(W & _)|(W & _)]]); exact (I W).
  Qed.

  (** The view layer only adds conditions: the fifth round's violations
      remain violations, and a safe observation is safe for the fifth round. *)
  Theorem viol5_violv e : WFV e -> Viol5 ok1 ok2 fwdok (h5 e) -> ViolV e.
  Proof. intros W (_ & N). split; [exact W|intros (C & _); exact (N C)]. Qed.

  Theorem safev_safe5 e : SafeV e -> Safe5 ok1 ok2 fwdok full (h5 e).
  Proof. intros ((W & _) & (K & _) & (C & _)). split; [exact W|split; [exact K|exact C]]. Qed.

  (** A disagreement on one span, with every other check passing, is a
      violation of its own. *)
  Theorem view_conflict e : WFV e -> forall c s a b, In (s, a) (fst (cvw_at e c)) -> In (s, b) (snd (cvw_at e c)) -> ~ rok a b -> ViolV e.
  Proof. intros W c s a b I J N. split; [exact W|intros (_ & A & _); exact (N (A c s a b I J))]. Qed.

  Theorem up_view_conflict e : WFV e -> forall s a b, In (s, a) (fst (uvw e)) -> In (s, b) (snd (uvw e)) -> ~ rok a b -> ViolV e.
  Proof. intros W s a b I J N. split; [exact W|intros (_ & _ & A & _); exact (N (A s a b I J))]. Qed.

  Theorem relay_conflict e : WFV e -> forall a m k n s s' ra rb, In (a, m, (k, n)) (fr (hx e)) ->
    nth_error (uinst (hx e) k) n = Some s -> nth_error (cinst (hx e) (fst a) (snd a)) m = Some s' ->
    In (s, ra) (snd (uvw e)) -> In (s', rb) (fst (cvw_at e (fst a))) -> ~ rfwd ra rb -> ViolV e.
  Proof. intros W a m k n s s' ra rb I K M Ia Ib N. split; [exact W|intros (_ & _ & _ & Rl); exact (N (Rl a m k n s s' ra rb I K M Ia Ib))]. Qed.

  (** With no views recorded the layer is the fifth round itself. *)
  Definition bare (x : @hop5 V) : rhop := RH x [] ([], []).

  Lemma connwf_nil o : ConnWF o ([], []).
  Proof.
    split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split]]]].
    - intros s j r sp v _ _ [].
    - intros i s r w sp v _ _ _ [].
  Qed.

  Lemma cvw_bare x c : cvw_at (bare x) c = ([], []).
  Proof. unfold cvw_at. cbn. destruct c; reflexivity. Qed.

  Theorem bare_wf x : WFV (bare x) <-> WF5 x /\ (forall c o xs, nth_error (cs (h4 x)) c = Some (o, xs) -> IpOK o) /\ IpOK (up (h4 x)).
  Proof.
    split; [intros (W & _ & _ & _ & I1 & I2); exact (conj W (conj I1 I2))|intros (W & I1 & I2)].
    split; [exact W|split; [cbn; lia|split; [intros c o xs _; rewrite cvw_bare; split; [apply connwf_nil|intros s a r b _ []]|]]].
    split; [split; [apply connwf_nil|intros s a r b _ []]|split; [exact I1|exact I2]].
  Qed.

  Theorem bare_cons x : ConsV (bare x) <-> Cons5 ok1 ok2 fwdok x.
  Proof.
    split; [intros (C & _); exact C|intros C].
    split; [exact C|split; [intros c s a b I; rewrite cvw_bare in I; destruct I|split; [intros s a b []|]]].
    intros a m k n s s' ra rb _ _ _ [].
  Qed.

  (** Without views, any observation with a response lacks views: never
      safe, at best a gap. *)
  Theorem bare_not_complete x : forall s, In (s, None) (ig (up (h4 x))) \/ (exists j, In (s, Some j) (ig (up (h4 x)))) -> ~ CompleteV (bare x).
  Proof.
    intros s Hs (_ & _ & (G & G0 & _)). destruct Hs as [I|(j & I)]; [destruct (G0 s I) as (r & [])|destruct (G s _ I) as (r & [] & _)].
  Qed.
End Resp5.

(** ** The concrete view and what each field exposes

    - [rs] status, and [rrole] interim or final: transaction attribution
      (which response ends which request; the 408 of [RResolve]; the 100
      of PH-23, PH-40, HS274).
    - [rmeth] the method of the request the component took the response
      for: protocol interpretation (a response to HEAD has no content
      whatever its length fields say).
    - [rbnd] content boundary as the component took it (no content, a
      length, chunked, until close): message identity (PH-40: a 100 read
      as delimited by close).
    - [rclose] whether the component took the connection to end after
      it: termination state; for the responder it is bound to its end
      decision ([EndWF]: [RResolve]'s end decision; idle_crosses).

    On one connection all five must agree.  A relay keeps [rs], [rrole]
    and [rmeth]; [rbnd] and [rclose] are hop-by-hop framing and may
    change. *)
Inductive role := Interim | Final.
Inductive bnd := NoBody | Len (n : nat) | Chunked | ToClose.

Record rview := RV { rs : option nat; rmeth : option bytes; rrole : option role; rbnd : option bnd; rclose : option bool }.

Definition rokc (a b : rview) : Prop :=
  agree eq (rs a) (rs b) /\ agree eq (rmeth a) (rmeth b) /\ agree eq (rrole a) (rrole b) /\
  agree eq (rbnd a) (rbnd b) /\ agree eq (rclose a) (rclose b).

Definition rfwdc (a b : rview) : Prop :=
  agree eq (rs a) (rs b) /\ agree eq (rmeth a) (rmeth b) /\ agree eq (rrole a) (rrole b).

Definition rfullc (a : rview) : Prop :=
  rs a <> None /\ rmeth a <> None /\ rrole a <> None /\ rbnd a <> None /\ rclose a <> None.

Lemma rokc_refl a : rokc a a.
Proof. repeat split; intros x y E E'; rewrite E in E'; injection E' as <-; reflexivity. Qed.

Lemma rfwdc_refl a : rfwdc a a.
Proof. repeat split; intros x y E E'; rewrite E in E'; injection E' as <-; reflexivity. Qed.
