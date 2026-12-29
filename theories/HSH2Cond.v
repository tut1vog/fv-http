(** * HS647: conditional record correspondence and the attribution
      constraint (F302: that is what this file proves, not safety)

    HS641-HS646 proved the protocol-level facts one by one.  This file
    puts them together in the only form the evidence allows: a
    conditional theorem whose conditions are named, and each of which is
    either a protocol fact already proved or an obligation on the
    audit's faithfulness that HF does not discharge.

    The conditions are collected in [Faithful], which says of a run and
    a list of streams: the client's own streams are all in the list
    (HS643's independent enumeration, not the observation's own), the
    server's record of each stream's request and response is the one the
    observation shows, and the two ends agree on whether that stream was
    reset.  Each is a statement about the execution, decided on it.

    Under them:

    - [srv_is_ideal]: the server's own record is, component for
      component, HCC-X's ideal record of that observation.  So a real
      execution's observation is the ideal one with HF on both sides
      ([obs_is_ideal]), which is what [XOneH2.ideal_not_safehf] says the
      ideal record itself can never give;
    - [attribution_forced]: the general form of HS644's [aid_unique].
      On any run, with the observation well formed ([wfb]), any
      attribution that moves a key that occurs away from itself is
      judged a violation.  No example, no fixed pair of streams - this
      is P3b for every execution, and what it says is that the
      criterion constrains the keys, not that the exchange is safe;
    - [faithful_counts]: the two record conditions are not assumptions
      about the observation.  They follow from HS645's general prefix
      theorems as soon as the stream's two projections have the same
      number of message events, which is a fact of the run.

    P1, P2, P3 are kept apart on purpose:

    - P1, delivery to the right stream: [HSH2Origin.h2_stream_origin],
      general;
    - P2, the two ends read the same: [HSH2Both.both_front] and
      [HSH2Both.normal_front], general;
    - P3a: [HSH2Src.resp_origin], general.  P3b: [attribution_forced]
      here, general but about the keys.  P3c: OPEN, and registered as a
      gap of the single-connection execution semantics - a response
      carries its stream, not the transaction it was computed for.

    What is still not a theorem (F302).  Neither [Faithful -> SafeHF]
    nor even [Faithful -> ~ Viol] is proved here, and nothing in this
    file should be read as either: [XOne]'s [Evidence] and [Finished]
    ask for record completeness and for every written instance to have
    been taken or aborted, which on an arbitrary run are facts of that
    run, not consequences of the protocol.  [one_faithful] and
    [two_faithful] rule out the conditions being vacuous; they are not
    an acceptance of a general safety theorem.  This file names the
    conditions and proves the record correspondence and the attribution
    constraint that follow.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HFXH2Ends HFXH2Ex XOne XOneView XOneDec XOneH2 HSH2Origin HSH2Pair HSH2One HSH2Two HSH2Proj HSH2Both HSH2Stop.
From FvHttp Require XH2.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** The conditions *)

Record Faithful (t : list wev) (ks : list nat) : Prop := MkFaithful {
  (** HS643's F288: the streams are enumerated from the execution, not
      from the observation that is being judged. *)
  f_ccov : ccovers t ks = true;
  (** Both coverage flags hold: the server's own record covers those
      streams, and so does the client's observation. *)
  f_scov : scovers t ks = true;
  f_cov : covers (obs_wire t) ks = true;
  (** E1 and E2 with nothing left over, stream by stream. *)
  f_req : forall s, In s ks -> sreq_evs t s = XH2.sreq (obs_wire t) s;
  f_rsp : forall s, In s ks -> srsp_evs t s = XH2.srsp (obs_wire t) s;
  (** Both ends sent a reset on the stream, or neither did.  This is
      *not* the weaker "both ends agree the stream is over" (F301):
      [own_rst Server] is a reset the server itself sent, and
      [XOneH2.reset] is one the client itself sent, so a legal one-sided
      reset does not satisfy it ([HSH2Bound.gives_up_not_faithful]). *)
  f_both_reset : forall s, In s ks -> own_rst Server t s = XOneH2.reset (obs_wire t) s }.

(** ** The server's record is the ideal one *)

Lemma map_in {A B : Type} (f g : A -> B) (l : list A) :
  (forall x, In x l -> f x = g x) -> map f l = map g l.
Proof.
  induction l as [|x l IH]; intros E; [reflexivity|].
  cbn [map]. rewrite (E x (or_introl eq_refl)), (IH (fun y Y => E y (or_intror Y))). reflexivity.
Qed.

Theorem srv_is_ideal t ks : Faithful t ks ->
  swrites (srv_of t ks) = rw (obs_wire t) ks /\
  sreads (srv_of t ks) = sreads (ideal (obs_wire t) ks) /\
  ssq (srv_of t ks) = ccq (obs_wire t) ks /\
  ssr (srv_of t ks) = ccr (obs_wire t) ks /\
  swc (srv_of t ks) = true /\ src (srv_of t ks) = true.
Proof.
  intros F. assert (Er : srsps t ks = rw (obs_wire t) ks).
  { unfold srsps, rw, rinsts. apply flat_map_in. intros s S. rewrite (f_rsp _ _ F s S). reflexivity. }
  assert (Eq : sreqs t ks = creq (obs_wire t) ks).
  { unfold sreqs, creq. apply flat_map_in. intros s S. rewrite (f_req _ _ F s S). reflexivity. }
  cbn [srv_of ideal swrites sreads ssq ssr swc src].
  split; [exact Er|]. split; [rewrite Eq; reflexivity|].
  split; [apply map_in; intros s S; rewrite (f_req _ _ F s S), (f_both_reset _ _ F s S); reflexivity|].
  split; [apply map_in; intros s S; rewrite (f_rsp _ _ F s S), (f_both_reset _ _ F s S); reflexivity|].
  split; exact (f_scov _ _ F).
Qed.

(** So the observation of a real execution is the ideal observation of
    it, with HF on both sides. *)
Theorem obs_is_ideal t ks att : Faithful t ks ->
  h2obs att (obs_wire t) ks (srv_of t ks) =
  h2obs att (obs_wire t) ks (relabel FromHF (ideal (obs_wire t) ks)).
Proof.
  intros F. destruct (srv_is_ideal t ks F) as (Ew & Er & Eq & Es & Ec & Ed).
  unfold h2obs. rewrite Ew, Er, Eq, Es, Ec, Ed. reflexivity.
Qed.

(** ** P3b, now for every execution *)

(** Any attribution that moves a key that occurs away from itself is
    judged a violation: the general form of HS644's [aid_unique]. *)
Theorem attribution_forced t ks att n y : Faithful t ks ->
  wfb (h2obs att (obs_wire t) ks (srv_of t ks)) = true ->
  In (n, y) (indexed (rw (obs_wire t) ks)) -> att (wk y) <> wk y ->
  X1Viol (h2obs att (obs_wire t) ks (srv_of t ks)).
Proof.
  intros F W I N. destruct (srv_is_ideal t ks F) as (Ew & _).
  exact (viol_of att _ _ _ n y W Ew I N).
Qed.

(** And the identity attribution is not one of these, on any run. *)
Theorem aid_keeps t ks : forall y, In y (rw (obs_wire t) ks) -> aid (wk y) = wk y.
Proof. intros y _. reflexivity. Qed.

(** ** The record conditions are facts of the run *)

(** [f_req] and [f_rsp] are not assumptions about the observation: by
    HS645 each side is a prefix of the other, so a count settles it. *)
Theorem faithful_counts pol limit t s ks : WRun pol limit t s ->
  (forall i, In i ks -> length (XH2.sreq (obs_wire t) i) = length (sreq_evs t i)) ->
  (forall i, In i ks -> length (srsp_evs t i) = length (XH2.srsp (obs_wire t) i)) ->
  (forall i, In i ks -> sreq_evs t i = XH2.sreq (obs_wire t) i) /\
  (forall i, In i ks -> srsp_evs t i = XH2.srsp (obs_wire t) i).
Proof.
  intros R L1 L2. split.
  - intros i I. symmetry. rewrite (wire_sreq t i). apply (e1_read_all _ _ _ _ i R).
    rewrite <- (wire_sreq t i). exact (L1 i I).
  - intros i I. rewrite (wire_srsp t i). apply (e2_read_all _ _ _ _ i R).
    rewrite <- (wire_srsp t i). exact (L2 i I).
Qed.

(** ** The conditions are met by real runs *)

Theorem one_faithful : Faithful (told one) [1].
Proof.
  split; try (vm_compute; reflexivity);
    intros s [<-|[]]; vm_compute; reflexivity.
Qed.

Theorem two_faithful : Faithful (told two) [1; 3].
Proof.
  split; try (vm_compute; reflexivity);
    intros s [<-|[<-|[]]]; vm_compute; reflexivity.
Qed.

(** With the conditions met, HS642's run is the ideal observation of
    itself, and HS644's uniqueness needs no example. *)
Theorem two_forced att n y :
  wfb (h2obs att (obs_wire (told two)) [1; 3] (srv_of (told two) [1; 3])) = true ->
  In (n, y) (indexed (rw (obs_wire (told two)) [1; 3])) -> att (wk y) <> wk y ->
  X1Viol (h2obs att (obs_wire (told two)) [1; 3] (srv_of (told two) [1; 3])).
Proof. intros W I N. exact (attribution_forced _ _ att n y two_faithful W I N). Qed.
