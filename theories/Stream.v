(** * Request streams on one connection, and their agreement across
    profiles.

    [stream p x] is the sequence of requests a receiver with profile [p]
    takes from one connection carrying [x], together with how the
    connection ends.  It is the Rocq counterpart of the stream the
    differential harness builds from the extracted parser
    ([garden/fvh_common.ml]).

    Main result [stream_comparable]: for any two profiles and any input,
    one receiver's request sequence is a prefix of the other's.  Nothing
    weaker than a prefix can happen: the two never take a different number
    of bytes for the same request and then disagree about where the next
    one starts.  Combined with [Ambiguity.req_unique] this is the
    no-smuggling statement for the fragment formalized today, at the level
    of a whole connection: a receiver that stops early is safe, and a
    divergent split needs a deviation outside the RFC.

    Scope: the request direction of the fragment described in
    [docs/traceability.md]; one connection, no proxy. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete Main Catalogue Ambiguity.
Import ListNotations.

(** ** How a connection ends *)
Inductive stop :=
| SClose                  (** the receiver closed the connection *)
| SReject (status : nat)  (** it answered [status] and closed *)
| SWait.                  (** it is waiting for more input *)

(** One request at a time, until the receiver stops.  [fuel] bounds the
    number of requests; [length x] is always enough, since a request
    cannot be empty (see [stream_spec_fuel] below). *)
Fixpoint stream_fuel (p : Profile) (fuel : nat) (x : bytes) : list request * stop :=
  match fuel with
  | 0 => ([], SWait)
  | S fuel' =>
      match spec p x with
      | OAccept r rest close =>
          if close then ([r], SClose)
          else let (rs, s) := stream_fuel p fuel' rest in (r :: rs, s)
      | OReject status => ([], SReject status)
      | ONeedMore => ([], SWait)
      end
  end.

Definition stream (p : Profile) (x : bytes) : list request * stop :=
  stream_fuel p (S (length x)) x.

(** ** Boundaries do not depend on the profile *)

(** Two profiles that both accept a prefix of the same input accept the
    same request (up to SP runs in field values) and leave the same
    remainder.  This is [Ambiguity.req_unique] read off the executable
    layer. *)
Lemma spec_boundary_unique p q x r1 rest1 c1 r2 rest2 c2 :
  spec p x = OAccept r1 rest1 c1 -> spec q x = OAccept r2 rest2 c2 ->
  req_sim r1 r2 /\ rest1 = rest2.
Proof.
  intros Ep Eq.
  pose proof (spec_sound p x) as Hp. pose proof (spec_sound q x) as Hq.
  rewrite Ep in Hp. rewrite Eq in Hq. simpl in Hp, Hq.
  eapply req_unique; eassumption.
Qed.

(** ** Prefix agreement
    Requests are compared up to SP runs in field values ([SpRun.req_sim]). *)
Definition list_prefix (l1 l2 : list request) : Prop :=
  exists l2a t, l2 = l2a ++ t /\ Forall2 req_sim l1 l2a.
Definition comparable (l1 l2 : list request) : Prop := list_prefix l1 l2 \/ list_prefix l2 l1.

Lemma list_prefix_nil (l : list request) : list_prefix [] l.
Proof. exists [], l. split; [reflexivity|constructor]. Qed.

Lemma comparable_cons a b l1 l2 : req_sim a b -> comparable l1 l2 -> comparable (a :: l1) (b :: l2).
Proof.
  intros Hab [(l2a & t & -> & H)|(l1a & t & -> & H)].
  - left. exists (b :: l2a), t. split; [reflexivity|constructor; assumption].
  - right. exists (a :: l1a), t. split; [reflexivity|constructor; [apply req_sim_sym; exact Hab|exact H]].
Qed.

Lemma comparable_nil_l (l : list request) : comparable [] l.
Proof. left. apply list_prefix_nil. Qed.

Lemma comparable_nil_r (l : list request) : comparable l [].
Proof. right. apply list_prefix_nil. Qed.

(** At the same fuel, the two request sequences are prefix-comparable. *)
Lemma stream_fuel_comparable p q fuel :
  forall x, comparable (fst (stream_fuel p fuel x)) (fst (stream_fuel q fuel x)).
Proof.
  induction fuel as [|fuel IH]; intros x; [apply comparable_nil_l|].
  cbn [stream_fuel].
  destruct (spec p x) as [r1 rest1 c1|s1|] eqn:Ep;
    destruct (spec q x) as [r2 rest2 c2|s2|] eqn:Eq;
    try apply comparable_nil_l; try apply comparable_nil_r.
  destruct (spec_boundary_unique p q x r1 rest1 c1 r2 rest2 c2 Ep Eq) as [Hs ->].
  destruct c1, c2; simpl.
  - left. exists [r2], []. split; [reflexivity|constructor; [exact Hs|constructor]].
  - destruct (stream_fuel q fuel rest2) as [rs s] eqn:Eq2. simpl.
    left. exists [r2], rs. split; [reflexivity|constructor; [exact Hs|constructor]].
  - destruct (stream_fuel p fuel rest2) as [rs s] eqn:Ep2. simpl.
    right. exists [r1], rs. split; [reflexivity|constructor; [apply req_sim_sym; exact Hs|constructor]].
  - destruct (stream_fuel p fuel rest2) as [rsp sp] eqn:Ep2.
    destruct (stream_fuel q fuel rest2) as [rsq sq0] eqn:Eq2.
    apply comparable_cons; [exact Hs|].
    specialize (IH rest2). rewrite Ep2, Eq2 in IH. exact IH.
Qed.

(** Different fuels are not comparable in general (more fuel can take more
    requests), so the theorem is stated for [stream], where the fuel is
    fixed by the input. *)
Theorem stream_comparable p q x :
  comparable (fst (stream p x)) (fst (stream q x)).
Proof. apply stream_fuel_comparable. Qed.

(** [Agree] as named in [docs/profile-design.md]: the framing-agreement
    query for a front end and a back end on one connection.  In the
    fragment formalized today it holds for every pair of profiles, so no
    configuration pair is unsafe for framing reasons; once deviations enter
    the schema, [Agree] becomes a real query with counterexamples. *)
Definition Agree (p q : Profile) : Prop :=
  forall x, comparable (fst (stream p x)) (fst (stream q x)).

Theorem agree_all p q : Agree p q.
Proof. intros x. apply stream_comparable. Qed.

Corollary stream_comparable_rfc p q x :
  RfcProfile p -> RfcProfile q -> comparable (fst (stream p x)) (fst (stream q x)).
Proof. intros _ _. apply stream_comparable. Qed.

(** ** The fuel is enough
    A profile never accepts without consuming input, so [S (length x)]
    bounds the number of requests in [x] and [stream] never reports [SWait]
    for lack of fuel. *)
Lemma spec_consumes p x r rest close :
  spec p x = OAccept r rest close -> length rest < length x.
Proof.
  intros E. pose proof (spec_sound p x) as H. rewrite E in H. simpl in H.
  inversion H as [? m t maj minor fs x1 body tr x' forced ? Hh ? ? ? Hb ?]; subst.
  pose proof (Head_length _ _ _ _ _ Hh) as HH.
  assert (length rest <= length x1) as HB.
  { unfold ReqBody in Hb. destruct (bytes_eqb m s_CONNECT); [destruct Hb as (_ & _ & -> & _); lia|].
    inversion Hb as [x2 body2 tr2 x2' ? ? ? ? ? ? ? ? Hc|x2 n body2 x2' ? ? ? ? ? Hsplit Hlen|x2 ? ?];
      subst.
    - clear - Hc. induction Hc as [x2 x3 zs ext tr x' E2 ? ? HF|x2 x3 hs ext d x4 data tr x' E2 ? ? ? ? -> Hch IH].
      + pose proof (line_length _ _ _ _ _ E2).
        pose proof (Fields_length _ _ _ _ _ _ _ HF). lia.
      + pose proof (line_length _ _ _ _ _ E2) as HL.
        rewrite length_app in HL. simpl in HL. lia.
    - subst. rewrite length_app. lia.
    - lia. }
  lia.
Qed.

Lemma stream_fuel_enough p fuel : forall x, length x < fuel ->
  snd (stream_fuel p fuel x) <> SWait \/ exists y, spec p y = ONeedMore.
Proof.
  induction fuel as [|fuel IH]; intros x Hlt; [lia|].
  cbn [stream_fuel]. destruct (spec p x) as [r rest close|s|] eqn:E.
  - destruct close eqn:Ec; simpl; [left; discriminate|].
    pose proof (spec_consumes p x r rest false E) as Hc.
    destruct (IH rest) as [H|H]; [lia| |].
    + destruct (stream_fuel p fuel rest) as [rs s] eqn:Es. simpl in *.
      left. exact H.
    + right. exact H.
  - left. simpl. discriminate.
  - right. exists x. exact E.
Qed.

(** So a [SWait] from [stream] really means "the receiver is waiting for
    more input", not "the model ran out of steps". *)
Theorem stream_wait_is_real p x :
  snd (stream p x) = SWait -> exists y, spec p y = ONeedMore.
Proof.
  intros H. destruct (stream_fuel_enough p (S (length x)) x) as [Hs|Hs]; [lia| |].
  - unfold stream in H. congruence.
  - exact Hs.
Qed.
