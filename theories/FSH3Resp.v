(** * FS-III-B, FS55 to FS57: what the rules of HTTP/3 settle about the use
      and the source of a response, and what they do not

    "The server sends its response on the same stream as the request" (RFC
    9114 §4.1).  So the association of streams with requests is that of the
    protocol.  Three things are kept apart:

    - [Per_stream ex A]: the client's association [A] of streams with
      requests is that of the protocol, but for the streams in [ex].
      This is the duty of the protocol (D10);
    - [Uses_by A t]: what the client uses, it uses by its association.
      No rule has it: it is evidence of the client's inside;
    - [TRMade3.By_stream]: both, with nothing in [ex] ([stream_split]).
      With [Begun] the association is a map that the connection gives
      ([stream_map], [stream_by_map]).

    RFC 9110 §2.4 lets a recipient depart from the meaning of a message
    when it has determined that its sender is in error.  [ex] is where a
    client does.  [exempt_marked]: what is used for another request is on
    one of these streams and nowhere else; [exempt_seen]: it is no less a
    desync, for SD 2.1 says what was used for what, and not who is to
    blame.

    The source, which the rules do not give:
    - [astray_server]: for a client that uses by the stream, a desync of
      this kind is one of the sources alone; [astray_client]: for a server
      whose responses are made for the request on their stream, in time, it
      is one of the uses alone;
    - [take_octet]: whatever is used is of some response that was made. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFXH3Free HFXH3Units HFXH3End HFXBackH3 HXMade3 TRConn3 TRUnits3 TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Use.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** FS55: the association, and the use of it *)
Definition assoc := nat -> nat -> Prop.
Definition Per_stream (ex : nat -> Prop) (A : assoc) : Prop := forall i n, A i n -> n = i \/ ex i.
Definition Uses_by (A : assoc) (t : list wev) : Prop := forall i p n, Takes t i p n -> A i n.
Definition nowhere : nat -> Prop := fun _ => False.
Theorem stream_split t : By_stream t <-> exists A, Per_stream nowhere A /\ Uses_by A t.
Proof.
  split; [intros B; exists (fun i n => n = i); split; [now left|exact B]|]. intros (A & P & U) i p n T. destruct (P _ _ (U _ _ _ T)) as [E|[]]. exact E.
Qed.
Theorem stream_from A t : Per_stream nowhere A -> Uses_by A t -> By_stream t.
Proof. intros P U. apply stream_split. eauto. Qed.
Theorem exempt_marked ex A t i p n : Per_stream ex A -> Uses_by A t -> Takes t i p n -> n = i \/ ex i.
Proof. intros P U T. exact (P _ _ (U _ _ _ T)). Qed.
(** What is used for a request is so after the client has begun it. *)
Lemma takes_begun t s i p n : WRun t s -> Takes t i p n -> is_req n /\ Begun n (conn t).
Proof.
  intros W. induction W as [|t s e s' W IH M|t s i' p' n' W IH Lv R R' I B]; intros T; [destruct T| |]; unfold conn; rewrite inner_app, under_app; apply in_app_or in T as [T|[T|[]]]; try discriminate T.
  - destruct (IH T) as [X Y]. split; [exact X|now apply begun_stays].
  - destruct (IH T) as [X Y]. split; [exact X|now apply begun_stays].
  - injection T as -> -> ->. split; [exact R'|now apply begun_stays].
Qed.
Definition stream_map (c : list cev) : assoc := fun i n => n = i /\ Begun i c.
Theorem map_per_stream c : Per_stream nowhere (stream_map c). Proof. intros i n [E _]. now left. Qed.
Theorem stream_by_map t s : WRun t s -> (Uses_by (stream_map (conn t)) t <-> By_stream t).
Proof.
  intros W. split; [exact (stream_from _ _ (map_per_stream _))|]. intros B i p n T. pose proof (B _ _ _ T) as ->. split; [reflexivity|]. exact (proj2 (takes_begun _ _ _ _ _ W T)).
Qed.

(** ** FS56: the source *)
Theorem take_octet t s i p n : WRun t s -> (forall w, Sound3 w (xs (conn t))) -> Takes t i p n -> exists k, Octet (inner t) i p k.
Proof.
  intros W Sd T. destruct (take_heard _ _ _ _ _ W T) as [Rq I]. apply (octet_there _ _ _ _ (wrun_m _ _ W) Rq). change (under (inner t)) with (conn t).
  destruct (Sd AtServer) as [[H _] _]. specialize (H i). cbn [opposite] in H. rewrite H in I. rewrite <- (firstn_skipn (len (heard AtClient i (xs (conn t)))) (said AtServer i (xs (conn t)))). apply in_message_app; [exact (in_message_low _ _ I)|exact I].
Qed.
Lemma own_source t s i p k : WRun t s -> Own_stream (inner t) -> Octet (inner t) i p k -> exists m0, Made (inner t) k (Some i) m0.
Proof.
  intros W O Oc. destruct (octet_made _ _ _ _ _ (wrun_m _ _ W) Oc) as (src & m0 & K). exists m0. replace (Some i) with src; [exact K|]. destruct Oc as (m1 & txt & u & fs & m2 & E & _).
  apply (O i (at_octet i (under m1))). exists k. split; [exists m1, txt, u, fs, m2; auto|]. destruct K as (m3 & Em & L). rewrite Em, makes_app, <- L, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Section Sides.
Variables (t : list wev) (s : ist).
Hypothesis W : WRun t s.
Theorem astray_server : By_stream t -> (Astray t <-> exists i p k, Takes t i p i /\ Octet (inner t) i p k /\ ~ Right (inner t) k i).
Proof.
  intros B. split.
  - intros (i & p & n & k & T & O & N). pose proof (B _ _ _ T) as ->. eauto 6.
  - intros (i & p & k & T & O & N). exists i, p, i, k. auto.
Qed.
Theorem astray_client : (forall w, Sound3 w (xs (conn t))) -> Timely (inner t) -> Own_stream (inner t) -> (Astray t <-> exists i p n, Takes t i p n /\ n <> i).
Proof.
  intros Sd G O. split.
  - intros (i & p & n & k & T & Oc & N). exists i, p, n. split; [exact T|]. intros ->. apply N. destruct (own_source _ _ _ _ _ W O Oc) as (m0 & K). exists m0. split; [exact K|]. destruct K as (m3 & Em & _). exact (G _ _ _ Em).
  - intros (i & p & n & T & N). destruct (take_octet _ _ _ _ _ W Sd T) as (k & Oc). exists i, p, n, k. split; [exact T|]. split; [exact Oc|]. intros (m1 & K1 & _). destruct (own_source _ _ _ _ _ W O Oc) as (m0 & K). destruct (made_one _ _ _ _ _ _ K K1) as [E _]. apply N. now injection E.
Qed.
End Sides.

(** ** RFC 9110 §2.4 *)
Theorem exempt_seen v r : exists t, Conf21 v r plain t /\ Grounded (inner t) /\ Own_stream (inner t) /\ Astray t /\ Desync_plus t /\ ~ By_stream t /\ exists A, Per_stream (fun i => i = 0) A /\ Uses_by A t.
Proof.
  exists wrong_use. assert (E : conn wrong_use = full_) by (vm_compute; reflexivity). assert (C : Conf21 v r plain wrong_use) by (split; [apply goes_run; vm_compute; reflexivity|rewrite E; apply there_is]).
  assert (G : Grounded (inner wrong_use)) by (apply grounded_ok; vm_compute; reflexivity). assert (O : Own_stream (inner wrong_use)) by (apply own_streamb_ok; vm_compute; reflexivity).
  assert (A : Astray wrong_use) by (apply (astray_at _ 0 0 4); [vm_compute; tauto|vm_compute; reflexivity]).
  split; [exact C|]. split; [exact G|]. split; [exact O|]. split; [exact A|]. split; [apply (conf21_verdict _ _ _ _ C); [rewrite E; exact (proj1 full_whole)|exact A]|]. split.
  - intros B. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (proj1 (own_fine _ _ W Sd G O B) A).
  - exists (fun i n => n = i \/ i = 0). split; [intros i n [H|H]; auto|]. intros i p n T.
    assert (F : forallb (fun e => match e with WTake i _ n => (n =? i) || (i =? 0) | _ => true end) wrong_use = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) F _ T) as Q. cbn in Q. apply orb_true_iff in Q as [Q|Q]; apply Nat.eqb_eq in Q; auto.
Qed.
