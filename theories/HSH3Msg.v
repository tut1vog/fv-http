(** * HS668 (file HSH3Msg): message instances - how a direction's events
      split, and what the reader's instance is made of

    F337 left this open: different byte ranges are different read unit
    instances, but whether two of them belong to one HTTP message is
    decided by the message syntax and by instance splitting.  In HTTP/3
    the splitting is not a guess: [HFH3Frames.step] accepts, on one
    direction of one stream, interim field sections, then **one**
    initial field section, then DATA frames, then at most a trailer.
    This file proves that shape and uses it.

    - [content_pieces]: once a direction is carrying a message, its DATA
      payloads are exactly that message's body pieces, in order, and no
      further field section occurs inside it;
    - [await_content], [one_instance_per_direction]: a direction whose
      events assemble to a message splits as interim sections, then the
      one initial section, then DATA - so "which reads make up this
      message" has an answer in the model;
    - [reader_instance] and the witnesses: on each execution of the
      domain the reader's instance - the field list it *delivered* for
      that stream plus the DATA payloads it read there - is the instance
      the writer assembled;
    - [cut_zero_no_instance]: on HS666's cancelled stream the reader has
      no instance at all, although the writer's events do assemble one.

    F337 is only partly closed by this: the splitting theorems hold of a
    direction whose events assemble to [HFH3Frames.Content], not of one
    that ends with a trailer, uniqueness of the split is not stated, and
    [reader_instance] keeps the field lists and the DATA payloads side by
    side without the order the reads came in - so it is not yet a general
    source of facts (F347-F350).

    What stays open besides is attribution: that the response instance on
    a stream was generated *for* the request instance on it is still not
    in [HFXH3Free.XRun] (F311, F312).  Safe, Viol and Gap stay OPEN. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once HSH3Mix
  HSH3Cut HSH3Fin HSH3Blk.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The field sections and the DATA payloads of an event list *)

Fixpoint heads (evs : list event) : list (list field) :=
  match evs with
  | [] => []
  | Headers h :: r => h :: heads r
  | _ :: r => heads r
  end.

Fixpoint datas (evs : list event) : list bytes :=
  match evs with
  | [] => []
  | Data d :: r => d :: datas r
  | _ :: r => datas r
  end.

Lemma heads_app a c : heads (a ++ c) = heads a ++ heads c.
Proof. induction a as [|e a IH]; cbn; [reflexivity|destruct e; cbn; rewrite IH; reflexivity]. Qed.

Lemma datas_app a c : datas (a ++ c) = datas a ++ datas c.
Proof. induction a as [|e a IH]; cbn; [reflexivity|destruct e; cbn; rewrite IH; reflexivity]. Qed.

(** ** Inside one message instance *)

(** Once a direction has ended its message, nothing moves it again. *)
Lemma ended_stays d is_ h bs tr evs s :
  consume d (Ended is_ h bs tr) evs = Some s -> s = Ended is_ h bs tr.
Proof.
  revert s. induction evs as [|e evs IH]; intros s H.
  - cbn [consume] in H. injection H as <-. reflexivity.
  - destruct e as [h0|b0| | |http tunnel|]; cbn [consume step HFH3Frames.switched] in H;
      try discriminate H.
    + destruct d as [|me|me]; cbn [consume step HFH3Frames.switched] in H;
        [discriminate H|exact (IH _ H)|discriminate H].
    + exact (IH _ H).
    + destruct http; [exact (IH _ H)|discriminate H].
Qed.

(** Once the direction carries a message, what follows while it still
    carries it is DATA and nothing else: the pieces are exactly those
    payloads, in order, and no field section occurs inside. *)
Theorem content_pieces d is_ h bs evs is2 h2 bs2 :
  consume d (Content is_ h bs) evs = Some (Content is2 h2 bs2) ->
  is2 = is_ /\ h2 = h /\ bs2 = bs ++ datas evs /\ heads evs = [].
Proof.
  revert is_ h bs. induction evs as [|e evs IH]; intros is_ h bs H.
  - cbn [consume] in H. injection H as <- <- <-. rewrite app_nil_r. auto.
  - destruct e as [h0|b0| | |http tunnel|]; cbn [consume step HFH3Frames.switched] in H.
    + destruct (HFH3Frames.switches d h); [discriminate H|].
      discriminate (ended_stays _ _ _ _ _ _ _ H).
    + destruct (IH _ _ _ H) as (<- & <- & -> & E). cbn [heads datas].
      split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite <- app_assoc; reflexivity|exact E].
    + destruct d as [|me|me]; cbn [consume step HFH3Frames.switched] in H;
        [discriminate H| |discriminate H].
      destruct (HFH3Frames.switches (Reply me) h); [discriminate H|].
      destruct (IH _ _ _ H) as (<- & <- & -> & E). cbn [heads datas]. auto.
    + destruct (IH _ _ _ H) as (<- & <- & -> & E). cbn [heads datas]. auto.
    + destruct (if HFH3Frames.switches d h then tunnel else http); [|discriminate H].
      destruct (IH _ _ _ H) as (<- & <- & -> & E). cbn [heads datas]. auto.
    + discriminate H.
Qed.

(** ** How a direction splits *)

(** Before the message there are only interim field sections; then the
    one initial section; then its DATA. *)
Theorem await_content d is_ evs is2 h bs :
  consume d (Await is_) evs = Some (Content is2 h bs) ->
  exists a c, evs = a ++ Headers h :: c
    /\ datas c = bs /\ heads c = []
    /\ is2 = is_ ++ heads a
    /\ Forall (fun x => next_is_interim d x = true) (heads a).
Proof.
  revert is_. induction evs as [|e evs IH]; intros is_ H;
    [cbn [consume] in H; discriminate H|].
  destruct e as [h0|b0| | |http tunnel|]; cbn [consume step HFH3Frames.switched] in H.
  - destruct (next_is_interim d h0) eqn:Ni.
    + destruct (IH _ H) as (a & c & -> & Dc & Hc & -> & F).
      exists (Headers h0 :: a), c. cbn [heads datas app].
      split; [reflexivity|]. split; [exact Dc|]. split; [exact Hc|].
      split; [rewrite <- app_assoc; reflexivity|].
      constructor; [exact Ni|exact F].
    + destruct (content_pieces _ _ _ _ _ _ _ _ H) as (<- & <- & -> & E).
      exists ([] : list event), evs. cbn [heads datas app].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact E|].
      split; [rewrite app_nil_r; reflexivity|constructor].
  - discriminate H.
  - destruct d as [|me|me]; cbn [consume step HFH3Frames.switched] in H;
      [discriminate H| |discriminate H].
    destruct (IH _ H) as (a & c & -> & Dc & Hc & -> & F).
    exists (Promise :: a), c. cbn [heads datas app]. auto.
  - destruct (IH _ H) as (a & c & -> & Dc & Hc & -> & F).
    exists (Unknown :: a), c. cbn [heads datas app]. auto.
  - destruct http; [|discriminate H].
    destruct (IH _ H) as (a & c & -> & Dc & Hc & -> & F).
    exists (Extension true tunnel :: a), c. cbn [heads datas app]. auto.
  - discriminate H.
Qed.

(** So "which reads make up this message" has an answer in the model. *)
Theorem one_instance_per_direction d evs is_ h bs :
  scan d evs = Some (Content is_ h bs) ->
  exists a c, evs = a ++ Headers h :: c
    /\ heads c = [] /\ datas c = bs
    /\ is_ = heads a
    /\ Forall (fun x => next_is_interim d x = true) (heads a).
Proof.
  intros H. destruct (await_content _ _ _ _ _ _ H) as (a & c & E & Dc & Hc & Is & F).
  exists a, c. cbn [app] in Is.
  split; [exact E|]. split; [exact Hc|]. split; [exact Dc|].
  split; [exact Is|exact F].
Qed.

(** ** The reader's own instance *)

(** What the reader has of a stream's message: the field list it
    delivered for that stream, and the DATA payloads it read there. *)
Definition heard_data (w : side) (sid : nat) (t : list xev) : list bytes :=
  flat_map (fun x => match snd x with UFrame (FData d) => [d] | _ => [] end) (heard w sid t).

Definition delivered_heads (w : side) (sid : nat) (t : list xev) : list (list field) :=
  flat_map (fun e => match e with
            | XDec v (Deliver s fs _) _ =>
                if same_side v w && (stream s =? sid) then [fs] else []
            | _ => [] end) t.

(** The reader's instance of a stream, as a pair. *)
Definition reader_instance (w : side) (sid : nat) (t : list xev)
  : list (list field) * list bytes := (delivered_heads w sid t, heard_data w sid t).

(** ** The witnesses, instance by instance *)

(** HS660: one request instance and one response instance on stream 0,
    and on both the reader's instance is the writer's. *)
Theorem fit_instances :
  scan HFH3Frames.Request (said_events AtClient 0 fit_t) = Some (Content [] query [])
  /\ delivered_heads AtServer 0 fit_t = [query]
  /\ heard_data AtServer 0 fit_t = []
  /\ scan (HFH3Frames.Reply get) (said_events AtServer 0 fit_t)
       = Some (Content [] answer [B "a"; B "b"])
  /\ delivered_heads AtClient 0 fit_t = [answer]
  /\ heard_data AtClient 0 fit_t = [B "a"; B "b"].
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

(** HS663: four instances, two streams, and no instance crosses. *)
Theorem mix_instances :
  delivered_heads AtServer 0 mix_t = [query]
  /\ delivered_heads AtClient 0 mix_t = [answer]
  /\ delivered_heads AtServer 4 mix_t = [q2]
  /\ delivered_heads AtClient 4 mix_t = [a4]
  /\ heard_data AtServer 0 mix_t = []
  /\ heard_data AtClient 0 mix_t = [B "a"; B "b"]
  /\ heard_data AtServer 4 mix_t = []
  /\ heard_data AtClient 4 mix_t = [].
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

Theorem mix_instances_are_the_writers :
  scan (HFH3Frames.Reply get) (said_events AtServer 4 mix_t) = Some (Content [] a4 [])
  /\ scan HFH3Frames.Request (said_events AtClient 4 mix_t) = Some (Content [] q2 []).
Proof. split; vm_compute; reflexivity. Qed.

(** HS666: the writer assembled a request instance on the cancelled
    stream, and the reader has none - the clearest case of the two
    layers coming apart. *)
Theorem cut_zero_no_instance :
  scan HFH3Frames.Request (said_events AtClient 0 cut_t) = Some (Content [] query [])
  /\ delivered_heads AtServer 0 cut_t = []
  /\ delivered_heads AtServer 4 cut_t = [q2]
  /\ delivered_heads AtClient 4 cut_t = [a4].
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

(** Each witness's reader instance, as a pair: on HS660 both directions
    of stream 0, on HS663 all four, and on HS666 the cancelled stream
    has the empty instance while the other stream has a full one. *)
Theorem reader_instances :
  reader_instance AtServer 0 fit_t = ([query], [])
  /\ reader_instance AtClient 0 fit_t = ([answer], [B "a"; B "b"])
  /\ reader_instance AtServer 4 mix_t = ([q2], [])
  /\ reader_instance AtClient 4 mix_t = ([a4], [])
  /\ reader_instance AtServer 0 cut_t = ([], [])
  /\ reader_instance AtServer 4 cut_t = ([q2], []).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
