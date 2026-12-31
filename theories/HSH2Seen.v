(** * HS685 (file HSH2Seen): what the HTTP/2 joint execution gives about
      origin, and what it leaves to the endpoints

    HS682–HS684 drew the line on HTTP/3: of SD 2.1's four desync
    components three are functions of the formal connection projection and
    the fourth, attribution, is not.  The coordinator's next question is
    the same one on HTTP/2.  This file is the first step of it, and it is
    deliberately the step that needs no new execution semantics:

    - [wire_of] keeps the events of an HF-X HTTP/2 run that put octets on
      the connection ([HFXH2Wire.WSay], [WWrite], [WArrive]) and drops
      what an end does with them ([WRead], [WStop], [WLeave], [WEnd]);
    - [said_wire]: what either end *said* is a function of that
      projection, so generation on a stream is settled by it
      ([generated_on_wire]) — the HTTP/2 counterpart of HS683's first
      level;
    - [delivery_not_on_wire]: whether the client ever held the response
      whole is **not** settled by it.  The witness is HS641's exchange
      against [one_unread], the same acts with the client's last read
      left out: the two runs put exactly the same octets on the
      connection ([one_same_wire]), and in one the response is delivered
      whole while in the other the client holds only the field section,
      which no [HFXH2Msg.Whole_] covers.
      So the HTTP/2 use facts, like HTTP/3's [TRMade3.Takes], are not on
      the record;
    - [h2_origin_facts] collects what the layer does give about origin
      ([HSH2Src.resp_origin], [HSH2Src.req_origin]).

    What is **not** here, and cannot be here yet: the HTTP/2 layer has no
    event that registers what a response was made *for*.  [HFXH2Wire.wev]
    carries the end, the place, the stream and the item; there is no
    counterpart of [HXMade3.MMake], so the pair of executions that differ
    only in attribution cannot be built on this layer at all.  Adding that
    registration is HS686, and it is a change to the joint semantics, so
    it is HF's to make; this file is the statement of what is missing, not
    a workaround for it. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals
  HFH2AuditSession HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Ex XOne XOneView XOneDec XOneH2
  HSH2Origin HSH2Pair HSH2One HSH2Two HSH2Proj HSH2Src HSSeen.
From FvHttp Require XH2.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The octets on the connection, and the rest *)

Definition on_wire (e : wev) : bool :=
  match e with
  | WSay _ _ _ _ _ => true
  | WWrite _ _ => true
  | WArrive _ _ => true
  | _ => false
  end.

Definition wire_of (t : list wev) : list wev := filter on_wire t.

Definition H2Ran (t : list wev) : Prop := exists s, WRun lim top t s.

Definition Same_wire (t1 t2 : list wev) : Prop := wire_of t1 = wire_of t2.

Definition On_wire (P : list wev -> Prop) : Prop := Settles H2Ran Same_wire P.

(** Anything read off the projection is settled by it. *)
Lemma wire_view (Q : list wev -> Prop) : On_wire (fun t => Q (wire_of t)).
Proof.
  refine (view_settles H2Ran Same_wire wire_of _ Q _ _).
  - intros t1 t2 E. exact E.
  - intros t _. reflexivity.
Qed.

(** ** What an end said is on the wire *)

Lemma said_wire who t : said_ who (wire_of t) = said_ who t.
Proof.
  unfold wire_of. induction t as [|e r IH]; [reflexivity|].
  destruct e; cbn [filter on_wire said_ flat_map]; rewrite ?IH; reflexivity.
Qed.

Lemma said_units_wire who i t : said_units who i (wire_of t) = said_units who i t.
Proof. unfold said_units. now rewrite said_wire. Qed.

Theorem generated_on_wire who i k m : On_wire (fun t => Generated t who i k m).
Proof.
  refine (view_settles H2Ran Same_wire wire_of _
            (fun c => Generated c who i k m) _ _).
  - intros t1 t2 E. exact E.
  - intros t _. unfold Generated. now rewrite said_units_wire.
Qed.

(** ** The same octets, and no reading of the last frame *)

Definition one_unread : list act :=
  pass_ Client magic_len (head_ 1 5 (get_ ++ auth (B "a"))) ++
  pass_ Server 0 (head_ 1 4 ok_) ++
  out_ Server 0 (data_ 1 1 (B "hi")).

Theorem one_unread_goes : goes one_unread = true.
Proof. vm_compute. reflexivity. Qed.

Lemma one_unread_runs : WRun lim top (told one_unread) (ends_in one_unread).
Proof. exact (told_runs one_unread one_unread_goes). Qed.

Theorem one_same_wire : Same_wire (told one) (told one_unread).
Proof. vm_compute. reflexivity. Qed.

(** In [HSH2One.one] the client holds the response whole; with the last
    read left out it holds no whole message on stream 1 at all. *)
Theorem one_unread_undelivered : forall m, ~ Delivered (told one_unread) Client 1 0 m.
Proof.
  intros m (N & W). vm_compute in N. injection N as <-.
  destruct W as (m0 & u & E & H). symmetry in E.
  apply app_eq_unit in E as [(_ & E)|(_ & E)]; [|discriminate E].
  injection E as E'. subst u.
  destruct H as [F|(_ & F)]; vm_compute in F; discriminate F.
Qed.

Theorem delivery_not_on_wire :
  ~ On_wire (fun t => exists m, Delivered t Client 1 0 m).
Proof.
  intros S.
  destruct (proj1 (S (told one) (told one_unread)
                     (ex_intro _ (ends_in one) (proj1 one_exchange))
                     (ex_intro _ (ends_in one_unread) one_unread_runs)
                     one_same_wire)
              (ex_intro _ (kept_units Client 1 (told one))
                 (proj1 (proj2 (proj2 one_exchange))))) as (m & D).
  exact (one_unread_undelivered m D).
Qed.

(** ** What the layer does give about origin

    Delivery names the generator: the message the client holds whole on a
    stream as its [k]-th is the one the server framed there as its [k]-th,
    and the same in the request direction.  That is all: no event says
    which request an item was computed from. *)

Theorem h2_origin_facts pol limit t s i k m : WRun pol limit t s ->
  (Delivered t Client i k m -> Generated t Server i k m)
  /\ (Delivered t Server i k m -> Generated t Client i k m).
Proof.
  intros R. split.
  - intros D. exact (resp_origin pol limit t s i k m R D).
  - intros D. exact (req_origin pol limit t s i k m R D).
Qed.

(** ** The HTTP/2 row of HS683's table, as far as it goes today *)

Theorem h2_table :
  (forall who i k m, On_wire (fun t => Generated t who i k m))
  /\ ~ On_wire (fun t => exists m, Delivered t Client 1 0 m)
  /\ Same_wire (told one) (told one_unread).
Proof.
  split; [exact generated_on_wire|].
  split; [exact delivery_not_on_wire|exact one_same_wire].
Qed.
