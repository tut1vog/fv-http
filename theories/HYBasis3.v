(** A client on stream 0, POST, static QPACK. Check the evidence at
    the declaration, retaining CDone in the unrestricted execution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3Fields HFH3Frames HFH3Message HFH3Lifecycle
 HFH3Examples HFH3ControlWire HFH3Control HFH3Transport HFQpackSection HFQpackDecode
 HFHpackWire HFQpackWire HFQpackTable HFXH3Free HFXH3Units HFXH3End HFYLocal HYDirect3.
Import ListNotations.

Definition octets := flat_map (fun e => match e with
 | CX (XRead AtClient 0 w _) => w | _ => [] end).
Definition tell e := match e with CEnd AtClient 0 => true | _ => false end.

(** Strict subdomain: read and deliver each section before processing
    another frame on this stream. Other streams do not settle it. *)
Inductive token := Frame (w : bytes) (f : unit3) | Fields (s : section) (fs : list field) | Stop.
Definition tokens := flat_map (fun e => match e with
 | CX (XRead AtClient 0 w f) => [Frame w f]
 | CX (XDec AtClient (Deliver s fs _) _) => if stream s =? 0 then [Fields s fs] else []
 | CX (XDec AtClient (Abandon 0 _) _) | CX (XStop AtClient 0) => [Stop]
 | _ => [] end).
Inductive parsed : list token -> list HFH3Frames.event -> Prop :=
| Empty : parsed [] []
| Header w b s fs t l :
    read_unit unlimited (kind0 0) w = Some (UFrame (FHeaders b),[]) ->
    section_of 0 b = Some s -> unpack 0 b = Some fs -> parsed t l ->
    parsed (Frame w (UFrame (FHeaders b)) :: Fields s fs :: t) (Headers fs :: l)
| Body w b t l :
    read_unit unlimited (kind0 0) w = Some (UFrame (FData b),[]) ->
    parsed t l -> parsed (Frame w (UFrame (FData b)) :: t) (Data b :: l).
Definition checked t := exists l, parsed (tokens t) l /\
  accepted unextended no_hop no_extra (Reply post) l.
Definition basis t := existsb tell t = true /\ checked t.
Definition at_event t n := (length (octets (firstn n t)), basis (firstn n t)).
Theorem immutable a u :
  at_event (a ++ CDone AtClient 0 :: u) (length a) = (length (octets a),basis a).
Proof. unfold at_event. now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r. Qed.
Theorem supported t s : CRun t s -> basis t -> Drained s AtServer 0.
Proof.
  intros R [H _]. apply existsb_exists in H as (e & I & E).
  destruct e as [x|[|] [|i]|w i]; try discriminate.
  exact (end_grounds _ _ _ _ R I).
Qed.
Definition audit t := forall w i a b, t = a ++ CDone w i :: b ->
  w = AtClient /\ i = 0 /\ basis a.
Theorem prompted t : audit t -> Prompted t.
Proof.
  intros A w i a b H. destruct (A _ _ _ _ H) as (-> & -> & T & _).
  apply existsb_exists in T as (e & I & E).
  destruct e as [x|[|] [|i]|w i]; try discriminate. exact I.
Qed.

Definition input := events (trace own x61).
Definition full := map CX input.
Definition end0 := CEnd AtClient 0.
Definition done0 := CDone AtClient 0.
Definition normal := full ++ [end0;done0].
Definition late := full ++ [done0;end0].
Definition k := length input - 3.
Definition short := map CX (firstn k input).
Definition tail3 := map CX (skipn k input).
Definition shorter := short ++ done0 :: tail3 ++ [end0].

Lemma transport : exists s, CRun full s /\ CStep s end0 s /\ CStep s done0 s.
Proof.
  assert (X : exists s, xgo ist0 input = Some s) by (eexists; vm_compute; reflexivity).
  destruct X as (s & E). exists s. split; [exact (proj1 (xrun_c _ _ (xgo_ok _ _ E)))|].
  vm_compute in E. injection E as <-. split; constructor; reflexivity.
Qed.
Theorem reachable_three : exists s, CRun normal s /\ CRun late s /\ CRun shorter s.
Proof.
  destruct transport as (s & R & F & D). exists s. split.
  - exact (CR_step _ _ _ _ (CR_step _ _ _ _ R F) D).
  - split; [exact (CR_step _ _ _ _ (CR_step _ _ _ _ R D) F)|].
    assert (S : exists q, CRun short q /\ x_live q AtClient = true).
    { assert (X : exists q, xgo ist0 (firstn k input) = Some q) by (eexists;vm_compute;reflexivity).
      destruct X as (q & E). exists q. split; [exact (proj1 (xrun_c _ _ (xgo_ok _ _ E)))|].
      vm_compute in E. now injection E as <-. }
    destruct S as (q & Q & L).
    apply (put_in _ _ _ _ _ Q (CS_done _ _ _ L)). exact (CR_step _ _ _ _ R F).
Qed.
Theorem contrasts :
  checked full /\ ~ basis full /\ basis (full ++ [end0]) /\ ~ basis short /\
  length (octets full) = length (octets late) /\
  length (octets short) < length (octets shorter).
Proof.
  assert (P : checked full).
  { exists message. split; [repeat constructor|exact (proj2 (proj2 (proj2 (paired x61))))]. }
  split; [exact P|]. split; [intros [H _];discriminate|].
  split; [split; [reflexivity|exact P]|]. split; [intros [H _]; discriminate|].
  split; [reflexivity|apply Nat.ltb_lt;reflexivity].
Qed.
