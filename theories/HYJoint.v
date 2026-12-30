(** Per-execution entry points. These cover a slice of the role
    inventories. They do not imply full conformance or safe attribution. *)
From Stdlib Require Import List Arith Bool Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response HFUri HFOctets HFDuplexEx HFSeq HFMultiEx
 HFXRun HFXInst HFXPairEx HXPledge HXOrder HXOrderEx HFH2Fields HFH2Frames HFH2Message
 HFH2Examples HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex HFYLocal HFYHead HFYWire2.
From FvHttp Require Import HFH3Control HFH3Fields HFH3Lifecycle HFH3Examples
 HFXH3Free HXMade3 HYDirect3 HYStream3.
From FvHttp Require HFXProxy HFXH2Front HFXH2PairEx HY408Audit HY408Run.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition one t := exists o x, ORun hstd HXOrderEx.g0 o cl2 origin2 t x.
Definition credited1 t r i := Credited t r i.
Definition gen1 t r j := Made t r (Some j).
Definition first := resp 0 pa 0.
Definition second := resp 1 pa (length ok3).
Theorem equal_content :
  one alike /\ one alike_own /\ plain alike = plain alike_own /\
  ri_rsp first = ri_rsp second /\ first <> second /\
  credited1 alike first 0 /\ gen1 alike first 1 /\ ~gen1 alike first 0 /\
  gen1 alike_own first 0 /\ ~credited1 alike second 0.
Proof.
  destruct no_look as (x & y & X & Y & E & _ & A & B & C & _).
  split; [now exists each_once,x|]. split.
  - now exists in_order,y.
  - split; [exact E|]. split; [reflexivity|]. split; [discriminate|].
    split; [exact C|]. split; [exact A|]. split.
    + intros H. discriminate (source_once _ _ _ _ _ _ _ _ _ _ X A H).
    + split; [exact B|]. intros (r & b & m & I). vm_compute in I. intuition discriminate.
Qed.

Import HFH2Control HFH2Message HFH2Examples HFXH2Msg HFXH2Ex.
Definition source2 := ForRequest 1.
Definition normal2 := told
  (pass_ Client magic_len (head_ 1 4 (post_ ++ auth (B "a"))) ++
   pass_ Client 0 (data_ 1 1 [x61]) ++
   pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "no"))).
Definition client2 t i :=
  request base (B "POST") (ask_ (B "POST")) (events_of (said_units Client i t)) /\
  Delivered t Client i 0 (kept_units Client i t) /\
  response base (B "POST") 200 h200 (events_of (kept_units Client i t)).
Definition origin2_at t i n :=
  request base (B "POST") (ask_ (B "POST")) (seen (firstn n t) i) /\
  issued (admit2 source2) env1 i t n (reply2 source2) /\
  Generated t Server i 0 (said_units Server i t) /\
  events_of (said_units Server i t) = answer2.
Theorem normal_two :
  client2 normal2 1 /\ origin2_at normal2 1 8 /\
  ~ origin2_at normal2 3 8 /\ ~ origin2_at normal2 1 7.
Proof.
  assert (R : request base (B "POST") (ask_ (B "POST")) (seen (firstn 8 normal2) 1))
    by exact (proj1 (proj2 (wire2 x61))).
  split.
  - split; [exact R|]. split; [split; [vm_compute;reflexivity|apply whole_last;vm_compute;reflexivity]|exact answer2_valid].
  - split.
    + split; [exact R|]. split.
      * split; [eexists;apply told_runs;vm_compute;reflexivity|].
        split; [exists 0; eexists;exists None,false;vm_compute;reflexivity|vm_compute;reflexivity].
      * split; [split; [vm_compute;reflexivity|apply whole_last;vm_compute;reflexivity]|vm_compute;reflexivity].
    + split; intros (_ & (_ & (n & f & z & b & E) & _) & _);vm_compute in E;discriminate.
Qed.

Import HFH3Examples HFH3Fields HYDirect3 HYStream3.
Definition client3 t i :=
  HFH3Lifecycle.exchange unextended no_hop no_extra i i
    (snd (lane said AtClient t i)) (snd (lane heard AtClient t i)) get.
Definition origin3 t i :=
  HFH3Lifecycle.exchange unextended no_hop no_extra i i
    (snd (lane heard AtServer t i)) (snd (lane said AtServer t i)) get.
Definition direct3 t p := run p fixed t /\ plays (events t) /\
  (forall i, i = 0 \/ i = 4 -> client3 t i /\ origin3 t i).
Lemma ok3_fields a b : HFH3Message.final_message unextended no_hop get HFH3Examples.answer [[a];[b]] None.
Proof.
  destruct answer_valid as (st & H & L & T & E & N). exists st.
  split; [exact H|]. split; [exact L|]. split; [exact T|]. split; [exact E|]. exact N.
Qed.
Theorem normal_three j : j = 0 \/ j = 4 -> direct3 (pair j) (serve j).
Proof.
  intros J. split; [now apply streams_run|]. split; [apply streams_play|].
  intros i [->| ->]; split. all: split; [reflexivity|split; [reflexivity|split]].
  all: first [exists query, [], None; split; [reflexivity|exact query_valid] |
    exists [],HFH3Examples.answer,[[x61];[x62]]; left; split; [reflexivity|split; [constructor|apply ok3_fields]] |
    exists [],HFH3Examples.answer,[[x63];[x64]]; left; split; [reflexivity|split; [constructor|apply ok3_fields]]].
Qed.

From FvHttp Require Import HFContext HFExpect HFProxyRun HFProxyRunEx.
Inductive version := V1 | V2 | V3.
Inductive party := UserAgent | Origin | Proxy | Gateway.
Inductive reading := Direct | Timeout (server client : bool) | Forward | Translate.
Inductive record :=
| H1 (t : list oev)
| H2 (t : list wev)
| H3 (t : list HYDirect3.act) (p : HFYLocal.policy)
| Idle (t : list HFXRun.xev)
| Relay (s : HFProxyRun.pst)
| Convert (t : list (HFXProxy.pev (HFXH2Front.h2_front lim top))).

(** Only the indicated duties have constructors. Missing combinations
    make no claim about the underlying execution. *)
Inductive slice : version -> party -> level -> reading -> record -> Prop :=
| Client1 t : one t -> credited1 t first 0 -> slice V1 UserAgent Must Direct (H1 t)
| Server1 t : one t -> (exists j,gen1 t first j) -> slice V1 Origin Must Direct (H1 t)
| Client2 t : client2 t 1 -> slice V2 UserAgent Must Direct (H2 t)
| Server2 t : origin2_at t 1 8 -> slice V2 Origin Must Direct (H2 t)
| Client3 t p : plays (events t) -> (forall i, i = 0 \/ i = 4 -> client3 t i) ->
    slice V3 UserAgent Must Direct (H3 t p)
| Server3 t p : run p fixed t -> (forall i, i = 0 \/ i = 4 -> origin3 t i) ->
    slice V3 Origin Must Direct (H3 t p)
| TimeoutFields a b t : HY408Audit.audited a b t ->
    slice V1 Origin Should (Timeout a b) (Idle t)
| ProxyFlow s : CompliantPRun kc kp p1 p2 s -> slice V1 Proxy Should Forward (Relay s)
| GatewayFlow t : (exists s, HFXProxy.PRun HFXH2PairEx.turner cx origin2
       HFXH2Front.hst0 t s) ->
    HFXH2Front.DeliveredAs2 lim top t 1 0 HFXH2PairEx.ans ->
    slice V2 Gateway Must Translate (Convert t).
Definition both v x := slice v UserAgent Must Direct x /\ slice v Origin Must Direct x.
Theorem witnesses :
  both V1 (H1 alike_own) /\ both V2 (H2 normal2) /\
  both V3 (H3 (pair 0) (serve 0)) /\
  slice V1 Proxy Should Forward (Relay s22) /\
  (forall n, n < 2 -> slice V2 Gateway Must Translate (Convert (HFXH2PairEx.story n))).
Proof.
  destruct equal_content as (_ & O & _ & _ & _ & _ & _ & _ & G & _).
  destruct normal_two as (C & S & _).
  destruct (normal_three 0 (or_introl eq_refl)) as (R & P & E).
  split; [split;constructor;[exact O|exact (proj2 (proj2 alike_own_story _ 0 0 (or_introl eq_refl)))|exact O|eauto]|].
  split; [split;constructor;assumption|]. split.
  - split; [apply Client3; [exact P|intros;apply E;assumption]|apply Server3; [exact R|intros;apply E;assumption]].
  - split; [apply ProxyFlow;exact compliant_e|]. intros n L. apply GatewayFlow.
    + exact (HFXH2PairEx.either_run n L).
    + exact (HFXH2PairEx.either_there n).
Qed.
Theorem proxy_output s : slice V1 Proxy Should Forward (Relay s) ->
  cw (up s) <> [] -> BodySent p2 (up s) ->
  ReqOctets strict (cw (up s)) (x_q p2) (x_cl p2).
Proof.
  intros H N B. inversion H; subst. exact (proj1 (proxy_request kc kp p1 p2 s ltac:(assumption) N B)).
Qed.
Theorem two_sources :
  both V3 (H3 (pair 4) (serve 4)) /\
  Source_of (erase (pair 4)) 0 0 (Some 4) /\
  ~ HFXH2Front.Right2 lim top (HFXH2PairEx.story 1).
Proof.
  destruct (normal_three 4 (or_intror eq_refl)) as (R & P & E).
  split.
  - split; [apply Client3; [exact P|intros;apply E;assumption]|apply Server3; [exact R|intros;apply E;assumption]].
  - split; [exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 same_extraction)))))))|exact (proj1 HFXH2PairEx.stream_wrong)].
Qed.

Theorem timeout_choice a b :
  slice V1 Origin Should (Timeout a b) (Idle (HY408Run.used [])) <->
  a = false /\ b = false.
Proof.
  split.
  - intros T. inversion T;subst. now apply (proj1 (proj2 (HY408Audit.changed _ _))).
  - intros E. constructor. now apply (proj2 (proj2 (HY408Audit.changed _ _))).
Qed.
Theorem direct2_input t : both V2 (H2 t) ->
  (exists s, WRun lim top t s) /\
  request base (B "POST") (ask_ (B "POST")) (HFYWire2.seen (firstn 8 t) 1) /\
  reply2 source2 = HFYWire2.decision (admit2 source2) env1 1 t 8 /\
  Delivered t Client 1 0 (kept_units Client 1 t) /\
  response base (B "POST") 200 h200 (events_of (kept_units Client 1 t)).
Proof.
  intros [C S]. inversion C;inversion S;subst. unfold client2,origin2_at,issued in *. tauto.
Qed.
Theorem direct3_input t p a i d b : both V3 (H3 t p) -> t = a ++ Make i d :: b ->
  d = p fixed (local a) i /\ plays (events t) /\
  (i = 0 \/ i = 4 -> client3 t i /\ origin3 t i).
Proof.
  intros [C S] E. inversion C;inversion S;subst. split.
  - eapply HYDirect3.actual. eassumption.
  - split; [assumption|]. intros. split; auto.
Qed.

(** The resource identifier, application handoff, stream and time are
    checked against the server's local prefix, not selected by content. *)
Definition handled t n i d :=
  at_step (local t) n i d /\ operation d = ApplyTo i /\
  In (Handed i) (firstn n (local t)) /\ resource_ok (firstn n (local t)) d.
Theorem local_instances j :
  handled (pair j) 8 4 (response_at 4 4 x63 x64) /\
  handled (pair j) 9 0 (response_at j 0 x61 x62) /\
  ~ handled (pair j) 8 0 (response_at j 0 x61 x62) /\
  ~ handled (pair j) 9 4 (response_at 4 4 x63 x64).
Proof.
  split; [|split; [|split;intros [N _];discriminate]].
  - split; [reflexivity|]. split; [reflexivity|]. split.
    + do 7 right. now left.
    + exists HFH3Examples.query. do 6 right. now left.
  - split; [reflexivity|]. split; [reflexivity|]. split.
    + do 3 right. now left.
    + exists HFH3Examples.query. do 2 right. now left.
Qed.

Theorem direct1_input t : both V1 (H1 t) ->
  credited1 t first 0 /\
  (exists! j, gen1 t first j) /\
  (forall j u, gen1 t first j -> gen1 (t ++ u) first j).
Proof.
  intros [C S]. inversion C; inversion S; subst.
  split; [assumption|]. split.
  - match goal with
    | R : one t, G : exists j, gen1 t first j |- _ =>
      destruct R as (o & x & R); destruct G as (j & G);
      exists j; split; [exact G|intros k K];
      injection (HXOrder.source_once _ _ _ _ _ _ _ _ _ _ R G K); auto
    end.
  - intros j u G. now apply HXOrder.source_stays.
Qed.
