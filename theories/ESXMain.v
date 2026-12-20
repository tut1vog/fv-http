(** * ES-VI-E1, part 2: identity across HTTP/2 and HTTP/1.1
      (ES243–ES245, ES250, INV131–INV140)

    On one joint execution ([ESXJoint.XStep]):

    - ES243 / INV132 [x_chain]: every HTTP/1.1 dispatch [p] of
      submission [g1] has one source chain, read off the execution:
      [g2 -> (k2, e2, sid) -> g1 -> p -> (k1, e1, j)], where [x =
      (k2, e2, sid)] is the HTTP/2 stream whose delivered request [q] the
      proxy translated into [g1] ([xmap]), [g2] is the core submission of
      [x] ([ESBiMain.RequestMethod]), and [(k1, e1, j)] is the slot,
      generation and connection-local index of the write ([ESJoint.JId]).
      The request is [ESReq.ReqValid] on the HTTP/2 side.
    - INV133, INV134, INV138 [x_inj]: every link is injective both ways:
      two dispatches are the same iff their submissions are, iff their
      HTTP/2 streams are, iff their core submissions are, iff their
      write positions are.  So no submission is dispatched twice (there
      is no retry), no two streams are merged, and a write position on
      one back-end connection belongs to one stream only.
    - INV135, INV136 [x_preserve]: the dispatched request has the HTTP/2
      request's method and body; its method is the stream's
      [RequestMethod]; its body is the body of the message the HTTP/2
      side assembled; every back-end commit of it is at its write
      position and agrees with what was written ([R]).
    - INV137 [x_order]: on one back-end connection a later dispatch is a
      later write; nothing is said across connections, and nothing about
      HTTP/2 stream order.
    - INV131, INV139 [XInv], [x_inv]: the joint invariant, on every
      finite joint execution.
    - ES250, INV140 [es250]: the above with ES240's and ES180's
      conclusions on the two sides of the same execution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESTerm ESLife ESJoint INVJLife ESJointMain.
From FvHttp Require Import ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX.
Import ListNotations.

Lemma in_dels {Q} (ls : list (blbl Q)) x q : In (x, q) (dels ls) -> exists l m, In l ls /\ bqdel l = Some (x, m, q).
Proof.
  unfold dels. intros H. apply in_flat_map in H as (l & Hl & Hd). destruct (bqdel l) as [((x0, m0), q0)|] eqn:Dq; [|destruct Hd].
  destruct Hd as [Hd|[]]. injection Hd as <- <-. exists l, m0. auto.
Qed.

Lemma nodup_fst_nth {K V} (l : list (K * V)) i i' k v v' : NoDup (map fst l) -> nth_error l i = Some (k, v) -> nth_error l i' = Some (k, v') -> i = i'.
Proof.
  revert i i'. induction l as [|(k0, v0) l IH]; intros i i' Nd E E'; [destruct i; discriminate|].
  inversion Nd as [|a b Nin Nd' Eab]; subst. destruct i as [|i], i' as [|i']; cbn in E, E'; try reflexivity.
  - injection E as <- <-. exfalso. apply Nin. apply (in_map fst l (k0, v')). exact (nth_error_In _ _ E').
  - injection E' as <- <-. exfalso. apply Nin. apply (in_map fst l (k0, v)). exact (nth_error_In _ _ E).
  - f_equal. exact (IH i i' Nd' E E').
Qed.

Section Main.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable t : tprofile.
Variables (A Wr Qv Q' : Type) (wb : Wr -> list A) (view : Wr -> Qv) (R : Q' -> Qv -> Prop) (P : Wr -> Prop) (mr : mreader Q' A).
Variable fwd : request -> Wr.
Variable N : nat.
Variable Rsp : Type.
Variable fin : Rsp -> bool.
Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
Variable eqv : Rsp -> Rsp -> Prop.
Variables (qctx : Q' -> Ctx) (lctx : request -> Ctx).
(** ES180's contracts on the HTTP/1.1 side, unchanged. *)
Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).
Hypotheses (Hrd : RdOnline Rsp B Ctx ser wok cls rd eqv) (Hcx : forall q l, R q (view (fwd l)) -> qctx q = lctx l).

Local Abbreviation HB := (ESBytes.bstate A Wr Q' request Rsp B Ctx).
Local Abbreviation HE := (ESBytes.bev Wr request Rsp).
Local Abbreviation BSt := (BStep A Wr Q' request wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation BI := (fun b0 : HB => b0 = binit A Wr Q' request N Rsp B Ctx).
Local Abbreviation BReach := (Reach HB HE BI BSt).
Local Abbreviation XSt := (XStep lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation XR := (XReach lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation xst := (@ESXJoint.xst Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xh2 := (@ESXJoint.xh2 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xh1 := (@ESXJoint.xh1 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xmap := (@ESXJoint.xmap Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xdisp := (fun J : xst => jdisp A Wr Q' request Rsp B Ctx (xh1 J)).
Local Abbreviation xsent := (fun J : xst => v_sent A Wr Q' request Rsp (f_v A Wr Q' request Rsp (b_f A Wr Q' request Rsp B Ctx (xh1 J)))).
Local Abbreviation xlog := (fun J : xst => u_log A Wr Q' request (v_u A Wr Q' request Rsp (f_v A Wr Q' request Rsp (b_f A Wr Q' request Rsp B Ctx (xh1 J))))).

(** The HTTP/2 facts of a joint state, from ES240. *)
Lemma x_h2 J : XR J ->
  INVBi.BInv lim p W2 (xh2 J) /\ NoDup (map fst (xmap J)) /\
  forall x q, In (x, q) (xmap J) -> exists m g, ReqValid p m q /\ RequestMethod p (xh2 J) x g (H2Msg.q_method q).
Proof.
  intros H. destruct (x_proj2 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx J H) as (s0 & es & ls & I0 & Rn & Em).
  destruct (es240 lim d0 dec info qd0 qdec p W2 s0 es _ ls I0 Rn) as (I & _ & _ & Dq & _).
  split; [exact I|]. rewrite Em. split; [exact (dels_once lim d0 dec info qd0 qdec p W2 s0 es _ ls Rn)|].
  intros x q Iq. destruct (in_dels ls x q Iq) as (l & m & Hl & Dl). destruct (Dq l x m q Hl Dl) as (V & g & Rm). exists m, g. auto.
Qed.

Lemma x_b J : XR J -> BReach (xh1 J).
Proof. intros H. exact (proj1 (x_proj1 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx J H)). Qed.

(** ES243 / INV132: the source chain of a dispatch. *)
Theorem x_chain J pp g1 r : XR J -> nth_error (xdisp J) pp = Some (g1, r) ->
  exists x q m g2 k gn j, nth_error (xmap J) g1 = Some (x, q) /\ r = h1_req t q /\
    ReqValid p m q /\ RequestMethod p (xh2 J) x g2 (H2Msg.q_method q) /\
    JId A Wr Q' request Rsp B Ctx (xh1 J) g1 pp k gn j.
Proof.
  intros H Ed. pose proof (x_b J H) as Hb.
  destruct (disp_sub A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ pp g1 r Hb Ed) as (cl & Es).
  destruct (x_sub_src lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx J g1 cl r H Es) as (x & q & Em & -> & ->).
  destruct (x_h2 J H) as (_ & _ & Src). destruct (Src x q (nth_error_In _ _ Em)) as (m & g2 & V & Rm).
  destruct (sent_of_disp A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ pp Hb (nth_some_lt _ _ _ Ed))
    as (k & gn & j & Es').
  exists x, q, m, g2, k, gn, j. repeat (split; [first [exact Em|reflexivity|exact V|exact Rm]|]). exists (h1_req t q). split; [exact Ed|exact Es'].
Qed.

(** INV133, INV134, INV138: every link of the chain is injective. *)
Theorem x_inj J pp pp' g1 g1' x x' q q' g2 g2' k k' gn gn' j j' : XR J ->
  nth_error (xmap J) g1 = Some (x, q) -> nth_error (xmap J) g1' = Some (x', q') ->
  RequestMethod p (xh2 J) x g2 (H2Msg.q_method q) -> RequestMethod p (xh2 J) x' g2' (H2Msg.q_method q') ->
  JId A Wr Q' request Rsp B Ctx (xh1 J) g1 pp k gn j -> JId A Wr Q' request Rsp B Ctx (xh1 J) g1' pp' k' gn' j' ->
  (pp = pp' <-> g1 = g1') /\ (g1 = g1' <-> x = x') /\ (x = x' <-> g2 = g2') /\ ((k, gn, j) = (k', gn', j') <-> pp = pp').
Proof.
  intros H Em Em' Rm Rm' Id Id'. pose proof (x_b J H) as Hb. destruct (x_h2 J H) as (I & Nd & _).
  pose proof (id_sub_unique A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ g1 pp k gn j g1' pp' k' gn' j' Hb Id Id') as G.
  assert (Gx : g1 = g1' <-> x = x').
  { split; [intros <-; congruence|intros <-; exact (nodup_fst_nth _ g1 g1' x q q' Nd Em Em')]. }
  assert (Xg : x = x' <-> g2 = g2').
  { split.
    - intros <-. exact (proj1 (rm_unique p _ x g2 _ g2' _ Rm Rm')).
    - intros <-. destruct Rm as ((t1 & Ht1 & K1 & S1) & _). destruct Rm' as ((t2 & Ht2 & K2 & S2) & _).
      assert (Mi : MInv lim (core (base (fl (bx (xh2 J)))))) by exact (ti_core _ _ (fi_t _ _ (xi_f _ _ (bi_x _ _ _ _ I)))).
      rewrite <- K1, <- K2. f_equal. exact (owner_unique lim _ t1 t2 Mi Ht1 Ht2 ltac:(congruence)). }
  split; [split; [exact (proj2 G)|exact (proj1 G)]|]. split; [exact Gx|]. split; [exact Xg|]. split.
  - intros Ek. injection Ek as <- <- <-. exact (proj1 (id_key_unique A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ g1 pp k gn j g1' pp' Hb Id Id')).
  - intros <-. destruct Id as (r1 & _ & S1). destruct Id' as (r2 & _ & S2). rewrite S1 in S2. injection S2 as <- <- <-. reflexivity.
Qed.

(** INV135, INV136: method and body, from the HTTP/2 request to the
    HTTP/1.1 write and to every back-end commit of it. *)
Theorem x_preserve J pp g1 r x q : XR J -> nth_error (xdisp J) pp = Some (g1, r) -> nth_error (xmap J) g1 = Some (x, q) ->
  r = h1_req t q /\ req_method r = H2Msg.q_method q /\ req_body r = H2Msg.q_body q /\
  (forall m, ReqValid p m q -> req_body r = mbody m) /\
  (forall mm le, nth_error (xlog J) mm = Some le -> l_src Q' le = Some pp ->
     R (l_q Q' le) (view (fwd r)) /\ nth_error (xsent J) pp = Some (l_slot Q' le, l_gen Q' le, l_idx Q' le, pp)).
Proof.
  intros H Ed Em. pose proof (x_b J H) as Hb.
  destruct (x_chain J pp g1 r H Ed) as (x0 & q0 & m0 & g2 & k & gn & j & Em0 & -> & _ & _ & _).
  rewrite Em in Em0. injection Em0 as <- <-.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - intros m (_ & Rq). cbn [h1_req req_body]. exact (proj1 (req_of_body p m q Rq)).
  - intros mm le Eg Ep.
    pose proof (ureach_b A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ Hb) as Hu.
    destruct (unify_safe A Wr Qv Q' request wb view R P mr fwd N Hf Hs _ Hu) as (Pv & _).
    destruct (Pv mm le Eg) as (p0 & g0 & cl & r0 & Ep0 & Ed0 & _ & Rr). rewrite Ep in Ep0. injection Ep0 as <-.
    unfold jdisp in Ed. rewrite Ed in Ed0. injection Ed0 as _ <-. split; [exact Rr|].
    destruct (id_commit A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ mm le pp Hb Eg Ep) as (g' & r' & _ & Es).
    exact Es.
Qed.

(** INV137: on one back-end connection, a later dispatch is a later write. *)
Theorem x_order J i i' k gn j j' pp pp' : XR J -> i < i' ->
  nth_error (xsent J) i = Some (k, gn, j, pp) -> nth_error (xsent J) i' = Some (k, gn, j', pp') -> j < j'.
Proof.
  intros H Lt E1 E2. pose proof (x_b J H) as Hb.
  exact (sent_order A Wr Q' request wb P mr fwd N Rsp fin _ (vreach_b A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ Hb)
           i i' k gn j j' pp pp' Lt E1 E2).
Qed.

(** INV131: the joint invariant. *)
Definition XInv (J : xst) : Prop :=
  INVBi.BInv lim p W2 (xh2 J) /\
  BReach (xh1 J) /\ JInv A Wr Q' request Rsp B Ctx (xh1 J) /\
  jsub A Wr Q' request Rsp B Ctx (xh1 J) = tsub t 0 (xmap J) /\
  NoDup (map fst (xmap J)) /\
  (forall x q, In (x, q) (xmap J) -> exists m g, ReqValid p m q /\ RequestMethod p (xh2 J) x g (H2Msg.q_method q)) /\
  (forall pp g1 r, nth_error (xdisp J) pp = Some (g1, r) -> exists x q, nth_error (xmap J) g1 = Some (x, q) /\ r = h1_req t q).

(** INV139: it holds on every finite joint execution. *)
Theorem x_inv J : XR J -> XInv J.
Proof.
  intros H. pose proof (x_b J H) as Hb. destruct (x_h2 J H) as (I & Nd & Src).
  split; [exact I|]. split; [exact Hb|]. split.
  { exact (jinv A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ Hb). }
  split; [exact (proj2 (x_proj1 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx J H))|].
  split; [exact Nd|]. split; [exact Src|].
  intros pp g1 r Ed. destruct (x_chain J pp g1 r H Ed) as (x & q & _ & _ & _ & _ & _ & Em & Er & _). exists x, q. auto.
Qed.

(** ** ES250 *)

(** Over every finite joint execution:
    1. the joint invariant (INV131, INV139);
    2. the HTTP/2 side is an ES240 run, with ES240's conclusion on
       validated responses, and the proxy's record is its list of
       delivered requests (ES246);
    3. ES180's conclusions on the HTTP/1.1 side (ES247, INV140);
    4. every dispatch has its source chain (ES243, INV132), each link
       injective (INV133, INV134, INV138, see [x_inj]);
    5. method and body are kept, and every back-end commit of a
       dispatched request is at its write position and agrees with the
       write (INV135, INV136);
    6. on one back-end connection, write order is dispatch order (INV137). *)
Theorem es250 J : XR J ->
  XInv J /\
  (exists s0 es ls, ESBi.BInit d0 qd0 W2 s0 /\ ESBi.brun lim d0 dec info qd0 qdec p W2 s0 es = Some (xh2 J, ls) /\ xmap J = dels ls /\
     forall l x m r, In l ls -> bresp l = Some (x, m, r) ->
       RespValid p m r /\ (exists g, RequestMethod p (xh2 J) x g m) /\
       (forall g1 m1 g2 m2, RequestMethod p (xh2 J) x g1 m1 -> RequestMethod p (xh2 J) x g2 m2 -> g1 = g2 /\ m1 = m2)) /\
  (forall g pp, dpos g (jdisp A Wr Q' request Rsp B Ctx (xh1 J)) = Some pp -> jstat A Wr Q' request Rsp B Ctx (xh1 J) g = JDone ->
     exists mm d y, nth_error (v_dl A Wr Q' request Rsp (f_v A Wr Q' request Rsp (b_f A Wr Q' request Rsp B Ctx (xh1 J)))) mm = Some d /\
       d_fin Rsp d = true /\ Owner A Wr Q' request Rsp B Ctx (xh1 J) d g /\
       GeneratedFor A Wr Q' request Rsp (b_f A Wr Q' request Rsp B Ctx (xh1 J)) mm pp /\
       nth_error (b_dl A Wr Q' request Rsp B Ctx (xh1 J)) mm = Some y /\ eqv y (d_rsp Rsp d)) /\
  (forall pp g1 r, nth_error (xdisp J) pp = Some (g1, r) ->
     exists x q m g2 k gn j, nth_error (xmap J) g1 = Some (x, q) /\ r = h1_req t q /\
       ReqValid p m q /\ RequestMethod p (xh2 J) x g2 (H2Msg.q_method q) /\
       JId A Wr Q' request Rsp B Ctx (xh1 J) g1 pp k gn j /\
       req_method r = H2Msg.q_method q /\ req_body r = mbody m /\
       (forall g2' m', RequestMethod p (xh2 J) x g2' m' -> g2' = g2 /\ m' = H2Msg.q_method q) /\
       (forall mm le, nth_error (xlog J) mm = Some le -> l_src Q' le = Some pp ->
          R (l_q Q' le) (view (fwd r)) /\ (l_slot Q' le, l_gen Q' le, l_idx Q' le) = (k, gn, j))) /\
  (forall i i' k gn j j' pp pp', i < i' ->
     nth_error (xsent J) i = Some (k, gn, j, pp) -> nth_error (xsent J) i' = Some (k, gn, j', pp') -> j < j').
Proof.
  intros H. pose proof (x_b J H) as Hb. split; [exact (x_inv J H)|]. split.
  { destruct (x_proj2 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx J H) as (s0 & es & ls & I0 & Rn & Em).
    exists s0, es, ls. split; [exact I0|]. split; [exact Rn|]. split; [exact Em|].
    destruct (es240 lim d0 dec info qd0 qdec p W2 s0 es _ ls I0 Rn) as (_ & _ & Rs & _).
    intros l x m r Hl Bl. destruct (Rs l x m r Hl Bl) as (V & G & U & _). auto. }
  split.
  { destruct (es180_joint A Wr Qv Q' request wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hcx _ Hb) as (_ & Dn & _).
    exact Dn. }
  split.
  - intros pp g1 r Ed. destruct (x_chain J pp g1 r H Ed) as (x & q & m & g2 & k & gn & j & Em & Er & V & Rm & Id).
    destruct (x_preserve J pp g1 r x q H Ed Em) as (_ & Me & _ & Bo & Cm).
    exists x, q, m, g2, k, gn, j. split; [exact Em|]. split; [exact Er|]. split; [exact V|]. split; [exact Rm|]. split; [exact Id|].
    split; [exact Me|]. split; [exact (Bo m V)|]. split.
    + intros g2' m' Rm'. destruct (rm_unique p _ x g2' m' g2 _ Rm' Rm) as (Eg & Em'). auto.
    + intros mm le Eg Ep. destruct (Cm mm le Eg Ep) as (Rr & Es). split; [exact Rr|].
      destruct Id as (r1 & _ & Es1). rewrite Es in Es1. injection Es1 as -> -> ->. reflexivity.
  - intros i i' k gn j j' pp pp' Lt E1 E2. exact (x_order J i i' k gn j j' pp pp' H Lt E1 E2).
Qed.

End Main.
