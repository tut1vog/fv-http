(** * ES-VI-F3 (file ESE2E): the bidirectional cross-protocol end-to-end theorem

    ES341–ES348, ES350 and INV231–INV240.  No new execution model: the
    full-buffering joint execution of ES330 ([ESXResp.YR]) and the
    streaming joint execution of ES340 ([ESXStream.ZR]) are composed as
    they are.

    - ES341: [Safe7], [DelivSafe], [EndToEndSafe]: one predicate, the
      same for both paths, over a state of the path.  It is parametrised
      by four relations each path reads off its own state ([orig]: the
      original request of an HTTP/2 stream; [reqi]: what is kept of the
      request; [ans]: the forwarded answer of a stream; [commit]: the
      original request has a complete back-end commit).  None of the
      four mentions a delivery: they are record lookups of the state;
      the seven properties relate them to the client's validated
      delivery, which is the step of ES240 the theorem quantifies over.
    - The seven properties: origin uniqueness, request integrity,
      response integrity, association, at most one final answer per
      stream, lifecycle isolation (the codec synchronisation [CSync] of
      the path, which keeps fresh generations at the initial encoder
      state and plans only on existing streams; run-level parts in
      [es347_*]) and early-response soundness (an early answer's request
      has no back-end commit, a final answer's request has one).
    - [es350_buffered], [es350_streaming], [es350]: every reachable state
      of either path is [EndToEndSafe]; [es350] under one record of
      contracts [E2EContracts] shared by both paths.
    - ES342–ES348: the identity chains, the normal and early
      correspondences, semantic preservation, the common guarantees and
      the differences, isolation along runs, the IP/SD bridge of ES270
      on the same witness ([ESE2EBridge]); the whole body on the
      streaming normal path ([ESE2EBody], INV235); one instance of every
      contract and five scenarios ([ESE2EWitness], ES349). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint INVJLife.
From FvHttp Require H2Frame H2Msg H2Resp.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame INVFrame ESFrameMain
  ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXRoute ESRespConv ESXResp ESXSync.
From FvHttp Require Import ESStream ESStreamLife ESStreamResp ESStreamRoute ESXStream.
Import ListNotations.

(** ** ES341: the end-to-end observation and the seven properties *)
Section Safe.
Context {Q D E Ex Org : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.

Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).

(** One validated delivery [(x, mt, M)] on the HTTP/2 side [b] of a path
    state, against the path's relations, for the original request [o],
    the interim responses [ins], the final response [r] and the kind [k]
    ([true]: an early answer). *)
Record Safe7 (b : bstate Q D E) (orig : key -> Org -> Prop) (reqi : Org -> bytes -> Prop)
    (ans : key -> Org -> bytes -> list Response.response -> Response.response -> bool -> Prop) (commit : Org -> Prop)
    (x : key) (mt : bytes) (M : xmsg) (o : Org) (ins : list Response.response) (r : Response.response) (k : bool) : Prop := {
  (** Origin uniqueness: the delivered stream has one original request. *)
  s7_origin : orig x o /\ forall o', orig x o' -> o' = o;
  (** Request integrity: what the path keeps of the request, for the
      method the client validated against, which is the stream's
      verified method. *)
  s7_request : reqi o mt /\ exists g, RequestMethod p b x g mt;
  (** Response integrity: the delivered message is the conversion of the
      answer and preserves it. *)
  s7_response : RespValid p mt M /\ cv_seq p mt ins r = Some M /\ RespPreserved mt ins r M;
  (** Association: the answer was forwarded to this stream for [o]. *)
  s7_assoc : ans x o mt ins r k;
  (** At most once: it is the only final answer forwarded to the stream. *)
  s7_once : forall o' mt' ins' r' k', ans x o' mt' ins' r' k' -> o' = o /\ mt' = mt /\ ins' = ins /\ r' = r /\ k' = k;
  (** Early-response soundness: an early answer's request has no
      back-end commit; a final answer's request has one. *)
  s7_early : (k = true -> ~ commit o) /\ (k = false -> commit o) }.

Definition DelivSafe b orig reqi ans commit (x : key) (mt : bytes) (M : xmsg) : Prop :=
  exists o ins r k, Safe7 b orig reqi ans commit x mt M o ins r k.

(** INV231: the end-to-end conclusion of a path state with HTTP/2 side
    [b], codec plan [pl] and encoder states [en]. *)
Record EndToEndSafe (b : bstate Q D E) (pl : key -> list dev) (en : nat -> nat -> Ex) orig reqi ans commit : Prop := {
  e2e_deliv : forall e2 s' l x mt M, step2 b e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
    DelivSafe b orig reqi ans commit x mt M;
  (** Lifecycle isolation (state part): the codec synchronisation; a
      slot and generation without a stream is at the initial encoder
      state, and only existing streams have a plan. *)
  e2e_iso : CSync dec info en0 Sy pl en (bx b) }.

(** INV234: the identity map read both ways.  Backwards, a delivery has
    one original request; forwards, for the original request of the
    stream, the delivery is the conversion of the answer forwarded for
    it, and of no other. *)
Theorem deliv_bidir b orig reqi ans commit x mt M : DelivSafe b orig reqi ans commit x mt M ->
  (exists o, orig x o /\ forall o', orig x o' -> o' = o) /\
  forall o, orig x o -> exists ins r k, ans x o mt ins r k /\ cv_seq p mt ins r = Some M /\
    forall o' mt' ins' r' k', ans x o' mt' ins' r' k' -> o' = o /\ mt' = mt /\ ins' = ins /\ r' = r /\ k' = k.
Proof.
  intros (o & ins & r & k & [[Or Ou] _ [_ [Sq _]] As On _]). split; [exists o; auto|].
  intros o' Or'. rewrite (Ou o' Or'). exists ins, r, k. split; [exact As|]. split; [exact Sq|exact On].
Qed.

(** ES345: semantic preservation of one delivery, request and response. *)
Theorem es345 b orig reqi ans commit x mt M : DelivSafe b orig reqi ans commit x mt M ->
  exists o ins r, orig x o /\ reqi o mt /\ (exists g, RequestMethod p b x g mt) /\
    RespValid p mt M /\ cv_seq p mt ins r = Some M /\ RespPreserved mt ins r M.
Proof.
  intros (o & ins & r & k & [[Or _] [Rq Rm] [V [Sq Pr]] _ _ _]). exists o, ins, r. split; [exact Or|]. split; [exact Rq|]. split; [exact Rm|]. split; [exact V|]. split; [exact Sq|exact Pr].
Qed.

(** ES343: a normal (final) answer: forward and backward, with the
    back-end commit of the original request. *)
Theorem es343 b orig reqi ans commit x mt M : DelivSafe b orig reqi ans commit x mt M ->
  forall o ins r, orig x o -> ans x o mt ins r false -> commit o /\ cv_seq p mt ins r = Some M.
Proof.
  intros (o & ins & r & k & [[Or Ou] _ [_ [Sq _]] As On [_ Fc]]) o' ins' r' Or' As'.
  destruct (On o' mt ins' r' false As') as (-> & _ & -> & -> & <-). split; [exact (Fc eq_refl)|exact Sq].
Qed.

(** ES344: an early answer: forward and backward, without any back-end
    commit of the original request. *)
Theorem es344 b orig reqi ans commit x mt M : DelivSafe b orig reqi ans commit x mt M ->
  forall o ins r, orig x o -> ans x o mt ins r true -> ~ commit o /\ cv_seq p mt ins r = Some M.
Proof.
  intros (o & ins & r & k & [[Or Ou] _ [_ [Sq _]] As On [Ec _]]) o' ins' r' Or' As'.
  destruct (On o' mt ins' r' true As') as (-> & _ & -> & -> & <-). split; [exact (Ec eq_refl)|exact Sq].
Qed.

End Safe.

(** ** The full-buffering path *)
Section Buffered.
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
Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).
Hypotheses (Hrd : RdOnline Rsp B Ctx ser wok cls rd eqv) (Hcx : forall q l, R q (view (fwd l)) -> qctx q = lctx l).
Variable rof : Rsp -> Response.response.
Variable Ex : Type.
Variable enc : Ex -> list field -> Ex * bytes.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.
Hypothesis sy_init : Sy en0 d0.
Hypothesis sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d'.
Hypothesis Hinfo : forall fs, info fs = info_st fs.

Local Abbreviation xst := (@ESXJoint.xst Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xh2 := (@ESXJoint.xh2 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xh1 := (@ESXJoint.xh1 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xmap := (@ESXJoint.xmap Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation vdl := (fun J : xst => v_dl A Wr Q' request Rsp (f_v A Wr Q' request Rsp (b_f A Wr Q' request Rsp B Ctx (xh1 J)))).
Local Abbreviation xdisp := (fun J : xst => jdisp A Wr Q' request Rsp B Ctx (xh1 J)).
Local Abbreviation xlog := (fun J : xst => u_log A Wr Q' request (v_u A Wr Q' request Rsp (f_v A Wr Q' request Rsp (b_f A Wr Q' request Rsp B Ctx (xh1 J))))).
Local Abbreviation yrsx := (@yrs Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation yj := (@yj Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation yrt := (@yrt Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation yen := (@yen Q D E A Wr Q' Rsp B Ctx Ex).
Local Abbreviation YRx := (YR lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation insx := (@insx Q D E A Wr Q' Rsp B Ctx rof).
Local Abbreviation planx := (@planx Q D E p A Wr Q' Rsp B Ctx rof).
Local Abbreviation route := (@ESXRoute.route Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation XRx := (XReach lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).

(** The buffered relations, read off the joint state.  The original
    request of a stream is its entry [g1] in the proxy's record [xmap]
    (which is also the HTTP/1.1 submission number). *)
Definition orig_b (J : xst) (x : key) (g1 : nat) : Prop := exists q, nth_error (xmap J) g1 = Some (x, q).

(** What is kept: the HTTP/2 request is valid for a reassembled message
    [m]; its method is [mt]; every dispatch of [g1] is the downgrade,
    with the same method and the message's body; every back-end commit
    of that dispatch agrees with the write. *)
Definition reqi_b (J : xst) (g1 : nat) (mt : bytes) : Prop :=
  exists x q m, nth_error (xmap J) g1 = Some (x, q) /\ H2Msg.q_method q = mt /\ ReqValid p m q /\
    forall pp r, nth_error (xdisp J) pp = Some (g1, r) ->
      r = h1_req t q /\ req_method r = mt /\ req_body r = mbody m /\
      forall mm le, nth_error (xlog J) mm = Some le -> ESRes.l_src Q' le = Some pp -> R (ESRes.l_q Q' le) (view (fwd r)).

(** The forwarded final answer of [x]: entry [n] of the forwarding
    record, sent, the [n]-th back-end response, final, routed to [x],
    for [g1]; the interim answers are all those forwarded to [x]. *)
Definition ans_b (Y : yrsx) (x : key) (g1 : nat) (mt : bytes) (ins : list Response.response) (r : Response.response) (k : bool) : Prop :=
  exists n d q F, nth_error (yrt Y) n = Some (x, Some F) /\ nth_error (vdl (yj Y)) n = Some d /\ d_fin Rsp d = true /\
    nth_error (xmap (yj Y)) (d_cl Rsp d) = Some (x, q) /\ g1 = d_cl Rsp d /\ mt = H2Msg.q_method q /\
    r = rof (d_rsp Rsp d) /\ ins = insx (yj Y) (yrt Y) x /\ route (yj Y) d = Some x /\ k = false.

(** A back-end commit of a dispatch of [g1]. *)
Definition commit_b (J : xst) (g1 : nat) : Prop :=
  exists pp r mm le, nth_error (xdisp J) pp = Some (g1, r) /\ nth_error (xlog J) mm = Some le /\ ESRes.l_src Q' le = Some pp.

Lemma yr_xr Y : YRx Y -> XRx (yj Y).
Proof. intros Hy. exact (proj1 (yinv_reach lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0 Y Hy)). Qed.

(** ES342 (buffered): the identity chain of a dispatch, each link
    injective (ES250's [x_chain], [x_inj], on the same joint state). *)
Theorem es342_buffered Y pp g1 r : YRx Y -> nth_error (xdisp (yj Y)) pp = Some (g1, r) ->
  exists x q m g2 k gn j, nth_error (xmap (yj Y)) g1 = Some (x, q) /\ r = h1_req t q /\
    ReqValid p m q /\ RequestMethod p (xh2 (yj Y)) x g2 (H2Msg.q_method q) /\
    JId A Wr Q' request Rsp B Ctx (xh1 (yj Y)) g1 pp k gn j /\
    (forall pp' g1' x' q' g2' k' gn' j', nth_error (xmap (yj Y)) g1' = Some (x', q') ->
       RequestMethod p (xh2 (yj Y)) x' g2' (H2Msg.q_method q') -> JId A Wr Q' request Rsp B Ctx (xh1 (yj Y)) g1' pp' k' gn' j' ->
       (pp = pp' <-> g1 = g1') /\ (g1 = g1' <-> x = x') /\ (x = x' <-> g2 = g2') /\ ((k, gn, j) = (k', gn', j') <-> pp = pp')).
Proof.
  intros Hy Ed. pose proof (yr_xr Y Hy) as Xr.
  destruct (x_chain lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ pp g1 r Xr Ed)
    as (x & q & m & g2 & k & gn & j & Em & Er & V & Rm & Id).
  exists x, q, m, g2, k, gn, j. split; [exact Em|]. split; [exact Er|]. split; [exact V|]. split; [exact Rm|]. split; [exact Id|].
  intros pp' g1' x' q' g2' k' gn' j' Em' Rm' Id'.
  exact (x_inj lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ pp pp' g1 g1' x x' q q' g2 g2' k k' gn gn' j j'
           Xr Em Em' Rm Rm' Id Id').
Qed.

(** ES343 (buffered), ES345: a validated delivery, with everything the
    buffered path keeps. *)
Theorem es350_buffered_deliv Y e2 s' l x mt M : YRx Y -> step2 (xh2 (yj Y)) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  DelivSafe p (xh2 (yj Y)) (orig_b (yj Y)) (reqi_b (yj Y)) (ans_b Y) (commit_b (yj Y)) x mt M.
Proof.
  intros Hy S2 Br. pose proof (yr_xr Y Hy) as Xr.
  destruct (deliv_source lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0
              Y e2 s' l x mt M Hy S2 Br) as (V & n & d & q & F & En0 & Ed & Fd & Eq & Mt & Er & Ow & _ & _ & Other).
  destruct (es330 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0 Sy sy_init sy_step Hinfo
              Y e2 s' l x mt M Hy S2 Br) as (n' & d' & q' & F' & En' & Ed' & Fd' & Eq' & Mt' & Er' & Ow' & Sq & Pr).
  assert (Nn : n' = n).
  { destruct (Nat.eq_dec n' n) as [Ee|Ne]; [exact Ee|]. destruct (Other n' F' En' Ne) as (d2 & E2 & F2). congruence. }
  subst n'. rewrite Ed in Ed'. injection Ed' as <-. rewrite Eq in Eq'. injection Eq' as <-.
  destruct (x_h2 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ Xr) as (Bi & Nd & Src).
  destruct (es250 lim d0 dec info qd0 qdec p W2 t A Wr Qv Q' wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd eqv qctx lctx Hf Hs Hrd Hcx _ Xr)
    as (_ & (s0 & es & ls & _ & _ & _ & Rs) & _ & Ch & _).
  exists (d_cl Rsp d), (insx (yj Y) (yrt Y) x), (rof (d_rsp Rsp d)), false. split.
  - (* origin *)
    split; [exists q; exact Eq|]. intros o' (q2 & E2). exact (nodup_fst_nth _ o' (d_cl Rsp d) x q2 q Nd E2 Eq).
  - (* request *)
    split; [|destruct (bresp_sound lim d0 dec info qd0 qdec p W2 _ _ _ _ x mt M Bi S2 Br) as (_ & _ & g & _ & _ & _ & _ & _ & _ & Rm & _); exists g; exact Rm].
    destruct (Src x q (nth_error_In _ _ Eq)) as (m & g & Vq & _).
    exists x, q, m. split; [exact Eq|]. split; [symmetry; exact Mt|]. split; [exact Vq|].
    intros pp r Edp.
    destruct (x_preserve lim d0 dec info qd0 qdec p W2 t A Wr Qv Q' wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx Hf Hs
                _ pp (d_cl Rsp d) r x q Xr Edp Eq) as (Er2 & Me & _ & Bo & Cm).
    split; [exact Er2|]. split; [rewrite Me; symmetry; exact Mt|].
    split; [exact (Bo m Vq)|]. intros mm le El Ep. exact (proj1 (Cm mm le El Ep)).
  - (* response *)
    split; [exact V|]. split; [exact Sq|exact Pr].
  - (* association *)
    exists n, d, q, F. repeat split; first [exact En0|exact Ed|exact Fd|exact Eq|exact Mt|exact Er|reflexivity].
  - (* at most once *)
    intros o' mt' ins' r' k' (n2 & d2 & q2 & F2 & E2 & Ed2 & Fd2 & Eq2 & -> & -> & -> & -> & _ & ->).
    destruct (Nat.eq_dec n2 n) as [->|Ne]; [|destruct (Other n2 F2 E2 Ne) as (d3 & E3 & F3); congruence].
    rewrite Ed in Ed2. injection Ed2 as <-. rewrite Eq in Eq2. injection Eq2 as <-. rewrite Mt. auto.
  - (* early-response soundness: a buffered answer is final and its request committed *)
    split; [intros Ee; discriminate Ee|intros _].
    destruct Ow' as (g1 & Own & Cl). pose proof Own as (pp & Dp & Co & _).
    destruct (dpos_some _ _ _ Dp) as (r & Edp).
    pose proof (x_b lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ Xr) as Hb.
    pose proof (proj2 (bytes_queue A Wr Qv Q' request wb view R P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx Hf Hs (xh1 (yj Y)) n d pp Hb Ed) Co)
      as (d1 & pos & idx & mm & le & _ & _ & _ & El & _ & _ & _ & Es).
    exists pp, r, mm, le. subst g1. auto.
Qed.

(** ES350 (buffered entry). *)
Theorem es350_buffered Y : YRx Y ->
  EndToEndSafe lim d0 dec info qd0 qdec p W2 en0 Sy (xh2 (yj Y)) (planx (yj Y) (yrt Y)) (yen Y)
    (orig_b (yj Y)) (reqi_b (yj Y)) (ans_b Y) (commit_b (yj Y)).
Proof.
  intros Hy. split.
  - intros e2 s' l x mt M S2 Br. exact (es350_buffered_deliv Y e2 s' l x mt M Hy S2 Br).
  - exact (ysync_reach lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0 Sy sy_init sy_step Y Hy).
Qed.

(** ** ES347, INV237, INV238 along runs (buffered) *)
Local Abbreviation YStepx := (YStep lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc).
Local Abbreviation yev := (@yev Q Wr Rsp).

(** The executions from [Y]. *)
Definition YPath (Y Y' : yrsx) : Prop := Reach yrsx yev (fun Y0 => Y0 = Y) YStepx Y'.

Lemma ystep_prefix Y e Y' : YStepx Y e Y' ->
  (exists l, yrt Y' = yrt Y ++ l) /\ (exists l, vdl (yj Y') = vdl (yj Y) ++ l) /\ (exists l, xmap (yj Y') = xmap (yj Y) ++ l).
Proof.
  intros St. destruct St as [J e0 J' rt en lg Xs Ns|J rt en lg d x Ed Er El|J rt en lg d x q Ed Eq Pn|J rt en lg d x q dd F s' ls Ed Eq El Go Pf Rn];
    cbn [ESXResp.yj ESXResp.yrt].
  - destruct (xstep_prefix lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx J e0 J' Xs) as (Vl & Xm & _).
    split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exact Vl|exact Xm].
  - split; [eexists; reflexivity|]. split; exists []; rewrite app_nil_r; reflexivity.
  - split; [eexists; reflexivity|]. split; exists []; rewrite app_nil_r; reflexivity.
  - split; [eexists; reflexivity|]. split; exists []; rewrite app_nil_r; reflexivity.
Qed.

Lemma ypath_prefix Y Y' : YPath Y Y' ->
  (exists l, yrt Y' = yrt Y ++ l) /\ (exists l, vdl (yj Y') = vdl (yj Y) ++ l) /\ (exists l, xmap (yj Y') = xmap (yj Y) ++ l).
Proof.
  intros H. induction H as [Y0 ->|Y0 e Y1 _ ((l1 & E1) & (v1 & V1) & (m1 & M1)) St].
  - split; [|split]; exists []; rewrite app_nil_r; reflexivity.
  - destruct (ystep_prefix Y0 e Y1 St) as ((l2 & E2) & (v2 & V2) & (m2 & M2)).
    split; [exists (l1 ++ l2); rewrite E2, E1, app_assoc; reflexivity|].
    split; [exists (v1 ++ v2); rewrite V2, V1, app_assoc; reflexivity|exists (m1 ++ m2); rewrite M2, M1, app_assoc; reflexivity].
Qed.

Lemma ypath_reach Y Y' : YRx Y -> YPath Y Y' -> YRx Y'.
Proof. intros Hy H. induction H as [Y0 ->|Y0 e Y1 _ IH St]; [exact Hy|exact (RNext _ _ _ _ _ e _ IH St)]. Qed.

(** INV237 (buffered): along one execution, every validated delivery on
    a stream answers the same forwarded final response: the same entry
    of the forwarding record, the same back-end response, the same
    original request and the same method. *)
Theorem es347_once_buffered Y Y' e2 s' l x mt M e2' s'' l' mt' M' : YRx Y -> YPath Y Y' ->
  step2 (xh2 (yj Y)) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  step2 (xh2 (yj Y')) e2' = Some (s'', l') -> bresp l' = Some (x, mt', M') ->
  mt' = mt /\ exists n d F, nth_error (yrt Y) n = Some (x, Some F) /\ nth_error (vdl (yj Y)) n = Some d /\ d_fin Rsp d = true /\
    forall o ins r k, ans_b Y' x o mt' ins r k -> o = d_cl Rsp d /\ r = rof (d_rsp Rsp d).
Proof.
  intros Hy Hp S2 Br S2' Br'. pose proof (ypath_reach Y Y' Hy Hp) as Hy'.
  destruct (ypath_prefix Y Y' Hp) as ((lr & Er) & (lv & Ev) & (lm & Em)).
  destruct (deliv_source lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0
              Y e2 s' l x mt M Hy S2 Br) as (_ & n & d & q & F & En & Ed & Fd & Eq & Mt & _).
  destruct (deliv_source lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx rof Ex enc en0
              Y' e2' s'' l' x mt' M' Hy' S2' Br') as (_ & n' & d' & q' & F' & En' & Ed' & Fd' & Eq' & Mt' & _ & _ & _ & _ & Other').
  assert (En2 : nth_error (yrt Y') n = Some (x, Some F)) by (rewrite Er; rewrite nth_error_app1; [exact En|apply nth_error_Some; rewrite En; discriminate]).
  assert (Ed2 : nth_error (vdl (yj Y')) n = Some d) by (rewrite Ev; rewrite nth_error_app1; [exact Ed|apply nth_error_Some; rewrite Ed; discriminate]).
  assert (Eq2 : nth_error (xmap (yj Y')) (d_cl Rsp d) = Some (x, q))
    by (rewrite Em; rewrite nth_error_app1; [exact Eq|apply nth_error_Some; rewrite Eq; discriminate]).
  assert (Nn : n = n').
  { destruct (Nat.eq_dec n n') as [Ee|Ne]; [exact Ee|]. destruct (Other' n F En2 Ne) as (d3 & E3 & F3). congruence. }
  subst n'. rewrite Ed2 in Ed'. injection Ed' as <-. rewrite Eq2 in Eq'. injection Eq' as <-.
  split; [rewrite Mt, Mt'; reflexivity|]. exists n, d, F. split; [exact En|]. split; [exact Ed|]. split; [exact Fd|].
  intros o ins r k (n2 & d2 & q2 & F2 & E2 & Ed3 & Fd2 & Eq3 & -> & _ & -> & _).
  destruct (Nat.eq_dec n2 n) as [->|Ne]; [|destruct (Other' n2 F2 E2 Ne) as (d4 & E4 & F4); congruence].
  rewrite Ed2 in Ed3. injection Ed3 as <-. auto.
Qed.

(** ES347 (buffered, guard): frames are forwarded only to a stream that
    ES240 still lets take a response, in its own generation. *)
Theorem es347_send_buffered Y e Y' x F : YStepx Y e Y' -> yrt Y' = yrt Y ++ [(x, Some F)] ->
  ESXRoute.elig (xh2 (yj Y)) x = true /\ gen_ok (xh2 (yj Y)) x = true.
Proof.
  intros St Er. destruct St as [J e0 J' rt en lg Xs Ns|J rt en lg d x0 Ed Er0 El|J rt en lg d x0 q Ed Eq Pn|J rt en lg d x0 q dd F0 s' ls Ed Eq El Go Pf Rn];
    cbn [ESXResp.yj ESXResp.yrt] in *.
  - exfalso. apply (f_equal (@length _)) in Er. rewrite length_app in Er. cbn in Er. lia.
  - apply app_inv_head in Er. discriminate Er.
  - apply app_inv_head in Er. discriminate Er.
  - apply app_inv_head in Er. injection Er as <- _. auto.
Qed.

End Buffered.

(** ** The streaming path *)
Section Streaming.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable Ex : Type.
Variable enc : Ex -> list field -> Ex * bytes.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.
Hypothesis sy_init : Sy en0 d0.
Hypothesis sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d'.
Variables (H R B P : Type).
Variable hv : list field -> option H.
Variable hd : R -> H.
Variable bd : R -> bytes.
Variable sfin : H -> bytes -> list field -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable slim : H -> nat.
Variable bp : mreader B byte.
Variable Obs : R -> B -> Prop.
Variable rf : B -> P.
Variable ef : bytes -> option P.
Hypotheses (Mo : Mono H Tp) (Pc : PrefixC H R hd bd Tf Tp) (Fc : FinC H R (list field) hd bd sfin).
Hypotheses (Iv : IVSound H R (list field) sfin iv) (Lc : LimC H R (list field) sfin Tf slim)
  (Fa : Faith H R (list field) B sfin Tf bp Obs) (St : Stab B bp).
Hypothesis EfC : ef [] = None.
Variable hm : H -> bytes.
Hypothesis HvC : forall fs h, hv fs = Some h -> hmeth p fs = Some (hm h).
Variable rof : P -> Response.response.
Hypothesis Hinfo : forall fs, info fs = info_st fs.

Local Abbreviation zst := (@zst Q D E Ex H R B P).
Local Abbreviation zw := (@zw Q D E Ex H R B P).
Local Abbreviation zb := (@zb Q D E Ex H R B P).
Local Abbreviation zrt := (@zrt Q D E Ex H R B P).
Local Abbreviation zen := (@zen Q D E Ex H R B P).
Local Abbreviation srs := (ESStreamRoute.srs H R B P key).
Local Abbreviation sm := (ESStreamRoute.sm H R B P key).
Local Abbreviation sfw := (ESStreamRoute.sfw H R B P key).
Local Abbreviation look := (ESStreamRoute.look key).
Local Abbreviation sR := (ESXStream.sR H R B P).
Local Abbreviation lh := (ESStreamLife.l_h H R).
Local Abbreviation lin := (ESStreamLife.l_in H R).
Local Abbreviation rl := (fun W : srs => ESStreamResp.r_l H R B P (ESStreamRoute.sr H R B P key W)).
Local Abbreviation ZRx := (@ZR Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 H R B P hv sfin Tf Tp iv slim bp rf ef rof).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation zitems := (ESXStream.zitems P rof).
Local Abbreviation zplan := (ESXStream.zplan p P rof).

(** The streaming relations, read off the joint state.  The original
    request of a stream is the front-end request started from it. *)
Definition orig_s (Z : zst) (x : key) (j : nat) : Prop := look (sm (zw Z)) j = Some x.

(** What is kept: the front end's validated head has the method [mt],
    which is the stream's verified method; the body the front end took
    is a prefix of the stream's received DATA. *)
Definition reqi_s (Z : zst) (j : nat) (mt : bytes) : Prop :=
  exists rq h x y, sR (zw Z) j = Some rq /\ lh rq = Some h /\ hm h = mt /\ look (sm (zw Z)) j = Some x /\
    qfind (bqs (zb Z)) x = Some y /\ qmeth p y = Some mt /\ prefix (lin rq) (dbody y).

(** The forwarded answer of [x]: entry [n] of the forwarding record,
    sent, the back-end response [r0] of kind [k] ([true]: early), for
    the request [j] started from [x]; no interim answers. *)
Definition ans_s (Z : zst) (x : key) (j : nat) (mt : bytes) (ins : list Response.response) (r : Response.response) (k : bool) : Prop :=
  exists n r0 F, nth_error (zrt Z) n = Some (x, Some (mt, r0, F)) /\ nth_error (sfw (zw Z)) n = Some (x, r0, k, true) /\
    look (sm (zw Z)) j = Some x /\ r = rof r0 /\ ins = [].

(** A back-end commit of request [j], at some position of some
    connection generation. *)
Definition commit_s (Z : zst) (j : nat) : Prop :=
  exists b g k c, nth_error (s_ids H R B (rl (zw Z)) b g) k = Some j /\ nth_error (s_bc H R B (rl (zw Z)) b g) k = Some c.

Lemma zitems_two (rt : list (key * option (bytes * P * list xframe))) x n n' a a' :
  n <> n' -> nth_error rt n = Some (x, Some a) -> nth_error rt n' = Some (x, Some a') -> 2 <= length (zitems rt x).
Proof.
  revert n n'. induction rt as [|e rt IH]; intros n n' Ne En En'; [destruct n; discriminate En|].
  unfold zitems in *. cbn [flat_map]. rewrite length_app.
  destruct n as [|n], n' as [|n']; cbn in En, En'.
  - lia.
  - injection En as ->. destruct a as ((m, r), F). cbn. rewrite keyeq_refl. cbn.
    assert (L : 1 <= length (flat_map (zsel P rof x) rt)).
    { apply nth_error_In in En'. destruct a' as ((m', r'), F').
      assert (I : In (true, m', rof r') (flat_map (zsel P rof x) rt)).
      { apply in_flat_map. exists (x, Some (m', r', F')). split; [exact En'|]. cbn. rewrite keyeq_refl. left. reflexivity. }
      destruct (flat_map (zsel P rof x) rt); [destruct I|cbn; lia]. }
    lia.
  - injection En' as ->. destruct a' as ((m, r), F). cbn. rewrite keyeq_refl. cbn.
    assert (L : 1 <= length (flat_map (zsel P rof x) rt)).
    { apply nth_error_In in En. destruct a as ((m', r'), F').
      assert (I : In (true, m', rof r') (flat_map (zsel P rof x) rt)).
      { apply in_flat_map. exists (x, Some (m', r', F')). split; [exact En|]. cbn. rewrite keyeq_refl. left. reflexivity. }
      destruct (flat_map (zsel P rof x) rt); [destruct I|cbn; lia]. }
    lia.
  - assert (Ne' : n <> n') by lia. pose proof (IH n n' Ne' En En'). lia.
Qed.

(** ES342 (streaming), INV232, INV233: the identity chain of a front-end
    request: its HTTP/2 stream, whose core stream carries the original
    submission; the stream is started by this request only; the request
    is at one position of one back-end connection generation at most. *)
Theorem es342_streaming Z j rq : ZRx Z -> sR (zw Z) j = Some rq ->
  exists x, look (sm (zw Z)) j = Some x /\
    (exists y, qfind (bqs (zb Z)) x = Some y /\ qkey y = x /\ (exists t, In t (core_of (zb Z)) /\ skey t = x /\ ssub t = qsub y)) /\
    (forall j', look (sm (zw Z)) j' = Some x -> j' = j) /\
    (forall b g k b' g' k', nth_error (s_ids H R B (rl (zw Z)) b g) k = Some j -> nth_error (s_ids H R B (rl (zw Z)) b' g') k' = Some j ->
       b' = b /\ g' = g /\ k' = k).
Proof.
  intros Hr Ej.
  destruct (zinv_reach lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
              Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Z Hr) as (Si & _ & (I1 & _) & _).
  destruct (I1 j rq Ej) as (x & Lj). exists x. split; [exact Lj|].
  destruct (es332 lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
              Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Z j x Hr Lj) as (Yx & U).
  split; [exact Yx|]. split; [exact U|].
  pose proof Si as ((Li & _) & _). pose proof Li as (_ & Lid & Lnd & _).
  intros b g k b' g' k' E1 E2.
  destruct (proj1 (Lid b g j) (nth_error_In _ _ E1)) as (r1 & R1 & C1).
  destruct (proj1 (Lid b' g' j) (nth_error_In _ _ E2)) as (r2 & R2 & C2).
  rewrite R1 in R2. injection R2 as <-. rewrite C1 in C2. injection C2 as <- <-.
  split; [reflexivity|]. split; [reflexivity|].
  apply (proj1 (NoDup_nth_error _) (Lnd b g)); [apply nth_error_Some; rewrite E2; discriminate|rewrite E1, E2; reflexivity].
Qed.

(** ES343, ES344 (streaming), ES345: a validated delivery, with
    everything the streaming path keeps. *)
Theorem es350_streaming_deliv Z e2 s' l x mt M : ZRx Z -> step2 (zb Z) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  DelivSafe p (zb Z) (orig_s Z) (reqi_s Z) (ans_s Z) (commit_s Z) x mt M.
Proof.
  intros Hr S2 Br.
  destruct (@es340_deliv Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
              Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Hinfo Z e2 s' l x mt M Hr S2 Br)
    as (n & r & f & F & j & rq & h & y & En & Zi & Ef & Lj & Uj & Ej & Eh & Hm & Y & Pf & Rm & V & Sq & Pr & Fin & Ear).
  exists j, [], (rof r), f. split.
  - split; [exact Lj|]. intros j' L'. exact (Uj j' L').
  - split; [|exact Rm]. exists rq, h, x, y. split; [exact Ej|]. split; [exact Eh|]. split; [exact Hm|]. split; [exact Lj|].
    split; [exact Y|]. split; [|exact Pf].
    destruct Rm as (g & Rm). rewrite <- Hm.
    destruct (es333 lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
                Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Z j rq x y h Hr Ej Lj Y Eh) as (Qm & _). exact Qm.
  - split; [exact V|]. split; [exact Sq|exact Pr].
  - exists n, r, F. auto.
  - intros j' mt' ins' r' k' (n' & r1 & F1 & En' & Ef' & Lj' & -> & ->).
    assert (Nn : n' = n).
    { destruct (Nat.eq_dec n' n) as [Ee|Ne]; [exact Ee|]. exfalso.
      pose proof (zitems_two (zrt Z) x n' n _ _ Ne En' En) as L2. rewrite Zi in L2. cbn in L2. lia. }
    subst n'. rewrite En in En'. injection En' as <- <- <-. rewrite Ef in Ef'. injection Ef' as <-.
    rewrite (Uj j' Lj'). auto.
  - split.
    + intros -> (b & g & k & c & Ei & Ec). destruct (Ear eq_refl) as (_ & _ & _ & _ & _ & _ & _ & _ & No).
      rewrite (No b g k Ei) in Ec. discriminate Ec.
    + intros ->. destruct (Fin eq_refl) as (b & g & k & q & m & a & e & t & Ei & Ec & _).
      exists b, g, k, (m, a, e). auto.
Qed.

(** ES350 (streaming entry). *)
Theorem es350_streaming Z : ZRx Z ->
  EndToEndSafe lim d0 dec info qd0 qdec p W2 en0 Sy (zb Z) (zplan (zrt Z)) (zen Z) (orig_s Z) (reqi_s Z) (ans_s Z) (commit_s Z).
Proof.
  intros Hr. split.
  - intros e2 s' l x mt M S2 Br. exact (es350_streaming_deliv Z e2 s' l x mt M Hr S2 Br).
  - exact (es337 lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
           Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Z Hr).
Qed.

(** ** ES347, INV237, INV238 along runs (streaming) *)
Local Abbreviation zstepx := (@zstep Q D E lim d0 dec info qd0 qdec p W2 Ex enc H R B P hv sfin Tf Tp iv slim bp rf ef rof).
Local Abbreviation zrunx := (@zrun Q D E lim d0 dec info qd0 qdec p W2 Ex enc H R B P hv sfin Tf Tp iv slim bp rf ef rof).

Lemma zrt_step Z e Z' : zstepx Z e = Some Z' -> exists l, zrt Z' = zrt Z ++ l.
Proof.
  intros Zs. destruct Z as [W b rt en]. unfold zstep in Zs. cbv zeta in Zs. cbn [ESXStream.zw ESXStream.zb ESXStream.zrt ESXStream.zen] in Zs.
  destruct e as [e0|e0|];
  repeat match type of Zs with
  | context [match ?c with _ => _ end] => destruct c
  end; try discriminate Zs; injection Zs as <-; cbn [ESXStream.zrt];
  first [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity].
Qed.

Lemma zrt_run Z es Z' : zrunx Z es = Some Z' -> exists l, zrt Z' = zrt Z ++ l.
Proof.
  revert Z. induction es as [|e es IH]; intros Z Rn; cbn in Rn.
  - injection Rn as <-. exists []. rewrite app_nil_r. reflexivity.
  - destruct (zstepx Z e) as [Z1|] eqn:S1; [|discriminate Rn].
    destruct (zrt_step Z e Z1 S1) as (l1 & E1). destruct (IH Z1 Rn) as (l2 & E2). exists (l1 ++ l2). rewrite E2, E1, app_assoc. reflexivity.
Qed.

(** INV237 (streaming): along one execution, every validated delivery
    on a stream answers the same forwarded response and delivers the
    same message. *)
Theorem es347_once_streaming Z es Z' e2 s' l x mt M e2' s'' l' mt' M' : ZRx Z -> zrunx Z es = Some Z' ->
  step2 (zb Z) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  step2 (zb Z') e2' = Some (s'', l') -> bresp l' = Some (x, mt', M') ->
  mt' = mt /\ M' = M /\ exists n r F, nth_error (zrt Z) n = Some (x, Some (mt, r, F)) /\ nth_error (zrt Z') n = Some (x, Some (mt, r, F)) /\
    forall n' a, nth_error (zrt Z') n' = Some (x, Some a) -> n' = n.
Proof.
  intros Hr Rn S2 Br S2' Br'.
  pose proof (zrun_reach lim d0 dec info qd0 qdec p W2 Ex enc en0 H R B P hv sfin Tf Tp iv slim bp rf ef rof Z es Z' Hr Rn) as Hr'.
  destruct (zrt_run Z es Z' Rn) as (lr & Er).
  destruct (@es340_deliv Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
              Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Hinfo Z e2 s' l x mt M Hr S2 Br)
    as (n & r & f & F & j & rq & h & y & En & Zi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sq & _).
  destruct (@es340_deliv Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
              Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Hinfo Z' e2' s'' l' x mt' M' Hr' S2' Br')
    as (n' & r' & f' & F' & j' & rq' & h' & y' & En' & Zi' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sq' & _).
  assert (En2 : nth_error (zrt Z') n = Some (x, Some (mt, r, F)))
    by (rewrite Er; rewrite nth_error_app1; [exact En|apply nth_error_Some; rewrite En; discriminate]).
  assert (Uq : forall n2 a, nth_error (zrt Z') n2 = Some (x, Some a) -> n2 = n').
  { intros n2 a E2. destruct (Nat.eq_dec n2 n') as [Ee|Ne]; [exact Ee|]. exfalso.
    pose proof (zitems_two (zrt Z') x n2 n' _ _ Ne E2 En') as L2. rewrite Zi' in L2. cbn in L2. lia. }
  pose proof (Uq n _ En2) as Nn. subst n'. rewrite En2 in En'. injection En' as <- <- <-. rewrite Sq in Sq'. injection Sq' as <-.
  split; [reflexivity|]. split; [reflexivity|]. exists n, r, F. split; [exact En|]. split; [exact En2|]. exact Uq.
Qed.

(** ES347 (streaming): a request the front end aborted never has a frame
    sent to its stream again (ES338), on every continuation. *)
Theorem es347_abort_streaming Z es Z' j rq x : ZRx Z -> zrunx Z es = Some Z' -> sR (zw Z) j = Some rq -> ESStreamLife.l_ab H R rq = true ->
  look (sm (zw Z)) j = Some x -> exists l, zrt Z' = zrt Z ++ l /\ forall o, In (x, o) l -> o = None.
Proof.
  intros Hr Rn Ej Ab Lj.
  exact (es338_abort lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
           Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Z es Z' j rq x
           (zinv_reach lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
              Mo Pc Fc Iv Lc Fa St EfC hm HvC rof Z Hr) Rn Ej Ab Lj).
Qed.

End Streaming.

(** ** ES346, ES350: both paths under one record of contracts *)
Section Both.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable Ex : Type.
Variable enc : Ex -> list field -> Ex * bytes.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.
(** The full-buffering back end (ES180) and its conversion. *)
Variable t : tprofile.
Variables (A Wr Qv Q' : Type) (wb : Wr -> list A) (view : Wr -> Qv) (Rv : Q' -> Qv -> Prop) (Pw : Wr -> Prop) (mr : mreader Q' A).
Variable fwd : request -> Wr.
Variable N : nat.
Variable Rsp : Type.
Variable fin : Rsp -> bool.
Variables (Bb Ctx : Type) (ser : Ctx -> Rsp -> list Bb) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
Variable rd : Ctx -> bool -> list Bb -> option (Rsp * list Bb * bool).
Variable eqv : Rsp -> Rsp -> Prop.
Variables (qctx : Q' -> Ctx) (lctx : request -> Ctx).
Variable rofb : Rsp -> Response.response.
(** The streaming front end (ES300) and its conversion. *)
Variables (H R B P : Type).
Variable hv : list field -> option H.
Variable hd : R -> H.
Variable bd : R -> bytes.
Variable sfin : H -> bytes -> list field -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable slim : H -> nat.
Variable bp : mreader B byte.
Variable Obs : R -> B -> Prop.
Variable rf : B -> P.
Variable ef : bytes -> option P.
Variable hm : H -> bytes.
Variable rofs : P -> Response.response.

(** ES349 (statement), INV240: every contract either path needs, in one
    record over one set of parameters: the codec contract and the
    receiver's interim judgement (shared), ES180's contracts (buffered),
    ES300's contracts and the head-method agreement (streaming).  None of
    them mentions a delivery, a route, a commit or a conversion result. *)
Record E2EContracts : Prop := {
  c_sy_init : Sy en0 d0;
  c_sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d';
  c_info : forall fs, info fs = info_st fs;
  c_faithful : faithful_tr wb view Rv Pw mr;
  c_stable : accept_stable mr;
  c_online : RdOnline Rsp Bb Ctx ser wok cls rd eqv;
  c_ctx : forall q l, Rv q (view (fwd l)) -> qctx q = lctx l;
  c_mono : Mono H Tp;
  c_prefix : PrefixC H R hd bd Tf Tp;
  c_fin : FinC H R (list field) hd bd sfin;
  c_iv : IVSound H R (list field) sfin iv;
  c_lim : LimC H R (list field) sfin Tf slim;
  c_faith : Faith H R (list field) B sfin Tf bp Obs;
  c_stab : Stab B bp;
  c_ef : ef [] = None;
  c_hv : forall fs h, hv fs = Some h -> hmeth p fs = Some (hm h) }.

Local Abbreviation YRx := (YR lim d0 dec info qd0 qdec p W2 t A Wr Q' wb Pw mr fwd N Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc en0).
Local Abbreviation ZRx := (@ZR Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 H R B P hv sfin Tf Tp iv slim bp rf ef rofs).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation yj := (@yj Q D E A Wr Q' Rsp Bb Ctx Ex).
Local Abbreviation yrt := (@yrt Q D E A Wr Q' Rsp Bb Ctx Ex).
Local Abbreviation yen := (@yen Q D E A Wr Q' Rsp Bb Ctx Ex).
Local Abbreviation xh2 := (@ESXJoint.xh2 Q D E A Wr Q' Rsp Bb Ctx).

(** The buffered and the streaming instances of the end-to-end
    conclusion, at a joint state of each path. *)
Definition SafeB Y : Prop :=
  EndToEndSafe lim d0 dec info qd0 qdec p W2 en0 Sy (xh2 (yj Y)) (planx p A Wr Q' Rsp Bb Ctx rofb (yj Y) (yrt Y)) (yen Y)
    (@orig_b Q D E A Wr Q' Rsp Bb Ctx (yj Y)) (@reqi_b Q D E p t A Wr Qv Q' view Rv fwd Rsp Bb Ctx (yj Y))
    (@ans_b Q D E A Wr Q' Rsp Bb Ctx rofb Ex Y) (@commit_b Q D E A Wr Q' Rsp Bb Ctx (yj Y)).
Definition SafeS Z : Prop :=
  EndToEndSafe lim d0 dec info qd0 qdec p W2 en0 Sy (@zb Q D E Ex H R B P Z) (zplan p P rofs (@zrt Q D E Ex H R B P Z)) (@zen Q D E Ex H R B P Z)
    (@orig_s Q D E Ex H R B P Z) (@reqi_s Q D E p Ex H R B P hm Z) (@ans_s Q D E Ex H R B P rofs Z) (@commit_s Q D E Ex H R B P Z).

(** ES350: the bidirectional cross-protocol end-to-end theorem.  Under
    one record of contracts, every finite execution of the
    full-buffering path and every finite execution of the streaming path
    ends in a state where every validated delivery the client can make
    next satisfies the seven properties, with the same predicate. *)
Theorem es350 (C : E2EContracts) : (forall Y, YRx Y -> SafeB Y) /\ (forall Z, ZRx Z -> SafeS Z).
Proof.
  destruct C. split.
  - intros Y Hy. exact (es350_buffered lim d0 dec info qd0 qdec p W2 t A Wr Qv Q' wb view Rv Pw mr fwd N Rsp fin Bb Ctx ser wok cls rd eqv qctx lctx
      c_faithful0 c_stable0 c_online0 c_ctx0 rofb Ex enc en0 Sy c_sy_init0 c_sy_step0 c_info0 Y Hy).
  - intros Z Hr. exact (es350_streaming lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy c_sy_init0 c_sy_step0 H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
      c_mono0 c_prefix0 c_fin0 c_iv0 c_lim0 c_faith0 c_stab0 c_ef0 hm c_hv0 rofs c_info0 Z Hr).
Qed.

(** ES346: what the two paths have in common is [EndToEndSafe]; where
    they differ: every buffered answer is final, carries the interim
    answers forwarded before it and its request has a back-end commit,
    and the dispatched body is the whole HTTP/2 body; a streaming answer
    has no interim answers, may be early (then its request has no
    back-end commit), and the front end's body is a prefix of the
    stream's DATA; on the normal path it is the whole of it unless the
    stream's request is bad ([ESE2EBody.es345_body]), on the early path
    only a prefix. *)
Theorem es346 (C : E2EContracts) :
  (forall Y, YRx Y -> SafeB Y /\
     forall x g1 mt ins r k, @ans_b Q D E A Wr Q' Rsp Bb Ctx rofb Ex Y x g1 mt ins r k -> k = false) /\
  (forall Z, ZRx Z -> SafeS Z /\
     forall x j mt ins r k, @ans_s Q D E Ex H R B P rofs Z x j mt ins r k -> ins = []).
Proof.
  destruct (es350 C) as (Hb & Hs). split.
  - intros Y Hy. split; [exact (Hb Y Hy)|]. intros x g1 mt ins r k (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ek). exact Ek.
  - intros Z Hr. split; [exact (Hs Z Hr)|]. intros x j mt ins r k (n0 & r0 & F0 & _ & _ & _ & _ & Ei). exact Ei.
Qed.

End Both.
