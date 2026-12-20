(** * ES-VI-E3-A: from a back-end response to its HTTP/2 stream (ES301–ES305, ES307, ES308, ES310, INV191–INV195, INV197–INV200)

    ES250's joint execution ([ESXJoint.XStep]) carries a request forward:
    HTTP/2 stream [x] → proxy record [xmap] → HTTP/1.1 submission [g1]
    → dispatch [pp] → back-end position [(k, gn, j)].  This file adds the
    proxy's response forwarding on top of it and reads the chain
    backwards, from the HTTP/1.1 responses the front end of the back-end
    connection has handed out ([v_dl], ES180) to the HTTP/2 stream.

    - ES301 [xrs], [xrev], [XRStep]: the joint state plus the proxy's
      forwarding record [xrt]; [XRFwd] takes the next HTTP/1.1 response
      handed out, routes it, and records whether the stream could take it.
    - Routing is the proxy's own record, nothing else: the response goes to
      client [d_cl d], and [route] reads the stream of that client in
      [xmap].  No routing function is assumed.
    - Three properties kept apart: ownership ([route_chain]: whose
      response it is, by the forward chain), eligibility ([elig]: whether
      the stream can still take it, from the HTTP/2 stream state) and
      delivery ([xrt]: what the proxy did with it).
    - Early responses of the streaming model are routed in [ESStreamRoute].

    The response's content is not translated here (ES-VI-E3-B). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESTerm ESLife ESJoint INVJLife ESJointMain.
From FvHttp Require Import ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain.
Import ListNotations.

Section Route.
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

Local Abbreviation vdl := (fun J : xst => v_dl A Wr Q' request Rsp (f_v A Wr Q' request Rsp (b_f A Wr Q' request Rsp B Ctx (xh1 J)))).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation run2 := (ESBi.brun lim d0 dec info qd0 qdec p W2).
Local Abbreviation Own := (Owner A Wr Q' request Rsp B Ctx).
Local Abbreviation JIdX := (JId A Wr Q' request Rsp B Ctx).
Local Abbreviation XB := (x_b lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation XH2 := (x_h2 lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation XSUB := (x_sub_src lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation JINV := (jinv A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation VINV := (breach_vinv A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation VRB := (vreach_b A Wr Q' request wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation SPRE := (sent_prefix A Wr Q' request wb P mr fwd Rsp fin B Ctx ser wok cls rd qctx lctx).

(** ** ES301: the joint state with the proxy's response forwarding *)

(** The HTTP/2 stream state of [x], from the stream lifecycle of ES190. *)
Definition sstat2 (s : bstate Q D E) (x : key) : option sst := sstat (core (base (fl (bx s)))) x.

(** Eligibility: the stream exists and is not finished or reset. *)
Definition elig (s : bstate Q D E) (x : key) : bool :=
  match sstat2 s x with Some st => negb (terminal st) | None => false end.

(** Routing: the stream recorded for the client the response was handed to. *)
Definition route (J : xst) (d : dlv Rsp) : option key := option_map fst (nth_error (xmap J) (d_cl Rsp d)).

(** [xrt]: for the n-th response the back-end side handed out, the stream
    it was routed to and whether it was delivered there ([true]) or
    dropped because the stream could no longer take it ([false]). *)
Record xrs := XRS { xj : xst; xrt : list (key * bool) }.

Inductive xrev := XRJ (e : @ESXJoint.xev Q Wr Rsp) | XRFwd.

Inductive XRStep : xrs -> xrev -> xrs -> Prop :=
  (** ES302: a joint step of ES250, forwarding record unchanged. *)
  | XRSJ J e J' rt : XSt J e J' -> XRStep (XRS J rt) (XRJ e) (XRS J' rt)
  (** ES303: the proxy forwards the next response handed out. *)
  | XRSF J rt d x : nth_error (vdl J) (length rt) = Some d -> route J d = Some x ->
      XRStep (XRS J rt) XRFwd (XRS J (rt ++ [(x, elig (xh2 J) x)])).

Definition XRInit (S : xrs) : Prop := @ESXJoint.XInit Q D E d0 qd0 W2 A Wr Q' N Rsp B Ctx (xj S) /\ xrt S = [].
Definition XRR := Reach xrs xrev XRInit XRStep.

(** ** Monotonicity of the joint state *)
Lemma xstep_prefix J e J' : XSt J e J' ->
  (exists l, vdl J' = vdl J ++ l) /\ (exists l, xmap J' = xmap J ++ l) /\
  (xh2 J' = xh2 J \/ exists e2 l, step2 (xh2 J) e2 = Some (xh2 J', l)).
Proof.
  intros St. destruct St as [s0 e0 s1 l0 b0 m0 S0 Dl|s0 e0 s1 l0 b0 b1 m0 x0 mq q0 S0 Dl Bs|s0 b0 e0 b1 m0 Bs Ns];
    cbn [ESXJoint.xh1 ESXJoint.xh2 ESXJoint.xmap].
  - split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exists []; rewrite app_nil_r; reflexivity|]. right. exists e0, l0. exact S0.
  - split; [exact (proj2 (SPRE _ _ _ Bs))|]. split; [eexists; reflexivity|]. right. exists e0, l0. exact S0.
  - split; [exact (proj2 (SPRE _ _ _ Bs))|]. split; [exists []; rewrite app_nil_r; reflexivity|]. left. reflexivity.
Qed.

Lemma route_ext J J' d x : (exists l, xmap J' = xmap J ++ l) -> route J d = Some x -> route J' d = Some x.
Proof.
  intros (l & El) Er. unfold route in *. rewrite El. destruct (nth_error (xmap J) (d_cl Rsp d)) as [a|] eqn:En; [|discriminate Er].
  rewrite (nth_app_some _ _ _ _ En). exact Er.
Qed.

(** ** ES302, ES303, INV192, INV193: the chain read backwards *)

(** Every response handed out on the back-end side has one owner
    submission [g1]; the client it went to is [g1]; its back-end position
    [(k, gn, j)] is [g1]'s dispatch position; [route] gives [g1]'s
    HTTP/2 stream [x], whose request is valid and whose method is its
    [RequestMethod].  Everything is read off the execution. *)
Theorem route_chain J d : XR J -> In d (vdl J) ->
  exists g1 pp k gn j x q m g2, Own (xh1 J) d g1 /\ d_cl Rsp d = g1 /\ dpos g1 (xdisp J) = Some pp /\
    JIdX (xh1 J) g1 pp k gn j /\ (d_k Rsp d, d_g Rsp d, d_j Rsp d) = (k, gn, j) /\
    nth_error (xmap J) g1 = Some (x, q) /\ route J d = Some x /\
    ReqValid p m q /\ RequestMethod p (xh2 J) x g2 (H2Msg.q_method q) /\
    (forall g, Own (xh1 J) d g -> g = g1).
Proof.
  intros H Id. pose proof (XB J H) as Hb. pose proof (JINV _ Hb) as (_ & (_ & Jd) & Ow & _).
  destruct (Ow d Id) as (g1 & O & Ou). pose proof O as (pp & Dp & Co & r & Es).
  destruct (XSUB J g1 (d_cl Rsp d) r H Es) as (x & q & Em & Ecl & _).
  destruct (Jd g1 pp Dp) as ((k & gn & j & Id1) & _). pose proof Id1 as (r1 & _ & Es1).
  pose proof (VINV _ Hb) as (_ & _ & Ix & _).
  assert (Ek : (d_k Rsp d, d_g Rsp d, d_j Rsp d) = (k, gn, j)).
  { apply In_nth_error in Co as (i & Ei). pose proof (Ix i _ _ _ _ Ei) as <-. rewrite Es1 in Ei. injection Ei as -> -> ->. reflexivity. }
  destruct (XH2 J H) as (_ & _ & Src). destruct (Src x q (nth_error_In _ _ Em)) as (m & g2 & V & Rm).
  exists g1, pp, k, gn, j, x, q, m, g2. split; [exact O|]. split; [exact Ecl|]. split; [exact Dp|]. split; [exact Id1|].
  split; [exact Ek|]. split; [exact Em|]. split; [unfold route; rewrite Ecl, Em; reflexivity|].
  split; [exact V|]. split; [exact Rm|]. intros g Og. symmetry. exact (Ou g Og).
Qed.

(** Two responses routed to the same stream have the same owner. *)
Lemma route_same_owner J d d' x g1 g1' : XR J -> In d (vdl J) -> In d' (vdl J) -> route J d = Some x -> route J d' = Some x ->
  Own (xh1 J) d g1 -> Own (xh1 J) d' g1' -> g1 = g1'.
Proof.
  intros H Id Id' Er Er' O O'.
  destruct (route_chain J d H Id) as (a & pa & ka & na & ja & x1 & q1 & ma & ha & Oa & Ea & Da & Ia & Ka & Em & Ra & Va & Ma & Ua).
  destruct (route_chain J d' H Id') as (b & pb & kb & nb & jb & x2 & q2 & mb & hb & Ob & Eb & Db & Ib & Kb & Em' & Rb & Vb & Mb & Ub).
  rewrite (Ua g1 O), (Ub g1' O'). assert (x1 = x) by congruence. assert (x2 = x) by congruence. subst x1 x2.
  destruct (XH2 J H) as (_ & Nd & _). exact (nodup_fst_nth _ a b x q1 q2 Nd Em Em').
Qed.

(** INV193, injectivity: two responses go to the same stream iff they
    have the same owner, iff they come from the same back-end position. *)
Theorem route_iff J d d' x x' : XR J -> In d (vdl J) -> In d' (vdl J) -> route J d = Some x -> route J d' = Some x' ->
  (x = x' <-> d_cl Rsp d = d_cl Rsp d') /\
  (x = x' <-> (d_k Rsp d, d_g Rsp d, d_j Rsp d) = (d_k Rsp d', d_g Rsp d', d_j Rsp d')).
Proof.
  intros H Id Id' Er Er'.
  destruct (route_chain J d H Id) as (g1 & pp & k & gn & j & x1 & q1 & m1 & g2 & O & Ec & Dp & Ij & Ek & Em & Ra & _ & Rm & _).
  destruct (route_chain J d' H Id') as (g1' & pp' & k' & gn' & j' & x2 & q2 & m2 & g2' & O' & Ec' & Dp' & Ij' & Ek' & Em' & Rb & _ & Rm' & _).
  assert (x1 = x) by congruence. assert (x2 = x') by congruence. subst x1 x2.
  destruct (x_inj lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx
              J pp pp' g1 g1' x x' q1 q2 g2 g2' k k' gn gn' j j' H Em Em' Rm Rm' Ij Ij') as (Pg & Gx & _ & Kp).
  rewrite Ec, Ec', Ek, Ek'. split; [split; [intros Ee; apply Gx; exact Ee|intros Ee; apply Gx; exact Ee]|].
  split; [intros Ee; apply Kp, Pg, Gx; exact Ee|intros Ee; apply Gx, Pg, Kp; exact Ee].
Qed.

(** ** ES304, INV195: at most one final response per stream *)
Theorem route_final_unique J m m' d d' x : XR J ->
  nth_error (vdl J) m = Some d -> nth_error (vdl J) m' = Some d' -> d_fin Rsp d = true -> d_fin Rsp d' = true ->
  route J d = Some x -> route J d' = Some x -> m = m'.
Proof.
  intros H Em Em' F F' Er Er'. pose proof (XB J H) as Hb. pose proof (JINV _ Hb) as (_ & _ & _ & Fu & _).
  pose proof (nth_error_In _ _ Em) as Id. pose proof (nth_error_In _ _ Em') as Id'.
  destruct (route_chain J d H Id) as (g1 & _ & _ & _ & _ & _ & _ & _ & _ & O & _).
  destruct (route_chain J d' H Id') as (g1' & _ & _ & _ & _ & _ & _ & _ & _ & O' & _).
  pose proof (route_same_owner J d d' x g1 g1' H Id Id' Er Er' O O') as <-.
  exact (Fu g1 m m' d d' Em Em' F F' O O').
Qed.

(** ** ES305, INV194: interim responses keep the owner and come first *)
Theorem route_interim J m m' d d' x : XR J -> m < m' ->
  nth_error (vdl J) m = Some d -> nth_error (vdl J) m' = Some d' -> route J d = Some x -> route J d' = Some x ->
  d_fin Rsp d = false /\ (d_k Rsp d, d_g Rsp d, d_j Rsp d) = (d_k Rsp d', d_g Rsp d', d_j Rsp d') /\ d_cl Rsp d = d_cl Rsp d'.
Proof.
  intros H Lt Em Em' Er Er'. pose proof (XB J H) as Hb.
  pose proof (nth_error_In _ _ Em) as Id. pose proof (nth_error_In _ _ Em') as Id'.
  destruct (route_iff J d d' x x H Id Id' Er Er') as ((Ec & _) & (Ek & _)). pose proof (Ek eq_refl) as K. pose proof (Ec eq_refl) as C.
  injection K as Kk Kg Kj.
  destruct (resp_order A Wr Q' request wb P mr fwd N Rsp fin _ m m' d d' (VRB _ Hb) Lt Em Em' Kk Kg) as (_ & Fj).
  split; [destruct (d_fin Rsp d); [rewrite Kj in Fj; pose proof (Fj eq_refl); lia|reflexivity]|]. split; [rewrite Kk, Kg, Kj; reflexivity|exact C].
Qed.

(** ** INV191, INV199: the forwarding invariant *)
Definition XRInv (S : xrs) : Prop :=
  XR (xj S) /\ length (xrt S) <= length (vdl (xj S)) /\
  forall n x b, nth_error (xrt S) n = Some (x, b) -> exists d, nth_error (vdl (xj S)) n = Some d /\ route (xj S) d = Some x.

Lemma xrinv_init S : XRInit S -> XRInv S.
Proof.
  intros (I & Er). split; [apply RInit; exact I|]. rewrite Er. split; [cbn; lia|]. intros n x b En. destruct n; discriminate En.
Qed.

Theorem xrinv_step S e S' : XRInv S -> XRStep S e S' -> XRInv S'.
Proof.
  intros (H & L & Rt) St. destruct St as [J e0 J' rt Xs|J rt d x Ed Er]; cbn [xj xrt] in *; cbv beta in *; unfold XRInv; cbn [xj xrt].
  - destruct (xstep_prefix J e0 J' Xs) as ((l & El) & Em & _). split; [exact (RNext _ _ _ _ _ _ _ H Xs)|].
    cbn [xj xrt]. rewrite El, length_app. split; [lia|]. intros n x b En. destruct (Rt n x b En) as (d & Ed & Er).
    exists d. split; [exact (nth_app_some _ _ _ _ Ed)|exact (route_ext J J' d x Em Er)].
  - split; [exact H|]. cbn [xj xrt]. rewrite length_app. cbn [length]. split; [pose proof (nth_some_lt _ _ _ Ed); lia|].
    intros n y b En. destruct (Nat.lt_ge_cases n (length rt)) as [Ln|Ln].
    + rewrite nth_error_app1 in En by exact Ln. exact (Rt n y b En).
    + rewrite nth_error_app2 in En by exact Ln. destruct (n - length rt) as [|k] eqn:Ek; [|destruct k; discriminate En].
      cbn in En. injection En as <- _. exists d. assert (n = length rt) as -> by lia. auto.
Qed.

Theorem xrinv_reach S : XRR S -> XRInv S.
Proof. induction 1 as [S I|S e S' _ IH St]; [exact (xrinv_init S I)|exact (xrinv_step S e S' IH St)]. Qed.

(** ** ES307, INV197: a finished or reset stream takes nothing more *)
Lemma h2_term s es s' ls x st : INVBi.BInv lim p W2 s -> run2 s es = Some (s', ls) ->
  sstat2 s x = Some st -> terminal st = true -> sstat2 s' x = Some st.
Proof.
  intros I Rn Ss T. destruct (brun_proj lim d0 dec info qd0 qdec p W2 s es s' ls Rn) as (xes & Xr).
  pose proof (xrun_flow lim d0 dec info _ _ _ _ Xr) as F.
  destruct (frun_base lim _ _ _ _ F) as (tes & Tr). destruct (trun_core lim _ _ _ _ Tr) as (ces & Cr).
  pose proof (ti_core lim _ (fi_t lim _ (xi_f lim _ (bi_x lim p W2 _ I)))) as Mi.
  exact (proj2 (no_revival lim _ ces _ _ x st Mi Cr Ss T)).
Qed.

Lemma xstep_term J e J' x st : XR J -> XSt J e J' -> sstat2 (xh2 J) x = Some st -> terminal st = true -> sstat2 (xh2 J') x = Some st.
Proof.
  intros H St Ss T. destruct (xstep_prefix J e J' St) as (_ & _ & [Eh|(e2 & l & S2)]); [rewrite Eh; exact Ss|].
  destruct (XH2 J H) as (I & _). apply (h2_term (xh2 J) [e2] (xh2 J') [l] x st I); [|exact Ss|exact T].
  cbn -[ESBi.bstep]. rewrite S2. reflexivity.
Qed.

Inductive XRPath : xrs -> xrs -> Prop :=
  | XRP0 S : XRPath S S
  | XRP1 S e S1 S2 : XRStep S e S1 -> XRPath S1 S2 -> XRPath S S2.

Lemma xrstep_term S e S1 x st : XRR S -> XRStep S e S1 -> sstat2 (xh2 (xj S)) x = Some st -> terminal st = true ->
  sstat2 (xh2 (xj S1)) x = Some st /\ exists l, xrt S1 = xrt S ++ l /\ forall b, In (x, b) l -> b = false.
Proof.
  intros H St Ss T. pose proof (proj1 (xrinv_reach S H)) as Hx. destruct St as [J e0 J' rt Xs|J rt d y Ed Er]; cbn [xj xrt] in *.
  - split; [exact (xstep_term J e0 J' x st Hx Xs Ss T)|]. exists []. split; [rewrite app_nil_r; reflexivity|intros b []].
  - split; [exact Ss|]. exists [(y, elig (xh2 J) y)]. split; [reflexivity|]. intros b [Eb|[]]. injection Eb as -> <-.
    unfold elig. rewrite Ss, T. reflexivity.
Qed.

(** Once stream [x] is finished or reset, it stays so, and every later
    forwarding to [x] is a drop. *)
Theorem term_no_delivery S S' x st : XRR S -> XRPath S S' -> sstat2 (xh2 (xj S)) x = Some st -> terminal st = true ->
  sstat2 (xh2 (xj S')) x = Some st /\ exists l, xrt S' = xrt S ++ l /\ forall b, In (x, b) l -> b = false.
Proof.
  intros H Pth. revert H. induction Pth as [S|S e S1 S2 St _ IH]; intros H Ss T.
  - split; [exact Ss|]. exists []. split; [rewrite app_nil_r; reflexivity|intros b []].
  - destruct (xrstep_term S e S1 x st H St Ss T) as (Ss1 & l1 & E1 & B1).
    destruct (IH (RNext _ _ _ _ _ _ _ H St) Ss1 T) as (Ss2 & l2 & E2 & B2). split; [exact Ss2|].
    exists (l1 ++ l2). rewrite E2, E1, app_assoc. split; [reflexivity|]. intros b Ib. apply in_app_or in Ib as [Ib|Ib]; auto.
Qed.

(** ES307: ownership, eligibility and delivery are three facts.  The
    forwarded response's owner is fixed by the chain whatever the stream
    state; it is delivered exactly when the stream could take it then. *)
Theorem fwd_three S S' : XRR S -> XRStep S XRFwd S' ->
  xj S' = xj S /\
  exists d x, nth_error (vdl (xj S)) (length (xrt S)) = Some d /\ route (xj S) d = Some x /\
    xrt S' = xrt S ++ [(x, elig (xh2 (xj S)) x)] /\
    (elig (xh2 (xj S)) x = true <-> exists st, sstat2 (xh2 (xj S)) x = Some st /\ terminal st = false).
Proof.
  intros _ St. inversion St as [|J rt d x Ed Er H1 H2 H3]; subst. cbn [xj xrt]. split; [reflexivity|].
  exists d, x. split; [exact Ed|]. split; [exact Er|]. split; [reflexivity|]. unfold elig.
  destruct (sstat2 (xh2 J) x) as [st|]; [|split; [discriminate|intros (st & Ex & _); discriminate Ex]].
  split; [intros Ht; exists st; split; [reflexivity|destruct (terminal st); [discriminate Ht|reflexivity]]|].
  intros (st' & Es & Ts). injection Es as <-. rewrite Ts. reflexivity.
Qed.

(** ** INV195: a stream gets at most one final response delivered *)
Theorem fwd_final_once S n n' x b b' d d' : XRR S ->
  nth_error (xrt S) n = Some (x, b) -> nth_error (xrt S) n' = Some (x, b') ->
  nth_error (vdl (xj S)) n = Some d -> nth_error (vdl (xj S)) n' = Some d' -> d_fin Rsp d = true -> d_fin Rsp d' = true -> n = n'.
Proof.
  intros H En En' Ed Ed' F F'. destruct (xrinv_reach S H) as (Hx & _ & Rt).
  destruct (Rt n x b En) as (d1 & Ed1 & Er1). destruct (Rt n' x b' En') as (d2 & Ed2 & Er2).
  rewrite Ed in Ed1. injection Ed1 as <-. rewrite Ed' in Ed2. injection Ed2 as <-.
  exact (route_final_unique (xj S) n n' d d' x Hx Ed Ed' F F' Er1 Er2).
Qed.

(** ** ES308, INV198: several back-end connections *)

(** Responses from different back-end positions (another connection,
    another generation of the same slot, or another request on the same
    connection) never go to the same stream; responses on one connection
    and generation are forwarded in that connection's order. *)
Theorem fwd_isolation S n n' x x' b b' d d' : XRR S ->
  nth_error (xrt S) n = Some (x, b) -> nth_error (xrt S) n' = Some (x', b') ->
  nth_error (vdl (xj S)) n = Some d -> nth_error (vdl (xj S)) n' = Some d' ->
  (x = x' <-> (d_k Rsp d, d_g Rsp d, d_j Rsp d) = (d_k Rsp d', d_g Rsp d', d_j Rsp d')) /\
  (n < n' -> d_k Rsp d = d_k Rsp d' -> d_g Rsp d = d_g Rsp d' -> d_j Rsp d <= d_j Rsp d').
Proof.
  intros H En En' Ed Ed'. destruct (xrinv_reach S H) as (Hx & _ & Rt). pose proof (XB _ Hx) as Hb.
  destruct (Rt n x b En) as (d1 & Ed1 & Er1). destruct (Rt n' x' b' En') as (d2 & Ed2 & Er2).
  rewrite Ed in Ed1. injection Ed1 as <-. rewrite Ed' in Ed2. injection Ed2 as <-.
  split; [exact (proj2 (route_iff (xj S) d d' x x' Hx (nth_error_In _ _ Ed) (nth_error_In _ _ Ed') Er1 Er2))|].
  intros Lt Ek Eg. exact (proj1 (resp_order A Wr Q' request wb P mr fwd N Rsp fin _ n n' d d' (VRB _ Hb) Lt Ed Ed' Ek Eg)).
Qed.

(** ** ES310, INV200: the cross-protocol response routing theorem *)
Definition Concl310 (S : xrs) : Prop :=
  XRInv S /\ XInv lim p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx (xj S) /\
  (forall n x b, nth_error (xrt S) n = Some (x, b) ->
     exists d g1 pp k gn j q m g2, nth_error (vdl (xj S)) n = Some d /\ Own (xh1 (xj S)) d g1 /\ d_cl Rsp d = g1 /\
       dpos g1 (xdisp (xj S)) = Some pp /\ JIdX (xh1 (xj S)) g1 pp k gn j /\ (d_k Rsp d, d_g Rsp d, d_j Rsp d) = (k, gn, j) /\
       nth_error (xmap (xj S)) g1 = Some (x, q) /\ ReqValid p m q /\ RequestMethod p (xh2 (xj S)) x g2 (H2Msg.q_method q)) /\
  (forall n n' x b b' d d', nth_error (xrt S) n = Some (x, b) -> nth_error (xrt S) n' = Some (x, b') ->
     nth_error (vdl (xj S)) n = Some d -> nth_error (vdl (xj S)) n' = Some d' ->
     (d_fin Rsp d = true -> d_fin Rsp d' = true -> n = n') /\ (n < n' -> d_fin Rsp d = false)) /\
  (forall n n' x x' b b' d d', nth_error (xrt S) n = Some (x, b) -> nth_error (xrt S) n' = Some (x', b') ->
     nth_error (vdl (xj S)) n = Some d -> nth_error (vdl (xj S)) n' = Some d' ->
     (x = x' <-> (d_k Rsp d, d_g Rsp d, d_j Rsp d) = (d_k Rsp d', d_g Rsp d', d_j Rsp d')) /\
     (n < n' -> d_k Rsp d = d_k Rsp d' -> d_g Rsp d = d_g Rsp d' -> d_j Rsp d <= d_j Rsp d')) /\
  (forall S' x st, XRPath S S' -> sstat2 (xh2 (xj S)) x = Some st -> terminal st = true ->
     sstat2 (xh2 (xj S')) x = Some st /\ exists l, xrt S' = xrt S ++ l /\ forall b, In (x, b) l -> b = false) /\
  (forall S', XRStep S XRFwd S' -> xj S' = xj S).

Theorem es310 S : XRR S -> Concl310 S.
Proof.
  intros H. pose proof (xrinv_reach S H) as I. pose proof I as (Hx & _ & Rt).
  split; [exact I|]. split; [exact (x_inv lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ Hx)|].
  split.
  { intros n x b En. destruct (Rt n x b En) as (d & Ed & Er).
    destruct (route_chain (xj S) d Hx (nth_error_In _ _ Ed)) as (g1 & pp & k & gn & j & x1 & q & m & g2 & O & Ec & Dp & Ij & Ek & Em & Ra & V & Rm & _).
    assert (x1 = x) by congruence. subst x1.
    exists d, g1, pp, k, gn, j, q, m, g2. repeat (split; [eassumption|]). exact Rm. }
  split.
  { intros n n' x b b' d d' En En' Ed Ed'. split; [intros F F'; exact (fwd_final_once S n n' x b b' d d' H En En' Ed Ed' F F')|].
    intros Lt. destruct (Rt n x b En) as (d1 & Ed1 & Er1). destruct (Rt n' x b' En') as (d2 & Ed2 & Er2).
    rewrite Ed in Ed1. injection Ed1 as <-. rewrite Ed' in Ed2. injection Ed2 as <-.
    exact (proj1 (route_interim (xj S) n n' d d' x Hx Lt Ed Ed' Er1 Er2)). }
  split; [intros n n' x x' b b' d d'; exact (fwd_isolation S n n' x x' b b' d d' H)|].
  split; [intros S' x st Pth; exact (term_no_delivery S S' x st H Pth)|].
  intros S' St. exact (proj1 (fwd_three S S' H St)).
Qed.

(** Every joint execution, with an empty forwarding record. *)
Lemma xr_lift J : XR J -> XRR (XRS J []).
Proof.
  induction 1 as [J I|J e J' _ IH St]; [apply RInit; split; [exact I|reflexivity]|].
  exact (RNext _ _ _ _ _ _ _ IH (XRSJ J e J' [] St)).
Qed.

End Route.
