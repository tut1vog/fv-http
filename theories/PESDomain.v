(** * PES-III-C1-B (PES71-PES80): contract domains and cross-layer
    correspondence.

    - PES73 [pes73]: a contract on a domain and "every input met is in
      the domain" give the contract on the inputs met; [pes75_not_global]:
      not the universal contract.
    - PES74 [pes74]: an execution theorem proved by an inductive invariant
      whose step uses the contract only at the step's label needs the
      contract only on the labels of reachable steps; [pes74_dom_needed]:
      without that fact the restricted contract is not enough.
      [canon_rpc_on], [pes74_pframes]: ES's response framing
      ([ESXSync.canon_rpc], [ESXSync.pframes_rpc]) with the codec
      contract on a domain and the planned blocks in it;
      [pes74_components]: from P3-III-C1's component contracts on a
      legality domain.
    - PES79 [pes79]: a synthetic codec for which the universal field fails
      and the restricted form still frames and replays a message.
    - PES77 [pes77]: properties carried across each correspondence layer
      are carried across the composite; [pes77_layer]: agreement on one
      layer does not give another.

    ES's statements are not changed: ES350 still takes the universal
    codec field; restating the whole ES350 chain on a domain is open
    (PES-O30).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From FvHttp Require H2Frame H2Msg H2Resp Response.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESTerm ESLife ESJoint INVJLife ESJointMain.
From FvHttp Require Import ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXRoute ESRespConv ESXResp.
From FvHttp Require Import ESXSync.
From FvHttp Require P3Codec PESCodec.
Import ListNotations.

(** ** PES73: the restricted-domain transfer, in general *)
Section Transfer.
  Context {X : Type}.
  Variables (C Dm Rc : X -> Prop).

  (** A contract on a domain, and a reachability fact that every input
      met is in the domain, give the contract on what is met. *)
  Theorem pes73 : (forall x, Dm x -> C x) -> (forall x, Rc x -> Dm x) -> forall x, Rc x -> C x.
  Proof. intros H R x Hx. exact (H x (R x Hx)). Qed.
End Transfer.

(** PES75: it does not give the universal contract. *)
Theorem pes75_not_global :
  (forall b : bool, b = true -> b = true) /\ (forall b : bool, b = true -> b = true) /\ ~ (forall b : bool, b = true).
Proof. split; [auto|]. split; [auto|]. intros H. discriminate (H false). Qed.

(** ** PES74: a reachability invariant and a local contract *)
Section Invariant.
  Context {S E X : Type}.
  Variables (Init : S -> Prop) (St : S -> E -> S -> Prop) (lab : E -> X).
  Variables (C Dm : X -> Prop) (Inv : S -> Prop).

  (** An execution theorem proved by an inductive invariant whose step
      obligation uses the contract only at the label of the step taken:
      the contract on a domain suffices when every reachable step's label
      is in the domain. *)
  Hypothesis inv_init : forall s, Init s -> Inv s.
  Hypothesis inv_step : forall s e s', Inv s -> St s e s' -> C (lab e) -> Inv s'.

  Theorem pes74 :
    (forall x, Dm x -> C x) ->
    (forall s e s', Reach S E Init St s -> St s e s' -> Dm (lab e)) ->
    forall s, Reach S E Init St s -> Inv s /\ Reach S E Init St s.
  Proof.
    intros Hc Hd s R. induction R as [s I0 | s e s' R (IH & _) Hs].
    - split; [exact (inv_init s I0) | exact (RInit _ _ _ _ s I0)].
    - split; [exact (inv_step s e s' IH Hs (Hc _ (Hd s e s' R Hs))) | exact (RNext _ _ _ _ s e s' R Hs)].
  Qed.
End Invariant.

(** Without the reachability fact the restricted contract is not enough:
    one step labelled outside the domain breaks the invariant. *)
Theorem pes74_dom_needed :
  let St := fun (s : bool) (e : bool) (s' : bool) => s' = e in
  (forall s, s = false -> s = false) /\
  (forall s e s', s = false -> St s e s' -> e = false -> s' = false) /\
  (forall x : bool, x = false -> x = false) /\
  Reach bool bool (fun s => s = false) St true /\ true <> false.
Proof.
  intros St. split; [auto|]. split; [intros s e s' _ H E; unfold St in H; congruence|]. split; [auto|].
  split; [|discriminate]. apply (RNext _ _ _ _ false true true); [apply RInit; reflexivity | reflexivity].
Qed.

(** ** PES74 on ES: the response codec uses [c_sy_step] only at the blocks
    it encodes

    [ESXSync.canon_rpc] and [ESXSync.pframes_rpc] (ES321-ES324) take the
    codec contract for every field block.  Their proofs apply it only to
    the blocks of the message being framed.  The versions below take it
    on a domain [Ok], plus the fact that the message's blocks are in it.
    ES's own statements are not changed. *)
Section Codec.
Context {D Ex : Type}.
Variable dec : D -> bytes -> option (D * list field).
Variable enc : Ex -> list field -> Ex * bytes.
Variable Sy : Ex -> D -> Prop.
Variable Ok : list field -> Prop.
Hypothesis sy_on : forall e d fs, Ok fs -> Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d'.

Definition BlocksOk (x : xmsg) : Prop := Forall Ok (minfo x) /\ Ok (mhead x) /\ (mtrail x <> [] -> Ok (mtrail x)).

Lemma canon_info_rpc_on sid e d l : Forall Ok l -> Sy e d ->
  exists d', rpc dec d (snd (canon_info enc sid e l)) = Some (d', map (fun fs => (sid, DBlk false fs)) l) /\
    Sy (fst (canon_info enc sid e l)) d'.
Proof.
  revert e d. induction l as [|fs l IH]; intros e d K S; cbn.
  - exists d. auto.
  - inversion K as [|? ? K1 K2]; subst.
    destruct (sy_on e d fs K1 S) as (d1 & Dc & S1). destruct (enc e fs) as [e1 raw] eqn:En. cbn in Dc, S1.
    destruct (IH e1 d1 K2 S1) as (d2 & R & S2). destruct (canon_info enc sid e1 l) as [e2 F] eqn:Ci. cbn in R, S2 |- *.
    rewrite Dc, R. exists d2. auto.
Qed.

Theorem canon_rpc_on sid e d x : BlocksOk x -> Sy e d ->
  exists d', rpc dec d (snd (canon enc sid e x)) = Some (d', map (pair sid) (cev x)) /\ Sy (fst (canon enc sid e x)) d'.
Proof.
  intros (Ki & Kh & Kt) S. unfold canon, cev. destruct (canon_info_rpc_on sid e d (minfo x) Ki S) as (d1 & R1 & S1).
  destruct (canon_info enc sid e (minfo x)) as [e1 Fi] eqn:Ci. cbn [fst snd] in R1, S1.
  destruct (sy_on e1 d1 (mhead x) Kh S1) as (d2 & D2 & S2). destruct (enc e1 (mhead x)) as [e2 rh] eqn:E2. cbn [fst snd] in D2, S2.
  rewrite map_app. destruct (mtrail x) as [|f0 tr] eqn:Tr.
  - destruct (mbody x) as [|b0 b] eqn:Bd; cbn [fst snd]; exists d2; rewrite rpc_app, R1; cbn; rewrite D2; cbn; split; auto;
      rewrite map_map; reflexivity.
  - destruct (sy_on e2 d2 (f0 :: tr) (Kt ltac:(discriminate)) S2) as (d3 & D3 & S3).
    destruct (enc e2 (f0 :: tr)) as [e3 rt] eqn:E3. cbn [fst snd] in D3, S3 |- *.
    exists d3. split; [|exact S3]. rewrite rpc_app, R1. rewrite map_map.
    destruct (mbody x) as [|b0 b]; cbn; rewrite D2; cbn; rewrite D3; reflexivity.
Qed.

(** The blocks the proxy plans for one forwarded response are in [Ok]. *)
Definition PlanOk (p : H2Msg.mprofile) (m : bytes) (fn : bool) (r : Response.response) : Prop :=
  if fn then forall xm, cv_final p m r = Some xm -> BlocksOk xm
  else forall fs, cv_info p r = Some fs -> Ok fs.

Theorem pes74_pframes p sid e d m fn r e' F : PlanOk p m fn r -> Sy e d -> pframes p Ex enc sid e m fn r = Some (e', F) ->
  exists d', rpc dec d F = Some (d', map (pair sid) (pev p m fn r)) /\ Sy e' d'.
Proof.
  intros K S. unfold pframes, pev. unfold PlanOk in K. destruct fn.
  - destruct (cv_final p m r) as [xm|] eqn:Cv; [|discriminate]. cbn [option_map]. intros H. injection H as H.
    destruct (canon_rpc_on sid e d xm (K xm eq_refl) S) as (d' & R & S'). rewrite H in R, S'. exists d'. auto.
  - destruct (cv_info p r) as [fs|] eqn:Cv; [|discriminate]. cbn [option_map].
    destruct (sy_on e d fs (K fs eq_refl) S) as (d1 & Dc & S1). destruct (enc e fs) as [e1 raw]. cbn in Dc, S1.
    intros H. injection H as <- <-. exists d1. cbn. rewrite Dc. auto.
Qed.
End Codec.

(** PES74 + PES64: from P3-III-C1's component contracts on a legality
    domain [Ok], the response planning of ES decodes to its planned
    events whenever the planned blocks are legal, with no condition on
    the blocks the proxy never plans. *)
Theorem pes74_components {Ex D T} (enc : Ex -> list field -> Ex * bytes) (dec : D -> bytes -> option (D * list field))
    (Ok : list field -> Prop) (interp : T -> bytes -> option (list field)) (upd : T -> list field -> T) (ae : Ex -> T) (ad : D -> T)
    p sid e d m fn r e' F :
  P3Codec.EncContract enc Ok interp upd ae -> P3Codec.DecContract dec interp upd ad ->
  PlanOk Ok p m fn r -> P3Codec.SyAbs ae ad e d -> pframes p Ex enc sid e m fn r = Some (e', F) ->
  exists d', rpc dec d F = Some (d', map (pair sid) (pev p m fn r)) /\ P3Codec.SyAbs ae ad e' d'.
Proof.
  intros He Hd K S Pf.
  exact (pes74_pframes dec enc (P3Codec.SyAbs ae ad) Ok (PESCodec.pes64_on enc dec interp upd ae ad Ok He Hd) p sid e d m fn r e' F K S Pf).
Qed.

(** ** PES79: a synthetic codec where the restricted form is strictly
    weaker and still enough

    [PESCodec.pes64_domain]'s codec: legal blocks are the empty block
    only; the universal ES field fails.  A message all of whose blocks
    are empty is framed and replayed to its events all the same. *)
Definition x0 : xmsg := mkXM [] [] [] [].

Theorem pes79 :
  let enc := fun (_ : unit) (_ : list field) => (tt, @nil Init.Byte.byte) in
  let dec := fun (_ : unit) (_ : bytes) => Some (tt, @nil field) in
  (~ forall e d fs, (fun _ _ => True) e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ True) /\
  forall sid, exists d', rpc dec tt (snd (canon enc sid tt x0)) = Some (d', map (pair sid) (cev x0)).
Proof.
  intros enc dec. split.
  - intros H. destruct (H tt tt [PESCodec.f1] I) as (d' & E & _). injection E as _ E. discriminate E.
  - intros sid.
    destruct (canon_rpc_on dec enc (fun _ _ => True) (fun fs => fs = [])
                (fun e d fs K _ => ex_intro _ tt (conj (f_equal (fun l => Some (tt, l)) (eq_sym K)) I))
                sid tt tt x0 (conj (Forall_nil _) (conj eq_refl (fun H => False_ind _ (H eq_refl)))) I) as (d' & R & _).
    exists d'. exact R.
Qed.

(** ** PES77: composing observation correspondences *)
Section Layers.
  Context {A B C : Type}.
  Variables (R1 : A -> B -> Prop) (R2 : B -> C -> Prop).
  Variables (P : A -> Prop) (Q : B -> Prop) (T : C -> Prop).

  (** A property carried across each layer is carried across the
      composite. *)
  Theorem pes77 : (forall a b, R1 a b -> P a -> Q b) -> (forall b c, R2 b c -> Q b -> T c) ->
    forall a c, (exists b, R1 a b /\ R2 b c) -> P a -> T c.
  Proof. intros H1 H2 a c (b & Ra & Rb) Pa. exact (H2 b c Rb (H1 a b Ra Pa)). Qed.
End Layers.

(** A correspondence on one layer does not carry another layer's
    property: two observations that agree on the request (projection
    [fst]) can disagree on acceptance ([snd]). *)
Theorem pes77_layer :
  exists (o1 o2 : nat * bool), fst o1 = fst o2 /\ snd o1 = true /\ snd o2 = false.
Proof. exists (0, true), (0, false). auto. Qed.
