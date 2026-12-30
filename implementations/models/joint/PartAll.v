(** * DELTA47: the request that the origin is reading, in every state

    [PartRead.part_request] speaks of the request that the origin is reading,
    and has a condition: [Goes_on].  Here it is found what the condition
    leaves out, and that is dealt with.

    - [goes_iff]: in a state within the bound, [Goes_on] fails exactly if the
      request at hand is [Broken]: it was refused or cut.  A length that
      cannot be counted, or a chunked body, is never the reason;
    - [part_now]: so as long as the request has not ended short, all of
      [part_request] holds, with no other condition;
    - [part_ended]: if it has, there is an earlier state of the same execution
      in which it had not; since then the origin took no octet and finished no
      request.  So request [n] of the proxy is the one that was ended, and
      where the origin had stood in it is known;
    - [part_every]: both together, for each state in the domain.

    That a request of the proxy is never ended short is not said.  The model
    allows it: ngx_http_process_request_header may refuse, and memory may run
    out.  Whether the parsers can refuse one stays open (docs/delta-iii-a.md,
    DELTA-O31).  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From IVLife Require Import NgxLife NgxPartial.
From DMJoint Require RoleRun RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module NE := DMNginx.NgxEnds.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.

Theorem goes_iff cd s : O.origin_run cd s -> Small s -> (Goes_on s <-> ~ NE.Broken s).
Proof.
  intros R Sm. split.
  - intros G (o & E & L & (e & P & N)). destruct (G o E L) as (Sc & _). unfold scan in Sc. rewrite P in Sc. destruct e; first [congruence|exact (N _ _ _ eq_refl)].
  - intros N o E L. pose proof (NE.phase_of _ _ R o E) as Ph. specialize (Sm o). unfold scan, NgxPartial.Counted.
    destruct (c_ph (D.o_c o)) as [| | | | |c0|c0|e] eqn:P; try contradiction; try (split; [discriminate|exact Logic.I]); [split; [discriminate|exact (Sm c0 E L eq_refl)]|].
    destruct e; try (split; [discriminate|exact Logic.I]); exfalso; apply N; exists o; do 2 (split; [assumption|]); eexists; (split; [exact P|discriminate]).
Qed.
Lemma ended_dec s : NE.Broken s \/ ~ NE.Broken s.
Proof.
  unfold NE.Broken. destruct (D.s_cur s) as [o|]; [|right; intros (o & X & _); discriminate X]. destruct (D.o_left o) eqn:L; [|right; intros (o1 & [= <-] & X & _); congruence].
  destruct (NE.short_dec (D.o_c o)) as [H|H]; [left; eauto|right; intros (o1 & [= <-] & _ & X); auto].
Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Sized := (jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation later := (ReuseAgree.later cd1 cd2 hostv Cl).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).

Lemma origin_of j : Sized j -> O.origin_run cd2 (jo_or j).
Proof. intros J. exact (proj2 (roles_run _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ J))). Qed.
Lemma small_of j : Dom j -> Small (jo_or j).
Proof. intros (J & Rc). destruct (both_inv _ _ _ _ _ Ct1 Ct2 Nh Ex j J Rc) as ([_ _ _ Sm] & _). exact Sm. Qed.
(** Where the origin stands in its request: this is request [n] of the proxy,
    from its first octet to [e]. *)
Definition Within (p : X.pst) (s : D.st) (b e : nat) : Prop :=
  exists a q, nth_error (asked p) (length (D.s_lives s)) = Some a /\ MadeOf hostv p a q /\ InRequest p s a b e.
Theorem part_now j : Dom j -> ~ NE.Broken (jo_or j) -> (forall b e, half (jo_or j) = Some (b, e) -> Within (jo_px j) (jo_or j) b e) /\
  (forall o, D.s_cur (jo_or j) = Some o -> D.o_left o = true -> D.o_hand o = true -> half (jo_or j) <> None).
Proof.
  intros Do N. pose proof Do as (J & Rc). exact (part_request cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex _ (sized_joined _ _ _ _ _ _ J) Rc (proj2 (goes_iff _ _ (origin_of _ J) (small_of _ Do)) N)).
Qed.

(** From [j1] to [j] the origin took nothing for its request. *)
Record Since (s1 s : D.st) : Prop := mkSince { si_got : D.s_got s = D.s_got s1; si_lives : D.s_lives s = D.s_lives s1;
  si_cur : exists o1 o, D.s_cur s1 = Some o1 /\ D.s_cur s = Some o /\ D.o_left o1 = true /\ D.o_left o = true /\ D.o_beg o = D.o_beg o1 }.
Lemma step_or j j' : Step j j' -> jo_or j' = jo_or j \/ sized_step cd2 (jo_or j) (jo_or j').
Proof. intros S. destruct S; cbn [jo_or]; auto. Qed.
Lemma ended_step s s' : sized_step cd2 s s' -> NE.Broken s' -> Since s s'.
Proof.
  intros S E. pose proof E as (o' & E' & L' & _). destruct S as [S _|h b m r A _ _ _ _].
  - destruct (NE.broken_side _ _ _ S E) as (G & L & o & o2 & E1 & E2 & Lo & Bg & _). split; [exact G|exact L|]. exists o, o2. assert (o2 = o') as -> by congruence. auto.
  - destruct A. subst a. cbn in E'. injection E' as <-. cbn in L'. split; [reflexivity|reflexivity|]. do 2 eexists. do 2 (split; [reflexivity|]). auto.
Qed.
Lemma stopped_from j : Sized j -> NE.Broken (jo_or j) -> exists j1, Sized j1 /\ later j1 j /\ ~ NE.Broken (jo_or j1) /\ Since (jo_or j1) (jo_or j).
Proof.
  induction 1 as [p o Ip Io Co|j j' J IH S]; [cbn; intros (o1 & E & _); rewrite Io in E; discriminate E|]. intros En.
  destruct (step_or _ _ S) as [Q|Q].
  - rewrite Q in *. destruct (IH En) as (j1 & J1 & L1 & N1 & Si). exists j1. split; [exact J1|]. split; [exact (LS _ _ _ _ _ _ _ L1 S)|auto].
  - pose proof (ended_step _ _ Q En) as Sn. destruct (ended_dec (jo_or j)) as [E|E]; [|exists j; split; [exact J|]; split; [exact (LS _ _ _ _ _ _ _ (L0 _ _ _ _ _) S)|auto]].
    destruct (IH E) as (j1 & J1 & L1 & N1 & [G1 V1 (o1 & o & A1 & A2 & A3 & A4 & A5)]). destruct Sn as [G2 V2 (o2 & o3 & B1 & B2 & B3 & B4 & B5)]. exists j1. split; [exact J1|]. split; [exact (LS _ _ _ _ _ _ _ L1 S)|]. split; [exact N1|].
    split; [congruence|congruence|]. exists o1, o3. assert (o2 = o) as -> by congruence. repeat split; congruence.
Qed.
Lemma asked_later j1 j : later j1 j -> More (asked (jo_px j1)) (asked (jo_px j)) /\ More (X.up_gives (jo_px j1)) (X.up_gives (jo_px j)).
Proof.
  induction 1 as [|j2 j3 _ (I1 & I2) S]; [split; apply more_refl|]. destruct (step_px _ _ _ _ _ _ S) as [->|P]; [auto|]. destruct (asked_step _ _ _ _ P) as (_ & M). split; [exact (NgxRefuse.more_trans _ _ _ I1 M)|]. refine (NgxRefuse.more_trans _ _ _ I2 _). exact (fp_adds _ (RoleRun.fit_nginx_proxy cd1 (zs hostv)) _ _ P).
Qed.
(** The request at hand has ended short.  [j1] is a state in which it had
    not; the origin stood at [e] there, and stands there still. *)
Theorem part_ended j : Dom j -> NE.Broken (jo_or j) -> exists j1, Dom j1 /\ later j1 j /\ ~ NE.Broken (jo_or j1) /\ Since (jo_or j1) (jo_or j) /\
  forall b e, half (jo_or j1) = Some (b, e) -> Within (jo_px j1) (jo_or j1) b e /\ Within (jo_px j) (jo_or j) b e.
Proof.
  intros Do En. pose proof Do as (J & Rc). destruct (stopped_from _ J En) as (j1 & J1 & L & N1 & Si). assert (D1 : Dom j1) by exact (domain_all _ _ _ _ _ _ _ J1 L Do). exists j1. do 4 (split; [assumption|]).
  intros b e H. pose proof (proj1 (part_now _ D1 N1) b e H) as W1. split; [exact W1|]. destruct W1 as (a & q & Ea & _ & [I1 I2 (I3 & I4) I5]). destruct (asked_later _ _ L) as (Ma & (z & Mu)).
  destruct Si as [G V _]. pose proof (more_nth _ _ _ _ Ma Ea) as Ea'. destruct (proxy_made _ _ _ Ct1 Nh (px_of _ _ _ _ _ _ J) Rc _ a Ea') as ((q' & Mq) & _). exists a, q'. rewrite V. split; [exact Ea'|]. split; [exact Mq|].
  split; rewrite ?G; auto. split; [exact I3|]. rewrite Mu, length_app. lia.
Qed.
Theorem part_every j : Dom j -> exists j1, Dom j1 /\ later j1 j /\ ~ NE.Broken (jo_or j1) /\ D.s_got (jo_or j) = D.s_got (jo_or j1) /\ D.s_lives (jo_or j) = D.s_lives (jo_or j1) /\
  (forall b e, half (jo_or j1) = Some (b, e) -> Within (jo_px j) (jo_or j) b e) /\ (~ NE.Broken (jo_or j) -> j1 = j).
Proof.
  intros Do. destruct (ended_dec (jo_or j)) as [E|E].
  - destruct (part_ended _ Do E) as (j1 & D1 & L & N & [G V _] & H). exists j1. do 5 (split; [assumption|]). split; [intros b e Q; exact (proj2 (H b e Q))|contradiction].
  - exists j. split; [exact Do|]. split; [constructor|]. do 3 (split; [auto|]). split; [exact (proj1 (part_now _ Do E))|reflexivity].
Qed.
End PAIR.
