(** * DELTA57, DELTA59: both programs may refuse

    The proxy of [NgxProxyWide], which also refuses its client, before the
    origin of [Refused], which also refuses the proxy.  Neither refusal is
    left out, and neither ends the execution: what follows it is in it.

    - [wide_split]: such an execution shows on the connection to the origin
      what one of [RefusedReads] shows, with a proxy [p1] that did not refuse
      ([Twin]): the same requests of the client read whole, and the same sent,
      received, asked and read on each server connection.  So a refusal by the
      proxy tells the origin nothing;
    - or else its client had a request in the form of HTTP/0.9 read ([Nine9]).
      The proxy then asks the origin in HTTP/1.1, and answers without a head
      ([NgxProxyWide]); how the origin takes this last request of the
      connection is not proved here (docs/delta-iii-b.md);
    - [both_agree]: response [n] that the proxy read is response [n] that the
      origin gave, a refusal or not;
    - [both_placed]: which request the origin's refusal answers, and what
      became of the others ([Refused.refused_at]).
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require RoleRun.
From DMJoint Require Import NgxCorr PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead Refused RefusedReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module W := DMNgxProxy.NgxProxyWide.
Local Abbreviation zs := ReqLineStep.zs.

Definition wide_proxy (cd : D.code) (host : list Z) : proxy := Proxy X.pst (fun s => s = X.p0) (W.pwide cd host) (Port (fun s c => D.covers_down (X.p_n s) c) (fun s => D.s_wire (X.p_n s))) (Port X.up_covers X.up_gives).
Definition Nine9 (p : X.pst) : Prop := exists l v, In l (D.s_lives (X.p_n p)) /\ c_ph (D.l_end l) = PEnd (E09 v).
(** [p]: one that did not refuse.  [p']: one that may have. *)
Record Twin (p p' : X.pst) : Prop := mkTwin { tw_lives : D.s_lives (X.p_n p') = D.s_lives (X.p_n p); tw_got : D.s_got (X.p_n p') = D.s_got (X.p_n p); tw_conns : W.Rests (X.p_cs p) (X.p_cs p') }.
Lemma twin_refl p : Twin p p. Proof. split; [reflexivity|reflexivity|apply W.rests_refl]. Qed.
Lemma rests_head cs cs' : W.Rests cs cs' -> match cs, cs' with [], [] => True | u :: _, u' :: _ => X.u_att u' = X.u_att u /\ X.u_wire u' = X.u_wire u /\ X.u_rd u' = X.u_rd u | _, _ => False end.
Proof.
  intros (L & H). destruct cs as [|u cs], cs' as [|v cs']; try discriminate L; [exact Logic.I|]. destruct (H 0 u eq_refl) as (w & E & A1 & A2 & _ & _ & A3 & _). injection E as ->. auto.
Qed.
Lemma twin_gives p p' : Twin p p' -> X.up_gives p' = X.up_gives p.
Proof. intros [_ _ C]. apply rests_head in C. unfold X.up_gives. destruct (X.p_cs p), (X.p_cs p'); try contradiction; [reflexivity|apply C]. Qed.
Lemma twin_asked p p' : Twin p p' -> asked p' = asked p.
Proof. intros [_ _ C]. apply rests_head in C. unfold asked. destruct (X.p_cs p), (X.p_cs p'); try contradiction; [reflexivity|apply C]. Qed.
Lemma twin_answered p p' : Twin p p' -> answered p' = answered p.
Proof. intros [_ _ C]. apply rests_head in C. unfold answered. destruct (X.p_cs p), (X.p_cs p'); try contradiction; [reflexivity|apply C]. Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation PW := (wide_proxy cd1 (zs hostv)).
Local Abbreviation PX := (X.nginx_proxy cd1 (zs hostv)).
Local Abbreviation ORG := (refusing_origin cd2).
Local Abbreviation Wide := (jo_run PW ORG Cl B).
Definition anyone (_ _ _ : bytes) : Prop := True.
Local Abbreviation Refusing := (jo_run PX ORG anyone B).
Definition with_px (j : joint PW ORG) (p : X.pst) : joint PX ORG := @Joint PX ORG (jo_client j) p (jo_net j) (jo_or j).
Lemma lives_wide p p' : W.pwide cd1 (zs hostv) p p' -> More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')).
Proof.
  intros S. destruct (W.headless_shadow _ _ _ _ S) as [S1|[(n & n' & cs & sr & L & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & N & -> & ->)|(s1 & S1 & _ & A & _)]]]]; cbn [X.p_n].
  - exact (proj1 (asked_step _ _ _ _ S1)).
  - destruct (W.last_fe _ _ _ L) as (_ & _ & E & _). rewrite E. apply more_refl.
  - apply more_refl.
  - destruct (W.nines_facts _ _ _ N) as (_ & _ & l & _ & _ & E & _). rewrite E. apply more_app.
  - rewrite (W.al_lives _ _ A). exact (proj1 (asked_step _ _ _ _ S1)).
Qed.
Lemma old_open p : X.prun cd1 (zs hostv) p -> ~ NR.Closing (X.p_n p).
Proof.
  intros R (o & E & Ha & _ & So & _). pose proof (XL.px_turns _ _ _ R) as T. destruct (XL.tu_hand _ T _ E) as (X & _). rewrite (X Ha) in So. discriminate So.
Qed.
Theorem wide_split j : Wide j -> Nine9 (jo_px j) \/ exists p1, Refusing (with_px j p1) /\ Twin p1 (jo_px j) /\ (p1 = jo_px j \/ W.Refusal (jo_px j)).
Proof.
  induction 1 as [p o Ip Io Co|j j' _ IH S].
  - right. exists p. split; [exact (JoInit PX ORG anyone B p o Ip Io Co)|]. split; [apply twin_refl|auto].
  - destruct IH as [N|(p1 & R & T & K)].
    { left. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_px] in *; try exact N. destruct N as (l & v & I & E). exists l, v. split; [|exact E]. destruct (lives_wide _ _ H) as (z & ->). apply in_or_app. auto. }
    pose proof (proj1 (refusing_roles _ _ _ _ _ _ R)) as Rp. cbn [with_px jo_px] in Rp. unfold with_px in *. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *.
    + right. exists p1. split; [|auto]. exact (JoStep _ _ _ _ _ _ R (JoClient PX ORG anyone c p1 r o x Logic.I)).
    + destruct K as [->|K].
      * assert (V : ~ W.ServesNine (X.p_n p)) by (intros (y & v & Ey & Hy & P); exact (W.run_versioned _ _ _ Rp y v Ey Hy P)).
        pose proof H as H0. destruct H as [s s' S _|n n' cs sr L N|n cs sr a b C _ _ _ _|n n' cs sr N|n n' cs sr no x p k ca u h d m o1 l c1 fr mk N|n n' cs sr N O|n n' cs sr no x p k ca u N E O|n n' cs sr no x p N O]; try contradiction; cbn [X.p_n] in *.
        -- right. exists s'. split; [exact (JoStep _ _ _ _ _ _ R (JoProxy PX ORG anyone c s r o s' S H1 H2))|]. split; [apply twin_refl|auto].
        -- right. eexists. split; [exact R|]. destruct (W.refusal_local _ _ _ _ _ _ (W.old_is_wide _ _ _ Rp) L N) as (_ & Rf & _). split; [|right; exact Rf].
           destruct (NR.last_at _ _ _ L) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & _). split; cbn [X.p_n X.p_cs]; [exact E1|exact E2|apply W.rests_refl].
        -- destruct (old_open _ Rp C).
        -- left. destruct (W.nines_facts _ _ _ N) as (o0 & _ & l & _ & _ & E & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & El & _ & _ & _ & v & Ev). exists l, v. cbn [X.p_n]. rewrite E, El. split; [apply in_or_app; right; left; reflexivity|exact Ev].
      * right. exists p1. split; [exact R|]. destruct (W.refusal_stays _ _ _ _ H K) as (K' & _ & F & Cs). split; [|auto]. destruct T as [T1 T2 T3]. split; [rewrite (NR.fr_lives _ _ F); exact T1|rewrite (NR.fr_got _ _ F); exact T2|].
        refine (W.rests_trans _ _ _ T3 _). destruct Cs as [->|(k & u & E & ->)]; [apply W.rests_refl|exact (W.rests_set _ _ _ E)].
    + right. exists p1. split; [|auto]. refine (JoStep _ _ _ _ _ _ R (JoNet PX ORG anyone c p1 r o x _)). cbn in H |- *. rewrite <- (twin_gives _ _ T). exact H.
    + right. exists p1. split; [|auto]. exact (JoStep _ _ _ _ _ _ R (JoOrigin PX ORG anyone c p1 r o o' H H1)).
Qed.

Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Lemma twin_reach p p' : Twin p p' -> Reach hostv p' -> Reach hostv p.
Proof. intros T (R1 & R2). split; [rewrite <- (tw_lives _ _ T); exact R1|rewrite <- (twin_asked _ _ T); exact R2]. Qed.
Theorem both_agree j : Wide j -> Reach hostv (jo_px j) -> Paged (jo_or j) -> Nine9 (jo_px j) \/
  length (answered (jo_px j)) <= length (D.s_resp (jo_or j)) /\
  forall n r, nth_error (answered (jo_px j)) n = Some r -> exists e, nth_error (D.s_resp (jo_or j)) n = Some e /\ SameResponse hostv (jo_px j) (jo_or j) n r e.
Proof.
  intros J Rc Pg. destruct (wide_split j J) as [N|(p1 & R & T & _)]; [auto|right]. destruct (refused_agree _ _ _ _ _ Ct1 Ct2 Nh Ex _ R (twin_reach _ _ T Rc) Pg) as (L & H). cbn [with_px jo_px jo_or] in *. rewrite (twin_answered _ _ T). split; [exact L|].
  intros n r E. destruct (H n r E) as (e & Ee & [A1 A2 A3 A4 A5]). exists e. split; [exact Ee|]. split; auto. apply (gave_more hostv p1); [rewrite (tw_lives _ _ T); apply more_refl|rewrite (twin_asked _ _ T); apply more_refl|exact A5].
Qed.
Theorem both_placed j : Wide j -> Reach hostv (jo_px j) -> Nine9 (jo_px j) \/ exists p1, Twin p1 (jo_px j) /\
  ((exists j0, Domain cd1 cd2 hostv anyone B j0 /\ with_px j p1 = widened cd1 cd2 hostv j0) \/ exists j1, RefusedAt cd1 cd2 hostv anyone B j1 (with_px j p1)).
Proof.
  intros J Rc. destruct (wide_split j J) as [N|(p1 & R & T & _)]; [auto|right]. exists p1. split; [exact T|]. exact (refused_at _ _ _ _ _ Ct1 Ct2 Nh Ex _ R (twin_reach _ _ T Rc)).
Qed.
End PAIR.
