(** * DELTA48: a proxy and an origin that also refuses

    The origin is [NgxRefuse.wide] over the steps of [RespAgree.sized_step]:
    besides all that it did, it may answer a request that it refuses, and
    drop what arrives behind it.  The proxy is the same.

    - [old_is_wide]: each execution of the joint system without refusals is one
      of this;
    - [joint_split]: and each other one is an execution without refusals up to
      a state [j1], one last response of the origin there, and a tail in which
      the origin reads no request and gives no response.  So all that is
      proved without refusals holds at [j1], and the tail adds nothing at the
      origin but octets that it drops;
    - [refused_at]: such a state [j], seen from the outside ([RefusedAt]).  The
      responses of the origin are those of [j1] and one more; this one is
      final, given whole, and has the number [n] of the request that came
      behind those which were read whole.  If the origin had taken an octet of
      it, then request [n] of the proxy is there, and where the origin stood
      in it is what [j1] says.  And request [n] is abandoned at the origin, as
      each one behind it; or it was one in the form of HTTP/0.9, read whole.

    Not here: how the proxy reads this last response.  The origin decides
    whether it has a body by its parser's method, the proxy by its own.  That
    they agree is proved for requests that were read whole
    ([RespAgree.response_agree]), not for one that was refused
    (docs/delta-iii-a.md, DELTA-O32).  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds.
From DMNgxProxy Require NgxProxy.
From IVLife Require Import NgxLife.
From DMJoint Require RoleRun.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead PartAll.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module NR := DMNginx.NgxRefuse.
Local Abbreviation zs := ReqLineStep.zs.

Definition refusing_origin (cd : D.code) : origin := Origin D.st (fun s => s = D.s0) (NR.wide cd (sized_step cd)) D.down_port.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation PX := (X.nginx_proxy cd1 (zs hostv)).
Local Abbreviation Sized := (jo_run PX (sized_origin cd2) Cl B).
Local Abbreviation Refusing := (jo_run PX (refusing_origin cd2) Cl B).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation Jw := (joint PX (refusing_origin cd2)).
Definition widened (j : joint PX (sized_origin cd2)) : Jw := @Joint PX (refusing_origin cd2) (jo_client j) (jo_px j) (jo_net j) (jo_or j).
Inductive onward (j : Jw) : Jw -> Prop := On0 : onward j j | OnS j1 j2 : onward j j1 -> jo_step PX (refusing_origin cd2) Cl j1 j2 -> onward j j2.

Theorem old_is_wide j : Sized j -> Refusing (widened j).
Proof.
  intros J. destruct j as [c p r o]. revert J. unfold widened. apply joint_mono; [auto|]. intros s s' H. exact (NR.WBase _ _ s s' H).
Qed.
Lemma sized_wide s s' : sized_step cd2 s s' -> D.side cd2 s s' \/ exists h b u, D.answer h b u s s'.
Proof. intros [S _|h b m r A _ _ _ _]; eauto 6. Qed.
Lemma sized_base j : Sized j -> NR.base_run (sized_step cd2) (jo_or j).
Proof. induction 1 as [p o _ Io _|j j' _ IH S]; [cbn; rewrite Io; constructor|]. destruct S; cbn [jo_or] in *; try exact IH. exact (NR.BRS _ _ _ IH H). Qed.

Theorem joint_split j : Refusing j -> (exists j0, Sized j0 /\ j = widened j0) \/
  exists j1 s2, Sized j1 /\ NR.last cd2 (jo_or j1) s2 /\ onward (@Joint PX (refusing_origin cd2) (jo_client j1) (jo_px j1) (jo_net j1) s2) j /\ NR.Closing (jo_or j) /\ NR.Frame s2 (jo_or j).
Proof.
  induction 1 as [p o Ip Io Co|j j' _ IH S].
  - left. exists (@Joint PX (sized_origin cd2) B p [] o). split; [exact (JoInit PX (sized_origin cd2) Cl B p o Ip Io Co)|reflexivity].
  - destruct IH as [([c p r o] & J0 & ->)|(j1 & s2 & J1 & L & T & C & F)].
    + unfold widened in S. cbn [jo_client jo_px jo_net jo_or] in S. inversion S as [c0 p0 r0 o0 x H|c0 p0 r0 o0 p' H H1 H2|c0 p0 r0 o0 x H|c0 p0 r0 o0 o' H H1]; subst.
      * left. exists (@Joint PX (sized_origin cd2) (c ++ x) p r o). split; [|reflexivity]. exact (JoStep _ _ _ _ _ _ J0 (JoClient PX (sized_origin cd2) Cl c p r o x H)).
      * left. exists (@Joint PX (sized_origin cd2) c p' r o). split; [|reflexivity]. exact (JoStep _ _ _ _ _ _ J0 (JoProxy PX (sized_origin cd2) Cl c p r o p' H H1 H2)).
      * left. exists (@Joint PX (sized_origin cd2) c p (r ++ x) o). split; [|reflexivity]. exact (JoStep _ _ _ _ _ _ J0 (JoNet PX (sized_origin cd2) Cl c p r o x H)).
      * destruct H as [H|H|a b C _ _ _ _ _].
        -- left. exists (@Joint PX (sized_origin cd2) c p r o'). split; [|reflexivity]. exact (JoStep _ _ _ _ _ _ J0 (JoOrigin PX (sized_origin cd2) Cl c p r o o' H H1)).
        -- right. exists (@Joint PX (sized_origin cd2) c p r o), o'. split; [exact J0|]. split; [exact H|]. split; [constructor|]. split; [exact (NR.last_closing _ _ _ H)|apply NR.frame_refl].
        -- exfalso. exact (NR.base_open _ _ sized_wide _ (sized_base _ J0) C).
    + right. exists j1, s2. split; [exact J1|]. split; [exact L|]. split; [exact (OnS _ _ _ T S)|].
      destruct S; cbn [jo_or] in *; auto. destruct (NR.closing_stays _ _ sized_wide _ _ H C) as (C' & F'). split; [exact C'|exact (NR.frame_trans _ _ _ F F')].
Qed.

Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Lemma onward_px j j' : onward j j' -> (Reach hostv (jo_px j') -> Reach hostv (jo_px j)) /\ More (asked (jo_px j)) (asked (jo_px j')).
Proof.
  induction 1 as [|j1 j2 _ (I1 & I2) S]; [split; [auto|apply more_refl]|]. destruct S; cbn [jo_px] in *; auto. destruct (asked_step _ _ _ _ H) as (M1 & M2). split; [intros R; apply I1; exact (reach_less _ _ _ M1 M2 R)|exact (NR.more_trans _ _ _ I2 M2)].
Qed.
(** The refusal, seen from any later state [j]. *)
Record RefusedAt (j1 : joint PX (sized_origin cd2)) (j : Jw) : Prop := mkRefusedAt {
  ra_dom : Dom j1;
  (* one response more, and no request *)
  ra_resp : exists e, D.s_resp (jo_or j) = D.s_resp (jo_or j1) ++ [e] /\ D.e_no e = length (D.s_lives (jo_or j)) /\ D.e_final e = true /\ D.e_upto e = D.Whole;
  ra_same : D.s_lives (jo_or j) = D.s_lives (jo_or j1) /\ D.s_got (jo_or j) = D.s_got (jo_or j1) /\ More (asked (jo_px j1)) (asked (jo_px j));
  (* which request of the proxy it answers *)
  ra_few : length (D.s_lives (jo_or j)) <= length (asked (jo_px j));
  ra_place : forall b e, half (jo_or j1) = Some (b, e) -> exists a q, nth_error (asked (jo_px j)) (length (D.s_lives (jo_or j))) = Some a /\ MadeOf hostv (jo_px j1) a q /\ InRequest (jo_px j1) (jo_or j1) a b e;
  (* and what became of it *)
  ra_ends : forall i, length (D.s_lives (jo_or j)) <= i -> NE.OriginRequestAbandoned (jo_or j) i \/ i = length (D.s_lives (jo_or j)) /\ NE.Nine (jo_or j) }.
Theorem refused_at j : Refusing j -> Reach hostv (jo_px j) -> (exists j0, Dom j0 /\ j = widened j0) \/ exists j1, RefusedAt j1 j.
Proof.
  intros J Rc. destruct (joint_split _ J) as [(j0 & J0 & ->)|(j1 & s2 & J1 & L & T & C & F)]; [left; exists j0; split; [split; [exact J0|exact Rc]|reflexivity]|right]. exists j1.
  destruct (onward_px _ _ T) as (R1 & M). cbn [jo_px] in R1, M. assert (D1 : Dom j1) by (split; [exact J1|exact (R1 Rc)]).
  destruct (NR.last_at _ _ _ L) as (e & o & E1 & E2 & E3 & _ & Kc & _ & _ & E4 & E5 & _ & E6 & E7 & E8 & E9 & _).
  pose proof (NR.fr_resp _ _ F) as F1. pose proof (NR.fr_lives _ _ F) as F2. pose proof (NR.fr_got _ _ F) as F3.
  assert (N : ~ NE.Over (jo_or j1) \/ NE.Nine (jo_or j1)).
  { destruct L; cbn in *; [left|right; do 2 eexists; split; [reflexivity|]; split; [reflexivity|exact H]].
    destruct (NR.refuses_step _ _ _ _ _ _ H) as (_ & _ & _ & I & _). intros [X0|[X0|(o1 & [= <-] & _ & [X0|(e1 & X0 & _)])]]; try discriminate X0. cbn in X0. rewrite X0 in I. discriminate I. }
  split; [exact D1| | | | |].
  - exists e. rewrite F1, F2, E8, E4. auto.
  - rewrite F2, F3, E8, E9. auto.
  - rewrite F2, E8. destruct (request_agree _ _ _ _ _ Ct1 Ct2 Nh _ (sized_joined _ _ _ _ _ _ J1) (R1 Rc)) as (Fw & _). destruct M as (z & ->). rewrite length_app. cbn [jo_px jo_or] in Fw. lia.
  - intros b e0 H. rewrite F2, E8. assert (Nb : ~ NE.Broken (jo_or j1)).
    { intros (o1 & X1 & _ & (e1 & X2 & X3)). destruct N as [N|(o2 & v & Y1 & _ & Y2)].
      - apply N. right. right. exists o1. split; [exact X1|]. assert (o1 = o) as -> by congruence. split; [exact E2|]. right. exists e1. auto.
      - (* a request read in the form of HTTP/0.9 has nothing left to stand in *) revert H. unfold half, taken. rewrite Y1. destruct (D.o_left o2); [|discriminate]. unfold scan at 2. rewrite Y2. destruct (scan (D.o_beg o2)); discriminate. }
    destruct (proj1 (part_now _ _ _ _ _ Ct1 Ct2 Nh Ex _ D1 Nb) b e0 H) as (a & q & Ea & Mq & I). exists a, q. split; [exact (more_nth _ _ _ _ M Ea)|auto].
  - rewrite F2, E8. intros i Li. destruct C as (oc & C1 & Ch & C2 & Cs & _ & _ & (e1 & C3) & _). destruct (NE.nine_dec (jo_or j)) as [Ni|Ni].
    + destruct (Nat.eq_dec i (length (D.s_lives (jo_or j1)))) as [->|Ne]; [right; auto|left]. split; [|exact (NE.nine_over _ Ni)]. unfold NE.OriginRequestCompleted. rewrite F2, E8. intros [X0|(X0 & _)]; lia.
    + left. split; [unfold NE.OriginRequestCompleted; rewrite F2, E8; intros [X0|(_ & X0)]; [lia|auto]|]. right. right. exists oc. do 2 (split; [assumption|]). right. exists e1. split; [exact C3|].
      intros w p x ->. (* an accepted request is not refused *) destruct L as [s s3 z hd nine kp bg at0 tb nx out g w0 t ls E F0 h b r H|s v kp bg at0 tb nx out g w0 t ls E F0 h b H].
      * destruct (NR.refuses_step _ _ _ _ _ _ H) as (_ & _ & _ & _ & e2 & Q & W). destruct (NR.fr_cur _ _ F _ eq_refl) as (o2 & Q1 & Q2 & _). cbn [D.o_c] in Q2. assert (o2 = oc) as -> by congruence. rewrite Q2 in C3. rewrite C3 in Q. injection Q as <-. cbn in W. destruct W as [W|[W|(w1 & W)]]; discriminate W.
      * destruct (NR.fr_cur _ _ F _ eq_refl) as (o2 & Q1 & Q2 & _). cbn [D.o_c] in Q2. assert (o2 = oc) as -> by congruence. rewrite Q2, H in C3. discriminate C3.
Qed.
End PAIR.
