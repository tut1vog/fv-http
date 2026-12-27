(** * HS473: how a single HF connection enters HCC v1's observation type

    HCC v1's observation is [HCCv1.Observation], i.e. [RResp5.rhop] over
    [RField5.qview] and [RResp5.rview]: a proxy with its client
    connections and one upstream connection, the statuses each component
    decided, and each component's views of the responses it wrote or
    recorded.  An HF run is one connection, so all but one slot of that
    type is empty.  This file fixes the assembly ([one]) and says exactly
    which obligations survive it: the three conditions of the candidate
    become six, seven and two conditions on that one connection
    ([one_wf], [one_complete], [one_cons]), and [one_safe] puts them
    together.

    Nothing here is a safety proof.  It is the interface the rest of
    HS-V-B discharges: every remaining obligation of HCC v1 on an HF
    connection is one of the conjuncts listed below. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec RCore5 RField5 RResolve RHop4 RHop5 RResp5 HCCv1.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Definition one (o : @RHccI.iobs qview) (xs : list RHccI.cobs) (b : bool)
                (sts : list ((nat * nat) * nat)) (wv rv : list ((nat * nat) * rview)) : HCCv1.Observation :=
  RH (Hop5 (single4 o xs) [] (b, sts)) [] (wv, rv).

Lemma one_hx o xs b sts wv rv : hx (one o xs b sts wv rv) = single4 o xs.
Proof. reflexivity. Qed.

Lemma one_crs o xs b sts wv rv c : crs_at (h5 (one o xs b sts wv rv)) c = (false, []).
Proof. destruct c; reflexivity. Qed.

Lemma one_cvw o xs b sts wv rv c : cvw_at (one o xs b sts wv rv) c = ([], []).
Proof. destruct c; reflexivity. Qed.

(** The statuses one component decided, against its own views: HCC v1's
    [StatWF] on the one connection. *)
Definition StatOne (sts : list ((nat * nat) * nat)) (rv : list ((nat * nat) * rview)) : Prop :=
  forall s st r, In (s, st) sts -> In (s, r) rv -> HCCv1.sagree (rs r) st.

Definition WfOne (o : @RHccI.iobs qview) (xs : list RHccI.cobs) (b : bool)
                 (sts : list ((nat * nat) * nat)) (wv rv : list ((nat * nat) * rview)) : Prop :=
  RHccI.XObsWF o xs /\ FunR sts /\ ConnWF qm rmeth o (wv, rv) /\ EndWF rclose o wv b /\ IpOK o /\ StatOne sts rv.

Theorem one_wf o xs b sts wv rv : HCCv1.WF (one o xs b sts wv rv) <-> WfOne o xs b sts wv rv.
Proof.
  unfold HCCv1.WF, WFV, WF5, HCCv1.StatWF, WfOne. cbn [h5 hx one h4 RHop5.urs].
  rewrite <- single4_wf. split.
  - intros (((W4 & _ & Fu) & _ & _ & (Cu & Eu) & _ & Iu) & (_ & Hs & _)).
    split; [exact W4|split; [exact Fu|split; [exact Cu|split; [exact Eu|split; [exact Iu|exact Hs]]]]].
  - intros (W4 & Fu & Cu & Eu & Iu & St).
    split; [|split; [intros c s st r I1 _; destruct c; cbn in I1; destruct I1|split; [exact St|intros k n st s r []]]].
    split; [split; [exact W4|split; [intros c; destruct c; cbn; intros x s1 s2 []|exact Fu]]|].
    split; [cbn; lia|].
    split; [intros c o0 xs0 N; destruct c; discriminate N|].
    split; [split; [exact Cu|exact Eu]|].
    split; [intros c o0 xs0 N; destruct c; discriminate N|exact Iu].
Qed.

(** The relay slots are empty, so consistency is the one connection's
    judgement plus the two components agreeing on each response. *)
Definition ConsOne (o : @RHccI.iobs qview) (xs : list RHccI.cobs) (b : bool)
                   (sts : list ((nat * nat) * nat)) (wv rv : list ((nat * nat) * rview)) : Prop :=
  HCCIxR qok o xs b sts /\ Agree rokc (wv, rv).

Theorem one_cons o xs b sts wv rv : HCCv1.Consistent (one o xs b sts wv rv) <-> ConsOne o xs b sts wv rv.
Proof.
  unfold HCCv1.Consistent, ConsV, Cons5, ConsOne, RelayV, HCCv1.ExpectTie. cbn [h5 hx one h4 RHop5.urs]. split.
  - intros (((_ & X & _) & _ & Ag & _) & _). split; [exact X|exact Ag].
  - intros (X & Ag).
    split; [|intros c i k v v' [] _ _].
    split.
    + split; [intros c o0 xs0 N; destruct c; discriminate N|].
      split; [exact X|].
      split; [intros c i k v v' []|].
      split; [intros _ a m k n []|].
      split; [intros a m s s' []|].
      split; [intros a m m' s []|].
      split; [intros a m m' k n k' n' []|].
      split; [intros _ a m k n []|].
      split; [intros a m s []|intros a m k n sp v []].
    + split; [intros c; destruct c; intros s x y [] |split; [exact Ag|intros a m k n s s' ra rb []]].
Qed.

(** Completeness: the writer's messages are known and its request views
    determined, every connection-level response has a status, the
    exception's earlier statuses are known, every response has a view
    (full where it was taken for a request), and a connection-level
    response's writer view is full but for the method. *)
Definition CompleteOne (o : @RHccI.iobs qview) (xs : list RHccI.cobs) (b : bool)
                       (sts : list ((nat * nat) * nat)) (wv rv : list ((nat * nat) * rview)) : Prop :=
  (exists w, RHccI.iw o = Some w) /\ Views qfull o /\
  (forall s, In (s, None) (RHccI.ig o) -> exists st, In (s, st) sts) /\
  (forall c' i s, Resolves0 o b c' i s ->
     forall j, j < i -> exists s' st, lastr (RHccI.recs_at c' j) = Some s' /\ In (s', st) sts) /\
  ConnFull rfullc o (wv, rv) /\
  (forall s, In (s, None) (RHccI.ig o) -> exists r, In (s, r) wv /\ HCCv1.lfull r).

Theorem one_complete o xs b sts wv rv :
  HCCv1.Complete (one o xs b sts wv rv) <-> CompleteOne o xs b sts wv rv.
Proof.
  unfold HCCv1.Complete, CompleteV, Complete5, CompleteOne, HCCv1.ConnLevelFull.
  cbn [h5 hx one h4 RHop5.urs]. rewrite single4_complete. split.
  - intros ((((Ew & Vw) & _ & Hu & _ & Hr) & _ & Cf) & _ & Hl).
    split; [exact Ew|split; [exact Vw|split; [exact Hu|split; [exact Hr|split; [exact Cf|exact Hl]]]]].
  - intros (Ew & Vw & Hu & Hr & Cf & Hl).
    split; [|split; [intros c o0 xs0 s N; destruct c; discriminate N|exact Hl]].
    split; [|split; [intros c o0 xs0 N; destruct c; discriminate N|exact Cf]].
    split; [split; [exact Ew|exact Vw]|].
    split; [intros c o0 xs0 s N; destruct c; discriminate N|].
    split; [exact Hu|].
    split; [intros c o0 xs0 c' i s N; destruct c; discriminate N|exact Hr].
Qed.

(** HS473's interface: on one HF connection HCC v1's verdict [Safe] is
    exactly the conjunction of the conditions above, and nothing else. *)
Theorem one_safe o xs b sts wv rv :
  HCCv1.Safe (one o xs b sts wv rv) <->
  WfOne o xs b sts wv rv /\ CompleteOne o xs b sts wv rv /\ ConsOne o xs b sts wv rv.
Proof.
  unfold HCCv1.Safe. rewrite one_wf, one_complete, one_cons. tauto.
Qed.

Theorem one_viol o xs b sts wv rv :
  HCCv1.Viol (one o xs b sts wv rv) <-> WfOne o xs b sts wv rv /\ ~ ConsOne o xs b sts wv rv.
Proof. unfold HCCv1.Viol. rewrite one_wf, one_cons. tauto. Qed.

Theorem one_gap o xs b sts wv rv :
  HCCv1.Gap (one o xs b sts wv rv) <->
  WfOne o xs b sts wv rv /\ ~ CompleteOne o xs b sts wv rv /\ ConsOne o xs b sts wv rv.
Proof. unfold HCCv1.Gap. rewrite one_wf, one_complete, one_cons. tauto. Qed.

Theorem one_ill o xs b sts wv rv : HCCv1.Ill (one o xs b sts wv rv) <-> ~ WfOne o xs b sts wv rv.
Proof. unfold HCCv1.Ill. rewrite one_wf. tauto. Qed.
