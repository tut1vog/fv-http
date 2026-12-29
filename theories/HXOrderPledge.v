(** * HFX130 (file HXOrderPledge): a reader's pledge where the order is free

    [HXPledge.Reader_pledge] speaks of all ways in which an execution can
    go on.  [HXOrder.plain_run] gives an execution of [HXOrder.ORun] back
    as one of [HRun] under looser rules, where more ways may be open.  So
    the pledge there is not simply the one here (HF-F340).

    - [OReader_pledge]: the pledge over the executions of [ORun] itself;
      [opledged_kept], [opledged_one];
    - [order_agrees]: where both are, they are to the same end;
    - [order_from_plain]: a pledge under the looser rules is one here, if
      the message can still be taken here;
    - [order_pledge_std]: with the order of HF there is no difference to
      the same rules.

    Not shown: that a pledge here is one under the looser rules.  *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QARecv HXWrite HXReply HXPledge HXFinal HXOrder.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma plain_app t t' : plain (t ++ t') = plain t ++ plain t'.
Proof. apply flat_map_app. Qed.
Section Run.
Variables (hd : hrule) (g : rules) (o : orule) (c : ccfg) (d : scfg).
Local Abbreviation run := (ORun hd g o c d).
Definition OReader_pledge (v : dir) (t : list oev) (a z : nat) : Prop :=
  (exists x, run t x /\ Inside v (plain t) (o_two x) a) /\ (forall t' x z', run (t ++ t') x -> In (a, z') (msgs v (plain t')) -> z' = z) /\ exists t' x, run (t ++ t') x /\ In (a, z) (msgs v (plain t')).
Definition OPledged (v : dir) (t : list oev) (a z : nat) : Prop := exists t1 t2, t = t1 ++ t2 /\ OReader_pledge v t1 a z.
Theorem opledged_kept v t t' a z : OPledged v t a z -> OPledged v (t ++ t') a z.
Proof. intros (t1 & t2 & -> & P). exists t1, (t2 ++ t'). split; [symmetry; apply app_assoc|exact P]. Qed.
Theorem opledged_one v t a z z' : OPledged v t a z -> OPledged v t a z' -> z = z'.
Proof.
  assert (K : forall t1 l x y, OReader_pledge v t1 a x -> OReader_pledge v (t1 ++ l) a y -> y = x).
  { intros t1 l x y (_ & P & _) (_ & _ & t' & b & R & I). rewrite <- app_assoc in R. apply (P _ _ _ R). rewrite plain_app. unfold msgs. rewrite flat_map_app. apply in_or_app. now right. }
  intros (t1 & t2 & -> & P) (t1' & t2' & E & P'). apply app_eq_app in E as (l & [(-> & _)|(-> & _)]); [exact (K _ _ _ _ P' P)|symmetry; exact (K _ _ _ _ P P')].
Qed.
(** Against the looser rules. *)
Theorem order_agrees v t a z z' : OReader_pledge v t a z -> Reader_pledge hd (loosen g) c d v (plain t) a z' -> z = z'.
Proof. intros (_ & _ & t' & x & R & I) (_ & P & _). apply plain_run in R as (R & _). rewrite plain_app in R. exact (P _ _ _ R I). Qed.
Theorem order_from_plain v t x a z t' x' z1 : run t x -> Reader_pledge hd (loosen g) c d v (plain t) a z -> run (t ++ t') x' -> In (a, z1) (msgs v (plain t')) -> OReader_pledge v t a z.
Proof.
  intros R (In0 & P & _) R' I. assert (K : forall u y w, run (t ++ u) y -> In (a, w) (msgs v (plain u)) -> w = z) by (intros u y w Ru J; apply plain_run in Ru as (Ru & _); rewrite plain_app in Ru; exact (P _ _ _ Ru J)).
  split; [|split; [exact K|]].
  - destruct In0 as (b & Rb & Ib). exists x. split; [exact R|]. apply plain_run in R as (R & _). rewrite (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R)). rewrite <- (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ Rb)). exact Ib.
  - rewrite <- (K _ _ _ R' I). eauto.
Qed.
End Run.

(** ** With the order of HF *)
Section Std.
Variables (hd : hrule) (g : rules) (c : ccfg) (d : scfg).
Local Abbreviation run := (ORun hd g in_order c d).
Lemma std_step t x e b' : run t x -> HStep hd g c d (o_two x) e b' -> exists u x', run (t ++ u) x' /\ o_two x' = b' /\ plain u = [e].
Proof.
  intros R S. pose proof (proj2 (plain_run _ _ _ _ _ _ _ R)) as L. destruct (is_answer e) eqn:A.
  - destruct e as [e| |]; try discriminate A. destruct e; try discriminate A.
    2: { pose proof S as (_ & ((_ & E1 & _) & _ & a & N & _) & _). subst i. exists [OSwitch a (s_done (snd (o_two x))) gs]. eexists.
      split; [econstructor; [exact R|apply (OS_switch hd g in_order c d x a _ gs b'); [unfold in_order; symmetry; exact L|exact N|exact S]]|split; reflexivity]. }
    destruct S as (_ & (Pl & W & a & N & C) & B & ->). cbn [server_ev] in B. pose proof (proj1 (proj2 Pl)) as Ei. subst i. set (s := snd (o_two x)) in *.
    assert (Lt : s_done s < len (s_log s)) by (apply nth_error_Some; congruence).
    set (x1 := mkOst (o_two x) (o_made x ++ [(s_done s, a, pairs gs)]) (o_given x)).
    assert (R1 : run (t ++ [OMake (s_done s) a (pairs gs)]) x1) by (econstructor; [exact R|now apply OS_make]).
    exists ([OMake (s_done s) a (pairs gs)] ++ [OGive (s_done s) a (s_done s) gs cl]). eexists. rewrite app_assoc.
    split; [econstructor; [exact R1|eapply (OS_give hd g in_order c d x1 (s_done s) a (s_done s) gs cl)]|split; reflexivity]; try assumption.
    + apply in_or_app. right. now left.
    + unfold in_order. symmetry. exact L.
    + now left.
  - exists [OEv e]. eexists. split; [econstructor; [exact R|apply (OS_ev hd g in_order c d x e b' A); exact S]|split; reflexivity].
Qed.
Lemma std_on t x u b : run t x -> HRun hd g c d (plain t ++ u) b -> exists u' x', run (t ++ u') x' /\ o_two x' = b /\ plain u' = u.
Proof.
  intros R. revert b. induction u as [|e u IH] using rev_ind; intros b R'.
  - rewrite app_nil_r in R'. exists [], x. rewrite app_nil_r. split; [exact R|]. split; [|reflexivity]. rewrite (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R')). exact (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (order_std _ _ _ _ _ _ R))).
  - rewrite app_assoc in R'. inversion R' as [E|t0 b0 e0 b1 R0 S E]; [destruct (plain t ++ u); discriminate E|]. apply app_inj_tail in E as [-> ->]. destruct (IH _ R0) as (u' & x' & Ru & <- & <-).
    destruct (std_step _ _ _ _ Ru S) as (w & x2 & Rw & E & Pw). exists (u' ++ w), x2. rewrite app_assoc, plain_app, Pw. auto.
Qed.
Theorem order_pledge_std v t x a z : run t x -> (OReader_pledge hd g in_order c d v t a z <-> Reader_pledge hd g c d v (plain t) a z).
Proof.
  intros R. split.
  - intros ((y & Ry & I) & P & t' & x' & R' & J). split; [exists (o_two y); split; [exact (order_std _ _ _ _ _ _ Ry)|exact I]|]. split.
    + intros u b z' Ru K. destruct (std_on _ _ _ _ R Ru) as (u' & x1 & R1 & _ & <-). exact (P _ _ _ R1 K).
    + exists (plain t'), (o_two x'). split; [|exact J]. rewrite <- plain_app. exact (order_std _ _ _ _ _ _ R').
  - intros ((b & Rb & I) & P & t' & b' & R' & J). split; [|split].
    + exists x. split; [exact R|]. rewrite (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (order_std _ _ _ _ _ _ R))). rewrite <- (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ Rb)). exact I.
    + intros u y z' Ru K. apply order_std in Ru. rewrite plain_app in Ru. exact (P _ _ _ Ru K).
    + destruct (std_on _ _ _ _ R R') as (u' & x1 & R1 & _ & <-). exists u', x1. auto.
Qed.
End Std.
