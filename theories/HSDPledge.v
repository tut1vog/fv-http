(** * HSD-III-B part 2, B19: the pledges add no desync on HF's runs

    The frozen SD 2.0 adds to the deeds of a connection the pledges
    ([TRPledge.Bound_in]): where the account stands at a request whose
    whole length every continuation of the run that takes it agrees on,
    the octets of that length count as taken.  [TRPledge.pledge_right]
    gives the core with the pledges from the core of every run under the
    rule, which a restricted domain does not have.  Its proof uses, of
    each continuation, only [TRBook.BoundaryB] (the user's review of PR
    1041), and [HSDBound.run_boundary] gives that on every run of HF.

    - [pledge_core]: on a run of HF, the core of its own facts gives the
      core with the pledges.  Nothing is asked of any other run, and the
      continuations are those of the frozen [Pledged], all runs of HF
      that extend it: the set is not narrowed.
    - [pledges_add_none]: so on HF's runs, where [TRDesync.deeds1] has no
      desync, the deeds with the pledges have none either;
      [desync1_iff]: a desync of [deeds1] is one of SD 2.0, and a desync of
      SD 2.0 is not without one of [deeds1] (constructively, a double
      negation).
    - [core_desync1]: [Core (Wire t)] gives [~ Desync1 t]: for B20 it is
      enough to establish the core of the run's own facts.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFUri HFXRun HFXInst HFXOctets HFXPairEx TREnd TRLevel TRSync QARead QAKeep QABound TREnds TRLine TRBook TRSafe TRCommon TRSettled TRHop TRDesync TRPledge HSDOne HSDBound.
Import ListNotations. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Run.
Variables (c : ccfg) (d : scfg).
Theorem pledge_core t b : XRun c d t b -> Core (Wire t) -> Core (Wire_ (std d) c d t).
Proof.
  intros X C. pose proof (proj2 (run_std c d _ _) X) as R. pose proof (solid_std d) as So.
  apply (core_with _ _ _ So _ _ R C). intros a n (t1 & t2 & -> & P). destruct (pl_can _ _ _ _ _ _ P) as (t' & b' & R' & I).
  pose proof (run_boundary _ _ _ _ (proj1 (run_std c d _ _) R')) as Bd. destruct (Bd _ _ _ I) as (y & Y & A & _ & E). specialize (E eq_refl).
  pose proof (got_some _ _ _ So _ _ _ _ R' I) as Pn. destruct (whole_front _ _ _ _ _ _ R) as (b1 & R1). pose proof (sound _ _ _ (so_head _ So) _ _ R1) as S. destruct (pl_in _ _ _ _ _ _ P) as [At Ps]. destruct (sd_at _ _ S At) as (l & El).
  assert (J : In (a, 0, false) (bk_got (book_of t1))) by (rewrite El, Ps; apply in_elt). pose proof (sd_got _ _ S _ _ _ J) as Q. unfold in_reach in Q. cbn [fst snd] in Q.
  apply In_nth_error in Y as (j & Y). destruct (early_req _ _ _ (so_head _ So) t1 t' b' a j R' ltac:(lia) ltac:(exists y; split; [exact Y|lia])) as (y2 & Y2 & _).
  assert (y2 = y) as -> by (rewrite begun_app, nth_error_app1 in Y by (apply nth_error_Some; congruence); congruence).
  exists j, y. split; [rewrite begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y2|]. subst a n. cbn. repeat split; auto; discriminate.
Qed.
Theorem pledges_add_none t b : XRun c d t b -> ~ Desync (deeds1 t) -> ~ Desync (deeds_ (std d) c d t).
Proof.
  intros X N. pose proof (proj2 (run_std c d _ _) X) as R. pose proof (solid_std d) as So.
  apply (proj1 (pledged_core _ _ _ So _ _ R)). apply (pledge_core _ _ X). exact (proj2 (core_is_no_desync _ _ _ So _ _ R) N).
Qed.
Corollary desync1_iff t b : XRun c d t b -> (Desync (deeds1 t) -> Desync1 c d t) /\ (Desync1 c d t -> ~ ~ Desync (deeds1 t)).
Proof.
  intros X. split.
  - intros D0. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ D0). intros d0 H. left. exact H.
  - intros D0 N. apply (pledges_add_none _ _ X N). exact (proj1 (desync1_is _ _ _) D0).
Qed.
Corollary core_desync1 t b : XRun c d t b -> Core (Wire t) -> ~ Desync1 c d t.
Proof.
  intros X C D0. apply (proj2 (desync1_iff _ _ X) D0). exact (proj1 (core_is_no_desync _ _ _ (solid_std d) _ _ (proj2 (run_std c d _ _) X)) C).
Qed.
End Run.
