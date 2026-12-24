(** * SC29 (file SCInt): SD's request integrity on PAIR executions

    [SDSemPolicy.CommitSemIntegrity] and [SDAudit.RequestIntegrity] are
    SD's own content statements: every final commit has one owner, that
    owner has one source among the original commits, and the two contents
    are related by a policy.  SC-I to SC-III have used [SD_pair] for the
    content.  This file reads SD's definitions on one PAIR execution,
    unchanged, with

    - the final hop [HSDomain.pi ws be fuel];
    - the original commits: the writes themselves ([wself], write [i]
      committed as message [i]) and the identity as source map;
    - contents: the writes' views and the views the back end reports;
    - policy: equality.

    [ri_pair] ([pair_ri_iff]): request integrity there is exactly SD 1.0
    together with the execution form of SD_pair.  So:
    - [CommitSemIntegrity] can carry the content clause, but it is not
      content alone: it contains [HopSI] ([SDAudit.integrity_si]).
      SD_pair does not give it on the general PAIR space
      ([pair_not_ri]), and SD 1.0 does not either ([sd10_not_ri]).
    - On compliant MDEV, SD_pair and request integrity agree
      ([mdev_pair_ri]); on compliant MPAIR request integrity always
      holds ([mpair_ri]).

    No new axioms. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd ReqFwdDev
  SDCorrespondence SDSyntax SDGeneric SDTrans SDTransMulti SDGenericH1 SDSemPolicy SDAudit SDCore HSDomain
  SCPair SCCount SCSub SCChar SCDev.
From FvHttp Require Refine TSCand BodyDev.
Import ListNotations.

(** The original hop: each write is the commit of itself. *)
Definition wself (ws : list qwrite) : hop nat := Hop (h1_w (cums 0 ws)) (h1_r (cums 0 ws) (cums 0 ws)).

Definition c_view (ws : list qwrite) (i : nat) : option Refine.obs := nth_error (Refine.forwarded ws) i.
Definition r_view (ws : list qwrite) (be : backend) (fuel p : nat) : option Refine.obs :=
  nth_error (Refine.observed be fuel ws) p.

Definition CSIX (ws : list qwrite) (be : backend) (fuel : nat) : Prop :=
  CommitSemIntegrity _ _ _ (wself ws) (pi ws be fuel) Some (c_view ws) (r_view ws be fuel) eq.
Definition RIX (ws : list qwrite) (be : backend) (fuel : nat) : Prop :=
  RequestIntegrity (wself ws) (pi ws be fuel) Some (c_view ws) (r_view ws be fuel) eq.

Definition RIsys (F : qwrite -> Prop) (be : backend) : Prop := forall fuel ws, Forall F ws -> RIX ws be fuel.

Lemma own_pi cs es p j :
  Own (Hop (h1_w cs) (h1_r es es)) p j <-> p < length es /\ j < length cs /\ PosRel cs es p j.
Proof.
  unfold Own. cbn [hw hr]. split.
  - intros (m & w & Em & Iw & <- & O). apply nth_h1_r in Em as (Lp & ->). apply in_h1_w in Iw as (i & Li & ->).
    apply owns_posrel in O. auto.
  - intros (Lp & Lj & R). exists (RM (prev es p) (iv (prev es p) (nth p es 0))), (WM j (prev cs j) (iv (prev cs j) (nth j cs 0))).
    split; [apply nth_h1_r; auto|]. split; [apply in_h1_w; eauto|]. split; [reflexivity|]. apply owns_posrel. exact R.
Qed.

Lemma own_id ws be fuel p j : SD10pos ws be fuel -> Own (pi ws be fuel) p j -> j = p.
Proof.
  intros S O. apply own_pi in O as (Lp & Lj & E & _). destruct (proj2 (sd10_srcby ws be fuel) S p Lp) as (Lc & Ep & _).
  apply (prev_inj (cums 0 ws) (cums_incr ws 0)); [exact Lj|exact Lc|congruence].
Qed.

Lemma some_inj (H : hop nat) cs : hw H = h1_w cs -> TransInj H Some.
Proof.
  intros E w w' i Iw Iw' Sw Sw'. rewrite E in Iw, Iw'.
  apply in_h1_w in Iw as (a & _ & ->). apply in_h1_w in Iw' as (b & _ & ->). cbn in Sw, Sw'. congruence.
Qed.

Lemma len_hr_pi ws be fuel : length (hr (pi ws be fuel)) = length (Refine.observed be fuel ws).
Proof. unfold pi, pi_ends. cbn [hr]. rewrite length_h1_r'. apply rends_stream_length. Qed.

(** SC29: request integrity is SD 1.0 plus the content clause. *)
Theorem pair_ri_iff ws be fuel : RIX ws be fuel <-> SD10pos ws be fuel /\ PairX ws be fuel.
Proof.
  split.
  - intros (S & X & _ & C). assert (P : SD10pos ws be fuel) by (split; assumption). split; [exact P|].
    apply obs_prefix_iff.
    assert (Le : length (Refine.observed be fuel ws) <= length (Refine.forwarded ws)).
    { rewrite <- len_hr_pi. pose proof (count_bound_pos _ S X) as L. unfold pi at 2 in L. cbn [hw] in L.
      rewrite length_h1_w', cums_length in L. unfold Refine.forwarded. rewrite length_map. exact L. }
    split; [exact Le|]. intros p Lp. rewrite <- len_hr_pi in Lp.
    destruct (C p Lp) as (j & i & a & c & O & Ei & _ & Ea & Ec & Eac & _). injection Ei as <-.
    rewrite (own_id ws be fuel p j P O) in Ea. unfold c_view, r_view in *. congruence.
  - intros (P & Q). pose proof P as (S & X). split; [exact S|]. split; [exact X|].
    split; [exact (e2e_exclusive _ _ _ (some_inj (pi ws be fuel) (cums 0 ws) eq_refl) X)|].
    apply obs_prefix_iff in Q as (Le & E). intros p Lp.
    assert (Lp' : p < length (pi_ends ws be fuel)) by (unfold pi in Lp; cbn [hr] in Lp; rewrite length_h1_r' in Lp; exact Lp).
    destruct (proj2 (sd10_srcby ws be fuel) P p Lp') as (Lc & R).
    assert (O : Own (pi ws be fuel) p p) by (apply own_pi; auto).
    rewrite len_hr_pi in Lp. specialize (E p Lp).
    destruct (nth_error (Refine.observed be fuel ws) p) as [v|] eqn:Ev; [|apply nth_error_None in Ev; lia].
    exists p, p, v, v. split; [exact O|]. split; [reflexivity|].
    split; [cbn [wself hr]; rewrite length_h1_r'; exact Lc|].
    split; [unfold c_view; congruence|]. split; [exact Ev|]. split; [reflexivity|].
    intros j' i' O' Ei. injection Ei as <-. pose proof (own_id ws be fuel p j' P O'). auto.
Qed.

Corollary ri_sys F be : RIsys F be <-> SD10sys F be /\ TSCand.SD_pair (F, be).
Proof.
  rewrite sd10sys_iff_pos. split.
  - intros H. split; intros fuel ws Hws; apply (proj1 (pair_ri_iff ws be fuel) (H fuel ws Hws)).
  - intros (S & P) fuel ws Hws. apply pair_ri_iff. split; [exact (S fuel ws Hws)|exact (P fuel ws Hws)].
Qed.

(** Given SD 1.0, SD's [CommitSemIntegrity] is the content clause. *)
Theorem csi_content ws be fuel : SD10pos ws be fuel -> (CSIX ws be fuel <-> PairX ws be fuel).
Proof.
  intros S. split.
  - intros C. apply (proj1 (pair_ri_iff ws be fuel)). destruct S as (SI & X). split; [exact SI|]. split; [exact X|].
    split; [exact (e2e_exclusive _ _ _ (some_inj (pi ws be fuel) (cums 0 ws) eq_refl) X)|exact C].
  - intros P. exact (proj2 (proj2 (proj2 (proj2 (pair_ri_iff ws be fuel) (conj S P))))).
Qed.

(** SD_pair alone does not give it (SC-I's answer-and-close reader under
    [pi]); SD 1.0 alone does not either (SC25's system). *)
Theorem pair_not_ri : TSCand.SD_pair (qw_ok_ctl, be_close) /\ ~ RIsys qw_ok_ctl be_close.
Proof.
  destruct sdpair_not_sd10 as (P & Fw & B). split; [exact P|]. intros H.
  exact (boundary_not_integrity _ _ _ _ _ _ B (H 3 _ Fw)).
Qed.

Theorem sd10_not_ri : SD10sys (fun w => w = w_sp) be_sp /\ ~ RIsys (fun w => w = w_sp) be_sp.
Proof. split; [exact sp_sd10sys|]. intros H. apply sp_not_pair. exact (proj2 (proj1 (ri_sys _ _) H)). Qed.

Theorem mdev_pair_ri (F : qwrite -> Prop) d q : (forall w, F w -> qw_ok_ctl w) ->
  (TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (F, d, q)) <-> RIsys F (BodyDev.be_xspec d q)).
Proof.
  intros HF. rewrite ri_sys. split; [|exact (@proj2 _ _)]. intros P. split; [exact (mdev_pair_sd10 F d q HF P)|exact P].
Qed.

Theorem mpair_ri (F : qwrite -> Prop) q : (forall w, F w -> qw_ok_ctl w) -> RIsys F (be_spec q).
Proof. intros HF. apply ri_sys. destruct (mpair_both F q HF) as (P & S). split; [exact S|exact P]. Qed.
