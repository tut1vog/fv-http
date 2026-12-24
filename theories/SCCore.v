(** * SC22, SC23, SC29, SC30 (file SCCore): request integrity as a fuller
      common core

    [SCInt] read SD's [RequestIntegrity] on PAIR executions.  This file
    asks what it and [CommitSemIntegrity] give in general, and
    instantiates them on a member outside PAIR.

    - [ri_srcby]: on any chain (original hop, final hop, source map,
      contents, policy), request integrity gives an injective source
      assignment from final commits to original commits that respects the
      policy; hence the count bound against the original commits
      ([ri_count_origin]) and against the writes of the final hop
      ([ri_count_hop]).
    - [csi_not_count]: [CommitSemIntegrity] without exclusivity does not
      bound the count: SD's own [SDAudit.integrity_not_exclusive] has two
      final commits with one original.
    - [rim_iff]: for any message reader, any writer segmentation, any
      contents and any policy, request integrity of the observation is
      SD 1.0 plus the policy between the j-th read and the j-th write.
    - [sdh2_ri]: MH2's own SD gives request integrity on every connection
      its translator writes, with [SpRun.req_sim] as policy (whole
      requests, not only method, target and content).

    No new axioms. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main ReqFwd ReqFwdDev
  SDCorrespondence SDSyntax SDGeneric SDTrans SDTransMulti SDGenericH1 SDSemPolicy SDAudit SDCore HSDomain HSExec
  SCHS SCPair SCCount SCSub SCChar SCRead SCInt.
From FvHttp Require CompStream CompInst Stream SpRun TSCand H2Msg H2Trans DowngradeAgree.
Import ListNotations.

(** ** Any chain *)

(** Final commit [p] and original commit [i] have contents related by
    the policy. *)
Definition PolRel {CA CF} (c0 : nat -> option CA) (cf : nat -> option CF) (Pol : CA -> CF -> Prop) (p i : nat) : Prop :=
  exists a c, c0 i = Some a /\ cf p = Some c /\ Pol a c.

Lemma bounded_choice (R : nat -> nat -> Prop) n : (forall p, p < n -> exists i, R p i) ->
  exists f, forall p, p < n -> R p (f p).
Proof.
  induction n as [|n IH]; intros H; [exists (fun p => p); intros p Lp; lia|].
  destruct (IH (fun p Lp => H p (Nat.lt_lt_succ_r _ _ Lp))) as (f & F). destruct (H n (Nat.lt_succ_diag_r n)) as (i & Hi).
  exists (fun p => if Nat.eq_dec p n then i else f p). intros p Lp.
  destruct (Nat.eq_dec p n) as [->|N]; [exact Hi|]. apply F. lia.
Qed.

Theorem ri_srcby {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
  RequestIntegrity H0 Hn s c0 cf Pol -> SrcBy (PolRel c0 cf Pol) (length (hr Hn)) (length (hr H0)).
Proof.
  intros (_ & _ & E & C).
  destruct (bounded_choice (fun p i => i < length (hr H0) /\ PolRel c0 cf Pol p i /\ exists j, Own Hn p j /\ s j = Some i)
    (length (hr Hn))) as (f & F).
  { intros p Lp. destruct (C p Lp) as (j & i & a & c & O & S & L & A & B & P & _).
    exists i. split; [exact L|]. split; [exists a, c; auto|exists j; auto]. }
  exists f. split; [intros p Lp; destruct (F p Lp) as (L & R & _); auto|].
  intros p q Lp Lq Q. destruct (F p Lp) as (_ & _ & j & (m & w & Em & Iw & Ew & O) & S).
  destruct (F q Lq) as (_ & _ & j' & (m' & w' & Em' & Iw' & Ew' & O') & S').
  apply (E p q m m' (f p) Em Em').
  - exists w. rewrite Ew. auto.
  - exists w'. rewrite Ew', Q. auto.
Qed.

Corollary ri_count_origin {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
  RequestIntegrity H0 Hn s c0 cf Pol -> length (hr Hn) <= length (hr H0).
Proof. intros H. exact (srcby_bound _ _ _ (ri_srcby _ _ _ _ _ _ H)). Qed.

Corollary ri_count_hop {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
  RequestIntegrity H0 Hn s c0 cf Pol -> length (hr Hn) <= length (hw Hn).
Proof. intros (S & X & _). exact (count_bound_pos Hn S X). Qed.

(** [CommitSemIntegrity] alone does not bound the count. *)
Theorem csi_not_count :
  CommitSemIntegrity _ _ _ H0a Hna (fun _ => Some 0) (fun _ => Some tt) (fun _ => Some tt) (fun _ _ => True) /\
  length (hr H0a) < length (hr Hna).
Proof. split; [exact (proj1 integrity_not_exclusive)|cbn; lia]. Qed.

(** ** Any reader, any writer segmentation *)

Definition bself (ws : list bytes) : hop nat := Hop (h1_w (xc ws)) (h1_r (xc ws) (xc ws)).

Definition RIM {Q C} (ws : list bytes) (c0 : nat -> option C) (mr : CompStream.mreader Q byte) (fuel : nat)
    (Pol : C -> Q -> Prop) : Prop :=
  RequestIntegrity (bself ws) (mobs ws mr fuel) Some c0 (nth_error (CompStream.mstream mr fuel (xs ws))) Pol.

Theorem rim_iff {Q C} ws (c0 : nat -> option C) (mr : CompStream.mreader Q byte) fuel Pol :
  Forall (fun w => w <> []) ws ->
  RIM ws c0 mr fuel Pol <-> SD10m ws mr fuel /\
    forall p, p < length (CompStream.mstream mr fuel (xs ws)) ->
      PolRel c0 (nth_error (CompStream.mstream mr fuel (xs ws))) Pol p p.
Proof.
  intros N. pose proof (xc_incr ws N) as Ic.
  assert (Lr : length (hr (mobs ws mr fuel)) = length (CompStream.mstream mr fuel (xs ws))).
  { unfold mobs. cbn [hr]. rewrite length_h1_r'. apply mends_mstream_length. }
  assert (Id : SD10m ws mr fuel -> forall p j, Own (mobs ws mr fuel) p j -> j = p).
  { intros A p j O. apply (sd10m_aligned ws mr fuel N) in A. apply own_pi in O as (Lp & Lj & E & _).
    pose proof (aligned_start _ _ A p Lp) as St. destruct A as (L & _).
    apply (prev_inj (xc ws) Ic); [exact Lj|lia|congruence]. }
  split.
  - intros (S & X & _ & C0). assert (A : SD10m ws mr fuel) by (split; assumption). split; [exact A|].
    intros p Lp. rewrite <- Lr in Lp. destruct (C0 p Lp) as (j & i & a & c & O & Ei & _ & Ea & Ec & P & _).
    injection Ei as <-. rewrite (Id A p j O) in Ea. exists a, c. auto.
  - intros (A & P). pose proof A as (S & X). split; [exact S|]. split; [exact X|].
    split; [exact (e2e_exclusive _ _ _ (some_inj (mobs ws mr fuel) (xc ws) eq_refl) X)|].
    intros p Lp. pose proof Lp as Lp'. rewrite Lr in Lp'. destruct (P p Lp') as (a & c & Ea & Ec & R).
    pose proof (proj1 (sd10m_aligned ws mr fuel N) A) as Al. pose proof (aligned_start _ _ Al p) as St.
    destruct Al as (L & _ & Le).
    assert (Le' : p < length (mends mr fuel 0 (xs ws))) by (rewrite mends_mstream_length; exact Lp').
    assert (O : Own (mobs ws mr fuel) p p).
    { apply own_pi. split; [exact Le'|]. split; [lia|]. split; [exact (St Le')|right; exact (Le p Le')]. }
    exists p, p, a, c. split; [exact O|]. split; [reflexivity|].
    split; [cbn [bself hr]; rewrite length_h1_r'; lia|]. split; [exact Ea|]. split; [exact Ec|]. split; [exact R|].
    intros j' i' O' Ei. injection Ei as <-. pose proof (Id A p j' O'). auto.
Qed.

(** ** MH2 *)

Definition h2ws (t : H2Trans.tprofile) (qs : list H2Msg.h2req) : list bytes := map (H2Trans.serialize t) qs.

Lemma spec_mr_ends p : forall fuel off x,
  mends (Stream.spec_mr p) fuel off x = mends (CompInst.spec_view_mr p) fuel off x.
Proof.
  induction fuel as [|f IH]; intros off x; [reflexivity|]. cbn [mends].
  unfold Stream.spec_mr at 1, CompInst.spec_view_mr at 1.
  destruct (spec p x) as [r rest c| |]; [destruct c; [reflexivity|rewrite IH; reflexivity]|reflexivity|reflexivity].
Qed.

Lemma sdh2_reads t p : TSCand.SD_h2 (t, p) -> forall fuel qs,
  Forall (fun q => DowngradeAgree.h1_ok t q = true) qs ->
  forall j, j < length (CompStream.mstream (Stream.spec_mr p) fuel (xs (h2ws t qs))) ->
  PolRel (nth_error (map (DowngradeAgree.h1_req t) qs)) (nth_error (CompStream.mstream (Stream.spec_mr p) fuel (xs (h2ws t qs))))
    SpRun.req_sim j j.
Proof.
  intros H. induction fuel as [|f IH]; intros qs Hqs j Lj; [cbn in Lj; lia|].
  cbn [CompStream.mstream] in *. unfold Stream.spec_mr at 1 in Lj. unfold Stream.spec_mr at 1.
  destruct Hqs as [|q qs Hq Hqs].
  - cbn [h2ws map xs flat_map] in *. rewrite spec_nil in *. cbn in Lj. lia.
  - unfold h2ws in *. cbn [map] in *. rewrite xs_cons in *.
    destruct (H q (xs (map (H2Trans.serialize t) qs)) Hq) as (r & c & E & R). cbn [fst snd] in E, R.
    rewrite E in *. destruct j as [|j]; [exists (DowngradeAgree.h1_req t q), r; auto|].
    destruct c; [cbn in Lj; lia|]. cbn [length] in Lj. exact (IH qs Hqs j ltac:(lia)).
Qed.

(** SC-O10: request integrity outside PAIR. *)
Theorem sdh2_ri t p : TSCand.SD TSCand.MH2 (TSCand.sys TSCand.MH2 (t, p)) ->
  forall fuel qs, Forall (fun q => DowngradeAgree.h1_ok t q = true) qs ->
  RIM (h2ws t qs) (nth_error (map (DowngradeAgree.h1_req t) qs)) (Stream.spec_mr p) fuel SpRun.req_sim.
Proof.
  intros H fuel qs Hqs.
  assert (Hc : H2Conn t (h2ws t qs)).
  { unfold H2Conn, h2ws. apply Forall_map. eapply Forall_impl; [|exact Hqs]. intros q Hq. exists q. auto. }
  pose proof (h2conn_nonempty t p _ H Hc) as N. apply (rim_iff _ _ _ _ _ N). split; [|exact (sdh2_reads t p H fuel qs Hqs)].
  apply (sd10m_aligned _ _ _ N). rewrite spec_mr_ends.
  destruct (sdh2_ends t p H fuel _ 0 Hc) as (k & _ & ->). apply aligned_firstn.
  change (map (fun i => 0 + xlen (S i) (h2ws t qs)) (List.seq 0 (length (h2ws t qs)))) with (xc (h2ws t qs)).
  split; [lia|]. split; intros j _; lia.
Qed.
