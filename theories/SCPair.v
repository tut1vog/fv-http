(** * SC01, SC06 (file SCPair): the PAIR safety predicate and SD 1.0

    TD-Σ's member predicate for MPAIR and MDEV is
    [TSCand.SD_pair (F, be) = Refine.NoSmuggle F be]: on any connection
    filled with writes of [F], the back end's list of views (method,
    target, content) is a prefix of the list of forwarded views.  The
    frozen SD 1.0 is a different object: [SDCore.ChainSmuggling], i.e.
    [SDAudit.BoundaryViolation] of a hop of writer and reader messages on a
    carrier.  For a PAIR execution (writes [ws], back end [be], [fuel]
    reads) the SD 1.0 observation is the one HS-I already fixed,
    [HSDomain.pi]: writer message [i] is the [i]-th write as a byte
    interval, reader message [j] the bytes the [j]-th take consumed.

    This file does not assume the two predicates agree.  It proves:

    - [core_both]: a common sufficient core.  A back end faithful on a
      write class [W] ([ReqFwdDev.faithful_on]: on every write of [W]
      followed by anything it reads that write's view and leaves exactly
      what follows) satisfies both [SD_pair] and SD 1.0 on every
      execution over [W].
    - [sdpair_not_sd10]: [SD_pair] does not give SD 1.0.  A back end that
      answers and closes ([Expect.be_eclose]) is [Refine.gamma]-safe,
      hence [SD_pair]-safe, but [pi] reports a boundary violation: the
      bytes it discards on close are counted as consumed by its message
      ([HSDomain.pi] sets consumption end = message end).
    - [sd10_not_pair]: SD 1.0 does not give [SD_pair].  A back end that
      frames exactly like an RFC parser but reports another method has
      boundary integrity on every compliant execution and fails
      [SD_pair]: the SD 1.0 boundary observation carries no content.

    So [SD_pair] and SD 1.0 on [pi] are incomparable; the name "SD" on the
    TD-Σ member is not the frozen definition.  What they share is the
    sufficient core [faithful_on]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd ReqFwdDev
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore HSDomain.
From FvHttp Require Refine Expect TSCand.
Import ListNotations.

(** ** SD 1.0 on a PAIR execution *)

(** The negative form is what [SDCore.ChainSmuggling] negates for one hop;
    the positive form is what the proofs below give. *)
Definition SD10 (ws : list qwrite) (be : backend) (fuel : nat) : Prop :=
  ~ BoundaryViolation (pi ws be fuel).

Definition SD10pos (ws : list qwrite) (be : backend) (fuel : nat) : Prop :=
  HopSI (pi ws be fuel) /\ Exclusive (hr (pi ws be fuel)).

Lemma sd10_of_pos ws be fuel : SD10pos ws be fuel -> SD10 ws be fuel.
Proof. intros [S X] [N|N]; auto. Qed.

(** The system form, quantified like [SD_pair]: every connection filled
    with writes of [F], every number of reads. *)
Definition SD10sys (F : qwrite -> Prop) (be : backend) : Prop :=
  forall fuel ws, Forall F ws -> SD10 ws be fuel.

Lemma sd10_single_hop ws be fuel :
  SD10 ws be fuel <-> ~ ChainSmuggling (fun _ => pi ws be fuel) 0.
Proof.
  split.
  - intros N (k & _ & B). exact (N B).
  - intros N B. apply N. exists 0. split; [lia|exact B].
Qed.

(** The MDEV member is the PAIR predicate on a deviating back end, by
    definition ([TSCand.dev_is_pair]). *)
Lemma mdev_is_nosmuggle F d q :
  TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (F, d, q)) <-> Refine.NoSmuggle F (BodyDev.be_xspec d q).
Proof. reflexivity. Qed.

(** ** The common core: faithfulness on a write class *)

Theorem rends_prefix_on (W : qwrite -> Prop) be : faithful_on W be -> forall ws, Forall W ws -> forall fuel off,
  exists k, k <= length ws /\ rends be fuel off (qstream ws) = firstn k (cums off ws).
Proof.
  intros [Hn Hf] ws Hws fuel. revert ws Hws. induction fuel as [|f IH]; intros ws Hws off.
  - exists 0. split; [lia|reflexivity].
  - destruct ws as [|w ws].
    + exists 0. split; [lia|]. cbn [rends qstream flat_map]. rewrite Hn. reflexivity.
    + inversion Hws as [|? ? Hw Hws']; subst. rewrite qstream_cons. cbn [rends].
      specialize (Hf w (qstream ws) Hw).
      destruct (be (qw_bytes w ++ qstream ws)) as [[[[m t] b] r]|] eqn:E.
      * destruct Hf as (_ & _ & _ & ->).
        replace (length (qw_bytes w ++ qstream ws) - length (qstream ws)) with (length (qw_bytes w))
          by (rewrite length_app; lia).
        destruct (IH ws Hws' (off + length (qw_bytes w))) as (k & Lk & Ek).
        exists (S k). split; [cbn; lia|]. rewrite Ek. reflexivity.
      * exists 0. split; [lia|reflexivity].
Qed.

Theorem pi_boundary_on (W : qwrite -> Prop) ws be fuel : Forall W ws -> faithful_on W be -> SD10pos ws be fuel.
Proof.
  intros Hws Hf.
  destruct (rends_prefix_on W be Hf ws Hws fuel 0) as (k & Lk & Ek).
  unfold SD10pos, pi, pi_ends. rewrite Ek. set (cs := cums 0 ws).
  assert (Ic : Incr cs) by apply cums_incr.
  assert (Ie : Incr (firstn k cs)) by (apply incr_firstn; exact Ic).
  assert (Lc : length cs = length ws) by apply cums_length.
  split.
  - unfold HopSI. cbn [hw hr]. intros m Hm. unfold h1_r in Hm. apply in_map_iff in Hm as (j & <- & Ij).
    apply in_seq in Ij. rewrite length_firstn in Ij.
    exists (WM j (prev cs j) (iv (prev cs j) (nth j cs 0))). split.
    + unfold h1_w. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
    + unfold Owns. cbn. unfold ms. rewrite prev_firstn_lt, nth_firstn_lt' by lia.
      split; [reflexivity|]. intros u Hu. exact Hu.
  - cbn [hr]. apply (h1_exclusive _ _ (firstn k cs)).
    split; [reflexivity|]. split; [reflexivity|]. intros j Lj. unfold ms.
    pose proof (Ie j Lj). lia.
Qed.

Theorem core_both (W : qwrite -> Prop) be : faithful_on W be ->
  TSCand.SD_pair (W, be) /\ (forall fuel ws, Forall W ws -> SD10pos ws be fuel).
Proof.
  intros H. split.
  - exact (Refine.compose_faithful_on W be H).
  - intros fuel ws Hws. exact (pi_boundary_on W ws be fuel Hws H).
Qed.

Corollary core_both_sys (W : qwrite -> Prop) be : faithful_on W be ->
  TSCand.SD_pair (W, be) /\ SD10sys W be.
Proof.
  intros H. destruct (core_both W be H) as [A B]. split; [exact A|].
  intros fuel ws Hws. apply sd10_of_pos, B, Hws.
Qed.

(** ** SD_pair does not give SD 1.0: answer and close *)

Definition be_close : backend := Expect.be_eclose (fun _ _ => true) strict.

Lemma be_close_pair : TSCand.SD_pair (qw_ok_ctl, be_close).
Proof. exact (Refine.compose qw_ok_ctl qw_ok_ctl be_close (fun w H => H) (Expect.faithful_eclose _ strict)). Qed.

Lemma w_get_ctl : qw_ok_ctl w_get.
Proof. apply qw_ok_ctl_wider, w_get_ok. Qed.

Lemma pi_close_eq : pi [w_get; w_get] be_close 3 = Hop (h1_w [26; 52]) (h1_r [52] [52]).
Proof. vm_compute. reflexivity. Qed.

Theorem sdpair_not_sd10 :
  TSCand.SD_pair (qw_ok_ctl, be_close) /\ Forall qw_ok_ctl [w_get; w_get] /\
  BoundaryViolation (pi [w_get; w_get] be_close 3).
Proof.
  split; [exact be_close_pair|]. split; [constructor; [exact w_get_ctl|constructor; [exact w_get_ctl|constructor]]|].
  left. rewrite pi_close_eq. intros H.
  destruct (H (RM 0 (iv 0 52))) as (w & Iw & A & F); [cbn; auto|].
  cbn in Iw. destruct Iw as [<-|[<-|[]]]; cbn in A, F.
  - specialize (F 30). unfold iv in F. lia.
  - lia.
Qed.

(** ** SD 1.0 does not give SD_pair: frame right, report another method *)

Definition be_relabel : backend := fun x =>
  match be_spec strict x with
  | Some (m, t, b, r) => Some (x58 :: m, t, b, r)
  | None => None
  end.

Lemma rends_ext be be' : (forall x, option_map snd (be x) = option_map snd (be' x)) ->
  forall fuel off x, rends be fuel off x = rends be' fuel off x.
Proof.
  intros H fuel. induction fuel as [|f IH]; intros off x; [reflexivity|]. cbn [rends].
  specialize (H x). destruct (be x) as [[[[m t] b] r]|], (be' x) as [[[[m' t'] b'] r']|];
    cbn in H; try discriminate; [|reflexivity].
  injection H as <-. rewrite IH. reflexivity.
Qed.

Lemma pi_relabel ws fuel : pi ws be_relabel fuel = pi ws (be_spec strict) fuel.
Proof.
  unfold pi, pi_ends. rewrite (rends_ext be_relabel (be_spec strict)); [reflexivity|].
  intros x. unfold be_relabel. destruct (be_spec strict x) as [[[[m t] b] r]|]; reflexivity.
Qed.

Theorem sd10_not_pair :
  (forall fuel ws, Forall qw_ok ws -> SD10pos ws be_relabel fuel) /\
  ~ TSCand.SD_pair (qw_ok, be_relabel).
Proof.
  split.
  - intros fuel ws Hws. unfold SD10pos. rewrite pi_relabel. exact (pi_boundary ws _ fuel Hws (faithful_spec strict)).
  - intros H. destruct (H 1 [w_get] (Forall_cons _ w_get_ok (Forall_nil _))) as (k & Lk & E).
    vm_compute in Lk. destruct k as [|[|k]]; [vm_compute in E; discriminate E| |lia].
    vm_compute in E. discriminate E.
Qed.

(** ** Both directions fail, so the two are incomparable *)
Theorem sdpair_sd10_incomparable :
  (exists F be, TSCand.SD_pair (F, be) /\ ~ SD10sys F be) /\
  (exists F be, SD10sys F be /\ ~ TSCand.SD_pair (F, be)).
Proof.
  split.
  - exists qw_ok_ctl, be_close. destruct sdpair_not_sd10 as (A & Fw & B). split; [exact A|].
    intros S. exact (S 3 _ Fw B).
  - exists qw_ok, be_relabel. destruct sd10_not_pair as (A & B). split; [|exact B].
    intros fuel ws Hws. apply sd10_of_pos, A, Hws.
Qed.
