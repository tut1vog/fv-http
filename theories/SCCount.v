(** * SC11-SC13, SC19 (file SCCount): reader counts, boundary violations,
      and a common necessary property of SD_pair and SD 1.0

    SC-I related the PAIR predicate [TSCand.SD_pair] and SD 1.0 on the
    observation [HSDomain.pi] only through a sufficient core
    ([SCPair.core_both]).  This file looks for what both predicates
    *imply*.

    - SC11/SC12 ([rends_stream_length], [rends_mstream_length]): the TD
      reader abstraction of #605 ([CompStream.mstream] on [ReqFwd.be_mr])
      and the reader ends of [pi] ([HSDomain.rends]) are computed by the
      same recursion: they have the same length.  Each keeps what the
      other drops ([SCSub] has the two witnesses): the stream keeps the
      views and forgets where each take ended, the ends keep where each
      take ended and forget the views.
    - SC13 ([count_bound], [excess_bv]): on any SD 1.0 hop over [nat], a
      hop with more reader messages than writer messages has a boundary
      violation.  Exclusivity makes the reader anchors pairwise distinct,
      structural integrity puts each of them among the writer anchors:
      pigeonhole.  So TD's common statement [TSL2B.Excess] with the
      number of writes as reference count gives an SD 1.0 violation on
      any writer segmentation ([excess_hobs]), in particular on PAIR
      executions ([excess_pi]).  This is the step HO-6 asks for, on SD 1.0
      rather than on [Refine.NoSmuggle], and it does not need the
      [ReqFwd] write shape: [hobs] takes any list of writer messages.
    - SC19 ([NoExcess], [sdpair_noexcess], [sd10_noexcess]): "the reader
      never takes more requests than were written" is implied by both
      [SD_pair] (through #605's [TSL2B.excess_refutes]) and SD 1.0
      ([sd10_noexcess]).  It is a property of its own, request-count
      integrity: no request appears that no writer sent.  It is not the
      disjunction of the two ([noexcess_not_or]: a back end that merges
      writes satisfies it and violates both), so neither implication
      reverses, and the four TD-L2 witnesses violate it where the
      reference count is the number of writes ([l21_not_noexcess]).

    No new axioms. *)

From Stdlib Require Import List ListDec Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd ReqFwdDev
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDCore HSDomain HSExec SCHS SCPair.
From FvHttp Require CompStream Refine TSCand TSL2 TSL2X TSL2B BodyDev Pair.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** SC12: the stream and the ends have the same length *)

Lemma rends_stream_length be : forall fuel off x,
  length (rends be fuel off x) = length (be_stream be fuel x).
Proof.
  induction fuel as [|f IH]; intros off x; [reflexivity|]. cbn [rends be_stream].
  destruct (be x) as [[[[m t] b] r]|]; [cbn [length]; rewrite IH; reflexivity|reflexivity].
Qed.

Lemma rends_mstream_length be fuel off x :
  length (rends be fuel off x) = length (CompStream.mstream (be_mr be) fuel x).
Proof. rewrite rends_stream_length, be_stream_mstream. reflexivity. Qed.

(** ** SC13: more reader messages than writer messages is a violation *)

Lemma exclusive_nodup {U} (M : list (rmsg U)) : Exclusive M -> NoDup (map (@r_anchor U) M).
Proof.
  intros X. apply NoDup_nth_error. intros j k Lj E.
  rewrite length_map in Lj.
  destruct (nth_error M j) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia].
  rewrite !nth_error_map, Ea in E. cbn in E.
  destruct (nth_error M k) as [b|] eqn:Eb; [|discriminate E]. cbn in E. injection E as E.
  exact (X j k a b Ea Eb E).
Qed.

Lemma si_incl {U} (W : list (wmsg U)) (M : list (rmsg U)) :
  StructIntegrity W M -> incl (map (@r_anchor U) M) (map (@w_anchor U) W).
Proof.
  intros S u Hu. apply in_map_iff in Hu as (m & <- & Hm).
  destruct (S m Hm) as (w & Hw & A & _). apply in_map_iff. exists w. split; [symmetry; exact A|exact Hw].
Qed.

(** The positive form: an SD 1.0-safe hop has no more reader messages
    than writer messages. *)
Lemma count_bound_pos {U} (H : hop U) : HopSI H -> Exclusive (hr H) -> length (hr H) <= length (hw H).
Proof.
  intros S X. pose proof (NoDup_incl_length (exclusive_nodup _ X) (si_incl _ _ S)) as L.
  rewrite !length_map in L. exact L.
Qed.

Lemma exclusive_dec (M : list (rmsg nat)) : {Exclusive M} + {~ Exclusive M}.
Proof.
  destruct (NoDup_dec Nat.eq_dec (map (@r_anchor nat) M)) as [N|N].
  - left. intros j k a b Ea Eb E. apply (proj1 (NoDup_nth_error _) N j k).
    + rewrite length_map. apply nth_error_Some. rewrite Ea. discriminate.
    + rewrite !nth_error_map, Ea, Eb. cbn. rewrite E. reflexivity.
  - right. intros X. exact (N (exclusive_nodup _ X)).
Qed.

Theorem excess_bv (H : hop nat) : length (hw H) < length (hr H) -> BoundaryViolation H.
Proof.
  intros L. destruct (exclusive_dec (hr H)) as [X|X]; [left|right; exact X].
  intros S. pose proof (count_bound_pos H S X). lia.
Qed.

Corollary count_bound (H : hop nat) : ~ BoundaryViolation H -> length (hr H) <= length (hw H).
Proof. intros N. destruct (le_lt_dec (length (hr H)) (length (hw H))) as [L|L]; [exact L|]. exfalso. exact (N (excess_bv H L)). Qed.

(** ** The common statement of #605 on SD 1.0 *)

Lemma length_h1_w' cs : length (h1_w cs) = length cs.
Proof. unfold h1_w. rewrite length_map, length_seq. reflexivity. Qed.

Lemma length_h1_r' ce me : length (h1_r ce me) = length me.
Proof. unfold h1_r. rewrite length_map, length_seq. reflexivity. Qed.

Lemma length_xc ws : length (xc ws) = length ws.
Proof. unfold xc. rewrite length_map, length_seq. reflexivity. Qed.

(** Any writer segmentation: [ws] is the list of writer messages. *)
Theorem excess_hobs (ws : list bytes) be fuel :
  TSL2B.Excess (be_mr be) fuel (xs ws) (length ws) -> BoundaryViolation (hobs ws be fuel).
Proof.
  unfold TSL2B.Excess. intros E. apply excess_bv. unfold hobs. cbn [hw hr].
  rewrite length_h1_w', length_h1_r', length_xc, rends_mstream_length. exact E.
Qed.

Theorem excess_pi ws be fuel :
  TSL2B.Excess (be_mr be) fuel (qstream ws) (length ws) -> BoundaryViolation (pi ws be fuel).
Proof.
  intros E. rewrite pi_hobs. apply excess_hobs. rewrite xs_map, length_map. exact E.
Qed.

(** L2-1 through the common statement: #605's [l21_excess] gives the
    SD 1.0 violation of SC-I's [sc01_iff] for [cl0_all], with no
    computation of the ends. *)
Corollary l21_excess_sd10 : BoundaryViolation (pi [TSL2.kw] (BodyDev.be_xspec BodyDev.cl0_all strict) 3).
Proof. apply excess_pi. exact (proj1 TSL2B.l21_excess). Qed.

(** L2-3 at the level of one execution: the writer is the client's one
    request (a byte string, not a [qwrite]), the reader [be_mr] of the
    proxy's reading; #605's [l23_excess] gives the SD 1.0 violation.
    This is not a system-level statement: [NoExcess] below is stated for
    [qwrite] classes. *)
Corollary l23_excess_sd10 :
  BoundaryViolation (hobs [TSL2X.w_get_cl] (BodyDev.be_xspec (BodyDev.cl0_methods [Pair.s2b "GET"]) strict) 3).
Proof.
  apply excess_hobs. replace (xs [TSL2X.w_get_cl]) with TSL2X.w_get_cl by reflexivity.
  exact (proj1 TSL2B.l23_excess).
Qed.

(** ** SC19: a common necessary property *)

(** Request-count integrity: on every connection filled with writes of
    [F], the reader takes no more requests than were written. *)
Definition NoExcess (F : qwrite -> Prop) (be : backend) : Prop :=
  forall fuel ws, Forall F ws -> ~ TSL2B.Excess (be_mr be) fuel (qstream ws) (length ws).

Lemma noexcess_iff F be :
  NoExcess F be <-> forall fuel ws, Forall F ws -> length (be_stream be fuel (qstream ws)) <= length ws.
Proof.
  unfold NoExcess, TSL2B.Excess. split; intros H fuel ws Hws; specialize (H fuel ws Hws);
    rewrite <- be_stream_mstream in *; lia.
Qed.

Theorem sdpair_noexcess F be : TSCand.SD_pair (F, be) -> NoExcess F be.
Proof. intros H fuel ws Hws E. exact (TSL2B.excess_refutes F be fuel ws Hws E H). Qed.

Theorem sd10_noexcess F be : SD10sys F be -> NoExcess F be.
Proof. intros H fuel ws Hws E. exact (H fuel ws Hws (excess_pi ws be fuel E)). Qed.

Corollary common_necessary F be : TSCand.SD_pair (F, be) \/ SD10sys F be -> NoExcess F be.
Proof. intros [A|A]; [exact (sdpair_noexcess _ _ A)|exact (sd10_noexcess _ _ A)]. Qed.

(** Not trivial: the L2-1 system violates it. *)
Corollary l21_not_noexcess : ~ NoExcess Pair.ngx_front (BodyDev.be_xspec BodyDev.cl0_all strict).
Proof.
  intros H. apply (H 3 [TSL2.kw]); [exact (Forall_cons _ (proj1 TSL2.kw_front) (Forall_nil _))|].
  exact (proj1 TSL2B.l21_excess).
Qed.

(** Not the disjunction: a back end that takes everything left on the
    connection as one request merges the writes.  It never takes more
    requests than were written, yet it reports a view no writer sent
    (not [SD_pair]) and its one reader message spans two writer messages
    (not SD 1.0). *)
Definition be_merge : backend := fun x =>
  match x with [] => None | _ => Some ([x58], [], [], []) end.

Lemma merge_stream fuel x : length (be_stream be_merge fuel x) <= 1 /\ (x = [] -> be_stream be_merge fuel x = []).
Proof.
  destruct fuel as [|f]; [cbn; split; [lia|reflexivity]|]. cbn [be_stream].
  destruct x as [|b x]; [cbn; split; [lia|reflexivity]|]. cbn [be_merge].
  destruct f; cbn; split; (lia || discriminate).
Qed.

Lemma merge_noexcess F : NoExcess F be_merge.
Proof.
  apply noexcess_iff. intros fuel ws _. destruct ws as [|w ws].
  - destruct (merge_stream fuel (qstream [])) as [_ E]. rewrite E by reflexivity. cbn. lia.
  - destruct (merge_stream fuel (qstream (w :: ws))) as [L _]. cbn [length]. lia.
Qed.

Lemma merge_not_pair : ~ TSCand.SD_pair ((fun w => w = HSDomain.w_get), be_merge).
Proof.
  intros H. destruct (H 1 [HSDomain.w_get] (Forall_cons _ eq_refl (Forall_nil _))) as (k & Lk & E).
  cbn in Lk. destruct k as [|[|k]]; [vm_compute in E; discriminate E| |lia].
  vm_compute in E. discriminate E.
Qed.

Lemma merge_not_sd10 : ~ SD10sys (fun w => w = HSDomain.w_get) be_merge.
Proof.
  intros H. apply (H 1 [HSDomain.w_get; HSDomain.w_get]); [repeat constructor|].
  replace (pi [HSDomain.w_get; HSDomain.w_get] be_merge 1) with (Hop (h1_w [26; 52]) (h1_r [52] [52]))
    by (vm_compute; reflexivity).
  rewrite <- pi_close_eq. exact (proj2 (proj2 sdpair_not_sd10)).
Qed.

Theorem noexcess_not_or : exists F be,
  NoExcess F be /\ ~ TSCand.SD_pair (F, be) /\ ~ SD10sys F be.
Proof.
  exists (fun w => w = HSDomain.w_get), be_merge.
  split; [apply merge_noexcess|]. split; [exact merge_not_pair|exact merge_not_sd10].
Qed.
