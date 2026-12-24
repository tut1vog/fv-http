(** * SC21-SC24 (file SCChar): what SD 1.0 says on a PAIR execution, and
      the count bound as the weakest source property

    - SC21 ([sd10_iff_pos], [sd10sys_iff_pos]): on [HSDomain.pi] the
      negative form of SD 1.0 used since SC-I and its positive form are
      equivalent; the two clauses are decidable there.  The execution
      form and the system form of each predicate are kept apart:
      [PairX], [SD10], [CountX] speak about one connection and one number
      of reads, [TSCand.SD_pair], [SD10sys], [NoExcess] quantify over
      them ([sys_forms]).
    - [sd10_aligned]: for every back end, SD 1.0 on [pi] holds iff the
      reader's ends are the writer's ends, one by one, except that the
      last take may end early ([Aligned]).  Since the takes of [pi] are
      consecutive, "each take starts at some write and stays inside it"
      already fixes which write it is: the j-th.
    - SC22 ([SrcBy]): a source assignment sends each reader message to a
      writer message, injectively, subject to a relation.  With no
      relation it is the count bound ([srcby_count]), so [NoExcess] is
      the weakest member of this family ([noexcess_srcby]); with
      ownership of bytes it is SD 1.0 ([sd10_srcby]); with equality of
      views it is implied by [SD_pair] ([pairx_srcview]).  The count bound
      does not give a source with the right view
      ([noexcess_not_srcview]).
    - SC23 ([three_dims]): count, boundary and content are not
      independent: boundary gives count, content gives count.  Of the
      eight combinations three are excluded and five occur; all witnesses
      are those of SC-I and SC-II.
    - SC24 ([exact_sd10_iff], [sd10_full], [exact_hop_not_sd10]): the
      right number of takes neither gives SD 1.0 nor follows from it;
      with SD 1.0, reading up to the end of the last write gives equality
      of all ends, hence the exact count.

    No new axioms. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd ReqFwdDev
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDCore HSDomain SCPair SCCount.
From FvHttp Require CompStream Refine TSCand TSL2B BodyDev Pair.
Import ListNotations.

(** ** Ends of writes and ends of takes *)

(** The reader's ends agree with the writer's, take by take; only the last
    take may end before its write does. *)
Definition Aligned (cs es : list nat) : Prop :=
  length es <= length cs /\
  (forall j, S j < length es -> nth j es 0 = nth j cs 0) /\
  (forall j, j < length es -> nth j es 0 <= nth j cs 0).

(** The ends of consecutive takes do not decrease. *)
Definition NDecr (es : list nat) : Prop := forall j, j < length es -> prev es j <= nth j es 0.

(** Take [j] is owned by write [i]. *)
Definition PosRel (cs es : list nat) (j i : nat) : Prop :=
  prev es j = prev cs i /\ (nth j es 0 <= prev es j \/ nth j es 0 <= nth i cs 0).

Lemma prev_lt cs : Incr cs -> forall i k, i < k -> k < length cs -> prev cs i < prev cs k.
Proof.
  intros I i k L Lk. induction k as [|k IH]; [lia|].
  pose proof (I k ltac:(lia)) as Ik. change (prev cs (S k)) with (nth k cs 0).
  destruct (Nat.eq_dec i k) as [->|N]; [exact Ik|]. specialize (IH ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma prev_inj cs : Incr cs -> forall i k, i < length cs -> k < length cs -> prev cs i = prev cs k -> i = k.
Proof.
  intros I i k Li Lk E. destruct (Nat.lt_trichotomy i k) as [L|[L|L]]; [|exact L|].
  - pose proof (prev_lt cs I i k L Lk). lia.
  - pose proof (prev_lt cs I k i L Li). lia.
Qed.

Lemma in_h1_w cs w : In w (h1_w cs) <-> exists i, i < length cs /\ w = WM i (prev cs i) (iv (prev cs i) (nth i cs 0)).
Proof.
  unfold h1_w. rewrite in_map_iff. split.
  - intros (i & <- & Hi). apply List.in_seq in Hi. exists i. split; [lia|reflexivity].
  - intros (i & Li & ->). exists i. split; [reflexivity|]. apply List.in_seq. lia.
Qed.

Lemma nth_h1_r es j m : nth_error (h1_r es es) j = Some m <->
  j < length es /\ m = RM (prev es j) (iv (prev es j) (nth j es 0)).
Proof.
  unfold h1_r, ms. rewrite nth_error_map. split.
  - intros E. destruct (nth_error (List.seq 0 (length es)) j) as [k|] eqn:Ek; [|discriminate E].
    assert (Lj : j < length es) by (rewrite <- (List.length_seq (length es) 0); apply nth_error_Some; congruence).
    split; [exact Lj|]. rewrite (nth_error_nth' _ 0) in Ek by (rewrite List.length_seq; exact Lj).
    rewrite List.seq_nth in Ek by exact Lj. injection Ek as <-. injection E as <-. reflexivity.
  - intros (Lj & ->). rewrite (nth_error_nth' _ 0) by (rewrite List.length_seq; exact Lj).
    rewrite List.seq_nth by exact Lj. reflexivity.
Qed.

Lemma owns_posrel cs es i j :
  Owns (RM (prev es j) (iv (prev es j) (nth j es 0))) (WM i (prev cs i) (iv (prev cs i) (nth i cs 0))) <->
  PosRel cs es j i.
Proof.
  unfold Owns, PosRel, iv. cbn. split; intros [A F]; (split; [exact A|]).
  - destruct (le_lt_dec (nth j es 0) (prev es j)) as [L|L]; [left; exact L|right].
    specialize (F (nth j es 0 - 1) ltac:(lia)). lia.
  - intros u Hu. destruct F; lia.
Qed.

Lemma si_posrel cs es :
  HopSI (Hop (h1_w cs) (h1_r es es)) <-> forall j, j < length es -> exists i, i < length cs /\ PosRel cs es j i.
Proof.
  unfold HopSI, StructIntegrity. cbn [hw hr]. split.
  - intros S j Lj. destruct (S (RM (prev es j) (iv (prev es j) (nth j es 0)))) as (w & Hw & O).
    { apply (nth_error_In _ j). apply nth_h1_r. auto. }
    apply in_h1_w in Hw as (i & Li & ->). exists i. split; [exact Li|]. apply owns_posrel. exact O.
  - intros P m Hm. apply In_nth_error in Hm as (j & Ej). apply nth_h1_r in Ej as (Lj & ->).
    destruct (P j Lj) as (i & Li & R). exists (WM i (prev cs i) (iv (prev cs i) (nth i cs 0))).
    split; [apply in_h1_w; eauto|]. apply owns_posrel. exact R.
Qed.

Lemma excl_prev cs es :
  Exclusive (hr (Hop (h1_w cs) (h1_r es es))) <->
  forall j k, j < length es -> k < length es -> prev es j = prev es k -> j = k.
Proof.
  unfold Exclusive. cbn [hr]. split.
  - intros X j k Lj Lk E.
    apply (X j k (RM (prev es j) (iv (prev es j) (nth j es 0))) (RM (prev es k) (iv (prev es k) (nth k es 0))));
      [apply nth_h1_r; auto|apply nth_h1_r; auto|exact E].
  - intros X j k a b Ea Eb E. apply nth_h1_r in Ea as (Lj & ->). apply nth_h1_r in Eb as (Lk & ->).
    exact (X j k Lj Lk E).
Qed.

Lemma aligned_start cs es : Aligned cs es -> forall j, j < length es -> prev es j = prev cs j.
Proof. intros (_ & E & _) [|j] Lj; [reflexivity|]. cbn [prev]. apply E. exact Lj. Qed.

(** The characterization, on lists of ends. *)
Theorem aligned_iff cs es : Incr cs -> NDecr es ->
  (HopSI (Hop (h1_w cs) (h1_r es es)) /\ Exclusive (hr (Hop (h1_w cs) (h1_r es es)))) <-> Aligned cs es.
Proof.
  intros Ic Ne. rewrite si_posrel, excl_prev. split.
  - intros [S X].
    (* take j starts where write j starts, and ends inside it *)
    assert (A : forall j, j < length es -> j < length cs /\ prev es j = prev cs j /\ nth j es 0 <= nth j cs 0).
    { induction j as [|j IH]; intros Lj.
      - destruct (S 0 Lj) as (i & Li & (E & C)). pose proof (Ic 0 ltac:(lia)) as I0.
        assert (i = 0) as -> by (apply (prev_inj cs Ic); [lia|lia|cbn in *; congruence]).
        split; [lia|]. split; [reflexivity|]. cbn [prev] in *. lia.
      - destruct (IH ltac:(lia)) as (Lc & Ep & Le).
        destruct (S (Datatypes.S j) Lj) as (i & Li & (E & C)).
        pose proof (Ne j ltac:(lia)) as Nj.
        assert (D : prev es j <> prev es (Datatypes.S j)) by (intros D; pose proof (X j (Datatypes.S j) ltac:(lia) Lj D); lia).
        change (prev es (Datatypes.S j)) with (nth j es 0) in *.
        assert (i = Datatypes.S j) as ->.
        { destruct (Nat.lt_trichotomy i (Datatypes.S j)) as [L|[L|L]]; [|exact L|].
          - destruct (Nat.eq_dec i j) as [->|N]; [lia|]. pose proof (prev_lt cs Ic i j ltac:(lia) Lc). lia.
          - pose proof (prev_lt cs Ic (Datatypes.S j) i L Li) as P.
            change (prev cs (Datatypes.S j)) with (nth j cs 0) in P. lia. }
        split; [exact Li|]. split; [exact E|]. pose proof (Ic (Datatypes.S j) Li) as I1. 
        change (prev cs (Datatypes.S j)) with (nth j cs 0) in *. lia. }
    split; [|split].
    + destruct (length es) as [|n] eqn:En; [lia|]. destruct (A n ltac:(lia)) as (L & _). lia.
    + intros j Lj. destruct (A (Datatypes.S j) Lj) as (_ & E & _). exact E.
    + intros j Lj. apply (A j Lj).
  - intros Al. pose proof (aligned_start cs es Al) as St. destruct Al as (L & E & Le). split.
    + intros j Lj. exists j. split; [lia|]. split; [apply St, Lj|right; apply Le, Lj].
    + intros j k Lj Lk Q. rewrite (St j Lj), (St k Lk) in Q. apply (prev_inj cs Ic); [lia|lia|exact Q].
Qed.

Lemma bounded_dec (P : nat -> Prop) (D : forall j, {P j} + {~ P j}) n :
  {forall j, j < n -> P j} + {~ forall j, j < n -> P j}.
Proof.
  induction n as [|n IH]; [left; intros j Lj; lia|]. destruct IH as [Y|N].
  - destruct (D n) as [Yn|Nn].
    + left. intros j Lj. destruct (Nat.eq_dec j n) as [->|Q]; [exact Yn|apply Y; lia].
    + right. intros H. apply Nn, H. lia.
  - right. intros H. apply N. intros j Lj. apply H. lia.
Defined.

Lemma aligned_dec cs es : {Aligned cs es} + {~ Aligned cs es}.
Proof.
  unfold Aligned. destruct (le_dec (length es) (length cs)) as [L|L]; [|right; tauto].
  destruct (bounded_dec (fun j => S j < length es -> nth j es 0 = nth j cs 0)
    (fun j => match lt_dec (S j) (length es), Nat.eq_dec (nth j es 0) (nth j cs 0) with
              | right N, _ => left (fun H => False_ind _ (N H))
              | _, left E => left (fun _ => E)
              | left Y, right N => right (fun H => N (H Y)) end) (length es)) as [A|A].
  - destruct (bounded_dec (fun j => nth j es 0 <= nth j cs 0) (fun j => le_dec _ _) (length es)) as [B|B].
    + left. split; [exact L|]. split; [intros j Lj; apply A; lia|exact B].
    + right. tauto.
  - right. intros (_ & H & _). apply A. intros j _ Lj. exact (H j Lj).
Qed.

(** ** On PAIR executions *)

Lemma rends_ndecr_from be : forall fuel off x j, j < length (rends be fuel off x) ->
  startp off (rends be fuel off x) j <= nth j (rends be fuel off x) 0.
Proof.
  induction fuel as [|f IH]; intros off x j Lj; [cbn in Lj; lia|]. cbn [rends] in *.
  destruct (be x) as [[[[m t] b] r]|]; [|cbn in Lj; lia].
  destruct j as [|j]; [cbn; lia|]. cbn [length] in Lj.
  specialize (IH (off + (length x - length r)) r j ltac:(lia)). destruct j as [|j]; cbn in *; exact IH.
Qed.

Lemma pi_ends_ndecr ws be fuel : NDecr (pi_ends ws be fuel).
Proof. intros j Lj. unfold pi_ends in *. rewrite <- startp_0. apply rends_ndecr_from. exact Lj. Qed.

Theorem sd10_aligned ws be fuel : SD10pos ws be fuel <-> Aligned (cums 0 ws) (pi_ends ws be fuel).
Proof. apply aligned_iff; [apply cums_incr|apply pi_ends_ndecr]. Qed.

(** SC21: negative and positive form agree on [pi]. *)
Theorem sd10_iff_pos ws be fuel : SD10 ws be fuel <-> SD10pos ws be fuel.
Proof.
  split; [|apply sd10_of_pos]. intros N. apply sd10_aligned.
  destruct (aligned_dec (cums 0 ws) (pi_ends ws be fuel)) as [A|A]; [exact A|]. exfalso.
  apply N. destruct (exclusive_dec (hr (pi ws be fuel))) as [X|X]; [left|right; exact X].
  intros S. apply A, sd10_aligned. split; assumption.
Qed.

Corollary sd10sys_iff_pos F be :
  SD10sys F be <-> forall fuel ws, Forall F ws -> SD10pos ws be fuel.
Proof. unfold SD10sys. split; intros H fuel ws Hws; apply sd10_iff_pos, H, Hws. Qed.

(** The execution forms. *)
Definition PairX (ws : list qwrite) (be : backend) (fuel : nat) : Prop :=
  Refine.obs_prefix (Refine.observed be fuel ws) (Refine.forwarded ws).
Definition CountX (ws : list qwrite) (be : backend) (fuel : nat) : Prop :=
  length (be_stream be fuel (qstream ws)) <= length ws.

Theorem sys_forms F be :
  (TSCand.SD_pair (F, be) <-> forall fuel ws, Forall F ws -> PairX ws be fuel) /\
  (SD10sys F be <-> forall fuel ws, Forall F ws -> SD10 ws be fuel) /\
  (NoExcess F be <-> forall fuel ws, Forall F ws -> CountX ws be fuel).
Proof. split; [reflexivity|]. split; [reflexivity|apply noexcess_iff]. Qed.

(** ** SC22: sources *)

(** Each of [nr] reader messages has one of [nw] writer messages as its
    source, no two the same, and [Rel] holds between them. *)
Definition SrcBy (Rel : nat -> nat -> Prop) (nr nw : nat) : Prop :=
  exists f, (forall j, j < nr -> f j < nw /\ Rel j (f j)) /\
            (forall j k, j < nr -> k < nr -> f j = f k -> j = k).

Lemma srcby_mono (R R' : nat -> nat -> Prop) nr nw :
  (forall j i, R j i -> R' j i) -> SrcBy R nr nw -> SrcBy R' nr nw.
Proof. intros H (f & A & I). exists f. split; [|exact I]. intros j Lj. destruct (A j Lj). auto. Qed.

(** With no relation: exactly the count bound. *)
Theorem srcby_count nr nw : SrcBy (fun _ _ => True) nr nw <-> nr <= nw.
Proof.
  split.
  - intros (f & A & I).
    assert (N : NoDup (map f (List.seq 0 nr))).
    { apply NoDup_nth_error. intros j k Lj E. rewrite length_map, List.length_seq in Lj.
      destruct (lt_dec k nr) as [Lk|Lk].
      - rewrite !nth_error_map, !(nth_error_nth' _ 0), !List.seq_nth in E by (rewrite ?List.length_seq; lia).
        cbn in E. injection E as E. exact (I j k Lj Lk E).
      - rewrite (proj2 (nth_error_None (map f (List.seq 0 nr)) k)) in E by (rewrite length_map, List.length_seq; lia).
        apply nth_error_None in E. rewrite length_map, List.length_seq in E. lia. }
    assert (C : incl (map f (List.seq 0 nr)) (List.seq 0 nw)).
    { intros y Hy. apply in_map_iff in Hy as (j & <- & Hj). apply List.in_seq in Hj. apply List.in_seq.
      destruct (A j ltac:(lia)). lia. }
    pose proof (NoDup_incl_length N C) as L. rewrite length_map, !List.length_seq in L. exact L.
  - intros L. exists (fun j => j). split; [intros j Lj; split; [lia|exact Logic.I]|auto].
Qed.

Corollary srcby_bound Rel nr nw : SrcBy Rel nr nw -> nr <= nw.
Proof. intros H. apply srcby_count. exact (srcby_mono _ _ _ _ (fun _ _ _ => Logic.I) H). Qed.

Definition SrcView (ws : list qwrite) (be : backend) (fuel : nat) : Prop :=
  SrcBy (fun j i => nth_error (Refine.observed be fuel ws) j = nth_error (Refine.forwarded ws) i)
    (length (Refine.observed be fuel ws)) (length (Refine.forwarded ws)).

Theorem noexcess_srcby F be : NoExcess F be <->
  forall fuel ws, Forall F ws -> SrcBy (fun _ _ => True) (length (be_stream be fuel (qstream ws))) (length ws).
Proof. rewrite noexcess_iff. split; intros H fuel ws Hws; apply srcby_count, H, Hws. Qed.

(** SD 1.0 on [pi] is a source assignment by ownership of bytes, and the
    assignment is the identity. *)
Theorem sd10_srcby ws be fuel : let cs := cums 0 ws in let es := pi_ends ws be fuel in
  (SD10pos ws be fuel <-> SrcBy (PosRel cs es) (length es) (length cs)) /\
  (SD10pos ws be fuel -> forall j, j < length es -> j < length cs /\ PosRel cs es j j).
Proof.
  intros cs es. assert (Ic : Incr cs) by apply cums_incr.
  assert (Id : SD10pos ws be fuel -> forall j, j < length es -> j < length cs /\ PosRel cs es j j).
  { intros A j Lj. apply sd10_aligned in A. pose proof (aligned_start _ _ A j Lj) as St.
    destruct A as (L & _ & Le). split; [exact (Nat.lt_le_trans _ _ _ Lj L)|]. split; [exact St|right; apply Le, Lj]. }
  split; [|exact Id]. split.
  - intros A. exists (fun j => j). split; [exact (Id A)|auto].
  - intros (f & A & I). split.
    + apply si_posrel. intros j Lj. exists (f j). apply A, Lj.
    + apply excl_prev. intros j k Lj Lk E. destruct (A j Lj) as (Lf & Ej & _), (A k Lk) as (Lg & Ek & _).
      apply (I j k Lj Lk). apply (prev_inj cs Ic); [exact Lf|exact Lg|]. unfold es in *. congruence.
Qed.

(** [SD_pair] on one execution: the identity is a source by views. *)
Lemma obs_prefix_iff (a b : list Refine.obs) :
  Refine.obs_prefix a b <-> length a <= length b /\ forall j, j < length a -> nth_error a j = nth_error b j.
Proof.
  split.
  - intros (k & Lk & ->). rewrite length_firstn, Nat.min_l by exact Lk. split; [exact Lk|].
    intros j Lj. rewrite nth_error_firstn. destruct (Nat.ltb_spec j k); [reflexivity|lia].
  - intros (L & E). exists (length a). split; [exact L|]. apply nth_error_ext. intros j.
    rewrite nth_error_firstn. destruct (Nat.ltb_spec j (length a)) as [Lj|Lj]; [apply E, Lj|].
    apply nth_error_None. exact Lj.
Qed.

Theorem pairx_srcview ws be fuel : PairX ws be fuel -> SrcView ws be fuel.
Proof.
  intros P. apply obs_prefix_iff in P as (L & E). exists (fun j => j). split; [|auto].
  intros j Lj. split; [lia|apply E, Lj].
Qed.

(** A source by views does not fix the order: two exchanged views have
    one (a fact about lists, not about a component). *)
Theorem srcby_not_order : exists a b : list nat,
  SrcBy (fun j i => nth_error a j = nth_error b i) (length a) (length b) /\ ~ exists k, a = firstn k b.
Proof.
  exists [1; 0], [0; 1]. split.
  - exists (fun j => 1 - j). split.
    + intros [|[|j]] Lj; cbn in *; (split; [lia|]); try reflexivity; lia.
    + intros [|[|j]] [|[|k]] Lj Lk E; cbn in *; try reflexivity; try discriminate E; lia.
  - intros ([|[|[|k]]] & E); discriminate E.
Qed.

(** The count bound, even with SD 1.0, does not give a source with the
    right view: SC-I's relabelling back end. *)
Theorem noexcess_not_srcview : let F := fun w => w = w_get in
  NoExcess F be_relabel /\ SD10sys F be_relabel /\ ~ (forall fuel ws, Forall F ws -> SrcView ws be_relabel fuel).
Proof.
  intros F. assert (S : SD10sys F be_relabel).
  { intros fuel ws Hws. apply sd10_of_pos, (proj1 sd10_not_pair).
    eapply Forall_impl; [|exact Hws]. intros w ->. exact w_get_ok. }
  split; [exact (sd10_noexcess _ _ S)|]. split; [exact S|]. intros H.
  destruct (H 1 [w_get] (Forall_cons _ eq_refl (Forall_nil _))) as (f & A & _).
  destruct (A 0 ltac:(vm_compute; lia)) as (L & E).
  replace (length (Refine.forwarded [w_get])) with 1 in L by reflexivity.
  replace (f 0) with 0 in E by lia. vm_compute in E. discriminate E.
Qed.

(** ** SC23: count, boundary, content *)

Definition Dims (n b c : Prop) (F : qwrite -> Prop) (be : backend) : Prop :=
  (NoExcess F be <-> n) /\ (SD10sys F be <-> b) /\ (TSCand.SD_pair (F, be) <-> c).

(** The five combinations that occur, with the witnesses of SC-I and
    SC-II, and the three that cannot. *)
Theorem three_dims :
  (exists F be, Dims True True True F be) /\
  (exists F be, Dims True True False F be) /\
  (exists F be, Dims True False True F be) /\
  (exists F be, Dims True False False F be) /\
  (exists F be, Dims False False False F be) /\
  (forall F be, ~ NoExcess F be -> ~ SD10sys F be /\ ~ TSCand.SD_pair (F, be)).
Proof.
  unfold Dims. split; [|split; [|split; [|split; [|split]]]].
  - exists qw_ok_ctl, (be_spec strict). destruct (core_both_sys _ _ (faithful_ctl_spec strict)) as [P S].
    pose proof (sd10_noexcess _ _ S). tauto.
  - exists (fun w => w = w_get), be_relabel. destruct noexcess_not_srcview as (N & S & V).
    split; [tauto|]. split; [tauto|]. split; [|tauto]. intros P. apply V. intros fuel ws Hws.
    apply pairx_srcview, P, Hws.
  - exists qw_ok_ctl, be_close. destruct sdpair_not_sd10 as (P & Fw & B). pose proof (sdpair_noexcess _ _ P) as N.
    split; [tauto|]. split; [|tauto]. split; [|tauto]. intros S. exact (S 3 _ Fw B).
  - destruct noexcess_not_or as (F & be & N & P & S). exists F, be. tauto.
  - exists Pair.ngx_front, (BodyDev.be_xspec BodyDev.cl0_all strict). pose proof l21_not_noexcess as N.
    pose proof (sd10_noexcess Pair.ngx_front (BodyDev.be_xspec BodyDev.cl0_all strict)).
    pose proof (sdpair_noexcess Pair.ngx_front (BodyDev.be_xspec BodyDev.cl0_all strict)). tauto.
  - intros F be N. split; intros H; apply N; [exact (sd10_noexcess _ _ H)|exact (sdpair_noexcess _ _ H)].
Qed.

(** ** SC24: the exact count and SD 1.0 *)

(** With the exact count, SD 1.0 is: every take but the last ends where
    its write ends, and the last stays inside its write. *)
Theorem exact_sd10_iff ws be fuel : TSL2B.Exact (be_mr be) fuel (qstream ws) (length ws) ->
  let cs := cums 0 ws in let es := pi_ends ws be fuel in
  SD10 ws be fuel <->
  (forall j, S j < length ws -> nth j es 0 = nth j cs 0) /\
  (forall j, j < length ws -> nth j es 0 <= nth j cs 0).
Proof.
  intros E cs es. rewrite sd10_iff_pos, sd10_aligned. fold cs es. unfold Aligned.
  assert (L : length es = length ws).
  { subst es. unfold pi_ends. rewrite rends_mstream_length. exact E. }
  assert (Lc : length cs = length ws) by apply cums_length. rewrite L, Lc. intuition.
Qed.

(** SD 1.0 and a last take that ends where the last write ends: all ends
    agree, so the count is exact. *)
Theorem sd10_full ws be fuel : let cs := cums 0 ws in let es := pi_ends ws be fuel in
  SD10 ws be fuel -> es <> [] -> nth (length es - 1) es 0 = nth (length cs - 1) cs 0 ->
  es = cs /\ TSL2B.Exact (be_mr be) fuel (qstream ws) (length ws).
Proof.
  intros cs es S N E. apply sd10_iff_pos, sd10_aligned in S. fold cs es in S. destruct S as (L & A & B).
  assert (Le : 0 < length es) by (destruct es; [contradiction|cbn; lia]).
  assert (Ic : Incr cs) by apply cums_incr.
  assert (Ln : length es = length cs).
  { destruct (Nat.eq_dec (length es) (length cs)) as [Q|Q]; [exact Q|].
    pose proof (B (length es - 1) ltac:(lia)) as B1.
    pose proof (prev_lt cs Ic (length es) (length cs - 1)) as P1. pose proof (Ic (length cs - 1) ltac:(lia)) as I1.
    replace (prev cs (length es)) with (nth (length es - 1) cs 0) in P1
      by (destruct (length es); [lia|cbn; rewrite Nat.sub_0_r; reflexivity]).
    destruct (Nat.eq_dec (length es) (length cs - 1)) as [Q'|Q'].
    - rewrite <- Q' in I1 at 1. replace (prev cs (length es)) with (nth (length es - 1) cs 0) in I1
        by (destruct (length es); [lia|cbn; rewrite Nat.sub_0_r; reflexivity]). lia.
    - specialize (P1 ltac:(lia) ltac:(lia)). lia. }
  assert (Q : es = cs).
  { apply (nth_ext _ _ 0 0 Ln). intros j Lj. destruct (Nat.eq_dec (Datatypes.S j) (length es)) as [K|K].
    - replace j with (length es - 1) by lia. rewrite E, Ln. reflexivity.
    - apply A. lia. }
  split; [exact Q|]. unfold TSL2B.Exact. rewrite <- (rends_mstream_length be fuel 0).
  change (length es = length ws). rewrite Q. apply cums_length.
Qed.

(** The exact count alone does not give SD 1.0: SD's own one-to-one hop
    [SDTrans.hopBs], whose reader message runs past its write.  (A
    statement about hops; that hop is not claimed to be a [pi] image.) *)
Theorem exact_hop_not_sd10 : length (hr hopBs) = length (hw hopBs) /\ BoundaryViolation hopBs.
Proof. split; [reflexivity|]. left. exact (proj1 (proj2 sem_not_origin)). Qed.
