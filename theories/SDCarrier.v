(** * SD13/SD15: derived provenance on the HTTP/1.1 byte carrier

    Review SD-R2: [SDCorrespondence.no_desync_provenance] concludes
    [csingle] (byte-range provenance) for every commitment, not the full
    [ProvFree]; and [desync_without_smuggling] exhibits offsets, not an
    execution satisfying [ProvFree].  Review SD-R3: the roles [KMsg] /
    [KData] were inputs of the abstract model.  This file closes both
    gaps on one execution domain, the byte carrier:

    - *derived provenance*: [csrc_list cs es j] computes commitment
      [j]'s provenance from the offsets alone ([csrc_list_spec]: it is
      exactly [csrc]); [ctrace cs es] is the SD trace of the carrier
      (every write accepted and forwarded, then the commitments), whose
      provenance is derived, not declared ([ctrace_provenance]);
    - [h1_provfree_iff]: with nonempty writes and commitments
      ([Incr cs], [Incr es]) that consume only written bytes ([Within]),
        ProvFree P_h1 (ctrace cs es)  <->  AlmostBoundary cs es
      where [AlmostBoundary] is [CompSpec.Boundary] except that the last
      commitment may end early (a receiver that stops in the middle of
      the last write and rejects or closes);
    - [h1_struct_iff]: on the carrier, [ProvFree] fails only through
      structure: purity alone gives the full [ProvFree];
    - the desynchronization relationship, now with the full definition:
      [h1_no_desync_provfree] (no desync ⟹ [ProvFree]),
      [h1_smuggle_desync] (a violation of [ProvFree] ⟹ desync, using
      that [Desync] is decidable), [h1_desync_provfree] (a desynchronized
      execution that satisfies [ProvFree]: [ctrace [10] [5]]), and
      [almost_desync_last]: desync without a violation is exactly an
      early end of the last commitment. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec SDExecution SDCorrespondence SDLayers.
Import ListNotations.

(** ** Derived provenance *)
Definition overlapb (a b c d : nat) : bool := (a <? d) && (c <? b).

Lemma overlapb_spec a b c d : overlapb a b c d = true <-> overlap a b c d.
Proof. unfold overlapb, overlap. rewrite andb_true_iff, !Nat.ltb_lt. tauto. Qed.

Definition role_of (cs es : list nat) (j i : nat) : role := if Nat.eqb (prev es j) (prev cs i) then KMsg else KData.

Definition csrc_list (cs es : list nat) (j : nat) : list (nat * role) :=
  map (fun i => (i, role_of cs es j i))
      (filter (fun i => overlapb (prev es j) (nth j es 0) (prev cs i) (nth i cs 0)) (seq 0 (length cs))).

Lemma csrc_list_spec cs es j i k : In (i, k) (csrc_list cs es j) <-> csrc cs es j i k.
Proof.
  unfold csrc_list, csrc. rewrite in_map_iff. split.
  - intros (i' & E & H). injection E as <- <-. apply filter_In in H. destruct H as (H & O).
    apply in_seq in H. apply overlapb_spec in O. split; [lia|split; [exact O|reflexivity]].
  - intros (L & O & ->). exists i. split; [reflexivity|]. apply filter_In. split; [apply in_seq; lia|].
    apply overlapb_spec, O.
Qed.

Lemma csrc_list_nodup cs es j : NoDup (csrc_list cs es j).
Proof.
  apply (NoDup_map_inv fst). unfold csrc_list. rewrite map_map. cbn. rewrite map_id.
  apply NoDup_filter, seq_NoDup.
Qed.

(** Commitment [j] consumed only bytes from writes. *)
Definition CPure (cs es : list nat) : Prop := forall j i k, j < length es -> csrc cs es j i k -> k = KMsg.

Definition Within (cs es : list nat) : Prop :=
  forall j, j < length es -> 0 < length cs /\ nth j es 0 <= nth (pred (length cs)) cs 0.

(** [CompSpec.Boundary], except that the last commitment may end early. *)
Definition AlmostBoundary (cs es : list nat) : Prop :=
  (forall j, S j < length es -> nth j es 0 = nth j cs 0) /\ length es <= length cs /\
  (forall j, S j = length es -> nth j es 0 <= nth j cs 0).

(** ** The trace of a carrier *)
Abbreviation CTr := (trace nat unit unit nat unit).
Definition cw (i : nat) : ureq nat unit unit := UReq i tt tt.
Definition cd (cs es : list nat) (j : nat) : dreq nat unit nat unit := DReq j tt (csrc_list cs es j) None.
Definition cwrites (n : nat) : CTr := flat_map (fun i => [EAccept (cw i); EForward (cw i)]) (seq 0 n).
Definition ctrace (cs es : list nat) : CTr := cwrites (length cs) ++ map (fun j => ECommit (cd cs es j)) (seq 0 (length es)).

(** HTTP/1.1 forwarding: one to one, in order, any content. *)
Definition P_h1 : policy unit unit := one_to_one (fun _ _ => True).

(** The provenance of the trace is the derived one. *)
Theorem ctrace_provenance cs es j d :
  nth_error (commits (ctrace cs es)) j = Some d -> j < length es /\ d_src d = csrc_list cs es j.
Proof.
  unfold ctrace, commits, cwrites. rewrite flat_map_app.
  assert (W : forall l, flat_map (@com_of nat unit unit nat unit) (flat_map (fun i => [EAccept (cw i); EForward (cw i)]) l) = []).
  { induction l; cbn; auto. }
  rewrite W. cbn.
  assert (C : forall l, flat_map (@com_of nat unit unit nat unit) (map (fun j => ECommit (cd cs es j)) l) = map (cd cs es) l).
  { induction l; cbn; [reflexivity|]. rewrite IHl. reflexivity. }
  rewrite C, nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (length es)); [|discriminate].
  intros E. injection E as <-. split; [lia|reflexivity].
Qed.

Lemma pairs_length (l : list nat) : length (flat_map (fun i => [@EAccept nat unit unit nat unit (cw i); EForward (cw i)]) l) = 2 * length l.
Proof. induction l; cbn; [reflexivity|]. rewrite IHl. lia. Qed.

Lemma cwrites_length n : length (cwrites n) = 2 * n.
Proof. unfold cwrites. rewrite pairs_length, length_seq. reflexivity. Qed.

Lemma pairs_nth (l : list nat) k :
  nth_error (flat_map (fun i => [@EAccept nat unit unit nat unit (cw i); EForward (cw i)]) l) (2 * k) =
  option_map (fun i => EAccept (cw i)) (nth_error l k).
Proof.
  revert k. induction l as [|x l IH]; intros k; [destruct k; reflexivity|].
  destruct k as [|k]; [reflexivity|]. replace (2 * S k) with (S (S (2 * k))) by lia. cbn [flat_map app nth_error].
  apply IH.
Qed.

Lemma cwrites_nth n i : i < n -> nth_error (cwrites n) (2 * i) = Some (EAccept (cw i)).
Proof.
  intros L. unfold cwrites. rewrite pairs_nth, nth_error_seq. destruct (Nat.ltb_spec i n); [reflexivity|lia].
Qed.

Lemma cwrites_forward n i : i < n -> In (EForward (cw i)) (cwrites n).
Proof.
  intros L. apply in_flat_map. exists i. split; [apply in_seq; lia|right; left; reflexivity].
Qed.

Lemma cwrites_no_commit n d : ~ In (ECommit d) (cwrites n).
Proof. intros H. apply in_flat_map in H. destruct H as (i & _ & [H|[H|[]]]); discriminate. Qed.

Lemma ctrace_accepted cs es : accepted (ctrace cs es) = map cw (seq 0 (length cs)).
Proof.
  unfold ctrace, accepted, cwrites. rewrite flat_map_app.
  assert (C : forall l, flat_map (@acc_of nat unit unit nat unit) (map (fun j => ECommit (cd cs es j)) l) = []).
  { induction l; cbn; auto. }
  rewrite C, app_nil_r. generalize (seq 0 (length cs)). induction l; cbn; [reflexivity|]. rewrite IHl. reflexivity.
Qed.

Lemma ctrace_acc_pos cs es a i : i < length cs -> accepted_at (ctrace cs es) a i -> a = 2 * i.
Proof.
  intros L (u & E & Eu).
  assert (E2 : nth_error (ctrace cs es) (2 * i) = Some (EAccept (cw i))).
  { unfold ctrace. rewrite nth_error_app1 by (rewrite cwrites_length; lia). apply cwrites_nth, L. }
  assert (Nd : NoDup (map u_id (accepted (ctrace cs es)))).
  { rewrite ctrace_accepted, map_map. cbn. rewrite map_id. apply seq_NoDup. }
  exact (acc_pos_unique _ a (2 * i) u (cw i) Nd E E2 Eu).
Qed.

Lemma ctrace_commit_pos cs es c d : nth_error (ctrace cs es) c = Some (ECommit d) -> 2 * length cs <= c.
Proof.
  intros E. destruct (Nat.ltb_spec c (2 * length cs)) as [L|L]; [|lia]. exfalso.
  unfold ctrace in E. rewrite nth_error_app1 in E by (rewrite cwrites_length; lia).
  exact (cwrites_no_commit _ d (nth_error_In _ _ E)).
Qed.

Lemma ctrace_authorized cs es c i : 2 * length cs <= c -> i < length cs -> authorized (firstn c (ctrace cs es)) i.
Proof.
  intros Lc Li. exists (cw i). split; [|reflexivity]. unfold ctrace.
  rewrite firstn_app, firstn_all2 by (rewrite cwrites_length; lia).
  apply in_or_app. left. apply cwrites_forward, Li.
Qed.

(** ** From per-commitment provenance to [ProvFree] *)
Theorem csingle_provfree cs es :
  length es <= length cs -> (forall j, j < length es -> csingle cs es j) -> ProvFree P_h1 (ctrace cs es).
Proof.
  intros Le Cs.
  assert (Src : forall j d i k, nth_error (commits (ctrace cs es)) j = Some d -> In (i, k) (d_src d) ->
                  j < length es /\ i = j /\ k = KMsg).
  { intros j d i k E Hi. destruct (ctrace_provenance cs es j d E) as (Lj & Ed). rewrite Ed in Hi.
    apply csrc_list_spec, (Cs j Lj) in Hi. destruct Hi as (-> & ->). auto. }
  repeat split.
  - intros j d E. left. destruct (ctrace_provenance cs es j d E) as (Lj & Ed).
    assert (H : In (j, KMsg) (d_src d)) by (rewrite Ed; apply csrc_list_spec, (Cs j Lj); auto).
    destruct (d_src d); [destruct H|discriminate].
  - intros j d i k E Hi. exact (proj2 (proj2 (Src j d i k E Hi))).
  - intros _ j d E. destruct (ctrace_provenance cs es j d E) as (Lj & Ed). rewrite Ed.
    apply nodup_all_eq_le1; [apply csrc_list_nodup|]. intros [i k] [i' k'] Hx Hy.
    rewrite <- Ed in Hx, Hy. destruct (Src j d i k E Hx) as (_ & -> & ->). destruct (Src j d i' k' E Hy) as (_ & -> & ->).
    reflexivity.
  - intros _ j j' d d' i k k' E E' Hi Hi'.
    destruct (Src j d i k E Hi) as (_ & E1 & _). destruct (Src j' d' i k' E' Hi') as (_ & E2 & _). congruence.
  - intros j d i k E Hi. destruct (Src j d i k E Hi) as (Lj & -> & _). exists (cw j). split; [|reflexivity].
    rewrite ctrace_accepted. apply in_map, in_seq. lia.
  - intros _ j j' d d' i i' k k' a a' L E E' Hi Hi' A A'.
    destruct (Src j d i k E Hi) as (Lj & E1 & _). destruct (Src j' d' i' k' E' Hi') as (Lj' & E2 & _). subst i i'.
    rewrite (ctrace_acc_pos cs es a j ltac:(lia) A), (ctrace_acc_pos cs es a' j' ltac:(lia) A'). lia.
  - intros c d i E Hi. pose proof (ctrace_commit_pos cs es c d E) as Lc.
    assert (E0 : In d (commits (ctrace cs es))).
    { unfold commits. apply in_flat_map. exists (ECommit d). split; [exact (nth_error_In _ _ E)|left; reflexivity]. }
    apply In_nth_error in E0. destruct E0 as (j & Ej).
    destruct (Src j d i KMsg Ej Hi) as (Lj & -> & _). apply ctrace_authorized; lia.
Qed.

Lemma provfree_cpure cs es : Purity (ctrace cs es) -> CPure cs es.
Proof.
  intros Pu j i k Lj H.
  assert (E : nth_error (commits (ctrace cs es)) j = Some (cd cs es j)).
  { unfold ctrace, commits. rewrite flat_map_app.
    assert (W : forall l, flat_map (@com_of nat unit unit nat unit) (flat_map (fun i => [EAccept (cw i); EForward (cw i)]) l) = []).
    { induction l; cbn; auto. }
    unfold cwrites. rewrite W. cbn.
    assert (C : forall l, flat_map (@com_of nat unit unit nat unit) (map (fun j => ECommit (cd cs es j)) l) = map (cd cs es) l).
    { induction l; cbn; [reflexivity|]. rewrite IHl. reflexivity. }
    rewrite C, nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (length es)); [reflexivity|lia]. }
  apply (Pu j (cd cs es j) i k E). cbn. apply csrc_list_spec, H.
Qed.

(** ** Purity on the carrier is [AlmostBoundary] *)
Lemma incr_le cs i j : Incr cs -> i <= j -> j < length cs -> nth i cs 0 <= nth j cs 0.
Proof.
  intros H L Lj. destruct (Nat.eq_dec i j) as [->|N]; [lia|].
  pose proof (incr_mono cs H i j ltac:(lia) Lj). pose proof (H j Lj). lia.
Qed.

Lemma idx_bound cs j x : Incr cs -> 0 < length cs -> x <= nth (pred (length cs)) cs 0 -> nth j cs 0 < x ->
  j < length cs -> S j < length cs.
Proof.
  intros H P Lx Lt Lj. destruct (Nat.ltb_spec (S j) (length cs)) as [l|l]; [exact l|].
  replace (pred (length cs)) with j in Lx by lia. lia.
Qed.

Section Pure.
  Variables cs es : list nat.
  Hypotheses (Hc : Incr cs) (He : Incr es) (Hw : Within cs es) (Hp : CPure cs es).

  Lemma pure_end_le j : j < length es -> j < length cs -> prev es j = prev cs j -> nth j es 0 <= nth j cs 0.
  Proof.
    intros Le Lc Ep. destruct (Nat.le_gt_cases (nth j es 0) (nth j cs 0)) as [l|g]; [exact l|exfalso].
    destruct (Hw j Le) as (P0 & Lw).
    pose proof (idx_bound cs j _ Hc P0 Lw g Lc) as L1.
    pose proof (Hc j Lc) as Pj. pose proof (Hc (S j) L1) as Pj1. cbn in Pj1.
    assert (Cs : csrc cs es j (S j) KData).
    { unfold csrc, overlap. cbn [prev]. split; [exact L1|]. split; [lia|].
      rewrite Ep. destruct (Nat.eqb_spec (prev cs j) (nth j cs 0)); [lia|reflexivity]. }
    discriminate (Hp j (S j) KData Le Cs).
  Qed.

  Lemma pure_end_ge j : S j < length es -> j < length cs -> prev es j = prev cs j -> nth j cs 0 <= nth j es 0.
  Proof.
    intros Le Lc Ep. destruct (Nat.le_gt_cases (nth j cs 0) (nth j es 0)) as [l|g]; [exact l|exfalso].
    pose proof (He j ltac:(lia)) as Pj. pose proof (He (S j) Le) as Pj1. cbn [prev] in Pj1.
    assert (Cs : csrc cs es (S j) j KData).
    { unfold csrc, overlap. cbn [prev]. split; [exact Lc|]. split; [lia|].
      destruct (Nat.eqb_spec (nth j es 0) (prev cs j)); [lia|reflexivity]. }
    discriminate (Hp (S j) j KData Le Cs).
  Qed.

  Lemma pure_aligned j : j < length es -> j < length cs /\ prev es j = prev cs j.
  Proof.
    induction j as [|j IH]; intros Le.
    - split; [exact (proj1 (Hw 0 Le))|reflexivity].
    - destruct (IH ltac:(lia)) as (Lc & Ep).
      assert (Eq : nth j es 0 = nth j cs 0).
      { pose proof (pure_end_le j ltac:(lia) Lc Ep). pose proof (pure_end_ge j Le Lc Ep). lia. }
      split; [|cbn; exact Eq].
      destruct (Hw (S j) Le) as (P0 & Lw). pose proof (He (S j) Le) as Pj1. cbn [prev] in Pj1.
      apply (idx_bound cs j (nth (S j) es 0) Hc P0 Lw); [lia|exact Lc].
  Qed.

  Theorem pure_almost : AlmostBoundary cs es.
  Proof.
    split; [|split].
    - intros j Le. destruct (pure_aligned j ltac:(lia)) as (Lc & Ep).
      pose proof (pure_end_le j ltac:(lia) Lc Ep). pose proof (pure_end_ge j Le Lc Ep). lia.
    - destruct (length es) as [|n] eqn:L; [lia|]. destruct (pure_aligned n ltac:(lia)) as (Lc & _). lia.
    - intros j Le. destruct (pure_aligned j ltac:(lia)) as (Lc & Ep). exact (pure_end_le j ltac:(lia) Lc Ep).
  Qed.
End Pure.

Theorem almost_csingle cs es : Incr cs -> Incr es -> AlmostBoundary cs es -> forall j, j < length es -> csingle cs es j.
Proof.
  intros Hc He (A1 & A2 & A3) j Lj.
  assert (Ep : prev es j = prev cs j) by (destruct j as [|j]; [reflexivity|cbn; apply A1; lia]).
  assert (Le : nth j es 0 <= nth j cs 0).
  { destruct (Nat.ltb_spec (S j) (length es)); [rewrite (A1 j); lia|apply A3; lia]. }
  pose proof (He j Lj) as Pe. pose proof (Hc j ltac:(lia)) as Pc.
  intros i k. unfold csrc, overlap. rewrite Ep. split.
  - intros (Li & (O1 & O2) & ->).
    assert (i = j).
    { destruct (Nat.lt_trichotomy i j) as [l|[e|l]]; [|exact e|].
      - pose proof (incr_mono cs Hc i j l ltac:(lia)). lia.
      - pose proof (incr_mono cs Hc j i l Li). lia. }
    subst. rewrite Nat.eqb_refl. auto.
  - intros (-> & ->). rewrite Nat.eqb_refl. repeat split; lia.
Qed.

(** ** The characterization *)
Theorem h1_provfree_iff cs es :
  Incr cs -> Incr es -> Within cs es -> (ProvFree P_h1 (ctrace cs es) <-> AlmostBoundary cs es).
Proof.
  intros Hc He Hw. split.
  - intros (_ & Pu & _). exact (pure_almost cs es Hc He Hw (provfree_cpure cs es Pu)).
  - intros A. apply csingle_provfree; [exact (proj1 (proj2 A))|exact (almost_csingle cs es Hc He A)].
Qed.

(** On the carrier, structure is the only way to fail. *)
Theorem h1_struct_iff cs es :
  Incr cs -> Incr es -> Within cs es -> (StructIntegrity (ctrace cs es) <-> ProvFree P_h1 (ctrace cs es)).
Proof.
  intros Hc He Hw. split.
  - intros Pu. apply (h1_provfree_iff cs es Hc He Hw). exact (pure_almost cs es Hc He Hw (provfree_cpure cs es Pu)).
  - intros (_ & Pu & _). exact Pu.
Qed.

(** ** Desynchronization and the full definition *)
Theorem h1_no_desync_provfree cs es : Incr cs -> ~ Desync cs es -> ProvFree P_h1 (ctrace cs es).
Proof.
  intros Hc N. pose proof (proj1 (not_desync_iff_boundary cs es) N) as B.
  apply csingle_provfree; [exact (prefix_by_length _ _ _ B)|exact (no_desync_provenance cs es Hc N)].
Qed.

Lemma bounded_dec (Pr : nat -> Prop) n :
  (forall j, Pr j \/ ~ Pr j) -> (exists j, j < n /\ Pr j) \/ ~ (exists j, j < n /\ Pr j).
Proof.
  intros D. induction n as [|n IH].
  - right. intros (j & L & _). lia.
  - destruct IH as [(j & L & H)|N]; [left; exists j; split; [lia|exact H]|].
    destruct (D n) as [H|H]; [left; exists n; auto|].
    right. intros (j & L & Hj). destruct (Nat.eq_dec j n) as [->|ne]; [exact (H Hj)|apply N; exists j; split; [lia|exact Hj]].
Qed.

Lemma desync_dec cs es : Desync cs es \/ ~ Desync cs es.
Proof.
  apply (bounded_dec (fun j => nth_error es j <> nth_error cs j) (length es)).
  intros j. assert (D : forall x y : option nat, {x = y} + {x <> y}) by (decide equality; apply Nat.eq_dec).
  destruct (D (nth_error es j) (nth_error cs j)); [right; intros N; exact (N e)|left; exact n].
Qed.

(** A smuggling-free violation on the carrier implies desynchronization. *)
Theorem h1_smuggle_desync cs es : Incr cs -> ~ ProvFree P_h1 (ctrace cs es) -> Desync cs es.
Proof.
  intros Hc N. destruct (desync_dec cs es) as [D|D]; [exact D|]. exfalso. exact (N (h1_no_desync_provfree cs es Hc D)).
Qed.

(** A desynchronized execution that satisfies [ProvFree]. *)
Theorem h1_desync_provfree : Incr [10] /\ Incr [5] /\ Within [10] [5] /\ Desync [10] [5] /\ ProvFree P_h1 (ctrace [10] [5]).
Proof.
  destruct desync_without_smuggling as (Hc & D & S0).
  split; [exact Hc|]. split; [intros j L; destruct j; [cbn; lia|cbn in L; lia]|].
  split; [intros j L; destruct j; [cbn; lia|cbn in L; lia]|]. split; [exact D|].
  apply csingle_provfree; [cbn; lia|]. intros j L. destruct j; [exact S0|cbn in L; lia].
Qed.

(** Desynchronization without a violation is exactly an early end of the
    last commitment. *)
Theorem almost_desync_last cs es :
  AlmostBoundary cs es -> Desync cs es -> exists j, S j = length es /\ nth j es 0 < nth j cs 0.
Proof.
  intros (A1 & A2 & A3) (j & Lj & N). exists j.
  assert (S j = length es).
  { destruct (Nat.ltb_spec (S j) (length es)) as [l|l]; [|lia]. exfalso. apply N.
    rewrite !(nth_error_nth' _ 0) by lia. f_equal. apply A1, l. }
  split; [exact H|]. pose proof (A3 j H). destruct (Nat.eq_dec (nth j es 0) (nth j cs 0)) as [e|ne]; [|lia].
  exfalso. apply N. rewrite !(nth_error_nth' _ 0) by lia. f_equal. exact e.
Qed.
