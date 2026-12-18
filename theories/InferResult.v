(** * Inference with an explicit conflict result (AB01–AB04).

    [H1Infer.infer] returns a three-valued summary for any oracle, and
    [H1Infer.infer_exact] speaks only about oracles of the form [facc t]:
    an oracle outside the hypothesis space gets a summary too, and nothing
    says that the summary is wrong.  Here the procedure returns
    [IConflict] or [IConsistent summary], and every theorem is stated for
    an arbitrary oracle:

    - [infer_conflict_iff]: [IConflict] exactly when no profile is
      compatible with the oracle's answers on the 24 probes;
    - [infer_consistent_exact]: on [IConsistent s], [s] describes the
      candidate set exactly;
    - [infer_consistent_nonempty]: on [IConsistent s], [decode s] is a
      candidate;
    - [infer_total]: every oracle gets one of the two results, with a
      summary of length 24;
    - [judge_point_correct]: the four-valued verdict
      (Confirmed / Refuted / Undetermined / Conflict, [Candidates.Judged])
      on each decision point, for an arbitrary oracle.

    Regression ([AB03]): the nginx and HAProxy function models now get
    [IConflict] from the procedure itself ([ngx_infer_conflict],
    [hap_infer_conflict]); every profile gets [IConsistent]
    ([infer_r_profile]).  [combos_consistent] is the exhaustive count over
    the four probes that carry cross-point constraints: 9 of the 16
    answer combinations are produced by some profile, the other 7 are
    conflicts. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec ReqFwd Candidates ObsEquiv H1Infer InferenceValidation.
From FvHttp Require NgxReq.
Import ListNotations.

Inductive InferenceResult := IConflict | IConsistent (summary : list (option bool)).

(** The only cross-point constraints among the 24 answers. *)
Definition obs_consistent (o : bytes -> bool) : bool :=
  implb (o (probe_at 4)) (o (probe_at 12)) && implb (o (probe_at 23)) (o (probe_at 11)).

Definition infer_r (o : bytes -> bool) : InferenceResult :=
  if obs_consistent o then IConsistent (infer o) else IConflict.

(** A summary read as a profile, open points set to [false]. *)
Definition decode (s : list (option bool)) : Profile :=
  prof_of (fun k => match nth k s None with Some b => b | None => false end).

(** ** The candidate set of an arbitrary oracle *)

Lemma cand_box o q :
  Cand semA Hall (E_box o) q <-> forall k, k < 24 -> pform k q = o (probe_at k).
Proof.
  unfold Cand, Hall, Compatible, E_box, semA, semf. rewrite Forall_map, Forall_forall. cbn [fst snd].
  split.
  - intros [_ H] k Hk. rewrite <- probe_formula by exact Hk. apply H, in_probes. eauto.
  - intros H. split; [exact I|]. intros x Hx. apply in_probes in Hx as (k & Hk & ->).
    rewrite probe_formula by exact Hk. apply H, Hk.
Qed.

Lemma cand_box_fields o q :
  Cand semA Hall (E_box o) q <->
  (forall k, k < 24 -> k <> 12 -> k <> 23 -> fld k q = o (probe_at k)) /\
  fld 4 q || fld 12 q = o (probe_at 12) /\ fld 11 q && fld 23 q = o (probe_at 23).
Proof.
  rewrite cand_box. split.
  - intros H. split; [|split].
    + intros k Hk N1 N2. rewrite <- (pform_other k) by assumption. apply H, Hk.
    + apply (H 12). lia.
    + apply (H 23). lia.
  - intros (Hf & H12 & H23) k Hk.
    destruct (Nat.eq_dec k 12) as [->|N1]; [exact H12|].
    destruct (Nat.eq_dec k 23) as [->|N2]; [exact H23|].
    rewrite pform_other by assumption. apply Hf; assumption.
Qed.

Lemma obs_consistent_true o :
  obs_consistent o = true ->
  (o (probe_at 4) = true -> o (probe_at 12) = true) /\
  (o (probe_at 23) = true -> o (probe_at 11) = true).
Proof.
  unfold obs_consistent. intros H. apply andb_prop in H as [H1 H2].
  split; apply implb_le; assumption.
Qed.

(** ** AB02: the result is exact for every oracle *)

Theorem infer_consistent_exact o s :
  infer_r o = IConsistent s ->
  forall q, Cand semA Hall (E_box o) q <->
            forall k b, k < 24 -> nth k s None = Some b -> fld k q = b.
Proof.
  unfold infer_r. destruct (obs_consistent o) eqn:Ec; [|discriminate]. intros [= <-] q.
  destruct (obs_consistent_true o Ec) as [C1 C2].
  rewrite cand_box_fields. split.
  - intros (Hf & H12 & H23) k b Hk. rewrite infer_nth by exact Hk.
    destruct (Nat.eq_dec k 12) as [->|N1]; [|destruct (Nat.eq_dec k 23) as [->|N2]].
    + cbn [Nat.eqb]. destruct (o (probe_at 4)) eqn:E4; [discriminate|]. intros [= <-].
      rewrite (Hf 4 ltac:(lia) ltac:(lia) ltac:(lia)), E4 in H12. exact H12.
    + cbn [Nat.eqb]. destruct (o (probe_at 11)) eqn:E11; [|discriminate]. intros [= <-].
      rewrite (Hf 11 ltac:(lia) ltac:(lia) ltac:(lia)), E11 in H23. exact H23.
    + rewrite (proj2 (Nat.eqb_neq k 12) N1), (proj2 (Nat.eqb_neq k 23) N2). intros [= <-].
      apply Hf; assumption.
  - intros H. assert (Hf : forall k, k < 24 -> k <> 12 -> k <> 23 -> fld k q = o (probe_at k)).
    { intros k Hk N1 N2. apply H; [exact Hk|]. rewrite infer_nth by exact Hk.
      rewrite (proj2 (Nat.eqb_neq k 12) N1), (proj2 (Nat.eqb_neq k 23) N2). reflexivity. }
    split; [exact Hf|split].
    + rewrite (Hf 4 ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (o (probe_at 4)) eqn:E4; cbn [orb]; [symmetry; apply C1; first [exact E4|reflexivity]|].
      apply H; [lia|]. rewrite infer_nth by lia. cbn [Nat.eqb]. rewrite E4. reflexivity.
    + rewrite (Hf 11 ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (o (probe_at 11)) eqn:E11; cbn [andb].
      * apply H; [lia|]. rewrite infer_nth by lia. cbn [Nat.eqb]. rewrite E11. reflexivity.
      * destruct (o (probe_at 23)) eqn:E23; [|reflexivity].
        discriminate (C2 eq_refl).
Qed.

Theorem infer_consistent_nonempty o s :
  infer_r o = IConsistent s -> Cand semA Hall (E_box o) (decode s).
Proof.
  intros E. apply (infer_consistent_exact o s E). intros k b Hk Hs.
  unfold decode. rewrite fld_prof_of by exact Hk. rewrite Hs. reflexivity.
Qed.

Theorem infer_conflict_iff o : infer_r o = IConflict <-> forall q, ~ Cand semA Hall (E_box o) q.
Proof.
  split.
  - unfold infer_r. destruct (obs_consistent o) eqn:Ec; [discriminate|]. intros _ q Hq.
    apply cand_box_fields in Hq as (Hf & H12 & H23).
    unfold obs_consistent in Ec. apply andb_false_iff in Ec as [Ec|Ec].
    + destruct (o (probe_at 4)) eqn:E4, (o (probe_at 12)) eqn:E12; try discriminate.
      rewrite (Hf 4 ltac:(lia) ltac:(lia) ltac:(lia)), E4 in H12. discriminate.
    + destruct (o (probe_at 23)) eqn:E23, (o (probe_at 11)) eqn:E11; try discriminate.
      rewrite (Hf 11 ltac:(lia) ltac:(lia) ltac:(lia)), E11 in H23. discriminate.
  - intros He. destruct (infer_r o) as [|s] eqn:E; [reflexivity|].
    exfalso. exact (He _ (infer_consistent_nonempty o s E)).
Qed.

Theorem infer_total o :
  infer_r o = IConflict \/ exists s, infer_r o = IConsistent s /\ length s = 24.
Proof.
  unfold infer_r. destruct (obs_consistent o); [right|left; reflexivity].
  exists (infer o). split; [reflexivity|]. unfold infer. rewrite length_map, length_seq. reflexivity.
Qed.

(** Every profile is answered [IConsistent], with the old summary. *)
Theorem infer_r_profile t : infer_r (facc t) = IConsistent (infer (facc t)).
Proof.
  unfold infer_r, obs_consistent. rewrite !probe_formula by lia. unfold pform. cbn [Nat.eqb].
  destruct (fld 4 t), (fld 11 t), (fld 12 t), (fld 23 t); reflexivity.
Qed.

(** ** AB04: four-valued verdicts on each decision point *)

Definition judge_point (o : bytes -> bool) (k : nat) : verdict4 :=
  match infer_r o with
  | IConflict => Conflict
  | IConsistent s =>
      match nth k s None with
      | Some true => Confirmed
      | Some false => Refuted
      | None => Undetermined
      end
  end.

Theorem judge_point_correct o k :
  k < 24 -> Judged semA Hall (E_box o) (fun q => fld k q = true) (judge_point o k).
Proof.
  intros Hk. unfold judge_point. destruct (infer_r o) as [|s] eqn:E.
  - cbn. apply infer_conflict_iff, E.
  - pose proof (infer_consistent_exact o s E) as Hx. pose proof (infer_consistent_nonempty o s E) as Hn.
    destruct (nth k s None) as [[|]|] eqn:Ek; cbn.
    + split; [exists (decode s); exact Hn|]. intros q Hq. apply (proj1 (Hx q) Hq k true Hk Ek).
    + split; [exists (decode s); exact Hn|]. intros q Hq Hb.
      rewrite (proj1 (Hx q) Hq k false Hk Ek) in Hb. discriminate.
    + exists (flip k (decode s)), (decode s). split; [|split; [exact Hn|split]].
      * apply Hx. intros k' b Hk' Ek'. rewrite fld_flip by exact Hk'.
        destruct (Nat.eqb_spec k' k) as [->|N]; [congruence|].
        unfold decode. rewrite fld_prof_of by exact Hk'. rewrite Ek'. reflexivity.
      * rewrite fld_flip by exact Hk. rewrite Nat.eqb_refl.
        unfold decode. rewrite fld_prof_of by exact Hk. rewrite Ek. reflexivity.
      * unfold decode. rewrite fld_prof_of by exact Hk. rewrite Ek. discriminate.
Qed.

(** ** AB03: regression on the models outside the space *)

Theorem ngx_infer_conflict : infer_r (oacc (be_ngx NgxReq.lim0)) = IConflict.
Proof. vm_compute. reflexivity. Qed.

Theorem hap_infer_conflict : infer_r (oacc be_hap) = IConflict.
Proof. vm_compute. reflexivity. Qed.

Theorem catalogue_consistent :
  forallb (fun t => match infer_r (facc t) with IConsistent _ => true | IConflict => false end)
          catalogue = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The 16 answer combinations of the constrained probes *)

(** Answers on probes 4, 12, 11, 23 that some profile gives. *)
Definition combo_ok (a b c d : bool) : bool := implb a b && implb d c.

Theorem combo_realizable a b c d :
  (exists q, facc q (probe_at 4) = a /\ facc q (probe_at 12) = b /\
             facc q (probe_at 11) = c /\ facc q (probe_at 23) = d) <->
  combo_ok a b c d = true.
Proof.
  split.
  - intros (q & Ha & Hb & Hc & Hd). rewrite !probe_formula in * by lia.
    unfold pform in *. cbn [Nat.eqb] in *. subst. unfold combo_ok.
    destruct (fld 4 q), (fld 12 q), (fld 11 q), (fld 23 q); reflexivity.
  - unfold combo_ok. intros H. apply andb_prop in H as [H1 H2].
    exists (prof_of (fun k => if k =? 4 then a else if k =? 12 then b
                              else if k =? 11 then c else if k =? 23 then d else false)).
    rewrite !probe_formula by lia. unfold pform. cbn [Nat.eqb].
    rewrite !fld_prof_of by lia. cbn [Nat.eqb].
    destruct a, b, c, d; cbn in *; try discriminate; repeat split.
Qed.

Definition all_combos : list (bool * bool * bool * bool) :=
  flat_map (fun a => flat_map (fun b => flat_map (fun c => map (fun d => (a, b, c, d))
    [true; false]) [true; false]) [true; false]) [true; false].

Theorem combos_consistent :
  length all_combos = 16 /\
  length (filter (fun '(a, b, c, d) => combo_ok a b c d) all_combos) = 9.
Proof. split; reflexivity. Qed.
