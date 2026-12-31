(** SK-I-B. Only this bridge imports SD. All registration data are computed
    from the completed handlers and FIFO callbacks of SKTransaction. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn
  HFExpectConnEx HFMultiEx HFDuplexEx HFXRun HFXInst HFXOctets QARead QAKeep
  QABound TRBook TRSettled TRHop TRCommon TRGate TRDesync TRPledge TRShape
  TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRLinkOld TRNumber TRMade1
  HSDSd21 TRNine TRNineEx SKTransaction.
Import ListNotations.

Theorem complete_history n : history n = line1 /\ exists b, XRun cl2 px (history n) b.
Proof. split; [reflexivity|exact line1_run]. Qed.

Definition width := length ok3.
Definition source n p :=
  Some (if p <? width then fst (owners (output n)) else snd (owners (output n))).
Definition take (u : nat * nat) := RTake (fst u) (snd u).
Definition trace n := lift (source n) (history n) ++ map take (uses n).
Definition safe n := ~ Desync_on (pledge1 (std px) cl2 px (trace n)).

Lemma two_orders n : owners (output n) = (0,1) \/ owners (output n) = (1,0).
Proof.
  unfold output, ready, pair.
  destruct (rotation n (dispatch_task [] HFXPairEx.qa)
    (dispatch_task [dispatch_task [] HFXPairEx.qa] HFXPairEx.qb)) as [E|E]; rewrite E; auto.
Qed.

Lemma ready_at_write n : Ready (source n) line1.
Proof.
  intros l v r p j E _ J. unfold source in J.
  assert (B : j < 2).
  { destruct (two_orders n) as [T|T]; rewrite T in J;
    destruct (p <? width); injection J as <-; simpl; lia. }
  unfold line1 in E.
  do 15 (destruct l as [|e l]; [cbn in E; first [discriminate E |
    unfold Begun1; vm_compute; lia]|cbn in E; injection E as <- E]).
  destruct l; discriminate E.
Qed.

Lemma uses_spec n p i : In (p,i) (uses n) <->
  (p < width /\ i = 0) \/ (width <= p < width + width /\ i = 1).
Proof.
  change (uses n) with (map (fun k => (k,0)) (seq 0 width) ++
                    map (fun k => (k,1)) (seq width width)).
  rewrite in_app_iff, !in_map_iff. split.
  - intros [(k & E & I)|(k & E & I)]; injection E as -> ->; apply in_seq in I; lia.
  - intros [(B & ->)|(B & ->)]; [left|right]; exists p; split; [reflexivity|apply in_seq; lia|reflexivity|apply in_seq; lia].
Qed.

Lemma add_uses t b us :
  RRun (std px) cl2 px t b -> TRMade1.conn t = line1 ->
  (forall p i, In (p,i) us -> Filed_as line1 p i /\ Begun1 i line1) ->
  RRun (std px) cl2 px (t ++ map take us) b /\ TRMade1.conn (t ++ map take us) = line1.
Proof.
  revert t. induction us as [|[p i] us IH]; intros t R C A.
  - cbn [map]; now rewrite app_nil_r.
  - destruct (A p i (or_introl eq_refl)) as [F B].
    change (map take ((p,i)::us)) with ([RTake p i] ++ map take us).
    rewrite app_assoc. apply IH.
    + apply RR_take; [exact R|rewrite C; now exists i|now rewrite C].
    + rewrite conn_app, C. reflexivity.
    + intros x y I. apply A. now right.
Qed.

Theorem registered n : TRMade1.conn (trace n) = history n /\
  exists b, RRun (std px) cl2 px (trace n) b.
Proof.
  destruct line1_run as [b X]. apply run_std in X.
  destruct (lift_run _ _ _ _ _ _ X (ready_at_write n)) as [R C].
  assert (A : forall p i, In (p,i) (uses n) -> Filed_as line1 p i /\ Begun1 i line1).
  { intros p i I. apply uses_spec in I. destruct I as [(B & ->)|(B & ->)].
    - split; [exists 0, width, true, false; split; [vm_compute; now left|lia]|vm_compute; lia].
    - split; [exists width, (width+width), true, false; split; [vm_compute; now right; left|lia]|vm_compute; lia]. }
  destruct (add_uses _ _ _ R C A) as [D E]. split; [exact E|now exists b].
Qed.

Lemma used_exact n p i : Takes (trace n) p i <-> In (p,i) (uses n).
Proof.
  unfold Takes, trace. rewrite in_app_iff, in_map_iff.
  split.
  - intros [F|([a b] & E & I)].
    + exact (False_rect _ (lift_takes _ _ _ _ F)).
    + injection E as -> ->. exact I.
  - intro I. right. now exists (p,i).
Qed.

Lemma take_silent us : labels (map take us) = [] /\ makes (map take us) = [].
Proof. induction us as [|[a b] us IH]; [split; reflexivity|exact IH]. Qed.

Lemma material n p : p < width + width ->
  Octet (trace n) p p /\ nth_error (makes (trace n)) p = Some (source n p).
Proof.
  intros L. unfold Octet, trace, lift. rewrite labels_app, makes_app.
  destruct (lifts_labels (source n) (history n) 0) as [A B].
  destruct (take_silent (uses n)) as [C D].
  rewrite A, B, C, D, !app_nil_r, nth_error_map, nth_error_seq.
  change (wrote_ (history n)) with (width + width).
  apply Nat.ltb_lt in L. rewrite L. split; reflexivity.
Qed.

Lemma misplaced n : Astray (trace n) <-> owners (output n) <> (0,1).
Proof.
  split.
  - intros (p & i & k & T & O & F) E. apply used_exact, uses_spec in T.
    destruct (material n p ltac:(lia)) as [J M].
    unfold Octet in *. rewrite J in O. injection O as <-.
    apply F. unfold Right. rewrite M. unfold source. rewrite E.
    destruct (p <? width) eqn:B; [apply Nat.ltb_lt in B|apply Nat.ltb_ge in B];
      simpl; f_equal; f_equal; lia.
  - intro N. destruct (two_orders n) as [E|E]; [contradiction|].
    assert (L : 0 < width) by (vm_compute; lia).
    destruct (material n 0 ltac:(lia)) as [O M].
    exists 0,0,0. split; [apply used_exact, uses_spec; auto|].
    split; [exact O|]. unfold Right. rewrite M. unfold source. rewrite E. discriminate.
Qed.

Lemma rest_clean : ~ Rest_on (std px) cl2 px Http1 line1.
Proof.
  destruct line1_run as [b X]. apply run_std in X.
  pose proof (sa_core _ _ _ sample1) as H.
  pose proof (settled_core _ _ _ (solid_std px) _ _ X eq_refl H) as C.
  intro D. apply (proj1 (pledged_core _ _ _ (solid_std px) _ _ X) C).
  apply (proj2 (one_split _ _ _ _)). now left.
Qed.

Theorem transaction_sd n : safe n <-> integrity n.
Proof.
  destruct (registered n) as [E [b R]].
  pose proof (new_split _ _ _ (solid_std px) Http1 (trace n) (ex_intro _ b R) I) as S.
  cbn [g_side g_conn engine_of engine1] in S.
  rewrite E, (proj1 (complete_history n)), (stray_astray _ _ _ _ R), misplaced in S.
  unfold safe. rewrite exact_on_pair. pose proof rest_clean.
  destruct (two_orders n); intuition congruence.
Qed.

Theorem opposite_verdicts :
  TRMade1.conn (trace 0) = TRMade1.conn (trace 1) /\
  (forall p i, Takes (trace 0) p i <-> Takes (trace 1) p i) /\
  safe 0 /\ ~ safe 1.
Proof.
  rewrite !transaction_sd. destruct transaction_witness as [H [U [_ Q]]].
  split; [now rewrite (proj1 (registered 0)), (proj1 (registered 1))|].
  split; [intros p i; now rewrite !used_exact, U|exact Q].
Qed.

(** Ordered output is literally the same pair of completed results as in
    schedule zero, so its full registration can be reused without labels. *)
Theorem ordered_safe n :
  ordered (output n) = output 0 /\
  TRMade1.conn (trace 0) = drain (ordered (output n)) /\
  (forall p i, Takes (trace 0) p i <-> In (p,i) (uses n)) /\ safe 0.
Proof.
  rewrite (proj1 (ordered_recovery n)), (proj1 (registered 0)).
  split; [reflexivity|]. split; [reflexivity|]. split.
  - intros p i. rewrite used_exact, (proj1 (proj2 (same_observations n))). reflexivity.
  - exact (proj1 (proj2 (proj2 opposite_verdicts))).
Qed.

Theorem sd_domain_boundary :
  HSSeen.Settles send_order same_view safe /\
  ~ HSSeen.Settles all_schedules same_view safe.
Proof.
  split.
  - intros i j I J E. rewrite !transaction_sd. exact (ordered_settles i j I J E).
  - intro H. apply (proj2 value_vs_target).
    intros i j Ri Rj E. rewrite <- !transaction_sd. exact (H i j Ri Rj E).
Qed.
