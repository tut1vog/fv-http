(** * DA28-DA29 (file DAH1Min): recoverable fields and relative minimality on HTTP/1.1

    DA19 showed, on the general carrier, that start points, footprints
    and receive multiplicity cannot be deleted.  On the restricted domain
    of well-formed HTTP/1.1 hops this changes.

    DA28 recoverability.
    - [AnchorMinW], [AnchorMinR]: every start point is the least unit of
      its footprint.  [h1_anchor_min]: H1 carriers satisfy both.  Then a
      start point is recoverable from its footprint
      ([anchor_from_foot_w], [anchor_from_foot_r]), and footprints alone
      decide safety ([feet_suffice], [h1_feet_suffice]).  The DA19
      witness [feet_only_insufficient] uses a receive whose start point
      is not the least unit of its footprint, so it is outside this
      domain.
    - Receive multiplicity: on H1 [Exclusive] always holds
      ([SDConsolidate.h1_exclusive]), so it carries no information there.
    - Send footprints: with [InRange], the send start points determine
      the verdict ([h1_sendanchor_suffice]): each send ends where the
      next starts, and the last end only bounds messages that [InRange]
      already bounds.  Without [InRange] this fails
      ([sendanchor_needs_inrange]).

    DA29 relative minimality, among selections of the four fields send
    start / send footprint / receive start / receive footprint (ids,
    order and multiplicity being redundant on H1):
    - sufficient: {send footprint, receive footprint} ([h1_feet_suffice])
      and, under [InRange], {send start, receive footprint}
      ([h1_sendanchor_suffice] for one receive side;
      [h1_sendanchor_recvfeet_suffice] for two independent configurations
      whose receive footprints are only extensionally equal, through
      [h1_recv_feet_determine]: on H1 receive footprints determine the
      message start and end);
    - the receive footprint is necessary: same sends and same receive
      start points, different verdict ([h1_recv_foot_needed]);
    - some send field is necessary: same receives, different verdict
      ([h1_sends_needed]).
    So on H1 there are two minimal sufficient selections, and neither
    contains the receive start point; on the general carrier the only
    sufficient selection among these is all four (DA19).  This is
    minimality relative to field selections; it says nothing about
    coarser, non-field representations (the verdict bit itself is the
    coarsest sufficient statistic). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDCorrespondence SDSyntax SDGenericH1 SDControls SDConsolidate
  DADefs DALogic DAAbs DAMinimal DAH1.
From Stdlib Require Import List.
Import ListNotations.

Definition AnchorMinW (S : list (wmsg nat)) : Prop :=
  forall s, In s S -> w_foot _ s (w_anchor _ s) /\ forall u, w_foot _ s u -> w_anchor _ s <= u.
Definition AnchorMinR (R : list (rmsg nat)) : Prop :=
  forall r, In r R -> r_foot _ r (r_anchor _ r) /\ forall u, r_foot _ r u -> r_anchor _ r <= u.

Lemma f2_and {A} (P Q : A -> A -> Prop) l l' : Forall2 P l l' -> Forall2 Q l l' -> Forall2 (fun x y => P x y /\ Q x y) l l'.
Proof. intros F. induction F as [|x y l l' p F IH]; intros G; inversion G; subst; constructor; auto. Qed.

Lemma f2_in_r {A} (P : A -> A -> Prop) l l' y : Forall2 P l l' -> In y l' -> exists x, In x l /\ P x y.
Proof.
  intros F. induction F as [|a b l l' p F IH]; [intros []|]. intros [<-|I]; [exists a; split; [left|]; auto|].
  destruct (IH I) as (x & Ix & Px). exists x. split; [right|]; auto.
Qed.

Theorem anchor_from_foot_w S S' : AnchorMinW S -> AnchorMinW S' ->
  Forall2 (fun s s' => forall u, w_foot _ s u <-> w_foot _ s' u) S S' ->
  Forall2 (fun s s' => w_anchor _ s = w_anchor _ s') S S'.
Proof.
  intros M M' F. induction F as [|x y l l' p F IH]; constructor.
  - destruct (M x (or_introl eq_refl)) as (A & B), (M' y (or_introl eq_refl)) as (A' & B').
    pose proof (B _ (proj2 (p _) A')). pose proof (B' _ (proj1 (p _) A)). lia.
  - apply IH; intros s I; [apply M|apply M']; right; exact I.
Qed.

Theorem anchor_from_foot_r R R' : AnchorMinR R -> AnchorMinR R' ->
  Forall2 (fun r r' => forall u, r_foot _ r u <-> r_foot _ r' u) R R' ->
  Forall2 (fun r r' => r_anchor _ r = r_anchor _ r') R R'.
Proof.
  intros M M' F. induction F as [|x y l l' p F IH]; constructor.
  - destruct (M x (or_introl eq_refl)) as (A & B), (M' y (or_introl eq_refl)) as (A' & B').
    pose proof (B _ (proj2 (p _) A')). pose proof (B' _ (proj1 (p _) A)). lia.
  - apply IH; intros s I; [apply M|apply M']; right; exact I.
Qed.

Theorem ae_fe_nobv {U} (H H' : hop U) : AnchorsEq H H' -> FeetEq H H' -> NoBV H -> NoBV H'.
Proof.
  intros (AW & AR) (FW & FR) (SI & X).
  pose proof (f2_and _ _ _ _ AW FW) as W. pose proof (f2_and _ _ _ _ AR FR) as R. split.
  - intros m' I'. destruct (f2_in_r _ _ _ _ R I') as (m & Im & Am & Fm).
    destruct (SI m Im) as (w & Iw & Ow & Fo). destruct (f2_in _ _ _ _ W Iw) as (w' & Iw' & Aw & Fw).
    exists w'. split; [exact Iw'|]. split; [congruence|]. intros u Hu. apply Fw, Fo, Fm, Hu.
  - intros j k a' b' Ej Ek A. destruct (f2_nth _ _ _ _ _ R Ej) as (a & Ea & Aa & _), (f2_nth _ _ _ _ _ R Ek) as (b & Eb & Ab & _).
    apply (X j k a b Ea Eb). congruence.
Qed.

Lemma feq_sym {U} (H H' : hop U) : FeetEq H H' -> FeetEq H' H.
Proof.
  intros (FW & FR). split; (eapply f2_sym; [|eassumption]); intros x y P u; symmetry; apply P.
Qed.

Lemma aeq_sym {U} (H H' : hop U) : AnchorsEq H H' -> AnchorsEq H' H.
Proof. intros (AW & AR). split; (eapply f2_sym; [|eassumption]); intros x y P; symmetry; exact P. Qed.

Theorem feet_suffice (H H' : hop nat) : AnchorMinW (hw H) -> AnchorMinR (hr H) -> AnchorMinW (hw H') -> AnchorMinR (hr H') ->
  FeetEq H H' -> (NoBV H <-> NoBV H').
Proof.
  intros MW MR MW' MR' F. assert (A : AnchorsEq H H') by
    (split; [apply anchor_from_foot_w|apply anchor_from_foot_r]; first [assumption|exact (proj1 F)|exact (proj2 F)]).
  split; [exact (ae_fe_nobv _ _ A F)|exact (ae_fe_nobv _ _ (aeq_sym _ _ A) (feq_sym _ _ F))].
Qed.

Theorem h1_anchor_min cs hs ce me gs : UWF cs hs -> DWF ce me gs -> AnchorMinW (h1_w cs) /\ AnchorMinR (h1_r ce me).
Proof.
  intros (I & _) (_ & _ & D). split.
  - intros s Is. unfold h1_w in Is. apply in_map_iff in Is as (i & <- & Ii). apply in_seq in Ii.
    pose proof (I i ltac:(lia)). cbn. unfold iv. split; [lia|intros u; lia].
  - intros r Ir. unfold h1_r in Ir. apply in_map_iff in Ir as (j & <- & Ij). apply in_seq in Ij.
    destruct (D j ltac:(lia)) as (D1 & D2 & _). cbn. unfold iv. split; [lia|intros u; lia].
Qed.

Theorem h1_feet_suffice cs hs ce me gs cs' hs' ce' me' gs' :
  UWF cs hs -> DWF ce me gs -> UWF cs' hs' -> DWF ce' me' gs' ->
  FeetEq (SDTrans.Hop (h1_w cs) (h1_r ce me)) (SDTrans.Hop (h1_w cs') (h1_r ce' me')) ->
  (K3Formula cs ce me <-> K3Formula cs' ce' me').
Proof.
  intros U D U' D' F. rewrite <- (h1_nobv_k3 cs ce me gs D), <- (h1_nobv_k3 cs' ce' me' gs' D').
  destruct (h1_anchor_min _ _ _ _ _ U D), (h1_anchor_min _ _ _ _ _ U' D'). apply feet_suffice; assumption.
Qed.

Lemma sendanchor_dir cs hs cs' ce me : UWF cs hs -> InRange cs' me -> length cs = length cs' ->
  (forall i, i < length cs -> prev cs i = prev cs' i) -> K3Formula cs ce me -> K3Formula cs' ce me.
Proof.
  intros (I & _) R L P K j Lj. destruct (K j Lj) as (i & Li & A & B). exists i. split; [lia|]. split; [rewrite <- P by lia; exact A|].
  destruct (Nat.lt_ge_cases (S i) (length cs)) as [Si|Si].
  - pose proof (P (S i) Si) as Q. cbn [prev] in Q. lia.
  - destruct (R j Lj) as (_ & R2). assert (pred (length cs') = i) as E by lia. rewrite E in R2. exact R2.
Qed.

Theorem h1_sendanchor_suffice cs hs cs' hs' ce me : UWF cs hs -> UWF cs' hs' -> InRange cs me -> InRange cs' me ->
  length cs = length cs' -> (forall i, i < length cs -> prev cs i = prev cs' i) ->
  (K3Formula cs ce me <-> K3Formula cs' ce me).
Proof.
  intros U U' R R' L P. split; [exact (sendanchor_dir cs hs cs' ce me U R' L P)|].
  apply (sendanchor_dir cs' hs' cs ce me U' R ltac:(lia)). intros i Li. symmetry. apply P. lia.
Qed.

Ltac wf_solve := hnf; repeat (match goal with |- _ /\ _ => split end); try reflexivity;
  try (intros j L; cbn in L |- *; repeat (destruct j as [|j]; cbn; try lia)).

Theorem h1_recv_foot_needed :
  UWF [2; 4] [2; 4] /\ DWF [2] [2] [2] /\ DWF [3] [3] [3] /\ InRange [2; 4] [2] /\ InRange [2; 4] [3] /\
  map (r_anchor _) (h1_r [2] [2]) = map (r_anchor _) (h1_r [3] [3]) /\
  K3Formula [2; 4] [2] [2] /\ ~ K3Formula [2; 4] [3] [3].
Proof.
  split; [wf_solve|]. split; [wf_solve|]. split; [wf_solve|]. split; [wf_solve|]. split; [wf_solve|].
  split; [reflexivity|]. split; rewrite <- k3b_spec; [reflexivity|discriminate].
Qed.

Theorem h1_sends_needed :
  UWF [2; 4] [2; 4] /\ UWF [1; 4] [1; 4] /\ DWF [2] [2] [2] /\ InRange [2; 4] [2] /\ InRange [1; 4] [2] /\
  K3Formula [2; 4] [2] [2] /\ ~ K3Formula [1; 4] [2] [2].
Proof.
  split; [wf_solve|]. split; [wf_solve|]. split; [wf_solve|]. split; [wf_solve|]. split; [wf_solve|].
  split; rewrite <- k3b_spec; [reflexivity|discriminate].
Qed.

Theorem sendanchor_needs_inrange :
  UWF [3] [3] /\ UWF [2] [2] /\ DWF [3] [3] [3] /\ InRange [3] [3] /\ ~ InRange [2] [3] /\
  prev [3] 0 = prev [2] 0 /\ K3Formula [3] [3] [3] /\ ~ K3Formula [2] [3] [3].
Proof.
  split; [wf_solve|]. split; [wf_solve|]. split; [wf_solve|]. split; [wf_solve|].
  split; [intros R; destruct (R 0 ltac:(cbn; lia)) as (_ & X); cbn in X; lia|].
  split; [reflexivity|]. split; rewrite <- k3b_spec; [reflexivity|discriminate].
Qed.

(** ** DA29, independent configurations: {send start, receive footprint}
    with the receive footprints only extensionally equal. *)
Lemma iv_ext a b a' b' : a < b -> a' < b' -> (forall u, iv a b u <-> iv a' b' u) -> a = a' /\ b = b'.
Proof.
  intros L L' E. unfold iv in E.
  pose proof (proj1 (E a) ltac:(lia)). pose proof (proj2 (E a') ltac:(lia)).
  pose proof (proj1 (E (b - 1)) ltac:(lia)). pose proof (proj2 (E (b' - 1)) ltac:(lia)). lia.
Qed.

Lemma h1_r_nth' ce me j : j < length me -> nth_error (h1_r ce me) j = Some (RM (ms ce j) (iv (ms ce j) (nth j me 0))).
Proof. intros L. unfold h1_r. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (length me)); [reflexivity|lia]. Qed.

Lemma k3_congr cs ce me ce' me' : length me = length me' ->
  (forall j, j < length me -> ms ce j = ms ce' j /\ nth j me 0 = nth j me' 0) ->
  (K3Formula cs ce me <-> K3Formula cs ce' me').
Proof.
  intros L P. unfold K3Formula. split; intros K j Lj.
  - destruct (P j ltac:(lia)) as (A & B). destruct (K j ltac:(lia)) as (i & Li & E & F). exists i. split; [exact Li|]. split; congruence.
  - destruct (P j Lj) as (A & B). destruct (K j ltac:(lia)) as (i & Li & E & F). exists i. split; [exact Li|]. split; congruence.
Qed.

Theorem h1_recv_feet_determine ce me gs ce' me' gs' : DWF ce me gs -> DWF ce' me' gs' ->
  Forall2 (fun r r' => forall u, r_foot _ r u <-> r_foot _ r' u) (h1_r ce me) (h1_r ce' me') ->
  length me = length me' /\ forall j, j < length me -> ms ce j = ms ce' j /\ nth j me 0 = nth j me' 0.
Proof.
  intros (_ & _ & D) (_ & _ & D') F. assert (L : length me = length me').
  { apply Forall2_length in F. unfold h1_r in F. rewrite !length_map, !length_seq in F. exact F. }
  split; [exact L|]. intros j Lj.
  destruct (f2_nth _ _ _ j _ F (h1_r_nth' ce' me' j ltac:(lia))) as (x & Ex & Px).
  rewrite h1_r_nth' in Ex by exact Lj. injection Ex as <-. cbn in Px.
  destruct (D j Lj) as (D1 & D2 & _), (D' j ltac:(lia)) as (D1' & D2' & _).
  apply iv_ext in Px as (A & B); [split; assumption|lia|lia].
Qed.

Theorem h1_sendanchor_recvfeet_suffice cs hs ce me gs cs' hs' ce' me' gs' :
  UWF cs hs -> DWF ce me gs -> InRange cs me -> UWF cs' hs' -> DWF ce' me' gs' -> InRange cs' me' ->
  length cs = length cs' -> (forall i, i < length cs -> prev cs i = prev cs' i) ->
  Forall2 (fun r r' => forall u, r_foot _ r u <-> r_foot _ r' u) (h1_r ce me) (h1_r ce' me') ->
  (K3Formula cs ce me <-> K3Formula cs' ce' me').
Proof.
  intros U D R U' D' R' L P F. destruct (h1_recv_feet_determine ce me gs ce' me' gs' D D' F) as (Lm & Q).
  assert (R'' : InRange cs' me).
  { intros j Lj. destruct (Q j Lj) as (_ & B). rewrite B. apply R'. lia. }
  rewrite (h1_sendanchor_suffice cs hs cs' hs' ce me U U' R R'' L P). apply k3_congr; assumption.
Qed.
