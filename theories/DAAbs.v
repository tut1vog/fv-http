(** * DA15-DA18 (file DAAbs): from event histories to the SD carrier

    DA15, the abstraction [alpha].  Send [i] becomes a writer message with
    id [i], start point the first unit it produced ([firstpos]) and
    footprint the units it produced; a receive becomes a reader message
    with start point its first consumed unit and footprint the units it
    consumed.  [alpha] is total; the theorems below hold on the domain
    [DTags] / [DRecv] of DAEvent, which are well-formedness conditions:
    - [domain_not_safety]: a history can meet both and be unsafe, so the
      domain does not presuppose the conclusion;
    - [alpha_wdisjoint], [alpha_anchor_in]: on the image, send footprints
      are disjoint and receives contain their start point; these are
      consequences of the representation, not assumptions;
    - [alpha_anchor_inj]: start points of sends are distinct when every
      send produced a unit (always on [SeqHist], [seq_anchor_inj]);
      [empty_sends_collide]: otherwise they need not be, so DA08's
      [AnchorInj] is not implied by the domain alone.

    DA16 preservation [preserve]: [DTags E -> EvSafe E -> NoBV (alpha E)].
    DA17 reflection [reflect]: [DRecv E -> NoBV (alpha E) -> EvSafe E].
    Each premise is needed: [preserve_needs_dtags], [reflect_needs_drecv].
    Neither direction follows from the definition of [alpha]: the proofs
    go through the attribution argument (one shared unit forces the same
    send, [firstof_iff] ties "first unit" to the start point).
    [evsafe_iff]: on the domain the two coincide; [seq_evsafe_iff]: on
    every history of sequential-stream shape with no premise.

    DA18 information loss.  [HopEq]: equality of carriers up to
    extensional footprints; [nobv_respects]: [NoBV] respects it;
    [evsafe_factor]: on the domain [EvSafe] factors through [alpha].
    What [alpha] forgets ([lost_order], [lost_mult]): the order and the
    multiplicity of units inside one receive (different histories, equal
    carriers).  These losses do not change safety ([evsafe_factor]) and
    vanish on histories of sequential-stream shape, where a receive is an interval and is
    determined by its unit set ([DAEvent.seq_recv_set]).  Outside the
    domain [alpha] also invents a start point for an empty receive
    ([reflect_needs_drecv]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDAudit DADefs DALogic DAEvent.
From Stdlib Require Import List.
Import ListNotations.

Fixpoint firstpos (l : list nat) (i : nat) : nat :=
  match l with [] => 0 | x :: l' => if Nat.eqb x i then 0 else S (firstpos l' i) end.

Definition wof (E : hist) (i : nat) : wmsg nat := WM i (firstpos (tags E) i) (Sent E i).
Definition rof (r : list nat) : rmsg nat := RM (hd 0 r) (fun p => In p r).
Definition alpha (E : hist) : hop nat := SDTrans.Hop (map (wof E) (seq 0 (nsend E))) (map rof (recvs E)).

(** ** firstpos *)
Lemma firstpos_in l i : In i l -> nth_error l (firstpos l i) = Some i.
Proof.
  induction l as [|x l IH]; cbn; [intros []|]. destruct (Nat.eqb_spec x i) as [->|N]; [reflexivity|].
  intros [E|I]; [contradiction|exact (IH I)].
Qed.

Lemma firstpos_min l i q : q < firstpos l i -> nth_error l q <> Some i.
Proof.
  revert q. induction l as [|x l IH]; cbn; intros q L; [lia|].
  destruct (Nat.eqb_spec x i) as [->|N]; [lia|]. destruct q as [|q]; cbn.
  - intros E. injection E. exact N.
  - apply IH. lia.
Qed.

Lemma firstof_iff E i q : FirstOf E i q <-> Sent E i q /\ q = firstpos (tags E) i.
Proof.
  unfold FirstOf, Sent. split.
  - intros (S & M). split; [exact S|].
    assert (P := firstpos_in (tags E) i (nth_error_In _ _ S)).
    destruct (Nat.lt_trichotomy q (firstpos (tags E) i)) as [L|[L|L]];
      [exfalso; exact (firstpos_min _ _ _ L S)|exact L|exfalso; exact (M _ L P)].
  - intros (S & ->). split; [exact S|]. intros q' L. apply firstpos_min, L.
Qed.

(** ** list lemmas *)
Lemma nth_map_inv {A B} (g : A -> B) l j b : nth_error (map g l) j = Some b -> exists a, nth_error l j = Some a /\ b = g a.
Proof. rewrite nth_error_map. destruct (nth_error l j); cbn; intros E; [injection E as <-; eauto|discriminate]. Qed.

Lemma nth_seq_inv {B} (g : nat -> B) n i b : nth_error (map g (seq 0 n)) i = Some b -> i < n /\ b = g i.
Proof.
  intros E. apply nth_map_inv in E as (a & E & ->). rewrite nth_error_seq in E.
  destruct (Nat.ltb_spec i n); [injection E as <-; auto|discriminate].
Qed.

Lemma in_alpha_w E s : In s (hw (alpha E)) <-> exists i, i < nsend E /\ s = wof E i.
Proof.
  cbn. rewrite in_map_iff. split.
  - intros (i & <- & I). apply in_seq in I. exists i. split; [lia|reflexivity].
  - intros (i & L & ->). exists i. split; [reflexivity|]. apply in_seq. lia.
Qed.

(** ** DA15: the domain and the image *)
Theorem domain_not_safety : exists E, DTags E /\ DRecv E /\ ~ EvSafe E.
Proof.
  exists (Hist [0; 0] 1 [[1]]). split; [|split].
  - intros i q S. unfold Sent in S. cbn in S. destruct q as [|[|q]]; cbn in S;
      [injection S as <-; cbn; lia|injection S as <-; cbn; lia|destruct q; discriminate].
  - intros j r E. destruct j as [|j]; cbn in E; [injection E as <-; discriminate|destruct j; discriminate].
  - intros S. destruct (S 0 [1] eq_refl) as (i & (r & E & (q & rest & Er & (F & M)) & A) & _).
    cbn in E. injection E as <-. injection Er as <- _. unfold Sent in F. cbn in F. injection F as <-.
    exact (M 0 ltac:(lia) eq_refl).
Qed.

Theorem alpha_wdisjoint E : WDisjoint (hw (alpha E)).
Proof.
  intros s s' u I I' F F'. apply in_alpha_w in I as (i & _ & ->), I' as (i' & _ & ->).
  cbn in F, F' |- *. unfold Sent in F, F'. rewrite F in F'. injection F' as ->. reflexivity.
Qed.

Theorem alpha_anchor_in E : DRecv E -> AnchorIn (hr (alpha E)).
Proof.
  intros D m I. cbn in I. apply in_map_iff in I as (r & <- & I). apply In_nth_error in I as (j & Ej).
  destruct r as [|q rest]; [exact (False_rect _ (D j [] Ej eq_refl))|]. cbn. left. reflexivity.
Qed.

Theorem alpha_anchor_inj E : (forall i, i < nsend E -> exists q, Sent E i q) -> AnchorInj (hw (alpha E)).
Proof.
  intros N i i' s s' Ei Ei' A. apply nth_seq_inv in Ei as (Li & ->), Ei' as (Li' & ->). cbn in A.
  destruct (N i Li) as (q & S), (N i' Li' ) as (q' & S').
  pose proof (firstpos_in _ _ (nth_error_In _ _ S)) as P. pose proof (firstpos_in _ _ (nth_error_In _ _ S')) as P'.
  rewrite A in P. rewrite P in P'. injection P' as ->. reflexivity.
Qed.

Theorem seq_anchor_inj E : SeqHist E -> AnchorInj (hw (alpha E)).
Proof.
  intros ((lens & _ & P & T) & _). apply alpha_anchor_inj. intros i Li.
  assert (I : In i (tags E)).
  { rewrite T. apply in_concat. exists (repeat i (nth i lens 0)). split.
    - apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia.
    - specialize (P i Li). destruct (nth i lens 0); [lia|left; reflexivity]. }
  apply In_nth_error in I as (q & S). exists q. exact S.
Qed.

Theorem empty_sends_collide : exists E, DTags E /\ DRecv E /\ ~ AnchorInj (hw (alpha E)).
Proof.
  exists (Hist [] 2 []). split; [|split].
  - intros i q S. unfold Sent in S. destruct q; discriminate.
  - intros j r E. destruct j; discriminate.
  - intros A. specialize (A 0 1 _ _ eq_refl eq_refl eq_refl). discriminate.
Qed.

(** ** DA16: preservation *)
Theorem preserve E : DTags E -> EvSafe E -> NoBV (alpha E).
Proof.
  intros D S. split.
  - intros m I. cbn in I. apply in_map_iff in I as (r & <- & I). apply In_nth_error in I as (j & Ej).
    destruct (S j r Ej) as (i & (r0 & E0 & (q & rest & Er & F) & A) & _). rewrite Ej in E0. injection E0 as <-.
    apply firstof_iff in F as (Fs & Fq). exists (wof E i). split.
    + apply in_alpha_w. exists i. split; [exact (D i q Fs)|reflexivity].
    + subst r. split; [cbn; exact Fq|]. intros u U. exact (A u U).
  - intros j k a b Ej Ek Ab. cbn in Ej, Ek. apply nth_map_inv in Ej as (r & Ej & ->), Ek as (r' & Ek & ->).
    cbn in Ab. destruct (S j r Ej) as (i & (r0 & E0 & (q & rest & Er & F) & A) & X). rewrite Ej in E0. injection E0 as <-.
    destruct (S k r' Ek) as (i' & (r1 & E1 & (q' & rest' & Er' & _) & _) & _). rewrite Ek in E1. injection E1 as <-.
    subst r r'. cbn in Ab. subst q'. symmetry. apply (X k (q :: rest') q Ek (or_introl eq_refl)). exact (proj1 F).
Qed.

(** ** DA17: reflection *)
Theorem reflect E : DRecv E -> NoBV (alpha E) -> EvSafe E.
Proof.
  intros D (SI & X).
  assert (Own : forall j r, nth_error (recvs E) j = Some r -> exists i, hd 0 r = firstpos (tags E) i /\ forall u, In u r -> Sent E i u).
  { intros j r Ej. destruct (SI (rof r)) as (w & Iw & A & F).
    - cbn. apply in_map. exact (nth_error_In _ _ Ej).
    - apply in_alpha_w in Iw as (i & _ & ->). exists i. split; [exact A|exact F]. }
  intros j r Ej. destruct (Own j r Ej) as (i & A & F). exists i. split.
  - exists r. split; [exact Ej|]. split; [|exact F].
    destruct r as [|q rest]; [exact (False_rect _ (D j [] Ej eq_refl))|]. exists q, rest. split; [reflexivity|].
    apply firstof_iff. split; [apply F; left; reflexivity|exact A].
  - intros k r' q Ek I S. destruct (Own k r' Ek) as (i' & A' & F'). pose proof (F' q I) as S'. unfold Sent in S, S'.
    rewrite S in S'. injection S' as <-.
    apply (X k j (rof r') (rof r)); cbn; [apply map_nth_error, Ek|apply map_nth_error, Ej|congruence].
Qed.

Theorem evsafe_iff E : DTags E -> DRecv E -> (EvSafe E <-> NoBV (alpha E)).
Proof. intros D R. split; [exact (preserve E D)|exact (reflect E R)]. Qed.

Theorem seq_evsafe_iff E : SeqHist E -> (EvSafe E <-> NoBV (alpha E)).
Proof. intros Q. destruct (seq_domain E Q) as (D & R). exact (evsafe_iff E D R). Qed.

Theorem preserve_needs_dtags : exists E, DRecv E /\ EvSafe E /\ ~ NoBV (alpha E).
Proof.
  exists (Hist [1] 1 [[0]]). split; [|split].
  - intros j r E. destruct j as [|j]; cbn in E; [injection E as <-; discriminate|destruct j; discriminate].
  - intros j r E. destruct j as [|j]; cbn in E; [injection E as <-|destruct j; discriminate]. exists 1. split.
    + exists [0]. split; [reflexivity|]. split.
      * exists 0, []. split; [reflexivity|]. split; [reflexivity|]. intros q' L. lia.
      * intros q [<-|[]]. reflexivity.
    + intros k r' q Ek _ _. destruct k as [|k]; [reflexivity|destruct k; discriminate].
  - intros (SI & _). destruct (SI (rof [0])) as (w & Iw & A & _); [left; reflexivity|].
    apply in_alpha_w in Iw as (i & L & ->). cbn in L, A. assert (i = 0) as -> by lia. discriminate A.
Qed.

Theorem reflect_needs_drecv : exists E, DTags E /\ NoBV (alpha E) /\ ~ EvSafe E.
Proof.
  exists (Hist [0] 1 [[]]). split; [|split].
  - intros i q S. unfold Sent in S. destruct q as [|q]; cbn in S; [injection S as <-; cbn; lia|destruct q; discriminate].
  - split.
    + intros m [<-|[]]. exists (wof (Hist [0] 1 [[]]) 0). split; [left; reflexivity|]. split; [reflexivity|].
      intros u [].
    + intros j k a b Ej Ek _. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try discriminate; try reflexivity;
        destruct j; discriminate.
  - intros S. destruct (S 0 [] eq_refl) as (i & (r & E & (q & rest & Er & _) & _) & _).
    cbn in E. injection E as <-. discriminate Er.
Qed.

(** ** DA18: what alpha forgets *)
Definition WEq (s s' : wmsg nat) : Prop :=
  w_id _ s = w_id _ s' /\ w_anchor _ s = w_anchor _ s' /\ forall u, w_foot _ s u <-> w_foot _ s' u.
Definition REq (r r' : rmsg nat) : Prop := r_anchor _ r = r_anchor _ r' /\ forall u, r_foot _ r u <-> r_foot _ r' u.
Definition HopEq (H H' : hop nat) : Prop := Forall2 WEq (hw H) (hw H') /\ Forall2 REq (hr H) (hr H').

Lemma f2_in {A} (P : A -> A -> Prop) l l' x : Forall2 P l l' -> In x l -> exists y, In y l' /\ P x y.
Proof.
  intros F. induction F as [|a b l l' p F IH]; [intros []|]. intros [<-|I]; [exists b; split; [left|]; auto|].
  destruct (IH I) as (y & Iy & Py). exists y. split; [right|]; auto.
Qed.

Lemma f2_nth {A} (P : A -> A -> Prop) l l' j y : Forall2 P l l' -> nth_error l' j = Some y -> exists x, nth_error l j = Some x /\ P x y.
Proof.
  intros F. revert j. induction F as [|a b l l' p F IH]; intros j E; [destruct j; discriminate|].
  destruct j as [|j]; cbn in E |- *; [injection E as <-; eauto|exact (IH j E)].
Qed.

Lemma f2_sym {A} (P : A -> A -> Prop) l l' : (forall x y, P x y -> P y x) -> Forall2 P l l' -> Forall2 P l' l.
Proof. intros S F. induction F; constructor; auto. Qed.

Theorem nobv_respects H H' : HopEq H H' -> NoBV H -> NoBV H'.
Proof.
  intros (FW & FR) (SI & X). split.
  - intros m' I'. assert (FR' := f2_sym _ _ _ (fun x y (E : REq x y) => conj (eq_sym (proj1 E)) (fun u => iff_sym (proj2 E u))) FR).
    destruct (f2_in _ _ _ _ FR' I') as (m & I & Em & Ef).
    destruct (SI m I) as (w & Iw & A & F). destruct (f2_in _ _ _ _ FW Iw) as (w' & Iw' & _ & Aw & Fw).
    exists w'. split; [exact Iw'|]. split; [congruence|]. intros u U. apply Fw, F, Ef, U.
  - intros j k a' b' Ej Ek A. destruct (f2_nth _ _ _ _ _ FR Ej) as (a & Ea & Aa & _), (f2_nth _ _ _ _ _ FR Ek) as (b & Eb & Ab & _).
    apply (X j k a b Ea Eb). congruence.
Qed.

Lemma heq_sym H H' : HopEq H H' -> HopEq H' H.
Proof.
  intros (FW & FR). split.
  - apply f2_sym; [|exact FW]. intros x y (I & A & F). split; [auto|split; [auto|]]. intros u. symmetry. apply F.
  - apply f2_sym; [|exact FR]. intros x y (A & F). split; [auto|]. intros u. symmetry. apply F.
Qed.

Theorem evsafe_factor E E' : DTags E -> DRecv E -> DTags E' -> DRecv E' ->
  HopEq (alpha E) (alpha E') -> (EvSafe E <-> EvSafe E').
Proof.
  intros D R D' R' Q. rewrite (evsafe_iff E D R), (evsafe_iff E' D' R').
  split; [exact (nobv_respects _ _ Q)|exact (nobv_respects _ _ (heq_sym _ _ Q))].
Qed.

Ltac heq_solve :=
  split; cbn; (apply Forall2_cons; [|apply Forall2_nil]);
  [split; [reflexivity|split; [reflexivity|intros u; reflexivity]]
  |split; [reflexivity|intros u; cbn; tauto]].

Theorem lost_order : exists E E', E <> E' /\ DTags E /\ DRecv E /\ DTags E' /\ DRecv E' /\ HopEq (alpha E) (alpha E').
Proof.
  exists (Hist [0; 0; 0] 1 [[0; 1; 2]]), (Hist [0; 0; 0] 1 [[0; 2; 1]]).
  split; [discriminate|]. split; [|split; [|split; [|split]]].
  1,3: intros i q S; unfold Sent in S; cbn in S |- *; destruct q as [|[|[|q]]]; cbn in S;
       try (injection S as <-; lia); destruct q; discriminate.
  1,2: intros j r E; destruct j as [|j]; cbn in E; [injection E as <-; discriminate|destruct j; discriminate].
  heq_solve.
Qed.

Theorem lost_mult : exists E E', E <> E' /\ DTags E /\ DRecv E /\ DTags E' /\ DRecv E' /\ HopEq (alpha E) (alpha E').
Proof.
  exists (Hist [0; 0] 1 [[0; 1; 1]]), (Hist [0; 0] 1 [[0; 1]]).
  split; [discriminate|]. split; [|split; [|split; [|split]]].
  1,3: intros i q S; unfold Sent in S; cbn in S |- *; destruct q as [|[|q]]; cbn in S;
       try (injection S as <-; lia); destruct q; discriminate.
  1,2: intros j r E; destruct j as [|j]; cbn in E; [injection E as <-; discriminate|destruct j; discriminate].
  heq_solve.
Qed.
