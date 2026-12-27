(** * SD-II-S, third round: partial reads and crossing response records

    HCC v1 is not changed.  Two general results on one hop:

    - Reads, complete or partial (F189, S2-2).  A read of the reader,
      complete ([ir]) or the last one still in progress ([ip]), that
      starts strictly inside a written request ([StartsInsideO]) or runs
      over the start of a written request ([CrossesO]), is a violation.
      HCC v1 already places the partial read: it starts where the next
      request of the history starts and does not end past it
      ([RHccI.CompatRI]).  PH-06 and PH-22 (the back-end's read still
      waiting over the next request), PH-33 (Varnish: a fresh request
      started at the half), and PH-05, PH-19 when the next request is not
      yet read to its end.
    - Response records (F188).  A response record of the writer that runs
      over the start of a response instance of the reader
      ([CrossRecordO]) is a violation, without asking that the earlier
      responses agree: every record is one of the reader's instances
      (HCC v1, or the connection-level response of the 408 exception), and
      the instances are disjoint ([RHccI.ObsWF]).  PH-39 (F-033) and the
      cross-group PH-40 (F-120). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec RHccI RHop4 RResolve RHop5 RResp5 RCore5 RField5 HCCv1 SHist1 SHist2.
From FvHttp Require H1Joint SMCore RHist5 SNSource SLHist.
Import ListNotations.

(** Two members of a disjoint list of non-empty spans: neither starts
    strictly inside the other. *)
Lemma seq_no_inside (l : list span) x y : Seq l -> In x l -> In y l -> fst x < fst y < snd x -> False.
Proof.
  intros (Ex & Ne) Ix Iy L. apply (In_nth _ _ (0, 0)) in Ix as (i & Li & <-). apply (In_nth _ _ (0, 0)) in Iy as (j & Lj & <-).
  destruct (Nat.lt_trichotomy i j) as [C|[<-|C]].
  - specialize (Ex i j C Lj). lia.
  - lia.
  - specialize (Ex j i C Li). specialize (Ne j Lj). lia.
Qed.

Lemma in_fst {A B} (l : list (A * B)) x : In x (map fst l) -> exists y, In (x, y) l.
Proof. intros I. apply in_map_iff in I as ([x' y] & E & I). cbn in E. subst x'. exists y. exact I. Qed.

Lemma in_firstn' {A} n (l : list A) x : In x (firstn n l) -> In x l.
Proof. intros I. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact I. Qed.

Section Gen.
  Context {V : Type} (ok : V -> V -> Prop).

  (** A read of the reader, complete or the partial last one. *)
  Definition ReadSpan (o : @iobs V) (s : span) : Prop := (exists v, In (s, v) (ir o)) \/ ip o = Some s.

  Definition StartsInsideO (o : @iobs V) : Prop :=
    exists w a b s, iw o = Some w /\ In (a, b) (map fst w) /\ ReadSpan o s /\ a < fst s < b.

  Definition CrossesO (o : @iobs V) : Prop :=
    exists w a b s, iw o = Some w /\ In (a, b) (map fst w) /\ ReadSpan o s /\ fst s < a < snd s.

  Lemma written_in (o : @iobs V) H w a b : CompatWI o H -> iw o = Some w -> In (a, b) (map fst w) -> In (a, b) (map isp H).
  Proof. intros (W & _) Ew I. rewrite <- (proj1 (W w Ew)). exact I. Qed.

  Lemma complete_in (o : @iobs V) H s v : CompatRI ok o H -> In (s, v) (ir o) -> In s (map isp H).
  Proof.
    intros (R & _) I. apply In_nth_error in I as (j & N). destruct (R j s v N) as (v0 & g & Nh & _).
    apply in_map_iff. exists (s, v0, g). split; [reflexivity|]. exact (nth_error_In _ _ Nh).
  Qed.

  Lemma partial_in (o : @iobs V) H s : CompatRI ok o H -> ip o = Some s ->
    exists s0, In s0 (map isp H) /\ fst s = fst s0 /\ snd s <= snd s0.
  Proof.
    intros (_ & P & _) E. destruct (P s E) as (s0 & v0 & g & N & F & L). exists s0. split; [|split; assumption].
    apply in_map_iff. exists (s0, v0, g). split; [reflexivity|]. exact (nth_error_In _ _ N).
  Qed.

  Lemma inside_not_hcci (o : @iobs V) : StartsInsideO o -> ~ HCCI ok o.
  Proof.
    intros (w & a & b & s & Ew & Iw & Rs & L) (H & Va & W & R). pose proof (written_in o H w a b W Ew Iw) as Ia.
    destruct Rs as [(v & I)|E].
    - exact (seq_no_inside _ (a, b) s Va Ia (complete_in o H s v R I) L).
    - destruct (partial_in o H s R E) as (s0 & I0 & F & _). apply (seq_no_inside _ (a, b) s0 Va Ia I0). cbn in *. lia.
  Qed.

  Lemma crosses_not_hcci (o : @iobs V) : CrossesO o -> ~ HCCI ok o.
  Proof.
    intros (w & a & b & s & Ew & Iw & Rs & L) (H & Va & W & R). pose proof (written_in o H w a b W Ew Iw) as Ia.
    destruct Rs as [(v & I)|E].
    - exact (seq_no_inside _ s (a, b) Va (complete_in o H s v R I) Ia L).
    - destruct (partial_in o H s R E) as (s0 & I0 & F & S). apply (seq_no_inside _ s0 (a, b) Va I0 Ia). cbn in *. lia.
  Qed.

  (** The 408 exception keeps the writer's requests and every read. *)
  Lemma inside_not_hccixr (o : @iobs V) xs rend rst : StartsInsideO o -> ~ HCCIxR ok o xs rend rst.
  Proof.
    intros F [X|(c & i & s & _ & X & _)]; [exact (inside_not_hcci o F (RHist5.hccix_hcci' ok o xs X))|].
    apply (inside_not_hcci (strip o c)); [exact F|exact (RHist5.hccix_hcci' ok _ xs X)].
  Qed.

  Lemma crosses_not_hccixr (o : @iobs V) xs rend rst : CrossesO o -> ~ HCCIxR ok o xs rend rst.
  Proof.
    intros F [X|(c & i & s & _ & X & _)]; [exact (crosses_not_hcci o F (RHist5.hccix_hcci' ok o xs X))|].
    apply (crosses_not_hcci (strip o c)); [exact F|exact (RHist5.hccix_hcci' ok _ xs X)].
  Qed.

  (** F188: a response record that runs over the start of a response
      instance. *)
  Definition CrossRecordO (o : @iobs V) : Prop :=
    exists i s t g, In (i, s) (ic o) /\ In (t, g) (ig o) /\ fst s < fst t < snd s.

  Lemma record_inst (o : @iobs V) H i s : CompatWI o H -> CompatRI ok o H -> In (i, s) (ic o) -> In s (map fst (ig o)).
  Proof.
    intros (_ & P & _) (_ & _ & Ri) I.
    assert (Is : In s (recs_at (ic o) i)).
    { unfold recs_at. apply in_map_iff. exists (i, s). split; [reflexivity|]. apply filter_In. split; [exact I|apply Nat.eqb_refl]. }
    assert (Ne : recs_at (ic o) i <> []) by (intros E; rewrite E in Is; exact Is).
    destruct (P i Ne) as (_ & Pr). unfold Prefix in Pr. rewrite <- Pr in Is. apply in_firstn' in Is.
    rewrite <- Ri in Is. apply in_map_iff. exists (s, Some i). split; [reflexivity|exact (inst_in _ _ _ Is)].
  Qed.

  Lemma cross_not_hcci (o : @iobs V) : ObsWF o -> CrossRecordO o -> ~ HCCI ok o.
  Proof.
    intros (_ & _ & Sg & _) (i & s & t & g & Ic & It & L) (H & _ & W & R).
    apply (seq_no_inside _ s t Sg (record_inst o H i s W R Ic)); [|exact L].
    apply in_map_iff. exists (t, g). split; [reflexivity|exact It].
  Qed.

  Lemma cross_not_hccixr (o : @iobs V) xs rend rst : ObsWF o -> CrossRecordO o -> ~ HCCIxR ok o xs rend rst.
  Proof.
    intros Wf F [X|(c & i0 & s0 & (_ & (g0 & Eg) & Ec & _) & X & _)]; [exact (cross_not_hcci o Wf F (RHist5.hccix_hcci' ok o xs X))|].
    destruct F as (i & s & t & g & Ic & It & L). destruct (RHist5.hccix_hcci' ok _ xs X) as (H & _ & W & R).
    pose proof Wf as (_ & _ & Sg & _).
    assert (Is : In s (map fst (ig o))).
    { rewrite Ec in Ic. apply in_app_or in Ic as [Ic|[E|[]]].
      - exact (record_inst (strip o c) H i s W R Ic).
      - injection E as -> ->. rewrite Eg, map_app. apply in_or_app. right. left. reflexivity. }
    apply (seq_no_inside _ s t Sg Is); [|exact L]. apply in_map_iff. exists (t, g). split; [reflexivity|exact It].
  Qed.
End Gen.

(** ** On the observation *)
Definition StartsInside (e : Observation) : Prop := StartsInsideO (up_of e).
Definition Crosses (e : Observation) : Prop := CrossesO (up_of e).
Definition CrossRecord (e : Observation) : Prop := CrossRecordO (up_of e).

Lemma up_obswf e : WF e -> ObsWF (up_of e).
Proof. intros ((((_ & (Xu & _) & _) & _) & _) & _). exact Xu. Qed.

Theorem starts_inside e : WF e -> StartsInside e -> Viol e.
Proof. intros W F. split; [exact W|]. intros C. exact (inside_not_hccixr qok _ _ _ _ F (up_hccixr e C)). Qed.

Theorem crosses e : WF e -> Crosses e -> Viol e.
Proof. intros W F. split; [exact W|]. intros C. exact (crosses_not_hccixr qok _ _ _ _ F (up_hccixr e C)). Qed.

Theorem starts_inside_client e c o xs : WF e -> nth_error (cs (hx e)) c = Some (o, xs) -> StartsInsideO o -> Viol e.
Proof. intros W N F. split; [exact W|]. intros C. exact (inside_not_hccixr qok _ _ _ _ F (client_hccixr e c o xs C N)). Qed.

(** F188: PH-39 without the shared prefix; also the cross-group PH-40. *)
Theorem cross_record e : WF e -> CrossRecord e -> Viol e.
Proof. intros W F. split; [exact W|]. intros C. exact (cross_not_hccixr qok _ _ _ _ (up_obswf e W) F (up_hccixr e C)). Qed.

(** The earlier facts are instances. *)
Lemma read_inside_starts e : ReadInside e -> StartsInside e.
Proof.
  intros (w & Ew & j & k & Lj & Lk & Ne & L). exists w, (fst (nth k (map fst w) (0, 0))), (snd (nth k (map fst w) (0, 0))), (nth j (map fst (ir (up_of e))) (0, 0)).
  split; [exact Ew|split; [rewrite <- surjective_pairing; apply nth_In; exact Lk|split; [left|exact L]]].
  apply in_fst. apply nth_In. exact Lj.
Qed.

Lemma read_over_crosses e : ReadOver e -> Crosses e.
Proof.
  intros (w & Ew & j & k & Lj & Lk & L). exists w, (fst (nth k (map fst w) (0, 0))), (snd (nth k (map fst w) (0, 0))), (nth j (map fst (ir (up_of e))) (0, 0)).
  split; [exact Ew|split; [rewrite <- surjective_pairing; apply nth_In; exact Lk|split; [left|exact L]]].
  apply in_fst. apply nth_In. exact Lj.
Qed.

(** PH-39 as F188 asks: the front-end's record for the HEAD request starts
    at the back-end's response [(a, b)] and reads past [b] into the next
    response instance [t] (F-033: part of the smuggled request's response
    reaches the client). *)
Definition OverReadNext (e : Observation) : Prop :=
  exists i a b b' t g, In (i, (a, b')) (ic (up_of e)) /\ In ((a, b), Some i) (ig (up_of e)) /\ In (t, g) (ig (up_of e)) /\
    b <= fst t /\ fst t < b' /\ a < b.

Lemma over_next_cross e : OverReadNext e -> CrossRecord e.
Proof. intros (i & a & b & b' & t & g & Ic & _ & It & L1 & L2 & L3). exists i, (a, b'), t, g. cbn. split; [exact Ic|split; [exact It|lia]]. Qed.

Theorem ph39_next e : WF e -> OverReadNext e -> Viol e.
Proof. intros W F. exact (cross_record e W (over_next_cross e F)). Qed.

Theorem controls3 e : Safe e -> ~ StartsInside e /\ ~ Crosses e /\ ~ CrossRecord e.
Proof.
  intros S. pose proof (proj1 S) as W.
  assert (N : forall P : Prop, (P -> Viol e) -> ~ P) by (intros P D F; exact (proj1 (verdicts_disjoint e) (conj S (D F)))).
  split; [exact (N _ (starts_inside e W))|split; [exact (N _ (crosses e W))|exact (N _ (cross_record e W))]].
Qed.

(** ** F196: what [qok] decides about the target view

    [qok] compares the two target views with [agree eq]: once both sides
    record a view, the whole [tview] (class and identity) must be equal.
    So any two different views of one request are a violation, whether or
    not both identities are determined: [tview_split].  In particular a
    determined identity against a view with no identity
    ([SNTarget.TNoAuth], [tid = None]) is a violation, not a gap.  Two
    views with no identity and the same class are equal
    ([undetermined_eq]), whatever the raw targets were. *)
Definition TViewSplit (e : Observation) : Prop :=
  exists w j sp v sp' v' t t', iw (up_of e) = Some w /\ nth_error w j = Some (sp, v) /\ nth_error (ir (up_of e)) j = Some (sp', v') /\
    qt v = Some t /\ qt v' = Some t' /\ t <> t'.

Theorem tview_split e : WF e -> TViewSplit e -> Viol e.
Proof.
  intros W (w & j & sp & v & sp' & v' & t & t' & Ew & Nw & Nr & Tv & Tv' & Nt). split; [exact W|intros C].
  refine (role_not_hccixr qok _ (ux (hx e)) (fst (urs (h5 e))) (snd (urs (h5 e))) w j sp v sp' v' Ew Nw Nr _ (up_hccixr e C)).
  intros (_ & T & _). exact (Nt (T _ _ Tv Tv')).
Qed.

Theorem target_split_tview e : TargetSplit e -> TViewSplit e.
Proof.
  intros (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & Tv & Tv' & Ix & Ix' & Nx).
  exists w, j, sp, v, sp', v', t, t'. do 5 (split; [assumption|]).
  intros <-. rewrite Ix in Ix'. injection Ix' as E. exact (Nx E).
Qed.

Theorem undetermined_eq t t' : tid t = None -> tid t' = None -> tcls t = tcls t' -> t = t'.
Proof. destruct t, t'. cbn. intros -> -> ->. reflexivity. Qed.

(** A determined identity and a view with no identity differ. *)
Theorem det_undet_differ t t' x : tid t = Some x -> tid t' = None -> t <> t'.
Proof. intros I I' <-. rewrite I in I'. discriminate I'. Qed.
