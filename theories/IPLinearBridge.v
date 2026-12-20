(** * IP85, IP89 (file IPLinearBridge): request integrity as resource-sensitive authorised preservation

    Intent Preservation (IP), phase IV-D.  A bridge: it imports the
    frozen SD definitions and changes nothing in them.  No IP definition
    mentions SD; [AnchorAttr], [WOcc], [WPosExcl] are defined here from
    SD's hop records, as data of the bridge.

    IP85, the unified statement.
    - [ri_linear]: under [WellAnchored] writers on the last hop and
      contents given by lists of the hops' lengths, SD's
      [RequestIntegrity] is exactly IPLinear.LinearSound of the policy
      along the binary attribution [OriginP]: every final commit has its
      own source commit (no source used twice), inside the attribution,
      whose content authorises it.  Exclusivity is not written anywhere:
      it comes from the injectivity of the matching together with the
      uniqueness that [WellAnchored] gives (IPSDBridge.wa_ounique,
      IPLinear.linear_unique_iff).  The two content types may differ.
    - [ri_linear_ident]: for one content type, the same as the
      identity-carrying intent form IPLinear.IdLSound (IP-III-B
      authorised soundness over [SeqSem] intents with an injective
      witness choice).
    - [ri_exact]: with equal hop lengths, also IPLinear.LinearExact.
    Necessity of each hypothesis: IPInstance9 ([WellAnchored], the two
    lengths; the one content type is only needed for the intent form).

    IP89, without [WellAnchored].
    - [ri_linear_general]: with only the two length hypotheses,
      [RequestIntegrity] is [Exclusive (hr Hn)], SD's double uniqueness
      [O3Unique] of the ternary attribution, and [LinearSound] of its
      projection.  The exclusivity of sources is inside the linear
      part; two parts are outside it.
    - Anchors as a resource.  [AnchorAttr H a p]: the read at [p] has
      anchor [a].  [exclusive_oexcl]: [Exclusive] is [OExcl] of it;
      [exclusive_amatch]: [Exclusive] is the existence of an injective
      assignment of anchors to reads inside [AnchorAttr]
      (IPLinear.amatch_unique_iff; every read has exactly one anchor).
      [ri_resource]: [RequestIntegrity] is the anchor matching, the
      source matching ([LinearSound]) and [O3Unique], under the length
      hypotheses only.  This is a reformulation: the anchor matching is
      forced to be the anchor projection, so [exclusive_amatch] is close
      to the definition.  What it shows is where the resource lives:
      on the anchors of the last hop's reads, not on the positions of
      the attribution (IPInstance9.ri_not_linear3).
    - Writer occurrences as a resource.  [WOcc H k p]: the read at [p]
      is owned by the writer at position [k] of [hw H].
      [exclusive_wocc]: under [HopSI], [Exclusive] gives an injective
      assignment of writer occurrences to reads; [wocc_exclusive]: the
      converse holds when distinct writer positions have distinct
      anchors ([WPosExcl]); [wposexcl_iff]: that is [WellAnchored] plus
      [NoDup] of the writer list.  So writer occurrences carry the
      anchor resource exactly when the writers are well anchored, and
      then [ri_linear] already holds without any anchor dimension.
      Counterexamples to each hypothesis: IPInstance9.

    The boundary of unconditional unification: the part that cannot be
    made a resource property is [O3Unique] (downward closed in the
    attribution, while every matching property is upward closed:
    IPLinear.linear_mono against IPSeqIntent.ounique_antimono and
    IPLinear.linear_trap); the anchor part is a resource property, but
    of the hop's reads, not of the attribution. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDTransMulti SDSemPolicy SDAudit SDConsolidate IPBridge.
From FvHttp Require Import IPSeq IPSeqAuth IPSeqBridge IPOrigin3 IPSeqCSI IPSeqIntent IPSDBridge IPLinear.
Import ListNotations.

(** ** IP85 *)
Section Linear.
  Context {UA : Type} (H0 : hop UA) (Hn : hop nat) (s : nat -> option nat).

  Theorem ri_linear {CA CF} (Pol : CA -> CF -> Prop) (X : list CA) (Y : list CF) :
    WellAnchored _ (hw Hn) -> length X = length (hr H0) -> length Y = length (hr Hn) ->
    (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <-> LinearSound Pol X Y (OriginP Hn s)).
  Proof.
    intros WA LX LY. rewrite (ri_lists_min H0 Hn s X Y LX LY Pol WA).
    apply linear_lists_iff; [exact (wa_ounique Hn s WA)|rewrite LY; exact (origin3_dst Hn s)].
  Qed.

  Theorem ri_linear_ident {C} (Pol : C -> C -> Prop) (X Y : list C) :
    WellAnchored _ (hw Hn) -> length X = length (hr H0) -> length Y = length (hr Hn) ->
    (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <-> IdLSound Pol X Y (OriginP Hn s)).
  Proof. intros WA LX LY. rewrite (ri_linear Pol X Y WA LX LY). symmetry. apply idlsound_linear. Qed.

  Theorem ri_exact {CA CF} (Pol : CA -> CF -> Prop) (X : list CA) (Y : list CF) :
    WellAnchored _ (hw Hn) -> length X = length (hr H0) -> length Y = length (hr Hn) -> length (hr H0) = length (hr Hn) ->
    (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <-> LinearExact Pol X Y (OriginP Hn s)).
  Proof.
    intros WA LX LY L. rewrite (ri_linear Pol X Y WA LX LY), linear_exact_iff. split; [intros H; split; [exact H|congruence]|tauto].
  Qed.

  (** ** IP89 *)
  Theorem ri_linear_general {CA CF} (Pol : CA -> CF -> Prop) (X : list CA) (Y : list CF) :
    length X = length (hr H0) -> length Y = length (hr Hn) ->
    (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <->
     Exclusive (hr Hn) /\ O3Unique (Origin3 Hn s) /\ LinearSound Pol X Y (OriginP Hn s)).
  Proof.
    intros LX LY. rewrite (ri_ternary H0 Hn s (nth_error X) (nth_error Y) Pol), <- LX, <- LY.
    assert (D : DstIn (length Y) (OriginP Hn s)) by (rewrite LY; exact (origin3_dst Hn s)).
    unfold SeqRI, SeqCSIPlus. rewrite o3exists_proj, o3excl_proj, cexists_lists, pinf_lists. split.
    - intros (Ex & (E & U & _ & W & P) & Xc). split; [exact Ex|]. split; [exact U|].
      apply (linear_lists_iff Pol X Y _ (o3unique_proj _ U) D). auto.
    - intros (Ex & U & L). apply (linear_lists_iff Pol X Y _ (o3unique_proj _ U) D) in L as (W & E & Xc & P).
      split; [exact Ex|]. split; [|exact Xc]. split; [exact E|]. split; [exact U|].
      split; [exact (proj1 (proj1 (attrwf_split _ _ _) W))|]. auto.
  Qed.
End Linear.

(** Anchors as a resource. *)
Definition AnchorAttr (H : hop nat) : Attr := fun a p => exists m, nth_error (hr H) p = Some m /\ r_anchor _ m = a.

Theorem anchorattr_unique H : OUnique (AnchorAttr H).
Proof. intros a a' p (m & E & <-) (m' & E' & <-). rewrite E in E'. injection E' as <-. reflexivity. Qed.

Theorem anchorattr_exists H : OExists (length (hr H)) (AnchorAttr H).
Proof. intros p L. destruct (lt_nth (hr H) p L) as (m & E). exists (r_anchor _ m), m. auto. Qed.

Theorem anchorattr_dst H : DstIn (length (hr H)) (AnchorAttr H).
Proof. intros a p (m & E & _). exact (nth_lt _ p m E). Qed.

Theorem exclusive_oexcl H : Exclusive (hr H) <-> OExcl (AnchorAttr H).
Proof.
  split.
  - intros X a p p' (m & E & <-) (m' & E' & A). exact (X p p' m m' E E' (eq_sym A)).
  - intros X j k a b Ej Ek A. apply (X (r_anchor _ a) j k); [exists a; auto|exists b; auto].
Qed.

Theorem exclusive_amatch H : Exclusive (hr H) <-> exists f, AMatch (length (hr H)) (AnchorAttr H) f.
Proof.
  rewrite (amatch_unique_iff _ _ (anchorattr_unique H)), exclusive_oexcl. split.
  - intros X. split; [exact (anchorattr_exists H)|exact (oexcl_in _ _ X)].
  - intros (_ & X). exact (exclin_dstin _ _ (anchorattr_dst H) X).
Qed.

Theorem ri_resource {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (Pol : CA -> CF -> Prop) (X : list CA) (Y : list CF) :
  length X = length (hr H0) -> length Y = length (hr Hn) ->
  (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol <->
   (exists f, AMatch (length (hr Hn)) (AnchorAttr Hn) f) /\ O3Unique (Origin3 Hn s) /\ LinearSound Pol X Y (OriginP Hn s)).
Proof. intros LX LY. rewrite (ri_linear_general H0 Hn s Pol X Y LX LY), exclusive_amatch. reflexivity. Qed.

(** Writer occurrences as a resource. *)
Definition WOcc {U} (H : hop U) : Attr :=
  fun k p => exists m w, nth_error (hr H) p = Some m /\ nth_error (hw H) k = Some w /\ Owns m w.

Definition WPosExcl {U} (W : list (wmsg U)) : Prop :=
  forall k k' w w', nth_error W k = Some w -> nth_error W k' = Some w' -> w_anchor _ w = w_anchor _ w' -> k = k'.

Theorem wposexcl_iff {U} (W : list (wmsg U)) : WPosExcl W <-> WellAnchored _ W /\ NoDup W.
Proof.
  split.
  - intros X. split.
    + intros w w' Iw Iw' A. apply In_nth_error in Iw as (k & Ek). apply In_nth_error in Iw' as (k' & Ek').
      rewrite (X k k' w w' Ek Ek' A) in Ek. rewrite Ek in Ek'. injection Ek' as <-. reflexivity.
    + apply NoDup_nth_error. intros i j L E. destruct (lt_nth W i L) as (w & Ei).
      rewrite Ei in E. exact (X i j w w Ei (eq_sym E) eq_refl).
  - intros (WA & N) k k' w w' Ek Ek' A.
    assert (E : w = w') by exact (WA w w' (nth_error_In _ _ Ek) (nth_error_In _ _ Ek') A). subst w'.
    apply (proj1 (NoDup_nth_error W) N k k' (nth_lt W k w Ek)). congruence.
Qed.

Theorem exclusive_wocc {U} (H : hop U) : HopSI H -> Exclusive (hr H) -> exists f, AMatch (length (hr H)) (WOcc H) f.
Proof.
  intros SI X. destruct (fin_choice (WOcc H) (length (hr H))) as (f & Hf).
  { intros p L. destruct (lt_nth (hr H) p L) as (m & E). destruct (SI m (nth_error_In _ _ E)) as (w & Iw & O).
    apply In_nth_error in Iw as (k & Ek). exists k, m, w. auto. }
  exists f. split; [|exact Hf]. intros p p' L L' Ef.
  destruct (Hf p L) as (m & w & E & Ew & (A & _)). destruct (Hf p' L') as (m' & w' & E' & Ew' & (A' & _)).
  rewrite Ef in Ew. rewrite Ew in Ew'. injection Ew' as <-. apply (X p p' m m' E E'). congruence.
Qed.

Theorem wocc_exclusive {U} (H : hop U) :
  WPosExcl (hw H) -> (exists f, AMatch (length (hr H)) (WOcc H) f) -> Exclusive (hr H).
Proof.
  intros WX (f & I & Hf) p p' m m' E E' A. apply I; [exact (nth_lt _ _ _ E)|exact (nth_lt _ _ _ E')|].
  destruct (Hf p (nth_lt _ _ _ E)) as (m1 & w & E1 & Ew & (A1 & _)).
  destruct (Hf p' (nth_lt _ _ _ E')) as (m1' & w' & E1' & Ew' & (A1' & _)).
  rewrite E in E1. injection E1 as <-. rewrite E' in E1'. injection E1' as <-.
  apply (WX _ _ w w' Ew Ew'). congruence.
Qed.

Theorem exclusive_wocc_iff {U} (H : hop U) :
  HopSI H -> WPosExcl (hw H) -> (Exclusive (hr H) <-> exists f, AMatch (length (hr H)) (WOcc H) f).
Proof. intros SI WX. split; [exact (exclusive_wocc H SI)|exact (wocc_exclusive H WX)]. Qed.
