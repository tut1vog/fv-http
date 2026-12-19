(** * DA66-DA67 (file DAExternal): literature readings of request smuggling against SD's boundary

    docs/da-external-v1.md collects definitions of request smuggling from
    RFC 9112, CWE-444, CAPEC-33, Watchfire (2005), PortSwigger
    (2019-2025) and academic work.  The phenomenon-level ones describe
    what a recipient makes of a sender's messages on one connection.
    This file states three such readings on SD's carrier records
    ([wmsg]: what was sent, [rmsg]: what was read), without [Owns],
    [StructIntegrity], [Exclusive] or [BoundaryViolation]:

    - [Hidden] (RFC 9112 Section 11.2, "hide additional requests";
      Watchfire 2005, "two different sets of requests"; PortSwigger 2019,
      the smuggled "prefix"): a request is read starting where no sent
      request starts;
    - [Overread] (PortSwigger 2019, a request that absorbs the next
      user's request): a request is read from the start of a sent request
      but takes bytes outside it;
    - [DupRead]: two read requests start at the same sent request.  No
      collected source describes this as smuggling.

    DA66 (necessity, literature to SD), each on any carrier:
    - [hidden_bv]: [Hidden] is a [BoundaryViolation];
    - [overread_bv]: so is [Overread] when sent requests have distinct
      starts ([WellAnchored]); [overread_needs_wa]: otherwise not;
    - [dupread_bv]: so is [DupRead].

    DA74 (logical relations): [bv_iff_readings]: with [WellAnchored] the
    three together are exactly [BoundaryViolation] (exhaustive);
    [hidden_only], [overread_only], [dupread_only]: each can occur
    alone (independent); [readings_overlap]: they are not mutually
    exclusive on a hop; [hidden_overread_at]: on one read message
    [Hidden] and [Overread] exclude each other, and [unowned_cases]: an
    unowned read message is one of the two.  These are statements about
    the readings as defined here; that a reading is what a source means
    is an interpretation (docs/da-external-v1.md).

    DA75: [core_readings]: [~ HopSI] is exactly [Hidden \/ Overread]
    (the literature-core candidate); [ext_readings]: [~ Exclusive] is
    exactly [DupRead] (the identity-uniqueness extension).

    DA67 (sufficiency, SD to literature): [bv_readings]: under excluded
    middle, taken as a hypothesis (no axiom), every [BoundaryViolation]
    is one of the three.  [hidden_only], [overread_only],
    [dupread_only]: each occurs without the other two (they can occur
    independently; they are not a partition, see [readings_overlap]); in
    [dupread_only] the hop meets [HopSI].  So the
    part of SD's boundary that no collected source calls smuggling is the
    [DupRead] fragment, i.e. the [Exclusive] clause.  On a well-formed
    HTTP/1.1 reader it is empty ([SDConsolidate.h1_exclusive]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDAudit.
From Stdlib Require Import List.
Import ListNotations.

#[local] Arguments w_anchor {U}. #[local] Arguments w_foot {U}. #[local] Arguments r_anchor {U}. #[local] Arguments r_foot {U}.

Section Readings.
  Variable U : Type.

  Definition Hidden (W : list (wmsg U)) (M : list (rmsg U)) : Prop :=
    exists m, In m M /\ forall w, In w W -> r_anchor m <> w_anchor w.

  Definition Overread (W : list (wmsg U)) (M : list (rmsg U)) : Prop :=
    exists m w u, In m M /\ In w W /\ r_anchor m = w_anchor w /\ r_foot m u /\ ~ w_foot w u.

  Definition DupRead (M : list (rmsg U)) : Prop :=
    exists j k a b, nth_error M j = Some a /\ nth_error M k = Some b /\ r_anchor a = r_anchor b /\ j <> k.

  (** ** DA66 *)
  Theorem hidden_bv W M : Hidden W M -> BoundaryViolation (Hop W M).
  Proof.
    intros (m & Im & N). left. intros SI. destruct (SI m Im) as (w & Iw & A & _). exact (N w Iw A).
  Qed.

  Theorem overread_bv W M : WellAnchored U W -> Overread W M -> BoundaryViolation (Hop W M).
  Proof.
    intros WA (m & w & u & Im & Iw & A & Fu & Nu). left. intros SI. destruct (SI m Im) as (w' & Iw' & A' & F').
    assert (E : w = w') by (apply (WA w w' Iw Iw'); congruence). subst w'. exact (Nu (F' u Fu)).
  Qed.

  Theorem dupread_bv W M : DupRead M -> BoundaryViolation (Hop W M).
  Proof. intros (j & k & a & b & Ej & Ek & A & N). right. intros X. exact (N (X j k a b Ej Ek A)). Qed.

  (** ** DA67 *)
  Theorem bv_readings (LEM : forall P : Prop, P \/ ~ P) W M :
    BoundaryViolation (Hop W M) -> Hidden W M \/ Overread W M \/ DupRead M.
  Proof.
    intros [N|N].
    - destruct (LEM (Hidden W M)) as [H|NH]; [left; exact H|].
      destruct (LEM (Overread W M)) as [O|NO]; [right; left; exact O|].
      exfalso. apply N. intros m Im.
      destruct (LEM (exists w, In w W /\ r_anchor m = w_anchor w)) as [(w & Iw & A)|NA].
      + exists w. split; [exact Iw|]. split; [exact A|]. intros u Fu.
        destruct (LEM (w_foot w u)) as [Y|Nu]; [exact Y|]. exfalso. apply NO. exists m, w, u. auto.
      + exfalso. apply NH. exists m. split; [exact Im|]. intros w Iw A. apply NA. eauto.
    - destruct (LEM (DupRead M)) as [D|ND]; [right; right; exact D|].
      exfalso. apply N. intros j k a b Ej Ek A. destruct (Nat.eq_dec j k) as [E|NE]; [exact E|].
      exfalso. apply ND. exists j, k, a, b. auto.
  Qed.

  Theorem bv_iff_readings (LEM : forall P : Prop, P \/ ~ P) W M : WellAnchored U W ->
    (BoundaryViolation (Hop W M) <-> Hidden W M \/ Overread W M \/ DupRead M).
  Proof.
    intros WA. split; [exact (bv_readings LEM W M)|].
    intros [H|[O|D]]; [exact (hidden_bv W M H)|exact (overread_bv W M WA O)|exact (dupread_bv W M D)].
  Qed.

  (** ** DA74: per message, [Hidden] and [Overread] exclude each other,
      and an unowned message is one of the two. *)
  Definition HiddenAt (W : list (wmsg U)) (m : rmsg U) : Prop := forall w, In w W -> r_anchor m <> w_anchor w.
  Definition OverreadAt (W : list (wmsg U)) (m : rmsg U) : Prop :=
    exists w u, In w W /\ r_anchor m = w_anchor w /\ r_foot m u /\ ~ w_foot w u.

  Theorem hidden_overread_at W m : HiddenAt W m -> OverreadAt W m -> False.
  Proof. intros H (w & u & Iw & A & _). exact (H w Iw A). Qed.

  Theorem unowned_cases (LEM : forall P : Prop, P \/ ~ P) W m :
    ~ (exists w, In w W /\ Owns m w) -> HiddenAt W m \/ OverreadAt W m.
  Proof.
    intros N. destruct (LEM (exists w, In w W /\ r_anchor m = w_anchor w)) as [(w & Iw & A)|NA].
    - right. destruct (LEM (exists u, r_foot m u /\ ~ w_foot w u)) as [(u & Fu & Nu)|NU].
      + exists w, u. auto.
      + exfalso. apply N. exists w. split; [exact Iw|]. split; [exact A|]. intros u Fu.
        destruct (LEM (w_foot w u)) as [Y|Nu]; [exact Y|]. exfalso. apply NU. eauto.
    - left. intros w Iw A. apply NA. eauto.
  Qed.

  (** ** DA75: the two clauses of [BoundaryViolation] separately *)
  Theorem core_readings (LEM : forall P : Prop, P \/ ~ P) W M : WellAnchored U W ->
    (~ HopSI (Hop W M) <-> Hidden W M \/ Overread W M).
  Proof.
    intros WA. split.
    - intros N. destruct (bv_readings LEM W M (or_introl N)) as [H|[O|D]]; [left; exact H|right; exact O|].
      destruct (LEM (Hidden W M)) as [H|NH]; [left; exact H|]. destruct (LEM (Overread W M)) as [O|NO]; [right; exact O|].
      exfalso. apply N. intros m Im. destruct (LEM (exists w, In w W /\ Owns m w)) as [X|NX]; [exact X|].
      exfalso. destruct (unowned_cases LEM W m NX) as [Hm|(w & u & Iw & A & Fu & Nu)].
      + apply NH. exists m. auto.
      + apply NO. exists m, w, u. auto.
    - intros [(m & Im & N)|O]; [intros SI; destruct (SI m Im) as (w & Iw & A & _); exact (N w Iw A)|].
      destruct O as (m & w & u & Im & Iw & A & Fu & Nu). intros SI. destruct (SI m Im) as (w' & Iw' & A' & F').
      assert (E : w = w') by (apply (WA w w' Iw Iw'); congruence). subst w'. exact (Nu (F' u Fu)).
  Qed.

  Theorem ext_readings (LEM : forall P : Prop, P \/ ~ P) M : ~ Exclusive M <-> DupRead M.
  Proof.
    split.
    - intros N. destruct (LEM (DupRead M)) as [D|ND]; [exact D|]. exfalso. apply N. intros j k a b Ej Ek A.
      destruct (Nat.eq_dec j k) as [E|NE]; [exact E|]. exfalso. apply ND. exists j, k, a, b. auto.
    - intros (j & k & a & b & Ej & Ek & A & N) X. exact (N (X j k a b Ej Ek A)).
  Qed.

  Theorem hidden_at W M : Hidden W M <-> exists m, In m M /\ HiddenAt W m.
  Proof. reflexivity. Qed.

  Theorem overread_at W M : Overread W M <-> exists m, In m M /\ OverreadAt W m.
  Proof.
    split; [intros (m & w & u & Im & Iw & A & Fu & Nu); exists m; split; [exact Im|]; exists w, u; auto|].
    intros (m & Im & w & u & Iw & A & Fu & Nu). exists m, w, u. auto.
  Qed.
End Readings.

Arguments Hidden {U}. Arguments Overread {U}. Arguments DupRead {U}. Arguments HiddenAt {U}. Arguments OverreadAt {U}.

(** Witnesses on positions [0..9]; [w0] (SDGeneric) is the sent request [0..5). *)
Definition rm (a lo hi : nat) : rmsg nat := RM a (iv lo hi).

Lemma one_wa : WellAnchored nat [w0].
Proof. intros w w' [<-|[]] [<-|[]] _. reflexivity. Qed.

Theorem overread_needs_wa :
  Overread [WM 0 0 (iv 0 1); WM 1 0 (iv 0 2)] [rm 0 0 2] /\ ~ BoundaryViolation (Hop [WM 0 0 (iv 0 1); WM 1 0 (iv 0 2)] [rm 0 0 2]).
Proof.
  split.
  - exists (rm 0 0 2), (WM 0 0 (iv 0 1)), 1. split; [left; reflexivity|]. split; [left; reflexivity|].
    split; [reflexivity|]. split; [unfold rm, w0, iv; cbn; lia|unfold rm, w0, iv; cbn; lia].
  - intros [N|N].
    + apply N. intros m [<-|[]]. exists (WM 1 0 (iv 0 2)). split; [right; left; reflexivity|]. split; [reflexivity|]. auto.
    + apply N. intros [|[]] [|[]] a b Ej Ek _; cbn in Ej, Ek; try discriminate; reflexivity.
Qed.

Theorem hidden_only :
  Hidden [w0] [rm 2 2 5] /\ ~ Overread [w0] [rm 2 2 5] /\ ~ DupRead [rm 2 2 5].
Proof.
  split; [|split].
  - exists (rm 2 2 5). split; [left; reflexivity|]. intros w [<-|[]]. cbn. discriminate.
  - intros (m & w & u & [<-|[]] & [<-|[]] & A & _). discriminate A.
  - intros (j & k & a & b & Ej & Ek & _ & N). destruct j as [|[]], k as [|[]]; cbn in Ej, Ek; try discriminate; lia.
Qed.

Theorem overread_only :
  ~ Hidden [w0] [rm 0 0 6] /\ Overread [w0] [rm 0 0 6] /\ ~ DupRead [rm 0 0 6] /\
  BoundaryViolation (Hop [w0] [rm 0 0 6]).
Proof.
  assert (O : Overread [w0] [rm 0 0 6]).
  { exists (rm 0 0 6), w0, 5. split; [left; reflexivity|]. split; [left; reflexivity|]. split; [reflexivity|].
    split; [unfold rm, w0, iv; cbn; lia|unfold rm, w0, iv; cbn; lia]. }
  split; [|split; [exact O|split; [|exact (overread_bv nat _ _ one_wa O)]]].
  - intros (m & [<-|[]] & N). exact (N w0 (or_introl eq_refl) eq_refl).
  - intros (j & k & a & b & Ej & Ek & _ & N). destruct j as [|[]], k as [|[]]; cbn in Ej, Ek; try discriminate; lia.
Qed.

Theorem dupread_only :
  ~ Hidden [w0] [rm 0 0 5; rm 0 0 5] /\ ~ Overread [w0] [rm 0 0 5; rm 0 0 5] /\ DupRead [rm 0 0 5; rm 0 0 5] /\
  HopSI (Hop [w0] [rm 0 0 5; rm 0 0 5]) /\ BoundaryViolation (Hop [w0] [rm 0 0 5; rm 0 0 5]).
Proof.
  assert (D : DupRead [rm 0 0 5; rm 0 0 5]) by (exists 0, 1, (rm 0 0 5), (rm 0 0 5); cbn; auto).
  split; [|split; [|split; [exact D|split; [|exact (dupread_bv nat _ _ D)]]]].
  - intros (m & [<-|[<-|[]]] & N); exact (N w0 (or_introl eq_refl) eq_refl).
  - intros (m & w & u & [<-|[<-|[]]] & [<-|[]] & _ & Fu & Nu); exact (Nu Fu).
  - intros m [<-|[<-|[]]]; exists w0; (split; [left; reflexivity|]); (split; [reflexivity|]); auto.
Qed.

(** DA74: at the level of a hop the three are not mutually exclusive: one
    hop shows all three. *)
Theorem readings_overlap :
  Hidden [w0] [rm 2 2 5; rm 0 0 6; rm 0 0 6] /\ Overread [w0] [rm 2 2 5; rm 0 0 6; rm 0 0 6] /\
  DupRead [rm 2 2 5; rm 0 0 6; rm 0 0 6].
Proof.
  split; [|split].
  - exists (rm 2 2 5). split; [left; reflexivity|]. intros w [<-|[]]. cbn. discriminate.
  - exists (rm 0 0 6), w0, 5. split; [right; left; reflexivity|]. split; [left; reflexivity|]. split; [reflexivity|].
    split; [unfold rm, w0, iv; cbn; lia|unfold rm, w0, iv; cbn; lia].
  - exists 1, 2, (rm 0 0 6), (rm 0 0 6). cbn. auto.
Qed.
