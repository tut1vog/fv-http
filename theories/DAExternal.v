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

    DA67 (sufficiency, SD to literature): [bv_readings]: under excluded
    middle, taken as a hypothesis (no axiom), every [BoundaryViolation]
    is one of the three.  [hidden_only], [overread_only],
    [dupread_only]: each occurs without the other two, so the three are
    separate fragments; in [dupread_only] the hop meets [HopSI].  So the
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
End Readings.

Arguments Hidden {U}. Arguments Overread {U}. Arguments DupRead {U}.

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
