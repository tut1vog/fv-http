(** * SD-II-VI (file UFinal): the v0.2 verdicts with their domain, and
      F301 in them

    Item 3 of the v0.2 freeze list.  [UObsD]'s verdicts read [UV02T.J21q]
    only through validity ([UCand2.TWFV]), conflict ([UCand2.TConflictV])
    and [UObsD.DDone] (hop B's reads, [finalB], [Disposed]); none of them
    reads hop B's completeness [pcomp], the only place [UV02U.J21u]
    differs.  So the verdicts are the same under [J21u] ([valid_u],
    [conf_u], [done_u]): F301 adds nothing to them, because [UObsD.DSafe]
    asks [DDone] in place of [TCompleteR] (F303).  V-C7 stays in the
    two-hop layer of [UV02U] ([UV02U.tsafe_u]).

    Item 6: the domain, stated ([UDomain]).  [UDomain]'s verdicts are
    SD-TR's [TRObs] verdicts ([safe_in_iff], [viol_in_iff]).  With the
    domain [TRHcc.FDom jobs] (the first round's executions of the jobs,
    final responses only) and the observation [TRBegun.new_view]:

    - [dsafe_in]: [UObsD.DSafe o] gives [SafeIn (FDom jobs) new_view] for
      "right and settled";
    - [dviol_in]: with [TRVerdict.Plain_names], [UObsD.DViol o] gives
      [ViolIn (FDom jobs) new_view] for "right";
    - [dgap_domain]: a Gap of this domain is a Gap of [UDomain] or a
      pending execution: no predicate of the observation decides
      "right and settled" where [UDomain.GapIn] holds
      ([UDomain.gap_undecidable]). *)
From Stdlib Require Import List.
From FvHttp Require Import XTwo.
From FvHttp Require UDomain UObsD UV02T UV02U UCand2 TRObs TRHcc TRBegun TRVerdict TRSettle.

Set Default Goal Selector "!".

(** ** Item 3 *)
Theorem valid_u o : UCand2.TWFV UV02U.J21u (UObsD.od_cut o) <-> UObsD.DValid o.
Proof. reflexivity. Qed.
Theorem conf_u o : (UCand2.TConflictV UV02U.J21u (UObsD.od_cut o) \/ UObsD.DMis o) <-> UObsD.DConf o.
Proof. reflexivity. Qed.
Theorem done_u t v : In v (XOne.r (XOne.rsp (ob UV02U.J21u t))) <-> In v (XOne.r (XOne.rsp (ob UV02T.J21q t))).
Proof. reflexivity. Qed.
Theorem disposed_u t v : Disposed UV02U.J21u t v <-> Disposed UV02T.J21q t v.
Proof. reflexivity. Qed.

(** ** Item 6 *)
Section Same.
  Context {E O : Type} (D : E -> Prop) (see : E -> O).

  Theorem safe_in_iff (OK St : E -> Prop) o :
    UDomain.SafeIn see (fun e => OK e /\ St e) D o <-> TRObs.Safe D OK St see o.
  Proof.
    unfold UDomain.SafeIn, TRObs.Safe, TRObs.Some_, TRObs.Compat. split.
    - intros (X & H). split; [exact X|]. intros e (De & Oe). exact (H e De Oe).
    - intros (X & H). split; [exact X|]. intros e De Oe. exact (H e (conj De Oe)).
  Qed.

  Theorem viol_in_iff (OK : E -> Prop) o : UDomain.ViolIn see OK D o <-> TRObs.Viol D OK see o.
  Proof.
    unfold UDomain.ViolIn, TRObs.Viol, TRObs.Some_, TRObs.Compat. split.
    - intros (X & H). split; [exact X|]. intros e (De & Oe). exact (H e De Oe).
    - intros (X & H). split; [exact X|]. intros e De Oe. exact (H e (conj De Oe)).
  Qed.
End Same.

Theorem dsafe_in jobs o : TRObs.Some_ (TRHcc.FDom jobs) TRBegun.new_view o -> UObsD.DSafe o ->
  UDomain.SafeIn TRBegun.new_view (fun e => TRSettle.ok e /\ TRSettle.st e) (TRHcc.FDom jobs) o.
Proof. intros S Sf. apply safe_in_iff. exact (proj1 (TRVerdict.verdict_sound jobs o S) Sf). Qed.

Theorem dviol_in jobs o : TRObs.Some_ (TRHcc.FDom jobs) TRBegun.new_view o -> TRVerdict.Plain_names (UObsD.od_cut o) -> UObsD.DViol o ->
  UDomain.ViolIn TRBegun.new_view TRSettle.ok (TRHcc.FDom jobs) o.
Proof. intros S P V. apply viol_in_iff. exact (proj2 (TRVerdict.verdict_sound jobs o S) P V). Qed.

Theorem dgap_domain jobs o : UDomain.GapIn TRBegun.new_view (fun e => TRSettle.ok e /\ TRSettle.st e) (TRHcc.FDom jobs) o ->
  ~ exists J : UObsD.obsD -> Prop, forall e, TRHcc.FDom jobs e -> (J (TRBegun.new_view e) <-> TRSettle.ok e /\ TRSettle.st e).
Proof. apply UDomain.gap_undecidable. Qed.
