(** * PES-III-C2-A (PES81-PES90): streaming contracts of [E2EContracts]

    The components are P3-III-C2-A's ([P3Stream]): a translator Profile
    and a validator Profile, with the reference objects [TrRef Tp] and
    [VRef hd bd fin] built from the ES parameters.

    - PES83 [pes83]: [c_mono] for every head and body, from observation
      inclusion in [TrRef Tp] and progress.  [pes83_hdet]: every
      head-determined translator meets these premises.
    - PES84 [pes84]: [c_prefix] on legal requests only ([PrefixL]);
      [pes84_all] the universal field when every request is legal;
      [pes84_pp] ES281's consequence.
    - PES85 [pes85]: [c_fin] for every success of [fin], from observation
      inclusion in [VRef] and [FinReal]; [pes85_ref_iff]: on [VRef]
      itself the premise is the field.
    - PES86 [pes86]: [c_iv] for every head and body, from observation
      inclusion in [VRef] and [iv] read off the validator.
    - PES87 [pes87]: [c_lim] is not determined by the four contracts.
    - PES88 [PrefixL], [pp_pr_on]: ES281 uses [PrefixC] only at legal
      requests; [pes88_prefix_strict]: the restriction is strictly
      weaker than the universal field.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes CompStream ESStream ESStreamLife.
From FvHttp Require Import P3Core P3Compose P3Stream.
Import ListNotations.

(** ** PES88: [PrefixC] on legal requests *)
Section Dom.
  Variables (H R T : Type) (hd : R -> H) (bd : R -> bytes) (fin : H -> bytes -> T -> option R).
  Variables (Tf : R -> bytes) (Tp : H -> bytes -> bytes).

  Definition PrefixL : Prop :=
    forall q b, Legal H R T fin q -> prefix b (bd q) -> prefix (Tp (hd q) b) (Tf q).

  Theorem prefixc_l : PrefixC H R hd bd Tf Tp -> PrefixL.
  Proof. intros P q b _ Pb. exact (P q b Pb). Qed.

  Theorem pp_pr_on h b : PrefixL -> FinC H R T hd bd fin -> Realizable H R T fin h b ->
    exists q, Legal H R T fin q /\ PComp H R hd bd h b q /\ prefix (Tp h b) (Tf q).
  Proof.
    intros Pc Fc (b' & t & q & Pb & F). destruct (Fc _ _ _ _ F) as (Hq & Bq).
    assert (L : Legal H R T fin q) by (exists h, b', t; exact F).
    exists q. split; [exact L|]. split; [split; [exact Hq|rewrite Bq; exact Pb]|].
    rewrite <- Hq. apply (Pc q b L). rewrite Bq. exact Pb.
  Qed.
End Dom.

(** A request the final validator never produces may break [PrefixC]
    while [PrefixL] holds. *)
Theorem pes88_prefix_strict :
  let fin := fun (_ : unit) (_ : bytes) (_ : unit) => @None bool in
  let Tf := fun (q : bool) => if q then @nil byte else [x00] in
  let Tp := fun (_ : unit) (b : bytes) => b in
  PrefixL unit bool unit (fun _ => tt) (fun _ => [x01]) fin Tf Tp /\
  ~ PrefixC unit bool (fun _ => tt) (fun _ => [x01]) Tf Tp.
Proof.
  intros fin Tf Tp. split.
  - intros q b (h & b' & t & F). discriminate F.
  - intros P. specialize (P true [x01] (prefix_refl _)). destruct P as (s & E). discriminate E.
Qed.

(** ** PES87: [c_lim] is a policy choice *)
Definition fin0 (_ : unit) (b : bytes) (_ : unit) : option unit := match b with [] => Some tt | _ => None end.
Definition Tf0 (_ : unit) : bytes := [x00].
Definition Tp0 (_ : unit) (_ : bytes) : bytes := [].
Definition iv0 (_ : unit) (b : bytes) : bool := match b with [] => true | _ => false end.

Theorem pes87 :
  Mono unit Tp0 /\ PrefixC unit unit (fun _ => tt) (fun _ => []) Tf0 Tp0 /\
  FinC unit unit unit (fun _ => tt) (fun _ => []) fin0 /\ IVSound unit unit unit fin0 iv0 /\
  LimC unit unit unit fin0 Tf0 (fun _ => 0) /\ ~ LimC unit unit unit fin0 Tf0 (fun _ => 1).
Proof.
  split; [intros h b b' _; apply prefix_refl|].
  split; [intros q b _; exists [x00]; reflexivity|].
  split; [intros h b t q F; destruct b; [destruct h, q; split; reflexivity|discriminate F]|].
  split; [intros h b I; destruct b; [|discriminate I]; exists [], tt, tt; split; [apply prefix_refl|destruct h; reflexivity]|].
  split; [intros h b t q _; cbn; lia|].
  intros L. specialize (L tt [] tt tt eq_refl). cbn in L. lia.
Qed.

(** ** PES83-PES86: the four streaming fields from P3-III-C2-A's Profiles

    The components are P3-III-C2-A's: a translator Profile [P] (one step
    per event, the bytes added at that step), a validator Profile [V]
    (continue / accept / reject / confirm).  The reference objects
    [P3Stream.TrRef Tp] and [P3Stream.VRef hd bd fin] are built from the
    ES parameters; a component meets its contract when its observations
    are among the reference's ([SObsLe], P3-III-B's [KTrace]).  The
    progress and realisation premises are existence properties of the
    component ([TProg], [TFullProg], [FinReal]) and the projection of
    ES's [iv] onto the validator. *)
Section Mig.
  Context {H R T : Type}.
  Variables (hd : R -> H) (bd : R -> bytes) (fin : H -> bytes -> T -> option R) (Tf : R -> bytes).
  Variables (Tp : H -> bytes -> bytes) (iv : H -> bytes -> bool).
  Variables (P : @SP (tin H T) bytes) (V : @SP (tin H T) (vd R)).

  (** PES83: [c_mono], for every head and body. *)
  Theorem pes83 : SObsLe P (TrRef Tp) -> TProg P -> Mono H Tp.
  Proof. intros Le Pg. exact (stream_mono P Tp (tsound_le P (TrRef Tp) Tp Le (trref_sound Tp)) Pg). Qed.

  (** PES84: [c_prefix] on legal requests only. *)
  Theorem pes84 : SObsLe P (TrRef Tp) -> TFullSound fin Tf P -> TFullProg fin P -> FinC H R T hd bd fin ->
    PrefixL H R T hd bd fin Tf Tp.
  Proof.
    intros Le Fs Fp Fc q b L Pb.
    exact (stream_prefix_legal hd bd fin Tf P Tp (tsound_le P (TrRef Tp) Tp Le (trref_sound Tp)) Fs Fp Fc q b L Pb).
  Qed.

  (** PES84, the universal field: only when every request is legal. *)
  Theorem pes84_all : (forall q, Legal H R T fin q) ->
    SObsLe P (TrRef Tp) -> TFullSound fin Tf P -> TFullProg fin P -> FinC H R T hd bd fin -> PrefixC H R hd bd Tf Tp.
  Proof.
    intros A Le Fs Fp Fc.
    exact (stream_prefixc hd bd fin Tf P Tp A (tsound_le P (TrRef Tp) Tp Le (trref_sound Tp)) Fs Fp Fc).
  Qed.

  (** PES84 + PES88: ES281's consequence from the components alone. *)
  Theorem pes84_pp h b : SObsLe P (TrRef Tp) -> TFullSound fin Tf P -> TFullProg fin P -> FinC H R T hd bd fin ->
    Realizable H R T fin h b -> exists q, Legal H R T fin q /\ PComp H R hd bd h b q /\ prefix (Tp h b) (Tf q).
  Proof. intros Le Fs Fp Fc. exact (pp_pr_on H R T hd bd fin Tf Tp h b (pes84 Le Fs Fp Fc) Fc). Qed.

  (** PES85: [c_fin], for every input. *)
  Lemma confkeep_le : SObsLe V (VRef hd bd fin) -> ConfKeep hd bd V.
  Proof. intros Le h ds t os q O. exact (vref_confkeep hd bd fin h ds t os q (Le _ _ O)). Qed.

  Theorem pes85 : SObsLe V (VRef hd bd fin) -> FinReal fin V -> FinC H R T hd bd fin.
  Proof. intros Le Rl. exact (fin_of_validator hd bd fin V (confkeep_le Le) Rl). Qed.

  (** PES86: [c_iv], for every head and body. *)
  Theorem pes86 : SObsLe V (VRef hd bd fin) -> (forall h b, iv h b = true -> IvOf V h b) -> IVSound H R T fin iv.
  Proof. intros Le I. exact (iv_sound fin V iv (vsound_le fin V _ Le (vref_sound hd bd fin)) I). Qed.
End Mig.

(** ** PES83, PES85: what the component premises add

    On the reference objects themselves the premises say the field again:
    [P3Stream.trref_prog_iff] ([TProg (TrRef Tp)] iff [Mono]) and
    [pes85_ref] with [pes85] ([FinReal] of [VRef] iff [FinC]).  The
    derivations are not renamings because other components meet the
    premises with no ES-level assumption: [pes83_hdet] for every
    head-determined translator. *)
Section Ref.
  Context {H R T : Type}.
  Variables (hd : R -> H) (bd : R -> bytes) (fin : H -> bytes -> T -> option R).

  Theorem pes83_hdet (hb : H -> bytes) :
    SObsLe (HDetTr (T := T) hb) (TrRef (fun h b => hb h ++ b)) /\ TProg (T := T) (HDetTr hb).
  Proof.
    split; [exact (stepsim_sobs _ _ _ (hdet_stepsim hb))|].
    intros h ds. exists (hb h :: ds). exists None. split; [reflexivity|].
    apply (SCons (HDetTr hb) _ _ _ (Some h)); [split; reflexivity|exact (hdet_data_run hb h ds)].
  Qed.

  Theorem pes85_ref : FinC H R T hd bd fin -> FinReal fin (VRef hd bd fin).
  Proof.
    intros Fc h b t q E. destruct (Fc _ _ _ _ E) as (Hh & Hb). exists [b], [VCont; VCont].
    split; [cbn; apply app_nil_r|]. exists (None, []). split; [reflexivity|]. cbn.
    apply (SCons (VRef hd bd fin) _ _ _ (Some h, [])); [split; [reflexivity|left; reflexivity]|].
    apply (SCons (VRef hd bd fin) _ _ _ (Some h, b)); [split; [reflexivity|left; reflexivity]|].
    apply (SCons (VRef hd bd fin) _ _ _ (Some h, b)); [split; [reflexivity|right; exists q; split; [reflexivity|]]|constructor].
    split; [exact Hh|rewrite Hb; reflexivity].
  Qed.

  Theorem pes85_ref_iff : FinReal fin (VRef hd bd fin) <-> FinC H R T hd bd fin.
  Proof. split; [exact (pes85 hd bd fin (VRef hd bd fin) (fun _ _ O => O))|exact pes85_ref]. Qed.
End Ref.
