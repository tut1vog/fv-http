(** * P3-III-C2-A (P381-P390): streaming translator and incremental validator components

    Component Profiles for streaming translation and incremental
    validation, independent of the ES-FINAL contract record.  The ES
    parameters ([ESStream]: [Tp], [Tf], [fin], [hd], [bd]; [ESStreamLife]:
    [iv]) appear only in the statements that derive the ES contracts
    ([ESStream.Mono], [ESStream.PrefixC], [ESStream.FinC],
    [ESStreamLife.IVSound]) from properties of the Profiles; no Profile
    has these contracts as fields.

    - P382 [tin]: input events (head, data chunk, end); a translator
      Profile is a [@SP tin bytes] whose output on each step is the bytes
      newly emitted (not the cumulative output); [Feed h ds]: the head and
      a chunking [ds] of the body.
    - P383, P384 [TrRef F]: the reference partial translator, whose state
      is the head and the body processed so far; [trref_run]: the
      cumulative output after processing [b] is [F h b]; [cum_prefix]:
      along one run the cumulative output only grows (every Profile);
      [TSound] (every partial cumulative output is [F h b]) and [TProg]
      (a run exists for every head and chunking) are kept apart;
      [stream_mono]: [TSound] and [TProg] give [ESStream.Mono];
      [mono_needs_prog]: [TSound] alone does not; [trref_prog_iff]: the
      reference translator has runs for every input exactly when [F] is
      monotone; [tsound_le]: soundness is inherited along trace
      refinement, progress is not ([prog_not_inherited]).
    - P385 [TFullSound], [TFullProg]: the complete, terminated
      observation equals the full-buffering translation [Tf q] for every
      legal end; [stream_prefix_legal]: with [ESStream.FinC], every
      partial output is a prefix of [Tf q] for every legal request [q]
      ([ESStream.PrefixC] restricted to [ESStreamLife.Legal]);
      [stream_prefixc]: the unrestricted contract when every request is
      legal.
    - P386 [vd]: verdicts (continue, accept, reject, final confirmation);
      [VRef]: the reference validator, which may always continue or
      reject and may accept only a realizable prefix; [IvOf V]: the
      prefixes [V] accepts on some run; [vref_sound], [vsound_le],
      [iv_sound]: [ESStreamLife.IVSound] for every [iv] implemented by a
      validator refining [VRef]; [vwait_sound], [ivfin_needs_existence]:
      a validator that never accepts is sound, so completeness
      ([ESStreamLife.IVFin]) needs a separate existence premise.
    - P387 [ConfKeep]: a final confirmation keeps the head and the body;
      [vref_confkeep]; [fin_of_validator]: [ConfKeep] and [FinReal]
      ([fin]'s successes are realized by the validator) give
      [ESStream.FinC]; [confkeep_not_finc]: [ConfKeep] alone does not.
    - P388 [Tag], [Lift], [Pipe]: the validator annotates each event,
      the translator runs on it and forwards the verdict; [SafeRef]: the
      system reference; [pipe_jinv]: equal tracked (head, body) is a
      [P3Joint.JointInv]; [pipe_jconf], [pipe_sobs]: the pipeline refines
      [SafeRef] through [P3Joint.joint_sobs]; [pipe_safe]: every output
      emitted with an accept verdict is, cumulatively, a prefix of the
      full translation of a legal request with the same head.
    - P389 [HDetTr]: a head-determined streaming translator;
      [hdet_stepsim], [hdet_stream]: it meets [TSound], [TProg],
      [TFullSound], [TFullProg]; [h2_stream]: the HTTP/2 to HTTP/1.1
      instance of [ESStreamH2] (verbatim content-length, trailers not
      merged), whose [Mono] and legal [PrefixC] now follow from the
      component Profile.
    - P390 [P3StreamBaseline], [p3_stream_baseline].

    Model only.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes P3Core P3Compose P3System P3Joint.
From FvHttp Require ESStream ESStreamLife ESStreamH2 H2Msg H2Trans Downgrade Spec.
Import ListNotations.

(** ** P382: events and verdicts *)
Inductive tin (H T : Type) : Type := THead (h : H) | TData (c : bytes) | TEnd (t : T).
Arguments THead {H T} h.
Arguments TData {H T} c.
Arguments TEnd {H T} t.

Inductive vd (R : Type) : Type := VCont | VAcc | VRej | VConf (q : R).
Arguments VCont {R}.
Arguments VAcc {R}.
Arguments VRej {R}.
Arguments VConf {R} q.

Lemma srun_nil_inv {I O} (P : @SP I O) s os : SRun P s [] os -> os = [].
Proof. intros Rn. inversion Rn. reflexivity. Qed.

Lemma srun_cons_inv {I O} (P : @SP I O) s x xs os : SRun P s (x :: xs) os ->
  exists o os' s', os = o :: os' /\ sp_step P s x o s' /\ SRun P s' xs os'.
Proof. intros Rn. inversion Rn; subst. eexists _, _, _. split; [reflexivity|split; eassumption]. Qed.

Lemma srun_nil_out {I O} (P : @SP I O) s xs : SRun P s xs [] -> xs = [].
Proof. intros Rn. inversion Rn. reflexivity. Qed.

Lemma srun_split {I O} (P : @SP I O) xs : forall s ys os, SRun P s (xs ++ ys) os ->
  exists os1 os2, os = os1 ++ os2 /\ SRun P s xs os1.
Proof.
  induction xs as [|x xs IH]; intros s ys os Rn.
  - exists [], os. split; [reflexivity|constructor].
  - destruct (srun_cons_inv P s x (xs ++ ys) os Rn) as (o & os' & s' & -> & St & R').
    destruct (IH _ _ _ R') as (os1 & os2 & -> & R1). exists (o :: os1), os2.
    split; [reflexivity|exact (SCons P s x o s' xs os1 St R1)].
Qed.

Section Stream.
  Context {H R T : Type}.
  Variables (hd : R -> H) (bd : R -> bytes) (fin : H -> bytes -> T -> option R) (Tf : R -> bytes).

  Definition Feed (h : H) (ds : list bytes) : list (tin H T) := THead h :: map TData ds.

  (** ** P383, P384: partial observations of a translator *)
  Definition PartOut (P : @SP (tin H T) bytes) (h : H) (b o : bytes) : Prop :=
    exists ds os, concat ds = b /\ SObs P (Feed h ds) os /\ concat os = o.
  Definition FullOut (P : @SP (tin H T) bytes) (h : H) (b : bytes) (t : T) (o : bytes) : Prop :=
    exists ds os, concat ds = b /\ SObs P (Feed h ds ++ [TEnd t]) os /\ concat os = o.

  (** Soundness of the partial output, and existence of runs. *)
  Definition TSound (P : @SP (tin H T) bytes) (F : H -> bytes -> bytes) : Prop :=
    forall h b o, PartOut P h b o -> o = F h b.
  Definition TProg (P : @SP (tin H T) bytes) : Prop := forall h ds, exists os, SObs P (Feed h ds) os.

  (** Along one run the cumulative output only grows: for every Profile,
      since a step emits the bytes it adds. *)
  Theorem cum_prefix (P : @SP (tin H T) bytes) xs ys os : SObs P (xs ++ ys) os ->
    exists os1, SObs P xs os1 /\ ESStream.prefix (concat os1) (concat os).
  Proof.
    intros (s & Is & Rn). destruct (srun_split P _ _ _ _ Rn) as (os1 & os2 & -> & R1).
    exists os1. split; [exists s; split; assumption|]. rewrite concat_app. apply ESStream.prefix_app.
  Qed.

  Theorem stream_mono P F : TSound P F -> TProg P -> ESStream.Mono H F.
  Proof.
    intros S Pg h b b' (c & ->). destruct (Pg h [b; c]) as (os & s & Is & R0).
    pose proof R0 as Rn. change (Feed h [b; c]) with (Feed h [b] ++ [@TData H T c]) in Rn.
    destruct (srun_split P _ _ _ _ Rn) as (os1 & os2 & -> & R1).
    assert (A : concat os1 = F h b).
    { apply S. exists [b], os1. split; [cbn; apply app_nil_r|split; [exists s; split; assumption|reflexivity]]. }
    assert (B : concat (os1 ++ os2) = F h (b ++ c)).
    { apply S. exists [b; c], (os1 ++ os2). split; [cbn; rewrite app_nil_r; reflexivity|split; [exists s; split; assumption|reflexivity]]. }
    rewrite <- B, <- A, concat_app. exists (concat os2). reflexivity.
  Qed.

  Theorem tsound_le P P' F : SObsLe P P' -> TSound P' F -> TSound P F.
  Proof.
    intros L S h b o (ds & os & E & O & C). apply S. exists ds, os. split; [exact E|split; [apply L; exact O|exact C]].
  Qed.

  (** The reference partial translator. *)
  Definition TrRef (F : H -> bytes -> bytes) : @SP (tin H T) bytes :=
    mkSP (option H * bytes) (fun s => s = (None, []))
      (fun s e o s' => match s, e with
        | (None, _), THead h => o = F h [] /\ s' = (Some h, [])
        | (Some h, b), TData c => F h (b ++ c) = F h b ++ o /\ s' = (Some h, b ++ c)
        | (Some h, b), TEnd _ => o = [] /\ s' = (Some h, b)
        | _, _ => False end).

  (** P384: the state holds the head and the body processed so far, and
      the cumulative output is [F] of them. *)
  Lemma trref_run F h ds : forall b os, SRun (TrRef F) (Some h, b) (map TData ds) os -> F h (b ++ concat ds) = F h b ++ concat os.
  Proof.
    induction ds as [|d ds IH]; intros b os Rn; cbn in Rn.
    - apply srun_nil_inv in Rn. subst os. cbn. rewrite !app_nil_r. reflexivity.
    - destruct (srun_cons_inv _ _ _ _ _ Rn) as (o & os' & s' & -> & St & R'). cbn in St. destruct St as (E & ->).
      specialize (IH _ _ R'). cbn. rewrite app_assoc, IH, E. symmetry. apply app_assoc.
  Qed.

  Theorem trref_sound F : TSound (TrRef F) F.
  Proof.
    intros h b o (ds & os & <- & (s & Is & Rn) & <-). cbn in Is. subst s. unfold Feed in Rn.
    destruct (srun_cons_inv _ _ _ _ _ Rn) as (o0 & os' & s' & -> & St & R'). cbn in St. destruct St as (-> & ->).
    pose proof (trref_run F h ds [] os' R') as E. cbn in E |- *. symmetry. exact E.
  Qed.

  Lemma trref_run_ex F (M : ESStream.Mono H F) h ds : forall b, exists os, SRun (TrRef F) (Some h, b) (map TData ds) os.
  Proof.
    induction ds as [|d ds IH]; intros b; [exists []; constructor|].
    destruct (M h b (b ++ d) (ESStream.prefix_app b d)) as (o & E). destruct (IH (b ++ d)) as (os & Rn).
    exists (o :: os). apply (SCons (TrRef F) _ _ _ (Some h, b ++ d)); [split; [exact E|reflexivity]|exact Rn].
  Qed.

  Theorem trref_prog_iff F : TProg (TrRef F) <-> ESStream.Mono H F.
  Proof.
    split; [intros Pg; exact (stream_mono _ _ (trref_sound F) Pg)|].
    intros M h ds. destruct (trref_run_ex F M h ds []) as (os & Rn). exists (F h [] :: os). exists (None, []).
    split; [reflexivity|]. apply (SCons (TrRef F) _ _ _ (Some h, [])); [split; reflexivity|exact Rn].
  Qed.

  (** ** P385: complete observations and the full-buffering translation *)
  Definition TFullSound (P : @SP (tin H T) bytes) : Prop :=
    forall h b t q o, fin h b t = Some q -> FullOut P h b t o -> o = Tf q.
  Definition TFullProg (P : @SP (tin H T) bytes) : Prop :=
    forall h ds t q, fin h (concat ds) t = Some q -> exists os, SObs P (Feed h ds ++ [TEnd t]) os.

  Theorem stream_prefix_legal P F : TSound P F -> TFullSound P -> TFullProg P -> ESStream.FinC H R T hd bd fin ->
    forall q b, ESStreamLife.Legal H R T fin q -> ESStream.prefix b (bd q) -> ESStream.prefix (F (hd q) b) (Tf q).
  Proof.
    intros S Fs Fp Fc q b (h & b0 & t & E) (c & Ec). destruct (Fc _ _ _ _ E) as (Hh & Hb).
    assert (E' : fin h (concat [b; c]) t = Some q) by (cbn; rewrite app_nil_r, <- Ec, Hb; exact E).
    destruct (Fp _ _ _ _ E') as (os & s & Is & R0).
    pose proof R0 as Rn. change (Feed h [b; c] ++ [TEnd t]) with (Feed h [b] ++ [@TData H T c; TEnd t]) in Rn.
    destruct (srun_split _ _ _ _ _ Rn) as (os1 & os2 & -> & R1).
    assert (A : concat os1 = F h b).
    { apply S. exists [b], os1. split; [cbn; apply app_nil_r|split; [exists s; split; assumption|reflexivity]]. }
    assert (B : concat (os1 ++ os2) = Tf q).
    { apply (Fs h (concat [b; c]) t q); [exact E'|]. exists [b; c], (os1 ++ os2).
      split; [reflexivity|split; [exists s; split; assumption|reflexivity]]. }
    rewrite Hh, <- A, <- B, concat_app. exists (concat os2). reflexivity.
  Qed.

  Theorem stream_prefixc P F : (forall q, ESStreamLife.Legal H R T fin q) ->
    TSound P F -> TFullSound P -> TFullProg P -> ESStream.FinC H R T hd bd fin -> ESStream.PrefixC H R hd bd Tf F.
  Proof. intros L S Fs Fp Fc q b Pr. exact (stream_prefix_legal P F S Fs Fp Fc q b (L q) Pr). Qed.

  (** ** P386: incremental validator *)
  Definition Realz (h : H) (b : bytes) : Prop := ESStreamLife.Realizable H R T fin h b.
  Definition VGuard (h : H) (b : bytes) (v : vd R) : Prop := v = VCont \/ v = VRej \/ (v = VAcc /\ Realz h b).

  Definition VRef : @SP (tin H T) (vd R) :=
    mkSP (option H * bytes) (fun s => s = (None, []))
      (fun s e v s' => match s, e with
        | (None, _), THead h => s' = (Some h, []) /\ VGuard h [] v
        | (Some h, b), TData c => s' = (Some h, b ++ c) /\ VGuard h (b ++ c) v
        | (Some h, b), TEnd _ => s' = (Some h, b) /\ (v = VRej \/ exists q, v = VConf q /\ hd q = h /\ bd q = b)
        | _, _ => False end).

  (** The prefixes a validator accepts on some run. *)
  Definition IvOf (V : @SP (tin H T) (vd R)) (h : H) (b : bytes) : Prop :=
    exists ds os, concat ds = b /\ SObs V (Feed h ds) (os ++ [VAcc]).
  Definition VSound (V : @SP (tin H T) (vd R)) : Prop := forall h b, IvOf V h b -> Realz h b.

  Lemma vref_run h ds : forall b os, SRun VRef (Some h, b) (map TData ds) (os ++ [VAcc]) -> Realz h (b ++ concat ds).
  Proof.
    induction ds as [|d ds IH]; intros b os Rn; cbn in Rn.
    - apply srun_nil_inv in Rn. destruct os; discriminate Rn.
    - destruct (srun_cons_inv _ _ _ _ _ Rn) as (v & os2 & s' & E & St & R'). cbn in St. destruct St as (-> & G).
      destruct os as [|v' os].
      + cbn in E. injection E as <- <-. destruct ds as [|d' ds]; cbn in R'.
        * destruct G as [G|[G|(_ & G)]]; [discriminate G|discriminate G|]. cbn. rewrite app_nil_r. exact G.
        * destruct (srun_cons_inv _ _ _ _ _ R') as (? & ? & ? & E' & _). discriminate E'.
      + cbn in E. injection E as <- <-. specialize (IH _ _ R'). cbn. rewrite app_assoc. exact IH.
  Qed.

  Theorem vref_sound : VSound VRef.
  Proof.
    intros h b (ds & os & <- & (s & Is & Rn)). cbn in Is. subst s. unfold Feed in Rn.
    destruct (srun_cons_inv _ _ _ _ _ Rn) as (v & os2 & s' & E & St & R'). cbn in St. destruct St as (-> & G).
    destruct os as [|v' os].
    - cbn in E. injection E as <- <-. destruct ds as [|d ds]; cbn in R'.
      + destruct G as [G|[G|(_ & G)]]; [discriminate G|discriminate G|exact G].
      + destruct (srun_cons_inv _ _ _ _ _ R') as (? & ? & ? & E' & _). discriminate E'.
    - cbn in E. injection E as <- <-. exact (vref_run h ds [] os R').
  Qed.

  Theorem vsound_le V V' : SObsLe V V' -> VSound V' -> VSound V.
  Proof. intros L S h b (ds & os & E & O). apply S. exists ds, os. split; [exact E|apply L; exact O]. Qed.

  Theorem iv_sound V (iv : H -> bytes -> bool) : VSound V -> (forall h b, iv h b = true -> IvOf V h b) ->
    ESStreamLife.IVSound H R T fin iv.
  Proof. intros S I h b E. exact (S h b (I h b E)). Qed.

  (** A validator that never accepts. *)
  Definition VWait : @SP (tin H T) (vd R) := mkSP unit (fun _ => True) (fun _ _ v _ => v = VCont \/ v = VRej).

  Lemma vwait_out s xs os : SRun VWait s xs os -> forall v, In v os -> v = VCont \/ v = VRej.
  Proof.
    induction 1 as [s|s x o s' xs os St _ IH]; intros v Iv; [destruct Iv|].
    destruct Iv as [<-|Iv]; [exact St|exact (IH v Iv)].
  Qed.

  Theorem vwait_never h b : ~ IvOf VWait h b.
  Proof.
    intros (ds & os & _ & (s & _ & Rn)). destruct (vwait_out _ _ _ Rn VAcc) as [E|E]; [|discriminate E|discriminate E].
    apply in_or_app. right. left. reflexivity.
  Qed.

  Theorem vwait_sound : VSound VWait.
  Proof. intros h b I. destruct (vwait_never h b I). Qed.

  Theorem ivfin_needs_existence (iv : H -> bytes -> bool) : (forall h b, iv h b = true -> IvOf VWait h b) ->
    (exists q, ESStreamLife.Legal H R T fin q) -> ~ ESStreamLife.IVFin H R T fin iv.
  Proof.
    intros I (q & h & b & t & E) F. apply (vwait_never h []), I. exact (F h b t q [] E (ESStream.prefix_nil b)).
  Qed.

  (** ** P387: final confirmation *)
  Definition ConfKeep (V : @SP (tin H T) (vd R)) : Prop :=
    forall h ds t os q, SObs V (Feed h ds ++ [TEnd t]) (os ++ [VConf q]) -> hd q = h /\ bd q = concat ds.
  Definition FinReal (V : @SP (tin H T) (vd R)) : Prop :=
    forall h b t q, fin h b t = Some q -> exists ds os, concat ds = b /\ SObs V (Feed h ds ++ [TEnd t]) (os ++ [VConf q]).

  Lemma vref_end_run h t q ds : forall b os, SRun VRef (Some h, b) (map TData ds ++ [TEnd t]) (os ++ [VConf q]) ->
    hd q = h /\ bd q = b ++ concat ds.
  Proof.
    induction ds as [|d ds IH]; intros b os Rn; cbn in Rn.
    - destruct (srun_cons_inv _ _ _ _ _ Rn) as (v & os2 & s' & E & St & R'). cbn in St. destruct St as (-> & G).
      apply srun_nil_inv in R'. subst os2. destruct os as [|v' os]; cbn in E.
      + injection E as <-. destruct G as [G|(q' & G & A & B)]; [discriminate G|]. injection G as ->.
        cbn. rewrite app_nil_r. split; assumption.
      + injection E as _ E. destruct os; discriminate E.
    - destruct (srun_cons_inv _ _ _ _ _ Rn) as (v & os2 & s' & E & St & R'). cbn in St. destruct St as (-> & _).
      destruct os as [|v' os]; cbn in E.
      + injection E as _ <-. apply srun_nil_out in R'. destruct ds; discriminate R'.
      + injection E as _ <-. destruct (IH _ _ R') as (A & B). split; [exact A|]. rewrite B. cbn. rewrite app_assoc. reflexivity.
  Qed.

  Theorem vref_confkeep : ConfKeep VRef.
  Proof.
    intros h ds t os q (s & Is & Rn). cbn in Is. subst s. cbn in Rn.
    destruct (srun_cons_inv _ _ _ _ _ Rn) as (v & os2 & s' & E & St & R'). cbn in St. destruct St as (-> & _).
    destruct os as [|v' os]; cbn in E.
    - injection E as _ <-. apply srun_nil_out in R'. destruct ds; discriminate R'.
    - injection E as _ <-. exact (vref_end_run h t q ds [] os R').
  Qed.

  Theorem fin_of_validator V : ConfKeep V -> FinReal V -> ESStream.FinC H R T hd bd fin.
  Proof. intros K Rl h b t q E. destruct (Rl _ _ _ _ E) as (ds & os & <- & O). exact (K h ds t os q O). Qed.

  (** ** P388: the validator and the translator in one pipeline *)
  Definition Tag (V : @SP (tin H T) (vd R)) : @SP (tin H T) (vd R * tin H T) :=
    mkSP (sp_st V) (sp_init V) (fun s e m s' => exists v, sp_step V s e v s' /\ m = (v, e)).
  Definition Lift (P : @SP (tin H T) bytes) : @SP (vd R * tin H T) (vd R * bytes) :=
    mkSP (sp_st P) (sp_init P) (fun s m o s' => exists c, sp_step P s (snd m) c s' /\ o = (fst m, c)).
  Definition Pipe (V : @SP (tin H T) (vd R)) (P : @SP (tin H T) bytes) : @SP (tin H T) (vd R * bytes) := seq (Tag V) (Lift P).

  Definition SafeRef (F : H -> bytes -> bytes) : @SP (tin H T) (vd R * bytes) :=
    mkSP (option H * bytes) (fun s => s = (None, []))
      (fun s e o s' => match s, e with
        | (None, _), THead h => s' = (Some h, []) /\ snd o = F h [] /\ VGuard h [] (fst o)
        | (Some h, b), TData c => s' = (Some h, b ++ c) /\ F h (b ++ c) = F h b ++ snd o /\ VGuard h (b ++ c) (fst o)
        | (Some h, b), TEnd _ => s' = (Some h, b) /\ snd o = [] /\
                                 (fst o = VRej \/ exists q, fst o = VConf q /\ hd q = h /\ bd q = b)
        | _, _ => False end).

  Theorem pipe_jinv F : JointInv (Tag VRef) (Lift (TrRef F)) (fun s1 s2 => s1 = s2).
  Proof.
    split.
    - intros t1 t2 I1 I2. cbn in I1, I2. congruence.
    - intros t1 t2 x m o t1' t2' <- (v & S1 & ->) (c & S2 & _). cbn in S2.
      destruct t1 as ([h|] & b), x as [h'|d|t]; cbn in S1, S2; try contradiction;
        destruct S1 as (-> & _), S2 as (_ & ->); reflexivity.
  Qed.

  Theorem pipe_jconf F : JConf (Tag VRef) (Lift (TrRef F)) (SafeRef F) (fun s1 s2 => s1 = s2) (fun s u => u = fst s).
  Proof.
    split.
    - intros t1 t2 I1 I2. exists t1. cbn in I1 |- *. split; [exact I1|reflexivity].
    - intros t1 t2 q x m o t1' t2' <- -> (v & S1 & ->) (c & S2 & ->). exists t1'. split; [|reflexivity]. cbn in S2 |- *.
      destruct t1 as ([h|] & b), x as [h'|d|t]; cbn in S1, S2 |- *; try contradiction;
        destruct S1 as (-> & G), S2 as (E & _); (split; [reflexivity|split; [exact E|exact G]]).
  Qed.

  Theorem pipe_sobs F : SObsLe (Pipe VRef (TrRef F)) (SafeRef F).
  Proof. exact (joint_sobs _ _ _ _ _ (pipe_jinv F) (pipe_jconf F)). Qed.

  Lemma saferef_run F h ds : forall b os, SRun (SafeRef F) (Some h, b) (map TData ds) os ->
    F h (b ++ concat ds) = F h b ++ concat (map snd os) /\
    (forall os' o, os = os' ++ [(VAcc, o)] -> Realz h (b ++ concat ds)).
  Proof.
    induction ds as [|d ds IH]; intros b os Rn; cbn in Rn.
    - apply srun_nil_inv in Rn. subst os. cbn. rewrite !app_nil_r. split; [reflexivity|].
      intros os' o E. destruct os'; discriminate E.
    - destruct (srun_cons_inv _ _ _ _ _ Rn) as (o & os2 & s' & -> & St & R'). cbn in St. destruct St as (-> & E & G).
      destruct (IH _ _ R') as (A & B). split.
      + cbn. rewrite app_assoc, A, E, <- app_assoc. reflexivity.
      + intros os' o' Eo. destruct os' as [|o1 os'].
        * cbn in Eo. injection Eo as E1 E2. subst o os2. destruct ds as [|d' ds]; cbn in R'.
          -- cbn in G. destruct G as [G|[G|(_ & G)]]; [discriminate G|discriminate G|]. cbn. rewrite app_nil_r. exact G.
          -- destruct (srun_cons_inv _ _ _ _ _ R') as (? & ? & ? & E' & _). discriminate E'.
        * cbn in Eo. injection Eo as E1 E2. subst o os2. change (concat (d :: ds)) with (d ++ concat ds). rewrite app_assoc. exact (B _ _ eq_refl).
  Qed.

  Theorem pipe_safe F h ds os o : ESStream.FinC H R T hd bd fin ->
    (forall q b, ESStreamLife.Legal H R T fin q -> ESStream.prefix b (bd q) -> ESStream.prefix (F (hd q) b) (Tf q)) ->
    SObs (Pipe VRef (TrRef F)) (Feed h ds) (os ++ [(VAcc, o)]) ->
    exists q, ESStreamLife.Legal H R T fin q /\ hd q = h /\ ESStream.prefix (concat (map snd (os ++ [(VAcc, o)]))) (Tf q).
  Proof.
    intros Fc Pc O. apply pipe_sobs in O. destruct O as (s & Is & Rn). cbn in Is. subst s. unfold Feed in Rn.
    destruct (srun_cons_inv _ _ _ _ _ Rn) as ((v0 & c0) & os2 & s' & E0 & St & R'). cbn in St. destruct St as (-> & E1 & G).
    destruct (saferef_run F h ds [] os2 R') as (A & B). cbn in A.
    assert (Cum : concat (map snd (os ++ [(VAcc, o)])) = F h (concat ds)) by (rewrite E0, A; cbn; rewrite E1; reflexivity).
    assert (Rz : Realz h (concat ds)).
    { destruct os as [|o1 os].
      - cbn in E0. injection E0 as Ea Eb. subst v0 os2. destruct ds as [|d ds]; cbn in R'.
        + destruct G as [G|[G|(_ & G)]]; [discriminate G|discriminate G|exact G].
        + destruct (srun_cons_inv _ _ _ _ _ R') as (? & ? & ? & E' & _). discriminate E'.
      - cbn in E0. injection E0 as Ea Eb. subst os2. exact (B _ _ eq_refl). }
    destruct Rz as (b' & t & q & Pr & Eq). destruct (Fc _ _ _ _ Eq) as (Hh & Hb). exists q.
    split; [exists h, b', t; exact Eq|]. split; [exact Hh|]. rewrite Cum, <- Hh. apply Pc; [exists h, b', t; exact Eq|]. rewrite Hb. exact Pr.
  Qed.

  (** ** P389: a head-determined streaming translator *)
  Definition HDetTr (hb : H -> bytes) : @SP (tin H T) bytes :=
    mkSP (option H) (fun s => s = None)
      (fun s e o s' => match s, e with
        | None, THead h => o = hb h /\ s' = Some h
        | Some h, TData c => o = c /\ s' = Some h
        | Some h, TEnd _ => o = [] /\ s' = Some h
        | _, _ => False end).

  Theorem hdet_stepsim hb : StepSim (HDetTr hb) (TrRef (fun h b => hb h ++ b))
    (fun s u => match s with None => u = (None, []) | Some h => exists b, u = (Some h, b) end).
  Proof.
    split.
    - intros s Is. cbn in Is. subst s. exists (None, []). split; reflexivity.
    - intros s u e o s' Rl St. destruct s as [h|], e as [h'|c|t]; cbn in St, Rl; try contradiction.
      + destruct St as (-> & ->). destruct Rl as (b & ->). exists (Some h, b ++ c).
        split; [split; [cbn; apply app_assoc|reflexivity]|exists (b ++ c); reflexivity].
      + destruct St as (-> & ->). destruct Rl as (b & ->). exists (Some h, b).
        split; [split; reflexivity|exists b; reflexivity].
      + destruct St as (-> & ->). subst u. exists (Some h', []).
        split; [split; [cbn; rewrite app_nil_r; reflexivity|reflexivity]|exists []; reflexivity].
  Qed.

  Lemma hdet_data_run hb h ds : SRun (HDetTr hb) (Some h) (map TData ds) ds.
  Proof. induction ds as [|d ds IH]; [constructor|]. apply (SCons (HDetTr hb) _ _ _ (Some h)); [split; reflexivity|exact IH]. Qed.

  Lemma hdet_end_run hb h t ds : SRun (HDetTr hb) (Some h) (map TData ds ++ [TEnd t]) (ds ++ [[]]).
  Proof.
    induction ds as [|d ds IH]; cbn.
    - apply (SCons (HDetTr hb) _ _ _ (Some h)); [split; reflexivity|constructor].
    - apply (SCons (HDetTr hb) _ _ _ (Some h)); [split; reflexivity|exact IH].
  Qed.

  Lemma hdet_end_out hb h t ds : forall os, SRun (HDetTr hb) (Some h) (map TData ds ++ [TEnd t]) os -> concat os = concat ds.
  Proof.
    induction ds as [|d ds IH]; intros os Rn; cbn in Rn.
    - destruct (srun_cons_inv _ _ _ _ _ Rn) as (o & os' & s' & -> & St & R'). cbn in St. destruct St as (-> & ->).
      apply srun_nil_inv in R'. subst os'. reflexivity.
    - destruct (srun_cons_inv _ _ _ _ _ Rn) as (o & os' & s' & -> & St & R'). cbn in St. destruct St as (-> & ->).
      cbn. rewrite (IH _ R'). reflexivity.
  Qed.

  Theorem hdet_stream hb : ESStream.HDet H R hd bd Tf hb -> ESStream.FinC H R T hd bd fin ->
    TSound (HDetTr hb) (fun h b => hb h ++ b) /\ TProg (HDetTr hb) /\ TFullSound (HDetTr hb) /\ TFullProg (HDetTr hb).
  Proof.
    intros Hd Fc. split; [exact (tsound_le _ _ _ (stepsim_sobs _ _ _ (hdet_stepsim hb)) (trref_sound _))|]. split; [|split].
    - intros h ds. exists (hb h :: ds). exists None. split; [reflexivity|].
      apply (SCons (HDetTr hb) _ _ _ (Some h)); [split; reflexivity|exact (hdet_data_run hb h ds)].
    - intros h b t q o E (ds & os & <- & (s & Is & Rn) & <-). cbn in Is. subst s. cbn in Rn.
      destruct (srun_cons_inv _ _ _ _ _ Rn) as (o0 & os' & s' & -> & St & R'). cbn in St. destruct St as (-> & ->).
      destruct (Fc _ _ _ _ E) as (Hh & Hb). cbn. rewrite (hdet_end_out hb h t ds os' R'), Hd, Hh, Hb. reflexivity.
    - intros h ds t q _. exists (hb h :: ds ++ [[]]). exists None. split; [reflexivity|].
      apply (SCons (HDetTr hb) _ _ _ (Some h)); [split; reflexivity|exact (hdet_end_run hb h t ds)].
  Qed.

  Theorem hdet_contracts hb : ESStream.HDet H R hd bd Tf hb -> ESStream.FinC H R T hd bd fin ->
    ESStream.Mono H (fun h b => hb h ++ b) /\
    (forall q b, ESStreamLife.Legal H R T fin q -> ESStream.prefix b (bd q) -> ESStream.prefix (hb (hd q) ++ b) (Tf q)).
  Proof.
    intros Hd Fc. destruct (hdet_stream hb Hd Fc) as (S & Pg & Fs & Fp). split; [exact (stream_mono _ _ S Pg)|].
    exact (stream_prefix_legal _ _ S Fs Fp Fc).
  Qed.
End Stream.

(** ** P383: progress cannot be dropped *)
(** A translator that reads one head and then stops. *)
Definition halt : @SP (tin unit unit) bytes :=
  mkSP bool (fun s => s = false) (fun s e o s' => s = false /\ e = THead tt /\ o = [Byte.x01] /\ s' = true).
Definition Fbad (_ : unit) (b : bytes) : bytes := match b with [] => [Byte.x01] | _ => [] end.

Lemma halt_no_data s d xs os : SRun halt s (TData d :: xs) os -> False.
Proof.
  intros Rn. destruct (srun_cons_inv _ _ _ _ _ Rn) as (o & os' & s' & _ & St & _). cbn in St.
  destruct St as (_ & E & _). discriminate E.
Qed.

(** Soundness of the partial output without progress: no monotonicity. *)
Theorem mono_needs_prog : TSound halt Fbad /\ ~ TProg halt /\ ~ ESStream.Mono unit Fbad.
Proof.
  split; [|split].
  - intros [] b o (ds & os & <- & (s & _ & Rn) & <-). unfold Feed in Rn.
    destruct (srun_cons_inv _ _ _ _ _ Rn) as (o0 & os' & s' & -> & St & R'). cbn in St. destruct St as (_ & _ & -> & _).
    destruct ds as [|d ds]; cbn in R'.
    + apply srun_nil_inv in R'. subst os'. reflexivity.
    + destruct (halt_no_data _ _ _ _ R').
  - intros Pg. destruct (Pg tt [[]]) as (os & s & _ & Rn). unfold Feed in Rn. cbn in Rn.
    destruct (srun_cons_inv _ _ _ _ _ Rn) as (o0 & os' & s' & _ & _ & R'). exact (halt_no_data _ _ _ _ R').
  - intros M. destruct (M tt [] [Byte.x00] (ESStream.prefix_nil _)) as (c & E). cbn in E. discriminate E.
Qed.

(** Soundness is inherited along trace refinement ([tsound_le]);
    progress is not: [halt] refines a reference translator that has
    runs on every input. *)
Definition Fone (_ : unit) (b : bytes) : bytes := Byte.x01 :: b.

Theorem prog_not_inherited :
  SObsLe halt (TrRef (T := unit) Fone) /\ TProg (TrRef (T := unit) Fone) /\ ~ TProg halt.
Proof.
  split; [|split].
  - apply (stepsim_sobs halt (TrRef (T := unit) Fone) (fun (s : bool) (u : option unit * bytes) => (s = false /\ u = (None, [])) \/ (s = true /\ u = (Some tt, [])))). split.
    + intros s Is. cbn in Is. subst s. exists (None, []). split; [reflexivity|left; split; reflexivity].
    + intros s u e o s' Rl St. cbn in St. destruct St as (-> & -> & -> & ->).
      destruct Rl as [(_ & ->)|(E & _)]; [|discriminate E].
      exists (Some tt, []). split; [split; reflexivity|right; split; reflexivity].
  - apply trref_prog_iff. intros h b b' (c & ->). exists c. reflexivity.
  - exact (proj1 (proj2 mono_needs_prog)).
Qed.

(** ** P387: content preservation of the validator does not constrain a
    [fin] it does not realize *)
Theorem confkeep_not_finc :
  ConfKeep (H := unit) (T := unit) (fun _ : unit => tt) (fun _ => [Byte.x00]) VWait /\
  ~ ESStream.FinC unit unit unit (fun _ => tt) (fun _ => [Byte.x00]) (fun _ _ _ => Some tt).
Proof.
  split.
  - intros h ds t os q (s & _ & Rn). destruct (vwait_out _ _ _ Rn (VConf q)) as [E|E]; [|discriminate E|discriminate E].
    apply in_or_app. right. left. reflexivity.
  - intros Fc. destruct (Fc tt [] tt tt eq_refl) as (_ & E). discriminate E.
Qed.

(** ** P389: the HTTP/2 to HTTP/1.1 instance *)
Theorem h2_stream t p : H2Trans.tp_body t = Downgrade.BfClVerbatim -> H2Trans.tp_trailers t <> Downgrade.TrMergeIfSafe ->
  TSound (T := list Spec.field) (HDetTr (ESStreamH2.hb t)) (ESStreamH2.Tp t) /\
  TProg (T := list Spec.field) (HDetTr (ESStreamH2.hb t)) /\
  TFullSound (ESStreamH2.fin p) (ESStreamH2.Tf t) (HDetTr (ESStreamH2.hb t)) /\
  TFullProg (ESStreamH2.fin p) (HDetTr (ESStreamH2.hb t)) /\
  ESStream.Mono H2Msg.h2req (ESStreamH2.Tp t) /\
  (forall q b, ESStreamLife.Legal H2Msg.h2req H2Msg.h2req (list Spec.field) (ESStreamH2.fin p) q ->
     ESStream.prefix b (H2Msg.q_body q) -> ESStream.prefix (ESStreamH2.Tp t (ESStreamH2.hd q) b) (ESStreamH2.Tf t q)).
Proof.
  intros Bv Tm. pose proof (ESStreamH2.hdet_verbatim t Bv Tm) as Hd. pose proof (ESStreamH2.fin_ok p) as Fc.
  destruct (hdet_stream ESStreamH2.hd H2Msg.q_body (ESStreamH2.fin p) (ESStreamH2.Tf t) (ESStreamH2.hb t) Hd Fc) as (S & Pg & Fs & Fp).
  destruct (hdet_contracts ESStreamH2.hd H2Msg.q_body (ESStreamH2.fin p) (ESStreamH2.Tf t) (ESStreamH2.hb t) Hd Fc) as (M & Pc).
  exact (conj S (conj Pg (conj Fs (conj Fp (conj M Pc))))).
Qed.

(** ** P390: summary *)
Definition P3StreamBaseline : Prop :=
  (forall (H T : Type) (P : @SP (tin H T) bytes) F, TSound P F -> TProg P -> ESStream.Mono H F) /\
  (TSound halt Fbad /\ ~ ESStream.Mono unit Fbad) /\
  (forall (H R T : Type) hd bd (fin : H -> bytes -> T -> option R) Tf (P : @SP (tin H T) bytes) F,
     TSound P F -> TFullSound fin Tf P -> TFullProg fin P -> ESStream.FinC H R T hd bd fin ->
     forall q b, ESStreamLife.Legal H R T fin q -> ESStream.prefix b (bd q) -> ESStream.prefix (F (hd q) b) (Tf q)) /\
  (forall (H R T : Type) hd bd (fin : H -> bytes -> T -> option R) V (iv : H -> bytes -> bool),
     SObsLe V (VRef (T := T) hd bd fin) -> (forall h b, iv h b = true -> IvOf V h b) -> ESStreamLife.IVSound H R T fin iv) /\
  (forall (H R T : Type) hd bd (fin : H -> bytes -> T -> option R) (V : @SP (tin H T) (vd R)),
     SObsLe V (VRef hd bd fin) -> FinReal fin V -> ESStream.FinC H R T hd bd fin) /\
  (forall (H R T : Type) hd bd (fin : H -> bytes -> T -> option R) Tf F h ds os o,
     ESStream.FinC H R T hd bd fin ->
     (forall q b, ESStreamLife.Legal H R T fin q -> ESStream.prefix b (bd q) -> ESStream.prefix (F (hd q) b) (Tf q)) ->
     SObs (Pipe (VRef hd bd fin) (TrRef F)) (Feed h ds) (os ++ [(VAcc, o)]) ->
     exists q, ESStreamLife.Legal H R T fin q /\ hd q = h /\ ESStream.prefix (concat (map snd (os ++ [(VAcc, o)]))) (Tf q)) /\
  (forall t p, H2Trans.tp_body t = Downgrade.BfClVerbatim -> H2Trans.tp_trailers t <> Downgrade.TrMergeIfSafe ->
     ESStream.Mono H2Msg.h2req (ESStreamH2.Tp t) /\
     (forall q b, ESStreamLife.Legal H2Msg.h2req H2Msg.h2req (list Spec.field) (ESStreamH2.fin p) q ->
        ESStream.prefix b (H2Msg.q_body q) -> ESStream.prefix (ESStreamH2.Tp t (ESStreamH2.hd q) b) (ESStreamH2.Tf t q))).

Theorem p3_stream_baseline : P3StreamBaseline.
Proof.
  split; [intros H T P F S Pg; exact (stream_mono P F S Pg)|].
  split; [exact (conj (proj1 mono_needs_prog) (proj2 (proj2 mono_needs_prog)))|].
  split; [intros H R T hd bd fin Tf P F S Fs Fp Fc; exact (stream_prefix_legal hd bd fin Tf P F S Fs Fp Fc)|].
  split; [intros H R T hd bd fin V iv L I; exact (iv_sound fin V iv (vsound_le fin V _ L (vref_sound hd bd fin)) I)|].
  split; [intros H R T hd bd fin V L Rl;
          exact (fin_of_validator hd bd fin V (fun h ds t os q O => vref_confkeep hd bd fin h ds t os q (L _ _ O)) Rl)|].
  split; [intros H R T hd bd fin Tf F h ds os o Fc Pc O; exact (pipe_safe hd bd fin Tf F h ds os o Fc Pc O)|].
  intros t p Bv Tm. destruct (h2_stream t p Bv Tm) as (_ & _ & _ & _ & M & Pc). exact (conj M Pc).
Qed.
