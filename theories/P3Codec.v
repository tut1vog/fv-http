(** * P3-III-C1 (P361-P370): codec and protocol-translator Profiles

    The protocol-conversion components of ES, written as P3 objects and
    reusing the reference models already in the repository; nothing of
    HPACK, QPACK or the translation is re-implemented.

    - P363 [EncP]: an encoder ([ESXSync]'s [enc : Ex -> F -> Ex * bytes],
      the field-block codec parameter of [ESE2E.E2EContracts]) as a P3
      object over the inputs a legality predicate [Ok] admits.
    - P364 [DecP]: a decoder ([dec : D -> bytes -> option (D * F)]) as a
      P3 object that steps only on what it decodes.  [hpack_sp]: the
      stateful HPACK decoder of [Hpack] ([hdecode_st]); [hpack_sobs]: its
      observations are [Hpack.run_st] from the initial table;
      [hpack_profile_free]: two decoder profiles with the same maximal
      table size observe the same field lists.  The repository has no
      HPACK encoder, so the codec theorems are stated for the abstract
      codec and instantiated with [ESXSyncWitness]'s one-entry codec.
    - P365 [SyncOn]: ES321's synchronisation contract ([c_sy_init],
      [c_sy_step]) restricted to legal inputs; [es_sync]: the ES record's
      two fields give it with [Ok] = everything; [sync_reach]: every
      state the composite reaches is related.
    - P366 [codec_stepsim], [codec_identity], [codec_complete],
      [codec_eq]: under [SyncOn], [seq EncP DecP] is trace equivalent to
      the identity on legal inputs ([IdOk]), by a lockstep simulation
      whose relation couples the two component states.  The domain:
      legal inputs, related initial states, a functional decoder.
      [sync_init_needed]: with the decoder's initial state out of sync,
      identity fails ([hdec] reads a reference against its own table).
    - P367 [TransP]: the full-buffering translator (one complete HTTP/2
      message in, the checked HTTP/1.1 rendering out, or a local refusal:
      [DowngradeAgree.front_then_back_chk]'s translator) as a P3 object;
      [BackP b]: an HTTP/1.1 back end of profile [b] reading one request.
    - P368 [SemP], [trans_sem]: with the content-length recomputed from
      the DATA frames, the back end reads, for every profile, a request
      [req_sim]-equal to the HTTP/1.1 rendering of the HTTP/2 request the
      front end accepted ([DowngradeAgree.from_data_reads_one]).
    - P369 [trans_system]: [P3System.system_refines] instantiated with the
      monolithic front-then-back system, decomposed into translator and
      back end; together with [trans_sem] the system refines [SemP].
      [codec_not_product]: the codec identity is not an instance: no
      relation that is a product of a relation on encoder states and one
      on decoder states gives the lockstep simulation [sys_step] would
      produce, because synchronisation couples the two states.
    - P370 [P3CodecBaseline], [p3_codec_baseline].

    Model only.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun INVCore IPCompose P3Core P3Compose P3System.
From FvHttp Require Hpack H2Msg Downgrade H2Trans DowngradeAgree ESXSyncWitness.
Import ListNotations.

(** ** P363-P366: the abstract codec *)
Section Codec.
  Context {Ex D F : Type}.
  Variable enc : Ex -> F -> Ex * bytes.
  Variable dec : D -> bytes -> option (D * F).
  Variables (en0 : Ex) (d0 : D) (Ok : F -> Prop).

  Definition EncP : @SP F bytes := mkSP Ex (fun e => e = en0) (fun e f b e' => Ok f /\ enc e f = (e', b)).
  Definition DecP : @SP bytes F := mkSP D (fun d => d = d0) (fun d b f d' => dec d b = Some (d', f)).
  Definition IdOk : @SP F F := of_rel (fun x y => Ok x /\ x = y).

  Definition SyncOn (Sy : Ex -> D -> Prop) : Prop :=
    Sy en0 d0 /\
    forall e d f, Ok f -> Sy e d -> exists d', dec d (snd (enc e f)) = Some (d', f) /\ Sy (fst (enc e f)) d'.

  Theorem es_sync Sy :
    Sy en0 d0 -> (forall e d f, Sy e d -> exists d', dec d (snd (enc e f)) = Some (d', f) /\ Sy (fst (enc e f)) d') ->
    (forall f, Ok f) -> SyncOn Sy.
  Proof. intros H0 H1 _. split; [exact H0|intros e d f _; exact (H1 e d f)]. Qed.

  Lemma sync_step Sy e d f e' m d' o : SyncOn Sy -> Ok f -> Sy e d -> enc e f = (e', m) -> dec d m = Some (d', o) ->
    o = f /\ Sy e' d'.
  Proof.
    intros (_ & St) K S Ee Ed. destruct (St e d f K S) as (d'' & Dd & S').
    rewrite Ee in Dd, S'. cbn in Dd, S'. rewrite Ed in Dd. injection Dd as -> ->. split; [reflexivity|exact S'].
  Qed.

  Theorem codec_stepsim Sy : SyncOn Sy -> StepSim (seq EncP DecP) IdOk (fun s _ => Sy (fst s) (snd s)).
  Proof.
    intros Hs. split.
    - intros (e, d) (E1 & E2). cbn in E1, E2. subst e d. exists tt. split; [exact I|exact (proj1 Hs)].
    - intros (e, d) t f o (e', d') S (m & (K & Ee) & Ed). cbn in S, Ee, Ed |- *.
      destruct (sync_step Sy e d f e' m d' o Hs K S Ee Ed) as (-> & S'). exists tt. split; [split; [exact K|reflexivity]|exact S'].
  Qed.

  (** [seq EncP DecP] refines the identity on legal inputs. *)
  Theorem codec_identity Sy : SyncOn Sy -> SObsLe (seq EncP DecP) IdOk.
  Proof. intros Hs. exact (stepsim_sobs _ _ _ (codec_stepsim Sy Hs)). Qed.

  (** Every sequence of legal inputs goes through. *)
  Theorem codec_complete Sy : SyncOn Sy -> SObsLe IdOk (seq EncP DecP).
  Proof.
    intros Hs xs os O. apply of_rel_sobs in O. exists (en0, d0). split; [split; reflexivity|].
    assert (G : forall e d, Sy e d -> SRun (seq EncP DecP) (e, d) xs os).
    { induction O as [|f o xs os (K & <-) _ IH]; intros e d S; [constructor|].
      destruct (proj2 Hs e d f K S) as (d' & Dd & S').
      apply (SCons (seq EncP DecP) (e, d) f f (fst (enc e f), d')); [|exact (IH _ _ S')].
      exists (snd (enc e f)). split; [split; [exact K|cbn; apply surjective_pairing]|exact Dd]. }
    exact (G _ _ (proj1 Hs)).
  Qed.

  Theorem codec_eq Sy : SyncOn Sy -> SObsEq (seq EncP DecP) IdOk.
  Proof. intros Hs. split; [exact (codec_identity Sy Hs)|exact (codec_complete Sy Hs)]. Qed.

  (** Every state the composite reaches is related. *)
  Lemma sync_runto Sy s xs os s' : SyncOn Sy -> Sy (fst s) (snd s) -> SRunTo (seq EncP DecP) s xs os s' ->
    Sy (fst s') (snd s').
  Proof.
    intros Hs S R. revert S.
    induction R as [s|s x o s' xs os s'' (m & (K & Ee) & Ed) _ IH]; intros S; [exact S|apply IH].
    destruct s as (e, d), s' as (e', d'). exact (proj2 (sync_step Sy e d x e' m d' o Hs K S Ee Ed)).
  Qed.

  Theorem sync_reach Sy s xs os s' : SyncOn Sy -> sp_init (seq EncP DecP) s -> SRunTo (seq EncP DecP) s xs os s' ->
    Sy (fst s') (snd s').
  Proof.
    intros Hs (E1 & E2) R. apply (sync_runto Sy s xs os s' Hs); [|exact R].
    destruct s as (e, d). cbn in E1, E2 |- *. subst e d. exact (proj1 Hs).
  Qed.
End Codec.

(** ** P365: synchronisation from independent component contracts

    A shared reference semantics for the compression state: a type [T] of
    table contents, an interpretation [interp] of bytes against a table
    and an update [upd] after a field block.  Each end is checked against
    it on its own, through an abstraction of its state ([ae], [ad]):
    neither contract mentions the other end.  [sync_of_components]: the
    two contracts and agreeing initial tables give [SyncOn] with
    [Sy e d := ae e = ad d]; [es_fields_of_sync]: [SyncOn] gives ES's two
    fields exactly when legality covers every field block. *)
Section Components.
  Context {Ex D F T : Type}.
  Variable enc : Ex -> F -> Ex * bytes.
  Variable dec : D -> bytes -> option (D * F).
  Variables (en0 : Ex) (d0 : D) (Ok : F -> Prop).
  Variables (interp : T -> bytes -> option F) (upd : T -> F -> T).
  Variables (ae : Ex -> T) (ad : D -> T).

  Definition EncContract : Prop :=
    forall e f, Ok f -> interp (ae e) (snd (enc e f)) = Some f /\ ae (fst (enc e f)) = upd (ae e) f.
  Definition DecContract : Prop :=
    forall d b f, interp (ad d) b = Some f -> exists d', dec d b = Some (d', f) /\ ad d' = upd (ad d) f.
  Definition InitAgree : Prop := ae en0 = ad d0.
  Definition SyAbs (e : Ex) (d : D) : Prop := ae e = ad d.

  Theorem sync_of_components : EncContract -> DecContract -> InitAgree -> SyncOn enc dec en0 d0 Ok SyAbs.
  Proof.
    intros He Hd H0. split; [exact H0|]. intros e d f K S. destruct (He e f K) as (I1 & U1).
    unfold SyAbs in S. rewrite S in I1. destruct (Hd d _ f I1) as (d' & Dd & U2).
    exists d'. split; [exact Dd|]. unfold SyAbs. rewrite U1, U2, S. reflexivity.
  Qed.
End Components.

Theorem es_fields_of_sync {Ex D F} enc dec (en0 : Ex) (d0 : D) (Ok : F -> Prop) Sy :
  SyncOn enc dec en0 d0 Ok Sy -> (forall f, Ok f) ->
  Sy en0 d0 /\ (forall e d f, Sy e d -> exists d', dec d (snd (enc e f)) = Some (d', f) /\ Sy (fst (enc e f)) d').
Proof. intros (H0 & H1) K. split; [exact H0|intros e d f; exact (H1 e d f (K f))]. Qed.

(** ** The one-entry codec of [ESXSyncWitness] *)
Definition hfs1 : list field := [].
Definition hfs2 : list field := [([Byte.x61], [Byte.x62])].

Theorem witness_codec_eq :
  SObsEq (seq (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP ESXSyncWitness.hdec None))
         (IdOk (fun (_ : list field) => True)).
Proof.
  apply (codec_eq _ _ _ _ _ ESXSyncWitness.hsy). split; [exact ESXSyncWitness.hsy_init|].
  intros e d f _ S. exact (ESXSyncWitness.hsy_step e d f S).
Qed.

(** The same codec, synchronised from its two component contracts
    against the one-entry table semantics. *)
Definition hinterp (t : option (list field)) (b : bytes) : option (list field) := option_map snd (ESXSyncWitness.hdec t b).
Definition hupd (_ : option (list field)) (fs : list field) : option (list field) := Some fs.

Lemma hdec_shape d b d' fs : ESXSyncWitness.hdec d b = Some (d', fs) -> d' = Some fs.
Proof.
  unfold ESXSyncWitness.hdec. destruct b as [|x b]; [discriminate|].
  destruct x; try discriminate.
  - destruct b; [|discriminate]. destruct d; [|discriminate]. intros E; injection E as <- <-. reflexivity.
  - destruct (ESXSyncWitness.pfs _ b) as [(fs', [|])|]; try discriminate. intros E; injection E as <- <-. reflexivity.
Qed.

Theorem witness_components :
  EncContract ESXSyncWitness.henc (fun _ => True) hinterp hupd (fun e => e) /\
  DecContract ESXSyncWitness.hdec hinterp hupd (fun d => d) /\
  InitAgree (@None (list field)) (@None (list field)) (fun e => e) (fun d => d) /\
  SyncOn ESXSyncWitness.henc ESXSyncWitness.hdec None None (fun _ => True) (SyAbs (fun e => e) (fun d => d)).
Proof.
  assert (He : EncContract ESXSyncWitness.henc (fun _ => True) hinterp hupd (fun e => e)).
  { intros e f _. destruct (ESXSyncWitness.hsy_step e e f eq_refl) as (d' & Dd & S).
    unfold hinterp. rewrite Dd. split; [reflexivity|]. unfold ESXSyncWitness.hsy in S. rewrite S.
    exact (hdec_shape _ _ _ _ Dd). }
  assert (Hd : DecContract ESXSyncWitness.hdec hinterp hupd (fun d => d)).
  { intros d b f I. unfold hinterp in I. destruct (ESXSyncWitness.hdec d b) as [(d', f')|] eqn:E; [|discriminate].
    cbn in I. injection I as <-. exists d'. split; [reflexivity|exact (hdec_shape _ _ _ _ E)]. }
  split; [exact He|]. split; [exact Hd|]. split; [reflexivity|].
  exact (sync_of_components _ _ _ _ _ _ _ _ _ He Hd eq_refl).
Qed.

(** The decoder's initial state out of sync with the encoder's: the
    encoder believes the decoder holds [hfs1] and sends a reference; the
    decoder holds [hfs2]. *)
Theorem sync_init_needed :
  SObs (seq (EncP ESXSyncWitness.henc (Some hfs1) (fun _ => True)) (DecP ESXSyncWitness.hdec (Some hfs2))) [hfs1] [hfs2] /\
  ~ SObsLe (seq (EncP ESXSyncWitness.henc (Some hfs1) (fun _ => True)) (DecP ESXSyncWitness.hdec (Some hfs2)))
           (IdOk (fun (_ : list field) => True)).
Proof.
  assert (O : SObs (seq (EncP ESXSyncWitness.henc (Some hfs1) (fun _ => True)) (DecP ESXSyncWitness.hdec (Some hfs2))) [hfs1] [hfs2]).
  { exists (Some hfs1, Some hfs2). split; [split; reflexivity|].
    apply (SCons (seq (EncP ESXSyncWitness.henc (Some hfs1) (fun _ => True)) (DecP ESXSyncWitness.hdec (Some hfs2)))
             (Some hfs1, Some hfs2) hfs1 hfs2 (Some hfs1, Some hfs2)); [|constructor].
    exists [Byte.x02]. split; [split; [exact I|reflexivity]|reflexivity]. }
  split; [exact O|]. intros H. apply H, of_rel_sobs in O. inversion O as [|a b l l' (_ & E)]. discriminate E.
Qed.

(** ** P369 (negative part): the codec identity needs a coupled relation *)
Theorem codec_not_product (R1 : option (list field) -> Prop) (R2 : option (list field) -> Prop) :
  ~ StepSim (seq (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP ESXSyncWitness.hdec None))
            (IdOk (fun (_ : list field) => True)) (fun s _ => R1 (fst s) /\ R2 (snd s)).
Proof.
  intros (Hi & Hs).
  destruct (Hi (None, None) (conj eq_refl eq_refl)) as (t & _ & R0 & R0').
  assert (Lit : forall fs, exists t', sp_step (IdOk (fun (_ : list field) => True)) t fs fs t' /\ R1 (Some fs) /\ R2 (Some fs)).
  { intros fs. destruct (Hs (None, None) t fs fs (Some fs, Some fs) (conj R0 R0')) as (t' & St & A & B).
    - exists (Byte.x03 :: ESXSyncWitness.sfs fs). split; [split; [exact I|reflexivity]|exact (ESXSyncWitness.hdec_lit None fs)].
    - exists t'. split; [exact St|split; assumption]. }
  destruct (Lit hfs1) as (_ & _ & A1 & _). destruct (Lit hfs2) as (_ & _ & _ & B2).
  destruct (Hs (Some hfs1, Some hfs2) t hfs1 hfs2 (Some hfs1, Some hfs2) (conj A1 B2)) as (t' & (_ & E) & _).
  - exists [Byte.x02]. split; [split; [exact I|reflexivity]|reflexivity].
  - discriminate E.
Qed.

(** ** P364: the HPACK decoder *)
Definition hpack_sp (p : Hpack.hprofile) : @SP bytes (list field) :=
  mkSP Hpack.hstate (fun st => st = Hpack.hstate0 p) (fun st x fs st' => Hpack.hdecode_st p st x = Some (fs, st')).

Lemma hpack_srun p st xs fss : SRun (hpack_sp p) st xs fss <-> exists st', Hpack.run_st p st xs = Some (fss, st').
Proof.
  split.
  - induction 1 as [st|st x fs st' xs fss St _ (st'' & IH)]; [exists st; reflexivity|].
    exists st''. cbn [Hpack.run_st]. cbn in St. rewrite St, IH. reflexivity.
  - revert st fss. induction xs as [|x xs IH]; intros st fss (st' & E).
    + cbn in E. injection E as <- _. constructor.
    + cbn [Hpack.run_st] in E. destruct (Hpack.hdecode_st p st x) as [(fs, st1)|] eqn:D; [|discriminate].
      destruct (Hpack.run_st p st1 xs) as [(rest, st2)|] eqn:R; [|discriminate]. injection E as <- _.
      exact (SCons (hpack_sp p) st x fs st1 xs rest D (IH _ _ (ex_intro _ st2 R))).
Qed.

Theorem hpack_sobs p xs fss : SObs (hpack_sp p) xs fss <-> exists st, Hpack.run_st p (Hpack.hstate0 p) xs = Some (fss, st).
Proof.
  split.
  - intros (st & E & R). cbn in E. subst st. exact (proj1 (hpack_srun _ _ _ _) R).
  - intros H. exists (Hpack.hstate0 p). split; [reflexivity|exact (proj2 (hpack_srun _ _ _ _) H)].
Qed.

Theorem hpack_profile_free p1 p2 xs a b : Hpack.hp_max p1 = Hpack.hp_max p2 ->
  SObs (hpack_sp p1) xs a -> SObs (hpack_sp p2) xs b -> a = b.
Proof.
  intros M O1 O2. apply hpack_sobs in O1, O2. destruct O1 as (s1 & R1), O2 as (s2 & R2).
  unfold Hpack.hstate0 in R1, R2. rewrite M in R1.
  pose proof (Hpack.run_st_profile_free p1 p2 _ xs _ _ R1 R2) as E. injection E as E _. exact E.
Qed.

(** ** P367, P368: the full-buffering translator *)
Definition msg : Type := (list field * list bytes * list field)%type.

Definition trchk (p : H2Msg.mprofile) (t : H2Trans.tprofile) (m : msg) : option bytes :=
  let '(fs, data, tr) := m in
  match H2Msg.accept p fs data tr with
  | Some q => if DowngradeAgree.h1_ok t q then Some (H2Trans.serialize t q) else None
  | None => None
  end.

Definition rd (b : Profile) (w : option bytes) : option request :=
  match w with
  | Some x => match spec b x with OAccept r [] _ => Some r | _ => None end
  | None => None
  end.

Definition TransP p t : @SP msg (option bytes) := of_rel (fun m o => o = trchk p t m).
Definition BackP (b : Profile) : @SP (option bytes) (option request) := of_rel (fun w o => o = rd b w).

(** The translator's component contract: refuse, or write the HTTP/1.1
    rendering of the accepted request when it is clean. *)
Definition TrSpec p t : @SP msg (option bytes) :=
  of_rel (fun m o => o = None \/ exists q, H2Msg.accept p (fst (fst m)) (snd (fst m)) (snd m) = Some q /\
                                           DowngradeAgree.h1_ok t q = true /\ o = Some (H2Trans.serialize t q)).

(** The semantic reference: no request, or one equal up to SP runs to
    the HTTP/1.1 rendering of the HTTP/2 request the front end accepted. *)
Definition SemP p t : @SP msg (option request) :=
  of_rel (fun m o => o = None \/ exists q r, H2Msg.accept p (fst (fst m)) (snd (fst m)) (snd m) = Some q /\
                                             DowngradeAgree.h1_ok t q = true /\ o = Some r /\ req_sim (DowngradeAgree.h1_req t q) r).

Lemma trans_trspec p t : SObsLe (TransP p t) (TrSpec p t).
Proof.
  intros xs os O. apply of_rel_sobs in O. apply of_rel_sobs. induction O as [|((fs, data), tr) o xs os -> _ IH]; constructor; [|exact IH].
  cbn. destruct (H2Msg.accept p fs data tr) as [q|]; [|left; reflexivity].
  destruct (DowngradeAgree.h1_ok t q) eqn:K; [right; exists q; split; [reflexivity|split; [exact K|reflexivity]]|left; reflexivity].
Qed.

Theorem trspec_sem p t b : H2Trans.tp_body t = Downgrade.BfClFromData -> SObsLe (seq (TrSpec p t) (BackP b)) (SemP p t).
Proof.
  intros Hb xs os O. apply seq_sobs in O. destruct O as (ms & O1 & O2). apply of_rel_sobs in O1, O2. apply of_rel_sobs.
  revert os O2. induction O1 as [|m w xs ms Hw _ IH]; intros os O2; inversion O2 as [|w' o ms' os' Eo F]; subst; constructor.
  - destruct Hw as [->|(q & A & K & ->)]; [left; reflexivity|]. right.
    destruct (DowngradeAgree.from_data_reads_one b t q [] Hb K) as (r & E & Sim).
    rewrite app_nil_r in E. exists q, r. split; [exact A|split; [exact K|split; [cbn; rewrite E; reflexivity|exact Sim]]].
  - exact (IH _ F).
Qed.

Theorem trans_sem p t b : H2Trans.tp_body t = Downgrade.BfClFromData -> SObsLe (seq (TransP p t) (BackP b)) (SemP p t).
Proof.
  intros Hb xs os O. apply (trspec_sem p t b Hb). exact (seq_mono _ _ _ _ (trans_trspec p t) (fun _ _ O' => O') _ _ O).
Qed.

(** ** P369: [system_refines] on the front-then-back system *)
Definition FtbP p t b : @SP msg (option request) := of_rel (fun m o => o = rd b (trchk p t m)).

Definition ftb_dec p t b : SDecomp (FtbP p t b) (TransP p t) (BackP b).
Proof.
  refine (mkDec (FtbP p t b) (TransP p t) (BackP b) (fun _ => tt) (fun _ => tt) _ _).
  - intros; split; exact I.
  - intros s m o s' E. exists (trchk p t m). split; [reflexivity|exact E].
Defined.

Theorem trans_system p t b : H2Trans.tp_body t = Downgrade.BfClFromData ->
  Refines KTrace (FtbP p t b) (seq (TrSpec p t) (BackP b)) /\ SObsLe (FtbP p t b) (SemP p t).
Proof.
  intros Hb.
  assert (H : Refines KTrace (FtbP p t b) (seq (TrSpec p t) (BackP b))).
  { exact (system_refines KTrace KTrace _ _ _ _ _ (trans_trspec p t) (fun _ _ O => O) (ftb_dec p t b) I). }
  split; [exact H|]. intros xs os O. exact (trspec_sem p t b Hb _ _ (H _ _ O)).
Qed.

(** ** P370: summary *)
Definition P3CodecBaseline : Prop :=
  (forall (Ex D F T : Type) enc dec (en0 : Ex) (d0 : D) (Ok : F -> Prop) (interp : T -> bytes -> option F) upd ae ad,
     EncContract enc Ok interp upd ae -> DecContract dec interp upd ad -> InitAgree en0 d0 ae ad ->
     SyncOn enc dec en0 d0 Ok (SyAbs ae ad)) /\
  (forall (Ex D F : Type) enc dec (en0 : Ex) (d0 : D) (Ok : F -> Prop) Sy,
     SyncOn enc dec en0 d0 Ok Sy -> SObsEq (seq (EncP enc en0 Ok) (DecP dec d0)) (IdOk Ok)) /\
  (forall (Ex D F : Type) enc dec (en0 : Ex) (d0 : D) (Ok : F -> Prop) Sy,
     SyncOn enc dec en0 d0 Ok Sy -> StepSim (seq (EncP enc en0 Ok) (DecP dec d0)) (IdOk Ok) (fun s _ => Sy (fst s) (snd s))) /\
  SObsEq (seq (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP ESXSyncWitness.hdec None)) (IdOk (fun (_ : list field) => True)) /\
  (~ SObsLe (seq (EncP ESXSyncWitness.henc (Some hfs1) (fun _ => True)) (DecP ESXSyncWitness.hdec (Some hfs2)))
            (IdOk (fun (_ : list field) => True))) /\
  (forall R1 R2, ~ StepSim (seq (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP ESXSyncWitness.hdec None))
                           (IdOk (fun (_ : list field) => True)) (fun s _ => R1 (fst s) /\ R2 (snd s))) /\
  (forall p xs fss, SObs (hpack_sp p) xs fss <-> exists st, Hpack.run_st p (Hpack.hstate0 p) xs = Some (fss, st)) /\
  (forall p1 p2 xs a b, Hpack.hp_max p1 = Hpack.hp_max p2 -> SObs (hpack_sp p1) xs a -> SObs (hpack_sp p2) xs b -> a = b) /\
  (forall p t b, H2Trans.tp_body t = Downgrade.BfClFromData -> SObsLe (seq (TransP p t) (BackP b)) (SemP p t)) /\
  (forall p t b, H2Trans.tp_body t = Downgrade.BfClFromData ->
     Refines KTrace (FtbP p t b) (seq (TrSpec p t) (BackP b)) /\ SObsLe (FtbP p t b) (SemP p t)).

Theorem p3_codec_baseline : P3CodecBaseline.
Proof.
  split; [intros Ex D F T enc dec en0 d0 Ok interp upd ae ad He Hd H0; exact (sync_of_components enc dec en0 d0 Ok interp upd ae ad He Hd H0)|].
  split; [intros; eapply codec_eq; eassumption|]. split; [intros; eapply codec_stepsim; eassumption|].
  split; [exact witness_codec_eq|]. split; [exact (proj2 sync_init_needed)|]. split; [exact codec_not_product|].
  split; [exact hpack_sobs|]. split; [exact hpack_profile_free|]. split; [exact trans_sem|]. exact trans_system.
Qed.
