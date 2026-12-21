(** * PES-III-C1 (PES61-PES64, PES68): the codec fields of
    [E2EContracts] from P3-III-C1's codec Profiles.

    The codec objects are P3-III-C1's ([P3Codec.EncP], [P3Codec.DecP],
    [P3Codec.SyncOn], [P3Codec.EncContract], [P3Codec.DecContract]);
    nothing here redefines them.  [Tt] is the legality predicate that
    admits every field block, the ES case.

    - PES61 [pes61_sy_seq]: [c_sy_init] and [c_sy_step], as stated in
      [E2EContracts], are together equivalent to [SyncOn ... Tt Sy];
      [pes61_echo]: then the composite echoes every finite sequence;
      [pes61_http]: the [ESXSyncWitness] codec.
    - PES62 [ProjEnc], [ProjDec]: a Profile projects onto the ES codec
      parameters when an abstraction of its states maps its initial
      states to [en0] / [d0] and each step to the ES function's step.
      One-way: [pes62_enc_sobs], [pes62_dec_sobs] (soundness);
      [pes62_vacuous] (no totality); [pes62_nondet] (needs a function).
    - PES63 [pes63]: [c_sy_init] with [Sy := SyAbs ae ad] from two local
      facts, each end starting at the reference initial table [t0].
    - PES64 [pes64]: [c_sy_step], over every [list field], from the two
      component contracts with the encoder's contract over [Tt];
      [pes64_on]: over a legality predicate [Ok], the field restricted to
      [Ok]; [pes64_domain]: with [Ok] a strict subset, both component
      contracts and both initial facts hold and the full field fails;
      [pes64_fields]: both fields and the codec identity; [pes64_http]:
      the [ESXSyncWitness] codec, from [P3Codec.witness_components].
    - PES68 (codec part) [pes68_dec_trace], [pes68_enc_trace]: trace
      inclusion keeps the soundness projection; [pes68_echo_lost]:
      neither trace inclusion nor step simulation keeps the echo.

    No axiom. *)
From Stdlib Require Import List.
From Stdlib Require Strings.Byte.
From FvHttp Require Spec.
From FvHttp Require Import INVCore P3Core P3Compose P3Codec.
From FvHttp Require ESXSyncWitness.
Import ListNotations.

Local Abbreviation byte := Init.Byte.byte.
Local Abbreviation field := Spec.field.

Section Codec.
  Context {Ex D : Type}.

    Local Abbreviation Tt := (fun _ : list field => True).

  (** ** PES62: the projection of a Profile onto the ES parameters *)
  Definition ProjEnc (P : @SP (list field) (list byte)) (enc : Ex -> list field -> Ex * list byte) (en0 : Ex) : Prop :=
    exists a : sp_st P -> Ex,
      (forall s, sp_init P s -> a s = en0) /\
      (forall s fs b s', sp_step P s fs b s' -> enc (a s) fs = (a s', b)).

  Definition ProjDec (P : @SP (list byte) (list field)) (dec : D -> list byte -> option (D * list field)) (d0 : D) : Prop :=
    exists a : sp_st P -> D,
      (forall s, sp_init P s -> a s = d0) /\
      (forall s b fs s', sp_step P s b fs s' -> dec (a s) b = Some (a s', fs)).

  Theorem pes62_enc_canon enc en0 : ProjEnc (EncP enc en0 Tt) enc en0.
  Proof. exists (fun e => e). split; [intros s H; exact H | intros s fs b s' H; exact (proj2 H)]. Qed.

  Theorem pes62_dec_canon dec d0 : ProjDec (DecP dec d0) dec d0.
  Proof. exists (fun d => d). split; [intros s H; exact H | intros s b fs s' H; exact H]. Qed.

  (** The ES functions run along a sequence. *)
  Fixpoint encs (enc : Ex -> list field -> Ex * list byte) (e : Ex) (xs : list (list field)) : list (list byte) :=
    match xs with
    | [] => []
    | fs :: xs' => snd (enc e fs) :: encs enc (fst (enc e fs)) xs'
    end.

  Fixpoint decs (dec : D -> list byte -> option (D * list field)) (d : D) (bs : list (list byte)) : option (list (list field)) :=
    match bs with
    | [] => Some []
    | b :: bs' =>
        match dec d b with
        | Some (d', fs) => match decs dec d' bs' with Some r => Some (fs :: r) | None => None end
        | None => None
        end
    end.

  Lemma enc_srun P enc (a : sp_st P -> Ex) :
    (forall s fs b s', sp_step P s fs b s' -> enc (a s) fs = (a s', b)) ->
    forall s xs bs, SRun P s xs bs -> bs = encs enc (a s) xs.
  Proof.
    intros Ha s xs bs H. induction H as [s | s x o s' xs os Hs _ IH]; [reflexivity |].
    simpl. rewrite (Ha _ _ _ _ Hs). simpl. rewrite IH. reflexivity.
  Qed.

  Lemma dec_srun P dec (a : sp_st P -> D) :
    (forall s b fs s', sp_step P s b fs s' -> dec (a s) b = Some (a s', fs)) ->
    forall s bs xs, SRun P s bs xs -> decs dec (a s) bs = Some xs.
  Proof.
    intros Ha s bs xs H. induction H as [s | s x o s' xs os Hs _ IH]; [reflexivity |].
    simpl. rewrite (Ha _ _ _ _ Hs), IH. reflexivity.
  Qed.

  (** PES62, soundness: a projected encoder Profile observes only what
      the ES encoder computes from [en0]. *)
  Theorem pes62_enc_sobs P enc en0 xs bs : ProjEnc P enc en0 -> SObs P xs bs -> bs = encs enc en0 xs.
  Proof.
    intros [a [Hi Hs]] [s [Hs0 Hr]]. rewrite <- (Hi s Hs0). exact (enc_srun P enc a Hs s xs bs Hr).
  Qed.

  Theorem pes62_dec_sobs P dec d0 bs xs : ProjDec P dec d0 -> SObs P bs xs -> decs dec d0 bs = Some xs.
  Proof.
    intros [a [Hi Hs]] [s [Hs0 Hr]]. rewrite <- (Hi s Hs0). exact (dec_srun P dec a Hs s bs xs Hr).
  Qed.

  (** PES62, boundary: the projection gives no totality. *)
  Definition NoStep : @SP (list field) (list byte) := mkSP unit (fun _ => True) (fun _ _ _ _ => False).

  Theorem pes62_vacuous enc en0 : ProjEnc NoStep enc en0 /\ forall fs, ~ exists b s', sp_step NoStep tt fs b s'.
  Proof.
    split.
    - exists (fun _ => en0). split; [reflexivity | intros s fs b s' H; destruct H].
    - intros fs [b [s' H]]. exact H.
  Qed.

  (** PES62, boundary: a Profile that is not a function projects onto
      no encoder. *)
  Definition TwoEnc (b1 b2 : list byte) : @SP (list field) (list byte) :=
    mkSP unit (fun _ => True) (fun _ _ b _ => b = b1 \/ b = b2).

  Theorem pes62_nondet b1 b2 enc en0 : b1 <> b2 -> ~ ProjEnc (TwoEnc b1 b2) enc en0.
  Proof.
    intros Hne [a [_ Hs]].
    pose proof (Hs tt [] b1 tt (or_introl eq_refl)) as H1.
    pose proof (Hs tt [] b2 tt (or_intror eq_refl)) as H2.
    rewrite H1 in H2. injection H2 as H2. exact (Hne H2).
  Qed.

  (** ** PES61: the codec synchronisation pair as a P3 object

      With legality covering every field block, the two ES fields
      together are exactly P3-III-C1's [SyncOn] ([P3Codec.es_sync],
      [P3Codec.es_fields_of_sync]). *)
  Theorem pes61_sy_seq (enc : Ex -> list field -> Ex * list byte) (en0 : Ex) (dec : D -> list byte -> option (D * list field)) (d0 : D) (Sy : Ex -> D -> Prop) :
    (Sy en0 d0 /\
     forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d')
    <-> SyncOn enc dec en0 d0 Tt Sy.
  Proof.
    split.
    - intros [H0 Hs]. exact (es_sync enc dec en0 d0 Tt Sy H0 Hs (fun _ => I)).
    - intros H. exact (es_fields_of_sync enc dec en0 d0 Tt Sy H (fun _ => I)).
  Qed.

  (** Under it, the composite echoes every finite input sequence
      ([P3Codec.codec_complete]). *)
  Theorem pes61_echo (enc : Ex -> list field -> Ex * list byte) (en0 : Ex) (dec : D -> list byte -> option (D * list field)) (d0 : D) (Sy : Ex -> D -> Prop) :
    SyncOn enc dec en0 d0 Tt Sy -> forall xs, SObs (seq (EncP enc en0 Tt) (DecP dec d0)) xs xs.
  Proof.
    intros H xs. apply (codec_complete enc dec en0 d0 Tt Sy H). apply of_rel_sobs.
    induction xs as [| x xs IH]; constructor; [split; reflexivity | exact IH].
  Qed.
End Codec.

(** PES61 on the existing HTTP codec instance (one dynamic-table entry,
    [ESXSyncWitness]): its [c_sy_init], [c_sy_step] give the P3
    invariant, and the composite echoes every finite input sequence. *)
Theorem pes61_http :
  SyncOn ESXSyncWitness.henc ESXSyncWitness.hdec None None (fun _ : list field => True) ESXSyncWitness.hsy /\
  forall xs, SObs (seq (EncP ESXSyncWitness.henc None (fun _ : list field => True)) (DecP ESXSyncWitness.hdec None)) xs xs.
Proof.
  assert (H : SyncOn ESXSyncWitness.henc ESXSyncWitness.hdec None None (fun _ : list field => True) ESXSyncWitness.hsy).
  { apply pes61_sy_seq. split; [exact ESXSyncWitness.hsy_init | exact ESXSyncWitness.hsy_step]. }
  split; [exact H | exact (pes61_echo _ _ _ _ _ H)].
Qed.

(** ** PES68 (codec part): what refinement of a component keeps *)
Section Refine.
  Context {Ex D : Type}.

  (** Trace inclusion ([KTrace] in P3-III-B) keeps the soundness
      projection: an implementation whose observations are among those
      of a projected reference decoder decodes only as [dec] does. *)
  Theorem pes68_dec_trace (I Q : @SP (list byte) (list field)) (dec : D -> list byte -> option (D * list field)) d0 :
    SObsLe I Q -> ProjDec Q dec d0 -> forall bs xs, SObs I bs xs -> decs dec d0 bs = Some xs.
  Proof. intros Hle Hp bs xs Ho. exact (pes62_dec_sobs Q dec d0 bs xs Hp (Hle bs xs Ho)). Qed.

  Theorem pes68_enc_trace (I Q : @SP (list field) (list byte)) (enc : Ex -> list field -> Ex * list byte) en0 :
    SObsLe I Q -> ProjEnc Q enc en0 -> forall xs bs, SObs I xs bs -> bs = encs enc en0 xs.
  Proof. intros Hle Hp xs bs Ho. exact (pes62_enc_sobs Q enc en0 xs bs Hp (Hle xs bs Ho)). Qed.

  (** Neither trace inclusion nor step simulation ([KStep]) keeps the
      echo that [c_sy_step] gives: for every reference decoder with an
      initial state, the decoder that never steps refines it step by
      step, and no encoder composed with it echoes a non-empty
      sequence.  Refinement keeps what a component may do, not what it
      must do. *)
  Definition DeadDec : @SP (list byte) (list field) := mkSP unit (fun _ => True) (fun _ _ _ _ => False).

  Theorem pes68_echo_lost (Q : @SP (list byte) (list field)) (Enc : @SP (list field) (list byte)) :
    (exists t, sp_init Q t) ->
    StepSim DeadDec Q (fun _ t => sp_init Q t) /\ SObsLe DeadDec Q /\
    forall fs xs, ~ SObs (seq Enc DeadDec) (fs :: xs) (fs :: xs).
  Proof.
    intros [t0 Ht0].
    assert (S : StepSim DeadDec Q (fun _ t => sp_init Q t)).
    { split; [intros s _; exists t0; split; assumption | intros s t x o s' _ H; destruct H]. }
    split; [exact S |]. split; [exact (stepsim_sobs DeadDec Q _ S) |].
    intros fs xs [s [_ Hr]]. inversion Hr as [| s0 x o s' xs' os Hs]; subst.
    destruct Hs as [m [_ Hd]]. exact Hd.
  Qed.
End Refine.

(** ** PES63, PES64: [c_sy_init], [c_sy_step] from the component contracts

    P3-III-C1's component contracts ([P3Codec.EncContract],
    [P3Codec.DecContract]) check each end on its own against a shared
    reference semantics of the compression state ([interp], [upd] over
    table contents [T]), through an abstraction of its state ([ae],
    [ad]).  PES63 splits [P3Codec.InitAgree] into two local facts
    against the reference initial table [t0]. *)
Section Derive.
  Local Abbreviation Tt := (fun _ : list field => True).
  Context {Ex D T : Type}.
  Variables (enc : Ex -> list field -> Ex * list byte) (dec : D -> list byte -> option (D * list field)).
  Variables (en0 : Ex) (d0 : D).
  Variables (interp : T -> list byte -> option (list field)) (upd : T -> list field -> T).
  Variables (ae : Ex -> T) (ad : D -> T) (t0 : T).

  Definition EncInit : Prop := ae en0 = t0.
  Definition DecInit : Prop := ad d0 = t0.

  (** PES63: the initial-state field, with [Sy := SyAbs ae ad].  The
      evidence is two local facts: each end starts at the reference
      initial table. *)
  Theorem pes63 : EncInit -> DecInit -> SyAbs ae ad en0 d0.
  Proof. intros He Hd. unfold SyAbs. rewrite He, Hd. reflexivity. Qed.

  Theorem pes63_agree : EncInit -> DecInit -> InitAgree en0 d0 ae ad.
  Proof. exact pes63. Qed.

  (** PES64 on a legality domain: the step field restricted to [Ok].
      The initial state is not used. *)
  Theorem pes64_on (Ok : list field -> Prop) :
    EncContract enc Ok interp upd ae -> DecContract dec interp upd ad ->
    forall e d fs, Ok fs -> SyAbs ae ad e d ->
      exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ SyAbs ae ad (fst (enc e fs)) d'.
  Proof.
    intros He Hd e d fs K S. destruct (He e fs K) as [I1 U1].
    unfold SyAbs in S. rewrite S in I1. destruct (Hd d _ fs I1) as [d' [Dd U2]].
    exists d'. split; [exact Dd |]. exact (eq_trans U1 (eq_trans (f_equal (fun x => upd x fs) S) (eq_sym U2))).
  Qed.

  (** PES64: with the encoder's contract over every field block, the
      ES field itself, quantified over every [list field]. *)
  Theorem pes64 :
    EncContract enc Tt interp upd ae -> DecContract dec interp upd ad ->
    forall e d fs, SyAbs ae ad e d ->
      exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ SyAbs ae ad (fst (enc e fs)) d'.
  Proof. intros He Hd e d fs. exact (pes64_on Tt He Hd e d fs I). Qed.

  (** PES63 + PES64: the two ES fields, and the codec identity on every
      finite sequence ([P3Codec.codec_eq]). *)
  Theorem pes64_fields :
    EncContract enc Tt interp upd ae -> DecContract dec interp upd ad -> EncInit -> DecInit ->
    (SyAbs ae ad en0 d0 /\
     forall e d fs, SyAbs ae ad e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ SyAbs ae ad (fst (enc e fs)) d') /\
    SObsEq (seq (EncP enc en0 Tt) (DecP dec d0)) (IdOk Tt).
  Proof.
    intros He Hd Ie Id. split; [split; [exact (pes63 Ie Id) | exact (pes64 He Hd)] |].
    exact (codec_eq enc dec en0 d0 Tt _ (sync_of_components enc dec en0 d0 Tt interp upd ae ad He Hd (pes63_agree Ie Id))).
  Qed.
End Derive.

(** PES64, the domain obligation: when the encoder's contract covers only
    a legality predicate, both component contracts can hold and the ES
    field still fail outside it.  Here [Ok] admits only the empty block;
    the codec sends nothing and decodes everything to the empty block. *)
Definition f1 : field := ([], []).

Theorem pes64_domain :
  let enc := fun (_ : unit) (_ : list field) => (tt, @nil byte) in
  let dec := fun (_ : unit) (_ : list byte) => Some (tt, @nil field) in
  let interp := fun (_ : unit) (_ : list byte) => Some (@nil field) in
  let upd := fun (u : unit) (_ : list field) => u in
  EncContract enc (fun fs => fs = []) interp upd (fun u => u) /\
  DecContract dec interp upd (fun u => u) /\ EncInit tt (fun u : unit => u) tt /\ DecInit tt (fun u : unit => u) tt /\
  ~ (forall e d fs, SyAbs (fun u : unit => u) (fun u : unit => u) e d ->
       exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ SyAbs (fun u => u) (fun u => u) (fst (enc e fs)) d').
Proof.
  intros enc dec interp upd. split; [intros e f K; subst f; destruct e; split; reflexivity |].
  split; [intros d b f E; injection E as <-; destruct d; exists tt; split; reflexivity |].
  split; [reflexivity |]. split; [reflexivity |].
  intros H. destruct (H tt tt [f1] eq_refl) as [d' [E _]]. injection E as _ E. discriminate E.
Qed.

(** PES63 + PES64 on the existing HTTP codec: P3-III-C1's component
    contracts for [ESXSyncWitness] ([P3Codec.witness_components]) and the
    reference initial table [None] give both ES fields, with
    [Sy := SyAbs id id], which is [ESXSyncWitness.hsy]. *)
Theorem pes64_http :
  (SyAbs (fun e : option (list field) => e) (fun d => d) None None /\
   forall e d fs, SyAbs (fun e : option (list field) => e) (fun d => d) e d ->
     exists d', ESXSyncWitness.hdec d (snd (ESXSyncWitness.henc e fs)) = Some (d', fs) /\
                SyAbs (fun e => e) (fun d => d) (fst (ESXSyncWitness.henc e fs)) d') /\
  (forall e d, SyAbs (fun e : option (list field) => e) (fun d => d) e d <-> ESXSyncWitness.hsy e d).
Proof.
  destruct witness_components as [He [Hd _]].
  split; [exact (proj1 (pes64_fields _ _ None None _ _ _ _ None He Hd eq_refl eq_refl)) |].
  intros e d. split; intros H; exact H.
Qed.
