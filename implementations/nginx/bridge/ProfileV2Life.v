(** * Profile v2: the lifecycle part of the frozen baseline (BX01)

    [V2Lifecycle] is the part of the Profile v2 baseline (theories/ProfileV2.v)
    that goes through EA3: an extended contract with a well-formed,
    compatible residual reader gives lifecycle safety against the extended
    reference ([ext_life_secure]); with no residual class this is v1's
    [SafeLife] ([safelife_ext_empty]); and every reference certified by
    [StructSelect.verdict] gives it too ([verdict_unique_life],
    [verdict_many_life]).  Its text is frozen with the others in
    docs/profile-v2-freeze.txt. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun H1Infer Coverage ImplContract ParserSpace PrefixSufficient
  ResidualDomain StreamRealize ExtContract StructOrder StructSelect.
From FvNgxBridge Require ImplEA2 ImplContractEA ImplLifecycle ExtLifecycle ExtSelect.
Import ListNotations.

Module E2 := FvNgxBridge.ImplEA2.
Module CE := FvNgxBridge.ImplContractEA.
Module L := FvNgxBridge.ImplLifecycle.
Module X := FvNgxBridge.ExtLifecycle.

Definition V2Lifecycle : Prop :=
  (forall D S Mr I b, WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr -> ExtContract D S Mr I b ->
     E2.ImplSecure L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep I)) L.ol
       (X.SafeLifeM (ext_model b (gamma D S) Mr)) (fun _ => True)) /\
  (forall b D Mr o, X.SafeLifeM (ext_model b (gamma D empty) Mr) o <-> L.SafeLife b o) /\
  (forall A (g : A -> parser) Hs I ci cc m, CertOK g Hs I ci cc -> (forall a, In a Hs -> WellFormedPlus (g a)) ->
     verdict Hs ci cc = VUnique m -> ExtSelect.LifeOK I (g m)) /\
  (forall A (g : A -> parser) Hs I ci cc F, CertOK g Hs I ci cc -> (forall a, In a Hs -> WellFormedPlus (g a)) ->
     verdict Hs ci cc = VMany F -> forall a, In a F -> ExtSelect.LifeOK I (g a)).

Theorem v2_lifecycle_baseline : V2Lifecycle.
Proof.
  split; [exact X.ext_life_secure|]. split; [exact X.safelife_ext_empty|].
  split; [exact (@ExtSelect.verdict_unique_life)|exact (@ExtSelect.verdict_many_life)].
Qed.
