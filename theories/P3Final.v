(** * P3-FINAL (P3-158): Profile 3.0, frozen entry

    The unified entry of Profile 3.0 as frozen.  It adds no model and no
    theorem of its own: it names the pre-freeze entry of P3-IV-C
    ([P3PreFreeze.P3PreFreeze]: every stage baseline and the
    machine-checked part of the relation matrix) as the frozen interface,
    and names separately the compatibility with Profile v1 and v2, with
    its exact premises, so that it can be cited on its own.

    - [P3Compat]: [P3Baseline.P3Conservative] (the embeddings keep the
      single-read, acceptance and connection observations; the v2
      extension contract lifts to [TLe] on connections under
      [WellFormedPlus], [Compatible] and [ExtContract]) and
      [P3RefineH.P3RefineEmbed] (on readers with [Progress], [ObsLe] of
      the embeddings is equality; v2 refinement holds at [ObsLeBy TLe],
      not at [ObsLe]).
    - [P3Final]: [P3Compat] and [P3PreFreeze.P3PreFreeze].

    The frozen texts (the core definitions, these statements and every
    P3 definition they mention, followed transitively) are in
    [docs/p3-v3-frozen.txt], checked by [scripts/check-p3-freeze.py].
    The nginx and HAProxy bridges are not frozen.

    Model only.  No axiom. *)
From FvHttp Require P3Baseline P3RefineH P3PreFreeze.

Definition P3Compat : Prop := P3Baseline.P3Conservative /\ P3RefineH.P3RefineEmbed.

Theorem p3_compat : P3Compat.
Proof. exact (conj P3Baseline.p3_conservative_baseline P3RefineH.p3_refine_embed_baseline). Qed.

Definition P3Final : Prop := P3Compat /\ P3PreFreeze.P3PreFreeze.

Theorem p3_final : P3Final.
Proof. exact (conj p3_compat P3PreFreeze.p3_prefreeze). Qed.
