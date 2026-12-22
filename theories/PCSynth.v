(** * PC125: a synthetic component for the implementation conformance method

    Not an HTTP implementation and not a third implementation: a small
    relay protocol used only to check that the method's tools take a new
    component through their generic interfaces (PCEvidKit.Case, the
    implementation descriptor, the evidence list, the report), without a
    change to a checker.

    The protocol.  A relay receives chunks of bytes and flushes, as one
    message, everything it received since the last flush.

    - Model [RStep]: the state is the pending bytes; [RRecv bs] appends
      [bs] when every byte is below 256, [RFlush out] needs [out] to be
      the pending bytes and empties them.
    - Implementation [SStep]: the state keeps an input buffer [s_buf],
      the bytes already moved to the output area [s_out], and every byte
      ever received [s_seen].  Receiving appends to [s_buf] and
      [s_seen]; an internal step moves the first byte of [s_buf] to the
      end of [s_out]; a flush needs an empty [s_buf] and sends [s_out].
    - Projection [spi i := s_out i ++ s_buf i]; the internal move keeps
      it.
    - Environment [SEnv max i]: every byte seen is below 256 (input
      domain) and at most [max] bytes were seen (configuration).  The
      model's receive needs the first; the second is a restriction the
      run stays in.

    [synth_evidence] gives PCEvid.Evidence, [synth_conforms] conformance
    to [RStep] on [SEnv], [synth_case] the PCEvidKit.Case instance and
    [synth_witness] a reachable run with two internal moves whose
    observation is one receive and one flush (the theorem is not
    vacuous).  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import INVCore INVEvent PCCore PCEvid PCEvidKit.
Import ListNotations.

Inductive rev_t := RRecv (bs : list nat) | RFlush (out : list nat).

Inductive RStep : list nat -> rev_t -> list nat -> Prop :=
| RSRecv p bs : Forall (fun b => b < 256) bs -> RStep p (RRecv bs) (p ++ bs)
| RSFlush p : RStep p (RFlush p) [].

Definition RInit (p : list nat) : Prop := p = [].

Record sst := { s_buf : list nat; s_out : list nat; s_seen : list nat }.

Inductive sev := SRecv (bs : list nat) | SMove | SFlush (out : list nat).

Inductive SStep : sst -> sev -> sst -> Prop :=
| SSRecv i bs :
    SStep i (SRecv bs) {| s_buf := s_buf i ++ bs; s_out := s_out i; s_seen := s_seen i ++ bs |}
| SSMove i b rest : s_buf i = b :: rest ->
    SStep i SMove {| s_buf := rest; s_out := s_out i ++ [b]; s_seen := s_seen i |}
| SSFlush i : s_buf i = [] ->
    SStep i (SFlush (s_out i)) {| s_buf := []; s_out := []; s_seen := s_seen i |}.

Definition SInit (i : sst) : Prop := i = {| s_buf := []; s_out := []; s_seen := [] |}.

Definition slab (e : sev) : option rev_t :=
  match e with SRecv bs => Some (RRecv bs) | SMove => None | SFlush out => Some (RFlush out) end.

Definition spi (i : sst) : list nat := s_out i ++ s_buf i.

Definition SInv (_ : sst) : Prop := True.

Section Synth.
  Variable max : nat.

  Definition SEnv (i : sst) : Prop := Forall (fun b => b < 256) (s_seen i) /\ length (s_seen i) <= max.

  Theorem synth_evidence : Evidence sst sev (list nat) rev_t SInit SStep slab RInit RStep spi SInv SEnv.
  Proof.
    split.
    - intros i ->. split; reflexivity.
    - intros i e i' _ St _ L. destruct St; try discriminate L.
      split; [|exact I]. unfold spi. cbn. rewrite H, <- app_assoc. reflexivity.
    - intros i e i' v _ St (F & _) L. destruct St; cbn in L; inversion L; subst; split; try exact I.
      + unfold spi. cbn. rewrite app_assoc. constructor. cbn in F. apply Forall_app in F. exact (proj2 F).
      + unfold spi. rewrite H, app_nil_r. constructor.
    - intros i e i' St (F & Lm). destruct St; cbn in F, Lm.
      + apply Forall_app in F. rewrite length_app in Lm. split; [exact (proj1 F)|lia].
      + split; assumption.
      + split; assumption.
  Qed.

  Theorem synth_conforms :
    ConformsOn sst sev (list nat) rev_t rev_t SInit SStep slab RInit RStep (@Some rev_t) (fun _ i => SEnv i).
  Proof. exact (evidence_sufficient _ _ _ _ _ _ _ _ _ _ _ _ synth_evidence). Qed.

  Definition synth_case : Case (list nat) rev_t RInit RStep :=
    {| c_SI := sst; c_EI := sev; c_init := SInit; c_step := SStep; c_lab := slab; c_pi := spi;
       c_inv := SInv; c_env := SEnv; c_ev := synth_evidence |}.

  Theorem synth_case_conforms :
    ConformsOn sst sev (list nat) rev_t rev_t SInit SStep slab RInit RStep (@Some rev_t) (fun _ i => SEnv i).
  Proof. exact (case_conforms _ _ RInit RStep synth_case). Qed.
End Synth.

(** The witness: receive [1; 2], move both bytes, flush [1; 2]. *)
Theorem synth_witness : exists h i,
  HReach sst sev SInit SStep h i /\ SEnv 2 i /\ length h = 4 /\
  proj rev_t slab (evs h) = [RRecv [1; 2]; RFlush [1; 2]].
Proof.
  set (i0 := {| s_buf := []; s_out := []; s_seen := [] |}).
  set (i1 := {| s_buf := [1; 2]; s_out := []; s_seen := [1; 2] |}).
  set (i2 := {| s_buf := [2]; s_out := [1]; s_seen := [1; 2] |}).
  set (i3 := {| s_buf := []; s_out := [1; 2]; s_seen := [1; 2] |}).
  set (i4 := {| s_buf := []; s_out := []; s_seen := [1; 2] |}).
  exists ([(i0, SRecv [1; 2], i1)] ++ [(i1, SMove, i2)] ++ [(i2, SMove, i3)] ++ [(i3, SFlush [1; 2], i4)]), i4.
  split; [|split; [split; [cbn; repeat (apply Forall_cons; [lia|]); apply Forall_nil|cbn; lia]|split; reflexivity]].
  rewrite !app_assoc.
  apply HNext; [apply HNext; [apply HNext; [apply (HNext _ _ _ _ [] i0); [apply HInit; reflexivity|]|]|]|].
  - exact (SSRecv i0 [1; 2]).
  - exact (SSMove i1 1 [2] eq_refl).
  - exact (SSMove i2 2 [] eq_refl).
  - exact (SSFlush i3 eq_refl).
Qed.
