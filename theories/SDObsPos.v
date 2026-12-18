(** * SD84-SD85 (file SDObsPos): execution positions and observation adequacy, generically

    SD84 (SD-R35).  The [ks] of [SDGenericH2T.HReachT] and
    [SDGenericH3.J3T] are *input positions*: how many frames or chunks
    had been read when a commit happened.  Two commits can share one
    (steps that read no input; one HTTP/2 frame that completes several
    streams).  An *execution position* names the step itself: [ReachP]
    records, for every log entry, the index of the step that appended
    it and its rank within that step.  For any system whose log only
    grows, [reachp_pos]: the positions are as many as the log entries,
    pairwise distinct, and each names a step taken; [reachp_iff]: the
    record constrains nothing.

    SD85.  Four questions an instance's observation must answer for a
    commit with observed units [tg], parsed bytes [x], and the units
    [avail] the writer had sent on that stream before the commit, in
    arrival order:
    - participation: the observed units are the parsed bytes
      ([Participates]: [map val tg = x]);
    - coverage and order: they are all of the available units, in
      order ([Covers]: [tg = avail]);
    - no repetition ([NoDup avail]);
    - faithfulness to the execution: the observation is a ghost that
      constrains nothing (an [_iff] theorem per instance).
    [ObsAdequate] is the first three; the fourth is stated per
    instance. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section Pos.
  Variables (A : Type) (init : A) (step : A -> A -> Prop) (loglen : A -> nat).

  Inductive Reach0 : A -> Prop :=
  | R0 : Reach0 init
  | RS (X X' : A) : Reach0 X -> step X X' -> Reach0 X'.

  Inductive ReachP : A -> nat -> list (nat * nat) -> Prop :=
  | RP0 : ReachP init 0 []
  | RPS (X X' : A) n ps : ReachP X n ps -> step X X' ->
      ReachP X' (S n) (ps ++ map (fun j => (S n, j)) (seq 0 (loglen X' - loglen X))).

  Theorem reachp_iff X : Reach0 X <-> exists n ps, ReachP X n ps.
  Proof.
    split.
    - induction 1 as [|X X' _ (n & ps & P) St]; [exists 0, []; constructor|]. do 2 eexists. eapply RPS; eassumption.
    - intros (n & ps & P). induction P as [|X X' n ps _ IH St]; [constructor|]. eapply RS; eassumption.
  Qed.

  Hypothesis L0 : loglen init = 0.
  Hypothesis Mono : forall X X', step X X' -> loglen X <= loglen X'.

  Theorem reachp_pos X n ps : ReachP X n ps ->
    length ps = loglen X /\ NoDup ps /\ forall q, In q ps -> 1 <= fst q <= n.
  Proof.
    induction 1 as [|X X' n ps P (Lp & Nd & Rg) St].
    - split; [symmetry; exact L0|]. split; [constructor|intros q []].
    - pose proof (Mono X X' St) as M. split; [rewrite length_app, length_map, length_seq; lia|]. split.
      + apply NoDup_app; [exact Nd| |].
        * apply (NoDup_map_inv snd). rewrite map_map. cbn. rewrite map_id. apply seq_NoDup.
        * intros q Hq Hq'. apply in_map_iff in Hq' as (j & <- & _). destruct (Rg _ Hq) as [_ H]. cbn in H. lia.
      + intros q Hq. apply in_app_or in Hq as [Hq|Hq]; [destruct (Rg q Hq); lia|].
        apply in_map_iff in Hq as (j & <- & _). cbn. lia.
  Qed.
End Pos.

Section Adequacy.
  Variables (V B : Type) (val : V -> B).

  Definition Participates (tg : list V) (x : list B) : Prop := map val tg = x.
  Definition Covers (tg avail : list V) : Prop := tg = avail.
  Definition ObsAdequate (tg : list V) (x : list B) (avail : list V) : Prop :=
    Participates tg x /\ Covers tg avail /\ NoDup avail.
End Adequacy.
