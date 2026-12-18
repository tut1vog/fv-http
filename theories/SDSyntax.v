(** * SD22–SD25: three provenances and an independent reference

    Review SD-R5: [SDCarrier.role_of] calls a source [KData] when the
    commitment does not start where the write starts.  In words, [KData]
    means "bytes the sender sent as data, used by the receiver as message
    structure".  Review SD-R8: judging [StructViolation] against
    "smuggling := StructViolation" is circular.  This file gives both
    sides of the HTTP/1.1 carrier their syntax and compares.

    The configuration (all offsets on the one byte stream):
    - upstream write [i] is [[prev cs i, cs_i)], its head (request line
      and header fields) [[prev cs i, hs_i)], its body [[hs_i, cs_i)];
    - downstream message [j] starts at [ms j = prev ce j] (where the
      previous consumption ended), its head is [[ms j, gs_j)], its body
      [[gs_j, me_j)], and [[me_j, ce_j)] is consumed and discarded (SD20).

    SD22, three provenances:
    - interval (consumption) provenance: [SDCorrespondence.csrc cs ce];
    - message provenance [msrc]: the same, on the message interval
      [[ms j, me_j)];
    - syntactic role provenance [rsrc j i dr ur]: the [dr] segment of
      message [j] (head or body) shares bytes with the [ur] segment of
      write [i].  [DataAsStruct] is [rsrc _ _ SHead SBody], the literal
      reading of [KData]; [StructAsData] is [rsrc _ _ SBody SHead].
    - [msrc_rsrc]: the two agree on *which* writes are sources;
      [role_of_not_syntactic]: they disagree on roles, both ways.

    SD23, soundness: [msrc_csrc] (message provenance is contained in the
    interval provenance), [csrc_extra] (the extra sources meet the
    discarded interval), [msrc_eq_csrc] (equal when nothing is
    discarded), [msrc_is_ctrace] (the SD trace with message ends has
    exactly the message provenance), [ref_sound] (a [KData] message
    source is a violation of the reference).

    SD24, completeness: [mclean_iff] (message provenance sees exactly
    "the message starts at a write start and ends inside that write");
    [interval_obs_incomplete] (the head ends are lost: two
    configurations with the same offsets [cs ce me] and different
    reference verdicts); [consumption_obs_incomplete] (without [me]:
    same [cs ce], different message verdicts).

    SD25, adequacy against an independent reference:
    - [RefOK j]: message [j] *is* an upstream request, possibly with a
      truncated body: same start, same head, ends inside it.  It is
      stated with the parsers' head and message ends, not with
      [role_of], [csrc] or [StructViolation];
    - [ref_iff]: [RefOK j <-> MClean j /\ HeadOK j], and a head-boundary
      disagreement on an aligned message is exactly [DataAsStruct],
      [StructAsData] or [EndInHead] ([headok_iff]);
    - [headagree_iff]: interval provenance is complete for the reference
      exactly under [HeadAgree] (the parsers agree on where a head ends
      when they agree on where the message starts and the message ends
      inside the write);
    - [struct_ref_sound] / [struct_ref_agree]: [StructViolation] on the
      message trace implies the reference violation; the converse holds
      under [HeadAgree] and fails without it
      ([interval_misses_data_as_struct]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec SDExecution SDCorrespondence SDLayers SDCarrier SDObs.
Import ListNotations.

Lemma locate cs x : Incr cs -> forall n, n <= length cs -> 0 < n -> x < nth (pred n) cs 0 ->
  exists i, i < n /\ prev cs i <= x < nth i cs 0.
Proof.
  intros Hc n. induction n as [|n IH]; intros Ln Pn Lx; [lia|].
  destruct n as [|n].
  - exists 0. cbn in *. split; lia.
  - destruct (Nat.lt_ge_cases x (nth n cs 0)) as [L|G].
    + destruct (IH ltac:(lia) ltac:(lia) L) as (i & Li & Hi). exists i. split; [lia|exact Hi].
    + exists (S n). split; [lia|]. cbn [prev]. cbn [pred] in Lx. lia.
Qed.

Lemma prev_lt cs i i' : Incr cs -> i < i' -> i' < length cs -> prev cs i < prev cs i'.
Proof. intros H L L'. pose proof (H i ltac:(lia)). pose proof (incr_mono cs H i i' L L'). lia. Qed.

Lemma prev_inj cs i i' : Incr cs -> i < length cs -> i' < length cs -> prev cs i = prev cs i' -> i = i'.
Proof.
  intros H L L' E. destruct (Nat.lt_trichotomy i i') as [Lt|[Eq|Gt]];
    [pose proof (prev_lt cs i i' H Lt L')|exact Eq|pose proof (prev_lt cs i' i H Gt L)]; lia.
Qed.

Inductive srole := SHead | SBody.

Section Syn.
  Variables (cs hs ce me gs : list nat).

  Definition ms (j : nat) : nat := prev ce j.

  Definition UWF : Prop :=
    Incr cs /\ length hs = length cs /\ forall i, i < length cs -> prev cs i < nth i hs 0 /\ nth i hs 0 <= nth i cs 0.

  Definition DWF : Prop :=
    length ce = length me /\ length gs = length me /\
    forall j, j < length me -> ms j < nth j gs 0 /\ nth j gs 0 <= nth j me 0 /\ nth j me 0 <= nth j ce 0.

  Definition InRange : Prop := forall j, j < length me -> 0 < length cs /\ nth j me 0 <= nth (pred (length cs)) cs 0.

  (** ** SD22: three provenances *)
  Definition msrc (j i : nat) (k : role) : Prop :=
    i < length cs /\ overlap (ms j) (nth j me 0) (prev cs i) (nth i cs 0) /\
    k = (if Nat.eqb (ms j) (prev cs i) then KMsg else KData).

  Definition dseg (j : nat) (r : srole) : nat * nat :=
    match r with SHead => (ms j, nth j gs 0) | SBody => (nth j gs 0, nth j me 0) end.
  Definition useg (i : nat) (r : srole) : nat * nat :=
    match r with SHead => (prev cs i, nth i hs 0) | SBody => (nth i hs 0, nth i cs 0) end.

  (** Two nonempty segments share a byte. *)
  Definition meet (x y : nat * nat) : Prop := fst x < snd x /\ fst y < snd y /\ overlap (fst x) (snd x) (fst y) (snd y).

  Definition rsrc (j i : nat) (dr ur : srole) : Prop := i < length cs /\ meet (dseg j dr) (useg i ur).

  Definition DataAsStruct (j : nat) : Prop := exists i, rsrc j i SHead SBody.
  Definition StructAsData (j : nat) : Prop := exists i, rsrc j i SBody SHead.
  (** The message ends strictly inside an upstream head. *)
  Definition EndInHead (j : nat) : Prop := exists i, i < length cs /\ prev cs i < nth j me 0 < nth i hs 0.

  Theorem msrc_rsrc j i : UWF -> DWF -> j < length me ->
    ((exists k, msrc j i k) <-> exists dr ur, rsrc j i dr ur).
  Proof.
    intros (Hc & _ & Hu) (_ & _ & Hd) Lj. destruct (Hd j Lj) as (D1 & D2 & _). split.
    - intros (k & Li & (O1 & O2) & _). destruct (Hu i Li) as (U1 & U2).
      set (x := Nat.max (ms j) (prev cs i)).
      destruct (Nat.lt_ge_cases x (nth j gs 0)) as [Xg|Xg]; destruct (Nat.lt_ge_cases x (nth i hs 0)) as [Xh|Xh].
      + exists SHead, SHead. split; [exact Li|]. unfold meet, overlap; cbn [dseg useg fst snd]; lia.
      + exists SHead, SBody. split; [exact Li|]. unfold meet, overlap; cbn [dseg useg fst snd]; lia.
      + exists SBody, SHead. split; [exact Li|]. unfold meet, overlap; cbn [dseg useg fst snd]; lia.
      + exists SBody, SBody. split; [exact Li|]. unfold meet, overlap; cbn [dseg useg fst snd]; lia.
    - intros (dr & ur & Li & M). destruct (Hu i Li) as (U1 & U2).
      exists (if Nat.eqb (ms j) (prev cs i) then KMsg else KData). split; [exact Li|]. split; [|reflexivity].
      unfold meet, overlap in M. destruct dr, ur; cbn [dseg useg fst snd] in M; unfold overlap; lia.
  Qed.

  (** ** SD23: soundness of the derived provenances *)
  Lemma msrc_csrc j i k : DWF -> j < length me -> msrc j i k -> csrc cs ce j i k.
  Proof.
    intros (_ & _ & Hd) Lj (Li & (O1 & O2) & Ek). destruct (Hd j Lj) as (_ & _ & D3).
    split; [exact Li|]. split; [unfold overlap, ms in *; lia|exact Ek].
  Qed.

  Lemma csrc_extra j i k : UWF -> csrc cs ce j i k -> ~ msrc j i k ->
    overlap (nth j me 0) (nth j ce 0) (prev cs i) (nth i cs 0).
  Proof.
    intros (Hc & _ & _) (Li & (O1 & O2) & Ek) N. pose proof (Hc i Li) as I.
    destruct (Nat.lt_ge_cases (prev cs i) (nth j me 0)) as [Lt|Ge].
    - exfalso. apply N. split; [exact Li|]. split; [unfold overlap, ms; lia|exact Ek].
    - unfold overlap. lia.
  Qed.

  Lemma msrc_eq_csrc j i k : (forall j, j < length me -> nth j me 0 = nth j ce 0) -> j < length me ->
    (msrc j i k <-> csrc cs ce j i k).
  Proof.
    intros E Lj. unfold msrc, csrc, ms. rewrite (E j Lj). reflexivity.
  Qed.

  (** With no discard before the last message, the message provenance is
      the provenance of [ctrace cs me]. *)
  Lemma msrc_is_ctrace j i k : (forall j, S j < length me -> nth j me 0 = nth j ce 0) -> j < length me ->
    (msrc j i k <-> csrc cs me j i k).
  Proof.
    intros E Lj. assert (Pm : prev ce j = prev me j).
    { destruct j as [|j]; [reflexivity|]. cbn [prev]. symmetry. apply E. exact Lj. }
    unfold msrc, csrc, ms. rewrite Pm. reflexivity.
  Qed.

  Definition MClean (j : nat) : Prop := forall i k, msrc j i k -> k = KMsg.

  Lemma aligned_clean j i0 : Incr cs -> i0 < length cs -> ms j = prev cs i0 -> nth j me 0 <= nth i0 cs 0 -> MClean j.
  Proof.
    intros Hc L0 E0 M0 i k (Li & (O1 & O2) & Ek). subst k.
    destruct (Nat.eqb_spec (ms j) (prev cs i)) as [|N]; [reflexivity|exfalso].
    destruct (Nat.lt_trichotomy i i0) as [Lt|[->|Gt]].
    - pose proof (incr_mono cs Hc i i0 Lt L0). lia.
    - congruence.
    - pose proof (incr_mono cs Hc i0 i Gt Li). lia.
  Qed.

  (** ** SD24: what message provenance sees *)
  Lemma clean_aligned j : UWF -> DWF -> InRange -> j < length me -> MClean j ->
    exists i, i < length cs /\ ms j = prev cs i /\ nth j me 0 <= nth i cs 0.
  Proof.
    intros (Hc & _ & _) (_ & _ & Hd) Hr Lj Cl.
    destruct (Hd j Lj) as (D1 & D2 & _). destruct (Hr j Lj) as (Pc & Rj).
    assert (Lx : ms j < nth (pred (length cs)) cs 0) by lia.
    destruct (locate cs (ms j) Hc (length cs) (le_n _) Pc Lx) as (i0 & L0 & A0 & B0).
    assert (K0 : msrc j i0 (if Nat.eqb (ms j) (prev cs i0) then KMsg else KData))
      by (split; [exact L0|split; [unfold overlap; lia|reflexivity]]).
    pose proof (Cl _ _ K0) as R0. destruct (Nat.eqb_spec (ms j) (prev cs i0)) as [E0|_]; [|discriminate R0].
    exists i0. split; [exact L0|]. split; [exact E0|].
    destruct (Nat.le_gt_cases (nth j me 0) (nth i0 cs 0)) as [Le|Gt]; [exact Le|exfalso].
    pose proof (idx_bound cs i0 (nth j me 0) Hc Pc Rj Gt L0) as L1.
    pose proof (Hc (S i0) L1) as I1. cbn [prev] in I1.
    assert (K1 : msrc j (S i0) KData).
    { split; [exact L1|]. split; [unfold overlap; cbn [prev]; lia|]. cbn [prev].
      destruct (Nat.eqb_spec (ms j) (nth i0 cs 0)); [lia|reflexivity]. }
    discriminate (Cl _ _ K1).
  Qed.

  Theorem mclean_iff j : UWF -> DWF -> InRange -> j < length me ->
    (MClean j <-> exists i, i < length cs /\ ms j = prev cs i /\ nth j me 0 <= nth i cs 0).
  Proof.
    intros U D Hr Lj. split; [exact (clean_aligned j U D Hr Lj)|].
    intros (i0 & L0 & E0 & M0). exact (aligned_clean j i0 (proj1 U) L0 E0 M0).
  Qed.

  (** ** SD25: the reference *)
  Definition RefOK (j : nat) : Prop :=
    exists i, i < length cs /\ ms j = prev cs i /\ nth j gs 0 = nth i hs 0 /\ nth j me 0 <= nth i cs 0.

  Definition HeadOK (j : nat) : Prop :=
    forall i, i < length cs -> ms j = prev cs i -> nth j gs 0 = nth i hs 0.

  Definition HeadAgree : Prop :=
    forall j i, j < length me -> i < length cs -> ms j = prev cs i -> nth j me 0 <= nth i cs 0 -> nth j gs 0 = nth i hs 0.

  Theorem ref_sound j : UWF -> RefOK j -> MClean j.
  Proof. intros U (i0 & L0 & E0 & _ & M0). exact (aligned_clean j i0 (proj1 U) L0 E0 M0). Qed.

  Theorem ref_iff j : UWF -> DWF -> InRange -> j < length me -> (RefOK j <-> MClean j /\ HeadOK j).
  Proof.
    intros U D Hr Lj. split.
    - intros R. split; [exact (ref_sound j U R)|]. destruct R as (i0 & L0 & E0 & G0 & _).
      intros i Li Ei. rewrite (prev_inj cs i i0 (proj1 U) Li L0 (eq_trans (eq_sym Ei) E0)). exact G0.
    - intros (Cl & H). destruct (clean_aligned j U D Hr Lj Cl) as (i0 & L0 & E0 & M0).
      exists i0. split; [exact L0|]. split; [exact E0|]. split; [exact (H i0 L0 E0)|exact M0].
  Qed.

  (** A head-boundary disagreement on an aligned, contained message is one
      of three syntactic phenomena. *)
  Theorem headok_iff j : UWF -> DWF -> InRange -> j < length me -> MClean j ->
    (HeadOK j <-> ~ DataAsStruct j /\ ~ StructAsData j /\ ~ EndInHead j).
  Proof.
    intros U D Hr Lj Cl. pose proof U as (Hc & _ & Hu). pose proof D as (_ & _ & Hd).
    destruct (Hd j Lj) as (D1 & D2 & D3).
    destruct (clean_aligned j U D Hr Lj Cl) as (i0 & L0 & E0 & M0). destruct (Hu i0 L0) as (U1 & U2).
    split.
    - intros H. pose proof (H i0 L0 E0) as G0. split; [|split].
      + intros (i & Li & M). destruct (Hu i Li) as (V1 & V2). unfold meet, overlap in M; cbn [dseg useg fst snd] in M.
        destruct (Nat.lt_trichotomy i i0) as [Lt|[->|Gt]].
        * pose proof (incr_mono cs Hc i i0 Lt L0). lia.
        * lia.
        * pose proof (incr_mono cs Hc i0 i Gt Li). lia.
      + intros (i & Li & M). destruct (Hu i Li) as (V1 & V2). unfold meet, overlap in M; cbn [dseg useg fst snd] in M.
        destruct (Nat.lt_trichotomy i i0) as [Lt|[->|Gt]].
        * pose proof (incr_mono cs Hc i i0 Lt L0). lia.
        * lia.
        * pose proof (incr_mono cs Hc i0 i Gt Li). lia.
      + intros (i & Li & M). destruct (Hu i Li) as (V1 & V2).
        destruct (Nat.lt_trichotomy i i0) as [Lt|[->|Gt]].
        * pose proof (incr_mono cs Hc i i0 Lt L0). lia.
        * lia.
        * pose proof (incr_mono cs Hc i0 i Gt Li). lia.
    - intros (N1 & N2 & N3) i Li Ei. rewrite (prev_inj cs i i0 Hc Li L0 (eq_trans (eq_sym Ei) E0)).
      destruct (Nat.lt_trichotomy (nth j gs 0) (nth i0 hs 0)) as [Lt|[Eq|Gt]]; [exfalso| exact Eq|exfalso].
      + destruct (Nat.lt_ge_cases (nth j gs 0) (nth j me 0)) as [Gm|Gm].
        * apply N2. exists i0. split; [exact L0|]. unfold meet, overlap; cbn [dseg useg fst snd]. lia.
        * apply N3. exists i0. split; [exact L0|]. lia.
      + apply N1. exists i0. split; [exact L0|]. unfold meet, overlap; cbn [dseg useg fst snd]. lia.
  Qed.

  Theorem headagree_iff : UWF -> DWF -> InRange ->
    ((forall j, j < length me -> MClean j -> RefOK j) <-> HeadAgree).
  Proof.
    intros U D Hr. split.
    - intros H j i Lj Li Ei Mi. destruct (H j Lj (aligned_clean j i (proj1 U) Li Ei Mi)) as (i0 & L0 & E0 & G0 & _).
      rewrite (prev_inj cs i i0 (proj1 U) Li L0 (eq_trans (eq_sym Ei) E0)). exact G0.
    - intros H j Lj Cl. destruct (clean_aligned j U D Hr Lj Cl) as (i0 & L0 & E0 & M0).
      exists i0. split; [exact L0|]. split; [exact E0|]. split; [exact (H j i0 Lj L0 E0 M0)|exact M0].
  Qed.

  (** ** [StructViolation] on the message trace, against the reference *)
  Definition RefViolation : Prop := exists j, j < length me /\ ~ RefOK j.

  Lemma struct_msg_iff : (forall j, S j < length me -> nth j me 0 = nth j ce 0) ->
    (StructViolation (ctrace cs me) <-> exists j, j < length me /\ exists i, msrc j i KData).
  Proof.
    intros E. split.
    - intros (j & d & i & Ej & Hi). destruct (ctrace_provenance cs me j d Ej) as (Lj & Ed).
      rewrite Ed in Hi. apply csrc_list_spec in Hi. exists j. split; [exact Lj|]. exists i.
      apply (msrc_is_ctrace j i KData E Lj). exact Hi.
    - intros (j & Lj & i & M). exists j, (cd cs me j), i. split.
      + rewrite ctrace_commits, nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (length me)); [reflexivity|lia].
      + cbn [d_src cd]. apply csrc_list_spec. apply (msrc_is_ctrace j i KData E Lj). exact M.
  Qed.

  Lemma msrc_dec j i : msrc j i KData \/ ~ msrc j i KData.
  Proof.
    unfold msrc, overlap.
    destruct (lt_dec i (length cs)) as [a|a]; [|right; tauto].
    destruct (lt_dec (ms j) (nth i cs 0)) as [b|b]; [|right; tauto].
    destruct (lt_dec (prev cs i) (nth j me 0)) as [c|c]; [|right; tauto].
    destruct (Nat.eqb (ms j) (prev cs i)); [right; intros (_ & _ & E); discriminate E|left; auto].
  Qed.

  Lemma not_clean j : ~ MClean j <-> exists i, msrc j i KData.
  Proof.
    split.
    - intros N. destruct (bounded_dec (fun i => msrc j i KData) (length cs) (msrc_dec j)) as [(i & _ & M)|NM];
        [exists i; exact M|].
      exfalso. apply N. intros i k M. destruct k; [reflexivity|]. exfalso. apply NM. exists i. split; [exact (proj1 M)|exact M].
    - intros (i & M) C. discriminate (C i KData M).
  Qed.

  Theorem struct_ref_sound : UWF -> (forall j, S j < length me -> nth j me 0 = nth j ce 0) ->
    StructViolation (ctrace cs me) -> RefViolation.
  Proof.
    intros U E SV. apply (struct_msg_iff E) in SV. destruct SV as (j & Lj & i & M). exists j. split; [exact Lj|].
    intros R. discriminate (ref_sound j U R i KData M).
  Qed.

  Theorem struct_ref_agree : UWF -> DWF -> InRange -> HeadAgree -> (forall j, S j < length me -> nth j me 0 = nth j ce 0) ->
    (StructViolation (ctrace cs me) <-> RefViolation).
  Proof.
    intros U D Hr H E. split; [exact (struct_ref_sound U E)|].
    intros (j & Lj & N). apply (struct_msg_iff E). exists j. split; [exact Lj|]. apply not_clean. intros C.
    apply N. exact (proj2 (headagree_iff U D Hr) H j Lj C).
  Qed.

  (** The reference violation is exactly: a [StructViolation], or an aligned
      message with a head-boundary disagreement. *)
  Theorem ref_violation_iff : UWF -> DWF -> InRange -> (forall j, S j < length me -> nth j me 0 = nth j ce 0) ->
    (RefViolation <-> StructViolation (ctrace cs me) \/
       exists j, j < length me /\ MClean j /\ (DataAsStruct j \/ StructAsData j \/ EndInHead j)).
  Proof.
    intros U D Hr E. pose proof U as (Hc & _ & Hu). pose proof D as (_ & _ & Hd). split.
    - intros (j & Lj & N).
      destruct (bounded_dec (fun i => msrc j i KData) (length cs) (msrc_dec j)) as [(i & _ & M)|NM].
      + left. apply (struct_msg_iff E). exists j. split; [exact Lj|]. exists i. exact M.
      + assert (Cl : MClean j).
        { intros i k M. destruct k; [reflexivity|]. exfalso. apply NM. exists i. split; [exact (proj1 M)|exact M]. }
        right. exists j. split; [exact Lj|]. split; [exact Cl|].
        destruct (clean_aligned j U D Hr Lj Cl) as (i0 & L0 & E0 & M0). destruct (Hu i0 L0) as (U1 & U2).
        destruct (Hd j Lj) as (D1 & D2 & D3).
        destruct (Nat.lt_trichotomy (nth j gs 0) (nth i0 hs 0)) as [Lt|[Eq|Gt]].
        * destruct (Nat.lt_ge_cases (nth j gs 0) (nth j me 0)) as [Gm|Gm].
          -- right; left. exists i0. split; [exact L0|]. unfold meet, overlap; cbn [dseg useg fst snd]. lia.
          -- right; right. exists i0. split; [exact L0|]. lia.
        * exfalso. apply N. exists i0. split; [exact L0|]. split; [exact E0|]. split; [exact Eq|exact M0].
        * left. exists i0. split; [exact L0|]. unfold meet, overlap; cbn [dseg useg fst snd]. lia.
    - intros [SV|(j & Lj & Cl & H)].
      + exact (struct_ref_sound U E SV).
      + exists j. split; [exact Lj|]. intros R. destruct (proj1 (ref_iff j U D Hr Lj) R) as (_ & Ho).
        destruct (proj1 (headok_iff j U D Hr Lj Cl) Ho) as (N1 & N2 & N3). destruct H as [H|[H|H]]; auto.
  Qed.
End Syn.

(** ** Witnesses *)
Local Ltac upto := intros ?j ?L; cbn in L; do 3 (destruct j as [|j]; [cbn; lia|]); lia.

(** SD-R5: the interval-start role is not the syntactic role, either way. *)
Theorem role_of_not_syntactic :
  UWF [10] [4] /\ DWF [10] [10] [7] /\ InRange [10] [10] /\
  MClean [10] [10] [10] 0 /\ rsrc [10] [4] [10] [10] [7] 0 0 SHead SBody /\
  UWF [10] [6] /\ DWF [2; 10] [2; 10] [2; 6] /\ InRange [10] [2; 10] /\
  msrc [10] [2; 10] [2; 10] 1 0 KData /\
  (forall dr ur, rsrc [10] [6] [2; 10] [2; 10] [2; 6] 1 0 dr ur -> dr = ur).
Proof.
  split; [split; [upto|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [upto|].
  split; [intros i k (Li & _ & ->); cbn in Li; destruct i; [reflexivity|lia]|].
  split; [split; [cbn; lia|unfold meet, overlap; cbn; lia]|].
  split; [split; [upto|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [upto|].
  split; [split; [cbn; lia|split; [unfold overlap; cbn; lia|reflexivity]]|].
  intros [] [] (_ & M); unfold meet, overlap in M; cbn in M; try reflexivity; lia.
Qed.

(** SD24: the parsers' head ends are not in the offsets [cs ce me]. *)
Theorem interval_obs_incomplete :
  UWF [10] [4] /\ DWF [10] [10] [7] /\ DWF [10] [10] [4] /\
  ~ RefOK [10] [4] [10] [10] [7] 0 /\ RefOK [10] [4] [10] [10] [4] 0.
Proof.
  split; [split; [upto|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split.
  - intros (i & Li & _ & G & _). cbn in Li. destruct i; [cbn in G; lia|lia].
  - exists 0. split; [cbn; lia|]. split; [reflexivity|]. split; [reflexivity|cbn; lia].
Qed.

(** SD24: the consumption ends do not determine the message verdict. *)
Theorem consumption_obs_incomplete :
  UWF [3; 6] [1; 4] /\ DWF [5] [3] [2] /\ DWF [5] [5] [2] /\ InRange [3; 6] [3] /\ InRange [3; 6] [5] /\
  MClean [3; 6] [5] [3] 0 /\ msrc [3; 6] [5] [5] 0 1 KData.
Proof.
  assert (Hc : Incr [3; 6]) by upto.
  split; [split; [exact Hc|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [upto|]. split; [upto|].
  split; [exact (aligned_clean [3; 6] [5] [3] 0 0 Hc ltac:(cbn; lia) eq_refl ltac:(cbn; lia))|].
  split; [cbn; lia|]. split; [unfold overlap; cbn; lia|reflexivity].
Qed.

(** SD25: [StructViolation] misses data used as structure inside one write. *)
Theorem interval_misses_data_as_struct :
  UWF [10] [4] /\ DWF [10] [10] [7] /\ InRange [10] [10] /\
  ProvFree P_h1 (ctrace [10] [10]) /\ ~ StructViolation (ctrace [10] [10]) /\
  DataAsStruct [10] [4] [10] [10] [7] 0 /\ RefViolation [10] [4] [10] [10] [7] /\ ~ HeadAgree [10] [4] [10] [10] [7].
Proof.
  assert (Pf : ProvFree P_h1 (ctrace [10] [10])).
  { apply h1_no_desync_provfree; [upto|]. intros (j & L & N). destruct j; [apply N; reflexivity|cbn in L; lia]. }
  split; [split; [upto|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [upto|]. split; [exact Pf|].
  split; [apply struct_iff; exact (proj1 (proj2 Pf))|].
  split; [exists 0; split; [cbn; lia|unfold meet, overlap; cbn; lia]|].
  split.
  - exists 0. split; [cbn; lia|]. intros (i & Li & _ & G & _). cbn in Li. destruct i; [cbn in G; lia|lia].
  - intros H. assert (L0 : 0 < length [10]) by (cbn; lia). assert (L1 : nth 0 [10] 0 <= nth 0 [10] 0) by lia.
    specialize (H 0 0 L0 L0 eq_refl L1). cbn in H. lia.
Qed.
