(** * P3-I baseline (P310): the three answers of P3-I in one statement

    - [P3Stateless] (P302): over any input and output events, a profile
      is observationally stateless exactly when its observations are the
      free iteration of their first outputs ([stateless_iff]); history
      independence is sufficient ([histindep_stateless]) and not
      necessary ([hi_witness]); residual closure is necessary
      ([stateless_residual]).
    - [P3Conservative] (P306-P308): on the fixed HTTP/1.1 observation
      domain, the embedding of Profile v1 and v2 keeps the single-read
      outcome, the acceptance language and the connection observation of
      the reader; v1 -> v2 -> P3 equals v1 -> P3; on readers that make
      progress the embedding is injective; extended contracts lift from
      single reads to connections ([TLe]).
    - [P3Strict] (P309): on the same domain a two-state, deterministic
      profile with well-formed readers has connection observations no
      stateless profile has, while on the single-read domain it is a v1
      profile; on externally supplied inputs the one-entry table is not
      stateless either.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec H1Infer Coverage ImplContract ResidualDomain ParserSpace
  PrefixSufficient StreamRealize ExtContract INVCore P3Core P3Embed.
Import ListNotations.

(** ** History independence is not necessary: an instance *)

Definition hi_cont (o : option nat) : option nat := o.

(** [1] continues with [0]; [0] and [2] end the run.  The second phase
    no longer reads [2], an input no continuing output leads to. *)
Definition hi_r (x : nat) (o : option nat) : Prop :=
  (x = 1 /\ o = Some 0) \/ (x = 0 /\ o = None) \/ (x = 2 /\ o = None).
Definition hi_r' (x : nat) (o : option nat) : Prop := (x = 1 /\ o = Some 0) \/ (x = 0 /\ o = None).

Theorem hi_witness : Stateless hi_cont (phase hi_cont hi_r hi_r') /\
  exists s s', Live hi_cont (phase hi_cont hi_r hi_r') s /\ Live hi_cont (phase hi_cont hi_r hi_r') s' /\
    forall Q, ~ HistIndep hi_cont (phase hi_cont hi_r hi_r') Q.
Proof.
  assert (Hs : forall x o y, hi_r x o -> hi_cont o = Some y -> forall o', hi_r y o' <-> hi_r' y o').
  { intros x o y [(_ & ->)|[(_ & ->)|(_ & ->)]] C; cbn in C; try discriminate.
    injection C as <-. intros o'. unfold hi_r, hi_r'. split; [intros [H|[H|(H & _)]]; [left|right|]; try exact H; discriminate|].
    intros [H|H]; [left|right; left]; exact H. }
  destruct (histindep_not_necessary hi_cont hi_r hi_r' Hs) as (S & K).
  destruct (K (ex_intro _ 1 (ex_intro _ (Some 0) (ex_intro _ 0 (conj (or_introl (conj eq_refl eq_refl)) eq_refl)))))
    as (L & N); [exists 2, None; split; [right; right; split; reflexivity|intros [(H & _)|(H & _)]; discriminate]|].
  split; [exact S|]. exists false, true. split; [apply RInit; reflexivity|split; [exact L|exact N]].
Qed.

(** ** The three propositions *)

Definition P3Stateless : Prop :=
  (forall (In Out : Type) (cont : Out -> option In) (P : @SP In Out), Stateless cont P <-> Decomp cont P) /\
  (forall (In Out : Type) (cont : Out -> option In) (P : @SP In Out) R,
     HistIndep cont P R -> (exists s, sp_init P s) -> Stateless cont P) /\
  (forall (In Out : Type) (cont : Out -> option In) (P : @SP In Out), Stateless cont P -> ResidualClosed cont P) /\
  (exists P : @SP nat (option nat), Stateless hi_cont P /\ forall Q, ~ HistIndep hi_cont P Q).

Definition P3Conservative : Prop :=
  (forall M x os, Obs hcont (of_parser M) x os <-> Conn M x os) /\
  (forall b D S Mr x o, Obs1 (iota2 b D S Mr) x o <-> ext_model b (gamma D S) Mr x = o) /\
  (forall b x, (exists o, Obs1 (iota1 b) x o /\ acc o = true) <-> facc b x = true) /\
  (forall b D Mr, ObsEq hcont (iota2 b D empty Mr) (iota1 b)) /\
  (forall M M', Progress M -> Progress M' -> ObsEq hcont (of_parser M) (of_parser M') -> forall x, M x = M' x) /\
  (forall b D S Mr, WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr ->
     forall x, exists os, Obs hcont (iota2 b D S Mr) x os /\ forall os', Obs hcont (iota2 b D S Mr) x os' -> os' = os) /\
  (forall D S Mr I b, WellFormedPlus Mr -> Compatible (gamma D S) (spec b) Mr -> ExtContract D S Mr I b ->
     forall x os, Obs hcont (of_parser I) x os -> exists os', Obs hcont (iota2 b D S Mr) x os' /\ TLe os os').

Definition P3Strict : Prop :=
  (exists P : HP3,
     (forall s x o o' s1 s2, sp_step P s x o s1 -> sp_step P s x o' s2 -> o = o' /\ s1 = s2) /\
     ~ Stateless hcont P /\
     (forall M, ~ ObsEq hcont P (of_parser M)) /\
     (forall b D S Mr, ~ ObsEq hcont P (iota2 b D S Mr)) /\
     (forall x o, Obs1 P x o <-> Obs1 (iota1 lenient) x o)) /\
  (forall (In Out : Type) (P : @SP In Out), exists R, forall x o, Obs1 P x o <-> Obs1 (of_rel R) x o) /\
  ~ SStateless table.

Theorem p3_stateless_baseline : P3Stateless.
Proof.
  split; [intros In Out cont P; apply stateless_iff|].
  split; [intros In Out cont P R; apply histindep_stateless|].
  split; [intros In Out cont P; apply stateless_residual|].
  destruct hi_witness as (S & _ & _ & _ & _ & N). exists (phase hi_cont hi_r hi_r'). split; [exact S|exact N].
Qed.

Theorem p3_conservative_baseline : P3Conservative.
Proof.
  split; [exact of_parser_obs|]. split; [exact iota2_first|]. split; [exact iota1_accept|].
  split; [exact iota2_empty|]. split; [exact obseq_reader|]. split; [exact iota2_conn|]. exact ext_contract_conn.
Qed.

Theorem p3_strict_baseline : P3Strict.
Proof.
  split; [|split; [intros In Out P; exact (first_obs_collapse P)|exact table_strict]].
  exists (keep1 lenient). destruct p3_strict as (_ & _ & _ & _ & _).
  destruct keep1_strict as (_ & _ & N).
  split; [intros s x o o' s1 s2; apply keep1_functional|]. split; [exact N|].
  split; [intros M E; exact (N (obseq_stateless _ _ E (iota_stateless M)))|].
  split; [intros b D S Mr E; exact (N (obseq_stateless _ _ E (iota_stateless _)))|].
  apply keep1_first.
Qed.

Theorem p3_i_baseline : P3Stateless /\ P3Conservative /\ P3Strict.
Proof. exact (conj p3_stateless_baseline (conj p3_conservative_baseline p3_strict_baseline)). Qed.
