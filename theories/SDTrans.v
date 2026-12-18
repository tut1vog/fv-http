(** * SD103-SD109 (file SDTrans): what a protocol translation must do to keep structure

    SD103, heterogeneous carriers.  A hop is a writer and a reader on
    one carrier ([hop U], integrity [HopSI]).  A translating component
    reads on hop A (carrier [UA]) and writes on hop B (carrier [UB]);
    [UA] and [UB] are unrelated types and no footprint is ever compared
    across them.  What crosses is identity only.

    SD104, identity.  Input commit events are the reader messages of A,
    named by position; output write events are the writer messages of
    B, named by [w_id].  [src] maps an output write to the input commit
    it carries.  [TransSource]: every output write carries an input
    commit; [TransInj]: no input commit is carried by two writes
    ([CompSpec.IdPreserving] on the writes).

    SD105, policy.  [pol i]: forward, reject or pending.
    [TransPolicy]: only forwarded commits are written.  A retry is a
    second write of the same commit: it is exactly a failure of
    [TransInj] ([retry_dup]).

    SD106, structure.  [E2EOrigin]: every final reader message is owned
    by an output write that carries an input commit, which is owned by
    an original writer message.  [E2EExclusive]: two final messages never
    come from the same input commit.
    - [e2e_origin]: [HopSI A], [HopSI B] and [TransSource] give
      [E2EOrigin]; [e2e_exclusive]: [TransInj] and [Exclusive] on B's
      reader give [E2EExclusive].
    - Per-hop integrity alone does not compose: [hops_si_not_e2e] (an
      output write that carries no input commit: an injected request),
      [e2e_needs_inj] (one commit written twice), [e2e_needs_exclusive]
      (one write read twice).

    SD107, meaning.  [SemPres]: the content of each output write is
    related by a declared [Rel] to the content of the commit it carries.
    It is a separate property: [origin_not_sem], [sem_not_origin].
    [UnitLocal]/[SharedCtx]: a decoded content is a function of the
    commit's units, or of the units and a shared context;
    [shared_not_local] shows the second does not give the first (see
    [SDTransInst.h2_headers_not_unit_local] for HTTP/2).

    SD108, lifecycle.  Events of the two hops in one trace ([tev]).
    [LifeSafe]: the back end commits only a write whose input commit was
    already committed on A.  Store-and-forward ([SFProfile]: a write
    starts after the commit) and streaming with a gate on the end of the
    message ([StreamProfile]) both give it ([sf_life], [stream_life]),
    given the back end commits only finished, unaborted writes
    ([BReaderOK]).  [stream_ungated]: streaming without the gate lets the
    back end commit a request the front end then cancels. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric.
Import ListNotations.

(** ** SD103 *)
Record hop (U : Type) := Hop { hw : list (wmsg U); hr : list (rmsg U) }.
Arguments Hop {U}. Arguments hw {U}. Arguments hr {U}.

Definition HopSI {U} (h : hop U) : Prop := StructIntegrity (hw h) (hr h).

Inductive decision := DFwd | DRej | DPend.

Section Trans.
  Variables (UA UB : Type) (A : hop UA) (B : hop UB) (src : nat -> option nat).

  (** ** SD104 *)
  Definition TransSource : Prop :=
    forall w, In w (hw B) -> exists i, src (w_id _ w) = Some i /\ i < length (hr A).
  Definition TransInj : Prop :=
    forall w w' i, In w (hw B) -> In w' (hw B) -> src (w_id _ w) = Some i -> src (w_id _ w') = Some i -> w = w'.

  (** ** SD105 *)
  Variable pol : nat -> decision.
  Definition TransPolicy : Prop := forall w i, In w (hw B) -> src (w_id _ w) = Some i -> pol i = DFwd.

  (** ** SD106 *)
  Definition Origin (m : rmsg UB) (i : nat) : Prop :=
    exists w, In w (hw B) /\ Owns m w /\ src (w_id _ w) = Some i.

  Definition E2EOrigin : Prop :=
    forall m, In m (hr B) -> exists i ma wa, Origin m i /\ nth_error (hr A) i = Some ma /\ In wa (hw A) /\ Owns ma wa.

  Definition E2EExclusive : Prop :=
    forall k k' m m' i, nth_error (hr B) k = Some m -> nth_error (hr B) k' = Some m' -> Origin m i -> Origin m' i -> k = k'.

  Theorem e2e_origin : HopSI A -> HopSI B -> TransSource -> E2EOrigin.
  Proof.
    intros SA SB TS m Hm. destruct (SB m Hm) as (w & Iw & Ow). destruct (TS w Iw) as (i & Ei & Li).
    destruct (nth_error (hr A) i) as [ma|] eqn:Ea; [|apply nth_error_None in Ea; lia].
    destruct (SA ma (nth_error_In _ _ Ea)) as (wa & Iwa & Owa).
    exists i, ma, wa. split; [exists w; auto|]. auto.
  Qed.

  Theorem e2e_exclusive : TransInj -> Exclusive (hr B) -> E2EExclusive.
  Proof.
    intros TI Ex k k' m m' i Ek Ek' (w & Iw & [Aw _] & Sw) (w' & Iw' & [Aw' _] & Sw').
    pose proof (TI w w' i Iw Iw' Sw Sw') as <-. apply (Ex k k' m m' Ek Ek'). congruence.
  Qed.

  (** Policy: what is written was forwarded. *)
  Theorem e2e_policy : TransPolicy -> forall m i, Origin m i -> pol i = DFwd.
  Proof. intros TP m i (w & Iw & _ & Sw). exact (TP w i Iw Sw). Qed.

  (** ** SD107 *)
  Variables (CA CB : Type) (ca : nat -> option CA) (cb : nat -> option CB) (Rel : CA -> CB -> Prop).
  Definition SemPres : Prop :=
    forall w i b, In w (hw B) -> src (w_id _ w) = Some i -> cb (w_id _ w) = Some b -> exists a, ca i = Some a /\ Rel a b.
End Trans.

Arguments TransSource {UA UB}. Arguments TransInj {UB}. Arguments TransPolicy {UB}. Arguments Origin {UB}.
Arguments E2EOrigin {UA UB}. Arguments E2EExclusive {UB}. Arguments SemPres {UB} B src {CA CB}.

Definition UnitLocal {K V} (units : nat -> K) (ca : nat -> V) : Prop := forall i i', units i = units i' -> ca i = ca i'.
Definition SharedCtx {K C V} (units : nat -> K) (ctx : nat -> C) (dec : C -> K -> V) (ca : nat -> V) : Prop :=
  forall i, ca i = dec (ctx i) (units i).

Theorem shared_not_local :
  SharedCtx (fun _ => 0) (fun i => i) (fun c _ => c) (fun i => i) /\ ~ UnitLocal (fun _ : nat => 0) (fun i : nat => i).
Proof. split; [intros i; reflexivity|]. intros H. specialize (H 0 1 eq_refl). discriminate H. Qed.

(** ** SD106/SD109: witnesses.  Carrier A: (stream, offset); carrier B: byte offset. *)
Definition sa (s : nat) (u : nat * nat) : Prop := fst u = s /\ snd u < 3.
Definition hopA : hop (nat * nat) := Hop [WM 1 (1, 0) (sa 1); WM 3 (3, 0) (sa 3)] [RM (3, 0) (sa 3); RM (1, 0) (sa 1)].
Definition hopB : hop nat := Hop [WM 0 0 (iv 0 4); WM 1 4 (iv 4 9)] [RM 0 (iv 0 4); RM 4 (iv 4 9)].
Definition srcB (j : nat) : option nat := match j with 0 => Some 0 | 1 => Some 1 | _ => None end.
Definition polB (i : nat) : decision := if Nat.ltb i 2 then DFwd else DRej.

Lemma owns_refl {U} a (f : U -> Prop) i : Owns (RM a f) (WM i a f).
Proof. split; [reflexivity|auto]. Qed.

Theorem trans_nonvacuous :
  HopSI hopA /\ HopSI hopB /\ TransSource hopA hopB srcB /\ TransInj hopB srcB /\ TransPolicy hopB srcB polB /\
  Exclusive (hr hopB) /\ E2EOrigin hopA hopB srcB /\ E2EExclusive hopB srcB.
Proof.
  assert (SA : HopSI hopA).
  { intros m [<-|[<-|[]]]; [exists (WM 3 (3, 0) (sa 3))|exists (WM 1 (1, 0) (sa 1))];
      (split; [cbn; auto|apply owns_refl]). }
  assert (SB : HopSI hopB).
  { intros m [<-|[<-|[]]]; [exists (WM 0 0 (iv 0 4))|exists (WM 1 4 (iv 4 9))]; (split; [cbn; auto|apply owns_refl]). }
  assert (TS : TransSource hopA hopB srcB).
  { intros w [<-|[<-|[]]]; cbn; eexists; (split; [reflexivity|lia]). }
  assert (TI : TransInj hopB srcB).
  { intros w w' i [<-|[<-|[]]] [<-|[<-|[]]]; cbn; congruence. }
  assert (Ex : Exclusive (hr hopB)).
  { intros [|[|j]] [|[|k]] a b Ea Eb E; cbn in Ea, Eb; try discriminate;
      try (destruct j; discriminate); try (destruct k; discriminate); injection Ea as <-; injection Eb as <-;
      cbn in E; congruence. }
  split; [exact SA|]. split; [exact SB|]. split; [exact TS|]. split; [exact TI|].
  split; [intros w i [<-|[<-|[]]] E; cbn in E; injection E as <-; reflexivity|].
  split; [exact Ex|]. split; [exact (e2e_origin _ _ _ _ _ SA SB TS)|exact (e2e_exclusive _ _ _ TI Ex)].
Qed.

(** An injected request: an output write that carries no commit. *)
Definition hopBi : hop nat := Hop [WM 0 0 (iv 0 4); WM 7 4 (iv 4 9)] [RM 0 (iv 0 4); RM 4 (iv 4 9)].

Theorem hops_si_not_e2e : HopSI hopA /\ HopSI hopBi /\ ~ E2EOrigin hopA hopBi srcB.
Proof.
  split; [exact (proj1 trans_nonvacuous)|]. split.
  - intros m [<-|[<-|[]]]; [exists (WM 0 0 (iv 0 4))|exists (WM 7 4 (iv 4 9))]; (split; [cbn; auto|apply owns_refl]).
  - intros H. destruct (H (RM 4 (iv 4 9)) ltac:(cbn; auto)) as (i & _ & _ & (w & Iw & [Aw _] & Sw) & _).
    destruct Iw as [<-|[<-|[]]]; cbn in Aw, Sw; discriminate.
Qed.

(** One commit written twice (a retry). *)
Definition srcD (j : nat) : option nat := match j with 0 => Some 0 | 1 => Some 0 | _ => None end.

Theorem e2e_needs_inj :
  HopSI hopA /\ HopSI hopB /\ TransSource hopA hopB srcD /\ Exclusive (hr hopB) /\ ~ E2EExclusive hopB srcD.
Proof.
  destruct trans_nonvacuous as (SA & SB & _ & _ & _ & Ex & _).
  split; [exact SA|]. split; [exact SB|]. split; [intros w [<-|[<-|[]]]; cbn; eexists; (split; [reflexivity|lia])|].
  split; [exact Ex|]. intros H.
  assert (O0 : Origin hopB srcD (RM 0 (iv 0 4)) 0) by (exists (WM 0 0 (iv 0 4)); split; [cbn; auto|split; [apply owns_refl|reflexivity]]).
  assert (O1 : Origin hopB srcD (RM 4 (iv 4 9)) 0) by (exists (WM 1 4 (iv 4 9)); split; [cbn; auto|split; [apply owns_refl|reflexivity]]).
  specialize (H 0 1 _ _ 0 eq_refl eq_refl O0 O1). discriminate H.
Qed.

Corollary retry_dup : ~ TransInj hopB srcD.
Proof.
  intros TI. destruct e2e_needs_inj as (_ & _ & _ & Ex & N). exact (N (e2e_exclusive _ _ _ TI Ex)).
Qed.

(** One write read as two messages. *)
Definition hopB2 : hop nat := Hop [WM 0 0 (iv 0 4)] [RM 0 (iv 0 4); RM 0 (iv 0 2)].

Theorem e2e_needs_exclusive : HopSI hopB2 /\ TransInj hopB2 srcB /\ ~ E2EExclusive hopB2 srcB.
Proof.
  split.
  - intros m [<-|[<-|[]]]; exists (WM 0 0 (iv 0 4)); (split; [cbn; auto|]); [apply owns_refl|].
    split; [reflexivity|]. unfold iv. intros u Hu. cbn in *. lia.
  - split; [intros w w' i [<-|[]] [<-|[]]; reflexivity|]. intros H.
    assert (O : forall f, (forall u, f u -> iv 0 4 u) -> Origin hopB2 srcB (RM 0 f) 0).
    { intros f F. exists (WM 0 0 (iv 0 4)). split; [cbn; auto|]. split; [|reflexivity]. split; [reflexivity|exact F]. }
    specialize (H 0 1 _ _ 0 eq_refl eq_refl (O _ (fun u H => H)) (O (iv 0 2) ltac:(unfold iv; intros u Hu; lia))).
    discriminate H.
Qed.

(** ** SD107: structure and meaning are independent *)
Theorem origin_not_sem :
  E2EOrigin hopA hopB srcB /\ ~ SemPres hopB srcB (fun i => Some i) (fun j => Some (S j)) eq.
Proof.
  split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 trans_nonvacuous)))))))|].
  intros H. destruct (H (WM 0 0 (iv 0 4)) 0 1 ltac:(cbn; auto) eq_refl eq_refl) as (a & Ea & Ra).
  injection Ea as <-. discriminate Ra.
Qed.

Definition hopBs : hop nat := Hop [WM 0 0 (iv 0 4)] [RM 0 (iv 0 6)].

Theorem sem_not_origin :
  SemPres hopBs srcB (fun i => Some i) (fun j => Some j) eq /\ ~ HopSI hopBs /\ ~ E2EOrigin hopA hopBs srcB.
Proof.
  assert (N : forall w, In w (hw hopBs) -> ~ Owns (RM 0 (iv 0 6)) w).
  { intros w [<-|[]] [_ F]. cbn in F. specialize (F 5 ltac:(unfold iv; lia)). unfold iv in F. lia. }
  split; [intros w i b [<-|[]] Ei Eb; cbn in Ei, Eb; injection Ei as <-; injection Eb as <-; exists 0; auto|].
  split.
  - intros H. destruct (H (RM 0 (iv 0 6)) ltac:(cbn; auto)) as (w & Iw & Ow). exact (N w Iw Ow).
  - intros H. destruct (H (RM 0 (iv 0 6)) ltac:(cbn; auto)) as (i & _ & _ & (w & Iw & Ow & _) & _). exact (N w Iw Ow).
Qed.

(** ** SD108: lifecycle *)
Inductive tev := ACommit (i : nat) | ACancel (i : nat) | BStart (j i : nat) | BFin (j : nat) | BAbort (j : nat) | BCommit (j : nat).

Definition At (tr : list tev) (p : nat) (e : tev) : Prop := nth_error tr p = Some e.

(** The back end commits a request only after its message is complete
    and not aborted (the reader's side: an incomplete message is not a
    request). *)
Definition BReaderOK (tr : list tev) : Prop :=
  forall p j, At tr p (BCommit j) -> exists q, q < p /\ At tr q (BFin j) /\ forall r, r < p -> ~ At tr r (BAbort j).

(** A finished write was started. *)
Definition BWF (tr : list tev) : Prop := forall q j, At tr q (BFin j) -> exists i q0, q0 < q /\ At tr q0 (BStart j i).

(** One input commit per output write. *)
Definition StartUnique (tr : list tev) : Prop := forall q q' j i i', At tr q (BStart j i) -> At tr q' (BStart j i') -> i = i'.

Definition LifeSafe (tr : list tev) : Prop :=
  forall p j, At tr p (BCommit j) -> exists i q q', At tr q (BStart j i) /\ q < p /\ At tr q' (ACommit i) /\ q' < p.

Definition SFProfile (tr : list tev) : Prop :=
  forall q j i, At tr q (BStart j i) -> exists q', q' < q /\ At tr q' (ACommit i).

Definition StreamProfile (tr : list tev) : Prop :=
  forall q q0 j i, At tr q (BFin j) -> At tr q0 (BStart j i) -> exists q', q' < q /\ At tr q' (ACommit i).

Theorem sf_life tr : BReaderOK tr -> BWF tr -> SFProfile tr -> LifeSafe tr.
Proof.
  intros R W S p j E. destruct (R p j E) as (q & Lq & Fq & _). destruct (W q j Fq) as (i & q0 & L0 & S0).
  destruct (S q0 j i S0) as (q' & L' & C'). exists i, q0, q'. repeat split; auto; lia.
Qed.

Theorem stream_life tr : BReaderOK tr -> BWF tr -> StreamProfile tr -> LifeSafe tr.
Proof.
  intros R W S p j E. destruct (R p j E) as (q & Lq & Fq & _). destruct (W q j Fq) as (i & q0 & L0 & S0).
  destruct (S q q0 j i Fq S0) as (q' & L' & C'). exists i, q0, q'. repeat split; auto; lia.
Qed.

Theorem sf_stream tr : SFProfile tr -> BWF tr -> StartUnique tr -> StreamProfile tr.
Proof.
  intros S W U q q0 j i Fq S0. destruct (W q j Fq) as (i' & q1 & L1 & S1). pose proof (U _ _ _ _ _ S0 S1) as <-.
  destruct (S q1 j i S1) as (q' & L' & C'). exists q'. split; [lia|exact C'].
Qed.

Definition tr_ungated : list tev := [BStart 0 0; BFin 0; BCommit 0; ACancel 0].

Theorem stream_ungated : BReaderOK tr_ungated /\ BWF tr_ungated /\ StartUnique tr_ungated /\ ~ LifeSafe tr_ungated.
Proof.
  split.
  - intros p j E. destruct p as [|[|[|[|p]]]]; cbn in E; try discriminate; [|destruct p; discriminate].
    injection E as <-. exists 1. split; [lia|]. split; [reflexivity|].
    intros r Lr A. destruct r as [|[|r]]; cbn in A; [discriminate|discriminate|lia].
  - split.
    + intros q j E. destruct q as [|[|[|[|q]]]]; cbn in E; try discriminate; [|destruct q; discriminate].
      injection E as <-. exists 0, 0. split; [lia|reflexivity].
    + split.
      * intros q q' j i i' E E'. destruct q as [|[|[|[|q]]]]; cbn in E; try discriminate; [|destruct q; discriminate].
        destruct q' as [|[|[|[|q']]]]; cbn in E'; try discriminate; [|destruct q'; discriminate]. congruence.
      * intros H. destruct (H 2 0 eq_refl) as (i & q & q' & _ & _ & C & L).
        destruct q' as [|[|q']]; cbn in C; try discriminate. lia.
Qed.
