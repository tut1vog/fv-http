(** * SD41: controls for the candidate definitions; SD-R15: what loss
    contract executions can show

    The candidate definitions are judged on *configurations*
    ([SDPoint.Cfg]: upstream ends [cs] and head ends [hs], downstream
    consumption ends [ce], message ends [me], head ends [gs]).  This file
    makes the judgement computable and applies it to a fixed set of
    controls.

    - [classify]: one boolean per candidate, each proved equal to the
      Rocq definition ([classify_sound]):
      [Desync] (SD04), [StructViolation] of the consumption trace (frozen,
      via [SDCarrier.h1_struct_iff]), message provenance [MsgViolation]
      (some message not [MClean], SD22), [RefViolation] (SD25), and the
      new [Swallowed] (O18: an upstream request that started before the
      end of the last message, at whose start no message starts).  Two
      diagnostics: truncation and [HeadAgree].
    - Controls.  Negative: [n_pipe] (pipelining), [n_close] (answer after
      the head, then close), [n_trunc] (truncated body), [n_tailclose]
      (closing read discards pipelined requests).  Undecided (O18):
      [n_swallow] (the [SDPoint.refok_allows_swallow] configuration).
      Positive, abstracting published classes: [p_clte] (downstream ends
      early, the rest of the body opens the next message: CL.TE, TE.CL,
      H2.CL), [p_cl0] (downstream ignores the body: CL.0, client-side
      and pause-based desync), [p_0cl] (downstream reads into the next
      request: 0.CL, Expect-based desync), [p_split] (an injected head
      end inside the first request's head: H2.X request splitting),
      [p_head] (message ends agree,
      head ends do not: a head-terminator discrepancy).
      [ctl_*] compute each verdict.
    - [separated]: every two of the five candidates disagree on some
      control: no two are the same definition.
    - SD-R15: [exec_no_swallow].  The [refok_allows_swallow]
      configuration is not reachable by a contract execution: for a
      faithful, stable reader with [MsgFaithful], no upstream request
      that starts before the end of the last message is skipped.  What
      a closing read discards lies after the last message
      ([n_tailclose]). *)

From Stdlib Require Import List Bool Arith Lia Setoid.
From FvHttp Require Import CompSpec CompStream CompTrace SDExecution SDCorrespondence SDLayers SDCarrier SDH1 SDMsg SDObs SDSyntax SDContract SDPoint SDSynObs.
Import ListNotations.

(** ** Bounded quantifiers *)
Fixpoint allb (n : nat) (f : nat -> bool) : bool :=
  match n with 0 => true | S n => allb n f && f n end.
Fixpoint anyb (n : nat) (f : nat -> bool) : bool :=
  match n with 0 => false | S n => anyb n f || f n end.

Lemma allb_spec n f : allb n f = true <-> forall j, j < n -> f j = true.
Proof.
  induction n as [|n IH]; cbn; [split; [intros _ j L; lia|reflexivity]|].
  rewrite andb_true_iff, IH. split.
  - intros (H & E) j L. destruct (Nat.eq_dec j n) as [->|N]; [exact E|apply H; lia].
  - intros H. split; [intros j L; apply H; lia|apply H; lia].
Qed.

Lemma anyb_spec n f : anyb n f = true <-> exists j, j < n /\ f j = true.
Proof.
  induction n as [|n IH]; cbn; [split; [discriminate|intros (j & L & _); lia]|].
  rewrite orb_true_iff, IH. split.
  - intros [(j & L & E)|E]; [exists j; split; [lia|exact E]|exists n; split; [lia|exact E]].
  - intros (j & L & E). destruct (Nat.eq_dec j n) as [->|N]; [right; exact E|left; exists j; split; [lia|exact E]].
Qed.

Lemma false_iff (b : bool) (Pr : Prop) : (b = true <-> Pr) -> (b = false <-> ~ Pr).
Proof. intros (H1 & H2). destruct b; split; intros H; [discriminate|exfalso; exact (H (H1 eq_refl))| |reflexivity].
  intros p. discriminate (H2 p). Qed.

(** ** The candidates and their decision procedures *)

(** O18: an upstream request that started before the end of the last
    message, and at whose start no message starts. *)
Definition Swallowed (cs ce me : list nat) : Prop :=
  exists i, i < length cs /\ prev cs i < nth (pred (length me)) me 0 /\ forall j, j < length me -> ms ce j <> prev cs i.

Definition MsgViolation (cs ce me : list nat) : Prop := exists j, j < length me /\ ~ MClean cs ce me j.

Lemma dwf_incr ce me gs : DWF ce me gs -> Incr ce.
Proof. intros (L1 & _ & H) j L. destruct (H j ltac:(lia)) as (A1 & A2 & A3). unfold ms in A1. lia. Qed.

Section Dec.
  Variables (cs hs ce me gs : list nat).

  Definition incrb := allb (length cs) (fun j => prev cs j <? nth j cs 0).
  Lemma incrb_spec : incrb = true <-> Incr cs.
  Proof. unfold incrb, Incr. rewrite allb_spec. repeat setoid_rewrite Nat.ltb_lt. reflexivity. Qed.

  Definition uwfb := incrb && ((length hs =? length cs) &&
    allb (length cs) (fun i => (prev cs i <? nth i hs 0) && (nth i hs 0 <=? nth i cs 0))).
  Lemma uwfb_spec : uwfb = true <-> UWF cs hs.
  Proof.
    unfold uwfb, UWF. rewrite !andb_true_iff, incrb_spec, Nat.eqb_eq, allb_spec.
    repeat setoid_rewrite andb_true_iff. repeat setoid_rewrite Nat.ltb_lt. repeat setoid_rewrite Nat.leb_le. reflexivity.
  Qed.

  Definition dwfb := (length ce =? length me) && ((length gs =? length me) &&
    allb (length me) (fun j => (ms ce j <? nth j gs 0) && ((nth j gs 0 <=? nth j me 0) && (nth j me 0 <=? nth j ce 0)))).
  Lemma dwfb_spec : dwfb = true <-> DWF ce me gs.
  Proof.
    unfold dwfb, DWF. rewrite !andb_true_iff, !Nat.eqb_eq, allb_spec.
    repeat setoid_rewrite andb_true_iff. repeat setoid_rewrite Nat.ltb_lt. repeat setoid_rewrite Nat.leb_le. reflexivity.
  Qed.

  Definition rangeb (es : list nat) := allb (length es) (fun j => (0 <? length cs) && (nth j es 0 <=? nth (pred (length cs)) cs 0)).
  Lemma rangeb_inrange : rangeb me = true <-> InRange cs me.
  Proof. unfold rangeb, InRange. rewrite allb_spec. repeat setoid_rewrite andb_true_iff. repeat setoid_rewrite Nat.ltb_lt. repeat setoid_rewrite Nat.leb_le. reflexivity. Qed.
  Lemma rangeb_within : rangeb ce = true <-> Within cs ce.
  Proof. unfold rangeb, Within. rewrite allb_spec. repeat setoid_rewrite andb_true_iff. repeat setoid_rewrite Nat.ltb_lt. repeat setoid_rewrite Nat.leb_le. reflexivity. Qed.

  Definition oeqb (x y : option nat) : bool :=
    match x, y with Some a, Some b => a =? b | None, None => true | _, _ => false end.
  Lemma oeqb_spec x y : oeqb x y = true <-> x = y.
  Proof. destruct x, y; cbn; rewrite ?Nat.eqb_eq; split; congruence. Qed.

  Definition desyncb := anyb (length ce) (fun j => negb (oeqb (nth_error ce j) (nth_error cs j))).
  Lemma desyncb_spec : desyncb = true <-> Desync cs ce.
  Proof.
    unfold desyncb, Desync. rewrite anyb_spec. setoid_rewrite negb_true_iff.
    setoid_rewrite (false_iff _ _ (oeqb_spec _ _)). reflexivity.
  Qed.

  Definition almostb := allb (length ce) (fun j => implb (S j <? length ce) (nth j ce 0 =? nth j cs 0)) &&
    ((length ce <=? length cs) && allb (length ce) (fun j => implb (S j =? length ce) (nth j ce 0 <=? nth j cs 0))).
  Lemma almostb_spec : almostb = true <-> AlmostBoundary cs ce.
  Proof.
    unfold almostb, AlmostBoundary. rewrite !andb_true_iff, !allb_spec, Nat.leb_le. split.
    - intros (H1 & L & H3). split; [|split; [exact L|]].
      + intros j Lj. assert (Lj' : j < length ce) by lia. specialize (H1 j Lj').
        rewrite (proj2 (Nat.ltb_lt _ _) Lj) in H1. cbn in H1. apply Nat.eqb_eq, H1.
      + intros j Ej. assert (Lj' : j < length ce) by lia. specialize (H3 j Lj').
        rewrite (proj2 (Nat.eqb_eq _ _) Ej) in H3. cbn in H3. apply Nat.leb_le, H3.
    - intros (H1 & L & H3). split; [|split; [exact L|]].
      + intros j Lj. destruct (Nat.ltb_spec (S j) (length ce)) as [l|l]; cbn; [apply Nat.eqb_eq, H1, l|reflexivity].
      + intros j Lj. destruct (Nat.eqb_spec (S j) (length ce)) as [e|e]; cbn; [apply Nat.leb_le, H3, e|reflexivity].
  Qed.

  Definition structb := anyb (length ce) (fun j => anyb (length cs) (fun i =>
    overlapb (prev ce j) (nth j ce 0) (prev cs i) (nth i cs 0) && negb (prev ce j =? prev cs i))).

  Lemma structb_csrc : structb = true <-> exists j, j < length ce /\ exists i, csrc cs ce j i KData.
  Proof.
    unfold structb, csrc, overlap. rewrite anyb_spec. setoid_rewrite anyb_spec. unfold overlapb.
    repeat setoid_rewrite andb_true_iff. repeat setoid_rewrite Nat.ltb_lt. setoid_rewrite negb_true_iff. split.
    - intros (j & Lj & i & Li & O & E). exists j. split; [exact Lj|]. exists i.
      split; [exact Li|]. split; [exact O|]. rewrite E. reflexivity.
    - intros (j & Lj & i & Li & O & E). exists j. split; [exact Lj|]. exists i.
      split; [exact Li|]. split; [exact O|]. destruct (prev ce j =? prev cs i); [discriminate|reflexivity].
  Qed.

  (** The frozen [StructViolation], on the consumption trace. *)
  Lemma structb_spec : structb = true <-> StructViolation (ctrace cs ce).
  Proof.
    rewrite structb_csrc. split.
    - intros (j & Lj & i & M). exists j, (cd cs ce j), i. split.
      + rewrite ctrace_commits, nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (length ce)); [reflexivity|lia].
      + cbn [d_src cd]. apply csrc_list_spec. exact M.
    - intros (j & d & i & Ej & Hi). destruct (ctrace_provenance cs ce j d Ej) as (Lj & Ed).
      rewrite Ed in Hi. apply csrc_list_spec in Hi. exists j. split; [exact Lj|]. exists i. exact Hi.
  Qed.

  Definition mcleanb (j : nat) := anyb (length cs) (fun i => (ms ce j =? prev cs i) && (nth j me 0 <=? nth i cs 0)).
  Definition msgb := anyb (length me) (fun j => negb (mcleanb j)).
  Lemma msgb_spec : UWF cs hs -> DWF ce me gs -> InRange cs me -> msgb = true <-> MsgViolation cs ce me.
  Proof.
    intros U D Hr. unfold msgb, MsgViolation. rewrite anyb_spec. split.
    - intros (j & Lj & N). exists j. split; [exact Lj|]. rewrite (mclean_iff cs hs ce me gs j U D Hr Lj).
      apply negb_true_iff in N. revert N. apply false_iff. unfold mcleanb. rewrite anyb_spec.
      repeat setoid_rewrite andb_true_iff. repeat setoid_rewrite Nat.eqb_eq. repeat setoid_rewrite Nat.leb_le. reflexivity.
    - intros (j & Lj & N). exists j. split; [exact Lj|]. apply negb_true_iff.
      rewrite (mclean_iff cs hs ce me gs j U D Hr Lj) in N. revert N. apply false_iff. unfold mcleanb. rewrite anyb_spec.
      repeat setoid_rewrite andb_true_iff. repeat setoid_rewrite Nat.eqb_eq. repeat setoid_rewrite Nat.leb_le. reflexivity.
  Qed.

  Definition refokb (j : nat) := anyb (length cs) (fun i =>
    (ms ce j =? prev cs i) && ((nth j gs 0 =? nth i hs 0) && (nth j me 0 <=? nth i cs 0))).
  Lemma refokb_spec j : refokb j = true <-> RefOK cs hs ce me gs j.
  Proof.
    unfold refokb, RefOK. rewrite anyb_spec. repeat setoid_rewrite andb_true_iff.
    repeat setoid_rewrite Nat.eqb_eq. repeat setoid_rewrite Nat.leb_le. reflexivity.
  Qed.

  Definition refb := anyb (length me) (fun j => negb (refokb j)).
  Lemma refb_spec : refb = true <-> RefViolation cs hs ce me gs.
  Proof.
    unfold refb, RefViolation. rewrite anyb_spec. setoid_rewrite negb_true_iff.
    setoid_rewrite (false_iff _ _ (refokb_spec _)). reflexivity.
  Qed.

  Definition swallowb := anyb (length cs) (fun i =>
    (prev cs i <? nth (pred (length me)) me 0) && allb (length me) (fun j => negb (ms ce j =? prev cs i))).
  Lemma swallowb_spec : swallowb = true <-> Swallowed cs ce me.
  Proof.
    unfold swallowb, Swallowed. rewrite anyb_spec. repeat setoid_rewrite andb_true_iff. repeat setoid_rewrite Nat.ltb_lt.
    setoid_rewrite allb_spec. setoid_rewrite negb_true_iff. setoid_rewrite Nat.eqb_neq. reflexivity.
  Qed.

  Definition truncb := anyb (length me) (fun j => anyb (length cs) (fun i =>
    (ms ce j =? prev cs i) && ((nth j gs 0 =? nth i hs 0) && (nth j me 0 <? nth i cs 0)))).
  Lemma truncb_spec : truncb = true <-> exists j, j < length me /\ RefTrunc cs hs ce me gs j.
  Proof.
    unfold truncb, RefTrunc. rewrite anyb_spec. setoid_rewrite anyb_spec. repeat setoid_rewrite andb_true_iff.
    repeat setoid_rewrite Nat.eqb_eq. repeat setoid_rewrite Nat.ltb_lt. reflexivity.
  Qed.

  Definition agreeb := allb (length me) (fun j => allb (length cs) (fun i =>
    implb ((ms ce j =? prev cs i) && (nth j me 0 <=? nth i cs 0)) (nth j gs 0 =? nth i hs 0))).
  Lemma agreeb_spec : agreeb = true <-> HeadAgree cs hs ce me gs.
  Proof.
    unfold agreeb, HeadAgree. rewrite allb_spec. setoid_rewrite allb_spec. split.
    - intros H j i Lj Li E M. specialize (H j Lj i Li).
      rewrite (proj2 (Nat.eqb_eq _ _) E), (proj2 (Nat.leb_le _ _) M) in H. cbn in H. apply Nat.eqb_eq, H.
    - intros H j Lj i Li. destruct (Nat.eqb_spec (ms ce j) (prev cs i)) as [E|E]; [|reflexivity].
      destruct (Nat.leb_spec (nth j me 0) (nth i cs 0)) as [M|M]; [|reflexivity].
      cbn. apply Nat.eqb_eq, (H j i Lj Li E M).
  Qed.
End Dec.

(** ** Verdicts *)
Record Verdict := V { v_desync : bool; v_struct : bool; v_msg : bool; v_ref : bool; v_swallow : bool;
                      v_trunc : bool; v_agree : bool }.

Definition wfb (c : Cfg) : bool :=
  uwfb (c_cs c) (c_hs c) && (dwfb (c_ce c) (c_me c) (c_gs c) && (rangeb (c_cs c) (c_me c) && rangeb (c_cs c) (c_ce c))).

Lemma wfb_spec c : wfb c = true <-> CWF c /\ Within (c_cs c) (c_ce c).
Proof.
  unfold wfb, CWF. rewrite !andb_true_iff, uwfb_spec, dwfb_spec, rangeb_inrange, rangeb_within. tauto.
Qed.

Definition classify (c : Cfg) : Verdict :=
  V (desyncb (c_cs c) (c_ce c)) (structb (c_cs c) (c_ce c)) (msgb (c_cs c) (c_ce c) (c_me c))
    (refb (c_cs c) (c_hs c) (c_ce c) (c_me c) (c_gs c)) (swallowb (c_cs c) (c_ce c) (c_me c))
    (truncb (c_cs c) (c_hs c) (c_ce c) (c_me c) (c_gs c)) (agreeb (c_cs c) (c_hs c) (c_ce c) (c_me c) (c_gs c)).

Theorem classify_sound c : wfb c = true ->
  (v_desync (classify c) = true <-> Desync (c_cs c) (c_ce c)) /\
  (v_struct (classify c) = true <-> StructViolation (ctrace (c_cs c) (c_ce c))) /\
  (v_msg (classify c) = true <-> MsgViolation (c_cs c) (c_ce c) (c_me c)) /\
  (v_ref (classify c) = true <-> RefViolation (c_cs c) (c_hs c) (c_ce c) (c_me c) (c_gs c)) /\
  (v_swallow (classify c) = true <-> Swallowed (c_cs c) (c_ce c) (c_me c)) /\
  (v_trunc (classify c) = true <-> exists j, j < length (c_me c) /\ RefTrunc (c_cs c) (c_hs c) (c_ce c) (c_me c) (c_gs c) j) /\
  (v_agree (classify c) = true <-> HeadAgree (c_cs c) (c_hs c) (c_ce c) (c_me c) (c_gs c)).
Proof.
  intros Wf. apply wfb_spec in Wf. destruct Wf as ((U & D & Hr) & _).
  split; [apply desyncb_spec|]. split; [apply structb_spec|]. split; [exact (msgb_spec _ _ _ _ _ U D Hr)|].
  split; [apply refb_spec|]. split; [apply swallowb_spec|]. split; [apply truncb_spec|apply agreeb_spec].
Qed.

(** ** Controls

    Two upstream requests of 10 bytes with 4-byte heads ([cs = [10; 20]],
    [hs = [4; 14]]) unless stated otherwise. *)
Definition mk cs hs ce me gs := {| c_cs := cs; c_hs := hs; c_ce := ce; c_me := me; c_gs := gs |}.

(** Negative: ordinary pipelining. *)
Definition n_pipe := mk [10; 20] [4; 14] [10; 20] [10; 20] [4; 14].
(** Negative: the downstream answers after the head of the first request
    and closes (early response, or a rejection after a partial read). *)
Definition n_close := mk [10; 20] [4; 14] [4] [4] [4].
(** Negative: the first message loses two body bytes (content, not
    structure: SD33). *)
Definition n_trunc := mk [10; 20] [4; 14] [10; 20] [8; 20] [4; 14].
(** Negative: a closing read; the pipelined second request is discarded
    ([Connection: close]). *)
Definition n_tailclose := mk [10; 20] [4; 14] [20] [10] [4].
(** Undecided (O18): the [refok_allows_swallow] configuration; the
    second of three requests is consumed as discarded bytes. *)
Definition n_swallow := mk [3; 6; 9] [1; 4; 7] [6; 9] [3; 9] [1; 7].
(** Positive: the downstream ends the first message early; the rest of
    its body opens the next message, which runs into the second request
    (CL.TE, TE.CL, H2.CL at the downgraded hop). *)
Definition p_clte := mk [10; 20] [4; 14] [7; 20] [7; 20] [4; 12].
(** Positive: the downstream does not read the body; the body is read as
    a request (CL.0, H2.0, client-side and pause-based desync). *)
Definition p_cl0 := mk [10; 20] [4; 14] [4; 10; 20] [4; 10; 20] [4; 8; 14].
(** Positive: the downstream reads the head of the second request as the
    body of the first, then the second body as a request (0.CL,
    Expect-based desync). *)
Definition p_0cl := mk [10; 20] [4; 14] [14; 20] [14; 20] [4; 17].
(** Positive: a header injected by the writer (a newline in an HTTP/2
    header value, written into an HTTP/1.1 head) ends the head and the
    message inside the first request's head; the rest of that head opens
    the next message (H2.X request splitting, H2.TE via header
    injection). The writer's requests are what it meant to send. *)
Definition p_split := mk [10; 20] [4; 14] [2; 10; 20] [2; 10; 20] [2; 4; 14].
(** Positive for the reference only: message ends agree, head ends do not
    (one hop ends the head at a terminator the other does not accept). *)
Definition p_head := mk [10] [4] [10] [10] [7].

Theorem ctl_n_pipe : wfb n_pipe = true /\ classify n_pipe = V false false false false false false true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem ctl_n_close : wfb n_close = true /\ classify n_close = V true false false false false true true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem ctl_n_trunc : wfb n_trunc = true /\ classify n_trunc = V false false false false false true true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem ctl_n_tailclose : wfb n_tailclose = true /\ classify n_tailclose = V true true false false false false true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem ctl_n_swallow : wfb n_swallow = true /\ classify n_swallow = V true true false false true false true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem ctl_p_clte : wfb p_clte = true /\ classify p_clte = V true true true true true true true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem ctl_p_cl0 : wfb p_cl0 = true /\ classify p_cl0 = V true true true true false true true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem ctl_p_0cl : wfb p_0cl = true /\ classify p_0cl = V true true true true true false true.
Proof. split; vm_compute; reflexivity. Qed.
Theorem ctl_p_split : wfb p_split = true /\ classify p_split = V true true true true false false false.
Proof. split; vm_compute; reflexivity. Qed.
Theorem ctl_p_head : wfb p_head = true /\ classify p_head = V false false false true false false false.
Proof. split; vm_compute; reflexivity. Qed.

Definition controls := [n_pipe; n_close; n_trunc; n_tailclose; n_swallow; p_clte; p_cl0; p_0cl; p_split; p_head].

Inductive Cand := CDesync | CStruct | CMsg | CRef | CSwallow.
Definition cand (k : Cand) (v : Verdict) : bool :=
  match k with CDesync => v_desync v | CStruct => v_struct v | CMsg => v_msg v | CRef => v_ref v | CSwallow => v_swallow v end.

Local Ltac wit c :=
  exists c; split; [unfold controls; repeat (first [left; reflexivity|right])|];
  split; [vm_compute; reflexivity|vm_compute; intros H; discriminate H].

(** No two candidates are the same definition. *)
Theorem separated k1 k2 : k1 <> k2 ->
  exists c, In c controls /\ wfb c = true /\ cand k1 (classify c) <> cand k2 (classify c).
Proof.
  intros N. destruct k1, k2; try (exfalso; apply N; reflexivity);
    first [wit n_close | wit n_tailclose | wit n_swallow | wit p_head].
Qed.

(** ** SD-R15: no swallowed request on contract executions *)
Section Exec.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.
  Hypotheses (Hf : faithful_tr wbytes view R P mr) (Hs : accept_stable mr).
  Variable me : list A -> nat.
  Hypothesis Hmf : MsgFaithful A W Q' wbytes P mr me.

  Theorem exec_no_swallow s t : (forall w, P w -> wbytes w <> []) -> Exec A W Q' wbytes P mr (s :: t) ->
    ~ Swallowed (ends A W wbytes (s_fwd A W Q' s)) (recf A W Q' (s :: t)) (recm A W Q' wbytes me (s :: t)).
  Proof.
    intros Ne X (i & Li & Lt & Hn).
    pose proof (exec_reach _ _ _ _ _ _ s t X) as Hr.
    pose proof (trace_safe _ _ _ _ wbytes view R P mr Hf Hs s Hr) as (F & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lgf. rewrite length_map in Lgf.
    destruct (exec_ends_nms _ _ _ _ wbytes view R P mr Hf Hs me Hmf _ X s t eq_refl) as (Lm & Lf & HE).
    destruct (runrec_inv _ _ _ _ wbytes view R P mr Hf Hs s _ (exec_runrec _ _ _ _ _ _ _ X s t eq_refl)) as (_ & RI).
    rewrite length_ends in Li.
    rewrite (prev_ends _ _ wbytes _ i Li) in Lt, Hn.
    assert (Lin : i < length (s_got A W Q' s)).
    { destruct (Nat.lt_ge_cases i (length (s_got A W Q' s))) as [l|l]; [exact l|exfalso].
      rewrite Lm in Lt. destruct (length (s_got A W Q' s)) as [|n] eqn:En.
      - rewrite nth_overflow in Lt by lia. lia.
      - cbn [pred] in Lt. rewrite (proj1 (HE n ltac:(lia))) in Lt.
        pose proof (cum_mono _ _ wbytes (s_fwd A W Q' s) (S n) i l). lia. }
    apply (Hn i ltac:(lia)). unfold ms. destruct i as [|k]; [reflexivity|].
    cbn [prev]. apply RI; [lia|left; lia].
  Qed.
End Exec.
