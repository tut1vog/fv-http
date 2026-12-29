(** * SD-2.0-III: histories without the gateway's record (SD2-27, SD2-28)

    [TRJoint] takes an octet for an exchange only from the one response
    that the gateway recorded for it.  Here that record is dropped: any
    octets on a way back can be put to any exchange.

    - [Core2F]: the eight conditions of [TRDown.Core2], word for word, of
      such histories.  [core2_free]: on the older histories it is
      [Core2]; the baseline is not changed.
    - [one_response]: an older history hands on octets of one response to
      an exchange at most, so an interim response and the final one
      cannot both be handed on there.
    - [mute_core]: where no message names its source, [Sourced] asks for
      nothing, and the core is the seven other conditions. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Histories without the gateway's record *)
Definition laid (h : hist) : option state := play false start (deeds h).
(** The response that a conversion was made of was read; nobody has to
    have settled on it. *)
Definition SourceF (h : hist) (v : conv) : Prop := let (c, k) := cv_key v in
  exists y q, nth_error (reads_in (wire c h)) k = Some y /\ request_at (wire c h) (rd_owner y) q /\ cv_in v = h1rsp (rd_rsp y) /\ (cv_head v = true <-> req_method q = Response.s_HEAD).
Inductive Laid : hist -> state -> Prop :=
| Ld_none : Laid [] start
| Ld_more h s x s' : Laid h s -> play false s (tn_acts x) = Some s' -> Tied (st_log s') (h ++ [x]) -> (forall v, In v (tn_convs x) -> SourceF (h ++ [x]) v) -> Laid (h ++ [x]) s'.
Definition Happened (h : hist) : Prop := exists s, Laid h s.
Theorem laid_state h s : Laid h s -> laid h = Some s.
Proof. unfold laid. induction 1 as [|h s x s' _ IH P _ _]; [reflexivity|]. now rewrite deeds_app, play_app, IH, deeds_one. Qed.
Theorem actual_laid h s : Actual h s -> Laid h s.
Proof.
  induction 1 as [|h s x s' _ IH P T C]; [constructor|]. apply (Ld_more _ _ _ _ IH (play_free _ _ _ _ P) T). intros v I. specialize (C v I). unfold Source, SourceF in *. destruct (cv_key v) as [c k]. exact (proj2 C).
Qed.
Theorem laid_prefix h h' s' : Laid (h ++ h') s' -> exists s, Laid h s.
Proof.
  revert s'. induction h' as [|x h' IH] using rev_ind; intros s' A; [rewrite app_nil_r in A; eauto|]. rewrite app_assoc in A. inversion A as [E|h0 s x0 s0 A0 P T C E Es]; [now destruct (h ++ h')|]. apply app_inj_tail in E as [-> ->]. exact (IH _ A0).
Qed.
Corollary account_laid h s : account h = Some s -> laid h = Some s.
Proof. apply play_free. Qed.

(** ** The core, of what happened *)
(** The eight conditions of [Core2], word for word, of the state that the
    octets are in. *)
Record Core2At (s : state) (d : tale) : Prop := {
  at_boundary : BoundaryOK s; at_sent : Right s; at_link : forall v, In v (convs (base d)) -> Linked (st_log s) (base d) v; at_living : Living d;
  at_sourced : forall i l c k, In (Sub (Open i l (Some (c, k)))) d -> Made s (base d) i l c k;
  at_switch : forall c, ~ BadSwitch (wire c (base d)); at_hop : Answers s (base d); at_ends : EndGrounded (base d) }.
Definition Core2F (d : tale) : Prop := exists s, laid (base d) = Some s /\ Core2At s d.
Theorem core2_at d s : account (base d) = Some s -> (Core2 d <-> Core2At s d).
Proof.
  intros Q. split.
  - intros [(s1 & E1 & B) (s2 & E2 & J) (s3 & E3 & L) Lv (s4 & E4 & S) W (s5 & E5 & H) E]. rewrite Q in E1, E2, E3, E4, E5. injection E1 as <-. injection E2 as <-. injection E3 as <-. injection E4 as <-. injection E5 as <-. now constructor.
  - intros [B J L Lv S W H E]. constructor; try assumption; exists s; auto.
Qed.
(** Where the gateway keeps to its record, nothing has changed. *)
Theorem core2_free d : Real (base d) -> (Core2F d <-> Core2 d).
Proof.
  intros (s & A). pose proof (actual_account _ _ A) as Q. rewrite (core2_at _ _ Q). split; [intros (s1 & E & C)|intros C; exists s; split; [exact (account_laid _ _ Q)|exact C]]. rewrite (account_laid _ _ Q) in E. now injection E as <-.
Qed.
Theorem core2_wide d : Core2 d -> Core2F d.
Proof. intros C. pose proof C as [(s & Q & _) _ _ _ _ _ _ _]. exists s. split; [exact (account_laid _ _ Q)|exact (proj1 (core2_at _ _ Q) C)]. Qed.

(** ** Without a word on the sources *)
(** [Sourced] asks nothing of a message that names none: the core is then
    the seven other conditions, and these do not depend on what is named. *)
Definition mute (d : tale) : tale := map (fun x => match x with Sub (Open i l _) => Sub (Open i l None) | _ => x end) d.
Lemma mute_base d : base (mute d) = base d.
Proof. unfold base, mute. induction d as [|x d IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. now destruct x as [x|[]]. Qed.
Lemma mute_phase i d : phase_of i (mute d) = phase_of i d.
Proof.
  unfold phase_of. generalize (Some Ready). induction d as [|x d IH]; intros o; [reflexivity|]. cbn [mute map fold_left]. fold (mute d). rewrite IH. f_equal. destruct o as [p|], x as [x|[]]; reflexivity.
Qed.
Lemma mute_none d i l k : ~ In (Sub (Open i l (Some k))) (mute d).
Proof. intros I. apply in_map_iff in I as (x & E & _). destruct x as [x|[]]; discriminate E. Qed.
Theorem mute_core d : Core2F d <-> Core2F (mute d) /\ exists s, laid (base d) = Some s /\ forall i l c k, In (Sub (Open i l (Some (c, k)))) d -> Made s (base d) i l c k.
Proof.
  assert (Lv : Living (mute d) <-> Living d) by (split; intros L i; [rewrite <- mute_phase|rewrite mute_phase]; apply L). split.
  - intros (s & Q & [C1 C2 C3 C4 C5 C6 C7 C8]). split; [|exists s; auto]. exists s. rewrite mute_base. split; [exact Q|]. constructor; rewrite ?mute_base; try assumption; [now apply Lv|]. intros i l c k I. destruct (mute_none _ _ _ _ I).
  - intros ((s & Q & [C1 C2 C3 C4 C5 C6 C7 C8]) & s1 & Q1 & S). rewrite mute_base in *. rewrite Q in Q1. injection Q1 as <-. exists s. split; [exact Q|]. constructor; try assumption. now apply Lv.
Qed.

(** ** One response to an exchange, where the gateway keeps to its record *)
(** So a history with a record cannot say that an interim response and the
    final one were both handed on. *)
Theorem one_response h s e1 e2 e3 i c x n c' x' n' : account h = Some s -> deeds h = e1 ++ Copy i c x n :: e2 ++ Copy i c' x' n' :: e3 ->
  c = c' /\ exists k a b, nth_error (p_heard (st_pipe s c)) k = Some (a, b) /\ a <= x /\ x + n <= b /\ a <= x' /\ x' + n' <= b.
Proof.
  unfold account. intros Q E. rewrite E, play_app in Q. destruct (play true start e1) as [s1|] eqn:P1; [|discriminate Q]. cbn [play negb orb] in Q. destruct (true_put s1 _) eqn:T1; [|discriminate Q]. destruct (does s1 _) as [s2|] eqn:D1; [|discriminate Q].
  rewrite play_app in Q. destruct (play true s2 e2) as [s3|] eqn:P2; [|discriminate Q]. cbn [play negb orb] in Q. destruct (true_put s3 _) eqn:T2; [|discriminate Q]. destruct (does s3 _) as [s4|] eqn:D2; [|discriminate Q].
  pose proof (play_run _ _ _ _ (R_start true) P1) as R1. pose proof (R_step _ _ _ _ R1 D1 (fun _ => T1)) as R2. pose proof (play_run _ _ _ _ R2 P2) as R3. pose proof (R_step _ _ _ _ R3 D2 (fun _ => T2)) as R4. pose proof (play_run _ _ _ _ R4 Q) as R5.
  destruct (log_grows _ _ _ D1) as (z1 & Z1). destruct (play_grows _ _ _ _ P2) as ((z2 & Z2) & _). destruct (log_grows _ _ _ D2) as (z3 & Z3). destruct (play_grows _ _ _ _ Q) as ((z4 & Z4) & _).
  assert (Gr : forall sa sb z, Run true sa -> Run true sb -> st_log sb = st_log sa ++ z -> forall d k v, nth_error (p_heard (st_pipe sa d)) k = Some v -> nth_error (p_heard (st_pipe sb d)) k = Some v).
  { intros sa sb z Ra Rb Z d k v N. rewrite (heard_log _ _ Ra) in N. rewrite (heard_log _ _ Rb), Z. unfold read_at in *. rewrite flat_map_app. now apply nth_old. }
  cbn [true_put] in T1, T2. destruct (by_nat i (f_ans (gather (st_log s1)))) as [[c1 k|]|] eqn:B1; try discriminate T1. pose proof (ans_first _ _ (z1 ++ z2) _ B1) as B2. rewrite app_assoc, <- Z1, <- Z2 in B2. rewrite B2 in T2.
  apply andb_true_iff in T1 as [C1 T1]. apply andb_true_iff in T2 as [C2 T2]. apply Nat.eqb_eq in C1, C2. subst c1 c'. split; [reflexivity|]. destruct (nth_error (p_heard (st_pipe s1 c)) k) as [[a b]|] eqn:N1; [|discriminate T1].
  assert (N3 : nth_error (p_heard (st_pipe s3 c)) k = Some (a, b)) by (apply (Gr s1 s3 (z1 ++ z2) R1 R3); [now rewrite Z2, Z1, app_assoc|exact N1]). rewrite N3 in T2. exists k, a, b. split; [apply (Gr s3 s (z3 ++ z4) R3 R5); [now rewrite Z4, Z3, app_assoc|exact N3]|].
  apply andb_true_iff in T1 as [L1 L2]. apply andb_true_iff in T2 as [L3 L4]. apply Nat.leb_le in L1, L2, L3, L4. auto.
Qed.
