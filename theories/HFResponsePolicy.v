(** RFC 9110 §§13.1 and 13.2. The visible stages are a projection of
    one transaction. Normal checks include the determination of x_pre on
    the same request with preconditions removed, before applying content. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Range Origin HFSyntax
  HFContext HFStatus HFConditional HFProcessing HFPartial.
Import ListNotations.

Inductive stage := Checked (code : nat) | Evaluated (v : verdict)
  | BeginAction | Stop | Relay | BareResult.
Definition finish o :=
  match o with
  | OPerform _ | OPartial _ => BeginAction
  | OForward _ => Relay
  | _ => Stop
  end.
Definition follows v o :=
  match v, o with
  | VGo _, OPerform _ | VGo true, OPartial _ | VGo true, OUnsat _
  | VGo true, OReject | VFail _, OFailed _ | VFail true, OAlready _
  | VNotModified, ONotModified _ => True
  | _, _ => False
  end.

(** A forwarding cache has not elected to answer using a stored result.
    In the no-admission case [OPerform] is the bare response, which
    includes an early failure or redirect, not evidence of a state change. *)
Definition schedule lv x q o stages :=
  Processing lv x q o /\
  match o with
  | OForward _ => stages = [Checked (x_pre x); Relay]
  | _ =>
    if admitb x q then
      exists v, Prec lv x q S1 v /\ follows v o /\
        stages = [Checked (x_pre x); Evaluated v; finish o]
    else stages = [Checked (x_pre x); BareResult]
  end.
Theorem scheduled lv x q o :
  Processing lv x q o -> exists stages, schedule lv x q o stages.
Proof.
  intros P. unfold schedule. case_eq (admitb x q); intros B;
    inversion P; subst; try (eexists; split; [exact P|reflexivity]; fail).
  all: try (apply admitb_spec in B; contradiction).
  all: try (exfalso; match goal with A : Admit _ _ |- _ =>
    apply admitb_spec in A; congruence end).
  all: try match goal with G : RangeGate _ _ _ |- _ => destruct G as [-> _] end.
  all: eexists; split; [exact P|]; eexists; split; [eassumption|split; [try destruct e; try destruct b; exact I|reflexivity]].
Qed.

Theorem evaluation_basis lv x q o stages v :
  schedule lv x q o stages -> In (Evaluated v) stages ->
  Admit x q /\ Prec lv x q S1 v /\ follows v o /\
  stages = [Checked (x_pre x); Evaluated v; finish o].
Proof.
  intros [_ H] I. destruct o; cbn in H; try (subst; simpl in I; intuition discriminate).
  all: destruct (admitb x q) eqn:E; [|subst; simpl in I; intuition discriminate].
  all: apply admitb_spec in E; destruct H as (w & P & F & ->); simpl in I;
    destruct I as [I|[I|[I|I]]]; try discriminate; try contradiction;
    injection I as ->; auto.
Qed.
Theorem early lv x q o stages v :
  schedule lv x q o stages -> In (Evaluated v) stages ->
  200 <= x_pre x < 300 \/ x_pre x = 412.
Proof.
  intros S I. destruct (evaluation_basis _ _ _ _ _ _ S I) as [[_ [P _]] _].
  unfold pre_ok, is_2xx in P. rewrite orb_true_iff, andb_true_iff,
    Nat.leb_le,Nat.ltb_lt,Nat.eqb_eq in P. exact P.
Qed.
Theorem no_work_on_failure lv x q o stages e :
  schedule lv x q o stages -> In (Evaluated (VFail e)) stages ->
  ~ In BeginAction stages.
Proof.
  intros S I. destruct (evaluation_basis _ _ _ _ _ _ S I) as [_ [_ [F ->]]].
  destruct o; cbn in F; try contradiction; try (destruct e; contradiction || exact I).
  all: cbn; intuition discriminate.
Qed.

(** Representation times and condition dates share the origin's epoch.
    [clock] gives the origin's modification timestamp of this version,
    in HTTP-date seconds. No recipient clock correction is applied. *)
Definition dated {Version : Type} (clock : Version -> option nat) version x :=
  r_lm (x_rep x) = clock version.
Theorem since_at_origin {V : Type} (clock : V -> option nat) version x q d lm :
  dated clock version x ->
  (IMS_applies x q d lm <-> get_or_head (req_method q) = true /\
    DateIs x s_if_modified_since q d /\ clock version = Some lm).
Proof. intros E. unfold dated in E. unfold IMS_applies. now rewrite E. Qed.
Theorem until_at_origin {V : Type} (clock : V -> option nat) version x q d lm :
  dated clock version x ->
  (IUS_applies x q d lm <-> DateIs x s_if_unmodified_since q d /\ clock version = Some lm).
Proof. intros E. unfold dated in E. unfold IUS_applies. now rewrite E. Qed.

(** If-Range never independently opens range processing. *)
Definition if_range_effect x q :=
  x_range x = true /\ present s_range q /\ req_method q = s_GET /\ present s_if_range q.
Theorem ignore_if_range x q :
  (~ present s_range q \/ x_range x = false) -> ~ if_range_effect x q.
Proof. unfold if_range_effect. intuition congruence. Qed.
Theorem failed_if_range x q :
  present s_if_range q -> ~ IR_true x q -> ~ RangeOpen x q.
Proof. unfold RangeOpen. intuition. Qed.
Theorem no_weak h q v t :
  IfRangeOk h q -> h_tag h = Some t -> weak t = true ->
  ~ In v (field_values s_if_range (req_fields q)).
Proof.
  intros H E W I. destruct (H v I) as [_ [[u [T [F _]]]|[T _]]]; congruence.
Qed.

(** Sender syntax, including the empty #entity-tag list. A wildcard is
    a complete field value, never a list element. *)
Definition entity_tag w := exists t, forallb etagc (opaque t) = true /\ w = etag_render t.
Definition tag_condition sending w :=
  w = [x2a] \/ exists items, if sending : bool then Send COMMA entity_tag items w
                           else Recv COMMA entity_tag items w.
Theorem sent_condition w : tag_condition true w -> tag_condition false w.
Proof. intros [E|[items H]]; [now left|right; exists items; now apply send_recv]. Qed.
Theorem wildcard_separate : ~ entity_tag [x2a].
Proof. intros [[[] o] [_ H]]; discriminate. Qed.
Definition if_range_sender h q :=
  IfRangeOk h q /\
  match field_values s_if_range (req_fields q) with
  | [] => True
  | [v] => entity_tag v \/ exists c, civil_ok c = true /\ c_year c < 10 ^ 4 /\ v = imf_render c
  | _ => False
  end.
Theorem if_range_once h q v w vs :
  if_range_sender h q -> field_values s_if_range (req_fields q) <> v :: w :: vs.
Proof. intros [_ H] E. rewrite E in H. exact H. Qed.
