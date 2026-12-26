(** RFC 9110 §8.6 and RFC 9112 §6.2. A sender's Content-Length
    obligations, separate from the framing of a received message.
    Numeric conversions are exact even when a local counter is bounded. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer
  HFH2Message HFH3Message.
Import ListNotations.

Definition length_values := field_values s_content_length.
Definition has_length fs := length_values fs <> [].
Definition no_transfer fs := field_values s_transfer_encoding fs = [].
Definition exclusive fs := has_length fs -> no_transfer fs.
Definition indicates fs n := single (length_values fs) n.
Definition optional_count fs n := length_values fs = [] \/ indicates fs n.
Definition recommended (duty departure : Prop) := duty \/ departure.

(** [meaning] and [anticipated] come from the method definition.
    The departure arguments are judgments on this individual message. *)
Definition ua_length (meaning anticipated : Prop) (content : bytes) fs
    (omit_reason add_reason : Prop) :=
  exclusive fs /\ optional_count fs (length content) /\
  (meaning -> no_transfer fs -> recommended (has_length fs) omit_reason) /\
  (content = [] -> ~ anticipated ->
    recommended (length_values fs = []) add_reason).

Theorem expected_zero fs add :
  ua_length True True [] fs False add -> no_transfer fs -> indicates fs 0.
Proof.
  intros [_ [[E|I] [R _]]] T; [|exact I].
  destruct (R Logic.I T); contradiction.
Qed.

Theorem no_surprise fs omit :
  ua_length False False [] fs omit False -> length_values fs = [].
Proof.
  intros [_ [_ [_ R]]]. destruct (R eq_refl (fun x => x)); auto. contradiction.
Qed.

(** [hypothetical] is the length of the corresponding GET or
    nonconditional 200 representation, never the length of an empty
    transmitted HEAD body. [origin] distinguishes proxy advice. *)
Definition metadata m st := m = s_HEAD \/ st = 304.
Definition response_length m st fs (content : bytes) hypothetical
    (origin known excuse : Prop) :=
  exclusive fs /\
  (forbidden_length m st -> length_values fs = []) /\
  (~ forbidden_length m st -> metadata m st -> optional_count fs hypothetical) /\
  (~ forbidden_length m st -> ~ metadata m st ->
    optional_count fs (length content) /\
    (origin -> known -> no_transfer fs -> recommended (has_length fs) excuse)).

Theorem h3_sender m st fs content hyp origin known excuse :
  response_length m st fs content hyp origin known excuse ->
  sender_length m st hyp fs.
Proof.
  intros [_ [N [M _]]]. split; [exact N|].
  intros H. destruct (length_values fs) as [|v vs] eqn:E; [left; exact E|].
  assert (A : ~ forbidden_length m st) by (intros X; specialize (N X); congruence).
  exact (M A H).
Qed.

Theorem no_2xx_connect st fs content hyp origin known excuse :
  200 <= st < 300 ->
  response_length s_CONNECT st fs content hyp origin known excuse ->
  length_values fs = [].
Proof. intros Z [_ [N _]]. apply N. right. right. split; auto. Qed.

Theorem origin_known m st fs content hyp :
  response_length m st fs content hyp True True False ->
  ~ forbidden_length m st -> ~ metadata m st -> no_transfer fs ->
  indicates fs (length content).
Proof.
  intros [_ [_ [_ O]]] A B F.
  destruct (O A B) as [[E|H] R]; [|assumption].
  destruct (R I I F); contradiction.
Qed.

Theorem omitted_metadata m st hyp : metadata m st ->
  response_length m st [] [] hyp True True False.
Proof.
  intros H. split; [unfold exclusive; intros; reflexivity|]. split; [intros; reflexivity|].
  split; [intros; left; reflexivity|intros _ N; contradiction].
Qed.

Theorem chosen_metadata m st hyp v :
  metadata m st -> ~ forbidden_length m st -> decimal v hyp ->
  response_length m st [(s_content_length,v)] [] hyp True True False.
Proof.
  intros H N D. split; [unfold exclusive; intros; reflexivity|]. split; [contradiction|].
  split; [intros; right; exists v; auto|intros _ X; contradiction].
Qed.

Theorem truthful_metadata m st fs hyp origin known excuse v :
  response_length m st fs [] hyp origin known excuse ->
  metadata m st -> length_values fs = [v] -> decimal v hyp.
Proof.
  intros [_ [N [M _]]] H E.
  assert (A : ~ forbidden_length m st) by (intros X; specialize (N X); congruence).
  destruct (M A H) as [F|[u [F D]]]; [congruence|].
  change (length_values fs = [u]) in F. assert (u = v) by congruence. congruence.
Qed.

(** A bounded recipient may signal excess instead of truncating or
    wrapping the value. The semantic value is never saturated. *)
Inductive converted := Invalid | Excess | Exact (n : nat).
Definition convert capacity v :=
  if matchb content_length v then
    let n := decimal_value v in if n <=? capacity then Exact n else Excess
  else Invalid.

Theorem no_wrap cap v n :
  convert cap v = Exact n <-> decimal v n /\ n <= cap.
Proof.
  unfold convert, decimal. rewrite <- matchb_spec.
  destruct (matchb content_length v); [|intuition discriminate].
  destruct (decimal_value v <=? cap) eqn:E.
  - apply Nat.leb_le in E. intuition congruence.
  - apply Nat.leb_gt in E. split; [discriminate|intros [[_ D] L]; lia].
Qed.

Theorem too_large cap v n : decimal v n -> cap < n -> convert cap v = Excess.
Proof.
  intros [A D] H. unfold convert. rewrite (proj2 (matchb_spec _ _) A),D.
  rewrite (proj2 (Nat.leb_gt _ _) H). reflexivity.
Qed.

(** A field being forwarded is distinct from one newly computed after
    a transformation. No forwarding of a known incorrect value.
    [wrong] records what is already known at transmission, not what
    might later be learned after streaming. *)
Definition forward_value vals out (wrong : nat -> Prop) :=
  exists action, length_action vals action /\ outgoing_length action out /\
    forall n, single out n -> ~ wrong n.

Theorem one_good_value vals out wrong :
  forward_value vals out wrong -> out <> [] ->
  exists v n, out = [v] /\ decimal v n /\ ~ wrong n.
Proof.
  intros [a [A [O N]]] P. destruct A; cbn [outgoing_length] in O.
  - contradiction.
  - destruct O as [v [V D]]. exists v,n. split; [exact V|]. split; [exact D|].
    apply N. exists v. auto.
  - exists v,n. split; [exact O|]. split; [assumption|]. apply N. exists v. auto.
  - contradiction.
Qed.

Theorem known_wrong vals out (wrong : nat -> Prop) n :
  wrong n -> single out n -> ~ forward_value vals out wrong.
Proof. intros W S [a [_ [_ K]]]. exact (K _ S W). Qed.

Theorem repair vals n v (wrong : nat -> Prop) :
  declared vals n -> (forall k, ~ single vals k) ->
  decimal v n -> ~ wrong n ->
  forward_value vals [v] wrong.
Proof.
  intros D M V N. exists (Replace v). split; [eapply repeated_length; eassumption|].
  split; [reflexivity|]. intros k [u [E [_ K]]]. injection E as <-.
  destruct V as [_ Y]. congruence.
Qed.
