From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes HFUri Spec Exec Complete Response HFContext HFServerRead
  HFH1Detail HFIngressDecision HFIngressTotal HFIngressReview HFIngressChecked HFIngressLines.
Import ListNotations String.StringSyntax.

Definition first := B "GET / HTTP/1.1" ++ [CR;LF].
Definition gap := first ++ B "Host:a" ++ [CR;LF] ++ B "X" ++ [HTAB;SP] ++ B ":b" ++ [CR;LF].

Lemma unfinished p rl fs d : p = strict \/ p = lenient \/ p = lenient_req ->
  ~ Head p gap rl fs d.
Proof.
  intros P H. destruct (head_loop_complete _ _ _ _ _ H 64 ltac:(vm_compute; lia))
    as [gs [E _]]. destruct P as [->|[->| ->]]; vm_compute in E; discriminate.
Qed.

Example old_silence declines :
  checked lenient_req declines no_limits Should EFin gap (SRefuse None).
Proof.
  apply Other.
  - intros (m&t&n&fs&d&H&_). eapply unfinished; [|exact H]. auto.
  - apply Incomplete; [discriminate| |apply blank_begun; reflexivity|auto|].
    + intros (q&r&c&H). inversion H. eapply (unfinished strict); [auto|eassumption].
    + intros [(m&t&n&fs&d&H&_)|[(m&t&n&fs&d&H) _]]; exfalso;
        eapply unfinished; [|exact H| |exact H]; auto.
Qed.

Example require_reply declines e v :
  lines_checked lenient_req declines no_limits Should e gap v <->
  v = SRefuse (Some 400).
Proof.
  assert (G : In ColonGap (events lenient_req gap)) by (vm_compute; auto).
  split; [intros [[_ V]|[N _]]; tauto|intros V; left; auto].
Qed.

Definition folded_prefix := first ++ B "X:a" ++ [HTAB;CR;LF;SP;HTAB] ++
  B "b" ++ [CR;LF;HTAB] ++ B "c" ++ [CR;LF].

Example different_widths :
  replay [] (events lenient_req folded_prefix) [(B "X", B "a  b c")].
Proof. apply Add. apply (Join _ _ _ _ 1). apply (Join _ _ _ _ 0). constructor. Qed.

Example can_unfold_and_wait declines :
  lines_checked lenient_req declines no_limits Should EOpen folded_prefix SWait.
Proof.
  right. split; [eapply replay_clean; exact different_widths|]. split.
  - apply waiting_header. apply Wait; [reflexivity|]. apply need_more. vm_compute. reflexivity.
  - intros _. split; [reflexivity|]. eexists. split; [exact different_widths|discriminate].
Qed.

Example can_reject declines :
  lines_checked lenient_req declines no_limits Should EOpen folded_prefix (SRefuse (Some 400)).
Proof. left. split; [right; exists ([HTAB] ++ B "c"); vm_compute; auto|reflexivity]. Qed.

Example cannot_wait_without_unfolding declines :
  ~ lines_checked strict declines no_limits Should EOpen folded_prefix SWait.
Proof.
  intros [[_ V]|[_ [_ F]]]; [discriminate|].
  assert (H : folded (events strict folded_prefix)) by
    (exists ([HTAB] ++ B "c"); vm_compute; auto).
  destruct (F H) as [E _]. discriminate.
Qed.

Example boundaries :
  events lenient_req (first ++ B " X :a" ++ [CR;LF]) = [] /\
  events lenient_req (first ++ [CR;LF] ++ B "X :a" ++ [CR;LF]) = [] /\
  events lenient_req (first ++ B "X :a") = [] /\
  events strict (first ++ B "X :a" ++ [LF]) = [] /\
  events lenient_req (first ++ B "X :a" ++ [LF]) = [ColonGap].
Proof. vm_compute. auto. Qed.
