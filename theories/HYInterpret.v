(** Apply the merged HSD choices directly to both revised prefixes. *)
From Stdlib Require Import List.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf HFUri Spec Grammar Response HFSeq HFLimits HFContext
 HFServerConn HFClientConn HFMultiEx HFXRun HFXPairEx TRNeed HSDIdle HSDInterp
 HYIdle HYTimeout HY408Run HY408Audit HY408Joint.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Definition strict_flag x := match x with Strict => true | Lax => false end.
Lemma revised_base L t : t = used [] \/ t = received [] -> Base L cl2 origin_idle t.
Proof.
  intros P. assert (X : exec t).
  { destruct P as [->| ->]; [exact (proj1 revised)|exact (proj1 (proj2 revised))]. }
  assert (T : TraceRfc cl2 origin_idle t).
  { split; [exact no_limits_ok|]. split; [exact X|].
    apply (xrun_refusal _ _ _ _ X). intros [|[|i]] st f;
      destruct P as [->| ->]; discriminate. }
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.
Lemma revised_server t : t = used [] \/ t = received [] -> ~ ServerIdled t.
Proof.
  intros P S. apply (S 3 (XsAnswer 0 [packet] true)); destruct P as [->| ->];
    try reflexivity; exists 0, [packet], true, (B "GET"); split; reflexivity.
Qed.
Lemma revised_client : ~ClientStrict (used []) /\ ClientStrict (received []).
Proof.
  split.
  - intros C. unfold ClientStrict in C. rewrite Forall_forall in C.
    apply (C (fst (replay (received [])), XcRead 0 timeout 0 (length text) true MClosed)).
    + right. right. right. now left.
    + exists 0, timeout, 0, (length text), MClosed. repeat split.
  - repeat constructor; intros (i & r & a & z & m & E & _); discriminate.
Qed.
Theorem interpretation L sx cx :
  (Admit L sx cx cl2 origin_idle (used []) <->
   entry (strict_flag sx) (strict_flag cx) (used [])) /\
  (Admit L sx cx cl2 origin_idle (received []) <->
   entry (strict_flag sx) (strict_flag cx) (received [])) /\
  (Admit L sx cx cl2 origin_idle stray_ <-> Admit L sx cx cl2 origin_idle (used [])).
Proof.
  destruct (timed (strict_flag sx) (strict_flag cx)) as (U & R & _).
  rewrite (stray_admit L sx cx).
  assert (A : Admit L sx cx cl2 origin_idle (used []) <-> sx = Lax /\ cx = Lax).
  { split.
    - intros (_ & S & C). split.
      + destruct sx; [reflexivity|exact (False_rect _ (revised_server _ (or_introl eq_refl) S))].
      + destruct cx; [reflexivity|exact (False_rect _ (proj1 revised_client C))].
    - intros (-> & ->). apply admit_lax. apply revised_base. auto. }
  assert (B : Admit L sx cx cl2 origin_idle (received []) <-> sx = Lax).
  { split.
    - intros (_ & S & _). destruct sx; [reflexivity|exact (False_rect _ (revised_server _ (or_intror eq_refl) S))].
    - intros ->. split; [apply revised_base; auto|]. split; [exact I|].
      destruct cx; [exact I|exact (proj2 revised_client)]. }
  rewrite A, B, U, R. destruct sx, cx; simpl; intuition discriminate.
Qed.

Lemma revised_zero z t : t = used [] \/ t = received [] ->
  (ZRule z t <-> z <> ZNone).
Proof.
  intros P. split.
  - intros S ->. apply (S 3 (XsAnswer 0 [packet] true) 0).
    + destruct P as [->| ->]; reflexivity.
    + split; [exists [packet], true; reflexivity|].
      exists 2, (B "GET"), 0, 0, Halted, true.
      destruct P as [->| ->]; split; reflexivity.
  - intros N n e j E ((gs & w & ->) & _).
    assert (J : j = 0).
    { destruct P as [->| ->]; destruct n as [|[|[|[|[|[|[|n]]]]]]]; try discriminate;
        try (destruct n; discriminate); injection E; auto. }
    destruct z; [exact I|exact J|contradiction].
Qed.
Theorem zero_interpretation L z cx :
  (AdmitZ L z cx cl2 origin_idle (used []) <-> AdmitZ L z cx cl2 origin_idle stray_) /\
  (AdmitZ L z cx cl2 origin_idle (received []) <-> z <> ZNone).
Proof.
  rewrite stray_zadmit. unfold AdmitZ.
  rewrite (revised_zero z _ (or_introl eq_refl)), (revised_zero z _ (or_intror eq_refl)).
  pose proof (revised_base L _ (or_introl eq_refl)).
  pose proof (revised_base L _ (or_intror eq_refl)).
  destruct revised_client. destruct cx; cbn [CRule]; intuition discriminate.
Qed.
