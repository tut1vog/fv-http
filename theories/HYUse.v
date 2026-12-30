(** SD 2.1-A on the very executions used for the frozen observation. *)
From Stdlib Require Import List.
From FvHttp Require Import HXMade3 HFYLocal HYDirect3 HYStream3 TRMade3.
From FvHttp Require TRMade3Ex.
Import ListNotations.

Lemma count t : length (makes (erase t)) = length (decisions t).
Proof.
  induction t as [|e t IH]; [reflexivity|]. destruct e; simpl in *; now rewrite IH.
Qed.

Lemma split_make t m j r : erase t = m ++ MMake (Some j) :: r ->
  exists a i d b, t = a ++ Make i d :: b /\ erase a = m /\ source d = ForRequest j.
Proof.
  revert m. induction t as [|e t IH]; intros m E.
  - destruct m; discriminate.
  - destruct e as [x|i|i d|n i txt f fs].
    + destruct m as [|h m]; [discriminate|]. simpl in E. injection E as <- E.
      destruct (IH m E) as (a & l & c & b & -> & <- & S).
      exists (Net x :: a), l, c, b. auto.
    + destruct (IH m E) as (a & l & c & b & -> & <- & S).
      exists (Pass i :: a), l, c, b. auto.
    + destruct m as [|h m]; simpl in E.
      * injection E as H _. exists [], i, d, t. split; [reflexivity|].
        split; [reflexivity|]. destruct (source d); simpl in H; congruence.
      * injection E as <- E. destruct (IH m E) as (a & l & c & b & -> & <- & S).
        exists (Make i d :: a), l, c, b. auto.
    + destruct m as [|h m]; [discriminate|]. simpl in E. injection E as <- E.
      destruct (IH m E) as (a & l & c & b & -> & <- & S).
      exists (Write n i txt f fs :: a), l, c, b. auto.
Qed.

Theorem at_decision p env t k j : run p env t ->
  (Right (erase t) k j <->
   exists a i b, t = a ++ Make i (p env (local a) i) :: b /\
    length (decisions a) = k /\ source (p env (local a) i) = ForRequest j /\
    Begun j (under (erase a))).
Proof.
  intros R. split.
  - intros (m & (r & E & K) & B).
    destruct (split_make _ _ _ _ E) as (a & i & d & b & -> & <- & S).
    rewrite count in K. rewrite (actual _ _ _ _ _ _ R) in *.
    exists a, i, b. auto.
  - intros (a & i & b & -> & K & S & B).
    exists (erase a). split; [|exact B]. exists (erase b).
    split; [|now rewrite count]. unfold erase. rewrite flat_map_app.
    cbn [flat_map]. now rewrite S.
Qed.

Definition taken j := map WOf (erase (pair j)) ++ [WTake 0 8 0].
Theorem use_contrast :
  project (pair 0) = project (pair 4) /\
  (exists s, WRun (taken 0) s) /\ (exists s, WRun (taken 4) s) /\
  ~ Astray (taken 0) /\ Astray (taken 4) /\
  (exists s, WRun (map WOf (erase (pair 4))) s) /\
  ~ Astray (map WOf (erase (pair 4))).
Proof.
  split; [reflexivity|].
  split; [apply TRMade3Ex.goes_run; vm_compute; reflexivity|].
  split; [apply TRMade3Ex.goes_run; vm_compute; reflexivity|].
  split; [apply TRMade3Ex.fine_ok; reflexivity|].
  split.
  - apply (TRMade3Ex.astray_at _ 0 8 0); [apply in_or_app; right; now left|reflexivity].
  - split; [|apply TRMade3Ex.fine_ok; reflexivity].
    destruct (streams_run 4 (or_intror eq_refl)) as [[s M] _].
    exists s. exact (proj1 (mrun_w _ _ M)).
Qed.
