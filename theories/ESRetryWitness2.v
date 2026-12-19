(** * ES56, ES58-ES60 (file ESRetryWitness2): witnesses and instances

    Abstract runs that are not images (ES56):
    - [w_not_image_y]: a run of the identity model without retries
      whose commits are out of queue order, so it is no image of an
      ES-III-B run ([ESRetryExec.es_y_image_shape]);
    - [w_not_image_z]: a run with two attempts queued at once, so it is
      no image of a concrete retry run ([ESRetryConc.es_z_one_queued]).

    Concrete instances ([ESRetryConc]) over a toy carrier: bytes are
    [nat], a write is a list of bytes, the request [1; 2; 3]; the reader
    [mr_ok] accepts it whole.  Each instance is a [ZRun], and its
    properties come from the general theorems, whose hypotheses the
    instance discharges ([mr_ok_faithful], [mr_ok_stable],
    [me_ok_faithful]), or from computation when a property fails:
    - [i_noretry]: one attempt, committed once; SD boundary integrity on
      its connection, [BoundaryOK], logical at-most-once (ES60);
    - [i_safe]: the first connection's back end closes its read side
      without committing; a retry [SafeRetry] allows, committed once;
      logical at-most-once by [ESRetryConc.es_z_safe] (ES59, ES60);
    - [i_dup]: the front end gives up on a delivered attempt and retries
      on a new connection ([AnyRetry], not [SafeRetry]); both back ends
      commit.  SD boundary integrity on every connection and [BoundaryOK]
      hold, logical at-most-once fails: a duplicate commit with every
      boundary intact (ES59);
    - [i_bok_not_sd]: the reader keeps its content contract but reports
      a message end one unit past the write ([me_bad], not
      [MsgFaithful]): [BoundaryOK] holds, SD boundary integrity of the
      connection fails (ES58);
    - [i_sd_not_bok]: the reader frames the write exactly ([MsgFaithful])
      but delivers other content ([mr_bad]): SD boundary integrity holds,
      [BoundaryOK] for content equality fails (ES58);
    - [i_unobservable]: two reachable attempts the front end sees alike
      ([ZObs]), one committed and one not: [deadb] differs, so whether
      [SafeRetry] allows a retry is not a function of what the front
      end observes (ES59; studied further in ES-IV-C).
    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDGeneric SDTrans SDMsg SDTransChain
  ESClose ESRetry ESRetrySim ESRetryExec ESRetryConc ESRetryWitness.
Import ListNotations.

(** ** ES56: abstract runs that are not images *)
Theorem w_not_image_y : exists s h, RRun nat nat s h /\ Authorized _ _ NoRetry h /\ ~ ImageShape s.
Proof.
  pose proof (RR0 nat nat) as R.
  go R (SFront nat nat [] [] [] 7).
  go R (SFront nat nat [7] [] [] 8).
  go R (SFirst nat nat [7; 8] [] [] 0 ltac:(cbn; lia) ltac:(intros x [])).
  go R (SFirst nat nat [7; 8] [At 0 AFirst SQueued false] [] 1 ltac:(cbn; lia) ltac:(intros x [<-|[]]; discriminate)).
  go R (SAdv nat nat [7; 8] [At 0 AFirst SQueued false; At 1 AFirst SQueued false] [] 1 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SBack nat nat [7; 8] [At 0 AFirst SQueued false; At 1 AFirst SDelivered false] [] 1 _ 8 eq_refl eq_refl eq_refl).
  eexists; eexists. split; [exact R|]. split.
  - intros s l I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
  - intros (_ & _ & K & _). pose proof (K 0 (1, 8) eq_refl) as E. discriminate E.
Qed.

Theorem w_not_image_z : exists s h, RRun nat nat s h /\ Authorized _ _ NoRetry h /\
  nth_error (ra _ _ s) 0 = Some (At 0 AFirst SQueued false) /\ nth_error (ra _ _ s) 1 = Some (At 1 AFirst SQueued false).
Proof.
  pose proof (RR0 nat nat) as R.
  go R (SFront nat nat [] [] [] 7).
  go R (SFront nat nat [7] [] [] 8).
  go R (SFirst nat nat [7; 8] [] [] 0 ltac:(cbn; lia) ltac:(intros x [])).
  go R (SFirst nat nat [7; 8] [At 0 AFirst SQueued false] [] 1 ltac:(cbn; lia) ltac:(intros x [<-|[]]; discriminate)).
  eexists; eexists. split; [exact R|]. split; [|split; reflexivity].
  intros s l I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
Qed.

(** ** A toy carrier and its readers *)
Local Abbreviation BV := (list nat).
Definition wid (w : BV) : list nat := w.
Definition Preq (w : BV) : Prop := w = [1; 2; 3].
Definition req : BV := [1; 2; 3].
Definition fwdt (_ : nat) : BV := req.

Definition is123 (a b d : nat) : bool := Nat.eqb a 1 && Nat.eqb b 2 && Nat.eqb d 3.

(** Reads [1; 2; 3] and reports content [out]. *)
Definition mrt (out : BV) : mreader BV nat := fun x =>
  match x with a :: b :: d :: r => if is123 a b d then MAcc out r false else MRej | _ => MMore end.
Definition mr_ok := mrt req.
Definition mr_bad := mrt [9].
Definition me_ok : list nat -> nat := fun _ => 3.
Definition me_bad : list nat -> nat := fun _ => 4.

Lemma mrt_stable out : accept_stable (mrt out).
Proof.
  intros x z q r c E. destruct x as [|a [|b [|d x]]]; cbn in E |- *; try discriminate E.
  destruct (is123 a b d); [injection E as <- <- <-; reflexivity|discriminate E].
Qed.

Lemma mrt_faithful out (Rq : BV -> BV -> Prop) : Rq out req -> faithful_tr wid wid Rq Preq (mrt out).
Proof.
  intros Ro. split; [intros q r c E; discriminate E|]. intros w y q r c Pw E. unfold Preq in Pw. subst w.
  cbn in E. injection E as <- <- <-. split; [exact Ro|left; reflexivity].
Qed.

Lemma mr_ok_faithful : faithful_tr wid wid eq Preq mr_ok.
Proof. exact (mrt_faithful req eq eq_refl). Qed.

Lemma mr_bad_faithful_true : faithful_tr wid wid (fun _ _ => True) Preq mr_bad.
Proof. exact (mrt_faithful [9] _ I). Qed.

Lemma me_ok_faithful out : MsgFaithful nat BV BV wid Preq (mrt out) me_ok.
Proof. intros w y q r c Pw _. unfold Preq in Pw. subst w. reflexivity. Qed.

Lemma me_bad_not_faithful : ~ MsgFaithful nat BV BV wid Preq mr_ok me_bad.
Proof. intros H. specialize (H req [] req [] false eq_refl eq_refl). discriminate H. Qed.

Lemma preq_ne w : Preq w -> wid w <> [].
Proof. intros Pw. unfold Preq in Pw. subst w. discriminate. Qed.

(** ** Concrete runs *)

Ltac zstep R tac := let H := fresh "R" in
  eassert (H : ZRun _ _ _ _ _ _ _ _ _ _) by (eapply ZRS; [exact R|tac]); clear R; rename H into R; cbn [app] in R.

Ltac zfront R q := zstep R ltac:(apply (ZFront _ _ _ _ _ _ _ _ _ _ _ _ q)).
Ltac zidle := intros x Ix; cbn in Ix; repeat (destruct Ix as [<-|Ix]; [reflexivity|]); destruct Ix.
Ltac zfirst R := zstep R ltac:(apply ZFirst; [zidle|cbn; lia]).
Ltac zretry R l := zstep R ltac:(apply (ZRetry _ _ _ _ _ _ _ _ _ _ _ _ l); [zidle|cbn; lia]).
Ltac zwrite R i := zstep R ltac:(eapply (ZWrite _ _ _ _ _ _ _ _ _ _ _ _ i); [reflexivity|reflexivity|reflexivity|reflexivity|apply SWrite; reflexivity]).
Ltac zdeliver R i d := zstep R ltac:(eapply (ZBack _ _ _ _ _ _ _ _ _ _ _ _ i _ (EDeliver _ d)); [reflexivity|exact I|apply SDeliver; cbn; lia|reflexivity]).
Ltac zbclose R i := zstep R ltac:(eapply (ZBack _ _ _ _ _ _ _ _ _ _ _ _ i _ (EBClose _)); [reflexivity|exact I|apply SBClose|reflexivity]).
Ltac zcommit R i q := zstep R ltac:(eapply (ZCommit _ _ _ _ _ _ _ _ _ _ _ _ i _ q); [reflexivity|eapply SReadAcc; reflexivity|reflexivity]).
Ltac zend R i := zstep R ltac:(eapply (ZEnd _ _ _ _ _ _ _ _ _ _ _ _ i); reflexivity).

Ltac nohist := let z0 := fresh in let l := fresh in let I := fresh in
  intros z0 l I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I.

Local Abbreviation ZRunT out := (ZRun nat BV BV nat wid Preq (mrt out) fwdt).

Theorem i_noretry : exists z h, ZRunT req z h /\ (forall z0 l, ~ In (z0, ZERetry _ _ l) h) /\ ZAuth _ _ _ _ wid NoRetry h /\
  (forall x, In x (za _ _ _ _ z) -> SDBoundary _ _ _ wid me_ok x) /\
  BoundaryOK _ _ (fun q p => q = wid (fwdt p)) (abs _ _ _ _ wid z) /\ ZLogicalAMO _ _ _ _ z /\ length (zk _ _ _ _ z) = 1.
Proof.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 3. zcommit R 0 req.
  eexists; eexists. split; [exact R|].
  match type of R with ZRun _ _ _ _ _ _ _ _ _ ?h => assert (N : forall z0 l, ~ In (z0, ZERetry BV nat l) h) by nohist end.
  split; [exact N|]. split; [intros z0 l I; destruct (N z0 l I)|].
  split; [exact (es_z_sd_boundary _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) me_ok (me_ok_faithful _) preq_ne _ _ R)|].
  split; [exact (es_z_boundaryok _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) _ _ R)|].
  split; [exact (es_z_noretry _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) _ _ R N)|reflexivity].
Qed.

Ltac safeauth := let z0 := fresh in let l := fresh in let I := fresh in
  intros z0 l I; repeat (destruct I as [I|I];
    [first [discriminate I|injection I as <- <-; let a := fresh in let Ia := fresh in let El := fresh in
            intros a Ia El; cbn in Ia; repeat (destruct Ia as [<-|Ia]; [reflexivity|]); destruct Ia]|]); destruct I.

Ltac findin := cbn; repeat (first [left; reflexivity|right]).

Theorem i_safe : exists z h, ZRunT req z h /\ ZAuth _ _ _ _ wid SafeRetry h /\ (exists z0, In (z0, ZERetry BV nat 0) h) /\
  ZLogicalAMO _ _ _ _ z /\ length (zk _ _ _ _ z) = 1 /\ map (fun x => (z_lid _ _ _ x, z_kind _ _ _ x)) (za _ _ _ _ z) = [(0, AFirst); (0, ARetry)].
Proof.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 3. zbclose R 0. zend R 0.
  zretry R 0. zwrite R 1. zdeliver R 1 3. zcommit R 1 req.
  assert (Au : ZAuth _ _ _ _ wid SafeRetry _) by (match type of R with ZRun _ _ _ _ _ _ _ _ _ ?h => exact (ltac:(safeauth) : ZAuth _ _ _ _ wid SafeRetry h) end).
  eexists; eexists. split; [exact R|]. split; [exact Au|]. split; [eexists; findin|].
  split; [exact (es_z_safe _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) _ _ R Au)|]. split; reflexivity.
Qed.

Theorem i_dup : exists z h, ZRunT req z h /\ ZAuth _ _ _ _ wid AnyRetry h /\ ~ ZAuth _ _ _ _ wid SafeRetry h /\
  (forall x, In x (za _ _ _ _ z) -> SDBoundary _ _ _ wid me_ok x) /\
  BoundaryOK _ _ (fun q p => q = wid (fwdt p)) (abs _ _ _ _ wid z) /\ ~ ZLogicalAMO _ _ _ _ z /\
  zk _ _ _ _ z = [(0, req); (1, req)] /\ map (fun x => (z_lid _ _ _ x, z_kind _ _ _ x)) (za _ _ _ _ z) = [(0, AFirst); (0, ARetry)].
Proof.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 3. zend R 0.
  zretry R 0. zwrite R 1. zdeliver R 1 3. zcommit R 0 req. zcommit R 1 req.
  eexists; eexists. split; [exact R|]. split; [intros z0 l _; exact I|]. split.
  { intros A. pose proof (A _ 0 ltac:(findin)) as D. cbn in D. specialize (D _ (or_introl eq_refl) eq_refl). discriminate D. }
  split; [exact (es_z_sd_boundary _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) me_ok (me_ok_faithful _) preq_ne _ _ R)|].
  split; [exact (es_z_boundaryok _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) _ _ R)|].
  split; [|split; reflexivity].
  intros H. specialize (H 0 1 0 1 req req _ _ eq_refl eq_refl eq_refl eq_refl eq_refl). discriminate H.
Qed.

Theorem i_bok_not_sd : faithful_tr wid wid eq Preq mr_ok /\ accept_stable mr_ok /\ ~ MsgFaithful nat BV BV wid Preq mr_ok me_bad /\
  exists z h, ZRunT req z h /\ BoundaryOK _ _ (fun q p => q = wid (fwdt p)) (abs _ _ _ _ wid z) /\
    exists x, In x (za _ _ _ _ z) /\ 0 < length (s_got _ _ _ (z_s _ _ _ x)) /\ ~ SDBoundary _ _ _ wid me_bad x.
Proof.
  split; [exact mr_ok_faithful|]. split; [exact (mrt_stable _)|]. split; [exact me_bad_not_faithful|].
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 3. zcommit R 0 req.
  eexists; eexists. split; [exact R|].
  split; [exact (es_z_boundaryok _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) _ _ R)|].
  eexists. split; [left; reflexivity|]. split; [cbn; lia|].
  intros (SI & _). unfold ZHop, HopSI, StructIntegrity in SI. vm_compute in SI.
  destruct (SI _ (or_introl eq_refl)) as (w & Iw & _ & F). destruct Iw as [<-|[]].
  specialize (F 3 (conj (le_S _ _ (le_S _ _ (le_S _ _ (le_n 0)))) (le_n 4))). vm_compute in F. lia.
Qed.

Theorem i_sd_not_bok : faithful_tr wid wid (fun _ _ => True) Preq mr_bad /\ MsgFaithful nat BV BV wid Preq mr_bad me_ok /\
  exists z h, ZRunT [9] z h /\ (forall x, In x (za _ _ _ _ z) -> SDBoundary _ _ _ wid me_ok x) /\
    ~ BoundaryOK _ _ (fun q p => q = wid (fwdt p)) (abs _ _ _ _ wid z) /\ zk _ _ _ _ z = [(0, [9])].
Proof.
  split; [exact mr_bad_faithful_true|]. split; [exact (me_ok_faithful _)|].
  pose proof (ZR0 nat BV BV nat wid Preq mr_bad fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 3. zcommit R 0 [9].
  eexists; eexists. split; [exact R|].
  split; [exact (es_z_sd_boundary _ _ _ _ _ _ _ _ _ _ _ mr_bad_faithful_true (mrt_stable _) me_ok (me_ok_faithful _) preq_ne _ _ R)|].
  split; [|reflexivity].
  intros B. destruct (B 0 0 [9] _ eq_refl eq_refl) as (p & _ & Eq). discriminate Eq.
Qed.

Theorem i_unobservable : exists z h z' h' x x', ZRunT req z h /\ ZRunT req z' h' /\
  nth_error (za _ _ _ _ z) 0 = Some x /\ nth_error (za _ _ _ _ z') 0 = Some x' /\ ZObs _ _ _ x = ZObs _ _ _ x' /\
  deadb (babs _ _ _ wid x) = false /\ deadb (babs _ _ _ wid x') = true.
Proof.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 3. zcommit R 0 req. zbclose R 0.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R'.
  zfront R' 0. zfirst R'. zwrite R' 0. zdeliver R' 0 3. zbclose R' 0.
  do 6 eexists. split; [exact R|]. split; [exact R'|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; reflexivity.
Qed.

(** ES60: the instances together. *)
Theorem es_retry_instances :
  (exists s h, RRun nat nat s h /\ Authorized _ _ NoRetry h /\ ~ ImageShape s) /\
  (exists z h, ZRunT req z h /\ ZAuth _ _ _ _ wid AnyRetry h /\ ~ ZAuth _ _ _ _ wid SafeRetry h /\
     (forall x, In x (za _ _ _ _ z) -> SDBoundary _ _ _ wid me_ok x) /\ ~ ZLogicalAMO _ _ _ _ z) /\
  (exists z h, ZRunT req z h /\ ZAuth _ _ _ _ wid SafeRetry h /\ (exists z0, In (z0, ZERetry BV nat 0) h) /\ ZLogicalAMO _ _ _ _ z).
Proof.
  split; [exact w_not_image_y|]. split.
  - destruct i_dup as (z & h & R & A & NS & SD & _ & NL & _). exists z, h. auto.
  - destruct i_safe as (z & h & R & A & E & L & _). exists z, h. auto.
Qed.
