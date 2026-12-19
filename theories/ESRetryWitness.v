(** * ES49-ES50 (file ESRetryWitness): what implies what among the retry properties

    Five properties of a run of the identity model ([ESRetry]):
    - abstract boundary consistency ([BoundaryOK eq]: what the back end read is the
      logical request's content);
    - attempt integrity ([RInv]: every attempt and commit has its
      source);
    - retry authorization ([Authorized P]);
    - attempt at-most-once ([AttemptAMO]);
    - logical at-most-once ([LogicalAMO]).

    Proved implications: attempt integrity and attempt at-most-once hold
    on every run ([ESRetry.es_r_inv], [ESRetry.es_attempt_amo]);
    authorization by [SafeRetry] implies logical at-most-once
    ([ESRetry.es_safe_logical_amo]); so does authorization by [NoRetry]
    ([ESRetry.es_noretry]).

    Non-implications, each by a run on contents [nat]:
    - [w_dup]: two authorized attempts (policy [AnyRetry]) of one
      logical request, both committed: abstract boundary consistency, attempt
      integrity, authorization and attempt at-most-once hold, logical
      at-most-once fails.  A duplicate commit needs no [BoundaryOK] failure;
    - [w_smuggle]: no retry at all, one commit whose content is not the
      request's: everything holds except [BoundaryOK].  A [BoundaryOK]
      failure needs no duplicate;
    - [w_unauth]: a retry no policy but [AnyRetry] allows (the first
      attempt was alive), committed once: [BoundaryOK] and logical
      at-most-once hold, authorization by [SafeRetry] and by [NoRetry]
      fails.  Logical at-most-once does not imply authorization;
    - [w_safe]: a retry after the first attempt's back end stopped
      reading, authorized by [SafeRetry], committed once; the request's
      state goes dead -> in flight -> committed once, so [lstat] is not
      monotone;
    - [w_same]: two logical requests with the same content, each
      committed once: logical at-most-once holds while at-most-once by
      content ([ContentAMO]) fails.  Identity is not content.
    [es_retry_independent] collects them.  [BoundaryOK] is content only,
    not SD's boundary integrity (anchors, byte footprints, exclusivity),
    so these witnesses separate duplicate commit from abstract content
    consistency, not from smuggling as SD defines it.  On SD's own traces
    [SDLayers.classify_duplicate] classifies a duplicate as a policy
    violation, not a structural one; on concrete connections ES59
    ([ESRetryWitness2.i_dup]) gives a duplicate with SD's boundary
    integrity on every connection.
    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import ESClose ESRetry.
Import ListNotations.

Local Abbreviation St := (rs nat nat).
Local Abbreviation Run := (RRun nat nat).
Local Abbreviation Step := (RStep nat nat).

(** At most one commit per content: what a content-based deduplication would check. *)
Definition ContentAMO (s : St) : Prop :=
  forall c c' i i' q, nth_error (rk _ _ s) c = Some (i, q) -> nth_error (rk _ _ s) c' = Some (i', q) -> c = c'.

Ltac go R e :=
  let H := fresh "R" in
  pose proof (RRS nat nat _ _ _ _ R e) as H; cbn [upd firstn skipn app a_lid a_kind a_rcl a_st] in H; clear R; rename H into R.

Lemma adv_qd : adv SQueued SDelivered. Proof. right. exact I. Qed.

Theorem w_dup : exists s h, Run s h /\ RInv _ _ s /\ Authorized _ _ AnyRetry h /\ BoundaryOK _ _ eq s /\ AttemptAMO _ _ s /\
  ~ LogicalAMO _ _ s /\ lstat_of _ _ s 0 = LMulti /\ ~ Authorized _ _ SafeRetry h /\ length (ra _ _ s) = 2.
Proof.
  pose proof (RR0 nat nat) as R.
  go R (SFront nat nat [] [] [] 7).
  go R (SFirst nat nat [7] [] [] 0 ltac:(cbn; lia) ltac:(intros x [])).
  go R (SAdv nat nat [7] [At 0 AFirst SQueued false] [] 0 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SRetry nat nat [7] [At 0 AFirst SDelivered false] [] 0 ltac:(eexists; split; [left; reflexivity|reflexivity])).
  go R (SAdv nat nat [7] [At 0 AFirst SDelivered false; At 0 ARetry SQueued false] [] 1 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SBack nat nat [7] [At 0 AFirst SDelivered false; At 0 ARetry SDelivered false] [] 0 _ 7 eq_refl eq_refl eq_refl).
  go R (SBack nat nat [7] [At 0 AFirst SCommitted false; At 0 ARetry SDelivered false] [(0, 7)] 1 _ 7 eq_refl eq_refl eq_refl).
  eexists; eexists. split; [exact R|]. split; [exact (es_r_inv _ _ _ _ R)|].
  split; [intros s l _; exact I|].
  split; [intros c i q x E Ex; destruct c as [|[|[]]]; cbn in E; try discriminate; injection E as <- <-;
          cbn in Ex; injection Ex as <-; eexists; split; reflexivity|].
  split; [exact (es_attempt_amo _ _ _ _ R)|].
  split; [intros A; pose proof (A 0 1 0 1 7 7 _ _ eq_refl eq_refl eq_refl eq_refl eq_refl); discriminate|].
  split; [reflexivity|].
  split; [|reflexivity].
  intros A. pose proof (A _ 0 ltac:(cbn; right; right; right; left; reflexivity) (At 0 AFirst SDelivered false) (or_introl eq_refl) eq_refl) as D.
  discriminate D.
Qed.

Ltac noret := intros ?s ?l Hin; cbn in Hin; repeat destruct Hin as [Hin|Hin]; (discriminate Hin || destruct Hin).

Ltac bok := intros c i q x E Ex; destruct c as [|[|[]]]; cbn in E; try discriminate; injection E as <- <-;
  cbn in Ex; injection Ex as <-; eexists; split; reflexivity.

Theorem w_smuggle : exists s h, Run s h /\ RInv _ _ s /\ Authorized _ _ NoRetry h /\ Authorized _ _ SafeRetry h /\
  AttemptAMO _ _ s /\ LogicalAMO _ _ s /\ ~ BoundaryOK _ _ eq s.
Proof.
  pose proof (RR0 nat nat) as R.
  go R (SFront nat nat [] [] [] 7).
  go R (SFirst nat nat [7] [] [] 0 ltac:(cbn; lia) ltac:(intros x [])).
  go R (SAdv nat nat [7] [At 0 AFirst SQueued false] [] 0 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SBack nat nat [7] [At 0 AFirst SDelivered false] [] 0 _ 8 eq_refl eq_refl eq_refl).
  eexists; eexists. split; [exact R|]. split; [exact (es_r_inv _ _ _ _ R)|].
  split; [noret|].
  split; [noret|].
  split; [exact (es_attempt_amo _ _ _ _ R)|].
  split; [exact (proj1 (proj2 (proj2 (es_noretry _ _ _ _ R ltac:(noret)))))|].
  intros B. destruct (B 0 0 8 _ eq_refl eq_refl) as (p & Ep & Eq). cbn in Ep. injection Ep as <-. discriminate Eq.
Qed.

Theorem w_unauth : exists s h, Run s h /\ RInv _ _ s /\ BoundaryOK _ _ eq s /\ LogicalAMO _ _ s /\
  Authorized _ _ AnyRetry h /\ ~ Authorized _ _ SafeRetry h /\ ~ Authorized _ _ NoRetry h /\ length (ra _ _ s) = 2.
Proof.
  pose proof (RR0 nat nat) as R.
  go R (SFront nat nat [] [] [] 7).
  go R (SFirst nat nat [7] [] [] 0 ltac:(cbn; lia) ltac:(intros x [])).
  go R (SAdv nat nat [7] [At 0 AFirst SQueued false] [] 0 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SRetry nat nat [7] [At 0 AFirst SDelivered false] [] 0 ltac:(eexists; split; [left; reflexivity|reflexivity])).
  go R (SClose nat nat [7] [At 0 AFirst SDelivered false; At 0 ARetry SQueued false] [] 0 _ eq_refl).
  go R (SAdv nat nat [7] [At 0 AFirst SDelivered true; At 0 ARetry SQueued false] [] 1 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SBack nat nat [7] [At 0 AFirst SDelivered true; At 0 ARetry SDelivered false] [] 1 _ 7 eq_refl eq_refl eq_refl).
  eexists; eexists. split; [exact R|]. split; [exact (es_r_inv _ _ _ _ R)|]. split; [bok|].
  split; [intros c c' i i' q q' x x' E E'; destruct c as [|[]]; try discriminate E; destruct c' as [|[]]; try discriminate E'; reflexivity|].
  split; [intros s l _; exact I|].
  split; [intros A; pose proof (A _ 0 ltac:(cbn; right; right; right; left; reflexivity) (At 0 AFirst SDelivered false) (or_introl eq_refl) eq_refl) as D;
          discriminate D|].
  split; [intros A; exact (A _ 0 ltac:(cbn; right; right; right; left; reflexivity))|reflexivity].
Qed.

Ltac safeok := intros ?s ?l Hin; cbn in Hin; repeat destruct Hin as [Hin|Hin]; try discriminate Hin; try (match type of Hin with False => destruct Hin end);
  injection Hin as <- <-; intros ?a Ha _; destruct Ha as [<-|[]]; reflexivity.

Theorem w_safe : exists s1 h1 s2 h2 s h,
  Run s1 h1 /\ lstat_of _ _ s1 0 = LDead /\
  Run s2 h2 /\ lstat_of _ _ s2 0 = LLive /\ (exists e, h2 = h1 ++ e) /\
  Run s h /\ (exists e, h = h2 ++ e) /\ Authorized _ _ SafeRetry h /\ ~ Authorized _ _ NoRetry h /\
  LogicalAMO _ _ s /\ BoundaryOK _ _ eq s /\ lstat_of _ _ s 0 = LOnce /\ length (ra _ _ s) = 2.
Proof.
  pose proof (RR0 nat nat) as R.
  go R (SFront nat nat [] [] [] 7).
  go R (SFirst nat nat [7] [] [] 0 ltac:(cbn; lia) ltac:(intros x [])).
  go R (SAdv nat nat [7] [At 0 AFirst SQueued false] [] 0 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SClose nat nat [7] [At 0 AFirst SDelivered false] [] 0 _ eq_refl).
  pose proof R as R1.
  go R (SRetry nat nat [7] [At 0 AFirst SDelivered true] [] 0 ltac:(eexists; split; [left; reflexivity|reflexivity])).
  pose proof R as R2.
  go R (SAdv nat nat [7] [At 0 AFirst SDelivered true; At 0 ARetry SQueued false] [] 1 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SBack nat nat [7] [At 0 AFirst SDelivered true; At 0 ARetry SDelivered false] [] 1 _ 7 eq_refl eq_refl eq_refl).
  assert (A : Authorized nat nat SafeRetry
                ((((((([] ++ [(rinit, RFront nat nat 7)]) ++ [(RS _ _ [7] [] [], RFirst nat nat 0)]) ++
                  [(RS _ _ [7] [At 0 AFirst SQueued false] [], RAdv nat nat 0 SDelivered)]) ++
                  [(RS _ _ [7] [At 0 AFirst SDelivered false] [], RClose nat nat 0)]) ++
                  [(RS _ _ [7] [At 0 AFirst SDelivered true] [], RRetry nat nat 0)]) ++
                  [(RS _ _ [7] [At 0 AFirst SDelivered true; At 0 ARetry SQueued false] [], RAdv nat nat 1 SDelivered)]) ++
                  [(RS _ _ [7] [At 0 AFirst SDelivered true; At 0 ARetry SDelivered false] [], RBack nat nat 1 7)])).
  { safeok. }
  do 6 eexists. split; [exact R1|]. split; [reflexivity|]. split; [exact R2|]. split; [reflexivity|].
  split; [eexists; reflexivity|]. split; [exact R|]. split; [eexists; reflexivity|].
  split; [exact A|].
  split; [intros N; exact (N _ 0 ltac:(cbn; right; right; right; right; left; reflexivity))|].
  split; [exact (es_safe_logical_amo _ _ _ _ R A)|]. split; [bok|]. split; reflexivity.
Qed.

Theorem w_same : exists s h, Run s h /\ rc _ _ s = [7; 7] /\ Authorized _ _ NoRetry h /\
  LogicalAMO _ _ s /\ BoundaryOK _ _ eq s /\ ~ ContentAMO s /\ lstat_of _ _ s 0 = LOnce /\ lstat_of _ _ s 1 = LOnce.
Proof.
  pose proof (RR0 nat nat) as R.
  go R (SFront nat nat [] [] [] 7).
  go R (SFront nat nat [7] [] [] 7).
  go R (SFirst nat nat [7; 7] [] [] 0 ltac:(cbn; lia) ltac:(intros x [])).
  go R (SFirst nat nat [7; 7] [At 0 AFirst SQueued false] [] 1 ltac:(cbn; lia) ltac:(intros x [<-|[]]; discriminate)).
  go R (SAdv nat nat [7; 7] [At 0 AFirst SQueued false; At 1 AFirst SQueued false] [] 0 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SAdv nat nat [7; 7] [At 0 AFirst SDelivered false; At 1 AFirst SQueued false] [] 1 _ SDelivered eq_refl adv_qd ltac:(discriminate)).
  go R (SBack nat nat [7; 7] [At 0 AFirst SDelivered false; At 1 AFirst SDelivered false] [] 0 _ 7 eq_refl eq_refl eq_refl).
  go R (SBack nat nat [7; 7] [At 0 AFirst SCommitted false; At 1 AFirst SDelivered false] [(0, 7)] 1 _ 7 eq_refl eq_refl eq_refl).
  match type of R with RRun _ _ _ ?h => assert (NR : Authorized nat nat NoRetry h) by noret end.
  eexists; eexists. split; [exact R|]. split; [reflexivity|]. split; [exact NR|].
  split; [exact (proj1 (proj2 (proj2 (es_noretry _ _ _ _ R NR))))|].
  split; [intros c i q x E Ex; destruct c as [|[|[]]]; cbn in E; try discriminate; injection E as <- <-;
          cbn in Ex; injection Ex as <-; eexists; split; reflexivity|].
  split; [intros C; pose proof (C 0 1 0 1 7 eq_refl eq_refl); discriminate|]. split; reflexivity.
Qed.

(** ES49: the relations, collected. *)
Theorem es_retry_independent :
  (* proved implications *)
  (forall (s : St) h, Run s h -> RInv _ _ s /\ AttemptAMO _ _ s) /\
  (forall (s : St) h, Run s h -> Authorized _ _ SafeRetry h -> LogicalAMO _ _ s) /\
  (forall (s : St) h, Run s h -> Authorized _ _ NoRetry h -> LogicalAMO _ _ s) /\
  (* authorization (even of every retry) does not give logical at-most-once; [BoundaryOK] neither *)
  (exists (s : St) h, Run s h /\ Authorized _ _ AnyRetry h /\ BoundaryOK _ _ eq s /\ AttemptAMO _ _ s /\ ~ LogicalAMO _ _ s) /\
  (* a [BoundaryOK] failure needs no retry and no duplicate *)
  (exists (s : St) h, Run s h /\ Authorized _ _ NoRetry h /\ LogicalAMO _ _ s /\ ~ BoundaryOK _ _ eq s) /\
  (* logical at-most-once does not give authorization *)
  (exists (s : St) h, Run s h /\ BoundaryOK _ _ eq s /\ LogicalAMO _ _ s /\ ~ Authorized _ _ SafeRetry h /\ ~ Authorized _ _ NoRetry h) /\
  (* identity is not content *)
  (exists (s : St) h, Run s h /\ LogicalAMO _ _ s /\ ~ ContentAMO s).
Proof.
  split; [intros s h R; exact (conj (es_r_inv _ _ _ _ R) (es_attempt_amo _ _ _ _ R))|].
  split; [exact (es_safe_logical_amo nat nat)|].
  split; [intros s h R A; exact (proj1 (proj2 (proj2 (es_noretry _ _ _ _ R A))))|].
  split; [destruct w_dup as (s & h & R & _ & A & B & M & N & _); exists s, h; auto|].
  split; [destruct w_smuggle as (s & h & R & _ & A & _ & _ & L & B); exists s, h; auto|].
  split; [destruct w_unauth as (s & h & R & _ & B & L & _ & N1 & N2 & _); exists s, h; auto|].
  destruct w_same as (s & h & R & _ & _ & L & _ & N & _); exists s, h; auto.
Qed.
