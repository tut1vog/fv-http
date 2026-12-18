(** * SD06: non-vacuity and benign behaviour of the candidate definitions

    Each abstract scenario of SD06 is a concrete, well-formed trace
    ([WF]), and the correspondence definition [ProvFree] classifies it
    as intended:

    - benign, under the one-to-one policy with equality ([P_eq]):
      the empty run ([s_empty]), one request ([s_single]), several
      ([s_multi]), two requests with the same content and different
      identities and origins ([s_twins]), an early close with a request
      accepted and forwarded but never committed ([s_close]), a refusal
      ([s_refuse]), requests forwarded and not yet read by the receiver
      ([s_unread]);
    - benign under the policy that declares the transformation: a
      legal field rewrite ([s_rewrite], [P_rw]; it is *not* request
      integrity under [P_eq], [rewrite_needs_policy]), a cross-protocol
      translation in which the upstream content is of another type
      (stream id and content) and commitments come in another order than
      acceptances ([s_h2], [P_h2]);
    - a retry ([s_retry]) is benign under the retry policy and a
      violation under one-to-one ([retry_policy_dependent]); a
      health-check request the intermediary originates is benign only
      where the policy declares it ([s_health]);
    - non-vacuity: [s_smuggle] -- the receiver commits a second request
      built from the data of the first -- violates [ProvFree] under
      every policy ([smuggle_any_policy]), and its prefix-based
      classification depends on content alone ([SDRelations]).

    So [ProvFree] is satisfiable non-trivially, not trivially true, and
    neither lifecycle events nor declared transformations make it fail. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import SDExecution SDCorrespondence CompSpec.
Import ListNotations.

(** ** Tactics for concrete traces *)
Ltac enum H :=
  apply nth_error_enum in H; cbn in H; repeat destruct H as [H|H]; try contradiction;
  try discriminate H; try (injection H; intros; subst).

Ltac src H := cbn in H; repeat destruct H as [H|H]; try contradiction; try discriminate H; try (injection H; intros; subst).

Ltac acc H := let u := fresh "u" in let E := fresh "E" in let Eu := fresh "Eu" in
  destruct H as (u & E & Eu); enum E; cbn in Eu; subst.

Lemma in_cons_and {X} (u x : X) l (Q : Prop) : In u l /\ Q -> In u (x :: l) /\ Q.
Proof. intros [H q]. split; [right; exact H|exact q]. Qed.

Lemma or_r_and (A B Q : Prop) : B /\ Q -> (A \/ B) /\ Q.
Proof. intros [H q]. split; [right; exact H|exact q]. Qed.

(** Pick the element of a concrete list that satisfies the rest. *)
Ltac inpick := first [ split; [left; reflexivity | cbn; first [reflexivity | split; reflexivity]]
                     | apply in_cons_and; inpick | apply or_r_and; inpick ].

(** Find the acceptance position of a forwarded request. *)
Ltac accpos := first [ exists 0; split; [lia|reflexivity] | exists 1; split; [lia|reflexivity]
                     | exists 2; split; [lia|reflexivity] | exists 3; split; [lia|reflexivity] ].

(** [ProvFree] on a concrete trace with numeric identities. *)
Ltac provfree :=
  repeat split;
  [ (* Totality *) intros ? ? E; enum E; first [left; discriminate | right; cbn; auto]
  | (* Purity *) intros ? ? ? ? E Hi; enum E; src Hi; reflexivity
  | (* Functionality *) intros F ? ? E; enum E; cbn; lia
  | (* Injectivity *) intros F ? ? ? ? ? ? ? E E' Hi Hi'; enum E; enum E'; src Hi; src Hi'; first [reflexivity | discriminate F | lia]
  | (* SourceAccepted *) intros ? ? ? ? E Hi; enum E; src Hi; (eexists; cbn; inpick)
  | (* OrderPres *) intros F ? ? ? ? ? ? ? ? ? ? L E E' Hi Hi' A A'; enum E; enum E'; try lia; src Hi; src Hi';
      acc A; acc A'; first [lia | discriminate F]
  | (* Causality *) intros ? ? ? E Hi; enum E; src Hi; apply authb_sound; reflexivity ].

Ltac wf :=
  split; [|split];
  [ cbn; repeat constructor; cbn; intros H; repeat destruct H as [H|H]; first [discriminate | contradiction]
  | intros ? ? E; enum E; accpos
  | cbn; repeat constructor; cbn; intros H; repeat destruct H as [H|H]; first [discriminate | contradiction] ].

(** ** Scenarios over numbers: identity, origin, content are all [nat] *)
Abbreviation Tr := (trace nat nat nat nat nat).
Definition U (i o s : nat) : ureq nat nat nat := UReq i o s.
Definition D (k s : nat) (src : list (nat * role)) : dreq nat nat nat nat := DReq k s src None.

Definition P_eq : policy nat nat := one_to_one eq.

Definition a := U 1 7 100.
Definition b := U 2 8 200.
Definition b' := U 2 8 100.   (** same content as [a], other identity and origin *)

Definition s_empty : Tr := [].
Definition s_single : Tr := [EAccept a; EForward a; ECommit (D 1 100 [(1, KMsg)])].
Definition s_multi : Tr :=
  [EAccept a; EAccept b; EForward a; EForward b; ECommit (D 1 100 [(1, KMsg)]); ECommit (D 2 200 [(2, KMsg)])].
Definition s_twins : Tr :=
  [EAccept a; EAccept b'; EForward a; EForward b'; ECommit (D 1 100 [(1, KMsg)]); ECommit (D 2 100 [(2, KMsg)])].
Definition s_close : Tr := [EAccept a; EForward a; EAccept b; EUClose; EDClose].
Definition s_refuse : Tr := [EAccept a; ERefuse 1; EAccept b; EForward b; ECommit (D 1 200 [(2, KMsg)])].
Definition s_unread : Tr := [EAccept a; EAccept b; EForward a; EForward b; ECommit (D 1 100 [(1, KMsg)])].

Theorem s_empty_ok : WF s_empty /\ ProvFree P_eq s_empty /\ Integrity P_eq s_empty.
Proof.
  split; [wf|]. split; [provfree|].
  split; intros j d; [intros i E|intros i o u E]; enum E.
Qed.

Ltac integrity :=
  split;
  [ intros ? ? ? E Hi; enum E; src Hi; (eexists; cbn; inpick)
  | intros ? ? ? ? ? E Hi Ho; enum E; discriminate Ho ].

Theorem s_single_ok : WF s_single /\ CorrLegal P_eq s_single.
Proof. split; [wf|]. split; [provfree|integrity]. Qed.

Theorem s_multi_ok : WF s_multi /\ CorrLegal P_eq s_multi.
Proof. split; [wf|]. split; [provfree|integrity]. Qed.

Theorem s_twins_ok : WF s_twins /\ CorrLegal P_eq s_twins.
Proof. split; [wf|]. split; [provfree|integrity]. Qed.

Theorem s_close_ok : WF s_close /\ CorrLegal P_eq s_close.
Proof.
  split; [wf|]. split; [provfree|].
  split; intros j d; [intros i E|intros i o u E]; enum E.
Qed.

Theorem s_refuse_ok : WF s_refuse /\ CorrLegal P_eq s_refuse.
Proof. split; [wf|]. split; [provfree|integrity]. Qed.

Theorem s_unread_ok : WF s_unread /\ CorrLegal P_eq s_unread.
Proof. split; [wf|]. split; [provfree|integrity]. Qed.

(** ** Declared transformations *)

(** A legal field rewrite: the intermediary adds a field, which here
    changes the content [s] to [s + 1000]. *)
Definition P_rw : policy nat nat := one_to_one (fun s t => t = s + 1000).
Definition s_rewrite : Tr := [EAccept a; EForward a; ECommit (D 1 1100 [(1, KMsg)])].

Theorem s_rewrite_ok : WF s_rewrite /\ CorrLegal P_rw s_rewrite.
Proof. split; [wf|]. split; [provfree|integrity]. Qed.

(** Under the equality policy the same run is not request integrity --
    and it is still smuggling-free: the rewrite is an integrity question,
    not a provenance one. *)
Theorem rewrite_needs_policy : ProvFree P_eq s_rewrite /\ ~ Integrity P_eq s_rewrite.
Proof.
  split; [provfree|]. intros [Sc _].
  destruct (Sc 0 (D 1 1100 [(1, KMsg)]) 1 eq_refl (or_introl eq_refl)) as (u & Hu & Eu & R).
  apply accepted_In in Hu. cbn in Hu. repeat destruct Hu as [Hu|Hu]; try contradiction; try discriminate Hu.
  injection Hu as <-. cbn in R. discriminate R.
Qed.

(** A cross-protocol translation: upstream units are (stream id,
    content) pairs, downstream content a number; streams 1 and 3 are
    accepted in that order and committed in the other (multiplexing). *)
Abbreviation Tr2 := (trace nat nat (nat * nat) nat nat).
Definition P_h2 : policy (nat * nat) nat := Pol (fun s t => snd s = t) false false false (fun _ => False).
Definition h2a : ureq nat nat (nat * nat) := UReq 1 7 (1, 100).
Definition h2b : ureq nat nat (nat * nat) := UReq 3 7 (3, 300).
Definition s_h2 : Tr2 :=
  [EAccept h2a; EAccept h2b; EForward h2a; EForward h2b;
   ECommit (DReq 1 300 [(3, KMsg)] None); ECommit (DReq 2 100 [(1, KMsg)] None)].

Theorem s_h2_ok : WF s_h2 /\ CorrLegal P_h2 s_h2.
Proof. split; [wf|]. split; [provfree|integrity]. Qed.

(** With order preservation required, the same run is a violation: the
    order clause belongs to the policy, not to the generic definition. *)
Theorem h2_order_policy_dependent : ~ ProvFree (Pol (fun (s : nat * nat) t => snd s = t) false false true (fun _ => False)) s_h2.
Proof.
  intros (_ & _ & _ & _ & _ & Op & _).
  enough (1 <= 0) by lia.
  refine (Op eq_refl 0 1 _ _ 3 1 KMsg KMsg 1 0 _ eq_refl eq_refl (or_introl eq_refl) (or_introl eq_refl) _ _).
  - lia.
  - exists h2b. split; reflexivity.
  - exists h2a. split; reflexivity.
Qed.

(** ** Retries and requests the intermediary originates *)
Definition P_retry : policy nat nat := Pol eq true false true (fun _ => False).
Definition s_retry : Tr := [EAccept a; EForward a; ECommit (D 1 100 [(1, KMsg)]); ECommit (D 2 100 [(1, KMsg)])].

Theorem s_retry_ok : WF s_retry /\ CorrLegal P_retry s_retry.
Proof. split; [wf|]. split; [provfree|integrity]. Qed.

Theorem retry_policy_dependent : ProvFree P_retry s_retry /\ ~ ProvFree P_eq s_retry.
Proof.
  split; [provfree|]. intros (_ & _ & _ & Inj & _).
  enough (0 = 1) by discriminate.
  exact (Inj eq_refl 0 1 _ _ 1 KMsg KMsg eq_refl eq_refl (or_introl eq_refl) (or_introl eq_refl)).
Qed.

Definition P_health : policy nat nat := Pol eq false false true (fun t => t = 0).
Definition s_health : Tr := [ECommit (D 9 0 [])].

Theorem s_health_ok : WF s_health /\ ProvFree P_health s_health /\ ~ ProvFree P_eq s_health.
Proof.
  split; [wf|]. split; [provfree|].
  intros (Tt & _). destruct (Tt 0 _ eq_refl) as [N|N]; [exact (N eq_refl)|exact N].
Qed.

(** ** Non-vacuity: a smuggled commitment *)

(** The receiver commits the forwarded request, then a second request
    built from its data (bytes of its body read as a new message). *)
Definition s_smuggle : Tr := [EAccept a; EForward a; ECommit (D 1 100 [(1, KMsg)]); ECommit (D 2 999 [(1, KData)])].

Theorem smuggle_any_policy (P : policy nat nat) : WF s_smuggle /\ ~ ProvFree P s_smuggle.
Proof.
  split; [wf|]. intros (_ & Pu & _).
  pose proof (Pu 1 (D 2 999 [(1, KData)]) 1 KData eq_refl (or_introl eq_refl)). discriminate.
Qed.

(** And the definition is not trivially false: a well-formed run with a
    commitment satisfies it under every policy. *)
Theorem provfree_nonvacuous (P : policy nat nat) : ProvFree P s_single.
Proof.
  repeat split.
  - intros j d E. enum E. left. discriminate.
  - intros j d i k E Hi. enum E. src Hi. reflexivity.
  - intros F j d E. enum E. cbn. lia.
  - intros F j j' d d' i k k' E E' Hi Hi'. enum E. enum E'. reflexivity.
  - intros j d i k E Hi. enum E. src Hi. eexists. cbn. inpick.
  - intros F j j' d d' i i' k k' x x' L E E'. enum E. enum E'. lia.
  - intros c d i E Hi. enum E. src Hi. apply authb_sound. reflexivity.
Qed.
