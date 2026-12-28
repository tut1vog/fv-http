(** * SD-TR and SD-II: one bit for what the observation of a hop hides (TR37, TR38)

    [TRBoundHcc.bound_seen] needs [Tidy]: the origin counts nothing in for
    a request that it has declared over.  Here that is no longer assumed.

    - [tidy_late]: [Tidy] is that [TRLate.Late] is not so.
    - [bound_bit]: with an observation [Ended] of every connection,
      [BoundaryOK] is [HBoundOK] on each and no [Late].  [bound_bit_on]:
      the same with a bit for every connection.  That all requests begun
      are on the observation is part of [Ended]; for [ended_of] it follows
      from [LastOpen] ([bound_bit_of]).
    - [joint_bit]: for [Judge] and [BoundaryOK] together [LastOpen] is not
      needed, as it follows from [EOK].
    - [same_seen]: two executions with the same [ended_of] on every
      connection, the same record and the same octets on every stream and
      every connection, all of them taken by the origin as far; in one,
      three octets after a declared end are dropped, in the other counted
      in for the request.  The first is [BoundaryOK], the second is not.
      [no_judge]: so nothing that looks at these alone decides
      [BoundaryOK], while [bound_bit] does with one bit more.

    One bit is the least for observations that these two executions share.
    Where none counts on after a declared end, none is needed: on RT's
    executions the bit is always down ([real_not_late]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import XOne XOneH1B RTSys RTObs RTGen RTHops RTAbort RTAbortObs RTSettled TRMach TRRun TREarly TRGround TRConsume TRBound TRReal TRLate UConsume UBoundOK TRConsumeHcc TRBoundHcc.
Import ListNotations.
Local Abbreviation len := List.length.
Local Abbreviation eps s c := (p_eps (st_pipe s c)).

Theorem tidy_late s : Tidy s <-> ~ Late s.
Proof. rewrite not_late. split; [intros H c j a m x; exact (H c j a m x)|intros H c j a m x; exact (H c j a m x)]. Qed.
Theorem last_same s : TRLate.LastOpen s <-> TRBoundHcc.LastOpen s.
Proof. split; intros H; exact H. Qed.
Theorem bound_bit h s o : Run h s -> (forall c, Ended s c (o c)) -> (BoundaryOK s <-> (forall c, HBoundOK (o c)) /\ ~ Late s).
Proof.
  intros R S. split.
  - intros B. pose proof (bound_not_late _ _ R B) as N. split; [|exact N]. apply (bound_seen s o S); [now apply tidy_late|exact B].
  - intros [H N]. apply (bound_seen s o S); [now apply tidy_late|exact H].
Qed.
Theorem bound_bit_on h s o (l : nat -> bool) : Run h s -> (forall c, Ended s c (o c)) -> (forall c, l c = true <-> LateOn s c) -> (BoundaryOK s <-> forall c, HBoundOK (o c) /\ l c = false).
Proof.
  intros R S L. rewrite (bound_bit _ _ _ R S). split.
  - intros [H N] c. split; [exact (H c)|]. apply not_true_iff_false. intros E. apply N, late_on. exists c. now apply L.
  - intros H. split; [intros c; exact (proj1 (H c))|]. intros Q. apply late_on in Q as (c & Q). apply L in Q. rewrite (proj2 (H c)) in Q. discriminate Q.
Qed.
Theorem bound_bit_of h s : Run h s -> TRBoundHcc.LastOpen s -> (BoundaryOK s <-> (forall c, HBoundOK (ended_of s c)) /\ ~ Late s).
Proof. intros R La. apply (bound_bit h); [exact R|]. intros c. now apply ended_seen. Qed.
Theorem joint_bit s : Run true s -> (Judge s /\ BoundaryOK s <-> EOK (st_log s) /\ (forall c, HBoundOK (ended_of s c)) /\ ~ Late s).
Proof.
  intros R. split.
  - intros [[K _] B]. split; [exact K|]. apply (bound_bit_of _ _ R (eok_last_open _ _ R K)). exact B.
  - intros (K & H). assert (B : BoundaryOK s) by exact (proj2 (bound_bit_of _ _ R (eok_last_open _ _ R K)) H). split; [exact (bound_judge _ R K B)|exact B].
Qed.

(** ** The bit cannot be left out *)
(** All that is the same in the two executions. *)
Definition Alike (s s' : state) : Prop :=
  (forall c, ended_of s c = ended_of s' c) /\ st_log s = st_log s' /\ st_out s = st_out s' /\ st_read s = st_read s' /\
  forall c, p_up (st_pipe s c) = p_up (st_pipe s' c) /\ p_pos (st_pipe s c) = p_pos (st_pipe s' c) /\ p_back (st_pipe s c) = p_back (st_pipe s' c) /\ p_hpos (st_pipe s c) = p_hpos (st_pipe s' c) /\ p_heard (st_pipe s c) = p_heard (st_pipe s' c).
Definition declared := two ++ [Begin 0 10; End 0].
Definition then_dropped := declared ++ [Pass 0 3].
Definition then_counted := declared ++ [More 0 3].
Theorem same_seen : exists s s', play true start then_dropped = Some s /\ play true start then_counted = Some s' /\ Alike s s' /\
  TRBoundHcc.LastOpen s /\ TRBoundHcc.LastOpen s' /\ BoundaryOK s /\ ~ BoundaryOK s' /\ ~ Late s /\ Late s'.
Proof.
  destruct (play true start then_dropped) as [s|] eqn:P; [|vm_compute in P; discriminate P]. destruct (play true start then_counted) as [s'|] eqn:P'; [|vm_compute in P'; discriminate P']. exists s, s'. split; [reflexivity|]. split; [reflexivity|].
  assert (B : BoundaryOK s) by (apply (bound_exactly _ _ (play_free _ _ _ _ P)); intros M; apply misreadb_ok in M; vm_compute in M; discriminate M).
  assert (N : ~ BoundaryOK s') by (rewrite (bound_exactly _ _ (play_free _ _ _ _ P')); intros M; apply M, misreadb_ok; vm_compute; reflexivity).
  pose proof (bound_not_late _ _ (play_run true _ _ _ (R_start true) P) B) as L.
  vm_compute in P. vm_compute in P'. injection P as <-. injection P' as <-.
  split; [|split; [|split; [|split; [exact B|split; [exact N|split; [exact L|]]]]]].
  - split; [intros [|c]; reflexivity|]. repeat (split; [reflexivity|]). intros [|c]; repeat split.
  - intros [|c] [|[|j]] a m E H; try discriminate E. destruct (H 10). cbn. auto 9.
  - intros [|c] [|[|j]] a m E H; try discriminate E. destruct (H 10). cbn. auto 9.
  - apply lateb_ok. reflexivity.
Qed.
Theorem no_judge : ~ exists J : (nat -> hobs) -> list fact -> Prop, (forall o o' l, (forall c, o c = o' c) -> J o l -> J o' l) /\ forall h s, Run h s -> TRBoundHcc.LastOpen s -> (J (ended_of s) (st_log s) <-> BoundaryOK s).
Proof.
  intros (J & Po & H). destruct same_seen as (s & s' & P & P' & (A & El & _) & La & La' & B & N & _). apply N. apply (H true _ (play_run true _ _ _ (R_start true) P') La'). apply (H true _ (play_run true _ _ _ (R_start true) P) La) in B. rewrite <- El. exact (Po _ _ _ A B).
Qed.

(** ** RT's executions *)
Theorem real_not_late jobs p s r : Walk jobs p s -> Follows jobs p s r -> ~ Late r.
Proof. intros W F. exact (bound_not_late _ _ (follows_run _ _ _ _ F) (real_bound _ _ _ _ W F)). Qed.
