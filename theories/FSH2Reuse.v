(** * FS-II-C, FS-F08: one source changed, and every run of a convention

    [FSH2Resp.registered] and its corollaries say that on a connection
    that conforms THERE IS a run with a given source, and what its verdict
    is.  In the run that they build every response has that one source and
    one octet is used.  Here is what holds of EVERY run that conforms.

    Of one response, in any run:

    - [use_exact]: an octet of response [k] is rightly used for [n] if and
      only if [n] is the source of [k], and had been begun when [k] was
      made;
    - [other_source]: so if an octet of [k] is used for [n] and the source
      of [k] is not [n], there is a desync, whatever else the run has.

    Two runs that differ in one source:

    - [retag k src]: the run with [src] for the source of response [k].
      [retag_same]: the connection, the uses, which response an octet is
      of and the sources of all others stay, and so does whether a use of
      any other is right;
    - [retag_exact]: from a run without desync it makes one with a desync
      if and only if some octet of [k] is used for a request that is not
      [src].

    Conventions for what a source says:

    - [By_content from]: it is the request that the content of the
      response comes from first, [from k].  [content_strays]: every run
      that keeps to it has a desync, if an octet of a response is used for
      a request that its content does not come from.  [content_unused]:
      without the use it need not have one, so the convention alone is not
      enough;
    - [TRMade2.Own_source]: it is the request on the stream that the
      response is sent on.  [recipient_fine]: every run that keeps to it
      has no desync, if the request had been read when the response was
      made and the client uses by the stream.

    None of this says that a reuse is allowed (RFC 9111 §4): [from] is
    given, and no cache is in the model.  No axiom, and no definition of
    SD is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Into HFXH2Ex TRFreeTwo TRFreeRun TRMade2 TRMade2Ex FSH2Local FSH2Conf FSH2Use.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).

(** ** Of one response *)
Theorem use_exact t k src t0 n : Made t k src t0 -> (Right t k n <-> src = Some n /\ Begun2 n (conn t0)).
Proof.
  intros M. split.
  - intros (t1 & M1 & B). destruct (made_one _ _ _ _ _ _ M M1) as [-> ->]. auto.
  - intros [-> B]. now exists t0.
Qed.
Theorem other_source v r pol limit rt p n k src t0 : Conf21 v r pol limit rt -> Takes rt p n -> Octet rt p k -> Made rt k src t0 -> src <> Some n -> Desync_plus rt.
Proof. intros C T O M N. rewrite (conf21_verdict _ _ _ _ _ C). exists p, n, k. split; [exact T|]. split; [exact O|]. rewrite (use_exact _ _ _ _ n M). now intros [E _]. Qed.

(** ** One source changed *)
Section Recode.
Variable g : nat -> option nat -> option nat.
Definition recode1 (m : nat) (e : rev2) : rev2 := match e with RMake src => RMake (g m src) | _ => e end.
Fixpoint recode (m : nat) (t : list rev2) : list rev2 := match t with [] => [] | e :: r => recode1 m e :: recode (m + len (makes1 e)) r end.
Lemma recode_app a b : forall m, recode m (a ++ b) = recode m a ++ recode (m + len (makes a)) b.
Proof.
  induction a as [|e a IH]; intros m; [cbn; now rewrite Nat.add_0_r|]. change (makes (e :: a)) with (makes1 e ++ makes a). cbn [app recode]. rewrite IH, length_app, Nat.add_assoc. reflexivity.
Qed.
Lemma recode_conn t : forall m, conn (recode m t) = conn t.
Proof. induction t as [|e t IH]; intros m; [reflexivity|]. cbn [recode]. unfold conn in *. cbn [flat_map]. rewrite IH. now destruct e. Qed.
Lemma recode_makes t : forall m, len (makes (recode m t)) = len (makes t).
Proof. induction t as [|e t IH]; intros m; [reflexivity|]. cbn [recode]. unfold makes in *. cbn [flat_map]. rewrite !length_app, IH. now destruct e. Qed.
Lemma recode_run t s : RRun t s -> RRun (recode 0 t) s.
Proof.
  induction 1 as [|t s src R IH P|t s k e s' R IH S C L|t s e s' R IH S C|t s p n R IH Lv H B]; [constructor|..]; rewrite recode_app; cbn [recode recode1].
  - now constructor.
  - econstructor; [exact IH|exact S|exact C|now rewrite recode_makes].
  - econstructor; [exact IH|exact S|exact C].
  - constructor; [exact IH|exact Lv|now rewrite recode_conn|now rewrite recode_conn].
Qed.
Lemma recode_split t : forall m a x b, recode m t = a ++ x :: b -> exists a' x' b', t = a' ++ x' :: b' /\ a = recode m a' /\ x = recode1 (m + len (makes a')) x' /\ b = recode (m + len (makes a') + len (makes1 x')) b'.
Proof.
  induction t as [|e t IH]; intros m a x b E; [destruct a; discriminate E|]. cbn [recode] in E. destruct a as [|y a]; injection E as E1 E2.
  - exists [], e, t. cbn. rewrite Nat.add_0_r. auto.
  - destruct (IH _ _ _ _ E2) as (a' & x' & b' & -> & -> & -> & ->). exists (e :: a'), x', b'. change (makes (e :: a')) with (makes1 e ++ makes a'). rewrite length_app, Nat.add_assoc. cbn [app recode]. rewrite E1. auto.
Qed.
Lemma recode_takes t p n : Takes (recode 0 t) p n <-> Takes t p n.
Proof.
  unfold Takes. split; intros I; apply in_split in I as (a & b & E).
  - apply recode_split in E as (a' & x & b' & -> & _ & E & _). destruct x; try discriminate E. cbn in E. rewrite E. apply in_or_app. right. now left.
  - rewrite E, recode_app. apply in_or_app. right. now left.
Qed.
Lemma recode_spoken t p k i : Spoken (recode 0 t) p k i <-> Spoken t p k i.
Proof.
  split; intros (a & txt & x & b & kd & E & K & L).
  - apply recode_split in E as (a' & y & b' & -> & -> & E & _). destruct y; try discriminate E. cbn in E. injection E as -> <-. rewrite recode_conn in L. now exists a', txt, x, b', kd.
  - exists (recode 0 a), txt, x, (recode (len (makes a)) b), kd. rewrite E, recode_app, recode_conn. cbn. rewrite Nat.add_0_r. auto.
Qed.
Lemma recode_octet t p k : Octet (recode 0 t) p k <-> Octet t p k.
Proof. unfold Octet. split; intros (i & S); exists i; now apply recode_spoken. Qed.
Lemma recode_made t k src t0 : Made t k src t0 -> Made (recode 0 t) k (g k src) (recode 0 t0).
Proof. intros (b & -> & <-). exists (recode (len (makes t0) + 1) b). rewrite recode_app, recode_makes. auto. Qed.
Lemma recode_back t k src t0 : Made (recode 0 t) k src t0 -> exists src' t0', Made t k src' t0' /\ src = g k src' /\ t0 = recode 0 t0'.
Proof.
  intros (b & E & L). apply recode_split in E as (a' & y & b' & -> & -> & E & _). rewrite recode_makes in L. destruct y as [s| | |]; try discriminate E. cbn in E. injection E as ->. rewrite L. exists s, a'. split; [now exists b'|auto].
Qed.
End Recode.
Definition retag (k : nat) (src : option nat) (t : list rev2) : list rev2 := recode (fun m s => if m =? k then src else s) 0 t.
Theorem retag_same k src t : conn (retag k src t) = conn t /\ (forall p n, Takes (retag k src t) p n <-> Takes t p n) /\ (forall p k' i, Spoken (retag k src t) p k' i <-> Spoken t p k' i) /\
  (forall k' src', k' <> k -> ((exists t0, Made (retag k src t) k' src' t0) <-> exists t0, Made t k' src' t0)) /\ (forall k' n, k' <> k -> (Right (retag k src t) k' n <-> Right t k' n)) /\
  (forall src' t0, Made t k src' t0 -> exists t1, Made (retag k src t) k src t1 /\ conn t1 = conn t0).
Proof.
  assert (F : forall k' src' t0, k' <> k -> Made t k' src' t0 -> exists t1, Made (retag k src t) k' src' t1 /\ conn t1 = conn t0).
  { intros k' src' t0 N M. apply (recode_made (fun m s => if m =? k then src else s)) in M. cbn beta in M. rewrite (proj2 (Nat.eqb_neq _ _) N) in M. eexists. split; [exact M|apply recode_conn]. }
  assert (B : forall k' src' t0, k' <> k -> Made (retag k src t) k' src' t0 -> exists t1, Made t k' src' t1 /\ conn t0 = conn t1).
  { intros k' src' t0 N M. apply recode_back in M as (s & t1 & M & E & ->). rewrite (proj2 (Nat.eqb_neq _ _) N) in E. subst s. exists t1. split; [exact M|apply recode_conn]. }
  split; [apply recode_conn|]. split; [intros; apply recode_takes|]. split; [intros; apply recode_spoken|]. split; [|split].
  - intros k' src' N. split; intros (t0 & M); [destruct (B _ _ _ N M) as (t1 & M' & _)|destruct (F _ _ _ N M) as (t1 & M' & _)]; now exists t1.
  - intros k' n N. split; intros (t0 & M & Bg); [destruct (B _ _ _ N M) as (t1 & M' & E)|destruct (F _ _ _ N M) as (t1 & M' & E)]; exists t1; (split; [exact M'|]); [now rewrite <- E|now rewrite E].
  - intros src' t0 M. apply (recode_made (fun m s => if m =? k then src else s)) in M. cbn beta in M. rewrite Nat.eqb_refl in M. eexists. split; [exact M|apply recode_conn].
Qed.
Theorem retag_conf v r pol limit k src rt : Conf21 v r pol limit rt -> Conf21 v r pol limit (retag k src rt).
Proof. intros ((s & R) & C). split; [exists s; now apply recode_run|]. now rewrite (proj1 (retag_same k src rt)). Qed.
Theorem retag_exact v r pol limit k src rt : Conf21 v r pol limit rt -> ~ Desync_plus rt ->
  (Desync_plus (retag k src rt) <-> exists p n, Takes rt p n /\ Octet rt p k /\ src <> Some n).
Proof.
  intros C N. pose proof (retag_conf _ _ _ _ k src _ C) as C'. destruct (retag_same k src rt) as (_ & T & S & _ & Ro & Mk). assert (O : forall p k', Octet (retag k src rt) p k' <-> Octet rt p k') by (intros; apply recode_octet).
  rewrite (conf21_verdict _ _ _ _ _ C) in N. split.
  - rewrite (conf21_verdict _ _ _ _ _ C'). intros (p & n & k' & U & Q & W). apply T in U. apply O in Q. destruct C as ((s & R) & _).
    assert (Rt : Right rt k' n) by (destruct (right_dec _ _ _ _ n R Q) as [Y|Y]; [exact Y|destruct N; now exists p, n, k']).
    destruct (Nat.eq_dec k' k) as [->|Nk]; [|destruct W; now apply Ro]. exists p, n. split; [exact U|]. split; [exact Q|]. intros ->. apply W. destruct Rt as (t0 & M & B). destruct (Mk _ _ M) as (t1 & M' & E). exists t1. split; [exact M'|now rewrite E].
  - intros (p & n & U & Q & W). pose proof C as ((s & R) & _). destruct (octet_made _ _ _ _ R Q) as (src' & t0 & M). destruct (Mk _ _ M) as (t1 & M' & _). refine (other_source _ _ _ _ _ p n k src t1 C' _ _ M' W); [now apply T|now apply O].
Qed.

(** ** Conventions *)
Definition By_content (from : nat -> option nat) (t : list rev2) : Prop := forall k src t0, Made t k src t0 -> src = from k.
Theorem content_strays v r pol limit from rt p n k : Conf21 v r pol limit rt -> By_content from rt -> Takes rt p n -> Octet rt p k -> from k <> Some n -> Desync_plus rt.
Proof.
  intros C F T O N. pose proof C as ((s & R) & _). destruct (octet_made _ _ _ _ R O) as (src & t0 & M). refine (other_source _ _ _ _ _ _ _ _ _ _ C T O M _). now rewrite (F _ _ _ M).
Qed.
Theorem recipient_fine v r pol limit rt : Conf21 v r pol limit rt -> Own_source rt -> Grounded2 rt -> By_filing rt -> ~ Desync_plus rt.
Proof. intros C O G F. exact (given21 v r _ _ _ C (conj G (conj O F))). Qed.
(** Response 0 goes out on stream 3, its content is of request 1, and
    nothing of it is used. *)
Definition unused_ := pair_x [Some 1; Some 1] (use 45 66 1).
Lemma owner_at0 t p k i : owner p 0 t = Some (k, i) -> Spoken t p k i.
Proof. exact (owner_ok p k i t []). Qed.
Theorem content_unused v r : exists rt, Conf21 v r lims tops rt /\ By_content (fun _ => Some 1) rt /\ (exists p, Spoken rt p 0 3) /\ (exists p, Takes rt p 1) /\ ~ Desync_plus rt.
Proof.
  exists unused_. assert (Ec : conn unused_ = pair_c) by (vm_compute; reflexivity).
  assert (C : Conf21 v r lims tops unused_) by (split; [apply goes_run; vm_compute; reflexivity|rewrite Ec; apply crossing_conf]).
  split; [exact C|]. split; [|split; [|split]].
  - clear C Ec. intros k src t0 M. apply made_nth in M. replace (makes unused_) with [Some 1; Some 1] in M by (vm_compute; reflexivity). destruct k as [|[|k]]; cbn in M; [congruence|congruence|destruct k; discriminate M].
  - exists 24. assert (Q : owner 24 0 unused_ = Some (0, 3)) by (vm_compute; reflexivity). exact (owner_at0 _ _ _ _ Q).
  - exists 45. vm_compute. tauto.
  - rewrite (conf21_verdict _ _ _ _ _ C). apply fine_ok. vm_compute. reflexivity.
Qed.
