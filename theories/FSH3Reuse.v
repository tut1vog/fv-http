(** * FS-III-B, FS58: the source that is registered, one response at a time

    As [FSH2Reuse] for HTTP/2.  SD 2.1 judges a use against the request
    that is registered as the source of a response.  What holds of every
    run that conforms, and under no condition on [HFXH3End.CDone]:

    - [use_exact]: an octet of response [k] is rightly used for [n] if and
      only if [n] is the source of [k], and had been begun when [k] was
      made;
    - [other_source]: if an octet of [k] is used for [n] and the source of
      [k] is not [n], there is a desync, whatever else the run has;
    - [retag k src]: the same run with [src] for the source of [k] alone.
      [retag_same]: the connection, the uses, which response an octet is
      of, and every other response stay;
    - [retag_exact]: from a run without desync it makes one with a desync
      if and only if some octet of [k] is used for a request that is not
      [src].

    Conventions for what a source says, which are for the implementation
    to choose:
    - [By_content from]: the request that the content came for first.
      [content_strays]: a use for another one is a desync, in every run;
      [content_unused]: without the use it need not be;
    - [HXMade3.Own_stream]: the request on the stream.  [recipient_fine].

    None of this says that a reuse is allowed (RFC 9111 §4): there is no
    cache in the model. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFXH3Free HFXH3Units HFXH3End HFXBackH3 HXMade3 HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync TRDesyncThree TRJust TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Use FSH3Done FSH3Resp.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Of one response *)
Theorem use_exact m k src m0 n : Made m k src m0 -> (Right m k n <-> src = Some n /\ Begun n (under m0)).
Proof.
  intros M. split.
  - intros (m1 & M1 & B). destruct (made_one _ _ _ _ _ _ M M1) as [-> ->]. auto.
  - intros [-> B]. now exists m0.
Qed.
Theorem other_source t s i p n k src m0 : WRun t s -> Takes t i p n -> Octet (inner t) i p k -> Made (inner t) k src m0 -> src <> Some n -> Desync_plus t.
Proof. intros W T O M N. apply (desync_is _ _ W). right. right. right. exists i, p, n, k. split; [exact T|]. split; [exact O|]. rewrite (use_exact _ _ _ _ n M). now intros [E _]. Qed.

(** ** One source changed *)
Section Recode.
Variable g : nat -> option nat -> option nat.
Definition recode1 (m : nat) (e : mev) : mev := match e with MMake src => MMake (g m src) | _ => e end.
Fixpoint recode (m : nat) (l : list mev) : list mev := match l with [] => [] | e :: r => recode1 m e :: recode (m + len (makes [e])) r end.
Fixpoint recodew (m : nat) (t : list wev) : list wev := match t with [] => [] | WOf e :: r => WOf (recode1 m e) :: recodew (m + len (makes [e])) r | x :: r => x :: recodew m r end.
Lemma recode_app a b : forall m, recode m (a ++ b) = recode m a ++ recode (m + len (makes a)) b.
Proof. induction a as [|e a IH]; intros m; [cbn; now rewrite Nat.add_0_r|]. change (makes (e :: a)) with (makes ([e] ++ a)). rewrite makes_app, length_app, Nat.add_assoc. cbn [app recode]. now rewrite IH. Qed.
Lemma recode_under l : forall m, under (recode m l) = under l.
Proof. induction l as [|e l IH]; intros m; [reflexivity|]. cbn [recode]. unfold under in *. cbn [flat_map]. rewrite IH. now destruct e. Qed.
Lemma recode_makes l : forall m, len (makes (recode m l)) = len (makes l).
Proof. induction l as [|e l IH]; intros m; [reflexivity|]. cbn [recode]. unfold makes in *. cbn [flat_map]. rewrite !length_app, IH. now destruct e. Qed.
Lemma recode_inner t : forall m, inner (recodew m t) = recode m (inner t).
Proof. induction t as [|[e|i p n] t IH]; intros m; [reflexivity| |exact (IH m)]. cbn [recodew]. change (inner (WOf ?x :: ?l)) with (x :: inner l). cbn [recode]. now rewrite IH. Qed.
Lemma recodew_app a b : forall m, recodew m (a ++ b) = recodew m a ++ recodew (m + len (makes (inner a))) b.
Proof.
  induction a as [|[e|i p n] a IH]; intros m; [cbn; now rewrite Nat.add_0_r| |cbn [app recodew]; now rewrite IH]. change (inner (WOf e :: a)) with ([e] ++ inner a). rewrite makes_app, length_app, Nat.add_assoc. cbn [app recodew]. now rewrite IH.
Qed.
Hypothesis Ng : forall m src, Named src -> Named (g m src).
Lemma recode_run l s : MRun l s -> MRun (recode 0 l) s.
Proof.
  induction 1 as [|l s src M IH L N|l s n e s' M IH S C L|l s e s' M IH S C]; [constructor|..]; rewrite recode_app; cbn [recode recode1].
  - constructor; auto.
  - econstructor; [exact IH|exact S|exact C|now rewrite recode_makes].
  - econstructor; [exact IH|exact S|exact C].
Qed.
Lemma recodew_run t s : WRun t s -> WRun (recodew 0 t) s.
Proof.
  induction 1 as [|t s e s' W IH M|t s i p n W IH Lv R R' H B]; [constructor|..]; rewrite recodew_app; cbn [recodew].
  - eapply W_of; [exact IH|]. rewrite recode_inner. apply recode_run in M. rewrite recode_app in M. exact M.
  - apply W_take; auto; unfold conn; rewrite recode_inner, recode_under; assumption.
Qed.
Lemma recode_split l : forall m a x b, recode m l = a ++ x :: b -> exists a' x' b', l = a' ++ x' :: b' /\ a = recode m a' /\ x = recode1 (m + len (makes a')) x' /\ b = recode (m + len (makes a') + len (makes [x'])) b'.
Proof.
  induction l as [|e l IH]; intros m a x b E; [destruct a; discriminate E|]. cbn [recode] in E. destruct a as [|y a]; injection E as E1 E2.
  - exists [], e, l. replace (m + len (makes [])) with m by (cbn; lia). auto.
  - destruct (IH _ _ _ _ E2) as (a' & x' & b' & -> & -> & -> & ->). exists (e :: a'), x', b'. assert (L : m + len (makes (e :: a')) = m + len (makes [e]) + len (makes a')) by (change (makes (e :: a')) with (makes ([e] ++ a')); rewrite makes_app, length_app; lia).
    rewrite L. split; [reflexivity|]. split; [cbn [app recode]; now rewrite <- E1|]. split; reflexivity.
Qed.
Lemma recode_takes t i p n : forall m, Takes (recodew m t) i p n <-> Takes t i p n.
Proof. unfold Takes. induction t as [|[e|i' p' n'] t IH]; intros m; [reflexivity|..]; cbn [recodew In]; rewrite IH; [|reflexivity]. split; (intros [E|I]; [discriminate E|now right]). Qed.
Lemma recode_octet l i p k : Octet (recode 0 l) i p k <-> Octet l i p k.
Proof.
  split; intros (a & txt & u & fs & b & E & L).
  - apply recode_split in E as (a' & y & b' & -> & -> & E & _). destruct y; try discriminate E. cbn in E. injection E as -> <-. rewrite recode_under in L. now exists a', txt, u, fs, b'.
  - exists (recode 0 a), txt, u, fs, (recode (len (makes a)) b). rewrite E, recode_app, recode_under. cbn [recode recode1 makes flat_map List.length app]. rewrite !Nat.add_0_r. auto.
Qed.
Lemma recode_made l k src m0 : Made l k src m0 -> Made (recode 0 l) k (g k src) (recode 0 m0).
Proof. intros (b & -> & <-). exists (recode (len (makes m0) + 1) b). rewrite recode_app, recode_makes. auto. Qed.
Lemma recode_back l k src m0 : Made (recode 0 l) k src m0 -> exists src' m0', Made l k src' m0' /\ src = g k src' /\ m0 = recode 0 m0'.
Proof.
  intros (b & E & L). apply recode_split in E as (a' & y & b' & -> & -> & E & _). rewrite recode_makes in L. destruct y as [s| |]; try discriminate E. cbn in E. injection E as ->. rewrite L. exists s, a'. split; [now exists b'|auto].
Qed.
End Recode.
Definition tag (k : nat) (src : option nat) : nat -> option nat -> option nat := fun m s => if m =? k then src else s.
Definition retag (k : nat) (src : option nat) (t : list wev) : list wev := recodew (tag k src) 0 t.
Lemma tag_here k src s : tag k src k s = src. Proof. unfold tag. now rewrite Nat.eqb_refl. Qed.
Lemma tag_there k src k' s : k' <> k -> tag k src k' s = s. Proof. intros N. unfold tag. now rewrite (proj2 (Nat.eqb_neq _ _) N). Qed.
Theorem retag_same k src t : conn (retag k src t) = conn t /\ (forall i p n, Takes (retag k src t) i p n <-> Takes t i p n) /\ (forall i p k', Octet (inner (retag k src t)) i p k' <-> Octet (inner t) i p k') /\
  (forall k' src', k' <> k -> ((exists m0, Made (inner (retag k src t)) k' src' m0) <-> exists m0, Made (inner t) k' src' m0)) /\ (forall k' n, k' <> k -> (Right (inner (retag k src t)) k' n <-> Right (inner t) k' n)) /\
  (forall src' m0, Made (inner t) k src' m0 -> exists m1, Made (inner (retag k src t)) k src m1 /\ under m1 = under m0).
Proof.
  unfold retag. rewrite recode_inner.
  assert (F : forall k' src' m0, k' <> k -> Made (inner t) k' src' m0 -> exists m1, Made (recode (tag k src) 0 (inner t)) k' src' m1 /\ under m1 = under m0).
  { intros k' src' m0 N M. apply (recode_made (tag k src)) in M. rewrite tag_there in M by exact N. eexists. split; [exact M|apply recode_under]. }
  assert (B : forall k' src' m0, k' <> k -> Made (recode (tag k src) 0 (inner t)) k' src' m0 -> exists m1, Made (inner t) k' src' m1 /\ under m0 = under m1).
  { intros k' src' m0 N M. apply recode_back in M as (s & m1 & M & E & ->). rewrite tag_there in E by exact N. subst s. exists m1. split; [exact M|apply recode_under]. }
  split; [unfold conn; rewrite recode_inner; apply recode_under|]. split; [intros; apply recode_takes|]. split; [intros; apply recode_octet|]. split; [|split].
  - intros k' src' N. split; intros (m0 & M); [destruct (B _ _ _ N M) as (m1 & M' & _)|destruct (F _ _ _ N M) as (m1 & M' & _)]; now exists m1.
  - intros k' n N. split; intros (m0 & M & Bg); [destruct (B _ _ _ N M) as (m1 & M' & E)|destruct (F _ _ _ N M) as (m1 & M' & E)]; exists m1; (split; [exact M'|]); [now rewrite <- E|now rewrite E].
  - intros src' m0 M. apply (recode_made (tag k src)) in M. rewrite tag_here in M. eexists. split; [exact M|apply recode_under].
Qed.
Lemma tag_named k src : Named src -> forall m s, Named s -> Named (tag k src m s).
Proof. intros N m s H. unfold tag. now destruct (m =? k). Qed.
Theorem retag_conf {ord : bool} v r cfg k src t : Named src -> Conf21_ ord v r cfg t -> Conf21_ ord v r cfg (retag k src t).
Proof. intros N ((s & W) & C). split; [exists s; exact (recodew_run _ (tag_named _ _ N) _ _ W)|]. now rewrite (proj1 (retag_same k src t)). Qed.
Lemma right_dec l s i p k n : MRun l s -> Octet l i p k -> Right l k n \/ ~ Right l k n.
Proof.
  intros M O. destruct (octet_made _ _ _ _ _ M O) as (src & m0 & K). rewrite (use_exact _ _ _ _ n K). destruct (begun_dec n (under m0)) as [B|B]; [|right; tauto]. destruct src as [j|]; [|right; intros [E _]; discriminate E].
  destruct (Nat.eq_dec j n) as [->|N]; [now left|right]. intros [E _]. apply N. now injection E.
Qed.
Theorem retag_exact t s k src : WRun t s -> Named src -> ~ Desync_plus t -> (Desync_plus (retag k src t) <-> exists i p n, Takes t i p n /\ Octet (inner t) i p k /\ src <> Some n).
Proof.
  intros W Ns N. pose proof (recodew_run _ (tag_named k _ Ns) _ _ W) as W'. fold (retag k src t) in W'. destruct (retag_same k src t) as (Ec & T & S & _ & Ro & Mk). rewrite (desync_is _ _ W) in N. split.
  - rewrite (desync_is _ _ W'), Ec. intros D. assert (A : Astray (retag k src t)) by tauto. destruct A as (i & p & n & k' & U & Q & X). apply T in U. apply S in Q.
    assert (Rt : Right (inner t) k' n) by (destruct (right_dec _ _ _ _ _ n (wrun_m _ _ W) Q) as [Y|Y]; [exact Y|destruct N; right; right; right; now exists i, p, n, k']).
    destruct (Nat.eq_dec k' k) as [->|Nk]; [|destruct X; now apply Ro]. exists i, p, n. split; [exact U|]. split; [exact Q|]. intros ->. apply X. destruct Rt as (m0 & M & B). destruct (Mk _ _ M) as (m1 & M' & E). exists m1. split; [exact M'|now rewrite E].
  - intros (i & p & n & U & Q & X). destruct (octet_made _ _ _ _ _ (wrun_m _ _ W) Q) as (src' & m0 & M). destruct (Mk _ _ M) as (m1 & M' & _). refine (other_source _ _ i p n k src m1 W' _ _ M' X); [now apply T|now apply S].
Qed.

(** ** Conventions *)
Definition By_content (from : nat -> option nat) (l : list mev) : Prop := forall k src m0, Made l k src m0 -> src = from k.
Theorem content_strays from t s i p n k : WRun t s -> By_content from (inner t) -> Takes t i p n -> Octet (inner t) i p k -> from k <> Some n -> Desync_plus t.
Proof.
  intros W F T O N. destruct (octet_made _ _ _ _ _ (wrun_m _ _ W) O) as (src & m0 & M). refine (other_source _ _ _ _ _ _ _ _ W T O M _). now rewrite (F _ _ _ M).
Qed.
Theorem recipient_fine {ord : bool} v r cfg t : Conf21_ ord v r cfg t -> Unmet (conn t) -> Timely (inner t) -> Own_stream (inner t) -> By_stream t -> ~ Desync_plus t.
Proof. intros C U G O B D. apply (unmet21 _ _ _ _ C U) in D. destruct C as ((s & W) & _). exact (timely_fine _ _ W G O B D). Qed.
(** Response 0 goes out on stream 0, its content is of request 4, and
    nothing of it is used. *)
Definition unused_ := pair_ [Some 4; Some 4] (use 4 10 4).
Theorem content_unused v r : exists t, Conf21 v r plain t /\ By_content (fun _ => Some 4) (inner t) /\ (exists p, Octet (inner t) 0 p 0) /\ (exists p, Takes t 4 p 4) /\ ~ Desync_plus t.
Proof.
  exists unused_. assert (E : conn unused_ = full_) by (vm_compute; reflexivity). assert (C : Conf21 v r plain unused_) by (split; [apply goes_run; vm_compute; reflexivity|rewrite E; apply there_is]).
  split; [exact C|]. split; [|split; [|split]].
  - intros k src m0 (m3 & Em & L). pose proof (f_equal makes Em) as Q. rewrite makes_app in Q. assert (N : nth_error (makes (inner unused_)) k = Some src) by (rewrite Q, <- L, nth_error_app2, Nat.sub_diag by lia; reflexivity).
    clear - N. replace (makes (inner unused_)) with [Some 4; Some 4] in N by (vm_compute; reflexivity). destruct k as [|[|k]]; cbn in N; [congruence|congruence|destruct k; discriminate N].
  - exists 0. apply (owner_ok 0 0 0 (inner unused_) []). vm_compute. reflexivity.
  - exists 0. unfold Takes. vm_compute. tauto.
  - intros D. apply (conf21_verdict _ _ _ _ C) in D; [|rewrite E; exact (proj1 full_whole)]. revert D. apply fine_ok. vm_compute. reflexivity.
Qed.
