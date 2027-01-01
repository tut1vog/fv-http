(** * SK-Q7-T25 to T30: when a response of HTTP/2 is bound to its request

    [SKH2Duty.viol_exact]: with the client going by the stream and the
    server writing on it and recording it, a desync is exactly a response
    used for a request to which it was bound before the client had begun
    the request ([SKH2Duty.Early]).  That this can be recorded at all is a
    freedom of [TRMade2.RRun]: [RR_make] asks nothing of the source.  The
    execution of HTTP/1.1, [TRMade1.RRun], asks that a response be made
    only for a request that has begun.

    - [h1_begun]: every execution of HTTP/1.1 has its responses bound to
      requests that have begun; [Bound_begun]: the same rule, of HTTP/2;
      [bound_free]: [TRMade2.RRun] does not have it, on a connection that
      conforms, under every reading.  The connection is the same either
      way, so the difference is in the record and not in the protocol;
    - [grounded_begun]: [Grounded2] (the server has read something of the
      request when it binds) gives [Bound_begun];
    - [begun_no_early], [begun_safe]: with the rule of HTTP/1.1 there is no
      [Early], and the two contracts of [SKH2Duty] give [Safe2] on every
      prefix, under every reading, at both levels; [begun_servers]: of
      every server that keeps the rules;
    - [begun_exact]: with the two contracts, a desync is exactly a broken
      [Bound_begun] on a response whose content is used;
    - [rebind]: [SKH2Duty.early_] and [FSH2Use.right_] have the same
      connection, the same frames each of the same response, the same
      records of what each response is for, and the same uses.  They differ only in when
      the responses are bound: the first is a desync, the second [Safe2]
      on every prefix.  Content that exists before a request is not what
      makes the desync; the binding is;
    - [every_conn]: every connection that conforms, under every reading
      and at both levels, has a record in which every frame is of a
      response bound, just before the frame, to the request on its stream:
      it meets [Own_source], [Grounded2] and [Bound_begun], and is [Safe2]
      on every prefix.  So the duties of the server leave out no
      connection.  The record uses nothing; that the content filed is also
      used is not shown.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Free TRCommon TRFreeTwo TRFreeRun TRUnits2 TRMade2 FSH2Conf FSH2Use SKH2Duty.
From FvHttp Require TRMade1 TRMade2Ex FSServer FSH2Local FSH2Entry FSH2Resp HFH2Fields HFHpack HFXH2Ex.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation lims := (fun _ : endpoint => HFXH2Ex.lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).

(** ** The rule of HTTP/1.1 *)
Lemma snoc_split {A} (l a b : list A) (x y : A) : l ++ [x] = a ++ y :: b -> (b = [] /\ l = a /\ x = y) \/ exists b', b = b' ++ [x] /\ l = a ++ y :: b'.
Proof.
  intros E. destruct b as [|z b'] using rev_ind.
  - left. apply app_inj_tail in E as [-> ->]. auto.
  - right. exists b'. replace (a ++ y :: b' ++ [z]) with ((a ++ y :: b') ++ [z]) in E by (now rewrite <- app_assoc). apply app_inj_tail in E as [-> ->]. auto.
Qed.
Theorem h1_begun r cc sc t b : TRMade1.RRun r cc sc t b -> forall t0 j t3, t = t0 ++ TRMade1.RMake (Some j) :: t3 -> TRMade1.Begun1 j (TRMade1.conn t0).
Proof.
  induction 1 as [|t b src R IH B|t b v ks b' R IH _ _ _|t b e b' R IH _ _|t b p n R IH _ _]; intros t0 j t3 E; [destruct t0; discriminate E| | | |];
    (destruct (snoc_split _ _ _ _ _ E) as [(_ & <- & Q)|(t3' & _ & Q)]; [try discriminate Q|exact (IH _ _ _ Q)]).
  injection Q as ->. exact (B j eq_refl).
Qed.
(** The same rule, of HTTP/2: a response is bound only to a request that
    the client has begun. *)
Definition Bound_begun (t : list rev2) : Prop := forall t0 j t3, t = t0 ++ RMake (Some j) :: t3 -> Begun2 j (conn t0).
Theorem begun_no_early t : Bound_begun t -> ~ Early t.
Proof. intros B (p & n & k & t0 & _ & _ & (t3 & E & _) & N). exact (N (B _ _ _ E)). Qed.

Section Conform.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Theorem grounded_begun rt : Conf21 v r pol limit rt -> Grounded2 rt -> Bound_begun rt.
Proof.
  intros C G t0 j t3 E. pose proof (conf21_consistent _ _ _ _ _ C) as Co. destruct C as ((s & R) & _).
  assert (Ec : conn rt = conn t0 ++ conn (RMake (Some j) :: t3)) by (rewrite E, conn_app; reflexivity).
  refine (had_begun (conn t0) (conn (RMake (Some j) :: t3)) s j _ _ (G _ _ _ E)); rewrite <- Ec; [exact (rrun_i _ _ R)|exact (Co Server)].
Qed.
Theorem begun_safe rt : Conf21 v r pol limit rt -> By_filing rt -> Own_source rt -> Bound_begun rt -> forall a b, rt = a ++ b -> Safe2 a.
Proof.
  intros C F O B. apply (prefix_safe _ _ _ _ _ C). intros A. apply (begun_no_early _ B). apply (proj1 (viol_exact _ _ _ _ _ C F O)). unfold Viol2. now apply (conf21_verdict _ _ _ _ _ C).
Qed.
(** A response whose content is used, bound before its request began. *)
Definition Used_early (t : list rev2) : Prop := exists p n k t0 j t3, Takes t p n /\ Octet t p k /\ t = t0 ++ RMake (Some j) :: t3 /\ len (makes t0) = k /\ ~ Begun2 j (conn t0).
Theorem begun_exact rt : Conf21 v r pol limit rt -> By_filing rt -> Own_source rt -> (Viol2 rt <-> Used_early rt).
Proof.
  intros C F O. rewrite (viol_exact _ _ _ _ _ C F O). split.
  - intros (p & n & k & t0 & T & Ok & (t3 & E & L) & N). exists p, n, k, t0, n, t3. auto.
  - intros (p & n & k & t0 & j & t3 & T & Ok & E & L & N). destruct Ok as (i & S). pose proof (conf21_consistent _ _ _ _ _ C) as Co. pose proof C as ((s & R) & _).
    pose proof (filed_same _ _ _ _ _ _ R (Co Client) S (F _ _ T)) as <-. assert (M : Made rt k (Some j) t0) by (exists t3; auto).
    pose proof (O _ _ _ _ _ S M) as Q. injection Q as ->. exists p, n, k, t0. split; [exact T|]. split; [now exists n|]. auto.
Qed.
End Conform.

Theorem begun_servers c v r pol limit : FSServer.Two.ServersM c v r pol limit
  (fun t => forall rt s, conn rt = t -> RRun rt s -> By_filing rt -> Own_source rt -> Bound_begun rt -> forall a b, rt = a ++ b -> Safe2 a).
Proof. apply FSServer.Two.servers2_msg. intros t C _ _ rt s E R F O B. refine (begun_safe v r pol limit rt _ F O B). split; [now exists s|now rewrite E]. Qed.

(** [TRMade2.RRun] does not have the rule: the execution of
    [SKH2Duty.timing_needed] breaks it. *)
Theorem bound_free v r : exists rt, FSH2Entry.MessageConf21 HFH2Fields.base v r lims tops rt /\ By_filing rt /\ Own_source rt /\ ~ Bound_begun rt.
Proof.
  destruct (timing_needed v r) as (C & F & O & _ & _ & _ & Y & _). exists early_. split; [exact C|]. split; [exact F|]. split; [exact O|]. intros B. exact (begun_no_early _ B Y).
Qed.

(** ** The same octets, bound at another time *)
(** Which response each frame is of, in order, and what is used for what. *)
Definition says (t : list rev2) : list (nat * iev) := flat_map (fun e => match e with RSay k x => [(k, x)] | _ => [] end) t.
Definition takes (t : list rev2) : list (nat * nat) := flat_map (fun e => match e with RTake p n => [(p, n)] | _ => [] end) t.
Theorem rebind (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) : conn early_ = conn right_ /\ says early_ = says right_ /\ makes early_ = makes right_ /\ takes early_ = takes right_ /\
  Viol2 early_ /\ (forall a b, right_ = a ++ b -> Safe2 a).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  destruct (timing_needed v r) as (_ & _ & _ & _ & _ & _ & _ & X). destruct (right_safe v r) as (_ & _ & _ & _ & _ & _ & _ & _ & S). auto.
Qed.

(** ** Every connection that conforms has a record that meets the duties *)
(** Each frame of a response is a response of its own, bound to the
    request on its stream just before the frame is said. *)
Definition src_of (e : iev) : option nat := match e with ISay Server (_ :: _) x => match kind_of x with Some (i, _) => Some i | None => None end | _ => None end.
Fixpoint bindw (k : nat) (c : list iev) : list rev2 := match c with [] => []
  | e :: c => if carries2 e then RMake (src_of e) :: RSay k e :: bindw (S k) c else ROf e :: bindw k c end.
Lemma bindw_app c c' : forall k, bindw k (c ++ c') = bindw k c ++ bindw (k + carried c) c'.
Proof.
  unfold carried. induction c as [|e c IH]; intros k; [cbn; now rewrite Nat.add_0_r|]. cbn [app bindw filter]. destruct (carries2 e); cbn [app]; rewrite IH; [|reflexivity]. cbn [List.length]. now rewrite Nat.add_succ_r.
Qed.
Lemma bindw_makes c : forall k, makes (bindw k c) = map src_of (filter carries2 c).
Proof. induction c as [|e c IH]; intros k; [reflexivity|]. cbn [bindw filter]. destruct (carries2 e); [|exact (IH k)]. change (src_of e :: makes (bindw (S k) c) = src_of e :: map src_of (filter carries2 c)). now rewrite IH. Qed.
Lemma bindw_conn c : forall k, conn (bindw k c) = c.
Proof. induction c as [|e c IH]; intros k; [reflexivity|]. cbn [bindw]. destruct (carries2 e); [change (e :: conn (bindw (S k) c) = e :: c)|change (e :: conn (bindw k c) = e :: c)]; now rewrite IH. Qed.
Lemma bindw_run c s : IRun c s -> RRun (bindw 0 c) s.
Proof.
  induction 1 as [|c s e s' R IH S]; [constructor|]. rewrite bindw_app. cbn [bindw Nat.add]. destruct (carries2 e) eqn:C.
  - change [RMake (src_of e); RSay (carried c) e] with ([RMake (src_of e)] ++ [RSay (carried c) e]). rewrite app_assoc. econstructor; [|exact S|exact C|].
    + constructor; [exact IH|]. destruct S; try discriminate C. destruct who; [discriminate C|assumption].
    + rewrite makes_app, length_app, bindw_makes, length_map. unfold carried. cbn [makes flat_map makes1 app List.length]. lia.
  - econstructor; [exact IH|exact S|exact C].
Qed.
Lemma bindw_say c : forall k0 k e, In (RSay k e) (bindw k0 c) -> k0 <= k /\ nth_error (filter carries2 c) (k - k0) = Some e.
Proof.
  induction c as [|x c IH]; intros k0 k e I; [destruct I|]. cbn [bindw filter] in *. destruct (carries2 x).
  - destruct I as [I|[I|I]]; [discriminate I|injection I as <- <-; split; [lia|now rewrite Nat.sub_diag]|]. destruct (IH _ _ _ I) as [L N]. split; [lia|].
    replace (k - k0) with (S (k - S k0)) by lia. exact N.
  - destruct I as [I|I]; [discriminate I|exact (IH _ _ _ I)].
Qed.
Lemma bindw_next c : forall k t0 src t3, bindw k c = t0 ++ RMake src :: t3 -> exists k' e t4, t3 = RSay k' e :: t4 /\ src = src_of e.
Proof.
  induction c as [|x c IH]; intros k t0 src t3 E; [destruct t0; discriminate E|]. cbn [bindw] in E. destruct (carries2 x).
  - destruct t0 as [|y t0]; [injection E as <- <-; eauto|]. destruct t0 as [|z t0]; [discriminate E|]. injection E as _ _ E. exact (IH _ _ _ _ E).
  - destruct t0 as [|y t0]; [discriminate E|]. injection E as _ E. exact (IH _ _ _ _ E).
Qed.
Lemma bindw_takes c : forall k p n, ~ In (RTake p n) (bindw k c).
Proof. induction c as [|x c IH]; intros k p n I; [exact I|]. cbn [bindw] in I. destruct (carries2 x); [destruct I as [I|[I|I]]; [discriminate I|discriminate I|exact (IH _ _ _ I)]|destruct I as [I|I]; [discriminate I|exact (IH _ _ _ I)]]. Qed.
Theorem every_conn v r pol limit c : Conf v r pol limit c -> exists rt, conn rt = c /\ Conf21 v r pol limit rt /\ Own_source rt /\ Grounded2 rt /\ Bound_begun rt /\
  By_filing rt /\ Uses_stream rt /\ forall a b, rt = a ++ b -> Safe2 a.
Proof.
  intros C. pose proof C as ((s & R) & _). exists (bindw 0 c). assert (E : conn (bindw 0 c) = c) by apply bindw_conn.
  assert (Cf : Conf21 v r pol limit (bindw 0 c)) by (split; [exists s; exact (bindw_run _ _ R)|now rewrite E]).
  assert (F : By_filing (bindw 0 c)) by (intros p n T; destruct (bindw_takes _ _ _ _ T)).
  assert (O : Own_source (bindw 0 c)).
  { intros p k i src t0 (a & txt & x & b & kd & Ea & K & L) M. apply FSH2Use.made_nth in M. rewrite bindw_makes, nth_error_map in M.
    assert (I : In (RSay k (ISay Server txt x)) (bindw 0 c)) by (rewrite Ea; apply in_or_app; right; now left).
    destruct (bindw_say _ _ _ _ I) as [_ N]. rewrite Nat.sub_0_r in N. rewrite N in M. injection M as <-. destruct txt as [|y txt]; [cbn in L; lia|]. cbn. now rewrite K. }
  assert (G : Grounded2 (bindw 0 c)).
  { intros t0 j t3 Et. destruct (bindw_next _ _ _ _ _ Et) as (k' & e & t4 & -> & Q).
    destruct e as [w txt x| | | | | | |]; try discriminate Q. destruct w; try discriminate Q. destruct txt as [|y txt]; [discriminate Q|].
    cbn in Q. destruct (kind_of x) as [[i kd]|] eqn:K; [|discriminate Q]. injection Q as <-.
    assert (Et' : bindw 0 c = (t0 ++ [RMake (Some j)]) ++ RSay k' (ISay Server (y :: txt) x) :: t4) by (rewrite Et, <- app_assoc; reflexivity).
    pose proof (said_heard _ _ _ _ _ _ _ _ _ _ _ _ Cf Et' ltac:(discriminate) K) as H. rewrite conn_app in H. cbn [conn flat_map wire1 app] in H. now rewrite app_nil_r in H. }
  split; [exact E|]. split; [exact Cf|]. split; [exact O|]. split; [exact G|]. split; [exact (grounded_begun _ _ _ _ _ Cf G)|]. split; [exact F|].
  split; [exact (proj1 (filing_is _ _ _ _ _ Cf) F)|]. exact (duty_safe _ _ _ _ _ Cf F O (or_introl G)).
Qed.
