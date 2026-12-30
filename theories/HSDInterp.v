(** * HSD-III-A: the idle 408 under several readings of the RFC

    HF's executions and the frozen SD 2.0 are not changed.  A reading of
    the RFC is a pair of choices, one for the server and one for the
    client, and it only says which executions are admitted.

    - [StepOk], [TraceRfc], [TraceBoth], [Base] (A04): the domains of
      [HSHccFix.ExecRfc] and [HSBoth.DomBoth], on one list of events: the
      obligation of each server step is checked at that step of the
      list, so that conformance and desync are of the same events.
    - [trace_exec], [exec_trace], [trace_both], [both_trace] (A05): each
      such list gives a path of the old domain with the same end, and
      each path of the old domain is the run of such a list.
    - [ServerIdled] (A02): the server does not make a response for an
      entry it logged as [HFSeq.Idled], that is, for a wait on which it
      had read nothing but blank lines.  The point of judgement is the
      making of the response ([XsAnswer]), not the decision to time out
      ([XsTake] of [Idled]) nor the writing ([XsWrite]): a run that
      decides and writes nothing is still admitted ([decided_strict]).
      It goes by the log, which does not tell blank input from none.
    - [ZeroWait], [ZRule], [AdmitZ] (A02, HSD-F07): the same with no octet
      unread at all, read off the run and not off the log; a 408 for such
      a wait may be made always, at the first entry only, or never.
      [first_zero]: at the first entry it is exact.  [stray_zadmit]: the
      old execution is refused only by the last of the three.
    - [ClientStrict] (A03): a client with exactly one outstanding request
      does not read a 408 as its final response.  It is a rule on the
      client's own state and its own events ([cview]); [client_local]:
      two runs that look the same to the client are admitted alike.  It
      also refuses a 408 that was made for the request; it is a policy
      to compare with, not a reading of the RFC.
    - [Admit], [Safe], [Counter] (A06) and how they go between domains
      ([admit_lax], [admit_mono], [admit_level], [safe_down],
      [counter_up]).
    - [stray_admit] (A07): [TRNeed.stray_] is admitted exactly where both
      choices are lax, at either level; the server's rule refuses it at
      its fourth event ([stray_server_at]), the client's at its seventh
      ([stray_client_at]).
    - [unread_admit], [unread_no_desync1], [unread_server], [decided_strict]
      (A08): without the client's read the run is admitted under the strict
      client and is no frozen desync; under the strict server that run is
      refused, but its first three events, the decision, are admitted.
    - [normal_admit] (A08): a plain GET and its 200 is admitted with both
      choices strict at the SHOULD level, so every cell is inhabited
      ([all_inhabited]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx QARead QABound TRBook TRSafe TRCommon TRHop TRDesync TRPledge TRNeed HSDOne HSDIdle.
From FvHttp Require HSClose HSHccFix HSBoth.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** A04: the domains on one list of events *)
Definition StepOk (Q : scfg -> sconn -> sconn -> Prop) (d : scfg) (t : list xev) : Prop :=
  forall n e, nth_error t n = Some e -> Q d (snd (replay (firstn n t))) (snd (replay (firstn n t ++ [e]))).
Definition TraceRfc (c : ccfg) (d : scfg) (t : list xev) : Prop :=
  LimitsOk (k_lim d) /\ XRun c d t (replay t) /\ StepOk RefusalStep d t.
Definition TraceBoth (c : ccfg) (d : scfg) (t : list xev) : Prop :=
  TraceRfc c d t /\ obeys (c_lv c) Should /\ obeys (k_lv d) Should.
Inductive lvl := LMust | LShould.
Definition Base (L : lvl) c d t : Prop := match L with LMust => TraceRfc c d t | LShould => TraceBoth c d t end.

Lemma firstn_snoc_lt {A} (t : list A) e n : n <= len t -> firstn n (t ++ [e]) = firstn n t.
Proof. intros L. rewrite firstn_app. replace (n - len t) with 0 by lia. cbn. apply app_nil_r. Qed.
Lemma firstn_snoc_len {A} (t : list A) e : firstn (len t) (t ++ [e]) = t.
Proof. rewrite firstn_snoc_lt by lia. apply firstn_all. Qed.
Lemma stepok_snoc Q d t e : StepOk Q d t -> Q d (snd (replay t)) (snd (replay (t ++ [e]))) -> StepOk Q d (t ++ [e]).
Proof.
  intros S L n x N. destruct (Nat.lt_ge_cases n (len t)) as [Lt|Ge].
  - rewrite nth_error_app1 in N by exact Lt. rewrite firstn_snoc_lt by lia. exact (S _ _ N).
  - rewrite nth_error_app2 in N by exact Ge. destruct (n - len t) as [|k] eqn:K; [|destruct k; discriminate N].
    injection N as <-. assert (n = len t) as -> by lia. rewrite firstn_snoc_len. exact L.
Qed.
Lemma stepok_less Q d t e : StepOk Q d (t ++ [e]) -> StepOk Q d t /\ Q d (snd (replay t)) (snd (replay (t ++ [e]))).
Proof.
  intros S. split.
  - intros n x N. pose proof (S n x ltac:(rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact N)) as H.
    rewrite firstn_snoc_lt in H by (apply Nat.lt_le_incl, nth_error_Some; congruence). exact H.
  - pose proof (S (len t) e ltac:(rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity)) as H. rewrite firstn_snoc_len in H. exact H.
Qed.
Lemma stepok_nil Q d : StepOk Q d [].
Proof. intros [|n] e N; discriminate N. Qed.

(** ** A05: the old domains, and back *)
Lemma trace_path Q c d t b : XRun c d t b -> StepOk Q d t -> exists ss, HSClose.JPathG HSClose.AnyStep Q c d b ss.
Proof.
  intros X. induction X as [|t b e b' X IH S1]; intros So.
  - exists [sfresh]. apply HSClose.JG_here.
  - destruct (stepok_less _ _ _ _ So) as (So0 & Q1). destruct (IH So0) as (ss & G).
    rewrite <- (xrun_state _ _ _ _ X) in Q1. rewrite <- (xrun_state _ _ _ _ (XR_step _ _ _ _ _ _ X S1)) in Q1.
    destruct (xstep_parts _ _ _ _ _ S1) as (J & _ & _). destruct J as [k k' s H Bg Fn|k s s' H Bg Fn].
    + exists ss. exact (HSClose.JG_client _ _ c d k k' s ss G H Bg Fn I).
    + exists (s' :: ss). exact (HSClose.JG_server _ _ c d k s s' ss G H Bg Fn Q1).
Qed.
Theorem trace_exec c d t : TraceRfc c d t -> exists ss, HSHccFix.ExecRfc c d (replay t) ss.
Proof. intros (Lo & X & So). destruct (trace_path _ _ _ _ _ X So) as (ss & G). exists ss. split; [exact Lo|exact G]. Qed.
Theorem trace_both c d t : TraceBoth c d t -> exists ss, HSBoth.DomBoth c d (replay t) ss.
Proof. intros (T & Oc & Od). destruct (trace_exec _ _ _ T) as (ss & E). exists ss. split; [exact E|split; assumption]. Qed.

Lemma refusal_same d s : RefusalStep d s s.
Proof. intros a E. exfalso. apply (f_equal (@List.length _)) in E. rewrite length_app in E. cbn in E. lia. Qed.
Lemma path_trace Q c d b ss : (forall s, Q d s s) -> HSClose.JPathG HSClose.AnyStep Q c d b ss -> exists t, XRun c d t b /\ StepOk Q d t.
Proof.
  intros Qs G. induction G as [|k k' s ss0 G IH H Bg Fn _|k s s' ss0 G IH H Bg Fn Hq].
  - exists []. split; [apply XR_here|apply stepok_nil].
  - destruct IH as (t & X & So). destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ X) (J_client c d k k' s H Bg Fn)) as (e & S1).
    exists (t ++ [e]). split; [exact (XR_step _ _ _ _ _ _ X S1)|]. apply stepok_snoc; [exact So|].
    rewrite <- (xrun_state _ _ _ _ X), <- (xrun_state _ _ _ _ (XR_step _ _ _ _ _ _ X S1)). apply Qs.
  - destruct IH as (t & X & So). destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ X) (J_server c d k s s' H Bg Fn)) as (e & S1).
    exists (t ++ [e]). split; [exact (XR_step _ _ _ _ _ _ X S1)|]. apply stepok_snoc; [exact So|].
    rewrite <- (xrun_state _ _ _ _ X), <- (xrun_state _ _ _ _ (XR_step _ _ _ _ _ _ X S1)). exact Hq.
Qed.
Theorem exec_trace c d b ss : HSHccFix.ExecRfc c d b ss -> exists t, TraceRfc c d t /\ replay t = b.
Proof.
  intros (Lo & G). destruct (path_trace _ _ _ _ _ (refusal_same d) G) as (t & X & So). exists t.
  rewrite <- (xrun_state _ _ _ _ X). split; [split; [exact Lo|split; [rewrite (xrun_state _ _ _ _ X) in X; exact X|exact So]]|reflexivity].
Qed.
Theorem both_trace c d b ss : HSBoth.DomBoth c d b ss -> exists t, TraceBoth c d t /\ replay t = b.
Proof. intros (E & Oc & Od). destruct (exec_trace _ _ _ _ E) as (t & T & Eb). exists t. split; [split; [exact T|split; assumption]|exact Eb]. Qed.

(** A run without refusals has every step right. *)
Lemma xstep_log c d b e b' : XStep c d b e b' -> s_log (snd b') = s_log (snd b) \/ exists a, s_log (snd b') = s_log (snd b) ++ [a].
Proof.
  intros S. destruct (xstep_parts _ _ _ _ _ S) as (J & _ & _). destruct J as [k k' s _ _ _|k s s' H _ _]; [left; reflexivity|exact (sstep_log _ _ _ H)].
Qed.
Lemma xrun_refusal c d t b : XRun c d t b -> (forall i st f, nth_error (s_log (snd b)) i <> Some (Refused st f)) -> StepOk RefusalStep d t.
Proof.
  intros X. induction X as [|t b e b' X IH S1]; intros Nr; [apply stepok_nil|].
  assert (Nr0 : forall i st f, nth_error (s_log (snd b)) i <> Some (Refused st f)).
  { intros i st f N. apply (Nr i st f). destruct (xstep_log _ _ _ _ _ S1) as [E|(a & E)]; rewrite E; [exact N|].
    rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact N. }
  apply stepok_snoc; [exact (IH Nr0)|]. rewrite <- (xrun_state _ _ _ _ X), <- (xrun_state _ _ _ _ (XR_step _ _ _ _ _ _ X S1)).
  intros a E. destruct a as [|st f|]; try exact I. exfalso. apply (Nr (len (s_log (snd b))) st f).
  rewrite E, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

(** ** A02: the server's choice *)
Definition Answers_idle (t1 : list xev) (e : xev) : Prop :=
  exists j gs w m, e = XsAnswer j gs w /\ nth_error (s_log (snd (replay t1))) j = Some (Idled m).
Definition ServerIdled (t : list xev) : Prop := forall n e, nth_error t n = Some e -> ~ Answers_idle (firstn n t) e.

(** ** A03: the client's choice, on what the client has *)
Fixpoint cview_from (b : cconn * sconn) (t : list xev) : list (cconn * xev) :=
  match t with [] => [] | e :: t' => (if server_ev e then [] else [(fst b, e)]) ++ cview_from (xapply e b) t' end.
Definition cview (t : list xev) : list (cconn * xev) := cview_from jfresh t.
(** The client's outstanding requests are those it waits on. *)
Definition UseFinal408 (k : cconn) (e : xev) : Prop :=
  exists i r a z m, e = XcRead i r a z true m /\ rsp_status r = 408 /\ len (c_wait k) = 1.
Definition ClientStrict (t : list xev) : Prop := Forall (fun p => ~ UseFinal408 (fst p) (snd p)) (cview t).
Theorem client_local t t' : cview t = cview t' -> (ClientStrict t <-> ClientStrict t').
Proof. intros E. unfold ClientStrict. rewrite E. reflexivity. Qed.
Lemma cview_client t p : In p (cview t) -> server_ev (snd p) = false.
Proof.
  unfold cview. generalize jfresh. induction t as [|e t IH]; intros b I; [destruct I|]. cbn [cview_from] in I. apply in_app_or in I as [I|I]; [|exact (IH _ I)].
  destruct (server_ev e) eqn:E; [destruct I|]. destruct I as [<-|[]]. exact E.
Qed.

(** ** A06: the readings, and how the domains go *)
Inductive choice := Lax | Strict.
Definition SRule (x : choice) (t : list xev) : Prop := match x with Lax => True | Strict => ServerIdled t end.
Definition CRule (x : choice) (t : list xev) : Prop := match x with Lax => True | Strict => ClientStrict t end.
Definition Admit (L : lvl) (sx cx : choice) (c : ccfg) (d : scfg) (t : list xev) : Prop := Base L c d t /\ SRule sx t /\ CRule cx t.
Definition D (c : ccfg) (d : scfg) (t : list xev) : Prop := Desync1 c d t.
Definition Safe (L : lvl) (sx cx : choice) : Prop := forall c d t, Admit L sx cx c d t -> ~ D c d t.
Definition Counter (L : lvl) (sx cx : choice) : Prop := exists c d t, Admit L sx cx c d t /\ D c d t.
Definition le_c (x y : choice) : Prop := x = y \/ y = Lax.
Definition le_l (L L' : lvl) : Prop := L = L' \/ L' = LMust.

Theorem admit_lax L c d t : Admit L Lax Lax c d t <-> Base L c d t.
Proof. split; [intros (B & _ & _); exact B|intros B; split; [exact B|split; exact I]]. Qed.
Theorem admit_mono L L' sx sx' cx cx' c d t : le_l L L' -> le_c sx sx' -> le_c cx cx' -> Admit L sx cx c d t -> Admit L' sx' cx' c d t.
Proof.
  intros Hl Hs Hc (B & S & C). split; [|split].
  - destruct Hl as [ <- | -> ]; [exact B|destruct L; [exact B|exact (proj1 B)]].
  - destruct Hs as [ <- | -> ]; [exact S|exact I].
  - destruct Hc as [ <- | -> ]; [exact C|exact I].
Qed.
Corollary admit_level sx cx c d t : Admit LShould sx cx c d t -> Admit LMust sx cx c d t.
Proof. apply admit_mono; [right|left|left]; reflexivity. Qed.
Theorem safe_down L L' sx sx' cx cx' : le_l L L' -> le_c sx sx' -> le_c cx cx' -> Safe L' sx' cx' -> Safe L sx cx.
Proof. intros Hl Hs Hc S c d t A. exact (S c d t (admit_mono _ _ _ _ _ _ _ _ _ Hl Hs Hc A)). Qed.
Theorem counter_up L L' sx sx' cx cx' : le_l L L' -> le_c sx sx' -> le_c cx cx' -> Counter L sx cx -> Counter L' sx' cx'.
Proof. intros Hl Hs Hc (c & d & t & A & Dd). exists c, d, t. split; [exact (admit_mono _ _ _ _ _ _ _ _ _ Hl Hs Hc A)|exact Dd]. Qed.
(** A cell can not be both. *)
Theorem safe_counter L sx cx : Safe L sx cx -> ~ Counter L sx cx.
Proof. intros S (c & d & t & A & Dd). exact (S c d t A Dd). Qed.

(** ** A07: the old execution *)
Lemma stray_trace L : Base L cl2 origin_idle stray_.
Proof.
  assert (T : TraceRfc cl2 origin_idle stray_).
  { split; [exact no_limits_ok|split; [exact stray_xrun|exact (xrun_refusal _ _ _ _ stray_xrun stray_no_refusal)]]. }
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.
Theorem stray_server_at : Answers_idle (firstn 3 stray_) (XsAnswer 0 [TRNeed.late_g] true) /\ nth_error stray_ 3 = Some (XsAnswer 0 [TRNeed.late_g] true).
Proof. split; [exists 0, [TRNeed.late_g], true, (B "GET"); split; [reflexivity|vm_compute; reflexivity]|reflexivity]. Qed.
Lemma stray_not_server : ~ ServerIdled stray_.
Proof. intros S. destruct stray_server_at as (A & N). exact (S _ _ N A). Qed.
Definition stray_read : xev := XcRead 0 TRNeed.late_r 0 (len TRNeed.late_t) true MClosed.
Theorem stray_client_at : In (fst (replay (firstn 6 stray_)), stray_read) (cview stray_) /\ UseFinal408 (fst (replay (firstn 6 stray_))) stray_read /\ nth_error stray_ 6 = Some stray_read.
Proof.
  split; [vm_compute; tauto|]. split; [|reflexivity]. exists 0, TRNeed.late_r, 0, (len TRNeed.late_t), MClosed. split; [reflexivity|]. split; vm_compute; reflexivity.
Qed.
Lemma stray_not_client : ~ ClientStrict stray_.
Proof. intros C. destruct stray_client_at as (I & U & _). unfold ClientStrict in C. rewrite Forall_forall in C. exact (C _ I U). Qed.
Theorem stray_admit L sx cx : Admit L sx cx cl2 origin_idle stray_ <-> sx = Lax /\ cx = Lax.
Proof.
  split.
  - intros (_ & S & C). split; [destruct sx; [reflexivity|destruct (stray_not_server S)]|destruct cx; [reflexivity|destruct (stray_not_client C)]].
  - intros (-> & ->). apply admit_lax. apply stray_trace.
Qed.
Corollary stray_counter L : Counter L Lax Lax.
Proof. exists cl2, origin_idle, stray_. split; [apply (proj2 (stray_admit _ _ _)); auto|exact stray_desync1]. Qed.

(** ** A08: without the read, and the decision alone *)
Definition unread_ : list xev := firstn 6 stray_.
Definition decided_ : list xev := firstn 3 stray_.
Lemma prefix_xrun n : exists b, XRun cl2 origin_idle (firstn n stray_) b.
Proof. pose proof stray_xrun as X0. rewrite <- (firstn_skipn n stray_) in X0. destruct (xrun_split _ _ _ _ _ X0) as (b0 & X & _). exists b0. exact X. Qed.
Lemma prefix_trace n L : Base L cl2 origin_idle (firstn n stray_).
Proof.
  destruct (prefix_xrun n) as (b & X). pose proof X as X'. rewrite (xrun_state _ _ _ _ X) in X'.
  assert (Nr : forall i st f, nth_error (s_log (snd b)) i <> Some (Refused st f)).
  { rewrite (xrun_state _ _ _ _ X). intros i st f. do 8 (destruct n as [|n]; [vm_compute; destruct i as [|[|i]]; discriminate|]). vm_compute. destruct i as [|[|i]]; discriminate. }
  assert (T : TraceRfc cl2 origin_idle (firstn n stray_)) by (split; [exact no_limits_ok|split; [exact X'|exact (xrun_refusal _ _ _ _ X Nr)]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.
Lemma unread_client : ClientStrict unread_.
Proof.
  unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z & m & E & _ & _); discriminate E.
Qed.
Theorem unread_admit L : Admit L Lax Strict cl2 origin_idle unread_.
Proof. split; [exact (prefix_trace 6 L)|split; [exact I|exact unread_client]]. Qed.
Lemma unread_unbound t1 t2 : unread_ = t1 ++ t2 -> bk_at (book_of t1) = false.
Proof.
  intros E. assert (L : len t1 <= 6) by (apply (f_equal (@List.length _)) in E; rewrite length_app in E; change (len unread_) with 6 in E; lia).
  assert (F : t1 = firstn (len t1) unread_) by (rewrite E, firstn_app, Nat.sub_diag, firstn_all; cbn; symmetry; apply app_nil_r).
  rewrite F. clear E F. destruct (len t1) as [|[|[|[|[|[|[|n]]]]]]]; try lia; vm_compute; reflexivity.
Qed.
Theorem unread_no_desync1 : ~ D cl2 origin_idle unread_.
Proof.
  unfold D. rewrite desync1_is. intros Dd. apply (proj2 (proj2 unread_fine)). refine (desync_more _ _ _ Dd). intros d0 [H|(a & n & (t1 & t2 & E & P) & _)]; [exact H|].
  exfalso. destruct (pl_in _ _ _ _ _ _ P) as [At _]. rewrite (unread_unbound _ _ E) in At. discriminate At.
Qed.
Theorem unread_server : ~ ServerIdled unread_.
Proof. intros S. destruct stray_server_at as (A & _). exact (S 3 _ eq_refl A). Qed.
Lemma decided_server : ServerIdled decided_.
Proof.
  intros n e N (j & gs & w & m & -> & _). do 3 (destruct n as [|n]; [vm_compute in N; discriminate N|]). vm_compute in N. destruct n; discriminate N.
Qed.
Lemma decided_client : ClientStrict decided_.
Proof. unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z & m & E & _ & _); discriminate E. Qed.
Theorem decided_strict L : Admit L Strict Strict cl2 origin_idle decided_ /\ In (XsTake 0 (Idled (B "GET")) 0 0 Halted true) decided_.
Proof. split; [split; [exact (prefix_trace 3 L)|split; [exact decided_server|exact decided_client]]|vm_compute; tauto]. Qed.

(** ** A08: a plain exchange, with both choices strict *)
Definition normal_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false;
  XsAnswer 0 [x0] false; XsWrite ok3; XcArrive ok3; XcRead 0 ok3_r 0 (len ok3) true MSend].
Local Ltac go e := match goal with R : XRun ?c ?d ?t ?b |- _ => let X := fresh "X" in ev X c d b e;
  match type of X with XStep _ _ _ _ ?b' => let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R' end end.
Lemma normal_run : exists b, XRun cl2 origin2 normal_ b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  go (XcStart 0 qa ga 0). go (XcWrite ga). go (XsArrive ga). go (XsTake 0 (Took qa) 0 (len ga) Reading false).
  go (XsAnswer 0 [x0] false). go (XsWrite ok3). go (XcArrive ok3). go (XcRead 0 ok3_r 0 (len ok3) true MSend).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma normal_server : ServerIdled normal_.
Proof.
  intros n e N (j & gs & w & m & -> & L). do 8 (destruct n as [|n]; [vm_compute in N; try discriminate N; injection N as <- <- <-; vm_compute in L; discriminate L|]).
  vm_compute in N. destruct n; discriminate N.
Qed.
Lemma normal_client : ClientStrict normal_.
Proof.
  unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z & m & E & S & _); try discriminate E.
  injection E as <- <- <- <- <-. vm_compute in S. discriminate S.
Qed.
Theorem normal_admit : Admit LShould Strict Strict cl2 origin2 normal_.
Proof.
  destruct normal_run as (b & X). pose proof X as X'. rewrite (xrun_state _ _ _ _ X) in X'.
  assert (Nr : forall i st f, nth_error (s_log (snd b)) i <> Some (Refused st f)) by (rewrite (xrun_state _ _ _ _ X); intros i st f; vm_compute; destruct i as [|[|i]]; discriminate).
  split; [|split; [exact normal_server|exact normal_client]]. split; [|split; exact I].
  split; [exact no_limits_ok|split; [exact X'|exact (xrun_refusal _ _ _ _ X Nr)]].
Qed.
Theorem all_inhabited L sx cx : exists c d t, Admit L sx cx c d t.
Proof.
  exists cl2, origin2, normal_. refine (admit_mono LShould L Strict sx Strict cx _ _ _ _ _ _ normal_admit); [destruct L; [right|left]; reflexivity|destruct sx; [right|left]; reflexivity|destruct cx; [right|left]; reflexivity].
Qed.

(** ** A02, precisely: no octet at all (HSD-F07)

    [ServerIdled] goes by the log, and [Idled] stands for blank input as
    well as for none.  The run itself keeps the two apart: what has come
    and is not used is [s_in] of the state before the event.  [ZeroWait
    t j]: entry [j] was logged as [Idled] with nothing at all unread.
    The point looked at is the decision, the event refused is still the
    making of the response, so a decision alone is not refused.

    [ZAny], [ZFirst], [ZNone]: a 408 for such a wait may be made at any
    entry, at the first entry of the connection only, or never. *)
Definition ZeroWait (t : list xev) (j : nat) : Prop :=
  exists k m a e md b, nth_error t k = Some (XsTake j (Idled m) a e md b) /\ s_in (snd (replay (firstn k t))) = [].
Definition AnswersZero (t1 : list xev) (e : xev) (j : nat) : Prop := (exists gs w, e = XsAnswer j gs w) /\ ZeroWait t1 j.
Inductive zchoice := ZAny | ZFirst | ZNone.
Definition ZOk (z : zchoice) (j : nat) : Prop := match z with ZAny => True | ZFirst => j = 0 | ZNone => False end.
Definition ZRule (z : zchoice) (t : list xev) : Prop := forall n e j, nth_error t n = Some e -> AnswersZero (firstn n t) e j -> ZOk z j.
Definition AdmitZ (L : lvl) (z : zchoice) (cx : choice) c d t : Prop := Base L c d t /\ ZRule z t /\ CRule cx t.
Definition SafeZ L z cx : Prop := forall c d t, AdmitZ L z cx c d t -> ~ D c d t.
Definition CounterZ L z cx : Prop := exists c d t, AdmitZ L z cx c d t /\ D c d t.
Definition le_z (x y : zchoice) : Prop := forall j, ZOk x j -> ZOk y j.

(** What has come in all is what the arrivals brought. *)
Definition arrived (e : xev) : bytes := match e with XsArrive y => y | _ => [] end.
Lemma all_arrived t : s_all (snd (replay t)) = concat (map arrived t).
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite replay_snoc, map_app, concat_app, <- IH. cbn [map concat]. rewrite app_nil_r.
  destruct e; cbn; rewrite ?app_nil_r; reflexivity.
Qed.
Lemma run_before c d t b k e : XRun c d t b -> nth_error t k = Some e ->
  XRun c d (firstn k t) (replay (firstn k t)) /\ XStep c d (replay (firstn k t)) e (replay (firstn (S k) t)).
Proof.
  intros X N. rewrite <- (firstn_skipn (S k) t) in X. destruct (xrun_split _ _ _ _ _ X) as (b1 & X1 & _).
  pose proof (xrun_state _ _ _ _ X1) as E1. rewrite (firstn_snoc _ _ _ N) in X1, E1. destruct (xrun_last _ _ _ _ _ X1) as (b0 & X0 & S1).
  pose proof (xrun_state _ _ _ _ X0) as E0. subst b0 b1. rewrite (firstn_snoc _ _ _ N). split; assumption.
Qed.
Lemma run_server c d t : XRun c d t (replay t) -> SRun d sfresh (snd (replay t)).
Proof. intros X. pose proof (xrun_jrun _ _ _ _ X) as J. destruct (replay t) as [k s]. exact (proj1 (proj2 (conn_ends _ _ _ _ J))). Qed.
Lemma take_facts c d t b k j m a e md w : XRun c d t b -> nth_error t k = Some (XsTake j (Idled m) a e md w) ->
  j = len (s_log (snd (replay (firstn k t)))) /\ s_mode (snd (replay (firstn k t))) = Reading /\ blank (s_in (snd (replay (firstn k t)))) = true.
Proof.
  intros X N. destruct (run_before _ _ _ _ _ _ X N) as (_ & S1). pose proof (proj1 S1) as O. destruct (xstep_parts _ _ _ _ _ S1) as (_ & _ & F).
  split; [exact (proj1 F)|]. unfold Occurs in O. cbn in O. destruct O as ((_ & R & _) & _). inversion R; subst; split; congruence.
Qed.

(** At the first entry it is exact: nothing is unread iff no octet has
    come on the connection. *)
Theorem first_all c d t b k m a e md w : XRun c d t b -> nth_error t k = Some (XsTake 0 (Idled m) a e md w) ->
  s_in (snd (replay (firstn k t))) = concat (map arrived (firstn k t)).
Proof.
  intros X N. destruct (take_facts _ _ _ _ _ _ _ _ _ _ _ X N) as (J & Md & _). destruct (run_before _ _ _ _ _ _ X N) as (X0 & _).
  pose proof (server_log _ _ (run_server _ _ _ X0)) as Q. rewrite <- all_arrived. destruct (s_log (snd (replay (firstn k t)))); [|discriminate J].
  rewrite Md in Q. inversion Q; congruence.
Qed.
Corollary first_zero c d t b k m a e md w : XRun c d t b -> nth_error t k = Some (XsTake 0 (Idled m) a e md w) ->
  (s_in (snd (replay (firstn k t))) = [] <-> forall y, In (XsArrive y) (firstn k t) -> y = []).
Proof.
  intros X N. rewrite (first_all _ _ _ _ _ _ _ _ _ _ X N). induction (firstn k t) as [|x l IH]; [split; [intros _ y []|reflexivity]|]. cbn [map concat]. split.
  - intros E. apply app_eq_nil in E as (E1 & E2). intros y [->|I]; [exact E1|exact (proj1 IH E2 y I)].
  - intros H. rewrite (proj2 IH (fun y I => H y (or_intror I))), app_nil_r. destruct x; try reflexivity. exact (H _ (or_introl eq_refl)).
Qed.

(** The rule on the log refuses all that the precise one does. *)
Lemma log_grows t t' j a : nth_error (s_log (snd (replay t))) j = Some a -> nth_error (s_log (snd (replay (t ++ t')))) j = Some a.
Proof.
  intros N. induction t' as [|e t' IH] using rev_ind; [rewrite app_nil_r; exact N|]. rewrite app_assoc, replay_snoc.
  assert (G : exists o, s_log (snd (xapply e (replay (t ++ t')))) = s_log (snd (replay (t ++ t'))) ++ o) by (destruct e; cbn; first [eexists; reflexivity|exists []; symmetry; apply app_nil_r]).
  destruct G as (o & ->). rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact IH.
Qed.
Lemma zero_idled c d t b j : XRun c d t b -> ZeroWait t j -> exists m, nth_error (s_log (snd (replay t))) j = Some (Idled m).
Proof.
  intros X (k & m & a & e & md & w & N & _). exists m. rewrite <- (firstn_skipn (S k) t). apply log_grows.
  rewrite (firstn_snoc _ _ _ N), replay_snoc. cbn. rewrite (proj1 (take_facts _ _ _ _ _ _ _ _ _ _ _ X N)), nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Theorem idled_zero c d t b : XRun c d t b -> ServerIdled t -> ZRule ZNone t.
Proof.
  intros X S n e j N ((gs & w & ->) & Z). destruct (run_before _ _ _ _ _ _ X N) as (X0 & _). destruct (zero_idled _ _ _ _ _ X0 Z) as (m & E).
  apply (S _ _ N). exists j, gs, w, m. split; [reflexivity|exact E].
Qed.

Lemma le_z_first : le_z ZNone ZFirst /\ le_z ZFirst ZAny.
Proof. split; intros j H; [destruct H|exact I]. Qed.
Theorem zadmit_mono L L' z z' cx cx' c d t : le_l L L' -> le_z z z' -> le_c cx cx' -> AdmitZ L z cx c d t -> AdmitZ L' z' cx' c d t.
Proof.
  intros Hl Hz Hc (B & S & C). destruct (admit_mono L L' Lax Lax cx cx' c d t Hl (or_introl eq_refl) Hc (conj B (conj I C))) as (B' & _ & C').
  split; [exact B'|split; [|exact C']]. intros n e j N A. exact (Hz j (S n e j N A)).
Qed.
Theorem zadmit_any L cx c d t : AdmitZ L ZAny cx c d t <-> Admit L Lax cx c d t.
Proof. split; intros (B & _ & C); (split; [exact B|split; [|exact C]]); [exact I|intros n e j _ _; exact I]. Qed.
Theorem admit_zero L z cx c d t : Admit L Strict cx c d t -> AdmitZ L z cx c d t.
Proof.
  intros (B & S & C). assert (T : TraceRfc c d t) by (destruct L; [exact B|exact (proj1 B)]). destruct T as (_ & X & _).
  split; [exact B|split; [|exact C]]. intros n e j N A. destruct (idled_zero _ _ _ _ X S n e j N A).
Qed.
Corollary zsafe_strict L z cx : SafeZ L z cx -> Safe L Strict cx.
Proof. intros H c d t A. exact (H c d t (admit_zero _ _ _ _ _ _ A)). Qed.
Corollary zall_inhabited L z cx : exists c d t, AdmitZ L z cx c d t.
Proof. destruct (all_inhabited L Strict cx) as (c & d & t & A). exists c, d, t. exact (admit_zero _ _ _ _ _ _ A). Qed.

(** The old execution: it is the first entry, and no octet had come. *)
Theorem stray_zero : AnswersZero (firstn 3 stray_) (XsAnswer 0 [TRNeed.late_g] true) 0 /\ s_all (snd (replay (firstn 2 stray_))) = [].
Proof.
  split; [|vm_compute; reflexivity]. split; [exists [TRNeed.late_g], true; reflexivity|].
  exists 2, (B "GET"), 0, 0, Halted, true. split; vm_compute; reflexivity.
Qed.
Lemma stray_answers n j gs w : nth_error stray_ n = Some (XsAnswer j gs w) -> n = 3 /\ j = 0.
Proof. intros N. do 7 (destruct n as [|n]; [cbn in N; try discriminate N; injection N as <- _ _; split; reflexivity|]). destruct n; discriminate N. Qed.
Theorem stray_zadmit L z cx : AdmitZ L z cx cl2 origin_idle stray_ <-> z <> ZNone /\ cx = Lax.
Proof.
  split.
  - intros (_ & S & C). split; [intros ->; exact (S 3 _ 0 (proj2 stray_server_at) (proj1 stray_zero))|destruct cx; [reflexivity|destruct (stray_not_client C)]].
  - intros (Nz & ->). split; [apply stray_trace|split; [|exact I]]. intros n e j N ((gs & w & ->) & _).
    destruct (stray_answers _ _ _ _ N) as (_ & ->). destruct z; [exact I|reflexivity|destruct (Nz eq_refl)].
Qed.
Corollary stray_zcounter L z : z <> ZNone -> CounterZ L z Lax.
Proof. intros Nz. exists cl2, origin_idle, stray_. split; [apply (proj2 (stray_zadmit _ _ _)); auto|exact stray_desync1]. Qed.
