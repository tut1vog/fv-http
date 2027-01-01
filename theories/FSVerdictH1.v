(** * FS-V-A, FS82 over HTTP/1.1: the interpretation, the configuration and
      the rule for reading

    Three things may change, and they are not alike.

    The interpretation ([FSInterp.Conf], and with the sources and uses on
    record [FSUse.Conf21]) says which executions are considered:
    - [h1_apart]: of two formal readings, 408 for an idle wait judged when
      it is sent ([WSend]) and when it is made ([WMake]), the first admits
      a safe execution and one with a desync, and the second admits neither,
      at any level and for any ends;
    - [h1_not_judge]: so to be refused by a formal reading is neither to
      have a desync nor to be free of one.

    The configuration of a server or a client says which executions there
    are, and is an argument of SD 2.2 because of the pledges:
    - [config_kept]: if one execution is reachable with two configurations
      and the standard rule of each, all three states are the same.  This
      comes from [FSPledge.free_states], and not from the definition;
    - [config_shared]: there are such executions, one safe and one with a
      desync, for two servers of different level.

    The rule that a server really reads by is part of what was done:
    - [reader_changes]: one execution, reachable with two rules, has a
      desync with the one and is safe with the other.  So [config_kept] is
      not to be had for any [Solid] rule.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QABound TRBook TRSafe TRSettled TRCommon TRHop TRDesync TRUnits TRSpots TRRelay TRLinks TRMade1 TRNeed HSDInterp FSEnd FSLocal FSInterp FSApart FSUse FSCand FSCandSide FSCandState FSPledge.
From FvHttp Require HFExpectConnEx TRLinkHist TRPledge FSCandEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Nothing taken, no desync *)
(** No more than that it may have begun to read at the start. *)
Definition Untaken (t : list xev) : Prop := forall t1 t2, t = t1 ++ t2 -> forallb (fun x => match x with (0, 0, false) => true | _ => false end) (bk_got (book_of t1)) = true.
Lemma untaken_none t : files_ t = [] -> Untaken t -> forall d, free_deeds t d -> match d with Got _ a z v => a = 0 /\ z = 0 /\ v = false | Used _ _ | Then_ true _ _ | Passed _ _ _ => False | _ => True end.
Proof.
  intros F G d H. inversion H as [d0 N [H1|(a & n & [] & _)]|g l s Ig|g l s Ig Fr Le|g l s Ig N Sh|g l s Ig Fr Sh Lt V|g l s Ig Fr Sh Lt V]; subst; try exact I.
  inversion H1 as [d1 Nm H2|g q I1 []|g I1 []]; subst. inversion H2 as [| |t1 t2 a n f E J| | | | | | |i a z f s J Lz|i a z f s p J Lp|i a z f s J Lz]; subst; try exact I; try (rewrite F in J; destruct J).
  specialize (G _ _ eq_refl). rewrite forallb_forall in G. specialize (G _ J). destruct a, n, f; try discriminate G. auto.
Qed.
Theorem untaken_fine t : files_ t = [] -> Untaken t -> ~ Desync (free_deeds t) /\ ~ Unsettled t.
Proof.
  intros F G. split; [|intros (g & (l & s & i & f & s' & _ & K & _) & _); rewrite F in K; destruct K]. pose proof (untaken_none _ F G) as K.
  intros [D|[D|[D|D]]].
  - destruct D; match goal with H : free_deeds t (Got _ _ _ _) |- _ => apply K in H as (? & ? & ?); first [discriminate|lia] end.
  - destruct D as (l & a & z & e & p & q & n & n' & _ & _ & _ & _ & U & _). exact (K _ U).
  - destruct D; match goal with H : free_deeds t (Used _ _) |- _ => exact (K _ H) | H : free_deeds t (Passed _ _ _) |- _ => exact (K _ H) end.
  - destruct D as (m & x & y & _ & T & _). exact (K _ T).
Qed.
Corollary untaken_safe rt : files_ (conn rt) = [] -> Untaken (conn rt) -> (forall p n, ~ Takes rt p n) -> Safe0 rt.
Proof.
  intros F G N. destruct (untaken_fine _ F G) as [D U]. split; [|exact U]. intros V. apply by_octets0 in V as [V|(x & p & n & T & _)]; [exact (D V)|exact (N _ _ T)].
Qed.

(** ** One reading admits, another does not *)
(** The 408 is made when nothing has come, the request comes, and then the
    408 is sent.  Here the client also reads it. *)
Definition read_ : list xev := i0s_ ++ [XcArrive b_t; XcRead 0 b_r 0 (len b_t) true MClosed].
Definition both_ends : list scfg := [origin_idle; must_d].
Local Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Local Ltac idles y := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists y; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia];
  split; [reflexivity|]; split; [exact (R1_idle _ _ _ [] _ eq_refl)|]; match goal with |- Ends ?d _ _ _ _ _ => exact (E_idle d EOpen [] _ eq_refl I idle_get) end.
Local Ltac gives408 y := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists y; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|];
  [split; [reflexivity|]; split; [reflexivity|]; exists (Idled (B "GET")), CClose; split; [reflexivity|]; split; [exists b_r, false; split; [reflexivity|]; split; [reflexivity|exact b_wrote]|]; split; [discriminate|]; split; [auto|]; split; [auto|]; split; [intros _ _; vm_compute; reflexivity|]; split; discriminate
  |split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; exists (Idled (B "GET")); split; [reflexivity|exact b_cut]].
Local Ltac writes y := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists y; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|exists []; vm_compute; reflexivity]; split; [exists []; vm_compute; reflexivity|auto].
Lemma read_both d : In d both_ends -> exists b, XRun cl2 d read_ b.
Proof.
  intros [<-|[<-|[]]].
  all: unfold read_, i0s_; cbn [app]; match goal with |- exists b, XRun ?c ?d _ b => assert (R : XRun c d [] jfresh) by constructor; let j := eval cbv in jfresh in change jfresh with j in R end.
  all: step_ (XcStart 0 qa ga 0); step_ (XcWrite ga); step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true); [idles ga|].
  all: step_ (XsAnswer 0 [g0_] true); [gives408 ga|]; step_ (XsArrive ga); step_ (XsWrite b_t); [writes (@nil Init.Byte.byte)|].
  all: step_ (XcArrive b_t); step_ (XcRead 0 b_r 0 (len b_t) true MClosed).
  1, 3: plain; [split; [now left|]; exists qa, [], CClose; split; [reflexivity|]; split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]; split; vm_compute; reflexivity
    |split; [reflexivity|]; split; [reflexivity|]; split; [vm_compute; lia|]; exists qa, []; split; vm_compute; reflexivity].
  all: match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma sent_both d : In d both_ends -> exists b, XRun cl2 d i0s_ b.
Proof. intros I. destruct (read_both d I) as (b & R). apply (proj2 (run_std _ _ _ _)) in R. destruct (whole_front _ _ _ _ _ _ R) as (b1 & R1). exists b1. exact (proj1 (run_std _ _ _ _) R1). Qed.

(** With no source on record for the 408: it was made for no request. *)
Definition kept_ : list rev1 := lift (fun _ => None) i0s_.
Definition wrong_ : list rev1 := TRLinkHist.enrich [] read_.
Lemma none_ready t : Ready (fun _ => None) t. Proof. intros c1 v c2 p j _ _ E. discriminate E. Qed.
Lemma kept_run d : In d both_ends -> exists b, RRun (std d) cl2 d kept_ b.
Proof. intros I. destruct (sent_both d I) as (b & R). exists b. exact (proj1 (lift_run _ _ _ _ _ _ (proj2 (run_std _ _ _ _) R) (none_ready _))). Qed.
Lemma wrong_run d : In d both_ends -> exists b, RRun (std d) cl2 d wrong_ b.
Proof. intros I. destruct (read_both d I) as (b & R). exists b. apply (TRLinkHist.told_run _ _ _ _ (TRLinkHist.told_enrich [] read_ ltac:(vm_compute; reflexivity))). rewrite TRLinkHist.enrich_conn. exact (proj2 (run_std _ _ _ _) R). Qed.
Lemma kept_safe : Safe0 kept_.
Proof.
  assert (E : conn kept_ = i0s_) by (vm_compute; reflexivity). apply untaken_safe; rewrite ?E; [vm_compute; reflexivity| |intros p n; apply lift_takes].
  intros t1 t2 Q. assert (X : t1 = firstn (len t1) i0s_) by (rewrite Q, firstn_app, Nat.sub_diag, firstn_all, app_nil_r; reflexivity). rewrite X. pose proof (f_equal (@List.length _) Q) as L. rewrite length_app in L. change (len i0s_) with 6 in L.
  destruct (len t1) as [|[|[|[|[|[|[|n]]]]]]]; try lia; vm_compute; reflexivity.
Qed.
Lemma wrong_viol : Viol0 wrong_.
Proof.
  apply by_octets0. right. assert (L : 0 < wrote_ read_) by (apply Nat.ltb_lt; vm_compute; reflexivity). exists tt, 0, 0. split; [|left].
  - apply TRLinkHist.enrich_takes. exists 0, (len b_t), true, false. split; [vm_compute; now left|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]].
  - exists 0. split; [exact (TRLinkHist.enrich_there [] read_ 0 L)|exact (TRLinkHist.enrich_makes [] read_ 0 L)].
Qed.
Lemma read_base : Base LShould cl2 origin_idle read_.
Proof. pose proof (closed_run _ _ _ (read_both _ (or_introl eq_refl))) as X. apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|i]]; discriminate. Qed.
Theorem read_conf Ls Lc z h : Conf Ls Lc (mkS z h) CFiles cl2 origin_idle read_ <-> z = WAny \/ z = WFirst \/ z = WSend.
Proof.
  split; [intros (_ & (_ & _ & _ & _ & Z & _) & _); exact (i0s_breaks _ Z)|]. intros Z. apply bare_conf; [exact read_base|exact (i0s_keeps _ Z)|exact i0s_bare|intros n e _; exact I].
Qed.
Definition when_sent : sreading := mkS WSend HSent.
Definition when_made : sreading := mkS WMake HSent.
Theorem h1_apart Ls Lc : Formal when_sent CFiles /\ Formal when_made CFiles /\ exists c d ok bad,
  Conf21 Ls Lc when_sent CFiles c d ok /\ Conf21 Ls Lc when_sent CFiles c d bad /\ Safe (std d) c d ok /\ Viol (std d) c d bad /\
  forall Ls' Lc' c' d', ~ Conf Ls' Lc' when_made CFiles c' d' (conn ok) /\ ~ Conf Ls' Lc' when_made CFiles c' d' (conn bad).
Proof.
  split; [apply formal_is; cbn; auto|]. split; [apply formal_is; cbn; auto|]. exists cl2, origin_idle, kept_, wrong_. assert (I0 : In origin_idle both_ends) by now left.
  assert (E1 : conn kept_ = i0s_) by (vm_compute; reflexivity). assert (E2 : conn wrong_ = read_) by (vm_compute; reflexivity). destruct (kept_run _ I0) as (b1 & R1). destruct (wrong_run _ I0) as (b2 & R2).
  split; [split; [eauto|rewrite E1; apply i0s_conf; auto]|]. split; [split; [eauto|rewrite E2; apply read_conf; auto]|].
  split; [apply (free_states _ _ _ _ R1); exact kept_safe|]. split; [apply (free_states _ _ _ _ R2); exact wrong_viol|].
  intros Ls' Lc' c' d'. rewrite E1, E2. split; intros (_ & (_ & _ & _ & _ & Z & _) & _); apply i0s_breaks in Z as [Z|[Z|Z]]; discriminate Z.
Qed.
Corollary h1_not_judge Ls Lc : let Out c d rt := Conf21 Ls Lc when_sent CFiles c d rt /\ ~ Conf21 Ls Lc when_made CFiles c d rt in
  ~ (forall c d rt, Out c d rt -> Viol (std d) c d rt) /\ ~ (forall c d rt, Out c d rt -> ~ Viol (std d) c d rt).
Proof.
  intros Out. destruct (h1_apart Ls Lc) as (_ & _ & c & d & ok & bad & C1 & C2 & [S _] & V & N). destruct (N Ls Lc c d) as [N1 N2].
  split; intros H; [exact (S (H _ _ _ (conj C1 (fun X => N1 (proj2 X)))))|exact (H _ _ _ (conj C2 (fun X => N2 (proj2 X))) V)].
Qed.

(** ** The configuration *)
Theorem config_kept c d b c' d' b' t : RRun (std d) c d t b -> RRun (std d') c' d' t b' ->
  (Viol (std d) c d t <-> Viol (std d') c' d' t) /\ (Pending (std d) c d t <-> Pending (std d') c' d' t) /\ (Safe (std d) c d t <-> Safe (std d') c' d' t).
Proof. intros R R'. destruct (free_states _ _ _ _ R) as (A & B0 & C). destruct (free_states _ _ _ _ R') as (A' & B' & C'). rewrite A, B0, C, A', B', C'. split; [|split]; reflexivity. Qed.
Theorem config_shared : k_lv origin_idle <> k_lv must_d /\ forall d, In d both_ends -> (exists b, RRun (std d) cl2 d kept_ b) /\ Safe (std d) cl2 d kept_ /\ (exists b, RRun (std d) cl2 d wrong_ b) /\ Viol (std d) cl2 d wrong_.
Proof.
  split; [discriminate|]. intros d I. destruct (kept_run _ I) as (b1 & R1). destruct (wrong_run _ I) as (b2 & R2). split; [eauto|]. split; [apply (free_states _ _ _ _ R1); exact kept_safe|]. split; [eauto|]. apply (free_states _ _ _ _ R2). exact wrong_viol.
Qed.

(** ** The rule for reading *)
Theorem reader_changes : exists r r' c d t, Solid r /\ Solid r' /\ (exists b, RRun r c d t b) /\ (exists b, RRun r' c d t b) /\ Viol r c d t /\ Safe r' c d t.
Proof.
  exists (TRPledge.sees (Some 7)), (TRPledge.sees None), cl2, HFExpectConnEx.px, (TRLinkHist.enrich [] TRPledge.waits). destruct FSCandEx.waits_both as [Ok Bad].
  assert (E : conn (TRLinkHist.enrich [] TRPledge.waits) = TRPledge.waits) by apply TRLinkHist.enrich_conn.
  assert (Run : forall n, exists b, RRun (TRPledge.sees n) cl2 HFExpectConnEx.px (TRLinkHist.enrich [] TRPledge.waits) b).
  { intros n. destruct (TRPledge.waits_run n) as (b & R & _). exists b. apply (TRLinkHist.told_run _ _ _ _ (TRLinkHist.told_enrich [] TRPledge.waits eq_refl)). rewrite E. exact R. }
  split; [apply TRPledge.sees_solid|]. split; [apply TRPledge.sees_solid|]. split; [apply Run|]. split; [apply Run|]. split; [exact Bad|]. exact (Ok None (or_intror eq_refl)).
Qed.
