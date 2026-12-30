(** * HSD-III-B B01–B02, second half: octets that come after the decision

    [HSDInterp.ZeroWait] looks at the decision to time out (the [XsTake]
    of [Idled]), and the event it refuses is the making of the response.
    Between the two the client's request can come in.  The review asked
    whether the rule then still says what is meant; this file shows that
    where it is looked at decides the answer.

    - [late_]: [TRNeed.stray_] with the client's request arriving at the
      server ([XsArrive]) after the decision and before the 408 is made.
      It is a run of HF ([late_xrun]) in both domains ([late_trace]), and
      a frozen desync ([late_desync1]): the arrival is not a read, so the
      408 is still made for no request.  The 408 says [Connection: close],
      and the run ends with the server's own close ([XsShut], RFC 9112
      §9.6), as HSD-F09 asks of such a run.
    - [ZRuleAt]: the same rule as [HSDInterp.ZRule] with the point of
      judgement moved to the making of the response: nothing unread then.
    - [late_zrule]: [late_] is refused by [ZRule ZNone] ([S₂] at the
      decision), at its fifth event.
    - [late_zrule_at]: it is admitted by [ZRuleAt ZNone] ([S₂] at the
      making of the response).
    - [at_counter]: so with the point of judgement at the response, [S₂]
      with the lax client is NO at both levels; [at_weaker]: that rule
      admits all that [ZRule] does with the same choice.

    The verdict for [S₂] as [HSDInterp] has it (judged at the decision)
    is not given here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFSwitchEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv QABound TRSettled TREnds TRBook TRSafe TRSurplusEx TRCommon TRHop TRCheck TRDesync TRHistEx TRHistPart HXWrite HXReply HXOrderEx TRHistRsp TRNeed HSDOne HSDInterp HSDZero.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The run *)
Definition late_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsTake 0 (Idled (B "GET")) 0 0 Halted true; XsArrive ga; XsAnswer 0 [late_g] true; XsWrite late_t; XcArrive late_t; XcRead 0 late_r 0 (len late_t) true MClosed; XsShut].

Theorem late_run : exists b, XRun cl2 origin_idle late_ b.
Proof.
  assert (Am : HFDuplex.AnswersFor [] (B "GET")) by (split; [intros m' t v x1 S; destruct (blank_no_start _ [] _ _ (eq_refl : blank [] = true) S)|left; split; discriminate]).
  assert (Wr : HFDuplex.Wrote (B "GET") false [late_r] late_t false CClose) by exact (W_final _ _ _ _ _ late_text eq_refl ltac:(discriminate)).
  assert (Cs : ClientSays RoleUA EOpen (B "GET") late_t (CRead late_r [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r late_t). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (late_text false) [])). }
  unfold late_. assert (R : XRun cl2 origin_idle [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  step_ (XcStart 0 qa ga 0). step_ (XcWrite ga). step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_idle _ _ _ [] _ eq_refl)|]. exact (E_idle origin_idle EOpen [] _ eq_refl I Am). }
  step_ (XsArrive ga).
  step_ (XsAnswer 0 [late_g] true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")), CClose. split; [reflexivity|]. split; [exists late_r, false; split; [reflexivity|]; split; [reflexivity|exact Wr]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ Wr) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  step_ (XsWrite late_t).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|exists []; reflexivity]. split; [exists []; reflexivity|auto]. }
  step_ (XcArrive late_t).
  step_ (XcRead 0 late_r 0 (len late_t) true MClosed).
  { apply (step_std cl2 origin_idle); [vm_compute; lia|]. apply rstep_std.
    match goal with |- RStep ?h ?r ?c ?d (?k, ?s) _ _ => refine (h_read h r c d k s qa [] late_r _ [] CClose _ _ _ _ _ _) end; [left; reflexivity|reflexivity|exact Cs|vm_compute; reflexivity|split; [apply Nat.ltb_lt|apply Nat.leb_le]; vm_compute; reflexivity|exists []; vm_compute; reflexivity]. }
  step_ XsShut.
  { split; [|split; [vm_compute; reflexivity|]]. all: try (split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]). all: try discriminate. all: try exact I. all: cbn; try discriminate; try exact I; try tauto. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma late_xrun : XRun cl2 origin_idle late_ (replay late_).
Proof. destruct late_run as (b & R). rewrite <- (xrun_state _ _ _ _ R). exact R. Qed.
Lemma late_no_refusal : forall i st f, nth_error (s_log (snd (replay late_))) i <> Some (Refused st f).
Proof. intros i st f. vm_compute. destruct i as [|[|i]]; discriminate. Qed.
Theorem late_trace L : Base L cl2 origin_idle late_.
Proof.
  assert (T : TraceRfc cl2 origin_idle late_) by (split; [exact no_limits_ok|split; [exact late_xrun|exact (xrun_refusal _ _ _ _ late_xrun late_no_refusal)]]).
  destruct L; [exact T|split; [exact T|split; exact I]].
Qed.

(** ** The frozen desync: what came was not read *)
Theorem late_desync : Desync (deeds1 late_).
Proof.
  right. right. left. refine (DA_none _ false 0 (len late_t) Over 0 0 _ _ _ _); [|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]| |].
  - apply (H_reply late_ late_g true false); [vm_compute; now left|exists (B "GET"), CClose; exact late_text].
  - apply (H_unasked late_ late_g true false); vm_compute; tauto.
  - apply (H_used late_ 0 0 (len late_t) true false 0); [vm_compute; now left|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]].
Qed.
Theorem late_desync1 : D cl2 origin_idle late_.
Proof. apply (proj2 (desync1_is _ _ _)). refine (desync_more _ _ _ late_desync). intros d0 H. left. exact H. Qed.

(** ** The point of judgement *)
Definition AnswersZeroAt (t1 : list xev) (e : xev) (j : nat) : Prop :=
  (exists gs w, e = XsAnswer j gs w) /\ (exists m, nth_error (s_log (snd (replay t1))) j = Some (Idled m)) /\ s_in (snd (replay t1)) = [].
Definition ZRuleAt (z : zchoice) (t : list xev) : Prop := forall n e j, nth_error t n = Some e -> AnswersZeroAt (firstn n t) e j -> ZOk z j.
Definition AdmitAt (L : lvl) (z : zchoice) (cx : choice) c d t : Prop := Base L c d t /\ ZRuleAt z t /\ CRule cx t.

Lemma late_answers n j gs w : nth_error late_ n = Some (XsAnswer j gs w) -> n = 4 /\ j = 0.
Proof. intros N. do 9 (destruct n as [|n]; [cbn in N; try discriminate N; injection N as <- _ _; split; reflexivity|]). destruct n; discriminate N. Qed.

Theorem late_zrule : ~ ZRule ZNone late_.
Proof.
  intros Z. apply (Z 4 (XsAnswer 0 [late_g] true) 0 eq_refl). split; [exists [late_g], true; reflexivity|].
  exists 2, (B "GET"), 0, 0, Halted, true. split; vm_compute; reflexivity.
Qed.
Theorem late_zrule_at : ZRuleAt ZNone late_.
Proof.
  intros n e j N ((gs & w & ->) & _ & E). destruct (late_answers _ _ _ _ N) as (-> & ->). vm_compute in E. discriminate E.
Qed.
Theorem late_admit_at L : AdmitAt L ZNone Lax cl2 origin_idle late_.
Proof. split; [apply late_trace|split; [exact late_zrule_at|exact I]]. Qed.
Theorem late_not_admit L cx : ~ AdmitZ L ZNone cx cl2 origin_idle late_.
Proof. intros (_ & Z & _). exact (late_zrule Z). Qed.
Corollary at_counter L : exists c d t, AdmitAt L ZNone Lax c d t /\ D c d t.
Proof. exists cl2, origin_idle, late_. split; [apply late_admit_at|exact late_desync1]. Qed.

(** The rule at the response admits all that the rule at the decision does. *)
Theorem at_weaker L z cx c d t : AdmitZ L z cx c d t -> AdmitAt L z cx c d t.
Proof.
  intros (B & Z & C). split; [exact B|split; [|exact C]]. intros n e j N ((gs & w & ->) & (m & Em) & Ei).
  assert (X : XRun c d t (replay t)) by (destruct L; [exact (proj1 (proj2 B))|exact (proj1 (proj2 (proj1 B)))]).
  destruct (run_before _ _ _ _ _ _ X N) as (X0 & _). destruct (idled_taken _ _ _ _ _ _ X0 Em) as (k & a & e & md & w' & Nk).
  apply (Z n _ j N). split; [exists gs, w; reflexivity|]. exact (idled_zero_wait _ _ _ _ _ _ _ _ _ _ _ X0 Nk).
Qed.
