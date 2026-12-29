(** * SD-2.0-X, F45: a response declared whole before the end was noticed *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx
  HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXPairEx HFH3ControlWire HFH3Control HFH3Transport HFH3Message HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFHpackWire QARead QAPair TRSafe TRBook TRSurplusEx TRCommon TRHop TRNumber TROrigin TRActualEx TRCheck TRObserve TRGate HFXH3Free HFXH3Units HFXH3Life TRConn3 TRVia3 TRVia3Ex TRJust TRJustOne TRJustVia TRJustEx.
From FvHttp Require HFXH2Front HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation F := h3_front.
Local Abbreviation ans := HFXH2PairEx.ans.
Local Abbreviation rd up := (opposite (wr up)).

(** ** The same transport, whichever comes first *)
Theorem noticed_late t1 t2 w i s : CRun (t1 ++ CEnd w i :: CDone w i :: t2) s -> CRun (t1 ++ CDone w i :: CEnd w i :: t2) s /\ xs (t1 ++ CDone w i :: CEnd w i :: t2) = xs (t1 ++ CEnd w i :: CDone w i :: t2).
Proof.
  intros R. split; [|rewrite !xs_app; reflexivity]. revert s R. induction t2 as [|e t2 IH] using rev_ind; intros s R.
  - change [CEnd w i; CDone w i] with ([CEnd w i] ++ [CDone w i]) in R. change [CDone w i; CEnd w i] with ([CDone w i] ++ [CEnd w i]). rewrite app_assoc in *.
    inversion R as [E|t0 s0 e0 s1 R0 S0 E]; [destruct (t1 ++ [CEnd w i]); discriminate E|]. apply app_inj_tail in E as [-> ->]. inversion R0 as [E|t0 s2 e0 s3 R1 S1 E]; [destruct t1; discriminate E|]. apply app_inj_tail in E as [-> ->].
    inversion S1; subst. inversion S0; subst. exact (CR_step _ _ _ _ (CR_step _ _ _ _ R1 S0) S1).
  - replace (t1 ++ CEnd w i :: CDone w i :: t2 ++ [e]) with ((t1 ++ CEnd w i :: CDone w i :: t2) ++ [e]) in R by (rewrite <- app_assoc; reflexivity). replace (t1 ++ CDone w i :: CEnd w i :: t2 ++ [e]) with ((t1 ++ CDone w i :: CEnd w i :: t2) ++ [e]) by (rewrite <- app_assoc; reflexivity).
    inversion R as [E|t0 s0 e0 s1 R0 S0 E]; [destruct (t1 ++ CEnd w i :: CDone w i :: t2); discriminate E|]. apply app_inj_tail in E as [-> ->]. exact (CR_step _ _ _ _ (IH _ R0) S0).
Qed.

(** ** The execution *)
Definition late0 : list cev := [say_h 4; say_h 0; come 4 5; get_h 4; say_d 0; fin_ 0; come 0 10; get_h 0; dec_h 0; get_d 0].
Definition late3 : list cev := late0 ++ [CDone AtClient 0; CEnd AtClient 0; say_d 4; fin_ 4; come 4 5; get_d 4; dec_h 4; CEnd AtClient 4; CDone AtClient 4].
Lemma late3_run : ran3 turner3 (both3 0 late3).
Proof.
  apply (both3_ran _ _ Nat.lt_0_2); [vm_compute; reflexivity|]. intros [|[|[|[|[|i]]]]] Rq; try discriminate Rq.
  - apply ans_follow. exists []. vm_compute. reflexivity.
  - apply ans_follow. exists []. vm_compute. reflexivity.
  - replace (out3 _ _) with (@nil part3) by (vm_compute; reflexivity). apply none_follow.
Qed.
Theorem late3_same : xs (asks3 ++ late3) = xs (asks3 ++ replies3) /\ (forall c, up_ev c (both3 0 late3) = up_ev c (both3 0 replies3)) /\ gives (both3 0 late3) = gives (both3 0 replies3) /\ picks (both3 0 late3) = picks (both3 0 replies3) /\ sends (both3 0 late3) = sends (both3 0 replies3) /\ holds (both3 0 late3) = holds (both3 0 replies3).
Proof.
  destruct (both3_up 0 late3) as (A & B & C & D & E). destruct (both3_up 0 replies3) as (A' & B' & C' & D' & E'). split; [vm_compute; reflexivity|]. split; [intros c; now rewrite A, A'|]. repeat split; congruence.
Qed.
Lemma late3_sound w : Sound3 w (xs (asks3 ++ late3)).
Proof. rewrite (proj1 late3_same). apply both3_sound. Qed.
Theorem late3_out : ~ Core (All3 (both3 0 late3)).
Proof.
  destruct late3_run as (s & R). intros C. apply (dn_core _ _ R (both3_straight 0 _)) in C. rewrite both3_conn in C. revert C.
  refine (early3_out _ _ (goes_ (asks3 ++ late3) ltac:(vm_compute; reflexivity)) late3_sound false 0 (asks3 ++ late0) _ (written AtServer 0 (xs (asks3 ++ late3))) 0 10 eq_refl _ _ _ _ _ _).
  - unfold late3. rewrite app_assoc. reflexivity.
  - no_in.
  - intros [|[|j]] fs E; vm_compute in E; try discriminate E; try (destruct j; discriminate E). injection E as <-. eexists _, _. split; [is_in|vm_compute; reflexivity].
  - vm_compute. now left.
  - lia.
  - left. is_in.
Qed.
Theorem late3_not : InStep3 (both3 0 late3) /\ ~ Wrong_done false 0 (asks3 ++ late0) /\ ~ Justified3 (asks3 ++ late3) /\ octets (said AtServer 0 (xs (asks3 ++ late0))) = octets (heard AtClient 0 (xs (asks3 ++ late0))).
Proof.
  split; [exact (own_in_step _ late3_run)|]. split; [intros N; apply N; is_in|]. split; [|vm_compute; reflexivity]. intros J. assert (N : ~ In (CEnd (rd false) 0) (asks3 ++ late0)) by no_in. apply N. refine (proj1 (J false 0 (asks3 ++ late0) _ eq_refl _)). unfold late3. rewrite app_assoc. reflexivity.
Qed.
