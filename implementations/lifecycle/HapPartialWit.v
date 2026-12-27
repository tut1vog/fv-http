(** * IV718: HAProxy in the middle of a fourth request

    The client writes a HEAD and three POSTs; with each request the first 9
    octets of the next one arrive.  HAProxy reads the first three to their
    ends.  Then it is observed in five states: the stream that carried the
    third request is still there, and the 9 octets are in the buffer; or a
    new stream was made, and none, 20, all but 3 or all of the octets of the
    fourth request were gone through.  The last state is before the call
    that ends the request ([DGo]).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5.
From FvHttp Require HCCv1 SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose HccCloseWit NgxJoint HapPtr HccJoint HccJointWit.
From IVLife Require HapPartial NgxPartialWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.


Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation from B := (LOut, begin unit Q1 false B).
Local Abbreviation nine := (firstn 9 (ser q_post)).
Definition np' : nat := Eval vm_compute in length (ser q_post).
Definition qs4 : list request := [q_head; q_post; q_post].

(** ** Three requests read *)
Record Front3 (f : HapSafe.exec unit) : Prop := mkFront3 {
  f3_start : x_start f = begin unit Q1 false (ser q_head ++ nine);
  f3_count : length (x_kept f) = 2;
  f3_exe : Exe unit Q1 (no_undo unit) kf 1024 1024 f;
  f3_out : fst (x_end f) = LOut;
  f3_last : Done (snd (x_end f)) nine (b "hello");
  f3_got : arrived unit f = xs (map ser qs4) ++ nine;
  f3_flags : FlagsRead unit qs4 f;
  f3_one : Decided unit f 0 h_head;
  f3_two : Decided unit f 1 h_post;
  f3_three : Decided unit f 2 h_post }.
Lemma front3 : exists f, Front3 f.
Proof.
  destruct head_post9 as (tr1 & w1 & R1 & V1 & D1 & Rc1 & F1). destruct post_post9 as (tr2 & w2 & R2 & V2 & D2 & Rc2 & F2).
  assert (J : nine ++ skipn 9 (ser q_post) ++ nine = ser q_post ++ nine) by (rewrite app_assoc, firstn_skipn; reflexivity).
  assert (L : length (ser q_post ++ nine) <= 1024) by (apply Nat.leb_le; vm_compute; reflexivity).
  pose proof (next_done _ _ _ (skipn 9 (ser q_post) ++ nine) D1 ltac:(vm_compute; discriminate) ltac:(rewrite J; exact L) ltac:(rewrite J; intros (z & E); discriminate E)) as N1. pose proof (at_done _ _ _ D1) as A1.
  pose proof (next_done _ _ _ (skipn 9 (ser q_post) ++ nine) D2 ltac:(vm_compute; discriminate) ltac:(rewrite J; exact L) ltac:(rewrite J; intros (z & E); discriminate E)) as N2. pose proof (at_done _ _ _ D2) as A2.
  pose proof D1 as (_ & _ & _ & _ & _ & B1 & _). pose proof D2 as (_ & _ & _ & G2 & _ & B2 & _). rewrite J in N1, N2.
  exists (HapSafe.Exec unit (begin unit Q1 false (ser q_head ++ nine))
    [Item unit tr1 w1 [] (skipn 9 (ser q_post) ++ nine) (begin unit Q1 false (ser q_post ++ nine)); Item unit tr2 w2 [] (skipn 9 (ser q_post) ++ nine) (begin unit Q1 false (ser q_post ++ nine))] tr2 (LOut, w2)).
  split; cbn [x_start x_kept x_steps x_end fst snd].
  - reflexivity.
  - reflexivity.
  - unfold Exe. cbn [x_start x_kept x_steps x_end]. eapply LKept; [exact R1|exact I|exact A1|exact N1|exact (at_new _)|rewrite B1, J; exact L|].
    eapply LKept; [exact R2|exact I|exact A2|exact N2|exact (at_new _)|rewrite B2, J; exact L|apply LLast; exact R2].
  - reflexivity.
  - exact D2.
  - unfold arrived, later_got. cbn [x_start x_kept x_steps flat_map i_steps i_idle map]. rewrite V1, V2, begin_buf. vm_compute. reflexivity.
  - unfold FlagsRead, ends. cbn [x_kept x_end map app i_end snd]. constructor; [exact F1|constructor; [exact F2|constructor; [exact F2|constructor]]].
  - exists w1, (rec_from r_head 0). split; [reflexivity|]. split; [exact Rc1|vm_compute; reflexivity].
  - exists w2, (rec_from r_post 5). split; [reflexivity|]. split; [exact Rc2|vm_compute; reflexivity].
  - exists w2, (rec_from r_post 5). split; [reflexivity|]. split; [exact Rc2|vm_compute; reflexivity].
Qed.

(** ** The fourth *)
Import NgxPartialWit.
Definition gone' (v : point) : nat := match v with Unread => 0 | InHeader => 20 | InBody => np' - 3 | WholeRead => np' end.
(** What arrives while HAProxy waits for a request, and after. *)
Definition idle (v : point) : bytes := match v with Unread | InHeader => firstn 11 (skipn 9 (ser q_post)) | _ => firstn (np' - 12) (skipn 9 (ser q_post)) end.
Definition later (v : point) : bytes := match v with WholeRead => skipn (np' - 3) (ser q_post) | _ => [] end.
Lemma fourth v : exists tr w, DStar unit Q1 (no_undo unit) 1024 (from (nine ++ idle v)) tr (LOut, w) /\ d_recvd unit tr = later v /\ d_stat unit w = DGo /\ HapPartial.seen w = gone' v.
Proof.
  destruct v; cbn [idle later gone']; match goal with |- context [from ?B] => pose proof (StStart unit Q1 (no_undo unit) 1024 (from B)) as R end; calc R.
  - do 2 eexists. split; [exact (stream_star _ _ _ _ _ _ _ _ R)|]. repeat split; vm_compute; reflexivity.
  - enter_s R. wait_s R. leave_s R. do 2 eexists. split; [exact (stream_star _ _ _ _ _ _ _ _ R)|]. repeat split; vm_compute; reflexivity.
  - enter_s R. head_s R (length (ser q_post) - 5) MData 17%N 5%N q_post (req_fields q_post). data_s R 2. leave_s R. do 2 eexists. split; [exact (stream_star _ _ _ _ _ _ _ _ R)|]. repeat split; vm_compute; reflexivity.
  - enter_s R. head_s R (length (ser q_post) - 5) MData 17%N 5%N q_post (req_fields q_post). data_s R 2. leave_s R.
    match type of R with Stream _ _ _ ?cap _ _ (_, ?w) _ => step_s R (XFwd unit Q1 (no_undo unit) cap w (skipn (np' - 3) (ser q_post)) (skipn (np' - 3) (ser q_post)) [] eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) ltac:(vm_compute; reflexivity) (or_intror eq_refl) ltac:(vm_compute; discriminate)) end.
    do 2 eexists. split; [exact (stream_star _ _ _ _ _ _ _ _ R)|]. repeat split; vm_compute; reflexivity.
Qed.
Definition h0 : nat := Eval vm_compute in length (xs (map ser qs4)).
Definition hap_at (v : option point) : option (nat * nat) := match v with None | Some Unread => None | Some v => Some (h0, h0 + gone' v) end.
(** [r]: received since the third request was read. *)
Theorem hap_fourth f v : Front3 f -> exists r nw, HapPartial.Ahead unit top CF kf 1024 f r nw /\ (exists z, xs (map ser qs4 ++ [ser q_post]) = arrived unit f ++ r ++ z) /\
  (match v with None => nw = None | Some _ => nw <> None end) /\ HapPartial.hap_ip unit f nw = hap_at v.
Proof.
  intros [_ _ _ Lo D Ga _ _ _ _]. destruct v as [v|].
  - destruct (fourth v) as (tr & w & R & V & G & S). exists (idle v ++ later v), (Some w). pose proof (at_done _ _ _ D) as A.
    assert (N : Next 1024 (c_of (snd (x_end f))) (idle v) false (c_new (nine ++ idle v))).
    { apply (next_done _ _ _ _ D); [destruct v; vm_compute; discriminate|apply Nat.leb_le; destruct v; vm_compute; reflexivity|destruct v; intros (z & E); discriminate E]. }
    split; [rewrite <- V; eapply HapPartial.AhSome; [exact Lo|exact A|exact N|exact (at_new _)|pose proof D as (_ & _ & _ & _ & _ & -> & _); apply Nat.leb_le; destruct v; vm_compute; reflexivity|exact R|exact G]|].
    split; [rewrite Ga; exists (match v with Unread | InHeader => skipn 20 (ser q_post) | InBody => skipn (np' - 3) (ser q_post) | WholeRead => [] end); destruct v; vm_compute; reflexivity|]. split; [discriminate|].
    unfold HapPartial.hap_ip. rewrite S, Ga. unfold LifeHS.left. pose proof D as (_ & _ & _ & _ & _ & Bu & _). rewrite Lo, Bu. destruct v; vm_compute; reflexivity.
  - exists [], None. split; [apply HapPartial.AhNone; left; reflexivity|]. split; [rewrite Ga; exists (skipn 9 (ser q_post)); vm_compute; reflexivity|]. split; reflexivity.
Qed.
