(** * IV1061 (file DeltaChunkWit): a chunked request on its way through both
      programs

    One history of the wider runs ([DeltaChunkSafe.Cwide]).  The client writes
    the head of a chunked request and a chunk of five octets.  HAProxy reads
    it and begins to pass it on, before the end is known to any program.

    - [comes_in]: the state in the middle.  HAProxy has made 78 octets for
      nginx, 76 were sent, 74 have come, and nginx has taken up 72, which end
      inside the chunk;
    - [goes_whole]: from there the client writes the last chunk, HAProxy
      passes it on, and nginx reads the request whole, 83 octets;
    - [goes_cut]: or HAProxy gives it up.  The 78 octets are still sent after
      that, and then the direction is closed.  The two moments differ;
    - [both_ways]: with what SD 2.0 is told of the three.  In the middle the
      request is open, and no length of it is a fact ([no_length]).  At the
      end it is over at 83, or cut at 78.  There is no desync.

    The header parser is [DeltaAnyStage.CM], the one of IV-XIV-B's witness.
    Runs of function models: no octet was sent to a real program.  No
    axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RResp5 RField5.
From FvHttp Require SNTarget.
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
From IVLife Require HapPartial NgxPartial HapStops.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed HccFeedWit NgxLate NgxLateRun NgxLateNext HccLate HccLateWit.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HccEarlyWit HccEarlyTwo NgxOctets HapNums NgxPlace HapWire HccWhose.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccEarlyRun HccOctets HccXLess HccXSeen.
From FvHttp Require Import HFOctets XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView HFUri HFConnEx Exec.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope nat_scope.
From IVLife Require Import HccXRun HccXLook HccXSafe HccPlainRun.
From IVLife Require Import HccXSafeWit HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst HccTwoSafe.
From FvHttp Require Import XTwo.
From IVLife Require Import HccTwoWit.
From FvHttp Require Import HFContext HFServerRead HFConn HFClientConn HFServerConn HFXRun HFXInst QAFrame QAPace.
From IVLife Require Import NgxShut RplyLook RplyPlus.
From IVDelta Require DeltaTexts DeltaUp DeltaDown DeltaBoth DeltaReply.
From IVLife Require Import RplyPart RplyCli RplyStream.
From FvHttp Require TRCommon TRDesync TRUnits.
From IVLife Require Import RplyPart RplyStream.
From IVDelta Require Import DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyState DeltaAnyTab DeltaAnyRefuse DeltaAnySafe DeltaAnyAll DeltaAnyOld DeltaAnyStage DeltaAnyRun.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation QM := (quiet_stages unit top CM).
Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation Sst := (Sst unit).
Local Abbreviation ErunM := (egrun unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 []).
Import String.StringSyntax.
From FvHapBridge Require IVHapCand.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
Import IVHapCand.
From FvHttp Require PCHapStage.
Local Abbreviation PLRUN := (plrun unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 [] rstrict []).
Local Abbreviation HERE := (DeltaAnyState.Here unit 1024 hd2).
Local Abbreviation hs t := (h_s unit (t_e unit t)).
From IVDelta Require Import DeltaPend DeltaPendTab DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead DeltaChunkRun DeltaChunkSafe.
From IVDelta Require DeltaPendWit DeltaChunkWitNgx.
From FvHapBridge Require IVHapCand.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
Import IVHapCand.
Local Abbreviation b := String.list_byte_of_string.
Local Abbreviation crlf := DeltaPendWit.crlf.
Local Abbreviation p_head := DeltaPendWit.p_head.
Local Abbreviation p_one := DeltaPendWit.p_one.
Local Abbreviation e_now := DeltaPendWit.e_now.
Local Abbreviation DS := (DStep unit QM (no_undo unit) 1024).

(** ** HAProxy's reader, with [CM] *)
Lemma body_callM w t ev q : BodyRun (whole unit QM tt) (d_view unit w t) ev q ->
  q_err q = None -> BStop (whole unit QM tt) q -> length (b_used ev) <> 0 \/ t <> 0 ->
  BodyCall unit QM 1024 w t (RdOk (length (b_used ev))) ev
    (set_body unit w (q_state q) (q_curr q) (q_body q) (d_data unit w ++ b_pay ev) (d_buf unit w)).
Proof.
  intros R E S N. exists q. split; [exact R|]. split; [reflexivity|]. split.
  { destruct R as (_ & _ & _ & Eb & _). cbn [q_buf d_view] in Eb. cbn [d_buf set_body].
    rewrite Nat.add_comm, <- skipn_skipn, Eb, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  split; [exists (d_data unit w ++ b_pay ev); split; reflexivity|]. split; [exact E|]. split; [reflexivity|]. split; [left; exact S|]. intros (Z & Z' & _). destruct N; contradiction.
Qed.
(** From a state on, while there is no request that the model of before takes. *)
Inductive DFrom (x0 : dloc * dst unit) : list (dev unit) -> dloc * dst unit -> Prop :=
| DF0 : DFrom x0 [] x0
| DFS tr x e y : DFrom x0 tr x -> DS x e y -> so_far unit (snd y) = None -> DFrom x0 (tr ++ [e]) y.
Ltac step_ R s := let R' := fresh in pose proof (DFS _ _ _ _ _ R s ltac:(vm_compute; reflexivity)) as R'; clear R; rename R' into R;
  match type of R with DFrom ?x0 ?tr (?o, ?w) =>
    let o1 := eval vm_compute in o in let w1 := eval vm_compute in w in
    let E := fresh in assert (E : (o, w) = (o1, w1)) by (vm_compute; reflexivity); let R2 := fresh in pose proof (eq_ind (o, w) (fun x => DFrom x0 tr x) R (o1, w1) E) as R2; clear R E; rename R2 into R; cbv beta in R end.
Ltac enterM R := let S := fresh in match type of R with DFrom _ _ (_, ?w) => pose proof (XEnter unit QM (no_undo unit) 1024 w eq_refl) as S; step_ R S; clear S end.
Ltac leaveM R := let S := fresh in match type of R with DFrom _ _ (LLeave ?t ?c, ?w) => pose proof (XLeave unit QM (no_undo unit) 1024 w t c ltac:(discriminate)) as S; step_ R S; clear S end.
Ltac recvM R d := let S := fresh in match type of R with DFrom _ _ (_, ?w) => pose proof (XRecv unit QM (no_undo unit) 1024 w d (or_introl eq_refl) eq_refl ltac:(discriminate) ltac:(le_c)) as S; step_ R S; clear S end.
Ltac finM R := let S := fresh in match type of R with DFrom _ _ (LLoop ?t, ?w) => pose proof (XDone unit QM (no_undo unit) 1024 w t eq_refl) as S; step_ R S; clear S end; leaveM R.
Ltac headM R n st fl len q := let S := fresh in let H := fresh in
  match type of R with DFrom _ _ (LLoop ?t, ?w) =>
    assert (H : is_call unit QM (d_sv unit 0 w) (skipn t (d_buf unit w)) (InDone unit n st fl len (HLine (req_method q) (req_target q) (b "HTTP/1.1")) (req_fields q) (skipn t (d_buf unit w))))
      by (split; [split; [split; [vm_compute; reflexivity|vm_compute; repeat split; reflexivity]|reflexivity]|exact Logic.I]);
    pose proof (XHead unit QM (no_undo unit) 1024 w t 0 _ _ _ _ _ _ _ eq_refl ltac:(discriminate) H) as S; step_ R S; clear S H end.
Ltac bodyM R tac := let S := fresh in let Q := fresh in
  match type of R with DFrom _ _ (LLoop ?t, ?w) =>
    eassert (Q : BodyRun (whole unit QM tt) (d_view unit w t) _ _) by tac;
    pose proof (body_callM w t _ _ Q eq_refl ltac:(first [left; apply wait_empty; [reflexivity|reflexivity|left; reflexivity]|right; right; left; reflexivity]) ltac:(left; vm_compute; discriminate)) as S;
    apply (XBody unit QM (no_undo unit) 1024 w t) in S; [|left; reflexivity]; step_ R S; clear S Q end.
Ltac trailerM R := let S := fresh in
  match type of R with DFrom _ _ (LLoop ?t, ?w) =>
    pose proof (XTlr unit QM (no_undo unit) 1024 w t 2 [] eq_refl ltac:(discriminate) ltac:(vm_compute; split; reflexivity)) as S; step_ R S; clear S end.
Definition fl_c : N := Eval vm_compute in N.lor F_CHNK (all_bits p_one).
Local Abbreviation x_b := (LOut, begin unit QM false p_one).
(** The first chunk was read, and then the last one. *)
Definition l_c : hline := Eval vm_compute in HLine (b "POST") (b "/form") (b "HTTP/1.1").
Definition w_part : dst unit := DSt unit [] MSize 68 tt fl_c 0 5 (Some l_c) (req_fields DeltaPendWit.q_chunked) (b "hello") [] true false DGo.
Definition w_all : dst unit := DSt unit [] MDone 68 tt fl_c 0 5 (Some l_c) (req_fields DeltaPendWit.q_chunked) (b "hello") [] true false DBlk.
Theorem reads_part : exists tr, DFrom x_b tr (LOut, w_part) /\ d_recvd unit tr = [].
Proof.
  pose proof (DF0 x_b) as R. change (DFrom x_b [] (LOut, set_buf unit (dst0 unit QM) p_one)) in R. enterM R. headM R (length p_head) MSize fl_c 0%N DeltaPendWit.q_chunked.
  bodyM R ltac:(eapply br_app; [DeltaPendWit.size_ 3%Z 5%N|eapply br_app; [DeltaPendWit.data_ 5|DeltaPendWit.crlf_]]). leaveM R.
  eexists. split; [exact R|vm_compute; reflexivity].
Qed.
Theorem reads_all : exists tr, DFrom (LOut, w_part) tr (LOut, w_all) /\ d_recvd unit tr = e_now.
Proof.
  pose proof (DF0 (LOut, w_part)) as R. match type of R with DFrom _ _ (_, ?w) => let w1 := eval vm_compute in w in change (DFrom (LOut, w_part) [] (LOut, w1)) in R end.
  recvM R e_now. enterM R. bodyM R ltac:(DeltaPendWit.size_ 3%Z 0%N). trailerM R. finM R.
  eexists. split; [exact R|vm_compute; reflexivity].
Qed.

(** ** The run of HAProxy and nginx below it: nginx has got nothing yet *)
Definition pq (c : bytes) (tr : list (dev unit)) (x : dloc * dst unit) : plus unit :=
  Pl unit (T2 unit (HccEarly.Est unit c (Sst (Fr unit (begin unit QM false p_one) [] (begin unit QM false p_one) tr x) q0) l0 [] x0) n0 cli0) 0 false 0 false 0 false.
Definition pp (tr : list (dev unit)) : dloc * dst unit -> plus unit := pq (p_one ++ d_recvd unit tr) tr.
Local Abbreviation PL := (plrun unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager p_one [] rstrict []).
Local Abbreviation PS := (RplyPlus.pstep unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager p_one [] rstrict []).
Local Abbreviation CST := (cstp unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager p_one [] rstrict).
Local Abbreviation CRUN := (crun_ unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager p_one [] rstrict).
Local Abbreviation CWIDE := (Cwide unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager p_one [] rstrict).
Local Abbreviation HEREc := (Here_c unit 1024 p_one).
Local Abbreviation C_ch := (C_ch unit).
Local Abbreviation C_run := (C_run unit).
Lemma rcv_more tr e : p_one ++ d_recvd unit (tr ++ [e]) = (p_one ++ d_recvd unit tr) ++ dev_recv unit e.
Proof. unfold d_recvd. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. apply app_assoc. Qed.
Lemma pq_writes c z tr x : PS (pq c tr x) (pq (c ++ z) tr x).
Proof.
  refine (PStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (T2 unit (HccEarly.Est unit (c ++ z) _ l0 [] x0) n0 cli0) 0 false 0 false 0 false _ _ _ _); [|apply le_0_n|apply le_0_n|apply le_0_n].
  refine (TProg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HccEarly.Est unit c _ l0 [] x0) (HccEarly.Est unit (c ++ z) _ l0 [] x0) n0 cli0 _).
  exact (EClient _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z Logic.I).
Qed.
Lemma pq_reads tr x e y : DS x e y -> PS (pq (p_one ++ d_recvd unit (tr ++ [e])) tr x) (pp (tr ++ [e]) y).
Proof.
  intros S. set (c1 := p_one ++ d_recvd unit (tr ++ [e])). set (s := Sst (Fr unit (begin unit QM false p_one) [] (begin unit QM false p_one) tr x) q0).
  refine (PStep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (T2 unit (HccEarly.Est unit c1 s l0 [] x0) n0 cli0) (T2 unit (HccEarly.Est unit c1 _ l0 [] x0) n0 cli0) 0 false 0 false 0 false _ _ _ _); [|apply le_0_n|apply le_0_n|apply le_0_n].
  refine (TProg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HccEarly.Est unit c1 s l0 [] x0) (HccEarly.Est unit c1 _ l0 [] x0) n0 cli0 _).
  apply EHap; [exact (CQuiet unit QM kf 1024 (Fr unit (begin unit QM false p_one) [] (begin unit QM false p_one) tr x) q0 l0 e y S (or_introl eq_refl))| |exists []; reflexivity].
  exists []. rewrite app_nil_r. reflexivity.
Qed.
Lemma pp_run tr x : DFrom x_b tr x -> PL (pp tr x).
Proof.
  induction 1 as [|tr x e y _ IH S _]; [exact (PL0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)|].
  eapply PLS; [|exact (pq_reads tr x e y S)]. rewrite rcv_more. eapply PLS; [exact IH|apply pq_writes].
Qed.
Lemma pq_here c tr x : so_far unit (snd x) = None -> DeltaAnyState.Here unit 1024 p_one (pl_t unit (pq c tr x)).
Proof.
  intros N. split.
  - le_c.
  - intros w0 h I Q. cbn in I. destruct I as [<-|[]]. unfold HapFeed.cur in Q. cbn in Q. rewrite N in Q. discriminate Q.
  - intros Q. discriminate Q.
  - vm_compute. discriminate.
  - intros o Eo. discriminate Eo.
  - intros y [].
Qed.

(** ** A history goes on *)
Definition Ext (h : nat -> chst unit) (M : nat) (h' : nat -> chst unit) (M' : nat) : Prop := M <= M' /\ CWIDE h' M' /\ forall k, k <= M -> h' k = h k.
Lemma ext_trans h M h1 M1 h2 M2 : Ext h M h1 M1 -> Ext h1 M1 h2 M2 -> Ext h M h2 M2.
Proof. intros (L & _ & E) (L' & W & E'). split; [lia|]. split; [exact W|]. intros k Lk. rewrite E' by lia. apply E. exact Lk. Qed.
Lemma ext_one h M c : CWIDE h M -> CST (h M) c -> HEREc c -> exists h', Ext h M h' (S M) /\ h' (S M) = c.
Proof.
  intros [W1 W2 W3] Sp H. exists (fun k => if k <=? M then h k else c). assert (N : (S M <=? M) = false) by (apply Nat.leb_gt; lia). split; [|rewrite N; reflexivity]. split; [lia|]. split.
  - constructor.
    + exact W1.
    + intros k Lk. destruct (Nat.leb_spec k M); [|lia]. destruct (Nat.leb_spec (S k) M); [apply W2; lia|]. replace k with M by lia. exact Sp.
    + intros k Lk. destruct (Nat.leb_spec k M); [apply W3; assumption|exact H].
  - intros k Lk. destruct (Nat.leb_spec k M); [reflexivity|lia].
Qed.
Lemma ext_under h M tr x tr' y w : CWIDE h M -> h M = C_ch (pp tr x) w -> Fit_r (ch_r w) -> NgxHF.Short (ch_text w) -> so_far unit (snd x) = None -> DFrom x tr' y -> exists h' M', Ext h M h' M' /\ h' M' = C_ch (pp (tr ++ tr') y) w.
Proof.
  intros W E F Sh Nx R. enough (X : so_far unit (snd y) = None /\ exists h' M', Ext h M h' M' /\ h' M' = C_ch (pp (tr ++ tr') y) w) by exact (proj2 X).
  induction R as [|tr' y e z _ (Ny & h1 & M1 & X1 & E1) S Nz].
  - split; [exact Nx|]. exists h, M. rewrite app_nil_r. split; [|exact E]. split; [lia|]. split; [exact W|reflexivity].
  - split; [exact Nz|]. destruct (ext_one h1 M1 (C_ch (pq (p_one ++ d_recvd unit ((tr ++ tr') ++ [e])) (tr ++ tr') y) w) (proj1 (proj2 X1))) as (h2 & X2 & E2).
    { rewrite E1. rewrite rcv_more. apply CS_under; [apply pq_writes|repeat split]. }
    { split; [exact (pq_here _ _ _ Ny)|split; [exact F|exact Sh]]. }
    destruct (ext_one h2 (Datatypes.S M1) (C_ch (pp ((tr ++ tr') ++ [e]) z) w) (proj1 (proj2 X2))) as (h3 & X3 & E3).
    { rewrite E2. apply CS_under; [apply pq_reads; exact S|repeat split]. }
    { split; [exact (pq_here _ _ _ Nz)|split; [exact F|exact Sh]]. }
    exists h3, (Datatypes.S (Datatypes.S M1)). rewrite app_assoc. split; [exact (ext_trans _ _ _ _ _ _ X1 (ext_trans _ _ _ _ _ _ X2 X3))|exact E3].
Qed.

(** ** The request at HAProxy *)
Definition r_c : hrec := rec_now unit w_part l_c.
Definition o_five : bytes := Eval vm_compute in b "5" ++ crlf.
Definition o_part : bytes := Eval vm_compute in (o_five ++ b "hello") ++ crlf.
Definition o_all : bytes := Eval vm_compute in (o_part ++ b "0" ++ crlf) ++ crlf.
(** Seen by nginx: the head, the size and one octet of the five.  The next
    are on the way, and the end of the chunk is still in HAProxy's buffer. *)
Definition c_mid : ch := Ch phi0 r_c o_part (b "hello") [] XSize 76 74 72 false false false.
Definition c_done : ch := Ch phi0 r_c o_all (b "hello") [] DeltaChunkOut.XDone 83 83 83 true false false.
(** Given up; what was made was still sent, and then no more. *)
Definition c_cut : ch := Ch phi0 r_c o_part (b "hello") [] XSize 78 74 72 false true true.
Lemma text_all : ch_text c_done = DeltaChunkWitNgx.hello_text. Proof. vm_compute. reflexivity. Qed.
Lemma fit_c : Fit_r r_c. Proof. split; [|split]; vm_compute; reflexivity. Qed.
Lemma dom_c : chunk_dom r_c = true /\ HapHtx.refused r_c = false. Proof. split; vm_compute; reflexivity. Qed.
Ltac on_ W E s := let h' := fresh "h" in let X := fresh "X" in let E' := fresh "E" in
  destruct (ext_one _ _ _ W ltac:(rewrite E; s) ltac:(split; [apply pq_here; vm_compute; reflexivity|split; [exact fit_c|vm_compute; discriminate]])) as (h' & X & E').
Theorem comes_in : exists h M tr, CWIDE h M /\ h M = C_ch (pp tr (LOut, w_part)) c_mid /\ d_recvd unit tr = [].
Proof.
  destruct reads_part as (tr & R & Er). pose proof (pp_run _ _ R) as Pr. set (p := pp tr (LOut, w_part)) in *.
  assert (W : CWIDE (fun _ => C_run (W_run unit (Whole unit p))) 0).
  { constructor; [|intros k Lk; lia|intros k _; apply pq_here; vm_compute; reflexivity].
    pose proof (runs_wide _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (waits_too _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pr)) as Q.
    clear -Q. induction Q as [|w w' _ IH S]; [apply CR_0|eapply CR_S; [exact IH|apply CS_run; exact S]]. }
  set (h0 := fun _ : nat => C_run (W_run unit (Whole unit p))) in *. assert (E0 : h0 0 = C_run (W_run unit (Whole unit p))) by reflexivity.
  on_ W E0 ltac:(eapply (CS_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p phi0 r_c); do 7 (split; [reflexivity|]); split; [repeat split|]; split; [intros k Q; discriminate Q|]; exists l_c; split; [reflexivity|]; split; [reflexivity|]; exact dom_c).
  assert (Gd : forall d s, s = XSize \/ s = XOct 5 \/ s = XCr -> Front_of d (b "hello") -> Given unit (HapFeed.cur unit (s_f unit (h_s unit (t_e unit (pl_t unit p))))) d [] s).
  { intros d s Hs Hd. split; [exact Hd|]. split; [exists []; reflexivity|]. split; intros Q; destruct Hs as [->|[-> | ->]]; try discriminate Q; destruct Q; discriminate. }
  on_ (proj1 (proj2 X)) E ltac:(apply (CS_make _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p (ch0 phi0 r_c) o_five [] [] (XOct 5));
    [apply (C_size (b "5") 5); [discriminate|vm_compute; repeat constructor|reflexivity|lia]|apply Gd; [auto|eexists; reflexivity]|reflexivity|reflexivity]).
  on_ (proj1 (proj2 X0)) E1 ltac:(apply (CS_make _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ (b "hello") (b "hello") [] XCr);
    [apply (C_oct (b "hello") 5); [discriminate|le_c]|apply Gd; [auto|exists []; reflexivity]|reflexivity|reflexivity]).
  on_ (proj1 (proj2 X1)) E2 ltac:(apply (CS_make _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ crlf [] [] XSize); [exact C_cr|apply Gd; [auto|exists []; reflexivity]|reflexivity|reflexivity]).
  on_ (proj1 (proj2 X2)) E3 ltac:(apply (CS_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ 76); [split; le_c|reflexivity]).
  on_ (proj1 (proj2 X3)) E4 ltac:(apply (CS_come _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ 74); split; le_c).
  on_ (proj1 (proj2 X4)) E5 ltac:(apply (CS_see _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ 72); [split; le_c|reflexivity]).
  exists h6, 7, tr. split; [exact (proj1 (proj2 X5))|]. split; [exact E6|exact Er].
Qed.
(** The client writes the end of it: nginx reads it whole. *)
Theorem goes_whole h M tr : CWIDE h M -> h M = C_ch (pp tr (LOut, w_part)) c_mid -> exists h' M' tr', Ext h M h' M' /\ h' M' = C_ch (pp (tr ++ tr') (LOut, w_all)) c_done /\ d_recvd unit tr' = e_now.
Proof.
  intros W E. destruct reads_all as (tr' & R & Er). destruct (ext_under h M tr _ tr' _ c_mid W E fit_c ltac:(vm_compute; discriminate) ltac:(vm_compute; reflexivity) R) as (h0 & M0 & X & E0). set (p := pp (tr ++ tr') (LOut, w_all)) in *.
  assert (Gd : forall s, s = DeltaChunkOut.XTlr \/ s = DeltaChunkOut.XDone -> Given unit (HapFeed.cur unit (s_f unit (h_s unit (t_e unit (pl_t unit p))))) (b "hello") [] s).
  { intros s Hs. split; [exists []; reflexivity|]. split; [exists []; reflexivity|]. split; intros _; [split; reflexivity|reflexivity]. }
  on_ (proj1 (proj2 X)) E0 ltac:(apply (CS_make _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ (x30 :: crlf) [] [] DeltaChunkOut.XTlr); [exact C_zero|apply Gd; auto|reflexivity|reflexivity]).
  on_ (proj1 (proj2 X0)) E1 ltac:(apply (CS_make _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ crlf [] [] DeltaChunkOut.XDone); [exact C_over|apply Gd; auto|reflexivity|reflexivity]).
  on_ (proj1 (proj2 X1)) E2 ltac:(apply (CS_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ 83); [split; le_c|reflexivity]).
  on_ (proj1 (proj2 X2)) E3 ltac:(apply (CS_come _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ 83); split; le_c).
  on_ (proj1 (proj2 X3)) E4 ltac:(apply (CS_see _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ 83); [split; le_c|reflexivity]).
  on_ (proj1 (proj2 X4)) E5 ltac:(apply CS_took; [reflexivity|]; destruct DeltaChunkWitNgx.hello_taken as (a & A); exists a; do 2 eexists; exact A).
  exists h6, (6 + M0), tr'. split; [|split; [exact E6|exact Er]].
  exact (ext_trans _ _ _ _ _ _ X (ext_trans _ _ _ _ _ _ X0 (ext_trans _ _ _ _ _ _ X1 (ext_trans _ _ _ _ _ _ X2 (ext_trans _ _ _ _ _ _ X3 (ext_trans _ _ _ _ _ _ X4 X5)))))).
Qed.
(** HAProxy gives it up.  What it had made is still sent, and then the
    direction is closed. *)
Theorem goes_cut h M tr : CWIDE h M -> h M = C_ch (pp tr (LOut, w_part)) c_mid -> exists h' M', Ext h M h' M' /\ h' M' = C_ch (pp tr (LOut, w_part)) c_cut.
Proof.
  intros W E. set (p := pp tr (LOut, w_part)) in *.
  on_ W E ltac:(apply CS_up). on_ (proj1 (proj2 X)) E0 ltac:(apply (CS_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ 78); [split; le_c|reflexivity]).
  on_ (proj1 (proj2 X0)) E1 ltac:(apply CS_shut). exists h2, (3 + M). split; [|exact E2]. exact (ext_trans _ _ _ _ _ _ X (ext_trans _ _ _ _ _ _ X0 X1)).
Qed.

(** ** What SD 2.0 is told *)
From IVDelta Require Import DeltaFact DeltaLaid DeltaFactTR DeltaCore DeltaHalf DeltaGiveUp DeltaTable DeltaPend DeltaPendTab.
Local Abbreviation FACT := (C_facts unit p_one).
Local Abbreviation DEED := (C_deeds unit p_one).
Local Abbreviation TOOK := (C_took unit p_one).
Local Abbreviation UNSENT := (C_unsent unit p_one).
Local Abbreviation line := (DeltaFact.Back, HFXOctets.ToServer).
Local Ltac facts := first [eassumption|exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact ok1|exact asks_same|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => False_ind _ X)].
Lemma no_desync h M : CWIDE h M -> ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M).
Proof. intros W. eapply chunk_no_desync; [..|exact W]; facts. Qed.
Lemma laid h M : CWIDE h M -> Laid_g (FACT h M) M.
Proof. intros W. eapply c_laid; [..|exact W]; facts. Qed.
Section AT.
Variables (h : nat -> chst unit) (M k : nat) (tr : list (dev unit)) (x : dloc * dst unit).
Hypotheses (W : CWIDE h M) (Lk : k <= M).
Local Abbreviation p := (pp tr x).
Lemma under_at w : h k = C_ch p w -> ch_s w <> DeltaChunkOut.XDone -> 0 < ch_out w -> FACT h M k (Under (Pend DeltaFact.Back 0 0 (length (ch_text w)) (ch_up w))).
Proof.
  intros E N L. split; [exact Lk|]. rewrite E. cbn [way_c pn_c pn_no pn_at pn_len pn_up tab_c a_us]. unfold of_text, ended, DeltaPendTab.base. cbn [tab_c a_us]. unfold of_text, ended.
  destruct (Nat.eqb_spec (ch_out w) 0) as [Q|_]; [lia|]. destruct (ch_s w); try (split; [reflexivity|split; reflexivity]). destruct (N eq_refl).
Qed.
Lemma sent_at w : h k = C_ch p w -> old (FACT h M) k (FSent DeltaFact.Back HFXOctets.ToServer (firstn (ch_out w) (ch_text w))).
Proof. intros E. split; [exact Lk|]. apply tsent. rewrite E. reflexivity. Qed.
Lemma part_at w : h k = C_ch p w -> ch_rd w = false -> 0 < ch_see w -> c_part unit h M k DeltaFact.Back HFXOctets.ToServer 0 0 (ch_see w).
Proof. intros E R L. split; [exact Lk|]. right. exists p, w. repeat split; assumption. Qed.
Lemma put_at w : h k = C_ch p w -> ch_s w <> DeltaChunkOut.XDone -> 0 < ch_out w -> DEED h M (TRDesync.Put line 0 (Nat.min (length (ch_text w)) (length (firstn (ch_out w) (ch_text w)))) (if ch_up w then TRDesync.Cut else TRDesync.Open_)).
Proof. intros E N L. split; [exact (DG_put _ _ _ _ _ _ _ _ _ _ (under_at w E N L) (sent_at w E))|]. intros Q; discriminate Q. Qed.
Lemma got_at w : h k = C_ch p w -> ch_rd w = false -> 0 < ch_see w -> DEED h M (TRDesync.Got line 0 (ch_see w) false).
Proof. intros E R L. split; [apply DG_old, DA_did; exact (DH_got _ _ _ _ _ _ _ _ (part_at w E R L))|]. intros Q; exact Q. Qed.
End AT.

(** ** One history, and its two ways on *)
(** While the request is under way, its length is not told. *)
Lemma no_length h M k tr x w : CWIDE h M -> k <= M -> h k = C_ch (pp tr x) w -> ch_s w <> DeltaChunkOut.XDone -> forall n, ~ old (FACT h M) k (FPut DeltaFact.Back 0 0 n).
Proof. intros W Lk E N n (_ & Q). apply tput in Q as (u & Eu & _). rewrite E in Eu. cbn [tab_c a_us] in Eu. unfold of_text, ended in Eu. destruct (ch_s w); try discriminate Eu. destruct (N eq_refl). Qed.
Theorem both_ways : exists h M tr, CWIDE h M /\ h M = C_ch (pp tr (LOut, w_part)) c_mid /\ h_c unit (t_e unit (pl_t unit (pp tr (LOut, w_part)))) = p_one /\
  (* the end is not decided, and each of the three has got as far as another octet *)
  FACT h M M (Under (Pend DeltaFact.Back 0 0 78 false)) /\ (forall n, ~ old (FACT h M) M (FPut DeltaFact.Back 0 0 n)) /\
  DEED h M (TRDesync.Put line 0 76 TRDesync.Open_) /\ DEED h M (TRDesync.Got line 0 72 false) /\ ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M) /\
  (* the client writes the last chunk: nginx reads it whole *)
  (exists h' M' p', Ext h M h' M' /\ h' M' = C_ch p' c_done /\ h_c unit (t_e unit (pl_t unit p')) = p_one ++ e_now /\ FACT h' M' M (Under (Pend DeltaFact.Back 0 0 78 false)) /\ old (FACT h' M') M' (FPut DeltaFact.Back 0 0 83) /\
     DEED h' M' (TRDesync.Put line 0 83 TRDesync.Over) /\ DEED h' M' (TRDesync.Got line 0 83 true) /\ ~ TRUnits.Desync_u (DEED h' M') (TOOK h' M') (UNSENT h' M')) /\
  (* or HAProxy gives it up: nginx never has a request *)
  (exists h' M' p', Ext h M h' M' /\ h' M' = C_ch p' c_cut /\ FACT h' M' M (Under (Pend DeltaFact.Back 0 0 78 false)) /\ (forall k n, ~ old (FACT h' M') k (FPut DeltaFact.Back 0 0 n)) /\
     DEED h' M' (TRDesync.Put line 0 78 TRDesync.Cut) /\ DEED h' M' (TRDesync.Got line 0 72 false) /\ ~ TRUnits.Desync_u (DEED h' M') (TOOK h' M') (UNSENT h' M')).
Proof.
  destruct comes_in as (h & M & tr & W & E & Er). exists h, M, tr. split; [exact W|]. split; [exact E|]. split; [cbn; rewrite Er; reflexivity|].
  assert (Nm : ch_s c_mid <> DeltaChunkOut.XDone) by discriminate. assert (Nc : ch_s c_cut <> DeltaChunkOut.XDone) by discriminate.
  split; [exact (under_at h M M tr _ (le_n _) c_mid E Nm ltac:(cbn; lia))|]. split; [exact (no_length h M M tr _ c_mid W (le_n _) E Nm)|].
  split; [exact (put_at h M M tr _ (le_n _) c_mid E Nm ltac:(cbn; lia))|]. split; [exact (got_at h M M tr _ (le_n _) c_mid E eq_refl ltac:(cbn; lia))|]. split; [exact (no_desync h M W)|]. split.
  - destruct (goes_whole h M tr W E) as (h1 & M1 & tr1 & X & E1 & Er1). pose proof X as (Le & W1 & Same). exists h1, M1, (pp (tr ++ tr1) (LOut, w_all)). split; [exact X|]. split; [exact E1|].
    split; [cbn; unfold d_recvd in *; rewrite flat_map_app, Er, Er1; reflexivity|].
    split; [exact (under_at h1 M1 M tr _ Le c_mid (eq_trans (Same M (le_n _)) E) Nm ltac:(cbn; lia))|].
    assert (P : old (FACT h1 M1) M1 (FPut DeltaFact.Back 0 0 83)).
    { split; [apply le_n|]. apply tput. rewrite E1. exists (ch_text c_done). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. vm_compute. lia. }
    split; [exact P|]. split; [|split; [|exact (no_desync h1 M1 W1)]].
    + pose proof (D_put _ _ _ _ _ _ _ P (sent_at h1 M1 M1 _ _ (le_n _) c_done E1)) as D. split; [apply DG_old, DA_did, DH_did; exact D|intros Q; discriminate Q].
    + split; [|intros Q; exact Q]. apply DG_old, DA_did, DH_did. apply (D_took _ M1 _ 0). split; [apply le_n|]. apply (TF_view _ _ _ DeltaFact.Back). apply VF_took. rewrite E1. left. reflexivity.
  - destruct (goes_cut h M tr W E) as (h1 & M1 & X & E1). pose proof X as (Le & W1 & Same). exists h1, M1, (pp tr (LOut, w_part)). split; [exact X|]. split; [exact E1|].
    split; [exact (under_at h1 M1 M tr _ Le c_mid (eq_trans (Same M (le_n _)) E) Nm ltac:(cbn; lia))|]. split; [|split; [exact (put_at h1 M1 M1 tr _ (le_n _) c_cut E1 Nc ltac:(cbn; lia))|split; [exact (got_at h1 M1 M1 tr _ (le_n _) c_cut E1 eq_refl ltac:(cbn; lia))|exact (no_desync h1 M1 W1)]]].
    intros k n P. exact (lg_fix _ _ (laid h1 M1 W1) _ _ _ _ _ _ _ _ P (under_at h1 M1 M1 tr _ (le_n _) c_cut E1 Nc ltac:(cbn; lia))).
Qed.
