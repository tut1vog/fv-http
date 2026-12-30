(** * IV1042 (file DeltaAnyWit): a request forwarded, the next one refused

    A history of the new domain that is not in the old one.  On one
    connection the client writes a request, which HAProxy forwards and nginx
    answers, and then octets that are no request: a blank stands between a
    field name and the colon.  HAProxy's parser refuses them, HAProxy writes
    400 and closes.

    - [refused_there]: the run up to the refusal, and all that
      [DeltaAnyState.Here] asks of its state;
    - [refused_run]: the history, with what each program has got at its end.
      nginx has got no octet of what was refused;
    - [refused_deeds]: what SD 2.0 is told: the response of HAProxy's own was
      made for the request that it did not read, it is passed on from no
      response of nginx, and there is no desync;
    - [old_never]: in the old domain HAProxy refuses in no state.

    Where in the octets the parser stops (here 20) is left open by its model,
    and so is the text of the refusal ([r400] is the one that HAProxy has by
    default).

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
Local Abbreviation QF := (quiet_stages unit top CF).
Local Abbreviation QM := (quiet_stages unit top CM).
Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation Sst := (Sst unit).
Local Abbreviation Est := (Est unit).
Local Abbreviation had := (had unit hd2).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Abbreviation Xs := (xstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 true).
Local Abbreviation SCENE := (Scene unit 1024 hd2 QS []).

Local Abbreviation ErunM := (egrun unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 []).

(** ** What HAProxy refuses *)
Import String.StringSyntax.
Definition crlf : bytes := [Byte.x0d; Byte.x0a].
(** A blank between the name of a field and the colon (RFC 9112, 5.1). *)
Definition bad : bytes := Eval vm_compute in String.list_byte_of_string "GET / HTTP/1.1" ++ crlf ++ String.list_byte_of_string "Host : a.example" ++ crlf ++ crlf.
(** HAProxy's text for a request that it cannot read. *)
Definition r400 : bytes := Eval vm_compute in String.list_byte_of_string "HTTP/1.1 400 Bad request" ++ crlf ++ String.list_byte_of_string "Content-length: 90" ++ crlf ++
  String.list_byte_of_string "Cache-Control: no-cache" ++ crlf ++ String.list_byte_of_string "Connection: close" ++ crlf ++ String.list_byte_of_string "Content-Type: text/html" ++ crlf ++ crlf ++
  String.list_byte_of_string "<html><body><h1>400 Bad request</h1>" ++ [Byte.x0a] ++ String.list_byte_of_string "Your browser sent an invalid request." ++ [Byte.x0a] ++ String.list_byte_of_string "</body></html>" ++ [Byte.x0a].
From FvHapBridge Require IVHapCand.
From FvHttp Require PCHapStage.
Lemma bad_refused : PCHapStage.head_dec bad = PCHapStage.HdErr. Proof. vm_compute. reflexivity. Qed.
Local Abbreviation PLRUN := (plrun unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 [] rstrict []).
Local Abbreviation HERE := (DeltaAnyState.Here unit 1024 hd2).
Local Abbreviation WIDE := (Wide unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 [] rstrict).
Local Abbreviation WSTEP := (wstep unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 [] rstrict).
Local Abbreviation hs t := (h_s unit (t_e unit t)).
Local Transparent V5.
Lemma v5_is : l_W (snd V5) = [(Ev 0 false (0, 25), Some 0); (Ev 0 true (25, 120), Some 1)] /\ b_sent (p_back (q_p (fst V5))) = t_exp /\ p_out (q_p (fst V5)) = outA /\ p_in (q_p (fst V5)) = i2 /\ map (whole_text []) (b_log (p_back (q_p (fst V5)))) = [t_exp] /\ length outA = 120 /\ length (l_R (snd V5)) = 2.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
Local Opaque V5.
(** HAProxy takes up the next request, and its parser refuses it. *)
Local Abbreviation b0 := (begin unit QF false hd2).
Local Abbreviation bN := (begin unit QM false bad).
Local Abbreviation wB := (set_stat unit bN (HapDemux.DRefuse (MHdr 0) 20)).
Section REFUSE.
Variables (q : qst) (l : lst) (ftr : list (dev unit)) (wC : dst unit).
Definition g1 : front unit := Fr unit b0 [] b0 ftr (LOut, wC).
Definition g2 : front unit := Fr unit b0 [Item unit ftr wC ([] : list mstep) bad bN] bN [] (LOut, bN).
Definition g3 : front unit := move unit g2 (DEnter unit) (LLoop 0, bN).
Definition g4 : front unit := move unit g3 (DHead unit 0 (InErr unit 0 20)) (LOut, wB).
Hypotheses (Dn : HapServerWit.Done wC [] bd) (Sf : so_far unit wC = Some h_exp) (N1 : p_got (q_p q) = 1) (N3 : p_fcur (q_p q) = None).
Local Abbreviation HST := (sstep unit QM kf 1024).
Lemma step_next : HST (Sst g1 q) l (Sst g2 q) l.
Proof.
  assert (Lb : length ([] ++ bad) <= 1024) by (apply Nat.leb_le; vm_compute; reflexivity). assert (Eb : d_buf unit wC = []) by apply Dn.
  refine (CNext unit QM kf 1024 g1 q l [] (HapServerWit.c_of wC) bad false (HapServerWit.c_new bad) bN N1 N3 _ eq_refl (at_done _ _ _ Dn) (next_done _ _ _ bad Dn ltac:(discriminate) Lb _) (HapServerWit.at_new bad) _).
  - change (HapHtx.rec_of unit wC <> None). destruct Dn as (_ & _ & Q & _). unfold HapHtx.rec_of. unfold so_far in Sf. rewrite Q in Sf |- *. clear - Sf. destruct (d_line unit wC); [intros X; discriminate X|discriminate Sf].
  - intros (z & E). discriminate E.
  - change (length (d_buf unit wC ++ bad) <= 1024). rewrite Eb. exact Lb.
Qed.
Lemma step_enter : HST (Sst g2 q) l (Sst g3 q) l.
Proof. refine (CQuiet unit QM kf 1024 g2 q l (DEnter unit) (LLoop 0, bN) _ (or_introl N1)). apply XEnter. reflexivity. Qed.
Lemma step_refuse : HST (Sst g3 q) l (Sst g4 q) l.
Proof.
  refine (CQuiet unit QM kf 1024 g3 q l (DHead unit 0 (InErr unit 0 20)) (LOut, wB) _ (or_introl N1)).
  refine (XHeadErr unit QM (no_undo unit) 1024 bN 0 0 0 20 eq_refl _ _); [discriminate|]. split; [|exact Logic.I]. change (IVHapCand.cand_head bad (HrErr 0 20)). unfold IVHapCand.cand_head. rewrite bad_refused. exact Logic.I.
Qed.
Hypothesis Hd : had (Sst g1 q) = hd2 ++ bd.
Lemma had_next : had (Sst g2 q) = (hd2 ++ bd) ++ bad /\ had (Sst g3 q) = (hd2 ++ bd) ++ bad /\ had (Sst g4 q) = (hd2 ++ bd) ++ bad.
Proof.
  assert (H2 : had (Sst g2 q) = (hd2 ++ bd) ++ bad) by (rewrite <- Hd; unfold HapFeedSrc.had, later_got; cbn [s_f g1 g2 f_kept f_tr flat_map app i_steps i_idle]; rewrite !app_nil_r; apply app_assoc).
  split; [exact H2|]. split; exact H2.
Qed.
Lemma refuse_run r n : starts (p_in (q_p q)) (i_wire (x_i n)) -> ErunM (Est (hd2 ++ bd) (Sst g1 q) l r n) -> ErunM (Est ((hd2 ++ bd) ++ bad) (Sst g4 q) l r n).
Proof.
  intros Wi R. destruct had_next as (H2 & H3 & H4).
  eapply EGS; [eapply EGS; [eapply EGS; [eapply EGS; [exact R|]|]|]|].
  - exact (EClient unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 [] _ _ _ _ _ bad Logic.I).
  - apply EHap; [exact step_next|rewrite H2; apply starts_refl|exact Wi].
  - apply EHap; [exact step_enter|rewrite H3; apply starts_refl|exact Wi].
  - apply EHap; [exact step_refuse|rewrite H4; apply starts_refl|exact Wi].
Qed.
End REFUSE.
Theorem refused_there : exists p, PLRUN p /\ HERE (pl_t unit p) /\ Refuses unit (hs (pl_t unit p)) /\ h_c unit (t_e unit (pl_t unit p)) = (hd2 ++ bd) ++ bad /\ HccClient.c_got (t_k unit (pl_t unit p)) = [] /\
  p_of unit (hs (pl_t unit p)) = q_p (fst V5) /\ h_l unit (t_e unit (pl_t unit p)) = snd V5 /\ nreq unit (s_f unit (hs (pl_t unit p))) = 1 /\
  x_e (h_n unit (t_e unit (pl_t unit p))) = EA /\ length (j_lives (x_j (h_n unit (t_e unit (pl_t unit p))))) = 1 /\ i_wire (x_i (h_n unit (t_e unit (pl_t unit p)))) = i2.
Proof.
  destruct one_round as (wC & ftr & nc & Rc & Hd & Dn & Sf & Nc & Nl & Ne & Nw & Ng & Sc). change (Erun2 (Est (hd2 ++ bd) (Sst (g1 ftr wC) (fst V5)) (snd V5) (th ++ bd) nc)) in Rc. set (c := Est (hd2 ++ bd) (Sst (g1 ftr wC) (fst V5)) (snd V5) (th ++ bd) nc) in *.
  destruct v5_is as (Lw & Ls & Lo & Li & Lg & _). destruct at_v as (_ & _ & (N1 & N2 & N3 & N4 & N5)).
  (* what HAProxy read of the first request *)
  assert (Ft : Fits unit (Sst (g1 ftr wC) (fst V5))).
  { destruct (unread c Rc ltac:(split; [exact Sc|exact exp_dom]) ltac:(unfold c; cbn [h_l]; rewrite Lw; intros x [X|[X|[]]]; discriminate X)) as (t & Et & Rt & En & _).
    pose proof (old_fits unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t Rt En) as X. rewrite Et in X. exact X. }
  assert (Wi : starts (p_in (q_p (fst V5))) (i_wire (x_i nc))) by (rewrite Li, Nw; apply starts_refl).
  pose proof (refuse_run (fst V5) (snd V5) ftr wC Dn Sf N1 N3 (Hd _) (th ++ bd) nc Wi (lifted c Rc)) as Re. set (e := Est ((hd2 ++ bd) ++ bad) (Sst (g4 ftr wC) (fst V5)) (snd V5) (th ++ bd) nc) in *.
  destruct (run_beside unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 [] rstrict [] e Re) as (n & Rt).
  destruct (refine_run unit top CM kf 1024 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rt) as (p & Rp & Ep). exists p. split; [exact Rp|]. rewrite Ep. cbn [t_e t_k]. split.
  { split.
    - apply Nat.leb_le. vm_compute. reflexivity.
    - intros w0 h I Q. unfold e in I. cbn [t_e h_s s_f] in I. destruct I as [<-|[<-|[]]]; [|discriminate Q]. exact (Ft wC h ltac:(left; reflexivity) Q).
    - intros _ Q. discriminate Q.
    - unfold DeltaAnyState.asks_t. change (pad_now unit (Sst (g4 ftr wC) (fst V5))) with (@nil Byte.byte). change (p_of unit (h_s unit (t_e unit (T2 unit e n cli0)))) with (q_p (fst V5)). change (NgxHF.Short (concat (map (whole_text []) (b_log (p_back (q_p (fst V5))))))). rewrite Lg. exact short1.
    - intros o Eo. change (j_cur (x_j nc) = Some o) in Eo. rewrite Nc in Eo. discriminate Eo.
    - intros x. change (~ In (x, None) (l_W (snd V5))). rewrite Lw. intros [X|[X|[]]]; discriminate X. }
  split; [split; [exact N1|split; [exact N3|split; [exact N4|left; do 2 eexists; reflexivity]]]|].
  do 5 (split; [reflexivity|]). split; [exact Ne|]. split; [exact Nl|exact Nw].
Qed.

(** ** A history: the refusal, and its response written, received, and the
      connection closed *)
Definition refusal (p : plus unit) (k : nat) : wst unit :=
  let n := 120 + length r400 in
  match k with
  | 0 => W_run unit (Whole unit p)
  | 1 => W_ref unit p r400 (pl_out unit p) (length (HccClient.c_got (t_k unit (pl_t unit p)))) false false
  | 2 => W_ref unit p r400 n (length (HccClient.c_got (t_k unit (pl_t unit p)))) false false
  | 3 => W_ref unit p r400 n n false false
  | 4 => W_ref unit p r400 n n true false
  | _ => W_ref unit p r400 n n true true
  end.
Local Ltac facts := first [eassumption|exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact ok1|exact asks_same|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => False_ind _ X)].
Local Abbreviation DEED := (Any_deeds unit hd2).
Lemma refusal_wide p : PLRUN p -> HERE (pl_t unit p) -> Refuses unit (hs (pl_t unit p)) -> p_of unit (hs (pl_t unit p)) = q_p (fst V5) -> HccClient.c_got (t_k unit (pl_t unit p)) = [] -> WIDE (refusal p) 5.
Proof.
  intros R He Rf Ep Eg. destruct v5_is as (_ & _ & Lo & _ & _ & L120 & _).
  assert (Wr : length (p_out (p_of unit (hs (pl_t unit p)))) = 120) by (rewrite Ep, Lo; exact L120).
  pose proof (ahead unit top CM kf 1024 _ _ _ _ _ _ _ _ _ _ _ _ _ _ p R) as Ah. pose proof (ah_out _ _ _ _ Ah) as Io.
  assert (Sh : pl_shut unit p = false).
  { destruct (pl_shut unit p) eqn:E; [|reflexivity]. destruct (ah_shut _ _ _ _ Ah E) as (F & _). destruct Rf as (_ & _ & F0 & _). congruence. }
  assert (L4 : 0 < length r400) by (apply Nat.ltb_lt; vm_compute; reflexivity).
  split.
  - apply runs_wide. eapply waits_too. exact R.
  - intros k Lk. destruct k as [|[|[|[|[|k]]]]]; [| | | | |lia]; cbn [refusal].
    + apply WS_ref; assumption.
    + apply WS_sent. rewrite Wr. lia.
    + apply WS_got. rewrite Eg. cbn [length]. lia.
    + apply WS_shut.
    + apply WS_ceof.
  - intros k _. destruct k as [|[|[|[|[|k]]]]]; exact He.
Qed.
(** The client wrote one request, and then octets that are none.  nginx got
    the first and answered it; both its responses were passed on.  HAProxy
    refused the rest: nginx got no octet of it, the client got the text of
    the refusal, and the connection was closed. *)
Theorem refused_run : exists h, WIDE h 5 /\ exists p,
  h 5 = W_ref unit p r400 (120 + length r400) (120 + length r400) true true /\
  h_c unit (t_e unit (pl_t unit p)) = ser q_exp ++ bad /\
  out_w unit (h 5) (DeltaFact.Back, HFXOctets.ToServer) = t_exp /\ length (j_lives (x_j (h_n unit (t_e unit (pl_t unit p))))) = 1 /\
  out_w unit (h 5) (DeltaFact.Back, HFXOctets.ToClient) = i2 /\ out_w unit (h 5) (DeltaFact.Front, HFXOctets.ToClient) = outA ++ r400 /\
  DeltaFlowJoint.sources unit (base unit (h 5)) = [Some 0; Some 1].
Proof.
  destruct refused_there as (p & R & He & Rf & Ec & Eg & Ep & El & _ & _ & Nl & Ew). destruct v5_is as (Lw & Ls & Lo & _ & _ & L120 & _).
  exists (refusal p). split; [apply refusal_wide; assumption|]. exists p. split; [reflexivity|].
  split; [rewrite Ec, exp_cut; reflexivity|]. split; [cbn [refusal out_w base Whole st_p]; unfold sent_of; rewrite Ep; exact Ls|]. split; [exact Nl|]. split; [exact Ew|]. split.
  - cbn [refusal out_w]. rewrite Ep, Lo. rewrite <- L120, <- length_app. apply List.firstn_all.
  - cbn [refusal base]. unfold DeltaFlowJoint.sources. cbn [Whole st_p st_c]. rewrite El, Lw. reflexivity.
Qed.
(** What SD 2.0 is told of it: a response of HAProxy's own, made for the
    request that it did not read, and passed on from nowhere.  And there is
    no desync. *)
Theorem refused_deeds : exists h, WIDE h 5 /\ ~ TRUnits.Desync_u (DEED h 5) (Any_took unit hd2 h 5) (Any_unsent unit hd2 h 5) /\
  (exists x q, DEED h 5 (TRDesync.Put (DeltaFact.Front, HFXOctets.ToClient) 120 (120 + length r400) x) /\ DEED h 5 (TRDesync.Made_at ((DeltaFact.Front, HFXOctets.ToClient), 120) ((DeltaFact.Front, HFXOctets.ToServer), q))) /\
  forall m r, ~ DEED h 5 (TRDesync.Passed ((DeltaFact.Front, HFXOctets.ToClient), 120) m r).
Proof.
  destruct refused_there as (p & R & He & Rf & Ec & Eg & Ep & El & _). destruct v5_is as (Lw & Ls & Lo & _ & _ & L120 & _).
  assert (W : WIDE (refusal p) 5) by (apply refusal_wide; assumption). exists (refusal p). split; [exact W|].
  assert (Wr : length (p_out (p_of unit (hs (pl_t unit p)))) = 120) by (rewrite Ep, Lo; exact L120). assert (L4 : 0 < length r400) by (apply Nat.ltb_lt; vm_compute; reflexivity).
  split; [eapply any_no_desync; [..|exact W]; facts|]. split.
  - assert (X : let a := length (p_out (p_of unit (hs (pl_t unit p)))) in (exists t, Any_facts unit hd2 (refusal p) 5 5 (DeltaFact.FGave DeltaFact.Front (length (evs (l_W (h_l unit (t_e unit (pl_t unit p)))))) (nreq unit (s_f unit (hs (pl_t unit p)))) a t true)) /\
      (exists x q, DEED (refusal p) 5 (TRDesync.Put (DeltaFact.Front, HFXOctets.ToClient) a (120 + length r400) x) /\ DEED (refusal p) 5 (TRDesync.Made_at ((DeltaFact.Front, HFXOctets.ToClient), a) ((DeltaFact.Front, HFXOctets.ToServer), q)) /\ DeltaFactTR.Stands (Any_facts unit hd2 (refusal p) 5) DeltaFact.Front (nreq unit (s_f unit (hs (pl_t unit p)))) q)).
    { eapply all_own; [..|exact W|apply le_n|reflexivity|]; try facts. rewrite Wr. lia. }
    cbv zeta in X. rewrite Wr in X. destruct X as (_ & x & q & X1 & X2 & _). exists x, q. auto.
  - intros m r. rewrite <- Wr. eapply own_apart; [..|exact W|apply le_n|reflexivity|]; try facts. rewrite Wr. lia.
Qed.
(** No state of the old domain is such a state: there HAProxy never refuses. *)
Theorem old_never K cap B qs cx t : Env2 K cap B qs [] cx t -> ~ Refuses K (h_s K (t_e K t)).
Proof.
  intros E (_ & _ & _ & X). pose proof (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E)) as S. destruct (sc_live _ _ _ _ _ _ S) as [L|L]; unfold HapFeed.cur, gof in *; cbn [g_s] in L; destruct X as [(st & n & X)|X]; congruence.
Qed.
