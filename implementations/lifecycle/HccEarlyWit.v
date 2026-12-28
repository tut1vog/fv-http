(** * IV821 to IV825: runs with the response ahead of the body

    One POST with five octets of body.  The client sends its header section,
    nginx's handler calls the discarder, which writes the 100 and finds no
    body, and answers.

    [early_runs], four ends of one beginning, by client, HAProxy and nginx:

    - [a]: the response stands in HAProxy's output, and the client has not
      sent an octet of the body (IV821);
    - [b]: from [a], the body was sent, written on, and discarded by nginx,
      with no other response (IV822);
    - [c], [c']: from [b], the connection goes on, and the object of the next
      request is made (IV824);
    - [d]: from [a], a read of the body fails and the connection is closed.
      No octet of the body was processed or discarded (IV823).

    [no_duty], nginx alone, in the model without the premise IV-O419: the
    buffer that is handed to the next request still holds the unprocessed
    body of the one before.  The model allows this; no path of a real handler
    is shown to do it, and no request object is made from it here.

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5 RField5.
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
From IVLife Require HapPartial NgxPartial HapStops.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed HccFeedWit NgxLate NgxLateRun NgxLateNext HccLate HccLateWit.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** HAProxy: the response first, the body of the request later *)
Local Transparent Y1 Y2 Y3.
Definition V2 := get (hgo i2 Y3 cF).
Definition V3 := hmore V2 h_exp bd.
Definition V4 := get (hgo i2 V3 cE).
Definition cG : list qcmd := [QP (MBack KDetach); QP MNext; QP (MFree 3)].
Definition V5 := get (hgo i2 V4 cG).
Local Ltac all_vm := repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity.
Lemma run_v : hgo i2 Y2 cD = Some Y3 /\ hgo i2 Y3 cF = Some V2 /\ hgo i2 V3 cE = Some V4 /\ hgo i2 V4 cG = Some V5. Proof. all_vm. Qed.
Lemma puts_v : Forall Out_ok (qputs Y3 cF) /\ Forall Out_ok (qputs V3 cE) /\ Forall Out_ok (qputs V4 cG).
Proof.
  repeat match goal with |- _ /\ _ => split end; try (match goal with |- Forall _ ?x => assert (X : x = []) by (vm_compute; reflexivity); rewrite X end; constructor).
  assert (X : qputs Y3 cF = [value_of m_post (rep true)]) by (vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor].
Qed.
Definition outA : bytes := s100 ++ out1.
Lemma ends_v : Ends V2 i2 outA th /\ p_in (q_p (fst V3)) = i2 /\ Ends V4 i2 outA (th ++ bd) /\ Ends V5 i2 outA (th ++ bd). Proof. unfold Ends. all_vm. Qed.
Lemma eq_v : V3 = hmore V2 h_exp bd. Proof. reflexivity. Qed.
Lemma at_v : idle (q0, l0) 0 /\ busy V2 1 /\ idle V5 1. Proof. unfold idle, busy. all_vm. Qed.
Lemma head_v : Y1 = hread (q0, l0) 3 h_part /\ hgo [] Y1 cC = Some Y2 /\ Forall Out_ok (qputs Y1 cC) /\ Ends Y2 [] [] th.
Proof. split; [reflexivity|]. split; [exact (proj1 run_1)|]. split; [exact (proj1 puts_1)|exact (proj1 ends_1)]. Qed.
Global Opaque Y1 Y2 Y3 V2 V3 V4 V5.

Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation Ds := (DStar unit Q1 (no_undo unit) 1024).
Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation Jst := (jstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 []).
Local Abbreviation One := (i1 Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100).
Local Abbreviation Xs := (xstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100).
Local Abbreviation Xrun := (xrun Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100).
Local Abbreviation Sst := (Sst unit).
Local Abbreviation had := (had unit hd2).
(** The client: it does not wait, and it gives the one request only. *)
Definition Sends : policy := fun c out x => starts (c ++ x) (hd2 ++ bd).
Local Abbreviation Es := (egstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends hd2 []).
Definition Erun := (egrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends hd2 []).

(** ** nginx *)
Inductive xgoes (d : bool) (a : xst) : xst -> Prop :=
| Xg0 : xgoes d a a
| XgS b c : xgoes d a b -> Xs d b c -> xgoes d a c.
Lemma xgoes_app d a b c : xgoes d a b -> xgoes d b c -> xgoes d a c.
Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma xgoes_run d a b : Xrun d a -> xgoes d a b -> Xrun d b.
Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma one_got i E i' E' : One i E i' E' -> exists e, j_got (i_j i') = j_got (i_j i) ++ e.
Proof.
  intros S. destruct S as [j j' t w x E S _|]; cbn [i_j]; [|exists []; symmetry; apply app_nil_r]. destruct S as [j j' [j1 j2 S|]|]; [exact (step_got _ _ S)|exists []; symmetry; apply app_nil_r|exists []; symmetry; apply app_nil_r].
Qed.
Lemma xs_got d a b : Xs d a b -> exists e, j_got (x_j b) = j_got (x_j a) ++ e.
Proof. intros S. destruct S; unfold x_j; cbn [x_i]; try (exists []; symmetry; apply app_nil_r); eapply one_got; eassumption. Qed.
Lemma one_quiet j j' t w E : Jst j j' -> j_wire j' = j_wire j -> head_of j j' = [] -> One (I j t w) E (I j' (match j_cur j with None => false | Some _ => t end) w) E.
Proof.
  intros S W H. pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 j j' t w [] E (EBase _ _ _ _ _ _ _ _ _ _ _ _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ S)) ltac:(rewrite app_nil_r; exact W)) as X.
  rewrite H, !app_nil_r in X. exact X.
Qed.
(** The request object: at address 7, from [bg] on. *)
Definition ob (s : cst) (hd lf sn kp : bool) (bg : cst) (at0 : option cst) (tb : list Z) : obj := Obj 7 s hd lf sn [] kp bg at0 tb.
(** nginx with this object, behind the requests [ls]: [wj] of responses and,
    with the 100s, [w] on the connection. *)
Definition at_n (nx : option SE.kept) (o : obj) (g : list Z) (wj : bytes) (t : bool) (w : bytes) (ls : list life) : ist := I (J (Some o) nx [] false g wj ls) t w.
Lemma xhead d nx bg tb wj w ls E F s s1 : Star s s1 -> (exists h k, c_ph s1 = IVNgxCaller.PClose h k) -> forall g, exists e, got (c_ph s1) = got (c_ph s) ++ e /\
  xgoes d (X (at_n nx (ob s false true false false bg None tb) g wj false w ls) E c0 F) (X (at_n nx (ob s1 false true false false bg None tb) (g ++ e) wj false w ls) E c0 F).
Proof.
  intros R (h & k & Ph). induction R as [s|s s' s1 St R IH]; intros g; [exists []; rewrite !app_nil_r; split; [reflexivity|constructor]|].
  destruct (head_only _ _ _ _ _ _ _ _ _ _ (CS1 _ _ _ _ _ _ s s' s1 St R) Ph) as [->|(_ & _ & _ & N)]; [exists []; rewrite !app_nil_r; split; [reflexivity|constructor]|].
  destruct (step_reads _ _ _ _ _ _ _ _ St) as (e0 & Ed & _). destruct (IH Ph (g ++ e0)) as (e & Ee & Go). exists (e0 ++ e). split; [rewrite Ee, Ed, app_assoc; reflexivity|]. rewrite app_assoc.
  refine (xgoes_app _ _ _ _ (XgS _ _ _ _ (Xg0 _ _) _) Go).
  refine (XHead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (one_quiet _ _ false w E (JReq _ _ _ _ _ _ _ _ _ (ob s false true false false bg None tb) nx [] g wj ls s' e0 St N Ed) eq_refl eq_refl) _ eq_refl eq_refl). discriminate.
Qed.
(** The records of a body name the call that was made. *)
Definition By_way (h : how) (f : list fev) : Prop := Forall (fun e => match e with FTook _ h' _ _ => h' = h | FCame _ _ => True | _ => False end) f.
Lemma by_way h n a b p q : By_way h (came a b ++ took n h p q).
Proof. unfold By_way, came, took. destruct (_ <? _)%Z, (_ <? _)%Z; repeat constructor. Qed.
(** The body, for a request whose response is out ([sn]), or not yet. *)
Lemma xbody d sn nx bg at0 tb wj t w ls E k s s1 : at_work k -> Star s s1 -> accepted s1 -> (exists c, c_ph s = IVNgxCaller.PLen c) -> forall g f, exists e f', got (c_ph s1) = got (c_ph s) ++ e /\ By_way (kind k) f' /\
  xgoes d (X (at_n nx (ob s true true sn true bg at0 tb) g wj t w ls) E k f) (X (at_n nx (ob s1 true true sn true bg at0 tb) (g ++ e) wj t w ls) E k (f ++ f')).
Proof.
  intros Wk R (W & pos & ou & Ac). induction R as [s|s s' s1 St R IH]; intros (c & Pc) g f; [congruence|].
  assert (Nx : (exists c', c_ph s' = IVNgxCaller.PLen c') \/ s' = s1 /\ by_length s').
  { destruct St; cbn [c_ph] in Pc; try discriminate Pc; [left; eexists; reflexivity|right|];
      (inversion R as [|? ? ? X]; subst; [|destruct (end_stuck _ _ _ _ _ _ _ _ _ _ _ X)]); [split; [reflexivity|exact Logic.I]|discriminate Ac]. }
  assert (N : forall h0 k0, c_ph s <> IVNgxCaller.PClose h0 k0) by (intros; congruence). destruct (step_reads _ _ _ _ _ _ _ _ St) as (e0 & Ed & _).
  assert (By : by_length s /\ by_length s') by (split; [unfold by_length; rewrite Pc; exact Logic.I|destruct Nx as [(c' & Q)|(_ & Q)]; [unfold by_length; rewrite Q; exact Logic.I|exact Q]]).
  pose proof (XBody Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 d _ _ _ _ k f s s' (one_quiet _ _ t w E (JReq _ _ _ _ _ _ _ _ _ (ob s true true sn true bg at0 tb) nx [] g wj ls s' e0 St N Ed) eq_refl ltac:(destruct sn; reflexivity)) ltac:(do 2 eexists; repeat split) (proj1 By) (proj2 By) Wk) as S1.
  destruct Nx as [Nx|(-> & _)].
  - match type of S1 with Xs _ _ (X _ _ _ (f ++ ?y)) => destruct (IH Ac Nx (g ++ e0) (f ++ y)) as (e & f' & Ee & Bw & Go); exists (e0 ++ e), (y ++ f') end. split; [rewrite Ee, Ed, app_assoc; reflexivity|]. split; [apply Forall_app; split; [apply by_way|exact Bw]|]. rewrite !app_assoc in *. exact (xgoes_app _ _ _ _ (XgS _ _ _ _ (Xg0 _ _) S1) Go).
  - exists e0. eexists. split; [exact Ed|]. split; [|exact (XgS _ _ _ _ (Xg0 _ _) S1)]. apply by_way.
Qed.
Lemma body_meth r s s1 m : in_body r s -> Star s s1 -> Meth s1 m -> Meth s m.
Proof.
  intros Ib R. induction R as [s|s s' s1 St R IH]; intros M; [exact M|]. refine (meth_same _ _ _ (eq_sym (proj1 (body_fields _ _ _ _ _ _ _ _ _ Ib St))) (IH (in_body_step _ _ _ _ _ _ _ _ _ Ib St) M)).
Qed.

(** The request up to its handler, and what the handler does before the body
    is there. *)
Definition kA : ctl := Ctl 1 (Back Discarded) true false false false true false false.
Definition kB : ctl := Ctl 1 (Back Discarded) false false false false false true false.
Definition EA : list tev := [Tev 0 false s100; Tev 0 true fin1].
Lemma head_len : ngx_text m_post (rep true) = fin1 /\ fin1 <> []. Proof. split; [vm_compute; reflexivity|discriminate]. Qed.
Lemma respond d nx bg at0 tb s0 g wj t w ls E k F : Meth s0 m_post ->
  xgoes d (X (at_n nx (ob s0 true true false true bg at0 tb) g wj t w ls) E k F) (X (at_n nx (ob s0 true true true true bg at0 tb) g (wj ++ fin1) t (w ++ fin1) ls) (E ++ [Tev (length ls) true fin1]) k F).
Proof.
  intros Mt. destruct head_len as (Tx & Nn).
  assert (S4 : Xs d (X (at_n nx (ob s0 true true false true bg at0 tb) g wj t w ls) E k F) (X (I (J (Some (ob s0 true true true true bg at0 tb)) nx fin1 false g wj ls) t w) (E ++ [Tev (length ls) true fin1]) k F)).
  { pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ t w [] E (EHead _ _ _ _ _ _ _ _ _ _ 7 s0 true bg at0 tb nx [] g wj ls fin1 [] m_post (rep true) Mt (rep_ok true) eq_refl ltac:(rewrite app_nil_r; symmetry; exact Tx) Nn) (eq_sym (app_nil_r _))) as X.
    unfold head_of in X. cbn [j_cur j_lives j_out o_left o_sent o_rest negb andb length skipn app now] in X. rewrite ?app_nil_r in X.
    refine (XStay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k F X eq_refl _). do 2 eexists. repeat split. }
  eapply XgS; [eapply XgS; [apply Xg0|exact S4]|].
  pose proof (JSend Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] (Some (ob s0 true true true true bg at0 tb)) nx fin1 [] g wj ls Nn) as Y. rewrite app_nil_r in Y.
  pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ t w fin1 (E ++ [Tev (length ls) true fin1]) (EBase _ _ _ _ _ _ _ _ _ _ _ _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ Y)) eq_refl) as X.
  unfold head_of in X. cbn [j_cur ob o_sent negb andb app] in X. rewrite app_nil_r in X.
  refine (XStay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k F X eq_refl _). do 2 eexists. repeat split.
Qed.
(** The object, the header section, the handler. *)
Lemma to_handler d K nx t w ls E F wj h k rq lh trn rk g0 g c : let m0 := IVNgxCaller.St (IVNgxCaller.PClose h k) rq lh trn in let s0 := IVNgxCaller.St (IVNgxCaller.body_of rq h k) (with_keep rq rk) lh (trn ++ [CaClose]) in
  Begins IRw [] nx (start_in K [] fresh0) [] -> Star (start_in K [] fresh0) m0 -> got (c_ph m0) = K ++ g -> gKeep (Q.ka_of rq) rk -> (rk =? 0)%Z = false -> c_ph s0 = IVNgxCaller.PLen c ->
  xgoes d (X (I (J None nx [] false g0 wj ls) t w) E c0 F) (X (at_n nx (ob s0 true true false true (start_in K [] fresh0) (Some m0) g0) (g0 ++ g) wj false w ls) E c1 F).
Proof.
  intros m0 s0 Bg M1 Gm Kr Rk Pc. set (bg := start_in K [] fresh0) in *.
  assert (S1 : Xs d (X (I (J None nx [] false g0 wj ls) t w) E c0 F) (X (at_n nx (ob bg false true false false bg None g0) g0 wj false w ls) E c0 F)).
  { pose proof (one_quiet _ _ t w E (JNew _ _ _ _ _ _ _ _ _ nx [] g0 wj ls 7 bg [] Bg) eq_refl eq_refl) as Y. cbn [app j_cur] in Y. rewrite app_nil_r in Y.
    refine (XHead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y _ eq_refl eq_refl). discriminate. }
  destruct (xhead d nx bg g0 wj w ls E F _ _ M1 ltac:(do 2 eexists; reflexivity) g0) as (e & Ge & G1).
  assert (g = e) as <-. { rewrite Gm in Ge. unfold bg in Ge. cbn [start_in c_ph got CL.c_w] in Ge. rewrite app_nil_r in Ge. exact (app_inv_head _ _ _ Ge). }
  refine (XgS _ _ _ _ (xgoes_app _ _ _ _ (XgS _ _ _ _ (Xg0 _ _) S1) G1) _).
  pose proof (JHand Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] 7 h k rq lh trn true false [] false bg None g0 nx [] (g0 ++ g) wj ls rk Kr) as X. rewrite Rk in X. cbn [negb] in X.
  refine (XHandler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (one_quiet _ _ false w E X eq_refl eq_refl) eq_refl eq_refl eq_refl _). intros o Eo. injection Eo as <-. change (by_length s0). unfold by_length. rewrite Pc. exact Logic.I.
Qed.
(** From the handler to its answer, with the body not there: the call [ca] of
    the body reader (or the discarder), which writes the 100 first. *)
Definition k_wait (ca : how) : ctl := match ca with Discarded => again_drop (with_call c1 (Inside Discarded)) | Processed => again_read (with_call c1 (Inside Processed)) end.
Lemma to_answer ca nx bg m0 tb s0 g wj w ls E F c : c_ph s0 = IVNgxCaller.PLen c -> BSC.l_rest c = 5%Z -> Asks100 s0 -> Meth s0 m_post ->
  xgoes true (X (at_n nx (ob s0 true true false true bg (Some m0) tb) g wj false w ls) E c1 F)
    (X (at_n nx (ob s0 true true true true bg (Some m0) tb) g (wj ++ fin1) true ((w ++ s100) ++ fin1) ls) ((E ++ [Tev (length ls) false s100]) ++ [Tev (length ls) true fin1]) (k_wait ca) F).
Proof.
  intros Pc Rc An Mt. set (o1 := ob s0 true true false true bg (Some m0) tb). assert (Tc : (0 < to_come s0)%Z) by (unfold to_come; rewrite Pc, Rc; reflexivity).
  refine (xgoes_app _ _ _ _ _ (respond true nx bg (Some m0) tb s0 g wj true (w ++ s100) ls (E ++ [Tev (length ls) false s100]) (k_wait ca) F Mt)). eapply XgS; [eapply XgS; [eapply XgS; [apply Xg0|]|]|].
  - apply (XCall _ _ _ _ _ _ _ _ _ _ _ true (at_n nx o1 g wj false w ls) E c1 F ca); reflexivity.
  - refine (XStay _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ (with_call c1 (Inside ca)) F (I1Hundred Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 (J (Some o1) nx [] false g wj ls) w o1 E eq_refl eq_refl eq_refl eq_refl An) eq_refl _). do 2 eexists. repeat split.
  - destruct ca; [eapply (XReadAgain _ _ _ _ _ _ _ _ _ _ _ true (at_n nx o1 g wj true (w ++ s100) ls)); [reflexivity|exact Tc|reflexivity]|eapply (XDropAgain _ _ _ _ _ _ _ _ _ _ _ true (at_n nx o1 g wj true (w ++ s100) ls)); [reflexivity|exact Tc|reflexivity]].
Qed.
(** One request, for any request before it: [nA], answered ahead of its body;
    [nB], the body discarded. *)
Definition nA (K : list Z) (nx : option SE.kept) (g : list Z) (wj w : bytes) (ls : list life) (E : list tev) (F : list fev) (m0 s : cst) : xst :=
  X (at_n nx (ob s true true true true (start_in K [] fresh0) (Some m0) g) (g ++ enc th) (wj ++ fin1) true ((w ++ s100) ++ fin1) ls) ((E ++ [Tev (length ls) false s100]) ++ [Tev (length ls) true fin1]) kA F.
Definition life1 (K g : list Z) (m0 s1 : cst) : life := Life (start_in K [] fresh0) m0 s1 g ((g ++ enc th) ++ enc bd).
Definition nB (K : list Z) (nx : option SE.kept) (g : list Z) (wj w : bytes) (ls : list life) (E : list tev) (F : list fev) (m0 s1 : cst) : xst :=
  X (I (J (Some (ob s1 true false true true (start_in K [] fresh0) (Some m0) g)) nx [] false ((g ++ enc th) ++ enc bd) (wj ++ fin1) (ls ++ [life1 K g m0 s1])) true ((w ++ s100) ++ fin1)) ((E ++ [Tev (length ls) false s100]) ++ [Tev (length ls) true fin1]) kB F.
(** The body begins where the header section ends. *)
Lemma stands_call rq h k rk lh tr c : IVNgxCaller.body_of rq h k = IVNgxCaller.PLen c ->
  stands (IVNgxCaller.St (IVNgxCaller.body_of rq h k) rk lh tr) = stands (IVNgxCaller.St (IVNgxCaller.PClose h k) rq lh tr).
Proof. unfold stands. cbn [c_ph]. intros E. rewrite E. revert E. unfold IVNgxCaller.body_of. repeat match goal with |- context [if ?x then _ else _] => destruct x end; intros E; try discriminate E; injection E as <-; reflexivity. Qed.
Lemma nginx_round K nx g wj w ls E F t : OneLife K -> Begins IRw [] nx (start_in K [] fresh0) [] -> exists m0 s0 s1 f,
  xgoes true (X (I (J None nx [] false g wj ls) t w) E c0 F) (nA K nx g wj w ls E F m0 s0) /\ xgoes true (nA K nx g wj w ls E F m0 s0) (nB K nx g wj w ls E (F ++ f) m0 s1) /\ By_way Discarded f /\
  (K = [] -> ExitAt m0 keptT) /\ stands m0 = Z.of_nat (length K + length th) /\ got (c_ph m0) = K ++ enc th /\ (exists c, c_ph s0 = IVNgxCaller.PLen c /\ BSC.l_rest c = 5%Z) /\ (NgxPartial.Counted s0 /\ stands s0 = stands m0 /\ got (c_ph s0) = K ++ enc th /\ Meth s0 m_post) /\ NgxLife.scan s0 <> None /\
  got (c_ph s1) = (K ++ enc th) ++ enc bd /\ exists ou, c_ph s1 = IVNgxCaller.PEnd (EAcc (K ++ enc th ++ enc bd) (Z.of_nat (length K + length t_exp)) ou).
Proof.
  intros (h & k & rq & lh & trn & rk & M1 & Gm & Kr & Rk & Gn & An & Xt & ((c & Pc & Rc & Ct & Sc) & St0) & s1 & M2 & (ou & Es1) & d & Hd & Md) Bg. cbv zeta in *.
  set (bg := start_in K [] fresh0) in *. set (m0 := IVNgxCaller.St (IVNgxCaller.PClose h k) rq lh trn) in *. set (s0 := IVNgxCaller.St (IVNgxCaller.body_of rq h k) (with_keep rq rk) lh (trn ++ [CaClose])) in *.
  assert (Ac : accepted s1) by (do 3 eexists; exact Es1).
  assert (Gs : got (c_ph s1) = (K ++ enc th) ++ enc bd) by (rewrite Es1, <- app_assoc; reflexivity).
  pose proof (to_handler true K nx t w ls E F wj h k rq lh trn rk g (enc th) c Bg M1 Gm Kr Rk Pc) as S2.
  assert (Mt : Meth s0 m_post).
  { rewrite <- Md. refine (body_meth _ _ _ _ _ M2 (held_meth _ _ Hd)). exact (enters Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep m0 s0 h k eq_refl (SClose Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep h k rq rk lh trn Kr)). }
  pose proof (to_answer Discarded nx bg m0 g s0 (g ++ enc th) wj w ls E F c Pc Rc An Mt) as S3.
  assert (S6 : Xs true (X (at_n nx (ob s0 true true true true bg (Some m0) g) (g ++ enc th) (wj ++ fin1) true ((w ++ s100) ++ fin1) ls) ((E ++ [Tev (length ls) false s100]) ++ [Tev (length ls) true fin1]) (k_wait Discarded) F) (nA K nx g wj w ls E F m0 s0)).
  { eapply (XFinResp _ _ _ _ _ _ _ _ _ _ _ true (at_n nx (ob s0 true true true true bg (Some m0) g) (g ++ enc th) (wj ++ fin1) true ((w ++ s100) ++ fin1) ls) _ (k_wait Discarded) F); try reflexivity; discriminate. }
  destruct (xbody true true nx bg (Some m0) g (wj ++ fin1) true ((w ++ s100) ++ fin1) ls ((E ++ [Tev (length ls) false s100]) ++ [Tev (length ls) true fin1]) kA s0 s1 ltac:(split; [split; reflexivity|right; left; reflexivity]) M2 Ac ltac:(eauto) (g ++ enc th) F) as (e & f' & Ge & Bw & G2).
  rewrite Gs, Gn in Ge. apply app_inv_head in Ge. subst e.
  pose proof (XEnd _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ kA (F ++ f') _ _ (one_quiet _ _ true ((w ++ s100) ++ fin1) ((E ++ [Tev (length ls) false s100]) ++ [Tev (length ls) true fin1]) (JBody _ _ _ _ _ _ _ _ _ 7 s1 true [] true bg m0 g nx [] ((g ++ enc th) ++ enc bd) (wj ++ fin1) ls Ac) eq_refl eq_refl) eq_refl eq_refl eq_refl eq_refl ltac:(split; [split; reflexivity|right; left; reflexivity])) as S7.
  match type of S7 with Xs _ _ (X ?i0 ?ev _ _) => assert (S8 : Xs true (X i0 ev (ended kA) (F ++ f')) (X i0 ev kB (F ++ f'))) by exact (XFinDrop _ _ _ _ _ _ _ _ _ _ _ _ i0 ev (ended kA) (F ++ f') eq_refl eq_refl eq_refl) end.
  exists m0, s0, s1, f'. split; [exact (XgS _ _ _ _ (xgoes_app _ _ _ _ S2 S3) S6)|]. split; [exact (XgS _ _ _ _ (XgS _ _ _ _ G2 S7) S8)|]. split; [exact Bw|]. split; [exact Xt|]. split; [exact St0|]. split; [exact Gm|]. split; [eauto|]. split; [split; [exact Ct|]; split; [exact (stands_call _ _ _ _ _ _ _ Pc)|split; [exact Gn|exact Mt]]|]. split; [exact Sc|]. split; [exact Gs|]. exists ou. exact Es1.
Qed.
Lemma nginx_early : exists m0 s0 s1 f, xgoes true x0 (nA [] None [] [] [] [] [] [] m0 s0) /\ xgoes true (nA [] None [] [] [] [] [] [] m0 s0) (nB [] None [] [] [] [] [] f m0 s1) /\ ExitAt m0 keptT /\ stands m0 = Z.of_nat (length th) /\ got (c_ph m0) = enc th /\ (exists c, c_ph s0 = IVNgxCaller.PLen c) /\ got (c_ph s1) = enc th ++ enc bd /\
  By_way Discarded f /\ exists ou, c_ph s1 = IVNgxCaller.PEnd (EAcc (enc th ++ enc bd) (Z.of_nat (length t_exp)) ou).
Proof.
  destruct (nginx_round [] None [] [] [] [] [] [] false life_a ltac:(apply (BFirst _ _ SI.new_request); [reflexivity|repeat split])) as (m0 & s0 & s1 & f & G1 & G2 & Bw & Xt & St0 & Gm & (c & Pc & _) & _ & _ & Gs & E1).
  exists m0, s0, s1, f. do 2 (split; [assumption|]). split; [exact (Xt eq_refl)|]. do 2 (split; [assumption|]). split; [eauto|]. split; [exact Gs|]. split; [exact Bw|exact E1].
Qed.

(** ** The three programs *)
Inductive egoes (g0 : est unit) : est unit -> Prop :=
| Eg0 : egoes g0 g0
| EgS g g' : egoes g0 g -> Es g g' -> egoes g0 g'.
Lemma egoes_run a b : Erun a -> egoes a b -> Erun b.
Proof. intros R. induction 1; [exact R|eapply EGS; eassumption]. Qed.
Lemma egoes_app a b c : egoes a b -> egoes b c -> egoes a c.
Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma chain_e c0 s l s' l' r n : Hchain c0 (i_wire (x_i n)) s l s' l' -> egoes (Est unit c0 s l r n) (Est unit c0 s' l' r n).
Proof. induction 1 as [|s1 l1 s2 l2 _ IH (S & Hc & Wi)]; [constructor|]. eapply EgS; [exact IH|]. apply EHap; assumption. Qed.
Lemma lost_app f g : lost (f ++ g) = (lost f + lost g)%Z.
Proof.
  unfold lost, losts. rewrite flat_map_app. generalize (flat_map (fun e => match e with FLost a b => [(a, b)] | _ => [] end) f) as l. generalize (flat_map (fun e => match e with FLost a b => [(a, b)] | _ => [] end) g) as l'.
  intros l' l. induction l as [|p l IH]; [reflexivity|]. cbn [app fold_right]. rewrite IH. lia.
Qed.
Lemma lost_came a b : lost (came a b) = 0%Z. Proof. unfold came. destruct (_ <? _)%Z; reflexivity. Qed.
Lemma lost_took n h a b : lost (took n h a b) = 0%Z. Proof. unfold took. destruct (_ <? _)%Z; reflexivity. Qed.
Lemma xs_reads d a b : Xs d a b -> (read_to a <= read_to b)%Z.
Proof.
  intros S. destruct (xs_got _ _ _ S) as (e & E). unfold read_to. rewrite E, length_app. enough (lost (x_f a) <= lost (x_f b))%Z by lia. clear e E.
  destruct S; cbn [x_f]; rewrite ?lost_app, ?lost_came, ?lost_took; try match goal with f : list fev |- _ => generalize (lost f); intros z end; cbn; lia.
Qed.
Lemma nginx_e c0 s l r n n' : xgoes true n n' -> (exists z, enc r = j_got (x_j n') ++ z) -> (read_to n' <= Z.of_nat (length r))%Z -> egoes (Est unit c0 s l r n) (Est unit c0 s l r n').
Proof.
  induction 1 as [|n1 n2 _ IH S]; intros Z L; [constructor|]. pose proof (xs_reads _ _ _ S) as M. eapply EgS; [apply IH|apply ENgx; [exact S|exact Z|exact L]]; [|lia].
  destruct Z as (z & Z), (xs_got _ _ _ S) as (e & E). exists (e ++ z). rewrite Z, E, app_assoc. reflexivity.
Qed.
Lemma way_lost h f : By_way h f -> lost f = 0%Z.
Proof. induction 1 as [|e f E F IH]; [reflexivity|]. change (e :: f) with ([e] ++ f). rewrite lost_app, IH. destruct e; try contradiction; reflexivity. Qed.
(** Where the lingering close read nothing. *)
Lemma reads_all r n : (exists z, enc r = j_got (x_j n) ++ z) -> lost (x_f n) = 0%Z -> (read_to n <= Z.of_nat (length r))%Z.
Proof. intros (z & Z) L. unfold read_to. rewrite L. apply (f_equal (@length _)) in Z. unfold ReqLineStep.zs in Z. rewrite length_map, length_app in Z. lia. Qed.
Lemma net_e c0 s l r n x : starts_b (r ++ x) (sent_of unit s) = true -> egoes (Est unit c0 s l r n) (Est unit c0 s l (r ++ x) n).
Proof. intros H. eapply EgS; [constructor|]. apply ENet. apply starts_ok. exact H. Qed.
Lemma hgo_pair c0 f w x cs x' : hgo w x cs = Some x' -> Forall Out_ok (qputs x cs) -> starts (had (Sst f q0)) c0 -> Hchain c0 w (Sst f (fst x)) (snd x) (Sst f (fst x')) (snd x').
Proof. destruct x as [q l], x' as [q' l']. exact (hgo_chain _ _ _ _ _ _ _ _). Qed.

Local Abbreviation Out s := (out_of unit s).
Definition n1 (m0 s : cst) : xst := X (at_n None (ob s true true true true (start_in [] [] fresh0) (Some m0) []) (enc th) fin1 true i2 []) EA kA [].
Theorem early_runs : exists a b c c' d l,
  Erun a /\ egoes a b /\ egoes b c /\ Es c c' /\ egoes a d /\
  (* IV821: the response is with the client; the body is not even sent *)
  (h_c unit a = hd2 /\ h_r unit a = th /\ Out (h_s unit a) = outA /\ early (x_j (h_n unit a)) = true /\ x_e (h_n unit a) = EA /\ x_f (h_n unit a) = [] /\ j_lives (x_j (h_n unit a)) = [] /\
    exists o, j_cur (x_j (h_n unit a)) = Some o /\ o_at o = Some (l_at l) /\ stands (o_req o) = Z.of_nat (length th) /\ to_come (o_req o) = 5%Z) /\
  (* IV822: the body came, and each octet of it was discarded *)
  (h_c unit b = hd2 ++ bd /\ h_r unit b = th ++ bd /\ Out (h_s unit b) = outA /\ early (x_j (h_n unit b)) = false /\ x_e (h_n unit b) = EA /\ j_lives (x_j (h_n unit b)) = [l] /\ body_end (l_at l) = Z.of_nat (length t_exp) /\
    (forall q, (Z.of_nat (length th) <= q < Z.of_nat (length t_exp))%Z -> Went Discarded 0 q (x_f (h_n unit b))) /\ (forall q, ~ Went Processed 0 q (x_f (h_n unit b)))) /\
  (* IV824: the connection goes on, and the next request object is made *)
  (j_cur (x_j (h_n unit c)) = None /\ x_f (h_n unit c) = x_f (h_n unit b) ++ [FKept 0] /\ j_lives (x_j (h_n unit c)) = [l] /\ x_e (h_n unit c) = EA /\
    exists o, j_cur (x_j (h_n unit c')) = Some o /\ o_beg o = start_in memT [] fresh0 /\ o_tb o = enc t_exp /\ x_f (h_n unit c') = x_f (h_n unit c)) /\
  (* IV823: or the connection is closed, and nothing is known of the body *)
  (h_c unit d = hd2 /\ Out (h_s unit d) = outA /\ early (x_j (h_n unit d)) = true /\ j_over (x_j (h_n unit d)) = true /\ x_e (h_n unit d) = EA /\ x_f (h_n unit d) = [FShut] /\ (forall h n q, ~ Went h n q (x_f (h_n unit d)))).
Proof.
  destruct exp_parts as (trA & wA & wB & y1 & y2 & wC & RA & VA & GA & SA & CA & DA & HA & FA & StB & DB & HB' & Y1' & H1' & Y2' & H2' & Y3' & HC' & DC & FC).
  destruct run_v as (R0 & R1 & R2 & R3). destruct puts_v as (P1 & P2 & P3). destruct ends_v as ((I2 & O2 & T2) & I3 & (I4 & O4 & T4) & (I5 & O5 & T5)). destruct at_v as ((N1 & N2 & N3 & N4 & N5) & (K1 & K2 & K3 & K4) & _). destruct head_v as (H1 & H2 & H3 & (_ & _ & H4)).
  destruct nginx_early as (m0 & s0 & s1 & f & G1 & G2 & Xt & Sm & Gm & (cl & Pc) & Gs & Bw & ou & Es1). change (nA [] None [] [] [] [] [] [] m0 s0) with (n1 m0 s0) in *.
  assert (Ac : accepted s1) by (do 3 eexists; exact Es1).
  set (b0 := begin unit Q1 false hd2). set (f0 := front0 unit b0). set (f3 := Fr unit b0 [] b0 ([] ++ trA) (LOut, wA)).
  assert (Hf0 : forall q, had (Sst f0 q) = hd2) by (intros q; vm_compute; reflexivity).
  assert (Hf3 : forall q, had (Sst f3 q) = hd2) by (intros q; unfold f3; rewrite (had_more _ _ _ [] trA _ (LOut, b0)), VA, app_nil_r; exact (Hf0 q)).
  assert (Hc3 : starts (had (Sst f3 q0)) hd2) by (rewrite Hf3; apply starts_refl).
  assert (W0 : starts (p_in (q_p q0)) []) by (exists []; reflexivity).
  assert (C1 : Hchain hd2 [] (Sst f0 q0) l0 (Sst f3 (fst Y2)) (snd Y2)).
  { refine (chain_app _ _ _ _ _ _ _ _ (HCS _ _ _ _ _ _ _ _ (star_chain hd2 f0 [] q0 l0 trA (LOut, wA) N1 RA W0 _) _) (hgo_pair hd2 f3 [] Y1 cC Y2 H2 H3 Hc3)).
    - change (starts (had (Sst f3 q0)) hd2). exact Hc3.
    - rewrite H1. change (Hone hd2 [] (Sst f3 (fst (q0, l0))) (snd (q0, l0)) (Sst f3 (fst (hread (q0, l0) 3 h_part))) (snd (hread (q0, l0) 3 h_part))). apply read_one; auto. }
  change (nB [] None [] [] [] [] [] f m0 s1) with (X (I (J (Some (ob s1 true false true true (start_in [] [] fresh0) (Some m0) [])) None [] false (enc th ++ enc bd) fin1 [Life (start_in [] [] fresh0) m0 s1 [] (enc th ++ enc bd)]) true i2) EA kB f) in G2.
  set (nb := X (I (J (Some (ob s1 true false true true (start_in [] [] fresh0) (Some m0) [])) None [] false (enc th ++ enc bd) fin1 [Life (start_in [] [] fresh0) m0 s1 [] (enc th ++ enc bd)]) true i2) EA kB f) in *.
  set (a := Est unit hd2 (Sst f3 (fst V2)) (snd V2) th (n1 m0 s0)).
  assert (A1 : egoes (Est unit hd2 (Sst f0 q0) l0 [] x0) a).
  { refine (egoes_app _ _ _ (egoes_app _ _ _ (chain_e hd2 _ _ _ _ [] x0 C1) (net_e _ _ _ [] _ th _)) (egoes_app _ _ _ (nginx_e _ _ _ _ _ _ G1 _ _) (chain_e _ _ _ _ _ _ (n1 m0 s0) (chain_app _ _ _ _ _ _ _ _ (hgo_pair hd2 f3 i2 Y2 cD Y3 R0 (proj1 (proj2 puts_1)) Hc3) (hgo_pair hd2 f3 i2 Y3 cF V2 R1 P1 Hc3))))).
    - unfold sent_of, p_of. cbn [s_q]. unfold sent in H4. rewrite H4. apply starts_b_of, starts_refl.
    - exists []. symmetry. apply app_nil_r.
    - apply reads_all; [exists []; symmetry; apply app_nil_r|reflexivity]. }
  assert (Ra : Erun a) by (refine (egoes_run _ _ _ A1); apply EG0).
  (* the body through HAProxy *)
  set (f4 := move unit f3 (HapDemux.DFwd unit bd bd) (LOut, wB)). set (f5 := move unit f4 (DEnter unit) y1). set (f6 := move unit f5 (DDone unit) y2). set (f7 := move unit f6 (DReturn unit) (LOut, wC)).
  assert (Hf4 : forall q, had (Sst f4 q) = hd2 ++ bd) by (intros q; unfold f4, move; rewrite (had_more _ _ _ _ _ _ (LOut, wA)); change (had (Sst f3 q) ++ d_recvd unit [HapDemux.DFwd unit bd bd] = hd2 ++ bd); rewrite Hf3; reflexivity).
  assert (Hf5 : forall q, had (Sst f5 q) = hd2 ++ bd) by (intros q; unfold f5, move; rewrite (had_more _ _ _ _ _ _ (LOut, wB)); change (had (Sst f4 q) ++ [] = hd2 ++ bd); rewrite Hf4; apply app_nil_r).
  assert (Hf6 : forall q, had (Sst f6 q) = hd2 ++ bd) by (intros q; unfold f6, move; rewrite (had_more _ _ _ _ _ _ y1); change (had (Sst f5 q) ++ [] = hd2 ++ bd); rewrite Hf5; apply app_nil_r).
  assert (Hf7 : forall q, had (Sst f7 q) = hd2 ++ bd) by (intros q; unfold f7, move; rewrite (had_more _ _ _ _ _ _ y2); change (had (Sst f6 q) ++ [] = hd2 ++ bd); rewrite Hf6; apply app_nil_r).
  assert (Hc7 : starts (had (Sst f7 q0)) (hd2 ++ bd)) by (rewrite Hf7; apply starts_refl).
  assert (I2' : starts (p_in (q_p (fst V2))) i2) by (rewrite I2; apply starts_refl). assert (I3' : starts (p_in (q_p (fst V3))) i2) by (rewrite I3; apply starts_refl).
  assert (D1 : Hone (hd2 ++ bd) i2 (Sst f3 (fst V2)) (snd V2) (Sst f4 (fst V3)) (snd V3)).
  { rewrite eq_v. refine (more_one _ _ f3 V2 _ (LOut, wB) bd h_part h_exp 3 I2' _ K1 StB HA HB' _ ltac:(discriminate) K2 K3 _); [rewrite Hf4; apply starts_refl|change (cur unit f3) with wA; cbn [snd]; rewrite DB, DA; reflexivity|intros X; rewrite X in K4; discriminate K4]. }
  assert (D2 : Hone (hd2 ++ bd) i2 (Sst f4 (fst V3)) (snd V3) (Sst f5 (fst V3)) (snd V3)).
  { refine (same_one _ _ f4 (fst V3) (snd V3) _ y1 I3' _ Y1' (eq_trans H1' (eq_sym HB'))). change (starts (had (Sst f5 (fst V3))) (hd2 ++ bd)). rewrite Hf5. apply starts_refl. }
  assert (D3 : Hone (hd2 ++ bd) i2 (Sst f5 (fst V3)) (snd V3) (Sst f6 (fst V3)) (snd V3)).
  { refine (same_one _ _ f5 (fst V3) (snd V3) _ y2 I3' _ Y2' (eq_trans H2' (eq_sym H1'))). change (starts (had (Sst f6 (fst V3))) (hd2 ++ bd)). rewrite Hf6. apply starts_refl. }
  assert (D4 : Hone (hd2 ++ bd) i2 (Sst f6 (fst V3)) (snd V3) (Sst f7 (fst V3)) (snd V3)).
  { refine (same_one _ _ f6 (fst V3) (snd V3) _ (LOut, wC) I3' _ Y3' (eq_trans HC' (eq_sym H2'))). change (starts (had (Sst f7 (fst V3))) (hd2 ++ bd)). rewrite Hf7. apply starts_refl. }
  assert (C2 : Hchain (hd2 ++ bd) i2 (Sst f3 (fst V2)) (snd V2) (Sst f7 (fst V4)) (snd V4)).
  { refine (chain_app _ _ _ _ _ _ _ _ _ (hgo_pair (hd2 ++ bd) f7 i2 V3 cE V4 R2 P2 Hc7)). eapply HCS; [|exact D4]. eapply HCS; [|exact D3]. eapply HCS; [|exact D2]. eapply HCS; [apply HC0|exact D1]. }
  set (b := Est unit (hd2 ++ bd) (Sst f7 (fst V4)) (snd V4) (th ++ bd) nb).
  assert (Gz : exists z, enc (th ++ bd) = (enc th ++ enc bd) ++ z) by (exists []; rewrite app_nil_r; unfold ReqLineStep.zs; apply map_app).
  assert (A2 : egoes a b).
  { assert (B0 : Es a (Est unit (hd2 ++ bd) (Sst f3 (fst V2)) (snd V2) th (n1 m0 s0))) by (apply EClient; apply starts_refl).
    refine (egoes_app _ _ _ (EgS _ _ _ (Eg0 _) B0) (egoes_app _ _ _ (chain_e _ _ _ _ _ _ (n1 m0 s0) C2) (egoes_app _ _ _ (net_e _ _ _ _ _ bd _) (nginx_e _ _ _ _ _ _ G2 Gz (reads_all _ nb Gz (way_lost _ _ Bw)))))).
    unfold sent_of, p_of. cbn [s_q]. unfold sent in T4. rewrite T4. apply starts_b_of, starts_refl. }
  (* on to the next request *)
  set (lf := Life (start_in [] [] fresh0) m0 s1 [] (enc th ++ enc bd)) in *.
  set (nc := X (I (J None (Some keptT) [] false (enc th ++ enc bd) fin1 [lf]) true i2) EA c0 (f ++ [FKept 0])).
  assert (S9 : Xs true nb nc).
  { pose proof (KLate Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] 7 s1 (start_in [] [] fresh0) m0 [] None (enc th ++ enc bd) fin1 [lf] keptT (enc bd) Xt ltac:(rewrite Gm; exact Gs) hand1) as Y.
    pose proof (I1Base Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 _ _ true i2 [] EA (EBase _ _ _ _ _ _ _ _ _ _ _ _ Y) (eq_sym (app_nil_r _))) as X0.
    unfold head_of in X0. cbn [j_cur app] in X0. rewrite ?app_nil_r in X0.
    exact (XKeep _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ kB f _ X0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
  set (c := Est unit (hd2 ++ bd) (Sst f7 (fst V5)) (snd V5) (th ++ bd) nc).
  assert (Lc : lost (f ++ [FKept 0]) = 0%Z) by (rewrite lost_app, (way_lost _ _ Bw); reflexivity).
  assert (A3 : egoes b c) by exact (egoes_app _ _ _ (nginx_e _ _ _ _ _ _ (XgS _ _ _ _ (Xg0 _ _) S9) Gz (reads_all _ nc Gz Lc)) (chain_e _ _ _ _ _ _ nc (hgo_pair (hd2 ++ bd) f7 i2 V4 cG V5 R3 P3 Hc7))).
  assert (Bg : Begins IRw [] (Some keptT) (start_in memT [] fresh0) []) by (apply (BLater _ _ keptT); repeat split).
  pose proof (one_quiet _ _ true i2 EA (JNew _ _ _ _ _ _ _ _ _ (Some keptT) [] (enc th ++ enc bd) fin1 [lf] 7 (start_in memT [] fresh0) [] Bg) eq_refl eq_refl) as Nw. rewrite app_nil_r in Nw. cbn [app j_cur] in Nw.
  assert (S10 := XHead _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ (f ++ [FKept 0]) Nw ltac:(discriminate) eq_refl eq_refl).
  match type of S10 with xstep _ _ _ _ _ _ _ _ _ _ _ _ _ ?n => set (nc' := n) in * end.
  assert (A4 : Es c (Est unit (hd2 ++ bd) (Sst f7 (fst V5)) (snd V5) (th ++ bd) nc')) by (apply ENgx; [exact S10|exact Gz|exact (reads_all _ nc' Gz Lc)]).
  (* or closed: a read of the body fails *)
  set (nd := X (I (J (Some (ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None [] true (enc th) fin1 []) true i2) EA (final (gone kA) false false) [FShut]).
  assert (G5 : xgoes true (n1 m0 s0) nd).
  { set (ia := x_i (n1 m0 s0)).
    assert (Z1 : Xs true (n1 m0 s0) (X ia EA (gone kA) [])) by (apply (XGone _ _ _ _ _ _ _ _ _ _ _ true ia EA kA []); [reflexivity|split; [split; reflexivity|right; left; reflexivity]]).
    assert (Z2 : Xs true (X ia EA (gone kA) []) (X ia EA (final (gone kA) false false) [])) by exact (XFinDrop _ _ _ _ _ _ _ _ _ _ _ true ia EA (gone kA) [] eq_refl eq_refl eq_refl).
    refine (XgS _ _ _ _ (XgS _ _ _ _ (XgS _ _ _ _ (Xg0 _ _) Z1) Z2) _).
    exact (XShut _ _ _ _ _ _ _ _ _ _ _ true _ _ _ _ (final (gone kA) false false) [] (one_quiet _ _ true i2 EA (JClose _ _ _ _ _ _ _ _ _ (Some (ob s0 true true true true (start_in [] [] fresh0) (Some m0) [])) None [] (enc th) fin1 []) eq_refl eq_refl) eq_refl). }
  set (d := Est unit hd2 (Sst f3 (fst V2)) (snd V2) th nd).
  assert (A5 : egoes a d) by (apply nginx_e; [exact G5|exists []; symmetry; apply app_nil_r|apply reads_all; [exists []; symmetry; apply app_nil_r|reflexivity]]).
  (* what became of the body *)
  assert (Xa : Xrun true (n1 m0 s0)) by exact (xgoes_run _ _ _ (XR0 _ _ _ _ _ _ _ _ _ _ _ _) G1). assert (Xb : Xrun true nb) by exact (xgoes_run _ _ _ Xa G2).
  destruct (fate_past Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same nb 0 lf Xb eq_refl) as (h & Be & F1 & F2).
  assert (Le : stands s1 = Z.of_nat (length t_exp)) by (unfold stands; rewrite Es1; reflexivity). change (stands s1 = body_end m0) in Be. rewrite Le in Be. change (l_at lf) with m0 in *. rewrite Sm, <- Be in *.
  assert (Wd : forall h' q, Went h' 0 q f -> h' = Discarded) by (intros h' q (p & p' & I0 & _); exact (proj1 (Forall_forall _ _) Bw _ I0)).
  destruct (fate_open Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same (n1 m0 s0) _ Xa eq_refl eq_refl eq_refl) as (m1 & Em & Ro & Bo & Fo & _). injection Em as <-. cbn [ob o_req] in *. rewrite <- Be, ?Sm in *.
  assert (Ss : stands s0 = Z.of_nat (length th)).
  { destruct (Z.eq_dec (stands s0) (Z.of_nat (length th))) as [Q|Q]; [exact Q|]. destruct (Fo (Z.of_nat (length th)) ltac:(lia)) as (? & ? & [] & _). }
  exists a, b, c. eexists. exists d, lf. split; [exact Ra|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [|split; [|split]].
  - do 2 (split; [reflexivity|]). split; [exact O2|]. do 4 (split; [reflexivity|]). eexists. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ss|]. assert (Lt : Z.of_nat (length t_exp) = (Z.of_nat (length th) + 5)%Z) by (vm_compute; reflexivity). cbn [ob o_req]. lia.
  - do 2 (split; [reflexivity|]). split; [exact O4|]. do 3 (split; [reflexivity|]). split; [symmetry; exact Be|]. split.
    + intros q Q. pose proof (F1 q Q) as W. rewrite <- (Wd _ _ W) at 1. exact W.
    + intros q W. discriminate (Wd _ _ W).
  - do 4 (split; [reflexivity|]). eexists. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|reflexivity].
  - split; [reflexivity|]. split; [exact O2|]. do 4 (split; [reflexivity|]). intros h' n q (p & p' & [I0|[]] & _). discriminate I0.
Qed.

(** ** Without that duty (IV809)

    The handler gives its response and calls neither the reader nor the
    discarder.  [ngx_http_finalize_connection] does not look at the body:
    the connection goes on, and the next request begins on the five octets
    of the body.  No record says that they were dropped, and none says that
    they were processed.  A run of the model with [duty = false]; the
    handlers of the C code that were read make the call. *)
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (IVNgxCaller.St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1%Z); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1%Z); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac to_body := norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|]; norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]; norm.
Local Ltac to_last := norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; to_body.
Lemma head_whole : exists h k rq lh trn rk c, let m0 := IVNgxCaller.St (IVNgxCaller.PClose h k) rq lh trn in let s0 := IVNgxCaller.St (IVNgxCaller.body_of rq h k) (with_keep rq rk) lh (trn ++ [CaClose]) in
  Star (start_in [] [] fresh0) m0 /\ got (c_ph m0) = enc t_exp /\ gKeep (Q.ka_of rq) rk /\ (rk =? 0)%Z = false /\ c_ph s0 = IVNgxCaller.PLen c /\ got (c_ph s0) = enc t_exp /\ stands s0 = Z.of_nat (length th) /\ to_come s0 = 5%Z /\ Meth s0 m_post.
Proof.
  do 7 eexists. cbv zeta. split; [eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]; norm; eapply CS1; [apply SLine; apply (CL.LRead _ (enc t_exp))|]; norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]; to_last; apply CS0|].
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. do 3 (split; [vm_compute; reflexivity|]).
  eexists. split; [vm_compute; do 3 eexists; split; [first [eapply ST.SpOrigin; vm_compute; first [reflexivity|discriminate]]|reflexivity]|vm_compute; reflexivity].
Qed.
Definition keptR : SpecBodyEnd.kept := SpecBodyEnd.mkKept (enc t_exp) nT 5 (SpecHandoff.mkHand (enc t_exp) nT (enc bd) SpecRequestInit.new_request).
Theorem no_duty : exists x x', Xrun false x /\ Xs false x x' /\ (exists o, j_cur (x_j x) = Some o /\ o_left o = true /\ to_come (o_req o) = 5%Z) /\
  j_cur (x_j x') = None /\ j_over (x_j x') = false /\ j_next (x_j x') = Some keptR /\ SH.hd_next (SE.kp_hand keptR) = enc bd /\ j_got (x_j x') = enc t_exp /\ x_e x' = [Tev 0 true fin1] /\ x_f x' = [FKept 0] /\ forall h n q, ~ Went h n q (x_f x').
Proof.
  destruct head_whole as (h & k & rq & lh & trn & rk & c & M1 & Gm & Kr & Rk & Pc & Gn & Ss & Tc & Mt). cbv zeta in *.
  pose proof (to_handler false [] None false [] [] [] [] [] h k rq lh trn rk [] (enc t_exp) c ltac:(apply (BFirst _ _ SI.new_request); [reflexivity|repeat split]) M1 Gm Kr Rk Pc) as G1. set (m0 := IVNgxCaller.St (IVNgxCaller.PClose h k) rq lh trn) in *. set (s0 := IVNgxCaller.St (IVNgxCaller.body_of rq h k) (with_keep rq rk) lh (trn ++ [CaClose])) in *.
  pose proof (respond false None (start_in [] [] fresh0) (Some m0) [] s0 (enc t_exp) [] false [] [] [] c1 [] Mt) as G2. change ([] ++ fin1) with fin1 in G2. change ([] ++ [Tev (length ([] : list life)) true fin1]) with [Tev 0 true fin1] in G2. change ([] ++ enc t_exp) with (enc t_exp) in G1.
  set (k9 := Ctl 1 NotCalled false false false false false true false).
  assert (S1 : Xs false (X (at_n None (ob s0 true true true true (start_in [] [] fresh0) (Some m0) []) (enc t_exp) fin1 false fin1 []) [Tev 0 true fin1] c1 []) (X (at_n None (ob s0 true true true true (start_in [] [] fresh0) (Some m0) []) (enc t_exp) fin1 false fin1 []) [Tev 0 true fin1] k9 [])).
  { eapply (XFinResp _ _ _ _ _ _ _ _ _ _ _ false (at_n None (ob s0 true true true true (start_in [] [] fresh0) (Some m0) []) (enc t_exp) fin1 false fin1 []) _ c1 []); try reflexivity; discriminate. }
  assert (Nx : SH.hd_next (SE.kp_hand keptR) = skipn (Z.to_nat (stands s0)) (got (c_ph s0))) by (rewrite Gn, Ss; vm_compute; reflexivity).
  pose proof (XRaw Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 false 7 s0 (start_in [] [] fresh0) m0 [] None (enc t_exp) fin1 [] false fin1 [Tev 0 true fin1] k9 [] keptR eq_refl eq_refl eq_refl Nx eq_refl) as S2.
  do 2 eexists. split; [exact (xgoes_run _ _ _ (XR0 _ _ _ _ _ _ _ _ _ _ _ _) (XgS _ _ _ _ (xgoes_app _ _ _ _ G1 G2) S1))|]. split; [exact S2|]. split; [eexists; split; [reflexivity|]; split; [reflexivity|exact Tc]|].
  do 7 (split; [reflexivity|]). intros h' n q (p & p' & [I0|[]] & _). discriminate I0.
Qed.
