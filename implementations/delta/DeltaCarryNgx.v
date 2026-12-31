(** * IV1111 (file DeltaCarryNgx): the request that nginx reads and the one
      that the client wrote (IV-O459)

    The octets go through both programs: the client writes a [Row] of requests
    of the strict grammar, by length or in chunks; HAProxy reads them, holds
    them, and writes messages of its own form; nginx reads those with its own
    parser.  No premise says that a boundary, a length or a number agrees.

    - [through_whole]: the request that nginx accepted as its number [n] is
      for the client's request [i] that HAProxy's log names for [n], and has
      that request's method, target and content, and the values of each field
      name that HAProxy and nginx both keep;
    - [through_part]: in the middle of a body, in either form, the content
      that nginx has taken is a front part of the content of the client's
      request [i].  One case is apart: some run of HAProxy on octets of the same
      row refused the chunked body of request [i] ([Bad_body]); the model of
      that call does not say what the message then holds.  The run at hand
      need not be that one, and then there is no conclusion either.
    That there is a request [i] is [asked_there] of implementations/hapconn/.
    Domain: that of [DeltaMixSafe].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser HFOctets.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial NgxPlace.
From IVLife Require BodyCount SentText.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads RespAgree.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From FvHttp Require Import RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqPlace DeltaSeqAll.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe DeltaMixRead DeltaRespText DeltaCliText DeltaCliRow DeltaCliWalk DeltaCliSaid DeltaRecv DeltaCliRead.
From IVDelta Require Import DeltaClientChunk DeltaClientRow DeltaMixHap DeltaCliEnv DeltaOwnText DeltaMeth DeltaMethRow DeltaCarry DeltaCarryRow DeltaCarryText.
From HapFV Require Import HapObs.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import HapSafe HapFeed.
From IVLife Require HapRespOut RespText HapOutput.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module PR := DMJoint.PartRead.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation gt s := (got (c_ph s)).
Local Abbreviation len := (map (@length byte)).

(** ** What nginx has taken of a body *)
Definition Taken (p : IVNgxCaller.phase) (k : list Z) : Prop := match p with PLen c => k = BSC.l_out c | PChunk c => k = BSC.k_out c | _ => False end.
Lemma dec_zs x : NgxHF.D.bs (zs x) = x. Proof. exact (NgxHF.D.bs_zs x). Qed.
Lemma dec_app a b : NgxHF.D.bs (a ++ b) = NgxHF.D.bs a ++ NgxHF.D.bs b. Proof. unfold NgxHF.D.bs. apply map_app. Qed.

Section NGX.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (K0 : list Z).
Local Abbreviation CRun := (CallerRun Q.conf_default V Call Disp PCall KA).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KA).
(** A body by length goes on to its end, and keeps what was taken. *)
Lemma len_fill c q ls tr more : LI c -> (0 <= BSC.l_rest c)%Z -> (BSC.l_d c + BSC.l_p c + BSC.l_rest c <= PL.blen (BSC.l_w c ++ more))%Z ->
  exists o, Star (St (PLen c) q ls tr) (St (PEnd (EAcc (BSC.l_w c ++ more) (BSC.l_d c + BSC.l_p c + BSC.l_rest c)%Z (BSC.l_out c ++ o))) q ls tr).
Proof.
  intros (D & P0) R Bl. set (c1 := BSC.LC (BSC.l_w c ++ more) (BSC.l_d c) (BSC.l_p c) (BSC.l_rest c) (BSC.l_out c)).
  assert (Lb : (BSC.blen (BSC.lbuf c1) = PL.blen (BSC.l_w c ++ more) - BSC.l_d c)%Z). { unfold BSC.lbuf, c1. cbn [BSC.l_w BSC.l_d]. rewrite blen_app in *. pose proof (blen_pos more). change BSC.blen with PL.blen. rewrite blen_skip; rewrite blen_app; lia. }
  assert (S1 : Star (St (PLen c) q ls tr) (St (PLen c1) q ls tr)) by (apply cstar_one, SLen, BSC.LRead).
  destruct (Z.eq_dec (BSC.l_rest c) 0) as [Z0|N].
  - exists []. rewrite app_nil_r. eapply cstar_trans; [exact S1|]. rewrite Z0, Z.add_0_r. exact (cstar_one _ _ _ _ _ _ _ _ (SLenEnd _ _ _ _ _ _ c1 q ls tr Z0)).
  - eexists. eapply cstar_trans; [exact S1|]. eapply CS1; [apply SLen; apply (BSC.LTake c1 (BSC.l_rest c)); [cbn; lia|rewrite Lb; cbn; lia]|]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out c1].
    match goal with |- CStar _ _ _ _ _ _ (St (PLen ?k) _ _ _) _ => pose proof (SLenEnd Q.conf_default V Call Disp PCall KA k q ls tr ltac:(cbn; lia)) as X end.
    cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out] in X. rewrite Z.add_assoc in X. exact (cstar_one _ _ _ _ _ _ _ _ X).
Qed.
Lemma len_front u q cl y s c : ReqOctets strict u q cl -> CRun (zs (u ++ y)) s -> c_ph s = PLen c -> exists r, req_body q = NgxHF.D.bs (BSC.l_out c) ++ r.
Proof.
  intros U Rn Ep. pose proof Rn as (w1 & q0 & F & Sr & z & Ez). pose proof (at_star Q.conf_default V Call Disp PCall KA _ _ Sr (at_start _ _ _ _ _ _ w1 q0 F)) as I0.
  destruct s as [p q1 ls tr]. cbn [c_ph] in Ep. subst p. unfold IVNgxCallerRun.At in I0. cbn [c_ph c_rq c_ls c_tr IVNgxCaller.got] in *. destruct I0 as (h & kh & (q4 & r4 & Hd & _) & Nc & Cg & Sb & _).
  destruct (headed_in _ _ _ _ _ _ _ _ _ Hd) as (Hi & Ek). pose proof (len_in _ _ _ _ _ Hi Ek Sb) as Li. pose proof (rest_pos _ _ _ _ _ Sb Cg) as R0. set (n := Z.to_nat (BSC.l_d c + BSC.l_p c + BSC.l_rest c)).
  destruct (len_fill c q1 ls tr (z ++ zs (repeat x00 n)) Li R0) as (out & Sx).
  { rewrite !blen_app. pose proof (blen_pos (BSC.l_w c)). pose proof (blen_pos z). unfold PL.blen at 3. unfold ReqLineStep.zs. rewrite length_map, repeat_length. subst n. lia. }
  set (s1 := St (PEnd (EAcc (BSC.l_w c ++ z ++ zs (repeat x00 n)) (BSC.l_d c + BSC.l_p c + BSC.l_rest c)%Z (BSC.l_out c ++ out))) q1 ls tr) in *.
  assert (Rx : CRun (zs (concat [u; y ++ repeat x00 n])) s1).
  { exists w1, q0. split; [exact F|]. split; [exact (cstar_trans _ _ _ _ _ _ _ _ _ Sr Sx)|]. exists []. unfold s1. cbn [c_ph IVNgxCaller.got]. rewrite app_nil_r, !app_assoc, <- Ez. unfold ReqLineStep.zs. cbn. rewrite app_nil_r, app_assoc, (map_app _ (u ++ y)). reflexivity. }
  rewrite <- xs_concat in Rx. destruct (BodyCount.first_len on V Call Disp PCall KA u q cl [y ++ repeat x00 n] s1 _ _ _ CS (SentText.TxStrict _ _ _ U) Rx eq_refl) as (_ & r & _ & Co). exists (NgxHF.D.bs out). rewrite <- (NgxHF.co_body _ _ Co), <- dec_app. reflexivity.
Qed.
Theorem taken_front u q cl y s k : ReqOctets strict u q cl -> CRun (zs (u ++ y)) s -> Taken (c_ph s) k -> exists r, req_body q = NgxHF.D.bs k ++ r.
Proof.
  intros U Rn T. destruct (c_ph s) as [| | | | |c|c|] eqn:E; cbn in T; try contradiction; subst k; [exact (len_front u q cl y s c U Rn E)|].
  destruct (chunk_place on V Call Disp PCall KA CS u q cl y s c U Rn E) as (_ & _ & r & Er). exists (NgxHF.D.bs r). rewrite <- dec_app, <- Er, dec_zs. reflexivity.
Qed.
(** The same in a run with other requests before. *)
Theorem half_taken os qs s z sp o k : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs -> Lined V Call Disp PCall KA K0 (D.s_cur s) (D.s_next s) (D.s_got s) (D.s_lives s) -> zs (concat os) = D.s_got s ++ z ->
  PR.half s = Some sp -> D.s_cur s = Some o -> Taken (c_ph (D.o_c o)) k -> forall u a, nth_error os (length (D.s_lives s)) = Some u -> nth_error qs (length (D.s_lives s)) = Some a ->
  fst sp = length (concat (firstn (length (D.s_lives s)) os)) /\ fst sp < length (D.s_got s) /\ exists r, req_body a = NgxHF.D.bs k ++ r.
Proof.
  intros Os L Ew Ei Eo Tk u a Eu Ea. destruct (half_run on V Call Disp PCall KA CS K0 os qs Os s z sp L Ew Ei) as (o' & K & t & b & d & Eo' & Rl & Rn & Eb & Pb & _ & Gt & Lg & Lp & Lz & Bd). assert (o' = o) as -> by congruence.
  destruct (os_at os qs Os _ u Eu) as (a1 & c & Ea1 & U). assert (a1 = a) as -> by congruence. rewrite (from_cons os _ u Eu) in Rn.
  pose proof (sr_ph _ _ _ Rl) as Pr. assert (T1 : Taken (c_ph t) k /\ is_end (c_ph t) = false).
  { destruct (c_ph (D.o_c o)) as [| | | | |c0|c0|]; cbn in Tk; try contradiction; subst k; destruct (c_ph t) as [| | | | |c1|c1|]; cbn [prel] in Pr; try contradiction; (split; [|reflexivity]); destruct Pr as (j & Pr); cbn; symmetry; tauto. }
  destruct T1 as (T1 & Ne). split; [exact Lp|]. split; [|exact (taken_front u a c _ t k U Rn T1)]. specialize (Bd Ne). unfold PL.blen in Bd. lia.
Qed.
End NGX.

(** ** The number of a message *)
Lemma put_num K L w b c t n : Put K L w b c t -> n <= length t -> plc t n < length (b_put b) -> n < length (b_log b).
Proof.
  intros P Ln Lt. assert (Full : forall T : list bytes, len t = len T -> n = length T -> plc t n = length (concat T)).
  { intros T E ->. assert (X : length t = length T) by (pose proof (f_equal (@length _) E) as X; rewrite !length_map in X; exact X). rewrite <- X. unfold plc. rewrite firstn_all. exact (len_concat _ _ E). }
  assert (Le : forall T : list bytes, len t = len T -> length t = length T) by (intros T E; pose proof (f_equal (@length _) E) as X; rewrite !length_map in X; exact X).
  destruct P as [sv T M H pre d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv T x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv T k0 x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1 E2 E3 E4 E5|T y E1 E2 E3 E4 E5 E6|T part E1 E2 E3 E4 E5 E6 E7].
  - set (z := repeat x00 M). assert (Lz : length z = M) by apply repeat_length. destruct (E8 z Lz) as (Tx & _). destruct (E9 z Lz) as (cs & W1 & _). destruct (HapOutput.written_prefix _ _ _ _ _ Tx W1) as (r & Er).
    assert (Et : len t = len (T ++ [H ++ d ++ z])) by (rewrite E5, map_app; cbn [map]; rewrite !length_app, Lz, Nat.add_assoc; reflexivity). pose proof (Le _ Et) as X. rewrite length_app in X. cbn [length] in X. rewrite E11.
    destruct (Nat.eq_dec n (S (length T))) as [En|En]; [|lia]. exfalso. rewrite (Full _ Et ltac:(rewrite length_app; cbn; lia)), concat_app in Lt. cbn [concat] in Lt. rewrite app_nil_r, Er, E4, !length_app in Lt. lia.
  - rewrite E10. pose proof (Le _ E8). lia.
  - rewrite E11. pose proof (Le _ E9). lia.
  - pose proof (Le _ E8) as X. rewrite length_app in X. cbn [length] in X. rewrite E10. destruct (Nat.eq_dec n (S (length T))) as [En|En]; [|lia]. exfalso.
    rewrite (Full _ E8 ltac:(rewrite length_app; cbn; lia)), concat_app in Lt. cbn [concat] in Lt. rewrite app_nil_r, E7 in Lt. lia.
  - pose proof (Le _ E4) as X. rewrite E5. destruct (Nat.eq_dec n (length T)) as [En|En]; [|lia]. exfalso. rewrite (Full _ E4 En), E3 in Lt. lia.
  - pose proof (Le _ E5) as X. rewrite E6. destruct (Nat.eq_dec n (length T)) as [En|En]; [|lia]. exfalso. rewrite (Full _ E5 En), E4, length_app in Lt. lia.
  - pose proof (Le _ E6). rewrite E7. lia.
Qed.
Lemma skip_front {A : Type} (l y : list A) (n : nat) : n <= length l -> skipn n (l ++ y) = skipn n l ++ y.
Proof. intros L. rewrite skipn_app, (proj2 (Nat.sub_0_le _ _) L). reflexivity. Qed.
Lemma two_fronts {A : Type} (a b x y : list A) : a ++ x = b ++ y -> (exists r, b = a ++ r) \/ exists r, a = b ++ r.
Proof. revert b. induction a as [|c a IH]; intros [|d b] E; [left; exists []; reflexivity|left; eexists; reflexivity|right; eexists; reflexivity|]. injection E as -> E. destruct (IH _ E) as [(r & ->)|(r & ->)]; [left|right]; exists r; reflexivity. Qed.

Lemma forall2_firstn {A T : Type} (R : A -> T -> Prop) l l' n : Forall2 R l l' -> Forall2 R (firstn n l) (firstn n l').
Proof. intros F. revert n. induction F; intros [|n]; cbn; constructor; auto. Qed.

(** ** Both programs *)
Section JOINT.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)) (HT : TlrReads (whole0 K C)).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variables (Cl : bytes -> bytes -> bytes -> Prop) (B : octs).
Hypothesis LB : length B <= cap.
Variables (row : bytes) (us : list bytes) (qs : list request).
Hypothesis RW : DeltaClientRow.Row row us qs.
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation Run := (jo_run SeqP (sq_origin cd) Cl B).
Local Abbreviation px j := (@jo_px SeqP (sq_origin cd) j).
Local Abbreviation ng j := (@jo_or SeqP (sq_origin cd) j).
Local Abbreviation bk j := (p_back (h_p (hx_b K (px j)))).
Local Abbreviation fo j := (g_for (h_log (hx_b K (px j)))).
Local Abbreviation Bad := (Bad_body K Kq C kf cap B row).
(** Every number of a message has the text that [DeltaCarry] tells of. *)
Lemma text_at j n : Run j -> Row_got K row (px j) -> n <= length (hx_t K (px j)) -> plc (hx_t K (px j)) n < length (b_put (bk j)) ->
  exists i v z, nth_error (fo j) n = Some i /\ skipn (plc (hx_t K (px j)) n) (b_put (bk j)) = v ++ z /\ (Whole_t v \/ z = []) /\ forall q, nth_error qs i = Some q -> Told q (Bad i) v.
Proof.
  intros R G Ln Lt. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ R) as (R1 & _). destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R1) as (_ & I).
  pose proof (put_num _ _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I) Ln Lt) as Lg. pose proof (HapFacts.pa_len _ _ (pair_seq K Kq C kf cap B _ R1)) as Pl.
  destruct (nth_error (fo j) n) as [i|] eqn:Ei; [|apply nth_error_None in Ei; unfold bytes in *; lia].
  destruct (tale_all K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ _ _ n i R1 (told_row K Kok Kq C kf OK QOK IO HR HM HT cap Hcap B LB row us qs RW _ R1 G) Ei) as (v & z & E & T & D).
  exists i, v, z. split; [reflexivity|]. split; [exact E|]. split; [tauto|]. intros q Eq. destruct T as [E0|p pre d N H X1 X2 X3 X4|p r z0 o d t s X1 X2]; [exact (TaNone _ _ _ _ E0)|exact (TaLen _ _ _ _ p pre d N H (X1 q Eq) X2 X3 X4)|exact (TaChk _ _ _ _ p r z0 o d t s X1 (X2 q Eq))].
Qed.
Lemma own_trim i q : nth_error qs i = Some q -> forall n, map Bytes.trim (field_values n (req_fields q)) = field_values n (req_fields q).
Proof.
  intros Eq n. pose proof (Forall2_length (rw_msgs _ _ _ RW)) as Ln. destruct (nth_error us i) as [u|] eqn:Eu; [|apply nth_error_None in Eu; assert (i < length qs) by (apply nth_error_Some; congruence); unfold bytes in *; lia].
  destruct (msg_at _ _ _ RW _ _ _ Eu Eq) as ((cl & (_ & O)) & _). exact (req_trimmed _ _ _ _ _ n (O [])).
Qed.
(** ** Whole requests *)
Theorem through_whole j n l : Run j -> Row_got K row (px j) -> nth_error (D.s_lives (ng j)) n = Some l -> exists i u a b,
  nth_error (fo j) n = Some i /\ IsMessage K0 l b u a /\ (exists c, ReqOctets strict u a c) /\ forall q, nth_error qs i = Some q -> Carries q a.
Proof.
  intros R G El. destruct (took_row K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) as (os & y & as_ & Rw & _ & Os & _ & H).
  destruct (H n l El) as (u & a & t & Eu & Ea & Im & Et & Lt & Eb & Le). destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as ((z0 & Ez) & _).
  destruct (os_at os as_ Os n u Eu) as (a' & c & Ea' & U). assert (a' = a) as -> by congruence.
  assert (Nu : 0 < length u) by (pose proof (text_some _ _ _ U); destruct u; [congruence|cbn; lia]). change (DeltaSeqJoint.behind (hx_t K (px j))) with (plc (hx_t K (px j))) in Eb, Le.
  assert (Lb : plc (hx_t K (px j)) n + length u <= length (b_put (bk j))).
  { rewrite <- Lt. change (plc (hx_t K (px j)) n + length t) with (DeltaSeqJoint.behind (hx_t K (px j)) n + length t). rewrite <- (behind_S _ _ _ Et). apply (f_equal (@length _)) in Ez. unfold ReqLineStep.zs in Ez. rewrite length_map, length_app in Ez. change (DeltaSeqJoint.behind (hx_t K (px j)) (S n)) with (plc (hx_t K (px j)) (S n)). unfold octs, bytes in *. lia. }
  assert (Ln : n < length (hx_t K (px j))) by (apply nth_error_Some; congruence).
  destruct (text_at j n R G ltac:(lia) ltac:(lia)) as (i & v & z & Ei & Es & Dv & Tl).
  assert (Ec : (v ++ z) ++ y = u ++ concat (skipn (S n) os)).
  { rewrite <- Es, <- skip_front, <- (rw_text _ _ _ _ Rw), (concat_cut _ _ _ Eu), <- Eb by lia. apply skip_at. reflexivity. }
  assert (Fr : exists r, v = u ++ r).
  { rewrite <- app_assoc in Ec. destruct (two_fronts _ _ _ _ Ec) as [(r & Er)|F]; [|exact F]. destruct Dv as [(m & (a1 & c1 & O1 & _))| ->].
    - rewrite Er in U. rewrite (no_more_text _ _ _ _ _ _ O1 U), app_nil_r in Er. exists []. rewrite app_nil_r. symmetry. exact Er.
    - rewrite app_nil_r in Es. apply (f_equal (@length _)) in Es. rewrite length_skipn in Es. rewrite Er, length_app in Lb. assert (r = []) as -> by (destruct r; [reflexivity|cbn in Lb; unfold octs, bytes in *; lia]). exists []. rewrite app_nil_r in *. symmetry. exact Er. }
  destruct Fr as (r & Er). exists i, u, a, (DeltaSeqJoint.behind os n). split; [exact Ei|]. split; [exact Im|]. split; [eauto|]. intros q Eq. exact (proj2 (text_whole q (Bad i) (own_trim i q Eq) v u r a c (Tl q Eq) U Er)).
Qed.

(** ** In the middle of a body *)
Theorem through_part j sp o k : Run j -> Row_got K row (px j) -> PR.half (ng j) = Some sp -> D.s_cur (ng j) = Some o -> Taken (c_ph (D.o_c o)) k -> exists i,
  nth_error (fo j) (length (D.s_lives (ng j))) = Some i /\ fst sp = plc (hx_t K (px j)) (length (D.s_lives (ng j))) /\ forall q, nth_error qs i = Some q -> Bad i \/ exists r, req_body q = NgxHF.D.bs k ++ r.
Proof.
  intros R G Eh Eo Tk. set (n := length (D.s_lives (ng j))) in *. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ R) as (R1 & R2). destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as ((z0 & Ez) & _).
  destruct (took_row K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) as (os & y & as_ & Rw & Sh & Os & Ll & _).
  pose proof (sq_line V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R2) as Ln.
  assert (Ew : zs (concat os) = D.s_got (ng j) ++ (z0 ++ zs y)) by (rewrite (rw_text _ _ _ _ Rw), zs_app, Ez, <- app_assoc; reflexivity).
  destruct (half_reading on V Call Disp PCall KA CS K0 os as_ Os Sh _ _ _ Ln Ew Eh) as (u & Eu & _). fold n in Eu. destruct (os_at os as_ Os n u Eu) as (a & c & Ea & U).
  destruct (half_taken on V Call Disp PCall KA CS K0 os as_ _ _ _ _ _ Os Ln Ew Eh Eo Tk u a Eu Ea) as (Lp & Lg & Fr). fold n in Lp.
  assert (Eb : length (concat (firstn n os)) = plc (hx_t K (px j)) n).
  { unfold plc. apply len_concat. rewrite <- !firstn_map. transitivity (firstn n (firstn (length (hx_t K (px j))) (len os))); [rewrite firstn_firstn, Nat.min_l by exact Ll; reflexivity|]. f_equal. symmetry. exact (rw_t _ _ _ _ Rw). }
  assert (Lb : plc (hx_t K (px j)) n < length (b_put (bk j))) by (rewrite <- Eb, <- Lp; apply (f_equal (@length _)) in Ez; unfold ReqLineStep.zs in Ez; rewrite length_map, length_app in Ez; unfold octs, bytes in *; lia).
  destruct (text_at j n R G Ll Lb) as (i & v & z & Ei & Es & Dv & Tl). exists i. split; [exact Ei|]. split; [congruence|]. intros q Eq.
  destruct Dv as [(m & (a1 & c1 & O1 & _))| ->].
  - (* the message is whole *) right. assert (Ec : v ++ z ++ y = u ++ concat (skipn (S n) os)).
    { rewrite app_assoc, <- Es, <- skip_front, <- (rw_text _ _ _ _ Rw), (concat_cut _ _ _ Eu), <- Eb by lia. apply skip_at. reflexivity. }
    assert (Ev : v = u) by (destruct (two_fronts _ _ _ _ Ec) as [(r & Er)|(r & Er)]; [rewrite Er in U; rewrite (no_more_text _ _ _ _ _ _ O1 U), app_nil_r in Er; congruence|rewrite Er in O1; rewrite (no_more_text _ _ _ _ _ _ U O1), app_nil_r in Er; congruence]).
    destruct (text_whole q (Bad i) (own_trim i q Eq) v u [] a c (Tl q Eq) U ltac:(rewrite app_nil_r; exact Ev)) as (_ & Ca). rewrite <- (ca_body _ _ Ca). exact Fr.
  - (* it is still written on: take each way to complete it *) rewrite app_nil_r in Es. refine (text_part q (Bad i) (own_trim i q Eq) v _ (Tl q Eq) _ _).
    + intros ->. apply (f_equal (@length _)) in Es. rewrite length_skipn in Es. cbn in Es. unfold octs, bytes in *. lia.
    + intros y' a' c' O'. assert (Hf : concat (firstn n os) = firstn (plc (hx_t K (px j)) n) (b_put (bk j))).
      { pose proof (rw_text _ _ _ _ Rw) as X. rewrite (concat_cut _ _ _ Eu) in X. apply (f_equal (firstn (plc (hx_t K (px j)) n))) in X. rewrite <- Eb in X at 1. rewrite List.firstn_app, Nat.sub_diag, firstn_all in X. cbn [firstn] in X. rewrite app_nil_r in X.
        rewrite X, List.firstn_app, (proj2 (Nat.sub_0_le _ _)) by lia. cbn [firstn]. apply app_nil_r. }
      assert (Ew' : zs (concat (firstn n os ++ [v ++ y'])) = D.s_got (ng j) ++ (z0 ++ zs y')).
      { rewrite concat_app, Hf. cbn [concat]. rewrite app_nil_r, app_assoc, <- Es, firstn_skipn, zs_app, Ez, <- app_assoc. reflexivity. }
      assert (Lo : n < length os) by (apply nth_error_Some; congruence). assert (Lf : length (firstn n os) = n) by (rewrite length_firstn; lia).
      assert (La : length (firstn n as_) = n) by (rewrite length_firstn; pose proof (Forall2_length Os); unfold bytes in *; lia).
      assert (Os' : Forall2 (fun o a => exists c, ReqOctets strict o a c) (firstn n os ++ [v ++ y']) (firstn n as_ ++ [a'])) by (apply Forall2_app; [apply forall2_firstn; exact Os|constructor; [eauto|constructor]]).
      refine (proj2 (proj2 (half_taken on V Call Disp PCall KA CS K0 _ _ _ _ _ _ _ Os' Ln Ew' Eh Eo Tk (v ++ y') a' _ _))); fold n; rewrite nth_error_app2 by lia; [rewrite Lf|rewrite La]; rewrite Nat.sub_diag; reflexivity.
Qed.
End JOINT.
