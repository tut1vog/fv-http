(** * IV639, IV648, IV649, IV651 to IV656: the verdict without IV-O404

    [HccLife] asks that a response which announces the end of its
    connection is the last one on it (IV-O404).  Here that is a result, for
    both connections, from how each program decides: [NgxClose] for nginx,
    [HapClose] for HAProxy.  What takes its place are IV-O406 and IV-O407,
    which say what one bit of each program does; neither speaks of the
    order of responses.

    - [last_up] (IV639): the responses of nginx;
    - [last_client] (IV648): the responses that HAProxy writes;
    - [client_reads] (IV649): so the client that goes on only as told
      ([HccLife.cl_run]) reads the first [c] responses, with no condition.

    The end decision of HCC v1 (IV651, IV652).  [hcc_obs] takes it from the
    last view.  [hcc_ctl] takes it from the control record: whether the
    header of the last response was made with the bit clear ([ctl_end]).
    It is made without looking at a view, and [end_ctl] proves that it fits
    the views.  The end of the connection itself is another fact:
    - [closed_other]: if the last response announced no end, an observation
      that takes the closed connection for the end decision is not
      well-formed;
    - [may_end]: and HAProxy may always close.
    So [EndWF] is about what was decided and announced, not about a socket.

    The verdicts (IV653 to IV656), with no condition on closing:
    [closed_wf], [closed_consistent], [closed_complete], [closed_safe],
    [closed_gap], [closed_viol], [closed_observed].  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser SpRun HSExec.
From FvHttp Require Import RHccI RHop2 RHop5 RResp5 RCore5 RField5.
From FvHttp Require RHop3 RHop4 HCCv1 SNTarget HFTargetUri Client.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc HapRespObs HapRespHop4.
From IVLife Require Import HapLength RespText NgxRespGen NgxRespText NgxServed HapRespOut NgxToClient HccMap HccView HccConn HccLife CloseRules NgxClose HapClose.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The end decision, from the control record *)
Definition ctl_end (a : list bool) : bool := match rev a with b :: _ => negb b | [] => false end.
Lemma ctl_last a i b : nth_error a i = Some b -> S i = length a -> ctl_end a = negb b.
Proof.
  intros E L. destruct a as [|x a] using rev_ind; [destruct i; discriminate E|]. rewrite length_app in L. cbn in L. rewrite nth_error_app2 in E by lia. replace (i - length a) with 0 in E by lia. injection E as <-. unfold ctl_end. rewrite rev_app_distr. reflexivity.
Qed.
Section END.
Variables (V : Type) (o : @iobs V) (pl : list (nat * nat)) (c : nat) (W Rv : list rview) (a : list bool).
Hypotheses (G : ig o = made_for pl) (Sq : Seq pl) (LW : length W = length pl) (La : length a = length W).
(** What a view shows of the end is what the record has. *)
Hypothesis Tie : forall i r b, nth_error W i = Some r -> rclose r = Some b -> nth_error a i = Some (negb b).
Hypothesis Last : forall i, nth_error a i = Some false -> S i = length a.
Theorem last_views : Last_only rclose W.
Proof using Tie Last La. intros i r E Q. rewrite <- La. apply Last. exact (Tie i r true E Q). Qed.
Theorem end_ctl : EndWF rclose o (fst (views_of pl c W Rv)) (ctl_end a).
Proof using All.
  intros s x r b I Iv Eb. destruct (in_views _ _ _ _ Iv) as (i & E & F). assert (Li : i < length W) by (apply nth_error_Some; congruence). pose proof (Tie i r b F Eb) as Ea.
  assert (Np : pl <> []) by (intros ->; destruct i; discriminate E).
  assert (Lr : last_resp o = Some s <-> nth_error pl (length pl - 1) = Some s) by (unfold last_resp; rewrite G; exact (last_made (V := V) pl Np s)). rewrite Lr. split.
  - intros ->. pose proof (Last i Ea) as Lt. split; [rewrite (ctl_last a i _ Ea Lt); reflexivity|]. rewrite <- LW, <- La, <- Lt. cbn [Nat.sub]. rewrite Nat.sub_0_r. exact E.
  - intros (Ee & El). pose proof (seq_nth pl _ _ s Sq E El) as Ei. rewrite (ctl_last a i _ Ea ltac:(lia)), negb_involutive in Ee. exact Ee.
Qed.
(** The closed connection is not this decision. *)
Theorem closed_other i r : nth_error W i = Some r -> S i = length W -> rclose r = Some false -> ~ EndWF rclose o (fst (views_of pl c W Rv)) true.
Proof using G LW.
  clear Tie Last La Sq a. intros F Li Eb Ew. destruct (nth_error pl i) as [s|] eqn:E; [|apply nth_error_None in E; lia]. assert (Np : pl <> []) by (intros ->; destruct i; discriminate E).
  assert (Iv : In (s, r) (fst (views_of pl c W Rv))) by (apply (nth_error_In _ i); cbn [views_of fst]; rewrite nth_combine, E, F; reflexivity).
  assert (I : In (s, Some i) (ig o)) by (rewrite G; apply made_in; exact E). assert (X : false = true); [|discriminate X]. apply (Ew s (Some i) r false I Iv Eb). split; [reflexivity|].
  unfold last_resp. rewrite G. apply (last_made (V := V) pl Np). replace (length pl - 1) with i by lia. exact E.
Qed.
End END.

(** ** The other parts do not look at the end decision, with no response of a connection level *)
Section FLAGS.
Variables (x : @R4.hop4 qview) (cv : list (list (RHccI.span * rview) * list (RHccI.span * rview))) (uv : list (RHccI.span * rview) * list (RHccI.span * rview)) (b1 b2 d1 d2 : bool).
Hypotheses (N1 : forall c o xs s, nth_error (R4.cs x) c = Some (o, xs) -> ~ In (s, None) (ig o)) (N2 : forall s, ~ In (s, None) (ig (R4.up x))).
Local Abbreviation e := (RH (Hop5 x [(b1, [])] (b2, [])) cv uv).
Local Abbreviation e' := (RH (Hop5 x [(d1, [])] (d2, [])) cv uv).
Lemma cons_flags : HCCv1.Consistent e -> HCCv1.Consistent e'.
Proof using N1 N2.
  intros (((A & B & Rest) & Ag) & Tie). split; [split; [split; [|split; [|exact Rest]]|exact Ag]|exact Tie].
  - intros c o xs E. pose proof (A c o xs E) as X. assert (Nc : forall s, ~ In (s, None) (ig o)) by (intros s; exact (N1 c o xs s E)). apply (hccixr_no_conn _ _ _ _ _ Nc) in X. left. exact X.
  - apply (hccixr_no_conn _ _ _ _ _ N2) in B. left. exact B.
Qed.
Lemma complete_flags : HCCv1.Complete e -> HCCv1.Complete e'.
Proof using N1 N2.
  intros (((C4 & _) & Vw) & Cl). split; [split; [split; [exact C4|split; [|split; [|split]]]|exact Vw]|exact Cl].
  - intros c o xs s E I. destruct (N1 c o xs s E I).
  - intros s I. destruct (N2 s I).
  - intros c o xs c1 i s E (_ & (g & Eg) & _). exfalso. apply (N1 c o xs s E). rewrite Eg. apply in_or_app. right. left. reflexivity.
  - intros c1 i s (_ & (g & Eg) & _). exfalso. apply (N2 s). change (ig (R4.up x) = g ++ [(s, None)]) in Eg. rewrite Eg. apply in_or_app. right. left. reflexivity.
Qed.
End FLAGS.

(** ** The responses that nginx may make, under the bit *)
Definition Ans (ds : list request) (i : nat) (b : bool) (u : bytes) : Prop := exists d r, nth_error ds i = Some d /\ nresp_ok r /\ u = ngx_text (req_method d) r /\ nr_keep r = b.
Lemma crun_answers v ds n k a : crun v (length ds) (Ans ds) n k a -> nrun ngx (length ds) (answers_of ds) n.
Proof. intros R. refine (nrun_more _ _ _ _ _ _ (crun_n _ _ _ _ _ _ R)). intros i u (b & d & r & Ed & Ok & Eu & _). exists d, r. auto. Qed.
Lemma same_keep m r r' : nresp_ok r -> nresp_ok r' -> bytes_eqb m s_CONNECT = false -> ngx_text m r = ngx_text m r' -> nr_keep r = nr_keep r'.
Proof.
  intros O O' Nc E. destruct (reads1_same _ _ _ _ _ _ _ _ _ (ngx_reads true m r [] O Nc) (ngx_reads true m r' [] O' Nc) ltac:(rewrite !app_nil_r; exact E)) as (_ & _ & Q). unfold value_of in Q. injection Q as _ _ _ Q.
  destruct (nr_keep r), (nr_keep r'); try reflexivity; discriminate Q.
Qed.
Lemma same_ka ka ka' m why why' r k : nresp_ok k -> r = value_of m k -> bytes_eqb m s_CONNECT = false -> reason_ok why = true -> reason_ok why' = true -> hap_text ka why r = hap_text ka' why' r -> ka = ka'.
Proof.
  intros O -> Nc W W' E. pose proof (put_client_at ka m why _ (value_out m k O) W (value_fits m k O) Nc false []) as R. pose proof (put_client_at ka' m why' _ (value_out m k O) W' (value_fits m k O) Nc false []) as R'. rewrite <- E in R'.
  apply spec_resp_complete in R as (r1 & d & S & (_ & _ & _ & Sf & _)). apply spec_resp_complete in R' as (r2 & d' & S' & (_ & _ & _ & Sf' & _)). rewrite S in S'. injection S' as <- _. cbn [rsp_fields] in *.
  pose proof (Client.persistent_sim 1 _ _ Sf) as P. pose proof (Client.persistent_sim 1 _ _ Sf') as P'. rewrite (put_persistent ka m k O) in P. rewrite (put_persistent ka' m k O) in P'. congruence.
Qed.

(** HAProxy may close the client connection at any time, whatever was
    announced; the records stay. *)
Theorem may_end v K e s z k a : hrun v K e s z k a -> exists s', hrun v K e s' z k a /\ y_fend s' = true /\ y_fcur s' = None /\ y_wr s' = y_wr s /\ y_rd s' = y_rd s /\ y_x s' = y_x s.
Proof.
  intros R. pose (s' := Yst (y_x s) (y_strm s) None (y_fsent s) true (y_bcur s) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s) (y_rd s) (y_wr s)). exists s'. split; [|repeat split].
  assert (X : hrun v K e s' (z ++ []) k (if length (y_wr s') =? length (y_wr s) then a else a ++ [k])); [|cbn [s' y_wr] in X; rewrite Nat.eqb_refl, app_nil_r in X; exact X].
  apply (HRS v K e s z k a s' [] k R); [apply YEnd|cbn; lia| | |].
  - intros w m r E. apply (f_equal (@length _)) in E. rewrite length_app in E. cbn in E. lia.
  - intros _ _ _ E. discriminate E.
  - intros _ E. left. exact E.
Qed.

Section Hops.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops K).
Hypothesis H : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t.
(** The responses, with the bit of each program beside its run. *)
Variables (y : yst) (z : bytes) (ky : bool) (ay : list bool) (n : nst) (kn : bool) (an : list bool) (ds : list request).
Hypotheses (Hr : hrun as_read K (t_front K t) y z ky ay) (Ey : y_x y = t_mid K t).
Hypotheses (Hd : NgxReads.Holds K t ds) (Hn : crun as_read (length ds) (Ans ds) n kn an) (Wi : Wire n y).
Variables (j : nat) (vs : list request) (o : @iobs request) (e2 : @hop2 request) (c : nat).
Hypotheses (Se : Sees K qs us t j vs ds o e2) (L2 : 2 <= j) (Lj : j <= length (HapBack.b_log (x_back (t_mid K t)))).
Hypothesis Sn : SeesNgx y n o e2 c.
Variable cx : HFTargetUri.inbound.
Hypothesis Dq : Forall (Dom cx) qs.
Variables (w more : bytes) (Wu Wc Rc : list rview).
Hypotheses (Ew : z = w ++ more) (Ar : forall i p, nth_error (firstn c (map wr_at (y_wr y))) i = Some p -> snd p <= length w).
Local Abbreviation upl := (places (map snd (made n))).
Local Abbreviation cpl := (map wr_at (y_wr y)).
Hypotheses (Vu : Seen (NgxView ds) (map snd (made n)) Wu) (Vc : Seen (fun _ => PutView y z (ir o)) (y_wr y) Wc) (Vr : Seen (CliView qs w) (firstn c cpl) Rc).
Local Abbreviation Ru := (map (rd_view y) (y_rd y)).
Local Abbreviation f := (qv_of cx).
Local Abbreviation ups := (firstn j (up_w K (t_front K t) (t_mid K t))).
Local Abbreviation Rz := (hrun_z _ _ _ _ _ _ _ Hr).
Local Abbreviation Rn := (crun_answers _ _ _ _ _ Hn).

(** *** IV639 *)
Lemma made_text i u : nth_error (map snd (made n)) i = Some u -> exists sid, nth_error (n_gen n) i = Some (sid, u).
Proof. rewrite made_texts, nth_error_map. destruct (nth_error (n_gen n) i) as [(sid, u')|]; [|discriminate]. intros E. injection E as <-. exists sid. reflexivity. Qed.
Lemma tie_up i r b : nth_error Wu i = Some r -> rclose r = Some b -> nth_error an i = Some (negb b).
Proof.
  intros E Q. destruct (seen_at _ _ _ _ _ Vu E) as (u & Eu & d & g & Ed & Ok & -> & ->). cbn in Q. injection Q as <-. rewrite negb_involutive. destruct (made_text _ _ Eu) as (sid & Eg).
  destruct (ann_says _ _ _ _ _ _ _ _ _ Hn Eg) as (k0 & b & Ea & (d' & g' & Ed' & Ok' & Et & Kb) & Hb). rewrite Ed in Ed'. injection Ed' as <-. rewrite Ea, <- (Hb eq_refl), <- Kb. f_equal.
  assert (Li : i < length ds) by (apply nth_error_Some; congruence). rewrite (ds_two K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds Hd) in Li.
  destruct (nth_error (HapBack.b_log (x_back (t_mid K t))) i) as [p|] eqn:Ep; [|apply nth_error_None in Ep; lia].
  destruct (log_method K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds i d p Hd Ed Ep) as (_ & Nc). symmetry. exact (same_keep _ _ _ Ok Ok' Nc Et).
Qed.
Lemma len_an : length an = length Wu.
Proof. rewrite (ann_len _ _ _ _ _ _ Hn), (proj1 Vu), made_texts, length_map. reflexivity. Qed.
Lemma last_an i : nth_error an i = Some false -> S i = length an.
Proof. intros E. rewrite (ann_len _ _ _ _ _ _ Hn). exact (ngx_last as_read _ _ _ _ _ _ eq_refl eq_refl Hn E). Qed.
Theorem last_up : Last_only rclose Wu.
Proof. exact (last_views Wu an len_an tie_up last_an). Qed.

(** The reason phrase that HAProxy wrote is one that nginx sent. *)
Lemma Wrelay i x m g why : nth_error (y_wr y) i = Some x -> wr_from x = Some (m, g) -> Said y m why -> exists k, nresp_ok k /\ why = nr_why k.
Proof.
  intros Ex Ef Sd. assert (Rl : Relayed y i m) by (exists x, g; auto).
  destruct (relayed_made K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y n ds (z_run _ _ _ _ _ Rz) Ey Hd Rn Wi i m Rl) as (_ & _ & x' & sid & d & k & _ & _ & Eg & _ & _ & Ok).
  exists k. split; [exact Ok|]. exact (said_made K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y z n ds Rz Ey Hd Rn Wi m sid d k why Eg Ok Sd).
Qed.
(** *** IV648.  An answer of HAProxy's own shows nothing, and is asked nothing. *)
Lemma tie_client i r b : nth_error Wc i = Some r -> rclose r = Some b -> nth_error ay i = Some (negb b).
Proof.
  intros E Q. destruct (seen_at _ _ _ _ _ Vc E) as (x & Ex & Pv). destruct (wr_from x) as [(m, g)|] eqn:Ef; [|unfold PutView in Pv; rewrite Ef in Pv; subst r; discriminate Q].
  destruct (put_view K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y z n ds Rz Ey Hd Rn Wi j vs o e2 Se i x m g r Ex Ef Pv) as (q & d & k & ka & _ & Ed & M & Nc & Ok & Eg & At & ->).
  cbn in Q. injection Q as <-. rewrite negb_involutive. destruct (mode_says _ _ _ _ _ _ _ _ _ _ _ Hr Ex Ef) as (k0 & ka' & why & Ea & Sd & At' & Hk). rewrite Ea, <- (Hk eq_refl). f_equal. rewrite At in At'.
  destruct (Wrelay _ _ _ _ _ Ex Ef Sd) as (kk & Okk & ->).
  symmetry. exact (same_ka _ _ _ _ _ _ _ Ok Eg Nc (no_why _ Ok) (no_why _ Okk) At').
Qed.

Lemma len_ay : length ay = length Wc.
Proof. rewrite (mode_len _ _ _ _ _ _ _ Hr), (proj1 Vc). reflexivity. Qed.
Lemma last_ay i : nth_error ay i = Some false -> S i = length ay.
Proof. intros E. rewrite (mode_len _ _ _ _ _ _ _ Hr). eapply hap_last; [| |exact Hr|exact E]; reflexivity. Qed.
Theorem last_client : Last_only rclose Wc.
Proof. exact (last_views Wc ay len_ay tie_client last_ay). Qed.

(** The hypotheses of this section, for a result of [HccLife]. *)
Local Ltac hop := try exact H; try exact Se; try exact Sn; try exact Rz; try exact Rn; try exact last_up; try exact last_client; try eassumption.

(** *** IV649: the client that stops where it is told to reads the first [c] *)
Theorem client_reads eof : c <= length (y_wr y) -> (forall i x, i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None) ->
  cl_run eof w (map req_method (firstn c qs)) 0 = firstn c cpl.
Proof.
  intros Lc Al. assert (X : cl_run eof w (map req_method (firstn c qs)) 0 = firstn c cpl <-> forall i v, S i < c -> nth_error Wc i = Some v -> rclose v <> Some true) by (eapply client_goes; hop).
  apply X. intros i v Li Ev Q. pose proof (last_client i v Ev Q) as L. rewrite (proj1 Vc) in L. lia.
Qed.

(** *** The observation, with the recorded end decisions (IV651) *)
Local Abbreviation obs := (hcc_obs y n o e2 c cx Wu Wc Rc).
Definition hcc_ctl : HCCv1.Observation :=
  RH (Hop5 (vm4 f (hop4_of y o e2)) [(ctl_end ay, [])] (ctl_end an, [])) [views_of cpl c Wc Rc] (views_of upl (length (y_rd y)) Wu Ru).
Lemma no_cl s : ~ In (s, None) (ig (vm f o)). Proof. eapply none_cl; hop. Qed.
Lemma no_up s : ~ In (s, None) (ig (vm f (up e2))). Proof. eapply none_up; hop. Qed.
Lemma no_cs c' o' xs s : nth_error (R4.cs (vm4 f (hop4_of y o e2))) c' = Some (o', xs) -> ~ In (s, None) (ig o').
Proof. destruct c' as [|c']; [|destruct c'; discriminate]. intros E. cbn in E. injection E as <- _. exact (no_cl s). Qed.

(** *** IV653, IV654: the verdicts, with nothing asked of closing *)
Hypotheses (Io : IpOK o) (Iu : IpOK (up e2)).
Theorem closed_wf : HCCv1.WF obs. Proof. eapply hcc_wf; hop. Qed.
Theorem ctl_wf : HCCv1.WF hcc_ctl.
Proof.
  destruct closed_wf as ((W5 & Lv & Fc & (Wup & _) & Ic & Iu') & (S1 & S2 & S3)). split; [|split; [|split; [exact S2|exact S3]]].
  2: { intros [|[|c']] s st r []. }
  split; [split; [exact (proj1 W5)|split; [intros [|[|c']] x s1 s2 []|intros x s1 s2 []]]|]. split; [exact Lv|]. split; [|split; [split; [exact Wup|]|split; [exact Ic|exact Iu']]].
  - intros [|c'] o' xs N; [|destruct c'; discriminate N]. destruct (Fc 0 _ _ N) as (Wc' & _). split; [exact Wc'|]. cbn in N. injection N as <- _.
    refine (end_ctl _ (vm f o) cpl c Wc Rc ay _ _ _ len_ay tie_client last_ay); [cbn [vm ig]; eapply ig_cl; hop|eapply seq_cl; hop|rewrite length_map; exact (proj1 Vc)].
  - refine (end_ctl _ (vm f (up e2)) upl (length (y_rd y)) Wu Ru an _ _ _ len_an tie_up last_an); [cbn [vm ig]; eapply ig_up; hop|eapply seq_up; hop|rewrite places_len; exact (proj1 Vu)].
Qed.
(** The two observations differ only in the end decisions; these are read
    by well-formedness alone. *)
Theorem ctl_consistent : HCCv1.Consistent hcc_ctl <-> HCCv1.Consistent obs.
Proof. split; apply cons_flags; try exact no_cs; exact no_up. Qed.
Theorem ctl_complete : HCCv1.Complete hcc_ctl <-> HCCv1.Complete obs.
Proof. split; apply complete_flags; try exact no_cs; exact no_up. Qed.
Theorem closed_consistent : HCCv1.Consistent hcc_ctl <-> Fits (client_all qs us vs) (length qs) (ip o) /\ Fits ups 2 (ip (up e2)).
Proof. rewrite ctl_consistent. eapply hcc_consistent; hop. Qed.
Theorem closed_complete : HCCv1.Complete hcc_ctl <-> All_relayed y /\ All_ident vs cx.
Proof. rewrite ctl_complete. eapply hcc_complete; hop. Qed.

(** *** IV656 *)
Theorem closed_safe : Fits (client_all qs us vs) (length qs) (ip o) -> Fits ups 2 (ip (up e2)) -> All_relayed y -> All_ident vs cx -> HCCv1.Safe hcc_ctl.
Proof. intros F1 F2 A I. split; [exact ctl_wf|]. split; [apply closed_complete; auto|apply closed_consistent; auto]. Qed.
Theorem closed_gap : Fits (client_all qs us vs) (length qs) (ip o) -> Fits ups 2 (ip (up e2)) -> ~ (All_relayed y /\ All_ident vs cx) -> HCCv1.Gap hcc_ctl.
Proof. intros F1 F2 N. split; [exact ctl_wf|]. split; [intros A; apply N, closed_complete, A|apply closed_consistent; auto]. Qed.
Theorem closed_viol : HCCv1.Viol hcc_ctl <-> ~ (Fits (client_all qs us vs) (length qs) (ip o) /\ Fits ups 2 (ip (up e2))).
Proof. unfold HCCv1.Viol. rewrite closed_consistent. pose proof ctl_wf. tauto. Qed.
End Hops.

(** ** IV655: the main theorem

    [IpOK] is asked for by nothing here: the begun reads give it. *)
Section MAIN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Theorem closed_observed qs us B t y z ky ay n kn an ds j vs o e2 c cx w more Wu Wc Rc :
  Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t ->
  hrun as_read K (t_front K t) y z ky ay -> y_x y = t_mid K t -> NgxReads.Holds K t ds -> crun as_read (length ds) (Ans ds) n kn an -> Wire n y ->
  Sees K qs us t j vs ds o e2 -> 2 <= j -> j <= length (HapBack.b_log (x_back (t_mid K t))) -> SeesNgx y n o e2 c ->
  Forall (Dom cx) qs -> z = w ++ more -> (forall i p, nth_error (firstn c (map wr_at (y_wr y))) i = Some p -> snd p <= length w) ->
  Seen (NgxView ds) (map snd (made n)) Wu -> Seen (fun _ => PutView y z (ir o)) (y_wr y) Wc -> Seen (CliView qs w) (firstn c (map wr_at (y_wr y))) Rc ->
  Begun_client K qs us t o -> Begun_server K t j e2 ->
  let e := hcc_ctl y ay n an o e2 c cx Wu Wc Rc in
  HCCv1.WF e /\ HCCv1.Consistent e /\ (All_relayed y /\ All_ident vs cx -> HCCv1.Safe e) /\ (~ (All_relayed y /\ All_ident vs cx) -> HCCv1.Gap e).
Proof.
  intros H Hr Ey Hd Hn Wi Se L2 Lj Sn Dq Ew Ar Vu Vc Vr B1 B2 e.
  assert (F1 : IpOK o /\ Fits (client_all qs us vs) (length qs) (ip o)) by (eapply begun_c; eassumption).
  assert (F2 : IpOK (up e2) /\ Fits (firstn j (up_w K (t_front K t) (t_mid K t))) 2 (ip (up e2))) by (eapply begun_s; eassumption).
  destruct F1 as (I1 & F1), F2 as (I2 & F2). split; [eapply ctl_wf; eassumption|]. split; [eapply closed_consistent; eauto|]. split; [intros (A & I); eapply closed_safe; eassumption|intros N; eapply closed_gap; eassumption].
Qed.
End MAIN.
