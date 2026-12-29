(** * IV-XII-A, IV945, IV946 and IV949 (file DeltaUp): HAProxy and nginx on
      their connection, as one growing execution of HF-X

    HAProxy is the client here and nginx is the server.  At one state the
    programs have done so many octets, requests and responses ([up_count]);
    the messages are those of [DeltaTexts], the responses are nginx's own
    events ([Item]).

    - [Rel t g]: [g] is an execution of HF-X, with the progress of its
      readings, that has the counts of [t];
    - [up_start]: each state in the domain has one, at rest or not;
    - [up_on]: and it goes on ([g ++ d]) to one of any later state, if the
      run is [Followable];
    - [up_still]: steps that change no count need no event;
    - [up_fork]: two different futures of one state go on from the same
      execution;
    - [up_shows]: the octets of both directions, the requests taken, the
      responses generated and those read by HAProxy are the programs'.

    A step of the programs that changes no count is no event ([d] can be
    empty).  Conditions beside the domain of IV-X: [Stays] and
    [Followable].  [DeltaMute] has why the second is needed.  No verdict of
    IV-X or of SD is used.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets RResp5 RField5.
From FvHttp Require SNTarget HFTargetUri HFNegotiate Ambiguity.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdKeeps HapRelay HapRespSrc HapRespObs HccView.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire HccWhose HccEarlyRun HccXSeen NgxOctets HccOctets HccXLook HapSpans NgxSpans.
From FvHttp Require Import XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView.
From FvHapBridge Require HeadStop.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst.
From FvHttp Require Import RHop4 Response XTwo.
From FvHttp Require Sender HFExact.
From IVLife Require Import HccTwoSafe.
From FvHttp Require Import RRole HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops XTwoEx UHfx UHfx2.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
From FvHttp Require Import HFPersist TREnds TRBook QAFrame QAPace.
From IVDelta Require Import DeltaText DeltaLife DeltaCover DeltaDuo DeltaTexts DeltaNgx.

(** ** Texts of requests *)
Lemma open_req x a c x' : Req strict x a x' c -> field_values s_transfer_encoding (req_fields a) = [] -> persistent (snd (req_version a)) (req_fields a) = true -> Req strict x a x' false.
Proof.
  intros R T P. inversion R as [x0 m tg maj minor fs x1 body tr x2 forced close H Em Tg Ho Cn Bd _ E1 E2 E3 E4]; subst. cbn [req_fields req_version snd] in *. eapply R_intro; try eassumption; [reflexivity|]. intros _. split; [|exact P].
  unfold ReqBody in Bd. destruct (bytes_eqb m s_CONNECT); [destruct Bd as (_ & _ & _ & Fr); inversion Fr; subst; try reflexivity; congruence|]. inversion Bd; subst; try reflexivity; congruence.
Qed.
Lemma head_front o a c : ReqOctets strict o a c -> field_values s_transfer_encoding (req_fields a) = [] -> HeadOf (firstn (length o - length (req_body a)) o) a /\ length (req_body a) <= length o.
Proof.
  intros (_ & O) T. pose proof (Mono.Req_mono _ _ (Mono.profile_le_strict lenient_req) _ _ _ _ (O [])) as R. rewrite app_nil_r in R.
  inversion R as [x m tg maj minor fs x1 body tr x' forced close H Em Tg Ho Cn Bd _ E1 E2 E3 E4]; subst. cbn [req_fields req_body] in *.
  destruct (HFOctets.head_cut _ _ _ _ _ H) as (u & Eu & _ & G). subst o.
  assert (L1 : length x1 = length body) by (unfold ReqBody in Bd; destruct (bytes_eqb m s_CONNECT); [destruct Bd as (-> & _ & <- & _); reflexivity|inversion Bd; subst; rewrite ?app_nil_r; try reflexivity; congruence]).
  split; [|rewrite length_app; lia]. rewrite length_app, <- L1. replace (length u + length x1 - length x1) with (length u) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O.
  exists []. cbn [req_method req_target req_version req_fields fst snd]. split; [apply G|auto].
Qed.
Definition head_size (p : request * bytes) : nat := length (snd p) - length (req_body (fst p)).

(** One event of nginx as the server's response of HF-X. *)
Definition Item (aa : list request) (te : tev) (it : itm) : Prop := i_no it = t_no te /\ i_fin it = t_fin te /\ i_txt it = t_txt te /\
  exists a, nth_error aa (t_no te) = Some a /\ bytes_eqb (req_method a) s_CONNECT = false /\
  if t_fin te then exists r, nresp_ok r /\ t_txt te = ngx_text (req_method a) r /\ i_rsp it = ngx_rsp (req_method a) r /\ i_cl it = negb (nr_keep r) else t_txt te = s100 /\ i_rsp it = go_rsp /\ i_cl it = false.
Lemma item_more aa bb te it : Item aa te it -> Item (aa ++ bb) te it.
Proof. intros (A & B & C & a & Ea & R). do 3 (split; [assumption|]). exists a. split; [exact (nth_old _ _ _ _ Ea)|exact R]. Qed.
Lemma items_texts aa E es : Forall2 (Item aa) E es -> map i_txt es = map t_txt E.
Proof. induction 1 as [|te it E es (_ & _ & T & _) _ IH]; [reflexivity|]. cbn [map]. congruence. Qed.
Lemma items_fins aa E es g : Forall2 (Item aa) E es -> fins es g = length (NgxInterim.tfin (firstn g E)).
Proof.
  intros F. revert g. induction F as [|te it E es (_ & Fi & _) _ IH]; intros [|g]; try reflexivity. unfold fins, NgxInterim.tfin in *. cbn [firstn filter]. rewrite Fi. destruct (t_fin te); cbn [length]; rewrite IH; reflexivity.
Qed.

Lemma put_end E z : HapRelay.Run 0 (map ev_at (NgxInterim.put 0 E)) z -> z = length (NgxInterim.texts E).
Proof.
  enough (H : forall a z, HapRelay.Run a (map ev_at (NgxInterim.put a E)) z -> z = a + length (NgxInterim.texts E)) by exact (H 0 z). clear z. induction E as [|te E IH]; intros a z R; [cbn in *; lia|].
  cbn [NgxInterim.put map ev_at HapRelay.Run] in R. destruct R as (_ & _ & R). rewrite (IH _ _ R). unfold NgxInterim.texts. cbn [map concat]. rewrite length_app. lia.
Qed.

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (cx : HFTargetUri.inbound).
Variable rp : RProfile.
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs us cx).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp).
Local Abbreviation Elog := (elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation ngx t := (nj K (t_e K t)).
Local Abbreviation xn t := (h_n K (t_e K t)).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation otexts t := (otexts K qs t).

(** ** Where the two programs are, on their connection *)
Definition up_count (t : two_st K) : duo :=
  Duo (length (sent_of K (h_s K (t_e K t)))) (length (j_got (ngx t))) (length (j_lives (ngx t))) (working (ngx t)) (reached (otexts t) (ngx t)) (length (x_e (xn t))) (length (i_wire (x_i (xn t)))) (length (p_in (hp t))) (length (l_R (h_l K (t_e K t)))).

(** Beside the domain of IV-X: no request that HAProxy writes to nginx says
    that the connection is to be closed. *)
Definition Stays (t : two_st K) : Prop := forall o a c, In o (otexts t) -> ReqOctets strict o a c -> says_close (req_fields a) = false.
Definition Asked (o : bytes) (a : request) : Prop := ReqOctets strict o a false /\ says_close (req_fields a) = false /\ snd (req_version a) = 1 /\ field_values s_transfer_encoding (req_fields a) = [] /\ req_trailers a = [].
Record Lists (t : two_st K) (ps : list (request * bytes)) (es : list itm) : Prop := mkLists {
  ls_text : map snd ps = otexts t; ls_req : forall p, In p ps -> Asked (snd p) (fst p); ls_item : Forall2 (Item (map fst ps)) (x_e (xn t)) es }.

Section STATE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (En : Env2 t) (St : Stays t).
Local Abbreviation e := (t_e K t).
Local Abbreviation os := (otexts t).
Local Abbreviation j := (ngx t).
Local Abbreviation lives := (j_lives j).
Local Abbreviation E := (x_e (xn t)).
Lemma run_e : Run e. Proof. eapply t_run; exact Rn. Qed.
Lemma env_e : Env K cap B qs us cx e. Proof. exact (e2_env _ _ _ _ _ _ _ En). Qed.
Lemma elog_t : Elog (x_i (xn t)) E.
Proof. exact (eo_ngx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run_e))). Qed.
Lemma parts_t : exists aa n, Parts K Kq C kf cap B qs e aa n.
Proof. exact (parts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx e run_e env_e). Qed.
Lemma going_t : NgxPartial.Going j. Proof. exact (sc_going _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ env_e)). Qed.
Lemma short_t : NgxHF.Short (concat os). Proof. exact (sc_short _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ env_e)). Qed.

(** The requests. *)
Lemma asked_t : exists aa, Forall2 Asked os aa.
Proof.
  destruct env_e as [[S1 S2 S3 S4 S5 S6 S7 S8 S9] _]. destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run_e) as ([H1 H2 H3 H4 H5 _] & _).
  assert (Wr : exists z, had K B (h_s K e) ++ z = xs (map ser qs) ++ xs us) by (destruct (starts_trans _ _ _ H3 S3) as (z & X); exists z; rewrite xs_app in X; symmetry; exact X). destruct Wr as (z & Wr).
  pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t Rn) as Nl.
  destruct (wire_texts K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 H1 Wr S4 S5 S6 _ Nl S7) as (aa & Oa & _ & Each). exists aa.
  apply forall2_nth; [symmetry; exact (Forall2_length Oa)|]. intros k o Eo0. pose proof Eo0 as Eo. change os with (map (whole_text (body_now K qs (h_s K e))) (HB.b_log (p_back (hp t)))) in Eo. rewrite nth_error_map in Eo. destruct (nth_error (HB.b_log (p_back (hp t))) k) as [g|] eqn:Eg; [|discriminate Eo].
  destruct (Each k g Eg) as (i & q & o' & a & _ & Eq & Eo' & Ea & [Co (c & U) _ _]). assert (o' = o) as -> by (change (nth_error os k = Some o') in Eo'; congruence). exists a. split; [exact Ea|].
  assert (Ve : snd (req_version a) = 1) by (rewrite (HapForward.fc_version _ _ Co); apply ser_minor; rewrite Forall_forall in S1; exact (proj1 (S1 q (nth_error_In _ _ Eq)))).
  pose proof (St o a c (nth_error_In _ _ Eo0) U) as Sc. split; [|split; [exact Sc|split; [exact Ve|split; [exact (HapForward.fc_te _ _ Co)|exact (HapForward.fc_trailers _ _ Co)]]]].
  destruct U as (Nu & U). split; [exact Nu|]. intros y. apply (open_req _ _ _ _ (U y)); [exact (HapForward.fc_te _ _ Co)|]. unfold persistent. fold (says_close (req_fields a)). rewrite Sc, Ve. reflexivity.
Qed.
Variables (ps : list (request * bytes)) (es : list itm).
Hypothesis Ls : Lists t ps es.
Local Abbreviation aa := (map fst ps).
Lemma os_req : Forall2 (fun o a => exists c, ReqOctets strict o a c) os aa.
Proof.
  destruct Ls as [L1 L2 _]. rewrite <- L1. clear L1 Ls. induction ps as [|p l IH]; [constructor|]. cbn [map]. constructor; [exists false; exact (proj1 (L2 p (or_introl eq_refl)))|]. apply IH. intros q I. apply L2. right. exact I.
Qed.
Lemma ps_len : length ps = length os. Proof. rewrite <- (ls_text _ _ _ Ls). symmetry. apply length_map. Qed.
Lemma u_is k : U ps k = xlen k os. Proof. unfold U. rewrite (ls_text _ _ _ Ls). reflexivity. Qed.
Lemma w_is g : W es g = length (NgxInterim.texts (firstn g E)). Proof. unfold W, at_. rewrite (items_texts _ _ _ (ls_item _ _ _ Ls)), firstn_map. reflexivity. Qed.
Lemma es_len : length es = length E. Proof. symmetry. exact (Forall2_length (ls_item _ _ _ Ls)). Qed.
Lemma got_t : exists z, enc (concat os) = j_got j ++ z. Proof. destruct parts_t as (a0 & n & Pa). exact (pa_got _ _ _ _ _ _ _ _ _ _ Pa). Qed.
Lemma asks_t (sd : scfg) : Asks sd ps head_size.
Proof.
  intros p I. destruct (ls_req _ _ _ Ls p I) as (O & Sc & Ve & Te & Tr). destruct (head_front _ _ _ O Te) as (H & Lb). split; [exact O|]. split; [|split; [exact Sc|split; [exact H|split; [unfold head_size; lia|lia]]]].
  apply persists_iff. unfold persistent. fold (says_close (req_fields (fst p))). rewrite Sc, Ve. split; [reflexivity|left; lia].
Qed.
Lemma method_t m te a : nth_error E m = Some te -> nth_error aa (t_no te) = Some a -> forall md, (exists l, nth_error lives (t_no te) = Some l /\ Meth (l_end l) md) \/ (t_no te = length lives /\ exists o, j_cur j = Some o /\ o_left o = true /\ Meth (o_req o) md) -> md = req_method a.
Proof.
  intros Em Ea. destruct got_t as (z & Ew). exact (proj2 (number_method on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa os_req short_t _ _ z elog_t Ew going_t (t_no te) a (taken_number _ _ _ _ _ _ _ _ _ _ _ _ te elog_t (nth_error_In _ _ Em)) Ea)).
Qed.
Lemma says_t : Says ps es.
Proof.
  intros k it Ek. destruct (forall2_at _ _ _ (ls_item _ _ _ Ls) k it Ek) as (te & Em & (N & F & Tx & a & Ea & Nc & R)). split; [|split; [|split]].
  - rewrite N, (items_fins _ _ _ k (ls_item _ _ _ Ls)). exact (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ elog_t k te Em).
  - rewrite N. rewrite nth_error_map in Ea. destruct (nth_error ps (t_no te)) as [p|]; [|discriminate Ea]. injection Ea as <-. exists p. split; [reflexivity|]. rewrite Tx. destruct (t_fin te).
    + destruct R as (r & Ok & -> & -> & ->). replace (go (negb (nr_keep r))) with (go_on (nr_keep r)) by (destruct (nr_keep r); reflexivity). exact (ngx_item _ r Ok Nc).
    + destruct R as (-> & -> & ->). exact (s100_item _).
  - rewrite F. destruct (t_fin te); [destruct R as (r & Ok & _ & -> & _); destruct Ok as [Co _ _ _ _ _ _]; cbn [ngx_rsp rsp_status]; lia|destruct R as (_ & -> & ->); repeat split].
  - intros Cl0. rewrite es_len. destruct (t_fin te) eqn:Fe; [|destruct R as (_ & _ & R); congruence]. destruct R as (r & Ok & Et & _ & Ec). rewrite Cl0 in Ec. symmetry in Ec. apply negb_true_iff in Ec.
    destruct (closing_last V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ k te elog_t Em Fe) as (md & r' & Ok' & Et' & La & Ow).
    assert (md = req_method a) as ->. { apply (method_t k te a Em Ea). destruct Ow as [(l & d & El & H & ->)|(Ln & o & Eo & Lo & _ & M)]; [left; exists l; split; [exact El|exact (held_meth _ _ H)]|right; split; [exact Ln|eauto]]. }
    apply La. rewrite <- (same_keep _ r r' Ok Ok' Nc ltac:(congruence)). exact Ec.
Qed.

Theorem fits_t : Fits ps head_size es (up_count t).
Proof.
  destruct parts_t as (a0 & n & Pa). destruct got_t as (z & Ew). pose proof going_t as Go. pose proof short_t as Sh. pose proof os_req as Or.
  assert (Tl : length (TT ps) = length (concat os)) by (unfold TT; rewrite (ls_text _ _ _ Ls); reflexivity).
  destruct (pa_bound _ _ _ _ _ _ _ _ _ _ Pa) as (B1 & B2).
  assert (B3 : length (concat (map HC.text (hlog K e))) <= length (concat os)).
  { change os with (msgs K qs (gof K e)). unfold msgs. change (HB.b_log (p_back (p_of K (g_s K (gof K e))))) with (hlog K e). clear - Pa. pose proof (pa_last _ _ _ _ _ _ _ _ _ _ Pa) as La.
    set (b := body_now K qs (h_s K e)) in *. cbn [gof g_s]. fold b. assert (Q : forall g, In g (hlog K e) -> length (HC.text g) <= length (whole_text b g)).
    { intros g I. apply In_nth_error in I as (k & Ek). destruct (La k g Ek) as [Em|(_ & rest & _ & ->)]; [unfold whole_text; rewrite Em; apply le_n|rewrite length_app; lia]. }
    clear La. induction (hlog K e) as [|g l IH]; [apply le_n|]. cbn [map concat]. rewrite !length_app. pose proof (Q g (or_introl eq_refl)). specialize (IH (fun g0 I => Q g0 (or_intror I))). lia. }
  pose proof (lives_few on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa Or Sh _ _ z elog_t Ew) as Lf.
  assert (Lg : forall k, k <= length lives -> xlen k os <= length (j_got j)).
  { intros [|k] L; [unfold xlen; cbn; lia|]. destruct (nth_some lives k L) as (l & El). exact (life_got on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa Or Sh _ _ z elog_t Ew k l El). }
  assert (Re : xlen (length lives) os <= reached os j <= length (j_got j) /\ reached os j <= xlen (S (length lives)) os).
  { unfold reached. destruct (NgxPartial.ngx_ip j) as [sp|] eqn:Ip; [|split; [split; [apply le_n|exact (Lg _ (le_n _))]|apply xlen_mono; lia]].
    destruct (ip_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa Or Sh _ _ z elog_t Ew Go sp Ip) as (_ & P1 & P2 & P3 & P4). unfold place in *. cbn [fst snd] in *. assert (P0 : fst sp = xlen (length lives) os) by exact P1. split; [split; [rewrite <- P0; lia|exact P4]|exact P3]. }
  destruct (matches K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx e run_e env_e a0 n Pa) as (Mt & _).
  destruct (read_places _ _ _ _ _ _ _ _ (pa_log _ _ _ _ _ _ _ _ _ _ Pa)) as (Rr & Lp & _).
  destruct (texts_out V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ elog_t) as (p & Tx & Pp).
  assert (Rl : length (l_R (h_l K e)) <= length E) by (rewrite Mt, length_firstn, put_len; lia).
  assert (Ps : p_pos (hp t) = W es (length (l_R (h_l K e)))).
  { rewrite w_is. pose proof Mt as Mt'. rewrite put_firstn in Mt'. pose proof Rr as Rr'. rewrite Mt' in Rr'. exact (put_end _ _ Rr'). }
  assert (Wi : length (p_in (hp t)) <= length (i_wire (x_i (xn t)))).
  { destruct (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run_e))) as (zw & W6). cbn [gof g_s g_n] in W6. rewrite W6, length_app. lia. }
  assert (Al : length (NgxInterim.texts E) = length (i_wire (x_i (xn t))) + length p) by (rewrite Tx, length_app; reflexivity).
  split; cbn [up_count u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd].
  - rewrite Tl. lia.
  - rewrite u_is, ps_len. split; [exact Lf|exact (proj1 Re)].
  - rewrite u_is. exact (proj2 Re).
  - intros Wk. unfold working in Wk. destruct (j_cur j) as [o|] eqn:Eo; [|discriminate Wk]. apply andb_true_iff in Wk as (Ho & Lo).
    destruct (NgxPartial.ngx_ip j) as [sp|] eqn:Ip.
    2:{ exfalso. unfold NgxPartial.ngx_ip in Ip. rewrite Eo, Lo in Ip. destruct (Nat.eqb_spec (NgxPartial.taken o) 0) as [T0|]; [|discriminate Ip].
        destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ elog_t) as (i' & E' & L & Ls' & Gt & Cu). destruct (ip_same _ _ Gt Cu) as (Ip' & Gi). assert (Eo1 : j_cur (i_j (x_i (xn t))) = Some o) by exact Eo. rewrite Eo1 in Cu. destruct Cu as (o' & Eo' & A1 & A2 & A3 & A4 & _).
        apply (begun_read on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa Or Sh i' E' z o' L ltac:(rewrite Gt; exact Ew) (Gi Go) Eo' ltac:(congruence) ltac:(congruence)).
        unfold NgxPartial.ngx_ip. rewrite Eo', A2, Lo. replace (NgxPartial.taken o') with (NgxPartial.taken o) by (unfold NgxPartial.taken; rewrite A1, A4; reflexivity). rewrite T0. reflexivity. }
    destruct (ip_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa Or Sh _ _ z elog_t Ew Go sp Ip) as (Ll & P1 & _ & _ & P4).
    change (length lives < length os) in Ll. change (fst sp = fst (HapFwdObs.place os (length lives))) in P1. destruct (nth_some os _ Ll) as (u & Eu). destruct (nth_some ps (length lives) ltac:(rewrite ps_len; exact Ll)) as (q & Eq). exists q. split; [exact Eq|].
    assert (Eu' : snd q = u) by (pose proof (map_nth_error snd _ _ Eq) as X; rewrite (ls_text _ _ _ Ls), Eu in X; congruence).
    pose proof (hand_head on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa Or Sh _ _ z o u (fst q) elog_t Ew Go Eo Lo Ho Eu (map_nth_error fst _ _ Eq)) as H.
    unfold NgxPartial.ngx_ip in Ip. rewrite Eo, Lo in Ip. destruct (NgxPartial.taken o =? 0); [discriminate Ip|]. injection Ip as <-. unfold place in P1. cbn [fst snd] in *. rewrite u_is, <- P1. unfold head_size. rewrite Eu'. change (length (j_got (i_j (x_i (xn t))))) with (length (j_got j)) in P4. lia.
  - rewrite es_len. split; [apply le_n|]. intros k it _ Ek. destruct (forall2_at _ _ _ (ls_item _ _ _ Ls) k it Ek) as (te & Em & (N & _)). rewrite N.
    destruct (taken_number _ _ _ _ _ _ _ _ _ _ _ _ te elog_t (nth_error_In _ _ Em)) as [L|(L & o & Eo & Lo & Ho)]; [left; exact L|right; split; [exact L|]]. unfold working. change (i_j (x_i (xn t))) with j in Eo. rewrite Eo, Ho, Lo. reflexivity.
  - rewrite w_is, firstn_all. split; [lia|]. intros k Lk. rewrite w_is. destruct Pp as [->|(E0 & x & Ex & Lx)].
    + cbn [length] in Al. rewrite <- (firstn_skipn k E) in Al at 1. rewrite NgxInterim.texts_app, length_app in Al. lia.
    + rewrite Ex in Al, Lk |- *. rewrite length_app in Lk. cbn [length] in Lk. rewrite firstn_app, (proj2 (Nat.sub_0_le k (length E0))) by lia. rewrite firstn_O, app_nil_r. rewrite <- (firstn_skipn k E0) in Al at 1. unfold NgxInterim.texts in *. rewrite !map_app, !concat_app, !length_app in Al. cbn [map concat] in Al. rewrite app_nil_r in Al. lia.
  - rewrite <- Ps. auto.
Qed.
End STATE.

(** ** The lists are there, and only grow *)
Lemma asked_one o a a' : Asked o a -> Asked o a' -> a' = a. Proof. intros (O & _ & _ & _ & T) (O' & _). exact (octets_same o a false a' false O O' T). Qed.
Theorem lists_there t : TRun t -> Env2 t -> Stays t -> exists ps es, Lists t ps es.
Proof.
  intros Rn En St. destruct (asked_t t Rn En St) as (bb & Ab). set (ps := combine bb (otexts t)).
  assert (Lb : length bb = length (otexts t)) by (symmetry; exact (Forall2_length Ab)).
  assert (F1 : map fst ps = bb /\ map snd ps = otexts t). { unfold ps. clear - Lb. revert Lb. generalize (otexts t). induction bb as [|b l IH]; intros [|o m] L; try discriminate L; [split; reflexivity|]. destruct (IH m ltac:(cbn in L; congruence)) as (A & B0). cbn [combine map fst snd]. rewrite A, B0. split; reflexivity. }
  destruct F1 as (F1 & F2). assert (Rq : forall p, In p ps -> Asked (snd p) (fst p)).
  { intros p I. apply In_nth_error in I as (k & Ek). destruct (forall2_fwd _ _ _ Ab k (snd p)) as (a & Ea & A); [rewrite <- F2; exact (map_nth_error snd _ _ Ek)|]. rewrite <- F1, (map_nth_error fst _ _ Ek) in Ea. injection Ea as <-. exact A. }
  destruct (forall2_make (fun _ te it => Item bb te it) (x_e (xn t)) 0) as (es & Le & He).
  - intros m te Em. destruct (parts_t t Rn En) as (a0 & n & Pa).
    destruct (ev_message K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx _ (run_e t Rn) (env_e t En) a0 n Pa m te Em) as (x & a & Ex & Ea & Me & Nc & _).
    destruct (forall2_fwd _ _ _ Ab (t_no te) _ (pa_whole _ _ _ _ _ _ _ _ _ _ Pa _ _ Ex)) as (b & Eb & Ab1).
    pose proof (ans_text K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx _ (run_e t Rn) (env_e t En) a0 n Pa m te x Em Ex) as Tx.
    assert (Mb : req_method b = meth_of (snd x)).
    { destruct (forall2_fwd _ _ _ (pa_os _ _ _ _ _ _ _ _ _ _ Pa) (t_no te) _ (pa_whole _ _ _ _ _ _ _ _ _ _ Pa _ _ Ex)) as (a1 & Ea1 & c & U). rewrite Ea in Ea1. injection Ea1 as <-. destruct Ab1 as (O & _ & _ & _ & Tr). rewrite (octets_same _ _ _ _ _ O U Tr) in Me. symmetry. exact Me. }
    destruct (t_fin te) eqn:Fe.
    + destruct Tx as (r & Ok & Et & Nc'). exists (Itm (t_no te) (t_fin te) (ngx_rsp (req_method b) r) (t_txt te) (negb (nr_keep r))). do 3 (split; [reflexivity|]). exists b. split; [exact Eb|]. rewrite Mb. split; [exact Nc'|]. rewrite Fe. exists r. auto.
    + exists (Itm (t_no te) (t_fin te) go_rsp (t_txt te) false). do 3 (split; [reflexivity|]). exists b. split; [exact Eb|]. rewrite Mb, <- Me in *. split; [rewrite Me; congruence|]. rewrite Fe. auto.
  - exists ps, es. split; [exact F2|exact Rq|]. rewrite F1. apply forall2_nth; [exact Le|]. exact He.
Qed.
Lemma asked_front ps ps' : (forall p, In p ps -> Asked (snd p) (fst p)) -> (forall p, In p ps' -> Asked (snd p) (fst p)) -> (exists o, map snd ps' = map snd ps ++ o) -> exists p2, ps' = ps ++ p2.
Proof.
  intros A A' (o & Eo). apply nth_prefix. intros k p Ek. pose proof (map_nth_error snd _ _ Ek) as X. assert (Y : nth_error (map snd ps ++ o) k = Some (snd p)) by (apply nth_old; exact X). rewrite <- Eo, nth_error_map in Y. destruct (nth_error ps' k) as [p'|] eqn:Ek'; [|discriminate Y]. injection Y as Y.
  pose proof (A p (nth_error_In _ _ Ek)) as Q. pose proof (A' p' (nth_error_In _ _ Ek')) as Q'. rewrite Y in Q'. pose proof (asked_one _ _ _ Q Q') as Z. destruct p, p'. cbn in *. congruence.
Qed.

(** ** A step of the programs, for this connection *)
Local Abbreviation One := (i1 Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Lemma sent_grows s l n s' l' : nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) s l n -> sstep K (HapDemuxSem.quiet_stages K Kq C) kf cap s l s' l' ->
  (exists o, sent_of K s' = sent_of K s ++ o) /\ (exists z, p_in (p_of K s') = p_in (p_of K s) ++ z) /\ exists r, l_R l' = l_R l ++ r.
Proof.
  intros Nl S. destruct (put_grows _ _ _ _ _ _ _ _ S) as (_ & o & _ & Eo). destruct (step_keeps _ _ _ _ _ _ _ _ _ _ Nl S) as (z & Rx & Ei & Er & _). eauto 6.
Qed.
Lemma step_t t t' : TRun t -> TStep t t' ->
  length (sent_of K (h_s K (t_e K t))) <= length (sent_of K (h_s K (t_e K t'))) /\ length (p_in (hp t)) <= length (p_in (hp t')) /\ length (l_R (h_l K (t_e K t))) <= length (l_R (h_l K (t_e K t'))) /\
  (x_i (xn t') = x_i (xn t) /\ x_e (xn t') = x_e (xn t) \/ One (x_i (xn t)) (x_e (xn t)) (x_i (xn t')) (x_e (xn t'))).
Proof.
  intros R S. pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t R) as Nl. pose proof (proj2 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (run_e t R))) as Xr.
  destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e t_n] in *; [|do 3 (split; [apply le_n|]); left; auto..].
  destruct S as [c s l r n0 x S|c s l r n0 s' l' S S1 S2|c s l r n0 x S|c s l r n0 n1 S S1 S2]; cbn [h_s h_l h_n h_c h_r] in *; try (do 3 (split; [apply le_n|]); left; auto; fail).
  - destruct (sent_grows _ _ _ _ _ Nl S) as ((o & E1) & (z & E2) & (rx & E3)). rewrite E1, E2, E3, !length_app. do 3 (split; [lia|]). left. auto.
  - do 3 (split; [apply le_n|]). eapply step_one; eassumption.
Qed.
Lemma onward_trans k bd a k1 bd1 a1 k2 bd2 a2 : Onward k bd a k1 bd1 a1 -> Onward k1 bd1 a1 k2 bd2 a2 -> Onward k bd a k2 bd2 a2.
Proof.
  unfold Onward. destruct bd, bd1, bd2; intuition (try discriminate; lia).
Qed.
(** [os]: the messages at the end of the run. *)
Lemma one_onward os aa i E z i' E' z' : Forall2 (fun o a => exists c, ReqOctets strict o a c) os aa -> NgxHF.Short (concat os) -> Elog i E -> Elog i' E' -> One i E i' E' ->
  enc (concat os) = j_got (i_j i) ++ z -> enc (concat os) = j_got (i_j i') ++ z' -> NgxPartial.Going (i_j i) -> NgxPartial.Going (i_j i') ->
  Onward (length (j_lives (i_j i))) (working (i_j i)) (reached os (i_j i)) (length (j_lives (i_j i'))) (working (i_j i')) (reached os (i_j i')).
Proof.
  intros Or Sh R R' S W W' G G'. destruct (one_grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as ((L & Le) & _). destruct (Nat.eq_dec (length (j_lives (i_j i'))) (length (j_lives (i_j i)))) as [Eq|Ne]; [|left; rewrite Le, length_app in *; lia].
  destruct (reach_on on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa Or Sh _ _ z _ _ z' R R' S W W' G G' Eq) as (A & A'). right. split; [symmetry; exact Eq|]. destruct (working (i_j i)); [rewrite (A eq_refl); auto|]. destruct (working (i_j i')); auto.
Qed.
Lemma xlen_app k (u1 u2 : list bytes) : k <= length u1 -> xlen k (u1 ++ u2) = xlen k u1.
Proof. intros L. unfold xlen. rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) L), firstn_O, app_nil_r. reflexivity. Qed.
Lemma reached_more os o j : length (j_lives j) <= length os -> reached (os ++ o) j = reached os j.
Proof. intros L. unfold reached. rewrite xlen_app by exact L. reflexivity. Qed.
Theorem goes_on t t' : TRun t -> Env2 t -> wait_on t t' -> Stays t' ->
  let n := up_count t in let n' := up_count t' in u_sent n <= u_sent n' /\ u_in n <= u_in n' /\ u_gen n <= u_gen n' /\ u_wr n <= u_wr n' /\ u_ar n <= u_ar n' /\ u_rd n <= u_rd n' /\
  Onward (u_done n) (u_body n) (u_at n) (u_done n') (u_body n') (u_at n') /\ exists X, x_e (xn t') = x_e (xn t) ++ X.
Proof.
  intros R E W St. destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp _ _ R E W) as (R' & E').
  destruct (lists_there t' R' E' St) as (ps & es & Ls). pose proof (os_req t' ps es Ls) as Or. pose proof (short_t t' E') as Sh. destruct (got_t t' R' E') as (zf & Ef). set (os := otexts t') in *.
  assert (Q : forall t1, wait_on t t1 -> wait_on t1 t' ->
    u_sent (up_count t) <= u_sent (up_count t1) /\ u_in (up_count t) <= u_in (up_count t1) /\ u_gen (up_count t) <= u_gen (up_count t1) /\ u_wr (up_count t) <= u_wr (up_count t1) /\ u_ar (up_count t) <= u_ar (up_count t1) /\ u_rd (up_count t) <= u_rd (up_count t1) /\
    Onward (length (j_lives (ngx t))) (working (ngx t)) (reached os (ngx t)) (length (j_lives (ngx t1))) (working (ngx t1)) (reached os (ngx t1)) /\ exists X, x_e (xn t1) = x_e (xn t) ++ X).
  { intros t1 W1. induction W1 as [|t1 t2 W1 IH S E2]; intros W2.
    - do 6 (split; [apply le_n|]). split; [right; split; [reflexivity|left; split; [reflexivity|apply le_n]]|exists []; symmetry; apply app_nil_r].
    - assert (W12 : wait_on t1 t') by (eapply wait_trans; [eapply W_step; [apply W_here|exact S|exact E2]|exact W2]). destruct (IH W12) as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & (X & I8)). destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp _ _ R E W1) as (R1 & E1).
      pose proof (TRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 S) as R2. destruct (step_t t1 t2 R1 S) as (S1 & S2 & S3 & S4). cbn [up_count u_sent u_in u_gen u_wr u_ar u_rd] in *.
      assert (Pf : forall t0, TRun t0 -> Env2 t0 -> wait_on t0 t' -> exists z, enc (concat os) = j_got (ngx t0) ++ z).
      { intros t0 R0 E0 W0. destruct (got_t t0 R0 E0) as (z & Ez). destruct (texts_on K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp t0 t' R0 E0 W0) as (_ & (o & Eo)). unfold os. rewrite Eo, concat_app. unfold ReqLineStep.zs in *. rewrite map_app, Ez, <- app_assoc. eexists. reflexivity. }
      split; [lia|]. destruct S4 as [(Q1 & Q2)|S4].
      + unfold nj, x_j in *. rewrite Q1, Q2. do 5 (split; [assumption || lia|]). split; [exact I7|eauto].
      + destruct (one_grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ S4) as (_ & (d & Dg) & (w & Dw) & (X2 & De) & _). destruct (Pf t1 R1 E1 W12) as (z1 & Z1). destruct (Pf t2 R2 E2 W2) as (z2 & Z2).
        pose proof (one_onward os _ _ _ z1 _ _ z2 Or Sh (elog_t t1 R1) (elog_t t2 R2) S4 Z1 Z2 (going_t t1 E1) (going_t t2 E2)) as On.
        unfold nj, x_j in *. rewrite Dg, Dw, De, I8, !length_app. rewrite I8, length_app in I3. do 5 (split; [lia|]). split; [exact (onward_trans _ _ _ _ _ _ _ _ _ I7 On)|]. exists (X ++ X2). symmetry. apply app_assoc. }
  cbv zeta. destruct (Q t' W (W_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8). do 6 (split; [assumption|]). split; [|exact I8].
  cbn [up_count u_done u_body u_at]. destruct (texts_on K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp t t' R E W) as (_ & (o & Eo)). fold os in Eo. rewrite <- (reached_more (otexts t) o (ngx t)), <- Eo; [exact I7|].
  destruct (parts_t t R E) as (a0 & n0 & Pa). destruct (got_t t R E) as (z & Ew). exact (lives_few on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ a0 (pa_os _ _ _ _ _ _ _ _ _ _ Pa) (short_t t E) _ _ z (elog_t t R) Ew).
Qed.
Theorem lists_on t t' ps es : TRun t -> Env2 t -> wait_on t t' -> Stays t' -> Lists t ps es -> exists p2 e2, Lists t' (ps ++ p2) (es ++ e2).
Proof.
  intros R E W St [L1 L2 L3]. destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp _ _ R E W) as (R' & E'). destruct (lists_there t' R' E' St) as (ps' & es' & [M1 M2 M3]).
  destruct (texts_on K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp t t' R E W) as (_ & (o & Eo)). destruct (asked_front ps ps' L2 M2 ltac:(exists o; congruence)) as (p2 & ->).
  destruct (goes_on t t' R E W St) as (_ & _ & _ & _ & _ & _ & _ & (X & Ex)). exists p2, (skipn (length es) es'). split; [exact M1|exact M2|]. rewrite Ex in M3 |- *. apply Forall2_app_inv_l in M3 as (e1 & e2 & F1 & F2 & ->).
  apply Forall2_app; [eapply Forall2_impl; [|exact L3]; intros te it I; rewrite map_app; exact (item_more _ _ _ _ I)|]. replace (length es) with (length e1) by (rewrite <- (Forall2_length F1), <- (Forall2_length L3); reflexivity). rewrite skipn_app, skipn_all, Nat.sub_diag. exact F2.
Qed.

(** ** One execution of HF-X for a run *)
Variables (cd : ccfg) (sd : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (Lv : k_lv sd = Must).
Definition Rel (t : two_st K) (g : list gev) : Prop := exists ps es b x y, Lists t ps es /\ At cd sd ps head_size es g b x y (up_count t).
(** One of the first [g] responses of nginx says that nginx ends the
    connection. *)
Definition Ended (t : two_st K) (g : nat) : Prop := exists k te o a r, k < g /\ nth_error (x_e (xn t)) k = Some te /\ t_fin te = true /\ nth_error (otexts t) (t_no te) = Some o /\ ReqOctets strict o a false /\
  nresp_ok r /\ t_txt te = ngx_text (req_method a) r /\ nr_keep r = false.
(** What HF-X has no step for ([DeltaMute]): of a run from [t] to [t'], that
    it does none of these.
    - after a response that ends the connection nginx reads on;
    - after HAProxy has read such a response it sends on;
    - a 1xx is the last response at [t'], and the request it is for was read
      whole, the reading having ended after [t]. *)
Record Followable (t t' : two_st K) : Prop := mkFollowable {
  fo_shut : Ended t (length (x_e (xn t))) -> length (j_lives (ngx t')) = length (j_lives (ngx t)) /\ working (ngx t') = working (ngx t);
  fo_quit : Ended t (length (l_R (h_l K (t_e K t)))) -> length (sent_of K (h_s K (t_e K t'))) = length (sent_of K (h_s K (t_e K t)));
  fo_mid : forall te, length (x_e (xn t)) < length (x_e (xn t')) -> nth_error (x_e (xn t')) (pred (length (x_e (xn t')))) = Some te -> t_fin te = false -> t_no te < length (j_lives (ngx t')) -> length (j_lives (ngx t)) <= t_no te }.
Lemma shut_ended t ps es g : Lists t ps es -> g <= length (x_e (xn t)) -> shut es g = true -> Ended t g.
Proof.
  intros [L1 L2 L3] Lg H. unfold shut in H. apply existsb_exists in H as (it & I & Cl0). apply In_nth_error in I as (k & Ek). assert (Lk : k < g) by (pose proof (nth_lt _ _ _ Ek) as Q; rewrite length_firstn in Q; lia).
  rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lk) in Ek. destruct (forall2_at _ _ _ L3 k it Ek) as (te & Em & (_ & _ & _ & a & Ea & _ & R)). destruct (t_fin te) eqn:Fe; [|destruct R as (_ & _ & R); congruence]. destruct R as (r & Ok & Tx & _ & Ec).
  rewrite nth_error_map in Ea. destruct (nth_error ps (t_no te)) as [p|] eqn:Ep; [|discriminate Ea]. injection Ea as <-. exists k, te, (snd p), (fst p), r. split; [exact Lk|]. split; [exact Em|]. split; [exact Fe|]. split; [rewrite <- L1; exact (map_nth_error snd _ _ Ep)|].
  split; [exact (proj1 (L2 p (nth_error_In _ _ Ep)))|]. split; [exact Ok|]. split; [exact Tx|]. apply negb_true_iff. congruence.
Qed.
Lemma item_last t ps es it : Lists t ps es -> nth_error es (pred (length (x_e (xn t)))) = Some it -> exists te, nth_error (x_e (xn t)) (pred (length (x_e (xn t)))) = Some te /\ i_no it = t_no te /\ i_fin it = t_fin te.
Proof. intros [_ _ L3] Ek. destruct (forall2_at _ _ _ L3 _ _ Ek) as (te & Em & (A & A' & _)). eauto. Qed.
Theorem up_start t : TRun t -> Env2 t -> Stays t -> exists g, Rel t g.
Proof.
  intros R E St. destruct (lists_there t R E St) as (ps & es & Ls). pose proof (fits_t t R E ps es Ls) as F.
  destruct (lead cd sd ps head_size es P1 P2 Lv (asks_t t ps es Ls sd) (says_t t R E ps es Ls) [] jf 0 0 none (up_count t)) as (g & b & x & y & A).
  - apply lead_start.
  - apply none_fits.
  - exact F.
  - split; cbn [none u_sent u_in u_gen u_wr u_ar u_rd u_done u_body u_at]; try (split; lia); try (intros X; discriminate X); try (intros; lia).
    destruct (length (j_lives (ngx t))) eqn:El; unfold up_count; cbn [u_done u_body u_at]; rewrite El; [right|left; lia]. split; [reflexivity|]. destruct (working (ngx t)); [right; auto|left; split; [reflexivity|lia]].
  - exists g, ps, es, b, x, y. split; [exact Ls|exact A].
Qed.
(** The execution that a state has goes on to one of each later state. *)
Theorem up_on t t' g : TRun t -> Env2 t -> Rel t g -> wait_on t t' -> Stays t' -> Followable t t' -> exists d, Rel t' (g ++ d).
Proof.
  intros R E (ps & es & b & x & y & Ls & A) W St [F1 F2 F3]. destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp _ _ R E W) as (R' & E').
  destruct (lists_on t t' ps es R E W St Ls) as (p2 & e2 & Ls'). pose proof (fits_t t R E ps es Ls) as F. pose proof (fits_t t' R' E' _ _ Ls') as F'.
  pose proof (at_more cd sd head_size ps p2 es e2 g b x y _ A) as A'. destruct (goes_on t t' R E W St) as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & (X & Ex)). cbv zeta in *.
  assert (Le : length es = length (x_e (xn t))) by exact (es_len t ps es Ls).
  pose proof (fits_more head_size ps p2 es e2 (up_count t) F) as Fm.
  destruct (lead cd sd (ps ++ p2) head_size (es ++ e2) P1 P2 Lv (asks_t t' _ _ Ls' sd) (says_t t' R' E' _ _ Ls') g b x y _ (up_count t') A' Fm F') as (d & b' & x' & y' & A2).
  - split; [auto|auto|auto|exact I7|..]; cbn [up_count u_gen u_rd u_done u_body u_sent] in *.
    + intros H. rewrite shut_app in H by lia. exact (F1 (shut_ended t ps es _ Ls (le_n _) H)).
    + intros H. pose proof (proj2 (ft_rd _ _ _ _ F)) as Lr. cbn [up_count u_rd u_gen] in Lr. rewrite shut_app in H by lia. exact (F2 (shut_ended t ps es _ Ls Lr H)).
    + intros it L Ek Fi Ln. destruct (item_last t' _ _ it Ls' Ek) as (te & Em & N & Ft). rewrite N in *. apply (F3 te L Em); congruence || lia.
  - exists d, (ps ++ p2), (es ++ e2), b', x', y'. split; [exact Ls'|exact A2].
Qed.
(** Steps that change no count are no event: the same execution is one of
    the later state too. *)
Theorem up_still t t' g : TRun t -> Env2 t -> Rel t g -> wait_on t t' -> Stays t' -> up_count t' = up_count t -> Rel t' g.
Proof.
  intros R E (ps & es & b & x & y & Ls & A) W St Eq. destruct (lists_on t t' ps es R E W St Ls) as (p2 & e2 & Ls'). exists (ps ++ p2), (es ++ e2), b, x, y. split; [exact Ls'|]. rewrite Eq. exact (at_more cd sd head_size ps p2 es e2 g b x y _ A).
Qed.
(** Two futures of one state share the execution of their past. *)
Corollary up_fork t t1 t2 g : TRun t -> Env2 t -> Rel t g -> wait_on t t1 -> Stays t1 -> Followable t t1 -> wait_on t t2 -> Stays t2 -> Followable t t2 -> exists d1 d2, Rel t1 (g ++ d1) /\ Rel t2 (g ++ d2).
Proof. intros R E Re W1 S1 F1 W2 S2 F2. destruct (up_on _ _ _ R E Re W1 S1 F1) as (d1 & A1). destruct (up_on _ _ _ R E Re W2 S2 F2) as (d2 & A2). eauto. Qed.

(** ** What it shows is what the programs did *)
Lemma list_same {A : Type} (l1 l2 : list A) : length l1 = length l2 -> (forall k x, nth_error l1 k = Some x -> nth_error l2 k = Some x) -> l1 = l2.
Proof. intros L H. destruct (nth_prefix l1 l2 H) as (t & ->). rewrite length_app in L. destruct t; [symmetry; apply app_nil_r|cbn in L; lia]. Qed.
Lemma front_is {A : Type} (l t u : list A) : u = l ++ t -> firstn (length l) u = l.
Proof. intros ->. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r. Qed.
Lemma sent_front t : TRun t -> Env2 t -> exists y, concat (otexts t) = sent_of K (h_s K (t_e K t)) ++ y.
Proof.
  intros Rn En. destruct (env_e t En) as [[S1 S2 S3 S4 S5 S6 S7 S8 S9] _]. destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (run_e t Rn)) as ([H1 H2 H3 H4 H5 _] & _).
  assert (Wr : exists z, had K B (h_s K (t_e K t)) ++ z = xs (map ser qs) ++ xs us) by (destruct (starts_trans _ _ _ H3 S3) as (z & X); exists z; rewrite xs_app in X; symmetry; exact X). destruct Wr as (z & Wr).
  destruct (wire_texts K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 H1 Wr S4 S5 S6 _ (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t Rn) S7) as (aa & _ & (y & Ey) & _).
  destruct (sent_order _ _ _ _ _ _ _ H1) as (Ord & _). eexists. assert (Q : concat (otexts t) = HB.b_put (p_back (hp t)) ++ y) by exact Ey. cbn [gof g_s] in Ord. rewrite Q, Ord. unfold sent_of. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem up_shows t g : TRun t -> Env2 t -> Rel t g -> exists b x y, Paced (QARead.std sd) by_text cd sd g b x y /\
  c_out (fst b) = sent_of K (h_s K (t_e K t)) /\ s_all (snd b) = firstn (length (j_got (ngx t))) (concat (otexts t)) /\ s_out (snd b) = i_wire (x_i (xn t)) /\ c_all (fst b) = p_in (hp t) /\
  length (takes (erase g)) = length (j_lives (ngx t)) /\
  map (fun r => (ri_group r, ri_text r)) (gens (erase g)) = map (fun te => (t_no te, t_txt te)) (x_e (xn t)) /\
  map (fun r => (rd_owner r, rd_final r, (rd_from r, rd_to r))) (reads_in (erase g)) = map (fun e => (ev_no e, ev_fin e, ev_at e)) (l_R (h_l K (t_e K t))).
Proof.
  intros R E (ps & es & b & x & y & Ls & A). destruct A as (m & d & Eb & Iv & (P & [T1 T2 T3 T4 _]) & _). pose proof (fits_t t R E ps es Ls) as F. pose proof (es_len t ps es Ls) as Le.
  destruct (texts_out V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ (elog_t t R)) as (p & Tx & _).
  destruct (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (run_e t R)))) as (zw & W6). cbn [gof g_s g_n] in W6.
  assert (Rt : RR es = NgxInterim.texts (x_e (xn t))) by (unfold RR; rewrite (items_texts _ _ _ (ls_item _ _ _ Ls)); reflexivity). assert (Tt : TT ps = concat (otexts t)) by (unfold TT; rewrite (ls_text _ _ _ Ls); reflexivity).
  exists b, x, y. split; [exact P|]. subst b. cbn [fst snd DeltaDuo.kst DeltaDuo.sst c_out s_all s_out c_all up_count u_sent u_in u_wr u_ar] in *. rewrite Rt, Tt. destruct (sent_front t R E) as (ys & Ys).
  split; [exact (front_is _ _ _ Ys)|]. split; [reflexivity|]. split; [exact (front_is _ _ _ Tx)|]. split; [rewrite W6, <- app_assoc in Tx; exact (front_is _ _ _ Tx)|].
  cbn [up_count u_done u_gen u_rd] in T2, T3, T4. split; [|split].
  - rewrite T2, length_map. unfold num. rewrite length_combine, length_seq, Nat.min_id, length_firstn. pose proof (proj1 (ft_done _ _ _ _ F)) as Ld. cbn [up_count u_done] in Ld. lia.
  - rewrite T3, <- Le, firstn_all, map_map. apply list_same; [rewrite !length_map; unfold num; rewrite length_combine, length_seq, Nat.min_id; exact Le|]. intros k v Ek. rewrite nth_error_map in Ek. destruct (nth_error (num es) k) as [(k', it)|] eqn:Ei; [|discriminate Ek]. injection Ek as <-.
    assert (Lk : k < length es) by (pose proof (nth_lt _ _ _ Ei) as Q; unfold num in Q; rewrite length_combine, length_seq, Nat.min_id in Q; exact Q). destruct (nth_some es k Lk) as (it' & Eit). rewrite (num_nth _ _ _ Eit) in Ei. injection Ei as <- <-.
    destruct (forall2_at _ _ _ (ls_item _ _ _ Ls) k it' Eit) as (te & Em & (N & _ & Txt & _)). rewrite (map_nth_error _ _ _ Em). cbn [ri_ ri_group ri_text snd]. rewrite N, Txt. reflexivity.
  - destruct (parts_t t R E) as (a0 & n & Pa). destruct (matches K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx _ (run_e t R) (env_e t E) a0 n Pa) as (Mt & _).
    set (rr := l_R (h_l K (t_e K t))) in *. assert (Lr : length rr <= length es) by (rewrite Mt, length_firstn, put_len, Le; lia). rewrite T4, map_map.
    assert (Ln : length (num (firstn (length rr) es)) = length rr) by (unfold num; rewrite length_combine, length_seq, Nat.min_id, length_firstn; lia).
    apply list_same; [rewrite !length_map; exact Ln|]. intros k v Ek. rewrite nth_error_map in Ek. destruct (nth_error (num (firstn (length rr) es)) k) as [(k', it)|] eqn:Ei; [|discriminate Ek]. injection Ek as <-.
    assert (Lk : k < length rr) by (rewrite <- Ln; exact (nth_lt _ _ _ Ei)). destruct (nth_some es k ltac:(lia)) as (it' & Eit). assert (Ef : nth_error (firstn (length rr) es) k = Some it') by (rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lk); exact Eit).
    rewrite (num_nth _ _ _ Ef) in Ei. injection Ei as <- <-. destruct (forall2_at _ _ _ (ls_item _ _ _ Ls) k it' Eit) as (te & Em & (N & Fi & Txt & _)).
    pose proof (put_nth _ 0 k te Em) as Q. destruct (nth_some rr k Lk) as (r & Er). pose proof Er as Er'. rewrite Mt, nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lk), Q in Er'. injection Er' as <-. rewrite (map_nth_error _ _ _ Er).
    cbn [rd_ rd_owner rd_final rd_from rd_to fst snd ev_no ev_fin ev_at Nat.add]. unfold W. rewrite (at_next _ _ _ (map_nth_error i_txt _ _ Eit)). fold (W es k). rewrite (w_is t ps es Ls), N, Fi, Txt. reflexivity.
Qed.
End GEN.
