(** * IV611, IV614 to IV620: one run, observed as HCC v1 asks

    The observation of IV-X-C1 ([HapRespHop4.hop4_of]) is put into the
    form of HCC v1 ([HCCv1.Observation]), fixed at SD-II's commit
    0bd617f5718b2e6ee2dda0e9a19eb24073121613, and judged by [HCCv1.WF],
    [HCCv1.Consistent], [HCCv1.Complete].  No definition of HCC v1 is
    touched, none is copied.

    Each component's view of a response is made from what this component
    has itself, not from what another has:
    - [NgxView] (IV614): nginx, from the response it made and the request it
      holds under that number;
    - [rd_view] (IV615): HAProxy at the server connection, from its own
      parse and the method it remembers for that message;
    - [PutView] (IV616): HAProxy at the client connection, from the octets
      that stand at the place and the client request that it read under that
      number.  For an answer of its own nothing is known ([no_view]): this
      model does not look into them;
    - [CliView]: the client, by [Response.spec_resp] on the octets it
      received, for the method of its own request with that number.
    - [client_goes], [client_stops]: a client that goes on only after a
      response which does not announce the end ([cl_run]) reads these.
    That they agree is proved, not put in: [agree_up], [agree_client],
    [relay_views] (IV617 to IV619).

    The verdict (IV620), for the domain of [HapToNgx.Hops] and [HccView.Dom]:
    - [hcc_wf]: the observation is well-formed, if a response that
      announces the end of its connection is the last on it (IV-O404), and
      a begun read has begun;
    - [hcc_consistent]: it is consistent, if and only if the two begun reads
      fit the message they are of;
    - [hcc_complete]: it is complete, if and only if HAProxy answered
      nothing itself and every request the client wrote has a target that HF
      can identify;
    - [hcc_safe], [hcc_viol], [hcc_gap]: so which of the verdicts it gets;
    - [hcc_observed]: if the begun reads are recorded at the octets that arrived, it is
      consistent, and only completeness is open.
    No axiom. *)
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
From IVLife Require Import HapLength RespText NgxRespGen NgxRespText NgxServed HapRespOut NgxToClient HccMap HccView HccConn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The views, each from the component's own data *)
Definition NgxView (ds : list request) (i : nat) (u : bytes) (v : rview) : Prop :=
  exists d r, nth_error ds i = Some d /\ nresp_ok r /\ u = ngx_text (req_method d) r /\ v = resp_view (nr_code r) (Some (req_method d)) (ngx_body (req_method d) r) (negb (nr_keep r)).
Definition rd_view (y : yst) (x : rd) : rview :=
  match nth_error (HapBack.b_log (x_back (y_x y))) (pos_of (rd_sid x) (y_att y)) with
  | Some p => resp_view (rp_code (rd_val x)) (Some (meth_of (snd p))) (rp_body (rd_val x)) (rp_close (rd_val x))
  | None => no_view end.
Definition PutView (y : yst) (z : bytes) (reqs : list ((nat * nat) * request)) (x : wr) (v : rview) : Prop :=
  match wr_from x with
  | Some (m, r) => exists ka why, Said y m why /\ HapRespOut.at_place z (wr_at x) = hap_text ka why r /\
      v = resp_view (rp_code r) (option_map (fun q => req_method (snd q)) (nth_error reqs (pos_of (wr_sid x) (y_own y)))) (rp_body r) (negb ka)
  | None => v = no_view end.
Definition CliView (qs : list request) (w : bytes) (i : nat) (sp : nat * nat) (v : rview) : Prop :=
  exists q eof r rest c, nth_error qs i = Some q /\ spec_resp rstrict eof (req_method q) (skipn (fst sp) w) = RAccept r rest c /\
    v = resp_view (rsp_status r) (Some (req_method q)) (rsp_body r) (negb (persistent 1 (rsp_fields r))).
(** A list of views for a list of things, by number. *)
Definition Seen {S : Type} (P : nat -> S -> rview -> Prop) (l : list S) (vl : list rview) : Prop := length vl = length l /\ forall i s v, nth_error l i = Some s -> nth_error vl i = Some v -> P i s v.
Lemma seen_exists {S : Type} (P : nat -> S -> rview -> Prop) l : (forall i s, nth_error l i = Some s -> exists v, P i s v) -> exists vl, Seen P l vl.
Proof.
  revert P. induction l as [|s l IH]; intros P E; [exists []; split; [reflexivity|intros [|i]; discriminate]|]. destruct (E 0 s eq_refl) as (v & Pv). destruct (IH (fun i => P (Datatypes.S i)) (fun i x N => E (Datatypes.S i) x N)) as (vl & L & A).
  exists (v :: vl). split; [cbn; rewrite L; reflexivity|]. intros [|i] x w Ex Ew; [injection Ex as <-; injection Ew as <-; exact Pv|exact (A i x w Ex Ew)].
Qed.
Lemma seen_at {S : Type} P (l : list S) vl i v : Seen P l vl -> nth_error vl i = Some v -> exists s, nth_error l i = Some s /\ P i s v.
Proof. intros (L & A) E. assert (Li : i < length l) by (rewrite <- L; apply nth_error_Some; congruence). destruct (nth_error l i) as [s|] eqn:Es; [|apply nth_error_None in Es; lia]. exists s. split; [reflexivity|exact (A i s v Es E)]. Qed.

(** What HAProxy announces is what a client reads. *)
Lemma put_persistent (ka : bool) m r : nresp_ok r -> persistent 1 (put_fields ka (value_of m r)) = ka.
Proof.
  intros Ok. rewrite (put_fields_ok ka _ (value_out m r Ok)). destruct Ok as [_ _ _ Pr Mi Po _]. unfold persistent, conn_options. rewrite field_values_app, HapOutput.fv_lower.
  assert (E : field_values s_connection (rp_fields (value_of m r)) = []).
  { cbn [value_of rp_fields]. unfold kept_fields. rewrite !field_values_app, (plain_values _ _ ltac:(right; right; reflexivity) Pr), (plain_values _ _ ltac:(right; right; reflexivity) Mi), (plain_values _ _ ltac:(right; right; reflexivity) Po). reflexivity. }
  rewrite E. destruct ka; reflexivity.
Qed.

(** ** A client that stops (IV-F155)

    [NgxToClient.cl_places] reads one response after the other whatever they
    say.  This client goes on only if the parse of the response before says
    that the connection does ([Response.CKeep], RFC 9112 9.3). *)
Definition CanContinue (c : conn) : bool := match c with CKeep => true | _ => false end.
Fixpoint cl_run (eof : bool) (w : bytes) (ms : list bytes) (pos : nat) : list (nat * nat) :=
  match ms with
  | [] => []
  | m :: ms' => match spec_resp rstrict eof m (skipn pos w) with RAccept _ rest c => let q := length w - length rest in (pos, q) :: (if CanContinue c then cl_run eof w ms' q else []) | _ => [] end
  end.
Lemma cl_run_all eof w ms : forall a (ok : nat -> Prop), length (cl_places rstrict eof w ms a) = length ms ->
  (forall i m p, nth_error ms i = Some m -> nth_error (cl_places rstrict eof w ms a) i = Some p -> exists v rest c, spec_resp rstrict eof m (skipn (fst p) w) = RAccept v rest c /\ (CanContinue c = true <-> ok i)) ->
  (cl_run eof w ms a = cl_places rstrict eof w ms a <-> forall i, S i < length ms -> ok i).
Proof.
  induction ms as [|m ms IH]; intros a ok L F; [split; [intros _ i Li; cbn in Li; lia|reflexivity]|]. cbn [cl_run cl_places] in *. destruct (spec_resp rstrict eof m (skipn a w)) as [v rest c| |] eqn:E; try discriminate L. cbn zeta in *. set (q := length w - length rest) in *.
  destruct (F 0 m (a, q) eq_refl eq_refl) as (v' & rest' & c' & E' & Ok). cbn [fst] in E'. rewrite E in E'. injection E' as <- <- <-. injection L as L. pose proof (IH q (fun i => ok (S i)) L (fun i m' p Em Ep => F (S i) m' p Em Ep)) as I.
  destruct (CanContinue c) eqn:Cc.
  - split; [intros X; injection X as X|intros X; f_equal; apply I; intros i Li; apply X; cbn; lia]. intros [|i] Li; [apply Ok; reflexivity|]. apply (proj1 I X). cbn in Li. lia.
  - destruct ms as [|m1 ms]; [split; [intros _ i Li; cbn in Li; lia|reflexivity]|]. split.
    + intros X. destruct (cl_places rstrict eof w (m1 :: ms) q); [discriminate L|discriminate X].
    + intros X. pose proof (proj2 Ok (X 0 ltac:(cbn; lia))). discriminate.
Qed.
(** Going on is what the fields say. *)
Lemma spec_keeps eof m x r rest c : Response.Resp rstrict eof m x r rest c -> c = (if persistent 1 (rsp_fields r) then CKeep else CClose) -> rsp_version r = (1, 1) ->
  exists r' c', spec_resp rstrict eof m x = RAccept r' rest c' /\ rsp_sim r r' /\ CanContinue c' = persistent 1 (rsp_fields r).
Proof.
  intros R Ec Vr. destruct (spec_resp_complete _ _ _ _ _ _ _ R) as (r' & c' & E & Sm). exists r', c'. split; [exact E|]. split; [exact Sm|]. destruct R as [x0 maj minor st rs fs x1 body tr x' c0 c Hh Hmaj Hb Hc]. cbn [rsp_version rsp_fields] in *. injection Vr as -> ->.
  assert (Lx : length x0 < S (length x0)) by lia. destruct (rhead_exec_complete _ _ _ _ _ _ _ Hh _ Lx) as (fs' & Eh & Hs). destruct (rbody_exec_complete _ _ _ _ _ _ fs' _ _ _ _ _ Hb Hs (S (length x0))) as (tr' & Eb & _); [pose proof (RHead_length _ _ _ _ _ _ _ Hh); lia|].
  unfold spec_resp, resp_exec in E. rewrite Eh in E. cbn [Exec.res_map negb Nat.eqb] in E. rewrite Eb in E. cbn [Exec.res_map] in E. injection E as _ Ek. pose proof (Client.persistent_sim 1 _ _ Hs) as Ps. rewrite <- Ek. destruct (persistent 1 fs) eqn:Pf; subst c.
  - destruct c0; try discriminate Hc. cbn [conn_exec]. rewrite <- Ps. reflexivity.
  - destruct c0; [cbn [conn_exec]; rewrite <- Ps; reflexivity|reflexivity|discriminate Hc].
Qed.

(** ** Two verdicts on a map of views *)
Lemma cons5_of {V : Type} ok1 ok2 fwd (e : @R4.hop4 V) b1 b2 : R4.Cons4 ok1 ok2 fwd e -> Cons5 ok1 ok2 fwd (Hop5 e [(b1, [])] (b2, [])).
Proof.
  intros (A & B & C & D & E & F & G & H & I & J). split; [intros c o xs N; left; exact (A c o xs N)|]. split; [left; exact B|]. split; [exact C|]. split; [exact D|]. split; [exact E|]. split; [exact F|]. split; [exact G|]. split; [exact H|]. split; [exact I|].
  intros a m k n sp v N W. left. exact (J a m k n sp v N W).
Qed.
Lemma crs_none {V : Type} (e : @R4.hop4 V) b1 u c : snd (crs_at (Hop5 e [(b1, [])] u) c) = [].
Proof. destruct c as [|[|c]]; reflexivity. Qed.
Lemma wf5_of {V : Type} (e : @R4.hop4 V) b1 b2 : R4.WF4 e -> WF5 (Hop5 e [(b1, [])] (b2, [])).
Proof. intros W. split; [exact W|]. split; [intros c x s1 s2 I; rewrite crs_none in I; destruct I|intros x s1 s2 []]. Qed.
(** A begun read, in a consistent connection, with a writer seen. *)
Lemma begun_fits {V : Type} ok (o : @iobs V) w : iw o = Some w -> HCCI ok o -> forall sp, ip o = Some sp -> exists sp0 v0, nth_error w (length (ir o)) = Some (sp0, v0) /\ fst sp = fst sp0 /\ snd sp <= snd sp0.
Proof.
  intros Ew (H & _ & (W & _) & (_ & P & _)) sp E. destruct (W w Ew) as (Sp & Vl). destruct (P sp E) as (sp0 & v0 & g & N & A). exists sp0, v0. split; [exact (hw_nth w H Sp Vl _ _ N)|exact A].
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
(** The responses, with their octets. *)
Variables (y : yst) (z : bytes) (n : nst) (ds : list request).
Hypotheses (Rz : zrun code K (t_front K t) y z) (Ey : y_x y = t_mid K t).
Hypotheses (Hd : NgxReads.Holds K t ds) (Rn : nrun ngx (length ds) (answers_of ds) n) (Wi : Wire n y).
Variables (j : nat) (vs : list request) (o : @iobs request) (e2 : @hop2 request) (c : nat).
Hypotheses (Se : Sees K qs us t j vs ds o e2) (L2 : 2 <= j) (Lj : j <= length (HapBack.b_log (x_back (t_mid K t)))).
Hypothesis Sn : SeesNgx y n o e2 c.
(** The views of the requests: *)
Variable cx : HFTargetUri.inbound.
Hypothesis Dq : Forall (Dom cx) qs.
(** and of the responses.  [w]: what the client received. *)
Variables (w more : bytes) (Wu Wc Rc : list rview).
Hypotheses (Ew : z = w ++ more) (Ar : forall i p, nth_error (firstn c (map wr_at (y_wr y))) i = Some p -> snd p <= length w).
Local Abbreviation upl := (places (map snd (made n))).
Local Abbreviation cpl := (map wr_at (y_wr y)).
Hypotheses (Vu : Seen (NgxView ds) (map snd (made n)) Wu) (Vc : Seen (fun _ => PutView y z (ir o)) (y_wr y) Wc) (Vr : Seen (CliView qs w) (firstn c cpl) Rc).
Local Abbreviation Ru := (map (rd_view y) (y_rd y)).
Local Abbreviation f := (qv_of cx).
Local Abbreviation ups := (firstn j (up_w K (t_front K t) (t_mid K t))).

Definition hcc_obs : HCCv1.Observation :=
  RH (Hop5 (vm4 f (hop4_of y o e2)) [(ends_after rclose Wc, [])] (ends_after rclose Wu, [])) [views_of cpl c Wc Rc] (views_of upl (length (y_rd y)) Wu Ru).

(** *** The two connections are used in sequence *)
Lemma ryl : yrun code K (t_front K t) y. Proof. exact (z_run _ _ _ _ _ Rz). Qed.
Lemma svl : Served y (made n). Proof. exact (served_made K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y n ds Ey Hd Rn Wi). Qed.
Lemma wf4l : R4.WF4 (hop4_of y o e2).
Proof. exact (wf4_ngx K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y n ds ryl Ey Hd Rn Wi j vs o e2 c Se L2 Lj Sn). Qed.
Lemma ig_up : ig (up e2) = made_for upl.
Proof. rewrite (sn_made _ _ _ _ _ Sn). exact (up_ig_at y (made n) svl). Qed.
Lemma ic_up : ic (up e2) = taken_as (firstn (length (y_rd y)) upl).
Proof. rewrite (sn_read _ _ _ _ _ Sn), (up_ic_at K _ y ryl), (rd_places K _ y ryl (made n) svl). reflexivity. Qed.
Lemma ig_cl : ig o = made_for cpl.
Proof. rewrite (sn_wrote _ _ _ _ _ Sn). exact (cl_ig_at K _ y ryl). Qed.
Lemma ic_cl : ic o = taken_as (firstn c cpl).
Proof. exact (sn_took _ _ _ _ _ Sn). Qed.
Lemma seq_up : Seq upl.
Proof. destruct wf4l as (_ & ((_ & _ & Q & _) & _) & _). cbn [hop4_of R4.up] in Q. rewrite ig_up, fst_made in Q. exact Q. Qed.
Lemma seq_cl : Seq cpl. Proof. exact (written_seq K _ y ryl). Qed.
Lemma rd_len : length (y_rd y) <= length upl.
Proof. rewrite places_len. exact (so_len _ _ (read_places code K _ eq_refl y _ ryl (sd_arrives _ _ svl))). Qed.
Lemma len_wu : length Wu = length upl. Proof. rewrite places_len. exact (proj1 Vu). Qed.
Lemma len_ru : length Ru = length (firstn (length (y_rd y)) upl). Proof. rewrite length_map, firstn_length_le by exact rd_len. reflexivity. Qed.
Lemma len_rc : length Rc = length (firstn c cpl). Proof. exact (proj1 Vr). Qed.
Lemma len_wc : length Wc = length cpl. Proof. rewrite length_map. exact (proj1 Vc). Qed.
Lemma ds_two : length ds = 2.
Proof. destruct Hd as (Ld & _). rewrite (proj1 (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H)) in Ld. exact Ld. Qed.
Lemma wr_le : length (y_wr y) <= length qs.
Proof. pose proof (wt_le _ (writes code K _ y eq_refl ryl)) as L. rewrite (na_len _ (names code K _ y ryl)) in L. pose proof (got_asked K Kq C kf cap IR BR V Call Disp PCall KR qs us B t H y ryl j L2 Lj). lia. Qed.

(** *** Methods *)
Lemma rd_at_log k x : nth_error (y_rd y) k = Some x -> exists p d, nth_error (HapBack.b_log (x_back (y_x y))) k = Some p /\ nth_error ds k = Some d /\ meth_of (snd p) = req_method d /\ bytes_eqb (req_method d) s_CONNECT = false /\
  rd_view y x = resp_view (rp_code (rd_val x)) (Some (req_method d)) (rp_body (rd_val x)) (rp_close (rd_val x)) /\ exists u, nth_error (map snd (made n)) k = Some u /\ Reads1 true (req_method d) u [] (rd_val x).
Proof.
  intros E. destruct (so_each _ _ (read_places code K _ eq_refl y _ ryl (sd_arrives _ _ svl)) k x E) as (u & p & Eu & Ep & _ & Rd). assert (Mb : length (made n) <= length ds) by (eapply made_bound; eassumption).
  assert (Lk : k < length ds) by (assert (k < length (map snd (made n))) by (apply nth_error_Some; congruence); rewrite length_map in *; lia). destruct (nth_error ds k) as [d|] eqn:Ed; [|apply nth_error_None in Ed; lia].
  rewrite Ey in Ep. destruct (log_method K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds k d p Hd Ed Ep) as (M & Nc). exists p, d. rewrite Ey. split; [exact Ep|]. split; [reflexivity|]. split; [exact M|]. split; [exact Nc|].
  split; [unfold rd_view; rewrite (rd_pos K _ y ryl _ _ E), Ey, Ep, M; reflexivity|]. exists u. split; [exact Eu|]. rewrite <- M. exact Rd.
Qed.
Lemma up_method k sp a d : nth_error ups k = Some (sp, a) -> nth_error ds k = Some d -> req_method d = req_method a.
Proof.
  intros N Ed. destruct (holds_values K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds Hd k d Ed) as (i & x & q & a' & [_ _ _ Ev _] & Co & _). rewrite nth_error_firstn in N. destruct (k <? j); [|discriminate N]. rewrite Ev in N. injection N as _ ->. exact (NgxHF.co_method _ _ Co).
Qed.
Lemma ir_method i q : nth_error qs i = Some q -> exists sp v, nth_error (ir o) i = Some (sp, v) /\ req_method v = req_method q.
Proof.
  intros Eq. pose proof H as [Pq Lq LB St X G W _ _ _ _ _ _ _]. destruct (hap_reads K Kok Kq C kf OK QOK IO HR cap Hcap qs B (t_front K t) us Pq Lq LB St G X W i q Eq) as (v & N & Hv). exists (HapOrigin.span qs i), v. rewrite (se_read _ _ _ _ _ _ _ _ _ Se). split; [exact N|exact (hd_method _ _ Hv)].
Qed.

(** *** IV617: every view lies on a response of the component, for its own request *)
Theorem wf_up : ConnWF qm rmeth (vm f (up e2)) (views_of upl (length (y_rd y)) Wu Ru).
Proof.
  apply (conn_wf qm rmeth (vm f (up e2)) upl (length (y_rd y)) Wu Ru ig_up ic_up seq_up).
  - intros i r sp v Er Ev m m' Em Em'. destruct (seen_at _ _ _ _ _ Vu Er) as (u & _ & d & r' & Ed & _ & _ & ->). cbn in Em. injection Em as <-. cbn [vm ir] in Ev. apply vm_nth in Ev as (v0 & Ev & ->). cbn in Em'. injection Em' as <-.
    rewrite (se_took _ _ _ _ _ _ _ _ _ Se) in Ev. unfold ngx_ir in Ev. rewrite nth_combine, Ed in Ev. destruct (nth_error (ngx_places (t_ngx K t)) i); [|discriminate Ev]. injection Ev as _ <-. reflexivity.
  - intros i r w0 sp v Er Ew0 Ev m m' Em Em'. rewrite nth_error_map in Er. destruct (nth_error (y_rd y) i) as [x|] eqn:Ex; [|discriminate Er]. injection Er as <-. destruct (rd_at_log i x Ex) as (p & d & _ & Ed & _ & _ & Ev' & _). rewrite Ev' in Em. cbn in Em. injection Em as <-.
    cbn [vm iw] in Ew0. rewrite (se_sent _ _ _ _ _ _ _ _ _ Se) in Ew0. injection Ew0 as <-. apply vm_nth in Ev as (v0 & Ev & ->). cbn in Em'. injection Em' as <-. exact (up_method i sp v0 d Ev Ed).
Qed.
Theorem wf_cl : ConnWF qm rmeth (vm f o) (views_of cpl c Wc Rc).
Proof.
  apply (conn_wf qm rmeth (vm f o) cpl c Wc Rc ig_cl ic_cl seq_cl).
  - intros i r sp v Er Ev m m' Em Em'. destruct (seen_at _ _ _ _ _ Vc Er) as (x & Ex & Pv). cbn [vm ir] in Ev. apply vm_nth in Ev as (v0 & Ev & ->). cbn in Em'. injection Em' as <-. unfold PutView in Pv. destruct (wr_from x) as [(k, v1)|]; [|subst r; discriminate Em].
    destruct Pv as (ka & why & _ & _ & ->). rewrite (wr_pos K _ y ryl _ _ Ex), Ev in Em. cbn in Em. congruence.
  - intros i r w0 sp v Er Ew0 Ev m m' Em Em'. destruct (seen_at _ _ _ _ _ Vr Er) as (p & _ & q & eof & r' & rest & cl & Eq & _ & ->). cbn in Em. injection Em as <-.
    cbn [vm iw] in Ew0. rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se) in Ew0. injection Ew0 as <-. apply vm_nth in Ev as (v0 & Ev & ->). cbn in Em'. injection Em' as <-. rewrite (client_all_nth _ _ _ _ _ Eq) in Ev. injection Ev as _ <-. reflexivity.
Qed.

(** *** IV618: on each connection the reader's view is the writer's *)
Theorem agree_up : Agree rokc (views_of upl (length (y_rd y)) Wu Ru).
Proof.
  apply (conn_agree upl (length (y_rd y)) Wu Ru seq_up). intros i a b Ea Eb. destruct (seen_at _ _ _ _ _ Vu Ea) as (u & Eu & d & r & Ed & Ok & -> & ->). rewrite nth_error_map in Eb. destruct (nth_error (y_rd y) i) as [x|] eqn:Ex; [|discriminate Eb]. injection Eb as <-.
  destruct (rd_at_log i x Ex) as (p & d' & _ & Ed' & _ & Nc & -> & u' & Eu' & Rd). rewrite Ed in Ed'. injection Ed' as <-. rewrite Eu in Eu'. injection Eu' as <-.
  destruct (reads1_same _ _ _ _ _ _ _ _ _ Rd (ngx_reads true _ r [] Ok Nc) eq_refl) as (_ & _ & ->). apply rokc_refl.
Qed.
Lemma put_view i x m r v : nth_error (y_wr y) i = Some x -> wr_from x = Some (m, r) -> PutView y z (ir o) x v -> exists q d k ka, nth_error qs i = Some q /\ nth_error ds m = Some d /\ req_method d = req_method q /\ bytes_eqb (req_method q) s_CONNECT = false /\ nresp_ok k /\ r = value_of (req_method q) k /\
  HapRespOut.at_place z (wr_at x) = hap_text ka (nr_why k) r /\ v = resp_view (nr_code k) (Some (req_method q)) (ngx_body (req_method q) k) (negb ka).
Proof.
  intros Ex Ef Pv. unfold PutView in Pv. rewrite Ef in Pv. destruct Pv as (ka & why & Sd & At & ->). assert (Rl : Relayed y i m) by (exists x, r; auto).
  destruct (relayed_made K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y n ds ryl Ey Hd Rn Wi i m Rl) as (_ & _ & x' & sid & d & k & Ex' & Ef' & Eg & _ & Ed & Ok). rewrite Ex in Ex'. injection Ex' as <-. rewrite Ef in Ef'. injection Ef' as ->.
  destruct (relayed_octets K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y z n ds Rz Ey Hd Rn Wi i m Rl) as (_ & q & d' & _ & _ & _ & _ & Eq & Ed' & _ & M & Nc & _). rewrite Ed in Ed'. injection Ed' as <-.
  pose proof (said_made K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y z n ds Rz Ey Hd Rn Wi m sid d k why Eg Ok Sd) as ->. rewrite M in *.
  exists q, d, k, ka. repeat (split; [assumption|]). split; [reflexivity|]. split; [exact At|]. rewrite (wr_pos K _ y ryl _ _ Ex). destruct (ir_method i q Eq) as (sp & v & N & Mv). rewrite N. cbn [option_map snd value_of rp_code rp_body]. rewrite Mv. reflexivity.
Qed.
Theorem agree_client : Agree rokc (views_of cpl c Wc Rc).
Proof.
  apply (conn_agree cpl c Wc Rc seq_cl). intros i a b Ea Eb. destruct (seen_at _ _ _ _ _ Vc Ea) as (x & Ex & Pv). destruct (wr_from x) as [(m, r)|] eqn:Ef.
  2: { unfold PutView in Pv. rewrite Ef in Pv. subst a. repeat split; intros p q E; discriminate E. }
  destruct (put_view i x m r a Ex Ef Pv) as (q & d & k & ka & Eq & _ & _ & Nc & Ok & -> & At & ->). destruct (seen_at _ _ _ _ _ Vr Eb) as (p & Ep & q' & eof & r' & rest & cl & Eq' & Sp & ->). rewrite Eq in Eq'. injection Eq' as <-.
  pose proof (Ar i p Ep) as Lw. rewrite nth_error_firstn in Ep. destruct (i <? c); [|discriminate Ep]. rewrite (map_nth_error wr_at _ _ Ex) in Ep. injection Ep as <-.
  assert (Sn' : fst (wr_at x) <= snd (wr_at x)) by (eapply wr_span; eassumption).
  assert (Cut : skipn (fst (wr_at x)) w = hap_text ka (nr_why k) (value_of (req_method q) k) ++ skipn (snd (wr_at x)) w).
  { rewrite (cut_place w _ Sn' Lw), <- At. f_equal. unfold HapRespOut.at_place. rewrite Ew, skipn_app, firstn_app, length_skipn. replace (snd (wr_at x) - fst (wr_at x) - (length w - fst (wr_at x))) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. }
  destruct (put_client ka (req_method q) (nr_why k) _ (value_out (req_method q) k Ok) (no_why _ Ok) (value_fits (req_method q) k Ok) Nc eof (skipn (snd (wr_at x)) w)) as (cl' & Rd). rewrite <- Cut in Rd.
  apply spec_resp_complete in Rd as (r2 & c2 & E2 & (_ & Sc & _ & Sf & Sb & _)). rewrite Sp in E2. injection E2 as <- _ _. cbn [rsp_status rsp_fields rsp_body value_of rp_code rp_body] in Sc, Sf, Sb. rewrite <- Sc, <- Sb, <- (Client.persistent_sim 1 _ _ Sf), (put_persistent ka _ k Ok). apply rokc_refl.
Qed.

(** *** IV619: what is relayed keeps status, method and role *)
Theorem relay_views : RelayV rfwdc hcc_obs.
Proof.
  intros a m k k' s s' ra rb I Es Es' Ia Ib. cbn [hcc_obs hx h5 h4 vm4 hop4_of R4.fr uvw] in *. apply (fr4_in) in I as (-> & -> & I). apply (rel_relayed K _ y ryl) in I as (Ec & Rl). destruct a as [c' i]. cbn [fst snd] in *. subst c'.
  destruct (relay_ends code K _ y ryl i k Rl) as (_ & _ & x & xr & r & _ & _ & Ex & Er & Ef & Ev & _).
  unfold R4.uinst in Es. cbn [vm4 R4.up vm ic hop4_of] in Es. rewrite ic_up, recs_taken in Es. destruct (nth_error (firstn (length (y_rd y)) upl) k) as [s0|] eqn:E0; [|discriminate Es]. injection Es as ->.
  rewrite vm_cinst in Es'. unfold R4.cinst in Es'. cbn [hop4_of R4.cs nth_error] in Es'. rewrite ig_cl, inst_made in Es'. destruct (nth_error cpl i) as [s1|] eqn:E1; [|discriminate Es']. injection Es' as ->.
  pose proof (at_read upl (length (y_rd y)) Wu Ru seq_up s ra k Ia (cut_nth upl (length (y_rd y)) k s E0)) as Na. pose proof (at_written cpl c Wc Rc seq_cl s' rb i Ib E1) as Nb.
  rewrite nth_error_map, Er in Na. injection Na as <-. destruct (seen_at _ _ _ _ _ Vc Nb) as (x' & Ex' & Pv). rewrite Ex in Ex'. injection Ex' as <-. destruct (put_view i x k r rb Ex Ef Pv) as (q & d & g & ka & _ & Ed & M & _ & _ & Eg & _ & ->).
  destruct (rd_at_log k xr Er) as (_ & d' & _ & Ed' & _ & _ & -> & _). rewrite Ed in Ed'. injection Ed' as <-. rewrite M, Ev, Eg. apply resp_view_fwd.
Qed.

(** *** Statuses *)
Theorem stat_wf : HCCv1.StatWF hcc_obs.
Proof.
  split; [|split].
  - intros c' s st r I. unfold hcc_obs in I. cbn [h5] in I. rewrite crs_none in I. destruct I.
  - intros s st r [].
  - intros k k' st s r I Es Ir st' E. cbn [hcc_obs hx h5 h4 vm4 hop4_of R4.ust uvw] in *. unfold statuses in I. apply in_map_iff in I as (x & Q & I). injection Q as <- <- <-. apply In_nth_error in I as (k & Ek). rewrite (rd_pos K _ y ryl _ _ Ek) in Es.
    unfold R4.uinst in Es. cbn [vm4 R4.up vm ic hop4_of] in Es. rewrite ic_up, recs_taken in Es. destruct (nth_error (firstn (length (y_rd y)) upl) k) as [s0|] eqn:E0; [|discriminate Es]. injection Es as ->.
    pose proof (at_read upl (length (y_rd y)) Wu Ru seq_up s r k Ir (cut_nth upl (length (y_rd y)) k s E0)) as Nr. rewrite nth_error_map, Ek in Nr. injection Nr as <-. destruct (rd_at_log k x Ek) as (_ & d & _ & _ & _ & _ & Rv & _). rewrite Rv in E. cbn in E. congruence.
Qed.

(** *** Views exist *)
Theorem views_exist : (forall i x, i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None) -> exists Wu' Wc' Rc',
  Seen (NgxView ds) (map snd (made n)) Wu' /\ Seen (fun _ => PutView y z (ir o)) (y_wr y) Wc' /\ Seen (CliView qs w) (firstn c cpl) Rc'.
Proof.
  intros Al. destruct (seen_exists (NgxView ds) (map snd (made n))) as (W1 & S1).
  { intros i u Eu. rewrite made_texts, nth_error_map in Eu. destruct (nth_error (n_gen n) i) as [(sid, u')|] eqn:E; [|discriminate Eu]. injection Eu as <-. destruct (gen_source _ _ _ _ _ _ Rn E) as (_ & _ & _ & _ & d & r & Ed & Ok & Et). eexists. exists d, r. cbn [snd]. auto. }
  destruct (seen_exists (fun _ => PutView y z (ir o)) (y_wr y)) as (W2 & S2).
  { intros i x Ex. unfold PutView. destruct (wr_from x) as [(m, r)|] eqn:Ef; [|eauto]. destruct (z_at _ _ _ _ _ _ _ _ _ Rz Ex Ef) as (_ & _ & ka & why & Sd & At). eexists. exists ka, why. auto. }
  destruct (seen_exists (CliView qs w) (firstn c cpl)) as (W3 & S3); [|exists W1, W2, W3; auto].
  intros i p Ep. pose proof (Ar i p Ep) as Lp. rewrite nth_error_firstn in Ep. destruct (Nat.ltb_spec i c) as [Li|]; [|discriminate Ep]. rewrite nth_error_map in Ep. destruct (nth_error (y_wr y) i) as [x|] eqn:Ex; [|discriminate Ep]. injection Ep as <-.
  destruct (wr_from x) as [(m, r)|] eqn:Ef; [|destruct (Al i x Li Ex Ef)].
  destruct (relayed_read K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y z n ds Rz Ey Hd Rn Wi i m w more ltac:(exists x, r; auto) Ew x Ex Lp) as (q & _ & k & _ & Eq & _ & _ & _ & _ & Rd).
  destruct (Rd rstrict false) as (v & cl & E & _). eexists. exists q, false, v, (skipn (snd (wr_at x)) w), cl. auto.
Qed.

(** *** The client obeys what is announced (IV-F155)

    It reads the first [c] responses, stopping where it is told to, exactly
    if none of them but the last announced the end.  That is what IV-O404
    says of the writer; so no response is read after an announced end, and
    IV-O404 is the only thing asked for. *)
Lemma put_goes eof i x v : i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None -> snd (wr_at x) <= length w -> nth_error Wc i = Some v ->
  exists q r cl, nth_error qs i = Some q /\ spec_resp rstrict eof (req_method q) (skipn (fst (wr_at x)) w) = RAccept r (skipn (snd (wr_at x)) w) cl /\ (CanContinue cl = true <-> rclose v <> Some true).
Proof.
  intros Li Ex Nx Lw Ev. destruct Vc as (Lv & Av). pose proof (Av i x v Ex Ev) as Pv. destruct (wr_from x) as [(m, r)|] eqn:Ef; [|destruct (Nx eq_refl)]. destruct (put_view i x m r v Ex Ef Pv) as (q & d & k & ka & Eq & _ & _ & Nc & Ok & -> & At & ->).
  assert (Sn' : fst (wr_at x) <= snd (wr_at x)) by (eapply wr_span; eassumption).
  assert (Cut : skipn (fst (wr_at x)) w = hap_text ka (nr_why k) (value_of (req_method q) k) ++ skipn (snd (wr_at x)) w).
  { rewrite (cut_place w _ Sn' Lw), <- At. f_equal. unfold HapRespOut.at_place. rewrite Ew, skipn_app, firstn_app, length_skipn. replace (snd (wr_at x) - fst (wr_at x) - (length w - fst (wr_at x))) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. }
  pose proof (put_client_at ka (req_method q) (nr_why k) _ (value_out (req_method q) k Ok) (no_why _ Ok) (value_fits (req_method q) k Ok) Nc eof (skipn (snd (wr_at x)) w)) as Rd. rewrite <- Cut in Rd.
  destruct (spec_keeps _ _ _ _ _ _ Rd eq_refl eq_refl) as (r2 & c2 & E2 & _ & Cc). cbn [rsp_fields] in Cc. rewrite (put_persistent ka _ k Ok) in Cc. exists q, r2, c2. split; [exact Eq|]. split; [exact E2|]. rewrite Cc. cbn. destruct ka; cbn; split; congruence.
Qed.
Theorem client_goes eof : c <= length (y_wr y) -> (forall i x, i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None) ->
  (cl_run eof w (map req_method (firstn c qs)) 0 = firstn c cpl <-> forall i v, S i < c -> nth_error Wc i = Some v -> rclose v <> Some true).
Proof.
  intros Lc Al. assert (Aw : forall i x, i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None /\ snd (wr_at x) <= length w).
  { intros i x Li Ex. split; [exact (Al i x Li Ex)|]. apply (Ar i). rewrite nth_error_firstn. apply Nat.ltb_lt in Li. rewrite Li. exact (map_nth_error wr_at _ _ Ex). }
  pose proof (client_places K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y z n ds Rz Ey Hd Rn Wi rstrict eof c w more Ew Lc Aw) as Cp.
  assert (Lq : length (map req_method (firstn c qs)) = c) by (rewrite length_map, firstn_length_le; [reflexivity|pose proof wr_le; lia]).
  rewrite <- Cp. rewrite (cl_run_all eof w _ 0 (fun i => forall v, nth_error Wc i = Some v -> rclose v <> Some true)).
  - rewrite Lq. split; intros X i; [intros v Li; exact (X i Li v)|intros Li v; exact (X i v Li)].
  - rewrite Cp, Lq, firstn_length_le; [reflexivity|rewrite length_map; exact Lc].
  - intros i m p Em Ep. rewrite Cp in Ep. assert (Li : i < c) by (rewrite <- Lq; apply nth_error_Some; congruence). rewrite nth_error_firstn in Ep. pose proof (proj2 (Nat.ltb_lt _ _) Li) as Lb. rewrite Lb, nth_error_map in Ep. destruct (nth_error (y_wr y) i) as [x|] eqn:Ex; [|discriminate Ep]. injection Ep as <-.
    destruct (Aw i x Li Ex) as (Nx & Lx). destruct (nth_error Wc i) as [v|] eqn:Ev; [|apply nth_error_None in Ev; pose proof len_wc as Lw; rewrite length_map in Lw; lia].
    destruct (put_goes eof i x v Li Ex Nx Lx Ev) as (q & r & cl & Eq & E & G). rewrite nth_error_map, nth_error_firstn, Lb, Eq in Em. injection Em as <-. exists r, (skipn (snd (wr_at x)) w), cl. split; [exact E|]. rewrite G. split; [intros Q v' E'; injection E' as <-; exact Q|intros Q; exact (Q v eq_refl)].
Qed.
Corollary client_stops eof : c <= length (y_wr y) -> (forall i x, i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None) -> Last_only rclose Wc ->
  ic o = taken_as (cl_run eof w (map req_method (firstn c qs)) 0).
Proof.
  intros Lc Al Lo. rewrite ic_cl. f_equal. symmetry. apply (client_goes eof Lc Al). intros i v Li Ev Q. pose proof (Lo i v Ev Q) as X. pose proof len_wc as Lw. rewrite length_map in Lw. lia.
Qed.

(** *** Begun reads that were observed

    [ip] shows no begun read, or the octets that have arrived behind the
    last request read, as far as they belong to the next message
    ([HapReqC.begun_client], [HapReqC.begun_server]).  Then the conditions on
    [ip] below hold by themselves ([begun_c], [begun_s]). *)
Definition Begun_client : Prop := ip o = None \/ (waiting K (t_front K t) <> [] /\ exists u, nth_error us 0 = Some u /\
  let a := length (xs (map ser qs)) in ip o = Some (a, Nat.min (a + length (waiting K (t_front K t))) (a + length u))).
Definition Begun_server : Prop := ip (up e2) = None \/ (later K t <> [] /\ by_kernel (t_mid K t) <= j /\ exists u, nth_error (texts (t_mid K t)) 2 = Some u /\
  let a := fst (place (texts (t_mid K t)) 2) in ip (up e2) = Some (a, Nat.min (a + length (later K t)) (a + length u))).
Lemma nonempty_len (l : bytes) : l <> [] -> 0 < length l. Proof. destruct l; [intros N; destruct (N eq_refl)|cbn; lia]. Qed.
Theorem begun_c : Begun_client -> IpOK o /\ Fits (client_all qs us vs) (length qs) (ip o).
Proof.
  intros [E0|(N & u & E & Ei)]; [rewrite E0; split; [intros sp E; congruence|apply fits_none]|]. cbn zeta in Ei. pose proof H as [Pq Lq LB St Xe G W _ _ _ _ _ _ _].
  destruct (begun_client K Kok Kq C kf OK QOK IO HR cap Hcap qs B (t_front K t) us Pq Lq LB St G Xe W vs o (se_behind _ _ _ _ _ _ _ _ _ Se) (se_wrote _ _ _ _ _ _ _ _ _ Se) N) as (u' & E' & F). rewrite E in E'. injection E' as <-. cbn zeta in F. rewrite Ei. split; [|exact F].
  intros sp Q. rewrite Ei in Q. injection Q as <-. cbn [fst snd]. pose proof (nonempty_len _ N). pose proof (texts_of_ne _ _ (se_behind _ _ _ _ _ _ _ _ _ Se)) as Ne. rewrite Forall_forall in Ne. pose proof (nonempty_len _ (Ne u (nth_error_In _ _ E))). lia.
Qed.
Theorem begun_s : Begun_server -> IpOK (up e2) /\ Fits ups 2 (ip (up e2)).
Proof.
  intros [E0|(N & Lk & u & E & Ei)]; [rewrite E0; split; [intros sp E; congruence|apply fits_none]|]. cbn zeta in Ei.
  destruct (begun_server K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H j Lk N) as (u' & E' & _ & F). rewrite E in E'. injection E' as <-. cbn zeta in F. rewrite Ei. split; [|exact F].
  intros sp Q. rewrite Ei in Q. injection Q as <-. cbn [fst snd]. pose proof (nonempty_len _ N). assert (Ne : Forall (fun u : bytes => u <> []) (texts (t_mid K t))) by (pose proof H as []; eapply texts_ne; try eassumption; exact (run_bound K _ _ ho_run)).
  rewrite Forall_forall in Ne. pose proof (nonempty_len _ (Ne u (nth_error_In _ _ E))). lia.
Qed.

(** *** IV620: well-formed *)
Hypotheses (Eu : Last_only rclose Wu) (Ec : Last_only rclose Wc).
Hypotheses (Io : IpOK o) (Iu : IpOK (up e2)).
Theorem hcc_wf : HCCv1.WF hcc_obs.
Proof.
  split; [|exact stat_wf]. split; [exact (wf5_of _ _ _ (vm_wf4 f _ wf4l))|]. split; [cbn; lia|]. split; [|split; [|split]].
  - intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. split; [exact wf_cl|]. exact (end_wf rclose (vm f o) cpl c Wc Rc ig_cl seq_cl len_wc Ec).
  - split; [exact wf_up|]. exact (end_wf rclose (vm f (up e2)) upl (length (y_rd y)) Wu Ru ig_up seq_up len_wu Eu).
  - intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. exact Io.
  - exact Iu.
Qed.

(** IV-O404 is necessary for this observation to be well-formed.  Whether
    the program gives it is another question (IV-F158). *)
Theorem hcc_needs : HCCv1.WF hcc_obs -> Last_only rclose Wu /\ Last_only rclose Wc.
Proof.
  intros ((_ & _ & Fc & (_ & Eu') & _) & _). split; [exact (end_needs rclose (vm f (up e2)) upl (length (y_rd y)) Wu Ru ig_up seq_up len_wu _ Eu')|].
  destruct (Fc 0 _ _ eq_refl) as (_ & Ec'). exact (end_needs rclose (vm f o) cpl c Wc Rc ig_cl seq_cl len_wc _ Ec').
Qed.

(** *** Consistent *)
Lemma none_cl s : ~ In (s, None) (ig (vm f o)). Proof. exact (no_conn_level (vm f o) cpl ig_cl s). Qed.
Lemma none_up s : ~ In (s, None) (ig (vm f (up e2))). Proof. exact (no_conn_level (vm f (up e2)) upl ig_up s). Qed.
Lemma fits_vm (w0 : list ((nat * nat) * request)) k ip0 : (forall sp, ip0 = Some sp -> exists sp0 v0, nth_error (map (vm1 f) w0) k = Some (sp0, v0) /\ fst sp = fst sp0 /\ snd sp <= snd sp0) -> Fits w0 k ip0.
Proof. intros A sp E. destruct (A sp E) as (sp0 & v0 & N & Q). apply vm_nth in N as (v1 & N & _). eauto. Qed.
Theorem hcc_consistent : HCCv1.Consistent hcc_obs <-> Fits (client_all qs us vs) (length qs) (ip o) /\ Fits ups 2 (ip (up e2)).
Proof.
  split.
  - intros (((Cc & Cu & _) & _) & _). cbn [hcc_obs h5 h4 vm4 hop4_of R4.cs R4.up R4.ux] in Cc, Cu. split.
    + pose proof (Cc 0 _ _ eq_refl) as X. apply (proj1 (hccixr_no_conn _ _ _ _ _ none_cl)), hccix_nil in X. apply fits_vm. intros sp E.
      assert (Ew0 : iw (vm f o) = Some (map (vm1 f) (client_all qs us vs))) by (cbn [vm iw]; rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se); reflexivity).
      destruct (begun_fits _ _ _ Ew0 X sp E) as (sp0 & v0 & N & Q). cbn [vm ir] in N. rewrite length_map, (se_read _ _ _ _ _ _ _ _ _ Se) in N. pose proof H as [Pq Lq LB St Xe G W _ _ _ _ _ _ _].
      rewrite (hap_ir_len K Kok Kq C kf OK QOK IO HR cap Hcap qs B (t_front K t) us Pq Lq LB St G Xe W) in N. eauto.
    + apply (proj1 (hccixr_no_conn _ _ _ _ _ none_up)), hccix_nil in Cu. apply fits_vm. intros sp E.
      assert (Ew0 : iw (vm f (up e2)) = Some (map (vm1 f) ups)) by (cbn [vm iw]; rewrite (se_sent _ _ _ _ _ _ _ _ _ Se); reflexivity).
      destruct (begun_fits _ _ _ Ew0 Cu sp E) as (sp0 & v0 & N & Q). cbn [vm ir] in N. rewrite length_map, (se_took _ _ _ _ _ _ _ _ _ Se), (ngx_ir_len K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds Hd) in N. eauto.
  - intros Fi. pose proof (proj2 (cons4_ngx K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y n ds ryl Ey Hd Rn Wi j vs o e2 c Se L2 Lj Sn) Fi) as C4.
    pose proof (cons_views K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H j vs ds o e2 Se L2 Lj cx Dq y C4) as Cv. pose proof (cons5_of _ _ _ _ (ends_after rclose Wc) (ends_after rclose Wu) Cv) as C5.
    split; [split; [exact (HCCv1.cons5_mono hcc_obs C5)|split; [|split; [exact agree_up|exact relay_views]]]|exact (HCCv1.tie_nil hcc_obs eq_refl C5)].
    intros [|c']; [exact agree_client|]. unfold cvw_at. cbn [hcc_obs cvw nth]. destruct c'; intros s a b [].
Qed.

(** *** Complete *)
Definition All_relayed : Prop := Forall (fun x => wr_from x <> None) (y_wr y).
Definition All_ident : Prop := Forall (SNTarget.IdentT cx) (map fview_of vs).
Lemma seen_full {S : Type} P (l : list S) vl : Seen P l vl -> (forall i s v, nth_error l i = Some s -> P i s v -> rfullc v) -> Forall rfullc vl.
Proof. intros Q A. apply Forall_forall. intros v I. apply In_nth_error in I as (i & E). destruct (seen_at _ _ _ _ _ Q E) as (s & Es & Pv). exact (A i s v Es Pv). Qed.
Lemma full_ident sp q : qfull (qv_of cx sp q) -> SNTarget.IdentT cx (fview_of q).
Proof. intros (_ & (u & i & E & T & _) & _). cbn in E. injection E as <-. exact T. Qed.
Theorem hcc_complete : HCCv1.Complete hcc_obs <-> All_relayed /\ All_ident.
Proof.
  split.
  - intros (((C4 & _) & (Fc & _)) & _). split.
    + apply Forall_forall. intros x I Ef. apply In_nth_error in I as (i & Ex). destruct (Fc 0 _ _ eq_refl) as (Fw & _). destruct (Fw (wr_at x) i) as (r & Ir & Fr).
      { change (In (wr_at x, Some i) (ig o)). rewrite ig_cl. apply made_in. exact (map_nth_error wr_at _ _ Ex). }
      pose proof (at_written cpl c Wc Rc seq_cl _ _ i Ir (map_nth_error wr_at _ _ Ex)) as Nr. destruct (seen_at _ _ _ _ _ Vc Nr) as (x' & Ex' & Pv). rewrite Ex in Ex'. injection Ex' as <-. unfold PutView in Pv. rewrite Ef in Pv. subst r. destruct Fr as (Q & _). exact (Q eq_refl).
    + destruct C4 as (Cc & _). destruct (Cc 0 _ _ eq_refl) as (_ & (Vw & _)). unfold All_ident. rewrite Forall_map. apply Forall_forall. intros q I. apply In_nth_error in I as (i & Ei). pose proof (texts_of_len us vs (se_behind _ _ _ _ _ _ _ _ _ Se)) as Lu.
      assert (N : exists sp, nth_error (client_all qs us vs) (length qs + i) = Some (sp, q)).
      { unfold client_all. rewrite nth_combine, places_nth, nth_error_app2, length_map, Nat.add_comm, Nat.add_sub, nth_error_app2, Nat.add_sub, Ei by (rewrite ?length_map; lia). destruct (nth_error us i) as [u|] eqn:Q; [cbn; eauto|]. apply nth_error_None in Q. assert (i < length vs) by (apply nth_error_Some; congruence). lia. }
      destruct N as (sp & N). apply (full_ident sp). apply (Vw (sp, qv_of cx sp q)). change (In (sp, qv_of cx sp q) (RHop3.wof (vm f o))). rewrite vm_wof. unfold RHop3.wof at 1. rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se). apply (nth_error_In _ (length qs + i)). rewrite nth_error_map, N. reflexivity.
  - intros (Al & Id). split; [|split].
    + pose proof (sees_ngx K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y n ds Hd Rn j vs o e2 c Se L2 Lj Sn) as Sr.
      pose proof (proj1 (relays4 K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y (made n) ryl Ey svl j vs ds o e2 c Se L2 Lj Sr)) as Rs.
      split; [split; [|split; [|split; [|split]]]|split].
      * split; [|split; [|split; [|split; [reflexivity|split; [reflexivity|]]]]].
        -- intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. split; [eexists; cbn [vm iw]; rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se); reflexivity|].
           exact (views1 K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H j vs ds o e2 Se L2 Lj cx Dq Id).
        -- eexists. cbn [hcc_obs h5 h4 vm4 hop4_of R4.up vm iw]. rewrite (se_sent _ _ _ _ _ _ _ _ _ Se). reflexivity.
        -- exact (views2 K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H j vs ds o e2 Se L2 Lj cx Dq).
        -- intros a m k k' n' I L. left. apply (rl_drop _ _ _ Rs a m k k' I n'). unfold R4.uinst in L. cbn [hcc_obs h5 h4 vm4 hop4_of R4.up vm ic] in L. rewrite (sn_read _ _ _ _ _ Sn) in L. exact L.
      * intros [|c'] o' xs s N I; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. destruct (none_cl s I).
      * intros s I. destruct (none_up s I).
      * intros [|c'] o' xs c1 i s N (_ & (g & Eg) & _); [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. exfalso. apply (none_cl s). rewrite Eg. apply in_or_app. right. left. reflexivity.
      * intros c1 i s (_ & (g & Eg) & _). exfalso. apply (none_up s). change (ig (R4.up (h4 (h5 hcc_obs)))) with (ig (vm f (up e2))) in Eg. rewrite Eg. apply in_or_app. right. left. reflexivity.
      * intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. apply (conn_full (vm f o) cpl c Wc Rc ig_cl ic_cl len_wc len_rc).
        -- apply (seen_full _ _ _ Vc). intros i x v Ex Pv. destruct (wr_from x) as [(m, r)|] eqn:Ef; [|destruct (proj1 (Forall_forall _ _) Al x (nth_error_In _ _ Ex) Ef)]. destruct (put_view i x m r v Ex Ef Pv) as (q & d & k & ka & _ & _ & _ & _ & _ & _ & _ & ->). apply resp_view_full.
        -- apply (seen_full _ _ _ Vr). intros i s v _ (q & eof & r & rest & cl & _ & _ & ->). apply resp_view_full.
      * apply (conn_full (vm f (up e2)) upl (length (y_rd y)) Wu Ru ig_up ic_up len_wu len_ru).
        -- apply (seen_full _ _ _ Vu). intros i s v _ (d & r & _ & _ & _ & ->). apply resp_view_full.
        -- apply Forall_forall. intros v I. apply in_map_iff in I as (x & <- & I). apply In_nth_error in I as (k & Ex). destruct (rd_at_log k x Ex) as (_ & d & _ & _ & _ & _ & -> & _). apply resp_view_full.
    + intros [|c'] o' xs s N I; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. destruct (none_cl s I).
    + intros s I. destruct (none_up s I).
Qed.

(** *** The verdicts *)
Theorem hcc_safe : Fits (client_all qs us vs) (length qs) (ip o) -> Fits ups 2 (ip (up e2)) -> All_relayed -> All_ident -> HCCv1.Safe hcc_obs.
Proof. intros F1 F2 A I. split; [exact hcc_wf|]. split; [apply hcc_complete; auto|apply hcc_consistent; auto]. Qed.
Theorem hcc_gap : Fits (client_all qs us vs) (length qs) (ip o) -> Fits ups 2 (ip (up e2)) -> ~ (All_relayed /\ All_ident) -> HCCv1.Gap hcc_obs.
Proof. intros F1 F2 N. split; [exact hcc_wf|]. split; [intros A; apply N, hcc_complete, A|apply hcc_consistent; auto]. Qed.
Theorem hcc_viol : HCCv1.Viol hcc_obs <-> ~ (Fits (client_all qs us vs) (length qs) (ip o) /\ Fits ups 2 (ip (up e2))).
Proof. unfold HCCv1.Viol. rewrite hcc_consistent. pose proof hcc_wf. tauto. Qed.
(** With begun reads recorded at these places it is consistent; what is
    left is only whether it is complete. *)
Theorem hcc_observed : Begun_client -> Begun_server -> HCCv1.Consistent hcc_obs /\ (All_relayed /\ All_ident -> HCCv1.Safe hcc_obs) /\ (~ (All_relayed /\ All_ident) -> HCCv1.Gap hcc_obs).
Proof. intros B1 B2. destruct (begun_c B1) as (_ & F1), (begun_s B2) as (_ & F2). split; [apply hcc_consistent; auto|]. split; [intros (A & I); exact (hcc_safe F1 F2 A I)|exact (hcc_gap F1 F2)]. Qed.
End Hops.
