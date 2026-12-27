(** * IV612, IV613: the requests as HCC v1 sees them

    HCC v1 compares fixed views of a request ([RField5.qview]): method, the
    identity of the target (scheme, host, port, path, query, as HF makes
    them), all field values, content, trailers, and where the content
    starts.  [qv_of cx] makes the view of a request held at a place.  [cx]
    is what the connection adds to a target in origin-form (the scheme); it
    is the same for all observers here, plain http.

    The view shows all fields.  The relations of IV-X-B do not: [Held] says
    nothing of Connection, Upgrade, TE and names with "_", and nginx skips
    names that are not letters, digits or "-".  With such a name in a
    request the views do differ ([RField5.fsame] is about every name).  So
    there is a domain, [Dom], and it is a real restriction:
    - every field name is of letters, digits and "-", and none is
      Connection, Upgrade or TE ([dom_name]);
    - HF can make the target's identity ([SNTarget.IdentT]): origin-form,
      which is what the first claim is for, and absolute-form; not "*"
      ([star_out]), authority-form, CONNECT.
    It is asked of the client's requests only; for what HAProxy writes it is
    proved ([sent_names]).

    - [held_view]: HAProxy's view of a request read is the client's;
    - [fwd_view]: what HAProxy writes for it keeps method, target identity,
      content and every end-to-end field ([RField5.qfwd]);
    - [ngx_view]: nginx's view of it is HAProxy's;
    - [full_view]: the views have no part missing ([RField5.qfull]);
    - [cons_views]: so consistency for whole requests gives consistency for
      HCC v1's views, with [qok], [qok] and [qfwd].
    No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HSExec HapHeaders.
From FvHttp Require Import RHccI RHop2 RCore5 RField5.
From FvHttp Require HapReq RHop3 RHop4 SNField SNTarget HFTargetUri HFProxy Deviation HapFull.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require NgxHF HapHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOptions HapRules.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapFwdKeeps HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc HapRespObs HapRespHop4 HccMap.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The view *)
Definition fview_of (q : request) : TwoHop.fview := (req_method q, req_target q, req_fields q, req_body q).
Definition qv_of (cx : HFTargetUri.inbound) (sp : nat * nat) (q : request) : qview :=
  QV (Some (req_method q)) (Some (tview_of cx (fview_of q))) (Some (req_fields q)) (Some (req_body q)) (Some (req_trailers q)) (Some ((snd sp - fst sp) - length (req_body q))).
(** The last part is the length of the head, for a request as written. *)
Lemma start_ser q a : ((a + length (ser q)) - a) - length (req_body q) = length (req_method q ++ SP :: req_target q ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field (req_fields q) ++ CRLF_b).
Proof. unfold ser. repeat (rewrite ?length_app, ?length_cons). lia. Qed.

(** ** The domain *)
Definition own_names : list bytes := [s_connection; H1Ser.s_upgrade; s_te_n].
Definition dom_name (n : bytes) : bool := NgxHF.kept_name n && negb (SNField.memb (lower n) own_names).
Record Dom (cx : HFTargetUri.inbound) (q : request) : Prop := mkDom {
  dm_names : forallb (fun f : field => dom_name (fst f)) (req_fields q) = true;
  dm_target : SNTarget.IdentT cx (fview_of q) }.

(** The asterisk form has no identity in HCC v1, so it is outside [Dom],
    whatever the method.  The results of IV-X-A to IV-X-C2 that do not use
    HCC v1 keep it. *)
Lemma star_out cx q : req_target q = [x2a] -> ~ Dom cx q.
Proof.
  intros E [_ I]. unfold SNTarget.IdentT, SNTarget.tclass_of, SNTarget.supported, fview_of, HFTargetUri.form_of in I. rewrite E in I.
  destruct (req_method q) as [|b1 l]; [vm_compute in I; discriminate I|]. revert I. destruct (bytes_eqb (b1 :: l) s_CONNECT); cbn; discriminate.
Qed.

Lemma alnum_us n : NgxHF.kept_name n = true -> has_us n = false.
Proof.
  unfold NgxHF.kept_name, has_us. induction n as [|b n IH]; [reflexivity|]. cbn [forallb existsb]. rewrite andb_true_iff. intros [A B]. rewrite (IH B), orb_false_r. destruct b; vm_compute in A |- *; congruence.
Qed.
Lemma no_te q : ser_ok q = true -> field_values s_transfer_encoding (req_fields q) = [].
Proof. intros Ok. exact (proj1 (HapForward.ser_parts q Ok)). Qed.
Lemma ser_trailers q : ser_ok q = true -> req_trailers q = [].
Proof. unfold ser_ok. rewrite !andb_true_iff. intros [[[_ T] _] _]. destruct (req_trailers q); [reflexivity|discriminate T]. Qed.
Lemma none_in n fs : field_values n fs = [] <-> forall f, In f fs -> lower (fst f) <> n.
Proof.
  unfold field_values. induction fs as [|f fs IH]; cbn [filter]; [split; [intros _ f []|reflexivity]|]. destruct (bytes_eqb (lower (fst f)) n) eqn:E.
  - split; [discriminate|]. intros A. apply bytes_eqb_eq in E. destruct (A f (or_introl eq_refl) E).
  - split; [|intros A; apply IH; intros g I; exact (A g (or_intror I))]. intros Q g [<-|I]; [intros X; rewrite X in E; assert (Y : bytes_eqb n n = true) by (apply bytes_eqb_eq; reflexivity); congruence|exact (proj1 IH Q g I)].
Qed.
Lemma dom_kept cx q f : Dom cx q -> ser_ok q = true -> In f (req_fields q) -> HapForward.kept f = true /\ NgxHF.kept_name (fst f) = true.
Proof.
  intros [N _] Ok I. rewrite forallb_forall in N. pose proof (N f I) as D. cbn beta in D. unfold dom_name in D. apply andb_true_iff in D as (A & M). split; [|exact A]. apply negb_true_iff in M.
  assert (X : ~ In (lower (fst f)) own_names) by (intros Q; apply SNField.memb_in in Q; congruence). pose proof (proj1 (none_in _ _) (no_te q Ok) f I) as T.
  apply (HapRules.kept_name (lower (fst f))); [rewrite HapReq.has_us_lower; exact (alnum_us _ A)| |reflexivity]. intros [Q|[Q|[Q|[Q|[]]]]]; [apply X; left; exact Q|apply X; right; left; exact Q|apply X; right; right; left; exact Q|exact (T (eq_sym Q))].
Qed.

(** ** What HAProxy holds has the names that came *)
Lemma index_name s f s' o : index false s f = Some (s', o) -> forall g, In g o -> fst g = fst f.
Proof.
  destruct f as [n v]. unfold index. intros E. repeat match type of E with
  | context [let (_, _) := ?x in _] => destruct x
  | context [match ?x with _ => _ end] => destruct x
  end; try discriminate E; injection E as _ <-; intros g I; cbn in I; repeat (destruct I as [<-|I]; [reflexivity|]); destruct I.
Qed.
Lemma index_names fs : forall s0 s out, index_all false s0 fs = Some (s, out) -> forall g, In g out -> exists f, In f fs /\ fst g = fst f.
Proof.
  induction fs as [|f fs IH]; intros s0 s out E g I; cbn [index_all] in E; [injection E as _ <-; destruct I|].
  destruct (index false s0 f) as [[s1 o]|] eqn:Ei; [|discriminate E]. destruct (index_all false s1 fs) as [[s2 o']|] eqn:Ea; [|discriminate E]. injection E as _ <-.
  apply in_app_iff in I as [I|I]; [exists f; split; [left; reflexivity|exact (index_name _ _ _ _ Ei g I)]|]. destruct (IH _ _ _ Ea g I) as (f' & I' & Q). exists f'. split; [right; exact I'|exact Q].
Qed.
Definition NamesFrom (q v : request) : Prop := forall g, In g (req_fields v) -> exists f, In f (req_fields q) /\ fst g = fst f.

Lemma filter_all {T : Type} (p : T -> bool) l : (forall x, In x l -> p x = true) -> filter p l = l.
Proof. induction l as [|x l IH]; intros A; [reflexivity|]. cbn. rewrite (A x (or_introl eq_refl)), IH; [reflexivity|intros z I; exact (A z (or_intror I))]. Qed.
Lemma held_same cx q v : Dom cx q -> ser_ok q = true -> Held q v -> NamesFrom q v -> req_fields v = req_fields q.
Proof.
  intros D Ok Hv N. pose proof (hd_fields _ _ Hv) as F. rewrite (filter_all HapForward.kept (req_fields q)) in F by (intros f I; exact (proj1 (dom_kept cx q f D Ok I))). rewrite <- F. symmetry. apply filter_all.
  intros g I. destruct (N g I) as (f & If & E). pose proof (proj1 (dom_kept cx q f D Ok If)) as K. unfold HapForward.kept in *. rewrite E. exact K.
Qed.

(** ** What HAProxy writes has only names that nginx keeps *)
Lemma sent_names cx q a : Dom cx q -> ser_ok q = true -> ser_ok a = true -> FwdMore q a -> forall f, In f (req_fields a) -> NgxHF.kept_name (fst f) = true.
Proof.
  intros D Ok Oa [C U Us _ _] f I. destruct (HapForward.kept f) eqn:K.
  - assert (J : In f (map HapHtx.lower_hdr (filter HapForward.kept (req_fields q)))) by (rewrite <- (HapForward.fc_fields _ _ C); apply filter_In; auto).
    apply in_map_iff in J as (g & <- & J). apply filter_In in J as (J & _). unfold HapHtx.lower_hdr. cbn [fst]. rewrite name_lower. exact (proj2 (dom_kept cx q g D Ok J)).
  - pose proof (proj1 (none_in _ _) (no_te a Oa) f I) as T. pose proof (proj1 (none_in _ _) U f I) as Uf. unfold HapForward.kept in K. rewrite !andb_false_iff, !negb_false_iff in K. rewrite <- name_lower. destruct K as [[[[K|K]|K]|K]|K].
    + rewrite <- HapReq.has_us_lower in K. destruct (proj1 (none_in _ _) (Us _ K) f I eq_refl).
    + apply bytes_eqb_eq in K. rewrite K. reflexivity.
    + apply bytes_eqb_eq in K. destruct (Uf K).
    + apply bytes_eqb_eq in K. rewrite K. reflexivity.
    + apply bytes_eqb_eq in K. destruct (T K).
Qed.

(** ** Equal views *)
Lemma agree_eq {T : Type} (x : T) : RHop4.agree eq (Some x) (Some x).
Proof. intros a b E E'. rewrite E in E'. injection E' as <-. reflexivity. Qed.
Lemma fsame_refl fs : fsame fs fs.
Proof. intros n. apply SNField.fkeep_eq. reflexivity. Qed.
Lemma qok_same cx sp q v : req_method v = req_method q -> req_target v = req_target q -> req_fields v = req_fields q -> req_body v = req_body q -> req_trailers v = req_trailers q -> qok (qv_of cx sp q) (qv_of cx sp v).
Proof.
  intros E1 E2 E3 E4 E5. unfold qv_of, fview_of. rewrite E1, E2, E3, E4, E5. repeat split; try apply agree_eq; intros a b E E'; cbn in E, E'; injection E as <-; injection E' as <-; apply fsame_refl.
Qed.
Theorem held_view cx sp q v : Dom cx q -> ser_ok q = true -> Held q v -> NamesFrom q v -> qok (qv_of cx sp q) (qv_of cx sp v).
Proof.
  intros D Ok Hv N. pose proof (held_same cx q v D Ok Hv N) as F. destruct Hv as [M T _ Bo _ Tr]. apply qok_same; try assumption. rewrite Tr. symmetry. exact (ser_trailers q Ok).
Qed.
Theorem ngx_view cx cx' sp q a c : Dom cx q -> ser_ok q = true -> ser_ok a = true -> FwdMore q a -> NgxHF.Corresponds a c -> qok (qv_of cx' sp a) (qv_of cx' sp c).
Proof.
  intros D Ok Oa Mo [M T _ F Bo Tr]. apply qok_same; try assumption; [|rewrite Tr; symmetry; exact (ser_trailers a Oa)]. rewrite F. unfold NgxHF.kept. apply filter_all. intros f I. exact (sent_names cx q a D Ok Oa Mo f I).
Qed.

(** The target's identity depends on method, target and Host. *)
Lemma tview_same cx q a : req_method a = req_method q -> req_target a = req_target q -> field_values s_host (req_fields a) = field_values s_host (req_fields q) -> tview_of cx (fview_of a) = tview_of cx (fview_of q).
Proof.
  intros M T Ho. assert (I : SNTarget.hident cx (fview_of a) = SNTarget.hident cx (fview_of q)).
  { unfold SNTarget.hident, HFTargetUri.target_of, HFTargetUri.host_field, fview_of. cbn [SNTarget.hreq req_method req_target req_fields]. rewrite M, T, Ho. reflexivity. }
  unfold tview_of, SNTarget.tclass_of. rewrite I. unfold SNTarget.supported, fview_of. rewrite M, T. reflexivity.
Qed.
Theorem fwd_view cx sp sp' q v a : Dom cx q -> ser_ok q = true -> req_fields v = req_fields q -> req_method v = req_method q -> req_target v = req_target q -> req_body v = req_body q -> req_trailers v = [] ->
  ser_ok a = true -> FwdMore q a -> qfwd (qv_of cx sp v) (qv_of cx sp' a).
Proof.
  intros D Ok F M T Bo Tr Oa [C U Us _ _]. unfold qfwd, qv_of. cbn [qm qt qf qc qtr]. rewrite (HapForward.fc_method _ _ C), M, (HapForward.fc_body _ _ C), Bo, Tr, (HapForward.fc_trailers _ _ C).
  rewrite (tview_same cx q a (HapForward.fc_method _ _ C) (HapForward.fc_target _ _ C)) by (apply (HapForward.corr_values _ _ _ C), HapRules.kept_name; [reflexivity|vm_compute; intuition discriminate]).
  rewrite (tview_same cx q v M T) by (rewrite F; reflexivity).
  split; [apply agree_eq|]. split; [apply agree_eq|]. split; [|split; [apply agree_eq|]].
  - intros x x' E E'. injection E as <-. injection E' as <-. rewrite F. intros n E. apply SNField.fkeep_eq. unfold SNField.e2e in E. rewrite !andb_true_iff, !negb_true_iff in E. destruct E as ((_ & Hk) & Hr).
    destruct (has_us n) eqn:Hu.
    + rewrite (Us n Hu). symmetry. apply none_in. intros f I Q. pose proof (alnum_us _ (proj2 (dom_kept cx q f D Ok I))) as Z. rewrite <- HapReq.has_us_lower, Q in Z. congruence.
    + apply (HapForward.corr_values _ _ _ C), HapRules.kept_name; [exact Hu|]. intros [<-|[<-|[<-|[<-|[]]]]]; vm_compute in Hk, Hr; congruence.
  - intros x x' E E'. injection E as <-. injection E' as <-. intros n _. apply SNField.fkeep_eq. reflexivity.
Qed.
Lemma ident_view cx sp q : SNTarget.IdentT cx (fview_of q) -> qfull (qv_of cx sp q).
Proof.
  intros I. destruct (SNTarget.identt_some _ _ I) as (i & E). unfold qfull, qv_of. cbn [qm qt qf qc qtr qs]. split; [discriminate|]. split; [|repeat split; discriminate].
  exists (tview_of cx (fview_of q)), i. split; [reflexivity|]. unfold tview_of. cbn [tcls tid]. split; [exact I|exact E].
Qed.
Lemma ident_same cx q a : req_method a = req_method q -> req_target a = req_target q -> field_values s_host (req_fields a) = field_values s_host (req_fields q) -> SNTarget.IdentT cx (fview_of q) -> SNTarget.IdentT cx (fview_of a).
Proof. intros M T Ho I. pose proof (f_equal tcls (tview_same cx q a M T Ho)) as E. cbn [tview_of tcls] in E. unfold SNTarget.IdentT in *. congruence. Qed.

(** ** In a run of the two hops *)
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
Variables (j : nat) (vs ds : list request) (o : @iobs request) (e2 : @hop2 request).
Hypotheses (Se : Sees K qs us t j vs ds o e2) (L2 : 2 <= j) (Lj : j <= length (HapBack.b_log (x_back (t_mid K t)))).
Variable cx : HFTargetUri.inbound.
Hypothesis Dq : Forall (Dom cx) qs.
Local Abbreviation f := (qv_of cx).
Local Abbreviation ups := (firstn j (up_w K (t_front K t) (t_mid K t))).

Lemma ser_qs n q : nth_error qs n = Some q -> ser_ok q = true /\ Dom cx q.
Proof. intros E. apply nth_error_In in E. split; [exact (proj1 (proj1 (Forall_forall _ _) (ho_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) q E))|exact (proj1 (Forall_forall _ _) Dq q E)]. Qed.

(** A request read by HAProxy: the client's, with its names. *)
Theorem read_names n sp v : nth_error (ir o) n = Some (sp, v) -> exists q, nth_error qs n = Some q /\ sp = HapOrigin.span qs n /\ Held q v /\ NamesFrom q v.
Proof.
  rewrite (se_read _ _ _ _ _ _ _ _ _ Se). intros N. pose proof H as [Pq Lq LB St X G W _ _ _ _ _ _ _].
  assert (L : n < length qs) by (rewrite <- (hap_ir_len K Kok Kq C kf OK QOK IO HR cap Hcap qs B (t_front K t) us Pq Lq LB St G X W); apply nth_error_Some; congruence).
  destruct (nth_error qs n) as [q|] eqn:E; [|apply nth_error_None in E; lia]. exists q. split; [reflexivity|].
  destruct (hap_reads K Kok Kq C kf OK QOK IO HR cap Hcap qs B (t_front K t) us Pq Lq LB St G X W n q E) as (v' & N' & Hd). rewrite N in N'. injection N' as -> <-. split; [reflexivity|]. split; [exact Hd|].
  assert (Lw : n < length (HapOrigin.ends K (t_front K t))) by (erewrite ends_len; [exact L|eassumption..]).
  destruct (nth_error (HapOrigin.ends K (t_front K t)) n) as [w|] eqn:Ew; [|apply nth_error_None in Ew; lia].
  destruct (forall2_at _ _ _ (reads_records K Kok Kq C kf OK QOK IO HR cap Hcap qs B (t_front K t) us Pq Lq LB St G X W) _ _ Ew) as (q' & Eq' & z & r & rest & Cm & _ & Rc). rewrite E in Eq'. injection Eq' as <-.
  unfold hap_ir in N. rewrite nth_combine, nth_error_map, Ew in N. destruct (nth_error (hap_places K (t_front K t)) n) as [sp'|]; [|discriminate N]. cbn [option_map] in N. rewrite Rc in N. injection N as _ <-.
  destruct (proj1 (Forall_forall _ _) Pq q (nth_error_In _ _ E)) as (Ok & Nc & _). destruct (HapForward.client_record K Kok Kq C cap OK QOK HR Hcap _ _ _ _ Ok Nc Cm) as (_ & _ & _ & _ & _ & _ & s & Hi).
  intros g I. exact (index_names _ _ _ _ Hi g I).
Qed.

(** A message written to nginx: of a request in the domain. *)
Theorem write_from k sp a : k < j -> nth_error (up_w K (t_front K t) (t_mid K t)) k = Some (sp, a) -> exists n q, nth_error qs n = Some q /\ nth_error (x_who (t_mid K t)) k = Some n /\ ser_ok a = true /\ FwdMore q a.
Proof.
  intros L N. destruct (ents_ K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H k ltac:(lia)) as (n & x & q & a' & [_ Ew Eq Ev So]). rewrite N in Ev. injection Ev as _ <-.
  destruct (HapOptions.source_sent K Kok Kq C cap OK QOK HR Hcap _ _ _ So) as (c & _ & S). exists n, q. split; [exact Eq|]. split; [exact Ew|]. split; [exact (HapOptions.se_valid _ _ _ _ S)|exact (sent_more _ _ _ _ S)].
Qed.

(** *** IV612, IV613 *)
Theorem lifts1 : Lifts f Held qok o.
Proof.
  intros w n sp q0 v Ew N0 N _. destruct (read_names n sp v N) as (q & Eq & _ & Hv & Nm). rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se) in Ew. injection Ew as <-. rewrite (client_all_nth _ _ _ _ _ Eq) in N0. injection N0 as _ <-.
  destruct (ser_qs n q Eq) as (Ok & D). exact (held_view cx sp q v D Ok Hv Nm).
Qed.
Theorem lifts2 : Lifts f NgxHF.Corresponds qok (up e2).
Proof.
  intros w k sp a c Ew N0 _ Co. rewrite (se_sent _ _ _ _ _ _ _ _ _ Se) in Ew. injection Ew as <-. rewrite nth_error_firstn in N0. destruct (Nat.ltb_spec k j) as [L|]; [|discriminate N0].
  destruct (write_from k sp a L N0) as (n & q & Eq & _ & Oa & Mo). destruct (ser_qs n q Eq) as (Ok & D). exact (ngx_view cx cx sp q a c D Ok Oa Mo Co).
Qed.
Theorem cons_views y : R4.Cons4 Held NgxHF.Corresponds HapForward.FwdCorr (hop4_of y o e2) -> R4.Cons4 qok qok qfwd (vm4 f (hop4_of y o e2)).
Proof.
  apply vm_cons4; cbn [hop4_of R4.cs R4.up R4.ux R4.fq].
  - intros [|c] o' xs N; [|destruct c; discriminate N]. injection N as <- <-. split; [reflexivity|]. split; [eexists; exact (se_wrote _ _ _ _ _ _ _ _ _ Se)|exact lifts1].
  - reflexivity.
  - eexists. exact (se_sent _ _ _ _ _ _ _ _ _ Se).
  - exact lifts2.
  - intros c i k o' w w' sp sp' v a I N Ew Ew' Nv Na _. rewrite (se_fwd _ _ _ _ _ _ _ _ _ Se) in I. apply (noted_in (t_mid K t) j j Lj Lj) in I as (Lk & Ec & Wh). cbn [fst snd] in *. subst c. injection N as <-.
    rewrite (se_sent _ _ _ _ _ _ _ _ _ Se) in Ew'. injection Ew' as <-. rewrite nth_error_firstn in Na. apply Nat.ltb_lt in Lk as Lk'. rewrite Lk' in Na. destruct (write_from k sp' a Lk Na) as (n & q & Eq & Wh' & Oa & Mo). rewrite Wh in Wh'. injection Wh' as <-.
    rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se) in Ew. injection Ew as <-. rewrite (client_all_nth _ _ _ _ _ Eq) in Nv. injection Nv as _ <-. destruct (ser_qs i q Eq) as (Ok & D). apply (fwd_view cx sp sp' q q a D Ok); auto using ser_trailers.
Qed.

(** *** All views are complete: also of the requests not yet read, if they are in the domain *)
Theorem views1 : Forall (SNTarget.IdentT cx) (map fview_of vs) -> R4.Views qfull (vm f o).
Proof.
  intros Dv. split; intros [sp v] I; cbn [snd].
  - rewrite vm_wof in I. unfold RHop3.wof in I. rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se) in I. apply in_map_iff in I as ([sp0 q] & E & I). injection E as <- <-. apply ident_view. unfold client_all in I. apply in_combine_r, in_app_iff in I as [I|I].
    + exact (dm_target _ _ (proj1 (Forall_forall _ _) Dq q I)).
    + rewrite Forall_map in Dv. exact (proj1 (Forall_forall _ _) Dv q I).
  - cbn [vm ir] in I. apply in_map_iff in I as ([sp0 v0] & E & I). injection E as <- <-. apply ident_view. apply In_nth_error in I as (n & N). destruct (read_names n sp0 v0 N) as (q & Eq & _ & Hv & Nm). destruct (ser_qs n q Eq) as (Ok & D).
    apply (ident_same cx q v0 (hd_method _ _ Hv) (hd_target _ _ Hv)); [rewrite (held_same cx q v0 D Ok Hv Nm); reflexivity|exact (dm_target _ _ D)].
Qed.
Lemma sent_ident k sp a : k < j -> nth_error (up_w K (t_front K t) (t_mid K t)) k = Some (sp, a) -> SNTarget.IdentT cx (fview_of a).
Proof.
  intros L N. destruct (write_from k sp a L N) as (n & q & Eq & _ & _ & [Co _ _ _ _]). apply (ident_same cx q a (HapForward.fc_method _ _ Co) (HapForward.fc_target _ _ Co)); [|exact (dm_target _ _ (proj2 (ser_qs n q Eq)))].
  apply (HapForward.corr_values _ _ _ Co), HapRules.kept_name; [reflexivity|vm_compute; intuition discriminate].
Qed.
Theorem views2 : R4.Views qfull (vm f (up e2)).
Proof.
  split; intros [sp v] I; cbn [snd].
  - rewrite vm_wof in I. unfold RHop3.wof in I. rewrite (se_sent _ _ _ _ _ _ _ _ _ Se) in I. apply in_map_iff in I as ([sp0 a] & E & I). injection E as <- <-. apply ident_view. apply In_nth_error in I as (k & N). rewrite nth_error_firstn in N. destruct (Nat.ltb_spec k j) as [L|]; [|discriminate N]. exact (sent_ident k sp0 a L N).
  - cbn [vm ir] in I. rewrite (se_took _ _ _ _ _ _ _ _ _ Se) in I. apply in_map_iff in I as ([sp0 c] & E & I). injection E as <- <-. apply ident_view. apply In_nth_error in I as (k & N).
    destruct (ngx_read K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds k sp0 c (se_holds _ _ _ _ _ _ _ _ _ Se) N) as (Lk & _ & n & x & q & a & En & Co & _). destruct En as [_ _ Eq Ev So].
    pose proof (sent_ident k _ a ltac:(lia) Ev) as I. destruct (ngx_agree a c Co) as [M T _ _ F]. apply (ident_same cx a c M T); [apply F; cbn; auto|exact I].
Qed.
End Hops.
