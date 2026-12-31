(** * DELTA16: both nginx take the requests on the connection alike

    The proxy and the origin run together, joined only by [Compose]: each
    reads what the other gave, in order, and as much of it as has arrived.
    What a request is and where it ends is said by each of them alone, by
    its own state.  That they say the same is proved here, for every such
    execution ([request_agree]):

    - the origin has not read more requests than the proxy has begun;
    - request [n] that the origin read whole begins and ends where request
      [n] of the proxy begins and ends, and the proxy has written all of it;
    - method, target, version, body are those of the proxy's request, and the
      fields too, but for those that nginx skips by their name;
    - the proxy's request is what it made of a request of its client that it
      had read whole.
    [request_facts] says the boundaries once more as facts of DELTA07.

    Conditions ([Contracts], [Reach]): the contracts of the C functions, on
    each side its own; and that what the *client* sent can be passed on
    ([ReqMade.InDomain]).  None is about the server connection, and there is
    no bound on the octets of a connection (DELTA-O13-B): a request that
    nginx reads whole is where it is, however many octets there are
    ([BodyCount]).  The proxy reads the body by its length ([PxReads.frames]),
    and that length is what [ngx_atoof] gives ([PxReads.px_cl]).
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint.
From DMJoint Require RoleRun.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade.
From IVLife Require Import SentText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module RR := DMJoint.RoleRun.
Local Abbreviation zs := ReqLineStep.zs.

(** ** The conditions *)
(** The code of one nginx, by the contracts of its functions. *)
Inductive Contracts : D.code -> Prop :=
| Ct on V Call Disp PCall KR (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) K0 (Expects : cst -> Prop) :
    Calls on V Call Disp PCall ST.TargetP KR -> (forall i, IR i -> i = SI.new_request) -> (forall x, BR x -> SE.kept_ok x) -> (forall x, BR x -> SE.kept_in x) -> (forall c, CR c -> SE.copied_ok c) ->
    (forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s') -> Contracts (ocd V Call Disp PCall KR IR BR CR K0 Expects).
(** The requests that the proxy has begun on the connection to the origin. *)
Definition asked (p : X.pst) : list X.att := match X.p_cs p with [] => [] | u :: _ => X.u_att u end.
Definition Reach (hostv : bytes) (p : X.pst) : Prop := Forall (fun l => InDomain hostv (D.l_end l)) (D.s_lives (X.p_n p)).

(** ** The writer, from its own run *)
Definition life_obj (l : D.life) : D.obj := D.Obj (D.l_end l) true false false [] false false (D.l_beg l) (Some (D.l_at l)) (D.l_tb l).
Lemma body_obj o l : D.o_c o = D.l_end l -> D.o_at o = Some (D.l_at l) -> X.body_octs o = X.body_octs (life_obj l).
Proof. intros E F. unfold X.body_octs, X.body_chunked, life_obj. cbn [D.o_at D.o_c]. rewrite E, F. reflexivity. Qed.
Lemma len_obj o l : D.o_c o = D.l_end l -> D.o_at o = Some (D.l_at l) -> X.up_len o = X.up_len (life_obj l).
Proof. intros E F. unfold X.up_len. rewrite (body_obj _ _ E F). unfold X.body_chunked, life_obj. cbn [D.o_c]. rewrite E. reflexivity. Qed.
Lemma text_obj host o l x : D.o_c o = D.l_end l -> D.o_at o = Some (D.l_at l) -> X.up_text host o x -> X.up_text host (life_obj l) x.
Proof. intros E F (lo & Ln & Ex). exists lo. rewrite E in Ln. split; [exact Ln|]. rewrite Ex, (body_obj _ _ E F). unfold X.up_head. rewrite (len_obj _ _ E F). unfold life_obj. cbn [D.o_c]. rewrite E. reflexivity. Qed.
(** [q]: the message that request [a] of the proxy is, and the request [l] of
    the client that it was made of. *)
Record MadeOf (hostv : bytes) (p : X.pst) (a : X.att) (q : request) : Prop := mkMadeOf {
  mo_from : exists l m t fs lo, nth_error (D.s_lives (X.p_n p)) (X.a_no a) = Some l /\ LineShown (c_rq (D.l_end l)) lo /\ lo_method lo = zs m /\ X.up_uri (lo_uri lo) = zs t /\ c_ls (D.l_end l) = map zf fs /\
    let b := zoct (X.body_octs (life_obj l)) in q = made hostv (of_len (X.up_len (life_obj l)) b) m t fs b;
  mo_text : exists cl, Text (X.a_text a) q cl }.
Lemma body_len cd host p n l : Contracts cd -> X.prun cd host p -> nth_error (D.s_lives (X.p_n p)) n = Some l -> Z.of_nat (length (X.body_octs (life_obj l))) = Z.max 0 (X.up_len (life_obj l)).
Proof.
  intros Ct R El. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  destruct (px_body V Call Disp PCall KR IR BR CR K0 Expects host BRm BRi CRm IRm Xf p n l R El) as (A1 & A2 & A3). pose proof (proj1 (frames V Call Disp PCall KR IR BR CR K0 Expects host p R) _ _ El) as (_ & _ & Ch). apply Z.eqb_neq in Ch.
  unfold X.up_len, X.body_octs, X.body_chunked, life_obj. cbn [D.o_at D.o_c]. rewrite Ch, length_firstn, length_skipn. lia.
Qed.
Lemma cl_held cd host p n l : Contracts cd -> X.prun cd host p -> nth_error (D.s_lives (X.p_n p)) n = Some l -> (Q.rq_cl (c_rq (D.l_end l)) < 2 ^ 63)%Z.
Proof. intros Ct R El. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. exact (px_cl V Call Disp PCall KR IR BR CR K0 Expects host on CS BRm BRi CRm IRm Xf p n l R El). Qed.
Lemma up_held cd host p n l : Contracts cd -> X.prun cd host p -> nth_error (D.s_lives (X.p_n p)) n = Some l -> X.body_chunked (life_obj l) = false /\ (X.up_len (life_obj l) < 2 ^ 63)%Z.
Proof.
  intros Ct R El. pose proof (cl_held _ _ _ _ _ Ct R El) as Cl. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. pose proof (proj1 (frames V Call Disp PCall KR IR BR CR K0 Expects host p R) _ _ El) as (_ & _ & Ch). apply Z.eqb_neq in Ch.
  assert (E : X.body_chunked (life_obj l) = false) by exact Ch. split; [exact E|]. unfold X.up_len. rewrite E. exact Cl.
Qed.
Lemma xlen_concat k ws : xlen k ws = length (concat (firstn k ws)).
Proof. unfold xlen, xs. rewrite flat_map_concat_map, map_id. reflexivity. Qed.
Theorem proxy_made cd hostv p : Contracts cd -> hostv <> [] -> X.prun cd (zs hostv) p -> Reach hostv p -> forall n a, nth_error (asked p) n = Some a -> (exists q, MadeOf hostv p a q) /\ X.a_beg a = fst (place (map X.a_text (asked p)) n).
Proof.
  intros Ct Nh R Dm n a E. unfold Reach in Dm. unfold asked in E. destruct (X.p_cs p) as [|u cs] eqn:Ec; [destruct n; discriminate E|]. assert (E0 : nth_error (X.p_cs p) 0 = Some u) by (rewrite Ec; reflexivity).
  destruct (XF.px_request _ _ _ _ _ _ _ R E0 E) as ((l & o & El & Eo & Ea & Tx) & Bg). split.
  - pose proof (text_obj _ _ _ _ Eo Ea Tx) as Tx'. rewrite Forall_forall in Dm. specialize (Dm l (nth_error_In _ _ El)).
    destruct (made_whole hostv (life_obj l) (X.a_text a) Nh Dm Tx' (proj2 (up_held _ _ _ _ _ Ct R El)) (body_len _ _ _ _ _ Ct R El)) as (m & t & fs & lo & M1 & M2 & M3 & M4 & _ & _ & cl & M5).
    eexists. split; [|exists cl; exact M5]. exists l, m, t, fs, lo. auto 10.
  - rewrite Bg. unfold asked. rewrite Ec. unfold place, XF.whole_of. cbn [fst]. rewrite xlen_concat, firstn_map. reflexivity.
Qed.
Lemma sent_front cd host p : X.prun cd host p -> starts (X.up_gives p) (concat (map X.a_text (asked p))).
Proof.
  intros R. unfold X.up_gives, asked. destruct (X.p_cs p) as [|u cs] eqn:Ec; [exists []; reflexivity|]. destruct (XF.px_wire _ _ _ 0 u R ltac:(rewrite Ec; reflexivity)) as (l & a & k & Ea & Ew & _ & _).
  rewrite Ew, Ea. exists (skipn k (X.a_text a)). unfold XF.whole_of. rewrite map_app, concat_app. cbn. rewrite app_nil_r, <- app_assoc, firstn_skipn. reflexivity.
Qed.

(** ** The two roles in a joint run *)
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Joined := (jo_run (X.nginx_proxy cd1 (zs hostv)) (O.nginx_origin cd2) Cl B).
Lemma roles_run j : Joined j -> X.prun cd1 (zs hostv) (jo_px j) /\ O.origin_run cd2 (jo_or j).
Proof. induction 1 as [p o Ip Io _|j j' _ (I1 & I2) S]; [cbn in *; subst; split; constructor|]. destruct S; cbn [jo_px jo_or] in *; (split; [try exact I1|try exact I2]); econstructor; eassumption. Qed.
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []).
Lemma asked_all p : X.prun cd1 (zs hostv) p -> Reach hostv p -> exists qs, Forall2 (MadeOf hostv p) (asked p) qs.
Proof.
  intros R Rc. pose proof (proxy_made _ _ _ Ct1 Nh R Rc) as H. enough (G : forall A, (forall n a, nth_error A n = Some a -> exists q, MadeOf hostv p a q) -> exists qs, Forall2 (MadeOf hostv p) A qs) by (apply G; intros n a E; exact (proj1 (H n a E))).
  induction A as [|a A IH]; intros G; [exists []; constructor|]. destruct (G 0 a eq_refl) as (q & Mq). destruct IH as (qs & F); [intros n b E; exact (G (S n) b E)|]. exists (q :: qs). constructor; assumption.
Qed.
Lemma texts_read p qs : Forall2 (MadeOf hostv p) (asked p) qs -> Forall2 (fun o a => exists c, Text o a c) (map X.a_text (asked p)) qs.
Proof. induction 1 as [|a q A qs M F IH]; cbn; constructor; [exact (mo_text _ _ _ _ M)|exact IH]. Qed.
Lemma origin_got_front j : Joined j -> exists z, enc (concat (map X.a_text (asked (jo_px j)))) = D.s_got (jo_or j) ++ z.
Proof.
  intros J. destruct (RR.nginx_nginx _ _ _ _ _ _ J) as (_ & _ & S1 & (z & E) & _). destruct (starts_trans _ _ _ S1 (sent_front _ _ _ (proj1 (roles_run _ J)))) as (y & ->). exists (z ++ enc y).
  unfold enc. rewrite map_app, app_assoc. f_equal. exact E.
Qed.

(** Where the origin says that a request begins and ends. *)
Definition first_of (l : D.life) : nat := Z.to_nat (NgxFacts.shift (D.cd_mem cd2) (D.l_beg l) (D.l_tb l) + NgxFacts.starts_at (D.l_beg l)).
Definition end_of (l : D.life) : nat := Z.to_nat (NgxFacts.shift (D.cd_mem cd2) (D.l_beg l) (D.l_tb l) + D.stands (D.l_end l)).
Record SameRequest (p : X.pst) (n : nat) (l : D.life) (a : X.att) : Prop := mkSameRq {
  sr_begin : first_of l = X.a_beg a;
  sr_end : end_of l = X.a_beg a + length (X.a_text a);
  sr_sent : X.a_beg a + length (X.a_text a) <= length (X.up_gives p);
  sr_reads : exists q d, MadeOf hostv p a q /\ Held (D.l_end l) d /\ req_method d = req_method q /\ req_target d = req_target q /\ req_version d = req_version q /\ req_fields d = NgxHF.kept (req_fields q) /\ req_body d = req_body q }.
Theorem request_agree j : Joined j -> Reach hostv (jo_px j) ->
  length (D.s_lives (jo_or j)) <= length (asked (jo_px j)) /\
  forall n l, nth_error (D.s_lives (jo_or j)) n = Some l -> exists a, nth_error (asked (jo_px j)) n = Some a /\ SameRequest (jo_px j) n l a.
Proof.
  intros J Rc. destruct (roles_run _ J) as (R1 & R2). destruct (asked_all _ R1 Rc) as (qs & Fq). pose proof (texts_read _ _ Fq) as Os. destruct (origin_got_front _ J) as (z & Ew).
  destruct (RR.nginx_nginx _ _ _ _ _ _ J) as (_ & _ & (y & Ey) & (z0 & Ez) & _). set (os := map X.a_text (asked (jo_px j))) in *. unfold first_of, end_of in *.
  assert (H : length (D.s_lives (jo_or j)) <= length os /\ forall n l, nth_error (D.s_lives (jo_or j)) n = Some l -> (first_of l, end_of l) = place os n /\ snd (place os n) <= length (D.s_got (jo_or j)) /\ forall q, nth_error qs n = Some q -> exists d, Held (D.l_end l) d /\ NgxHF.Corresponds q d).
  { unfold first_of, end_of. destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. split; [exact (origin_few V Call Disp PCall KR IR BR CR K0 Expects on CS IRm BRm BRi CRm Xf os qs Os _ z R2 Ew)|]. intros n l El. split; [|split].
    - exact (origin_place V Call Disp PCall KR IR BR CR K0 Expects on CS IRm BRm BRi CRm Xf os qs Os _ z R2 Ew n l El).
    - exact (origin_got V Call Disp PCall KR IR BR CR K0 Expects on CS IRm BRm BRi CRm Xf os qs Os _ z R2 Ew n l El).
    - intros q Eq. exact (origin_holds V Call Disp PCall KR IR BR CR K0 Expects on CS IRm BRm BRi CRm Xf os qs Os _ z R2 Ew n l q El Eq). }
  destruct H as (H1 & H2). assert (Lo : length os = length (asked (jo_px j))) by apply length_map. split; [lia|]. intros n l El. destruct (H2 n l El) as (P & G & Hd).
  assert (Ln : n < length (asked (jo_px j))) by (pose proof (proj1 (nth_error_Some (D.s_lives (jo_or j)) n) ltac:(congruence)); lia). destruct (nth_error (asked (jo_px j)) n) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia]. exists a. split; [reflexivity|].
  destruct (proxy_made _ _ _ Ct1 Nh R1 Rc n a Ea) as (_ & Bg). fold os in Bg. assert (Eo : nth_error os n = Some (X.a_text a)) by (unfold os; rewrite nth_error_map, Ea; reflexivity).
  assert (En : snd (place os n) = X.a_beg a + length (X.a_text a)) by (rewrite Bg; unfold place; cbn [fst snd]; rewrite !xlen_concat, (NgxFacts.firstn_snoc _ _ _ Eo), concat_app, length_app; cbn; rewrite app_nil_r; reflexivity).
  apply (f_equal fst) in P as P1. apply (f_equal snd) in P as P2. cbn [fst snd] in P1, P2. destruct (nth_error qs n) as [q|] eqn:Eq; [|apply nth_error_None in Eq; pose proof (Forall2_length Fq); lia]. destruct (Hd q eq_refl) as (d & Hl & [C1 C2 C3 C4 C5 _]).
  split; [congruence|congruence| |].
  - rewrite <- En. rewrite Ey, length_app. apply (f_equal (@length Z)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. lia.
  - exists q, d. split; [|auto 10]. clear - Fq Ea Eq. revert n Ea Eq. induction Fq as [|b r A qs M F IH]; intros [|n] Ea Eq; try discriminate Ea; cbn in *; [injection Ea as <-; injection Eq as <-; exact M|exact (IH n Ea Eq)].
Qed.
(** The same in facts: what the origin says of a request that it read whole,
    the proxy says of its own request of that number. *)
Theorem request_facts j : Joined j -> Reach hostv (jo_px j) -> forall n e, NgxFacts.ngx_says (D.cd_mem cd2) (jo_or j) (DMCommon.Facts.Ends (NgxFacts.rq n) e) ->
  exists b, NgxFacts.ngx_says (D.cd_mem cd2) (jo_or j) (DMCommon.Facts.Begins (NgxFacts.rq n) b) /\ XF.px_says (D.cd_mem cd1) (jo_px j) (DMCommon.Facts.Begins (XF.uq 0 n) b) /\ XF.px_says (D.cd_mem cd1) (jo_px j) (DMCommon.Facts.Ends (XF.uq 0 n) e).
Proof.
  intros J Rc n e H. inversion H as [|n0 l El| | | | | | | | |]; subst. destruct (request_agree j J Rc) as (_ & Ag). destruct (Ag n l El) as (a & Ea & [S1 S2 S3 _]). exists (first_of l). unfold end_of in S2. rewrite S2, S1.
  unfold asked, X.up_gives in *. destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec; [destruct n; discriminate Ea|]. assert (E0 : nth_error (X.p_cs (jo_px j)) 0 = Some u) by (rewrite Ec; reflexivity). split; [|split].
  - rewrite <- S1. unfold first_of. apply NgxFacts.SayBegin. unfold NgxFacts.begun. rewrite nth_error_app1 by (rewrite length_map; apply nth_error_Some; congruence). rewrite nth_error_map, El. reflexivity.
  - apply XF.PxUp. exact (XF.UqBegins _ _ _ _ _ E0 Ea).
  - apply XF.PxUp. exact (XF.UqEnds _ _ _ _ _ E0 Ea S3).
Qed.
End PAIR.
