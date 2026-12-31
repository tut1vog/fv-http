(** * DELTA68: which message each request is, for bodies of either form

    [NgxPlace] and [NgxReadsAs] say which message of the connection a request
    of nginx is, for bodies by length.  Here it is said of
    [NgxChunk.client_run], so for a body by length or in chunks, and for the
    origin and the client side of the proxy at once.  From one run alone:

    - [Chained]: the requests that were read whole lie on the connection one
      behind the other, without an octet between them, and none twice.  Behind
      a chunked body the next one begins where [ngx_http_set_keepalive] found
      octets ([NgxChunk.CKeep]);
    - [chain_run]: this is so in every run, and the request at hand lies
      behind them;
    - [places]: if the connection carries messages of the strict grammar, then
      request [n] is message [n]: it begins and ends where the message does,
      it holds its method, target, version and fields, and its body is the
      content of the message.
    A request without a version ends the connection; it has no place here:
    [life_headless] says where it was read, and [no_headless] (DELTA109) that
    there is none on a connection that carries messages of [SentText.Text].
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From NginxFV Require SpecBodyEnd SpecJoin SpecHandoff SpecRequestInit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxBodies.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMJoint Require Import NgxCorr NgxReadsAs.
From IVLife Require Import SentText.
From IVLife Require NineLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module KC := DMNginx.NgxChunk.
Module KR := DMNginx.NgxRefuse.

Section CHAIN.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Local Abbreviation Step := (CStep Q.conf_default V Call Disp PCall KA).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KA).
Local Abbreviation blen := PL.blen.
Local Abbreviation gt s := (got (c_ph s)).

(** ** One request *)
Lemma blen_len (x : list Z) : blen x = Z.of_nat (length x). Proof. reflexivity. Qed.
(** An accepted request ended behind an octet that it took itself. *)
Lemma ends_in K R q s W pos out : Q.Fresh q -> Star (start_in K R q) s -> c_ph s = PEnd (EAcc W pos out) -> (blen K < pos <= blen W)%Z.
Proof.
  intros F St E. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ F St) as (t & St' & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. rewrite E in Pr. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr.
  destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr. injection Pr as E1 E2 E3.
  destruct (accept_parts _ _ _ _ _ _ W' t W' pos' out' ltac:(exists R, q; split; [exact F|]; split; [exact St'|]; exists []; rewrite Et, app_nil_r; reflexivity) Et) as (hd & bd & lat & z & EW & _ & _ & Pp & Lp & _).
  subst W pos. rewrite blen_app. pose proof (f_equal blen EW) as L. rewrite app_assoc, blen_app, Lp in L. pose proof (blen_pos lat). lia.
Qed.
(** On a connection with message [u] next, it is this message. *)
Lemma is_message K R q s W pos out D u a c y z : Q.Fresh q -> Star (start_in K R q) s -> c_ph s = PEnd (EAcc W pos out) -> W = K ++ D -> D ++ z = enc (u ++ y) -> Text u a c ->
  pos = (blen K + Z.of_nat (length u))%Z /\ exists d, Held s d /\ NgxHF.Corresponds a d.
Proof.
  intros F St E EW Ed U. split; [|refine (BodyCount.accepted_len on V Call Disp PCall KA CS K R q s u a c y z U F St _ _); [do 3 eexists; exact E|rewrite E; cbn [got]; rewrite EW, <- app_assoc, Ed; reflexivity]].
  destruct (entry_refines _ _ _ _ _ _ _ _ _ _ F St) as (t & St' & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. rewrite E in Pr. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr.
  destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr. injection Pr as E1 E2 E3. rewrite E1 in EW. apply app_inv_head in EW. subst W'.
  destruct (BodyCount.whole_len on V Call Disp PCall KA CS u a c y t D pos' out' U ltac:(exists R, q; split; [exact F|]; split; [exact St'|]; exists z; rewrite Et; symmetry; exact Ed) Et) as (L & _). lia.
Qed.

(** ** What keepalive hands on *)
Definition Hands (s : cst) (x : SE.kept) : Prop := skipn (Z.to_nat (D.stands s)) (gt s) = SH.hd_next (SE.kp_hand x) /\ SH.hd_init (SE.kp_hand x) = SI.new_request.
Lemma whole_stands s W p x : c_ph s = PEnd (EAcc W p x) -> D.stands s = p /\ gt s = W. Proof. intros E. unfold D.stands. rewrite E. auto. Qed.
Lemma hands_keep s0 s x : Star s0 s -> D.whole s -> D.Left s0 x -> BR x -> gt s = gt s0 -> Hands s x.
Proof.
  intros St (W & p & o & E) (h & k & Ph & X & Nc & Cl) B G. pose proof (SJ.xr_d _ _ _ _ X) as Dd. destruct (exit_nums BR BRi _ _ _ _ B X Cl) as (P0 & P1). pose proof (blen_pos (HSC.hbuf h)).
  destruct (NgxLate.body_end _ _ _ _ _ _ s0 s h k Ph St (ex_intro _ W (ex_intro _ p (ex_intro _ o E))) Nc Dd ltac:(lia)) as (W' & r & _ & Es & _). rewrite Es in E. cbn [c_ph] in E. injection E as -> <- _.
  destruct (exit_ends BR BRm BRi _ _ _ _ B X Cl) as (Sk & _). split; [|exact (proj2 (proj2 (BRm _ B)))]. rewrite Es in *. rewrite Ph in G. cbn [c_ph got] in G. subst W. unfold D.stands. cbn [c_ph got]. exact Sk.
Qed.
Lemma start_far K R q h k : c_ph (start_in K R q) <> PClose h k /\ c_ph (start_in K R q) <> PPrh h k. Proof. split; discriminate. Qed.
Lemma hands_late K R q s0 s x d : Star (start_in K R q) s0 -> Star s0 s -> D.whole s -> D.Left s0 x -> gt s = gt s0 ++ d -> D.Later CR x d -> Hands s x.
Proof.
  intros S0 St Wh Lf G Lt. destruct (no_lag _ _ _ _ _ _ CR CRm _ _ _ _ _ (start_far K R q) S0 Lf St Wh G (proj2 (later_is CR x d) Lt)) as (s1 & x1 & _ & _ & _ & _ & _ & (Ok & _) & Hh & W & pos & E & Sk & _).
  destruct (whole_stands _ _ _ _ E) as (E1 & E2). split; [rewrite E1, E2; exact Sk|]. rewrite <- Hh. exact (proj2 (proj2 Ok)).
Qed.
Lemma hands_behind s x : D.whole s -> KC.Behind CR s x -> Hands s x.
Proof.
  intros (W & p & o & E) (cr & Hc & Hh & Ex). destruct (CRm _ Hc) as (Fo & (H1 & H2)). rewrite Hh in *. split; [|exact H2]. rewrite H1. unfold SE.found in Fo. rewrite Fo, Ex, (KC.place_whole s) by (do 3 eexists; exact E). reflexivity.
Qed.

(** ** The chain *)
Inductive Chained (T : list Z) : list D.life -> list Z -> Prop :=
| Cd0 : Chained T [] []
| CdS ls P l C K R q d W pos out e y : Chained T ls P -> D.l_beg l = start_in K R q -> Q.Fresh q -> Star (start_in K R q) (D.l_end l) -> c_ph (D.l_end l) = PEnd (EAcc W pos out) -> W = K ++ R ++ d -> R ++ d = C ++ e ->
    pos = (blen K + blen C)%Z -> D.l_tb l = K0 ++ P ++ R -> T = P ++ R ++ d ++ y -> Chained T (ls ++ [l]) (P ++ C).
Lemma chained_more T ls P x : Chained T ls P -> Chained (T ++ x) ls P.
Proof. induction 1 as [|ls P l C K R q d W pos out e y _ IH E1 F St E2 E3 E4 E5 E6 E7]; [constructor|]. refine (CdS _ ls P l C K R q d W pos out e (y ++ x) IH E1 F St E2 E3 E4 E5 E6 _). rewrite E7, <- !app_assoc. reflexivity. Qed.
Definition Closed_head (a : cst) : Prop := exists h k, c_ph a = PClose h k.
(** The request at hand begins behind [P]. *)
Definition Reading (T P : list Z) (o : D.obj) : Prop := exists K R q d, D.o_beg o = start_in K R q /\ Q.Fresh q /\ Star (start_in K R q) (D.o_c o) /\ gt (D.o_c o) = K ++ R ++ d /\ T = P ++ R ++ d /\ D.o_tb o = K0 ++ P ++ R /\
  (D.o_hand o = true -> exists a, D.o_at o = Some a /\ Star (start_in K R q) a /\ Closed_head a /\ Star a (D.o_c o)).
(** It was read whole, and is the last of the chain. *)
Definition WasRead (T P : list Z) (ls : list D.life) (o : D.obj) : Prop := exists ls0 l K R q, ls = ls0 ++ [l] /\ D.o_c o = D.l_end l /\ D.o_at o = Some (D.l_at l) /\ D.whole (D.l_end l) /\ Star (start_in K R q) (D.l_at l) /\ Star (D.l_at l) (D.l_end l) /\
  T = P ++ skipn (Z.to_nat (D.stands (D.l_end l))) (gt (D.l_end l)).
(** A request without a version: where it was read. *)
Definition Headless (T P : list Z) (l : D.life) : Prop := (exists v, c_ph (D.l_end l) = PEnd (E09 v)) /\ exists K R q d, Q.Fresh q /\ Star (start_in K R q) (D.l_end l) /\ gt (D.l_end l) = K ++ R ++ d /\ T = P ++ R ++ d.
Lemma headless_not T P l : Headless T P l -> ~ D.whole (D.l_end l).
Proof. intros ((v & E) & _) (W & p & x & Q). congruence. Qed.
Inductive Lined (cur : option D.obj) (nx : option SE.kept) (T : list Z) (ls : list D.life) : Prop :=
| LnFirst : cur = None -> nx = None -> T = [] -> ls = [] -> Lined cur nx T ls
| LnNext x P : cur = None -> nx = Some x -> Chained T ls P -> T = P ++ SH.hd_next (SE.kp_hand x) -> SH.hd_init (SE.kp_hand x) = SI.new_request -> Lined cur nx T ls
| LnRead o P : cur = Some o -> D.o_left o = true -> Chained T ls P -> Reading T P o -> Lined cur nx T ls
| LnDone o P : cur = Some o -> D.o_left o = false -> D.o_hand o = true -> Chained T ls P -> WasRead T P ls o -> Lined cur nx T ls
| LnNine o ls0 l P : cur = Some o -> D.o_left o = false -> D.o_hand o = true -> D.o_keep o = false -> ls = ls0 ++ [l] -> Chained T ls0 P -> Headless T P l -> Lined cur nx T ls.
Definition Line (s : D.st) : Prop := Lined (D.s_cur s) (D.s_next s) (D.s_got s) (D.s_lives s).

(** Only the output and the counters changed. *)
Lemma lined_core o o' nx nx' T ls : KC.same_core o o' -> Lined (Some o) nx T ls -> Lined (Some o') nx' T ls.
Proof.
  intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Kp) L. destruct L as [X|x P X|o1 P [= <-] Lf C Rd|o1 P [= <-] Lf Hd C Rd|o1 ls0 l P [= <-] Lf Hd K E C N]; try discriminate X.
  - refine (LnRead _ _ _ _ o' P eq_refl ltac:(congruence) C _). unfold Reading in *. rewrite Q1, Q2, Q4, Q5, Q6. exact Rd.
  - refine (LnDone _ _ _ _ o' P eq_refl ltac:(congruence) ltac:(congruence) C _). unfold WasRead in *. rewrite Q1, Q5. exact Rd.
  - exact (LnNine _ _ _ _ o' ls0 l P eq_refl ltac:(congruence) ltac:(congruence) (Kp K) E C N).
Qed.
Lemma lined_reading o nx T ls : Lined (Some o) nx T ls -> D.o_left o = true \/ D.o_hand o = false -> D.o_left o = true /\ exists P, Chained T ls P /\ Reading T P o.
Proof. intros L Lf. destruct L as [X|x P X|o1 P [= <-] Lf' C Rd|o1 P [= <-] Lf' Hd C Rd|o1 ls0 l P [= <-] Lf' Hd K E C N]; try discriminate X; try (destruct Lf; congruence). eauto. Qed.
Lemma lined_done o nx T ls : Lined (Some o) nx T ls -> D.o_left o = false -> D.o_keep o = true -> exists P, Chained T ls P /\ WasRead T P ls o.
Proof. intros L Lf Kp. destruct L as [X|x P X|o1 P [= <-] Lf' C Rd|o1 P [= <-] _ Hd C Rd|o1 ls0 l P [= <-] Lf' Hd K E C N]; try discriminate X; try congruence. eauto. Qed.
(** The reader took a step, and [d'] came. *)
Lemma lined_step s s' hd lf sn rs mo kp bg at0 tb hd' lf' sn' rs' mo' kp' at' nx nx' g d' ls : Lined (Some (D.Obj s hd lf sn rs mo kp bg at0 tb)) nx g ls -> lf = true \/ hd = false -> (lf = true -> lf' = true) -> Star s s' -> gt s' = gt s ++ d' ->
  (hd' = true -> (hd = true /\ at' = at0) \/ (at' = Some s /\ Closed_head s)) -> Lined (Some (D.Obj s' hd' lf' sn' rs' mo' kp' bg at' tb)) nx' (g ++ d') ls.
Proof.
  intros L H0 H1 St G H. destruct (lined_reading _ _ _ _ L H0) as (Lf & P & C & (K & R & q & d & E1 & F & S1 & E2 & E3 & E4 & A)). cbn [D.o_c D.o_beg D.o_tb D.o_hand D.o_at] in *.
  eapply (LnRead _ _ _ _ _ P); [reflexivity|exact (H1 Lf)|exact (chained_more _ _ _ d' C)|]. exists K, R, q, (d ++ d'). cbn [D.o_c D.o_beg D.o_tb D.o_hand D.o_at]. split; [exact E1|]. split; [exact F|]. split; [exact (cstar_trans _ _ _ _ _ _ _ _ _ S1 St)|].
  split; [rewrite G, E2, <- !app_assoc; reflexivity|]. split; [rewrite E3, <- !app_assoc; reflexivity|]. split; [exact E4|]. intros Hh. destruct (H Hh) as [(Ho & ->)|(-> & Ch)].
  - destruct (A Ho) as (a & Ea & X1 & X2 & X3). exists a. split; [exact Ea|]. split; [exact X1|]. split; [exact X2|exact (cstar_trans _ _ _ _ _ _ _ _ _ X3 St)].
  - exists s. auto.
Qed.
Lemma lined_keep o nx nx' x T ls : Lined (Some o) nx T ls -> D.o_left o = false -> D.o_keep o = true -> nx' = Some x -> (forall a K R q, D.o_at o = Some a -> Star (start_in K R q) a -> Star a (D.o_c o) -> D.whole (D.o_c o) -> Hands (D.o_c o) x) -> Lined None nx' T ls.
Proof.
  intros L Lf Kp -> H. destruct (lined_done _ _ _ _ L Lf Kp) as (P & C & (ls0 & l & K & R & q & _ & E1 & E2 & Wh & S1 & S2 & E3)). rewrite E1 in H. destruct (H _ _ _ _ E2 S1 S2 Wh) as (H1 & H2).
  refine (LnNext _ _ _ _ x P eq_refl eq_refl C _ H2). rewrite E3 at 1. rewrite H1. reflexivity.
Qed.
(** The body has ended: one more in the chain. *)
Lemma lined_end s sn rs mo kp bg at0 tb nx g ls tb' : Lined (Some (D.Obj s true true sn rs mo kp bg (Some at0) tb)) nx g ls -> D.whole s -> Lined (Some (D.Obj s true false sn rs mo kp bg (Some at0) tb)) nx g (ls ++ [D.Life bg at0 s tb tb']).
Proof.
  intros L Wh. destruct (lined_reading _ _ _ _ L (or_introl eq_refl)) as (_ & P & C & (K & R & q & d & E1 & F & S1 & E2 & E3 & E4 & A)). cbn [D.o_c D.o_beg D.o_tb D.o_hand D.o_at] in *.
  destruct (A eq_refl) as (a & [= <-] & X1 & X2 & X3). pose proof Wh as (W & p & x & E). destruct (ends_in _ _ _ _ _ _ _ F S1 E) as (B1 & B2). destruct (whole_stands _ _ _ _ E) as (Sd & Gt). rewrite Gt in E2.
  assert (Lk : blen W = (blen K + blen (R ++ d))%Z) by (rewrite E2, blen_app; reflexivity). set (m := Z.to_nat (p - blen K)). pose proof (blen_pos K).
  eapply (LnDone _ _ _ _ _ (P ++ firstn m (R ++ d))); [reflexivity|reflexivity|reflexivity|..].
  - refine (CdS _ ls P (D.Life bg at0 s tb tb') (firstn m (R ++ d)) K R q d W p x (skipn m (R ++ d)) [] C E1 F S1 E E2 (eq_sym (firstn_skipn _ _)) _ E4 _); [|rewrite app_nil_r; exact E3].
    unfold PL.blen in *. rewrite length_firstn. lia.
  - exists ls. eexists. exists K, R, q. split; [reflexivity|]. cbn [D.o_c D.o_at D.l_end D.l_at]. do 3 (split; [auto|]). split; [exact X1|]. split; [exact X3|]. rewrite Sd, Gt, E2, E3, <- app_assoc. f_equal.
    assert (Sk : skipn (Z.to_nat p) (K ++ R ++ d) = skipn m (R ++ d)) by (rewrite skipn_app, (skipn_all2 K) by (unfold PL.blen in *; lia); cbn [app]; f_equal; unfold m, PL.blen; lia).
    rewrite Sk. symmetry. apply firstn_skipn.
Qed.
Lemma got_body q h i : got (body_of q h i) = HSC.h_w h.
Proof. unfold body_of. destruct (_ =? 1)%Z; [reflexivity|]. destruct (_ <? 0)%Z; reflexivity. Qed.
Lemma line_side s s' : D.side cd s s' -> Line s -> Line s'.
Proof.
  intros S L. unfold Line in *. destruct S; cbn [D.s_cur D.s_next D.s_got D.s_lives] in *; try exact L;
    try (eapply lined_core; [|exact L]; repeat split; auto; fail).
  - (* the next request *)
    destruct H as [i q w0 Hi Iq|x q Iq].
    + destruct L as [_ _ -> ->|x P _ X|o P X|o P X|o ls0 l P X]; try discriminate X. eapply (LnRead _ _ _ _ _ []); [reflexivity|reflexivity|apply Cd0|]. exists K0, w0, q, []. cbn. rewrite !app_nil_r. split; [reflexivity|]. split; [apply init_fresh; rewrite <- (IRm _ Hi); destruct Iq; split; assumption|].
      split; [constructor|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|discriminate].
    + destruct L as [_ X|x1 P _ [= <-] C Eq0 I0|o P X|o P X|o ls0 l P X]; try discriminate X. eapply (LnRead _ _ _ _ _ P); [reflexivity|reflexivity|exact (chained_more _ _ _ [] C)|]. exists (firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x))), (SH.hd_next (SE.kp_hand x)), q, []. cbn. rewrite !app_nil_r. split; [reflexivity|]. split; [apply init_fresh; rewrite <- I0; destruct Iq; split; assumption|].
      split; [constructor|]. split; [reflexivity|]. split; [exact Eq0|]. split; [rewrite <- Eq0; reflexivity|discriminate].
  - (* the head *)
    refine (lined_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (or_intror eq_refl) (fun X => X) (cstar_one _ _ _ _ _ _ _ _ H) H1 _). discriminate.
  - (* the handler *)
    rewrite <- (app_nil_r g). refine (lined_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (or_intror eq_refl) (fun X => X) (cstar_one _ _ _ _ _ _ _ _ (SClose _ _ _ _ _ _ h i q r lh tr H)) _ _).
    + rewrite app_nil_r. exact (got_body q h i).
    + intros _. right. split; [reflexivity|do 2 eexists; reflexivity].
  - refine (lined_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (or_introl eq_refl) (fun X => X) (cstar_one _ _ _ _ _ _ _ _ H) H1 _). auto.
  - exact (lined_end _ _ _ _ _ _ _ _ _ _ _ _ L H).
  - refine (lined_keep _ _ _ x _ _ L eq_refl eq_refl eq_refl _). cbn [D.o_at D.o_c]. intros a K R q [= <-] _ S2 Wh. exact (hands_keep _ _ _ S2 Wh H0 H H1).
  - refine (lined_keep _ _ _ x _ _ L eq_refl eq_refl eq_refl _). cbn [D.o_at D.o_c]. intros a K R q [= <-] S1 S2 Wh. exact (hands_late _ _ _ _ _ _ _ S1 S2 Wh H H0 H1).
Qed.
Theorem line_client s s' : KC.client cd s s' -> Line s -> Line s'.
Proof.
  intros [S|S|[(o & o' & E & E' & Q) Nx _ G _ Li _]|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E F P -> ->] L; [exact (line_side _ _ S L)| | | |exact L|].
  - unfold Line in *. destruct S; cbn [D.s_cur D.s_next D.s_got D.s_lives] in *; try exact L.
    + rewrite <- (app_nil_r g). refine (lined_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (or_intror eq_refl) (fun X => X) (cstar_one _ _ _ _ _ _ _ _ (SClose _ _ _ _ _ _ h i q r lh tr H)) _ _).
      * rewrite app_nil_r. exact (got_body q h i).
      * intros _. right. split; [reflexivity|do 2 eexists; reflexivity].
    + refine (lined_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (or_introl eq_refl) (fun X => X) (cstar_one _ _ _ _ _ _ _ _ H) H0 _). auto.
    + rewrite <- (app_nil_r g). destruct (KC.refuses_body_step cd _ _ _ _ _ q lh tr H) as (St & G & _). refine (lined_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (or_introl eq_refl) (fun X => X) (cstar_one _ _ _ _ _ _ _ _ St) _ _); [rewrite app_nil_r; exact G|auto].
    + refine (lined_keep _ _ _ x _ _ L eq_refl eq_refl eq_refl _). cbn [D.o_at D.o_c]. intros a K R q _ _ _ Wh. exact (hands_behind _ _ Wh H0).
  - unfold Line in *. rewrite E in L. rewrite E', Nx, G, Li. exact (lined_core _ _ _ _ _ _ Q L).
  - unfold Line in *. destruct S; cbn [D.s_cur D.s_next D.s_got D.s_lives] in *.
    + rewrite <- (app_nil_r g). destruct (KR.refuses_step _ _ _ _ _ _ H) as (St & G & _). refine (lined_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (or_introl eq_refl) (fun X => X) (cstar_one _ _ _ _ _ _ _ _ St) _ _); [rewrite app_nil_r; exact G|discriminate].
    + eapply lined_core; [|exact L]. repeat split; auto.
  - unfold Line in *. cbn [D.s_cur D.s_next D.s_got D.s_lives] in *. destruct (lined_reading _ _ _ _ L (or_introl eq_refl)) as (_ & Pp & C & (K & R & q & d & _ & Fr & S1 & E2 & E3 & _)). eapply (LnNine _ _ _ _ _ ls _ Pp); [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact C|]. split; cbn [D.l_end D.o_c] in *; [eauto|]. exists K, R, q, d. auto.
Qed.
Theorem chain_run s : KC.client_run cd s -> Line s.
Proof. induction 1 as [|s s' _ IH S]; [apply LnFirst; reflexivity|exact (line_client _ _ S IH)]. Qed.

(** A request that was read whole began behind octets of the connection. *)
Lemma chained_life T ls P l : Chained T ls P -> In l ls -> exists K R q d W pos out, Q.Fresh q /\ Star (start_in K R q) (D.l_end l) /\ c_ph (D.l_end l) = PEnd (EAcc W pos out) /\ W = K ++ R ++ d /\ exists a z, T = a ++ (R ++ d) ++ z.
Proof.
  induction 1 as [|ls P l1 C K R1 q d W pos out e y Ch IH E1 F St E2 E3 E4 E5 E6 E7]; [intros []|]. intros I. apply in_app_or in I as [I|[<-|[]]]; [exact (IH I)|]. exists K, R1, q, d, W, pos, out. do 4 (split; [assumption|]). exists P, y. rewrite E7, <- !app_assoc. reflexivity.
Qed.
Theorem life_star s l : KC.client_run cd s -> In l (D.s_lives s) -> D.whole (D.l_end l) -> exists K R q d W pos out, Q.Fresh q /\ Star (start_in K R q) (D.l_end l) /\ c_ph (D.l_end l) = PEnd (EAcc W pos out) /\ W = K ++ R ++ d /\ exists a z, D.s_got s = a ++ (R ++ d) ++ z.
Proof.
  intros R I Wh. pose proof (chain_run s R) as L. unfold Line in L. destruct L as [_ _ _ E|x P _ _ C _ _|o P _ _ C _|o P _ _ _ C _|o ls0 l0 P _ _ _ _ E C N]; [rewrite E in I; destruct I|exact (chained_life _ _ _ _ C I)..|]. rewrite E in I. apply in_app_or in I as [I|[<-|[]]]; [exact (chained_life _ _ _ _ C I)|destruct (headless_not _ _ _ N Wh)].
Qed.

(** Each request that was read is of one of the two kinds, and the second is
    the last on the connection. *)
Theorem life_headless s l : KC.client_run cd s -> In l (D.s_lives s) -> D.whole (D.l_end l) \/ exists ls P, D.s_lives s = ls ++ [l] /\ Chained (D.s_got s) ls P /\ Headless (D.s_got s) P l.
Proof.
  assert (Ch : forall T ls P, Chained T ls P -> In l ls -> D.whole (D.l_end l)) by (intros T ls P C I; destruct (chained_life _ _ _ _ C I) as (? & ? & ? & ? & W & pos & out & _ & _ & E & _); do 3 eexists; exact E).
  intros R I. pose proof (chain_run s R) as L. unfold Line in L. destruct L as [_ _ _ E|x P _ _ C _ _|o P _ _ C _|o P _ _ _ C _|o ls0 l0 P _ _ _ _ E C N]; [rewrite E in I; destruct I|left; exact (Ch _ _ _ C I)..|]. rewrite E in I. apply in_app_or in I as [I|[<-|[]]]; [left; exact (Ch _ _ _ C I)|right; eauto].
Qed.

(** ** Beside the messages of the connection *)
(** Request [l] is the message [u], which begins behind [b] octets. *)
Record IsMessage (l : D.life) (b : nat) (u : bytes) (a : request) : Prop := mkIs {
  im_begin : (NgxFacts.shift K0 (D.l_beg l) (D.l_tb l) + NgxFacts.starts_at (D.l_beg l))%Z = Z.of_nat b;
  im_end : (NgxFacts.shift K0 (D.l_beg l) (D.l_tb l) + D.stands (D.l_end l))%Z = Z.of_nat (b + length u);
  im_holds : exists d, Held (D.l_end l) d /\ NgxHF.Corresponds a d }.
Lemma enc_app a b : enc (a ++ b) = enc a ++ enc b. Proof. unfold ReqLineStep.zs. apply map_app. Qed.
Lemma enc_len a : length (enc a) = length a. Proof. unfold ReqLineStep.zs. apply length_map. Qed.
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, Text o a c) os qs.
Definition behind (n : nat) : nat := length (concat (firstn n os)).
Lemma chained_places T ls P : Chained T ls P -> forall z, enc (concat os) = T ++ z -> length ls <= length os /\ P = enc (concat (firstn (length ls) os)) /\
  forall n l, nth_error ls n = Some l -> exists u a, nth_error os n = Some u /\ nth_error qs n = Some a /\ IsMessage l (behind n) u a /\ behind n + length u <= length T.
Proof.
  induction 1 as [|ls P l C K R q d W pos out e y Ch IH E1 F St E2 E3 E4 E5 E6 E7]; intros z Ew; [split; [cbn; lia|]; split; [reflexivity|]; intros [|n] l E; discriminate E|].
  destruct (IH z Ew) as (Ln & EP & Al). set (m := length ls) in *. pose proof (ends_in _ _ _ _ _ _ _ F St E2) as (B1 & B2).
  assert (Er : enc (concat (skipn m os)) = (R ++ d) ++ y ++ z).
  { rewrite <- (firstn_skipn m os), concat_app, enc_app, <- EP, E7 in Ew. rewrite <- !app_assoc in Ew. apply app_inv_head in Ew. rewrite Ew, <- !app_assoc. reflexivity. }
  assert (Nc : C <> []) by (intros ->; unfold PL.blen in *; cbn in E5; lia).
  destruct (nth_error os m) as [u|] eqn:Eu.
  2: { exfalso. apply nth_error_None in Eu. rewrite skipn_all2 in Er by exact Eu. rewrite E4 in Er. cbn in Er. destruct C; [congruence|discriminate Er]. }
  destruct (os_at os qs Os m u Eu) as (a & c & Ea & U). rewrite (from_cons os m u Eu) in Er.
  destruct (is_message K R q _ W pos out (R ++ d) u a c _ (y ++ z) F St E2 E3 (eq_sym Er) U) as (Ep & Hd).
  assert (Lc : length C = length u) by (unfold PL.blen in *; lia).
  assert (Ec : C = enc u).
  { rewrite E4, enc_app, <- app_assoc in Er. apply (f_equal (firstn (length C))) in Er. rewrite (firstn_app (length C) C), firstn_all, Nat.sub_diag, firstn_O, app_nil_r in Er. rewrite <- Er, firstn_app, enc_len, Lc, Nat.sub_diag, firstn_O, app_nil_r. rewrite <- (enc_len u). apply firstn_all. }
  assert (Lm : m < length os) by (apply nth_error_Some; congruence). rewrite length_app. cbn [length]. fold m. replace (m + 1) with (S m) by lia. split; [exact Lm|]. split.
  - rewrite (NgxFacts.firstn_snoc _ _ _ Eu), concat_app, enc_app, <- EP. cbn [concat]. rewrite app_nil_r, Ec. reflexivity.
  - intros n l0 El. destruct (Nat.lt_ge_cases n m) as [Lt|Ge]; [rewrite nth_error_app1 in El by exact Lt; exact (Al n l0 El)|]. rewrite nth_error_app2 in El by exact Ge. fold m in El. destruct (n - m) as [|k] eqn:Ek; [|destruct k; discriminate El]. injection El as <-. replace n with m by lia.
    exists u, a. split; [exact Eu|]. split; [exact Ea|]. assert (Lp : length P = behind m) by (rewrite EP, enc_len; reflexivity). destruct (whole_stands _ _ _ _ E2) as (Sd & _).
    assert (Lt : behind m + length u <= length T) by (rewrite E7, (app_assoc R), E4, !length_app, Lp; lia). split; [|exact Lt]. split; [| |exact Hd]; unfold NgxFacts.shift; rewrite E1, E6; cbn [NgxFacts.starts_at start_in c_ph got NgxHF.SO.CL.c_w NgxHF.SO.CL.c_pos]; rewrite ?Sd; unfold PL.blen in *; rewrite !length_app; lia.
Qed.
Theorem no_headless s z : KC.client_run cd s -> enc (concat os) = D.s_got s ++ z -> forall l, In l (D.s_lives s) -> D.whole (D.l_end l).
Proof.
  intros R Ew l I. destruct (life_headless s l R I) as [W|(ls & P & _ & C & (v & Ev) & (K & R0 & q & d & Fq & St & Gt & ET))]; [exact W|exfalso].
  destruct (chained_places _ _ _ C z Ew) as (_ & EP & _). set (m := length ls) in *. rewrite ET, EP in Ew. rewrite <- (firstn_skipn m os) in Ew at 1. rewrite concat_app, enc_app, <- !app_assoc in Ew. apply app_inv_head in Ew.
  destruct (NineLife.nine_life V Call Disp PCall KA K R0 q _ v Fq St Ev) as (t & w & _ & _ & Vw & _ & N). rewrite Ev in Gt. cbn [got] in Gt. rewrite Vw in Gt. apply app_inv_head in Gt.
  destruct (nth_error os m) as [u|] eqn:Eu.
  - destruct (os_at os qs Os m u Eu) as (a & c & _ & U). rewrite (from_cons os m u Eu) in Ew. apply (NineLife.nine_silent w t z u a c (concat (skipn (S m) os)) N U). rewrite Gt, <- app_assoc. symmetry. exact Ew.
  - apply nth_error_None in Eu. rewrite skipn_all2 in Ew by exact Eu. symmetry in Ew. rewrite app_assoc, <- Gt in Ew. apply app_eq_nil in Ew as (Ew & _). destruct N as [(c & k & ver & L & _ & _ & W & _) _ _ _]. destruct (line_continuity c k ver [] L) as (Rc & _). rewrite <- W, Ew in Rc. vm_compute in Rc. discriminate Rc.
Qed.
Theorem places s z : KC.client_run cd s -> enc (concat os) = D.s_got s ++ z ->
  forall n l, nth_error (D.s_lives s) n = Some l -> D.whole (D.l_end l) -> exists u a, nth_error os n = Some u /\ nth_error qs n = Some a /\ IsMessage l (behind n) u a /\ behind n + length u <= length (D.s_got s).
Proof.
  intros R Ew n l El Wh. pose proof (chain_run s R) as L. unfold Line in L. destruct L as [_ _ _ E|x P _ _ C _ _|o P _ _ C _|o P _ _ _ C _|o ls0 l0 P _ _ _ _ E C N].
  - rewrite E in El. destruct n; discriminate El.
  - exact (proj2 (proj2 (chained_places _ _ _ C z Ew)) n l El).
  - exact (proj2 (proj2 (chained_places _ _ _ C z Ew)) n l El).
  - exact (proj2 (proj2 (chained_places _ _ _ C z Ew)) n l El).
  - rewrite E in El. destruct (Nat.lt_ge_cases n (length ls0)) as [Lt|Ge]; [rewrite nth_error_app1 in El by exact Lt; exact (proj2 (proj2 (chained_places _ _ _ C z Ew)) n l El)|].
    rewrite nth_error_app2 in El by exact Ge. destruct (n - length ls0) as [|k]; [injection El as <-; destruct (headless_not _ _ _ N Wh)|destruct k; discriminate El].
Qed.
End CHAIN.
