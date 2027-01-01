(** * DELTA66, DELTA67, DELTA68: a chunked body on its way through both nginx

    The proxy of [NgxProxyChunk] before the origin of [NgxChunk], joined only
    by [Compose].  The client may send its bodies in chunks, both programs may
    refuse, a body may stop short, and what follows is still in the execution.

    - [old_pair_is_body]: each joint execution of [RoleRun] is one of these,
      state by state;
    - [body_made]: request [a] of the proxy to the origin is what its writer
      made of a request of the client that it had read whole: with
      Content-Length, or without a body, never in chunks; its body is the
      content of the client's body;
    - [body_agree]: request [n] that the origin read whole is request [n] of
      the proxy: same beginning, same end, all of it was written, and the
      same method, target, version, fields and body.  This is
      [ReqAgree.request_agree] on the wider executions;
    - [body_kept]: and if the client's octets are messages of the strict
      grammar, by length or in chunks, the origin's body is the content of the
      message of the client, octet by octet; the chunks, their extensions and
      the trailers are not in it.

    So the framing changes and the content does not: [WireBytes] of the two
    messages differ, and nothing here says that they are equal.

    Conditions: as in [ReqAgree], now for the requests that were sent on
    ([Sent]): they can be passed on ([ReqMade.InDomain], which nginx's parser
    gives of every request: [WidePass]), and the content of a body that came
    in chunks can be counted in an [off_t].  A request may have come without
    a version ([life_sized]; up to DELTA100 this was excluded, DELTA-O38).  Nothing is asked of the octets of a connection, neither of what
    the proxy wrote nor of what the client did (DELTA-O13-B, DELTA-F31).  The
    bound on the content is not one on a chunk: many chunks, each of which
    nginx takes, can have more content than an [off_t] holds.  The answers on
    their way back are in [BodyAgree].  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxBodies.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint.
From DMJoint Require RoleRun ChunkReads.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree NoChunk.
From IVLife Require NgxPlace.
From IVLife Require Import SentText.
From IVLife Require NineLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module Y := DMNgxProxy.NgxProxyChunk.
Module CR := DMJoint.ChunkReads.
Module NB := DMNginx.NgxChunk.
Module KB := DMNginx.NgxBodies.
Local Abbreviation zs := ReqLineStep.zs.

(** ** The ports *)
Theorem fit_body_origin cd : Fit_origin (NB.nginx_body cd).
Proof.
  destruct (RoleRun.fit_nginx_origin cd) as [_ F2 F3]. split; [|exact F2|exact F3]. intros s s' S. exact (NgxFacts.on_wire _ _ (NB.body_onward cd _ _ S)).
Qed.
Lemma pbody_wire cd host s s' : Y.pbody cd host s s' -> starts (X.up_gives s) (X.up_gives s').
Proof.
  assert (Base : forall a b, X.pstep cd host a b -> starts (X.up_gives a) (X.up_gives b)) by (intros a b S; exact (fp_adds _ (RoleRun.fit_nginx_proxy cd host) a b S)).
  intros [W _|n' _ ->]; [|apply starts_refl]. destruct (NgxProxyWide.headless_shadow _ _ _ _ W) as [S|[(n & n' & cs & sr & _ & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & _ & -> & ->)|(s1 & S & _ & _ & C & _)]]]]; try (apply starts_refl).
  - exact (Base _ _ S).
  - unfold X.up_gives at 2. rewrite C. exact (Base _ _ S).
Qed.
Theorem fit_body_proxy cd host : Fit_proxy (Y.nginx_proxy_body cd host).
Proof. destruct (RoleRun.fit_nginx_proxy cd host) as [_ F2 F3 F4]. split; [|exact F2|exact F3|exact F4]. intros s s' S. exact (pbody_wire _ _ _ _ S). Qed.

(** ** The writer *)
(** Of the requests that were sent on: they can be passed on.  One of them may
    have come without a version (HTTP/0.9): it is written as HTTP/1.1, with
    no body, like the others ([life_sized], DELTA-O38).  The length of a body that came in chunks can
    be held in an [off_t], in which nginx counts it; that of a body with a
    length is held there by itself ([held_length]).  Nothing is asked of the
    octets of the connection. *)
Definition Sent (hostv : bytes) (p : X.pst) : Prop := forall a l, In a (asked p) -> nth_error (D.s_lives (X.p_n p)) (X.a_no a) = Some l -> InDomain hostv (D.l_end l) /\ (X.body_chunked (life_obj l) = true -> (Z.of_nat (length (X.body_octs (life_obj l))) < 2 ^ 63)%Z).
Lemma held_length cd s l : Contracts cd -> NB.client_run cd s -> In l (D.s_lives s) -> D.whole (D.l_end l) -> (Q.rq_cl (c_rq (D.l_end l)) < 2 ^ 63)%Z.
Proof.
  intros Ct R I Wh. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. destruct (CR.life_star V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm s l R I Wh) as (K & R0 & q & d & W & pos & out & Fq & St & _).
  assert (B : (Q.rq_cl (c_rq (start_in K R0 q)) < 2 ^ 63)%Z) by (cbn [start_in c_rq]; rewrite (Q.fr_cl _ Fq); reflexivity). clear - CS St B. induction St as [|s0 s1 s2 S _ IH]; [exact B|]. exact (IH (cl_step V Call Disp PCall KR on CS _ _ S B)).
Qed.
(** What the proxy takes for the body of a request that it read, of either
    kind. *)
Theorem side_sized cd s n l : Contracts cd -> NB.client_run cd s -> nth_error (D.s_lives s) n = Some l -> (X.body_chunked (life_obj l) = true -> (Z.of_nat (length (X.body_octs (life_obj l))) < 2 ^ 63)%Z) ->
  (X.up_len (life_obj l) < 2 ^ 63)%Z /\ Z.of_nat (length (X.body_octs (life_obj l))) = Z.max 0 (X.up_len (life_obj l)) /\
  ((exists W e x, c_ph (D.l_end l) = PEnd (EAcc W e x) /\ X.body_octs (life_obj l) = x /\ x = map (fun z => nth (Z.to_nat z) W 0%Z) (KB.content_places (D.l_at l) W)) \/
   ((exists v, c_ph (D.l_end l) = PEnd (E09 v)) /\ X.body_octs (life_obj l) = [])).
Proof.
  intros Ct Rc El Bc. pose proof (nth_error_In _ _ El) as I.
  assert (Lh : D.whole (D.l_end l) \/ exists K R0 q v, Q.Fresh q /\ (exists V Call Disp PCall KR, CStar Q.conf_default V Call Disp PCall KR (start_in K R0 q) (D.l_end l)) /\ c_ph (D.l_end l) = PEnd (E09 v)).
  { destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. destruct (CR.life_headless V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm _ l Rc I) as [W|(_ & _ & _ & _ & (v & Ev) & (K & R0 & q & _ & Fq & St & _))]; [left; exact W|right]. exists K, R0, q, v. split; [exact Fq|]. split; [|exact Ev]. do 5 eexists. exact St. }
  destruct Lh as [Wh|(K & R0 & q & v & Fq & (V & Call & Disp & PCall & KR & St) & Ev)].
  - pose proof Wh as (W & e & x & Ew). destruct (Y.life_content _ _ l (life_obj l) W e x Rc I eq_refl eq_refl Ew) as (B1 & B2 & B3 & _). split; [|split; [rewrite B3, B2; reflexivity|]].
    + unfold X.up_len. destruct (X.body_chunked (life_obj l)); [exact (Bc eq_refl)|exact (held_length _ _ _ Ct Rc I Wh)].
    + left. exists W, e, x. split; [exact Ew|]. split; [exact B2|congruence].
  - destruct (NineLife.nine_blank V Call Disp PCall KR K R0 q _ v Fq St Ev) as (N1 & N2 & _). destruct (Y.life_forms _ _ _ Rc I) as (F & _).
    assert (S0 : (0 <= D.stands (D.l_at l))%Z) by (destruct F as [v0 Pv Q0|k _ Pk _|W1 p1 x1 C Pk _ _ _|e _ Pe N X|k _ Pk _ _ _ _ _|W1 p1 x1 C Pk L Q0 L' O]; try congruence; [unfold D.stands; rewrite Pv; lia|apply X]).
    assert (Ch : X.body_chunked (life_obj l) = false) by (unfold X.body_chunked, life_obj; cbn [D.o_c]; rewrite N2; reflexivity).
    assert (B : X.body_octs (life_obj l) = []) by (unfold X.body_octs; rewrite Ch; unfold life_obj; cbn [D.o_at D.o_c]; unfold D.stands at 1; rewrite Ev; replace (Z.to_nat (0 - D.stands (D.l_at l))) with 0 by lia; reflexivity).
    assert (U : X.up_len (life_obj l) = (-1)%Z) by (unfold X.up_len; rewrite Ch; exact N1). rewrite B, U. split; [reflexivity|]. split; [reflexivity|]. right. eauto.
Qed.
Theorem life_sized cd host p n l : Contracts cd -> Y.pbody_run cd host p -> nth_error (D.s_lives (X.p_n p)) n = Some l -> (X.body_chunked (life_obj l) = true -> (Z.of_nat (length (X.body_octs (life_obj l))) < 2 ^ 63)%Z) ->
  (X.up_len (life_obj l) < 2 ^ 63)%Z /\ Z.of_nat (length (X.body_octs (life_obj l))) = Z.max 0 (X.up_len (life_obj l)) /\
  ((exists W e x, c_ph (D.l_end l) = PEnd (EAcc W e x) /\ X.body_octs (life_obj l) = x /\ x = map (fun z => nth (Z.to_nat z) W 0%Z) (KB.content_places (D.l_at l) W)) \/
   ((exists v, c_ph (D.l_end l) = PEnd (E09 v)) /\ X.body_octs (life_obj l) = [])).
Proof. intros Ct R. exact (side_sized _ _ _ _ Ct (Y.pbody_client_run _ _ _ R)). Qed.
(** The body of the client's request, as nginx holds it. *)
Definition body_held (l : D.life) : bytes := zoct (X.body_octs (life_obj l)).
(** One request that the writer made for a client, whatever connection it is
    written on. *)
Theorem side_made cd hostv p a : Contracts cd -> hostv <> [] -> NB.client_run cd (X.p_n p) -> XF.Asked (zs hostv) (X.p_n p) (X.a_no a) (X.a_text a) ->
  (forall l, nth_error (D.s_lives (X.p_n p)) (X.a_no a) = Some l -> InDomain hostv (D.l_end l) /\ (X.body_chunked (life_obj l) = true -> (Z.of_nat (length (X.body_octs (life_obj l))) < 2 ^ 63)%Z)) ->
  exists q l, MadeOf hostv p a q /\ nth_error (D.s_lives (X.p_n p)) (X.a_no a) = Some l /\ req_body q = body_held l /\ req_trailers q = [] /\
    ((exists W e x, c_ph (D.l_end l) = PEnd (EAcc W e x) /\ body_held l = zoct x /\ x = map (fun z => nth (Z.to_nat z) W 0%Z) (KB.content_places (D.l_at l) W)) \/
     ((exists v, c_ph (D.l_end l) = PEnd (E09 v)) /\ body_held l = [])).
Proof.
  intros Ct Nh R (l & o & El & Eo & Ea & Tx) Dm.
  destruct (Dm l El) as (Ind & Bc). pose proof (text_obj _ _ _ _ Eo Ea Tx) as Tx'. destruct (side_sized _ _ _ _ Ct R El Bc) as (B1 & B2 & B3).
  destruct (made_whole hostv (life_obj l) (X.a_text a) Nh Ind Tx' B1 B2) as (m & t & fs & lo & M1 & M2 & M3 & M4 & _ & _ & cl & M5).
  eexists. exists l. split; [split; [exists l, m, t, fs, lo; auto 10|exists cl; exact M5]|]. split; [exact El|]. split; [reflexivity|]. split; [reflexivity|]. unfold body_held.
  destruct B3 as [(W & e & x & Ew & Bx & Cx)|(Ev & Bx)]; [left; exists W, e, x; split; [exact Ew|]; split; [rewrite Bx; reflexivity|exact Cx]|right; split; [exact Ev|rewrite Bx; reflexivity]].
Qed.
Theorem body_made cd hostv p : Contracts cd -> hostv <> [] -> Y.pbody_run cd (zs hostv) p -> Sent hostv p -> forall n a, nth_error (asked p) n = Some a -> X.a_beg a = length (concat (firstn n (map X.a_text (asked p)))) /\
  exists q l, MadeOf hostv p a q /\ nth_error (D.s_lives (X.p_n p)) (X.a_no a) = Some l /\ req_body q = body_held l /\ req_trailers q = [] /\
    ((exists W e x, c_ph (D.l_end l) = PEnd (EAcc W e x) /\ body_held l = zoct x /\ x = map (fun z => nth (Z.to_nat z) W 0%Z) (KB.content_places (D.l_at l) W)) \/
     ((exists v, c_ph (D.l_end l) = PEnd (E09 v)) /\ body_held l = [])).
Proof.
  intros Ct Nh R Dm n a E. pose proof (nth_error_In _ _ E) as Ia.
  unfold Sent in Dm. unfold asked in E, Dm, Ia |- *. destruct (X.p_cs p) as [|u cs] eqn:Ec; [destruct n; discriminate E|]. assert (E0 : nth_error (X.p_cs p) 0 = Some u) by (rewrite Ec; reflexivity).
  destruct (Y.pbody_request _ _ _ _ _ _ _ R E0 E) as (As & Bg). split; [rewrite Bg; unfold XF.whole_of; rewrite firstn_map; reflexivity|].
  exact (side_made cd hostv p a Ct Nh (Y.pbody_client_run _ _ _ R) As (fun l => Dm a l Ia)).
Qed.
Lemma body_front cd host p : Y.pbody_run cd host p -> starts (X.up_gives p) (concat (map X.a_text (asked p))).
Proof.
  intros R. unfold X.up_gives, asked. destruct (X.p_cs p) as [|u cs] eqn:Ec; [exists []; reflexivity|].
  destruct (XF.iv_conn _ _ (NgxProxyWide.go_inv _ _ (Y.pbody_good _ _ _ R)) 0 u ltac:(rewrite Ec; reflexivity)) as ((l & a & k & (Ea & _ & Ew) & _) & _).
  rewrite Ew, Ea. exists (skipn k (X.a_text a)). unfold XF.whole_of. rewrite map_app, concat_app. cbn. rewrite app_nil_r, <- app_assoc, firstn_skipn. reflexivity.
Qed.

(** ** The two roles together *)
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Joined := (jo_run (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B).
Lemma body_roles j : Joined j -> Y.pbody_run cd1 (zs hostv) (jo_px j) /\ NB.body_run cd2 (jo_or j).
Proof. induction 1 as [p o Ip Io _|j j' _ (I1 & I2) S]; [cbn in *; subst; split; constructor|]. destruct S; cbn [jo_px jo_or] in *; (split; [try exact I1|try exact I2]); econstructor; eassumption. Qed.
Theorem body_order j : Joined j ->
  D.covers_down (X.p_n (jo_px j)) (jo_client j) /\ X.up_covers (jo_px j) (D.s_wire (jo_or j)) /\ starts (jo_net j) (X.up_gives (jo_px j)) /\ D.covers_down (jo_or j) (jo_net j).
Proof. exact (joint_order _ _ _ _ _ (fit_body_proxy cd1 (zs hostv)) (fit_body_origin cd2)). Qed.
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []).
Lemma asked_made p : Y.pbody_run cd1 (zs hostv) p -> Sent hostv p -> exists qs, Forall2 (MadeOf hostv p) (asked p) qs.
Proof.
  intros R Rc. pose proof (body_made _ _ _ Ct1 Nh R Rc) as H. enough (G : forall A, (forall n a, nth_error A n = Some a -> exists q, MadeOf hostv p a q) -> exists qs, Forall2 (MadeOf hostv p) A qs).
  { apply G. intros n a E. destruct (H n a E) as (_ & q & l & Mq & _). eauto. }
  induction A as [|a A IH]; intros G; [exists []; constructor|]. destruct (G 0 a eq_refl) as (q & Mq). destruct IH as (qs & F); [intros n b E; exact (G (S n) b E)|]. exists (q :: qs). constructor; assumption.
Qed.
Lemma body_got_front j : Joined j -> exists z, enc (concat (map X.a_text (asked (jo_px j)))) = D.s_got (jo_or j) ++ z.
Proof.
  intros J. destruct (body_order _ J) as (_ & _ & S1 & (z & E) & _). destruct (starts_trans _ _ _ S1 (body_front _ _ _ (proj1 (body_roles _ J)))) as (y & ->). exists (z ++ enc y).
  unfold enc. rewrite map_app, app_assoc. f_equal. exact E.
Qed.
(** Where the messages lie on the connection of a reader. *)
Definition Placed (cd : D.code) (s : D.st) (os : list bytes) (qs : list request) : Prop :=
  forall n l, nth_error (D.s_lives s) n = Some l -> D.whole (D.l_end l) -> exists u a, nth_error os n = Some u /\ nth_error qs n = Some a /\ CR.IsMessage (D.cd_mem cd) l (CR.behind os n) u a /\ CR.behind os n + length u <= length (D.s_got s).
Lemma places_of cd s os qs z : Contracts cd -> NB.client_run cd s -> Forall2 (fun o a => exists c, Text o a c) os qs -> enc (concat os) = D.s_got s ++ z -> Placed cd s os qs.
Proof.
  intros Ct R Os Ew. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. exact (CR.places on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm os qs Os s z R Ew).
Qed.
Lemma whole_of_texts cd s os qs z : Contracts cd -> NB.client_run cd s -> Forall2 (fun o a => exists c, Text o a c) os qs -> enc (concat os) = D.s_got s ++ z -> forall l, In l (D.s_lives s) -> D.whole (D.l_end l).
Proof.
  intros Ct R Os Ew. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. exact (CR.no_headless on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm os qs Os s z R Ew).
Qed.
Theorem body_agree j : Joined j -> Sent hostv (jo_px j) -> forall n l, nth_error (D.s_lives (jo_or j)) n = Some l -> D.whole (D.l_end l) ->
  exists a, nth_error (asked (jo_px j)) n = Some a /\ SameRequest cd2 hostv (jo_px j) n l a.
Proof.
  intros J Rc n l El Wh. destruct (body_roles _ J) as (R1 & R2). destruct (asked_made _ R1 Rc) as (qs & Fq). pose proof (texts_read _ _ _ Fq) as Os. destruct (body_got_front _ J) as (z & Ew).
  destruct (places_of _ _ _ _ z Ct2 (NB.body_client_run _ _ R2) Os Ew n l El Wh) as (u & q & Eu & Eq & [I1 I2 (d & Hd & [C1 C2 C3 C4 C5 _])] & Lt).
  rewrite nth_error_map in Eu. destruct (nth_error (asked (jo_px j)) n) as [a|] eqn:Ea; [|discriminate Eu]. injection Eu as <-. exists a. split; [reflexivity|].
  destruct (body_made _ _ _ Ct1 Nh R1 Rc n a Ea) as (Bg & _). change (CR.behind (map X.a_text (asked (jo_px j))) n) with (length (concat (firstn n (map X.a_text (asked (jo_px j)))))) in *. rewrite <- Bg in I1, I2, Lt.
  split; [unfold first_of; rewrite I1; lia|unfold end_of; rewrite I2; lia| |].
  - destruct (body_order _ J) as (_ & _ & (y & Ey) & (z0 & Ez) & _). rewrite Ey, length_app. apply (f_equal (@length Z)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. lia.
  - exists q, d. split; [|auto 10]. clear - Fq Ea Eq. revert n Ea Eq. induction Fq as [|b r A qs M F IH]; intros [|n] Ea Eq; try discriminate Ea; cbn in *; [injection Ea as <-; injection Eq as <-; exact M|exact (IH n Ea Eq)].
Qed.
(** ** From the client to the origin *)
Lemma held_out s d : Held s d -> forall W p x, c_ph s = PEnd (EAcc W p x) -> req_body d = zoct x.
Proof. intros (w & r & o & z & A & ->) W p x E. unfold Agrees in A. rewrite E in A. destruct A as (l & _ & A). injection A as _ -> _. reflexivity. Qed.
Theorem body_kept j cs ms z : Joined j -> Sent hostv (jo_px j) -> Forall2 (fun o a => exists c, Text o a c) cs ms -> enc (concat cs) = D.s_got (X.p_n (jo_px j)) ++ z ->
  forall n l, nth_error (D.s_lives (jo_or j)) n = Some l -> D.whole (D.l_end l) ->
  exists a m d, nth_error (asked (jo_px j)) n = Some a /\ SameRequest cd2 hostv (jo_px j) n l a /\ nth_error ms (X.a_no a) = Some m /\ Held (D.l_end l) d /\ req_body d = req_body m /\ req_trailers d = [].
Proof.
  intros J Rc Os Ew n l El Wh. destruct (body_agree j J Rc n l El Wh) as (a & Ea & Sm). destruct (body_roles _ J) as (R1 & R2).
  destruct (body_made _ _ _ Ct1 Nh R1 Rc n a Ea) as (_ & q & k & Mq & Ek & Bq & _ & Pk0).
  assert (Wk : D.whole (D.l_end k)) by exact (whole_of_texts _ _ _ _ z Ct1 (Y.pbody_client_run _ _ _ R1) Os Ew k (nth_error_In _ _ Ek)).
  destruct Pk0 as [(W & e & x & Pk & Bh & _)|((v & Pk) & _)]; [|destruct Wk as (w0 & p0 & x0 & Wk); congruence].
  destruct (places_of _ _ _ _ z Ct1 (Y.pbody_client_run _ _ _ R1) Os Ew _ k Ek ltac:(do 3 eexists; exact Pk)) as (u & m & _ & Em & [_ _ (dk & Hk & Ck)] & _).
  pose proof Sm as [_ _ _ (q' & d & Mq' & Hd & _ & _ & _ & _ & Bd)]. exists a, m, d. split; [exact Ea|]. split; [exact Sm|]. split; [exact Em|]. split; [exact Hd|]. split.
  - rewrite Bd, <- (NgxHF.co_body _ _ Ck), (held_out _ _ Hk _ _ _ Pk), <- Bh. destruct Mq' as [(k' & m1 & t1 & fs1 & lo1 & Ek' & _ & _ & _ & _ & ->) _]. rewrite Ek in Ek'. injection Ek' as <-. reflexivity.
  - destruct Hd as (w & r & o & z1 & _ & ->). reflexivity.
Qed.
End PAIR.

(** ** The old executions *)
Theorem old_pair_is_body cd1 cd2 hostv Cl B j : jo_run (X.nginx_proxy cd1 (zs hostv)) (NgxOrigin.nginx_origin cd2) Cl B j -> jo_run (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B (@Joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) (jo_client j) (jo_px j) (jo_net j) (jo_or j)).
Proof.
  intros J. induction J as [p o Ip Io Co|j j' J IH S]; [apply JoInit; assumption|]. destruct (roles_run _ _ _ _ _ _ J) as (R1 & R2).
  eapply JoStep; [exact IH|]. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; [apply JoClient; exact H|apply JoProxy; [|exact H1|exact H2]|apply JoNet; exact H|apply JoOrigin; [|exact H1]].
  - pose proof (NgxProxyWide.old_is_wide _ _ _ R1) as W. refine (Y.YOld _ _ _ _ (NgxProxyWide.WBase _ _ _ _ H _) (Y.mild_fits _ _ (Y.mild_run _ _ _ W))). intros (x & v & E & Ha & P). destruct (NgxProxyWide.run_versioned _ _ _ R1 _ v E Ha P).
  - refine (NB.BOld _ _ _ (NgxRefuse.wide_old _ _ _ H) (NB.calm_fits _ _ (NB.calm_run cd2 _ (NgxRefuse.base_wide _ _ _ (proj2 (NgxRefuse.base_origin _ _) R2))))).
Qed.
