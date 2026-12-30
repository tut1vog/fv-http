(** * DELTA71 to DELTA75: requests, responses and transactions, with bodies in chunks

    The general theorems of DELTA-II-B, for each state of
    [BodyPair.BodyDomain].

    The domains (DELTA71, DELTA-F22):
    - [old_domain_body], [old_step_run]: the executions of
      [ReuseAgree.Domain] are among these, state by state;
    - [both_is_body]: each state that the pair of [BothRefuse] reaches, in
      which both programs may refuse a request, is reached here.  This is of
      reachable states only: [ChunkPass.Sent] and [Counted] are not claimed
      of them.

    What holds:
    - [body_gave] (DELTA72): each response of the origin is one for the
      request of the same number;
    - [body_response_agree], [body_request_agree] (DELTA73): what one side read
      is what the other wrote, from the first octet to the last;
    - [body_settled], [body_settled_stays], [body_idle], [body_moment]
      (DELTA74): before a request is put on the connection, all before it are
      settled; they stay so, and no octet of one is in another;
    - [body_passed_on], [body_passed_same], [body_passed_apart],
      [body_own_made] (DELTA75): each response to the client has its chain back
      to the client's request, or the proxy made it itself;
    - [body_part_response], [body_part_now], [body_part_ended],
      [body_part_every]: the same of messages of which a part was read, and of
      a request that has ended short.

    That a response is right for its request is not said, only whose it is.
    That there will be one is not said either.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxBodies NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint.
From IVLife Require Import RespEvents NgxPlace.
From DMJoint Require RoleRun ChunkReads RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead LineRead Refused RefusedReads NoChunk PassOn BothRefuse ChunkPass BodyPair PartAll ReadEnd.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.

Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

(** ** The older executions are among these *)
(** Without HTTP/0.9, each request that is behind was read whole. *)
Lemma lives_whole cd host p : X.prun cd host p -> forall l, In l (D.s_lives (X.p_n p)) -> D.whole (D.l_end l).
Proof.
  induction 1 as [|p p' _ IH S]; [intros l []|]. destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [exact IH|]. destruct M as [Sd|h b u A|x u A]; [destruct Sd|destruct A|destruct A]; cbn [D.s_lives] in *; try exact IH.
  intros l I. apply in_app_or in I as [I|[<-|[]]]; [exact (IH _ I)|assumption].
Qed.
(** So the head of a response is written there for every request. *)
Lemma head_there cd host p no l r' : X.prun cd host p -> nth_error (D.s_lives (X.p_n p)) no = Some l -> head_for (X.p_n p) no r' = RH.resp_head r'.
Proof. intros R E. unfold head_for. rewrite E. destruct (lives_whole _ _ _ R _ (nth_error_In _ _ E)) as (w & x & o & W). unfold nine_end. rewrite W. reflexivity. Qed.
Lemma sized_is_wide cd s s' : NR.wide cd (sized_step cd) s s' -> NR.wide cd (O.origin_step cd) s s'.
Proof. intros [S|L|a b C1 C2 C3 C4 C5 C6]; [exact (NR.WBase _ _ _ _ (sized_is _ _ _ S))|exact (NR.WLast _ _ _ _ L)|exact (NR.WDrain _ _ _ _ a b C1 C2 C3 C4 C5 C6)]. Qed.
Section OLD.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation NewP := (Y.nginx_proxy_body cd1 (zs hostv)).
Local Abbreviation NewO := (NB.nginx_body cd2).
Local Abbreviation Both := (jo_run (wide_proxy cd1 (zs hostv)) (refusing_origin cd2) Cl B).
Definition both_as (j : joint (wide_proxy cd1 (zs hostv)) (refusing_origin cd2)) : joint NewP NewO := @Joint NewP NewO (jo_client j) (jo_px j) (jo_net j) (jo_or j).
Definition old_as (j : joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)) : joint NewP NewO := @Joint NewP NewO (jo_client j) (jo_px j) (jo_net j) (jo_or j).
(** DELTA-F22: the joint executions in which both programs may refuse. *)
Lemma both_runs j : Both j -> W.pwide_run cd1 (zs hostv) (jo_px j) /\ NR.wide_run cd2 (O.origin_step cd2) (jo_or j).
Proof. induction 1 as [p o Ip Io _|j j' _ (I1 & I2) S]; [cbn in *; subst; split; constructor|]. destruct S; cbn [jo_px jo_or] in *; (split; [try exact I1|try exact I2]); econstructor; try eassumption. exact (sized_is_wide _ _ _ H). Qed.
Lemma both_step j j' : Both j -> jo_step (wide_proxy cd1 (zs hostv)) (refusing_origin cd2) Cl j j' -> jo_step NewP NewO Cl (both_as j) (both_as j').
Proof.
  intros J S. destruct (both_runs _ J) as (R1 & R2). unfold both_as. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *.
  - apply JoClient. exact H.
  - apply JoProxy; [|exact H1|exact H2]. exact (Y.YOld _ _ _ _ H (Y.mild_fits _ _ (Y.mild_run _ _ _ R1))).
  - apply JoNet. exact H.
  - apply JoOrigin; [|exact H1]. exact (NB.BOld _ _ _ (sized_is_wide _ _ _ H) (NB.calm_fits _ _ (NB.calm_run cd2 _ R2))).
Qed.
Theorem both_is_body j : Both j -> jo_run NewP NewO Cl B (both_as j).
Proof. intros J. induction J as [p o Ip Io Co|j j' J IH S]; [apply JoInit; assumption|exact (JoStep _ _ _ _ _ _ IH (both_step _ _ J S))]. Qed.
(** The domain of the older theorems. *)
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Lemma reach_sent p : X.prun cd1 (zs hostv) p -> Reach hostv p -> Sent hostv p.
Proof.
  intros R Dm a l _ E. split; [exact (lives_whole _ _ _ R _ (nth_error_In _ _ E))|]. unfold Reach in Dm. rewrite Forall_forall in Dm. split; [exact (Dm _ (nth_error_In _ _ E))|].
  rewrite (proj1 (up_held _ _ _ _ _ Ct1 R E)). discriminate.
Qed.
Theorem old_domain_body j : Domain cd1 cd2 hostv Cl B j -> BodyDomain cd1 cd2 hostv Cl B (old_as j).
Proof.
  intros Do. pose proof Do as (J & Rc). split; [exact (old_pair_is_body _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ J))|]. split; [exact (reach_sent _ (px_of _ _ _ _ _ _ J) Rc)|].
  exact (gave_counted _ _ _ (lk_gave _ _ _ (link _ _ _ _ _ Ct1 Ct2 Nh Ex j Do))).
Qed.
Lemma old_step_run j j' : jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B j -> jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl j j' -> jo_step NewP NewO Cl (old_as j) (old_as j').
Proof.
  intros J S. pose proof (px_of _ _ _ _ _ _ J) as R1. pose proof (origin_of _ _ _ _ _ _ J) as R2. unfold old_as. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; [apply JoClient; exact H|apply JoProxy; [|exact H1|exact H2]|apply JoNet; exact H|apply JoOrigin; [|exact H1]].
  - pose proof (W.old_is_wide _ _ _ R1) as Wd. refine (Y.YOld _ _ _ _ (W.WBase _ _ _ _ H _) (Y.mild_fits _ _ (Y.mild_run _ _ _ Wd))). intros (x & v & E & Ha & P). destruct (W.run_versioned _ _ _ R1 _ v E Ha P).
  - refine (NB.BOld _ _ _ (NR.wide_old _ _ _ (sized_is _ _ _ H)) (NB.calm_fits _ _ (NB.calm_run cd2 _ (NR.base_wide _ _ _ (proj2 (NR.base_origin _ _) R2))))).
Qed.
End OLD.

(** Each request that the origin has left behind is one that it read whole. *)
Lemma origin_whole cd s : NB.body_run cd s -> forall l, In l (D.s_lives s) -> D.whole (D.l_end l).
Proof.
  induction 1 as [|s s' _ IH S]; [intros l []|]. destruct S as [[[S|h b m r S _ _ _]|L|a b _ _ _ _ _ ->] _|C]; [destruct S|destruct S| | |]; cbn [D.s_lives] in *; try exact IH.
  - intros l I. apply in_app_or in I as [I|[<-|[]]]; [exact (IH _ I)|assumption].
  - destruct (NR.last_at _ _ _ L) as (e & o & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). rewrite E. exact IH.
  - destruct (NB.chunk_still _ _ _ C) as (_ & _ & _ & _ & E & _). rewrite E. exact IH.
Qed.

Lemma body_src cd host p p' x : Y.pbody cd host p p' -> In x (X.p_src p) -> In x (X.p_src p').
Proof.
  intros [S _|n' _ ->] I; [|exact I]. destruct (W.headless_shadow _ _ _ _ S) as [S1|[(n & n' & cs & sr & _ & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & _ & -> & ->)|(s1 & S1 & _ & _ & _ & _ & ->)]]]]; cbn [X.p_src] in *; try exact I; try (apply in_or_app; auto; fail);
    exact (more_in _ _ _ (proj2 (proj2 (XF.pstep_onward _ _ _ _ S1))) I).
Qed.

(** ** Responses, requests and their transactions *)
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Joined := (jo_run (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B).
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation later := (body_later cd1 cd2 hostv Cl).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation lnk j Do := (body_linked cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation inv j Do := (pair_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
(** DELTA72: the origin's response [i] is one for request [i] of the proxy. *)
Theorem body_gave j i e : Dom j -> nth_error (D.s_resp (jo_or j)) i = Some e -> Gave hostv (jo_px j) i e.
Proof. intros Do. exact (lk_gave _ _ _ (lnk j Do) i e). Qed.
(** DELTA73. *)
Theorem body_response_agree j : Dom j -> length (answered (jo_px j)) <= length (D.s_resp (jo_or j)) /\
  forall n r, nth_error (answered (jo_px j)) n = Some r -> exists e, nth_error (D.s_resp (jo_or j)) n = Some e /\ SameResponse hostv (jo_px j) (jo_or j) n r e.
Proof. intros Do. exact (linked_response _ _ _ (lnk j Do)). Qed.
Theorem body_response_head j u cs no x pp ca h : Dom j -> X.p_cs (jo_px j) = u :: cs -> X.p_tx (jo_px j) = Some (X.Tx no x pp (X.THead 0 ca)) -> X.read_head (X.there u) = Some h ->
  exists e a q r, nth_error (D.s_resp (jo_or j)) (length (X.u_rd u)) = Some e /\ nth_error (X.u_att u) (length (X.u_rd u)) = Some a /\ MadeOf hostv (jo_px j) a q /\ O.resp_ok r /\ D.e_text e = O.resp_text (req_method q) r /\ h = RH.seen r.
Proof. intros Do. exact (linked_head _ _ _ _ _ _ _ _ _ _ (lnk j Do)). Qed.
Theorem body_request_agree j : Dom j -> length (D.s_lives (jo_or j)) <= length (asked (jo_px j)) /\ forall n l, nth_error (D.s_lives (jo_or j)) n = Some l -> exists a, nth_error (asked (jo_px j)) n = Some a /\ SameRequest cd2 hostv (jo_px j) n l a.
Proof.
  intros (J & Sn & _). assert (H : forall n l, nth_error (D.s_lives (jo_or j)) n = Some l -> exists a, nth_error (asked (jo_px j)) n = Some a /\ SameRequest cd2 hostv (jo_px j) n l a).
  { intros n l E. exact (body_agree _ _ _ _ _ Ct1 Ct2 Nh j J Sn n l E (origin_whole _ _ (proj2 (body_roles _ _ _ _ _ j J)) _ (nth_error_In _ _ E))). }
  split; [|exact H]. destruct (Nat.le_gt_cases (length (D.s_lives (jo_or j))) (length (asked (jo_px j)))) as [L|L]; [exact L|]. destruct (nth_error (D.s_lives (jo_or j)) (length (asked (jo_px j)))) as [l|] eqn:E; [|apply nth_error_None in E; lia].
  destruct (H _ _ E) as (a & Ea & _). apply nth_error_Some in L || idtac. assert (X : nth_error (asked (jo_px j)) (length (asked (jo_px j))) <> None) by congruence. apply nth_error_Some in X. lia.
Qed.
(** ** DELTA74: settled, and separated *)
Theorem body_stages j u cs : Dom j -> X.p_cs (jo_px j) = u :: cs -> X.u_used u <= length (X.u_got u) /\ length (X.u_got u) <= length (D.s_wire (jo_or j)) /\ length (D.s_wire (jo_or j)) <= length (texts (D.s_resp (jo_or j))) /\
  octz (texts (D.s_resp (jo_or j))) = X.u_got u ++ skipn (length (X.u_got u)) (octz (texts (D.s_resp (jo_or j)))).
Proof. intros Do. exact (linked_stages _ _ _ _ _ (lnk j Do)). Qed.
Theorem body_idle j u cs : Dom j -> X.p_cs (jo_px j) = u :: cs -> X.u_open u = true -> X.tx_on (X.p_tx (jo_px j)) <> Some 0 ->
  length (X.u_rd u) = length (X.u_att u) /\ length (D.s_resp (jo_or j)) = length (X.u_att u) /\ X.u_wire u = XF.whole_of (X.u_att u) /\
  D.s_wire (jo_or j) = texts (D.s_resp (jo_or j)) /\ X.u_got u = octz (D.s_wire (jo_or j)) /\ X.u_used u = length (X.u_got u) /\ X.there u = [].
Proof. intros Do. exact (linked_idle _ _ _ _ _ (lnk j Do)). Qed.
Theorem body_done j u cs x cl : Dom j -> X.p_cs (jo_px j) = u :: cs -> X.p_tx (jo_px j) = Some x -> X.t_ph x = X.TDone 0 cl -> X.there u = [].
Proof. intros Do. exact (linked_done _ _ _ _ _ _ _ (lnk j Do)). Qed.
Theorem body_settled j i m : Dom j -> i < m -> m < length (asked (jo_px j)) -> Settled (jo_px j) (jo_or j) i /\ Separated (jo_px j) (jo_or j) i m.
Proof. intros Do. exact (linked_reuse _ _ _ _ _ (lnk j Do)). Qed.
Lemma asked_cs p p' : X.p_cs p' = X.p_cs p -> asked p' = asked p. Proof. unfold asked. intros ->. reflexivity. Qed.
Theorem body_moment j j' u cs : Dom j -> Step j j' -> X.p_cs (jo_px j) = u :: cs -> asked (jo_px j') <> asked (jo_px j) ->
  X.there u = [] /\ X.u_got u = octz (D.s_wire (jo_or j)) /\ D.s_wire (jo_or j) = texts (D.s_resp (jo_or j)) /\ length (D.s_resp (jo_or j)) = length (asked (jo_px j)) /\ (forall i, i < length (asked (jo_px j)) -> Settled (jo_px j) (jo_or j) i) /\ exists a, asked (jo_px j') = asked (jo_px j) ++ [a].
Proof.
  intros Do S Ec N. destruct (step_body _ _ _ _ _ _ S) as ([E|P] & _); [congruence|]. destruct (body_shadow _ _ _ _ P) as [(C & _)|(p1 & S1 & C & _)]; [destruct (N (asked_cs _ _ C))|]. rewrite (asked_cs _ _ C) in *.
  destruct (reuse_idle _ _ _ _ _ _ S1 Ec N) as (Op & Nt & Nx). destruct (body_idle _ _ _ Do Ec Op Nt) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
  assert (Eq : asked (jo_px j) = X.u_att u) by (unfold asked; rewrite Ec; reflexivity). split; [exact Q7|]. split; [exact Q5|]. split; [exact Q4|]. split; [congruence|]. split; [|exact Nx]. exact (linked_quiet _ _ _ _ _ (lnk j Do) Ec Op Nt).
Qed.
(** What a step does to a connection of the proxy, whichever step it is. *)
Lemma body_conns p p' : Y.pbody cd1 (zs hostv) p p' -> XF.COn (X.p_cs p) (X.p_cs p') /\ forall k u, nth_error (X.p_cs p) k = Some u -> exists u', nth_error (X.p_cs p') k = Some u' /\ X.u_used u <= X.u_used u'.
Proof.
  intros P. destruct (body_shadow _ _ _ _ P) as [(C & _)|(p1 & S & C & _)]; rewrite C; [split; [apply XF.con_refl|eauto]|]. split; [exact (proj1 (proj2 (XF.pstep_onward _ _ _ _ S)))|]. intros k u E. exact (used_grows _ _ _ _ _ _ S E).
Qed.
Theorem body_settled_stays j j' i : Step j j' -> Settled (jo_px j) (jo_or j) i -> Settled (jo_px j') (jo_or j') i.
Proof.
  intros S. destruct (step_body _ _ _ _ _ _ S) as (P & Or). assert (Ms : More (D.s_resp (jo_or j)) (D.s_resp (jo_or j')) /\ More (D.s_wire (jo_or j)) (D.s_wire (jo_or j'))).
  { destruct Or as [->|H]; [split; apply more_refl|]. split; [exact (body_resp _ _ _ H)|exact (NgxFacts.on_wire _ _ (NB.body_onward _ _ _ H))]. }
  destruct Ms as (Mr & Mw). apply (settled_onward _ _ _ _ _ Mr Mw); (destruct P as [->|P]; [|apply (body_conns _ _ P)]); [apply XF.con_refl|eauto].
Qed.
Theorem body_conserved j n : Dom j -> n < length (D.s_resp (jo_or j)) -> exists u cs, X.p_cs (jo_px j) = u :: cs /\ n < length (X.u_att u) /\
  XL.one_of (XL.Answered u n) (XL.Running (jo_px j) 0 u n) (XL.Dropped u n) /\ (XL.Answered u n -> upto (D.s_resp (jo_or j)) (S n) <= X.u_used u).
Proof. intros Do. exact (linked_conserved _ _ _ _ (lnk j Do)). Qed.
(** ** Messages of which a part was read *)
Theorem body_part_response j u cs x : Dom j -> X.p_cs (jo_px j) = u :: cs -> X.p_tx (jo_px j) = Some x ->
  let n := length (X.u_rd u) in let E := D.s_resp (jo_or j) in match X.t_ph x with
  | X.THead 0 _ => length (X.u_att u) = S n /\ X.u_used u = upto E n /\ forall e, nth_error E n = Some e -> InResponse u (jo_or j) n e /\ exists y, octz (texts (skipn n E)) = X.there u ++ y
  | X.TBody 0 f _ _ => exists m r e k, n = S m /\ length (X.u_att u) = S m /\ nth_error (X.u_rd u) m = Some r /\ X.r_for r = m /\ X.r_beg r = upto E m /\ X.r_end r = None /\
      InResponse u (jo_or j) m e /\ Gave hostv (jo_px j) m e /\ f = X.FLen k /\ (0 < k)%Z /\ (Z.of_nat (X.u_used u) + k = Z.of_nat (upto E (S m)))%Z
  | _ => True end.
Proof. intros Do. exact (linked_part _ _ _ _ _ _ (lnk j Do) (pi_reader _ _ _ _ (inv j Do))). Qed.
(** The origin has not ended its request short: then it is one that never
    refuses. *)
Lemma open_origin j : Dom j -> ~ NE.Broken (jo_or j) -> O.origin_run cd2 (jo_or j).
Proof. intros Do N. destruct (pi_stand _ _ _ _ (inv j Do)) as [R _|(_ & C) _]; [exact R|destruct (N C)]. Qed.
Theorem body_part_now j : Dom j -> ~ NE.Broken (jo_or j) -> (forall b e, half (jo_or j) = Some (b, e) -> Within hostv (jo_px j) (jo_or j) b e) /\
  (forall o, D.s_cur (jo_or j) = Some o -> D.o_left o = true -> D.o_hand o = true -> half (jo_or j) <> None).
Proof. intros Do N. pose proof (open_origin j Do N) as R. exact (sent_part _ _ _ _ Ct2 (body_sends _ _ _ _ _ Ct1 Nh j Do) R (proj2 (goes_iff _ _ R) N)). Qed.
Lemma handed_origin j o : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_hand o = true -> O.origin_run cd2 (jo_or j).
Proof. intros Do E H. destruct (pi_stand _ _ _ _ (inv j Do)) as [R _|((o1 & E1 & H1 & _) & _) _]; [exact R|congruence]. Qed.
Theorem body_part_handed j o : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_left o = true -> D.o_hand o = true ->
  exists a q b e, nth_error (asked (jo_px j)) (length (D.s_lives (jo_or j))) = Some a /\ MadeOf hostv (jo_px j) a q /\ half (jo_or j) = Some (b, e) /\ InRequest (jo_px j) (jo_or j) a b e.
Proof. intros Do Eo Lo Ho. exact (sent_handed _ _ _ _ _ Ct2 (body_sends _ _ _ _ _ Ct1 Nh j Do) (handed_origin j o Do Eo Ho) Eo Lo Ho). Qed.
Theorem body_decided_end j o b e : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_left o = true -> D.o_hand o = true -> half (jo_or j) = Some (b, e) ->
  exists a, nth_error (asked (jo_px j)) (length (D.s_lives (jo_or j))) = Some a /\ b = X.a_beg a /\ (0 <= D.to_come (D.o_c o))%Z /\ (Z.of_nat e + D.to_come (D.o_c o))%Z = Z.of_nat (X.a_beg a + length (X.a_text a)).
Proof. intros Do Eo Lo Ho. exact (sent_end _ _ _ _ _ _ _ Ct2 (body_sends _ _ _ _ _ Ct1 Nh j Do) (handed_origin j o Do Eo Ho) Eo Lo Ho). Qed.
(** The request at hand has ended short: the origin took nothing for it since
    a state in which it had not. *)
Lemma stopped_step j j' : Dom j -> Step j j' -> NE.Broken (jo_or j') -> jo_or j' = jo_or j \/ Since (jo_or j) (jo_or j').
Proof.
  intros Do S E. destruct (step_body _ _ _ _ _ _ S) as (_ & [Q|Q]); [auto|right]. pose proof E as (o' & E' & L' & _). destruct Q as [[[S1|h b m r A _ _ _]|L|a b (o & Eo & _ & Lo & _) _ _ _ _ Es] _|C].
  - destruct (NE.broken_side _ _ _ S1 E) as (G & L & o & o2 & E1 & E2 & Lo & Bg & _). split; [exact G|exact L|]. exists o, o2. assert (o2 = o') as -> by congruence. auto.
  - destruct A. subst a. cbn in E'. injection E' as <-. cbn in L'. split; [reflexivity|reflexivity|]. do 2 eexists. do 2 (split; [reflexivity|]). auto.
  - destruct L; (split; [reflexivity|reflexivity|]); do 2 eexists; (split; [reflexivity|]; split; [reflexivity|]); auto.
  - rewrite Es. split; [reflexivity|reflexivity|]. exists o, o. auto.
  - destruct (pi_stand _ _ _ _ (inv j Do)) as [R _|(Cl1 & _) _]; [destruct (sent_no_chunk _ _ _ _ _ Ct2 (body_sends _ _ _ _ _ Ct1 Nh j Do) R C)|destruct (closing_no_chunk _ _ _ C Cl1)].
Qed.
Lemma since_trans a b c : Since a b -> Since b c -> Since a c.
Proof. intros [G1 V1 (o1 & o & A1 & A2 & A3 & A4 & A5)] [G2 V2 (o2 & o3 & B1 & B2 & B3 & B4 & B5)]. split; [congruence|congruence|]. exists o1, o3. assert (o2 = o) as -> by congruence. repeat split; congruence. Qed.
Lemma body_stopped_from j : Dom j -> NE.Broken (jo_or j) -> exists j1, Dom j1 /\ later j1 j /\ ~ NE.Broken (jo_or j1) /\ Since (jo_or j1) (jo_or j).
Proof.
  intros Do. pose proof Do as (J & _). revert Do. induction J as [p o Ip Io Co|j j' J IH S]; [cbn; cbn in Io; intros _ (o1 & E & _); rewrite Io in E; discriminate E|]. intros Do' En.
  pose proof (body_domain_front _ _ _ _ _ _ _ J S Do') as Do. destruct (stopped_step _ _ Do S En) as [Q|Sn].
  - rewrite Q in *. destruct (IH Do En) as (j1 & J1 & L1 & N1 & Si). exists j1. split; [exact J1|]. split; [exact (BLS _ _ _ _ _ _ _ L1 S)|auto].
  - destruct (ended_dec (jo_or j)) as [E|E]; [|exists j; split; [exact Do|]; split; [exact (BLS _ _ _ _ _ _ _ (BL0 _ _ _ _ _) S)|auto]].
    destruct (IH Do E) as (j1 & J1 & L1 & N1 & Si). exists j1. split; [exact J1|]. split; [exact (BLS _ _ _ _ _ _ _ L1 S)|]. split; [exact N1|exact (since_trans _ _ _ Si Sn)].
Qed.
Lemma body_asked_later j1 j : later j1 j -> More (asked (jo_px j1)) (asked (jo_px j)) /\ More (X.up_gives (jo_px j1)) (X.up_gives (jo_px j)).
Proof.
  induction 1 as [|j2 j3 _ (I1 & I2) S]; [split; apply more_refl|]. destruct (step_body _ _ _ _ _ _ S) as ([->|P] & _); [auto|]. destruct (asked_body cd1 hostv _ _ P) as (_ & M). split; [exact (NR.more_trans _ _ _ I1 M)|]. refine (NR.more_trans _ _ _ I2 _). exact (pbody_wire _ _ _ _ P).
Qed.
Theorem body_part_ended j : Dom j -> NE.Broken (jo_or j) -> exists j1, Dom j1 /\ later j1 j /\ ~ NE.Broken (jo_or j1) /\ Since (jo_or j1) (jo_or j) /\
  forall b e, half (jo_or j1) = Some (b, e) -> Within hostv (jo_px j1) (jo_or j1) b e /\ Within hostv (jo_px j) (jo_or j) b e.
Proof.
  intros Do En. destruct (body_stopped_from _ Do En) as (j1 & D1 & L & N1 & Si). exists j1. do 4 (split; [assumption|]).
  intros b e H. pose proof (proj1 (body_part_now _ D1 N1) b e H) as W1. split; [exact W1|]. destruct W1 as (a & q & Ea & _ & [I1 I2 (I3 & I4) I5]). destruct (body_asked_later _ _ L) as (Ma & (z & Mu)).
  destruct Si as [G V _]. pose proof (more_nth _ _ _ _ Ma Ea) as Ea'. destruct (sent_made _ _ _ _ _ (body_sends _ _ _ _ _ Ct1 Nh j Do) Ea') as (q' & Mq). exists a, q'. rewrite V. split; [exact Ea'|]. split; [exact Mq|].
  split; rewrite ?G; auto. split; [exact I3|]. rewrite Mu, length_app. lia.
Qed.
Theorem body_part_every j : Dom j -> exists j1, Dom j1 /\ later j1 j /\ ~ NE.Broken (jo_or j1) /\ D.s_got (jo_or j) = D.s_got (jo_or j1) /\ D.s_lives (jo_or j) = D.s_lives (jo_or j1) /\
  (forall b e, half (jo_or j1) = Some (b, e) -> Within hostv (jo_px j) (jo_or j) b e) /\ (~ NE.Broken (jo_or j) -> j1 = j).
Proof.
  intros Do. destruct (ended_dec (jo_or j)) as [E|E].
  - destruct (body_part_ended _ Do E) as (j1 & D1 & L & N & [G V _] & H). exists j1. do 5 (split; [assumption|]). split; [intros b e Q; exact (proj2 (H b e Q))|contradiction].
  - exists j. split; [exact Do|]. split; [constructor|]. do 3 (split; [auto|]). split; [exact (proj1 (body_part_now _ Do E))|reflexivity].
Qed.
(** ** DELTA75: where the responses to the client come from *)
Local Abbreviation Pass j := (Passed hostv (jo_px j) (D.s_resp (jo_or j))).
Theorem body_passed_on j i k m : Dom j -> In (i, Some (k, m)) (X.p_src (jo_px j)) -> k = 0 /\ exists l a q g r x e r', Chain cd2 hostv (jo_px j) (jo_or j) i m l a q g r x e r'.
Proof. intros Do. exact (linked_chain _ _ _ _ _ _ _ (lnk j Do) (body_good _ _ _ _ _ _ (proj1 Do)) (pi_pass _ _ _ _ (inv j Do)) (proj2 (body_request_agree j Do))). Qed.
Theorem body_passed_same j j' i k m q r r' : Dom j -> Step j j' -> In (i, Some (k, m)) (X.p_src (jo_px j)) -> Pass j i m q r r' -> In (i, Some (k, m)) (X.p_src (jo_px j')) /\ Pass j' i m q r r'.
Proof.
  intros Do S I P. pose proof (inv j Do) as Iv. pose proof (body_good _ _ _ _ _ _ (proj1 Do)) as Gd. pose proof (lnk j Do) as [G Rd Fd _ _ _ _ _]. destruct S as [c p r0 o x H|c p r0 o p' H H1 H2|c p r0 o x H|c p r0 o o' H H1]; cbn [jo_px jo_or] in *; auto.
  - split; [exact (body_src _ _ _ _ _ H I)|]. exact (proj1 (pass_body cd1 hostv _ _ _ Gd H Fd G Rd (pi_pass _ _ _ _ Iv)) _ _ _ _ _ _ I P).
  - split; [exact I|]. destruct (body_resp _ _ _ H) as (x & ->). apply asked_more. exact P.
Qed.
Theorem body_passed_apart j i i' m m' e e' : Dom j -> In (i, Some (0, m)) (X.p_src (jo_px j)) -> In (i', Some (0, m')) (X.p_src (jo_px j)) -> nth_error (D.s_resp (X.p_n (jo_px j))) i = Some e -> nth_error (D.s_resp (X.p_n (jo_px j))) i' = Some e' ->
  (m = m' <-> D.e_no e = D.e_no e') /\ (m = m' <-> i = i').
Proof. intros Do. exact (apart_one _ _ _ _ _ _ _ _ (body_good _ _ _ _ _ _ (proj1 Do))). Qed.
Theorem body_own_made j i : Dom j -> In (i, None) (X.p_src (jo_px j)) -> exists e r, nth_error (D.s_resp (X.p_n (jo_px j))) i = Some e /\ D.e_final e = true /\ D.e_upto e = D.Whole /\
  O.resp_ok r /\ 400 <= O.r_code r /\ (D.e_text e = O.r_body r \/ exists m, D.e_text e = O.resp_text m r) /\ forall k m0, ~ In (i, Some (k, m0)) (X.p_src (jo_px j)).
Proof. intros Do. exact (own_all _ _ _ _ (body_px _ _ _ _ _ _ (proj1 Do))). Qed.
End PAIR.
