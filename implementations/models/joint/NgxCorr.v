(** * DELTA09: the nginx origin and the nginx of IV

    IV has its nginx as [NgxFate.xstep]: one request loop with the response,
    the output, the body and the fields of the finalization, made to stand
    behind HAProxy.  [NR] relates its states to those of [NgxOrigin]: the
    same fields, without the address of the object.

    - [ngx_there]: what the nginx of IV does, the independent origin does.
      This needs no condition on responses;
    - [ngx_back]: what the independent origin does, the nginx of IV does,
      if each response that is given is one of IV's ([Plain]): each field
      that is not of the filter itself is one that HAProxy passes, and the
      length of the body is within HAProxy's 64 bits.  Both are conditions
      of the peer, and not of nginx.  And it is no 204 and no 304: IV's
      nginx does not give them.  This is the whole difference.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser RSer.
From NginxFV Require SpecBodyEnd SpecJoin SpecRequestInit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate.
From FvHttp Require HapHeaders.
From IVLife Require RespText.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxLateRun NgxEarly NgxFate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module D := DMNginx.NgxSide.
Module O := DMNginx.NgxOrigin.

(** ** The same state in other words *)
Definition mo (o : obj) : D.obj := D.Obj (o_req o) (o_hand o) (o_left o) (o_sent o) (o_rest o) false (o_keep o) (o_beg o) (o_at o) (o_tb o).
Definition ml (l : life) : D.life := D.Life (l_beg l) (l_at l) (l_end l) (l_tb l) (l_te l).
Definition me (e : tev) : D.out_ev := D.OutEv (t_no e) (t_fin e) (t_txt e) D.Whole.
Definition mh (h : how) : D.how := match h with Processed => D.Processed | Discarded => D.Discarded end.
Definition mc (c : called) : D.called := match c with NotCalled => D.NotCalled | Inside h => D.Inside (mh h) | Back h => D.Back (mh h) end.
Definition mk (k : ctl) : D.ctl := D.Ctl (k_cnt k) (mc (k_call k)) (k_disc k) (k_read k) (k_gone k) (k_resp k) (k_open k) (k_end k) (k_ling k).
Definition mf (f : fev) : D.oct_ev := match f with FTook n h a b => D.Took n (mh h) a b | FCame a b => D.Came a b | FLost a b => D.Lost a b | FKept n => D.Kept n | FShut => D.Closed end.
(** [r->expect_tested] is of a request, and nothing counts behind a close. *)
Record NR (x : xst) (s : D.st) : Prop := mkNR {
  nr_cur : D.s_cur s = option_map mo (j_cur (x_j x)); nr_next : D.s_next s = j_next (x_j x);
  nr_out : D.s_out s = j_out (x_j x); nr_shut : D.s_shut s = j_over (x_j x);
  nr_got : D.s_got s = j_got (x_j x); nr_wire : D.s_wire s = i_wire (x_i x);
  nr_test : j_over (x_j x) = false -> j_cur (x_j x) <> None -> D.s_test s = i_test (x_i x);
  nr_ctl : j_over (x_j x) = false -> D.s_ctl s = mk (x_k x);
  nr_lives : D.s_lives s = map ml (j_lives (x_j x)); nr_resp : D.s_resp s = map me (x_e x); nr_octs : D.s_octs s = map mf (x_f x) }.
Lemma nr0 : NR x0 D.s0. Proof. split; reflexivity. Qed.

Lemma mk_c0 k : mk k = D.c0 -> k = c0.
Proof. destruct k as [a b c d e f g h i]. unfold mk, D.c0. cbn. intros [= -> E -> -> -> -> -> -> ->]. destruct b; [reflexivity|discriminate..]. Qed.
Lemma mk_final k a b : mk (final k a b) = D.final (mk k) a b.
Proof. unfold final, D.final. cbn. destruct (k_cnt k =? 1); reflexivity. Qed.
Lemma mk_ended k : mk (ended k) = D.ended (mk k). Proof. unfold ended, D.ended, mk. cbn. destruct (k_call k); reflexivity. Qed.
Lemma mk_gone k : mk (gone k) = D.gone (mk k). Proof. unfold gone, D.gone, mk. cbn. destruct (k_call k); reflexivity. Qed.
Lemma mk_way k : D.way (mk k) = mh (kind k). Proof. unfold D.way, kind, mk. cbn. destruct (k_call k); reflexivity. Qed.
Lemma mk_work k : at_work k <-> D.at_work (mk k).
Proof.
  unfold at_work, D.at_work, mk. cbn. split; intros (A & B); (split; [exact A|]); destruct B as [(h & E)|B]; auto; left.
  - rewrite E. exists (mh h). reflexivity.
  - destruct (k_call k) as [|h0|h0]; try discriminate E. exists h0. reflexivity.
Qed.
Lemma mc_in k h : mc (k_call k) = D.Inside h -> exists h0, k_call k = Inside h0 /\ h = mh h0.
Proof. destruct (k_call k) as [|h0|h0]; try discriminate. intros [= <-]. eauto. Qed.
Lemma mf_came a b : map mf (came a b) = D.came a b. Proof. unfold came, D.came. destruct (a <? b)%Z; reflexivity. Qed.
Lemma mf_took n h a b : map mf (took n h a b) = D.took n (mh h) a b. Proof. unfold took, D.took. destruct (a <? b)%Z; reflexivity. Qed.
Lemma mf_lost F : D.lost (map mf F) = lost F.
Proof. induction F as [|f F IH]; [reflexivity|]. destruct f; try exact IH. exact (f_equal (fun z => (b - a + z)%Z) IH). Qed.
Lemma no_took s F k n : F ++ came (Z.of_nat (length (got (c_ph s)))) (Z.of_nat (length (got (c_ph s)))) ++ took n (kind k) (stands s) (stands s) = F.
Proof. unfold came, took. rewrite !Z.ltb_irrefl. apply app_nil_r. Qed.
(** IV's nginx gives no 204 and no 304: there the length is always written. *)
Lemma same_text_of m r : O.no_body (nr_code r) = false -> ngx_text m r = O.resp_text m (O.Resp (nr_code r) (nr_why r) (nr_pre r) (nr_mid r) (nr_keep r) (nr_post r) (nr_body r)).
Proof. intros N. unfold O.resp_text, O.resp_fields, O.len_field, O.resp_body. cbn [O.r_code O.r_why O.r_pre O.r_mid O.r_keep O.r_post O.r_body]. rewrite N, orb_false_r. reflexivity. Qed.
Lemma some_body c : c <> 204 /\ c <> 304 -> O.no_body c = false.
Proof. intros (A & B). unfold O.no_body. apply Nat.eqb_neq in A, B. rewrite A, B. reflexivity. Qed.
Lemma same_text m r : nresp_ok r -> ngx_text m r = O.resp_text m (O.Resp (nr_code r) (nr_why r) (nr_pre r) (nr_mid r) (nr_keep r) (nr_post r) (nr_body r)).
Proof. intros [_ N _ _ _ _ _]. exact (same_text_of m r (some_body _ N)). Qed.
Lemma plain_other f : RespText.plain_field f = true -> O.other_field f = true.
Proof. unfold RespText.plain_field, O.other_field, HapFull.keep_hap. rewrite !andb_true_iff. tauto. Qed.
Lemma plains_other fs : forallb RespText.plain_field fs = true -> forallb O.other_field fs = true.
Proof. rewrite !forallb_forall. intros H f I. apply plain_other, H, I. Qed.
Lemma ok_other r : nresp_ok r -> O.resp_ok (O.Resp (nr_code r) (nr_why r) (nr_pre r) (nr_mid r) (nr_keep r) (nr_post r) (nr_body r)).
Proof. intros [A B C P M Q _]. split; cbn; auto using plains_other. rewrite (some_body _ B). discriminate. Qed.
Lemma held_whole s d : Held s d -> D.whole s.
Proof.
  intros (w & r & o & z & A & _). unfold Agrees in A. destruct (c_ph s) as [| | | | | | |e] eqn:E; try contradiction. destruct e; try contradiction; try discriminate A; destruct A as (l & _ & A); try discriminate A. unfold D.whole. rewrite E. eauto.
Qed.
Lemma later_is CR x d : LateHand CR x d <-> D.Later CR x d.
Proof.
  split; intros (cr & r & C & R & Z0 & Rd & A & B & H).
  - exists cr, (D.Rst (r_hin r) (r_went r) (r_buf r) (r_rest r) (r_out r) (r_rd r)). cbn. split; [exact C|]. split; [|auto 6]. clear -R. induction R as [|r r' _ IH S]; [constructor|]. eapply D.RRS; [exact IH|]. destruct S; cbn; constructor; assumption.
  - exists cr, (Rst (D.r_hin r) (D.r_went r) (D.r_buf r) (D.r_rest r) (D.r_out r) (D.r_rd r)). cbn. split; [exact C|]. split; [|auto 6]. clear -R. induction R as [|r r' _ IH S]; [constructor|]. eapply RRS; [exact IH|]. destruct S; cbn; constructor; try assumption. discriminate.
Qed.
Lemma cover_same x s : NR x s -> D.read_to s = read_to x.
Proof. intros R. unfold D.read_to, read_to. rewrite (nr_got _ _ R), (nr_octs _ _ R), mf_lost. reflexivity. Qed.

Section CORR.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Definition cd : D.code := D.Code C V Call Disp PCall KR IR BR CR Expects K0.
Local Abbreviation One := (i1 C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Xstep := (xstep C V Call Disp PCall KR IR BR CR K0 Expects true).

Lemma begins_is nx s d : Begins IR K0 nx s d <-> D.Starts cd nx s d.
Proof.
  split; intros B; destruct B.
  - eapply D.StFirst; [eassumption|]. destruct H0. split; assumption.
  - apply D.StNext. destruct H. split; assumption.
  - eapply BFirst; [eassumption|]. destruct H0. split; assumption.
  - apply BLater. destruct H. split; assumption.
Qed.

(** The origin, with no other responses than those of IV. *)
Inductive iv_step (s s' : D.st) : Prop :=
| IvSide : D.side cd s s' -> iv_step s s'
| IvAnswer h b m r : D.answer h b false s s' -> nresp_ok r -> h ++ b = ngx_text m r ->
    O.holds s (fun o => D.Meth (D.o_c o) m /\ nr_keep r = D.o_keep o /\ (D.o_left o = false -> D.whole (D.o_c o))) -> iv_step s s'.
(** IV's nginx may say a length up to 2^64 - 1, the bound of HAProxy, which no
    nginx does: a final response that it gave has a body of 2^63 octets or
    more (for HEAD: would have). *)
Definition Long (s : D.st) : Prop := exists x m r, In x (D.s_resp s) /\ D.e_final x = true /\ nresp_ok r /\ D.e_text x = ngx_text m r /\ (2 ^ 63 <= Z.of_nat (length (nr_body r)))%Z.
Lemma long_on s s' : iv_step s s' -> Long s -> Long s'.
Proof.
  intros S (x & m & r & I & H). exists x, m, r. split; [|exact H]. destruct S as [Sd|h b m0 r0 Sd _ _ _]; destruct Sd; cbn [D.s_resp] in *; first [exact I|apply in_or_app; left; exact I].
Qed.
Theorem iv_is_origin s s' : iv_step s s' -> O.origin_step cd s s' \/ Long s'.
Proof.
  intros [S|h b m r A Ok E H]; [left; apply O.OSide; exact S|]. destruct (Z.lt_ge_cases (Z.of_nat (length (nr_body r))) (2 ^ 63)) as [L|L].
  - left. eapply O.OAnswer; [exact A|apply ok_other; exact Ok|rewrite <- same_text by exact Ok; exact E|exact H|exact L].
  - right. unfold Long. destruct A. eexists _, m, r. cbn [D.s_resp]. split; [apply in_or_app; right; left; reflexivity|]. cbn [D.e_final D.e_text]. auto.
Qed.
(** What a response of the origin must be, besides, to be one of IV. *)
Definition Plain (r : O.resp) : Prop := O.no_body (O.r_code r) = false /\ forallb RespText.plain_field (O.r_pre r ++ O.r_mid r ++ O.r_post r) = true /\ (N.of_nat (length (O.r_body r)) <= FvHttp.HapHeaders.ullong_max)%N.
Theorem origin_is_iv s s' : O.origin_step cd s s' -> D.side cd s s' \/ exists r, O.resp_ok r /\ (exists m h b, D.answer h b false s s' /\ h ++ b = O.resp_text m r) /\ (Plain r -> iv_step s s').
Proof.
  intros [S|h b m r A Ok E H]; [left; exact S|right]. exists r. split; [exact Ok|]. split; [eauto 6|]. intros (Nb & P & L). rewrite !forallb_app, !andb_true_iff in P. destruct P as (P1 & P2 & P3). destruct r as [c w p1 p2 k p3 y].
  apply (IvAnswer _ _ h b m (NResp c w p1 p2 k p3 y)); [exact A| |rewrite same_text_of by exact Nb; exact E|exact H]. destruct Ok as [O1 _ O3 _ _ _]. split; try assumption. cbn [nr_code O.r_code] in *. unfold O.no_body in Nb. apply orb_false_iff in Nb as (N1 & N2). apply Nat.eqb_neq in N1, N2. auto.
Qed.

(** Unfold both states. *)
Ltac open R := destruct R as [R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11]; unfold x_j in *; cbn [x_i x_e x_k x_f i_j i_test i_wire j_cur j_next j_out j_over j_got j_wire j_lives option_map D.s_cur D.s_next D.s_out D.s_shut D.s_got D.s_wire D.s_test D.s_ctl D.s_lives D.s_resp D.s_octs] in *.
Ltac side := right; apply IvSide.
Lemma wire_of (a b x : bytes) : a = a ++ x -> b ++ x = b.
Proof. intros E. rewrite <- (app_nil_r a) in E at 1. apply app_inv_head in E as <-. apply app_nil_r. Qed.

(** A step that leaves the request and its body where they are. *)
Lemma stays i E i' E' k F o o' s : One i E i' E' -> NR (X i E k F) s -> j_cur (i_j i) = Some o -> j_cur (i_j i') = Some o' -> o_req o' = o_req o -> o_hand o' = o_hand o -> o_left o' = o_left o -> j_got (i_j i') = j_got (i_j i) -> j_over (i_j i') = false ->
  exists s', Maybe iv_step s s' /\ NR (X i' E' k F) s'.
Proof.
  intros S R Eo Eo' Q H L G Ov. destruct s as [cur nx out sh g w t c ls E0 F0]. destruct S as [j j' tt w0 x E1 S Ew|j w0 o1 E1 Eo1 Ov1 Oh Os Ex].
  2:{ destruct j as [jc jn jo jv jg jw jl]. open R. cbn in *. subst. injection Eo as ->. injection Eo' as ->. specialize (R7 eq_refl ltac:(discriminate)). subst t.
    eexists. split; [side; eapply D.NHundred; assumption|]. split; cbn; try reflexivity; auto. rewrite map_app. unfold now, D.now. cbn. rewrite length_map. reflexivity. }
  assert (OV : j_over j = false /\ (j_over j' = true -> False)) by (split; [destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; try reflexivity; cbn in Ov; discriminate|cbn in Ov; congruence]).
  assert (Ew0 : j_wire j' = j_wire j -> w0 ++ x = w0) by (intros X; rewrite Ew in X; apply (wire_of (j_wire j)); symmetry; exact X).
  destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; try discriminate Eo; try discriminate Eo'; try discriminate Ov; open R; cbn [o_req o_hand o_left] in *; try injection Eo as <-; try injection Eo' as <-; cbn [o_req o_hand o_left o_sent o_rest o_keep o_adr o_beg o_at o_tb mo] in *; subst; try discriminate;
    try (specialize (R7 eq_refl ltac:(discriminate)); specialize (R8 eq_refl); subst t c); try (specialize (Ew0 eq_refl)).
  - (* no step *) assert (d = []) as -> by (apply (f_equal (@length _)) in G; rewrite length_app in G; destruct d; [reflexivity|cbn in G; lia]). eexists. split; [left; reflexivity|].
    split; cbn; rewrite ?app_nil_r, ?Ew0; auto. rewrite app_nil_r in G. rewrite andb_negb_l. cbn. rewrite app_nil_r. reflexivity.
  - eexists. split; [side; eapply D.NNoKeep|]. split; cbn; rewrite ?Ew0; auto. rewrite andb_negb_l. cbn. rewrite app_nil_r. reflexivity.
  - (* a response *) eexists. split.
    { right. eapply IvAnswer; [eapply D.NAnswer; eassumption|eassumption|eassumption|]. eexists. split; [reflexivity|]. cbn. split; [apply held_meth; eassumption|]. split; [reflexivity|]. intros _. eapply held_whole. eassumption. }
    split; cbn; rewrite ?Ew0; auto. rewrite map_app. unfold now, D.now. cbn. rewrite length_map, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - eexists. split; [side; eapply D.NPass; eassumption|]. split; cbn; rewrite ?Ew0; auto. rewrite andb_negb_l. cbn. rewrite app_nil_r. reflexivity.
  - apply app_inv_head in Ew as <-. 
    eexists. split; [side; eapply D.NSend; eassumption|]. split; cbn; auto. rewrite andb_negb_l. cbn. rewrite app_nil_r. reflexivity.
  - eexists. split.
    { right. eapply IvAnswer; [eapply D.NAnswer; eassumption|eassumption|eassumption|]. eexists. split; [reflexivity|]. cbn. split; [assumption|]. split; [reflexivity|]. discriminate. }
    split; cbn; rewrite ?Ew0; auto. rewrite map_app. unfold now, D.now. cbn. rewrite length_map, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
Lemma goes i E i' E' : One i E i' E' -> j_over (i_j i) = false.
Proof. intros S. destruct S as [j j' tt w0 x E1 S Ew|j w0 o1 E1 Eo1 Ov1 Oh Os Ex]; [|exact Ov1]. destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; reflexivity. Qed.
Lemma handed_some i : handed i = true -> exists o, j_cur i = Some o /\ o_hand o = true.
Proof. unfold handed. destruct (j_cur i) as [o|]; [eauto|discriminate]. Qed.

Lemma shut_any i E k k' F s : j_over (i_j i) = true -> NR (X i E k F) s -> NR (X i E k' F) s.
Proof. intros O R. destruct R as [R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11]. split; auto. unfold x_j. cbn. congruence. Qed.
Ltac quiet i s R := destruct i as [[jc jn jo jv jg jw jl] t0 w0]; destruct s as [cur nx' out' sh g' w' t c ls' E0 F0]; cbn [i_j i_test i_wire j_cur j_next j_out j_over j_got j_wire j_lives] in *.
Ltac ctls := repeat match goal with X : false = false -> _ |- _ => specialize (X eq_refl) | X : Some _ <> None -> _ |- _ => specialize (X ltac:(discriminate)) end; subst.
Lemma mk_step_head i E i' E' F s : One i E i' E' -> j_cur (i_j i') <> None -> handed (i_j i') = false -> j_over (i_j i') = false -> NR (X i E c0 F) s -> exists s', Maybe iv_step s s' /\ NR (X i' E' c0 F) s'.
Proof.
  intros S Nc Nh Ov R. destruct (j_cur (i_j i)) as [o|] eqn:Eo.
  - destruct s as [cur nx out sh g w t c ls E0 F0]. destruct S as [j j' tt w0 x E1 S Ew|j w0 o1 E1 Eo1 Ov1 Ohh Os Ex]; [|cbn in *; unfold handed in Nh; rewrite Eo1 in Nh; congruence].
    destruct (j_cur j') as [o'|] eqn:Eo'; [|cbn in Nc; congruence]. pose proof (I1Base _ _ _ _ _ _ _ _ _ _ Expects _ _ tt w0 x E1 S Ew) as S1.
    destruct (list_eq_dec Z.eq_dec (j_got j') (j_got j)) as [G|G].
    2:{ destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; try (exfalso; apply G; reflexivity); try discriminate Eo.
      assert (x = []) as -> by (cbn in Ew; apply (f_equal (@length _)) in Ew; rewrite length_app in Ew; destruct x; [reflexivity|cbn in Ew; lia]). cbn in Eo, Eo'. repeat match goal with X : Some _ = Some _ |- _ => injection X as X; subst end. cbn in Nh. destruct o as [ad rq hd lf sn rs kp bg at0 tb]. cbn in *. open R. subst. ctls.
      eexists. split; [side; eapply D.NRead; try eassumption; reflexivity|]. split; cbn; rewrite ?app_nil_r; auto. rewrite andb_negb_l. cbn. rewrite app_nil_r. reflexivity. }
    destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn in Eo, Eo', Nh, Ov, G; try discriminate Eo; try discriminate Eo'; try discriminate Nh; try discriminate Ov; try subst cur0; repeat match goal with X : Some _ = Some _ |- _ => injection X as X; subst end;
      try (eapply stays; [exact S1|exact R|reflexivity|first [reflexivity|eassumption]|reflexivity..]).
    (* the caller, without new octets *)
    assert (x = []) as -> by (cbn in Ew; apply (f_equal (@length _)) in Ew; rewrite length_app in Ew; destruct x; [reflexivity|cbn in Ew; lia]). destruct o as [ad rq hd lf sn rs kp bg at0 tb]. cbn in *. open R. subst. ctls.
    eexists. split; [side; eapply D.NRead; try eassumption; reflexivity|]. split; cbn; rewrite ?app_nil_r; auto. rewrite andb_negb_l. cbn. rewrite app_nil_r. reflexivity.
  - destruct s as [cur nx out sh g w t c ls E0 F0]. destruct S as [j j' tt w0 x E1 S Ew|j w0 o1 E1 Eo1 Ov1 Ohh Os Ex]; [|cbn in *; congruence].
    destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn in Eo, Nc, Ov; try discriminate Eo; try discriminate Ov; try congruence.
    assert (x = []) as -> by (cbn in Ew; apply (f_equal (@length _)) in Ew; rewrite length_app in Ew; destruct x; [reflexivity|cbn in Ew; lia]). open R. subst. ctls.
    eexists. split; [side; eapply D.NNew; [apply begins_is; eassumption|reflexivity]|]. split; cbn; rewrite ?app_nil_r; auto.
Qed.

(** ** IV's nginx in the origin *)
Theorem ngx_there x x' s : FInv x -> Xstep x x' -> NR x s -> exists s', Maybe iv_step s s' /\ NR x' s'.
Proof.
  intros Fi S R. destruct S as [i E i' E' f S Nc Nh Ov|i E i' E' f S Nh Hd Ov By|i E k f h Hd Ov Kc Kr|i E i' E' k f S Hd St|i E i' E' k f a a' S Mv B1 B2 Wk|i E i' E' k f o o' S Eo Eo' L L' Wk|i E k f o Eo Tc Kc|i E k f o Eo Tc Kc|i E k f Hd Wk
    |i E k f o Eo Ov Os Or Out Kr Ni Nn|i E k f Hd Ko Kd|i E i' E' k f o S Eo En Ke Kg Krd Kp Kl|a s0 bg s1 tb nx g w ls t wi E k f x Ke Kg Krd Hn Kl|i E k f Ke|i E k f a b Kl Lt Ea Kg Ov|i E i' E' k f S Ov].
  - (* before the handler *) eapply mk_step_head; eassumption.
  - (* its call *) destruct (handed_some _ Hd) as (o' & Eo' & Oh'). destruct s as [cur nx out sh g w t c ls E0 F0]. destruct S as [j j' tt w0 x E1 S Ew|j w0 o1 E1 Eo1 Ov1 Oh Os Ex]; [|cbn in *; unfold handed in Nh; rewrite Eo1 in Nh; congruence].
    destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn in Eo', Nh, Ov, By; try discriminate Eo'; try (injection Eo' as <-); cbn in Oh'; try congruence.
    all: try (subst; cbn in Nh; congruence).
    assert (x = []) as -> by (cbn in Ew; apply (f_equal (@length _)) in Ew; rewrite length_app in Ew; destruct x; [reflexivity|cbn in Ew; lia]).
    open R. subst. specialize (R7 eq_refl ltac:(discriminate)). specialize (R8 eq_refl). subst t c. eexists. split; [side; eapply D.NHandler; [eassumption|exact (By _ eq_refl)|reflexivity]|]. split; cbn; rewrite ?app_nil_r; auto. rewrite andb_negb_l. cbn. rewrite app_nil_r. reflexivity.
  - quiet i s R. destruct (handed_some _ Hd) as (o & Eo & Oh). cbn in Eo, Ov. open R. subst. ctls. eexists. split; [side; eapply D.NCall with (h := mh h); [exact Oh|cbn; rewrite Kc; reflexivity|exact Kr]|]. split; cbn; auto.
  - destruct St as (o & o' & Eo & Eo' & Q & H & L & _ & _ & G & Ov). eapply stays; eassumption.
  - (* the body *) destruct Mv as (o & o' & Eo & Eo' & Qa & Qb & Oh & Oh' & Ol & Ol' & At & Lv & Ov).
    assert (Dq : a' = a /\ j_got (i_j i') = j_got (i_j i) \/ exists nx out g w ls tt wi d x, i_j i = J (Some o) nx out false g w ls /\ CStep C V Call Disp PCall KR a a' /\ (forall h k, c_ph a <> PClose h k) /\ got (c_ph a') = got (c_ph a) ++ d /\
      i = I (J (Some o) nx out false g w ls) tt wi /\ i' = I (J (Some (Obj (o_adr o) a' (o_hand o) (o_left o) (o_sent o) (o_rest o) (o_keep o) (o_beg o) (o_at o) (o_tb o))) nx out false (g ++ d) w ls) tt (wi ++ x) /\ x = [] /\ E' = E).
    { destruct S as [j j' tt w0 x E1 S Ew|j w0 o1 E1 Eo1 Ov1 Ohh Os Ex]; [|left; cbn in *; rewrite Eo in Eo'; injection Eo' as <-; split; congruence].
      destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn in Eo, Eo', Ov |- *; try discriminate Eo; try discriminate Eo'; try discriminate Ov; subst; repeat match goal with X : Some _ = Some _ |- _ => injection X as X; subst end; cbn in *; try discriminate; try (left; split; reflexivity).
      right. assert (x = []) as -> by (apply (f_equal (@length _)) in Ew; rewrite length_app in Ew; destruct x; [reflexivity|cbn in Ew; lia]).
      do 9 eexists. split; [reflexivity|]. split; [eassumption|]. split; [assumption|]. split; [eassumption|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. rewrite andb_negb_l. apply app_nil_r. }
    destruct Dq as [(-> & G)|(nx & out & g & w & ls & tt & wi & d & x & _ & St & Np & Gd & -> & -> & -> & ->)].
    + rewrite no_took. eapply stays; try eassumption; congruence.
    + destruct o as [ad rq hd lf sn rs kp bg at0 tb]. cbn in Eo, Oh, Ol, Qa. subst. destruct s as [cur nx' out' sh g' w' t c ls' E0 F0]. open R. subst. ctls. eexists. split; [side; eapply (D.NBody cd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ St Np Gd B1 B2); apply mk_work; exact Wk|].
      split; cbn; rewrite ?app_nil_r; auto. rewrite !map_app, mf_came, mf_took, mk_way, length_map. reflexivity.
  - (* its end *) destruct s as [cur nx out sh g w t c ls E0 F0]. destruct S as [j j' tt w0 x E1 S Ew|j w0 o1 E1 Eo1 Ov1 Ohh Os Ex]; [|cbn in *; congruence].
    destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn in Eo, Eo', Ew |- *; try discriminate Eo; try discriminate Eo'; subst; repeat match goal with X : Some _ = Some _ |- _ => injection X as X; subst end; cbn in L, L'; try congruence.
    assert (x = []) as -> by (apply (f_equal (@length _)) in Ew; rewrite length_app in Ew; destruct x; [reflexivity|cbn in Ew; lia]).
    open R. subst. ctls. eexists. split; [side; eapply D.NBodyEnd; [eassumption|apply mk_work; exact Wk]|]. rewrite <- mk_ended. split; cbn; rewrite ?app_nil_r; auto; [rewrite map_app; reflexivity|rewrite andb_negb_l; cbn; rewrite app_nil_r; reflexivity].
  - quiet i s R. cbn in Eo. destruct jv; [eexists; split; [left; reflexivity|eapply shut_any; [reflexivity|exact R]]|]. open R. subst. ctls. eexists. split; [side; eapply (D.NAgain cd _ _ _ _ _ _ _ _ _ _ D.Discarded); [exact Tc|cbn; rewrite Kc; reflexivity]|]. split; cbn; auto.
  - quiet i s R. cbn in Eo. destruct jv; [eexists; split; [left; reflexivity|eapply shut_any; [reflexivity|exact R]]|]. open R. subst. ctls. eexists. split; [side; eapply (D.NAgain cd _ _ _ _ _ _ _ _ _ _ D.Processed); [exact Tc|cbn; rewrite Kc; reflexivity]|]. split; cbn; auto.
  - quiet i s R. destruct (handed_some _ Hd) as (o & Eo & Oh). cbn in Eo. destruct jv; [eexists; split; [left; reflexivity|eapply shut_any; [reflexivity|exact R]]|]. open R. subst. ctls. eexists. split; [side; eapply D.NGone; [exact Oh|apply mk_work; exact Wk]|]. rewrite <- mk_gone. split; cbn; auto.
  - quiet i s R. destruct o as [ad rq hd lf sn rs kp bg at0 tb]. cbn in Eo, Ov, Os, Or, Out. open R. subst. ctls. eexists. split; [side; eapply D.NFinResp; [exact Kr| |]|].
    + intros h Eh. destruct (mc_in _ _ Eh) as (h0 & Eh0 & _). exact (Ni _ Eh0).
    + intros Eh. apply (Nn eq_refl). cbn in Eh. destruct (k_call k); [reflexivity|discriminate Eh..].
    + rewrite <- mk_final. split; cbn; auto.
  - quiet i s R. destruct (handed_some _ Hd) as (o & Eo & Oh). cbn in Eo. destruct jv; [eexists; split; [left; reflexivity|eapply shut_any; [reflexivity|exact R]]|]. open R. subst. ctls. eexists. split; [side; eapply D.NFinDrop; [exact Oh|exact Ko|exact Kd]|]. rewrite <- mk_final. split; cbn; auto.
  - (* keepalive *) destruct s as [cur nx out sh g w t c ls E0 F0]. destruct S as [j j' tt w0 x E1 S Ew|j w0 o1 E1 Eo1 Ov1 Ohh Os Ex]; [|cbn in *; congruence].
    destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn in Eo, En, Ew |- *; try discriminate Eo; try discriminate En; subst; repeat match goal with X : Some _ = Some _ |- _ => injection X as X; subst end; cbn in Kp; try congruence.
    all: assert (x = []) as -> by (apply (f_equal (@length _)) in Ew; rewrite length_app in Ew; destruct x; [reflexivity|cbn in Ew; lia]).
    all: open R; subst; ctls.
    + eexists. split; [side; eapply D.NKeep; eassumption|]. split; cbn; rewrite ?app_nil_r; auto. rewrite map_app, length_map. reflexivity.
    + eexists. split; [side; eapply D.NKeepLate; try eassumption; apply later_is; eassumption|]. split; cbn; rewrite ?app_nil_r; auto. rewrite map_app, length_map. reflexivity.
  - (* never *) exfalso. unfold FInv, x_j in Fi. cbn in Fi. destruct Fi as [A1 A2 A3 A4 A5 A6]. cbn [o_left] in *. rewrite Ke in A1. destruct A1 as (A1 & A1'). destruct (A4 A1) as (h & Eh). assert (Dc : k_disc k = false) by (destruct (k_disc k) eqn:Dk; [destruct (A2 eq_refl); congruence|reflexivity]). discriminate (A6 h Eh Dc Krd Kg).
  - quiet i s R. destruct jv; [eexists; split; [left; reflexivity|eapply shut_any; [reflexivity|exact R]]|]. destruct jc as [o|]; [|unfold FInv, x_j in Fi; cbn in Fi; subst k; discriminate Ke]. open R. subst. ctls. eexists. split; [side; eapply D.NLinger; exact Ke|]. split; cbn; auto.
  - quiet i s R. cbn in Ov. pose proof (cover_same _ _ R) as Cv. destruct jc as [o|]; [|unfold FInv, x_j in Fi; cbn in Fi; subst k; discriminate Kl]. open R. subst. ctls. eexists. split; [side; eapply D.NLost; [exact Kl|exact Lt|symmetry; exact Cv|exact Kg]|]. split; cbn; auto. rewrite map_app. reflexivity.
  - (* the close *) destruct s as [cur nx out sh g w t c ls E0 F0]. destruct S as [j j' tt w0 x E1 S Ew|j w0 o1 E1 Eo1 Ov1 Ohh Os Ex]; [|cbn in *; congruence].
    destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn in Ov; try discriminate Ov.
    assert (x = []) as -> by (cbn in Ew; apply (f_equal (@length _)) in Ew; rewrite length_app in Ew; destruct x; [reflexivity|cbn in Ew; lia]).
    open R. subst. eexists. split; [side; eapply D.NShut|]. split; cbn; rewrite ?app_nil_r; auto; try discriminate; [|rewrite map_app; reflexivity]. unfold head_of. cbn. destruct cur0 as [o|]; [rewrite andb_negb_l; cbn|]; rewrite app_nil_r; reflexivity.
Qed.
(** ** The origin, with IV's responses, in IV's nginx *)
Ltac shut_nr := split; cbn; rewrite ?app_nil_r; auto; try discriminate.
Ltac calm := unfold head_of; cbn; rewrite ?andb_negb_l; cbn; rewrite ?app_nil_r; reflexivity.
Ltac keep_wire := cbn; symmetry; apply app_nil_r.
Theorem ngx_back x s s' : FInv x -> iv_step s s' -> NR x s -> exists x', Xstep x x' /\ NR x' s'.
Proof.
  intros Fi S R. destruct x as [[[jc jn jo jv jg jw jl] t0 w0] E1 k0 F1]. unfold FInv, x_j in Fi. cbn in Fi. destruct S as [S|h b m r S Ok Tx (o & Eo & Me & Ke & Wh)]; [destruct S|destruct S; match goal with a := _ |- _ => subst a end]; open R;
    (destruct jc as [[ad rq hd1 lf1 sn1 rs1 kp1 bg1 at1 tb1]|]; cbn [mo option_map] in *; try discriminate R1; try (injection R1; clear R1; intros)); subst; ctls; try (cbn [o_hand] in Fi); try match type of Fi with _ = c0 => subst end.
  - (* new *) eexists. split; [eapply XHead; [eapply I1Base; [apply EBase, KBase; eapply JNew with (a := 0); apply begins_is; eassumption|keep_wire]|discriminate|reflexivity|reflexivity]|]. shut_nr.
  - (* the caller *) eexists. split; [eapply XHead; [eapply I1Base; [apply EBase, KBase, JReq; eassumption|keep_wire]|discriminate|reflexivity|reflexivity]|]. shut_nr. calm.
  - (* ngx_http_handler *) eexists. split; [eapply XHandler; [eapply I1Base; [apply EBase, KBase; eapply JHand; eassumption|keep_wire]|reflexivity|reflexivity|reflexivity|intros o0 [= <-]; assumption]|]. shut_nr. calm.
  - assert (Kc : k_call k0 = NotCalled) by (cbn in H0; destruct (k_call k0); [reflexivity|discriminate..]).
    eexists. split; [eapply XCall with (h := (match h with D.Processed => Processed | D.Discarded => Discarded end)); [exact H|reflexivity|exact Kc|exact H1]|]. shut_nr. unfold mk, D.with_call. cbn. destruct h; reflexivity.
  - eexists. split; [eapply XStay; [eapply I1Hundred; try reflexivity; assumption|exact H|do 2 eexists; repeat split; reflexivity]|]. shut_nr. rewrite map_app. unfold now, D.now. cbn. rewrite length_map. reflexivity.
  - destruct hd1.
    + eexists. split; [eapply XStay; [eapply I1Base; [apply EBase, KBase, JDrop|keep_wire]|reflexivity|do 2 eexists; repeat split; reflexivity]|]. shut_nr. calm.
    + subst k0. eexists. split; [eapply XHead; [eapply I1Base; [apply EBase, KBase, JDrop|keep_wire]|discriminate|reflexivity|reflexivity]|]. shut_nr. calm.
  - destruct hd1.
    + eexists. split; [eapply XStay; [eapply I1Base; [apply EBase, KBase, JPass; eassumption|keep_wire]|reflexivity|do 2 eexists; repeat split; reflexivity]|]. shut_nr. calm.
    + subst k0. eexists. split; [eapply XHead; [eapply I1Base; [apply EBase, KBase, JPass; eassumption|keep_wire]|discriminate|reflexivity|reflexivity]|]. shut_nr. calm.
  - destruct hd1.
    + eexists. split; [eapply XStay; [eapply I1Base; [apply EBase, KBase, JSend; eassumption|reflexivity]|reflexivity|do 2 eexists; repeat split; reflexivity]|]. shut_nr. calm.
    + subst k0. eexists. split; [eapply XHead; [eapply I1Base; [apply EBase, KBase, JSend; eassumption|reflexivity]|discriminate|reflexivity|reflexivity]|]. shut_nr. calm.
  - (* the body *) eexists. split; [eapply XBody; [eapply I1Base; [apply EBase, KBase, JReq; eassumption|keep_wire]|do 2 eexists; repeat split; reflexivity|eassumption|eassumption|apply mk_work; eassumption]|]. shut_nr; [calm|]. rewrite !map_app, mf_came, mf_took, mk_way, length_map. reflexivity.
  - eexists. split; [eapply XEnd; [eapply I1Base; [apply EBase, KBase, JBody; eassumption|keep_wire]|reflexivity|reflexivity|reflexivity|reflexivity|apply mk_work; eassumption]|]. shut_nr; [symmetry; apply mk_ended|rewrite map_app; reflexivity|calm].
  - destruct (mc_in _ _ H0) as (h0 & Eh & ->). destruct h0; (eexists; split; [first [eapply XDropAgain; [reflexivity|eassumption|exact Eh]|eapply XReadAgain; [reflexivity|eassumption|exact Eh]]|]); shut_nr.
  - eexists. split; [eapply XGone; [exact H|apply mk_work; eassumption]|]. shut_nr. symmetry. apply mk_gone.
  - eexists. split; [eapply XFinResp; try reflexivity; [assumption| |]|].
    + intros h Eh. apply (H0 (mh h)). cbn. rewrite Eh. reflexivity.
    + intros _ Eh. apply H1. cbn. rewrite Eh. reflexivity.
    + shut_nr. symmetry. apply mk_final.
  - eexists. split; [eapply XFinDrop; [exact H|exact H0|exact H1]|]. shut_nr. symmetry. apply mk_final.
  - (* keepalive *) eexists. split; [eapply XKeep; [eapply I1Base; [apply EBase, KBase; eapply JKeep; eassumption|keep_wire]|reflexivity|reflexivity|assumption|assumption|assumption|reflexivity|assumption]|]. shut_nr. rewrite map_app, length_map. reflexivity.
  - eexists. split; [eapply XKeep; [eapply I1Base; [apply EBase; eapply KLate; [eassumption|eassumption|apply later_is; eassumption]|keep_wire]|reflexivity|reflexivity|assumption|assumption|assumption|reflexivity|assumption]|]. shut_nr. rewrite map_app, length_map. reflexivity.
  - eexists. split; [eapply XLinger; assumption|]. shut_nr.
  - eexists. split; [eapply XLost; [eassumption|eassumption| |eassumption|reflexivity]|]. { unfold read_to. rewrite <- mf_lost. reflexivity. } shut_nr. rewrite map_app. reflexivity.
  - (* the close *) eexists. split; [eapply XShut; [eapply I1Base; [apply EBase, KBase, JClose|keep_wire]|reflexivity]|]. shut_nr; [calm|rewrite map_app; reflexivity].
  - eexists. split; [eapply XShut; [eapply I1Base; [apply EBase, KBase, JClose|keep_wire]|reflexivity]|]. shut_nr. rewrite map_app; reflexivity.
  - (* the response *) injection Eo as <-. cbn in Me, Ke, Wh. destruct lf1.
    + eexists. split; [eapply XStay; [eapply I1Base; [eapply EHead; eassumption|keep_wire]|reflexivity|do 2 eexists; repeat split; reflexivity]|]. shut_nr. rewrite map_app. unfold now, D.now. cbn. rewrite length_map, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
    + destruct (meth_held _ _ Me (Wh eq_refl)) as (d & Hd & Ed). subst m. eexists. split; [eapply XStay; [eapply I1Base; [apply EBase, KBase; eapply JHead; eassumption|keep_wire]|reflexivity|do 2 eexists; repeat split; reflexivity]|]. shut_nr. rewrite map_app. unfold now, D.now. cbn. rewrite length_map, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
End CORR.
