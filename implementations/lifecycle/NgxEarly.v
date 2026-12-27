(** * IV801 to IV806: a response of nginx ahead of the request's body

    [NgxLateRun.kstep] gives a response only when the body is at its end
    ([NgxJoint.JHead] has [o_left = false], IV-O402).  [estep] adds one step,
    [EHead]: the request is with its handler, its body is not at its end, and
    the response begins.  The steps that read the body go on as before.  The
    response is a text of [NgxRespGen]; the method in it is the one that the
    fields of the request hold ([Meth]), because there is no accepted request
    yet to read it from.

    - [early]: a response is out, or on its way, and the body is not at its
      end;
    - [late_runs]: each run of [NgxLateRun] is one here;
    - [beside_inv]: beside a state with [early] there is a run of [NgxLateRun]
      in the same place that has not given that response;
    - [settled]: a state without [early] is reached by a run of [NgxLateRun]
      with the same events and octets.  That run may have given the response
      after the body: states and events are the same, the order in time is
      not.  Nothing about "before" may be taken over with it;
    - [early_counted], [attributed]: the numbers of the responses, and whose
      response each one is, for all runs, [early] or not (IV814).

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxLateRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The method, read off the fields that the request line left. *)
Definition Meth (s : cst) (m : bytes) : Prop := exists l, LineShown (c_rq s) l /\ m = NgxHF.D.bs (lo_method l).
Lemma meth_held s m : Meth s m -> accepted s -> exists d, Held s d /\ req_method d = m.
Proof.
  intros (l & L & ->) (W & pos & out & E). eexists. split.
  - exists []. do 3 eexists. split; [unfold Agrees; rewrite E; exists l; split; [exact L|reflexivity]|reflexivity].
  - reflexivity.
Qed.
Lemma held_meth s d : Held s d -> Meth s (req_method d).
Proof.
  intros (w & r & o & z & A & ->). unfold Agrees in A. destruct (c_ph s) as [| | | | | | |e]; try contradiction. destruct e; try contradiction; try discriminate A; destruct A as (l & L & A); try discriminate A. injection A as -> _ _. exists l. split; [exact L|reflexivity].
Qed.
Lemma meth_same s s' m : c_rq s' = c_rq s -> Meth s m -> Meth s' m.
Proof. unfold Meth. intros ->. auto. Qed.

(** A final response is out, or on its way, and the body is not at its end. *)
Definition early (j : jst) : bool := match j_cur j with Some o => o_left o && o_sent o | None => false end.

Section RUN.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z).
Variable Expects : cst -> Prop.
Local Abbreviation Kstep := (kstep C V Call Disp PCall KR IR BR CR K0).
Local Abbreviation Klog := (klog C V Call Disp PCall KR IR BR CR K0 Expects).

Inductive estep : jst -> jst -> Prop :=
| EBase j j' : Kstep j j' -> estep j j'
| EHead a s kp bg at0 tb nx out g w ls h b m r : Meth s m -> nresp_ok r -> nr_keep r = kp -> h ++ b = ngx_text m r -> h <> [] ->
    estep (J (Some (Obj a s true true false [] kp bg at0 tb)) nx out false g w ls) (J (Some (Obj a s true true true b kp bg at0 tb)) nx (out ++ h) false g w ls).
Inductive elog : ist -> list tev -> Prop :=
| EL0 : elog i0 []
| ELBase j j' t w x E : elog (I j t w) E -> estep j j' -> j_wire j' = j_wire j ++ x -> elog (I j' (match j_cur j with None => false | Some _ => t end) (w ++ x)) (E ++ head_of j j')
| EL100 j w o E : elog (I j false w) E -> j_cur j = Some o -> j_over j = false -> o_hand o = true -> o_sent o = false -> Expects (o_req o) -> elog (I j true (w ++ s100)) (E ++ [Tev (now j) false s100]).
Theorem late_runs i E : Klog i E -> elog i E.
Proof. induction 1; [constructor|eapply ELBase; eauto; constructor; assumption|eapply EL100; eassumption]. Qed.

Hypotheses (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.

(** A state [j] in which the response is ahead of the body, and the run
    beside it that has not given that response. *)
Record Behind (j : jst) (t : bool) (w : bytes) (E : list tev) (o : obj) (j' : jst) (w' : bytes) (E' : list tev) (m : bytes) (r : nresp) (u : bytes) : Prop := mkBehind {
  bh_log : Klog (I j' t w') E';
  bh_cur : j_cur j = Some o;
  bh_obj : o_hand o = true /\ o_left o = true /\ o_sent o = true;
  bh_req : j' = J (Some (Obj (o_adr o) (o_req o) true true false [] (nr_keep r) (o_beg o) (o_at o) (o_tb o))) (j_next j) [] false (j_got j) (j_wire j') (j_lives j);
  bh_meth : Meth (o_req o) m; bh_ok : nresp_ok r; bh_keep : o_keep o = true -> nr_keep r = true;
  bh_text : ngx_text m r = u ++ j_out j ++ o_rest o; bh_some : u ++ j_out j <> [];
  bh_wire : j_wire j = j_wire j' ++ u /\ w = w' ++ u;
  bh_ev : E = E' ++ [Tev (length (j_lives j)) true (ngx_text m r)] }.
Definition EInv (i : ist) (E : list tev) : Prop :=
  if early (i_j i) then exists o j' w' E' m r u, Behind (i_j i) (i_test i) (i_wire i) E o j' w' E' m r u else Klog i E.

Lemma klog_facts j t w E o : Klog (I j t w) E -> j_cur j = Some o -> (o_sent o = false -> j_out j = [] /\ o_rest o = []) /\ (o_hand o = true -> in_body (Q.rq_keep (c_rq (o_req o))) (o_req o)) /\ (o_hand o = false -> o_left o = true) /\ (o_sent o = true -> o_left o = false).
Proof.
  intros R Eo. destruct (brought _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ R) as (j' & L & Sm). cbn [i_j i_test i_wire] in *. pose proof (good _ _ _ _ _ _ _ _ _ _ _ _ L) as G. cbn [i_j i_test i_wire] in G.
  pose proof (inv _ _ _ _ _ _ _ _ _ _ (projects _ _ _ _ _ _ _ _ _ _ _ _ L)) as (_ & Iv). cbn [i_j] in Iv. rewrite (sm_cur _ _ Sm), Eo in Iv. split; [|split; [|split]].
  - intros So. pose proof (gd_none _ _ _ _ G) as P. unfold pend in P. rewrite (sm_cur _ _ Sm), (sm_out _ _ Sm), Eo in P. apply app_eq_nil. exact (P So).
  - intros Ho. destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho) as (_ & _ & _ & _ & _ & X & _). exact X.
  - intros Ho. exact (proj1 (proj2 (ob_young _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho))).
  - intros So. apply (gd_left _ _ _ _ G o); [rewrite (sm_cur _ _ Sm); exact Eo|exact So].
Qed.
Lemma klog_early j t w E : Klog (I j t w) E -> early j = false.
Proof. intros R. unfold early. destruct (j_cur j) as [o|] eqn:Eo; [|reflexivity]. destruct (o_sent o) eqn:So; [|apply andb_false_r]. rewrite (proj2 (proj2 (proj2 (klog_facts _ _ _ _ _ R Eo))) So). reflexivity. Qed.
Lemma kbase j j' t w x E : Klog (I j t w) E -> jstep C V Call Disp PCall KR IR BR K0 j j' -> j_wire j' = j_wire j ++ x -> Klog (I j' (match j_cur j with None => false | Some _ => t end) (w ++ x)) (E ++ head_of j j').
Proof. intros R S X. exact (KLBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R (KBase _ _ _ _ _ _ _ _ _ _ _ _ S) X). Qed.
Lemma kquiet j j' t w E o : Klog (I j t w) E -> j_cur j = Some o -> jstep C V Call Disp PCall KR IR BR K0 j j' -> j_wire j' = j_wire j -> head_of j j' = [] -> Klog (I j' t w) E.
Proof. intros R Eo S X H. pose proof (kbase _ _ _ _ [] _ R S ltac:(rewrite app_nil_r; exact X)) as Y. rewrite Eo, H, !app_nil_r in Y. exact Y. Qed.

(** The body comes to its end: the run beside gives the response now. *)
Lemma catch_up a s b kp bg s0 tb nx out g w ls t wk E j' w' E' m r u :
  accepted s -> Behind (J (Some (Obj a s true true true b kp bg (Some s0) tb)) nx out false g w ls) t wk E (Obj a s true true true b kp bg (Some s0) tb) j' w' E' m r u ->
  Klog (I (J (Some (Obj a s true false true b kp bg (Some s0) tb)) nx out false g w (ls ++ [Life bg s0 s tb (K0 ++ g)])) t wk) E.
Proof.
  intros Ac [R _ _ Ej M Ok Kp Tx Nn (W1 & W2) Ev]. cbn [o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb j_next j_got j_lives j_out j_wire] in *. set (w0 := j_wire j') in *. rewrite Ej in R. clear Ej. subst w wk E.
  destruct (meth_held _ _ M Ac) as (d & H & Md). set (ls' := ls ++ [Life bg s0 s tb (K0 ++ g)]).
  assert (R1 : Klog (I (J (Some (Obj a s true false false [] (nr_keep r) bg (Some s0) tb)) nx [] false g w0 ls') t w') E') by (eapply kquiet; [exact R|reflexivity|apply JBody; exact Ac|reflexivity|reflexivity]).
  assert (R2 : Klog (I (J (Some (Obj a s true false true b (nr_keep r) bg (Some s0) tb)) nx (u ++ out) false g w0 ls') t w') (E' ++ [Tev (length ls) true (ngx_text m r)])).
  { pose proof (kbase _ _ _ _ [] _ R1 (JHead _ _ _ _ _ _ _ _ _ a s (nr_keep r) bg (Some s0) tb nx [] g w0 ls' (u ++ out) b d r H Ok eq_refl ltac:(rewrite Md, Tx, app_assoc; reflexivity) Nn) (eq_sym (app_nil_r _))) as X.
    unfold head_of, now in X. cbn [j_cur j_lives j_out o_left o_sent o_rest negb andb length skipn app] in X. rewrite app_nil_r in X. unfold ls' in X at 2. rewrite length_app, Nat.add_1_r in X. cbn [Nat.pred] in X. rewrite <- app_assoc, <- Tx in X. exact X. }
  assert (R3 : Klog (I (J (Some (Obj a s true false true b (nr_keep r) bg (Some s0) tb)) nx out false g (w0 ++ u) ls') t (w' ++ u)) (E' ++ [Tev (length ls) true (ngx_text m r)])).
  { assert (Nu : u = [] \/ u <> []) by (destruct u; [left; reflexivity|right; discriminate]). destruct Nu as [->|Nu]; [rewrite !app_nil_r; exact R2|]. pose proof (kbase _ _ _ _ u _ R2 (JSend _ _ _ _ _ _ _ _ _ _ nx u out g w0 ls' Nu) eq_refl) as X. unfold head_of in X. cbn [j_cur o_sent negb andb] in X. rewrite app_nil_r in X. exact X. }
  destruct kp; [rewrite (Kp eq_refl) in R3; exact R3|]. exact (kquiet _ _ _ _ _ _ R3 eq_refl (JDrop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) eq_refl eq_refl).
Qed.

Theorem beside_inv i E : elog i E -> EInv i E.
Proof.
  induction 1 as [|j j1 t w x E R IH S Ex|j w o E R IH O1 Ov Oh O2 X]; unfold EInv in *; cbn [i_j i_test i_wire] in *.
  - constructor.
  - destruct S as [j j1 S|a s kp bg at0 tb nx out g w0 ls h b m r M Ok Kp Tx Nh].
    + destruct (early j) eqn:Ea.
      * destruct IH as (o & j' & w' & E' & m & r & u & B). pose proof B as [R' Eo (Oh & Ol & Os) Ej M Ok Kp Tx Nn (W1 & W2) Ev]. set (w0 := j_wire j') in *.
        assert (X0 : forall a : bytes, a = a ++ x -> x = []) by (intros a Q; rewrite <- (app_nil_r a) in Q at 1; apply app_inv_head in Q; auto).
        destruct S as [j j1 S|a0 s bg s0 tb nx g w1 ls y d Ey Gd Lh]; [|cbn in Eo; injection Eo as <-; discriminate Ol].
        destruct S; cbn [j_cur j_next j_out j_over j_got j_wire j_lives] in *; try discriminate Eo; try injection Eo as <-; cbn [o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in *; try discriminate;
          unfold early, head_of; cbn [j_cur o_left o_sent andb negb]; rewrite ?Ol, ?Os; cbn [andb negb]; rewrite ?app_nil_r with (l := E); try rewrite (X0 _ Ex), app_nil_r.
        -- (* the body goes on *) pose proof (klog_facts _ _ _ _ _ R' ltac:(rewrite Ej; reflexivity)) as (_ & Ib & _). specialize (Ib eq_refl). cbn [o_req] in Ib. destruct (body_fields _ _ _ _ _ _ _ _ _ Ib H) as (F1 & F2).
           eexists _, (J (Some (Obj (o_adr o0) s true true false [] (nr_keep r) (o_beg o0) (o_at o0) (o_tb o0))) nx [] false (g ++ d) w0 ls), w', E', m, r, u. split; cbn [o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb j_next j_got j_lives j_out j_wire j_cur]; auto; [|exact (meth_same _ _ _ F1 M)].
           rewrite Ej in R'. eapply (kquiet _ _ _ _ _ _ R' eq_refl); [|reflexivity|reflexivity].
           exact (JReq _ _ _ _ _ _ _ _ _ (Obj (o_adr o0) (o_req o0) true true false [] (nr_keep r) (o_beg o0) (o_at o0) (o_tb o0)) nx [] g w0 ls s d H H0 H1).
        -- (* cleared *) eexists _, j', w', E', m, r, u. split; cbn [o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb j_next j_got j_lives j_out j_wire j_cur]; auto. discriminate.
        -- (* the body is at its end *) subst sn. eapply catch_up; eassumption.
        -- (* octets into the chain *) subst hd lf sn. eexists _, j', w', E', m, r, u. split; cbn [o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb j_next j_got j_lives j_out j_wire j_cur]; auto; [rewrite Tx, <- !app_assoc; reflexivity|].
           rewrite app_assoc. intros Q. apply app_eq_nil in Q as (Q & _). exact (Nn Q).
        -- (* to the kernel *) apply app_inv_head in Ex. subst x0. subst cur. cbn [o_left o_sent]. rewrite Ol, Os. cbn [andb negb]. rewrite app_nil_r with (l := E). eexists _, j', w', E', m, r, (u ++ x). split; cbn [j_next j_got j_lives j_out j_wire j_cur]; auto; [rewrite Tx, <- !app_assoc; reflexivity|rewrite <- app_assoc; exact Nn|].
           split; [rewrite W1, <- app_assoc; reflexivity|rewrite W2, <- app_assoc; reflexivity].
        -- (* the end *) subst cur. rewrite Ol, Os. cbn [andb negb]. rewrite app_nil_r with (l := E). eexists _, j', w', E', m, r, u. split; cbn [j_next j_got j_lives j_out j_wire j_cur]; auto.
      * pose proof (KLBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IH S Ex) as Y. rewrite (klog_early _ _ _ _ Y). exact Y.
    + (* the response, ahead of the body *) unfold early in *. cbn [j_cur o_left o_sent andb j_wire] in *. assert (x = []) as -> by (rewrite <- (app_nil_r w0) in Ex at 1; apply app_inv_head in Ex; auto).
      destruct (klog_facts _ _ _ _ _ IH eq_refl) as (No & _). destruct (No eq_refl) as (Zo & _). cbn in Zo. subst out. eexists _, _, w, E, m, r, []. split; cbn [o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb j_next j_got j_lives j_out j_wire j_cur app]; [exact IH|reflexivity|auto|rewrite Kp; reflexivity|exact M|exact Ok|cbn [o_keep]; intros ->; exact Kp|symmetry; exact Tx|exact Nh|rewrite !app_nil_r; auto|].
      unfold head_of, now. cbn [j_cur j_lives j_out o_left o_sent o_rest negb andb length skipn app]. rewrite Tx. reflexivity.
  - assert (Ea : early j = false) by (unfold early; rewrite O1, O2; apply andb_false_r). rewrite Ea in *. eapply KL100; eassumption.
Qed.
End RUN.

(** ** Results *)
Section OF.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Elog := (elog C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Inv0 := (beside_inv C V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf).
Theorem settled i E : Elog i E -> early (i_j i) = false -> Klog i E.
Proof. intros R Ea. pose proof (Inv0 i E R) as X. unfold EInv in X. rewrite Ea in X. exact X. Qed.
Lemma klog_events i E : Klog i E -> TCounted E /\ length (tfin E) <= length (j_lives (i_j i)) /\
  forall n x, nth_error E n = Some x -> if t_fin x then exists b, AnsL (j_lives (i_j i)) (t_no x) b (t_txt x) else t_txt x = s100.
Proof.
  intros R. destruct (brought _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ R) as (j' & L & Sm). split; [exact (counted _ _ _ _ _ _ _ _ _ _ _ _ L)|]. pose proof (good _ _ _ _ _ _ _ _ _ _ _ _ L) as G. split.
  - rewrite (gd_cnt _ _ _ _ G). cbn [i_j]. rewrite <- (same_len _ _ Sm). destruct (j_cur j') as [o|] eqn:Eo; [|lia]. destruct (o_sent o); [lia|]. unfold now. rewrite Eo. destruct (o_left o); lia.
  - intros n x Ex. pose proof (answered _ _ _ _ _ _ _ _ _ _ _ _ n x L Ex) as A. cbn [i_j] in A. destruct (t_fin x); [|exact A]. destruct A as (b & A & _). exists b. exact (proj1 (same_ans _ _ _ _ _ Sm) A).
Qed.
Theorem early_counted i E : Elog i E -> TCounted E.
Proof.
  intros R. pose proof (Inv0 i E R) as X. unfold EInv in X. destruct (early (i_j i)); [|exact (proj1 (klog_events i E X))].
  destruct X as (o & j' & w' & E' & m & r & u & [L Eo (_ & Ol & _) Ej _ _ _ _ _ _ ->]). destruct (brought _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ L) as (j2 & L2 & Sm). pose proof (good _ _ _ _ _ _ _ _ _ _ _ _ L2) as G.
  apply tcounted_snoc; [exact (gd_no _ _ _ _ G)|]. cbn [t_no]. rewrite (gd_cnt _ _ _ _ G). cbn [i_j]. cbn [i_j] in Sm. rewrite (sm_cur _ _ Sm), (same_now _ _ Sm), Ej. reflexivity.
Qed.
(** Whose response it is.  For a request that is not at its end: the one
    object at hand, the last event, and the text is made with the method
    that stands in the fields of this object. *)
Theorem attributed i E n x : Elog i E -> nth_error E n = Some x -> t_fin x = true ->
  (exists b, AnsL (j_lives (i_j i)) (t_no x) b (t_txt x)) \/
  (t_no x = length (j_lives (i_j i)) /\ S n = length E /\ exists o m r, j_cur (i_j i) = Some o /\ o_hand o = true /\ o_left o = true /\ o_sent o = true /\ Meth (o_req o) m /\ nresp_ok r /\ t_txt x = ngx_text m r).
Proof.
  intros R Ex Fx. pose proof (Inv0 i E R) as X. unfold EInv in X. destruct (early (i_j i)).
  - destruct X as (o & j' & w' & E' & m & r & u & [L Eo (Oh & Ol & Os) Ej M Ok _ _ _ _ ->]). apply nth_snoc in Ex as [Ex|(-> & ->)].
    + left. pose proof (proj2 (proj2 (klog_events _ _ L)) n x Ex) as A. rewrite Fx in A. cbn [i_j] in A. rewrite Ej in A. exact A.
    + right. split; [reflexivity|]. split; [rewrite length_app; cbn; lia|]. exists o, m, r. auto 8.
  - left. pose proof (proj2 (proj2 (klog_events _ _ X)) n x Ex) as A. rewrite Fx in A. exact A.
Qed.
(** When the body has come to its end, the same response is the answer to
    the request that was read: the method is that of the whole request. *)
Theorem attributed_after i E n x : Elog i E -> early (i_j i) = false -> nth_error E n = Some x -> t_fin x = true -> exists b, AnsL (j_lives (i_j i)) (t_no x) b (t_txt x).
Proof.
  intros R Ea Ex Fx. destruct (attributed i E n x R Ex Fx) as [A|(_ & _ & o & m & r & Eo & _ & Ol & Os & _)]; [exact A|]. unfold early in Ea. rewrite Eo, Ol, Os in Ea. discriminate Ea.
Qed.
End OF.
