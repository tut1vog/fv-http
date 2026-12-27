(** * IV791 to IV793: nginx's connection, used again after a body that came
      later

    [kstep] is [NgxJoint.jstep] with one more way to go on to the next
    request, [KLate]: octets were read behind the header section, the body
    reader took them ([NgxLate.LateHand]), and the two calls at the end left
    [SE.kp_hand x].  [klog] is [NgxInterim.ilog] over these steps, so with
    the 100s.

    - [brought] (IV791, IV793): beside each run [klog] there is a run
      [NgxInterim.ilog], in which each finished request had read all its
      octets before the end of its header section ([NgxLate.no_lag]).  Both
      have the same responses with the same numbers, the same octets from and
      to the kernel, the same request object at hand, and for each earlier
      request the same beginning and the same end.  Only the state at the end
      of the header section is another one ([Same]);
    - [old_runs] (IV789): each run of [NgxInterim] is one here.

    So the results of [NgxJoint], [NgxInterim] and [NgxPartial] hold here;
    the two orders in time are not equal, and nothing about "before" is
    carried over.

    [Xf]: nginx's test of the "Expect" field looks at the fields of the
    request only (a part of IV-O413).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The two runs side by side *)
Definition LSame (l l' : life) : Prop := l_beg l' = l_beg l /\ l_end l' = l_end l /\ l_tb l' = l_tb l /\ l_te l' = l_te l.
Record Same (j j' : jst) : Prop := mkSame {
  sm_cur : j_cur j' = j_cur j; sm_out : j_out j' = j_out j; sm_over : j_over j' = j_over j; sm_got : j_got j' = j_got j; sm_wire : j_wire j' = j_wire j;
  sm_next : option_map SE.kp_hand (j_next j') = option_map SE.kp_hand (j_next j); sm_lives : Forall2 LSame (j_lives j) (j_lives j') }.
Lemma lsame_refl l : LSame l l. Proof. repeat split. Qed.
Lemma lsame_all ls : Forall2 LSame ls ls. Proof. induction ls; constructor; auto using lsame_refl. Qed.
Lemma same_refl j : Same j j. Proof. split; try reflexivity. apply lsame_all. Qed.
Lemma same_len j j' : Same j j' -> length (j_lives j') = length (j_lives j). Proof. intros S. symmetry. exact (Forall2_length (sm_lives _ _ S)). Qed.
Lemma same_now j j' : Same j j' -> now j' = now j.
Proof. intros S. unfold now. rewrite (sm_cur _ _ S), (same_len _ _ S). reflexivity. Qed.
Lemma two_at {S T : Type} (P : S -> T -> Prop) l l' : Forall2 P l l' -> forall n, match nth_error l n, nth_error l' n with Some x, Some y => P x y | None, None => True | _, _ => False end.
Proof. induction 1 as [|x y l l' H _ IH]; intros [|n]; cbn; auto. apply IH. Qed.
Lemma same_ans j j' i b u : Same j j' -> AnsL (j_lives j') i b u <-> AnsL (j_lives j) i b u.
Proof.
  intros S. pose proof (two_at _ _ _ (sm_lives _ _ S) i) as X. unfold AnsL. split; intros (l & d & r & E & H & Y); rewrite E in X.
  - destruct (nth_error (j_lives j) i) as [l0|]; [|destruct X]. destruct X as (_ & X & _). rewrite X in H. eauto 6.
  - destruct (nth_error (j_lives j') i) as [l0|]; [|destruct X]. destruct X as (_ & X & _). rewrite <- X in H. eauto 6.
Qed.

Section RUN.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z).
Variable Expects : cst -> Prop.
Local Abbreviation Step := (CStep C V Call Disp PCall KR).
Local Abbreviation Star := (CStar C V Call Disp PCall KR).

Inductive kstep : jst -> jst -> Prop :=
| KBase j j' : jstep C V Call Disp PCall KR IR BR K0 j j' -> kstep j j'
| KLate a s bg s0 tb nx g w ls x d : ExitAt s0 x -> got (c_ph s) = got (c_ph s0) ++ d -> LateHand CR x d ->
    kstep (J (Some (Obj a s true false true [] true bg (Some s0) tb)) nx [] false g w ls) (J None (Some x) [] false g w ls).
Inductive klog : ist -> list tev -> Prop :=
| KL0 : klog i0 []
| KLBase j j' t w x E : klog (I j t w) E -> kstep j j' -> j_wire j' = j_wire j ++ x -> klog (I j' (match j_cur j with None => false | Some _ => t end) (w ++ x)) (E ++ head_of j j')
| KL100 j w o E : klog (I j false w) E -> j_cur j = Some o -> j_over j = false -> o_hand o = true -> o_sent o = false -> Expects (o_req o) -> klog (I j true (w ++ s100)) (E ++ [Tev (now j) false s100]).
Theorem old_runs i E : ilog C V Call Disp PCall KR IR BR K0 Expects i E -> klog i E.
Proof. induction 1; [constructor|eapply KLBase; eauto; constructor; assumption|eapply KL100; eassumption]. Qed.

Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
(** The other run is over this relation: what [BR] says, without [BR]. *)
Local Abbreviation Jstep := (jstep C V Call Disp PCall KR IR ok_in K0).
Local Abbreviation Ilog := (ilog C V Call Disp PCall KR IR ok_in K0 Expects).
Local Abbreviation ObjOk := (ObjOk C V Call Disp PCall KR IR ok_in K0).

Lemma same_begins nx nx' s d : option_map SE.kp_hand nx' = option_map SE.kp_hand nx -> Begins IR K0 nx s d -> Begins IR K0 nx' s d.
Proof.
  intros E B. destruct B as [i q w Hi Iq|x q Iq]; destruct nx' as [y|]; try discriminate E; [econstructor; eassumption|]. injection E as E. rewrite <- E in *. constructor. exact Iq.
Qed.
Lemma lives_snoc ls ls' l : Forall2 LSame ls ls' -> Forall2 LSame (ls ++ [l]) (ls' ++ [l]).
Proof. intros H. apply Forall2_app; [exact H|]. constructor; [apply lsame_refl|constructor]. Qed.
(** A step of the one is a step of the other. *)
Lemma same_step j j1 j' : jstep C V Call Disp PCall KR IR BR K0 j j1 -> Same j j' -> exists j1', Jstep j' j1' /\ Same j1 j1' /\ head_of j' j1' = head_of j j1.
Proof.
  intros S Sm. pose proof (same_now _ _ Sm) as Nw. destruct Sm as [E1 E2 E3 E4 E5 E6 E7]. destruct j' as [cur' nx' out' ov' g' w' ls'].
  assert (Fin : forall j1', Jstep (J cur' nx' out' ov' g' w' ls') j1' -> j_cur j1' = j_cur j1 -> j_out j1' = j_out j1 -> j_over j1' = j_over j1 -> j_got j1' = j_got j1 -> j_wire j1' = j_wire j1 ->
    option_map SE.kp_hand (j_next j1') = option_map SE.kp_hand (j_next j1) -> Forall2 LSame (j_lives j1) (j_lives j1') -> exists j1', Jstep (J cur' nx' out' ov' g' w' ls') j1' /\ Same j1 j1' /\ head_of (J cur' nx' out' ov' g' w' ls') j1' = head_of j j1).
  { intros j2 S2 F1 F2 F3 F4 F5 F6 F7. exists j2. split; [exact S2|]. split; [split; assumption|]. unfold head_of. rewrite F1, F2, Nw. cbn [j_cur j_out] in *. rewrite E1, E2. reflexivity. }
  destruct S; cbn [j_cur j_next j_out j_over j_got j_wire j_lives] in *; subst;
    (eapply Fin; [first [eapply JNew; eapply same_begins; [exact E6|eassumption] | eapply JReq; eassumption | eapply JHand; eassumption | eapply JBody; eassumption | (eapply JHead; [eassumption|eassumption|reflexivity|eassumption|assumption]) | eapply JPass; eassumption | eapply JSend; eassumption
      | eapply JKeep; [split; [apply BRm|apply BRi]; eassumption|eassumption|eassumption] | eapply JDrop | eapply JClose]|..]); cbn [j_cur j_next j_out j_over j_got j_wire j_lives]; auto using lives_snoc.
Qed.

(** ** Where the object at hand began, in the other run *)
Definition hund (n : nat) (t : bool) : list tev := if t then [Tev n false s100] else [].
Record Base (j : jst) (t : bool) (W : bytes) (E : list tev) (o : obj) (nx : option SE.kept) (g0 : list Z) (d0 : list Z) (w0 W0 : bytes) (ls : list life) (E0 : list tev) : Prop := mkBase {
  bs_log : exists t0, Ilog (I (J None nx [] false g0 w0 ls) t0 W0) E0;
  bs_beg : Begins IR K0 nx (o_beg o) d0;
  bs_tb : o_tb o = K0 ++ g0 ++ d0;
  bs_lives : if o_left o then j_lives j = ls else exists s0, o_at o = Some s0 /\ j_lives j = ls ++ [Life (o_beg o) s0 (o_req o) (o_tb o) (K0 ++ j_got j)];
  bs_ask : t = true -> Expects (o_req o);
  bs_ev : if o_sent o then exists d r u, Held (o_req o) d /\ nresp_ok r /\ (o_keep o = true -> nr_keep r = true) /\ ngx_text (req_method d) r = u ++ j_out j ++ o_rest o /\
        j_wire j = w0 ++ u /\ W = W0 ++ texts (hund (length ls) t) ++ u /\ E = E0 ++ hund (length ls) t ++ [Tev (length ls) true (ngx_text (req_method d) r)]
      else j_out j = [] /\ o_rest o = [] /\ j_wire j = w0 /\ W = W0 ++ texts (hund (length ls) t) /\ E = E0 ++ hund (length ls) t }.

Lemma body_fields r s s' : in_body r s -> Step s s' -> c_rq s' = c_rq s /\ c_ls s' = c_ls s.
Proof. intros (_ & I) X. destruct X; cbn in *; try contradiction; auto. Qed.

(** *** The request at hand again, with all octets read before the end of
    its header section, and then the next one *)
Lemma said_then a s kp bg at0 tb nx g w ls t W E d r : Ilog (I (J (Some (Obj a s true false false [] kp bg at0 tb)) nx [] false g w ls) t W) E -> Held s d -> nresp_ok r -> nr_keep r = kp ->
  Ilog (I (J (Some (Obj a s true false true [] kp bg at0 tb)) nx [] false g (w ++ ngx_text (req_method d) r) ls) t (W ++ ngx_text (req_method d) r)) (E ++ [Tev (pred (length ls)) true (ngx_text (req_method d) r)]).
Proof.
  intros R1 H O Kp.
  pose proof (ILBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ R1 (JHead _ _ _ _ _ _ _ _ _ a s kp bg at0 tb nx [] g w ls (ngx_text (req_method d) r) [] d r H O Kp (app_nil_r _) (text_ne _ _)) (eq_sym (app_nil_r _))) as R2.
  unfold head_of, now in R2. cbn [j_cur j_lives j_out o_left o_sent o_rest negb andb length skipn app] in R2. rewrite !app_nil_r in R2.
  assert (S : Jstep (J (Some (Obj a s true false true [] kp bg at0 tb)) nx (ngx_text (req_method d) r) false g w ls) (J (Some (Obj a s true false true [] kp bg at0 tb)) nx [] false g (w ++ ngx_text (req_method d) r) ls)).
  { rewrite <- (app_nil_r (ngx_text (req_method d) r)) at 1. exact (JSend _ _ _ _ _ _ _ _ _ _ nx (ngx_text (req_method d) r) [] g w ls (text_ne _ _)). }
  pose proof (ILBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ngx_text (req_method d) r) _ R2 S eq_refl) as R3. unfold head_of in R3. cbn [j_cur o_sent negb andb] in R3. rewrite !app_nil_r in R3. exact R3.
Qed.
Lemma again j t W E o a s bg s0 tb nx nx1 g0 d0 w0 W0 ls E0 x d : Base j t W E o nx1 g0 d0 w0 W0 ls E0 -> ObjOk (j_lives j) (j_got j) o -> j_cur j = Some o -> j_out j = [] -> j_next j = nx ->
  o = Obj a s true false true [] true bg (Some s0) tb -> ExitAt s0 x -> got (c_ph s) = got (c_ph s0) ++ d -> LateHand CR x d ->
  exists j', Ilog (I j' t W) E /\ Same (J None (Some x) [] false (j_got j) (j_wire j) (j_lives j)) j'.
Proof.
  intros [(t0 & L0) B1 B2 B3 B4 B5] Ob _ Eo _ -> Ex G Lh. cbn [o_beg o_req o_tb o_left o_sent o_rest o_keep o_at] in *. destruct B3 as (s1 & Es & El). injection Es as <-. destruct B5 as (d1 & r & u & H & Ok & Kr & Et & Wi & Wo & Ev). specialize (Kr eq_refl). rewrite Eo in Et. cbn [app] in Et. rewrite app_nil_r in Et. subst u.
  destruct Ob as [R Rd _ Ha _ Dn]. cbn [o_beg o_req o_tb o_left o_hand o_keep o_at] in *. destruct (Ha eq_refl) as (s1 & Es & R0 & Ph & R1 & Ib & Kk). injection Es as <-. specialize (Kk eq_refl). destruct (Dn eq_refl) as (Ac & _).
  assert (Nb : forall h0 k0, c_ph bg <> PClose h0 k0 /\ c_ph bg <> PPrh h0 k0) by (intros h0 k0; destruct B1; split; discriminate).
  destruct (no_lag C V Call Disp PCall KR CR CRm bg s0 s x d Nb R0 Ex R1 Ac G Lh) as (s0' & x' & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _).
  assert (Q0 : quiet_log C V Call Disp PCall KR IR ok_in K0 Expects W0 E0 (J None nx1 [] false g0 w0 ls)) by (exists t0; split; [exact L0|intros N; destruct (N eq_refl)]).
  destruct (life_along C V Call Disp PCall KR IR ok_in K0 _ (quiet_step C V Call Disp PCall KR IR ok_in K0 Expects W0 E0) a _ _ _ _ _ _ _ _ _ Q0 B1 Q1 Q2 Q3 Ac) as (e & Ge & J1).
  replace (negb (Q.rq_keep (c_rq s) =? 0)%Z) with true in J1 by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Kk).
  destruct Rd as (e' & Ge' & Tg). rewrite Ge in Ge'. apply app_inv_head in Ge'. subst e'. rewrite B2 in Tg. rewrite <- !app_assoc in Tg. apply app_inv_head in Tg. rewrite <- Tg in J1. rewrite <- B2 in J1.
  assert (Ln : pred (length (ls ++ [Life bg s0' s tb (K0 ++ j_got j)])) = length ls) by (rewrite length_app; cbn; lia).
  assert (Fin : exists j2, Ilog (I (J (Some (Obj a s true false true [] true bg (Some s0') tb)) j2 [] false (j_got j) (w0 ++ ngx_text (req_method d1) r) (ls ++ [Life bg s0' s tb (K0 ++ j_got j)])) t W) E).
  { exists nx1. rewrite Wo, Ev. destruct t; cbn [hund texts map concat t_txt app].
    - pose proof (asked_then C V Call Disp PCall KR IR ok_in K0 Expects _ _ _ _ _ _ _ _ _ _ _ _ d1 r J1 (B4 eq_refl) H Ok Kr) as X. rewrite Ln, <- app_assoc in X. rewrite app_nil_r. exact X.
    - destruct J1 as (t1 & J1 & T1). rewrite (T1 ltac:(discriminate)) in J1. pose proof (said_then _ _ _ _ _ _ _ _ _ _ _ _ _ d1 r J1 H Ok Kr) as X. rewrite Ln in X. exact X. }
  destruct Fin as (nx2 & J2). pose proof (ILBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ J2 (JKeep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x' Q6 Q4 Q5) (eq_sym (app_nil_r _))) as J3. unfold head_of in J3. cbn [j_cur] in J3. rewrite !app_nil_r in J3.
  eexists. split; [exact J3|]. split; cbn [j_cur j_out j_over j_got j_wire j_next j_lives option_map]; try reflexivity; [symmetry; exact Wi|rewrite Q7; reflexivity|].
  rewrite El. apply Forall2_app; [apply lsame_all|]. constructor; [repeat split|constructor].
Qed.

Definition KInv (i : ist) (E : list tev) : Prop := exists j', Ilog (I j' (i_test i) (i_wire i)) E /\ Same (i_j i) j' /\
  match j_cur (i_j i) with Some o => exists nx g0 d0 w0 W0 ls E0, Base j' (i_test i) (i_wire i) E o nx g0 d0 w0 W0 ls E0 | None => True end.
Lemma base_step j j1 t W E o o1 x nx g0 d0 w0 W0 ls E0 : Base j t W E o nx g0 d0 w0 W0 ls E0 -> Ilog (I j t W) E -> j_cur j = Some o -> j_cur j1 = Some o1 -> Jstep j j1 -> j_wire j1 = j_wire j ++ x ->
  Base j1 t (W ++ x) (E ++ head_of j j1) o1 nx g0 d0 w0 W0 ls E0.
Proof.
  intros [B0 B1 B2 B3 B4 B5] L Eo Eo1 S Ex. pose proof (good _ _ _ _ _ _ _ _ _ _ _ _ L) as [_ _ G3 _ _ _ _ _ _ G12 _ _]. cbn [i_j i_test] in *.
  pose proof (inv _ _ _ _ _ _ _ _ _ _ (projects _ _ _ _ _ _ _ _ _ _ _ _ L)) as (_ & Iv). cbn [i_j] in Iv. rewrite Eo in Iv.
  assert (X0 : forall a : bytes, a = a ++ x -> x = []) by (intros a Q; rewrite <- (app_nil_r a) in Q at 1; apply app_inv_head in Q; auto).
  destruct S; cbn [j_cur j_next j_out j_over j_got j_wire j_lives] in *; try discriminate Eo; try discriminate Eo1; try injection Eo as <-; try injection Eo1 as <-; unfold head_of; cbn [j_cur j_out j_lives o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in *; try rewrite (X0 _ Ex);
    rewrite ?andb_negb_l, ?app_nil_r with (l := E); cbn [negb andb].
  - (* a step of the caller *) assert (Lo : o_left o0 = true) by (destruct (o_left o0) eqn:Lo; [reflexivity|]; destruct (ob_done _ _ _ _ _ _ _ _ _ _ _ _ Iv Lo) as (Ac & _); destruct (acc_stuck _ _ _ _ _ _ _ _ Ac H)).
    assert (So : o_sent o0 = false) by (destruct (o_sent o0) eqn:So; [|reflexivity]; rewrite (G3 _ eq_refl So) in Lo; discriminate Lo). rewrite Lo in B3. rewrite So in B5.
    split; cbn [j_cur j_out j_got j_wire j_lives o_beg o_req o_tb o_left o_sent o_rest o_keep o_at]; rewrite ?Lo, ?So, ?app_nil_r; auto.
    intros Et. destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv (G12 _ Et eq_refl)) as (_ & _ & _ & _ & _ & Ib & _). destruct (body_fields _ _ _ Ib H) as (F1 & F2). exact (Xf _ _ F1 F2 (B4 Et)).
  - (* the handler *) split; cbn [j_cur j_out j_got j_wire j_lives o_beg o_req o_tb o_left o_sent o_rest o_keep o_at]; rewrite ?app_nil_r; auto.
    + destruct (ob_young _ _ _ _ _ _ _ _ _ _ _ _ Iv eq_refl) as (_ & Lf & _). cbn in Lf. subst lf. exact B3.
    + intros Et. discriminate (G12 _ Et eq_refl).
    + destruct sn; [|exact B5]. destruct (ob_young _ _ _ _ _ _ _ _ _ _ _ _ Iv eq_refl) as (_ & Lf & _). cbn in Lf. subst lf. discriminate (G3 _ eq_refl eq_refl).
  - (* cleared *) split; cbn [j_cur j_out j_got j_wire j_lives o_beg o_req o_tb o_left o_sent o_rest o_keep o_at]; rewrite ?app_nil_r; auto.
    destruct (o_sent o0); [|exact B5]. destruct B5 as (d & r & u & B5 & B6 & _ & B7). exists d, r, u. split; [exact B5|]. split; [exact B6|]. split; [discriminate|exact B7].
  - (* the body *) assert (sn = false) as -> by (destruct sn; [discriminate (G3 _ eq_refl eq_refl)|reflexivity]).
    split; cbn [j_cur j_out j_got j_wire j_lives o_beg o_req o_tb o_left o_sent o_rest o_keep o_at]; rewrite ?app_nil_r; auto. rewrite B3. eauto.
  - (* the response *) destruct B3 as (s1 & Es & El). destruct B5 as (B5 & _ & B6 & B7 & B8). subst out. cbn [app length skipn].
    split; cbn [j_cur j_out j_got j_wire j_lives o_beg o_req o_tb o_left o_sent o_rest o_keep o_at]; rewrite ?app_nil_r; auto; [eauto|].
    exists d, r, []. rewrite app_nil_r. split; [exact H|]. split; [exact H0|]. split; [congruence|]. split; [symmetry; exact H2|]. split; [exact B6|]. split; [rewrite app_nil_r; exact B7|].
    rewrite B8, <- app_assoc. unfold now. cbn [j_cur j_lives o_left]. rewrite El, length_app, Nat.add_1_r. cbn [Nat.pred]. rewrite <- H2. reflexivity.
  - (* octets into the output chain *) split; cbn [j_cur j_out j_got j_wire j_lives o_beg o_req o_tb o_left o_sent o_rest o_keep o_at]; rewrite ?app_nil_r; auto.
    destruct sn; [|exfalso; destruct B5 as (_ & B5 & _); apply app_eq_nil in B5 as (B5 & _); congruence]. destruct B5 as (d & r & u & B5 & B6 & B7 & B8 & B9). exists d, r, u. rewrite <- app_assoc. auto.
  - (* to the kernel *) apply app_inv_head in Ex. subst x0. subst cur. rewrite andb_negb_l, app_nil_r. injection Eo1 as ->.
    split; cbn [j_cur j_out j_got j_wire j_lives]; auto. destruct (o_sent o1); [|exfalso; destruct B5 as (B5 & _); apply app_eq_nil in B5 as (B5 & _); congruence].
    destruct B5 as (d & r & u & B5 & B6 & B7 & B8 & B9 & B10 & B11). exists d, r, (u ++ x). rewrite <- app_assoc. repeat (split; [assumption|]). split; [rewrite B8, <- app_assoc; reflexivity|]. split; [rewrite B9, <- app_assoc; reflexivity|]. split; [rewrite B10, <- !app_assoc; reflexivity|exact B11].
  - (* the end *) subst cur. injection Eo1 as ->. rewrite andb_negb_l, !app_nil_r. split; cbn [j_cur j_out j_got j_wire j_lives]; auto.
Qed.
Theorem brought_inv i E : klog i E -> KInv i E.
Proof.
  induction 1 as [|j j1 t w x E R (j' & L & Sm & B) S Ex|j w o E R (j' & L & Sm & B) O1 Ov Oh O2 X]; cbn [i_j i_wire i_test] in *.
  - exists j0. split; [constructor|]. split; [apply same_refl|exact Logic.I].
  - destruct S as [j j1 S|a s bg s0 tb nx g w0 ls y d Ey Gd Lh].
    + destruct (same_step _ _ _ S Sm) as (j1' & S' & Sm' & Hh). assert (Ex' : j_wire j1' = j_wire j' ++ x) by (rewrite (sm_wire _ _ Sm'), (sm_wire _ _ Sm); exact Ex).
      pose proof (ILBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ L S' Ex') as L1. rewrite Hh, (sm_cur _ _ Sm) in L1. exists j1'. cbn [i_j i_wire i_test]. split; [exact L1|]. split; [exact Sm'|].
      destruct (j_cur j1) as [o1|] eqn:Eo1; [|exact Logic.I]. destruct (j_cur j) as [o|] eqn:Eo.
      * destruct B as (nx & g0 & d0 & w0 & W0 & ls & E0 & B). exists nx, g0, d0, w0, W0, ls, E0. rewrite <- Hh. eapply base_step; eauto; [rewrite (sm_cur _ _ Sm); exact Eo|rewrite (sm_cur _ _ Sm'); exact Eo1].
      * pose proof (sm_cur _ _ Sm) as C1. rewrite Eo in C1. pose proof (sm_cur _ _ Sm') as C2. rewrite Eo1 in C2. unfold head_of in L1 |- *. rewrite Eo in L1 |- *. rewrite app_nil_r in L1 |- *. destruct S'; cbn [j_cur j_next j_out j_got j_wire j_lives] in *; try discriminate C1; try discriminate C2; try congruence.
        injection C2 as <-. assert (x = []) as -> by (rewrite <- (app_nil_r w0) in Ex' at 1; apply app_inv_head in Ex'; auto).
        pose proof (gd_none _ _ _ _ (good _ _ _ _ _ _ _ _ _ _ _ _ L) Logic.I) as Pn. unfold pend in Pn. cbn [i_j j_out j_cur] in Pn. rewrite app_nil_r in Pn. subst out.
        exists nx, g, d, w0, w, ls, E. split; cbn [o_beg o_tb o_left o_sent o_rest o_keep j_out j_wire j_lives hund texts map concat app]; rewrite ?app_nil_r; try discriminate; eauto 10.
    + cbn [j_cur j_wire j_next j_got j_lives i_j i_test i_wire] in *. assert (x = []) as -> by (rewrite <- (app_nil_r w0) in Ex at 1; apply app_inv_head in Ex; auto). destruct B as (nx1 & g0 & d0 & w1 & W0 & ls1 & E0 & B).
      pose proof (inv _ _ _ _ _ _ _ _ _ _ (projects _ _ _ _ _ _ _ _ _ _ _ _ L)) as (_ & Iv). cbn [i_j] in Iv. pose proof Sm as [E1 E2 E3 E4 E5 E6 E7]. cbn [j_cur j_next j_out j_over j_got j_wire j_lives] in *. rewrite E1 in Iv.
      destruct (again _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B Iv E1 E2 eq_refl eq_refl Ey Gd Lh) as (j2 & L2 & Sm2). exists j2. unfold head_of. cbn [j_cur i_j i_test i_wire]. rewrite !app_nil_r. split; [exact L2|]. split; [|exact Logic.I].
      destruct Sm2 as [F1 F2 F3 F4 F5 F6 F7]. cbn [j_cur j_next j_out j_over j_got j_wire j_lives] in *. split; cbn [j_cur j_next j_out j_over j_got j_wire j_lives]; try congruence.
      clear - E7 F7. revert F7. generalize (j_lives j2). induction E7 as [|a b l l' (A1 & A2 & A3 & A4) _ IH]; intros m F; inversion F as [|? c ? m' (B1 & B2 & B3 & B4) F']; subst; constructor; [repeat split; congruence|apply IH; assumption].
  - assert (Eo : j_cur j' = Some o) by (rewrite (sm_cur _ _ Sm); exact O1). exists j'. cbn [i_j i_wire i_test]. split; [rewrite <- (same_now _ _ Sm); eapply ILHundred; eauto; rewrite (sm_over _ _ Sm); exact Ov|]. split; [exact Sm|]. rewrite O1 in *.
    destruct B as (nx & g0 & d0 & w0 & W0 & ls & E0 & [B0 B1 B2 B3 B4 B5]). exists nx, g0, d0, w0, W0, ls, E0. rewrite O2 in B5. destruct B5 as (B5 & B6 & B7 & B8 & B9). split; auto. rewrite O2.
    cbn [hund texts map concat] in B8, B9 |- *. rewrite app_nil_r in B8, B9. subst W0 E0. split; [exact B5|]. split; [exact B6|]. split; [exact B7|]. cbn [t_txt]. rewrite app_nil_r. split; [reflexivity|]. do 3 f_equal.
    rewrite <- (same_now _ _ Sm). unfold now. rewrite Eo. destruct (o_left o); [rewrite B3; reflexivity|]. destruct B3 as (s0 & _ & ->). rewrite length_app, Nat.add_1_r. reflexivity.
Qed.
(** ** The run beside *)
Theorem brought i E : klog i E -> exists j', Ilog (I j' (i_test i) (i_wire i)) E /\ Same (i_j i) j'.
Proof. intros R. destruct (brought_inv i E R) as (j' & L & S & _). eauto. Qed.
End RUN.
