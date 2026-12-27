(** * IV620, IV629: two runs under HCC v1

    The runs of [NgxToClientWit], two equal POSTs over both hops, with every
    premise of [HccLife] at once.

    - [judged_safe]: nginx answers both, HAProxy relays both, the client
      reads both.  All views are the same one, [seen2]: code 200, POST,
      final, two octets of content, connection kept.  The verdict is
      [HCCv1.Safe];
      The contents are parameters, equal or not, and the views are the same:
      the views of HCC v1 do not contain the content (IV-F156);
    - [judged_gap]: nginx answers the first only, and HAProxy answers the
      second itself.  Nothing is wrong and nothing is invented: the view of
      HAProxy's own answer stays unknown, and the verdict is [HCCv1.Gap],
      neither [Safe] nor [Viol].

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5.
From FvHttp Require HCCv1 SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation qs := [q_post; q_post].
Definition cxh := SNTarget.cxh.
Lemma post_dom : Dom cxh q_post. Proof. split; vm_compute; reflexivity. Qed.

(** One text, one meaning. *)
Lemma same_text ka ka' m k k' : nresp_ok k -> nresp_ok k' -> bytes_eqb m s_CONNECT = false -> hap_text ka (nr_why k) (value_of m k) = hap_text ka' (nr_why k') (value_of m k') ->
  nr_code k = nr_code k' /\ ngx_body m k = ngx_body m k' /\ ka = ka'.
Proof.
  intros O O' Nc E. destruct (put_client ka m (nr_why k) _ (value_out m k O) (no_why _ O) (value_fits m k O) Nc false []) as (c & R). destruct (put_client ka' m (nr_why k') _ (value_out m k' O') (no_why _ O') (value_fits m k' O') Nc false []) as (c' & R'). rewrite <- E in R'.
  apply spec_resp_complete in R as (r & d & S & (_ & Sc & _ & Sf & Sb & _)). apply spec_resp_complete in R' as (r' & d' & S' & (_ & Sc' & _ & Sf' & Sb' & _)). rewrite S in S'. injection S' as <- _.
  cbn [rsp_status rsp_fields rsp_body value_of rp_code rp_body] in *. split; [congruence|]. split; [congruence|]. pose proof (Client.persistent_sim 1 _ _ Sf) as P. pose proof (Client.persistent_sim 1 _ _ Sf') as P'. rewrite (put_persistent ka m k O) in P. rewrite (put_persistent ka' m k' O') in P'. congruence.
Qed.
Lemma rokc_eq a b : rfullc a -> rfullc b -> rokc a b -> a = b.
Proof.
  destruct a as [[a1|] [a2|] [a3|] [a4|] [a5|]], b as [[b1|] [b2|] [b3|] [b4|] [b5|]]; intros (F1 & F2 & F3 & F4 & F5) (G1 & G2 & G3 & G4 & G5) (E1 & E2 & E3 & E4 & E5); cbn in *; try congruence.
  rewrite (E1 _ _ eq_refl eq_refl), (E2 _ _ eq_refl eq_refl), (E3 _ _ eq_refl eq_refl), (E4 _ _ eq_refl eq_refl), (E5 _ _ eq_refl eq_refl). reflexivity.
Qed.

(** The view of every response here. *)
Definition seen2 : rview := resp_view 200 (Some m_post) hi false.
Lemma seen2_of x : hi_or_ho x -> resp_view 200 (Some m_post) x false = seen2. Proof. intros [->| ->]; reflexivity. Qed.

(** ** The premises, from a run of HAProxy with both messages sent *)
Local Abbreviation HOPS := (Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls2 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs []).
Lemma setup f y g c : Front q_post h_post f -> yrun code unit f y -> b_sent (x_back (y_x y)) = t_post ++ t_post -> b_log (x_back (y_x y)) = [(phi0, h_post); (phi0, h_post)] ->
  exists B t ds o e2, HOPS B t /\ t_front unit t = f /\ y_x y = t_mid unit t /\ NgxReads.Holds unit t ds /\ length ds = 2 /\ (forall i, i < 2 -> exists d, nth_error ds i = Some d /\ req_method d = m_post) /\
    Sees unit qs [] t 2 [] ds o e2 /\ ip o = None /\ ip (up e2) = None /\ ig o = cl_ig y /\ ic o = cl_ic c y /\ ig (up e2) = up_ig g /\ ic (up e2) = up_ic y /\ fr e2 = rel y /\ 2 <= length (b_log (x_back (t_mid unit t))).
Proof.
  intros F R Es El. destruct run2 as (e & T & Rp & G). pose proof (run_x code unit f y R) as X. pose proof F as [F1 F2 F3 F4 F5 F6 _ _].
  set (B := ser q_post ++ firstn 9 (ser q_post)). set (t := mkHops unit f (y_x y) (t_post ++ t_post) e kept2).
  assert (W : HOPS B t).
  { split; cbn [t_front t_mid t_rcv t_ngx t_kept t]; try assumption.
    + repeat constructor; try discriminate; vm_compute; reflexivity.
    + rewrite F2. reflexivity.
    + le_c.
    + exists []. rewrite app_nil_r. exact Es.
    + unfold sent_texts. cbn [t_mid t]. rewrite El. unfold NgxHF.Short. vm_compute. discriminate. }
  pose proof (fun x X => proj1 (ok2 x X)) as K1. pose proof (fun x X => proj2 (ok2 x X)) as K2. assert (Hcap : (Z.of_nat 1024 <= 2147483647)%Z) by lia.
  destruct (sees_any unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W 2 [] (IObs None [] None (cl_ig y) (cl_ic c y)) (IObs None [] None (up_ig g) (up_ic y)) (rel y) ltac:(constructor))
    as (ds & o & e2 & Se & Fr & I1 & G1 & C1 & I2 & G2 & C2). cbn [ip ig ic] in *. pose proof (se_holds _ _ _ _ _ _ _ _ _ Se) as Hd.
  assert (Ld : length ds = 2) by (destruct Hd as (Ld & _); rewrite (proj1 (ngx_texts unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W)) in Ld; exact Ld).
  exists B, t, ds, o, e2. repeat (split; [first [assumption|reflexivity]|]). split.
  { intros i Li. destruct (nth_error ds i) as [d|] eqn:Ed; [|apply nth_error_None in Ed; lia]. exists d. split; [reflexivity|].
    destruct (log_method unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W ds i d (phi0, h_post) Hd Ed) as (M & _); [cbn [t t_mid]; rewrite El; destruct i as [|[|i]]; [reflexivity|reflexivity|lia]|]. rewrite <- M. reflexivity. }
  repeat (split; [assumption|]). cbn [t t_mid]. rewrite El. exact (le_n 2).
Qed.
Lemma answers_hh ds i x : (forall i, i < 2 -> exists d, nth_error ds i = Some d /\ req_method d = m_post) -> i < 2 -> hi_or_ho x -> answers_of ds i (said x).
Proof. intros Po Li Hx. destruct (Po i Li) as (d & Ed & Md). exists d, (reply x). rewrite Md. split; [exact Ed|split; [exact (hh_ok x Hx)|reflexivity]]. Qed.
Lemma said_two x : hi_or_ho x -> said x = N1 \/ said x = N2. Proof. intros [->| ->]; [left|right]; vm_compute; reflexivity. Qed.

(** ** Both relayed *)
Section VIEWS.
Variables (B : HapOct.octs) (t : hops unit) (y : yst) (z : bytes) (n : nst) (ds : list request) (o : @iobs request) (e2 : @hop2 request) (c : nat).
Hypotheses (W : HOPS B t) (Rz : zrun code unit (t_front unit t) y z) (Ey : y_x y = t_mid unit t) (Hd : NgxReads.Holds unit t ds) (Rn : nrun ngx (length ds) (answers_of ds) n) (Wi : Wire n y).
Hypotheses (Se : Sees unit qs [] t 2 [] ds o e2) (Lj : 2 <= length (b_log (x_back (t_mid unit t)))) (Po : forall i, i < 2 -> exists d, nth_error ds i = Some d /\ req_method d = m_post).
(** The view of a response by nginx, and by HAProxy, from its text. *)
Lemma ngx_seen i x v : i < 2 -> hi_or_ho x -> NgxView ds i (said x) v -> v = seen2.
Proof.
  intros Li Hx (d & r & Ed & Ok & Et & ->). destruct (Po i Li) as (d' & Ed' & Md). rewrite Ed in Ed'. injection Ed' as <-. rewrite Md in *. unfold said in Et.
  destruct (reads1_same _ _ _ _ _ _ _ _ _ (ngx_reads true m_post r [] Ok eq_refl) (ngx_reads true m_post (reply x) [] (hh_ok x Hx) eq_refl) ltac:(rewrite !app_nil_r; symmetry; exact Et)) as (_ & _ & E). unfold value_of in E. injection E as Ec _ Eb Ek.
  rewrite Ec, Eb, Ek. exact (seen2_of x Hx).
Qed.
Lemma put_seen i w m r x v : nth_error (y_wr y) i = Some w -> wr_from w = Some (m, r) -> hi_or_ho x -> HapRespOut.at_place z (wr_at w) = back x -> PutView y z (ir o) w v -> v = seen2.
Proof.
  intros Ex Ef Hx At Pv. assert (Hcap : (Z.of_nat 1024 <= 2147483647)%Z) by lia.
  destruct (put_view unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) (fun x X => proj1 (ok2 x X)) (fun x X => proj2 (ok2 x X)) NgxHFWitness.calls qs [] B t W y z n ds Rz Ey Hd Rn Wi 2 [] o e2 Se i w m r v Ex Ef Pv) as (q & d & k & ka & Eq & _ & _ & Nc & Ok & -> & At' & ->).
  assert (Mq : req_method q = m_post) by (destruct i as [|[|[|i]]]; try discriminate Eq; injection Eq as <-; reflexivity). rewrite Mq in *. rewrite At in At'. unfold back in At'.
  destruct (same_text true ka m_post (reply x) k (hh_ok x Hx) Ok eq_refl At') as (E1 & E2 & E3). rewrite <- E1, <- E2, <- E3. exact (seen2_of x Hx).
Qed.
End VIEWS.
Lemma open_last l : Forall (fun v => rclose v <> Some true) l -> Last_only rclose l.
Proof. intros F i r E Q. rewrite Forall_forall in F. destruct (F r (nth_error_In _ _ E) Q). Qed.
Lemma cut_text (a b : bytes) : HapRespOut.at_place (a ++ b) (0, length a) = a /\ HapRespOut.at_place (a ++ b) (length a, length a + length b) = b.
Proof.
  unfold HapRespOut.at_place. cbn [fst snd skipn]. rewrite Nat.sub_0_r, List.firstn_app, Nat.sub_diag, List.firstn_all, List.firstn_O, app_nil_r. split; [reflexivity|]. rewrite List.skipn_app, List.skipn_all, Nat.sub_diag. cbn [app skipn]. apply List.firstn_all2. lia.
Qed.
Lemma two_views {S : Type} (P : nat -> S -> rview -> Prop) a b vl v : Seen P [a; b] vl -> (forall w, P 0 a w -> w = v) -> (forall w, P 1 b w -> w = v) -> vl = [v; v].
Proof. intros (L & A) H0 H1. destruct vl as [|v0 [|v1 [|? ?]]]; try discriminate L. rewrite (H0 v0 (A 0 a v0 eq_refl eq_refl)), (H1 v1 (A 1 b v1 eq_refl eq_refl)). reflexivity. Qed.

Lemma agree_eqs pl c W Rv i s a b : Agree rokc (views_of pl c W Rv) -> nth_error W i = Some a -> nth_error (firstn c pl) i = Some s -> nth_error Rv i = Some b -> rfullc a -> rfullc b -> b = a.
Proof.
  intros A Ea Es Eb Fa Fb. symmetry. apply (rokc_eq a b Fa Fb). apply (A s); cbn [views_of fst snd]; apply (nth_error_In _ i); rewrite nth_combine; [rewrite (cut_nth pl c i s Es), Ea|rewrite Es, Eb]; reflexivity.
Qed.

Theorem judged_safe x1 x2 : hi_or_ho x1 -> hi_or_ho x2 -> exists B t y n ds o e2, HOPS B t /\
  zrun code unit (t_front unit t) y (back x1 ++ back x2) /\ y_x y = t_mid unit t /\ NgxReads.Holds unit t ds /\ nrun ngx (length ds) (answers_of ds) n /\ Wire n y /\ made n = [(0, said x1); (1, said x2)] /\
  Sees unit qs [] t 2 [] ds o e2 /\ SeesNgx y n o e2 2 /\
  Seen (NgxView ds) (map snd (made n)) [seen2; seen2] /\ Seen (fun _ => PutView y (back x1 ++ back x2) (ir o)) (y_wr y) [seen2; seen2] /\ Seen (CliView qs (back x1 ++ back x2)) (firstn 2 (map wr_at (y_wr y))) [seen2; seen2] /\
  map (rd_view y) (y_rd y) = [seen2; seen2] /\ HCCv1.Safe (hcc_obs y n o e2 2 cxh [seen2; seen2] [seen2; seen2] [seen2; seen2]) /\
  forall eof, ic o = taken_as (cl_run eof (back x1 ++ back x2) (map req_method qs) 0).
Proof.
  intros H1 H2. destruct front_post as (f & F). destruct (front_run x1 x2 f H1 H2 (fr_one _ _ _ F) (fr_two _ _ _ F)) as (y & Z & Es & El & Ei & Ew & Ea & Er & Lr & _). pose proof (z_run _ _ _ _ _ Z) as R.
  destruct (setup f y [(0, said x1); (1, said x2)] 2 F R Es El) as (B & t & ds & o & e2 & W & <- & Ey & Hd & Ld & Po & Se & I1 & I2 & G1 & C1 & G2 & C2 & Fr & Lj).
  destruct (two_made (answers_of ds) (said x1) (said x2) (said_two x1 H1) (said_two x2 H2) (answers_hh ds 0 x1 Po ltac:(lia) H1) (answers_hh ds 1 x2 Po ltac:(lia) H2)) as (n & Rn & _ & _ & _ & En & Mn). rewrite <- Ld in Rn.
  assert (Wi : Wire n y) by (exists []; rewrite En, Ei, app_nil_r; reflexivity). assert (Sn : SeesNgx y n o e2 2) by (split; rewrite ?Mn; assumption).
  pose proof (fun x X => proj1 (ok2 x X)) as K1'. pose proof (fun x X => proj2 (ok2 x X)) as K2'. assert (Hcap : (Z.of_nat 1024 <= 2147483647)%Z) by lia. set (z := back x1 ++ back x2) in *.
  assert (Dq : Forall (Dom cxh) qs) by (repeat constructor; exact post_dom).
  assert (Ar : forall i p, nth_error (firstn 2 (map wr_at (y_wr y))) i = Some p -> snd p <= length z) by (intros i p; rewrite Ew; unfold z; rewrite length_app; generalize (length (back x1)) as a, (length (back x2)) as b; clear; intros a b; destruct i as [|[|[|i]]]; intros E; try discriminate E; injection E as <-; cbn [snd]; lia).
  assert (Al : forall i x, i < 2 -> nth_error (y_wr y) i = Some x -> wr_from x <> None) by (intros i x _ Ex; apply (map_nth_error (fun w => match wr_from w with Some _ => true | None => false end)) in Ex; rewrite Ea in Ex; destruct (wr_from x); [discriminate|destruct i as [|[|[|i]]]; discriminate Ex]).
  destruct (views_exist unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs [] B t W y z n ds Z Ey Hd Rn Wi o 2 z [] (eq_sym (app_nil_r z)) Ar Al) as (Wu & Wc & Rc & Vu & Vc & Vr).
  assert (Eu : Wu = [seen2; seen2]) by (rewrite Mn in Vu; cbn [map snd] in Vu; apply (two_views _ _ _ _ _ Vu); intros v; [exact (ngx_seen ds Po 0 x1 v ltac:(lia) H1)|exact (ngx_seen ds Po 1 x2 v ltac:(lia) H2)]).
  assert (Ec : Wc = [seen2; seen2]).
  { pose proof (map_nth_error wr_at) as Mw. destruct (y_wr y) as [|w1 [|w2 [|w3 l]]] eqn:Eq; try discriminate Ew. injection Ew as E1 E2. apply (two_views _ _ _ _ _ Vc); intros v Pv.
    - destruct (wr_from w1) as [(m, r)|] eqn:Ef; [|cbn in Ea; rewrite Ef in Ea; discriminate Ea]. eapply (put_seen B t y z n ds o e2 W Z Ey Hd Rn Wi Se Lj 0 w1 m r x1 v); [rewrite Eq; reflexivity|exact Ef|exact H1|rewrite E1; exact (proj1 (cut_text _ _))|exact Pv].
    - destruct (wr_from w2) as [(m, r)|] eqn:Ef; [|cbn in Ea; rewrite Ef in Ea; destruct (wr_from w1); discriminate Ea]. eapply (put_seen B t y z n ds o e2 W Z Ey Hd Rn Wi Se Lj 1 w2 m r x2 v); [rewrite Eq; reflexivity|exact Ef|exact H2|rewrite E2; exact (proj2 (cut_text _ _))|exact Pv]. }
  subst Wu Wc.
  assert (Pl : nth_error (firstn 2 (map wr_at (y_wr y))) 0 = Some (0, length (back x1)) /\ nth_error (firstn 2 (map wr_at (y_wr y))) 1 = Some (length (back x1), length (back x1) + length (back x2))) by (rewrite Ew; split; reflexivity).
  assert (Lo : Last_only rclose [seen2; seen2]) by (apply open_last; repeat constructor; discriminate). assert (Io : IpOK o) by (intros sp E; congruence). assert (Iu : IpOK (up e2)) by (intros sp E; congruence).
  assert (Er2 : Rc = [seen2; seen2]).
  { pose proof (agree_client unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs [] B t W y z n ds Z Ey Hd Rn Wi 2 [] o e2 2 Se (le_n 2) Lj z [] [seen2; seen2] Rc (eq_sym (app_nil_r z)) Ar Vc Vr) as Ag.
    apply (two_views (fun i p v => CliView qs z i p v /\ nth_error Rc i = Some v) (0, length (back x1)) (length (back x1), length (back x1) + length (back x2)) Rc).
    - destruct Vr as (Lv & Av). rewrite Ew in Lv, Av. split; [exact Lv|]. intros i p v E N. split; [exact (Av i p v E N)|exact N].
    - intros v ((q & eof & r & rest & cl & _ & _ & Ev) & N). apply (agree_eqs _ _ _ _ 0 _ seen2 v Ag eq_refl (proj1 Pl) N); [|rewrite Ev]; apply resp_view_full.
    - intros v ((q & eof & r & rest & cl & _ & _ & Ev) & N). apply (agree_eqs _ _ _ _ 1 _ seen2 v Ag eq_refl (proj2 Pl) N); [|rewrite Ev]; apply resp_view_full. }
  subst Rc. exists B, t, y, n, ds, o, e2. repeat (split; [assumption|]). split.
  - pose proof (agree_up unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs [] B t W y z n ds Z Ey Hd Rn Wi 2 [] o e2 2 Se (le_n 2) Lj Sn [seen2; seen2] Vu) as Ag.
    assert (At : forall i x, nth_error (y_rd y) i = Some x -> rd_view y x = seen2).
    { intros i x Ex. assert (Li : i < 2) by (rewrite <- Lr; apply nth_error_Some; congruence). destruct (rd_at_log unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs [] B t W y z n ds Z Ey Hd Rn Wi 2 (le_n 2) Lj i x Ex) as (_ & d & _ & _ & _ & _ & Ev & _).
      rewrite Lr, Mn in Ag. destruct (nth_error (places (map snd [(0, said x1); (1, said x2)])) i) as [s|] eqn:Esp; [|apply nth_error_None in Esp; rewrite places_len in Esp; cbn in Esp; lia].
      apply (agree_eqs _ _ _ _ i s seen2 (rd_view y x) Ag); [destruct i as [|[|i]]; [reflexivity|reflexivity|lia]|rewrite nth_error_firstn; apply Nat.ltb_lt in Li; rewrite Li; exact Esp|exact (map_nth_error _ _ _ Ex)|apply resp_view_full|rewrite Ev; apply resp_view_full]. }
    destruct (y_rd y) as [|r1 [|r2 [|? ?]]] eqn:Eq; try discriminate Lr. cbn [map]. rewrite (At 0 r1 eq_refl), (At 1 r2 eq_refl). reflexivity.
  - split; [|intros eof; apply (client_stops unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs [] B t W y z n ds Z Ey Hd Rn Wi 2 [] o e2 2 Se (le_n 2) Lj Sn z [] _ (eq_sym (app_nil_r z)) Ar Vc eof); [rewrite <- (length_map wr_at), Ew; exact (le_n 2)|exact Al|exact Lo]].
    apply (hcc_safe unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs [] B t W y z n ds Z Ey Hd Rn Wi 2 [] o e2 2 Se (le_n 2) Lj Sn cxh Dq z [] _ _ _ (eq_sym (app_nil_r z)) Ar Vu Vc Vr Lo Lo Io Iu).
    + rewrite I1. apply fits_none.
    + rewrite I2. apply fits_none.
    + unfold All_relayed. apply Forall_forall. intros x I. apply In_nth_error in I as (i & Ex). apply (Al i x); [|exact Ex]. assert (L : i < length (map wr_at (y_wr y))) by (rewrite length_map; apply nth_error_Some; congruence). rewrite Ew in L. exact L.
    + constructor.
Qed.


(** ** The second answered by HAProxy itself *)
(** Any octets: this model does not look into HAProxy's own answers. *)
Definition own40 : bytes := repeat SP 40.
Lemma own_run x f : hi_or_ho x -> Decided unit f 0 h_post -> Decided unit f 1 h_post -> exists y, zrun code unit f y (back x ++ own40) /\
  b_sent (x_back (y_x y)) = t_post ++ t_post /\ b_log (x_back (y_x y)) = [(phi0, h_post); (phi0, h_post)] /\ y_in y = said x /\
  map wr_at (y_wr y) = [(0, length (back x)); (length (back x), length (back x) + 40)] /\ map (fun w => match wr_from w with Some _ => true | None => false end) (y_wr y) = [true; false] /\ rel y = [((0, 0), 0)] /\ length (y_rd y) = 1.
Proof.
  intros H1 D0 D1.
  destruct (ygo code ys0 (seg1 x)) as [s1|] eqn:E1; [|exfalso; destruct H1 as [->| ->]; vm_compute in E1; discriminate E1].
  assert (Z1 : zrun code unit f s1 []) by (apply (zquiet unit f (seg1 x) ys0 s1 [] (Z0 _ _ _) E1); [split; [exact D0|exact I]|reflexivity]).
  destruct (ydo code s1 (CPut (length (back x)))) as [s2|] eqn:E2; [|exfalso; destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; discriminate E2].
  assert (Z2 : zrun code unit f s2 (back x)).
  { refine (zput unit f s1 s2 [] 7 0 (value_of m_post (reply x)) true (nr_why (reply x)) Z1 _ _ (value_out _ _ (hh_ok x H1)) _ E2); clear Z1 E2; destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; try (vm_compute; reflexivity); do 4 eexists; (split; [reflexivity|vm_compute; reflexivity]). }
  destruct (ygo code s2 ([CBack KDetach; CNext] ++ ask 5)) as [s3|] eqn:E3; [|exfalso; destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; discriminate E3].
  assert (Z3 : zrun code unit f s3 (back x)).
  { apply (zquiet unit f ([CBack KDetach; CNext] ++ ask 5) s2 s3 _ Z2 E3); [|reflexivity]. assert (G : x_got (y_x s2) = 1) by (clear - H1 E1 E2; destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; reflexivity). rewrite G. split; [exact D1|exact I]. }
  destruct (ydo code s3 (COwn 40)) as [y|] eqn:E4; [|exfalso; destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; injection E3 as <-; vm_compute in E4; discriminate E4].
  exists y. split.
  - apply (ZS _ _ _ s3 (back x) y own40 Z3 (ydo_step _ _ _ _ _ _ E4 I)); clear Z1 Z2 Z3; destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; injection E3 as <-; vm_compute in E4; injection E4 as <-;
      try (vm_compute; reflexivity); intros w m r X F; cbn [y_wr] in X; injection X as <-; discriminate F.
  - clear Z1 Z2 Z3. destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; injection E3 as <-; vm_compute in E4; injection E4 as <-; repeat split; vm_compute; reflexivity.
Qed.
Lemma one_made (T : nat -> bytes -> Prop) a : a = N1 \/ a = N2 -> T 0 a -> exists n, nrun ngx 2 T n /\ n_acc n = [7; 5] /\ n_wire n = a /\ made n = [(0, a)].
Proof.
  intros Ha Ta. destruct (ngo ngx 2 ns0 (serve 7 0 a ++ [GNew 5; GHand; GBody])) as [n|] eqn:E.
  - exists n. split; [apply (ngo_run ngx 2 T _ ns0 n (NR0 _ _ _) E); apply Forall_app; split; [apply served_of; assumption|repeat constructor]|].
    clear Ta. destruct Ha as [->| ->]; vm_compute in E; injection E as <-; repeat split; vm_compute; reflexivity.
  - exfalso. clear Ta. destruct Ha as [->| ->]; vm_compute in E; discriminate E.
Qed.

Theorem judged_gap x : hi_or_ho x -> exists B t y n ds o e2 Rc, HOPS B t /\
  zrun code unit (t_front unit t) y (back x ++ own40) /\ y_x y = t_mid unit t /\ NgxReads.Holds unit t ds /\ nrun ngx (length ds) (answers_of ds) n /\ Wire n y /\ made n = [(0, said x)] /\ length (n_acc n) = 2 /\
  Sees unit qs [] t 2 [] ds o e2 /\ SeesNgx y n o e2 1 /\
  Seen (NgxView ds) (map snd (made n)) [seen2] /\ Seen (fun _ => PutView y (back x ++ own40) (ir o)) (y_wr y) [seen2; no_view] /\ Seen (CliView qs (back x ++ own40)) (firstn 1 (map wr_at (y_wr y))) Rc /\
  HCCv1.Gap (hcc_obs y n o e2 1 cxh [seen2] [seen2; no_view] Rc) /\ ~ HCCv1.Safe (hcc_obs y n o e2 1 cxh [seen2] [seen2; no_view] Rc) /\ ~ HCCv1.Viol (hcc_obs y n o e2 1 cxh [seen2] [seen2; no_view] Rc).
Proof.
  intros Hx. destruct front_post as (f & F). destruct (own_run x f Hx (fr_one _ _ _ F) (fr_two _ _ _ F)) as (y & Z & Es & El & Ei & Ew & Ea & Er & Lr). pose proof (z_run _ _ _ _ _ Z) as R.
  destruct (setup f y [(0, said x)] 1 F R Es El) as (B & t & ds & o & e2 & W & <- & Ey & Hd & Ld & Po & Se & I1 & I2 & G1 & C1 & G2 & C2 & Fr & Lj).
  destruct (one_made (answers_of ds) (said x) (said_two x Hx) (answers_hh ds 0 x Po ltac:(lia) Hx)) as (n & Rn & Ac & En & Mn). rewrite <- Ld in Rn.
  assert (Wi : Wire n y) by (exists []; rewrite En, Ei, app_nil_r; reflexivity). assert (Sn : SeesNgx y n o e2 1) by (split; rewrite ?Mn; assumption).
  pose proof (fun x X => proj1 (ok2 x X)) as K1'. pose proof (fun x X => proj2 (ok2 x X)) as K2'. assert (Hcap : (Z.of_nat 1024 <= 2147483647)%Z) by lia. set (z := back x ++ own40) in *.
  assert (Dq : Forall (Dom cxh) qs) by (repeat constructor; exact post_dom).
  assert (Ar : forall i p, nth_error (firstn 1 (map wr_at (y_wr y))) i = Some p -> snd p <= length z) by (intros i p; rewrite Ew; unfold z; rewrite length_app; generalize (length (back x)) as a, (length own40) as b; clear; intros a b; destruct i as [|[|i]]; intros E; try discriminate E; injection E as <-; cbn [snd]; lia).
  assert (Two : exists w1 w2 m r, y_wr y = [w1; w2] /\ wr_at w1 = (0, length (back x)) /\ wr_from w1 = Some (m, r) /\ wr_from w2 = None).
  { destruct (y_wr y) as [|w1 [|w2 [|w3 l]]]; try discriminate Ew. cbn [map] in Ew, Ea. exists w1, w2. destruct (wr_from w1) as [(m, r)|]; [|discriminate Ea]. destruct (wr_from w2); [discriminate Ea|]. exists m, r. repeat split. pose proof (f_equal (@hd_error _) Ew) as Q. cbn [hd_error] in Q. injection Q as Q. exact Q. }
  destruct Two as (w1 & w2 & m & r & Eq & A1 & Ef1 & Ef2).
  assert (Al : forall i x, i < 1 -> nth_error (y_wr y) i = Some x -> wr_from x <> None) by (intros i x' Li Ex; rewrite Eq in Ex; destruct i; [injection Ex as <-; congruence|lia]).
  destruct (views_exist unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs [] B t W y z n ds Z Ey Hd Rn Wi o 1 z [] (eq_sym (app_nil_r z)) Ar Al) as (Wu & Wc & Rc & Vu & Vc & Vr).
  assert (Eu : Wu = [seen2]).
  { rewrite Mn in Vu. cbn [map snd] in Vu. destruct Vu as (Lv & Av). destruct Wu as [|v [|? ?]]; try discriminate Lv. rewrite (ngx_seen ds Po 0 x v ltac:(lia) Hx (Av 0 _ v eq_refl eq_refl)). reflexivity. }
  assert (Ec : Wc = [seen2; no_view]).
  { pose proof Vc as (Lv & Av). rewrite Eq in Lv, Av. destruct Wc as [|v0 [|v1 [|? ?]]]; try discriminate Lv. pose proof (Av 0 w1 v0 eq_refl eq_refl) as P0. pose proof (Av 1 w2 v1 eq_refl eq_refl) as P1. unfold PutView in P1. rewrite Ef2 in P1. subst v1.
    rewrite (put_seen B t y z n ds o e2 W Z Ey Hd Rn Wi Se Lj 0 w1 m r x v0 ltac:(rewrite Eq; reflexivity) Ef1 Hx ltac:(rewrite A1; exact (proj1 (cut_text _ _))) P0). reflexivity. }
  subst Wu Wc.
  assert (Lu : Last_only rclose [seen2]) by (apply open_last; repeat constructor; discriminate). assert (Lc : Last_only rclose [seen2; no_view]) by (apply open_last; repeat constructor; discriminate).
  assert (Io : IpOK o) by (intros sp E; congruence). assert (Iu : IpOK (up e2)) by (intros sp E; congruence).
  assert (Gp : HCCv1.Gap (hcc_obs y n o e2 1 cxh [seen2] [seen2; no_view] Rc)).
  { apply (hcc_gap unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs [] B t W y z n ds Z Ey Hd Rn Wi 2 [] o e2 1 Se (le_n 2) Lj Sn cxh Dq z [] _ _ _ (eq_sym (app_nil_r z)) Ar Vu Vc Vr Lu Lc Io Iu).
    - rewrite I1. apply fits_none.
    - rewrite I2. apply fits_none.
    - intros (A & _). unfold All_relayed in A. rewrite Eq in A. rewrite Forall_forall in A. exact (A w2 (or_intror (or_introl eq_refl)) Ef2). }
  destruct (HCCv1.verdicts_disjoint (hcc_obs y n o e2 1 cxh [seen2] [seen2; no_view] Rc)) as (_ & NS & NV & _).
  exists B, t, y, n, ds, o, e2, Rc. repeat (split; [assumption|]). split; [rewrite Ac; reflexivity|]. repeat (split; [assumption|]). split; [intros S; exact (NS (conj S Gp))|intros V; exact (NV (conj V Gp))].
Qed.
