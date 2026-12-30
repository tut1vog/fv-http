(** * IV1228 (file PairSmall): DELTA's two exchanges, with a bound on each state

    The execution is the one of DELTA23, [PairTwo.two_exchanges].  To put a
    client of its own before it ([ClientRun]), one thing more is needed that
    is not in what [PairTwo] says of it: in each state the proxy counts the
    rest of a body within 63 bits ([NgxReadsAs.Small]).

    - [NS]: the steps of the proxy between its two sides leave that as it is;
    - [two_small]: the execution of [two_exchanges], each step with the bound.
      Its proof is the one there, with the lemmas of this file for those of
      [PairTwo] of the same names.
    No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer FwdSer Pair.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyNormal.
From DMJoint Require RoleRun NgxReadsAs ReqMade ReqAgree RespAgree ReuseAgree PassOn.
From DMJoint Require Import PairRun PairTwo.
Import ListNotations.

Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation Small := NgxReadsAs.Small.

Module NS.
Import DMNgxProxy.NgxProxy.
Local Abbreviation length := List.length.
Section STEPS.
Variables (cd : code) (host : list Z).
(** A step, and the bound goes with it. *)
Definition nstep (p p' : pst) : Prop := X.pstep cd host p p' /\ (Small (p_n p) -> Small (p_n p')).
Lemma answer_small h b u n n' : answer h b u n n' -> Small n -> Small n'.
Proof. intros A S. destruct A. intros o0 c1 E0 L Ph. injection E0 as <-. exact (S _ c1 eq_refl L Ph). Qed.
Lemma piece_small x u n n' : piece x u n n' -> Small n -> Small n'.
Proof. intros A S. destruct A. intros o0 c1 E0 L Ph. injection E0 as <-. exact (S _ c1 eq_refl L Ph). Qed.
Lemma PStart n cs sr o x : s_shut n = false -> s_cur n = Some o -> o_hand o = true -> o_left o = false -> o_sent o = false -> k_call (s_ctl n) = Back Processed -> up_text host o x ->
    nstep (P n cs None sr) (P n cs (Some (Tx (now n) x 0 TWait)) sr).
Proof. intros; split; [eapply X.PStart; eassumption|]; exact (fun S => S). Qed.
Lemma PConnect n cs sr no x : nstep (P n cs (Some (Tx no x 0 TWait)) sr) (P n (cs ++ [asks uc0 no x]) (Some (Tx no x 0 (THead (length cs) false))) sr).
Proof. intros; split; [eapply X.PConnect; eassumption|]; exact (fun S => S). Qed.
Lemma PReuse n cs sr no x k u : nth_error cs k = Some u -> u_open u = true -> there u = [] ->
    nstep (P n cs (Some (Tx no x 0 TWait)) sr) (P n (setn k (asks u no x) cs) (Some (Tx no x 0 (THead k true))) sr).
Proof. intros; split; [eapply X.PReuse; eassumption|]; exact (fun S => S). Qed.
Lemma PWrite n cs sr no x p ph k u y : tx_on (Some (Tx no x p ph)) = Some k -> nth_error cs k = Some u -> u_open u = true -> y <> [] -> starts y (skipn p x) ->
    nstep (P n cs (Some (Tx no x p ph)) sr) (P n (setn k (Uc (u_got u) (u_used u) (u_wire u ++ y) true (u_att u) (u_rd u)) cs) (Some (Tx no x (p + length y) ph)) sr).
Proof. intros; split; [eapply X.PWrite; eassumption|]; exact (fun S => S). Qed.
Lemma PRecv n cs sr t k u y : tx_on t = Some k -> nth_error cs k = Some u -> u_open u = true -> y <> [] ->
    nstep (P n cs t sr) (P n (setn k (Uc (u_got u ++ y) (u_used u) (u_wire u) true (u_att u) (u_rd u)) cs) t sr).
Proof. intros; split; [eapply X.PRecv; eassumption|]; exact (fun S => S). Qed.
Lemma PHead n n' cs sr no x p k ca u h d m o l c fr mk pre mid post : nth_error cs k = Some u -> read_head (there u) = Some h -> uh_code h <> 103%Z -> uh_code h <> 101%Z -> decide_head h = Some d ->
    s_cur n = Some o -> Meth (o_c o) m -> LineShown (c_rq (o_c o)) l -> down_code (is_head m) (uh_code h) (lo_version l) d = (c, fr, mk) -> (mk = true -> o_keep o = false) ->
    Forall (relayed (uh_fs h)) (pre ++ mid ++ post) -> let f := up_frame (is_head m) (uh_code h) d in answer (down_head h pre fr mid post (o_keep o)) [] (negb (over f)) n n' ->
    nstep (P n cs (Some (Tx no x p (THead k ca))) sr)
      (P n' (setn k (reads u (uh_len h) (u_rd u ++ [Rd (u_used u) (if over f then Some (u_used u + uh_len h) else None) true (pred (length (u_att u)))])) cs)
        (Some (Tx no x p (if over f then TDone k (de_close d) else TBody k f c (de_close d)))) (sr ++ [(length (s_resp n), Some (k, length (u_rd u)))])).
Proof. intros; split; [eapply X.PHead; eassumption|]; match goal with A : answer _ _ _ _ _ |- _ => exact (answer_small _ _ _ _ _ A) end. Qed.
Lemma PData n n' cs sr no x p k f c cl u m y f' : nth_error cs k = Some u -> eat f (there u) m y f' ->
    (let z := dress c y ++ (if over f' then closing c else []) in if over f' then piece z Whole n n' else (z = [] /\ n' = n) \/ (z <> [] /\ piece z Open n n')) ->
    nstep (P n cs (Some (Tx no x p (TBody k f c cl))) sr)
      (P n' (setn k (reads u m (if over f' then fin_at (u_rd u) (u_used u + m) else u_rd u)) cs) (Some (Tx no x p (if over f' then TDone k cl else TBody k f' c cl))) sr).
Proof. intros; split; [eapply X.PData; eassumption|]; cbv zeta in *; destruct (over f'); [match goal with A : piece _ _ _ _ |- _ => exact (piece_small _ _ _ _ A) end|]; match goal with A : _ \/ _ |- _ => destruct A as [(_ & ->)|(_ & A)]; [exact (fun S => S)|exact (piece_small _ _ _ _ A)] end. Qed.
Lemma PKeep n cs sr no x k u : nth_error cs k = Some u -> there u = [] -> nstep (P n cs (Some (Tx no x (length x) (TDone k false))) sr) (P n cs None sr).
Proof. intros; split; [eapply X.PKeep; eassumption|]; exact (fun S => S). Qed.
End STEPS.
End NS.

Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation PX := (X.nginx_proxy cdp zsb).
Local Abbreviation ORG := (RP.sized_origin cdr).
Local Abbreviation J := (@Joint PX ORG).
Local Abbreviation sm j := (Small (X.p_n (jo_px (j : joint PX ORG)))).
Inductive RunS (j : joint PX ORG) : joint PX ORG -> Prop := RS0 : RunS j j | RSS k l : RunS j k -> jo_step PX ORG twice k l -> sm l -> RunS j l.
Lemma runs_app a b c : RunS a b -> RunS b c -> RunS a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
(** If it begins within the bound it stays there. *)
Definition Run2 (a b : joint PX ORG) : Prop := sm a -> RunS a b /\ sm b.
Lemma run2_app a b c : Run2 a b -> Run2 b c -> Run2 a c.
Proof. intros A B S. destruct (A S) as (A1 & A2). destruct (B A2) as (B1 & B2). split; [exact (runs_app _ _ _ A1 B1)|exact B2]. Qed.
Lemma one a b : jo_step PX ORG twice a b -> (sm a -> sm b) -> Run2 a b.
Proof. intros S K Sa. pose proof (K Sa) as Sb. split; [exact (RSS _ _ _ (RS0 _) S Sb)|exact Sb]. Qed.
Lemma tw_org c p r a b : zs2 uk1 uk2 a b -> covers_down b r -> Run2 (J c p r a) (J c p r b).
Proof. induction 1 as [|b d _ IH S Sm]; intros C; [intros Q; split; [apply RS0|exact Q]|]. eapply run2_app; [exact (IH (covers_less _ _ _ _ S C))|]. exact (one _ _ (JoOrigin PX ORG twice c p r b d (RP.ZSide _ _ _ S Sm) C) (fun Q => Q)). Qed.
Lemma tw_sides c a b cs t sr r o : zs2 ck1 ck2 a b -> covers_down b c -> X.up_covers (X.P a cs t sr) (s_wire o) -> Run2 (J c (X.P a cs t sr) r o) (J c (X.P b cs t sr) r o).
Proof. intros S C U. induction S as [|b d _ IH S Sm]; [intros Q; split; [apply RS0|exact Q]|]. eapply run2_app; [exact (IH (covers_less _ _ _ _ S C))|]. exact (one _ _ (JoProxy PX ORG twice c _ r o _ (X.PSide _ _ _ _ _ _ _ S) C U) (fun _ => Sm)). Qed.
Lemma tw_px c p p' r o : NS.nstep cdp zsb p p' -> covers_down (X.p_n p') c -> X.up_covers p' (s_wire o) -> Run2 (J c p r o) (J c p' r o).
Proof. intros (S & K) C U. exact (one _ _ (JoProxy PX ORG twice c p r o p' S C U) K). Qed.
Lemma tw_net c p r x o : starts (r ++ x) (X.up_gives p) -> Run2 (J c p r o) (J c p (r ++ x) o).
Proof. intros S. exact (one _ _ (JoNet PX ORG twice c p r o x S) (fun Q => Q)). Qed.
Lemma tw_client c p r x o : twice c (s_wire (X.p_n p)) x -> Run2 (J c p r o) (J (c ++ x) p r o).
Proof. intros S. exact (one _ _ (JoClient PX ORG twice c p r o x S) (fun Q => Q)). Qed.
Lemma tw_answer c p r a b h t m w : answer h t false a b -> resp_ok w -> h ++ t = resp_text m w -> holds a (fun o => Meth (o_c o) m /\ r_keep w = o_keep o /\ (o_left o = false -> whole (o_c o))) ->
  (Z.of_nat (List.length (r_body w)) < 2 ^ 63)%Z -> covers_down b r -> Run2 (J c p r a) (J c p r b).
Proof. intros A Ok T H L C. exact (one _ _ (JoOrigin PX ORG twice c p r a b (RP.ZAnswer _ _ _ _ _ _ _ A Ok T H L) C) (fun Q => Q)). Qed.

Local Ltac ucov := split; [first [exists []; vm_compute; reflexivity|eexists; vm_compute; reflexivity]|constructor].
Theorem two_small : exists j1 j2 j3, Run2 start2 j1 /\ Run2 j1 j2 /\ Run2 j2 j3 /\ Between j1 /\ Again j2 /\ Both j3 /\ RQ.Reach hostb (jo_px j3).
Proof.
  destruct c_first as (m1 & s1 & C1). destruct c_second as (m2 & s2 & C2). destruct u_first as (v1 & w1 & U1). destruct u_second as (v2 & w2 & U2).
  destruct head_response as (_ & Hw & _ & _ & Hw2 & Hw3 & Hr & Hn & Hd & _).
  set (b1 := start_in [] cr1 fresh0) in *. set (b2 := anew cm1). set (d1 := start_in [] ur1 fresh0) in *. set (d2 := anew um1).
  (* the proxy, first request *)
  destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ b1 cr1 None cr1 [] [] [] [] C1) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr1) P1) as P1'. clear P1. cbn [app] in P1'. set (l1 := Life b1 m1 s1 cr1 cr1) in *. set (o1 := Obj s1 true false false [] false true b1 (Some m1) cr1) in *.
  assert (L1 : lost F1 = 0%Z) by exact (zs2_lost _ _ _ _ P1' eq_refl).
  assert (T1 : X.up_text zsb o1 up1).
  { exists lhead. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|]. unfold X.up_head, X.body_octs. cbn [o1 o_c o_at]. rewrite (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1), (r1_at _ _ _ _ _ _ _ _ _ _ _ C1). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C1) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  (* the origin, first request *)
  destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d1 ur1 None ur1 [] [] [] [] U1) as (G1 & O1). pose proof (zs2_app _ _ _ _ _ (begin_first uk1 uk2 ur1) O1) as O1'. clear O1. cbn [app] in O1'. set (k1 := Life d1 v1 w1 ur1 ur1) in *.
  assert (M1 : lost G1 = 0%Z) by exact (zs2_lost _ _ _ _ O1' eq_refl).
  (* the second *)
  set (e1 := OutEv 0 true wdown Whole).
  destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ b2 cr1 (Some ck1) (cr1 ++ cr2) wdown [l1] [e1] (F1 ++ [Kept 0]) C2) as (F2 & P2). pose proof (zs2_app _ _ _ _ _ (begin_next ck1 ck2 cm1 cr2 cr1 wdown ck1 [l1] [e1] (F1 ++ [Kept 0]) eq_refl eq_refl eq_refl eq_refl) P2) as P2'. clear P2. cbn [app] in P2'. fold b2 in P2'. set (l2 := Life b2 m2 s2 cr1 _) in *. set (o2 := Obj s2 true false false [] false true b2 (Some m2) cr1) in *.
  assert (L2 : lost F2 = 0%Z) by (refine (eq_trans (zs2_lost _ _ _ _ P2' eq_refl : lost F2 = lost (F1 ++ [Kept 0])) _); rewrite lost_app, L1; reflexivity).
  destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d2 ur1 (Some uk1) (ur1 ++ ur2) wdown [k1] [e1] (G1 ++ [Kept 0]) U2) as (G2 & O2). pose proof (zs2_app _ _ _ _ _ (begin_next uk1 uk2 um1 ur2 ur1 wdown uk1 [k1] [e1] (G1 ++ [Kept 0]) eq_refl eq_refl eq_refl eq_refl) O2) as O2'. clear O2. cbn [app] in O2'. fold d2 in O2'. set (k2 := Life d2 v2 w2 ur1 _) in *.
  assert (M2 : lost G2 = 0%Z) by (refine (eq_trans (zs2_lost _ _ _ _ O2' eq_refl : lost G2 = lost (G1 ++ [Kept 0])) _); rewrite lost_app, M1; reflexivity).
  assert (T2 : X.up_text zsb o2 up2).
  { exists wline. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|]. unfold X.up_head, X.body_octs. cbn [o2 o_c o_at]. rewrite (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2), (r1_at _ _ _ _ _ _ _ _ _ _ _ C2). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C2) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  match type of P1' with zs2 _ _ _ ?n => set (na := n) in * end. match type of O1' with zs2 _ _ _ ?n => set (oa := n) in * end. match type of P2' with zs2 _ _ ?m ?n => set (nb := m) in *; set (nc := n) in * end. match type of O2' with zs2 _ _ ?m ?n => set (ob := m) in *; set (oc := n) in * end.
  assert (Lk : forall F n, lost F = 0%Z -> lost (F ++ [Kept n]) = 0%Z) by (intros F n E; rewrite lost_app, E; reflexivity).
  assert (cna : covers_down na cl1) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (coa : covers_down oa up1) by (apply cover_flat; [vm_compute; reflexivity|exact M1]).
  assert (cnb : covers_down nb cl1) by (apply cover_flat; [vm_compute; reflexivity|exact (Lk _ _ L1)]). assert (cob : covers_down ob up1) by (apply cover_flat; [vm_compute; reflexivity|exact (Lk _ _ M1)]).
  assert (cnc : covers_down nc (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact L2]). assert (coc : covers_down oc (up1 ++ up2)) by (apply cover_flat; [vm_compute; reflexivity|exact M2]).
  set (nd := N None (Some ck2) [] false (cr1 ++ cr2) (wdown ++ wtext) false c0 [l1; l2] [e1; OutEv 1 true wtext Whole] (F2 ++ [Kept 1])).
  set (od := N None (Some uk2) [] false (ur1 ++ ur2) (wdown ++ wtext) false c0 [k1; k2] [e1; OutEv 1 true wtext Whole] (G2 ++ [Kept 1])).
  assert (cnd : covers_down nd (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact (Lk _ _ L2)]). assert (cod : covers_down od (up1 ++ up2)) by (apply cover_flat; [vm_compute; reflexivity|exact (Lk _ _ M2)]).
  set (sr1 := [(0, Some (0, 0))] : list (nat * option (nat * nat))).
  set (ja := J cl1 (X.P nb [X.Uc (octz wdown) n1 up1 true [a1] [rd1]] None sr1) up1 ob).
  assert (H1 : Run2 start2 ja).
  { eapply run2_app; [exact (tw_client [] X.p0 [] cl1 s0 (or_introl (conj eq_refl eq_refl)))|]. cbn [app].
    eapply run2_app; [exact (tw_sides cl1 _ _ [] None [] [] s0 P1' cna Logic.I)|].
    eapply run2_app; [eapply tw_px; [eapply NS.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T1]|exact cna|exact Logic.I]|].
    eapply run2_app; [eapply tw_px; [eapply NS.PConnect|exact cna|ucov]|].
    eapply run2_app; [eapply tw_px; [eapply (NS.PWrite _ _ _ _ _ _ _ _ _ _ _ up1); [reflexivity|reflexivity|reflexivity|discriminate|apply starts_refl]|exact cna|ucov]|].
    eapply run2_app; [apply (tw_net _ _ [] up1); exists []; vm_compute; reflexivity|]. cbn [app].
    eapply run2_app; [exact (tw_org _ _ _ _ _ O1' coa)|].
    eapply run2_app; [eapply (tw_answer _ _ _ _ (N (Some (Obj w1 true false true [] false true d1 (Some v1) ur1)) None wdown false ur1 [] false kback [k1] [e1] G1) wdown [] mhead wresp);
      [exact (NAnswer wdown [] false w1 false true d1 (Some v1) ur1 None [] ur1 [] false kback [k1] [] G1 ltac:(discriminate))|exact wresp_ok|exact Hw| |vm_compute; reflexivity|apply cover_flat; [vm_compute; reflexivity|exact M1]]|].
    { eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U1)|]. split; [reflexivity|]. intros _. destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U1) as (ou & En). do 3 eexists. exact En. }
    eapply run2_app; [exact (tw_org _ _ _ _ _ (finish uk1 uk2 w1 v1 uk1 d1 ur1 None ur1 [] wdown [k1] [e1] G1 _ _ _ _ _ _ _ _ U1 (or_introl eq_refl) ltac:(discriminate)) cob)|]. cbn [app List.length Nat.pred]. fold ob.
    eapply run2_app; [apply tw_px; [exact (NS.PRecv cdp _ na [X.Uc [] 0 up1 true [a1] []] [] (Some (X.Tx 0 up1 (List.length up1) (X.THead 0 false))) 0 _ (octz wdown) eq_refl eq_refl eq_refl ltac:(discriminate))|exact cna|ucov]|].
    set (nw := N (Some (Obj s1 true false true [] false true b1 (Some m1) cr1)) None wdown false cr1 [] false kback [l1] [e1] F1).
    assert (cnw : covers_down nw cl1) by (apply cover_flat; [vm_compute; reflexivity|exact L1]).
    eapply run2_app; [apply (tw_px _ _ (X.P nw [X.Uc (octz wdown) n1 up1 true [a1] [rd1]] (Some (X.Tx 0 up1 (List.length up1) (X.TDone 0 false))) sr1)); [|exact cnw|ucov]|].
    { refine (eq_rect _ (NS.nstep cdp zsb _) (NS.PHead cdp zsb na nw [X.Uc (octz wdown) 0 up1 true [a1] []] [] 0 up1 (List.length up1) 0 false _ whead_read (X.Deci (Some 5%Z) false false) mhead o1 lhead X.Plain [(n_length, [x35])] false [] [] [] eq_refl Hr _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1) (r1_line _ _ _ _ _ _ _ _ _ _ _ C1) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; discriminate|vm_compute; discriminate|discriminate| |reflexivity].
      cbv zeta. rewrite (down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o1) = wdown). exact (NAnswer wdown [] false s1 false true b1 (Some m1) cr1 None [] cr1 [] false kback [l1] [] F1 ltac:(discriminate)). }
    eapply run2_app; [apply (tw_px _ _ _ _ _ (NS.PKeep cdp zsb nw [X.Uc (octz wdown) n1 up1 true [a1] [rd1]] sr1 0 up1 0 _ eq_refl eq_refl)); [exact cnw|ucov]|].
    refine (tw_sides _ _ _ _ _ _ _ _ (finish ck1 ck2 s1 m1 ck1 b1 cr1 None cr1 [] wdown [l1] [e1] F1 _ _ _ _ _ _ _ _ C1 (or_introl eq_refl) ltac:(discriminate)) cnb _). ucov. }
  set (jb := J (cl1 ++ cl2) (X.P nc [X.Uc (octz wdown) n1 up1 true [a1; a2] [rd1]] (Some (X.Tx 1 up2 0 (X.THead 0 true))) sr1) up1 ob).
  assert (H2 : Run2 ja jb).
  { eapply run2_app; [apply (tw_client cl1 _ up1 cl2 ob); right; repeat split|].
    eapply run2_app; [refine (tw_sides _ _ _ _ _ _ _ _ P2' cnc _); ucov|].
    eapply run2_app; [eapply tw_px; [eapply NS.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T2]|exact cnc|ucov]|].
    apply tw_px; [|exact cnc|ucov]. exact (NS.PReuse cdp zsb nc [X.Uc (octz wdown) n1 up1 true [a1] [rd1]] sr1 1 up2 0 _ eq_refl eq_refl eq_refl). }
  set (jc := J (cl1 ++ cl2) (X.P nd [X.Uc (octz (wdown ++ wtext)) (n1 + n2) (up1 ++ up2) true [a1; a2] [rd1; rd2]] None [(0, Some (0, 0)); (1, Some (0, 1))]) (up1 ++ up2) od).
  assert (H3 : Run2 jb jc).
  { eapply run2_app; [eapply tw_px; [eapply (NS.PWrite _ _ _ _ _ _ _ _ _ _ _ up2); [reflexivity|reflexivity|reflexivity|discriminate|apply starts_refl]|exact cnc|ucov]|].
    eapply run2_app; [apply (tw_net _ _ up1 up2); exists []; vm_compute; reflexivity|].
    eapply run2_app; [exact (tw_org _ _ _ _ _ O2' coc)|]. set (e2 := OutEv 1 true wtext Whole) in *.
    eapply run2_app; [eapply (tw_answer _ _ _ _ (N (Some (Obj w2 true false true [] false true d2 (Some v2) ur1)) (Some uk1) wtext false (ur1 ++ ur2) wdown false kback [k1; k2] [e1; e2] G2) wtext [] wpost wresp);
      [exact (NAnswer wtext [] false w2 false true d2 (Some v2) ur1 (Some uk1) [] (ur1 ++ ur2) wdown false kback [k1; k2] [e1] G2 ltac:(discriminate))|exact wresp_ok|exact Hw2| |vm_compute; reflexivity|apply cover_flat; [vm_compute; reflexivity|exact M2]]|].
    { eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U2)|]. split; [reflexivity|]. intros _. destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U2) as (ou & En). do 3 eexists. exact En. }
    eapply run2_app; [exact (tw_org _ _ _ _ _ (finish uk1 uk2 w2 v2 uk2 d2 ur1 (Some uk1) (ur1 ++ ur2) wdown wtext [k1; k2] [e1; e2] G2 _ _ _ _ _ _ _ _ U2 (or_intror eq_refl) ltac:(discriminate)) cod)|]. cbn [List.length Nat.pred]. fold od.
    eapply run2_app; [apply tw_px; [exact (NS.PRecv cdp _ nc [X.Uc (octz wdown) n1 (up1 ++ up2) true [a1; a2] [rd1]] sr1 (Some (X.Tx 1 up2 (List.length up2) (X.THead 0 true))) 0 _ (octz wtext) eq_refl eq_refl eq_refl ltac:(discriminate))|exact cnc|ucov]|].
    set (nw := N (Some (Obj s2 true false true [] true true b2 (Some m2) cr1)) (Some ck1) wdown false (cr1 ++ cr2) wdown false kback [l1; l2] [e1; OutEv 1 true wdown Open] F2).
    set (nx := N (Some (Obj s2 true false true whello false true b2 (Some m2) cr1)) (Some ck1) wdown false (cr1 ++ cr2) wdown false kback [l1; l2] [e1; e2] F2).
    set (ny := N (Some (Obj s2 true false true [] false true b2 (Some m2) cr1)) (Some ck1) wtext false (cr1 ++ cr2) wdown false kback [l1; l2] [e1; e2] F2).
    assert (cnw : covers_down nw (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact L2]). assert (cnx : covers_down nx (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact L2]). assert (cny : covers_down ny (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact L2]).
    set (sr2 := [(0, Some (0, 0)); (1, Some (0, 1))]). set (ug := octz (wdown ++ wtext)). set (uh := X.Uc ug (n1 + n1) (up1 ++ up2) true [a1; a2] [rd1; X.Rd n1 None true 1]).
    eapply run2_app; [apply (tw_px _ _ (X.P nw [uh] (Some (X.Tx 1 up2 (List.length up2) (X.TBody 0 (X.FLen 5) X.Plain false))) sr2)); [|exact cnw|ucov]|].
    { refine (eq_rect _ (NS.nstep cdp zsb _) (NS.PHead cdp zsb nc nw [X.Uc (octz wdown ++ octz wtext) n1 (up1 ++ up2) true [a1; a2] [rd1]] sr1 1 up2 (List.length up2) 0 true _ whead_read (X.Deci (Some 5%Z) false false) wpost o2 wline X.Plain [(n_length, [x35])] false [] [] [] eq_refl _ _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2) (r1_line _ _ _ _ _ _ _ _ _ _ _ C2) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; reflexivity|vm_compute; discriminate|vm_compute; discriminate|discriminate| |vm_compute; reflexivity].
      cbv zeta. rewrite (down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o2) = wdown). exact (NAnswer wdown [] true s2 false true b2 (Some m2) cr1 (Some ck1) [] (cr1 ++ cr2) wdown false kback [l1; l2] [e1] F2 ltac:(discriminate)). }
    eapply run2_app; [apply (tw_px _ _ (X.P nx [X.Uc ug (n1 + n2) (up1 ++ up2) true [a1; a2] [rd1; rd2]] (Some (X.Tx 1 up2 (List.length up2) (X.TDone 0 false))) sr2)); [|exact cnx|ucov]|].
    { refine (NS.PData cdp zsb nw nx [uh] sr2 1 up2 (List.length up2) 0 (X.FLen 5) X.Plain false uh 5 whello (X.FLen 0) eq_refl (X.EatLen 5 (SW.codes "hello"%string) [] ltac:(discriminate) ltac:(vm_compute; discriminate)) _).
      cbv zeta. change (X.piece whello Whole nw nx). apply (X.NPiece whello Whole s2 false [] true b2 (Some m2) cr1 (Some ck1) wdown (cr1 ++ cr2) wdown false kback [l1; l2] [e1] F2 1 wdown). left. discriminate. }
    eapply run2_app; [apply (tw_px _ _ _ _ _ (NS.PKeep cdp zsb nx [X.Uc ug (n1 + n2) (up1 ++ up2) true [a1; a2] [rd1; rd2]] sr2 1 up2 0 _ eq_refl eq_refl)); [exact cnx|ucov]|].
    refine (tw_sides _ _ _ _ _ _ _ _ (zs2_app _ _ _ ny _ (zs2_one _ _ _ _ _ _) (finish ck1 ck2 s2 m2 ck2 b2 cr1 (Some ck1) (cr1 ++ cr2) wdown wtext [l1; l2] [e1; e2] F2 _ _ _ _ _ _ _ _ C2 (or_intror eq_refl) ltac:(discriminate))) cnd _); [| |ucov].
    - exact (NPass (cdb ck1 ck2) s2 true false true whello [] false true _ (Some m2) cr1 (Some ck1) wdown (cr1 ++ cr2) wdown false kback [l1; l2] _ F2 ltac:(discriminate)).
    - intros ? [= <-]. destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C2) as (ou & En). unfold Fine. cbn [o_c]. rewrite En. exact Logic.I. }
  pose proof (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1) as Mc1. pose proof (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2) as Mc2. pose proof (r1_meth _ _ _ _ _ _ _ _ _ _ _ U1) as Mu1. pose proof (r1_meth _ _ _ _ _ _ _ _ _ _ _ U2) as Mu2.
  exists ja, jb, jc. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [|split; [|split]].
  - split; [reflexivity|split; reflexivity|repeat split; discriminate|split; repeat constructor; assumption|split; reflexivity].
  - split; [reflexivity|split; reflexivity|repeat split; discriminate].
  - split; [reflexivity|split; reflexivity|reflexivity|repeat split; discriminate|split; repeat constructor; assumption|split; [reflexivity|vm_compute; reflexivity]|split; reflexivity|split; reflexivity].
  - split; [|vm_compute; discriminate]. constructor; [|constructor; [|constructor]]; cbn [l1 l2 l_end].
    + exists mhead, [x2f], [([x48; x6f; x73; x74], [x61])]. split; [exists lhead; split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|split; reflexivity]|]. split; [rewrite (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1); reflexivity|vm_compute; reflexivity].
    + exists wpost, [x2f], [([x48; x6f; x73; x74], [x61]); (n_length, [x32])]. split; [exists wline; split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|split; reflexivity]|]. split; [rewrite (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2); reflexivity|vm_compute; reflexivity].
Qed.
