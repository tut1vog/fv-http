(** * DELTA79: a request in chunks and one with a length, one after the other

    One execution of the joint system of [BodyPair] with both forms of a
    request body.  It goes on from the last state of [ChunkRun]: the client
    has sent a POST in chunks and has its response; now it sends a POST with
    Content-Length on the same connection.  The proxy uses the one connection
    to the origin for both, and gives both a Content-Length.

    - [mixed_run]: the execution, with the state between the two and the last
      one ([Mixed]);
    - [mixed_fit]: both states are in the domain of the general theorems, and
      what these say here: the requests and the responses agree, the first
      exchange is settled and apart from the second, and each response to the
      client has its chain back to its own request;
    - [mixed_told]: the facts of both exchanges in the terms of SD 2.0;
    - [mixed_octets]: no octet of the client's two messages is dropped,
      though those of the chunk framing are in no content.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer FwdSer Pair.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxContent NgxChunk NgxBodies NgxNormal NgxChunkNormal.
From DMNgxProxy Require NgxProxy NgxProxyWide NgxProxyChunk.
From DMJoint Require RoleRun ReqAgree RespAgree ReuseAgree PassOn ChunkPass PairRun PairTwo ChunkRun.
From DMCommon Require Import Hist CommFacts.
From DMJoint Require BodyPair BodyAgree BodyFacts BodyCause BodyStop BodyAll BodySD BodyBytes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module X := DMNgxProxy.NgxProxy.
Module Y := DMNgxProxy.NgxProxyChunk.
Module CR := DMJoint.ChunkRun.
Module PT := DMJoint.PairTwo.
Module PR := DMJoint.PairRun.
Module CP := DMJoint.ChunkPass.
Module RQ := DMJoint.ReqAgree.
Module RP := DMJoint.RespAgree.
Module RU := DMJoint.ReuseAgree.
Module PO := DMJoint.PassOn.
Module BP := DMJoint.BodyPair.
Module BA := DMJoint.BodyAgree.
Local Abbreviation hostz := (ReqLineStep.zs PR.hostb).
Local Abbreviation wup := PR.wup.
Local Abbreviation wupz := PR.wupz.
Local Abbreviation cclient := CR.cclient.
Local Abbreviation cl2 := PT.cl2.
Local Abbreviation cr2 := PT.cr2.

(** ** The system *)
Definition kp (x : SE.kept) : Prop := x = PT.ckc.
Definition lp (x : SE.copied) : Prop := x = ccop.
Definition ko (x : SE.kept) : Prop := x = PR.ukept \/ x = PT.ukc.
Definition lo (_ : SE.copied) : Prop := False.
Local Abbreviation cdm := (coded kp lp).
Local Abbreviation cdn := (coded ko lo).
(** The client sends its second request when it has the response to the first. *)
Definition mixed (c g x : bytes) : Prop := (c = [] /\ x = cclient) \/ (c = cclient /\ g = wtext /\ x = cl2).
Local Abbreviation PX := (Y.nginx_proxy_body cdm hostz).
Local Abbreviation ORG := (nginx_body cdn).
Local Abbreviation J := (@Joint PX ORG).
Local Abbreviation Joined := (jo_run PX ORG mixed []).
Local Abbreviation Moves := (CR.Moves kp ko lp lo mixed).
Definition mstart : joint PX ORG := CR.cstart kp ko lp lo.

Lemma of_proxy a b : PT.zs2 PT.ckc PT.ckc a b -> csides cdm a b.
Proof. intros Z. refine (csides_more (fun x => x = PT.ckc \/ x = PT.ckc) kp (fun _ => False) lp _ _ _ _ (sides_c _ _ _ (PT.zs2_sides _ _ _ _ Z))); [intros x [E|E]; exact E|intros ? []]. Qed.
Lemma of_origin a b : PT.zs2 PR.ukept PT.ukc a b -> csides cdn a b.
Proof. intros Z. exact (sides_c _ _ _ (PT.zs2_sides _ _ _ _ Z)). Qed.

Local Abbreviation mapp := (CR.moves_app kp ko lp lo mixed).
Local Abbreviation morg := (CR.mo_origin kp ko lp lo mixed).
Local Abbreviation msid := (CR.mo_sides kp ko lp lo mixed).
Local Abbreviation mpx := (CR.mo_proxy kp ko lp lo mixed).
Local Abbreviation mnet := (CR.mo_net kp ko lp lo mixed).
Local Abbreviation mans := (CR.mo_answer kp ko lp lo mixed).
Lemma mcl c p r x o : mixed c (s_wire (X.p_n p)) x -> Moves (J c p r o) (J (c ++ x) p r o).
Proof. intros S. eapply CR.MoS; [apply CR.Mo0|]. exact (JoClient PX ORG mixed c p r o x S). Qed.

(** ** The second exchange *)
Definition nt : nat := Eval vm_compute in List.length wtext.
Definition nd : nat := Eval vm_compute in List.length PR.wdown.
Definition m1 : X.att := X.Att 0 0 wup. Definition m2 : X.att := X.Att 1 (List.length wup) wup.
Definition r1 : X.rd := X.Rd 0 (Some nt) true 0. Definition r2 : X.rd := X.Rd nt (Some (nt + nt)) true 1.
Definition whz : list Z := Eval vm_compute in octz wtext.
Definition whzz : list Z := Eval vm_compute in octz (wtext ++ wtext).
Record Mixed (j : joint PX ORG) : Prop := {
  mi_first : exists l, nth_error (s_lives (X.p_n (jo_px j))) 0 = Some l /\ CR.ReadChunks l;
  mi_client : jo_client j = cclient ++ cl2;
  mi_got : s_got (X.p_n (jo_px j)) = cfull ++ cr2;
  mi_conn : X.p_cs (jo_px j) = [X.Uc whzz (nt + nt) (wup ++ wup) true [m1; m2] [r1; r2]] /\ X.p_tx (jo_px j) = None;
  mi_src : X.p_src (jo_px j) = [(0, Some (0, 0)); (1, Some (0, 1))];
  mi_idle : PT.idle (X.p_n (jo_px j)) /\ PT.idle (jo_or j);
  mi_methods : PT.methods (X.p_n (jo_px j)) [wpost; wpost] /\ PT.methods (jo_or j) [wpost; wpost];
  mi_forms : map (fun l => chunked (l_at l)) (s_lives (X.p_n (jo_px j))) = [true; false];
  mi_net : jo_net j = wup ++ wup /\ s_got (jo_or j) = octz (wup ++ wup);
  mi_origin : s_resp (jo_or j) = [OutEv 0 true wtext Whole; OutEv 1 true wtext Whole] /\ s_wire (jo_or j) = wtext ++ wtext;
  mi_down : s_resp (X.p_n (jo_px j)) = [OutEv 0 true wtext Whole; OutEv 1 true wtext Whole] /\ s_wire (X.p_n (jo_px j)) = wtext ++ wtext }.
Local Ltac ucov := split; [first [exists []; vm_compute; reflexivity|eexists; vm_compute; reflexivity]|constructor].
Theorem mixed_run : exists j1 j2, Moves mstart j1 /\ Moves j1 j2 /\ CR.Through _ _ _ _ j1 /\ CP.Sent PR.hostb (jo_px j1) /\ Mixed j2 /\ CP.Sent PR.hostb (jo_px j2).
Proof.
  destruct (CR.chunk_exchange_in kp ko lp lo mixed (fun _ E => or_introl E) (fun _ E => E) (or_introl (conj eq_refl eq_refl))) as (j0 & j1 & G0 & G1 & _ & T & Se & l1 & k1 & F1 & G1' & Ej & Rc1 & Mu1 & L1 & M1).
  pose proof (CR.rc_meth _ Rc1) as Mc1. pose proof (proj2 (proj2 (CR.rc_hand _ Rc1))) as Ck1.
  destruct PT.c_behind as (c0' & s2 & C2 & Nc2). destruct PT.u_behind as (v0 & w2 & U2). exists j1. unfold CR.ended_as in Ej.
  set (e1 := OutEv 0 true wtext Whole) in *. set (cm := cmem) in *. set (um := PR.umem) in *. set (b2 := PT.anew cm). set (d2 := PT.anew um).
  destruct (PT.serve PT.ckc PT.ckc _ _ _ _ _ _ _ _ _ _ _ b2 cfull (Some CR.kx) (cfull ++ cr2) wtext [l1] [e1] F1 C2) as (F2 & P2).
  pose proof (PT.zs2_app _ _ _ _ _ (PT.begin_next PT.ckc PT.ckc cm cr2 cfull wtext CR.kx [l1] [e1] F1 eq_refl eq_refl eq_refl eq_refl) P2) as P2'. clear P2. cbn [app] in P2'. fold b2 in P2'. set (l2 := Life b2 _ s2 cfull _) in *. set (o2 := Obj s2 true false false [] false true b2 (Some c0') cfull) in *.
  assert (L2 : lost F2 = 0%Z) by (exact (eq_trans (PT.zs2_lost _ _ _ _ P2' eq_refl : lost F2 = lost F1) L1)).
  destruct (PT.serve PR.ukept PT.ukc _ _ _ _ _ _ _ _ _ _ _ d2 wupz (Some PR.ukept) (wupz ++ PT.ur2) wtext [k1] [e1] G1' U2) as (G2 & O2).
  pose proof (PT.zs2_app _ _ _ _ _ (PT.begin_next PR.ukept PT.ukc um PT.ur2 wupz wtext PR.ukept [k1] [e1] G1' eq_refl eq_refl eq_refl eq_refl) O2) as O2'. clear O2. cbn [app] in O2'. fold d2 in O2'. set (k2 := Life d2 _ w2 wupz _) in *.
  assert (M2 : lost G2 = 0%Z) by (exact (eq_trans (PT.zs2_lost _ _ _ _ O2' eq_refl : lost G2 = lost G1') M1)).
  destruct (PT.r1_end _ _ _ _ _ _ _ _ _ _ _ C2) as (ou & En). destruct (PT.r1_end _ _ _ _ _ _ _ _ _ _ _ U2) as (ou' & En').
  assert (T2 : X.up_text hostz o2 wup).
  { exists wline. split; [exact (PT.r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o2 o_c o_at]. rewrite (proj2 (PT.r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (proj1 (PT.r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (PT.r1_ls _ _ _ _ _ _ _ _ _ _ _ C2), (PT.r1_at _ _ _ _ _ _ _ _ _ _ _ C2). unfold stands. rewrite En. vm_compute. reflexivity. }
  match type of P2' with PT.zs2 _ _ ?m ?n => set (nb := m) in *; set (nc := n) in * end. match type of O2' with PT.zs2 _ _ ?m ?n => set (ob := m) in *; set (oc := n) in * end.
  assert (Lk : forall F n, lost F = 0%Z -> lost (F ++ [Kept n]) = 0%Z) by (intros F n E; rewrite PR.lost_app, E; reflexivity).
  assert (cnc : covers_down nc (cclient ++ cl2)) by (apply PR.cover_flat; [vm_compute; reflexivity|exact L2]). assert (coc : covers_down oc (wup ++ wup)) by (apply PR.cover_flat; [vm_compute; reflexivity|exact M2]).
  set (ne := N None (Some PT.ckc) [] false (cfull ++ cr2) (wtext ++ wtext) false c0 [l1; l2] [e1; OutEv 1 true wtext Whole] (F2 ++ [Kept 1])).
  set (oe := N None (Some PT.ukc) [] false (wupz ++ PT.ur2) (wtext ++ wtext) false c0 [k1; k2] [e1; OutEv 1 true wtext Whole] (G2 ++ [Kept 1])).
  assert (cne : covers_down ne (cclient ++ cl2)) by (apply PR.cover_flat; [vm_compute; reflexivity|exact (Lk _ _ L2)]). assert (coe : covers_down oe (wup ++ wup)) by (apply PR.cover_flat; [vm_compute; reflexivity|exact (Lk _ _ M2)]).
  set (sr1 := [(0, Some (0, 0))] : list (nat * option (nat * nat))). change PR.wconn with (X.Uc whz nt wup true [m1] [r1]) in Ej.
  assert (Wh : forall n o, s_cur n = Some o -> o_c o = s2 -> CR.ReadWhole n) by (intros n o Eo Ec; exists o; split; [exact Eo|rewrite Ec; do 3 eexists; exact En]).
  assert (Wc : CR.ReadWhole nc) by (eapply Wh; reflexivity).
  set (jb := J (cclient ++ cl2) (X.P nc [X.Uc whz nt wup true [m1; m2] [r1]] (Some (X.Tx 1 wup 0 (X.THead 0 true))) sr1) wup ob).
  assert (H2 : Moves j1 jb).
  { rewrite Ej. eapply mapp; [apply (mcl cclient _ wup cl2 ob); right; repeat split|].
    eapply mapp; [refine (msid _ _ _ _ _ _ _ _ (of_proxy _ _ P2') cnc _); ucov|].
    eapply mapp; [eapply mpx; [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T2]|exact Wc|exact cnc|ucov]|].
    apply mpx; [|exact Wc|exact cnc|ucov]. exact (X.PReuse cdm hostz nc [X.Uc whz nt wup true [m1] [r1]] sr1 1 wup 0 _ eq_refl eq_refl eq_refl). }
  set (jc := J (cclient ++ cl2) (X.P ne [X.Uc whzz (nt + nt) (wup ++ wup) true [m1; m2] [r1; r2]] None [(0, Some (0, 0)); (1, Some (0, 1))]) (wup ++ wup) oe).
  destruct PT.head_response as (_ & _ & _ & _ & Hw2 & _ & _ & _ & Hd & _). destruct PR.head_ok as (_ & H2c & _ & _).
  pose proof (PT.r1_meth _ _ _ _ _ _ _ _ _ _ _ C2) as Mc2. pose proof (PT.r1_meth _ _ _ _ _ _ _ _ _ _ _ U2) as Mu2. pose proof (PT.r1_line _ _ _ _ _ _ _ _ _ _ _ C2) as Lc2.
  assert (H3 : Moves jb jc).
  { eapply mapp; [eapply mpx; [eapply (X.PWrite _ _ _ _ _ _ _ _ _ _ _ wup); [reflexivity|reflexivity|reflexivity|discriminate|apply starts_refl]|exact Wc|exact cnc|ucov]|].
    eapply mapp; [apply (mnet _ _ wup wup); exists []; vm_compute; reflexivity|].
    eapply mapp; [exact (morg _ _ _ _ _ (of_origin _ _ O2') coc)|]. set (e2 := OutEv 1 true wtext Whole) in *.
    eapply mapp; [eapply (mans _ _ _ _ (N (Some (Obj w2 true false true [] false true d2 (Some v0) wupz)) (Some PR.ukept) wtext false (wupz ++ PT.ur2) wtext false kback [k1; k2] [e1; e2] G2) wtext [] wpost wresp);
      [exact (NAnswer wtext [] false w2 false true d2 (Some v0) wupz (Some PR.ukept) [] (wupz ++ PT.ur2) wtext false kback [k1; k2] [e1] G2 ltac:(discriminate))|exact wresp_ok|exact Hw2| | |vm_compute; reflexivity|apply PR.cover_flat; [vm_compute; reflexivity|exact M2]]|].
    { eexists. split; [reflexivity|]. split; [exact Mu2|]. split; [reflexivity|]. intros _. do 3 eexists. exact En'. }
    { eexists. split; [reflexivity|]. do 3 eexists. exact En'. }
    eapply mapp; [exact (morg _ _ _ _ _ (of_origin _ _ (PT.finish PR.ukept PT.ukc w2 v0 PT.ukc d2 wupz (Some PR.ukept) (wupz ++ PT.ur2) wtext wtext [k1; k2] [e1; e2] G2 _ _ _ _ _ _ _ _ U2 (or_intror eq_refl) ltac:(discriminate))) coe)|]. cbn [List.length Nat.pred]. fold oe.
    eapply mapp; [apply mpx; [exact (X.PRecv cdm _ nc [X.Uc whz nt (wup ++ wup) true [m1; m2] [r1]] sr1 (Some (X.Tx 1 wup (List.length wup) (X.THead 0 true))) 0 _ whz eq_refl eq_refl eq_refl ltac:(discriminate))|exact Wc|exact cnc|ucov]|].
    set (nw := N (Some (Obj s2 true false true [] true true b2 (Some c0') cfull)) (Some CR.kx) PR.wdown false (cfull ++ cr2) wtext false kback [l1; l2] [e1; OutEv 1 true PR.wdown Open] F2).
    set (nx := N (Some (Obj s2 true false true PR.whello false true b2 (Some c0') cfull)) (Some CR.kx) PR.wdown false (cfull ++ cr2) wtext false kback [l1; l2] [e1; e2] F2).
    set (ny := N (Some (Obj s2 true false true [] false true b2 (Some c0') cfull)) (Some CR.kx) wtext false (cfull ++ cr2) wtext false kback [l1; l2] [e1; e2] F2).
    assert (cnw : covers_down nw (cclient ++ cl2)) by (apply PR.cover_flat; [vm_compute; reflexivity|exact L2]). assert (cnx : covers_down nx (cclient ++ cl2)) by (apply PR.cover_flat; [vm_compute; reflexivity|exact L2]).
    assert (Ww : CR.ReadWhole nw) by (eapply Wh; reflexivity). assert (Wx : CR.ReadWhole nx) by (eapply Wh; reflexivity).
    set (sr2 := [(0, Some (0, 0)); (1, Some (0, 1))]). set (uh := X.Uc whzz (nt + nd) (wup ++ wup) true [m1; m2] [r1; X.Rd nt None true 1]).
    eapply mapp; [apply (mpx _ _ (X.P nw [uh] (Some (X.Tx 1 wup (List.length wup) (X.TBody 0 (X.FLen 5) X.Plain false))) sr2)); [|exact Wc|exact cnw|ucov]|].
    { refine (eq_rect _ (X.pstep cdm hostz _) (X.PHead cdm hostz nc nw [X.Uc (whz ++ whz) nt (wup ++ wup) true [m1; m2] [r1]] sr1 1 wup (List.length wup) 0 true _ PR.whead_read (X.Deci (Some 5%Z) false false) wpost o2 wline X.Plain [(n_length, [x35])] false [] [] [] eq_refl _ _ _ Hd eq_refl Mc2 Lc2 eq_refl _ (Forall_nil _) _) _ _); [vm_compute; reflexivity|vm_compute; discriminate|vm_compute; discriminate|discriminate| |vm_compute; reflexivity].
      cbv zeta. rewrite (PT.down1 : X.down_head PR.whead_read [] [(n_length, [x35])] [] [] (o_keep o2) = PR.wdown). exact (NAnswer PR.wdown [] true s2 false true b2 (Some c0') cfull (Some CR.kx) [] (cfull ++ cr2) wtext false kback [l1; l2] [e1] F2 ltac:(discriminate)). }
    eapply mapp; [apply (mpx _ _ (X.P nx [X.Uc whzz (nt + nt) (wup ++ wup) true [m1; m2] [r1; r2]] (Some (X.Tx 1 wup (List.length wup) (X.TDone 0 false))) sr2)); [|exact Ww|exact cnx|ucov]|].
    { refine (X.PData cdm hostz nw nx [uh] sr2 1 wup (List.length wup) 0 (X.FLen 5) X.Plain false uh 5 PR.whello (X.FLen 0) eq_refl (X.EatLen 5 (SW.codes "hello") [] ltac:(discriminate) ltac:(vm_compute; discriminate)) _).
      cbv zeta. change (X.piece PR.whello Whole nw nx). apply (X.NPiece PR.whello Whole s2 false [] true b2 (Some c0') cfull (Some CR.kx) PR.wdown (cfull ++ cr2) wtext false kback [l1; l2] [e1] F2 1 PR.wdown). left. discriminate. }
    eapply mapp; [apply (mpx _ _ _ _ _ (X.PKeep cdm hostz nx [X.Uc whzz (nt + nt) (wup ++ wup) true [m1; m2] [r1; r2]] sr2 1 wup 0 _ eq_refl eq_refl)); [exact Wx|exact cnx|ucov]|].
    refine (msid _ _ _ _ _ _ _ _ (csides_app _ _ ny _ _ (of_proxy _ _ (PT.finish PT.ckc PT.ckc s2 c0' PT.ckc b2 cfull (Some CR.kx) (cfull ++ cr2) wtext wtext [l1; l2] [e1; e2] F2 _ _ _ _ _ _ _ _ C2 (or_intror eq_refl) ltac:(discriminate)))) cne _); [|ucov].
    eapply CsS; [apply Cs0|]. exact (NPass cdm s2 true false true PR.whello [] false true _ (Some c0') cfull (Some CR.kx) PR.wdown (cfull ++ cr2) wtext false kback [l1; l2] _ F2 ltac:(discriminate)). }
  exists jc. split; [exact (mapp _ _ _ G0 G1)|]. split; [exact (mapp _ _ _ H2 H3)|]. split; [exact T|]. split; [exact Se|]. split.
  - split; [exists l1; split; [reflexivity|exact Rc1]|reflexivity|reflexivity|split; reflexivity|reflexivity|repeat split; discriminate|split; repeat constructor; assumption| |split; [reflexivity|vm_compute; reflexivity]|split; reflexivity|split; reflexivity].
    unfold jc, ne, l2. cbn [jo_px X.p_n s_lives map l_at]. rewrite Ck1. unfold chunked. rewrite Nc2. reflexivity.
  - intros a l I E. destruct I as [<-|[<-|[]]]; cbn in E; injection E as <-.
    + refine (Se m1 l1 _ _); rewrite Ej; [left; reflexivity|reflexivity].
    + split; [do 3 eexists; exact En|]. split; [|intros Ch; exfalso; revert Ch; unfold X.body_chunked, RQ.life_obj; cbn [l2 l_end o_c]; rewrite (proj2 (PT.r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)); discriminate]. exists wpost, [x2f], [([x48; x6f; x73; x74], [x61]); (n_length, [x32])]. split; [exists wline; split; [exact Lc2|split; reflexivity]|]. split; [cbn [l2 l_end]; rewrite (PT.r1_ls _ _ _ _ _ _ _ _ _ _ _ C2); reflexivity|vm_compute; reflexivity].
Qed.


(** ** What the general theorems say of these states *)
Lemma cdm_contracts : RQ.Contracts cdm.
Proof.
  apply (RQ.Ct no_mod gHost (gCall 1001) (gDisp gT) gPrh gKeep _ _ lp [] (fun _ => False)); [exact (g_calls no_mod gT (S.run_table_exists no_mod))|auto|intros x ->; repeat split|intros x ->; vm_compute; lia|intros x ->; exact ccop_ok|auto].
Qed.
Lemma cdn_contracts : RQ.Contracts cdn.
Proof.
  apply (RQ.Ct no_mod gHost (gCall 1001) (gDisp gT) gPrh gKeep _ _ lo [] (fun _ => False)); [exact (g_calls no_mod gT (S.run_table_exists no_mod))|auto|intros x [->| ->]; repeat split|intros x [->| ->]; vm_compute; lia|intros ? []|auto].
Qed.
Lemma cdn_expecting : RP.Expecting cdn. Proof. intros c []. Qed.
Lemma host_there : PR.hostb <> []. Proof. discriminate. Qed.
Local Abbreviation Dom := (BP.BodyDomain cdm cdn PR.hostb mixed []).
Local Abbreviation Settled j := (RU.Settled (jo_px j) (jo_or j)).
Local Abbreviation Chain j := (PO.Chain cdn PR.hostb (jo_px j) (jo_or j)).
Local Abbreviation later := (BP.body_later cdm cdn PR.hostb mixed).
Lemma moves_later a b : Moves a b -> later a b. Proof. induction 1; [constructor|econstructor; eassumption]. Qed.
Lemma wtext_counted (s : st) : (forall e, In e (s_resp s) -> e_text e = wtext) -> BP.Counted s.
Proof.
  intros A e m r I Ok E. rewrite (A _ I) in E. assert (Hw : wtext = resp_text wpost wresp) by (vm_compute; reflexivity). rewrite Hw in E.
  rewrite (BP.text_length _ _ _ _ wresp_ok Ok E). vm_compute. reflexivity.
Qed.
Lemma mixed_dom j : Joined j -> CP.Sent PR.hostb (jo_px j) -> Mixed j -> Dom j.
Proof. intros R Se M. split; [exact R|]. split; [exact Se|]. apply wtext_counted. rewrite (proj1 (mi_origin _ M)). intros e [<-|[<-|[]]]; reflexivity. Qed.
Theorem mixed_fit : exists j1 j2, later j1 j2 /\ CR.Through _ _ _ _ j1 /\ Mixed j2 /\ Dom j1 /\ Dom j2 /\
  (* requests and responses agree *)
  (forall n l, nth_error (s_lives (jo_or j2)) n = Some l -> exists a, nth_error (RQ.asked (jo_px j2)) n = Some a /\ RQ.SameRequest cdn PR.hostb (jo_px j2) n l a) /\
  (forall n r, nth_error (RP.answered (jo_px j2)) n = Some r -> exists e, nth_error (s_resp (jo_or j2)) n = Some e /\ RP.SameResponse PR.hostb (jo_px j2) (jo_or j2) n r e) /\
  (* the exchange in chunks is settled, and the one with a length is apart from it *)
  (Settled j2 0 /\ RU.Separated (jo_px j2) (jo_or j2) 0 1) /\
  (* each response to the client has its chain, back to its own request *)
  (exists l a q g r x e r', Chain j2 0 0 l a q g r x e r') /\ (exists l a q g r x e r', Chain j2 1 1 l a q g r x e r').
Proof.
  destruct mixed_run as (j1 & j2 & G1 & G2 & T & Se1 & M & Se2). pose proof cdm_contracts as Ca. pose proof cdn_contracts as Cb. pose proof host_there as Nh. pose proof cdn_expecting as Ex.
  pose proof (CR.moves_run _ _ _ _ _ _ _ (CR.cstart_run _ _ _ _ _) G1) as R1. pose proof (CR.moves_run _ _ _ _ _ _ _ R1 G2) as R2. pose proof (moves_later _ _ G2) as L.
  pose proof (mixed_dom _ R2 Se2 M) as D2. pose proof (BP.body_domain_all _ _ _ _ _ _ _ R1 L D2) as D1.
  exists j1, j2. do 5 (split; [assumption|]).
  split; [exact (proj2 (BA.body_request_agree cdm cdn PR.hostb mixed [] Ca Cb Nh j2 D2))|]. split; [exact (proj2 (BA.body_response_agree cdm cdn PR.hostb mixed [] Ca Cb Nh Ex j2 D2))|].
  assert (N : List.length (RQ.asked (jo_px j2)) = 2) by (unfold RQ.asked; rewrite (proj1 (mi_conn _ M)); reflexivity).
  split; [apply (BA.body_settled cdm cdn PR.hostb mixed [] Ca Cb Nh Ex j2 0 1 D2); lia|].
  split; [apply (BA.body_passed_on cdm cdn PR.hostb mixed [] Ca Cb Nh Ex j2 0 0 0 D2)|apply (BA.body_passed_on cdm cdn PR.hostb mixed [] Ca Cb Nh Ex j2 1 0 1 D2)]; rewrite (mi_src _ M); cbn; auto.
Qed.

(** ** Facts *)
Local Abbreviation History := (jo_hist PX ORG mixed []).
Local Abbreviation jsays := (BodyFacts.jsays cdm cdn PR.hostb).
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation from_client := (Line Down ToServer).
Definition nu : nat := Eval vm_compute in List.length wup.
Lemma mixed_history : exists h M, History h M /\ Dom (h M) /\ Mixed (h M).
Proof. destruct mixed_fit as (j1 & j2 & _ & _ & M & _ & D & _). destruct (run_hist _ _ _ _ _ (proj1 D)) as (h & n & H & <-). exists h, n. auto. Qed.
Lemma mixed_read (j : joint PX ORG) m : Dom j -> Mixed j -> m < 2 -> exists a z, jsays j (Got asking m a z Complete true).
Proof.
  intros D A L. assert (E : exists l, nth_error (s_lives (jo_or j)) m = Some l).
  { pose proof (Forall2_length (proj2 (mi_methods _ A))) as Q. cbn in Q. destruct (nth_error (s_lives (jo_or j)) m) as [l|] eqn:E; [eauto|]. apply nth_error_None in E. lia. }
  destruct E as (l & E). do 2 eexists. exact (proj2 (BodyAll.requests_told cdm cdn PR.hostb j m l) E).
Qed.
Theorem mixed_told : exists h M, History h M /\ Dom (h M) /\ Mixed (h M) /\ exists q1 q2, let Told := BodySD.Told (BodySD.Facts_D cdm cdn PR.hostb h M) (BodySD.Deeds_D cdm cdn PR.hostb h M) in
  Told 0 0 q1 0 nu 0 nt 0 nt /\ Told 1 1 q2 nu (nu + nu) nt (nt + nt) nt (nt + nt).
Proof.
  destruct mixed_history as (h & M & H & D & A). exists h, M. do 3 (split; [assumption|]). pose proof host_there as Nh.
  pose proof (BodySD.exchange_told cdm cdn PR.hostb mixed [] cdm_contracts cdn_contracts Nh cdn_expecting h M) as T. pose proof (BodyStop.whole_was_written cdm cdn PR.hostb mixed [] cdm_contracts cdn_contracts Nh cdn_expecting (h M)) as W.
  pose proof (mixed_read _ 0 D A ltac:(lia)) as (a & z & G1). pose proof (mixed_read _ 1 D A ltac:(lia)) as (a' & z' & G2). pose proof (proj1 (W ToServer _ _ _ _ D G1)) as P1. pose proof (proj1 (W ToServer _ _ _ _ D G2)) as P2.
  unfold BodyFacts.jsays in P1, P2. cbn [BodyFacts.says BodyFacts.put] in P1, P2. unfold BodyFacts.on_conn, BodyFacts.att_at in P1, P2. rewrite (proj1 (mi_conn _ A)) in P1, P2. vm_compute in P1, P2. injection P1 as <- <-. injection P2 as <- <-.
  pose proof (proj1 (mi_down _ A)) as Dr. pose proof (proj2 (mi_down _ A)) as Dw. pose proof (proj1 (mi_conn _ A)) as Cn. pose proof (mi_src _ A) as Sr.
  assert (T1 : exists n qc, jsays (h M) (Behalf 0 0 n) /\ jsays (h M) (Answer Down 0 n) /\ BodySD.Told (BodySD.Facts_D cdm cdn PR.hostb h M) (BodySD.Deeds_D cdm cdn PR.hostb h M) 0 n qc 0 nu 0 nt 0 nt).
  { apply (T 0 0 0 nu 0 nt 0 nt D); [vm_compute; lia|vm_compute; lia|vm_compute; lia| |exact G1| | |]; unfold BodyFacts.jsays; cbn [BodyFacts.says BodyFacts.got BodyFacts.put BodyFacts.wrote]; unfold BodyFacts.on_conn, BodyFacts.rd_at, BodyFacts.resp_at; rewrite ?Cn, ?Sr, ?Dr, ?Dw; [cbn; auto|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; lia]. }
  assert (T2 : exists n qc, jsays (h M) (Behalf 0 1 n) /\ jsays (h M) (Answer Down 1 n) /\ BodySD.Told (BodySD.Facts_D cdm cdn PR.hostb h M) (BodySD.Deeds_D cdm cdn PR.hostb h M) 1 n qc nu (nu + nu) nt (nt + nt) nt (nt + nt)).
  { apply (T 1 1 nu (nu + nu) nt (nt + nt) nt (nt + nt) D); [vm_compute; lia|vm_compute; lia|vm_compute; lia| |exact G2| | |]; unfold BodyFacts.jsays; cbn [BodyFacts.says BodyFacts.got BodyFacts.put BodyFacts.wrote]; unfold BodyFacts.on_conn, BodyFacts.rd_at, BodyFacts.resp_at; rewrite ?Cn, ?Sr, ?Dr, ?Dw; [cbn; auto|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; lia]. }
  destruct T1 as (x1 & q1 & B1 & _ & T1). destruct T2 as (x2 & q2 & B2 & _ & T2). unfold BodyFacts.jsays in B1, B2. cbn [BodyFacts.says] in B1, B2. unfold BodyFacts.sent_for, BodyFacts.on_conn in B1, B2. rewrite Cn in B1, B2. cbn in B1, B2. injection B1 as <-. injection B2 as <-. exists q1, q2. split; assumption.
Qed.
(** Of the 66 octets of the first message none is dropped, and its content is
    in the places 57 and 58 alone: the head of the chunk, the octets behind
    its data and the last chunk were taken with the message. *)
Theorem mixed_octets : exists h M, History h M /\ Mixed (h M) /\ let j := h M in let n := X.p_n (jo_px j) in
  (forall q, q < 66 -> jsays j (Consumed from_client q) /\ ~ jsays j (Dropped from_client q)) /\
  (forall z, BodyBytes.BO.ContentPresent n 0 z <-> z = 57%Z \/ z = 58%Z) /\
  (forall z, (54 <= z < 66)%Z -> z <> 57%Z -> z <> 58%Z -> BodyBytes.Framing n 0 z).
Proof.
  destruct mixed_history as (h & M & H & D & A). exists h, M. do 2 (split; [assumption|]). cbv zeta. destruct (mi_first _ A) as (l & El & [(Lb & Lt) _ (Lg & Ls & Lc) Le]).
  assert (Wh : whole (l_end l)) by (unfold whole; rewrite Le; do 3 eexists; reflexivity).
  assert (Pl : place (l_end l) = 66%Z) by (rewrite (place_whole _ Wh); unfold stands; rewrite Le; reflexivity).
  assert (Cp : forall z, BodyBytes.BO.ContentPresent (X.p_n (jo_px (h M))) 0 z <-> z = 57%Z \/ z = 58%Z).
  { intros z. rewrite (BodyBytes.BO.present_in _ _ _ _ _ (BodyBytes.BO.OfLife _ _ _ _ l El eq_refl eq_refl)). rewrite Le. unfold BodyBytes.BO.content_places. rewrite Lc, Ls. cbn [cend got].
    match goal with |- In z ?L <-> _ => let v := eval vm_compute in L in change (In z v <-> z = 57%Z \/ z = 58%Z) end. cbn [In]. intuition lia. }
  split; [|split; [exact Cp|]].
  - intros q L. refine (BodyBytes.message_taken cdm cdn PR.hostb mixed [] (h M) _ cdm _ 0 l q (proj1 D) (BodyBytes.RdProxy _ _ _ _) El Wh _). unfold RQ.first_of, RQ.end_of, shift. rewrite Lb, Lt. unfold stands. rewrite Le. vm_compute. split; [apply Nat.le_0_l|exact L].
  - intros z L N1 N2. destruct (BodyBytes.body_octet cdm cdn PR.hostb mixed [] (h M) _ cdm _ 0 l z (Z.to_nat z) (proj1 D) (BodyBytes.RdProxy _ _ _ _) El Wh) as (_ & [(P & _)|(Fr & _)]); [rewrite Ls, Pl; exact L| | |exact Fr].
    + unfold BodyBytes.NY.OnLine, shift. rewrite Lb, Lt. cbn. lia.
    + apply Cp in P. lia.
Qed.
