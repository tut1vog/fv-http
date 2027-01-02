(** * DELTA-D2-C1 (file ServeTwo): an origin that answers early, and reads on
      after nginx has gone (D2-29)

    One execution of [OuterWorld.phist_o] from its start, with clients that
    read by the rules of RFC 9112.  Every step of an origin is one of the
    configuration "return 200" ([NgxServe.serves]).
    - Client 1 sends a POST with a body of two octets, and nginx writes its
      request whole on connection 0.  Of it the head and one octet of the body
      have come to the origin.  It discards that octet, answers, and sends the
      response.  nginx passes it on and keeps the connection; client 1 has its
      answer.  Now ([m1]) the request at the origin is answered, and read in
      part;
    - client 2 sends a HEAD.  nginx lends it connection 0, writes the request
      whole, and then this connection fails for it: the attempt is given up
      and the connection closed, and a second attempt begins on connection 1.
      Until now ([m2]) the origin of connection 0 did nothing, and has nothing
      of the HEAD;
    - the origin of connection 1 reads the HEAD and answers, and client 2 has
      this answer.  Then the origin of connection 0 goes on: it reads the other
      octet of the POST, ends its body, reads the HEAD that nginx gave up, and
      answers it too.  No client gets anything of this last response.

    [serve_beside] says so of the states, and [may_end] that at [m1] the
    origin can as well close the connection, so that the request of client 1
    is answered and never read whole.

    The topology is that of the baseline, with one address of the origin.  The
    octets are chosen, the steps are those of the model; no program was run.
    Nothing is said of desynchronisation.  No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require NgxPassed.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxBodies NgxChunkNormal.
From DMNginx Require NgxChunk NgxEnds NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyWide NgxProxyChunk.
From DMJoint Require Import PairRun PairTwo ServeRun.
From DMJoint Require ReqAgree ReqMade ChunkRun.
From IVPair Require Import Near PoolView PoolLoans PoolWorld WholeWit PoolTwo PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld OuterFacts OuterSides.
From IVPair Require ClientRun ChunkTwo TryConn TryBook TryFacts TryTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module Y := DMNgxProxy.NgxProxyChunk.
Module CX := DMJoint.ChunkRun.
Module NB := DMNginx.NgxChunk.
Module NV := DMNginx.NgxServe.
Module NE := DMNginx.NgxEnds.
Module C2 := IVPair.ChunkTwo.
Module TB := IVPair.TryBook.
Module TF := IVPair.TryFacts.
Module TT := IVPair.TryTwo.

(** ** One client at work, with origins of one configuration *)
Local Abbreviation returns := (fun c => In c (NV.codes_of NV.Returns)).
Local Abbreviation Kp := (fun x => x = ck1 \/ x = ck2).
Local Abbreviation Lp := (fun _ : SE.copied => False).
Section GO.
Variables (rd : nat -> reading) (w0 : oworld) (K : nat).
Hypothesis T0 : forall j, j <> K -> q_tx (m_cl (o_px w0) j) = None.
Local Abbreviation Pool := (pstep_o rd cdp cds hostb).
Definition Step (w w' : oworld) : Prop := Pool w w' /\ forall c, NV.serve_run cds returns (o_or w c) -> NV.serve_run cds returns (o_or w' c).
Local Abbreviation Stage := (TT.Stage w0 K).
Lemma go_px w ev n tx sr cs os wh p' : Stage w ev (Cl n tx sr) cs os wh -> Y.pbody cdp zsb (X.P n cs tx sr) p' -> covers_down (X.p_n p') (sent ev) -> TT.Lines (X.p_cs p') os ->
  exists w', star Step w w' /\ Stage w' ev (Cl (X.p_n p') (X.p_tx p') (X.p_src p')) (X.p_cs p') os (fun c => wh c ++ repeat K (asked_on (X.p_cs p') c - asked_on cs c)).
Proof.
  intros [A B C D E F] S Cv L. exists (OWorld (o_ev w) (after (o_px w) K p') (o_or w)). split.
  - apply star_one. split; [|auto]. apply (OwPool rd cdp cds hostb w K p').
    + unfold as_one. rewrite B, C. exact S.
    + intros j c N T. rewrite (proj2 (F j N)), (T0 j N) in T. discriminate T.
    + rewrite A. exact Cv.
    + intros c u U. rewrite D. exact (L c u U).
  - split; cbn [o_ev o_px o_or]; auto.
    + apply after_at.
    + intros c. cbn [after m_who]. now rewrite E, C.
    + intros j N. rewrite after_off by exact N. exact (F j N).
Qed.
Lemma go_old w ev n tx sr cs os wh p' : Stage w ev (Cl n tx sr) cs os wh -> X.pstep cdp zsb (X.P n cs tx sr) p' -> CX.ReadWhole n -> covers_down (X.p_n p') (sent ev) -> TT.Lines (X.p_cs p') os ->
  exists w', star Step w w' /\ Stage w' ev (Cl (X.p_n p') (X.p_tx p') (X.p_src p')) (X.p_cs p') os (fun c => wh c ++ repeat K (asked_on (X.p_cs p') c - asked_on cs c)).
Proof. intros G S Wh. exact (go_px _ _ _ _ _ _ _ _ _ G (CX.whole_old Kp Lp _ p' S Wh)). Qed.
Lemma go_sides w ev a b tx sr cs os wh : Stage w ev (Cl a tx sr) cs os wh -> zs2 ck1 ck2 a b -> covers_down b (sent ev) -> TT.Lines cs os -> exists w', star Step w w' /\ Stage w' ev (Cl b tx sr) cs os wh.
Proof.
  intros G Z Cv L. induction Z as [|b d _ IH S]; [exists w; split; [apply star_refl|exact G]|]. destruct (IH (covers_less _ _ _ _ S Cv)) as (v & Sv & Gv).
  destruct (go_px v ev b tx sr cs os wh (X.P d cs tx sr) Gv) as (v' & S' & G'); [|exact Cv|exact L|].
  - exact (Y.YOld _ _ _ _ (DMNgxProxy.NgxProxyWide.WBase _ _ _ _ (X.PSide _ _ _ _ _ _ _ S) (fun _ => CX.side_not_headed _ _ _ S)) (side_resp _ _ _ S)).
  - exists v'. split; [exact (star_app _ _ _ _ Sv S')|]. refine (TT.stage_who _ _ _ _ _ _ _ _ _ G' _). intros c. cbn [X.p_cs]. rewrite Nat.sub_diag. apply app_nil_r.
Qed.
Lemma go_ors w ev q cs os wh c u a b : Stage w ev q cs os wh -> nth_error cs c = Some u -> os c = a -> gos a b -> covers_down b (X.u_wire u) -> exists w', star Step w w' /\ Stage w' ev q cs (put c b os) wh.
Proof.
  intros G U Ea Z. induction Z as [|b d _ IH (S & Cb)]; intros Cv.
  - exists w. split; [apply star_refl|]. refine (TT.stage_or _ _ _ _ _ _ _ _ _ G _). intros i. destruct (Nat.eq_dec i c) as [->|N]; [now rewrite put_at|now rewrite put_off].
  - destruct (IH (Cb _ Cv)) as (v & Sv & [A B C D E F]). exists (OWorld (o_ev v) (o_px v) (put c d (o_or v))). split.
    + refine (star_app _ _ _ _ Sv (star_one _ _ _ _)). assert (Ob : o_or v c = b) by (rewrite D; apply put_at). split.
      * apply (OwOrigin rd cdp cds hostb v c u d); [rewrite C; exact U|rewrite Ob; exact (proj1 S)|]. exists (X.u_wire u). split; [apply starts_refl|exact Cv].
      * intros i R. cbn [o_or]. destruct (Nat.eq_dec i c) as [->|N]; [rewrite put_at; rewrite Ob in R; exact (NV.SvRS _ _ _ _ R S)|rewrite put_off by exact N; exact R].
    + split; cbn [o_ev o_px o_or]; auto. intros i. destruct (Nat.eq_dec i c) as [->|N]; [now rewrite !put_at|]. rewrite !put_off by exact N. rewrite D. now apply put_off.
Qed.
Lemma go_cl w ev n tx sr cs os wh e : Stage w ev (Cl n tx sr) cs os wh -> Can (s_wire n) (s_shut n = true) ev e -> rd K ev e -> exists w', star Step w w' /\ Stage w' (ev ++ [e]) (Cl n tx sr) cs os wh.
Proof.
  intros [A B C D E F] Cn R. exists (OWorld (put K (ev ++ [e]) (o_ev w)) (o_px w) (o_or w)). split.
  - apply star_one. split; [|auto]. apply (OwClient rd cdp cds hostb w K e); [unfold side_o; rewrite B, A; exact Cn|rewrite A; exact R|rewrite A; apply put_at|intros j N; exact (put_off _ _ _ _ N)].
  - split; cbn [o_ev o_px o_or]; auto; [apply put_at|]. intros j N. rewrite put_off by exact N. exact (F j N).
Qed.
End GO.

(** ** What the clients do, and the connections *)
Definition xsend : list xdo := [ExMeans 0 cl2 (Some rq2)] ++ [ExSends cl2].
Definition xdone : list xdo := (xsend ++ [ExGets wtext]) ++ [ExUses (Some 0) (Some rs2) 0 n2 true MSend].
Definition xhead : list xdo := [ExMeans 0 cl1 (Some rq1)] ++ [ExSends cl1].
Definition xgot : list xdo := (xhead ++ [ExGets wdown]) ++ [ExUses (Some 0) (Some rs1) 0 n1 true MSend].
Definition a_post : X.att := X.Att 0 0 up2.
Definition a_lost : X.att := X.Att 0 (len up2) up1.
Definition r_post : X.rd := X.Rd 0 (Some n2) true 0.
(** Connection 0 after the POST; the same, closed, with the HEAD; and
    connection 1. *)
Definition kept0 : X.uconn := X.Uc (octz wtext) n2 up2 true [a_post] [r_post].
Definition conn0 : X.uconn := X.Uc (octz wtext) n2 (up2 ++ up1) false [a_post; a_lost] [r_post].
Definition world0 : oworld := OWorld (fun _ => []) m0 (fun _ => s0).

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Local Abbreviation hist := (phist_o rfc cdp cds hostb).
Local Abbreviation Star := (star (Step rfc)).
Local Ltac lines := let c := fresh in let u := fresh in let Q := fresh in intros c u Q; destruct c as [|[|[|c]]]; try discriminate Q; try (destruct c; discriminate Q); injection Q as <-.
Local Ltac flatc L := apply cover_flat; [vm_compute; reflexivity|exact L].

(** ** The POST of client 1, answered early *)
Theorem post_early : exists w l4 b oa, Star world0 w /\
  TT.Stage world0 1 w xdone (Cl b None [(0, Some (0, 0))]) [kept0] (fun c => match c with 0 => oa | _ => s0 end) (fun c => match c with 0 => [1] | _ => [] end) /\ s_lives b = [l4] /\ X.body_chunked (ReqAgree.life_obj l4) = false /\ TT.Open_ctl b /\
  exists m q lh tr, oa = part_state m q lh tr true wtext [ev0] Fpart /\ Left m kpart /\ got (c_ph m) = upart.
Proof.
  assert (T0 : forall j, j <> 1 -> q_tx (m_cl (o_px world0) j) = None) by reflexivity.
  destruct c_alone as (m2 & s2 & C2_). destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ (start_in [] cr2 fresh0) cr2 None cr2 [] [] [] [] C2_) as (F2 & P2). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr2) P2) as P2'. clear P2. cbn [app] in P2'.
  pose proof (zs2_lost _ _ _ _ P2' eq_refl : lost F2 = 0%Z) as L2. pose proof (TT.whole_of_read _ _ _ _ _ _ _ _ _ _ _ C2_) as Wc.
  set (b2 := start_in [] cr2 fresh0) in *. set (o2 := Obj s2 true false false [] false true b2 (Some m2) cr2) in *. set (l4 := Life b2 m2 s2 cr2 cr2) in *. set (na := N (Some o2) None [] false cr2 [] false kback [l4] [] F2) in *.
  assert (Wn : CX.ReadWhole na) by (exists o2; split; [reflexivity|exact Wc]).
  assert (T2 : X.up_text zsb o2 up2).
  { exists wline. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2_)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o2 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2_)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2_)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2_), (r1_at _ _ _ _ _ _ _ _ _ _ _ C2_). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C2_) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  assert (cna : covers_down na (sent xsend)) by flatc L2.
  destruct part_answered as (m & q & lh & tr & Lf & Gm & _ & O1 & O2).
  assert (Cp : forall sn w E, covers_down (part_state m q lh tr sn w E Fpart) up2).
  { intros sn w E. split; [exists ulast; vm_compute; reflexivity|]. unfold read_to. cbn [part_state s_got s_octs]. vm_compute. discriminate. }
  assert (G0 : TT.Stage world0 1 world0 [] (Cl s0 None []) [] (fun _ => s0) (fun _ => [])) by (split; auto).
  destruct (go_cl rfc world0 1 _ _ _ _ _ _ _ _ (ExMeans 0 cl2 (Some rq2)) G0 Logic.I Logic.I) as (w1 & S1 & G1).
  destruct (go_cl rfc world0 1 _ _ _ _ _ _ _ _ (ExSends cl2) G1 eq_refl Logic.I) as (w2 & S2 & G2). change (([] ++ [ExMeans 0 cl2 (Some rq2)]) ++ [ExSends cl2]) with xsend in G2.
  destruct (go_sides rfc world0 1 T0 _ _ _ na _ _ _ _ _ G2 P2' cna ltac:(intros c u Q; destruct c; discriminate Q)) as (w3 & S3 & G3).
  destruct (go_old rfc world0 1 T0 _ _ _ _ _ _ _ _ (X.P na [] (Some (X.Tx 0 up2 0 X.TWait)) []) G3) as (w4 & S4 & G4); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T2]|exact Wn|exact cna|intros c u Q; destruct c; discriminate Q|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G4.
  destruct (go_old rfc world0 1 T0 _ _ _ _ _ _ _ _ _ G4 (X.PConnect cdp zsb na [] [] 0 up2)) as (w5 & S5 & G5); [exact Wn|exact cna|lines; exists []; reflexivity|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G5.
  destruct (go_old rfc world0 1 T0 _ _ _ _ _ _ _ _ _ G5 (X.PWrite cdp zsb na [X.asks X.uc0 0 up2] [] 0 up2 0 (X.THead 0 false) 0 _ up2 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))) as (w6 & S6 & G6); [exact Wn|exact cna|lines; exists []; reflexivity|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G6.
  set (uw := X.Uc [] 0 up2 true [a_post] []). set (oa := part_state m q lh tr true wtext [ev0] Fpart).
  destruct (go_ors rfc world0 1 _ _ _ _ _ _ 0 uw s0 oa G6 eq_refl eq_refl (gos_app _ _ _ O1 O2) (Cp _ _ _)) as (w7 & S7 & G7).
  assert (Ga : exists z, octz (s_wire oa) = octz wtext ++ z) by (exists []; rewrite app_nil_r; reflexivity).
  destruct (go_old rfc world0 1 T0 _ _ _ _ _ _ _ _ _ G7 (X.PRecv cdp zsb na [uw] [] (Some (X.Tx 0 up2 (len up2) (X.THead 0 false))) 0 uw (octz wtext) eq_refl eq_refl eq_refl ltac:(discriminate))) as (w8 & S8 & G8); [exact Wn|exact cna|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G8.
  destruct head_ok as (H1 & H2 & H3 & _). set (uf := X.Uc wback 0 up2 true [a_post] []).
  set (nb := N (Some (Obj s2 true false true [] true true b2 (Some m2) cr2)) None wdown false cr2 [] false kback [l4] [OutEv 0 true wdown Open] F2).
  set (nc := N (Some (Obj s2 true false true whello false true b2 (Some m2) cr2)) None wdown false cr2 [] false kback [l4] [OutEv 0 true wtext Whole] F2).
  set (u3 := X.Uc wback (len wdown) up2 true [a_post] [X.Rd 0 None true 0]).
  assert (Gb : exists z, octz (s_wire oa) = wback ++ z) by (exists []; rewrite app_nil_r; reflexivity).
  destruct (go_old rfc world0 1 T0 _ _ _ _ _ _ _ _ (X.P nb [u3] (Some (X.Tx 0 up2 (len up2) (X.TBody 0 (X.FLen 5) X.Plain false))) [(0, Some (0, 0))]) G8) as (w9 & S9 & G9); [|exact Wn|flatc L2|lines; exact Gb|].
  { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb na nb [uf] [] 0 up2 (len up2) 0 false uf whead_read (X.Deci (Some 5%Z) false false) wpost o2 wline X.Plain [(n_length, [x35])] false [] [] [] eq_refl H1 _ _ H3 eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2_) (r1_line _ _ _ _ _ _ _ _ _ _ _ C2_) eq_refl _ (Forall_nil _) _) _ _); [rewrite H2; discriminate|rewrite H2; discriminate|discriminate| |reflexivity].
    cbv zeta. rewrite (proj1 down_ok : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o2) = wdown). exact (NAnswer wdown [] true s2 false true b2 (Some m2) cr2 None [] cr2 [] false kback [l4] [] F2 ltac:(discriminate)). }
  cbn [X.p_n X.p_cs X.p_tx X.p_src] in G9. assert (Wb : CX.ReadWhole nb) by (eexists; split; [reflexivity|exact Wc]). assert (Wd : CX.ReadWhole nc) by (eexists; split; [reflexivity|exact Wc]).
  destruct (go_old rfc world0 1 T0 _ _ _ _ _ _ _ _ (X.P nc [kept0] (Some (X.Tx 0 up2 (len up2) (X.TDone 0 false))) [(0, Some (0, 0))]) G9) as (w10 & S10 & G10); [|exact Wb|flatc L2|lines; exact Ga|].
  { refine (X.PData cdp zsb nb nc [u3] [(0, Some (0, 0))] 0 up2 (len up2) 0 (X.FLen 5) X.Plain false u3 5 whello (X.FLen 0) eq_refl (X.EatLen 5 (SW.codes "hello"%string) [] ltac:(discriminate) ltac:(vm_compute; discriminate)) _).
    cbv zeta. change (X.piece whello Whole nb nc). apply (X.NPiece whello Whole s2 false [] true b2 (Some m2) cr2 None wdown cr2 [] false kback [l4] [] F2 0 wdown). left. discriminate. }
  cbn [X.p_n X.p_cs X.p_tx X.p_src] in G10.
  destruct (go_old rfc world0 1 T0 _ _ _ _ _ _ _ _ _ G10 (X.PKeep cdp zsb nc [kept0] [(0, Some (0, 0))] 0 up2 0 _ eq_refl eq_refl)) as (w11 & S11 & G11); [exact Wd|flatc L2|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G11.
  set (nz := N (Some (Obj s2 true false true [] false true b2 (Some m2) cr2)) None [] false cr2 wtext false kback [l4] [OutEv 0 true wtext Whole] F2).
  assert (Zd : zs2 ck1 ck2 nc nz).
  { eapply ZtS; [eapply ZtS; [apply Zt0|]|].
    - exact (NPass cdp s2 true false true whello [] false true _ (Some m2) cr2 None wdown cr2 [] false kback [l4] _ F2 ltac:(discriminate)).
    - exact (NSend cdp (Obj s2 true false true [] false true _ (Some m2) cr2) None wtext [] cr2 [] false kback [l4] _ F2 ltac:(discriminate)). }
  destruct (go_sides rfc world0 1 T0 _ _ _ nz _ _ _ _ _ G11 Zd ltac:(flatc L2) ltac:(lines; exact Ga)) as (w12 & S12 & G12).
  destruct (go_cl rfc world0 1 _ _ _ _ _ _ _ _ (ExGets wtext) G12) as (w13 & S13 & G13); [split; [reflexivity|split; [reflexivity|exists []; reflexivity]]|exact Logic.I|].
  destruct (go_cl rfc world0 1 _ _ _ _ _ _ _ _ (ExUses (Some 0) (Some rs2) 0 n2 true MSend) G13) as (w14 & S14 & G14).
  { vm_compute. lia. }
  { split; [left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists rq2, [], CKeep. split; [reflexivity|]. split; [exact (reads2 ro)|]. split; vm_compute; reflexivity. }
  exists w14, l4, nz, oa. split.
  { repeat first [eassumption|eapply star_app; [eassumption|]]. }
  split; [refine (TT.stage_who _ _ _ _ _ _ _ _ _ (TT.stage_or _ _ _ _ _ _ _ _ _ G14 _) _); intros [|[|c]]; reflexivity|]. split; [reflexivity|].
  split; [unfold X.body_chunked, ReqAgree.life_obj; cbn [o_c l4 l_end]; rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2_)); reflexivity|]. split; [repeat split|]. exists m, q, lh, tr. auto.
Qed.

(** ** The HEAD of client 2, tried twice; and the first origin goes on *)
Theorem head_late w oa : o_ev w 2 = [] -> m_cl (o_px w) 2 = Cl s0 None [] -> (forall j, j <> 2 -> q_tx (m_cl (o_px w) j) = None) -> m_cs (o_px w) = [kept0] ->
  (forall c, o_or w c = match c with 0 => oa | _ => s0 end) -> (forall c, m_who (o_px w) c = match c with 0 => [1] | _ => [] end) ->
  (exists m q lh tr, oa = part_state m q lh tr true wtext [ev0] Fpart /\ Left m kpart /\ got (c_ph m) = upart) ->
  exists v w' b l2 ob oc l0 l1 k1, Star w v /\ Star v w' /\ (nth_error (m_cs (o_px v)) 0 = Some conn0 /\ o_or v 0 = oa /\ q_tx (m_cl (o_px v) 2) = Some (X.Tx 0 up1 0 (X.THead 1 false)) /\ m_who (o_px v) 0 = [1; 2]) /\
    TT.Stage w 2 w' xgot (Cl b None [(0, Some (1, 0))]) [conn0; first_] (fun c => match c with 0 => ob | 1 => oc | _ => s0 end) (fun c => match c with 0 => [1; 2] | 1 => [2] | _ => [] end) /\
    (s_lives b = [l2] /\ X.body_chunked (ReqAgree.life_obj l2) = false /\ TT.Open_ctl b) /\
    (s_lives ob = [l0; l1] /\ s_resp ob = [ev0; OutEv 1 true wdown Whole] /\ s_got ob = octz (up2 ++ up1) /\ s_wire ob = wtext ++ wdown /\ TT.Open_ctl ob) /\ (s_lives oc = [k1] /\ s_got oc = octz up1 /\ TT.Open_ctl oc).
Proof.
  intros Ev Ecl T0 Ecs Eor Ewh (m & q & lh & tr & Eoa & Lf & Gm).
  destruct c_first as (m1 & s1 & C1). destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ (start_in [] cr1 fresh0) cr1 None cr1 [] [] [] [] C1) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr1) P1) as P1'. clear P1. cbn [app] in P1'.
  pose proof (zs2_lost _ _ _ _ P1' eq_refl : lost F1 = 0%Z) as L1. pose proof (TT.whole_of_read _ _ _ _ _ _ _ _ _ _ _ C1) as Wc. destruct head_response as (_ & _ & _ & _ & _ & _ & Hr & Hn & Hd & _).
  set (b1 := start_in [] cr1 fresh0) in *. set (o1 := Obj s1 true false false [] false true b1 (Some m1) cr1) in *. set (l2 := Life b1 m1 s1 cr1 cr1) in *. set (na := N (Some o1) None [] false cr1 [] false kback [l2] [] F1) in *.
  assert (Wn : CX.ReadWhole na) by (exists o1; split; [reflexivity|exact Wc]).
  assert (T1 : X.up_text zsb o1 up1).
  { exists lhead. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o1 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1), (r1_at _ _ _ _ _ _ _ _ _ _ _ C1). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C1) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  (* the two origins *)
  destruct (reads_late m q lh tr Fpart Lf Gm eq_refl) as (v1 & w1 & l0 & l1 & G1 & M1 & _ & _ & _ & O1). destruct head_answered as (v2 & w2 & k1 & G2 & M2 & _ & _ & O2). rewrite <- Eoa in O1.
  set (ob := late_state w1 v1 l0 l1 G1) in *. set (oc := head_state w2 v2 k1 G2) in *. set (e1 := OutEv 0 true wdown Whole).
  assert (cna : covers_down na (sent xhead)) by flatc L1. assert (cob : covers_down ob (up2 ++ up1)) by flatc M1. assert (coc : covers_down oc up1) by flatc M2.
  assert (Ga : exists z, octz (s_wire oa) = octz wtext ++ z) by (exists []; rewrite Eoa, app_nil_r; reflexivity).
  assert (Gb : exists z, octz (s_wire ob) = octz wtext ++ z) by (exists (octz wdown); vm_compute; reflexivity).
  assert (Gc : exists z, octz (s_wire oc) = octz wdown ++ z) by (exists []; rewrite app_nil_r; reflexivity).
  set (os0 := fun c : nat => match c with 0 => oa | _ => s0 end).
  assert (G0 : TT.Stage w 2 w [] (Cl s0 None []) [kept0] os0 (fun c => match c with 0 => [1] | _ => [] end)) by (split; auto).
  destruct (go_cl rfc w 2 _ _ _ _ _ _ _ _ (ExMeans 0 cl1 (Some rq1)) G0 Logic.I Logic.I) as (x1 & S1 & G1_). destruct (go_cl rfc w 2 _ _ _ _ _ _ _ _ (ExSends cl1) G1_ eq_refl Logic.I) as (x2 & S2 & G2_). change (([] ++ [ExMeans 0 cl1 (Some rq1)]) ++ [ExSends cl1]) with xhead in G2_.
  destruct (go_sides rfc w 2 T0 _ _ _ na _ _ _ _ _ G2_ P1' cna ltac:(lines; exact Ga)) as (x3 & S3 & G3).
  destruct (go_old rfc w 2 T0 _ _ _ _ _ _ _ _ (X.P na [kept0] (Some (X.Tx 0 up1 0 X.TWait)) []) G3) as (x4 & S4 & G4); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T1]|exact Wn|exact cna|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G4.
  (* the first attempt *)
  destruct (go_old rfc w 2 T0 _ _ _ _ _ _ _ _ _ G4 (X.PReuse cdp zsb na [kept0] [] 0 up1 0 kept0 eq_refl eq_refl eq_refl)) as (x5 & S5 & G5); [exact Wn|exact cna|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G5.
  destruct (go_old rfc w 2 T0 _ _ _ _ _ _ _ _ _ G5 (X.PWrite cdp zsb na [X.asks kept0 0 up1] [] 0 up1 0 (X.THead 0 true) 0 _ up1 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))) as (x6 & S6 & G6); [exact Wn|exact cna|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G6.
  destruct (go_old rfc w 2 T0 _ _ _ _ _ _ _ _ _ G6 (X.PRetry cdp zsb na [X.Uc (octz wtext) n2 (up2 ++ up1) true [a_post; a_lost] [r_post]] [] 0 up1 _ 0 _ mhead eq_refl ltac:(exists o1; split; [reflexivity|exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1)]) ltac:(right; vm_compute; intuition discriminate))) as (x7 & S7 & G7); [exact Wn|exact cna|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G7.
  destruct (go_old rfc w 2 T0 _ _ _ _ _ _ _ _ _ G7 (X.PConnect cdp zsb na [conn0] [] 0 up1)) as (x8 & S8 & G8); [exact Wn|exact cna|lines; [exact Ga|exists []; reflexivity]|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G8.
  (* the second *)
  destruct (go_old rfc w 2 T0 _ _ _ _ _ _ _ _ _ G8 (X.PWrite cdp zsb na [conn0; X.asks X.uc0 0 up1] [] 0 up1 0 (X.THead 1 false) 1 _ up1 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))) as (x9 & S9 & G9); [exact Wn|exact cna|lines; [exact Ga|exists []; reflexivity]|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G9.
  set (uw := X.Uc [] 0 up1 true [a1] []).
  destruct (go_ors rfc w 2 _ _ _ _ _ _ 1 uw s0 oc G9 eq_refl eq_refl O2 coc) as (x10 & S10 & G10).
  destruct (go_old rfc w 2 T0 _ _ _ _ _ _ _ _ _ G10 (X.PRecv cdp zsb na [conn0; uw] [] (Some (X.Tx 0 up1 (len up1) (X.THead 1 false))) 1 uw (octz wdown) eq_refl eq_refl eq_refl ltac:(discriminate))) as (x11 & S11 & G11); [exact Wn|exact cna|lines; [exact Ga|exact Gc]|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G11.
  set (nw := N (Some (Obj s1 true false true [] false true b1 (Some m1) cr1)) None wdown false cr1 [] false kback [l2] [e1] F1). assert (Ww : CX.ReadWhole nw) by (eexists; split; [reflexivity|exact Wc]).
  destruct (go_old rfc w 2 T0 _ _ _ _ _ _ _ _ (X.P nw [conn0; first_] (Some (X.Tx 0 up1 (len up1) (X.TDone 1 false))) [(0, Some (1, 0))]) G11) as (x12 & S12 & G12); [|exact Wn|flatc L1|lines; [exact Ga|exact Gc]|].
  { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb na nw [conn0; X.Uc (octz wdown) 0 up1 true [a1] []] [] 0 up1 (len up1) 1 false _ whead_read (X.Deci (Some 5%Z) false false) mhead o1 lhead X.Plain [(n_length, [x35])] false [] [] [] eq_refl Hr _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1) (r1_line _ _ _ _ _ _ _ _ _ _ _ C1) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; discriminate|vm_compute; discriminate|discriminate| |reflexivity].
    cbv zeta. rewrite (down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o1) = wdown). exact (NAnswer wdown [] false s1 false true b1 (Some m1) cr1 None [] cr1 [] false kback [l2] [] F1 ltac:(discriminate)). }
  cbn [X.p_n X.p_cs X.p_tx X.p_src] in G12.
  destruct (go_old rfc w 2 T0 _ _ _ _ _ _ _ _ _ G12 (X.PKeep cdp zsb nw [conn0; first_] [(0, Some (1, 0))] 0 up1 1 _ eq_refl eq_refl)) as (x13 & S13 & G13); [exact Ww|flatc L1|lines; [exact Ga|exact Gc]|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G13.
  set (nz := N (Some (Obj s1 true false true [] false true b1 (Some m1) cr1)) None [] false cr1 wdown false kback [l2] [e1] F1).
  assert (Zd : zs2 ck1 ck2 nw nz) by (eapply ZtS; [apply Zt0|]; exact (NSend cdp (Obj s1 true false true [] false true b1 (Some m1) cr1) None wdown [] cr1 [] false kback [l2] [e1] F1 ltac:(discriminate))).
  destruct (go_sides rfc w 2 T0 _ _ _ nz _ _ _ _ _ G13 Zd ltac:(flatc L1) ltac:(lines; [exact Ga|exact Gc])) as (x14 & S14 & G14).
  destruct (go_cl rfc w 2 _ _ _ _ _ _ _ _ (ExGets wdown) G14) as (x15 & S15 & G15); [split; [reflexivity|split; [reflexivity|exists []; reflexivity]]|exact Logic.I|].
  destruct (go_cl rfc w 2 _ _ _ _ _ _ _ _ (ExUses (Some 0) (Some rs1) 0 n1 true MSend) G15) as (x16 & S16 & G16).
  { vm_compute. lia. }
  { split; [left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists rq1, [], CKeep. split; [reflexivity|]. split; [exact (reads1 ro)|]. split; vm_compute; reflexivity. }
  (* the first origin *)
  destruct (go_ors rfc w 2 _ _ _ _ _ _ 0 conn0 oa ob G16 eq_refl eq_refl O1 cob) as (x17 & S17 & G17).
  exists x8, x17, nz, l2, ob, oc, l0, l1, k1. split; [repeat first [eassumption|eapply star_app; [eassumption|]]|]. split; [repeat first [eassumption|eapply star_app; [eassumption|]]|].
  split; [split; [rewrite (TT.sg_cs _ _ _ _ _ _ _ _ G8); reflexivity|split; [exact (TT.sg_or _ _ _ _ _ _ _ _ G8 0)|split; [rewrite (TT.sg_cl _ _ _ _ _ _ _ _ G8); reflexivity|rewrite (TT.sg_who _ _ _ _ _ _ _ _ G8); reflexivity]]]|].
  split; [refine (TT.stage_who _ _ _ _ _ _ _ _ _ (TT.stage_or _ _ _ _ _ _ _ _ _ G17 _) _); intros [|[|[|c]]]; cbn; rewrite ?app_nil_r; try reflexivity; destruct c; reflexivity|].
  split; [split; [reflexivity|unfold X.body_chunked, ReqAgree.life_obj; cbn [o_c l2 l_end]; rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)); split; [reflexivity|repeat split]]|]. split; [repeat split; vm_compute; reflexivity|split; [reflexivity|split; [vm_compute; reflexivity|repeat split]]].
Qed.

(** ** All of it *)
Local Abbreviation Trun := (TB.trun cdp zsb).
(** The origin of a connection with its request answered, and read in part. *)
Definition Early (o : st) : Prop := s_resp o = [ev0] /\ s_wire o = wtext /\ NV.reading_of o 0 = NV.RPart /\ NV.Answered o 0 /\ NE.OriginRequestOpen o 0 /\ s_got o = upart.
(** What is said of it; [L] and [T] are the books of [TryBook] at the last
    moment. *)
Definition Late (h : nat -> oworld) (m1 m2 M : nat) (L : list deal) (T : list TB.entry) : Prop := let w := h M in let s := o_px w in
  (* each origin is at each moment in an execution of the configuration "return 200" *)
  (forall n c, n <= M -> NV.serve_run cds returns (o_or (h n) c)) /\
  (* at [m1] client 1 has its answer.  nginx wrote the request whole; the origin has all but the last octet, and read a part of the body *)
  (o_ev (h m1) 1 = xdone /\ made_by (shown (h m1)) 1 0 (Passed 0 0 0) /\ nth_error (m_cs (o_px (h m1))) 0 = Some kept0 /\ TF.on_wire kept0 a_post = up2 /\ Early (o_or (h m1) 0)) /\
  (* at [m2] the HEAD of client 2 was given up on connection 0: written whole, the connection closed.  The origin is as it was *)
  (nth_error (m_cs (o_px (h m2))) 0 = Some conn0 /\ X.u_open conn0 = false /\ TF.on_wire conn0 a_lost = up1 /\ o_or (h m2) 0 = o_or (h m1) 0 /\ TF.at_origin (o_or (h m2) 0) a_lost = [] /\
   In (TB.End 0 1 2 0 TB.FAgain) T /\ In (TB.End 1 0 2 0 TB.FDone) T) /\
  (* later it read the POST to its end, and the HEAD too, and answered that one; nginx has nothing of this answer *)
  (nth_error (m_cs s) 0 = Some conn0 /\ NV.reading_of (o_or w 0) 0 = NV.RWhole /\ NV.reading_of (o_or w 0) 1 = NV.RWhole /\ NV.Answered (o_or w 0) 1 /\ TF.at_origin (o_or w 0) a_lost = octz up1 /\
   s_wire (o_or w 0) = wtext ++ wdown /\ X.u_got conn0 = octz wtext /\ forall k i x, ~ made_by (shown w) k i (Passed 0 x 1)) /\
  (* client 2 has the answer of the other origin, which read the HEAD too *)
  (o_ev w 2 = xgot /\ made_by (shown w) 2 0 (Passed 1 0 0) /\ NV.reading_of (o_or w 1) 0 = NV.RWhole /\ TF.at_origin (o_or w 1) a1 = octz up1) /\
  (* nginx tried the POST once and the HEAD twice *)
  (forall c j k n, TB.Tried s c j k n -> (c = 0 /\ j = 0 /\ k = 1) \/ (c = 0 /\ j = 1 /\ k = 2) \/ (c = 1 /\ j = 0 /\ k = 2)) /\
  Sendable hostb s.
(** And more of some moments, for the layer of [TcpWorld] (DELTA-O91): at [m2]
    client 2 has its second connection; and no end was found by anyone, up to
    the last moment. *)
Record Moments (h : nat -> oworld) (m2 M : nat) : Prop := mkMoments {
  mo_read : NgxSide.read_to (o_or (h m2) 0) = Z.of_nat (len upart);
  mo_first : q_tx (m_cl (o_px (h m2)) 2) = Some (X.Tx 0 up1 0 (X.THead 1 false)) /\ m_who (o_px (h m2)) 0 = [1; 2];
  mo_seen : forall k, seen (o_ev (h M) k) = EOpen;
  mo_side : forall k, TT.Open_ctl (side_o (h M) k); mo_or : forall c, TT.Open_ctl (o_or (h M) c);
  mo_cs : m_cs (o_px (h M)) = [conn0; first_] }.
Theorem serve_told : exists h m1 m2 M, hist h M /\ m1 <= m2 /\ m2 <= M /\ (forall L T, Trun (o_px (h M)) L T -> Late h m1 m2 M L T) /\ Moments h m2 M.
Proof.
  destruct post_early as (w1 & l4 & b1 & oa & S1 & [A1 A2 A3 A4 A5 A6] & Li4 & Ch4 & Kb1 & Pa).
  destruct (head_late w1 oa) as (v & w & b2 & l2 & ob & oc & l0 & l1 & k1 & S2 & S3 & (V1 & V2 & V3 & V4) & [B1 B2 B3 B4 B5 B6] & (Li2 & Ch2 & Kb2) & (Ob1 & Ob2 & Ob3 & Ob4 & Kob) & (Oc1 & Oc2 & Koc)).
  { exact (proj1 (A6 2 ltac:(discriminate))). } { exact (proj2 (A6 2 ltac:(discriminate))). }
  { intros j _. destruct (Nat.eq_dec j 1) as [->|N]; [rewrite A2; reflexivity|rewrite (proj2 (A6 j N)); reflexivity]. }
  { exact A3. } { exact A4. } { exact A5. } { exact Pa. }
  destruct (star_on (Step rfc) (fun _ => world0) 0 w1 ltac:(intros n Ln; lia) S1) as (h1 & m1 & _ & Z1 & H1 & E1).
  rewrite <- E1 in S2. destruct (star_on (Step rfc) h1 m1 v H1 S2) as (h2 & m2 & Lm & Z2 & H2 & E2).
  rewrite <- E2 in S3. destruct (star_on (Step rfc) h2 m2 w H2 S3) as (h & M & LM & Z3 & H3 & E3).
  assert (H : hist h M).
  { split; [|intros n Ln; exact (proj1 (H3 n Ln))]. rewrite Z3, Z2, Z1 by lia. split; reflexivity. }
  assert (Sv : forall n c, n <= M -> NV.serve_run cds returns (o_or (h n) c)).
  { intros n c. induction n as [|n IH]; intros Ln; [rewrite Z3, Z2, Z1 by lia; constructor|]. exact (proj2 (H3 n ltac:(lia)) c (IH ltac:(lia))). }
  pose proof (outer_base _ _ _ _ _ _ M H (le_n _)) as Bw.
  exists h, m1, m2, M. split; [exact H|]. split; [exact Lm|]. split; [exact LM|]. split.
  2: { rewrite <- E2, <- (Z3 m2 (le_n _)) in V3, V4. split; rewrite ?E3; auto.
    - rewrite (Z3 m2 (le_n _)), E2, V2. destruct Pa as (m & q & lh & tr & -> & _). vm_compute. reflexivity.
    - intros k. destruct (Nat.eq_dec k 2) as [->|N2]; [rewrite B1; reflexivity|]. rewrite (proj1 (B6 k N2)). destruct (Nat.eq_dec k 1) as [->|N1]; [rewrite A1; reflexivity|]. rewrite (proj1 (A6 k N1)). reflexivity.
    - intros k. unfold side_o. destruct (Nat.eq_dec k 2) as [->|N2]; [rewrite B2; exact Kb2|]. rewrite (proj2 (B6 k N2)). destruct (Nat.eq_dec k 1) as [->|N1]; [rewrite A2; exact Kb1|]. rewrite (proj2 (A6 k N1)). repeat split.
    - intros c. rewrite (B4 c). destruct c as [|[|c]]; [exact Kob|exact Koc|repeat split]. }
  intros L T RT_. unfold Late. cbv zeta. rewrite E3, (Z3 m1 Lm), (Z2 m1 (le_n _)), E1, (Z3 m2 (le_n _)), E2. rewrite E3 in RT_, Bw.
  assert (Qw : m_who (o_px w) 0 = [1; 2] /\ m_who (o_px w) 1 = [2]) by (rewrite !B5; auto).
  assert (Tr : forall c j k n, TB.Tried (o_px w) c j k n -> (c = 0 /\ j = 0 /\ k = 1) \/ (c = 0 /\ j = 1 /\ k = 2) \/ (c = 1 /\ j = 0 /\ k = 2)).
  { intros c j k n (u & a & U & A & W & _). rewrite B3 in U. destruct Qw as (W0 & W1). destruct c as [|[|c]]; try (destruct c; discriminate U); injection U as <-; destruct j as [|[|j]]; try (destruct j; discriminate A); try discriminate A; rewrite ?W0, ?W1 in W; injection W as <-; auto 10. }
  assert (T1 : TB.Tried (o_px w) 0 1 2 0) by (exists conn0, a_lost; rewrite B3, (proj1 Qw); repeat split). assert (T2 : TB.Tried (o_px w) 1 0 2 0) by (exists first_, a1; rewrite B3, (proj2 Qw); repeat split).
  assert (Mb : made_by (shown w) 2 0 (Passed 1 0 0)) by (split; [cbn [shown w_px]; rewrite B2; left; reflexivity|eexists first_, rd1; cbn [shown w_px]; rewrite B3; repeat split]).
  assert (En2 : In (TB.End 1 0 2 0 TB.FDone) T).
  { destruct (TB.one_end _ _ _ _ _ RT_ _ _ _ _ T2) as [((Q & _) & _)|(_ & f & I & _)]; [rewrite B2 in Q; discriminate Q|]. destruct (TB.end_says _ _ _ _ _ RT_ _ _ _ _ _ I) as (_ & u & U & Z). rewrite B3 in U. injection U as <-. destruct f; [exact I|..]; exfalso; destruct Z as ((Q & _) & _); discriminate Q. }
  assert (En1 : In (TB.End 0 1 2 0 TB.FAgain) T).
  { destruct (TB.one_not_given_up _ _ _ _ _ RT_ _ _ _ _ _ _ T1 T2 ltac:(discriminate)) as [I|I]; [exact I|]. discriminate (TB.bk_one _ _ _ (TB.book_all _ _ _ _ _ RT_) _ _ _ _ _ _ _ _ I En2). }
  split; [exact Sv|]. split; [|split; [|split; [|split; [|split; [exact Tr|]]]]].
  - split; [exact A1|]. split; [split; [cbn [shown w_px]; rewrite A2; left; reflexivity|eexists kept0, r_post; cbn [shown w_px]; rewrite A3; repeat split]|]. split; [rewrite A3; reflexivity|]. split; [vm_compute; reflexivity|].
    rewrite (A4 0). destruct Pa as (m & q & lh & tr & -> & _). repeat split; try reflexivity.
    + exists ev0. repeat split. left. reflexivity.
    + intros Q. apply NV.whole_is in Q. discriminate Q.
    + intros [Q|[Q|(o & [= <-] & _ & [Q|(e & Q & _)])]]; discriminate Q.
  - rewrite V2, (A4 0). split; [exact V1|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [|auto]. destruct Pa as (m & q & lh & tr & -> & _). vm_compute. reflexivity.
  - rewrite (B4 0). split; [rewrite B3; reflexivity|]. unfold NV.reading_of, TF.at_origin. rewrite Ob1, Ob3, Ob4. do 2 (split; [reflexivity|]). split; [exists (OutEv 1 true wdown Whole); rewrite Ob2; repeat split; right; left; reflexivity|]. split; [vm_compute; reflexivity|]. do 2 (split; [reflexivity|]).
    exact (TF.given_up_no_source _ _ _ _ _ _ _ _ _ _ _ Bw RT_ En1 (or_introl eq_refl)).
  - split; [exact B1|]. split; [exact Mb|]. rewrite (B4 1). unfold NV.reading_of, TF.at_origin. rewrite Oc1, Oc2. split; [reflexivity|vm_compute; reflexivity].
  - apply (sendable_sized cdp cds hostb cdp_contracts (shown w) C2.host_ok Bw). intros c u j a k x U A W X. cbn [shown w_px] in *.
    assert (Q1 : m_cl (o_px w) 1 = Cl b1 None [(0, Some (0, 0))]) by (rewrite (proj2 (B6 1 ltac:(discriminate))); exact A2).
    destruct (Tr c j k (X.a_no a) (ex_intro _ u (ex_intro _ a (conj U (conj A (conj W eq_refl)))))) as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]; rewrite B3 in U; injection U as <-; injection A as <-.
    + rewrite Q1 in X. cbn [q_n a_post X.a_no] in X. rewrite Li4 in X. injection X as <-. intros Q. congruence.
    + rewrite B2 in X. cbn [q_n a_lost X.a_no] in X. rewrite Li2 in X. injection X as <-. intros Q. congruence.
    + rewrite B2 in X. cbn [q_n a1 X.a_no] in X. rewrite Li2 in X. injection X as <-. intros Q. congruence.
Qed.
(** The first of these moments alone, with the state of the origin (for
    [OldEnd]). *)
Lemma part_early m q lh tr : Early (part_state m q lh tr true wtext [ev0] Fpart).
Proof.
  repeat split; try reflexivity.
  - exists ev0. repeat split. left. reflexivity.
  - intros Q. apply NV.whole_is in Q. discriminate Q.
  - intros [Q|[Q|(o & [= <-] & _ & [Q|(e & Q & _)])]]; discriminate Q.
Qed.
(** The response is done for nginx (ngx_http_finalize_connection): now the
    discarder has its timer. *)
Definition part_done (m : cst) (q : Q.req) (lh : list S.line) (tr : list call) : st :=
  N (Some (Obj (St (PLen l_mid) q lh tr) true true true [] false true (start_in [] upart fresh0) (Some m) upart)) None [] false upart wtext false (final kwait false (k_open kwait)) [] [ev0] Fpart.
Lemma done_early m q lh tr : Early (part_done m q lh tr).
Proof.
  repeat split; try reflexivity.
  - exists ev0. repeat split. left. reflexivity.
  - intros Q. apply NV.whole_is in Q. discriminate Q.
  - intros [Q|[Q|(o & [= <-] & _ & [Q|(e & Q & _)])]]; discriminate Q.
Qed.
Lemma done_step m q lh tr : gos (part_state m q lh tr true wtext [ev0] Fpart) (part_done m q lh tr).
Proof. apply gos_one, gs_side; [exact (NFinResp cds _ true true true _ _ _ None _ _ false kwait [] [ev0] Fpart eq_refl ltac:(discriminate) ltac:(discriminate))|reflexivity|discriminate]. Qed.
Theorem early_there : exists h M m q lh tr, hist h M /\ NV.serve_run cds returns (o_or (h M) 0) /\ let w := h M in
  o_ev w 1 = xdone /\ made_by (shown w) 1 0 (Passed 0 0 0) /\ m_cs (o_px w) = [kept0] /\ o_or w 0 = part_done m q lh tr /\
  (forall k, seen (o_ev w k) = EOpen) /\ (forall k, TT.Open_ctl (side_o w k) /\ len (s_lives (side_o w k)) <= 1) /\ (forall c, TT.Open_ctl (o_or w c) /\ len (s_lives (o_or w c)) <= 1) /\ (forall k, q_tx (m_cl (o_px w) k) = None).
Proof.
  destruct post_early as (wa & l4 & b & oa & Sa & Ga & Li & _ & Kb & m & q & lh & tr & Eo & _). subst oa.
  destruct (go_ors rfc world0 1 _ _ _ _ _ _ 0 kept0 _ (part_done m q lh tr) Ga eq_refl eq_refl (done_step m q lh tr)) as (w & Sb & [A1 A2 A3 A4 A5 A6]); [split; [exists ulast; vm_compute; reflexivity|vm_compute; discriminate]|]. pose proof (star_app _ _ _ _ Sa Sb) as S.
  destruct (star_on (Step rfc) (fun _ => world0) 0 w ltac:(intros n Ln; lia) S) as (h & M & _ & Z & H & E). exists h, M, m, q, lh, tr.
  assert (Sv : forall n, n <= M -> NV.serve_run cds returns (o_or (h n) 0)) by (induction n as [|n IH]; intros Ln; [rewrite Z by lia; constructor|exact (proj2 (H n ltac:(lia)) 0 (IH ltac:(lia)))]).
  split; [split; [rewrite Z by lia; split; reflexivity|intros n Ln; exact (proj1 (H n Ln))]|]. split; [exact (Sv M (le_n _))|]. cbv zeta. rewrite E. split; [exact A1|].
  split; [split; [cbn [shown w_px]; rewrite A2; left; reflexivity|eexists kept0, r_post; cbn [shown w_px]; rewrite A3; repeat split]|]. split; [exact A3|]. split; [exact (A4 0)|]. split; [|split; [|split]].
  - intros k. destruct (Nat.eq_dec k 1) as [->|N]; [rewrite A1; reflexivity|]. rewrite (proj1 (A6 k N)). reflexivity.
  - intros k. unfold side_o. destruct (Nat.eq_dec k 1) as [->|N]; [rewrite A2; cbn [q_n]; rewrite Li; split; [exact Kb|apply le_n]|]. rewrite (proj2 (A6 k N)). split; [repeat split|cbn; lia].
  - intros c. rewrite (A4 c). destruct c as [|c]; (split; [repeat split|cbn; lia]).
  - intros k. destruct (Nat.eq_dec k 1) as [->|N]; [rewrite A2; reflexivity|]. rewrite (proj2 (A6 k N)). reflexivity.
Qed.
Theorem serve_beside : exists h m1 m2 M L T, hist h M /\ m1 <= m2 /\ m2 <= M /\ Trun (o_px (h M)) L T /\ let w := h M in let s := o_px w in
  (* each origin is at each moment in an execution of the configuration "return 200" *)
  (forall n c, n <= M -> NV.serve_run cds returns (o_or (h n) c)) /\
  (* at [m1] client 1 has its answer.  nginx wrote the request whole; the origin has all but the last octet, and read a part of the body *)
  (o_ev (h m1) 1 = xdone /\ made_by (shown (h m1)) 1 0 (Passed 0 0 0) /\ nth_error (m_cs (o_px (h m1))) 0 = Some kept0 /\ TF.on_wire kept0 a_post = up2 /\ Early (o_or (h m1) 0)) /\
  (* at [m2] the HEAD of client 2 was given up on connection 0: written whole, the connection closed.  The origin is as it was *)
  (nth_error (m_cs (o_px (h m2))) 0 = Some conn0 /\ X.u_open conn0 = false /\ TF.on_wire conn0 a_lost = up1 /\ o_or (h m2) 0 = o_or (h m1) 0 /\ TF.at_origin (o_or (h m2) 0) a_lost = [] /\
   In (TB.End 0 1 2 0 TB.FAgain) T /\ In (TB.End 1 0 2 0 TB.FDone) T) /\
  (* later it read the POST to its end, and the HEAD too, and answered that one; nginx has nothing of this answer *)
  (nth_error (m_cs s) 0 = Some conn0 /\ NV.reading_of (o_or w 0) 0 = NV.RWhole /\ NV.reading_of (o_or w 0) 1 = NV.RWhole /\ NV.Answered (o_or w 0) 1 /\ TF.at_origin (o_or w 0) a_lost = octz up1 /\
   s_wire (o_or w 0) = wtext ++ wdown /\ X.u_got conn0 = octz wtext /\ forall k i x, ~ made_by (shown w) k i (Passed 0 x 1)) /\
  (* client 2 has the answer of the other origin, which read the HEAD too *)
  (o_ev w 2 = xgot /\ made_by (shown w) 2 0 (Passed 1 0 0) /\ NV.reading_of (o_or w 1) 0 = NV.RWhole /\ TF.at_origin (o_or w 1) a1 = octz up1) /\
  (* nginx tried the POST once and the HEAD twice *)
  (forall c j k n, TB.Tried s c j k n -> (c = 0 /\ j = 0 /\ k = 1) \/ (c = 0 /\ j = 1 /\ k = 2) \/ (c = 1 /\ j = 0 /\ k = 2)) /\
  Sendable hostb s.
Proof.
  destruct serve_told as (h & m1 & m2 & M & H & L1 & L2 & B & _). destruct (TF.world_book _ _ _ _ (outer_base _ _ _ _ _ _ M H (le_n _))) as (L & T & R).
  exists h, m1, m2, M, L, T. split; [exact H|]. split; [exact L1|]. split; [exact L2|]. split; [exact R|]. exact (B L T R).
Qed.
End WIT.

(** At such a moment the origin can close the connection: the request is then
    answered, and it is never read whole. *)
Theorem may_end_so o : Early o -> s_shut o = false -> NV.serves cds returns o (closes o) /\ NV.Answered (closes o) 0 /\ NE.OriginRequestAbandoned (closes o) 0 /\ NV.reading_of (closes o) 0 = NV.RPart /\ s_got (closes o) = s_got o.
Proof.
  intros (Re & _ & Rd & An & (Nc & _) & _) Sh. destruct o as [cur nx out sh g w t k ls E F]. cbn [s_shut] in Sh. subst sh. cbn [closes].
  assert (Q : NV.reading_of (N cur nx out true g w t k ls E (F ++ [Closed])) 0 = NV.RPart).
  { rewrite <- Rd. unfold NV.reading_of, NV.at_hand. cbn [s_cur s_lives s_octs]. destruct cur as [o|]; [|reflexivity]. rewrite NV.touched_app. cbn [existsb NV.touches]. rewrite orb_false_r. reflexivity. }
  split; [refine (proj1 (gs_side _ _ (NShut cds cur nx out g w t k ls E F) eq_refl _)); intros N I; cbn in N, I; congruence|]. split; [exact An|]. split; [|split; [exact Q|reflexivity]].
  split; [intros C; apply NV.whole_is in C; congruence|left; reflexivity].
Qed.
Theorem may_end o : Early o -> s_shut o = false -> exists o', NV.serves cds returns o o' /\ NV.Answered o' 0 /\ NE.OriginRequestAbandoned o' 0 /\ NV.reading_of o' 0 = NV.RPart /\ s_got o' = s_got o.
Proof. intros E Sh. exists (closes o). exact (may_end_so o E Sh). Qed.
