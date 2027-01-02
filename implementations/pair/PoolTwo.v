(** * DELTA-V (file PoolTwo): two clients, one after the other, on one
      connection to the origin

    An execution of [PoolWorld.phist_w] with everything in it: two clients that
    write and read by the rules of RFC 9112, nginx with its pool, and an nginx
    as the origin.  Client 0 sends a HEAD and reads the response.  Then nginx
    closes its connection to client 0.  Then client 1 comes, and sends a POST
    with a body.  nginx sends it on the connection that it had for client 0,
    and client 1 reads the response.

    The first part is that of [PairTwo], laid over the many clients by
    [PoolOne.one_client]; the origin of the second part does what the one of
    [PairTwo] does.

    - [two_clients]: the execution.  The connection carries two requests, the
      first for client 0 and the second for client 1, and each of them is the
      request 0 of its client: a number alone does not tell them apart.  The
      loans say whose each is.  When client 1 sent its request the connection
      of client 0 was closed; that to the origin was not.
    No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require NgxPassed.
From FvHttp Require HFConnEx.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From DMJoint Require Import PairRun PairTwo.
From DMJoint Require RoleRun ReqAgree RespAgree.
From IVPair Require Import Near PoolView PoolLoans PoolWorld PoolOne WholeWit.
From IVPair Require ClientRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module XF := DMNgxProxy.NgxProxyFacts.
Module CR := IVPair.ClientRun.

(** ** The second request, read where nothing was before *)
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|split; [intros ? ?; discriminate|vm_compute; first [exact Logic.I|discriminate]]|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac shown := do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity].
Local Ltac fin_read := [> vm_compute; reflexivity
  | do 2 eexists; split; [reflexivity|]; split; [split; vm_compute; try reflexivity; repeat split; discriminate|]; split; [vm_compute; discriminate|vm_compute; reflexivity]
  | vm_compute; reflexivity | eexists; vm_compute; reflexivity | split; vm_compute; reflexivity | eexists; split; [shown|vm_compute; reflexivity] | shown | vm_compute; reflexivity ].
Local Ltac prh := step (eapply SEmpty; vm_compute; reflexivity); step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]); norm; apply Q0.
Local Ltac two_octets := do 5 eexists; split; [reflexivity|]; split; [vm_compute; reflexivity|]; cbv zeta; split; [exact Logic.I|]; split; [vm_compute; discriminate|]; norm;
  (eapply Q1; [apply SLen; apply (BSC.LTake _ 2); vm_compute; [split; [reflexivity|discriminate]|discriminate]|split; [split; [exact Logic.I|split; [exact Logic.I|intros ? ?; discriminate]]|vm_compute; discriminate]|vm_compute; reflexivity|]);
  norm; (eapply Q1; [apply SLenEnd; vm_compute; reflexivity|split; [split; [exact Logic.I|split; [exact Logic.I|intros ? ?; discriminate]]|exact Logic.I]|vm_compute; reflexivity|]); norm; apply Q0.
Definition kalone : SE.kept := kept2 wmem (len whead).
Lemma c_alone : exists m0 s1, Read1 (start_in [] cr2 fresh0) cr2 2 (zlen whead) (zlen cr2) wline wpost wls kalone m0 s1.
Proof.
  do 2 eexists. split.
  { unfold start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. prh. }
  { two_octets. }
  all: fin_read.
Qed.

(** ** What the origin of [PairTwo] did *)
Local Abbreviation PX := (X.nginx_proxy cdp zsb).
Local Abbreviation ORG := (RP.sized_origin cdr).
Definition or_goes (r : bytes) (a b : st) : Prop := RP.sized_step cdr a b /\ exists r', starts r' r /\ covers_down b r'.
Lemma or_wider r r' a b : starts r r' -> star (or_goes r) a b -> star (or_goes r') a b.
Proof. intros (z & ->). induction 1 as [|b c (S & r1 & (y & ->) & C) _ IH]; [constructor|]. refine (rtn1_trans _ _ _ _ _ _ IH). split; [exact S|]. exists r1. split; [exists (y ++ z); symmetry; apply app_assoc|exact C]. Qed.
Lemma run2_or a b : Run2 a b -> starts (jo_net a) (jo_net b) /\ star (or_goes (jo_net b)) (jo_or a) (jo_or b).
Proof.
  induction 1 as [|k l _ (N & Q) S]; [split; [apply starts_refl|constructor]|]. destruct S as [c p r o x _|c p r o p' _ _ _|c p r o x _|c p r o o' S C]; cbn [jo_net jo_or] in *; auto.
  - split; [apply starts_app; exact N|]. refine (or_wider _ _ _ _ _ Q). now exists x.
  - split; [exact N|]. refine (rtn1_trans _ _ _ _ _ _ Q). split; [exact S|]. exists r. split; [apply starts_refl|exact C].
Qed.
Lemma run2_reach a b : Run2 a b -> RQ.Reach hostb (jo_px b) -> RQ.Reach hostb (jo_px a).
Proof.
  induction 1 as [|k l _ IH S]; [auto|]. intros R. apply IH. destruct S; cbn [jo_px] in *; try exact R. match goal with P : Compose.px_step _ _ _ |- _ => destruct (RP.asked_step _ _ _ _ P) as (M1 & _) end. exact (RP.reach_less _ _ _ M1 R).
Qed.
Lemma run2_src a b : Run2 a b -> More (X.p_src (jo_px a)) (X.p_src (jo_px b)).
Proof.
  induction 1 as [|k l _ IH S]; [apply more_refl|]. eapply more_trans; [exact IH|]. destruct S; cbn [jo_px]; try apply more_refl. match goal with P : Compose.px_step _ _ _ |- _ => exact (proj2 (proj2 (DMNgxProxy.NgxProxyFacts.pstep_onward _ _ _ _ P))) end.
Qed.
Lemma shut_covers cur nx out g w t k ls E F c : covers_down (N cur nx out false g w t k ls E F) c -> covers_down (N cur nx out true g w t k ls E (F ++ [Closed])) c.
Proof. intros (A & B). split; [exact A|]. unfold read_to in *. cbn [s_octs s_got] in *. rewrite lost_app. cbn. rewrite Z.add_0_r. exact B. Qed.

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation Step := (pstep_w cc cdp cdr hostb).

(** ** The clients *)
Definition tA : list xev := (t1 ++ [XcArrive wdown]) ++ [XcRead 0 rs1 0 n1 true MSend].
Definition tq : list xev := [XcStart 0 rq2 cl2 0; XcWrite cl2].
Definition tB : list xev := (tq ++ [XcArrive wtext]) ++ [XcRead 0 rs2 0 n2 true MSend].
Lemma kof_snoc t e : kof (t ++ [e]) = kapply e (kof t). Proof. unfold kof. now rewrite fold_left_app. Qed.
Lemma first_reads (p : X.pst) r o : s_wire (X.p_n p) = wdown -> Go ro lv (CR.mkWhole t1 (kof t1) (@Joint PX ORG cl1 p r o)) (CR.mkWhole tA (kof tA) (@Joint PX ORG cl1 p r o)).
Proof.
  intros W. assert (B : HFConn.Begins wdown (s_wire (X.p_n p))) by (exists []; rewrite app_nil_r; exact W).
  eapply go_app; [apply (client_does ro lv t1 (XcArrive wdown)); [reflexivity| |exact B|reflexivity]|].
  { apply ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I]. }
  apply (client_does ro lv (t1 ++ [XcArrive wdown]) (XcRead 0 rs1 0 n1 true MSend)); [reflexivity| |exact B|reflexivity].
  apply ks; [reflexivity| |].
  - split; [left; reflexivity|]. exists rq1, [], CKeep. split; [reflexivity|]. split; [exact (reads1 ro)|]. split; vm_compute; reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists rq1, []. split; [reflexivity|vm_compute; reflexivity].
Qed.

(** ** Client 1 and the proxy, step by step *)
(** Client 0 is done; [A] is what the proxy has of it.  The clients behind
    client 1 are as [Re], [Rk] and [Rp] say, and have no transaction. *)
Record Now (A : cl) (Re : nat -> list xev) (Rk : nat -> cconn) (Rp : nat -> cl) (w : world) (t : list xev) (p : X.pst) (o : st) : Prop := mkNow {
  nw_ev0 : w_ev w 0 = tA; nw_cl0 : w_cl w 0 = kof tA; nw_px0 : m_cl (w_px w) 0 = A;
  nw_ev : w_ev w 1 = t; nw_cl : w_cl w 1 = kof t; nw_px : as_one (w_px w) 1 = p; nw_or : w_or w 0 = o;
  nw_rest : forall k, 1 < k -> w_ev w k = Re k /\ w_cl w k = Rk k /\ m_cl (w_px w) k = Rp k;
  nw_who : exists l, m_who (w_px w) 0 = 0 :: repeat 1 l }.
Section FOR.
Variable A : cl.
Variables (Re : nat -> list xev) (Rk : nat -> cconn) (Rp : nat -> cl).
Hypotheses (Ta : q_tx A = None) (Tr : forall k, q_tx (Rp k) = None).
Local Abbreviation Now := (Now A Re Rk Rp).
Definition On (w : world) (t : list xev) (p : X.pst) (o : st) : Prop := exists w', star Step w w' /\ Now w' t p o.
Lemma on_on w t p o t' p' o' : On w t p o -> (forall v, Now v t p o -> On v t' p' o') -> On w t' p' o'.
Proof. intros (v & S & Nv) H. destruct (H v Nv) as (v' & S' & N'). exists v'. split; [exact (star_app _ _ _ _ S S')|exact N']. Qed.
Lemma client_goes w t p o e : Now w t p o -> CR.Kstep (cw ro lv) e (kof t) -> HFConn.Begins (c_all (kof (t ++ [e]))) (s_wire (X.p_n p)) -> c_end (kof (t ++ [e])) = EOpen -> On w (t ++ [e]) p o.
Proof.
  intros [N1 N2 N3 N4 N5 N6 N7 N8 N9] K B Op. rewrite kof_snoc in *. eexists. split.
  - apply star_one. apply (PwClient cc cdp cdr hostb w 1 e); rewrite ?N5; [exact K| |intros _ Q; congruence]. change (q_n (m_cl (w_px w) 1)) with (X.p_n (as_one (w_px w) 1)). rewrite N6. exact B.
  - split; cbn [w_ev w_cl w_px w_or]; auto; [now rewrite put_at, N4|rewrite put_at, N5, kof_snoc; reflexivity|]. intros k L. rewrite !put_off by lia. exact (N8 k L).
Qed.
Lemma px_goes w t p o p' u : Now w t p o -> X.pstep cdp zsb p p' -> covers_down (X.p_n p') (c_out (kof t)) -> X.p_cs p' = [u] -> (exists z, octz (s_wire o) = X.u_got u ++ z) -> On w t p' o.
Proof.
  intros [N1 N2 N3 N4 N5 N6 N7 N8 N9] S C Ec U. eexists. split.
  - apply star_one. apply (PwPool cc cdp cdr hostb w 1 p').
    + rewrite N6. exact S.
    + intros k c Ne T. destruct k as [|[|k]]; [rewrite N3, Ta in T; discriminate T|contradiction|]. rewrite (proj2 (proj2 (N8 (Datatypes.S (Datatypes.S k)) ltac:(lia)))), Tr in T. discriminate T.
    + rewrite N5. exact C.
    + rewrite Ec. intros [|[|c]] v Q; try discriminate Q. injection Q as <-. rewrite N7. exact U.
  - split; cbn [w_ev w_cl w_px w_or]; auto.
    + now destruct p'.
    + intros k L. destruct (N8 k L) as (X1 & X2 & X3). split; [exact X1|]. split; [exact X2|]. cbn. destruct (Nat.eqb_spec k 1); [lia|exact X3].
    + destruct N9 as (l & E). cbn [after m_who]. rewrite E. eexists. cbn [app]. rewrite <- repeat_app. reflexivity.
Qed.
Lemma px_sides w t a b u tx sr o : Now w t (X.P a [u] tx sr) o -> zs2 ck1 ck2 a b -> covers_down b (c_out (kof t)) -> (exists z, octz (s_wire o) = X.u_got u ++ z) -> On w t (X.P b [u] tx sr) o.
Proof.
  intros Nw Z C U. induction Z as [|b d _ IH S]; [exists w; split; [apply star_refl|exact Nw]|]. refine (on_on _ _ _ _ _ _ _ (IH (covers_less _ _ _ _ S C)) _). intros v Nv. exact (px_goes _ _ _ _ _ u Nv (X.PSide _ _ _ _ _ _ _ S) C eq_refl U).
Qed.
Lemma or_does w t n u tx sr o o' : Now w t (X.P n [u] tx sr) o -> star (or_goes (X.u_wire u)) o o' -> On w t (X.P n [u] tx sr) o'.
Proof.
  intros Nw Z. induction Z as [|b d (S & r & Sr & C) _ IH]; [exists w; split; [apply star_refl|exact Nw]|]. refine (on_on _ _ _ _ _ _ _ IH _). intros v [N1 N2 N3 N4 N5 N6 N7 N8 N9]. eexists. split.
  - apply star_one. apply (PwOrigin cc cdp cdr hostb v 0 u d); [exact (f_equal (fun q => nth_error (X.p_cs q) 0) N6)|rewrite N7; exact S|exists r; auto].
  - split; cbn [w_ev w_cl w_px w_or]; auto.
Qed.

(** ** The second exchange *)
Definition a2' : X.att := X.Att 0 (len up1) up2.
Definition both (a : X.att) : X.uconn := X.Uc (octz (wdown ++ wtext)) (n1 + n2) (up1 ++ up2) true [a1; a] [rd1; rd2].
Definition first_ : X.uconn := X.Uc (octz wdown) n1 up1 true [a1] [rd1].
Lemma down1' : X.down_head whead_read [] [(n_length, [x35])] [] [] true = wdown. Proof. vm_compute. reflexivity. Qed.
Theorem second_exchange w oa ob : Now w [] (X.P s0 [first_] None []) oa -> s_wire oa = wdown -> star (or_goes (up1 ++ up2)) oa ob -> s_wire ob = wdown ++ wtext ->
  exists n, On w tB (X.P n [both a2'] None [(0, Some (0, 1))]) ob /\ RQ.Reach hostb (X.P n [both a2'] None [(0, Some (0, 1))]) /\ s_wire n = wtext /\ s_shut n = false /\ Near n.
Proof.
  intros Nw Wa Oab Wb. destruct c_alone as (m2 & s2 & C2). destruct head_response as (_ & _ & _ & _ & _ & _ & Hr & Hn & Hd & _).
  set (b2 := start_in [] cr2 fresh0) in *.
  destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ b2 cr2 None cr2 [] [] [] [] C2) as (F2 & P2). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr2) P2) as P2'. clear P2. cbn [app] in P2'. set (l2 := Life b2 m2 s2 cr2 cr2) in *. set (o2 := Obj s2 true false false [] false true b2 (Some m2) cr2) in *.
  assert (L2 : lost F2 = 0%Z) by exact (zs2_lost _ _ _ _ P2' eq_refl).
  assert (T2 : X.up_text zsb o2 up2).
  { exists wline. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o2 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2), (r1_at _ _ _ _ _ _ _ _ _ _ _ C2). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C2) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  match type of P2' with zs2 _ _ _ ?n => set (nc := n) in * end.
  assert (Cq : c_out (kof tq) = cl2) by reflexivity.
  assert (cnc : covers_down nc (c_out (kof tq))) by (apply cover_flat; [vm_compute; reflexivity|exact L2]).
  assert (Ga : exists z, octz (s_wire oa) = X.u_got first_ ++ z) by (exists []; rewrite Wa, app_nil_r; reflexivity).
  set (e2 := OutEv 0 true wtext Whole).
  set (nw := N (Some (Obj s2 true false true [] true true b2 (Some m2) cr2)) None wdown false cr2 [] false kback [l2] [OutEv 0 true wdown Open] F2).
  set (nx := N (Some (Obj s2 true false true whello false true b2 (Some m2) cr2)) None wdown false cr2 [] false kback [l2] [e2] F2).
  set (ny := N (Some (Obj s2 true false true [] false true b2 (Some m2) cr2)) None wtext false cr2 [] false kback [l2] [e2] F2).
  set (nz := N (Some (Obj s2 true false true [] false true b2 (Some m2) cr2)) None [] false cr2 wtext false kback [l2] [e2] F2).
  assert (cnw : covers_down nw (c_out (kof tq))) by (apply cover_flat; [vm_compute; reflexivity|exact L2]). assert (cnx : covers_down nx (c_out (kof tq))) by (apply cover_flat; [vm_compute; reflexivity|exact L2]). assert (cnz : covers_down nz (c_out (kof tq))) by (apply cover_flat; [vm_compute; reflexivity|exact L2]).
  set (us := fun g w at_ => X.Uc g n1 w true at_ [rd1]).
  exists nz. split; [|split; [|split; [reflexivity|split; [reflexivity|near]]]].
  - (* client 1 sends *)
    eapply on_on; [apply (client_goes _ _ _ _ (XcStart 0 rq2 cl2 0) Nw); [|eexists; reflexivity|reflexivity]|].
    { apply ks; [reflexivity|cbn; repeat split; auto using always; exact text2|cbn; repeat split; exact text2]. }
    intros v1 Nv1. eapply on_on; [apply (client_goes _ _ _ _ (XcWrite cl2) Nv1); [|eexists; reflexivity|reflexivity]|].
    { apply ks; [reflexivity|cbn; split; [left; reflexivity|exists []; reflexivity]|exists []; reflexivity]. }
    intros v2 Nv2. change (([] ++ [XcStart 0 rq2 cl2 0]) ++ [XcWrite cl2]) with tq in Nv2.
    (* the proxy reads it, and gets the connection *)
    eapply on_on; [exact (px_sides _ _ _ _ _ _ _ _ Nv2 P2' cnc Ga)|]. intros v3 Nv3.
    eapply on_on; [eapply (px_goes _ _ _ _ _ first_ Nv3); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T2]|exact cnc|reflexivity|exact Ga]|]. intros v4 Nv4.
    eapply on_on; [apply (px_goes _ _ _ _ _ (us (octz wdown) up1 [a1; a2']) Nv4 (X.PReuse cdp zsb nc [first_] [] 0 up2 0 first_ eq_refl eq_refl eq_refl)); [exact cnc|reflexivity|exact Ga]|]. intros v5 Nv5.
    eapply on_on; [apply (px_goes _ _ _ _ _ (us (octz wdown) (up1 ++ up2) [a1; a2']) Nv5 (X.PWrite cdp zsb nc [us (octz wdown) up1 [a1; a2']] [] 0 up2 0 (X.THead 0 true) 0 _ up2 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))); [exact cnc|reflexivity|exact Ga]|]. intros v6 Nv6.
    (* the origin *)
    eapply on_on; [exact (or_does _ _ _ _ _ _ _ _ Nv6 Oab)|]. intros v7 Nv7.
    assert (Gb : exists z, octz (s_wire ob) = octz (wdown ++ wtext) ++ z) by (exists []; rewrite Wb, app_nil_r; reflexivity).
    (* the response *)
    eapply on_on; [apply (px_goes _ _ _ _ _ (us (octz wdown ++ octz wtext) (up1 ++ up2) [a1; a2']) Nv7 (X.PRecv cdp _ nc [us (octz wdown) (up1 ++ up2) [a1; a2']] [] (Some (X.Tx 0 up2 (len up2) (X.THead 0 true))) 0 _ (octz wtext) eq_refl eq_refl eq_refl ltac:(discriminate))); [exact cnc|reflexivity|exact Gb]|]. intros v8 Nv8.
    set (sr2 := [(0, Some (0, 1))]). set (ug := octz (wdown ++ wtext)). set (uh := X.Uc ug (n1 + n1) (up1 ++ up2) true [a1; a2'] [rd1; X.Rd n1 None true 1]).
    eapply on_on; [apply (px_goes _ _ _ _ (X.P nw [uh] (Some (X.Tx 0 up2 (len up2) (X.TBody 0 (X.FLen 5) X.Plain false))) sr2) uh Nv8); [|exact cnw|reflexivity|exact Gb]|].
    { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb nc nw [us (octz wdown ++ octz wtext) (up1 ++ up2) [a1; a2']] [] 0 up2 (len up2) 0 true _ whead_read (X.Deci (Some 5%Z) false false) wpost o2 wline X.Plain [(n_length, [x35])] false [] [] [] eq_refl _ _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2) (r1_line _ _ _ _ _ _ _ _ _ _ _ C2) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; reflexivity|vm_compute; discriminate|vm_compute; discriminate|discriminate| |vm_compute; reflexivity].
      cbv zeta. rewrite (down1' : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o2) = wdown). exact (NAnswer wdown [] true s2 false true b2 (Some m2) cr2 None [] cr2 [] false kback [l2] [] F2 ltac:(discriminate)). }
    intros v9 Nv9.
    eapply on_on; [apply (px_goes _ _ _ _ (X.P nx [both a2'] (Some (X.Tx 0 up2 (len up2) (X.TDone 0 false))) sr2) (both a2') Nv9); [|exact cnx|reflexivity|exact Gb]|].
    { refine (X.PData cdp zsb nw nx [uh] sr2 0 up2 (len up2) 0 (X.FLen 5) X.Plain false uh 5 whello (X.FLen 0) eq_refl (X.EatLen 5 (SW.codes "hello"%string) [] ltac:(discriminate) ltac:(vm_compute; discriminate)) _).
      cbv zeta. change (X.piece whello Whole nw nx). apply (X.NPiece whello Whole s2 false [] true b2 (Some m2) cr2 None wdown cr2 [] false kback [l2] [] F2 0 wdown). left. discriminate. }
    intros v10 Nv10. eapply on_on; [apply (px_goes _ _ _ _ _ (both a2') Nv10 (X.PKeep cdp zsb nx [both a2'] sr2 0 up2 0 _ eq_refl eq_refl)); [exact cnx|reflexivity|exact Gb]|]. intros v11 Nv11.
    eapply on_on; [refine (px_sides _ _ _ nz _ _ _ _ Nv11 (ZtS _ _ _ ny _ (ZtS _ _ _ nx _ (Zt0 _ _ _) _) _) cnz Gb)|].
    { exact (NPass (cdb ck1 ck2) s2 true false true whello [] false true _ (Some m2) cr2 None wdown cr2 [] false kback [l2] _ F2 ltac:(discriminate)). }
    { exact (NSend (cdb ck1 ck2) (Obj s2 true false true [] false true b2 (Some m2) cr2) None wtext [] cr2 [] false kback [l2] _ F2 ltac:(discriminate)). }
    (* client 1 reads *)
    intros v12 Nv12. eapply on_on; [apply (client_goes _ _ _ _ (XcArrive wtext) Nv12); [|exists []; reflexivity|reflexivity]|].
    { apply ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I]. }
    intros v13 Nv13. apply (client_goes _ _ _ _ (XcRead 0 rs2 0 n2 true MSend) Nv13); [|exists []; reflexivity|reflexivity].
    apply ks; [reflexivity| |].
    + split; [left; reflexivity|]. exists rq2, [], CKeep. split; [reflexivity|]. split; [exact (reads2 ro)|]. split; vm_compute; reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists rq2, []. split; [reflexivity|vm_compute; reflexivity].
  - constructor; [|constructor]. cbn [l2 l_end].
    exists wpost, [x2f], [([x48; x6f; x73; x74], [x61]); (n_length, [x32])]. split; [exists wline; split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|split; reflexivity]|]. split; [rewrite (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2); reflexivity|split; [apply FvHttp.NgxPassed.passed_b_ok|apply FvHttp.NgxPassed.passable_b_ok]; vm_compute; reflexivity].
Qed.
End FOR.

(** ** The whole of it *)
Definition both_given : list out_ev := [OutEv 0 true wdown Whole; OutEv 1 true wtext Whole].
Record Twice_used (w : world) (tB' : list xev) : Prop := mkTwice {
  tu_conn : m_cs (w_px w) = [both a2'];                                  (* one connection to the origin, still open, with two requests and two responses *)
  tu_who : m_who (w_px w) 0 = [0; 1];                                    (* the first for client 0, the second for client 1 *)
  tu_first : s_shut (q_n (m_cl (w_px w) 0)) = true /\ s_wire (q_n (m_cl (w_px w) 0)) = wdown /\ w_ev w 0 = tA;
  tu_second : s_shut (q_n (m_cl (w_px w) 1)) = false /\ s_wire (q_n (m_cl (w_px w) 1)) = wtext /\ w_ev w 1 = tB';
  tu_src : In (0, Some (0, 0)) (q_src (m_cl (w_px w) 0)) /\ q_src (m_cl (w_px w) 1) = [(0, Some (0, 1))];
  tu_reach : forall k, RQ.Reach hostb (as_one (w_px w) k);
  tu_origin : s_resp (w_or w 0) = both_given;
  tu_rest : forall k, 1 < k -> w_ev w k = [] /\ m_cl (w_px w) k = Cl s0 None [] }.
Definition from_none : ClientRun.whole cdp cdr hostb := CR.mkWhole [] cfresh start2.
Lemma part_one : exists h M o p, phist_w cc cdp cdr hostb h M /\ X.p_cs p = [first_] /\ X.p_tx p = None /\ (s_shut (X.p_n p) = false /\ Near (X.p_n p)) /\ covers_down (X.p_n p) (c_out (kof tA)) /\ s_wire (X.p_n p) = wdown /\ s_wire o = wdown /\ RQ.Reach hostb p /\ In (0, Some (0, 0)) (X.p_src p) /\
  (exists ob, star (or_goes (up1 ++ up2)) o ob /\ s_wire ob = wdown ++ wtext /\ s_resp ob = both_given /\ Near ob) /\
  (exists l G, o = N None (Some uk1) [] false ur1 wdown false c0 [l] [OutEv 0 true wdown Whole] G /\ lost G = 0%Z) /\
  w_ev (h M) 0 = tA /\ w_cl (h M) 0 = kof tA /\ as_one (w_px (h M)) 0 = p /\ w_or (h M) 0 = o /\ (exists l, m_who (w_px (h M)) 0 = repeat 0 l) /\ forall k, k <> 0 -> w_ev (h M) k = [] /\ w_cl (h M) k = cfresh /\ m_cl (w_px (h M)) k = Cl s0 None [].
Proof.
  destruct PairTwo.two_exchanges as (j1 & j2 & j3 & R1 & R2 & R3 & Bw & _ & Bo & Re).
  destruct (with_client ro lv _ _ R1 from_none eq_refl eq_refl (or_introl (conj eq_refl eq_refl))) as (w & Gw & Wj & Wk & Aw). pose proof (PairTwo.run2_app _ _ _ R2 R3) as R23. destruct (run2_or _ _ R23) as (_ & Oz). rewrite (proj1 (bo_net _ Bo)) in Oz. pose proof (run2_reach _ _ R23 Re) as Re1. pose proof (run2_src _ _ R23) as Ms. rewrite (bo_src _ Bo) in Ms.
  destruct Bw as [Oc (Ec & Et) ((Ecu & Es & _) & _) (Mep & _) (Wd & Wo) Kp].
  destruct w as [t k j]. cbn [CR.w_t CR.w_k CR.w_j] in *. subst j k. unfold At in Aw. cbn [CR.w_j CR.w_t] in Aw. rewrite Oc in Aw. destruct Aw as [(Q & _)|[(_ & ->)|(Q & _)]]; [discriminate Q| |discriminate Q].
  destruct j1 as [out p r o]. cbn [jo_client jo_px jo_or jo_net] in *. subst out.
  pose proof (go_app ro lv _ _ _ Gw (first_reads p r o Wd)) as Gl.
  assert (I : CR.wstart cdp cdr hostb from_none).
  { split; [reflexivity|]. split; [reflexivity|]. exists X.p0, s0. split; [reflexivity|]. split; [reflexivity|]. split; [split; [exists []; reflexivity|vm_compute; discriminate]|reflexivity]. }
  destruct (go_hist ro lv _ _ Gl I) as (h & M & H & E).
  pose proof (Hist.hist_run _ _ _ _ _ _ (CR.wrun_joint (cw ro lv) cdp cdr hostb h M H) M (le_n M)) as Rn. cbv beta in Rn. rewrite E in Rn. cbn [CR.w_j] in Rn.
  destruct (joint_order _ _ _ _ _ (RoleRun.fit_nginx_proxy cdp zsb) (RoleRun.fit_nginx_origin cdr) Rn) as (Cv & _).
  destruct (one_client (cw ro lv) cc cdp cdr hostb eq_refl h M H) as (g & N & f & Hg & Fm & _ & Sa). specialize (Sa M (le_n M)). rewrite Fm, E in Sa. destruct Sa as [S1 S2 S3 S4 _ S6 S7]. cbn [CR.w_t CR.w_k CR.w_j jo_px jo_or] in *.
  exists g, N, o, p. split; [exact Hg|]. split; [exact Ec|]. split; [exact Et|]. split; [split; [exact Es|split; [left; exact Ecu|unfold methods in Mep; apply Forall2_length in Mep; rewrite Mep; cbn; lia]]|]. split; [exact Cv|]. split; [exact Wd|]. split; [exact Wo|]. split; [exact Re1|]. split.
  { destruct (DMNgxProxy.NgxProxyLife.passed_once _ _ p 0 first_ 0 rd1 (proj1 (DMJoint.ReqAgree.roles_run _ _ _ _ _ _ Rn)) ltac:(rewrite Ec; reflexivity) eq_refl eq_refl) as (i & Ii & _). destruct Ms as (z & Ms). assert (Ij : In (i, Some (0, 0)) [(0, Some (0, 0)); (1, Some (0, 1))]) by (rewrite Ms; apply in_or_app; left; exact Ii).
    destruct Ij as [Q|[Q|[]]]; [injection Q as <-; exact Ii|discriminate Q]. }
  split; [exists (jo_or j3); split; [exact Oz|split; [exact (proj2 (bo_origin _ Bo))|split; [exact (proj1 (bo_origin _ Bo))|split; [left; exact (proj1 (proj2 (bo_idle _ Bo)))|]]]; pose proof (proj2 (bo_methods _ Bo)) as Q; unfold methods in Q; apply Forall2_length in Q; rewrite Q; cbn; lia]|].
  split; [exact Kp|]. split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [|split; [exact (S6 0)|exact S4]].
  assert (Mc : m_cs (w_px (g N)) = [first_]) by exact (eq_trans (f_equal X.p_cs S3) Ec). rewrite Mc in S7. exact S7.
Qed.
Theorem two_clients_near : exists h M m L, phist_w cc cdp cdr hostb h M /\ Twice_used (h M) tB /\
  (* before client 1 did anything: the side to client 0 is closed, the connection to the origin is open *)
  m <= M /\ w_ev (h m) 1 = [] /\ s_shut (q_n (m_cl (w_px (h m)) 0)) = true /\ m_cs (w_px (h m)) = [first_] /\ X.u_open first_ = true /\
  (* the loans say whose each request is *)
  lrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)] /\
  (* [OldTwo] *)
  (forall k, Near (q_n (m_cl (w_px (h M)) k))) /\ Near (w_or (h M) 0).
Proof.
  destruct part_one as (g & K & o & p & Hg & Ec & Et & (Es & Ne0) & Cv & Wd & Wo & Re & Sr0 & (ob & Oz & Ob & Rb & Neo) & _ & E1 & E2 & E3 & E4 & (l0 & E5) & E6).
  destruct p as [n cs tx sr]. cbn [X.p_cs X.p_tx X.p_n] in *. subst cs tx. destruct n as [cur nx out sh g0 wi t k ls E F]. cbn [s_shut] in Es. subst sh.
  set (n' := N cur nx out true g0 wi t k ls E (F ++ [Closed])). set (p' := X.P n' [first_] None sr).
  assert (Hm : m_cs (w_px (g K)) = [first_]) by exact (f_equal X.p_cs E3).
  set (w1 := World (w_ev (g K)) (w_cl (g K)) (after (w_px (g K)) 0 p') (w_or (g K))).
  assert (S1 : Step (g K) w1).
  { apply (PwPool cc cdp cdr hostb (g K) 0 p').
    - rewrite E3. apply X.PSide. apply NShut.
    - intros j c Ne T. rewrite (proj2 (proj2 (E6 j Ne))) in T. discriminate T.
    - rewrite E2. exact (shut_covers _ _ _ _ _ _ _ _ _ _ _ Cv).
    - intros [|[|c]] u Q; try discriminate Q. injection Q as <-. rewrite E4, Wo. exists []. now rewrite app_nil_r. }
  assert (L1 : m_who (w_px (g K)) 0 = [0]).
  { pose proof (po_who _ _ (pool_all _ _ _ (ba_px _ _ _ _ (basic_all _ _ _ _ g K K Hg (le_n K)))) 0) as Q. rewrite E5, repeat_length in Q. unfold asked_on in Q. rewrite Hm in Q. change (l0 = 1) in Q. rewrite E5, Q. reflexivity. }
  set (Ze := fun _ : nat => [] : list xev). set (Zk := fun _ : nat => cfresh). set (Zp := fun _ : nat => Cl s0 None []).
  assert (Nw : Now (Cl n' None sr) Ze Zk Zp w1 [] (X.P s0 [first_] None []) o).
  { destruct (E6 1 ltac:(discriminate)) as (Q1 & Q2 & Q3). split; cbn [w1 w_ev w_cl w_px w_or]; auto.
    - unfold as_one. cbn [after m_cl m_cs Nat.eqb]. rewrite Q3. reflexivity.
    - intros j Lt. destruct (E6 j ltac:(lia)) as (Y1 & Y2 & Y3). split; [exact Y1|]. split; [exact Y2|]. cbn [after m_cl]. destruct (Nat.eqb_spec j 0); [lia|exact Y3].
    - exists 0. cbn [after m_who]. rewrite L1. unfold asked_on. rewrite Hm. reflexivity. }
  destruct (second_exchange (Cl n' None sr) Ze Zk Zp eq_refl (fun _ => eq_refl) w1 o ob Nw Wo Oz Ob) as (n2 & (w2 & S2 & N2) & Re2 & W2 & Sh2 & Ne1).
  destruct Hg as [I G]. destruct (star_on _ _ _ _ G (star_one _ _ _ S1)) as (g1 & N1 & L2 & A1 & G1 & B1). rewrite <- B1 in S2. destruct (star_on _ _ _ _ G1 S2) as (g2 & N3 & L3 & A2 & G2 & B2).
  assert (H2 : phist_w cc cdp cdr hostb g2 N3) by (split; [rewrite A2, A1 by lia; exact I|exact G2]).
  destruct (world_loans _ _ _ _ g2 N3 H2) as (L & Rl & _). pose proof (loans_requests _ _ _ _ 0 Rl) as Ll. pose proof (po_who _ _ (pool_all _ _ _ (lrun_run _ _ _ _ Rl)) 0) as Lw.
  rewrite B2 in Rl, Ll, Lw. destruct N2 as [X1 X2 X3 X4 X5 X6 X7 X8 (l & X9)]. assert (Mc : m_cs (w_px w2) = [both a2']) by exact (f_equal X.p_cs X6). unfold asked_on in Lw. unfold nos in Ll. rewrite Mc in Lw, Ll. rewrite X9 in Lw, Ll. cbn [len] in Lw. rewrite repeat_length in Lw. change (Datatypes.S l = 2) in Lw. injection Lw as ->.
  exists g2, N3, N1, L. split; [exact H2|]. rewrite B2, (A2 N1 (le_n N1)), B1. split.
  { split; [exact Mc|exact X9|rewrite X3; split; [reflexivity|split; [exact Wd|exact X1]]| | | |rewrite X7; exact Rb|intros z Lz; destruct (X8 z Lz) as (Y1 & _ & Y3); auto].
    - assert (Q : q_n (m_cl (w_px w2) 1) = n2) by exact (f_equal X.p_n X6). rewrite Q. split; [|split; [exact W2|exact X4]]. exact Sh2.
    - split; [rewrite X3; exact Sr0|exact (f_equal X.p_src X6)].
    - intros [|[|j]]; [unfold as_one; rewrite X3, Mc; exact Re|rewrite X6; exact Re2|]. unfold as_one. rewrite (proj2 (proj2 (X8 (Datatypes.S (Datatypes.S j)) ltac:(lia)))). constructor. }
  split; [exact L3|]. split; [exact (proj1 (E6 1 ltac:(discriminate)))|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Rl|]. split; [exact Ll|]. split; [|rewrite X7; exact Neo].
  intros [|[|j]]; [rewrite X3; exact Ne0|replace (q_n (m_cl (w_px w2) 1)) with n2 by (symmetry; exact (f_equal X.p_n X6)); exact Ne1|rewrite (proj2 (proj2 (X8 (Datatypes.S (Datatypes.S j)) ltac:(lia)))); exact near0].
Qed.
Theorem two_clients : exists h M m L, phist_w cc cdp cdr hostb h M /\ Twice_used (h M) tB /\
  (* before client 1 did anything: the side to client 0 is closed, the connection to the origin is open *)
  m <= M /\ w_ev (h m) 1 = [] /\ s_shut (q_n (m_cl (w_px (h m)) 0)) = true /\ m_cs (w_px (h m)) = [first_] /\ X.u_open first_ = true /\
  (* the loans say whose each request is *)
  lrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)].
Proof.
  destruct two_clients_near as (h & M & m & L & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _). exists h, M, m, L. auto 12.
Qed.
End WIT.
