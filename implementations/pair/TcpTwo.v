(** * DELTA-D2-C2-A (file TcpTwo): executions in which the ends of a connection
      do not agree

    Each begins with one exchange: client 0 sends a HEAD and has its answer,
    and connection 0 to the origin is kept.  Then client 1 asks, and nginx
    lends it that connection.  The origin is that of the default baseline.

    - [two_rules] (D2-33, DELTA-O77): a POST of which nothing is written, and
      the connection has failed.  Four states: as it is; after a call to write
      that gave nothing; with the client gone and nginx not aware; and aware.
      The programs are in the same state in the first two, and in the last two.
      The older model has the retry in all four; here it is in the first and
      the third;
    - [half_closed] (D2-31, D2-32, D2-34): a client shuts down its sending
      behind a whole HEAD and waits.  nginx goes on until it finds that, then
      it closes both connections, with no answer.  The origin has one octet of
      the request at that time; it gets the rest, reads the request whole and
      answers;
    - [timer_race] (D2-35): the response is there, not read, and the timer is
      set.  nginx may read it, or answer 504.

    The octets are chosen, the steps are those of the model; no program was
    run.  No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require NgxPassed.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From NginxFV Require SpecRequestInit SpecChunked SpecBodyCaller.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxBodies NgxChunkNormal.
From DMNginx Require NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyWide NgxProxyChunk.
From IVLife Require NgxJoint.
From DMJoint Require Import PairRun PairTwo.
From DMJoint Require ReqAgree ReqMade ChunkRun.
From IVPair Require Import PoolView PoolLoans PoolWorld WholeWit PoolTwo PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld OuterFacts OuterSides.
From IVPair Require Import TryBook TcpLine TcpWorld TcpFail TcpFacts TcpLift.
From IVPair Require ClientRun RefuseTwo ChunkTwo OuterTwo TryRule TryConn TryTwo.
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
Module YW := DMNgxProxy.NgxProxyWide.
Module C2 := IVPair.ChunkTwo.
Module O2 := IVPair.OuterTwo.
Module T2 := IVPair.TryTwo.
Local Abbreviation Kp := (fun x => x = ck1 \/ x = ck2).
Local Abbreviation Lp := (fun _ : SE.copied => False).
Local Ltac lines := let c := fresh in let u := fresh in let Q := fresh in intros c u Q; destruct c as [|[|c]]; try discriminate Q; try (destruct c; discriminate Q); injection Q as <-.

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Local Abbreviation hist := (phist_o rfc cdp cdr hostb).
Local Abbreviation Step := (pstep_o rfc cdp cdr hostb).
Local Abbreviation Star := (star Step).
Local Abbreviation Lstep := (lstep rfc cdp cdr hostb).
Local Abbreviation Reach := (TcpLift.Reach rfc cdp cdr hostb).

(** ** Client 0 has its answer, and connection 0 is kept *)
Definition e1 : out_ev := OutEv 0 true wdown Whole.
Definition kept_or (k : life) (G : list oct_ev) : st := N None (Some uk1) [] false ur1 wdown false c0 [k] [e1] G.
Record Kept_one (w : oworld) (k : life) (G : list oct_ev) : Prop := mkKept {
  ko_cs : m_cs (o_px w) = [first_]; ko_or : forall c, o_or w c = match c with 0 => kept_or k G | _ => s0 end; ko_lost : lost G = 0%Z;
  ko_ev : o_ev w 0 = T2.xhead; ko_tx : q_tx (m_cl (o_px w) 0) = None; ko_ctl : s_ctl (side_o w 0) = c0; ko_fresh : forall j, j <> 0 -> Fresh w j;
  ko_who : forall c, m_who (o_px w) c = match c with 0 => [0] | _ => [] end; ko_one : exists l, s_lives (side_o w 0) = [l] /\ X.body_chunked (ReqAgree.life_obj l) = false }.
Lemma kept_one : exists h M k G, hist h M /\ Kept_one (h M) k G.
Proof.
  pose proof (lets_rfc cc) as Le. set (wi := OWorld (fun _ => []) m0 (fun _ => s0)).
  assert (H0 : hist (fun _ => wi) 0) by (split; [split; reflexivity|intros n L; lia]).
  destruct c_first as (m1 & s1 & C1). destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ (start_in [] cr1 fresh0) cr1 None cr1 [] [] [] [] C1) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr1) P1) as P1'. clear P1. cbn [app] in P1'. pose proof (zs2_lost _ _ _ _ P1' eq_refl : lost F1 = 0%Z) as L1.
  destruct (O2.add_side rfc cdp cdr hostb Le _ 0 T2.xhead 0 _ H0 ltac:(split; reflexivity) ltac:(repeat constructor) (sides_c _ _ _ (zs2_sides _ _ _ _ P1')) ltac:(apply cover_flat; [vm_compute; reflexivity|exact L1])) as (h1 & M1 & (H1 & _) & Ev1 & Cl1 & A1).
  set (w := h1 M1) in *.
  assert (Ecs : m_cs (o_px w) = []) by exact (ap_cs _ _ _ A1).
  assert (Eor : forall c, o_or w c = s0) by (intros c; exact (ap_or _ _ _ A1 c)).
  assert (Ewh : forall c, m_who (o_px w) c = []) by (intros c; exact (ap_who _ _ _ A1 c)).
  assert (Ofr : forall j, j <> 0 -> Fresh w j) by (intros j N; split; [exact (ap_ev _ _ _ A1 j N)|exact (ap_cl _ _ _ A1 j N)]).
  assert (T0 : forall j, j <> 0 -> q_tx (m_cl (o_px w) j) = None) by (intros j N; rewrite (proj2 (Ofr j N)); reflexivity).
  destruct u_first as (v1 & w1 & U1). pose proof (T2.whole_of_read _ _ _ _ _ _ _ _ _ _ _ C1) as Wc.
  destruct head_response as (_ & Hw & _ & _ & _ & _ & Hr & Hn & Hd & _).
  set (b1 := start_in [] cr1 fresh0) in *. set (o1 := Obj s1 true false false [] false true b1 (Some m1) cr1) in *. set (l1 := Life b1 m1 s1 cr1 cr1) in *. set (na := N (Some o1) None [] false cr1 [] false kback [l1] [] F1) in *.
  assert (Wn : CX.ReadWhole na) by (exists o1; split; [reflexivity|exact Wc]).
  assert (T1 : X.up_text zsb o1 up1).
  { exists lhead. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o1 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1), (r1_at _ _ _ _ _ _ _ _ _ _ _ C1). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C1) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  set (d1 := start_in [] ur1 fresh0) in *. destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d1 ur1 None ur1 [] [] [] [] U1) as (G1 & O1). pose proof (zs2_app _ _ _ _ _ (begin_first uk1 uk2 ur1) O1) as O1'. clear O1. cbn [app] in O1'. set (k1 := Life d1 v1 w1 ur1 ur1) in *.
  assert (M1' : lost G1 = 0%Z) by exact (zs2_lost _ _ _ _ O1' eq_refl).
  match type of O1' with zs2 _ _ _ ?n => set (oa1 := n) in * end.
  assert (cna : covers_down na (sent T2.xhead)) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (coa : covers_down oa1 up1) by (apply cover_flat; [vm_compute; reflexivity|exact M1']).
  assert (G0 : T2.Stage w 0 w T2.xhead (Cl na None []) [] (fun _ => s0) (fun _ => [])) by (split; auto).
  destruct (T2.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ (X.P na [] (Some (X.Tx 0 up1 0 X.TWait)) []) G0) as (w2_ & S2 & G2_); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T1]|exact Wn|exact cna|lines|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G2_.
  destruct (T2.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ _ G2_ (X.PConnect cdp zsb na [] [] 0 up1)) as (w6 & S6 & G6); [exact Wn|exact cna|lines; exists []; reflexivity|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G6.
  destruct (T2.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ _ G6 (X.PWrite cdp zsb na [X.asks X.uc0 0 up1] [] 0 up1 0 (X.THead 0 false) 0 _ up1 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))) as (w8 & S8 & G8); [exact Wn|exact cna|lines; exists []; reflexivity|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G8.
  set (uw := X.Uc [] 0 up1 true [a1] []).
  destruct (T2.go_ors rfc w 0 _ _ _ _ _ _ 0 uw s0 oa1 G8 eq_refl eq_refl O1' coa) as (w9 & S9 & G9).
  set (oa2 := N (Some (Obj w1 true false true [] false true d1 (Some v1) ur1)) None wdown false ur1 [] false kback [k1] [e1] G1).
  destruct (T2.go_or rfc w 0 _ _ _ _ _ _ 0 uw oa2 G9 eq_refl) as (w10 & S10 & G10); [| apply cover_flat; [vm_compute; reflexivity|exact M1']|].
  { destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U1) as (ou & En). refine (NB.BOld _ _ _ (WBase _ _ _ _ (OAnswer cdr _ _ wdown [] mhead wresp _ wresp_ok Hw _ _)) _); [exact (NAnswer wdown [] false w1 false true d1 (Some v1) ur1 None [] ur1 [] false kback [k1] [] G1 ltac:(discriminate))| |vm_compute; reflexivity|].
    - eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U1)|]. split; [reflexivity|]. intros _. do 3 eexists. exact En.
    - intros x e y Ex _ Ph _ _. cbn in Ex. injection Ex as <-. cbn [o_c] in Ph. rewrite En in Ph. injection Ph as <-. exact Logic.I. }
  set (oc := kept_or k1 (G1 ++ [Kept 0])).
  destruct (T2.go_ors rfc w 0 _ _ _ _ _ _ 0 uw oa2 oc G10 eq_refl eq_refl (finish uk1 uk2 w1 v1 uk1 d1 ur1 None ur1 [] wdown [k1] [e1] G1 _ _ _ _ _ _ _ _ U1 (or_introl eq_refl) ltac:(discriminate))) as (w11 & S11 & G11); [apply cover_flat; [vm_compute; reflexivity|cbn [oc kept_or s_octs]; rewrite lost_app, M1'; reflexivity]|].
  set (os1 := fun c : nat => match c with 0 => oc | _ => s0 end). apply (T2.stage_or _ _ _ _ _ _ _ os1) in G11; [|intros [|c]; reflexivity].
  assert (Gc : exists z, octz (s_wire oc) = octz wdown ++ z) by (exists []; rewrite app_nil_r; reflexivity).
  destruct (T2.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ _ G11 (X.PRecv cdp zsb na [uw] [] (Some (X.Tx 0 up1 (len up1) (X.THead 0 false))) 0 uw (octz wdown) eq_refl eq_refl eq_refl ltac:(discriminate))) as (w12 & S12 & G12); [exact Wn|exact cna|lines; exact Gc|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G12.
  set (nw := N (Some (Obj s1 true false true [] false true b1 (Some m1) cr1)) None wdown false cr1 [] false kback [l1] [e1] F1).
  assert (cnw : covers_down nw (sent T2.xhead)) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (Ww : CX.ReadWhole nw) by (eexists; split; [reflexivity|exact Wc]).
  destruct (T2.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ (X.P nw [first_] (Some (X.Tx 0 up1 (len up1) (X.TDone 0 false))) [(0, Some (0, 0))]) G12) as (w13 & S13 & G13); [|exact Wn|exact cnw|lines; exact Gc|].
  { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb na nw [X.Uc (octz wdown) 0 up1 true [a1] []] [] 0 up1 (len up1) 0 false _ whead_read (X.Deci (Some 5%Z) false false) mhead o1 lhead X.Plain [(n_length, [x35])] false [] [] [] eq_refl Hr _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1) (r1_line _ _ _ _ _ _ _ _ _ _ _ C1) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; discriminate|vm_compute; discriminate|discriminate| |reflexivity].
    cbv zeta. rewrite (down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o1) = wdown). exact (NAnswer wdown [] false s1 false true b1 (Some m1) cr1 None [] cr1 [] false kback [l1] [] F1 ltac:(discriminate)). }
  cbn [X.p_n X.p_cs X.p_tx X.p_src] in G13.
  destruct (T2.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ _ G13 (X.PKeep cdp zsb nw [first_] [(0, Some (0, 0))] 0 up1 0 _ eq_refl eq_refl)) as (w14 & S14 & G14); [exact Ww|exact cnw|lines; exact Gc|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G14.
  set (nz := N None (Some ck1) [] false cr1 wdown false c0 [l1] [e1] (F1 ++ [Kept 0])).
  destruct (T2.go_sides rfc w 0 T0 _ _ _ nz _ _ _ _ _ G14 (finish ck1 ck2 s1 m1 ck1 b1 cr1 None cr1 [] wdown [l1] [e1] F1 _ _ _ _ _ _ _ _ C1 (or_introl eq_refl) ltac:(discriminate))) as (w15 & S15 & [D1 D2 D3 D4 D5 D6]); [apply cover_flat; [vm_compute; reflexivity|cbn [nz s_octs]; rewrite lost_app, L1; reflexivity]|lines; exact Gc|].
  pose proof (star_app _ _ _ _ S2 (star_app _ _ _ _ S6 (star_app _ _ _ _ S8 (star_app _ _ _ _ S9 (star_app _ _ _ _ S10 (star_app _ _ _ _ S11 (star_app _ _ _ _ S12 (star_app _ _ _ _ S13 (star_app _ _ _ _ S14 S15))))))))) as All.
  destruct (hist_on_o _ _ _ _ _ _ _ H1 All) as (h & M & H & _ & _ & Ee). exists h, M, k1, (G1 ++ [Kept 0]). split; [exact H|]. rewrite Ee. split.
  - exact D3.
  - exact D4.
  - rewrite lost_app, M1'. reflexivity.
  - exact D1.
  - rewrite D2. reflexivity.
  - unfold side_o. rewrite D2. reflexivity.
  - intros j N. destruct (D6 j N) as (X1 & X2). destruct (Ofr j N) as (Y1 & Y2). split; congruence.
  - intros c. rewrite D5. destruct c as [|[|c]]; reflexivity.
  - exists l1. unfold side_o. rewrite D2. split; [reflexivity|]. unfold X.body_chunked, ReqAgree.life_obj. cbn [o_c l1 l_end]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)). reflexivity.
Qed.

(** ** Client 1 has asked, and nginx holds connection 0 for it *)
(** [ev]: what client 1 did; [n]: nginx toward it, the request read whole;
    [up]: the text for the origin.  No octet of it was written. *)
Record Held (w : oworld) (ev : list xdo) (n : st) (up : bytes) (k : life) (G : list oct_ev) : Prop := mkHeld {
  hd_ev : o_ev w 1 = ev; hd_cl : m_cl (o_px w) 1 = Cl n (Some (X.Tx 0 up 0 (X.THead 0 true))) []; hd_cs : m_cs (o_px w) = [X.asks first_ 0 up];
  hd_or : forall c, o_or w c = match c with 0 => kept_or k G | _ => s0 end; hd_lost : lost G = 0%Z; hd_tx : forall j, j <> 1 -> q_tx (m_cl (o_px w) j) = None;
  hd_cov : covers_down n (sent ev); hd_whole : CX.ReadWhole n; hd_calm : Calm w;
  hd_kept : forall j, j <> 1 -> s_ctl (side_o w j) = c0 }.
Record Side1 (n : st) (ev : list xdo) (up m : bytes) : Prop := mkSide1 {
  s1_cov : covers_down n (sent ev); s1_whole : CX.ReadWhole n; s1_meth : X.method_of n m; s1_sides : csides cdp s0 n; s1_ctl : s_ctl n = kback; s1_open : s_shut n = false; s1_none : s_resp n = []; s1_wire : s_wire n = []; s1_life : len (s_lives n) = 1;
  s1_ready : exists o, s_cur n = Some o /\ o_hand o = true /\ o_left o = false /\ o_sent o = false /\ o_keep o = true /\ X.up_text zsb o up;
  s1_ans : forall h, h <> [] -> exists n', answer h [] false n n' /\ covers_down n' (sent ev) /\ s_ctl n' = kback }.
Lemma head_side : exists n, Side1 n T2.xhead up1 mhead.
Proof.
  destruct c_first as (m1 & s1 & C1). destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ (start_in [] cr1 fresh0) cr1 None cr1 [] [] [] [] C1) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr1) P1) as P1'. clear P1. cbn [app] in P1'. pose proof (zs2_lost _ _ _ _ P1' eq_refl : lost F1 = 0%Z) as L1.
  match type of P1' with zs2 _ _ _ ?n => exists n end. split; [apply cover_flat; [vm_compute; reflexivity|exact L1]|eexists; split; [reflexivity|exact (T2.whole_of_read _ _ _ _ _ _ _ _ _ _ _ C1)]|eexists; split; [reflexivity|exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1)]|exact (sides_c _ _ _ (zs2_sides _ _ _ _ P1'))|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity| |].
  - eexists. do 5 (split; [reflexivity|]). exists lhead. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1), (r1_at _ _ _ _ _ _ _ _ _ _ _ C1). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C1) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity.
  - intros h Nh. eexists. split; [apply NAnswer; exact Nh|]. split; [apply cover_flat; [vm_compute; reflexivity|exact L1]|reflexivity].
Qed.
Lemma post_side : exists n, Side1 n T2.xpost up2 wpost.
Proof.
  destruct c_alone as (m2 & s2 & C2). destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ (start_in [] cr2 fresh0) cr2 None cr2 [] [] [] [] C2) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr2) P1) as P1'. clear P1. cbn [app] in P1'. pose proof (zs2_lost _ _ _ _ P1' eq_refl : lost F1 = 0%Z) as L1.
  match type of P1' with zs2 _ _ _ ?n => exists n end. split; [apply cover_flat; [vm_compute; reflexivity|exact L1]|eexists; split; [reflexivity|exact (T2.whole_of_read _ _ _ _ _ _ _ _ _ _ _ C2)]|eexists; split; [reflexivity|exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2)]|exact (sides_c _ _ _ (zs2_sides _ _ _ _ P1'))|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity| |].
  - eexists. do 5 (split; [reflexivity|]). exists wline. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2), (r1_at _ _ _ _ _ _ _ _ _ _ _ C2). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C2) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity.
  - intros h Nh. eexists. split; [apply NAnswer; exact Nh|]. split; [apply cover_flat; [vm_compute; reflexivity|exact L1]|reflexivity].
Qed.
(** The states here are [Calm]. *)
Lemma calm_by w : (forall j, seen (o_ev w j) = EOpen) -> (forall j, k_gone (s_ctl (side_o w j)) = false /\ k_ling (s_ctl (side_o w j)) = false) -> (forall c, k_gone (s_ctl (o_or w c)) = false /\ k_ling (s_ctl (o_or w c)) = false) -> (forall c u, con_o w c = Some u -> ~ Over u) -> Calm w.
Proof. intros A B C D. split; [exact A| |exact D]. intros [j|c] [Q|Q]; cbn [back] in Q; [destruct (B j)|destruct (B j)|destruct (C c)|destruct (C c)]; congruence. Qed.
Lemma held n ev up m : Side1 n ev up m -> Forall Speaks ev -> seen ev = EOpen -> exists h M k G, hist h M /\ Held (h M) ev n up k G.
Proof.
  intros [Cv Wn Me Sd Ct Op Rs Wi Li (o & Cu & H1 & H2 & H3 & H4 & Tx) _] Sp Se. destruct kept_one as (h0 & M0 & k & G & H0 & [K1 K2 K3 K4 K5 K6 K7 _ _]). pose proof (lets_rfc cc) as Le.
  destruct (O2.add_side rfc cdp cdr hostb Le h0 M0 ev 1 n H0 (K7 1 ltac:(discriminate)) Sp Sd Cv) as (h1 & M1 & (H1' & _) & Ev1 & Cl1 & A1). set (w := h1 M1) in *.
  assert (T0 : forall j, j <> 1 -> q_tx (m_cl (o_px w) j) = None) by (intros j N; rewrite (ap_cl _ _ _ A1 j N); destruct (Nat.eq_dec j 0) as [->|N0]; [exact K5|rewrite (proj2 (K7 j N0)); reflexivity]).
  assert (G0 : T2.Stage w 1 w ev (Cl n None []) [first_] (fun c => match c with 0 => kept_or k G | _ => s0 end) (m_who (o_px w))).
  { split; auto; [rewrite (ap_cs _ _ _ A1); exact K1|]. intros c. rewrite (ap_or _ _ _ A1). apply K2. }
  assert (Ga : exists z, octz (s_wire (kept_or k G)) = octz wdown ++ z) by (exists []; rewrite app_nil_r; reflexivity).
  destruct (T2.go_old rfc w 1 T0 _ _ _ _ _ _ _ _ (X.P n [first_] (Some (X.Tx (now n) up 0 X.TWait)) []) G0) as (w2 & S2 & G2); [eapply X.PStart; [exact Op|exact Cu|exact H1|exact H2|exact H3|rewrite Ct; reflexivity|exact Tx]|exact Wn|exact Cv|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G2.
  assert (Nw : now n = 0).
  { unfold now. rewrite Cu, H2, Li. reflexivity. }
  rewrite Nw in G2.
  destruct (T2.go_old rfc w 1 T0 _ _ _ _ _ _ _ _ _ G2 (X.PReuse cdp zsb n [first_] [] 0 up 0 first_ eq_refl eq_refl eq_refl)) as (w3 & S3 & [D1 D2 D3 D4 _ D6]); [exact Wn|exact Cv|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in *.
  destruct (hist_on_o _ _ _ _ _ _ _ H1' (star_app _ _ _ _ S2 S3)) as (h & M & H & _ & _ & Ee). exists h, M, k, G. split; [exact H|]. rewrite Ee. split; auto.
  - intros j N. rewrite (proj2 (D6 j N)). exact (T0 j N).
  - assert (Od : forall j, j <> 1 -> o_ev w3 j = o_ev (h0 M0) j /\ m_cl (o_px w3) j = m_cl (o_px (h0 M0)) j) by (intros j N; destruct (D6 j N) as (-> & ->); split; [exact (ap_ev _ _ _ A1 j N)|exact (ap_cl _ _ _ A1 j N)]).
    apply calm_by.
    + intros j. destruct (Nat.eq_dec j 1) as [->|N]; [rewrite D1; exact Se|]. rewrite (proj1 (Od j N)). destruct (Nat.eq_dec j 0) as [->|N0]; [rewrite K4; reflexivity|rewrite (proj1 (K7 j N0)); reflexivity].
    + intros j. unfold side_o. destruct (Nat.eq_dec j 1) as [->|N]; [rewrite D2; cbn [q_n]; rewrite Ct; split; reflexivity|]. rewrite (proj2 (Od j N)). destruct (Nat.eq_dec j 0) as [->|N0]; [change (q_n (m_cl (o_px (h0 M0)) 0)) with (side_o (h0 M0) 0); rewrite K6; split; reflexivity|rewrite (proj2 (K7 j N0)); split; reflexivity].
    + intros c. rewrite D4. destruct c; split; reflexivity.
    + intros c u U (O & _). unfold con_o in U. rewrite D3 in U. destruct c as [|c]; [injection U as <-; discriminate O|destruct c; discriminate U].
  - intros j N. unfold side_o. rewrite (proj2 (D6 j N)), (ap_cl _ _ _ A1 j N). destruct (Nat.eq_dec j 0) as [->|N0]; [exact K6|rewrite (proj2 (K7 j N0)); reflexivity].
Qed.

(** ** From a state to the next *)
Record Holds (w : oworld) (n : st) (up : bytes) (p : nat) (k : X.uconn) : Prop := mkHolds {
  ho_cl : m_cl (o_px w) 1 = Cl n (Some (X.Tx 0 up p (X.THead 0 true))) []; ho_cs : m_cs (o_px w) = [k]; ho_tx : forall j, j <> 1 -> q_tx (m_cl (o_px w) j) = None;
  ho_cov : covers_down n (sent (o_ev w 1)); ho_whole : CX.ReadWhole n; ho_line : exists z, octz (s_wire (o_or w 0)) = X.u_got k ++ z }.
(** nginx, for client 1. *)
Definition by_px (w : oworld) (p' : X.pst) : oworld := OWorld (o_ev w) (after (o_px w) 1 p') (o_or w).
Lemma px_one w n tx sr cs p' : m_cl (o_px w) 1 = Cl n tx sr -> m_cs (o_px w) = cs -> (forall j, j <> 1 -> q_tx (m_cl (o_px w) j) = None) -> X.pstep cdp zsb (X.P n cs tx sr) p' -> CX.ReadWhole n -> covers_down (X.p_n p') (sent (o_ev w 1)) ->
  (forall c u, nth_error (X.p_cs p') c = Some u -> exists z, octz (s_wire (o_or w c)) = X.u_got u ++ z) -> Step w (by_px w p').
Proof.
  intros Cl_ Cs T0 S Wh Cv L. apply (OwPool rfc cdp cdr hostb w 1 p').
  - unfold as_one. rewrite Cl_, Cs. exact (CX.whole_old Kp Lp _ p' S Wh).
  - intros j c N T. rewrite (T0 j N) in T. discriminate T.
  - exact Cv.
  - exact L.
Qed.
Lemma by_cl w p' : m_cl (o_px (by_px w p')) 1 = Cl (X.p_n p') (X.p_tx p') (X.p_src p'). Proof. exact (after_at _ _ _). Qed.
Lemma by_off w p' j : j <> 1 -> m_cl (o_px (by_px w p')) j = m_cl (o_px w) j. Proof. exact (after_off _ _ _ _). Qed.
Lemma by_tx w p' : (forall j, j <> 1 -> q_tx (m_cl (o_px w) j) = None) -> forall j, j <> 1 -> q_tx (m_cl (o_px (by_px w p')) j) = None.
Proof. intros T j N. rewrite by_off by exact N. exact (T j N). Qed.
Lemma calm_px w p' : Calm w -> k_gone (s_ctl (X.p_n p')) = false -> k_ling (s_ctl (X.p_n p')) = false -> (forall c u, nth_error (X.p_cs p') c = Some u -> ~ Over u) -> Calm (by_px w p').
Proof.
  intros [A B C] G L O. split; [exact A| |exact O]. intros [j|c]; [|exact (B (Up c))]. destruct (Nat.eq_dec j 1) as [->|N].
  - cbn [back]. unfold side_o. rewrite by_cl. cbn [q_n]. intros [Q|Q]; congruence.
  - intros Q. apply (B (Dn j)). cbn [back] in *. unfold side_o in *. rewrite by_off in Q by exact N. exact Q.
Qed.
Definition by_cl1 (w : oworld) (e : xdo) : oworld := OWorld (put 1 (o_ev w 1 ++ [e]) (o_ev w)) (o_px w) (o_or w).
Lemma cl_step w e : Can (s_wire (side_o w 1)) (s_shut (side_o w 1) = true) (o_ev w 1) e -> rfc 1 (o_ev w 1) e -> Step w (by_cl1 w e).
Proof. intros C R. apply (OwClient rfc cdp cdr hostb w 1 e); [exact C|exact R|apply put_at|intros j N; exact (put_off _ _ _ _ N)]. Qed.
Lemma calm_cl w e : Calm w -> (forall x, e <> ExSees x) -> Calm (by_cl1 w e).
Proof.
  intros [A B C] N. split; [|exact B|exact C]. intros j. cbn [by_cl1 o_ev]. destruct (Nat.eq_dec j 1) as [->|Nj]; [rewrite put_at, seen_snoc|rewrite put_off by exact Nj; apply A]. destruct e; try apply A. destruct (N e eq_refl).
Qed.
(** The origin of connection 0. *)
Lemma or_star w u a b : con_o w 0 = Some u -> o_or w 0 = a -> zs2 uk1 uk2 a b -> covers_down b (X.u_wire u) -> exists w', star (fun w w' => Step w w' /\ o_px w' = o_px w) w w' /\ o_px w' = o_px w /\ o_ev w' = o_ev w /\ o_or w' 0 = b /\ forall c, c <> 0 -> o_or w' c = o_or w c.
Proof.
  intros U Ea Z. induction Z as [|b d _ IH S]; intros Cv; [exists w; split; [apply star_refl|auto]|]. destruct (IH (covers_less _ _ _ _ S Cv)) as (v & Sv & P & E & B & O).
  exists (OWorld (o_ev v) (o_px v) (put 0 d (o_or v))). split; [|cbn [o_px o_ev o_or]; split; [exact P|]; split; [exact E|]; split; [apply put_at|intros c N; rewrite put_off by exact N; exact (O c N)]].
  refine (star_app _ _ _ _ Sv (star_one _ _ _ _)). split; [|reflexivity]. apply (OwOrigin rfc cdp cdr hostb v 0 u d); [unfold con_o in *; rewrite P; exact U|rewrite B; exact (side_body _ _ _ S)|]. exists (X.u_wire u). split; [apply starts_refl|exact Cv].
Qed.
(** It reads the HEAD that is behind the first one, and answers. *)
Lemma origin_again w u k G : con_o w 0 = Some u -> X.u_wire u = up1 ++ up1 -> o_or w 0 = kept_or k G -> lost G = 0%Z -> Calm w -> exists w' k' F, star (fun w w' => Step w w' /\ o_px w' = o_px w) w w' /\ o_px w' = o_px w /\ o_ev w' = o_ev w /\ Calm w' /\
  s_lives (o_or w' 0) = [k; k'] /\ whole (l_end k') /\ s_wire (o_or w' 0) = wdown ++ wdown /\ s_resp (o_or w' 0) = [e1; OutEv 1 true wdown Whole] /\ s_octs (o_or w' 0) = F.
Proof.
  intros U Wu Eo LG Ca. destruct T2.u_again as (v2 & w2 & U2). destruct head_response as (_ & Hw & _). set (d2 := anew um1).
  destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d2 ur1 (Some uk1) (ur1 ++ ur1) wdown [k] [e1] G U2) as (G2 & O2). pose proof (zs2_app _ _ _ _ _ (begin_next uk1 uk2 um1 ur1 ur1 wdown uk1 [k] [e1] G eq_refl eq_refl eq_refl eq_refl) O2) as O2'. clear O2. cbn [app] in O2'. fold d2 in O2'. set (k' := Life d2 v2 w2 ur1 _) in *.
  assert (M2 : lost G2 = 0%Z) by (refine (eq_trans (zs2_lost _ _ _ _ O2' eq_refl : lost G2 = lost G) LG)).
  match type of O2' with zs2 _ _ _ ?n => set (ob := n) in * end. assert (cob : covers_down ob (X.u_wire u)) by (rewrite Wu; apply cover_flat; [vm_compute; reflexivity|exact M2]).
  destruct (or_star w u _ ob U Eo O2' cob) as (w1 & S1 & P1 & E1 & B1 & Oo1).
  destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U2) as (ou & En).
  set (oo := fun y w => N (Some (Obj w2 true false true [] false true d2 (Some v2) ur1)) (Some uk1) y false (ur1 ++ ur1) w false kback [k; k'] [e1; OutEv 1 true wdown Whole] G2).
  assert (Co : forall y x, covers_down (oo y x) (X.u_wire u)) by (intros y x; rewrite Wu; apply cover_flat; [vm_compute; reflexivity|exact M2]).
  set (wa := OWorld (o_ev w1) (o_px w1) (put 0 (oo wdown wdown) (o_or w1))).
  assert (Sa : Step w1 wa).
  { apply (OwOrigin rfc cdp cdr hostb w1 0 u (oo wdown wdown)); [unfold con_o in *; rewrite P1; exact U| |exists (X.u_wire u); split; [apply starts_refl|apply Co]]. rewrite B1.
    refine (NB.BOld _ _ _ (WBase _ _ _ _ (OAnswer cdr _ _ wdown [] mhead wresp _ wresp_ok Hw _ _)) _); [exact (NAnswer wdown [] false w2 false true d2 (Some v2) ur1 (Some uk1) [] (ur1 ++ ur1) wdown false kback [k; k'] [e1] G2 ltac:(discriminate))| |vm_compute; reflexivity|].
    - eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U2)|]. split; [reflexivity|]. intros _. do 3 eexists. exact En.
    - intros x e y Ex _ Ph _ _. cbn in Ex. injection Ex as <-. cbn [o_c] in Ph. rewrite En in Ph. injection Ph as <-. exact Logic.I. }
  destruct (or_star wa u (oo wdown wdown) (oo [] (wdown ++ wdown))) as (w3 & S3 & P3 & E3 & B3 & Oo3); [unfold con_o in *; cbn [wa o_px]; rewrite P1; exact U|apply put_at| |apply Co|].
  { apply zs2_one; [refine (eq_rect _ (fun y => side _ (oo y wdown) _) (NSend cdr _ _ wdown [] _ _ _ _ _ _ _ _) _ (app_nil_r wdown)); discriminate|]. intros o [= <-]. unfold Fine. cbn [o_c]. rewrite En. exact Logic.I. }
  exists w3, k', G2. split; [exact (star_app _ _ _ _ S1 (star_app _ _ _ _ (star_one _ _ _ (conj Sa (eq_refl : o_px wa = o_px w1))) S3))|]. cbn [wa o_px o_ev] in P3, E3. split; [congruence|]. split; [congruence|]. split.
  - destruct Ca as [A B C]. split; [intros j; rewrite E3, E1; apply A| |intros c v; unfold con_o; rewrite P3, P1; exact (C c v)]. intros [j|c]; cbn [back].
    + unfold side_o. rewrite P3, P1. exact (B (Dn j)).
    + destruct (Nat.eq_dec c 0) as [->|N]; [rewrite B3; intros [Q|Q]; discriminate Q|]. rewrite (Oo3 c N). cbn [wa o_or]. rewrite put_off by exact N. rewrite (Oo1 c N). exact (B (Up c)).
  - rewrite B3. split; [reflexivity|]. split; [exact (T2.whole_of_read _ _ _ _ _ _ _ _ _ _ _ U2)|]. repeat split.
Qed.

(** ** Two rules on one state (D2-33) *)
Definition Base_retry (w : oworld) : Prop := exists w', Step w w' /\ Ends w w' 1 0 /\ fate_of (as_one (o_px w) 1) (as_one (o_px w') 1) 0 = FAgain.
Definition May_retry (l : lworld) : Prop := exists l', Lstep l l' /\ Ends (l_w l) (l_w l') 1 0 /\ fate_of (as_one (o_px (l_w l)) 1) (as_one (o_px (l_w l')) 1) 0 = FAgain.
Lemma base_retry w n up p u m : Holds w n up p u -> X.method_of n m -> p = 0 \/ ~ X.once m -> Base_retry w.
Proof.
  intros [Hc Hs Ht Hv Hw Hl] Me Or. set (p' := X.P n [X.closed u] (Some (X.Tx 0 up 0 X.TWait)) []).
  assert (S : Step w (by_px w p')) by (refine (px_one w n _ _ _ p' Hc Hs Ht (X.PRetry cdp zsb n [u] [] 0 up p 0 u m eq_refl Me Or) Hw Hv _); intros [|c] v V; [injection V as <-; exact Hl|destruct c; discriminate V]).
  exists (by_px w p'). split; [exact S|]. split; [split; unfold tx_of; rewrite ?by_cl, ?Hc; reflexivity|]. unfold as_one. rewrite by_cl, Hc. reflexivity.
Qed.
Lemma may_is l n up p u m : Fit l -> Holds (l_w l) n up p u -> X.method_of n m -> (p = 0 \/ ~ X.once m) -> told l (Up 0) Back = Some Cut -> May_retry l <-> l_saw l 1 = false /\ (l_sent l 1 = false \/ ~ X.once m).
Proof.
  intros F H Me Or T. pose proof (ho_cl _ _ _ _ _ H) as Hc. assert (Sd : side_o (l_w l) 1 = n) by (unfold side_o; now rewrite Hc). assert (Tx : tx_of (l_w l) 1 = Some (X.Tx 0 up p (X.THead 0 true))) by (unfold tx_of; now rewrite Hc). split.
  - intros (l' & S & En & Fa). destruct (line_silent _ _ _ _ _ _ S) as [Q|(_ & _ & _ & S')]; [rewrite Q in En; destruct En as (A & B); congruence|].
    destruct (proj1 (retry_gate _ _ _ _ _ _ _ _ _ F S' En Fa Tx) ltac:(eauto)) as (Sa & _ & (m' & Me' & Or')). split; [exact Sa|]. rewrite Sd in Me'. assert (m' = m) as -> by (destruct Me as (o & E & (l1 & L1 & ->)), Me' as (o' & E' & (l2 & L2 & ->)); assert (o' = o) as -> by congruence; now rewrite (ReqMade.shown_one _ _ _ L1 L2)). exact Or'.
  - intros (Sa & Or'). destruct (base_retry _ _ _ _ _ _ H Me Or) as (w' & S & En & Fa). destruct (proj2 (retry_gate _ _ _ _ _ _ _ _ _ F S En Fa Tx)) as (l' & S' & E'); [split; [exact Sa|]; split; [exists Cut; exact T|]; exists m; rewrite Sd; auto|]. exists l'. rewrite E'. auto.
Qed.
Lemma held_start n ev up m : Side1 n ev up m -> Forall Speaks ev -> seen ev = EOpen -> exists l k G, Reach l /\ Held (l_w l) ev n up k G /\ Clean l /\ (forall j, l_saw l j = false) /\ (forall i s, told l i s = None) /\ l_sent l 1 = false.
Proof.
  intros S1 Sp Se. destruct (held _ _ _ _ S1 Sp Se) as (h & M & k & G & H & Hd). destruct (lift_end _ _ _ _ _ _ H (hd_calm _ _ _ _ _ _ Hd)) as (g & N & Hg & E & C & Sa & Nf). exists (g N), k, G. split; [exists g, N; auto|]. rewrite E. split; [exact Hd|]. split; [exact C|]. split; [exact Sa|]. split.
  - intros i s. destruct (told_case (g N) i s) as [T|T]; [exact T|exfalso]. destruct (cl_told _ C _ _ T) as [Tf|(c & -> & -> & Q & _)]; [exact (Nf _ _ Tf)|]. rewrite E in Q. cbn [quit] in Q. unfold con_o in Q. rewrite (hd_cs _ _ _ _ _ _ Hd) in Q. destruct c as [|c]; [discriminate Q|destruct c; discriminate Q].
  - destruct (l_sent (g N) 1) eqn:Q; [|reflexivity]. pose proof (cl_sent _ C 1 (X.Tx 0 up 0 (X.THead 0 true))) as Z. rewrite E in Z. unfold tx_of in Z. rewrite (hd_cl _ _ _ _ _ _ Hd) in Z. specialize (Z eq_refl ltac:(discriminate) Q). cbn in Z. lia.
Qed.
Lemma held_holds w ev n up k G : Held w ev n up k G -> Holds w n up 0 (X.asks first_ 0 up).
Proof. intros [A B C D E F Cv Wh Ca _]. split; auto; [rewrite A; exact Cv|]. rewrite D. exists []. rewrite app_nil_r. reflexivity. Qed.
Lemma client_holds w n up p u e : Holds w n up p u -> sent_ev e = [] -> Holds (by_cl1 w e) n up p u.
Proof. intros [A B C D E F] Z. split; auto. cbn [by_cl1 o_ev]. rewrite put_at, sent_snoc, Z, app_nil_r. exact D. Qed.
(** Nothing of the POST is written, and its connection has failed.  Four
    states, two and two with the same programs.  The older model has the retry
    in all four; the source, and [TcpWorld], in two. *)
Theorem two_rules : exists la lb lc ld, Reach la /\ Reach lb /\ Reach lc /\ Reach ld /\
  (* a call to write was made, and gave nothing *)
  (l_w lb = l_w la /\ l_sent la 1 = false /\ l_sent lb 1 = true /\ l_saw lb 1 = false) /\
  (* the client has closed, and this has come to nginx: not found yet, and found *)
  (l_w ld = l_w lc /\ quit (l_w lc) (Dn 1) Front = true /\ told lc (Dn 1) Front = Some Fin /\ l_saw lc 1 = false /\ l_saw ld 1 = true /\ l_sent ld 1 = false) /\
  (forall l, In l [la; lb; lc; ld] -> Base_retry (l_w l) /\ told l (Up 0) Back = Some Cut /\ X.method_of (side_o (l_w l) 1) wpost /\ wrote (l_w l) (Up 0) Front = len up1 /\ exists x, tx_of (l_w l) 1 = Some x /\ X.t_put x = 0) /\
  May_retry la /\ ~ May_retry lb /\ May_retry lc /\ ~ May_retry ld.
Proof.
  destruct post_side as (n & S1). destruct (held_start _ _ _ _ S1 ltac:(repeat constructor) eq_refl) as (l0 & k & G & R0 & Hd & C0 & Sa0 & T0 & Se0). pose proof (held_holds _ _ _ _ _ _ Hd) as Ho. pose proof (s1_meth _ _ _ _ S1) as Me. assert (On : X.once wpost) by (left; reflexivity).
  assert (Facts : forall l, Holds (l_w l) n up2 0 (X.asks first_ 0 up2) -> told l (Up 0) Back = Some Cut -> Base_retry (l_w l) /\ told l (Up 0) Back = Some Cut /\ X.method_of (side_o (l_w l) 1) wpost /\ wrote (l_w l) (Up 0) Front = len up1 /\ exists x, tx_of (l_w l) 1 = Some x /\ X.t_put x = 0).
  { intros l H T. split; [exact (base_retry _ _ _ _ _ _ H Me (or_introl eq_refl))|]. split; [exact T|]. split; [unfold side_o; rewrite (ho_cl _ _ _ _ _ H); exact Me|]. split; [cbn [wrote]; unfold con_o; rewrite (ho_cs _ _ _ _ _ H); reflexivity|]. unfold tx_of. rewrite (ho_cl _ _ _ _ _ H). eexists. split; reflexivity. }
  (* the path fails at once *)
  destruct (cut_up rfc cdp cdr hostb l0 0 (cl_fit _ C0) (or_introl (T0 _ _))) as (la & Xa & Wa & Fa & Saa & Sea & Ta & _ & _ & _).
  (* a call first *)
  set (lx := LW (l_w l0) (l_dir l0) (l_cut l0) (put 1 true (l_sent l0)) (l_saw l0) (l_log l0)).
  assert (Sx : Lstep l0 lx) by (apply (LsCall _ _ _ _ l0 1 0); [unfold tx_of; rewrite (hd_cl _ _ _ _ _ _ Hd); reflexivity|cbn [quit]; unfold con_o; rewrite (hd_cs _ _ _ _ _ _ Hd); reflexivity|exact Se0|apply Sa0]).
  destruct (cut_up rfc cdp cdr hostb lx 0 (fit_step _ _ _ _ _ _ Sx (cl_fit _ C0)) (or_introl (T0 _ _))) as (lb & Xb & Wb & Fb & Sab & Seb & Tb & _ & _ & _).
  (* the client closes *)
  assert (Shc : Can (s_wire (side_o (l_w l0) 1)) (s_shut (side_o (l_w l0) 1) = true) (o_ev (l_w l0) 1) ExShuts) by exact Logic.I.
  destruct (go_one _ _ _ _ l0 (by_cl1 (l_w l0) ExShuts) R0 C0 (hd_calm _ _ _ _ _ _ Hd) (calm_cl _ ExShuts (hd_calm _ _ _ _ _ _ Hd) (fun x Q => match Q with eq_refl => Logic.I end)) (cl_step _ _ Shc Logic.I)) as (l1 & R1 & X1 & W1 & C1 & Sa1 & T1 & _).
  { intros j Q. rewrite Sa0 in Q. discriminate Q. }
  assert (H1 : Holds (l_w l1) n up2 0 (X.asks first_ 0 up2)) by (rewrite W1; apply client_holds; [exact Ho|reflexivity]).
  assert (Op1 : quit (l_w l1) (Up 0) Front = false) by (cbn [quit]; unfold con_o; rewrite (ho_cs _ _ _ _ _ H1); reflexivity).
  assert (T1' : told l1 (Dn 1) Front = None /\ told l1 (Up 0) Back = None).
  { split; [destruct (T1 (Dn 1) Front) as [->|(_ & c & Q & _)]; [apply T0|discriminate Q]|]. destruct (T1 (Up 0) Back) as [->|(_ & c & Q & _ & Q')]; [apply T0|]. injection Q as <-. rewrite W1 in Op1. congruence. }
  assert (Q1 : quit (l_w l1) (Dn 1) Front = true) by (rewrite W1; cbn [quit by_cl1 o_ev]; rewrite put_at, stopped_snoc; apply orb_true_r).
  destruct (fin_in _ _ _ _ l1 (Dn 1) Front R1 C1 Q1 (proj1 T1')) as (l2 & R2 & X2 & W2 & C2 & T2_ & K2 & Sa2 & Se2 & _).
  destruct (cut_up rfc cdp cdr hostb l2 0 (cl_fit _ C2)) as (lc & Xc & Wc & Fc & Sac & Sec & Tc & Kc & _ & _); [left; rewrite (proj1 (K2 (Up 0) Back ltac:(discriminate))); exact (proj2 T1')|].
  assert (Hc : Holds (l_w lc) n up2 0 (X.asks first_ 0 up2)) by (rewrite Wc, W2; exact H1).
  assert (Tcd : told lc (Dn 1) Front = Some Fin) by (rewrite Kc by discriminate; exact T2_).
  assert (Scw : l_saw lc 1 = false) by (rewrite Sac, Sa2, Sa1; apply Sa0).
  assert (Sed : l_sent lc 1 = false).
  { rewrite Sec. destruct (l_sent l2 1) eqn:Q; [|reflexivity]. pose proof (cl_sent _ C2 1 (X.Tx 0 up2 0 (X.THead 0 true))) as Z. rewrite W2 in Z. unfold tx_of in Z. rewrite (ho_cl _ _ _ _ _ H1) in Z. specialize (Z eq_refl ltac:(discriminate) Q). cbn in Z. lia. }
  set (ld := LW (l_w lc) (l_dir lc) (l_cut lc) (l_sent lc) (put 1 true (l_saw lc)) (l_log lc)).
  assert (Sd : Lstep lc ld) by (apply LsSee; [unfold tx_of; rewrite (ho_cl _ _ _ _ _ Hc); discriminate|rewrite Tcd; discriminate|exact Scw]).
  pose proof (reach_star _ _ _ _ _ _ R0 Xa) as Ra. pose proof (reach_star _ _ _ _ _ _ (reach_one _ _ _ _ _ _ R0 Sx) Xb) as Rb. pose proof (reach_star _ _ _ _ _ _ R2 Xc) as Rc. pose proof (reach_one _ _ _ _ _ _ Rc Sd) as Rd.
  assert (Ha : Holds (l_w la) n up2 0 (X.asks first_ 0 up2)) by (rewrite Wa; exact Ho). assert (Hb : Holds (l_w lb) n up2 0 (X.asks first_ 0 up2)) by (rewrite Wb; exact Ho).
  exists la, lb, lc, ld. do 4 (split; [assumption|]). split; [split; [now rewrite Wa, Wb|]; split; [now rewrite Sea|]; split; [rewrite Seb; apply put_at|rewrite Sab; apply Sa0]|].
  split; [split; [reflexivity|]; split; [rewrite Wc, W2; exact Q1|]; split; [exact Tcd|]; split; [exact Scw|]; split; [apply put_at|exact Sed]|].
  split; [intros l [<-|[<-|[<-|[<-|[]]]]]; apply Facts; assumption|].
  rewrite (may_is la _ _ _ _ _ Fa Ha Me (or_introl eq_refl) Ta), (may_is lb _ _ _ _ _ Fb Hb Me (or_introl eq_refl) Tb), (may_is lc _ _ _ _ _ Fc Hc Me (or_introl eq_refl) Tc), (may_is ld _ _ _ _ _ (fit_step _ _ _ _ _ _ Sd Fc) Hc Me (or_introl eq_refl) Tc).
  split; [split; [rewrite Saa; apply Sa0|left; now rewrite Sea]|]. split; [intros (_ & [Q|Q]); [rewrite Seb in Q; cbn [lx l_sent] in Q; rewrite put_at in Q; discriminate Q|exact (Q On)]|]. split; [auto|]. intros (Q & _). cbn [ld l_saw] in Q. rewrite put_at in Q. discriminate Q.
Qed.

(** ** nginx writes the whole HEAD *)
Definition ua : X.uconn := X.asks first_ 0 up1.
Definition uw : X.uconn := X.Uc (octz wdown) n1 (up1 ++ up1) true [a1; T2.a_again] [rd1].
Definition pw (n : st) : X.pst := X.P n [uw] (Some (X.Tx 0 up1 (len up1) (X.THead 0 true))) [].
Lemma open_not_over cs : (forall c u, nth_error cs c = Some u -> X.u_open u = true) -> forall c u, nth_error cs c = Some u -> ~ Over u.
Proof. intros A c u U (O & _). rewrite (A c u U) in O. discriminate O. Qed.
Lemma one_open u : X.u_open u = true -> forall c v, nth_error [u] c = Some v -> X.u_open v = true.
Proof. intros O [|c] v V; [injection V as <-; exact O|destruct c; discriminate V]. Qed.
Lemma writes w n : Holds w n up1 0 ua -> Calm w -> k_gone (s_ctl n) = false -> k_ling (s_ctl n) = false -> Step w (by_px w (pw n)) /\ Calm (by_px w (pw n)) /\ Holds (by_px w (pw n)) n up1 (len up1) uw.
Proof.
  intros [Hc Hs Ht Hv Hw Hl] Ca G L.
  assert (S : X.pstep cdp zsb (X.P n [ua] (Some (X.Tx 0 up1 0 (X.THead 0 true))) []) (pw n)) by exact (X.PWrite cdp zsb n [ua] [] 0 up1 0 (X.THead 0 true) 0 _ up1 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _)).
  split; [|split].
  - refine (px_one w n _ _ _ (pw n) Hc Hs Ht S Hw Hv _). intros [|c] v V; [injection V as <-; exact Hl|destruct c; discriminate V].
  - apply calm_px; auto. apply open_not_over. apply one_open. reflexivity.
  - split; [apply by_cl|reflexivity|apply by_tx; exact Ht|exact Hv|exact Hw|exact Hl].
Qed.
Lemma kback_ctl n : s_ctl n = kback -> k_gone (s_ctl n) = false /\ k_ling (s_ctl n) = false. Proof. intros ->. split; reflexivity. Qed.

(** ** Half closed, and what goes on (D2-32, D2-34) *)
(** Client 1 has sent its HEAD and shuts down its sending; it still reads.
    - [l1]: nginx does not know, and writes the whole request to connection 0.
      One octet of it has come to the origin;
    - [l2]: the end of the client has arrived.  nginx has not looked;
    - [l3]: nginx has found it, and gave up: it closed both connections,
      without an answer.  At the origin nothing has changed, and nothing of
      this close has arrived;
    - [l4]: the origin has the rest of the request, has read it whole and has
      answered.  Nothing of this answer comes to anybody. *)
Theorem half_closed : exists l1 l2 l3 l4, Reach l1 /\ star Lstep l1 l2 /\ star Lstep l2 l3 /\ star Lstep l3 l4 /\
  (half (l_w l1) (Dn 1) Front = true /\ told l1 (Dn 1) Front = None /\ wrote (l_w l1) (Up 0) Front = len (up1 ++ up1) /\ arrived l1 (Up 0) Front = S (len up1)) /\
  (l_w l2 = l_w l1 /\ told l2 (Dn 1) Front = Some Fin /\ l_saw l2 1 = false) /\
  (l_saw l3 1 = true /\ half (l_w l3) (Dn 1) Front = true /\ away (l_w l3) (Dn 1) Back = true /\ away (l_w l3) (Up 0) Front = true /\ s_resp (side_o (l_w l3) 1) = [] /\ (exists q, In (NtEnd 0 1 1 0 FLeft q) (l_log l3)) /\
   o_or (l_w l3) = o_or (l_w l1) /\ len (s_lives (o_or (l_w l3) 0)) = 1 /\ told l3 (Up 0) Front = None /\ arrived l3 (Up 0) Front = S (len up1)) /\
  (len (s_lives (o_or (l_w l4) 0)) = 2 /\ s_resp (o_or (l_w l4) 0) = [e1; OutEv 1 true wdown Whole] /\ wrote (l_w l4) (Up 0) Back = len (wdown ++ wdown) /\ took (l_w l4) (Up 0) Front = len wdown /\
   told l4 (Up 0) Front = None /\ s_wire (side_o (l_w l4) 1) = [] /\ took (l_w l4) (Dn 1) Front = 0 /\ o_px (l_w l4) = o_px (l_w l3)).
Proof.
  destruct head_side as (n & S1). destruct (held_start _ _ _ _ S1 ltac:(repeat constructor) eq_refl) as (l0 & k & G & R0 & Hd & C0 & Sa0 & T0 & Se0). pose proof (held_holds _ _ _ _ _ _ Hd) as Ho. destruct (kback_ctl _ (s1_ctl _ _ _ _ S1)) as (Kg & Kl).
  (* the client shuts down *)
  destruct (go_one _ _ _ _ l0 (by_cl1 (l_w l0) ExShuts) R0 C0 (hd_calm _ _ _ _ _ _ Hd) (calm_cl _ ExShuts (hd_calm _ _ _ _ _ _ Hd) (fun x Q => match Q with eq_refl => Logic.I end)) (cl_step (l_w l0) ExShuts Logic.I Logic.I)) as (la & Ra & _ & Wa & Ca & Saa & Ta & _).
  { intros j Q. rewrite Sa0 in Q. discriminate Q. }
  assert (Ha : Holds (l_w la) n up1 0 ua) by (rewrite Wa; apply client_holds; [exact Ho|reflexivity]).
  assert (Caa : Calm (l_w la)) by (rewrite Wa; exact (calm_cl _ ExShuts (hd_calm _ _ _ _ _ _ Hd) (fun x Q => match Q with eq_refl => Logic.I end))).
  assert (None_ : forall l w', (forall i s, told l i s = None) -> forall l', (forall i s, told l' i s = told l i s \/ told l' i s = Some Cut /\ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true) -> (forall c, quit w' (Up c) Front = false) -> forall i s, told l' i s = None).
  { intros l w' T l' Q O i s. destruct (Q i s) as [->|(_ & c & _ & _ & Q')]; [apply T|rewrite O in Q'; discriminate Q']. }
  assert (Opn : forall w u, m_cs (o_px w) = [u] -> X.u_open u = true -> forall c, quit w (Up c) Front = false).
  { intros w u E O [|c]; cbn [quit]; unfold con_o; rewrite E; [cbn; now rewrite O|destruct c; reflexivity]. }
  rewrite <- Wa in Ta. pose proof (None_ _ _ T0 _ Ta (Opn _ ua (ho_cs _ _ _ _ _ Ha) eq_refl)) as Na.
  (* nginx writes *)
  destruct (writes _ _ Ha Caa Kg Kl) as (Sb & Cab & Hb).
  destruct (go_one _ _ _ _ la _ Ra Ca Caa Cab Sb) as (lb & Rb & _ & Wb & Cb & Sab & Tb & Ab & _).
  { intros j Q. rewrite Saa, Sa0 in Q. discriminate Q. }
  rewrite <- Wb in Hb, Cab, Tb. pose proof (None_ _ _ Na _ Tb (Opn _ uw (ho_cs _ _ _ _ _ Hb) eq_refl)) as Nb.
  assert (Lb : arrived lb (Up 0) Front <= len up1).
  { rewrite (Ab eq_refl 0). pose proof (fi_in _ (cl_fit _ Ca) (Up 0) Front) as Q. cbn [wrote] in Q. unfold con_o in Q. rewrite (ho_cs _ _ _ _ _ Ha) in Q. exact Q. }
  assert (Wrb : wrote (l_w lb) (Up 0) Front = len (up1 ++ up1)) by (cbn [wrote]; unfold con_o; rewrite (ho_cs _ _ _ _ _ Hb); reflexivity).
  destruct (some_in _ _ _ _ lb (Up 0) Front (S (len up1)) Rb Cb (Nb _ _) ltac:(lia) ltac:(rewrite Wrb; vm_compute; lia)) as (l1 & R1 & _ & W1 & C1 & A1 & T1 & Sa1 & _).
  assert (N1 : forall i s, told l1 i s = None) by (intros i s; rewrite T1; apply Nb).
  assert (Ev1 : o_ev (l_w l1) 1 = T2.xhead ++ [ExShuts]) by (rewrite W1, Wb; cbn [by_px o_ev]; rewrite Wa; cbn [by_cl1 o_ev]; rewrite put_at, (hd_ev _ _ _ _ _ _ Hd); reflexivity).
  assert (Or1 : forall c, o_or (l_w l1) c = match c with 0 => kept_or k G | _ => s0 end) by (intros c; rewrite W1, Wb; cbn [by_px o_or]; rewrite Wa; cbn [by_cl1 o_or]; apply (hd_or _ _ _ _ _ _ Hd)).
  assert (Saf : l_saw l1 1 = false) by (rewrite Sa1, Sab, Saa; apply Sa0).
  (* it arrives *)
  destruct (fin_in _ _ _ _ l1 (Dn 1) Front R1 C1 ltac:(cbn [quit]; rewrite Ev1; reflexivity) (N1 _ _)) as (l2 & R2 & X2 & W2 & C2 & T2_ & K2 & Sa2 & _ & _).
  rewrite <- W1 in Hb, Cab. rewrite <- W2 in Hb, Cab.
  (* nginx looks *)
  set (lc := LW (l_w l2) (l_dir l2) (l_cut l2) (l_sent l2) (put 1 true (l_saw l2)) (l_log l2)).
  assert (Sc : Lstep l2 lc) by (apply LsSee; [unfold tx_of; rewrite (ho_cl _ _ _ _ _ Hb); discriminate|rewrite T2_; discriminate|rewrite Sa2; exact Saf]).
  assert (Cc : Clean lc) by (split; [exact (fit_step _ _ _ _ _ _ Sc (cl_fit _ C2))|exact (cl_told _ C2)|exact (cl_sent _ C2)]).
  pose proof (reach_one _ _ _ _ _ _ R2 Sc) as Rc.
  (* it closes the client's connection *)
  destruct Hb as [Hc Hs Ht Hv Hw Hl]. destruct (s1_ready _ _ _ _ S1) as (o & Cu & _). pose proof (s1_open _ _ _ _ S1) as Op. pose proof (s1_none _ _ _ _ S1) as Rs. pose proof (s1_wire _ _ _ _ S1) as Wi.
  destruct n as [cur nx out sh g wi t kk ls E F]. cbn [s_shut s_cur s_resp s_wire s_ctl] in *. subst sh E wi.
  set (ns := N cur nx out true g [] t kk ls [] (F ++ [Closed])). set (t1 := X.Tx 0 up1 (len up1) (X.THead 0 true)) in *.
  assert (Hvs : covers_down ns (sent (o_ev (l_w l2) 1))).
  { destruct Hv as (V1 & V2). split; [exact V1|]. unfold read_to in *. cbn [ns s_got s_octs] in *. rewrite lost_app. cbn. lia. }
  assert (Hws : CX.ReadWhole ns) by exact Hw.
  assert (Ln : forall u, X.u_got u = octz wdown -> forall c v, nth_error [u] c = Some v -> exists z, octz (s_wire (o_or (l_w l2) c)) = X.u_got v ++ z) by (intros u Gu [|c] v V; [injection V as <-; rewrite Gu; exact Hl|destruct c; discriminate V]).
  set (pd := X.P ns [uw] (Some t1) []).
  assert (Sd : Step (l_w lc) (by_px (l_w l2) pd)) by (refine (px_one (l_w l2) _ _ _ _ pd Hc Hs Ht (X.PSide _ _ _ _ _ _ _ (NShut cdp cur nx out g [] t kk ls [] F)) Hw Hvs (Ln uw eq_refl))).
  assert (Cad : Calm (by_px (l_w l2) pd)) by (apply calm_px; auto; apply open_not_over, one_open; reflexivity).
  destruct (go_one _ _ _ _ lc _ Rc Cc Cab Cad Sd) as (ld & Rd & Xd & Wd & Cd & Sad & Td & Ad & _).
  { intros j Q. unfold Leaving, tx_of, side_o, wrote, con_o. cbn [lc l_w]. destruct (Nat.eq_dec j 1) as [->|N].
    - rewrite by_cl, Hc. cbn [pd X.p_tx X.p_n q_tx q_n]. split; [left; reflexivity|]. split; [reflexivity|]. intros c _. cbn [by_px o_px after m_cs pd X.p_cs]. now rewrite Hs.
    - rewrite by_off by exact N. split; [left; reflexivity|]. split; [reflexivity|]. intros c Q'. rewrite (Ht j N) in Q'. discriminate Q'. }
  (* and that of the origin *)
  assert (Hcd : m_cl (o_px (l_w ld)) 1 = Cl ns (Some t1) []) by (rewrite Wd; apply by_cl).
  assert (Htd : forall j, j <> 1 -> q_tx (m_cl (o_px (l_w ld)) j) = None) by (rewrite Wd; apply by_tx; exact Ht).
  assert (Od : o_or (l_w ld) = o_or (l_w l2) /\ o_ev (l_w ld) = o_ev (l_w l2)) by (rewrite Wd; split; reflexivity). destruct Od as (Od & Ed).
  set (ux := X.closed uw). set (pe := X.P ns [ux] (Some t1) []).
  assert (NotR : ~ Over ux) by (intros (_ & Re); revert Re; apply head_not_rest; vm_compute; split; [discriminate|]; split; [reflexivity|]; intros r [<-|[]]; discriminate).
  assert (Nx : forall c v, nth_error [ux] c = Some v -> ~ Over v) by (intros [|c] v V; [injection V as <-; exact NotR|destruct c; discriminate V]).
  assert (Se_ : Step (l_w ld) (by_px (l_w ld) pe)).
  { refine (px_one (l_w ld) _ _ _ _ pe Hcd ltac:(rewrite Wd; reflexivity) Htd (X.PDrop cdp zsb ns [uw] [] t1 0 uw eq_refl eq_refl eq_refl) Hws ltac:(rewrite Ed; exact Hvs) ltac:(rewrite Od; exact (Ln ux eq_refl))). }
  assert (Cad' : Calm (l_w ld)) by (rewrite Wd; exact Cad).
  assert (Cae : Calm (by_px (l_w ld) pe)) by (apply calm_px; auto).
  destruct (go_one _ _ _ _ ld _ Rd Cd Cad' Cae Se_) as (le & Re & Xe & We & Ce & Sae & Te & Ae & _).
  { intros j Q. unfold Leaving, tx_of, side_o, wrote, con_o. destruct (Nat.eq_dec j 1) as [->|N].
    - rewrite by_cl, Hcd. cbn [pe X.p_tx X.p_n q_tx q_n]. split; [left; reflexivity|]. split; [reflexivity|]. intros c Q'. cbn in Q'. injection Q' as <-. cbn [by_px o_px after m_cs pe X.p_cs]. rewrite Wd. reflexivity.
    - rewrite by_off by exact N. split; [left; reflexivity|]. split; [reflexivity|]. intros c Q'. rewrite (Htd j N) in Q'. discriminate Q'. }
  (* the attempt is over *)
  assert (Hce : m_cl (o_px (l_w le)) 1 = Cl ns (Some t1) []) by (rewrite We; apply by_cl).
  assert (Hte : forall j, j <> 1 -> q_tx (m_cl (o_px (l_w le)) j) = None) by (rewrite We; apply by_tx; exact Htd).
  assert (Oe : o_or (l_w le) = o_or (l_w l2) /\ o_ev (l_w le) = o_ev (l_w l2)) by (rewrite We; split; [exact Od|exact Ed]). destruct Oe as (Oe & Ee).
  set (pf := X.P ns [ux] None []).
  assert (Sf : Step (l_w le) (by_px (l_w le) pf)).
  { refine (px_one (l_w le) _ _ _ _ pf Hce ltac:(rewrite We; reflexivity) Hte (X.PAbort cdp zsb ns [ux] [] t1 eq_refl _) Hws ltac:(rewrite Ee; exact Hvs) ltac:(rewrite Oe; exact (Ln ux eq_refl))). intros c Q. cbn in Q. injection Q as <-. exists ux. split; reflexivity. }
  assert (Cae' : Calm (l_w le)) by (rewrite We; exact Cae).
  assert (Caf : Calm (by_px (l_w le) pf)) by (apply calm_px; auto).
  destruct (go_one _ _ _ _ le _ Re Ce Cae' Caf Sf) as (l3 & R3 & X3 & W3 & C3 & Sa3 & T3 & A3 & _ & Nt3).
  { intros j Q. unfold Leaving, tx_of, side_o, wrote, con_o. destruct (Nat.eq_dec j 1) as [->|N].
    - rewrite by_cl, Hce. cbn [pf X.p_tx X.p_n q_tx q_n]. split; [right; reflexivity|]. split; [reflexivity|]. intros c Q'. cbn in Q'. injection Q' as <-. cbn [by_px o_px after m_cs pf X.p_cs]. rewrite We. reflexivity.
    - rewrite by_off by exact N. split; [left; reflexivity|]. split; [reflexivity|]. intros c Q'. rewrite (Hte j N) in Q'. discriminate Q'. }
  assert (Od3 : o_or (l_w l3) = o_or (l_w l2) /\ o_ev (l_w l3) = o_ev (l_w l2)) by (rewrite W3; split; [exact Oe|exact Ee]). destruct Od3 as (Od3 & Ev3).
  assert (Cs3 : m_cs (o_px (l_w l3)) = [ux]) by (rewrite W3; reflexivity).
  assert (Cl3 : m_cl (o_px (l_w l3)) 1 = Cl ns None []) by (rewrite W3; apply by_cl).
  assert (Tf3 : told l3 (Up 0) Front = None).
  { assert (Fw : forall l l' w', (forall i s, told l' i s = told l i s \/ told l' i s = Some Cut /\ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true) -> told l' (Up 0) Front = told l (Up 0) Front) by (intros l l' w' Q; destruct (Q (Up 0) Front) as [Q'|(_ & c & _ & Q' & _)]; [exact Q'|discriminate Q']).
    rewrite (Fw _ _ _ T3), (Fw _ _ _ Te), (Fw _ _ _ Td). change (told l2 (Up 0) Front = None). rewrite (proj1 (K2 (Up 0) Front ltac:(discriminate))). apply N1. }
  assert (Ar3 : arrived l3 (Up 0) Front = S (len up1)).
  { rewrite (A3 eq_refl 0), (Ae eq_refl 0), (Ad eq_refl 0). change (arrived l2 (Up 0) Front = S (len up1)). rewrite (proj2 (K2 (Up 0) Front ltac:(discriminate))). exact A1. }
  (* the origin *)
  destruct (origin_again (l_w l3) ux k G) as (w4 & k' & F4 & S4 & P4 & E4 & Ca4 & Lv4 & _ & Wi4 & Rs4 & _); [unfold con_o; rewrite Cs3; reflexivity|reflexivity|rewrite Od3, W2, Or1; reflexivity|exact (hd_lost _ _ _ _ _ _ Hd)|rewrite W3; exact Caf|].
  destruct (go_asides _ _ _ _ l3 w4 S4 R3 C3 Ca4) as (l4 & R4 & X4 & W4 & C4 & _ & T4 & _).
  exists l1, l2, l3, l4. split; [exact R1|]. split; [exact X2|]. split; [exact (star_app _ _ _ _ (star_one _ _ _ Sc) (star_app _ _ _ _ Xd (star_app _ _ _ _ Xe X3)))|]. split; [exact X4|].
  split; [|split; [split; [exact W2|split; [exact T2_|rewrite Sa2; exact Saf]]|split]].
  - split; [unfold half; cbn [quit away]; rewrite Ev1; reflexivity|]. split; [apply N1|]. split; [rewrite W1; exact Wrb|exact A1].
  - split; [rewrite Sa3, Sae, Sad; apply put_at|]. split; [unfold half; cbn [quit away]; rewrite Ev3, W2, Ev1; reflexivity|]. split; [cbn [away]; unfold side_o; rewrite Cl3; reflexivity|]. split; [cbn [away]; unfold con_o; rewrite Cs3; reflexivity|]. split; [unfold side_o; rewrite Cl3; reflexivity|]. split.
    + destruct (Nt3 1 0) as (x & q & Tx & I); [split; unfold tx_of; [rewrite Hce; reflexivity|rewrite by_cl; reflexivity]|]. exists q. unfold tx_of in Tx. rewrite Hce in Tx. injection Tx as <-.
      replace (pred (asked_on (m_cs (o_px (l_w le))) 0)) with 1 in I by (rewrite We; reflexivity). unfold as_one in I. rewrite by_cl, Hce in I. exact I.
    + split; [rewrite Od3, W2; reflexivity|]. split; [rewrite Od3, W2, Or1; reflexivity|]. auto.
  - split; [rewrite W4, Lv4; reflexivity|]. split; [rewrite W4; exact Rs4|]. split; [cbn [wrote]; rewrite W4, Wi4; reflexivity|]. split; [cbn [took]; unfold con_o; rewrite W4, P4, Cs3; vm_compute; reflexivity|].
    split; [destruct (T4 (Up 0) Front) as [->|(_ & c & _ & Q & _)]; [exact Tf3|discriminate Q]|]. split; [unfold side_o; rewrite W4, P4, Cl3; reflexivity|]. split; [cbn [took]; rewrite W4, E4, Ev3, W2, Ev1; reflexivity|rewrite W4; exact P4].
Qed.

(** ** A timer against octets that are there (D2-35) *)
Definition r504 : resp := Resp 504 [x47] [] [] true [] [].
(** The origin has answered the HEAD, and its response has come to nginx, which
    has not read it.  The read timer is set.  Both can be next: nginx reads, or
    the timer fires and nginx answers 504 by itself.  The second changes
    nothing at the origin, and the octets are there still. *)
Theorem timer_race : exists l x lt lr, Reach l /\ tx_of (l_w l) 1 = Some x /\ armed_tx (l_sent l 1) x TmRead /\
  (s_resp (o_or (l_w l) 0) = [e1; OutEv 1 true wdown Whole] /\ took (l_w l) (Up 0) Front = len wdown /\ arrived l (Up 0) Back = len (wdown ++ wdown) /\ told l (Up 0) Back = None) /\
  (Lstep l lt /\ l_log lt = l_log l ++ [NtEnd 0 1 1 0 FOwn (Some (Timed TmRead))] /\ len (s_resp (side_o (l_w lt) 1)) = 1 /\ away (l_w lt) (Up 0) Front = true /\ o_or (l_w lt) = o_or (l_w l) /\ arrived lt (Up 0) Back = len (wdown ++ wdown) /\ told lt (Up 0) Front = None) /\
  (star Lstep l lr /\ took (l_w lr) (Up 0) Front = len (wdown ++ wdown) /\ tx_of (l_w lr) 1 = Some x).
Proof.
  destruct head_side as (n & S1). destruct (held_start _ _ _ _ S1 ltac:(repeat constructor) eq_refl) as (l0 & k & G & R0 & Hd & C0 & Sa0 & T0 & Se0). pose proof (held_holds _ _ _ _ _ _ Hd) as Ho. destruct (kback_ctl _ (s1_ctl _ _ _ _ S1)) as (Kg & Kl).
  destruct (writes _ _ Ho (hd_calm _ _ _ _ _ _ Hd) Kg Kl) as (Sb & Cab & Hb).
  destruct (go_one _ _ _ _ l0 _ R0 C0 (hd_calm _ _ _ _ _ _ Hd) Cab Sb) as (lb & Rb & _ & Wb & Cb & Sab & Tb & _).
  { intros j Q. rewrite Sa0 in Q. discriminate Q. }
  rewrite <- Wb in Hb, Cab. destruct Hb as [Hc Hs Ht Hv Hw Hl].
  destruct (origin_again (l_w lb) uw k G) as (w4 & k' & F4 & S4 & P4 & E4 & Ca4 & Lv4 & _ & Wi4 & Rs4 & _); [unfold con_o; rewrite Hs; reflexivity|reflexivity|rewrite Wb; exact (hd_or _ _ _ _ _ _ Hd 0)|exact (hd_lost _ _ _ _ _ _ Hd)|exact Cab|].
  destruct (go_asides _ _ _ _ lb w4 S4 Rb Cb Ca4) as (lc & Rc & _ & Wc & Cc & Sac & Tc & _).
  assert (Opn : forall w c, m_cs (o_px w) = [uw] -> quit w (Up c) Front = false) by (intros w [|c] E; cbn [quit]; unfold con_o; rewrite E; [reflexivity|destruct c; reflexivity]).
  assert (Nc : forall i s, told lc i s = None).
  { intros i s. destruct (Tc i s) as [->|(_ & c & _ & _ & Q)]; [|rewrite (Opn w4 c) in Q by (rewrite P4; exact Hs); discriminate Q]. destruct (Tb i s) as [->|(_ & c & _ & _ & Q)]; [apply T0|]. rewrite (Opn _ c) in Q by (rewrite <- Wb; exact Hs). discriminate Q. }
  destruct (carry rfc cdp cdr hostb lc (Up 0) Back Cc) as (l & Xl & Wl & Cl_ & Al & Tl & _ & Sal & Sel & _). pose proof (reach_star _ _ _ _ _ _ Rc Xl) as Rl. rewrite Wc in Wl.
  assert (Nl : forall i s, told l i s = None) by (intros i s; rewrite Tl; apply Nc).
  assert (Arl : arrived l (Up 0) Back = len (wdown ++ wdown)) by (rewrite (Al (Nc _ _)), Wc; cbn [wrote]; now rewrite Wi4).
  assert (Hcl : m_cl (o_px (l_w l)) 1 = Cl n (Some (X.Tx 0 up1 (len up1) (X.THead 0 true))) []) by (rewrite Wl, P4; exact Hc). assert (Hsl : m_cs (o_px (l_w l)) = [uw]) by (rewrite Wl, P4; exact Hs).
  assert (Htl : forall j, j <> 1 -> q_tx (m_cl (o_px (l_w l)) j) = None) by (rewrite Wl, P4; exact Ht). assert (Hvl : sent (o_ev (l_w l) 1) = sent (o_ev (l_w lb) 1)) by (rewrite Wl, E4; reflexivity).
  assert (Cal : Calm (l_w l)) by (rewrite Wl; exact Ca4). assert (Wol : octz (s_wire (o_or (l_w l) 0)) = octz wdown ++ octz wdown) by (rewrite Wl, Wi4; apply octz_app).
  assert (Sal1 : forall j, l_saw l j = false) by (intros j; rewrite Sal, Sac, Sab; apply Sa0).
  exists l, (X.Tx 0 up1 (len up1) (X.THead 0 true)).
  (* the timer *)
  assert (Hr : resp_text mhead r504 <> []) by (vm_compute; discriminate). destruct (s1_ans _ _ _ _ S1 _ Hr) as (n' & An & Cn & Kn). assert (Kn' : k_gone (s_ctl n') = false /\ k_ling (s_ctl n') = false) by exact (kback_ctl _ Kn).
  assert (Ow : X.own n n').
  { exists (resp_text mhead r504), [], mhead, r504. split; [exact An|]. split; [split; [cbn; lia|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity]|]. split; [cbn; lia|]. split; [apply app_nil_r|]. destruct (s1_ready _ _ _ _ S1) as (o & Cu & _ & _ & _ & Kp_ & _). destruct (s1_meth _ _ _ _ S1) as (o' & Cu' & Me). assert (o' = o) as -> by congruence. exists o. split; [exact Cu|]. split; [exact Me|]. symmetry. exact Kp_. }
  set (ux := X.closed uw). set (pt := X.P n' [ux] None [(length (s_resp n), None)]).
  assert (St : Step (l_w l) (by_px (l_w l) pt)).
  { refine (px_one (l_w l) n _ _ _ pt Hcl Hsl Htl (X.PFail cdp zsb n n' [uw] [] 0 up1 (len up1) 0 true uw eq_refl Ow) Hw _ _); [rewrite Hvl, Wb; cbn [by_px o_ev]; rewrite (hd_ev _ _ _ _ _ _ Hd); exact Cn|]. intros [|c] v V; [injection V as <-; rewrite Wol; eexists; reflexivity|destruct c; discriminate V]. }
  assert (Cat : Calm (by_px (l_w l) pt)).
  { apply calm_px; [exact Cal|apply Kn'|apply Kn'|]. intros [|c] v V; [injection V as <-|destruct c; discriminate V]. intros (_ & Q). revert Q. apply head_not_rest. vm_compute. split; [discriminate|]. split; [reflexivity|]. intros r [<-|[]]; discriminate. }
  assert (Rest : exists o, s_resp n' = s_resp n ++ [o]) by (destruct An; eexists; reflexivity). destruct Rest as (oe & Re).
  assert (Entr : Ends (l_w l) (by_px (l_w l) pt) 1 0) by (split; unfold tx_of; [rewrite Hcl; reflexivity|rewrite by_cl; reflexivity]).
  pose proof (cl_fit _ Cl_) as Fl.
  set (lt := LW (by_px (l_w l) pt) (l_dir l) (l_cut l) (sent_next l (by_px (l_w l) pt)) (l_saw l) (l_log l ++ [NtEnd 0 1 1 0 FOwn (Some (Timed TmRead))])).
  assert (Slt : Lstep l lt).
  { apply LsDo; [exact St| |].
    - apply (lawful_calm _ _ _ _ _ _ Fl Cal Cat St).
      + intros i s. pose proof (fi_read _ Fl i s) as Q. destruct i as [j|c], s; try exact Q.
        * cbn [took] in *. unfold side_o in *. destruct (Nat.eq_dec j 1) as [->|N]; [|rewrite by_off by exact N; exact Q]. rewrite by_cl. rewrite Hcl in Q. cbn [q_n pt X.p_n] in *. assert (Er : read_to n' = read_to n) by (destruct An; reflexivity). rewrite Er. exact Q.
        * cbn [took] in *. unfold con_o in *. cbn [by_px o_px after m_cs pt X.p_cs]. rewrite Hsl in Q. destruct c as [|c]; [exact Q|destruct c; exact Q].
      + intros i s T. destruct (T (Nl i s)).
      + intros j Q. rewrite Sal1 in Q. discriminate Q.
    - replace [NtEnd 0 1 1 0 FOwn (Some (Timed TmRead))] with [NtEnd 0 (pred (asked_on (m_cs (o_px (l_w l))) 0)) 1 (X.t_no (X.Tx 0 up1 (len up1) (X.THead 0 true))) FOwn (Some (Timed TmRead))] by (rewrite Hsl; reflexivity).
      apply NsEnd; [unfold tx_of; rewrite Hcl; reflexivity|exact Entr| |].
      + unfold fate_of, as_one. rewrite by_cl, Hcl. cbn [X.p_tx X.t_ph pt q_tx X.p_n q_n]. now rewrite (s1_open _ _ _ _ S1).
      + apply (WhOwn _ _ _ _ true); [reflexivity|exact eq_refl|apply Sal1|]. intros m _. unfold decide. cbn [kind]. apply TryRule.timed_out. }
  (* or it reads *)
  set (pr := X.P n [X.Uc (octz wdown ++ octz wdown) n1 (up1 ++ up1) true [a1; T2.a_again] [rd1]] (Some (X.Tx 0 up1 (len up1) (X.THead 0 true))) []).
  assert (Sr : Step (l_w l) (by_px (l_w l) pr)).
  { refine (px_one (l_w l) n _ _ _ pr Hcl Hsl Htl (X.PRecv cdp zsb n [uw] [] (Some (X.Tx 0 up1 (len up1) (X.THead 0 true))) 0 uw (octz wdown) eq_refl eq_refl eq_refl ltac:(discriminate)) Hw _ _); [rewrite Hvl; exact Hv|]. intros [|c] v V; [injection V as <-; rewrite Wol; exists []; rewrite app_nil_r; reflexivity|destruct c; discriminate V]. }
  destruct (go_one _ _ _ _ l _ Rl Cl_ Cal (calm_px _ pr Cal Kg Kl ltac:(apply open_not_over, one_open; reflexivity)) Sr) as (lr & _ & Xr & Wr & _); [intros j Q; rewrite Sal1 in Q; discriminate Q|].
  exists lt, lr. split; [exact Rl|]. split; [unfold tx_of; rewrite Hcl; reflexivity|]. split; [reflexivity|].
  split; [split; [rewrite Wl; exact Rs4|]; split; [cbn [took]; unfold con_o; rewrite Hsl; vm_compute; reflexivity|]; split; [exact Arl|apply Nl]|]. split.
  - split; [exact Slt|]. split; [reflexivity|]. split; [unfold side_o; cbn [lt l_w]; rewrite by_cl; cbn [q_n pt X.p_n]; rewrite Re, (s1_none _ _ _ _ S1); reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Arl|exact (Nl _ _)].
  - split; [exact Xr|]. rewrite Wr. split; [vm_compute; reflexivity|]. unfold tx_of. rewrite by_cl. reflexivity.
Qed.
End WIT.
