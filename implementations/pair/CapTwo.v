(** * DELTA-O93 (file CapTwo): the last request, and the last attempt

    Each execution begins as [TcpTwo.kept_one] does: client 0 sends a HEAD on a
    new connection.  No time passes.

    - [last_attempt]: the limit for the connections to the origin is one
      request (keepalive_requests 1 in the upstream).  Client 0 has its whole
      response, and the connection that it came from is closed.  With the
      defaults, and in the same state of the programs before, the connection can
      go to the cache;
    - [never_kept]: with that limit no execution has the connection in the
      cache;
    - [last_request]: the limit toward clients is one request
      (keepalive_requests 1 in the server).  nginx still serves the request, and
      its response says that the connection is closed.

    So a limit takes the keeping away and not the request.  The limits here are
    one, and not 1000, so that the executions are short; the rules are the same
    for each number ([CapTime]).  The octets are chosen, the steps are those of
    the model; no program was run.  No axiom. *)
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
From IVPair Require Import TryBook TcpLine TcpWorld TcpFail TcpFacts TcpLift TcpTwo LifeWorld LifeTime LifeEnd LifeOld CapWorld CapTime CapOld.
From IVPair Require ClientRun RefuseTwo ChunkTwo OuterTwo TryRule TryConn TryTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module Y := DMNgxProxy.NgxProxyChunk.
Module NB := DMNginx.NgxChunk.
Module YW := DMNgxProxy.NgxProxyWide.
Local Abbreviation Kp := (fun x => x = ck1 \/ x = ck2).
Local Abbreviation Lp := (fun _ : SE.copied => False).
Local Ltac lines := let c := fresh in let u := fresh in let Q := fresh in intros c u Q; destruct c as [|[|c]]; try discriminate Q; try (destruct c; discriminate Q); injection Q as <-.


(** ** One step of nginx for client 0, at the end *)
Section WIT.
Context {Tm : times}.
Variables (ro : rrole) (lv : level) (ph : nat).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Local Abbreviation hist := (phist_o rfc cdp cdr hostb).
Local Abbreviation Step := (pstep_o rfc cdp cdr hostb).
Local Abbreviation Tstep := (tstep rfc cdp cdr hostb).
Local Abbreviation Thist := (thist rfc cdp cdr hostb).
Definition by_0 (w : oworld) (p' : X.pst) : oworld := OWorld (o_ev w) (after (o_px w) 0 p') (o_or w).
Definition Few_w (ca : caps) (w : oworld) : Prop := (forall i, kepts (back w i) < cp_req ca /\ forall o, s_cur (back w i) = Some o -> o_sent o = true -> o_keep o = true -> S (kepts (back w i)) < cp_req ca) /\
  (forall d, Free w d -> asks w d < cu_req ca) /\ len (m_cs (o_px w)) <= cu_room ca.
Lemma few_of ca t : Few_w ca (t_w t) -> Few ca t.
Proof. intros (A & B & C). split; [exact A|exact B|]. intros W. pose proof (parks_le t W). lia. Qed.
Record Move (w : oworld) (n : st) (tx : option X.tx) (sr : list (nat * option (nat * nat))) (cs : list X.uconn) (p' : X.pst) (N : list note) : Prop := mkMove {
  mv_hist : exists h M, hist h M /\ h M = w; mv_calm : Calm w; mv_gone : forall i, k_gone (s_ctl (back (by_0 w p') i)) = false; mv_cl : m_cl (o_px w) 0 = Cl n tx sr; mv_cs : m_cs (o_px w) = cs; mv_tx : forall j, j <> 0 -> q_tx (m_cl (o_px w) j) = None;
  mv_step : X.pstep cdp zsb (X.P n cs tx sr) p'; mv_whole : ChunkRun.ReadWhole n; mv_cov : covers_down (X.p_n p') (sent (o_ev w 0)); mv_line : forall c u, nth_error (X.p_cs p') c = Some u -> exists z, octz (s_wire (o_or w c)) = X.u_got u ++ z;
  mv_read : forall i s, took (by_0 w p') i s <= took w i s; mv_wrote : forall c, wrote (by_0 w p') (Up c) Front = wrote w (Up c) Front; mv_cur : s_cur n <> None;
  mv_notes : forall l, l_w l = w -> notes l (by_0 w p') N; mv_untimed : Forall (fun x => timed x = false) N }.
Lemma px0 w n tx sr cs p' : m_cl (o_px w) 0 = Cl n tx sr -> m_cs (o_px w) = cs -> (forall j, j <> 0 -> q_tx (m_cl (o_px w) j) = None) -> X.pstep cdp zsb (X.P n cs tx sr) p' -> ChunkRun.ReadWhole n -> covers_down (X.p_n p') (sent (o_ev w 0)) ->
  (forall c u, nth_error (X.p_cs p') c = Some u -> exists z, octz (s_wire (o_or w c)) = X.u_got u ++ z) -> Step w (by_0 w p').
Proof.
  intros Hc Hs Ht S Wh Cv Li. apply (OwPool rfc cdp cdr hostb w 0 p').
  - unfold as_one. rewrite Hc, Hs. exact (ChunkRun.whole_old Kp Lp _ p' S Wh).
  - intros j c Nj T. rewrite (Ht j Nj) in T. discriminate T.
  - exact Cv.
  - exact Li.
Qed.
Lemma move_step w n tx sr cs p' N : Move w n tx sr cs p' N -> Step w (by_0 w p').
Proof. intros [_ _ _ Hc Hs Ht S Wh Cv Li _ _ _ _ _]. exact (px0 _ _ _ _ _ _ Hc Hs Ht S Wh Cv Li). Qed.
Theorem moves ca w n tx sr cs p' N : Move w n tx sr cs p' N -> 0 < cp_req ca -> 0 < cu_req ca -> 5 <= c_drain ca -> Ends_few ca w -> Few_w ca (by_0 w p') -> exists c, CReach ca ph rfc cdp cdr hostb c /\ t_w (r_t c) = by_0 w p'.
Proof.
  intros V One Two L5 Ef Fw. pose proof (move_step _ _ _ _ _ _ _ V) as Ps. destruct V as [(h & M & H & Ew) Ca Ca' Hc Hs Ht S Wh Cv Li Rd Wr Cu No Un]. subst w.
  destruct (lift_end _ _ _ _ _ _ H Ca) as (g0 & N0 & G0 & E0 & C0 & Sa0 & _). destruct (timeless _ _ _ _ _ _ G0) as (g & N1 & f & G & Fm & _ & A). destruct (A N0 (le_n N0)) as (El & S1 & Z). rewrite Fm in *. set (t := g N1) in *. set (l := t_l t) in *.
  assert (Wl : l_w l = h M) by (rewrite El; exact E0). assert (Sa : forall k, l_saw l k = false) by (intros k; rewrite El; apply Sa0).
  assert (Cl_ : Clean l) by (rewrite El; destruct C0 as [[F1 F2 F3 F4 F5 F6 F7] C2_ C3]; split; [split; auto|exact C2_|exact C3]).
  assert (Ut : Under cdp cdr hostb l) by exact (life_base _ _ _ _ _ _ N1 G (le_n N1)).
  assert (Ac : t_acc t (Dn 0) = Some (Px 0)).
  { destruct (sy_acc _ S1 (Dn 0)) as [Q|Q]; [|exact Q]. exfalso. pose proof (unaccepted _ _ _ _ _ _ N1 (Dn 0) G (le_n N1) Q) as B. fold t in B. unfold t_w in B. fold l in B. rewrite Wl in B. cbn [back] in B. unfold side_o in B. rewrite Hc in B. cbn [q_n] in B. rewrite B in Cu. apply Cu. reflexivity. }
  assert (Pr : t_ph t (Px 0) = Run) by (destruct (sy_ph _ S1 (Dn 0)) as [Q|Q]; [|exact Q]; exfalso; exact (td_off _ (sy_tidy _ S1) _ Q (Slot (Dn 0) Back false) Ac)).
  set (w' := by_0 (h M) p') in *. set (l' := LW w' (l_dir l) (l_cut l) (sent_next l w') (l_saw l) (l_log l ++ N)).
  assert (St : lstep rfc cdp cdr hostb l l').
  { apply LsDo; [rewrite Wl; exact Ps| |exact (No l Wl)]. assert (Tc : forall i s, told l i s <> None -> told l i s = Some Fin \/ exists c, i = Up c /\ s = Back).
    { intros i s T. destruct (cl_told _ Cl_ _ _ T) as [Q|(c & -> & -> & _ & _)]; eauto. }
    split.
    - intros i s. refine (Nat.le_trans _ _ _ (Rd i s) _). pose proof (fi_read _ (cl_fit _ Cl_) i s) as Q. rewrite Wl in Q. exact Q.
    - intros i s. rewrite Wl. destruct (still_quit rfc cdp cdr hostb _ _ i s Ca Ps) as [Q|Q]; [left; exact Q|]. destruct (told_case l i (other s)) as [T0|T0]; [right; auto|]. destruct (Tc _ _ T0) as [Tf|(c & -> & Es)]; [right; auto|]. destruct s; [left; apply Wr|discriminate Es].
    - intros k. left. rewrite Wl. reflexivity.
    - intros i _ Q _. unfold w' in Q. rewrite Ca' in Q. discriminate Q.
    - intros k Q. rewrite Sa in Q. discriminate Q. }
  destruct (do_work rfc cdp cdr hostb t (Px 0) None l' St) as (t' & Ts & E1 & E2 & _).
  - unfold t_w. fold l. rewrite Wl. cbn [l' l_w]. pose proof (pool_on t (Px 0) 0 p' (td_home _ (sy_tidy _ S1)) Ac (sy_own _ S1)) as Q. unfold t_w in Q. fold l in Q. rewrite Wl in Q. exact Q.
  - intros k. destruct (Nat.eq_dec k 0) as [->|Nk]; [right; exact Ac|left]. split; [|reflexivity]. cbn [l' l_sent]. pose proof (un_sent _ _ _ _ Ut k) as F. unfold sent_next, tx_of in *. rewrite Wl, (Ht k Nk) in *. cbn in *. fold l. destruct (l_sent l k); [contradiction F; reflexivity|reflexivity].
  - unfold Obeys. rewrite Pr. exact Logic.I.
  - exists N. split; [reflexivity|exact Un].
  - assert (Hh : Thist (fun m => if m <=? N1 then g m else t') (Datatypes.S N1)).
    { assert (Zb : (Datatypes.S N1 <=? N1) = false) by (apply Nat.leb_gt; lia). destruct G as [I G]. split; [exact I|]. intros m L. rewrite (proj2 (Nat.leb_le m N1)) by lia. destruct (Nat.eq_dec m N1) as [->|Ne]; [rewrite Zb; exact Ts|]. rewrite (proj2 (Nat.leb_le (Datatypes.S m) N1)) by lia. apply G. lia. }
    assert (Zb : (Datatypes.S N1 <=? N1) = false) by (apply Nat.leb_gt; lia). assert (Wt : t_w t' = w') by (unfold t_w; rewrite E1; reflexivity).
    destruct (few_enters ca ph rfc cdp cdr hostb One Two _ _ Hh) as (c & Cc & Q); [cbv beta; rewrite Zb, E2; exact (proj1 Z)| |exact L5|].
    + intros m L. destruct (Nat.leb_spec m N1) as [Le|Gt]; [|apply few_of; rewrite Wt; exact Fw]. apply (few_last ca rfc cdp cdr hostb One Two g N1 G); [|exact Le]. fold t. unfold t_w. fold l. rewrite Wl. exact Ef.
    + destruct (Q _ (le_n _)) as (_ & E & Eg). exists (c (Datatypes.S N1)). split; [exists c, (Datatypes.S N1); auto|]. rewrite Eg. cbv beta. rewrite Zb. exact Wt.
Qed.

(** ** How often a connection was kept *)
Definition Lived (n : st) : Prop := match s_cur n with Some o => (o_hand o = false -> o_left o = true) /\ (if o_hand o && negb (o_left o) then S (kepts n) else kepts n) <= len (s_lives n) | None => kepts n <= len (s_lives n) end.
Ltac lived := unfold Lived, kepts in *; cbn [s_cur s_octs s_lives o_hand o_left andb negb] in *; rewrite ?kepts_app, ?kepts_came, ?kepts_took, ?length_app; cbn [filter is_kept List.length] in *; rewrite ?Nat.add_0_r; repeat match goal with H : ?a = ?a -> _ |- _ => specialize (H eq_refl) | H : _ /\ _ |- _ => destruct H | |- _ /\ _ => split | b : bool |- _ => destruct b end; cbn [andb negb] in *; try discriminate; try lia; auto.
Lemma lived_client cd n n' : NB.client cd n n' -> Lived n -> Lived n'.
Proof.
  intros [S|S|[(o & o' & E & E' & (_ & Hh & Hl & _)) _ _ _ _ Li Oc]|S|a b (o & E & _) Sh _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->] L.
  - destruct S; subst; try destruct cur; lived.
  - destruct S; subst; lived.
  - unfold Lived, kepts in *. rewrite E in L. rewrite E', Hh, Hl, Oc, Li. exact L.
  - destruct S; subst; lived.
  - lived.
  - lived.
Qed.
Lemma lived_all h M n i : hist h M -> n <= M -> Lived (back (h n) i).
Proof.
  intros H. induction n as [|n IH]; intros L.
  - destruct (Hist.hi_start _ _ _ _ H) as [_ E2 E3]. destruct i as [k|d]; cbn [back]; unfold side_o; rewrite ?E2, ?E3; cbn; lia.
  - specialize (IH ltac:(lia)). destruct (Hist.hi_step _ _ _ _ H n L) as [k e ev _ _ _ _|k p' B _ _ _|c u o' _ B _]; destruct i as [j|d]; cbn [back] in *; unfold side_o in *; cbn [o_px o_or] in *; auto.
    + destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; exact IH]. rewrite after_at. cbn [q_n]. destruct (side_client cdp hostb _ k p' B) as [->|C]; [exact IH|exact (lived_client _ _ _ C IH)].
    + destruct (Nat.eq_dec d c) as [->|N]; [rewrite put_at; exact (lived_client _ _ _ (NB.body_client _ _ _ B) IH)|rewrite put_off by exact N; exact IH].
Qed.
Lemma lived_kept n : Lived n -> kepts n <= len (s_lives n). Proof. unfold Lived. destruct (s_cur n) as [o|]; [|auto]. destruct (o_hand o && negb (o_left o)); lia. Qed.

(** ** The response has come, and the connection is not given back yet *)
Record Done_one (w : oworld) (n : st) (k : life) (G : list oct_ev) : Prop := mkDone {
  do_cl : m_cl (o_px w) 0 = Cl n (Some (X.Tx 0 up1 (len up1) (X.TDone 0 false))) [(0, Some (0, 0))]; do_cs : m_cs (o_px w) = [first_]; do_or : forall c, o_or w c = match c with 0 => kept_or k G | _ => s0 end;
  do_ev : o_ev w 0 = TryTwo.xhead; do_rest : forall j, j <> 0 -> Fresh w j; do_whole : ChunkRun.ReadWhole n; do_cov : covers_down n (sent TryTwo.xhead); do_resp : s_resp n = [e1]; do_lives : len (s_lives n) = 1; do_ctl : s_ctl n = kback; do_cur : s_cur n <> None }.
Lemma done_one : exists h M n k G, hist h M /\ Done_one (h M) n k G.
Proof.
  pose proof (lets_rfc cc) as Le. set (wi := OWorld (fun _ => []) m0 (fun _ => s0)).
  assert (H0 : hist (fun _ => wi) 0) by (split; [split; reflexivity|intros n L; lia]).
  destruct c_first as (m1 & s1 & C1). destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ (start_in [] cr1 fresh0) cr1 None cr1 [] [] [] [] C1) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr1) P1) as P1'. clear P1. cbn [app] in P1'. pose proof (zs2_lost _ _ _ _ P1' eq_refl : lost F1 = 0%Z) as L1.
  destruct (OuterTwo.add_side rfc cdp cdr hostb Le _ 0 TryTwo.xhead 0 _ H0 ltac:(split; reflexivity) ltac:(repeat constructor) (sides_c _ _ _ (zs2_sides _ _ _ _ P1')) ltac:(apply cover_flat; [vm_compute; reflexivity|exact L1])) as (h1 & M1 & (H1 & _) & Ev1 & Cl1 & A1).
  set (w := h1 M1) in *.
  assert (Ecs : m_cs (o_px w) = []) by exact (ap_cs _ _ _ A1).
  assert (Eor : forall c, o_or w c = s0) by (intros c; exact (ap_or _ _ _ A1 c)).
  assert (Ewh : forall c, m_who (o_px w) c = []) by (intros c; exact (ap_who _ _ _ A1 c)).
  assert (Ofr : forall j, j <> 0 -> Fresh w j) by (intros j N; split; [exact (ap_ev _ _ _ A1 j N)|exact (ap_cl _ _ _ A1 j N)]).
  assert (T0 : forall j, j <> 0 -> q_tx (m_cl (o_px w) j) = None) by (intros j N; rewrite (proj2 (Ofr j N)); reflexivity).
  destruct u_first as (v1 & w1 & U1). pose proof (TryTwo.whole_of_read _ _ _ _ _ _ _ _ _ _ _ C1) as Wc.
  destruct head_response as (_ & Hw & _ & _ & _ & _ & Hr & Hn & Hd & _).
  set (b1 := start_in [] cr1 fresh0) in *. set (o1 := Obj s1 true false false [] false true b1 (Some m1) cr1) in *. set (l1 := Life b1 m1 s1 cr1 cr1) in *. set (na := N (Some o1) None [] false cr1 [] false kback [l1] [] F1) in *.
  assert (Wn : ChunkRun.ReadWhole na) by (exists o1; split; [reflexivity|exact Wc]).
  assert (T1 : X.up_text zsb o1 up1).
  { exists lhead. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o1 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1), (r1_at _ _ _ _ _ _ _ _ _ _ _ C1). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C1) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  set (d1 := start_in [] ur1 fresh0) in *. destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d1 ur1 None ur1 [] [] [] [] U1) as (G1 & O1). pose proof (zs2_app _ _ _ _ _ (begin_first uk1 uk2 ur1) O1) as O1'. clear O1. cbn [app] in O1'. set (k1 := Life d1 v1 w1 ur1 ur1) in *.
  assert (M1' : lost G1 = 0%Z) by exact (zs2_lost _ _ _ _ O1' eq_refl).
  match type of O1' with zs2 _ _ _ ?n => set (oa1 := n) in * end.
  assert (cna : covers_down na (sent TryTwo.xhead)) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (coa : covers_down oa1 up1) by (apply cover_flat; [vm_compute; reflexivity|exact M1']).
  assert (G0 : TryTwo.Stage w 0 w TryTwo.xhead (Cl na None []) [] (fun _ => s0) (fun _ => [])) by (split; auto).
  destruct (TryTwo.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ (X.P na [] (Some (X.Tx 0 up1 0 X.TWait)) []) G0) as (w2_ & S2 & G2_); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T1]|exact Wn|exact cna|lines|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G2_.
  destruct (TryTwo.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ _ G2_ (X.PConnect cdp zsb na [] [] 0 up1)) as (w6 & S6 & G6); [exact Wn|exact cna|lines; exists []; reflexivity|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G6.
  destruct (TryTwo.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ _ G6 (X.PWrite cdp zsb na [X.asks X.uc0 0 up1] [] 0 up1 0 (X.THead 0 false) 0 _ up1 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))) as (w8 & S8 & G8); [exact Wn|exact cna|lines; exists []; reflexivity|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G8.
  set (uw := X.Uc [] 0 up1 true [a1] []).
  destruct (TryTwo.go_ors rfc w 0 _ _ _ _ _ _ 0 uw s0 oa1 G8 eq_refl eq_refl O1' coa) as (w9 & S9 & G9).
  set (oa2 := N (Some (Obj w1 true false true [] false true d1 (Some v1) ur1)) None wdown false ur1 [] false kback [k1] [e1] G1).
  destruct (TryTwo.go_or rfc w 0 _ _ _ _ _ _ 0 uw oa2 G9 eq_refl) as (w10 & S10 & G10); [| apply cover_flat; [vm_compute; reflexivity|exact M1']|].
  { destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U1) as (ou & En). refine (NB.BOld _ _ _ (WBase _ _ _ _ (OAnswer cdr _ _ wdown [] mhead wresp _ wresp_ok Hw _ _)) _); [exact (NAnswer wdown [] false w1 false true d1 (Some v1) ur1 None [] ur1 [] false kback [k1] [] G1 ltac:(discriminate))| |vm_compute; reflexivity|].
    - eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U1)|]. split; [reflexivity|]. intros _. do 3 eexists. exact En.
    - intros x e y Ex _ Ph _ _. cbn in Ex. injection Ex as <-. cbn [o_c] in Ph. rewrite En in Ph. injection Ph as <-. exact Logic.I. }
  set (oc := kept_or k1 (G1 ++ [Kept 0])).
  destruct (TryTwo.go_ors rfc w 0 _ _ _ _ _ _ 0 uw oa2 oc G10 eq_refl eq_refl (finish uk1 uk2 w1 v1 uk1 d1 ur1 None ur1 [] wdown [k1] [e1] G1 _ _ _ _ _ _ _ _ U1 (or_introl eq_refl) ltac:(discriminate))) as (w11 & S11 & G11); [apply cover_flat; [vm_compute; reflexivity|cbn [oc kept_or s_octs]; rewrite lost_app, M1'; reflexivity]|].
  set (os1 := fun c : nat => match c with 0 => oc | _ => s0 end). apply (TryTwo.stage_or _ _ _ _ _ _ _ os1) in G11; [|intros [|c]; reflexivity].
  assert (Gc : exists z, octz (s_wire oc) = octz wdown ++ z) by (exists []; rewrite app_nil_r; reflexivity).
  destruct (TryTwo.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ _ G11 (X.PRecv cdp zsb na [uw] [] (Some (X.Tx 0 up1 (len up1) (X.THead 0 false))) 0 uw (octz wdown) eq_refl eq_refl eq_refl ltac:(discriminate))) as (w12 & S12 & G12); [exact Wn|exact cna|lines; exact Gc|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G12.
  set (nw := N (Some (Obj s1 true false true [] false true b1 (Some m1) cr1)) None wdown false cr1 [] false kback [l1] [e1] F1).
  assert (cnw : covers_down nw (sent TryTwo.xhead)) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (Ww : ChunkRun.ReadWhole nw) by (eexists; split; [reflexivity|exact Wc]).
  destruct (TryTwo.go_old rfc w 0 T0 _ _ _ _ _ _ _ _ (X.P nw [first_] (Some (X.Tx 0 up1 (len up1) (X.TDone 0 false))) [(0, Some (0, 0))]) G12) as (w13 & S13 & G13); [|exact Wn|exact cnw|lines; exact Gc|].
  { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb na nw [X.Uc (octz wdown) 0 up1 true [a1] []] [] 0 up1 (len up1) 0 false _ whead_read (X.Deci (Some 5%Z) false false) mhead o1 lhead X.Plain [(n_length, [x35])] false [] [] [] eq_refl Hr _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1) (r1_line _ _ _ _ _ _ _ _ _ _ _ C1) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; discriminate|vm_compute; discriminate|discriminate| |reflexivity].
    cbv zeta. rewrite (down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o1) = wdown). exact (NAnswer wdown [] false s1 false true b1 (Some m1) cr1 None [] cr1 [] false kback [l1] [] F1 ltac:(discriminate)). }
  cbn [X.p_n X.p_cs X.p_tx X.p_src] in G13.
  pose proof (star_app _ _ _ _ S2 (star_app _ _ _ _ S6 (star_app _ _ _ _ S8 (star_app _ _ _ _ S9 (star_app _ _ _ _ S10 (star_app _ _ _ _ S11 (star_app _ _ _ _ S12 S13))))))) as All. destruct G13 as [D1 D2 D3 D4 D5 D6].
  destruct (hist_on_o _ _ _ _ _ _ _ H1 All) as (h & M & H & _ & _ & Ee). exists h, M, nw, k1, (G1 ++ [Kept 0]). split; [exact H|]. rewrite Ee. split.
  - exact D2.
  - exact D3.
  - exact D4.
  - exact D1.
  - intros j N. destruct (D6 j N) as (X1 & X2). destruct (Ofr j N) as (Y1 & Y2). split; congruence.
  - exact Ww.
  - exact cnw.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - discriminate.
Qed.
Definition dn1 (a : caps) : caps := Caps (cp_req a) (cp_ms a) 1 (cu_ms a) (cu_room a) (c_drain a).
Lemma done_few ca w n k G h M : hist h M -> h M = w -> Done_one w n k G -> 2 < cp_req ca -> 0 < cu_req ca -> 0 < cu_room ca -> Ends_few ca w.
Proof.
  intros H E D L1 L2 L3. split.
  - intros i. left. pose proof (lived_kept _ (lived_all h M M i H (le_n M))) as Q. rewrite E in Q. enough (len (s_lives (back w i)) <= 1) by lia. destruct i as [j|c]; cbn [back].
    + unfold side_o. destruct (Nat.eq_dec j 0) as [->|N]; [rewrite (do_cl _ _ _ _ D); cbn [q_n]; rewrite (do_lives _ _ _ _ D); lia|rewrite (proj2 (do_rest _ _ _ _ D j N)); cbn; lia].
    + rewrite (do_or _ _ _ _ D). destruct c; cbn; lia.
  - intros d. destruct d as [|d]; [right|left].
    + split; [unfold asks; rewrite (do_cs _ _ _ _ D); cbn; lia|]. exists 0. unfold tx_of. rewrite (do_cl _ _ _ _ D). reflexivity.
    + unfold asks. rewrite (do_cs _ _ _ _ D). unfold asked_on. destruct d; cbn; exact L2.
  - rewrite (do_cs _ _ _ _ D). cbn. lia.
Qed.
Lemma done_calm w n k G : Done_one w n k G -> Calm w.
Proof.
  intros D. apply calm_by.
  - intros j. destruct (Nat.eq_dec j 0) as [->|N]; [rewrite (do_ev _ _ _ _ D); reflexivity|rewrite (proj1 (do_rest _ _ _ _ D j N)); reflexivity].
  - intros j. unfold side_o. destruct (Nat.eq_dec j 0) as [->|N]; [rewrite (do_cl _ _ _ _ D); cbn [q_n]; rewrite (do_ctl _ _ _ _ D); split; reflexivity|rewrite (proj2 (do_rest _ _ _ _ D j N)); split; reflexivity].
  - intros c. rewrite (do_or _ _ _ _ D). destruct c; split; reflexivity.
  - intros c u U (O & _). unfold con_o in U. rewrite (do_cs _ _ _ _ D) in U. destruct c as [|c]; [injection U as <-; discriminate O|destruct c; discriminate U].
Qed.
(** Either way: [v] is the connection afterwards. *)
Lemma done_move h M w n k G v : hist h M -> h M = w -> Done_one w n k G -> (v = first_ \/ v = X.closed first_) -> let p' := X.P n [v] None [(0, Some (0, 0))] in Move w n (Some (X.Tx 0 up1 (len up1) (X.TDone 0 false))) [(0, Some (0, 0))] [first_] p' [NtEnd 0 0 0 0 FDone None].
Proof.
  intros H E D Ev p'. pose proof (done_calm _ _ _ _ D) as Ca. assert (Gv : X.u_got v = X.u_got first_ /\ X.u_wire v = X.u_wire first_) by (destruct Ev as [->| ->]; split; reflexivity). destruct Gv as (Gv & Wv).
  split.
  - eauto.
  - exact Ca.
  - intros i. destruct (k_gone _) eqn:Q; [|reflexivity]. exfalso. apply (ca_ctl _ Ca i). left. destruct i as [j|c]; [|exact Q]. cbn [back] in *. unfold side_o in *. cbn [by_0 o_px] in Q. destruct (Nat.eq_dec j 0) as [->|N]; [rewrite after_at in Q; rewrite (do_cl _ _ _ _ D); exact Q|rewrite after_off in Q by exact N; exact Q].
  - exact (do_cl _ _ _ _ D).
  - exact (do_cs _ _ _ _ D).
  - intros j N. rewrite (proj2 (do_rest _ _ _ _ D j N)). reflexivity.
  - destruct Ev as [->| ->]; [exact (X.PKeep cdp zsb n [first_] [(0, Some (0, 0))] 0 up1 0 first_ eq_refl eq_refl)|exact (X.PClose cdp zsb n [first_] [(0, Some (0, 0))] 0 up1 (len up1) 0 first_ false eq_refl)].
  - exact (do_whole _ _ _ _ D).
  - cbn [p' X.p_n]. rewrite (do_ev _ _ _ _ D). exact (do_cov _ _ _ _ D).
  - intros c u U. cbn [p' X.p_cs] in U. destruct c as [|c]; [injection U as <-|destruct c; discriminate U]. rewrite Gv, (do_or _ _ _ _ D). exists []. rewrite app_nil_r. reflexivity.
  - intros i s. destruct i as [j|c], s; cbn [took]; try lia; unfold side_o, con_o; cbn [by_0 o_px o_ev o_or]; try lia.
    + destruct (Nat.eq_dec j 0) as [->|N]; [rewrite after_at, (do_cl _ _ _ _ D); cbn [q_n p' X.p_n]; lia|rewrite after_off by exact N; lia].
    + cbn [after m_cs p' X.p_cs]. rewrite (do_cs _ _ _ _ D). destruct c as [|c]; [cbn [nth_error]; rewrite Gv; lia|destruct c; cbn; lia].
  - intros c. cbn [wrote]. unfold con_o. cbn [by_0 o_px after m_cs p' X.p_cs]. rewrite (do_cs _ _ _ _ D). destruct c as [|c]; [cbn [nth_error]; now rewrite Wv|destruct c; reflexivity].
  - exact (do_cur _ _ _ _ D).
  - intros l Wl. replace [NtEnd 0 0 0 0 FDone None] with [NtEnd 0 (pred (asked_on (m_cs (o_px (l_w l))) 0)) 0 (X.t_no (X.Tx 0 up1 (len up1) (X.TDone 0 false))) FDone None] by (rewrite Wl, (do_cs _ _ _ _ D); reflexivity).
    apply (NsEnd l _ 0 0 (X.Tx 0 up1 (len up1) (X.TDone 0 false))); [unfold tx_of; rewrite Wl, (do_cl _ _ _ _ D); reflexivity|split; unfold tx_of; [rewrite Wl, (do_cl _ _ _ _ D); reflexivity|cbn [by_0 o_px]; rewrite after_at; reflexivity]| |exact (WhDone l 0 0 (X.Tx 0 up1 (len up1) (X.TDone 0 false)) false eq_refl)].
    unfold fate_of, as_one. rewrite Wl, (do_cl _ _ _ _ D). cbn [by_0 o_px]. rewrite after_at. reflexivity.
  - repeat constructor.
Qed.
Lemma done_few' ca w n k G v h M : hist h M -> h M = w -> Done_one w n k G -> 2 < cp_req ca -> 0 < cu_room ca -> (X.u_open v = true -> 1 < cu_req ca) -> 0 < cu_req ca -> X.u_att v = X.u_att first_ -> Few_w ca (by_0 w (X.P n [v] None [(0, Some (0, 0))])).
Proof.
  intros H E D L1 L3 Op L2 At. split; [|split].
  - intros i. assert (Q : kepts (back (by_0 w (X.P n [v] None [(0, Some (0, 0))])) i) <= 1); [|split; [lia|intros; lia]]. pose proof (lived_kept _ (lived_all h M M i H (le_n M))) as Q. rewrite E in Q. destruct i as [j|c]; cbn [back] in *.
    + unfold side_o in *. cbn [by_0 o_px]. destruct (Nat.eq_dec j 0) as [->|N]; [rewrite after_at; rewrite (do_cl _ _ _ _ D) in Q; cbn [q_n X.p_n] in *; rewrite (do_lives _ _ _ _ D) in Q; exact Q|rewrite after_off by exact N; rewrite (proj2 (do_rest _ _ _ _ D j N)); cbn; lia].
    + cbn [by_0 o_or]. rewrite (do_or _ _ _ _ D) in *. destruct c; [exact Q|cbn; lia].
  - intros d ((u & U & O) & _). unfold con_o in U. cbn [by_0 o_px after m_cs X.p_cs] in U. destruct d as [|d]; [injection U as <-|destruct d; discriminate U]. unfold asks. cbn [by_0 o_px after m_cs X.p_cs asked_on nth_error]. rewrite At. cbn. exact (Op O).
  - cbn. lia.
Qed.

(** ** The theorems *)
Theorem last_attempt : exists w, (* before: the response has come, and nothing is decided *)
  X.tx_on (tx_of w 0) = Some 0 /\ asks w 0 = 1 /\ s_resp (side_o w 0) = [e1] /\
  (* with one request for a connection to the origin *)
  (exists c, CReach (dn1 dcaps) ph rfc cdp cdr hostb c /\ let w' := t_w (r_t c) in tx_of w' 0 = None /\ asks w' 0 = cu_req (dn1 dcaps) /\ quit w' (Up 0) Front = true /\ side_o w' 0 = side_o w 0 /\ o_or w' = o_or w) /\
  (* with the defaults *)
  (exists c, CReach dcaps ph rfc cdp cdr hostb c /\ let w' := t_w (r_t c) in tx_of w' 0 = None /\ Free w' 0 /\ side_o w' 0 = side_o w 0 /\ o_or w' = o_or w).
Proof.
  destruct done_one as (h & M & n & k & G & H & D). exists (h M). set (w := h M) in *. assert (Two_ : 2 < cp_req dcaps) by (cbn [dcaps cp_req]; lia). assert (Sm : forall v, side_o (by_0 w (X.P n [v] None [(0, Some (0, 0))])) 0 = side_o w 0) by (intros v; unfold side_o; cbn [by_0 o_px]; now rewrite after_at, (do_cl _ _ _ _ D)).
  assert (Tx : forall v, tx_of (by_0 w (X.P n [v] None [(0, Some (0, 0))])) 0 = None) by (intros v; unfold tx_of; cbn [by_0 o_px]; now rewrite after_at).
  split; [unfold tx_of; now rewrite (do_cl _ _ _ _ D)|]. split; [unfold asks; now rewrite (do_cs _ _ _ _ D)|]. split; [unfold side_o; rewrite (do_cl _ _ _ _ D); exact (do_resp _ _ _ _ D)|]. split.
  - destruct (moves (dn1 dcaps) _ _ _ _ _ _ _ (done_move h M w n k G _ H eq_refl D (or_intror eq_refl))) as (c & R & Ew).
    + cbn [dn1 dcaps cp_req]; lia.
    + cbn; lia.
    + cbn; lia.
    + apply (done_few (dn1 dcaps) _ n k G h M H eq_refl D Two_); cbn; lia.
    + apply (done_few' (dn1 dcaps) _ n k G _ h M H eq_refl D Two_); [cbn; lia|discriminate|cbn; lia|reflexivity].
    + exists c. split; [exact R|]. cbv zeta. rewrite Ew. split; [apply Tx|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply Sm|reflexivity].
  - destruct (moves dcaps _ _ _ _ _ _ _ (done_move h M w n k G _ H eq_refl D (or_introl eq_refl))) as (c & R & Ew).
    + lia.
    + cbn [dcaps cu_req]; lia.
    + cbn; lia.
    + apply (done_few dcaps _ n k G h M H eq_refl D Two_); cbn [dcaps cu_req cu_room]; lia.
    + apply (done_few' dcaps _ n k G _ h M H eq_refl D Two_); [cbn; lia|intros _; cbn [dcaps cu_req]; lia|cbn [dcaps cu_req]; lia|reflexivity].
    + exists c. split; [exact R|]. cbv zeta. rewrite Ew. split; [apply Tx|]. split; [|split; [apply Sm|reflexivity]]. split; [exists first_; split; reflexivity|]. intros j. destruct (Nat.eq_dec j 0) as [->|N]; [rewrite Tx; discriminate|]. unfold tx_of. cbn [by_0 o_px]. rewrite after_off by exact N. rewrite (proj2 (do_rest _ _ _ _ D j N)). discriminate.
Qed.
Theorem never_kept c d : CReach (dn1 dcaps) ph rfc cdp cdr hostb c -> ~ (Free (t_w (r_t c)) d /\ 0 < asks (t_w (r_t c)) d).
Proof. intros (h & M & H & <-) (F & A). pose proof (proj2 (fa_up _ _ _ (fact_all (dn1 dcaps) ph rfc cdp cdr hostb ltac:(cbn [dn1 dcaps cp_req]; lia) ltac:(cbn; lia) h M M H (le_n M)) d) F) as Q. cbn [dn1 cu_req] in Q. lia. Qed.

(** ** The last request of a client *)
Definition up1_ (a : caps) : caps := Caps 1 (cp_ms a) (cu_req a) (cu_ms a) (cu_room a) (c_drain a).
Definition r502 : resp := Resp 502 [x42] [] [] false [] [].
Theorem last_request : exists c, CReach (up1_ dcaps) ph rfc cdp cdr hostb c /\ let n := side_o (t_w (r_t c)) 0 in
  reqs n = cp_req (up1_ dcaps) /\ s_resp n = [OutEv 0 true (resp_text mhead r502) Whole] /\ r_keep r502 = false /\ exists o, s_cur n = Some o /\ o_keep o = false /\ o_sent o = true.
Proof.
  pose proof (lets_rfc cc) as Le. set (wi := OWorld (fun _ => []) m0 (fun _ => s0)). assert (H0 : hist (fun _ => wi) 0) by (split; [split; reflexivity|intros n L; lia]).
  destruct head_side as (n & S1). pose proof S1 as [Cv Wn Me Sd Ct Op Rs Wi Li (o & Cu & O1 & O2_ & O3 & O4 & Tx) _].
  destruct (OuterTwo.add_side rfc cdp cdr hostb Le _ 0 TryTwo.xhead 0 _ H0 ltac:(split; reflexivity) ltac:(repeat constructor) Sd Cv) as (h1 & M1 & (H1 & _) & Ev1 & Cl1 & A1). set (w := h1 M1) in *.
  assert (Ecs : m_cs (o_px w) = []) by exact (ap_cs _ _ _ A1). assert (Eor : forall c, o_or w c = s0) by (intros c; exact (ap_or _ _ _ A1 c)).
  assert (Ofr : forall j, j <> 0 -> Fresh w j) by (intros j N; split; [exact (ap_ev _ _ _ A1 j N)|exact (ap_cl _ _ _ A1 j N)]). assert (T0 : forall j, j <> 0 -> q_tx (m_cl (o_px w) j) = None) by (intros j N; rewrite (proj2 (Ofr j N)); reflexivity).
  destruct (s1_ans _ _ _ _ S1 [x42] ltac:(discriminate)) as (nq & An & _). pose proof (lived_all h1 M1 M1 (Dn 0) H1 (le_n _)) as Lv0. fold w in Lv0. cbn [back] in Lv0. unfold side_o in Lv0. rewrite Cl1 in Lv0. cbn [q_n] in Lv0.
  destruct n as [cur nx out sh g wr t k ls E F]. destruct o as [s hd lf sn rs mo kp bg at0 tb]. cbn [s_cur s_ctl s_shut s_resp s_wire s_lives] in *. subst cur sh k E wr. cbn [o_hand o_left o_sent o_keep] in *. subst hd lf sn kp.
  assert (Ob : rs = [] /\ mo = false) by (inversion An; auto). destruct Ob as (-> & ->). clear An nq.
  assert (K0 : kepts (N (Some (Obj s true false false [] false true bg at0 tb)) nx out false g [] t kback ls [] F) = 0) by (unfold Lived in Lv0; cbn [s_cur o_hand o_left andb negb s_lives] in Lv0; lia).
  set (n0 := N (Some (Obj s true false false [] false true bg at0 tb)) nx out false g [] t kback ls [] F) in *. set (n1 := N (Some (Obj s true false false [] false false bg at0 tb)) nx out false g [] t kback ls [] F).
  destruct Me as (om & Em & Me). cbn in Em. injection Em as <-. cbn [o_c] in Me.
  assert (W1 : ChunkRun.ReadWhole n1) by (destruct Wn as (ow & Eo & Wo); cbn in Eo; injection Eo as <-; eexists; split; [reflexivity|exact Wo]). assert (C1 : covers_down n1 (sent TryTwo.xhead)) by exact Cv.
  set (p1 := X.P n1 [] None []). set (w1 := by_0 w p1).
  assert (Nl : forall w0 c u, nth_error (@nil X.uconn) c = Some u -> exists z, octz (s_wire (o_or w0 c)) = X.u_got u ++ z) by (intros w0 c u Q; destruct c; discriminate Q).
  assert (St1 : Step w w1) by (apply (px0 w n0 None [] [] p1 Cl1 Ecs T0); [apply X.PSide, NNoKeep|exact Wn|cbn [p1 X.p_n]; rewrite Ev1; exact C1|apply Nl]).
  assert (Cl1' : m_cl (o_px w1) 0 = Cl n1 None []) by (unfold w1; cbn [by_0 o_px]; now rewrite after_at). assert (T1 : forall j, j <> 0 -> q_tx (m_cl (o_px w1) j) = None) by (intros j Nj; unfold w1; cbn [by_0 o_px]; rewrite after_off by exact Nj; exact (T0 j Nj)).
  set (x0 := X.Tx (now n1) up1 0 X.TWait). set (p2 := X.P n1 [] (Some x0) []). set (w2 := by_0 w1 p2).
  assert (St2 : Step w1 w2).
  { apply (px0 w1 n1 None [] [] p2 Cl1' eq_refl T1); [|exact W1|cbn [p2 X.p_n w1 by_0 o_ev]; rewrite Ev1; exact C1|apply Nl]. eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|]. exact Tx. }
  assert (Cl2 : m_cl (o_px w2) 0 = Cl n1 (Some x0) []) by (unfold w2; cbn [by_0 o_px]; now rewrite after_at).
  assert (Of2 : forall j, j <> 0 -> m_cl (o_px w2) j = m_cl (o_px w) j) by (intros j Nj; unfold w2, w1; cbn [by_0 o_px]; now rewrite !after_off by exact Nj).
  destruct (hist_on_o _ _ _ _ _ _ _ H1 (star_app _ _ _ _ (star_one _ _ _ St1) (star_one _ _ _ St2))) as (h2 & M2 & H2 & _ & _ & E2).
  assert (Hr : resp_text mhead r502 <> []) by (vm_compute; discriminate).
  set (n3 := N (Some (Obj s true false true [] false false bg at0 tb)) nx (out ++ resp_text mhead r502) false g [] t kback ls ([] ++ [OutEv (now n1) true (resp_text mhead r502 ++ []) Whole]) F).
  set (p3 := X.P n3 [] None ([] ++ [(length (s_resp n1), None)])).
  assert (Nw : now n1 = 0) by (unfold now, n1; cbn; rewrite Li; reflexivity).
  destruct (moves (up1_ dcaps) w2 n1 (Some x0) [] [] p3 []) as (c & R & Ew).
  - split.
    + exists h2, M2. auto.
    + apply calm_by; [intros j|intros j|intros c|intros c u U].
      * change (o_ev w2 j) with (o_ev w j). destruct (Nat.eq_dec j 0) as [->|Nj]; [rewrite Ev1; reflexivity|rewrite (proj1 (Ofr j Nj)); reflexivity].
      * unfold side_o. destruct (Nat.eq_dec j 0) as [->|Nj]; [rewrite Cl2; split; reflexivity|rewrite (Of2 j Nj), (proj2 (Ofr j Nj)); split; reflexivity].
      * change (o_or w2 c) with (o_or w c). rewrite Eor. split; reflexivity.
      * destruct c; discriminate U.
    + intros [j|c]; cbn [back]; [|change (o_or (by_0 w2 p3) c) with (o_or w c); rewrite Eor; reflexivity]. unfold side_o. cbn [by_0 o_px]. destruct (Nat.eq_dec j 0) as [->|Nj]; [rewrite after_at; reflexivity|rewrite after_off by exact Nj; rewrite (Of2 j Nj), (proj2 (Ofr j Nj)); reflexivity].
    + exact Cl2.
    + reflexivity.
    + intros j Nj. rewrite (Of2 j Nj). exact (T0 j Nj).
    + apply (X.PNone cdp zsb n1 n3 [] [] (now n1) up1 0). exists (resp_text mhead r502), [], mhead, r502. split; [exact (NAnswer (resp_text mhead r502) [] false s false false bg at0 tb nx out g [] t kback ls [] F Hr)|]. split; [split; [cbn; lia|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity]|]. split; [cbn; lia|]. split; [apply app_nil_r|]. eexists. split; [reflexivity|]. split; [exact Me|reflexivity].
    + exact W1.
    + change (covers_down n3 (sent (o_ev w 0))). rewrite Ev1. exact Cv.
    + apply Nl.
    + intros [j|c] s0_; destruct s0_; cbn [took]; try apply le_n; unfold side_o, con_o; cbn [by_0 o_px o_ev o_or]; try apply le_n. destruct (Nat.eq_dec j 0) as [->|Nj]; [rewrite after_at, Cl2; apply le_n|rewrite after_off by exact Nj; apply le_n].
    + intros c. reflexivity.
    + discriminate.
    + intros l Wl. apply NsNone; rewrite Wl.
      * intros j c (Q & _). unfold tx_of in Q. destruct (Nat.eq_dec j 0) as [->|Nj]; [rewrite Cl2 in Q; discriminate Q|rewrite (Of2 j Nj), (T0 j Nj) in Q; discriminate Q].
      * intros [j|c] (Q & Q'); cbn [back] in *; [|change (o_or (by_0 w2 p3) c) with (o_or w2 c) in Q'; congruence]. unfold side_o in *. cbn [by_0 o_px] in Q'. destruct (Nat.eq_dec j 0) as [->|Nj]; [rewrite after_at in Q'; discriminate Q'|rewrite after_off in Q' by exact Nj; congruence].
    + constructor.
  - cbn; lia.
  - cbn [up1_ dcaps cu_req]; lia.
  - cbn; lia.
  - split.
    + intros i. right. destruct i as [j|c]; cbn [back]; [|change (o_or w2 c) with (o_or w c); rewrite Eor; split; [cbn; lia|discriminate]]. unfold side_o. destruct (Nat.eq_dec j 0) as [->|Nj]; [rewrite Cl2; split; [change (kepts n0 < 1); rewrite K0; lia|intros o [= <-]; reflexivity]|rewrite (Of2 j Nj), (proj2 (Ofr j Nj)); split; [cbn; lia|discriminate]].
    + intros d. left. unfold asks. destruct d; cbn; lia.
    + cbn; lia.
  - split; [|split].
    + intros i. destruct i as [j|c]; cbn [back]; [|change (o_or (by_0 w2 p3) c) with (o_or w c); rewrite Eor; split; [cbn; lia|discriminate]]. unfold side_o. cbn [by_0 o_px]. destruct (Nat.eq_dec j 0) as [->|Nj]; [rewrite after_at; split; [change (kepts n0 < 1); rewrite K0; lia|intros o [= <-] _ Q; discriminate Q]|rewrite after_off by exact Nj; rewrite (Of2 j Nj), (proj2 (Ofr j Nj)); split; [cbn; lia|discriminate]].
    + intros d ((u & U & _) & _). destruct d; discriminate U.
    + cbn; lia.
  - exists c. split; [exact R|]. cbv zeta. rewrite Ew. unfold side_o. cbn [by_0 o_px]. rewrite after_at. cbn [q_n p3 X.p_n]. split; [unfold reqs; change (kepts n3) with (kepts n0); rewrite K0; reflexivity|]. split; [cbn [n3 s_resp app]; rewrite Nw, app_nil_r; reflexivity|]. split; [reflexivity|]. eexists. split; [reflexivity|]. split; reflexivity.
Qed.
End WIT.
