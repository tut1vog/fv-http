(** * DELTA-O95 (file CacheTwo): a cache that is full

    An execution with the defaults in which room is made.  One worker of the
    proxy has 33 clients at a time.  Each sends a HEAD while no connection to
    the origin is free, so 33 connections are opened, and each client has its
    response.  Then the connections are given back in the order of the clients.

    - [crowd]: with any number of clients, an execution in which each has its
      response and its connection is not given back yet;
    - [full_cache]: with the defaults.  32 connections are in the queue,
      number 31 at the head and number 0 at the end.  Number 32 is given back:
      number 0 is closed, the worker does nothing else, and number 32 is the
      head.  The client that had number 0 keeps its response, and the origin
      sees nothing of it in that step.

    The octets are chosen, the steps are those of the model; no program was run,
    and no time passes.  No axiom. *)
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
From IVPair Require Import TryBook TcpLine TcpWorld TcpFail TcpFacts TcpLift TcpTwo LifeWorld LifeTime LifeEnd LifeOld CapWorld CapTime CapOld CapTwo CacheWorld CacheFacts CacheOld.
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

Lemma setn_last {A : Type} (cs : list A) u x : X.setn (len cs) x (cs ++ [u]) = cs ++ [x].
Proof. induction cs as [|a cs IH]; cbn; [reflexivity|now rewrite IH]. Qed.
Lemma nth_last {A : Type} (cs : list A) u : nth_error (cs ++ [u]) (len cs) = Some u.
Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.

(** ** One client at work, beside others that hold connections *)
Section KIT.
Variables (rd : nat -> reading) (w0 : oworld) (K : nat) (cs0 : list X.uconn).
Hypothesis T0 : forall j c, j <> K -> X.tx_on (q_tx (m_cl (o_px w0) j)) = Some c -> c < len cs0.
Hypothesis L0 : forall c u, nth_error cs0 c = Some u -> exists z, octz (s_wire (o_or w0 c)) = X.u_got u ++ z.
Local Abbreviation Step := (pstep_o rd cdp cdr hostb).
Record At_ (w : oworld) (ev : list xdo) (q : cl) (l : list X.uconn) (o : st) : Prop := mkAt {
  at_ev : o_ev w K = ev; at_cl : m_cl (o_px w) K = q; at_cs : m_cs (o_px w) = cs0 ++ l; at_or : forall c, o_or w c = if c =? len cs0 then o else o_or w0 c;
  at_rest : forall j, j <> K -> o_ev w j = o_ev w0 j /\ m_cl (o_px w) j = m_cl (o_px w0) j }.
Lemma go_ w ev n tx sr l o p' l' : At_ w ev (Cl n tx sr) l o -> X.pstep cdp zsb (X.P n (cs0 ++ l) tx sr) p' -> X.p_cs p' = cs0 ++ l' -> (X.tx_on (X.p_tx p') = None \/ X.tx_on (X.p_tx p') = Some (len cs0)) -> ChunkRun.ReadWhole n -> covers_down (X.p_n p') (sent ev) ->
  (forall u, nth_error l' 0 = Some u -> exists z, octz (s_wire o) = X.u_got u ++ z) -> len l' <= 1 -> exists w', star Step w w' /\ At_ w' ev (Cl (X.p_n p') (X.p_tx p') (X.p_src p')) l' o.
Proof.
  intros [A B C D E] S Ec Tx Wh Cv Li Le. exists (OWorld (o_ev w) (after (o_px w) K p') (o_or w)). split.
  - apply star_one. apply (OwPool rd cdp cdr hostb w K p').
    + unfold as_one. rewrite B, C. exact (ChunkRun.whole_old Kp Lp _ p' S Wh).
    + intros j c N T. rewrite (proj2 (E j N)) in T. pose proof (T0 j c N T) as Lt. split; [rewrite Ec, C, !nth_error_app1 by exact Lt; reflexivity|]. destruct Tx as [Tx|Tx]; rewrite Tx; [discriminate|intros [= <-]; lia].
    + rewrite A. exact Cv.
    + intros c u U. rewrite Ec in U. rewrite D. destruct (Nat.eqb_spec c (len cs0)) as [->|N].
      * rewrite nth_error_app2, Nat.sub_diag in U by lia. exact (Li u U).
      * destruct (Nat.lt_ge_cases c (len cs0)) as [Lt|Ge]; [rewrite nth_error_app1 in U by exact Lt; exact (L0 c u U)|]. exfalso. assert (Q : nth_error (cs0 ++ l') c = None) by (apply nth_error_None; rewrite length_app; lia). congruence.
  - split; cbn [o_ev o_px o_or]; auto; [apply after_at|]. intros j N. rewrite after_off by exact N. exact (E j N).
Qed.
Lemma go_o w ev q u o o' : At_ w ev q [u] o -> NB.body_step cdr o o' -> covers_down o' (X.u_wire u) -> exists w', star Step w w' /\ At_ w' ev q [u] o'.
Proof.
  intros [A B C D E] S Cv. exists (OWorld (o_ev w) (o_px w) (put (len cs0) o' (o_or w))). split.
  - apply star_one. apply (OwOrigin rd cdp cdr hostb w (len cs0) u o'); [rewrite C; apply nth_last|rewrite D, Nat.eqb_refl; exact S|]. exists (X.u_wire u). split; [apply starts_refl|exact Cv].
  - split; cbn [o_ev o_px o_or]; auto. intros i. destruct (Nat.eqb_spec i (len cs0)) as [->|N]; [apply put_at|]. rewrite put_off by exact N. rewrite D. now rewrite (proj2 (Nat.eqb_neq _ _) N).
Qed.
Lemma go_os w ev q u a b : At_ w ev q [u] a -> zs2 uk1 uk2 a b -> covers_down b (X.u_wire u) -> exists w', star Step w w' /\ At_ w' ev q [u] b.
Proof.
  intros G Z. induction Z as [|b d _ IH S]; intros Cv; [exists w; split; [apply star_refl|exact G]|]. destruct (IH (covers_less _ _ _ _ S Cv)) as (v & Sv & Gv). destruct (go_o v ev q u b d Gv (side_body _ _ _ S) Cv) as (v' & S' & G'). exists v'. split; [exact (star_app _ _ _ _ Sv S')|exact G'].
Qed.
End KIT.

Section WIT.
Context {Tm : times}.
Variables (ro : rrole) (lv : level) (ph : nat).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Local Abbreviation hist := (phist_o rfc cdp cdr hostb).
Local Abbreviation Step := (pstep_o rfc cdp cdr hostb).

(** ** Many clients, each with its connection *)
(** The first [r] of [n] clients have given theirs back. *)
Definition held_ (k : nat) : X.tx := X.Tx 0 up1 (len up1) (X.TDone k false).
Record Row (nw : st) (k1 : life) (G : list oct_ev) (n r : nat) (cs : list X.uconn) (w : oworld) : Prop := mkRow {
  rw_cl : forall k, k < n -> m_cl (o_px w) k = Cl nw (if k <? r then None else Some (held_ k)) [(0, Some (k, 0))]; rw_cs : m_cs (o_px w) = cs; rw_or : forall c, o_or w c = if c <? n then kept_or k1 G else s0;
  rw_ev : forall k, k < n -> o_ev w k = TryTwo.xhead; rw_rest : forall k, n <= k -> Fresh w k }.
Record Part (nw : st) (k1 : life) (G : list oct_ev) : Prop := mkPart { pt_whole : ChunkRun.ReadWhole nw; pt_cov : covers_down nw (sent TryTwo.xhead); pt_resp : s_resp nw = [e1]; pt_lives : len (s_lives nw) = 1; pt_ctl : s_ctl nw = kback; pt_cur : s_cur nw <> None }.
Lemma one_more : exists nw k1 G, Part nw k1 G /\ forall h M n, hist h M -> Row nw k1 G n 0 (repeat first_ n) (h M) -> exists h' M', hist h' M' /\ Row nw k1 G (S n) 0 (repeat first_ (S n)) (h' M').
Proof.
  pose proof (lets_rfc cc) as Le. destruct c_first as (m1 & s1 & C1). destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ (start_in [] cr1 fresh0) cr1 None cr1 [] [] [] [] C1) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr1) P1) as P1'. clear P1. cbn [app] in P1'. pose proof (zs2_lost _ _ _ _ P1' eq_refl : lost F1 = 0%Z) as L1.
  destruct u_first as (v1 & w1 & U1). pose proof (TryTwo.whole_of_read _ _ _ _ _ _ _ _ _ _ _ C1) as Wc. destruct head_response as (_ & Hw & _ & _ & _ & _ & Hr & Hn & Hd & _).
  set (b1 := start_in [] cr1 fresh0) in *. set (o1 := Obj s1 true false false [] false true b1 (Some m1) cr1) in *. set (l1 := Life b1 m1 s1 cr1 cr1) in *. set (na := N (Some o1) None [] false cr1 [] false kback [l1] [] F1) in *.
  assert (Wn : ChunkRun.ReadWhole na) by (exists o1; split; [reflexivity|exact Wc]).
  assert (T1 : X.up_text zsb o1 up1).
  { exists lhead. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o1 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1), (r1_at _ _ _ _ _ _ _ _ _ _ _ C1). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C1) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  set (d1 := start_in [] ur1 fresh0) in *. destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d1 ur1 None ur1 [] [] [] [] U1) as (G1 & O1). pose proof (zs2_app _ _ _ _ _ (begin_first uk1 uk2 ur1) O1) as O1'. clear O1. cbn [app] in O1'. set (k1 := Life d1 v1 w1 ur1 ur1) in *.
  assert (M1' : lost G1 = 0%Z) by exact (zs2_lost _ _ _ _ O1' eq_refl). match type of O1' with zs2 _ _ _ ?n => set (oa1 := n) in * end.
  assert (cna : covers_down na (sent TryTwo.xhead)) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (coa : covers_down oa1 up1) by (apply cover_flat; [vm_compute; reflexivity|exact M1']).
  set (oa2 := N (Some (Obj w1 true false true [] false true d1 (Some v1) ur1)) None wdown false ur1 [] false kback [k1] [e1] G1). set (oc := kept_or k1 (G1 ++ [Kept 0])).
  assert (Gc : exists z, octz (s_wire oc) = octz wdown ++ z) by (exists []; rewrite app_nil_r; reflexivity). set (nw := N (Some (Obj s1 true false true [] false true b1 (Some m1) cr1)) None wdown false cr1 [] false kback [l1] [e1] F1).
  assert (cnw : covers_down nw (sent TryTwo.xhead)) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (Ww : ChunkRun.ReadWhole nw) by (eexists; split; [reflexivity|exact Wc]).
  exists nw, k1, (G1 ++ [Kept 0]). split; [split; [exact Ww|exact cnw|reflexivity|reflexivity|reflexivity|discriminate]|].
  intros h0 M0 n H0 [R1 R2 R3 R4 R5]. destruct (OuterTwo.add_side rfc cdp cdr hostb Le h0 M0 TryTwo.xhead n _ H0 (R5 n (le_n n)) ltac:(repeat constructor) (sides_c _ _ _ (zs2_sides _ _ _ _ P1')) cna) as (h1 & M1 & (H1 & _) & Ev1 & Cl1 & A1).
  set (w := h1 M1) in *. set (cs0 := repeat first_ n) in *. assert (Ln : len cs0 = n) by apply repeat_length.
  assert (T0 : forall j c, j <> n -> X.tx_on (q_tx (m_cl (o_px w) j)) = Some c -> c < len cs0).
  { intros j c N T. rewrite (ap_cl _ _ _ A1 j N) in T. destruct (Nat.lt_ge_cases j n) as [Lt|Ge]; [rewrite (R1 j Lt) in T; cbn in T; injection T as <-; lia|rewrite (proj2 (R5 j Ge)) in T; discriminate T]. }
  assert (L0 : forall c u, nth_error cs0 c = Some u -> exists z, octz (s_wire (o_or w c)) = X.u_got u ++ z).
  { intros c u U. assert (Lt : c < n) by (rewrite <- Ln; apply nth_error_Some; congruence). apply nth_error_In, repeat_spec in U. subst u. rewrite (ap_or _ _ _ A1 c), R3, (proj2 (Nat.ltb_lt _ _) Lt). exact Gc. }
  assert (S0_ : o_or w n = s0) by (rewrite (ap_or _ _ _ A1 n), R3, Nat.ltb_irrefl; reflexivity).
  assert (G0 : At_ w n cs0 w TryTwo.xhead (Cl na None []) [] s0).
  { split; auto; [rewrite (ap_cs _ _ _ A1), app_nil_r; exact R2|]. intros c. rewrite Ln. destruct (Nat.eqb_spec c n) as [->|]; [exact S0_|reflexivity]. }
  assert (No : forall u : X.uconn, nth_error (@nil X.uconn) 0 = Some u -> exists z, octz (s_wire s0) = X.u_got u ++ z) by discriminate.
  destruct (go_ rfc w n cs0 T0 L0 _ _ _ _ _ _ _ (X.P na (cs0 ++ []) (Some (X.Tx 0 up1 0 X.TWait)) []) [] G0) as (w2_ & S2 & G2_); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T1]|reflexivity|left; reflexivity|exact Wn|exact cna|exact No|cbn; lia|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G2_.
  destruct (go_ rfc w n cs0 T0 L0 _ _ _ _ _ _ _ _ [X.asks X.uc0 0 up1] G2_ (X.PConnect cdp zsb na (cs0 ++ []) [] 0 up1)) as (w6 & S6 & G6); [cbn; now rewrite app_nil_r|right; cbn; now rewrite app_nil_r|exact Wn|exact cna|intros u [= <-]; exists []; reflexivity|cbn; lia|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G6. rewrite app_nil_r in G6.
  destruct (go_ rfc w n cs0 T0 L0 _ _ _ _ _ _ _ _ [X.Uc [] 0 up1 true [a1] []] G6 (X.PWrite cdp zsb na (cs0 ++ [X.asks X.uc0 0 up1]) [] 0 up1 0 (X.THead (len cs0) false) (len cs0) _ up1 eq_refl (nth_last _ _) eq_refl ltac:(discriminate) (starts_refl _))) as (w8 & S8 & G8); [cbn [X.p_cs]; now rewrite setn_last|right; reflexivity|exact Wn|exact cna|intros u [= <-]; exists []; reflexivity|cbn; lia|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G8.
  set (uw := X.Uc [] 0 up1 true [a1] []) in *.
  destruct (go_os rfc w n cs0 _ _ _ uw s0 oa1 G8 O1' coa) as (w9 & S9 & G9).
  destruct (go_o rfc w n cs0 _ _ _ uw oa1 oa2 G9) as (w10 & S10 & G10); [| apply cover_flat; [vm_compute; reflexivity|exact M1']|].
  { destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U1) as (ou & En). refine (NB.BOld _ _ _ (WBase _ _ _ _ (OAnswer cdr _ _ wdown [] mhead wresp _ wresp_ok Hw _ _)) _); [exact (NAnswer wdown [] false w1 false true d1 (Some v1) ur1 None [] ur1 [] false kback [k1] [] G1 ltac:(discriminate))| |vm_compute; reflexivity|].
    - eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U1)|]. split; [reflexivity|]. intros _. do 3 eexists. exact En.
    - intros x e y Ex _ Ph _ _. cbn in Ex. injection Ex as <-. cbn [o_c] in Ph. rewrite En in Ph. injection Ph as <-. exact Logic.I. }
  destruct (go_os rfc w n cs0 _ _ _ uw oa2 oc G10 (finish uk1 uk2 w1 v1 uk1 d1 ur1 None ur1 [] wdown [k1] [e1] G1 _ _ _ _ _ _ _ _ U1 (or_introl eq_refl) ltac:(discriminate))) as (w11 & S11 & G11); [apply cover_flat; [vm_compute; reflexivity|cbn [oc kept_or s_octs]; rewrite lost_app, M1'; reflexivity]|].
  destruct (go_ rfc w n cs0 T0 L0 _ _ _ _ _ _ _ _ [X.Uc (octz wdown) 0 up1 true [a1] []] G11 (X.PRecv cdp zsb na (cs0 ++ [uw]) [] (Some (X.Tx 0 up1 (len up1) (X.THead (len cs0) false))) (len cs0) uw (octz wdown) eq_refl (nth_last _ _) eq_refl ltac:(discriminate))) as (w12 & S12 & G12); [cbn [X.p_cs]; now rewrite setn_last|right; reflexivity|exact Wn|exact cna|intros u [= <-]; exact Gc|cbn; lia|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G12.
  destruct (go_ rfc w n cs0 T0 L0 _ _ _ _ _ _ _ (X.P nw (cs0 ++ [first_]) (Some (held_ (len cs0))) [(0, Some (len cs0, 0))]) [first_] G12) as (w13 & S13 & G13); [|reflexivity|right; reflexivity|exact Wn|exact cnw|intros u [= <-]; exact Gc|cbn; lia|].
  { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb na nw (cs0 ++ [X.Uc (octz wdown) 0 up1 true [a1] []]) [] 0 up1 (len up1) (len cs0) false _ whead_read (X.Deci (Some 5%Z) false false) mhead o1 lhead X.Plain [(n_length, [x35])] false [] [] [] (nth_last _ _) Hr _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1) (r1_line _ _ _ _ _ _ _ _ _ _ _ C1) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; discriminate|vm_compute; discriminate|discriminate| |].
    - cbv zeta. rewrite (down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o1) = wdown). exact (NAnswer wdown [] false s1 false true b1 (Some m1) cr1 None [] cr1 [] false kback [l1] [] F1 ltac:(discriminate)).
    - rewrite setn_last. reflexivity. }
  cbn [X.p_n X.p_cs X.p_tx X.p_src] in G13.
  pose proof (star_app _ _ _ _ S2 (star_app _ _ _ _ S6 (star_app _ _ _ _ S8 (star_app _ _ _ _ S9 (star_app _ _ _ _ S10 (star_app _ _ _ _ S11 (star_app _ _ _ _ S12 S13))))))) as All. destruct G13 as [D1 D2 D3 D4 D5]. rewrite Ln in *.
  destruct (hist_on_o _ _ _ _ _ _ _ H1 All) as (h & M & H & _ & _ & Ee). exists h, M. split; [exact H|]. rewrite Ee. split.
  - intros k L. destruct (Nat.eq_dec k n) as [->|N]; [exact D2|]. rewrite (proj2 (D5 k N)), (ap_cl _ _ _ A1 k N). apply R1. lia.
  - rewrite D3. symmetry. apply repeat_cons.
  - intros c. rewrite D4. destruct (Nat.eqb_spec c n) as [->|N]; [now rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r n))|]. rewrite (ap_or _ _ _ A1 c), R3. destruct (Nat.ltb_spec c n), (Nat.ltb_spec c (Datatypes.S n)); try reflexivity; lia.
  - intros k L. destruct (Nat.eq_dec k n) as [->|N]; [exact D1|]. rewrite (proj1 (D5 k N)), (ap_ev _ _ _ A1 k N). apply R4. lia.
  - intros k L. destruct (D5 k ltac:(lia)) as (X1 & X2). destruct (R5 k ltac:(lia)) as (Y1 & Y2). split; [rewrite X1, (ap_ev _ _ _ A1 k ltac:(lia)); exact Y1|rewrite X2, (ap_cl _ _ _ A1 k ltac:(lia)); exact Y2].
Qed.
Theorem crowd : exists nw k1 G, Part nw k1 G /\ forall n, exists h M, hist h M /\ Row nw k1 G n 0 (repeat first_ n) (h M).
Proof.
  destruct one_more as (nw & k1 & G & P & A). exists nw, k1, G. split; [exact P|]. induction n as [|n (h & M & H & R)]; [|exact (A h M n H R)].
  exists (fun _ => OWorld (fun _ => []) m0 (fun _ => s0)), 0. split; [split; [split; reflexivity|intros n L; lia]|]. split; [intros; lia|reflexivity|reflexivity|intros; lia|split; reflexivity].
Qed.

(** ** Before the first return nothing is in a queue *)
Lemma some_asked w w' : Step w w' -> (forall c, con_o w c <> None -> 0 < asks w c) -> forall c, con_o w' c <> None -> 0 < asks w' c.
Proof.
  intros S I c. destruct S as [k e ev _ _ _ _|k p' S _ _ _|d u o' _ _ _]; [exact (I c)| |exact (I c)]. unfold con_o, asks in *. cbn [o_px after m_cs].
  assert (Go : forall d u v, Goes (as_one (o_px w) k) p' d u v -> nth_error (X.p_cs p') c <> None -> 0 < asked_on (X.p_cs p') c).
  { intros d u v [A B El At] N. cbn [as_one X.p_cs] in *. specialize (I c). unfold asked_on in *. destruct (Nat.eq_dec c d) as [->|Ne]; [rewrite B; rewrite A in I; rewrite At; apply I; discriminate|rewrite (El c Ne) in *; exact (I N)]. }
  pose proof (pbody_deal _ _ _ _ S) as De. destruct De as [(_ & _ & Z)|[(d & v & _ & _ & _ & _ & V & _ & El & Ns & _)|[(d & u & v & _ & _ & G & _)|(d & u & v & _ & _ & G)]]].
  - destruct Z as [->|(d & u & v & _ & G)]; [exact (I c)|exact (Go d u v G)].
  - intros N. destruct (Nat.eq_dec c d) as [->|Ne]; [rewrite asked_nos, Ns, length_app; cbn; lia|]. specialize (I c). unfold asked_on in *. rewrite (El c Ne) in *. exact (I N).
  - exact (Go d u v G).
  - exact (Go d _ _ G).
Qed.
Lemma none_free h M : lhist rfc cdp cdr hostb h M -> (forall d, con_o (l_w (h M)) d <> None -> asks (l_w (h M)) d = 1 /\ exists k, X.tx_on (tx_of (l_w (h M)) k) = Some d) ->
  forall n, n <= M -> forall d, con_o (l_w (h n)) d <> None -> asks (l_w (h n)) d = 1 /\ exists k, X.tx_on (tx_of (l_w (h n)) k) = Some d.
Proof.
  intros H E. assert (As : forall n, n <= M -> forall c, con_o (l_w (h n)) c <> None -> 0 < asks (l_w (h n)) c).
  { intros n L. refine (Hist.hist_all _ _ (fun l => forall c, con_o (l_w l) c <> None -> 0 < asks (l_w l) c) h M _ _ H n L).
    - intros l [[_ B _] _ _ _ _ _] c. unfold con_o. rewrite B. destruct c; cbn; congruence.
    - intros a b J S. destruct (line_silent _ _ _ _ _ _ S) as [->|(_ & _ & _ & Q)]; [exact J|exact (some_asked _ _ Q J)]. }
  intros n L. remember (M - n) as x eqn:Ex. revert n L Ex. induction x as [|x IH]; intros n L Ex; [assert (n = M) as -> by lia; exact E|]. specialize (IH (S n) ltac:(lia) ltac:(lia)). intros d N.
  destruct (line_silent _ _ _ _ _ _ (Hist.hi_step _ _ _ _ H n ltac:(lia))) as [Ew|(_ & _ & _ & Q)]; [rewrite Ew in IH; exact (IH d N)|].
  destruct (IH d (mo_con _ _ (moves_step _ _ _ _ _ _ Q) d N)) as (A1 & k & T). destruct (lent_all _ _ _ _ _ _ d Q) as [Ea _ Ho|Ea _ _ _]; [split; [congruence|exists k; exact (Ho k T)]|]. pose proof (As n ltac:(lia) d N). lia.
Qed.

(** ** A state at rest, with its queues *)
Section REST.
Variable ca : caps.
Hypotheses (One : 0 < cp_req ca) (Two : 0 < cu_req ca) (L5 : 5 <= c_drain ca) (One' : 1 < cp_req ca - 1) (Two' : 1 < cu_req ca) (Rm : cu_room ca = 32).
Local Abbreviation Good := (Good ca ph rfc cdp cdr hostb).
Record Rest (g : nat -> qworld) (N : nat) (w : oworld) : Prop := mkRest {
  rs_good : Good g N; rs_w : z_w (g N) = w; rs_told : forall i s, told (t_l (z_t (g N))) i s = None; rs_read : forall i s, took w i s <= arrived (t_l (z_t (g N))) i (other s); rs_saw : forall k, l_saw (t_l (z_t (g N))) k = false;
  rs_run : t_ph (z_t (g N)) (Px 0) = Run; rs_acc : forall k, k < 33 -> t_acc (z_t (g N)) (Dn k) = Some (Px 0) }.
Definition by_ (w : oworld) (k : nat) (p' : X.pst) : oworld := OWorld (o_ev w) (after (o_px w) k p') (o_or w).
Lemma pool_turn g N w k n tx sr cs cs' tx' NN : Rest g N w -> k < 33 -> m_cl (o_px w) k = Cl n tx sr -> m_cs (o_px w) = cs -> let p' := X.P n cs' tx' sr in X.pstep cdp zsb (X.P n cs tx sr) p' -> ChunkRun.ReadWhole n -> covers_down n (sent (o_ev w k)) ->
  (forall j c, j <> k -> X.tx_on (tx_of w j) = Some c -> nth_error cs' c = nth_error cs c /\ X.tx_on tx' <> Some c) -> (forall c u, nth_error cs c = Some u -> exists z, octz (s_wire (o_or w c)) = X.u_got u ++ z) ->
  (forall c, match nth_error cs' c, nth_error cs c with Some u, Some v => X.u_got u = X.u_got v /\ X.u_wire u = X.u_wire v | None, None => True | _, _ => False end) ->
  (forall l, l_w l = w -> notes l (by_ w k p') NN) -> Forall (fun x => timed x = false) NN ->
  exists t', tstep rfc cdp cdr hostb (z_t (g N)) t' /\ t_w t' = by_ w k p' /\ Steady t' /\ forall o', Few ca t' -> Turns ca (g N) t' o' -> Rest (more_ g N (then_ ca ph (g N) t' o')) (S N) (by_ w k p').
Proof.
  intros R Lk Hc Hs p' S Wh Cv Al Li Sm Nt Un. set (w' := by_ w k p'). destruct R as [G Ew To Rd Sa Ru Ac]. set (t := z_t (g N)) in *. set (l := t_l t) in *. pose proof (go_steady _ _ _ _ _ _ _ _ G) as S1. fold t in S1. pose proof (go_zero _ _ _ _ _ _ _ _ G) as Z. fold t in Z.
  assert (Wl : l_w l = w) by exact Ew. assert (Ps : Step w w').
  { apply (OwPool rfc cdp cdr hostb w k p').
    - unfold as_one. rewrite Hc, Hs. exact (ChunkRun.whole_old Kp Lp _ p' S Wh).
    - intros j c N0 T. rewrite Hs. exact (Al j c N0 T).
    - exact Cv.
    - intros c u U. cbn [p' X.p_cs] in U. specialize (Sm c). rewrite U in Sm. destruct (nth_error cs c) as [v|] eqn:V; [|contradiction]. destruct Sm as (-> & _). exact (Li c v V). }
  assert (Sn : forall j, side_o w' j = side_o w j). { intros j. unfold side_o. cbn [w' by_ o_px]. destruct (Nat.eq_dec j k) as [->|N0]; [rewrite after_at, Hc; reflexivity|now rewrite after_off by exact N0]. }
  assert (Tk : forall i s, took w' i s = took w i s). { intros [j|c] []; cbn [took]; rewrite ?Sn; try reflexivity. unfold con_o. cbn [w' by_ o_px after m_cs p' X.p_cs]. rewrite Hs. specialize (Sm c). destruct (nth_error cs' c), (nth_error cs c); try contradiction; [now rewrite (proj1 Sm)|reflexivity]. }
  assert (Wr : forall i s, wrote w' i s = wrote w i s). { intros [j|c] []; cbn [wrote]; rewrite ?Sn; try reflexivity. unfold con_o. cbn [w' by_ o_px after m_cs p' X.p_cs]. rewrite Hs. specialize (Sm c). destruct (nth_error cs' c), (nth_error cs c); try contradiction; [now rewrite (proj2 Sm)|reflexivity]. }
  set (l' := LW w' (l_dir l) (l_cut l) (sent_next l w') (l_saw l) (l_log l ++ NN)).
  assert (St : lstep rfc cdp cdr hostb l l').
  { apply LsDo; [rewrite Wl; exact Ps| |exact (Nt l Wl)]. split.
    - intros i s. rewrite Tk. apply Rd.
    - intros i s. left. rewrite Wl. apply Wr.
    - intros j. left. rewrite Wl. reflexivity.
    - intros i Q Q'. exfalso. rewrite Wl in Q. destruct i as [j|c]; cbn [back] in Q, Q'; [rewrite Sn in Q'|cbn [w' by_ o_or] in Q']; congruence.
    - intros j Q. rewrite Sa in Q. discriminate Q. }
  assert (Ut : Under cdp cdr hostb l) by exact (life_base _ _ _ _ _ _ N (cap_under _ _ _ _ _ _ _ _ (cache_under _ _ _ _ _ _ _ _ (go_hist _ _ _ _ _ _ _ _ G))) (le_n N)).
  destruct (work_step rfc cdp cdr hostb t (Px 0) l' S1 Z (or_introl eq_refl) Ru St) as (Ts & S' & Z').
  - reflexivity.
  - pose proof (pool_on t (Px 0) k p' (td_home _ (sy_tidy _ S1)) (Ac k Lk) (sy_own _ S1)) as Q. cbv zeta in Q. unfold t_w in Q |- *. fold l in Q |- *. rewrite Wl in Q |- *. exact Q.
  - intros j. destruct (Nat.eq_dec j k) as [->|N0]; [right; exact (Ac k Lk)|left]. split; [|reflexivity]. cbn [l' l_sent]. pose proof (un_sent _ _ _ _ Ut j) as F. unfold sent_next. rewrite Wl in *. assert (Tj : tx_of w' j = tx_of w j) by (unfold tx_of; cbn [w' by_ o_px]; now rewrite after_off by exact N0). rewrite Tj.
    destruct (X.tx_on (tx_of w j)) as [c|]; [rewrite Wr, Nat.ltb_irrefl, orb_false_r; reflexivity|]. fold l. destruct (l_sent l j); [contradiction F; reflexivity|reflexivity].
  - exists NN. split; [reflexivity|exact Un].
  - eexists. split; [exact Ts|]. split; [reflexivity|]. split; [exact S'|]. intros o' Fw Tu. pose proof (good_step ca ph rfc cdp cdr hostb One Two L5 g N _ o' G Ts S' Z' Fw Tu) as G'.
    split; [exact G'| | | | | |]; unfold more_; rewrite Hist.goes_last; cbn [then_ z_c z_t next r_t]; [reflexivity|exact To|intros i s; rewrite Tk; apply Rd|exact Sa|exact Ru|exact Ac].
Qed.

(** ** What the queue is *)
Section ROWS.
Variables (nw : st) (k1 : life) (G : list oct_ev).
Hypothesis P : Part nw k1 G.
Hypothesis Kn : kepts nw <= 1.
Hypothesis Ko : kepts (kept_or k1 G) <= 1.
Local Abbreviation Rw := (Row nw k1 G 33).
Definition all_ : list X.uconn := repeat first_ 33.
Definition less_ : list X.uconn := X.closed first_ :: repeat first_ 32.
Lemma row_tx r cs w k : Rw r cs w -> tx_of w k = if (k <? 33) && negb (k <? r) then Some (held_ k) else None.
Proof. intros R. unfold tx_of. destruct (Nat.ltb_spec k 33) as [L|L]; [rewrite (rw_cl _ _ _ _ _ _ _ R k L); cbn [q_tx andb]; destruct (k <? r); reflexivity|rewrite (proj2 (rw_rest _ _ _ _ _ _ _ R k L)); reflexivity]. Qed.
Lemma row_on r cs w k c : Rw r cs w -> X.tx_on (tx_of w k) = Some c <-> k = c /\ c < 33 /\ r <= c.
Proof.
  intros R. rewrite (row_tx _ _ _ _ R). destruct (Nat.ltb_spec k 33) as [L|L], (Nat.ltb_spec k r) as [Q|Q]; cbn [andb negb]; split; intros E.
  3: { cbn in E. injection E as <-. auto. }
  3: { destruct E as (-> & _). reflexivity. }
  all: first [discriminate E|exfalso; lia].
Qed.
Lemma row_idle r cs w c : Last_user w -> Rw r cs w -> idle_b w c = match nth_error cs c with Some u => X.u_open u && negb ((c <? 33) && negb (c <? r)) | None => false end.
Proof.
  intros Lu R. unfold idle_b, con_o. rewrite (rw_cs _ _ _ _ _ _ _ R). destruct (nth_error cs c) as [u|]; [|reflexivity]. f_equal. destruct (Nat.ltb_spec c 33), (Nat.ltb_spec c r); cbn [andb negb].
  2: { rewrite (user_has w c c Lu); [reflexivity|]. apply (row_on _ _ _ _ _ R). lia. }
  all: destruct (user w c) as [k|] eqn:E; [|reflexivity]; apply user_is, (row_on _ _ _ _ _ R) in E; lia.
Qed.
Lemma all_at c u : nth_error all_ c = Some u -> c < 33 /\ u = first_.
Proof. intros U. split; [rewrite <- (repeat_length first_ 33); apply nth_error_Some; unfold all_ in U; congruence|exact (repeat_spec _ _ _ (nth_error_In _ _ U))]. Qed.
Lemma less_at c u : nth_error less_ c = Some u -> c < 33 /\ (u = first_ \/ u = X.closed first_).
Proof. destruct c as [|c]; cbn [less_ nth_error]; intros U; [injection U as <-; split; [lia|auto]|]. split; [|left; exact (repeat_spec _ _ _ (nth_error_In _ _ U))]. assert (c < 32); [|lia]. rewrite <- (repeat_length first_ 32). apply nth_error_Some. congruence. Qed.
Lemma few_row r cs w t : Rw r cs w -> (cs = all_ \/ cs = less_) -> t_w t = w -> Steady t -> len (idles w) <= 32 -> Few ca t.
Proof.
  intros R Cs E S Le. assert (At : forall c u, nth_error cs c = Some u -> len (X.u_att u) = 1) by (intros c u U; destruct Cs as [->| ->]; [apply all_at in U as (_ & ->); reflexivity|apply less_at in U as (_ & [->| ->]); reflexivity]).
  split; rewrite ?E.
  - intros i. assert (Q : kepts (back w i) <= 1); [|split; [lia|intros; lia]]. destruct i as [k|c]; cbn [back]; [unfold side_o|rewrite (rw_or _ _ _ _ _ _ _ R); destruct (c <? 33); [exact Ko|cbn; lia]]. destruct (Nat.lt_ge_cases k 33) as [L|L]; [rewrite (rw_cl _ _ _ _ _ _ _ R k L); exact Kn|rewrite (proj2 (rw_rest _ _ _ _ _ _ _ R k L)); cbn; lia].
  - intros d _. unfold asks, asked_on. rewrite (rw_cs _ _ _ _ _ _ _ R). destruct (nth_error cs d) as [u|] eqn:U; [rewrite (At _ _ U); exact Two'|lia].
  - intros W. rewrite Rm. destruct (wid_dec W (Px 0)) as [->|N]; [rewrite (proj1 (parks_idles _ S)), E; exact Le|]. rewrite (proj2 (parks_idles _ S) W N). cbn. lia.
Qed.
Lemma next_by (f g : nat -> bool) s ord : (forall c, f c = g c) -> line_next f (filter f s) ord = line_next g (filter g s) ord.
Proof. intros H. unfold line_next. now rewrite (filter_ext f g H s), (filter_ext f g H ord). Qed.
Lemma count_back : Forall (fun r => line_next (fun c => c <? S r) (filter (fun c => c <? S r) (seq 0 33)) (rev (seq 0 r)) = rev (seq 0 (S r)) /\ len (filter (fun c => c <? S r) (seq 0 33)) <= 32) (seq 0 32).
Proof. apply Forall_forall. intros r I. apply in_seq in I. do 32 (destruct r as [|r]; [split; [vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity]|]). lia. Qed.

(** *** One is given back *)
Record At_r (g : nat -> qworld) (N : nat) (w : oworld) (r : nat) (cs : list X.uconn) (ord : list nat) (o : option nat) : Prop := mkAtR { ar_rest : Rest g N w; ar_row : Rw r cs w; ar_ord : z_ord (g N) (Px 0) = ord; ar_out : z_out (g N) (Px 0) = o; ar_no : forall W, W <> Px 0 -> z_out (g N) W = None }.
Lemma gone_of (i : conn) w w' : (forall k, side_o w' k = side_o w k) -> o_or w' = o_or w -> back w' i = back w i.
Proof. intros A B. destruct i; cbn [back]; [apply A|now rewrite B]. Qed.
Lemma give_back g N w r cs ord o : At_r g N w r cs ord o -> r < 33 -> (cs = all_ \/ cs = less_ /\ 0 < r) -> (o = None \/ o = Some r) -> let p' := X.P nw cs None [(0, Some (r, 0))] in
  let f := fun c => match nth_error cs c with Some u => X.u_open u && negb ((c <? 33) && negb (c <? S r)) | None => false end in len (filter f (seq 0 (len cs))) <= 32 ->
  exists g', At_r g' (S N) (by_ w r p') (S r) cs (line_next f (filter f (seq 0 (len cs))) ord) None /\ (forall m, m <= N -> g' m = g m).
Proof.
  intros [R Ro Eo Ou No] Lr Cs Oo p' f Le. assert (Cs' : cs = all_ \/ cs = less_) by tauto. assert (Ur : nth_error cs r = Some first_).
  { destruct Cs as [->|(-> & L0)]; [exact (nth_error_repeat first_ Lr)|]. destruct r as [|r]; [lia|]. cbn [less_ nth_error]. apply nth_error_repeat. lia. }
  assert (Got : forall c u, nth_error cs c = Some u -> c < 33 /\ X.u_got u = octz wdown) by (intros c u U; destruct Cs' as [->| ->]; [apply all_at in U as (L & ->)|apply less_at in U as (L & [->| ->])]; split; auto).
  assert (Cl : m_cl (o_px w) r = Cl nw (Some (held_ r)) [(0, Some (r, 0))]) by (rewrite (rw_cl _ _ _ _ _ _ _ Ro r Lr), Nat.ltb_irrefl; reflexivity). pose proof (rw_cs _ _ _ _ _ _ _ Ro) as Hs.
  set (w' := by_ w r p'). assert (Ro' : Rw (S r) cs w').
  { split; cbn [w' by_ o_px o_or o_ev].
    - intros k L. destruct (Nat.eq_dec k r) as [->|N0]; [rewrite after_at, (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r r)); reflexivity|]. rewrite after_off by exact N0. rewrite (rw_cl _ _ _ _ _ _ _ Ro k L). destruct (Nat.ltb_spec k r), (Nat.ltb_spec k (S r)); try reflexivity; lia.
    - reflexivity.
    - exact (rw_or _ _ _ _ _ _ _ Ro).
    - exact (rw_ev _ _ _ _ _ _ _ Ro).
    - intros k L. destruct (rw_rest _ _ _ _ _ _ _ Ro k L) as (A & B). split; [exact A|]. cbn [w' by_ o_px]. rewrite after_off by lia. exact B. }
  destruct (pool_turn g N w r nw (Some (held_ r)) [(0, Some (r, 0))] cs cs None [NtEnd r (pred (asked_on cs r)) r 0 FDone None] R Lr Cl Hs) as (t' & Ts & Ew & St & Go).
  - exact (X.PKeep cdp zsb nw cs [(0, Some (r, 0))] 0 up1 r first_ Ur eq_refl).
  - exact (pt_whole _ _ _ P).
  - rewrite (rw_ev _ _ _ _ _ _ _ Ro r Lr). exact (pt_cov _ _ _ P).
  - intros j c _ _. split; [reflexivity|discriminate].
  - intros c u U. destruct (Got c u U) as (L & ->). rewrite (rw_or _ _ _ _ _ _ _ Ro), (proj2 (Nat.ltb_lt _ _) L). exists []. rewrite app_nil_r. reflexivity.
  - intros c. destruct (nth_error cs c); auto.
  - intros l Wl. assert (Tl : tx_of (l_w l) r = Some (held_ r)) by (unfold tx_of; rewrite Wl, Cl; reflexivity). replace [NtEnd r (pred (asked_on cs r)) r 0 FDone None] with [NtEnd r (pred (asked_on (m_cs (o_px (l_w l))) r)) r (X.t_no (held_ r)) FDone None] by (rewrite Wl, Hs; reflexivity).
    apply (NsEnd l _ r r (held_ r)); [exact Tl|split; [rewrite Tl; reflexivity|unfold tx_of; cbn [by_ o_px]; rewrite after_at; reflexivity]| |exact (WhDone l r r (held_ r) false eq_refl)].
    unfold fate_of, as_one. rewrite Wl, Cl. cbn [by_ o_px]. rewrite after_at. reflexivity.
  - repeat constructor.
  - fold p' w' in Ew, Go. pose proof (good_rank _ _ _ _ _ _ One Two _ _ (rs_good _ _ _ R)) as Ra. pose proof (go_steady _ _ _ _ _ _ _ _ (rs_good _ _ _ R)) as St0.
    assert (Lu : Last_user w') by (rewrite <- Ew; exact (t_last _ _ _ _ _ _ Ts (fa_user _ _ _ (ra_fact _ _ _ Ra)))). assert (Fi : forall c, idle_b w' c = f c) by (intros c; exact (row_idle _ _ _ c Lu Ro')).
    assert (Ei : idles w' = filter f (seq 0 (len cs))) by (unfold idles; rewrite (rw_cs _ _ _ _ _ _ _ Ro'); exact (filter_ext _ _ Fi _)).
    assert (Fw : Few ca t') by (apply (few_row (S r) cs w' t' Ro' Cs' Ew St); rewrite Ei; exact Le).
    assert (Con : forall c, con_o w' c = con_o w c) by (intros c; unfold con_o; cbn [w' by_ o_px after m_cs p' X.p_cs]; now rewrite Hs).
    assert (Tu : Turns ca (g N) t' (fun _ => None)).
    { split; rewrite ?Ew, ?(rs_w _ _ _ R).
      - intros W k d _ (T & T'). exfalso. apply (row_on _ _ _ _ _ Ro') in T'. assert (Q : X.tx_on (tx_of w k) = Some d) by (apply (row_on _ _ _ _ _ Ro); lia). congruence.
      - intros W c I Q. exfalso. apply (ra_in _ _ _ Ra) in I as (Fr & _). rewrite (rs_w _ _ _ R) in Fr. pose proof (open_quit _ _ (proj1 Fr)) as Q'. cbn [quit] in Q, Q'. rewrite Con in Q. congruence.
      - intros W. destruct (wid_dec W (Px 0)) as [->|N0]; [|apply OuNone; exact (No W N0)]. destruct Oo as [->| ->]; [apply OuNone; exact Ou|]. apply (OuBack _ _ _ _ r r Ou).
        + rewrite Ew, (rs_w _ _ _ R). split; [apply (row_on _ _ _ _ _ Ro); lia|]. rewrite (row_tx _ _ _ _ Ro'). rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r r)), andb_false_r. reflexivity.
        + rewrite Ew. cbn [quit]. rewrite Con. unfold con_o. rewrite Hs, Ur. reflexivity. }
    specialize (Go _ Fw Tu). eexists. split; [split; [exact Go|exact Ro'| | |]; unfold more_; rewrite Hist.goes_last; cbn [then_ z_ord z_out]|].
    + rewrite (ord_queue _ _ St), Ew, Ei, Eo. unfold line_next. f_equal. exact (filter_ext _ _ Fi _).
    + reflexivity.
    + reflexivity.
    + intros m L. unfold more_, Hist.goes_on. now rewrite (proj2 (Nat.leb_le _ _) L).
Qed.
Lemma give_all g N w : At_r g N w 0 all_ [] None -> forall r, r <= 32 -> exists g' N' w', At_r g' N' w' r all_ (rev (seq 0 r)) None.
Proof.
  intros A r. induction r as [|r IH]; intros L; [eauto|]. destruct (IH ltac:(lia)) as (g1 & N1 & w1 & A1). pose proof (proj1 (Forall_forall _ _) count_back r ltac:(apply in_seq; lia)) as (Cb & Lb). cbv beta in Cb, Lb.
  assert (Ef : forall c, match nth_error all_ c with Some u => X.u_open u && negb ((c <? 33) && negb (c <? S r)) | None => false end = (c <? S r)).
  { intros c. destruct (nth_error all_ c) as [u|] eqn:U; [apply all_at in U as (Lc & ->); rewrite (proj2 (Nat.ltb_lt _ _) Lc); cbn [andb first_ X.u_open]; apply negb_involutive|]. apply nth_error_None in U. unfold all_ in U. rewrite repeat_length in U. symmetry. apply Nat.ltb_ge. lia. }
  assert (Ln : len all_ = 33) by apply repeat_length. destruct (give_back _ _ _ _ _ _ _ A1 ltac:(lia) (or_introl eq_refl) (or_introl eq_refl)) as (g2 & A2 & _).
  - rewrite Ln, (filter_ext _ _ Ef). exact Lb.
  - rewrite Ln, (next_by _ _ _ _ Ef), Cb in A2. eauto.
Qed.
(** *** Room is made *)
Lemma evict g N w l : At_r g N w 32 all_ (l ++ [0]) None -> len (l ++ [0]) = 32 -> let p' := X.P nw less_ (Some (held_ 32)) [(0, Some (32, 0))] in
  let f := fun c => match nth_error less_ c with Some u => X.u_open u && negb ((c <? 33) && negb (c <? 32)) | None => false end in
  exists g', At_r g' (S N) (by_ w 32 p') 32 less_ (line_next f (filter f (seq 0 33)) (l ++ [0])) (Some 32) /\ (forall m, m <= N -> g' m = g m).
Proof.
  intros [R Ro Eo Ou No] Le p' f. assert (Lr : 32 < 33) by lia. pose proof (rw_cs _ _ _ _ _ _ _ Ro) as Hs.
  assert (Cl : m_cl (o_px w) 32 = Cl nw (Some (held_ 32)) [(0, Some (32, 0))]) by exact (rw_cl _ _ _ _ _ _ _ Ro 32 Lr). set (w' := by_ w 32 p').
  assert (Ro' : Rw 32 less_ w').
  { split; cbn [w' by_ o_px o_or o_ev].
    - intros k L. destruct (Nat.eq_dec k 32) as [->|N0]; [rewrite after_at; reflexivity|]. rewrite after_off by exact N0. exact (rw_cl _ _ _ _ _ _ _ Ro k L).
    - reflexivity.
    - exact (rw_or _ _ _ _ _ _ _ Ro).
    - exact (rw_ev _ _ _ _ _ _ _ Ro).
    - intros k L. destruct (rw_rest _ _ _ _ _ _ _ Ro k L) as (A & B). split; [exact A|]. cbn [w' by_ o_px]. rewrite after_off by lia. exact B. }
  assert (Tx : forall k, tx_of w' k = tx_of w k) by (intros k; now rewrite (row_tx _ _ _ k Ro), (row_tx _ _ _ k Ro')).
  assert (Con : forall c, c <> 0 -> con_o w' c = con_o w c) by (intros [|c] N0; [contradiction|]; unfold con_o; cbn [w' by_ o_px after m_cs p' X.p_cs]; now rewrite Hs).
  destruct (pool_turn g N w 32 nw (Some (held_ 32)) [(0, Some (32, 0))] all_ less_ (Some (held_ 32)) [] R Lr Cl Hs) as (t' & Ts & Ew & St & Go).
  - exact (X.PIdle cdp zsb nw all_ [(0, Some (32, 0))] (Some (held_ 32)) 0 first_ ltac:(discriminate) eq_refl).
  - exact (pt_whole _ _ _ P).
  - rewrite (rw_ev _ _ _ _ _ _ _ Ro 32 Lr). exact (pt_cov _ _ _ P).
  - intros j c Nj T. apply (row_on _ _ _ _ _ Ro) in T. lia.
  - intros c u U. apply all_at in U as (L & ->). rewrite (rw_or _ _ _ _ _ _ _ Ro), (proj2 (Nat.ltb_lt _ _) L). exists []. rewrite app_nil_r. reflexivity.
  - intros [|c]; [split; reflexivity|]. change (nth_error all_ (S c)) with (nth_error less_ (S c)). destruct (nth_error less_ (S c)); auto.
  - intros l0 Wl. apply NsNone; rewrite Wl.
    + intros k c (T & T'). fold p' w' in T'. rewrite Tx in T'. congruence.
    + intros i (T & T'). fold p' w' in T'. rewrite (gone_of i w w') in T'; [congruence| |reflexivity]. intros k. unfold side_o. cbn [w' by_ o_px]. destruct (Nat.eq_dec k 32) as [->|N0]; [rewrite after_at, Cl; reflexivity|now rewrite after_off by exact N0].
  - constructor.
  - fold p' w' in Ew, Go. pose proof (good_rank _ _ _ _ _ _ One Two _ _ (rs_good _ _ _ R)) as Ra. pose proof (go_steady _ _ _ _ _ _ _ _ (rs_good _ _ _ R)) as St0. pose proof (go_zero _ _ _ _ _ _ _ _ (rs_good _ _ _ R)) as (_ & Zc & _).
    assert (Lu : Last_user w') by (rewrite <- Ew; exact (t_last _ _ _ _ _ _ Ts (fa_user _ _ _ (ra_fact _ _ _ Ra)))). assert (Fi : forall c, idle_b w' c = f c) by (intros c; exact (row_idle _ _ _ c Lu Ro')).
    assert (Ln : len less_ = 33) by reflexivity. assert (Ei : idles w' = filter f (seq 0 33)) by (unfold idles; rewrite (rw_cs _ _ _ _ _ _ _ Ro'), Ln; exact (filter_ext _ _ Fi _)).
    assert (Fw : Few ca t') by (apply (few_row 32 less_ w' t' Ro' (or_intror eq_refl) Ew St); rewrite Ei; apply Nat.leb_le; vm_compute; reflexivity).
    set (o' := fun W => if wid_eqb W (Px 0) then Some 32 else None). assert (O0 : o' (Px 0) = Some 32) by (unfold o'; now rewrite (proj2 (wid_is _ _) eq_refl)).
    assert (On : forall W, W <> Px 0 -> o' W = None) by (intros W N0; unfold o'; destruct (wid_eqb W (Px 0)) eqn:Q; [apply wid_is in Q; contradiction|reflexivity]).
    assert (T32 : X.tx_on (tx_of w 32) = Some 32) by (apply (row_on _ _ _ _ _ Ro); lia).
    assert (Tu : Turns ca (g N) t' o').
    { split; rewrite ?Ew, ?(rs_w _ _ _ R).
      - intros W k d _ (T & T'). rewrite Tx in T'. congruence.
      - intros W c I Q. destruct (wid_dec W (Px 0)) as [->|N0]; [|rewrite (other_line _ _ _ W Ra St0 N0) in I; destruct I]. destruct (Nat.eq_dec c 0) as [->|Nc]; [exact (CzRoom _ _ _ _ l 32 Eo Ou O0)|].
        exfalso. apply (ra_in _ _ _ Ra) in I as (Fr & _). rewrite (rs_w _ _ _ R) in Fr. pose proof (open_quit _ _ (proj1 Fr)) as Q'. cbn [quit] in Q, Q'. rewrite (Con c Nc) in Q. congruence.
      - intros W. destruct (wid_dec W (Px 0)) as [->|N0]; [|rewrite (On W N0); apply OuNone; exact (No W N0)]. rewrite O0. apply (OuEvict _ _ _ _ l 0 32 Ou (rs_run _ _ _ R) Eo); [rewrite Eo, Rm; exact Le|rewrite Ew; reflexivity|].
        assert (Hm : t_own (z_t (g N)) 32 = Some (Px 0)). { pose proof (ho_tx _ (td_home _ (sy_tidy _ St0)) 32 32) as Q. change (t_w (z_t (g N))) with (z_w (g N)) in Q. rewrite (rs_w _ _ _ R) in Q. destruct (Q T32) as (_ & Q1). rewrite <- Q1. exact (rs_acc _ _ _ R 32 Lr). }
        split.
        + exists 32, (held_ 32). split; [exact (rs_acc _ _ _ R 32 Lr)|]. change (t_w (r_t (z_c (g N)))) with (z_w (g N)). rewrite (rs_w _ _ _ R), (row_tx _ _ _ 32 Ro). repeat split.
        + change (t_w (r_t (z_c (g N)))) with (z_w (g N)). rewrite (rs_w _ _ _ R). unfold asks. rewrite Hs. exact Two'.
        + destruct (fa_born _ _ _ (ra_fact _ _ _ Ra) (Up 32) Front (Px 0) Hm) as (b & B & _). exists b. split; [exact B|]. change (r_t (z_c (g N))) with (z_t (g N)). rewrite Zc. lia. }
    specialize (Go _ Fw Tu). eexists. split; [split; [exact Go|exact Ro'| | |]; unfold more_; rewrite Hist.goes_last; cbn [then_ z_ord z_out]|].
    + rewrite (ord_queue _ _ St), Ew, Ei, Eo. unfold line_next. f_equal. exact (filter_ext _ _ Fi _).
    + exact O0.
    + exact On.
    + intros m L. unfold more_, Hist.goes_on. now rewrite (proj2 (Nat.leb_le _ _) L).
Qed.
(** *** All of it *)
Lemma row_calm w cs r : Rw r cs w -> cs = all_ -> Calm w.
Proof.
  intros R ->. apply calm_by.
  - intros j. destruct (Nat.lt_ge_cases j 33) as [L|L]; [rewrite (rw_ev _ _ _ _ _ _ _ R j L); reflexivity|rewrite (proj1 (rw_rest _ _ _ _ _ _ _ R j L)); reflexivity].
  - intros j. unfold side_o. destruct (Nat.lt_ge_cases j 33) as [L|L]; [rewrite (rw_cl _ _ _ _ _ _ _ R j L); cbn [q_n]; rewrite (pt_ctl _ _ _ P); split; reflexivity|rewrite (proj2 (rw_rest _ _ _ _ _ _ _ R j L)); split; reflexivity].
  - intros c. rewrite (rw_or _ _ _ _ _ _ _ R). destruct (c <? 33); split; reflexivity.
  - intros c u U (O & _). unfold con_o in U. rewrite (rw_cs _ _ _ _ _ _ _ R) in U. apply all_at in U as (_ & ->). discriminate O.
Qed.
Lemma rest_first h M : hist h M -> Rw 0 all_ (h M) -> exists g N, At_r g N (h M) 0 all_ [] None.
Proof.
  intros H R. set (w := h M) in *. destruct (lift_end _ _ _ _ _ _ H (row_calm _ _ _ R eq_refl)) as (g0 & N0 & G0 & E0 & C0 & Sa0 & Nf). fold w in E0.
  assert (Op : forall c u, con_o w c = Some u -> c < 33 /\ u = first_) by (intros c u U; unfold con_o in U; rewrite (rw_cs _ _ _ _ _ _ _ R) in U; exact (all_at c u U)).
  assert (To : forall i s, told (g0 N0) i s = None).
  { intros i s. destruct (told_case (g0 N0) i s) as [T|T]; [exact T|exfalso]. destruct (cl_told _ C0 _ _ T) as [Tf|(c & -> & -> & Q & _)]; [exact (Nf _ _ Tf)|]. rewrite E0 in Q. cbn [quit] in Q. destruct (con_o w c) as [u|] eqn:U; [|discriminate Q]. destruct (Op c u U) as (_ & ->). discriminate Q. }
  assert (As : forall d, con_o w d <> None -> asks w d = 1 /\ exists k, X.tx_on (tx_of w k) = Some d).
  { intros d D. destruct (con_o w d) as [u|] eqn:U; [|contradiction]. destruct (Op d u U) as (L & ->). split; [unfold asks, asked_on; unfold con_o in U; rewrite U; reflexivity|]. exists d. apply (row_on _ _ _ _ _ R). lia. }
  assert (Nh : forall n, n <= N0 -> forall d, con_o (l_w (g0 n)) d <> None -> asks (l_w (g0 n)) d = 1 /\ exists k, X.tx_on (tx_of (l_w (g0 n)) k) = Some d) by (apply (none_free g0 N0 G0); rewrite E0; exact As).
  assert (Ni : forall n, n <= N0 -> forall c, ~ Free (l_w (g0 n)) c).
  { intros n L c ((u & U & _) & F). destruct (Nh n L c ltac:(congruence)) as (_ & k & T). exact (F k T). }
  assert (Nb : forall n, n <= N0 -> forall c, idle_b (l_w (g0 n)) c = false).
  { intros n L c. destruct (idle_b (l_w (g0 n)) c) eqn:Q; [|reflexivity]. exfalso. unfold idle_b in Q. destruct (con_o (l_w (g0 n)) c) as [u|] eqn:U; [|discriminate Q]. destruct (Nh n L c ltac:(congruence)) as (_ & k & T). rewrite (user_has _ k c (un_last _ _ _ _ (under_all _ _ _ _ _ _ n G0 L)) T), andb_false_r in Q. discriminate Q. }
  assert (Nq : forall n, n <= N0 -> queue (fun m => l_w (g0 m)) n = []).
  { intros n L. destruct (queue (fun m => l_w (g0 m)) n) as [|c q] eqn:Q; [reflexivity|]. exfalso. assert (I : In c (queue (fun m => l_w (g0 m)) n)) by (rewrite Q; now left). apply queue_exact in I; [cbv beta in I; rewrite (Nb n L) in I; discriminate I|]. destruct (Hist.hi_start _ _ _ _ G0) as [[_ B _] _ _ _ _ _]. now rewrite B. }
  assert (Kp : forall i, kepts (back (l_w (g0 N0)) i) <= 1).
  { intros i. rewrite E0. destruct i as [k|c]; cbn [back]; [unfold side_o|rewrite (rw_or _ _ _ _ _ _ _ R); destruct (c <? 33); [exact Ko|cbn; lia]]. destruct (Nat.lt_ge_cases k 33) as [L|L]; [rewrite (rw_cl _ _ _ _ _ _ _ R k L); exact Kn|rewrite (proj2 (rw_rest _ _ _ _ _ _ _ R k L)); cbn; lia]. }
  destruct (line_enters ca ph rfc cdp cdr hostb One Two L5 g0 N0 G0) as (g & N & e & Pa).
  - intros n L. rewrite (Nq n ltac:(lia)). split; [|intros c []]. intros k d (T & T'). destruct (con_o (l_w (g0 n)) d) as [u|] eqn:U; [|reflexivity]. exfalso. destruct (Nh n ltac:(lia) d ltac:(congruence)) as (A1 & j & Tj).
    destruct (line_silent _ _ _ _ _ _ (Hist.hi_step _ _ _ _ G0 n L)) as [Ew|(_ & _ & _ & Q)]; [rewrite Ew in T'; congruence|]. destruct (lent_all _ _ _ _ _ _ d Q) as [_ _ Ho|_ [B|B] _ _]; [apply Ho in T'; congruence|congruence|exact (Ni n ltac:(lia) d B)].
  - intros n L. destruct (counts_last ca rfc cdp cdr hostb One Two L5 g0 N0 G0) with (n := n) as (A & B); [intros i; left; specialize (Kp i); lia| |exact L|].
    + intros d. left. rewrite E0. destruct (con_o w d) as [u|] eqn:U; [rewrite (proj1 (As d ltac:(congruence))); exact Two'|]. unfold asks, asked_on. unfold con_o in U. rewrite U. exact Two.
    + split; [exact A|]. split; [exact B|]. unfold idles. rewrite (filter_no _ _ (fun c _ => Nb n L c)). cbn. lia.
  - pose proof (pc_good _ _ _ _ _ _ _ _ _ _ _ Pa) as Gd. destruct (pc_is _ _ _ _ _ _ _ _ _ _ _ Pa N (le_n N)) as (_ & El & S1 & _ & Eo & Oo). rewrite (pc_end _ _ _ _ _ _ _ _ _ _ _ Pa) in El, Eo. rewrite (Nq N0 (le_n N0)) in Eo.
    pose proof (cap_under _ _ _ _ _ _ _ _ (cache_under _ _ _ _ _ _ _ _ (go_hist _ _ _ _ _ _ _ _ Gd))) as Th. assert (Ew : z_w (g N) = w) by (unfold z_w, t_w; rewrite El; exact E0).
    assert (Ac : forall k, k < 33 -> t_acc (z_t (g N)) (Dn k) = Some (Px 0)).
    { intros k L. destruct (sy_acc _ S1 (Dn k)) as [Q|Q]; [|exact Q]. exfalso. pose proof (unaccepted _ _ _ _ _ _ N (Dn k) Th (le_n N) Q) as B. cbv beta in B. change (t_w (r_t (z_c (g N)))) with (z_w (g N)) in B. rewrite Ew in B. cbn [back] in B. unfold side_o in B. rewrite (rw_cl _ _ _ _ _ _ _ R k L) in B. cbn [q_n] in B. apply (pt_cur _ _ _ P). rewrite B. reflexivity. }
    exists g, N. split; [|exact R|exact Eo|apply Oo|intros W _; apply Oo]. split; [exact Gd|exact Ew| | | | |exact Ac].
    + intros i s. rewrite El. exact (To i s).
    + intros i s. rewrite El, <- E0. exact (fi_read _ (cl_fit _ C0) i s).
    + intros k. rewrite El. exact (Sa0 k).
    + destruct (sy_ph _ S1 (Dn 0)) as [Q|Q]; [|exact Q]. exfalso. exact (td_off _ (sy_tidy _ S1) _ Q (Slot (Dn 0) Back false) (Ac 0 ltac:(lia))).
Qed.
End ROWS.
End REST.
Definition QReach (ca : caps) (q : qworld) : Prop := exists h M, qhist ca ph rfc cdp cdr hostb h M /\ h M = q.
(** With the defaults: the queue is full, the last of it is closed, and what is
    given back is its head.  These are steps [n], [S n] and [S (S n)] of one
    execution. *)
Theorem full_cache : exists h n, qhist dcaps ph rfc cdp cdr hostb h (S (S n)) /\
  (* 32 in the queue, and client 32 has its response *)
  (z_ord (h n) (Px 0) = rev (seq 0 32) /\ len (z_ord (h n) (Px 0)) = cu_room dcaps /\ z_out (h n) (Px 0) = None /\ X.tx_on (tx_of (z_w (h n)) 32) = Some 32 /\ s_resp (side_o (z_w (h n)) 32) = [e1] /\ quit (z_w (h n)) (Up 0) Front = false) /\
  (* number 0 goes; no client and no origin is touched *)
  (z_ord (h (S n)) (Px 0) = rev (seq 1 31) /\ z_out (h (S n)) (Px 0) = Some 32 /\ quit (z_w (h (S n))) (Up 0) Front = true /\ (forall k, side_o (z_w (h (S n))) k = side_o (z_w (h n)) k) /\ o_or (z_w (h (S n))) = o_or (z_w (h n))) /\
  (* number 32 is the head *)
  (z_ord (h (S (S n))) (Px 0) = rev (seq 1 32) /\ z_out (h (S (S n))) (Px 0) = None /\ tx_of (z_w (h (S (S n)))) 32 = None /\ quit (z_w (h (S (S n)))) (Up 0) Front = true /\ s_resp (side_o (z_w (h (S (S n)))) 0) = [e1]).
Proof.
  destruct crowd as (nw & k1 & G & P & Cr). destruct (Cr 33) as (h0 & M0 & H0 & R0). assert (O1 : 1 < cp_req dcaps - 1) by (cbn; lia). assert (O2 : 1 < cu_req dcaps) by (cbn; lia). assert (L5 : 5 <= c_drain dcaps) by (cbn; lia).
  assert (Kn : kepts nw <= 1). { pose proof (lived_kept _ (lived_all ro lv h0 M0 M0 (Dn 0) H0 (le_n _))) as Q. cbn [back] in Q. unfold side_o in Q. rewrite (rw_cl _ _ _ _ _ _ _ R0 0 ltac:(lia)) in Q. cbn [q_n] in Q. rewrite (pt_lives _ _ _ P) in Q. exact Q. }
  assert (Ko : kepts (kept_or k1 G) <= 1). { pose proof (lived_kept _ (lived_all ro lv h0 M0 M0 (Up 0) H0 (le_n _))) as Q. cbn [back] in Q. rewrite (rw_or _ _ _ _ _ _ _ R0 0) in Q. exact Q. }
  destruct (rest_first dcaps one_d two_d L5 O1 O2 eq_refl nw k1 G P Kn Ko h0 M0 H0 R0) as (g0 & N0 & A0). destruct (give_all dcaps one_d two_d L5 O1 O2 eq_refl nw k1 G P Kn Ko g0 N0 _ A0 32 (le_n 32)) as (g & n & w & A).
  change (rev (seq 0 32)) with (rev (seq 1 31) ++ [0]) in A. destruct (evict dcaps one_d two_d L5 O1 O2 eq_refl nw k1 G P Kn Ko g n w _ A eq_refl) as (g1 & A1 & Q1). match type of A1 with At_r _ _ _ _ _ _ _ _ _ ?x _ => change x with (rev (seq 1 31)) in A1 end.
  assert (L32 : 0 < 32) by lia. destruct (give_back dcaps one_d two_d L5 O1 O2 eq_refl nw k1 G P Kn Ko g1 (S n) _ 32 less_ _ _ A1 ltac:(lia) (or_intror (conj eq_refl L32)) (or_intror eq_refl)) as (g2 & A2 & Q2); [apply Nat.leb_le; vm_compute; reflexivity|]. match type of A2 with At_r _ _ _ _ _ _ _ _ _ ?x _ => change x with (rev (seq 1 32)) in A2 end.
  exists g2, n. rewrite (Q2 (S n) (le_n _)), (Q2 n ltac:(lia)), (Q1 n (le_n _)). destruct A as [B1 B2 B3 B4 _], A1 as [C1 C2 C3 C4 _], A2 as [D1 D2 D3 D4 _]. split; [exact (go_hist _ _ _ _ _ _ _ _ (rs_good _ _ _ _ D1))|]. rewrite (rs_w _ _ _ _ B1), (rs_w _ _ _ _ C1), (rs_w _ _ _ _ D1).
  split; [|split]; [split; [exact B3|]; split; [rewrite B3; reflexivity|]; split; [exact B4|]|split; [exact C3|]; split; [exact C4|]|split; [exact D3|]; split; [exact D4|]].
  - split; [now rewrite (row_tx _ _ _ _ _ _ _ B2)|]. split; [unfold side_o; rewrite (rw_cl _ _ _ _ _ _ _ B2 32 ltac:(lia)); exact (pt_resp _ _ _ P)|]. cbn [quit]. unfold con_o. rewrite (rw_cs _ _ _ _ _ _ _ B2). reflexivity.
  - split; [cbn [quit]; unfold con_o; rewrite (rw_cs _ _ _ _ _ _ _ C2); reflexivity|]. split; [|reflexivity]. intros k. unfold side_o. cbn [by_ o_px]. destruct (Nat.eq_dec k 32) as [->|N]; [rewrite after_at, (rw_cl _ _ _ _ _ _ _ B2 32 ltac:(lia)); reflexivity|now rewrite after_off by exact N].
  - split; [now rewrite (row_tx _ _ _ _ _ _ _ D2)|]. split; [cbn [quit]; unfold con_o; rewrite (rw_cs _ _ _ _ _ _ _ D2); reflexivity|]. unfold side_o. rewrite (rw_cl _ _ _ _ _ _ _ D2 0 ltac:(lia)). exact (pt_resp _ _ _ P).
Qed.
End WIT.
