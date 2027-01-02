(** * DELTA-D2-B (file TryTwo): one execution with requests that are tried
      twice (D2-19)

    It begins with the first exchange of [RefuseTwo]: client 0 has its answer,
    and connection 0 to the origin is open and free.  Then, in
    [OuterWorld.phist_o], with clients that read by the rules of RFC 9112:
    - client 2 stops in the middle of a body in chunks, and client 3 is refused
      with 413 for a chunk of 2 MiB; nothing of either is ever sent on;
    - client 1 sends a HEAD.  nginx lends it connection 0 and writes the whole
      request there.  Then that connection fails for nginx before any octet of
      a response.  It was from the cache, so nginx connects again (connection
      1) and will write the same request there;
    - only now the origin of connection 0 reads what had come: the attempt that
      was given up is read whole by one origin.  Then the one of connection 1
      reads the other attempt, and answers.  Client 1 has this answer;
    - client 4 sends a POST.  nginx lends it connection 1, which fails before
      an octet of this request is written.  So it may be tried again, though it
      is a POST: on connection 2 it is written whole.  No origin has it so far,
      and the attempt is running.

    [retry_beside] says of it what [TryBook] and [TryFacts] say of every
    execution: which attempts there are, how each ended, what of each was
    written, had come and was read, and which one the answer is from.  The ends
    are not read from the steps.  They follow from the last state by the
    general theorems.

    This execution is kept as a regression: one request of the client, two
    attempts, two whole reads by origins, one response.

    The topology is that of the default baseline, with one address of the
    origin.  The octets are chosen, the steps are those of the model; no
    program was run.  No axiom. *)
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
From IVPair Require Import Near PoolView PoolLoans PoolWorld WholeWit PoolTwo PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld OuterFacts OuterSides.
From IVPair Require ClientRun RefuseTwo ChunkTwo OuterTwo TryRule TryConn TryBook TryFacts.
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
Module RT := IVPair.RefuseTwo.
Module C2 := IVPair.ChunkTwo.
Module O2 := IVPair.OuterTwo.
Module TB := IVPair.TryBook.
Module TF := IVPair.TryFacts.

(** ** The same request behind itself, at the origin *)
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|split; [intros ? ?; discriminate|vm_compute; first [exact Logic.I|discriminate]]|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac shown := do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity].
Local Ltac fin_read := [> vm_compute; reflexivity
  | do 2 eexists; split; [reflexivity|]; split; [split; vm_compute; try reflexivity; repeat split; discriminate|]; split; [vm_compute; discriminate|vm_compute; reflexivity]
  | vm_compute; reflexivity | eexists; vm_compute; reflexivity | split; vm_compute; reflexivity | eexists; split; [shown|vm_compute; reflexivity] | shown | vm_compute; reflexivity ].
Local Ltac prh := step (eapply SEmpty; vm_compute; reflexivity); step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]); norm; apply Q0.
Local Ltac whole_head := do 5 eexists; split; [reflexivity|]; split; [vm_compute; reflexivity|]; cbv zeta; split; [exact Logic.I|]; split; [exact Logic.I|]; norm; apply Q0.
Definition kagain : SE.kept := Eval vm_compute in SE.mkKept (um1 ++ um1) (len (um1 ++ um1)) (-1) (SH.mkHand (um1 ++ um1) (len (um1 ++ um1)) [] SI.new_request).
Lemma u_again : exists m0 s1, Read1 (more_in um1 ur1) (um1 ++ ur1) (-1) (zlen um1 + zlen ur1) (zlen um1 + zlen ur1) lhead mhead uhosts kagain m0 s1.
Proof.
  do 2 eexists. split.
  { unfold more_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. prh. }
  { whole_head. }
  all: fin_read.
Qed.

(** ** A body that is refused with 413 *)
(** [OuterSides.large_side], with what nginx is at then. *)
Lemma large_quiet K0 L0 : exists a b, csides (coded K0 L0) s0 a /\ NB.chunk (coded K0 L0) a b /\ Refused_at a b 413 klarge zlarge /\ k_gone (s_ctl b) = false /\ k_ling (s_ctl b) = false /\ s_shut b = false.
Proof.
  destruct (to_body K0 L0 zlarge 54 cls Processed (head_two _ (or_intror (or_introl eq_refl)))) as (m0 & q & tr & _ & _ & _ & _ & R). destruct large_call as (k & q1 & E).
  pose proof (NB.CutLarge Processed (stands m0) klarge k q1 2097152 eq_refl E ltac:(vm_compute; reflexivity)) as Rf.
  do 2 eexists. split; [exact R|]. split; [exact (NB.CRefuse (coded K0 L0) klarge _ 413 q cls tr false [] false true (start_in [] zlarge fresh0) m0 zlarge None [] zlarge [] false (catch Processed) [] [] [] Rf (work_in _))|]. split; [|repeat split].
  split; [|eexists; split; reflexivity|split; reflexivity|split; reflexivity|reflexivity|near].
  do 5 eexists. split; [reflexivity|]. do 4 (split; [reflexivity|]). split; [exact Rf|]. repeat split.
Qed.

(** ** One client at work, with all connections *)
Local Abbreviation Kp := (fun x => x = ck1 \/ x = ck2).
Local Abbreviation Lp := (fun _ : SE.copied => False).
Section GO.
Variables (rd : nat -> reading) (w0 : oworld) (K : nat).
Hypothesis T0 : forall j, j <> K -> q_tx (m_cl (o_px w0) j) = None.
Local Abbreviation Step := (pstep_o rd cdp cdr hostb).
Record Stage (w : oworld) (ev : list xdo) (q : cl) (cs : list X.uconn) (os : nat -> st) (wh : nat -> list nat) : Prop := mkStage {
  sg_ev : o_ev w K = ev; sg_cl : m_cl (o_px w) K = q; sg_cs : m_cs (o_px w) = cs; sg_or : forall c, o_or w c = os c; sg_who : forall c, m_who (o_px w) c = wh c;
  sg_rest : forall j, j <> K -> o_ev w j = o_ev w0 j /\ m_cl (o_px w) j = m_cl (o_px w0) j }.
Lemma stage_or w ev q cs os os' wh : Stage w ev q cs os wh -> (forall c, os c = os' c) -> Stage w ev q cs os' wh.
Proof. intros [A B C D E F] H. split; auto. intros c. now rewrite D. Qed.
Definition Lines (cs : list X.uconn) (os : nat -> st) : Prop := forall c u, nth_error cs c = Some u -> exists z, octz (s_wire (os c)) = X.u_got u ++ z.
Lemma go_px w ev n tx sr cs os wh p' : Stage w ev (Cl n tx sr) cs os wh -> Y.pbody cdp zsb (X.P n cs tx sr) p' -> covers_down (X.p_n p') (sent ev) -> Lines (X.p_cs p') os ->
  exists w', star Step w w' /\ Stage w' ev (Cl (X.p_n p') (X.p_tx p') (X.p_src p')) (X.p_cs p') os (fun c => wh c ++ repeat K (asked_on (X.p_cs p') c - asked_on cs c)).
Proof.
  intros [A B C D E F] S Cv L. exists (OWorld (o_ev w) (after (o_px w) K p') (o_or w)). split.
  - apply star_one. apply (OwPool rd cdp cdr hostb w K p').
    + unfold as_one. rewrite B, C. exact S.
    + intros j c N T. rewrite (proj2 (F j N)), (T0 j N) in T. discriminate T.
    + rewrite A. exact Cv.
    + intros c u U. rewrite D. exact (L c u U).
  - split; cbn [o_ev o_px o_or]; auto.
    + apply after_at.
    + intros c. cbn [after m_who]. now rewrite E, C.
    + intros j N. rewrite after_off by exact N. exact (F j N).
Qed.
(** A step of the older proxy, when the request was read whole. *)
Lemma go_old w ev n tx sr cs os wh p' : Stage w ev (Cl n tx sr) cs os wh -> X.pstep cdp zsb (X.P n cs tx sr) p' -> CX.ReadWhole n -> covers_down (X.p_n p') (sent ev) -> Lines (X.p_cs p') os ->
  exists w', star Step w w' /\ Stage w' ev (Cl (X.p_n p') (X.p_tx p') (X.p_src p')) (X.p_cs p') os (fun c => wh c ++ repeat K (asked_on (X.p_cs p') c - asked_on cs c)).
Proof. intros G S Wh. exact (go_px _ _ _ _ _ _ _ _ _ G (CX.whole_old Kp Lp _ p' S Wh)). Qed.
Lemma stage_who w ev q cs os wh wh' : Stage w ev q cs os wh -> (forall c, wh c = wh' c) -> Stage w ev q cs os wh'.
Proof. intros [A B C D E F] H. split; auto. intros c. now rewrite E. Qed.
Lemma go_sides w ev a b tx sr cs os wh : Stage w ev (Cl a tx sr) cs os wh -> zs2 ck1 ck2 a b -> covers_down b (sent ev) -> Lines cs os -> exists w', star Step w w' /\ Stage w' ev (Cl b tx sr) cs os wh.
Proof.
  intros G Z Cv L. induction Z as [|b d _ IH S]; [exists w; split; [apply star_refl|exact G]|]. destruct (IH (covers_less _ _ _ _ S Cv)) as (v & Sv & Gv).
  destruct (go_px v ev b tx sr cs os wh (X.P d cs tx sr) Gv) as (v' & S' & G'); [|exact Cv|exact L|].
  - exact (Y.YOld _ _ _ _ (DMNgxProxy.NgxProxyWide.WBase _ _ _ _ (X.PSide _ _ _ _ _ _ _ S) (fun _ => CX.side_not_headed _ _ _ S)) (side_resp _ _ _ S)).
  - exists v'. split; [exact (star_app _ _ _ _ Sv S')|]. refine (stage_who _ _ _ _ _ _ _ G' _). intros c. cbn [X.p_cs]. rewrite Nat.sub_diag. apply app_nil_r.
Qed.
Lemma go_or w ev q cs os wh c u o' : Stage w ev q cs os wh -> nth_error cs c = Some u -> NB.body_step cdr (os c) o' -> covers_down o' (X.u_wire u) -> exists w', star Step w w' /\ Stage w' ev q cs (put c o' os) wh.
Proof.
  intros [A B C D E F] U S Cv. exists (OWorld (o_ev w) (o_px w) (put c o' (o_or w))). split.
  - apply star_one. apply (OwOrigin rd cdp cdr hostb w c u o'); [rewrite C; exact U|rewrite D; exact S|]. exists (X.u_wire u). split; [apply starts_refl|exact Cv].
  - split; cbn [o_ev o_px o_or]; auto. intros i. destruct (Nat.eq_dec i c) as [->|N]; [now rewrite !put_at|now rewrite !put_off].
Qed.
Lemma go_ors w ev q cs os wh c u a b : Stage w ev q cs os wh -> nth_error cs c = Some u -> os c = a -> zs2 uk1 uk2 a b -> covers_down b (X.u_wire u) -> exists w', star Step w w' /\ Stage w' ev q cs (put c b os) wh.
Proof.
  intros G U Ea Z. induction Z as [|b d _ IH S]; intros Cv.
  - exists w. split; [apply star_refl|]. refine (stage_or _ _ _ _ _ _ _ G _). intros i. destruct (Nat.eq_dec i c) as [->|N]; [now rewrite put_at|now rewrite put_off].
  - destruct (IH (covers_less _ _ _ _ S Cv)) as (v & Sv & Gv). destruct (go_or v ev q cs (put c b os) wh c u d Gv U) as (v' & S' & G'); [rewrite put_at; exact (side_body _ _ _ S)|exact Cv|].
    exists v'. split; [exact (star_app _ _ _ _ Sv S')|]. refine (stage_or _ _ _ _ _ _ _ G' _). intros i. destruct (Nat.eq_dec i c) as [->|N]; [now rewrite !put_at|now rewrite !put_off].
Qed.
Lemma go_cl w ev n tx sr cs os wh e : Stage w ev (Cl n tx sr) cs os wh -> Can (s_wire n) (s_shut n = true) ev e -> rd K ev e -> exists w', star Step w w' /\ Stage w' (ev ++ [e]) (Cl n tx sr) cs os wh.
Proof.
  intros [A B C D E F] Cn R. exists (OWorld (put K (ev ++ [e]) (o_ev w)) (o_px w) (o_or w)). split.
  - apply star_one. apply (OwClient rd cdp cdr hostb w K e); [unfold side_o; rewrite B, A; exact Cn|rewrite A; exact R|rewrite A; apply put_at|intros j N; exact (put_off _ _ _ _ N)].
  - split; cbn [o_ev o_px o_or]; auto; [apply put_at|]. intros j N. rewrite put_off by exact N. exact (F j N).
Qed.
End GO.

(** nginx toward a client, or an origin, that has found no end, does not
    linger and has not closed. *)
Definition Open_ctl (n : st) : Prop := k_gone (s_ctl n) = false /\ k_ling (s_ctl n) = false /\ s_shut n = false.

(** ** The clients *)
Definition xhead : list xdo := [ExMeans 0 cl1 (Some rq1); ExSends cl1].
Definition xhead' : list xdo := (xhead ++ [ExGets wdown]) ++ [ExUses (Some 0) (Some rs1) 0 n1 true MSend].
Definition xpost : list xdo := [ExMeans 0 cl2 (Some rq2); ExSends cl2].
Definition xhalf : list xdo := [ExSends C2.chalf].
Definition a_again : X.att := X.Att 0 (len up1) up1.
Definition a_post : X.att := X.Att 0 (len up1) up2.
(** Connection 0: two requests whole, and one response.  Connection 1: one of
    each, and a request of which nothing was written.  Connection 2: a request
    whole, and no response. *)
Definition conn0 : X.uconn := X.Uc (octz wdown) n1 (up1 ++ up1) false [a1; a_again] [rd1].
Definition conn1 : X.uconn := X.Uc (octz wdown) n1 up1 false [a1; a_post] [rd1].
Definition conn2 : X.uconn := X.Uc [] 0 up2 true [X.Att 0 0 up2] [].

Lemma whole_of_read a W cl p0 p l mt ls x m0 s1 : Read1 a W cl p0 p l mt ls x m0 s1 -> whole s1.
Proof. intros R. destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ R) as (ou & En). do 3 eexists. exact En. Qed.

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Local Abbreviation hist := (phist_o rfc cdp cdr hostb).
Local Abbreviation Star := (star (pstep_o rfc cdp cdr hostb)).

(** ** Before client 1 *)
Record Ready (w : oworld) (oa : st) : Prop := mkReady {
  ry_cs : m_cs (o_px w) = [first_]; ry_or : forall c, o_or w c = match c with 0 => oa | _ => s0 end; ry_who : forall c, m_who (o_px w) c = match c with 0 => [0] | _ => [] end;
  ry_tx : forall k, q_tx (m_cl (o_px w) k) = None; ry_sent : Sendable hostb (o_px w) }.
Lemma begin_here : exists h M oa l G, hist h M /\ Ready (h M) oa /\ oa = N None (Some uk1) [] false ur1 wdown false c0 [l] [OutEv 0 true wdown Whole] G /\ lost G = 0%Z /\ (forall k, k <> 0 -> Fresh (h M) k) /\ seen (o_ev (h M) 0) = EOpen.
Proof.
  destruct (RT.first_done ro lv) as (h0 & n0 & A & o & H0 & F0). pose proof (phist_chunks _ _ _ _ _ _ H0) as Hc. pose proof (basic_chunks _ _ _ _ _ _ n0 Hc (le_n _)) as Bc. destruct (strict_outer _ _ _ _ _ _ Hc) as (H & _).
  destruct (RT.fi_or _ _ _ F0) as (Eo & l & G & Oa & Lo). exists (fun n => lift (h0 n)), n0, o, l, G. split; [exact H|]. split; [|split; [exact Oa|split; [exact Lo|split]]].
  - split; cbn [lift o_ev o_px o_or].
    + exact (RT.fi_cs _ _ _ F0).
    + intros [|c]; [exact Eo|]. apply (bo_none _ _ _ _ (bc_base _ _ _ _ Bc)). rewrite (RT.fi_cs _ _ _ F0). destruct c; reflexivity.
    + intros [|c]; [exact (RT.fi_who _ _ _ F0)|]. pose proof (po_who _ _ (body_all _ _ _ (bc_px _ _ _ _ Bc)) (S c)) as Q. unfold asked_on in Q. rewrite (RT.fi_cs _ _ _ F0) in Q. cbn [nth_error] in Q. replace (nth_error [] c) with (@None X.uconn) in Q by (destruct c; reflexivity). destruct (m_who (w_px (h0 n0)) (S c)); [reflexivity|discriminate Q].
    + intros [|k]; [rewrite (RT.fi_px _ _ _ F0); exact (proj1 (proj2 (proj2 (RT.fi_side _ _ _ F0))))|]. rewrite (proj2 (proj2 (RT.fi_rest _ _ _ F0 (S k) ltac:(discriminate)))). reflexivity.
    + apply (sendable_told cdp cdr hostb cdp_contracts (h0 n0) C2.host_ok Bc). intros k i x Ex. unfold Began in Ex.
      assert (Ev : w_ev (h0 n0) k = tA \/ w_ev (h0 n0) k = []) by (destruct k as [|k]; [left; exact (RT.fi_ev _ _ _ F0)|right; exact (proj1 (RT.fi_rest _ _ _ F0 (S k) ltac:(discriminate)))]).
      destruct Ev as [Ev|Ev]; rewrite Ev in Ex; destruct i as [|[|i]]; try discriminate Ex. injection Ex as <-. vm_compute. reflexivity.
  - intros k Nk. destruct (RT.fi_rest _ _ _ F0 k Nk) as (E1 & _ & E3). split; [unfold lift; cbn [o_ev]; rewrite E1; reflexivity|exact E3].
  - unfold lift. cbn [o_ev]. rewrite (RT.fi_ev _ _ _ F0). reflexivity.
Qed.

(** ** The HEAD of client 1 *)
Local Ltac lines := let c := fresh in let u := fresh in let Q := fresh in intros c u Q; destruct c as [|[|[|c]]]; try discriminate Q; try (destruct c; discriminate Q); injection Q as <-.
Local Ltac whole_st W := eexists; split; [reflexivity|exact W].
Theorem head_twice w oa l G : o_ev w 1 = xhead -> (forall j, j <> 1 -> q_tx (m_cl (o_px w) j) = None) -> m_cs (o_px w) = [first_] -> (forall c, o_or w c = match c with 0 => oa | _ => s0 end) -> (forall c, m_who (o_px w) c = match c with 0 => [0] | _ => [] end) ->
  oa = N None (Some uk1) [] false ur1 wdown false c0 [l] [OutEv 0 true wdown Whole] G -> lost G = 0%Z ->
  (exists m1 s1 F, Read1 (start_in [] cr1 fresh0) cr1 (-1) (zlen cr1) (zlen cr1) lhead mhead chosts ck1 m1 s1 /\ lost F = 0%Z /\
    m_cl (o_px w) 1 = Cl (N (Some (Obj s1 true false false [] false true (start_in [] cr1 fresh0) (Some m1) cr1)) None [] false cr1 [] false kback [Life (start_in [] cr1 fresh0) m1 s1 cr1 cr1] [] F) None []) ->
  exists v w' l1 b ob l' k1, Star w v /\ Star v w' /\
    (* nginx has given connection 0 up, and the origin has not read *)
    (nth_error (m_cs (o_px v)) 0 = Some conn0 /\ o_or v 0 = oa /\ q_tx (m_cl (o_px v) 1) = Some (X.Tx 0 up1 0 (X.THead 1 false)) /\ m_who (o_px v) 0 = [0; 1]) /\
    Stage w 1 w' xhead' (Cl b None [(0, Some (1, 0))]) [conn0; first_] (fun c => match c with 0 => ob | 1 => N None (Some uk1) [] false ur1 wdown false c0 [k1] [OutEv 0 true wdown Whole] (s_octs (o_or w' 1)) | _ => s0 end) (fun c => match c with 0 => [0; 1] | 1 => [1] | _ => [] end) /\
    s_lives b = [l1] /\ X.body_chunked (ReqAgree.life_obj l1) = false /\ Meth (l_end l1) mhead /\ s_lives ob = [l; l'] /\ whole (l_end l') /\ s_got ob = octz (up1 ++ up1) /\ s_wire ob = wdown /\ Open_ctl b /\ Open_ctl ob.
Proof.
  intros Ev T0 Ecs Eor Ewh Eoa LG (m1 & s1 & F1 & C1 & L1 & Q1). destruct u_first as (v1 & w1 & U1). destruct u_again as (v2 & w2 & U2). pose proof (whole_of_read _ _ _ _ _ _ _ _ _ _ _ C1) as Wc.
  destruct head_response as (_ & Hw & _ & _ & _ & _ & Hr & Hn & Hd & _).
  set (b1 := start_in [] cr1 fresh0) in *. set (o1 := Obj s1 true false false [] false true b1 (Some m1) cr1) in *. set (l1 := Life b1 m1 s1 cr1 cr1) in *. set (na := N (Some o1) None [] false cr1 [] false kback [l1] [] F1) in *.
  assert (Wn : CX.ReadWhole na) by (exists o1; split; [reflexivity|exact Wc]).
  assert (T1 : X.up_text zsb o1 up1).
  { exists lhead. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o1 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1), (r1_at _ _ _ _ _ _ _ _ _ _ _ C1). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C1) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  (* what the two origins do *)
  set (d1 := start_in [] ur1 fresh0) in *. destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d1 ur1 None ur1 [] [] [] [] U1) as (G1 & O1). pose proof (zs2_app _ _ _ _ _ (begin_first uk1 uk2 ur1) O1) as O1'. clear O1. cbn [app] in O1'. set (k1 := Life d1 v1 w1 ur1 ur1) in *.
  assert (M1 : lost G1 = 0%Z) by exact (zs2_lost _ _ _ _ O1' eq_refl).
  set (e1 := OutEv 0 true wdown Whole) in *. set (d2 := anew um1).
  destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d2 ur1 (Some uk1) (ur1 ++ ur1) wdown [l] [e1] G U2) as (G2 & O2). pose proof (zs2_app _ _ _ _ _ (begin_next uk1 uk2 um1 ur1 ur1 wdown uk1 [l] [e1] G eq_refl eq_refl eq_refl eq_refl) O2) as O2'. clear O2. cbn [app] in O2'. fold d2 in O2'. set (l' := Life d2 v2 w2 ur1 _) in *.
  assert (M2 : lost G2 = 0%Z) by (refine (eq_trans (zs2_lost _ _ _ _ O2' eq_refl : lost G2 = lost G) LG)).
  match type of O1' with zs2 _ _ _ ?n => set (oa1 := n) in * end. match type of O2' with zs2 _ _ _ ?n => set (ob := n) in * end.
  assert (cna : covers_down na (sent xhead)) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (coa : covers_down oa1 up1) by (apply cover_flat; [vm_compute; reflexivity|exact M1]). assert (cob : covers_down ob (up1 ++ up1)) by (apply cover_flat; [vm_compute; reflexivity|exact M2]).
  assert (Ga : exists z, octz (s_wire oa) = octz wdown ++ z) by (exists []; rewrite Eoa, app_nil_r; reflexivity).
  set (os0 := fun c : nat => match c with 0 => oa | _ => s0 end).
  assert (G0 : Stage w 1 w xhead (Cl na None []) [first_] os0 (fun c => match c with 0 => [0] | _ => [] end)) by (split; auto).
  (* the first attempt *)
  destruct (go_old rfc w 1 T0 _ _ _ _ _ _ _ _ (X.P na [first_] (Some (X.Tx 0 up1 0 X.TWait)) []) G0) as (w2_ & S2 & G2_); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T1]|exact Wn|exact cna|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G2_.
  destruct (go_old rfc w 1 T0 _ _ _ _ _ _ _ _ _ G2_ (X.PReuse cdp zsb na [first_] [] 0 up1 0 first_ eq_refl eq_refl eq_refl)) as (w3 & S3 & G3); [exact Wn|exact cna|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G3.
  destruct (go_old rfc w 1 T0 _ _ _ _ _ _ _ _ _ G3 (X.PWrite cdp zsb na [X.asks first_ 0 up1] [] 0 up1 0 (X.THead 0 true) 0 _ up1 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))) as (w4 & S4 & G4); [exact Wn|exact cna|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G4.
  (* given up, and a new connection *)
  destruct (go_old rfc w 1 T0 _ _ _ _ _ _ _ _ _ G4 (X.PRetry cdp zsb na [X.Uc (octz wdown) n1 (up1 ++ up1) true [a1; a_again] [rd1]] [] 0 up1 _ 0 _ mhead eq_refl ltac:(exists o1; split; [reflexivity|exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1)]) ltac:(right; vm_compute; intuition discriminate))) as (w5 & S5 & G5); [exact Wn|exact cna|lines; exact Ga|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G5.
  destruct (go_old rfc w 1 T0 _ _ _ _ _ _ _ _ _ G5 (X.PConnect cdp zsb na [conn0] [] 0 up1)) as (w6 & S6 & G6); [exact Wn|exact cna|lines; [exact Ga|exists []; reflexivity]|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G6.
  (* the origin of the first reads what had come *)
  destruct (go_ors rfc w 1 _ _ _ _ _ _ 0 conn0 oa ob G6 eq_refl eq_refl ltac:(rewrite Eoa; exact O2') cob) as (w7 & S7 & G7).
  assert (Gb : exists z, octz (s_wire ob) = octz wdown ++ z) by (exists []; rewrite app_nil_r; reflexivity).
  (* the second attempt, and its answer *)
  destruct (go_old rfc w 1 T0 _ _ _ _ _ _ _ _ _ G7 (X.PWrite cdp zsb na [conn0; X.asks X.uc0 0 up1] [] 0 up1 0 (X.THead 1 false) 1 _ up1 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))) as (w8 & S8 & G8); [exact Wn|exact cna|lines; [exact Gb|exists []; reflexivity]|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G8.
  set (uw := X.Uc [] 0 up1 true [a1] []).
  destruct (go_ors rfc w 1 _ _ _ _ _ _ 1 uw s0 oa1 G8 eq_refl eq_refl O1' coa) as (w9 & S9 & G9).
  set (oa2 := N (Some (Obj w1 true false true [] false true d1 (Some v1) ur1)) None wdown false ur1 [] false kback [k1] [e1] G1).
  destruct (go_or rfc w 1 _ _ _ _ _ _ 1 uw oa2 G9 eq_refl) as (w10 & S10 & G10); [| apply cover_flat; [vm_compute; reflexivity|exact M1]|].
  { destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U1) as (ou & En). refine (NB.BOld _ _ _ (WBase _ _ _ _ (OAnswer cdr _ _ wdown [] mhead wresp _ wresp_ok Hw _ _)) _); [exact (NAnswer wdown [] false w1 false true d1 (Some v1) ur1 None [] ur1 [] false kback [k1] [] G1 ltac:(discriminate))| |vm_compute; reflexivity|].
    - eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U1)|]. split; [reflexivity|]. intros _. do 3 eexists. exact En.
    - intros x e y Ex _ Ph _ _. cbn in Ex. injection Ex as <-. cbn [o_c] in Ph. rewrite En in Ph. injection Ph as <-. exact Logic.I. }
  set (oc := N None (Some uk1) [] false ur1 wdown false c0 [k1] [e1] (G1 ++ [Kept 0])).
  destruct (go_ors rfc w 1 _ _ _ _ _ _ 1 uw oa2 oc G10 eq_refl eq_refl (finish uk1 uk2 w1 v1 uk1 d1 ur1 None ur1 [] wdown [k1] [e1] G1 _ _ _ _ _ _ _ _ U1 (or_introl eq_refl) ltac:(discriminate))) as (w11 & S11 & G11); [apply cover_flat; [vm_compute; reflexivity|cbn [oc s_octs]; rewrite lost_app, M1; reflexivity]|].
  set (os1 := fun c : nat => match c with 0 => ob | 1 => oc | _ => s0 end). apply (stage_or _ _ _ _ _ _ _ os1) in G11; [|intros [|[|c]]; reflexivity].
  assert (Gc : exists z, octz (s_wire oc) = octz wdown ++ z) by (exists []; rewrite app_nil_r; reflexivity).
  destruct (go_old rfc w 1 T0 _ _ _ _ _ _ _ _ _ G11 (X.PRecv cdp zsb na [conn0; uw] [] (Some (X.Tx 0 up1 (len up1) (X.THead 1 false))) 1 uw (octz wdown) eq_refl eq_refl eq_refl ltac:(discriminate))) as (w12 & S12 & G12); [exact Wn|exact cna|lines; [exact Gb|exact Gc]|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G12.
  set (nw := N (Some (Obj s1 true false true [] false true b1 (Some m1) cr1)) None wdown false cr1 [] false kback [l1] [e1] F1).
  assert (cnw : covers_down nw (sent xhead)) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (Ww : CX.ReadWhole nw) by (eexists; split; [reflexivity|exact Wc]).
  destruct (go_old rfc w 1 T0 _ _ _ _ _ _ _ _ (X.P nw [conn0; first_] (Some (X.Tx 0 up1 (len up1) (X.TDone 1 false))) [(0, Some (1, 0))]) G12) as (w13 & S13 & G13); [|exact Wn|exact cnw|lines; [exact Gb|exact Gc]|].
  { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb na nw [conn0; X.Uc (octz wdown) 0 up1 true [a1] []] [] 0 up1 (len up1) 1 false _ whead_read (X.Deci (Some 5%Z) false false) mhead o1 lhead X.Plain [(n_length, [x35])] false [] [] [] eq_refl Hr _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1) (r1_line _ _ _ _ _ _ _ _ _ _ _ C1) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; discriminate|vm_compute; discriminate|discriminate| |reflexivity].
    cbv zeta. rewrite (down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o1) = wdown). exact (NAnswer wdown [] false s1 false true b1 (Some m1) cr1 None [] cr1 [] false kback [l1] [] F1 ltac:(discriminate)). }
  cbn [X.p_n X.p_cs X.p_tx X.p_src] in G13.
  destruct (go_old rfc w 1 T0 _ _ _ _ _ _ _ _ _ G13 (X.PKeep cdp zsb nw [conn0; first_] [(0, Some (1, 0))] 0 up1 1 _ eq_refl eq_refl)) as (w14 & S14 & G14); [exact Ww|exact cnw|lines; [exact Gb|exact Gc]|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G14.
  set (nz := N None (Some ck1) [] false cr1 wdown false c0 [l1] [e1] (F1 ++ [Kept 0])).
  destruct (go_sides rfc w 1 T0 _ _ _ nz _ _ _ _ _ G14 (finish ck1 ck2 s1 m1 ck1 b1 cr1 None cr1 [] wdown [l1] [e1] F1 _ _ _ _ _ _ _ _ C1 (or_introl eq_refl) ltac:(discriminate))) as (w15 & S15 & G15); [apply cover_flat; [vm_compute; reflexivity|cbn [nz s_octs]; rewrite lost_app, L1; reflexivity]|lines; [exact Gb|exact Gc]|].
  (* client 1 has it *)
  destruct (go_cl rfc w 1 _ _ _ _ _ _ _ _ (ExGets wdown) G15) as (w16 & S16 & G16); [split; [reflexivity|split; [reflexivity|exists []; reflexivity]]|exact Logic.I|].
  destruct (go_cl rfc w 1 _ _ _ _ _ _ _ _ (ExUses (Some 0) (Some rs1) 0 n1 true MSend) G16) as (w17 & S17 & G17).
  { vm_compute. lia. }
  { split; [left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists rq1, [], CKeep. split; [reflexivity|]. split; [exact (reads1 ro)|]. split; vm_compute; reflexivity. }
  exists w6, w17, l1, nz, ob, l', k1. split; [exact (star_app _ _ _ _ S2 (star_app _ _ _ _ S3 (star_app _ _ _ _ S4 (star_app _ _ _ _ S5 S6))))|].
  split; [exact (star_app _ _ _ _ S7 (star_app _ _ _ _ S8 (star_app _ _ _ _ S9 (star_app _ _ _ _ S10 (star_app _ _ _ _ S11 (star_app _ _ _ _ S12 (star_app _ _ _ _ S13 (star_app _ _ _ _ S14 (star_app _ _ _ _ S15 (star_app _ _ _ _ S16 S17))))))))))|].
  split; [split; [rewrite (sg_cs _ _ _ _ _ _ _ _ G6); reflexivity|split; [exact (sg_or _ _ _ _ _ _ _ _ G6 0)|split; [rewrite (sg_cl _ _ _ _ _ _ _ _ G6); reflexivity|rewrite (sg_who _ _ _ _ _ _ _ _ G6); reflexivity]]]|]. split.
  - pose proof (sg_or _ _ _ _ _ _ _ _ G17 1) as Or1. cbn [os1] in Or1. rewrite Or1. cbn [oc s_octs]. change xhead' with ((xhead ++ [ExGets wdown]) ++ [ExUses (Some 0) (Some rs1) 0 n1 true MSend]).
    refine (stage_who _ _ _ _ _ _ _ _ _ G17 _). intros [|[|[|c]]]; reflexivity || (cbn; destruct c; reflexivity).
  - split; [reflexivity|]. split; [unfold X.body_chunked, ReqAgree.life_obj; cbn [o_c l1 l_end]; rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)); reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1)|]. split; [reflexivity|]. split; [exact (whole_of_read _ _ _ _ _ _ _ _ _ _ _ U2)|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. repeat split.
Qed.

(** ** The POST of client 4 *)
Theorem post_twice w os wh : o_ev w 4 = xpost -> (forall j, j <> 4 -> q_tx (m_cl (o_px w) j) = None) -> m_cs (o_px w) = [conn0; first_] -> (forall c, o_or w c = os c) -> (forall c, m_who (o_px w) c = wh c) ->
  (exists z, octz (s_wire (os 0)) = octz wdown ++ z) -> (exists z, octz (s_wire (os 1)) = octz wdown ++ z) ->
  (exists m2 s2 F, Read1 (start_in [] cr2 fresh0) cr2 2 (zlen whead) (zlen cr2) wline wpost wls kalone m2 s2 /\ lost F = 0%Z /\
    m_cl (o_px w) 4 = Cl (N (Some (Obj s2 true false false [] false true (start_in [] cr2 fresh0) (Some m2) cr2)) None [] false cr2 [] false kback [Life (start_in [] cr2 fresh0) m2 s2 cr2 cr2] [] F) None []) ->
  exists u w' b l4, Star w u /\ Star u w' /\
    (* it has connection 1, and nothing was written there *)
    (q_tx (m_cl (o_px u) 4) = Some (X.Tx 0 up2 0 (X.THead 1 true)) /\ m_cs (o_px u) = [conn0; X.asks first_ 0 up2]) /\ Stage w 4 w' xpost (Cl b (Some (X.Tx 0 up2 (len up2) (X.THead 2 false))) []) [conn0; conn1; conn2] os (fun c => match c with 1 => wh 1 ++ [4] | 2 => wh 2 ++ [4] | _ => wh c end) /\
    s_lives b = [l4] /\ X.body_chunked (ReqAgree.life_obj l4) = false /\ Meth (l_end l4) wpost /\ Open_ctl b.
Proof.
  intros Ev T0 Ecs Eor Ewh Ga Gb (m2 & s2 & F2 & C2 & L2 & Q2). pose proof (whole_of_read _ _ _ _ _ _ _ _ _ _ _ C2) as Wc.
  set (b2 := start_in [] cr2 fresh0) in *. set (o2 := Obj s2 true false false [] false true b2 (Some m2) cr2) in *. set (l4 := Life b2 m2 s2 cr2 cr2) in *. set (na := N (Some o2) None [] false cr2 [] false kback [l4] [] F2) in *.
  assert (Wn : CX.ReadWhole na) by (exists o2; split; [reflexivity|exact Wc]).
  assert (T2 : X.up_text zsb o2 up2).
  { exists wline. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o2 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2), (r1_at _ _ _ _ _ _ _ _ _ _ _ C2). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C2) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  assert (cna : covers_down na (sent xpost)) by (apply cover_flat; [vm_compute; reflexivity|exact L2]).
  assert (G0 : Stage w 4 w xpost (Cl na None []) [conn0; first_] os wh) by (split; auto).
  destruct (go_old rfc w 4 T0 _ _ _ _ _ _ _ _ (X.P na [conn0; first_] (Some (X.Tx 0 up2 0 X.TWait)) []) G0) as (w2 & S2 & G2); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T2]|exact Wn|exact cna|lines; assumption|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G2.
  destruct (go_old rfc w 4 T0 _ _ _ _ _ _ _ _ _ G2 (X.PReuse cdp zsb na [conn0; first_] [] 0 up2 1 first_ eq_refl eq_refl eq_refl)) as (w3 & S3 & G3); [exact Wn|exact cna|lines; assumption|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G3.
  destruct (go_old rfc w 4 T0 _ _ _ _ _ _ _ _ _ G3 (X.PRetry cdp zsb na [conn0; X.asks first_ 0 up2] [] 0 up2 0 1 _ wpost eq_refl ltac:(exists o2; split; [reflexivity|exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2)]) (or_introl eq_refl))) as (w4 & S4 & G4); [exact Wn|exact cna|lines; assumption|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G4.
  destruct (go_old rfc w 4 T0 _ _ _ _ _ _ _ _ _ G4 (X.PConnect cdp zsb na [conn0; conn1] [] 0 up2)) as (w5 & S5 & G5); [exact Wn|exact cna|lines; try assumption; eexists; reflexivity|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G5.
  destruct (go_old rfc w 4 T0 _ _ _ _ _ _ _ _ _ G5 (X.PWrite cdp zsb na [conn0; conn1; X.asks X.uc0 0 up2] [] 0 up2 0 (X.THead 2 false) 2 _ up2 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))) as (w6 & S6 & G6); [exact Wn|exact cna|lines; try assumption; eexists; reflexivity|]. cbn [X.p_n X.p_cs X.p_tx X.p_src] in G6.
  exists w3, w6, na, l4. split; [exact (star_app _ _ _ _ S2 S3)|]. split; [exact (star_app _ _ _ _ S4 (star_app _ _ _ _ S5 S6))|]. split; [split; [rewrite (sg_cl _ _ _ _ _ _ _ _ G3)|rewrite (sg_cs _ _ _ _ _ _ _ _ G3)]; reflexivity|]. split.
  - refine (stage_who _ _ _ _ _ _ _ _ _ G6 _). intros [|[|[|c]]]; cbn; rewrite ?app_nil_r; try reflexivity. destruct c; cbn; rewrite ?app_nil_r; reflexivity.
  - split; [reflexivity|]. split; [unfold X.body_chunked, ReqAgree.life_obj; cbn [o_c l4 l_end]; rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)); reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2)|repeat split].
Qed.

(** ** All of it *)
Local Abbreviation Trun := (TB.trun cdp zsb).
(** What is said of it; [L] and [T] are the books of [TryBook] at the last
    moment. *)
Definition Beside (h : nat -> oworld) (m M : nat) (L : list deal) (T : list TB.entry) : Prop := let w := h M in let s := o_px w in
  (* the HEAD of client 1: two attempts, on two connections.  The first was given up, and the answer is from the second *)
  (o_ev w 1 = xhead' /\ TB.Tried s 0 1 1 0 /\ TB.Tried s 1 0 1 0 /\ (forall c j, TB.Tried s c j 1 0 -> (c = 0 /\ j = 1) \/ (c = 1 /\ j = 0)) /\
   In (TB.End 0 1 1 0 TB.FAgain) T /\ In (TB.End 1 0 1 0 TB.FDone) T /\ made_by (shown w) 1 0 (Passed 1 0 0)) /\
  (* of the first: at [m] it is written whole, its connection is closed, and nothing of it has come.  Later it has come and its origin has read it whole; nginx has nothing of an answer *)
  (nth_error (m_cs (o_px (h m))) 0 = Some conn0 /\ nth_error (m_cs s) 0 = Some conn0 /\ X.u_open conn0 = false /\ TF.on_wire conn0 a_again = up1 /\
   TF.at_origin (o_or (h m) 0) a_again = [] /\ len (s_lives (o_or (h m) 0)) = 1 /\
   TF.at_origin (o_or w 0) a_again = octz up1 /\ len (s_lives (o_or w 0)) = 2 /\ len (X.u_rd conn0) = 1) /\
  (* of the second: read whole by another origin *)
  (nth_error (m_cs s) 1 = Some conn1 /\ TF.on_wire conn1 a1 = up1 /\ TF.at_origin (o_or w 1) a1 = octz up1 /\ len (s_lives (o_or w 1)) = 1) /\
  (* the POST of client 4: the first attempt wrote nothing and was given up, the second is written whole and is running; no origin has an octet of it *)
  (o_ev w 4 = xpost /\ TB.Tried s 1 1 4 0 /\ TB.Tried s 2 0 4 0 /\ In (TB.End 1 1 4 0 TB.FAgain) T /\ TB.Live s 2 0 4 /\ (forall f, ~ In (TB.End 2 0 4 0 f) T) /\
   TF.on_wire conn1 a_post = [] /\ nth_error (m_cs s) 2 = Some conn2 /\ X.u_wire conn2 = up2 /\ o_or w 2 = s0 /\ forall i x, ~ made_by (shown w) 4 i x) /\
  (* client 2 stands in a body in chunks, client 3 was refused, and no connection has anything of them *)
  ((exists at0 c, In_body (shown w) 2 at0 c) /\ O2.Refuses cdp h M 3 413 klarge zlarge /\ forall c j n, ~ TB.Tried s c j 2 n /\ ~ TB.Tried s c j 3 n) /\
  Sendable hostb s.
(** And more of some moments, for the layer of [TcpWorld] (DELTA-O91): at [m]
    client 1 has its second connection; at [p] client 4 has its first, and
    nothing was written there; and no end was found by anyone, up to the last
    moment. *)
Record Moments (w0 : oworld) (h : nat -> oworld) (m p M : nat) : Prop := mkMoments {
  mo_order : m <= p /\ p <= M;
  mo_still : o_or (h m) 0 = o_or w0 0;
  mo_first : q_tx (m_cl (o_px (h m)) 1) = Some (X.Tx 0 up1 0 (X.THead 1 false)) /\ m_who (o_px (h m)) 0 = [0; 1];
  mo_post : q_tx (m_cl (o_px (h p)) 4) = Some (X.Tx 0 up2 0 (X.THead 1 true)) /\ m_cs (o_px (h p)) = [conn0; X.asks first_ 0 up2];
  mo_seen : forall k, seen (o_ev (h M) k) = EOpen;
  mo_side : forall k, k <> 0 -> Open_ctl (side_o (h M) k); mo_zero : side_o (h M) 0 = side_o w0 0;
  mo_or : forall c, Open_ctl (o_or (h M) c);
  mo_cs : m_cs (o_px (h M)) = [conn0; conn1; conn2] }.
(** It can go on from each execution in which client 0 had its answer. *)
Theorem retry_after h0 M0 oa l G : hist h0 M0 -> Ready (h0 M0) oa -> oa = N None (Some uk1) [] false ur1 wdown false c0 [l] [OutEv 0 true wdown Whole] G -> lost G = 0%Z -> (forall k, k <> 0 -> Fresh (h0 M0) k) -> seen (o_ev (h0 M0) 0) = EOpen ->
  exists h m p M, hist h M /\ m <= M /\ (forall L T, Trun (o_px (h M)) L T -> Beside h m M L T) /\ Moments (h0 M0) h m p M.
Proof.
  intros H0 [Y1 Y2 Y3 Y4 Y5] Eoa LG Fr Se0. pose proof (lets_rfc cc) as Le.
  (* clients 2 and 3 *)
  destruct (to_halfway Kp Lp) as (m0 & q0 & lh & tr & St0 & R2).
  destruct (O2.add_side rfc cdp cdr hostb Le h0 M0 xhalf 2 (halfway m0 q0 lh tr) H0 (Fr 2 ltac:(discriminate)) ltac:(repeat constructor) R2 ltac:(apply cover_flat; [vm_compute; reflexivity|reflexivity])) as (h1 & M1 & La1 & Ev1 & Cl1 & A1).
  destruct (large_quiet Kp Lp) as (a3 & b3 & Z3 & C3 & R3 & K3).
  destruct (O2.add_cut rfc cdp cdr hostb Le h1 M1 O2.xlarge 3 a3 b3 413 _ _ (proj1 La1) (apart_fresh _ _ _ 3 A1 ltac:(discriminate) (Fr 3 ltac:(discriminate))) ltac:(repeat constructor) Z3 C3 R3 ltac:(vm_compute; reflexivity)) as (h2 & M2 & La2 & Ev2 & Cl2 & A2 & Rf3).
  (* what clients 1 and 4 send, and nginx's reading of it *)
  destruct c_first as (m1 & s1 & C1). destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ (start_in [] cr1 fresh0) cr1 None cr1 [] [] [] [] C1) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr1) P1) as P1'. clear P1. cbn [app] in P1'. pose proof (zs2_lost _ _ _ _ P1' eq_refl : lost F1 = 0%Z) as L1.
  destruct c_alone as (m4 & s4 & C4). destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ (start_in [] cr2 fresh0) cr2 None cr2 [] [] [] [] C4) as (F4 & P4). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr2) P4) as P4'. clear P4. cbn [app] in P4'. pose proof (zs2_lost _ _ _ _ P4' eq_refl : lost F4 = 0%Z) as L4.
  destruct (O2.add_side rfc cdp cdr hostb Le h2 M2 xhead 1 _ (proj1 La2) (apart_fresh _ _ _ 1 A2 ltac:(discriminate) (apart_fresh _ _ _ 1 A1 ltac:(discriminate) (Fr 1 ltac:(discriminate)))) ltac:(repeat constructor) (sides_c _ _ _ (zs2_sides _ _ _ _ P1')) ltac:(apply cover_flat; [vm_compute; reflexivity|exact L1])) as (h3 & M3 & La3 & Ev3 & Cl3 & A3).
  destruct (O2.add_side rfc cdp cdr hostb Le h3 M3 xpost 4 _ (proj1 La3) (apart_fresh _ _ _ 4 A3 ltac:(discriminate) (apart_fresh _ _ _ 4 A2 ltac:(discriminate) (apart_fresh _ _ _ 4 A1 ltac:(discriminate) (Fr 4 ltac:(discriminate))))) ltac:(repeat constructor) (sides_c _ _ _ (zs2_sides _ _ _ _ P4')) ltac:(apply cover_flat; [vm_compute; reflexivity|exact L4])) as (h4 & M4 & La4 & Ev4 & Cl4 & A4).
  set (wb := h4 M4) in *.
  assert (Bcs : m_cs (o_px wb) = [first_]) by (rewrite (ap_cs _ _ _ A4), (ap_cs _ _ _ A3), (ap_cs _ _ _ A2), (ap_cs _ _ _ A1); exact Y1).
  assert (Bor : forall c, o_or wb c = match c with 0 => oa | _ => s0 end) by (intros c; rewrite (ap_or _ _ _ A4), (ap_or _ _ _ A3), (ap_or _ _ _ A2), (ap_or _ _ _ A1); exact (Y2 c)).
  assert (Bwh : forall c, m_who (o_px wb) c = match c with 0 => [0] | _ => [] end) by (intros c; rewrite (ap_who _ _ _ A4), (ap_who _ _ _ A3), (ap_who _ _ _ A2), (ap_who _ _ _ A1); exact (Y3 c)).
  assert (B2 : m_cl (o_px wb) 2 = Cl (halfway m0 q0 lh tr) None []) by (rewrite (ap_cl _ _ _ A4), (ap_cl _ _ _ A3), (ap_cl _ _ _ A2) by discriminate; exact Cl1).
  assert (B3 : m_cl (o_px wb) 3 = Cl b3 None []) by (rewrite (ap_cl _ _ _ A4), (ap_cl _ _ _ A3) by discriminate; exact Cl2).
  assert (B1 : o_ev wb 1 = xhead /\ m_cl (o_px wb) 1 = m_cl (o_px (h3 M3)) 1) by (split; [rewrite (ap_ev _ _ _ A4) by discriminate; exact Ev3|exact (ap_cl _ _ _ A4 1 ltac:(discriminate))]).
  assert (B0 : m_cl (o_px wb) 0 = m_cl (o_px (h0 M0)) 0) by (rewrite (ap_cl _ _ _ A4), (ap_cl _ _ _ A3), (ap_cl _ _ _ A2), (ap_cl _ _ _ A1) by discriminate; reflexivity).
  assert (Btx : forall k, q_tx (m_cl (o_px wb) k) = None).
  { intros k. destruct (Nat.eq_dec k 4) as [->|N4]; [rewrite Cl4; reflexivity|]. rewrite (ap_cl _ _ _ A4 k N4). destruct (Nat.eq_dec k 1) as [->|N1]; [rewrite Cl3; reflexivity|]. rewrite (ap_cl _ _ _ A3 k N1). destruct (Nat.eq_dec k 3) as [->|N3]; [rewrite Cl2; reflexivity|]. rewrite (ap_cl _ _ _ A2 k N3).
    destruct (Nat.eq_dec k 2) as [->|N2]; [rewrite Cl1; reflexivity|]. rewrite (ap_cl _ _ _ A1 k N2). apply Y4. }
  assert (Bse : forall k, seen (o_ev wb k) = EOpen /\ (k <> 0 -> Open_ctl (q_n (m_cl (o_px wb) k)))).
  { intros k. destruct (Nat.eq_dec k 4) as [->|N4]; [rewrite Cl4, Ev4; repeat split|]. rewrite (ap_cl _ _ _ A4 k N4), (ap_ev _ _ _ A4 k N4). destruct (Nat.eq_dec k 1) as [->|N1]; [rewrite Cl3, Ev3; repeat split|]. rewrite (ap_cl _ _ _ A3 k N1), (ap_ev _ _ _ A3 k N1).
    destruct (Nat.eq_dec k 3) as [->|N3]; [rewrite Cl2, Ev2; split; [reflexivity|intros _; exact K3]|]. rewrite (ap_cl _ _ _ A2 k N3), (ap_ev _ _ _ A2 k N3). destruct (Nat.eq_dec k 2) as [->|N2]; [rewrite Cl1, Ev1; repeat split|]. rewrite (ap_cl _ _ _ A1 k N2), (ap_ev _ _ _ A1 k N2).
    destruct (Nat.eq_dec k 0) as [->|N0]; [split; [exact Se0|congruence]|]. destruct (Fr k N0) as (Q1 & Q2). rewrite Q1, Q2. repeat split. }
  (* the steps *)
  destruct (head_twice wb oa l G (proj1 B1) (fun j _ => Btx j) Bcs Bor Bwh Eoa LG) as (v & w1 & l1 & b & ob & l' & k1 & S1 & S2 & (V1 & V2 & V3 & V4) & [D1 D2 D3 D4 D5 D6] & Li1 & Ch1 & Me1 & Lio & _ & Gob & Wob & Kb & Kob); [exists m1, s1, F1; split; [exact C1|split; [exact L1|rewrite (proj2 B1); exact Cl3]]|].
  destruct (post_twice w1 (o_or w1) (m_who (o_px w1))) as (v' & w & b' & l4 & S3 & S4 & (V5 & V6) & [E1 E2 E3 E4 E5 E6] & Li4 & Ch4 & Me4 & Kb').
  { rewrite (proj1 (D6 4 ltac:(discriminate))). exact Ev4. }
  { intros j _. destruct (Nat.eq_dec j 1) as [->|N]; [rewrite D2; reflexivity|rewrite (proj2 (D6 j N)); apply Btx]. }
  { exact D3. }
  { reflexivity. }
  { reflexivity. }
  { rewrite D4. exists []. rewrite Wob, app_nil_r. reflexivity. }
  { rewrite D4. exists []. rewrite app_nil_r. reflexivity. }
  { exists m4, s4, F4. split; [exact C4|]. split; [exact L4|]. rewrite (proj2 (D6 4 ltac:(discriminate))). exact Cl4. }
  destruct (hist_on_o _ _ _ _ _ _ _ (proj1 La4) S1) as (h5 & M5 & H5 & L5 & Ag5 & Ee5). rewrite <- Ee5 in S2. destruct (hist_on_o _ _ _ _ _ _ _ H5 (star_app _ _ _ _ S2 S3)) as (h6 & M6 & H6 & L6' & Ag6' & Ee6'). rewrite <- Ee6' in S4. destruct (hist_on_o _ _ _ _ _ _ _ H6 S4) as (h & M & H & L7 & Ag7 & Ee6).
  assert (L6 : M5 <= M) by lia. assert (Ag6 : forall n, n <= M5 -> h n = h5 n) by (intros n Ln; rewrite Ag7 by lia; exact (Ag6' n Ln)).
  pose proof (outer_base _ _ _ _ _ _ M H (le_n _)) as Bw.
  (* the state *)
  assert (Qc : m_cs (o_px w) = [conn0; conn1; conn2]) by exact E3.
  assert (Qw : m_who (o_px w) 0 = [0; 1] /\ m_who (o_px w) 1 = [1; 4] /\ m_who (o_px w) 2 = [4]) by (rewrite !E5, !D5; repeat split).
  assert (Q1 : m_cl (o_px w) 1 = Cl b None [(0, Some (1, 0))] /\ o_ev w 1 = xhead') by (destruct (E6 1 ltac:(discriminate)) as (X1 & X2); rewrite X1, X2; auto).
  assert (Qk : forall k, k <> 1 -> k <> 4 -> m_cl (o_px w) k = m_cl (o_px wb) k) by (intros k N1 N4; rewrite (proj2 (E6 k N4)); exact (proj2 (D6 k N1))).
  assert (Or : o_or w 0 = ob /\ s_got (o_or w 1) = ur1 /\ len (s_lives (o_or w 1)) = 1 /\ o_or w 2 = s0) by (rewrite !E4; split; [exact (D4 0)|]; split; [rewrite (D4 1); reflexivity|]; split; [rewrite (D4 1); reflexivity|exact (D4 2)]).
  (* the attempts *)
  assert (Tr : forall c j k n, TB.Tried (o_px w) c j k n -> (c = 0 /\ j = 0 /\ k = 0) \/ (c = 0 /\ j = 1 /\ k = 1) \/ (c = 1 /\ j = 0 /\ k = 1) \/ (c = 1 /\ j = 1 /\ k = 4) \/ (c = 2 /\ j = 0 /\ k = 4)).
  { intros c j k n (u & a & U & A & W & _). rewrite Qc in U. destruct Qw as (W0 & W1 & W2). destruct c as [|[|[|c]]]; try (destruct c; discriminate U); injection U as <-; destruct j as [|[|j]]; try (destruct j; discriminate A); try discriminate A; rewrite ?W0, ?W1, ?W2 in W; injection W as <-; auto 10. }
  assert (T1 : TB.Tried (o_px w) 0 1 1 0) by (exists conn0, a_again; rewrite Qc, (proj1 Qw); repeat split). assert (T2 : TB.Tried (o_px w) 1 0 1 0) by (exists conn1, a1; rewrite Qc, (proj1 (proj2 Qw)); repeat split).
  assert (T3 : TB.Tried (o_px w) 1 1 4 0) by (exists conn1, a_post; rewrite Qc, (proj1 (proj2 Qw)); repeat split). assert (T4 : TB.Tried (o_px w) 2 0 4 0) by (eexists conn2, _; rewrite Qc, (proj2 (proj2 Qw)); repeat split).
  assert (Lv : TB.Live (o_px w) 2 0 4) by (split; [rewrite E2; reflexivity|rewrite Qc; reflexivity]).
  assert (Mb : made_by (shown w) 1 0 (Passed 1 0 0)) by (split; [cbn [shown w_px]; rewrite (proj1 Q1); left; reflexivity|eexists conn1, rd1; cbn [shown w_px]; rewrite Qc; repeat split]).
  rewrite Ee6 in Bw.
  exists h, M5, M6, M. split; [exact H|]. split; [exact L6|]. split.
  2: { rewrite <- Ee5, <- (Ag6 M5 (le_n _)) in V3, V4. rewrite <- Ee6', <- (Ag7 M6 (le_n _)) in V5, V6. split; rewrite ?Ee6; auto.
    - rewrite (Ag6 M5 (le_n _)), Ee5, V2. symmetry. exact (Y2 0).
    - intros k. destruct (Nat.eq_dec k 4) as [->|N4]; [rewrite E1; reflexivity|]. rewrite (proj1 (E6 k N4)). destruct (Nat.eq_dec k 1) as [->|N1]; [rewrite D1; reflexivity|]. rewrite (proj1 (D6 k N1)). apply Bse.
    - intros k N0. unfold side_o. destruct (Nat.eq_dec k 4) as [->|N4]; [rewrite E2; exact Kb'|]. destruct (Nat.eq_dec k 1) as [->|N1]; [rewrite (proj1 Q1); exact Kb|]. rewrite (Qk k N1 N4). exact (proj2 (Bse k) N0).
    - unfold side_o. rewrite (Qk 0 ltac:(discriminate) ltac:(discriminate)), B0. reflexivity.
    - intros c. rewrite E4, (D4 c). destruct c as [|[|c]]; [exact Kob|repeat split|repeat split]. }
  rewrite Ee6. intros L T RT_.
  assert (En2 : In (TB.End 1 0 1 0 TB.FDone) T) by exact (TB.next_after_whole _ _ _ _ _ RT_ _ _ _ _ _ _ T2 T3).
  assert (En1 : In (TB.End 0 1 1 0 TB.FAgain) T).
  { destruct (TB.one_not_given_up _ _ _ _ _ RT_ _ _ _ _ _ _ T1 T2 ltac:(discriminate)) as [I|I]; [exact I|]. discriminate (TB.bk_one _ _ _ (TB.book_all _ _ _ _ _ RT_) _ _ _ _ _ _ _ _ I En2). }
  assert (Nl : forall f, ~ In (TB.End 2 0 4 0 f) T) by (intros f I; exact (proj1 (proj2 (TB.bk_end _ _ _ (TB.book_all _ _ _ _ _ RT_) _ _ _ _ _ I)) Lv)).
  assert (En3 : In (TB.End 1 1 4 0 TB.FAgain) T) by (destruct (TB.one_not_given_up _ _ _ _ _ RT_ _ _ _ _ _ _ T3 T4 ltac:(discriminate)) as [I|I]; [exact I|destruct (Nl _ I)]).
  unfold Beside. cbv zeta. rewrite Ee6, (Ag6 M5 (le_n _)), Ee5.
  split.
  { split; [exact (proj2 Q1)|]. split; [exact T1|]. split; [exact T2|]. split; [intros c j Tc; apply Tr in Tc as [(_ & _ & Q)|[(-> & -> & _)|[(-> & -> & _)|[(_ & _ & Q)|(_ & _ & Q)]]]]; try discriminate Q; auto|]. auto. }
  split.
  { split; [exact V1|]. split; [rewrite Qc; reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. rewrite V2, (proj1 Or). unfold TF.at_origin. rewrite Gob, Lio, Eoa. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|split; reflexivity]. }
  split.
  { split; [rewrite Qc; reflexivity|]. split; [vm_compute; reflexivity|]. unfold TF.at_origin. rewrite (proj1 (proj2 Or)). split; [vm_compute; reflexivity|exact (proj1 (proj2 (proj2 Or)))]. }
  split.
  { split; [exact E1|]. do 2 (split; [assumption|]). split; [exact En3|]. split; [exact Lv|]. split; [exact Nl|]. split; [vm_compute; reflexivity|]. split; [rewrite Qc; reflexivity|]. split; [reflexivity|]. split; [exact (proj2 (proj2 (proj2 Or)))|].
    intros i x Mx. destruct x; cbn [made_by shown w_px] in Mx; [rewrite E2 in Mx; destruct Mx|destruct Mx as (Mx & _); rewrite E2 in Mx; destruct Mx]. }
  split.
  { split; [do 2 eexists; unfold In_body; cbn [shown w_px]; rewrite (Qk 2 ltac:(discriminate) ltac:(discriminate)), B2; eexists; repeat split|]. split.
    - refine (O2.refuses_keep rfc cdp cdr hostb h2 M2 h M 3 413 klarge zlarge _ Rf3). refine (O2.later_trans _ _ _ _ _ _ _ _ _ _ La3 (O2.later_trans _ _ _ _ _ _ _ _ _ _ La4 (O2.later_trans _ _ _ _ _ _ h5 M5 _ _ _ _))); split; auto.
    - intros c j n. split; intros Tc; apply Tr in Tc as [(_ & _ & Q)|[(_ & _ & Q)|[(_ & _ & Q)|[(_ & _ & Q)|(_ & _ & Q)]]]]; discriminate Q. }
  apply (sendable_sized cdp cdr hostb cdp_contracts (shown w) C2.host_ok Bw). intros c u j a k x U A W X. cbn [shown w_px] in *.
  destruct (Tr c j k (X.a_no a) (ex_intro _ u (ex_intro _ a (conj U (conj A (conj W eq_refl)))))) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]].
  - rewrite (Qk 0 ltac:(discriminate) ltac:(discriminate)), B0 in X. rewrite Qc in U. injection U as <-. injection A as <-. refine (proj2 (Y5 0 first_ 0 a1 0 x _ eq_refl _ X)); [rewrite Y1; reflexivity|rewrite Y3; reflexivity].
  - rewrite Qc in U. injection U as <-. injection A as <-. rewrite (proj1 Q1) in X. cbn [q_n a_again X.a_no] in X. rewrite Li1 in X. injection X as <-. intros Q. congruence.
  - rewrite Qc in U. injection U as <-. injection A as <-. rewrite (proj1 Q1) in X. cbn [q_n a1 X.a_no] in X. rewrite Li1 in X. injection X as <-. intros Q. congruence.
  - rewrite Qc in U. injection U as <-. injection A as <-. rewrite E2 in X. cbn [q_n a_post X.a_no] in X. rewrite Li4 in X. injection X as <-. intros Q. congruence.
  - rewrite Qc in U. injection U as <-. injection A as <-. rewrite E2 in X. cbn [q_n X.a_no] in X. rewrite Li4 in X. injection X as <-. intros Q. congruence.
Qed.
(** The start of [begin_here] is such an execution. *)
Theorem retry_beside : exists h m M L T, hist h M /\ m <= M /\ Trun (o_px (h M)) L T /\ let w := h M in let s := o_px w in
  (* the HEAD of client 1: two attempts, on two connections.  The first was given up, and the answer is from the second *)
  (o_ev w 1 = xhead' /\ TB.Tried s 0 1 1 0 /\ TB.Tried s 1 0 1 0 /\ (forall c j, TB.Tried s c j 1 0 -> (c = 0 /\ j = 1) \/ (c = 1 /\ j = 0)) /\
   In (TB.End 0 1 1 0 TB.FAgain) T /\ In (TB.End 1 0 1 0 TB.FDone) T /\ made_by (shown w) 1 0 (Passed 1 0 0)) /\
  (* of the first: at [m] it is written whole, its connection is closed, and nothing of it has come.  Later it has come and its origin has read it whole; nginx has nothing of an answer *)
  (nth_error (m_cs (o_px (h m))) 0 = Some conn0 /\ nth_error (m_cs s) 0 = Some conn0 /\ X.u_open conn0 = false /\ TF.on_wire conn0 a_again = up1 /\
   TF.at_origin (o_or (h m) 0) a_again = [] /\ len (s_lives (o_or (h m) 0)) = 1 /\
   TF.at_origin (o_or w 0) a_again = octz up1 /\ len (s_lives (o_or w 0)) = 2 /\ len (X.u_rd conn0) = 1) /\
  (* of the second: read whole by another origin *)
  (nth_error (m_cs s) 1 = Some conn1 /\ TF.on_wire conn1 a1 = up1 /\ TF.at_origin (o_or w 1) a1 = octz up1 /\ len (s_lives (o_or w 1)) = 1) /\
  (* the POST of client 4: the first attempt wrote nothing and was given up, the second is written whole and is running; no origin has an octet of it *)
  (o_ev w 4 = xpost /\ TB.Tried s 1 1 4 0 /\ TB.Tried s 2 0 4 0 /\ In (TB.End 1 1 4 0 TB.FAgain) T /\ TB.Live s 2 0 4 /\ (forall f, ~ In (TB.End 2 0 4 0 f) T) /\
   TF.on_wire conn1 a_post = [] /\ nth_error (m_cs s) 2 = Some conn2 /\ X.u_wire conn2 = up2 /\ o_or w 2 = s0 /\ forall i x, ~ made_by (shown w) 4 i x) /\
  (* client 2 stands in a body in chunks, client 3 was refused, and no connection has anything of them *)
  ((exists at0 c, In_body (shown w) 2 at0 c) /\ O2.Refuses cdp h M 3 413 klarge zlarge /\ forall c j n, ~ TB.Tried s c j 2 n /\ ~ TB.Tried s c j 3 n) /\
  Sendable hostb s.
Proof.
  destruct begin_here as (h0 & M0 & oa & l & G & H0 & Y & Eoa & LG & Fr & Se0). destruct (retry_after h0 M0 oa l G H0 Y Eoa LG Fr Se0) as (h & m & p & M & H & Lm & B & _).
  destruct (TF.world_book _ _ _ _ (outer_base _ _ _ _ _ _ M H (le_n _))) as (L & T & R). exists h, m, M, L, T. split; [exact H|]. split; [exact Lm|]. split; [exact R|]. exact (B L T R).
Qed.
End WIT.
