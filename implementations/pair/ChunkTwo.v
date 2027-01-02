(** * DELTA-D1-B (file ChunkTwo): an execution with many clients and two
      bodies in chunks

    It begins with the first exchange of [PoolTwo]: client 0 has its response
    to a HEAD, and the connection to the origin is open and free.  Then
    - client 2 begins a POST in chunks and writes 59 of its 66 octets.  nginx
      reads them, decodes one octet of the content and waits; the other octet
      is in its buffer;
    - client 1 sends the same POST, whole.  nginx reads it, decodes "hi",
      writes a POST with Content-Length on the connection that client 0 had,
      and the origin reads that and answers; client 1 reads the response.
      Client 2 is where it was all the time.

    [chunks_beside] (D1-17, D1-18) says of four moments what the state has: the
    connection is free; client 2 is in its body; the request of client 1 is
    written and the origin has nothing of it; the end.  [chunks_told] says what
    the general theorems of [ChunkFacts] give there, so that their conditions
    are met.  The octets are chosen, the steps are those of the model.
    No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require NgxPassed.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From NginxFV Require SpecRequestInit SpecChunked SpecBodyCaller.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxBodies NgxChunkNormal.
From DMNginx Require NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyWide NgxProxyChunk.
From IVLife Require NgxJoint.
From DMJoint Require Import PairRun PairTwo.
From DMJoint Require ReqAgree ReqMade RespAgree ChunkRun ChunkPass.
From IVPair Require Import Near PoolView PoolLoans PoolWorld WholeWit PoolTwo PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts.
From IVPair Require ClientRun RefuseTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module Y := DMNgxProxy.NgxProxyChunk.
Module CR := IVPair.ClientRun.
Module RT := IVPair.RefuseTwo.
Module CX := DMJoint.ChunkRun.
Module NB := DMNginx.NgxChunk.

(** ** The octets *)
Local Abbreviation ctext := CX.cclient.
Local Abbreviation crq := CX.cmsg.
(** What client 2 has written: up to the content of the first chunk. *)
Definition chalf : bytes := Eval vm_compute in zoct cpart.
Lemma half_less : octz chalf = cpart /\ len chalf = 59 /\ len ctext = 66. Proof. vm_compute. auto. Qed.
Lemma textk : exists cl, ReqOctets strict ctext crq cl. Proof. exact (proj1 CX.cmsg_ok). Qed.
Lemma readsk ro : ClientSays ro EOpen (req_method crq) wtext (CRead rs2 [] CKeep).
Proof. exact (reads2 ro). Qed.
Lemma host_ok : DMJoint.ReqMade.HostOk hostb. Proof. apply NgxPassed.passed_b_ok. vm_compute. reflexivity. Qed.
Lemma wup_up2 : PairRun.wup = up2. Proof. vm_compute. reflexivity. Qed.
(** The client's run: sent whole, sent in part, and answered. *)
Definition uq : list xev := [XcStart 0 crq ctext 0; XcWrite ctext].
Definition uh : list xev := [XcStart 0 crq ctext 0; XcWrite chalf].
Definition uB : list xev := (uq ++ [XcArrive wtext]) ++ [XcRead 0 rs2 0 n2 true MSend].

(** ** The codes *)
Local Abbreviation Kp := (fun x => x = ck1 \/ x = ck2).
Local Abbreviation Lp := (fun _ : SE.copied => False).
Lemma cdp_coded : cdp = coded Kp Lp. Proof. reflexivity. Qed.

(** ** In the middle of the body *)
Lemma half_classes m0 q lh tr : Start cpart m0 q lh tr -> let s := halfway m0 q lh tr in RequestContentProcessed s 0 57 /\ RequestContentPending s 0 58.
Proof.
  intros [A1 A2 A3 _ _ _ _ _] s. assert (Pr : forall z, ContentPresent s 0 z <-> In z [57; 58]%Z).
  { intros z. rewrite <- (content_two _ cpart A3 A2 (or_intror (or_introl eq_refl))). apply present_in. eapply OfCur; [reflexivity|reflexivity|split; reflexivity|reflexivity|reflexivity]. }
  split; (split; [apply Pr; cbn; auto|]).
  - exists 57%Z, 58%Z. split; [right; left; reflexivity|lia].
  - intros h (a & b & I & L). cbn in I. destruct I as [I|[I|[]]]; injection I as <- <- <-; lia.
Qed.

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation Step := (pstep_c cc cdp cdr hostb).
Local Abbreviation hist := (phist_c cc cdp cdr hostb).
Local Abbreviation side_ w k := (q_n (m_cl (w_px w) k)).
Lemma hist_on_c h M w : hist h M -> star Step (h M) w -> exists h' M', hist h' M' /\ M <= M' /\ (forall n, n <= M -> h' n = h n) /\ h' M' = w.
Proof. intros [I G] S. destruct (star_on _ _ _ _ G S) as (g & N & L & A & G' & E). exists g, N. split; [split; [rewrite A by lia; exact I|exact G']|auto]. Qed.

(** ** One client at work, and the others at rest *)
Section ONE.
Variables (K : nat) (E0 : nat -> list xev) (C0 : nat -> cconn) (Q0 : nat -> cl) (W0 : list nat).
Hypothesis T0 : forall k, k <> K -> q_tx (Q0 k) = None.
Local Abbreviation At := (RT.At K E0 C0 Q0 W0).
Definition Gets (w : world) (t : list xev) (p : X.pst) (o : st) : Prop := exists w', star Step w w' /\ At w' t p o.
Lemma gets_on w t p o t' p' o' : Gets w t p o -> (forall v, At v t p o -> Gets v t' p' o') -> Gets w t' p' o'.
Proof. intros (v & S & Nv) H. destruct (H v Nv) as (v' & S' & N'). exists v'. split; [exact (star_app _ _ _ _ S S')|exact N']. Qed.
Lemma client_c w t p o e : At w t p o -> CR.Kstep (cw ro lv) e (kof t) -> HFConn.Begins (c_all (kof (t ++ [e]))) (s_wire (X.p_n p)) -> c_end (kof (t ++ [e])) = EOpen -> Gets w (t ++ [e]) p o.
Proof.
  intros [N1 N2 N3 N4 N5 N6] S B Op. rewrite kof_snoc in *. eexists. split.
  - apply star_one. apply (CwClient cc cdp cdr hostb w K e); rewrite ?N2; [exact S| |intros _ Q; congruence]. change (q_n (m_cl (w_px w) K)) with (X.p_n (as_one (w_px w) K)). rewrite N3. exact B.
  - split; cbn [w_ev w_cl w_px w_or]; auto; [now rewrite put_at, N1|rewrite put_at, N2, kof_snoc; reflexivity|]. intros k L. rewrite !put_off by exact L. exact (N5 k L).
Qed.
Lemma px_c w t p o p' u : At w t p o -> Y.pbody cdp zsb p p' -> covers_down (X.p_n p') (c_out (kof t)) -> X.p_cs p' = [u] -> (exists z, octz (s_wire o) = X.u_got u ++ z) -> Gets w t p' o.
Proof.
  intros [N1 N2 N3 N4 N5 N6] S C Ec U. eexists. split.
  - apply star_one. apply (CwPool cc cdp cdr hostb w K p').
    + rewrite N3. exact S.
    + intros k c Ne T. rewrite (proj2 (proj2 (N5 k Ne))), T0 in T by exact Ne. discriminate T.
    + rewrite N2. exact C.
    + rewrite Ec. intros [|[|c]] v Q; try discriminate Q. injection Q as <-. rewrite N4. exact U.
  - split; cbn [w_ev w_cl w_px w_or]; auto.
    + unfold as_one. rewrite after_at. now destruct p'.
    + intros k L. destruct (N5 k L) as (X1 & X2 & X3). split; [exact X1|]. split; [exact X2|]. rewrite after_off by exact L. exact X3.
    + destruct N6 as (l & E). cbn [after m_who]. rewrite E, <- app_assoc, <- repeat_app. eauto.
Qed.
(** A step of the older proxy, when the request was read whole. *)
Lemma old_c w t p o p' u : At w t p o -> X.pstep cdp zsb p p' -> CX.ReadWhole (X.p_n p) -> covers_down (X.p_n p') (c_out (kof t)) -> X.p_cs p' = [u] -> (exists z, octz (s_wire o) = X.u_got u ++ z) -> Gets w t p' o.
Proof. intros A S Wh. exact (px_c _ _ _ _ _ _ A (CX.whole_old Kp Lp p p' S Wh)). Qed.
Lemma csides_c w t a b u tx sr o : At w t (X.P a [u] tx sr) o -> csides cdp a b -> covers_down b (c_out (kof t)) -> (exists z, octz (s_wire o) = X.u_got u ++ z) -> Gets w t (X.P b [u] tx sr) o.
Proof.
  intros Nw Z C U. induction Z as [|b d _ IH S|b d _ IH S]; [exists w; split; [apply star_refl|exact Nw]|..].
  - refine (gets_on _ _ _ _ _ _ _ (IH (CX.cless _ _ _ _ (or_introl S) C)) _). intros v Nv. refine (px_c _ _ _ _ (X.P d [u] tx sr) u Nv _ C eq_refl U).
    exact (Y.YOld _ _ _ _ (DMNgxProxy.NgxProxyWide.WBase _ _ _ _ (X.PSide _ _ _ _ _ _ _ S) (fun _ => CX.side_not_headed _ _ _ S)) (side_resp _ _ _ S)).
  - refine (gets_on _ _ _ _ _ _ _ (IH (CX.cless _ _ _ _ (or_intror S) C)) _). intros v Nv. exact (px_c _ _ _ _ (X.P d [u] tx sr) u Nv (Y.YChunk _ _ (X.P b [u] tx sr) _ d S eq_refl) C eq_refl U).
Qed.
Lemma or_c w t p u o o' : At w t p o -> X.p_cs p = [u] -> NB.body_step cdr o o' -> covers_down o' (X.u_wire u) -> Gets w t p o'.
Proof.
  intros [N1 N2 N3 N4 N5 N6] Ec S C. eexists. split.
  - apply star_one. apply (CwOrigin cc cdp cdr hostb w 0 u o').
    + change (nth_error (X.p_cs (as_one (w_px w) K)) 0 = Some u). rewrite N3, Ec. reflexivity.
    + rewrite N4. exact S.
    + exists (X.u_wire u). split; [apply starts_refl|exact C].
  - split; cbn [w_ev w_cl w_px w_or]; auto.
Qed.
Lemma or_sides_c w t p u a b : At w t p a -> X.p_cs p = [u] -> zs2 uk1 uk2 a b -> covers_down b (X.u_wire u) -> Gets w t p b.
Proof.
  intros A E Z C. induction Z as [|b d _ IH S]; [exists w; split; [apply star_refl|exact A]|]. refine (gets_on _ _ _ _ _ _ _ (IH (covers_less _ _ _ _ S C)) _). intros v Nv. exact (or_c _ _ _ _ _ _ Nv E (side_body _ _ _ S) C).
Qed.
End ONE.

(** ** Client 2: half a body *)
Lemma half_sent w A o : RT.First w A o -> exists m0 q lh tr, Start cpart m0 q lh tr /\ Gets 2 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] w uh (X.P (halfway m0 q lh tr) [first_] None []) o.
Proof.
  intros F. destruct (RT.fi_rest _ _ _ F 2 ltac:(discriminate)) as (R1 & R2 & R3). destruct F as [F1 F2 F3 (F4 & F5 & F6 & F7) F8 F9 (F10 & (l & G & Eo & LG)) _ F11 F12].
  assert (T0 : forall k, k <> 2 -> q_tx (m_cl (w_px w) k) = None) by (intros [|k] _; [rewrite F3; exact F6|rewrite (proj2 (proj2 (F11 (Datatypes.S k) ltac:(discriminate)))); reflexivity]).
  pose proof (RT.at_self w 2 [0] ltac:(rewrite R1, R2; reflexivity) ltac:(exists 0; exact F9)) as A0. rewrite R1, F10 in A0. replace (as_one (w_px w) 2) with (X.P s0 [first_] None []) in A0 by (unfold as_one; rewrite R3, F8; reflexivity).
  assert (Ga : exists z, octz (s_wire o) = X.u_got first_ ++ z) by (exists []; rewrite Eo, app_nil_r; reflexivity).
  destruct (to_halfway Kp Lp) as (m0 & q & lh & tr & St0 & R). exists m0, q, lh, tr. split; [exact St0|].
  eapply gets_on; [apply (client_c 2 _ _ _ _ _ _ _ _ (XcStart 0 crq ctext 0) A0); [|eexists; reflexivity|reflexivity]|].
  { apply ks; [reflexivity|cbn; repeat split; auto using always; exact textk|cbn; repeat split; exact textk]. }
  intros v1 Nv1. eapply gets_on; [apply (client_c 2 _ _ _ _ _ _ _ _ (XcWrite chalf) Nv1); [|eexists; reflexivity|reflexivity]|].
  { apply ks; [reflexivity|split; [left; reflexivity|exists (skipn 59 ctext); vm_compute; reflexivity]|exists (skipn 59 ctext); vm_compute; reflexivity]. }
  intros v2 Nv2. change (([] ++ [XcStart 0 crq ctext 0]) ++ [XcWrite chalf]) with uh in Nv2.
  refine (csides_c 2 _ _ _ _ T0 _ _ _ _ _ _ _ _ Nv2 R _ Ga). apply cover_flat; [vm_compute; reflexivity|reflexivity].
Qed.

(** ** Client 1: a whole body, on the connection that client 0 had *)
Local Abbreviation us := (fun g w at_ => X.Uc g n1 w true at_ [rd1]).
(** The body is decoded and the request written, and the origin has nothing of
    it. *)
Definition written_ (n : st) : X.pst := X.P n [us (octz wdown) (up1 ++ up2) [a1; a2']] (Some (X.Tx 0 up2 (len up2) (X.THead 0 true))) [].
Record Decoded (n : st) (l : life) : Prop := mkDecoded {
  de_lives : s_lives n = [l]; de_got : s_got n = cfull; de_form : chunked (l_at l) = true /\ stands (l_at l) = 54%Z;
  de_end : c_ph (l_end l) = cend cfull; de_took : s_octs n = cevents Processed }.
Lemma whole_sent w0 w A o E0 C0 Q0 : RT.First w0 A o -> (forall k, k <> 1 -> q_tx (Q0 k) = None) -> RT.At 1 E0 C0 Q0 [0] w [] (X.P s0 [first_] None []) o ->
  exists l na nb ob k1 k2, Decoded na l /\ Decoded nb l /\ s_lives ob = [k1; k2] /\ whole (l_end k2) /\ s_resp ob = both_given /\ s_resp na = [] /\ s_resp nb = [OutEv 0 true wtext Whole] /\ (Near nb /\ Near ob) /\
  exists v, star Step w v /\ RT.At 1 E0 C0 Q0 [0] v uq (written_ na) o /\ Gets 1 E0 C0 Q0 [0] v uB (X.P nb [both a2'] None [(0, Some (0, 1))]) ob.
Proof.
  intros F T0 Nw. destruct (RT.fi_or _ _ _ F) as (_ & (k1 & G & Eo & LG)). clear F.
  destruct (to_end_any Kp Lp Processed) as (m2 & q & lh & tr & [A1 A2 A3 A4 A5 A6 A7 A8] & R). cbv zeta in R. set (s2 := St (cend cfull) q lh tr) in *. set (b2 := start_in [] cfull fresh0) in *. set (l2 := Life _ _ _ _ _) in R. set (o2 := Obj s2 true false false [] false true b2 (Some m2) cfull) in R.
  assert (T2 : X.up_text zsb o2 up2).
  { rewrite <- wup_up2. exists wline. split; [exact A6|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o2 o_c s2 c_rq c_ls c_ph cend]. rewrite A8, A7. vm_compute. reflexivity. }
  unfold cstate in R. set (nc := N (Some o2) None [] false cfull [] false (cback Processed) [l2] [] (cevents Processed)) in *.
  destruct head_response as (_ & _ & _ & _ & Hw2 & _ & Hr & Hn & Hd & _). destruct u_second as (v2 & w2 & U2). set (d2 := anew um1). set (e1 := OutEv 0 true wdown Whole) in *. set (e2 := OutEv 1 true wtext Whole).
  destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d2 ur1 (Some uk1) (ur1 ++ ur2) wdown [k1] [e1] G U2) as (G2 & O2). pose proof (zs2_app _ _ _ _ _ (begin_next uk1 uk2 um1 ur2 ur1 wdown uk1 [k1] [e1] G eq_refl eq_refl eq_refl eq_refl) O2) as O2'. clear O2. cbn [app] in O2'. fold d2 in O2'. rewrite <- Eo in O2'. set (k2 := Life d2 v2 w2 ur1 _) in *.
  match type of O2' with zs2 _ _ _ ?n => set (oc := n) in * end.
  assert (M2 : lost G2 = 0%Z) by (refine (eq_trans (zs2_lost _ _ _ _ O2' eq_refl : lost G2 = lost (s_octs o)) _); rewrite Eo; exact LG).
  set (od := N None (Some uk2) [] false (ur1 ++ ur2) (wdown ++ wtext) false c0 [k1; k2] [e1; e2] (G2 ++ [Kept 1])).
  assert (coc : covers_down oc (up1 ++ up2)) by (apply cover_flat; [vm_compute; reflexivity|exact M2]). assert (cod : covers_down od (up1 ++ up2)) by (apply cover_flat; [vm_compute; reflexivity|cbn [od s_octs]; rewrite lost_app, M2; reflexivity]).
  set (ez := OutEv 0 true wtext Whole).
  set (nw := N (Some (Obj s2 true false true [] true true b2 (Some m2) cfull)) None wdown false cfull [] false (cback Processed) [l2] [OutEv 0 true wdown Open] (cevents Processed)).
  set (nx := N (Some (Obj s2 true false true whello false true b2 (Some m2) cfull)) None wdown false cfull [] false (cback Processed) [l2] [ez] (cevents Processed)).
  set (ny := N (Some (Obj s2 true false true [] false true b2 (Some m2) cfull)) None wtext false cfull [] false (cback Processed) [l2] [ez] (cevents Processed)).
  set (nz := N (Some (Obj s2 true false true [] false true b2 (Some m2) cfull)) None [] false cfull wtext false (cback Processed) [l2] [ez] (cevents Processed)).
  assert (cov : forall n, s_got n = cfull -> lost (s_octs n) = 0%Z -> covers_down n (c_out (kof uq))) by (intros n En El; apply cover_flat; [rewrite En; vm_compute; reflexivity|exact El]).
  assert (Wh : forall n x, s_cur n = Some x -> o_c x = s2 -> CX.ReadWhole n) by (intros n x Ex Ec; exists x; split; [exact Ex|rewrite Ec; do 3 eexists; reflexivity]).
  assert (Ga : exists z, octz (s_wire o) = X.u_got first_ ++ z) by (exists []; rewrite Eo, app_nil_r; reflexivity).
  assert (Gb : exists z, octz (s_wire od) = octz (wdown ++ wtext) ++ z) by (exists []; rewrite app_nil_r; reflexivity).
  exists l2, nc, nz, od, k1, k2. split; [split; try reflexivity; split; assumption|]. split; [split; try reflexivity; split; assumption|]. split; [reflexivity|]. split; [destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U2) as (ou & En); do 3 eexists; exact En|]. do 3 (split; [reflexivity|]). split; [split; near|].
  assert (P1 : Gets 1 E0 C0 Q0 [0] w uq (written_ nc) o).
  { eapply gets_on; [apply (client_c 1 _ _ _ _ _ _ _ _ (XcStart 0 crq ctext 0) Nw); [|eexists; reflexivity|reflexivity]|].
    { apply ks; [reflexivity|cbn; repeat split; auto using always; exact textk|cbn; repeat split; exact textk]. }
    intros v1 Nv1. eapply gets_on; [apply (client_c 1 _ _ _ _ _ _ _ _ (XcWrite ctext) Nv1); [|eexists; reflexivity|reflexivity]|].
    { apply ks; [reflexivity|split; [left; reflexivity|exists []; vm_compute; reflexivity]|exists []; vm_compute; reflexivity]. }
    intros v3 Nv3. change (([] ++ [XcStart 0 crq ctext 0]) ++ [XcWrite ctext]) with uq in Nv3.
    eapply gets_on; [exact (csides_c 1 _ _ _ _ T0 _ _ _ _ _ _ _ _ Nv3 R (cov nc eq_refl eq_refl) Ga)|]. intros v4 Nv4.
    eapply gets_on; [eapply (old_c 1 _ _ _ _ T0 _ _ _ _ _ first_ Nv4); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T2]|eapply Wh; reflexivity|exact (cov nc eq_refl eq_refl)|reflexivity|exact Ga]|]. intros v5 Nv5.
    eapply gets_on; [apply (old_c 1 _ _ _ _ T0 _ _ _ _ _ (us (octz wdown) up1 [a1; a2']) Nv5 (X.PReuse cdp zsb nc [first_] [] 0 up2 0 first_ eq_refl eq_refl eq_refl)); [eapply Wh; reflexivity|exact (cov nc eq_refl eq_refl)|reflexivity|exact Ga]|]. intros v6 Nv6.
    apply (old_c 1 _ _ _ _ T0 _ _ _ _ _ (us (octz wdown) (up1 ++ up2) [a1; a2']) Nv6 (X.PWrite cdp zsb nc [us (octz wdown) up1 [a1; a2']] [] 0 up2 0 (X.THead 0 true) 0 _ up2 eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _))); [eapply Wh; reflexivity|exact (cov nc eq_refl eq_refl)|reflexivity|exact Ga]. }
  destruct P1 as (v & Sv & Av). exists v. split; [exact Sv|]. split; [exact Av|].
  (* the origin *)
  eapply gets_on; [exact (or_sides_c 1 _ _ _ _ _ _ _ _ _ _ Av eq_refl O2' coc)|]. intros x1 Nx1.
  eapply gets_on; [eapply (or_c 1 _ _ _ _ _ _ _ _ _ (N (Some (Obj w2 true false true [] false true d2 (Some v2) ur1)) (Some uk1) wtext false (ur1 ++ ur2) wdown false kback [k1; k2] [e1; e2] G2) Nx1 eq_refl); [|apply cover_flat; [vm_compute; reflexivity|exact M2]]|].
  { destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U2) as (ou & En). refine (NB.BOld _ _ _ (WBase _ _ _ _ (OAnswer cdr _ _ wtext [] wpost wresp _ wresp_ok Hw2 _ _)) _); [exact (NAnswer wtext [] false w2 false true d2 (Some v2) ur1 (Some uk1) [] (ur1 ++ ur2) wdown false kback [k1; k2] [e1] G2 ltac:(discriminate))| |vm_compute; reflexivity|].
    - eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U2)|]. split; [reflexivity|]. intros _. do 3 eexists. exact En.
    - intros x e y Ex _ Ph _ _. cbn in Ex. injection Ex as <-. cbn [o_c] in Ph. rewrite En in Ph. injection Ph as <-. exact Logic.I. }
  intros x2 Nx2. eapply gets_on; [exact (or_sides_c 1 _ _ _ _ _ _ _ _ _ _ Nx2 eq_refl (finish uk1 uk2 w2 v2 uk2 d2 ur1 (Some uk1) (ur1 ++ ur2) wdown wtext [k1; k2] [e1; e2] G2 _ _ _ _ _ _ _ _ U2 (or_intror eq_refl) ltac:(discriminate)) cod)|]. cbn [len Nat.pred]. fold od. intros x3 Nx3.
  (* the response *)
  eapply gets_on; [apply (old_c 1 _ _ _ _ T0 _ _ _ _ _ (us (octz wdown ++ octz wtext) (up1 ++ up2) [a1; a2']) Nx3 (X.PRecv cdp _ nc [us (octz wdown) (up1 ++ up2) [a1; a2']] [] (Some (X.Tx 0 up2 (len up2) (X.THead 0 true))) 0 _ (octz wtext) eq_refl eq_refl eq_refl ltac:(discriminate))); [eapply Wh; reflexivity|exact (cov nc eq_refl eq_refl)|reflexivity|exact Gb]|]. intros x4 Nx4.
  set (sr2 := [(0, Some (0, 1))]). set (ug := octz (wdown ++ wtext)). set (ur := X.Uc ug (n1 + n1) (up1 ++ up2) true [a1; a2'] [rd1; X.Rd n1 None true 1]).
  eapply gets_on; [apply (old_c 1 _ _ _ _ T0 _ _ _ _ (X.P nw [ur] (Some (X.Tx 0 up2 (len up2) (X.TBody 0 (X.FLen 5) X.Plain false))) sr2) ur Nx4); [|eapply Wh; reflexivity|exact (cov nw eq_refl eq_refl)|reflexivity|exact Gb]|].
  { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb nc nw [us (octz wdown ++ octz wtext) (up1 ++ up2) [a1; a2']] [] 0 up2 (len up2) 0 true _ whead_read (X.Deci (Some 5%Z) false false) wpost o2 wline X.Plain [(n_length, [x35])] false [] [] [] eq_refl _ _ _ Hd eq_refl (A5 _) A6 eq_refl _ (Forall_nil _) _) _ _); [vm_compute; reflexivity|vm_compute; discriminate|vm_compute; discriminate|discriminate| |vm_compute; reflexivity].
    cbv zeta. rewrite (down1' : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o2) = wdown). exact (NAnswer wdown [] true s2 false true b2 (Some m2) cfull None [] cfull [] false (cback Processed) [l2] [] (cevents Processed) ltac:(discriminate)). }
  intros x5 Nx5. eapply gets_on; [apply (old_c 1 _ _ _ _ T0 _ _ _ _ (X.P nx [both a2'] (Some (X.Tx 0 up2 (len up2) (X.TDone 0 false))) sr2) (both a2') Nx5); [|eapply Wh; reflexivity|exact (cov nx eq_refl eq_refl)|reflexivity|exact Gb]|].
  { refine (X.PData cdp zsb nw nx [ur] sr2 0 up2 (len up2) 0 (X.FLen 5) X.Plain false ur 5 whello (X.FLen 0) eq_refl (X.EatLen 5 (SW.codes "hello"%string) [] ltac:(discriminate) ltac:(vm_compute; discriminate)) _).
    cbv zeta. change (X.piece whello Whole nw nx). apply (X.NPiece whello Whole s2 false [] true b2 (Some m2) cfull None wdown cfull [] false (cback Processed) [l2] [] (cevents Processed) 0 wdown). left. discriminate. }
  intros x6 Nx6. eapply gets_on; [apply (old_c 1 _ _ _ _ T0 _ _ _ _ _ (both a2') Nx6 (X.PKeep cdp zsb nx [both a2'] sr2 0 up2 0 _ eq_refl eq_refl)); [eapply Wh; reflexivity|exact (cov nx eq_refl eq_refl)|reflexivity|exact Gb]|]. intros x7 Nx7.
  eapply gets_on; [refine (csides_c 1 _ _ _ _ T0 _ _ _ nz _ _ _ _ Nx7 (CsS _ _ _ _ (CsS _ _ _ ny (Cs0 _ _) _) _) (cov nz eq_refl eq_refl) Gb)|].
  { exact (NPass cdp s2 true false true whello [] false true _ (Some m2) cfull None wdown cfull [] false (cback Processed) [l2] _ (cevents Processed) ltac:(discriminate)). }
  { exact (NSend cdp (Obj s2 true false true [] false true b2 (Some m2) cfull) None wtext [] cfull [] false (cback Processed) [l2] _ (cevents Processed) ltac:(discriminate)). }
  intros x8 Nx8. eapply gets_on; [apply (client_c 1 _ _ _ _ _ _ _ _ (XcArrive wtext) Nx8); [|exists []; reflexivity|reflexivity]|].
  { apply ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I]. }
  intros x9 Nx9. apply (client_c 1 _ _ _ _ _ _ _ _ (XcRead 0 rs2 0 n2 true MSend) Nx9); [|exists []; reflexivity|reflexivity].
  apply ks; [reflexivity| |].
  - split; [left; reflexivity|]. exists crq, [], CKeep. split; [reflexivity|]. split; [exact (readsk ro)|]. split; vm_compute; reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists crq, []. split; [reflexivity|vm_compute; reflexivity].
Qed.

(** ** The whole of it *)
(** Client 2 is in the middle of its body. *)
Record Halted (w : world) : Prop := mkHalted {
  ha_ev : w_ev w 2 = uh;
  ha_body : exists at0, In_body w 2 at0 (kh cpart);
  ha_class : RequestContentProcessed (side_ w 2) 0 57 /\ RequestContentPending (side_ w 2) 0 58;
  ha_none : s_lives (side_ w 2) = [] /\ q_tx (m_cl (w_px w) 2) = None /\ s_resp (side_ w 2) = [] }.
Lemma halted_at w m0 q lh tr : Start cpart m0 q lh tr -> w_ev w 2 = uh -> m_cl (w_px w) 2 = Cl (halfway m0 q lh tr) None [] -> Halted w.
Proof.
  intros S E Q. split; rewrite ?Q; [exact E| |exact (half_classes _ _ _ _ S)|repeat split]. exists m0. unfold In_body. rewrite Q. eexists. repeat split.
Qed.
Theorem chunks_beside_near : exists h n0 n1 n2 M L, hist h M /\ n0 <= n1 /\ n1 <= n2 /\ n2 <= M /\
  (* client 0 has its response; its connection to the origin is open and free *)
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ w_ev (h n0) 2 = []) /\
  (* client 2 is in its body: no connection is used for it *)
  (Halted (h n1) /\ m_cs (w_px (h n1)) = [first_] /\ w_ev (h n1) 1 = []) /\
  (* the body of client 1 is decoded, and its request written on the connection that client 0 had; the origin has read one request *)
  (w_ev (h n2) 1 = uq /\ (exists l, Decoded (side_ (h n2) 1) l) /\ (exists u, m_cs (w_px (h n2)) = [u] /\ X.u_wire u = up1 ++ up2 /\ X.u_att u = [a1; a2']) /\
   len (s_lives (w_or (h n2) 0)) = 1 /\ s_resp (side_ (h n2) 1) = [] /\ Halted (h n2)) /\
  (* client 1 has the response of the origin, and client 2 is where it was *)
  (w_ev (h M) 1 = uB /\ m_cs (w_px (h M)) = [both a2'] /\ m_who (w_px (h M)) 0 = [0; 1] /\ (exists l, Decoded (side_ (h M) 1) l) /\ len (s_lives (w_or (h M) 0)) = 2 /\ s_resp (w_or (h M) 0) = both_given /\
   made_by (h M) 1 0 (Passed 0 1 1) /\ Halted (h M)) /\
  blrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)] /\ Sendable hostb (w_px (h M)) /\ (forall k, 3 <= k -> w_ev (h M) k = [] /\ m_cl (w_px (h M)) k = Cl s0 None []) /\
  (* for the latest model ([OldTwo]) *)
  (forall k, Near (side_ (h M) k)) /\ Near (w_or (h M) 0) /\ forall k, In (w_ev (h M) k) [[]; tA; uB; uh].
Proof.
  destruct (RT.first_done ro lv) as (h0 & n0 & A & o & H0 & F0). pose proof (phist_chunks _ _ _ _ _ _ H0) as Hc.
  destruct (half_sent _ _ _ F0) as (m0 & q & lh & tr & St0 & (a & Sa & Aa)). destruct (hist_on_c _ _ _ Hc Sa) as (h1 & n1' & H1 & L1 & E1 & E1').
  destruct (RT.fi_rest _ _ _ F0 1 ltac:(discriminate)) as (R1 & R2 & R3). pose proof (RT.at_rest _ _ _ _ _ _ _ _ _ Aa) as Ra. pose proof (RT.at_px _ _ _ _ _ _ _ _ _ Aa) as Pa.
  assert (Qa : m_cl (w_px a) 2 = Cl (halfway m0 q lh tr) None []) by (destruct (m_cl (w_px a) 2) as [x y z] eqn:Q; unfold as_one in Pa; rewrite Q in Pa; cbn [q_n q_tx q_src] in Pa; congruence).
  assert (Ma : m_cs (w_px a) = [first_]) by exact (f_equal X.p_cs Pa).
  assert (Who : forall w l, Basic_c cdp cdr hostb w -> forall u, m_cs (w_px w) = [u] -> m_who (w_px w) 0 = [0] ++ repeat l (len (X.u_att u) - 1) \/ ~ (exists n, m_who (w_px w) 0 = [0] ++ repeat l n)).
  { intros w l B u Eu. destruct (Nat.eq_dec (len (m_who (w_px w) 0)) 0) as [Z|Z]; [right; intros (n & En); rewrite En in Z; discriminate Z|]. destruct (list_eq_dec Nat.eq_dec (m_who (w_px w) 0) ([0] ++ repeat l (len (X.u_att u) - 1))) as [D|D]; [left; exact D|right]. intros (n & En). apply D.
    pose proof (po_who _ _ (body_all _ _ _ (bc_px _ _ _ _ B)) 0) as Q. unfold asked_on in Q. rewrite Eu, En in Q. cbn [nth_error] in Q. rewrite En. f_equal. f_equal. cbn [app len] in Q. rewrite repeat_length in Q. lia. }
  assert (Ba : Basic_c cdp cdr hostb a) by (rewrite <- E1'; exact (basic_chunks _ _ _ _ _ _ n1' H1 (le_n _))).
  assert (Wa : m_who (w_px a) 0 = [0]) by (destruct (Who a 2 Ba _ Ma) as [D|D]; [exact D|exfalso; apply D; destruct (RT.at_who _ _ _ _ _ _ _ _ _ Aa) as (n & En); eauto]).
  assert (T1 : forall k, k <> 1 -> q_tx (m_cl (w_px a) k) = None).
  { intros k N1. destruct (Nat.eq_dec k 2) as [->|N2]; [rewrite Qa; reflexivity|]. rewrite (proj2 (proj2 (Ra k N2))). destruct k as [|k]; [rewrite (RT.fi_px _ _ _ F0); exact (proj1 (proj2 (proj2 (RT.fi_side _ _ _ F0))))|]. rewrite (proj2 (proj2 (RT.fi_rest _ _ _ F0 (Datatypes.S k) ltac:(discriminate)))). reflexivity. }
  destruct (Ra 1 ltac:(discriminate)) as (X1 & X2 & X3). pose proof (RT.at_self a 1 [0] ltac:(rewrite X1, X2, R1, R2; reflexivity) ltac:(exists 0; exact Wa)) as A1. rewrite X1, R1, (RT.at_or _ _ _ _ _ _ _ _ _ Aa) in A1.
  replace (as_one (w_px a) 1) with (X.P s0 [first_] None []) in A1 by (unfold as_one; rewrite X3, R3, Ma; reflexivity).
  destruct (whole_sent _ _ _ _ _ _ _ F0 T1 A1) as (l & na & nb & ob & k1 & k2 & Dn & Db & Lo & _ & Ro & Rn & _ & (Nrb & Nro) & (b & Sb & Ab & (c & Sc & Ac))).
  rewrite <- E1' in Sb. destruct (hist_on_c _ _ _ H1 Sb) as (h2 & n2' & H2 & L2 & E2 & E2'). rewrite <- E2' in Sc. destruct (hist_on_c _ _ _ H2 Sc) as (h & M & H & L3 & E3 & E3').
  assert (Bc : Basic_c cdp cdr hostb c) by (rewrite <- E3'; exact (basic_chunks _ _ _ _ _ _ M H (le_n _))).
  pose proof (RT.at_px _ _ _ _ _ _ _ _ _ Ab) as Pb. pose proof (RT.at_px _ _ _ _ _ _ _ _ _ Ac) as Pc. assert (Mc : m_cs (w_px c) = [both a2']) by exact (f_equal X.p_cs Pc).
  assert (Wc : m_who (w_px c) 0 = [0; 1]) by (destruct (Who c 1 Bc _ Mc) as [D|D]; [exact D|exfalso; apply D; destruct (RT.at_who _ _ _ _ _ _ _ _ _ Ac) as (n & En); eauto]).
  destruct (run_blrun _ _ _ (bc_px _ _ _ _ Bc)) as (L & RL).
  assert (Hl : forall w, (w_ev w 2 = w_ev a 2 /\ w_cl w 2 = w_cl a 2 /\ m_cl (w_px w) 2 = m_cl (w_px a) 2) -> Halted w) by (intros w (Y1 & _ & Y3); apply (halted_at w m0 q lh tr St0); [rewrite Y1; exact (RT.at_ev _ _ _ _ _ _ _ _ _ Aa)|rewrite Y3; exact Qa]).
  exists h, n0, n1', n2', M, L. split; [exact H|]. split; [exact L1|]. split; [exact L2|]. split; [exact L3|].
  rewrite (E3 n0), (E3 n1'), (E3 n2') by lia. rewrite (E2 n0), (E2 n1') by lia. rewrite (E1 n0) by lia. rewrite E1', E2', E3'.
  split; [split; [exact (RT.fi_ev _ _ _ F0)|split; [exact (RT.fi_cs _ _ _ F0)|exact (proj1 (RT.fi_rest _ _ _ F0 2 ltac:(discriminate)))]]|].
  split; [split; [apply Hl; auto|split; [exact Ma|rewrite X1; exact R1]]|].
  assert (Nb : side_ b 1 = na) by exact (f_equal X.p_n Pb). assert (Nc : side_ c 1 = nb) by exact (f_equal X.p_n Pc).
  split.
  { split; [exact (RT.at_ev _ _ _ _ _ _ _ _ _ Ab)|]. split; [exists l; rewrite Nb; exact Dn|]. split; [eexists; split; [exact (f_equal X.p_cs Pb)|split; reflexivity]|]. split.
    - rewrite (RT.at_or _ _ _ _ _ _ _ _ _ Ab). destruct (RT.fi_or _ _ _ F0) as (_ & (k0 & G & -> & _)). reflexivity.
    - split; [|apply Hl; exact (RT.at_rest _ _ _ _ _ _ _ _ _ Ab 2 ltac:(discriminate))]. rewrite Nb. exact Rn. }
  split.
  { split; [exact (RT.at_ev _ _ _ _ _ _ _ _ _ Ac)|]. split; [exact Mc|]. split; [exact Wc|]. split; [exists l; rewrite Nc; exact Db|]. rewrite (RT.at_or _ _ _ _ _ _ _ _ _ Ac). split; [rewrite Lo; reflexivity|]. split; [exact Ro|].
    split; [|apply Hl; exact (RT.at_rest _ _ _ _ _ _ _ _ _ Ac 2 ltac:(discriminate))]. cbn [made_by]. rewrite (f_equal X.p_src Pc : q_src (m_cl (w_px c) 1) = [(0, Some (0, 1))]), Mc. split; [left; reflexivity|]. eexists _, rd2. repeat split. }
  split; [exact RL|]. split; [rewrite (body_loans _ _ _ _ 0 RL), Wc; unfold nos; rewrite Mc; reflexivity|].
  assert (Far : forall k, 3 <= k -> w_ev c k = [] /\ m_cl (w_px c) k = Cl s0 None []) by (intros k Lk; destruct (RT.at_rest _ _ _ _ _ _ _ _ _ Ac k ltac:(lia)) as (Y1 & _ & Y3), (Ra k ltac:(lia)) as (Z1 & _ & Z3), (RT.fi_rest _ _ _ F0 k ltac:(lia)) as (V1 & _ & V3); split; congruence).
  split; [|split; [exact Far|split; [|split; [rewrite (RT.at_or _ _ _ _ _ _ _ _ _ Ac); exact Nro|]]]].
  3: { intros [|[|[|k]]]; [|rewrite (RT.at_ev _ _ _ _ _ _ _ _ _ Ac); cbn; auto| |rewrite (proj1 (Far (Datatypes.S (Datatypes.S (Datatypes.S k))) ltac:(lia))); left; reflexivity].
       - rewrite (proj1 (RT.at_rest _ _ _ _ _ _ _ _ _ Ac 0 ltac:(discriminate))), (proj1 (Ra 0 ltac:(discriminate))), (RT.fi_ev _ _ _ F0). cbn. auto.
       - rewrite (proj1 (RT.at_rest _ _ _ _ _ _ _ _ _ Ac 2 ltac:(discriminate))), (RT.at_ev _ _ _ _ _ _ _ _ _ Aa). cbn. auto. }
  2: { intros [|[|[|k]]]; [|rewrite Nc; exact Nrb| |unfold side_; rewrite (proj2 (Far (Datatypes.S (Datatypes.S (Datatypes.S k))) ltac:(lia))); exact near0]; unfold side_.
       - rewrite (proj2 (proj2 (RT.at_rest _ _ _ _ _ _ _ _ _ Ac 0 ltac:(discriminate)))), (proj2 (proj2 (Ra 0 ltac:(discriminate)))), (RT.fi_px _ _ _ F0). exact (RT.fi_near _ _ _ F0).
       - rewrite (proj2 (proj2 (RT.at_rest _ _ _ _ _ _ _ _ _ Ac 2 ltac:(discriminate)))), Qa. near. }
  (* what was sent can be passed on *)
  apply (sendable_told cdp cdr hostb cdp_contracts c host_ok Bc). intros k i x Ex. unfold Began in Ex.
  assert (Ev : w_ev c k = uB \/ w_ev c k = uh \/ w_ev c k = tA \/ w_ev c k = []).
  { destruct (Nat.eq_dec k 1) as [->|N1]; [left; exact (RT.at_ev _ _ _ _ _ _ _ _ _ Ac)|right]. rewrite (proj1 (RT.at_rest _ _ _ _ _ _ _ _ _ Ac k N1)). destruct (Nat.eq_dec k 2) as [->|N2]; [left; exact (RT.at_ev _ _ _ _ _ _ _ _ _ Aa)|right].
    rewrite (proj1 (Ra k N2)). destruct k as [|k]; [left; exact (RT.fi_ev _ _ _ F0)|right; exact (proj1 (RT.fi_rest _ _ _ F0 (Datatypes.S k) ltac:(discriminate)))]. }
  destruct Ev as [Ev|[Ev|[Ev|Ev]]]; rewrite Ev in Ex; destruct i as [|[|i]]; try discriminate Ex; injection Ex as <-; vm_compute; reflexivity.
Qed.
Theorem chunks_beside : exists h n0 n1 n2 M L, hist h M /\ n0 <= n1 /\ n1 <= n2 /\ n2 <= M /\
  (* client 0 has its response; its connection to the origin is open and free *)
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ w_ev (h n0) 2 = []) /\
  (* client 2 is in its body: no connection is used for it *)
  (Halted (h n1) /\ m_cs (w_px (h n1)) = [first_] /\ w_ev (h n1) 1 = []) /\
  (* the body of client 1 is decoded, and its request written on the connection that client 0 had; the origin has read one request *)
  (w_ev (h n2) 1 = uq /\ (exists l, Decoded (side_ (h n2) 1) l) /\ (exists u, m_cs (w_px (h n2)) = [u] /\ X.u_wire u = up1 ++ up2 /\ X.u_att u = [a1; a2']) /\
   len (s_lives (w_or (h n2) 0)) = 1 /\ s_resp (side_ (h n2) 1) = [] /\ Halted (h n2)) /\
  (* client 1 has the response of the origin, and client 2 is where it was *)
  (w_ev (h M) 1 = uB /\ m_cs (w_px (h M)) = [both a2'] /\ m_who (w_px (h M)) 0 = [0; 1] /\ (exists l, Decoded (side_ (h M) 1) l) /\ len (s_lives (w_or (h M) 0)) = 2 /\ s_resp (w_or (h M) 0) = both_given /\
   made_by (h M) 1 0 (Passed 0 1 1) /\ Halted (h M)) /\
  blrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)] /\ Sendable hostb (w_px (h M)) /\ forall k, 3 <= k -> w_ev (h M) k = [] /\ m_cl (w_px (h M)) k = Cl s0 None [].
Proof.
  destruct chunks_beside_near as (h & n0 & n1 & n2 & M & L & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & _). exists h, n0, n1, n2, M, L. auto 12.
Qed.

(** What the general theorems say of its last moment.  Request 1 that the
    origin has read on the connection is request 0 of client 1, which was sent
    in chunks; nginx wrote it with a length; the content is "hi" at each of
    the four places.  Of client 2 nothing was lent, and the one octet that is
    decoded is at place 57 of its connection. *)
Theorem chunks_told : exists h M L, hist h M /\ let w := h M in blrun cdp zsb (w_px w) L /\ Sendable hostb (w_px w) /\
  (exists lo d, nth_error (s_lives (w_or w 0)) 1 = Some lo /\ nth_error (loans 0 L) 1 = Some (1, 0) /\ Began w 1 0 (crq, ctext, 0) /\ field_values s_transfer_encoding (req_fields crq) <> [] /\ req_body crq = [x68; x69] /\
     NgxJoint.Held (l_end lo) d /\ req_body d = [x68; x69] /\ req_trailers d = []) /\
  (exists a q cl, Attempt w 0 1 a 1 /\ X.a_no a = 0 /\ IVLife.SentText.Text (X.a_text a) q cl /\ DMJoint.NoChunk.Unchunked q /\ req_body q = [x68; x69] /\ req_trailers q = []) /\
  (exists at0, In_body w 2 at0 (kh cpart) /\ Unlent (w_px w) 2 0 /\ Began w 2 0 (crq, ctext, 0) /\ BSC.k_out (kh cpart) = NgxContent.ContentBytes NgxContent.d0 cpart (stands at0) 58 /\
     forall n e y, nth_error (s_resp (side_ w 2)) n = Some e -> e_final e = true -> made_by w 2 n y -> y = Self).
Proof.
  destruct chunks_beside as (h & n0 & n1 & n2 & M & L & H & _ & _ & _ & _ & _ & _ & (E1 & Ec & Wh & _ & Ln & _ & _ & Ha) & RL & Lo & Se & _). exists h, M, L. split; [exact H|]. cbv zeta. pose proof (basic_chunks _ _ _ _ _ _ M H (le_n _)) as B.
  assert (B1 : Began (h M) 1 0 (crq, ctext, 0)) by (unfold Began; rewrite E1; reflexivity). assert (Hi : req_body crq = [x68; x69]) by reflexivity.
  do 2 (split; [assumption|]). split; [|split].
  - destruct (nth_error (s_lives (w_or (h M) 0)) 1) as [lo|] eqn:El; [|apply nth_error_None in El; rewrite Ln in El; lia].
    destruct (one_body cdp cdr hostb cdp_contracts cdr_contracts ltac:(discriminate) _ L 0 1 lo B Se RL El) as (k & i & x & d & E & Ex & Hd & Bd & Td). rewrite Lo in E. injection E as <- <-. assert (x = (crq, ctext, 0)) as -> by (unfold Began in *; congruence).
    exists lo, d. split; [reflexivity|]. split; [rewrite Lo; reflexivity|]. split; [exact B1|]. split; [vm_compute; discriminate|]. split; [exact Hi|]. split; [exact Hd|]. split; [exact Bd|exact Td].
  - destruct (attempt_known cdp cdr hostb _ 0 _ 1 a2' B (eq_trans (f_equal (fun l => nth_error l 0) Ec) eq_refl) eq_refl) as (k & At). assert (k = 1) as -> by (destruct At as (_ & _ & _ & W); rewrite Wh in W; injection W as <-; reflexivity).
    destruct (proxy_wrote cdp cdr hostb cdp_contracts ltac:(discriminate) _ _ _ _ _ B Se At) as (l & x & q & cl & _ & Ex & T & U & Bq & Tq). change (X.a_no a2') with 0 in Ex. assert (x = (crq, ctext, 0)) as -> by (unfold Began in *; congruence).
    exists a2', q, cl. do 4 (split; [first [assumption|reflexivity]|]). split; [exact Bq|exact Tq].
  - destruct Ha as [Ev (at0 & I) _ (Z & _ & _)]. exists at0. split; [exact I|]. destruct (mid_body cdp cdr hostb cdp_contracts _ _ _ _ B I) as ((_ & _ & O) & _ & U & S). rewrite Z in *. split; [exact U|]. split; [unfold Began; rewrite Ev; reflexivity|]. split; [exact O|].
    intros n e y En Fe My. exact (S n e y En Fe (Nat.le_0_l _) My).
Qed.
End WIT.

(** ** A body that is refused, beside the others (D1-15)
    The pool of that last moment, and a client 3 that is no client of [hist]:
    it sends "X" where the size of a chunk should be.  So this is a run of the
    pool alone ([goes_b]), with no client's rule. *)
Definition only_ (k : nat) (m m' : mst) : Prop := m_cs m' = m_cs m /\ (forall j, j <> k -> m_cl m' j = m_cl m j) /\ q_tx (m_cl m' k) = q_tx (m_cl m k) /\ q_src (m_cl m' k) = q_src (m_cl m k).
Lemma pool_sides m k a b : brun cdp zsb m -> csides cdp a b -> q_n (m_cl m k) = a -> exists m', goes_b cdp zsb m m' /\ q_n (m_cl m' k) = b /\ only_ k m m'.
Proof.
  intros R Z E. assert (Put : forall m1 d, goes_b cdp zsb m m1 -> only_ k m m1 -> Y.pbody cdp zsb (as_one m1 k) (X.P d (m_cs m1) (q_tx (m_cl m1 k)) (q_src (m_cl m1 k))) -> exists m', goes_b cdp zsb m m' /\ q_n (m_cl m' k) = d /\ only_ k m m').
  { intros m1 d G (O1 & O2 & O3 & O4) S. exists (after m1 k (X.P d (m_cs m1) (q_tx (m_cl m1 k)) (q_src (m_cl m1 k)))). split; [|split; [rewrite after_at; reflexivity|split; [exact O1|split; [intros j N; rewrite after_off by exact N; exact (O2 j N)|rewrite after_at; split; assumption]]]].
    refine (GBS _ _ _ m1 k _ G S _). intros j c N T. split; [reflexivity|]. intros T'. exact (N (body_single _ _ _ (goes_b_run _ _ _ _ G R) _ _ _ T T')). }
  induction Z as [|b d _ IH S|b d _ IH S]; [exists m; split; [apply GB0|split; [exact E|repeat split]]|..]; destruct IH as (m1 & G & <- & O); apply (Put m1 d G O).
  - exact (Y.YOld _ _ _ _ (DMNgxProxy.NgxProxyWide.WBase _ _ _ _ (X.PSide _ _ _ _ _ _ _ S) (fun _ => CX.side_not_headed _ _ _ S)) (side_resp _ _ _ S)).
  - exact (Y.YChunk _ _ (as_one m1 k) _ d S eq_refl).
Qed.
Theorem bad_beside m : brun cdp zsb m -> m_cl m 3 = Cl s0 None [] -> exists m1 n', goes_b cdp zsb m m1 /\ only_ 3 m m1 /\ NB.chunk cdp (q_n (m_cl m1 3)) n' /\ Cuts (q_n (m_cl m1 3)) n' 400 /\
  let m2 := chunks_on m1 3 n' in goes_b cdp zsb m m2 /\ only_ 3 m m2 /\ forall s', goes_b cdp zsb m2 s' -> s_lives (q_n (m_cl s' 3)) = [] /\ Unlent s' 3 0.
Proof.
  intros R E. destruct (to_bad Kp Lp) as (s1 & s2 & Z & C & q & lh & tr & m0 & Es & _). destruct (pool_sides m 3 _ _ R Z (f_equal q_n E)) as (m1 & G & Q & O). rewrite <- Q in C. pose proof (goes_b_run _ _ _ _ G R) as R1.
  assert (Cu : Cuts (q_n (m_cl m1 3)) s2 400).
  { destruct (cut_step _ _ s2 _ (EBody cbad) C (f_equal s_cur Es) eq_refl eq_refl) as [(W & p & x & X0)|(z & Cu)]; [discriminate X0|]. pose proof Cu as (o & o' & at0 & c & e & _ & _ & _ & _ & _ & Rf & Eo & _ & _ & _ & Pe & _). rewrite Es in Eo. injection Eo as <-. cbn in Pe. injection Pe as <-. inversion Rf; subst; exact Cu. }
  destruct (chunk_apart _ _ _ 3 _ R1 C) as (R2 & Cs & _ & Ot & Cl3 & _ & Li & _). destruct O as (O1 & O2 & O3 & O4).
  assert (Li1 : s_lives s2 = []) by (rewrite Es; reflexivity). rewrite Li1 in Li.
  exists m1, s2. split; [exact G|]. split; [repeat split; assumption|]. split; [exact C|]. split; [exact Cu|]. cbv zeta. split; [|split].
  - refine (GBS _ _ _ m1 3 (X.P s2 (m_cs m1) (q_tx (m_cl m1 3)) (q_src (m_cl m1 3))) G (Y.YChunk _ _ (as_one m1 3) _ s2 C eq_refl) _). intros j c N T. split; [reflexivity|]. intros T'. exact (N (body_single _ _ _ R1 _ _ _ T T')).
  - split; [rewrite Cs; exact O1|]. split; [intros j N; rewrite (Ot j N); exact (O2 j N)|]. rewrite Cl3. split; assumption.
  - intros s' G'. destruct (cut_unsent _ _ _ _ _ _ _ R1 C Cu G') as (_ & L & U). rewrite <- Li in L, U. split; [exact L|exact U].
Qed.

