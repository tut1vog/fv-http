(** * DELTA-D3-B (file HapFileTwo): two clients, one connection to nginx, 65 s

    An execution of [HapFileWorld.jhist] with keepalive_timeout 65 s, the value
    of the configuration that comes with nginx, and the other limits at their
    defaults.

    - Client 0 sends one request.  HAProxy opens connection 0; a worker of nginx
      accepts it, reads the request, answers with the file, and keeps the
      connection; HAProxy reads the response, gives it to client 0, and the
      connection goes to the pool.
    - Client 1 does the same on connection 1 (a first request gets no
      connection that had only one before), and then sends another one.  This
      gets connection 0.
    - So on connection 0 nginx has read two requests, of two clients, and has
      made two responses ([shared]); each side has its own numbers and its own
      record of them, and here the two agree ([PairsAsMade], [Texts]).
    - Then nothing comes for 65 s.  The timer of connection 0 ends, the worker
      closes it, the end arrives, and HAProxy takes the connection out of its
      pool ([closed_65]).

    All of it is one execution ([shared_then_closed]): the octets of HAProxy
    are what nginx reads, those of nginx are what HAProxy reads.  The requests
    and the file are chosen; no program was run.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders HapReq.
From FvHttp Require HapResp HapFwd PCHapStage NgxPassed.
From NginxFV Require SpecRequestInit SpecBodyEnd SpecJoin SpecHeadersIn.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapCandFns IVHapCand HapNext HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose Service Hist.
From DMHaproxy Require Import HapProxy HapFacts HapNormal HapPool HapPoolLine HapPoolFacts HapPoolTwo HapOwner.
From FvNgxBridge Require IVNgxSemCall IVNgxSemRun IVNgxCaller IVNgxCallerRun.
From DMNginx Require NgxChunkNormal NgxOrigin NgxFile NgxFileRun NgxFileTwo NgxServerTwo.
From DMNginx Require Import NgxTimes NgxCaps NgxServer.
From IVLife Require Import SentText.
From DMJoint Require Import HapFileWorld HapFileFacts.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation b := String.list_byte_of_string (only parsing).
Local Abbreviation len := List.length.
Local Existing Instance keep65.
Module N2 := DMNginx.NgxServerTwo.
Module F2 := DMNginx.NgxFileTwo.

Local Abbreviation Jhist := (jhist unit stg kfw 1024 thr0 3 dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag).
Local Abbreviation Jstep := (jstep unit stg kfw 1024 thr0 3 dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag).
Local Abbreviation Sstep := (sstep dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag).
Local Abbreviation Mstep := (mstep unit stg kfw 1024 thr0 3).
Local Abbreviation Hstep := (hstep unit stg kfw 1024).
Local Abbreviation J := (Joined unit).
Local Abbreviation view := HapPoolTwo.view.

(** ** The response of nginx, and as HAProxy reads it *)
Definition nback : bytes := F2.t_200.
Definition nresp : resp := Resp (b "HTTP/1.1") 200 [(DMNginx.NgxOrigin.n_length, b "5")] (b "hello") [] false.
Lemma nresp_ok : out_ok nresp.
Proof. split; try reflexivity; [split; [split; apply Nat.leb_le; vm_compute; reflexivity|discriminate]|]. exists [], DMNginx.NgxOrigin.n_length, 5, []. repeat split; try (vm_compute; reflexivity). right. reflexivity. Qed.

(** ** Both sides at once *)
Definition Reach (j : joint unit) : Prop := exists h M, Jhist h M /\ h M = j.
Lemma reach_step j j' : Reach j -> Jstep j j' -> Reach j'.
Proof. intros (h & M & H & <-) S. exists (goes_on h M j'), (Datatypes.S M). split; [exact (hist_on _ _ _ _ _ H S)|apply goes_last]. Qed.
Lemma reach_fit m s : Reach (J m s) -> Fit unit (J m s) /\ Good dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag s.
Proof.
  intros (h & M & H & E). split.
  - rewrite <- E. exact (fit_all _ _ _ _ _ _ _ _ _ _ _ _ N2.one_req h M M H (le_n M)).
  - change s with (j_srv unit (J m s)). rewrite <- E. exact (srv_good _ _ _ _ _ _ _ _ _ _ _ _ N2.one_req h M M H (le_n M)).
Qed.
(** HAProxy is as [d] says, and nginx is in [s] and has closed nothing. *)
Definition At (s : server) (d : view) : Prop := exists m, Reach (J m s) /\ Sees m d /\ forall c, a_told (w_ln s c) = None.

(** *** HAProxy goes on *)
Lemma at_hap s d d' : At s d -> (forall m, Sees m d -> exists m', Mstep m m' /\ Sees m' d') -> (forall c, starts (u_in (getu d' c)) (here (w_ln s c))) -> At s d'.
Proof.
  intros (m & R & V & T) Q I. destruct (Q m V) as (m' & S & V'). exists m'. split; [|auto]. refine (reach_step _ _ R (JsHap _ _ _ _ _ _ _ _ _ _ _ _ (J m s) m' S _)). split.
  - intros c. unfold from_server. rewrite (se_up _ _ V'). exact (I c).
  - intros c. right. left. exact (T c).
  - intros c E. rewrite (se_gone _ _ V') in E. discriminate E.
Qed.
Lemma at_same s d d' : At s d -> (forall m, Sees m d -> exists m', Mstep m m' /\ Sees m' d') -> (forall c, u_in (getu d' c) = u_in (getu d c)) -> At s d'.
Proof.
  intros A Q I. apply (at_hap _ _ _ A Q). intros c. rewrite I. destruct A as (m & R & V & _). pose proof (ft_read _ _ (proj1 (reach_fit _ _ R)) c) as F. unfold from_server in F. cbn [j_hap] in F. rewrite (se_up _ _ V) in F. exact F.
Qed.
Lemma at_keep s d k c y : At s d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> Plain unit (getu d (no c)) (no k) y /\ (used (getu d (no c)) = false -> Still unit (getu d (no c)) y) ->
  held (next d k c y (vl d)) k -> (forall e, u_in (getu (next d k c y (vl d)) e) = u_in (getu d e)) -> At s (next d k c y (vl d)).
Proof. intros A M S P H. apply (at_same _ _ _ A). intros m V. exact (see_keep m d k c y V M S P H). Qed.
Lemma at_recv s d k c y : At s d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> Plain unit (getu d (no c)) (no k) y /\ (used (getu d (no c)) = false -> Still unit (getu d (no c)) y) ->
  held (next d k c y (vl d)) k -> (forall e, starts (u_in (getu (next d k c y (vl d)) e)) (here (w_ln s e))) -> At s (next d k c y (vl d)).
Proof. intros A M S P H. apply (at_hap _ _ _ A). intros m V. exact (see_keep m d k c y V M S P H). Qed.
Lemma at_read s d k c y : At s d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> forall a q r why, mine (getu d (no c)) (no k) = Some a -> u_res (getu d (no c)) = false -> p_res (h_p y) = true ->
  p_heap (h_p y) a = Some q -> so_resp q = Some (r, why) -> must_bind r = false -> held (next d k c y (vl d)) k -> (forall e, u_in (getu (next d k c y (vl d)) e) = u_in (getu d e)) -> At s (next d k c y (vl d)).
Proof. intros A M S a q r why X1 X2 X3 X4 X5 X6 H. apply (at_same _ _ _ A). intros m V. exact (see_read m d k c y V M S a q r why X1 X2 X3 X4 X5 X6 H). Qed.
Lemma at_back s d k c y : At s d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> forall n, free (u_back (getu d (no c))) = false -> free (p_back (h_p y)) = true -> length (u_for (getu d (no c))) = n ->
  held (next d k c y (vl d ++ [(no c, 2 <=? n)])) k -> (forall e, u_in (getu (next d k c y (vl d ++ [(no c, 2 <=? n)])) e) = u_in (getu d e)) -> At s (next d k c y (vl d ++ [(no c, 2 <=? n)])).
Proof. intros A M S n X1 X2 X3 H. apply (at_same _ _ _ A). intros m V. exact (see_back m d k c y V M S n X1 X2 X3 H). Qed.
Lemma at_take s d k c y : At s d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> forall a q, mine (getu d (no c)) (no k) = None -> p_bcur (h_p y) = Some a -> cs_heap (getc d k) a = Some q ->
  used (getu d (no c)) = false \/ (so_no q <> 0 /\ exists l, vl d = (no c, false) :: l) -> held (next d k c y (lacks (no c) (vl d))) k -> (forall e, u_in (getu (next d k c y (lacks (no c) (vl d))) e) = u_in (getu d e)) -> At s (next d k c y (lacks (no c) (vl d))).
Proof. intros A M S a q X1 X2 X3 X4 H. apply (at_same _ _ _ A). intros m V. exact (see_take m d k c y V M S a q X1 X2 X3 X4 H). Qed.

(** *** nginx goes on *)
Lemma at_srv s s' d : At s d -> Sstep s s' -> (forall c, starts (a_in (w_ln s' c)) (b_sent (u_back (getu d c)))) -> (forall c, a_end (w_ln s' c) = a_end (w_ln s c)) ->
  (forall c, a_acc (w_ln s' c) <> None -> a_acc (w_ln s c) <> None \/ used (getu d c) = true) -> (forall c, a_told (w_ln s' c) = None) -> At s' d.
Proof.
  intros (m & R & V & T) S I E N T'. exists m. split; [|auto]. refine (reach_step _ _ R (JsSrv _ _ _ _ _ _ _ _ _ _ _ _ (J m s) s' S _)). split.
  - intros c. unfold to_server. cbn [j_hap]. rewrite (se_up _ _ V). exact (I c).
  - intros c. left. exact (E c).
  - intros c X. cbn [j_hap]. rewrite (se_up _ _ V). exact (N c X).
Qed.
Lemma at_in s d c : At s d -> starts (a_in (w_ln s c)) (b_sent (u_back (getu d c))).
Proof. intros (m & R & V & _). pose proof (ft_in _ _ (proj1 (reach_fit _ _ R)) c) as F. unfold to_server in F. cbn [j_hap] in F. rewrite (se_up _ _ V) in F. exact F. Qed.
Lemma at_told s d c : At s d -> a_told (w_ln s c) = None. Proof. intros (m & _ & _ & T). exact (T c). Qed.
Lemma at_good s d : At s d -> Good dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag s. Proof. intros (m & R & _). exact (proj2 (reach_fit _ _ R)). Qed.
(** A step that leaves all lines but [c], and there what came and the ends. *)
Lemma at_one s s' d c a' : At s d -> Sstep s s' -> w_ln s' = at_ c a' (w_ln s) -> starts (a_in a') (b_sent (u_back (getu d c))) -> a_end a' = a_end (w_ln s c) -> (a_acc a' <> None -> a_acc (w_ln s c) <> None \/ used (getu d c) = true) ->
  a_told a' = None -> At s' d.
Proof.
  intros A S E I En Ac T. apply (at_srv _ _ _ A S); intros e; rewrite E; unfold at_; destruct (Nat.eqb_spec e c) as [->|]; auto; [exact (at_in _ _ e A)|exact (at_told _ _ e A)].
Qed.
Lemma at_inner s s' d c : At s d -> N2.inner c s s' -> At s' d.
Proof.
  intros A I. induction I as [|x y I IH S O]; [exact A|]. destruct O as [O1 O2 O3 O4 O5 O6 O7 O8 O9 O10].
  assert (Q : forall e, a_in (w_ln y e) = a_in (w_ln x e) /\ a_end (w_ln y e) = a_end (w_ln x e) /\ a_acc (w_ln y e) = a_acc (w_ln x e) /\ a_told (w_ln y e) = a_told (w_ln x e)) by (intros e; destruct (Nat.eq_dec e c) as [->|N]; [auto|rewrite (O4 e N); auto]).
  apply (at_srv _ _ _ IH S); intros e; destruct (Q e) as (Q1 & Q2 & Q3 & Q4); rewrite ?Q1, ?Q2, ?Q3, ?Q4; auto; [exact (at_in _ _ e IH)|exact (at_told _ _ e IH)].
Qed.

(** ** nginx serves *)
(** The worker 0 runs, and no time has passed. *)
Definition Up (s : server) : Prop := w_now s = 0 /\ w_ph s 0 = Run /\ w_clk s 0 = 0.
Definition ev0 : D.out_ev := D.OutEv 0 true F2.t_200 D.Whole.
Definition ev1 : D.out_ev := D.OutEv 1 true F2.t_200 D.Whole.
Definition role1 (l : D.life) : FR.role_st := FR.Role (D.N None (Some N2.kept_a) [] false N2.g_up F2.t_200 false D.c0 [l] [ev0] [D.Kept 0]) NgxFileRun.Live [N2.the_entry].
Definition role2 (l l' : D.life) : FR.role_st := FR.Role (D.N None (Some N2.kept_b) [] false (N2.g_up ++ N2.g_up) (F2.t_200 ++ F2.t_200) false D.c0 [l; l'] [ev0; ev1] [D.Kept 0; D.Kept 1]) NgxFileRun.Live [N2.the_entry; N2.the_entry].
(** It has answered what has come, all of the answer has arrived, and it
    waits. *)
Record Served (a : line) (i : bytes) (x : FR.role_st) : Prop := mkServed {
  sd_in : a_in a = i; sd_end : a_end a = None; sd_acc : a_acc a = Some 0; sd_or : a_or a = x; sd_out : a_out a = len (D.s_wire (FR.f_st x)); sd_why : a_why a = None;
  sd_rd : a_rd a = Some (Ent KKeep 0 keep_ms); sd_wr : a_wr a = None; sd_calm : N2.Calm i (FR.f_st x) }.
Lemma served_here a i x : Served a i x -> here a = D.s_wire (FR.f_st x).
Proof. intros [_ _ _ E O _ _ _ _]. unfold here, side_of. rewrite E, O. apply firstn_all. Qed.
Lemma serve_up s d c i y : At s d -> Up s -> a_end (w_ln s c) = None -> a_why (w_ln s c) = None -> a_acc (w_ln s c) = Some 0 -> a_in (w_ln s c) = i -> starts i (b_sent (u_back (getu d c))) ->
  (forall o, D.s_cur (side_of (w_ln s c)) = Some o -> D.o_hand o = true -> a_ok (w_ln s c) = true) -> N2.Calm i (side_of (w_ln s c)) -> N2.calms i (a_or (w_ln s c)) y ->
  D.s_cur (FR.f_st y) = None -> D.s_out (FR.f_st y) = [] -> side_read (FR.f_st y) = Some KKeep -> a_out (w_ln s c) < len (D.s_wire (FR.f_st y)) ->
  exists s', At s' d /\ Up s' /\ Served (w_ln s' c) i y /\ forall e, e <> c -> w_ln s' e = w_ln s e.
Proof.
  intros A (U1 & U2 & U3) En Wy Ac <- Sb Ok Ca Cs Cu Ou Sr Lt. destruct (N2.inner_run s c y (N2.mkReady s c (at_good _ _ A) U2 U3 Ac En Ok Ca) Cs) as (s1 & I & E1 & R1). pose proof (at_inner _ _ _ _ A I) as A1. pose proof (N2.inner_only _ _ _ I) as [O1 O2 O3 O4 O5 O6 O7 O8 O9 O10].
  destruct (N2.idle_timer s1 c R1) as (T1 & T2); [unfold side_of; rewrite E1; exact Sr|unfold side_of; rewrite E1; exact Ou|]. set (a := w_ln s1 c) in *. set (a' := carried a (len (D.s_wire (FR.f_st y))) None (a_rst a) (a_cut a)).
  assert (Ot : outer a a') by (apply OuOut; [exact (at_told _ _ c A1)|rewrite O7; exact Lt|unfold wrote, side_of; rewrite E1; apply le_n]).
  exists (Server (w_now s1) (w_clk s1) (w_ph s1) (at_ c a' (w_ln s1))). split; [|split; [|split]].
  - apply (at_one _ _ _ c a' A1 (SsOuter _ _ _ _ _ _ s1 c a' Ot) eq_refl); cbn [a' carried a_in a_end a_acc a_told]; auto. exact (at_in _ _ c A1).
  - split; cbn; [congruence|]. rewrite O3, O2. auto.
  - cbn [w_ln]. rewrite at_at. split; cbn [a' carried a_in a_end a_acc a_or a_out a_why a_rd a_wr]; try assumption; try congruence. pose proof (N2.rd_calm _ _ R1) as X. fold a in X. rewrite O5 in X. unfold side_of in X. rewrite E1 in X. exact X.
  - intros e N. cbn [w_ln]. rewrite at_off by exact N. exact (O4 e N).
Qed.
Lemma wup_up : D.zoct N2.g_up = wup. Proof. vm_compute. reflexivity. Qed.
Lemma wire_pos : 0 < len F2.t_200. Proof. apply Nat.ltb_lt. vm_compute. reflexivity. Qed.
(** The first request on a connection that it has not accepted yet. *)
Theorem serve_first s d c : At s d -> Up s -> w_ln s c = line0 -> b_sent (u_back (getu d c)) = wup -> used (getu d c) = true ->
  exists s' l, At s' d /\ Up s' /\ D.whole (D.l_end l) /\ Served (w_ln s' c) wup (role1 l) /\ forall e, e <> c -> w_ln s' e = w_ln s e.
Proof.
  intros A (U1 & U2 & U3) E0 Sn Us. destruct N2.first_one as (l & Wl & Cs). rewrite wup_up in Cs.
  set (a1 := brings line0 wup). set (s1 := Server (w_now s) (w_clk s) (w_ph s) (at_ c a1 (w_ln s))).
  assert (S1 : Sstep s s1) by (apply SsOuter; rewrite E0; apply OuIn; [reflexivity|discriminate]).
  assert (A1 : At s1 d) by (apply (at_one _ _ _ c a1 A S1 eq_refl); [rewrite Sn; apply starts_refl|rewrite E0; reflexivity|intros X; destruct (X eq_refl)|reflexivity]).
  assert (L1 : w_ln s1 c = a1) by apply at_at. set (a2 := taken (w_clk s1 0) 0 a1 (set_to (w_clk s1 0) None (side_read (side_of a1))) (set_to (w_clk s1 0) None (side_write (side_of a1)))). set (s2 := Server (w_now s1) (w_clk s1) (w_ph s1) (at_ c a2 (w_ln s1))).
  assert (S2 : Sstep s1 s2) by (unfold s2, a2; rewrite <- L1; apply SsAccept; [exact U2|rewrite L1; reflexivity|apply set_to_reset|apply set_to_reset]).
  assert (A2 : At s2 d) by (apply (at_one _ _ _ c a2 A1 S2 eq_refl); [cbn; rewrite Sn; apply starts_refl|rewrite L1; reflexivity|auto|reflexivity]).
  assert (L2 : w_ln s2 c = a2) by apply at_at.
  destruct (serve_up s2 d c wup (role1 l) A2 (conj U1 (conj U2 U3))) as (s3 & A3 & U4 & Sv & Of); rewrite ?L2; try reflexivity; try exact Cs; try exact wire_pos; [rewrite Sn; apply starts_refl|discriminate| |].
  - split; try reflexivity; [split; [exists (D.octz wup); reflexivity|vm_compute; discriminate]|cbn; lia|discriminate].
  - exists s3, l. do 4 (split; [assumption|]). intros e N. rewrite (Of e N). cbn. rewrite !at_off by exact N. reflexivity.
Qed.
(** The next one, on a connection that was kept. *)
Theorem serve_next s d c l : At s d -> Up s -> Served (w_ln s c) wup (role1 l) -> b_sent (u_back (getu d c)) = wup ++ wup ->
  exists s' l', At s' d /\ Up s' /\ D.whole (D.l_end l') /\ Served (w_ln s' c) (wup ++ wup) (role2 l l') /\ forall e, e <> c -> w_ln s' e = w_ln s e.
Proof.
  intros A U Sd Sn. pose proof U as (U1 & U2 & U3). destruct (N2.next_one l) as (l' & Wl & Cs). rewrite wup_up in Cs. destruct Sd as [D1 D2 D3 D4 D5 D6 D7 D8 D9]. set (a := w_ln s c) in *.
  set (a1 := brings a wup). set (s1 := Server (w_now s) (w_clk s) (w_ph s) (at_ c a1 (w_ln s))).
  assert (S1 : Sstep s s1) by (apply SsOuter; apply OuIn; [exact D2|discriminate]).
  assert (A1 : At s1 d) by (apply (at_one _ _ _ c a1 A S1 eq_refl); [cbn; rewrite D1, Sn; apply starts_refl|reflexivity|auto|exact (at_told _ _ c A)]).
  assert (L1 : w_ln s1 c = a1) by apply at_at.
  destruct (serve_up s1 d c (wup ++ wup) (role2 l l') A1 U) as (s3 & A3 & U4 & Sv & Of); rewrite ?L1; cbn [a1 brings a_end a_why a_acc a_in a_out]; rewrite ?D1, ?D5; unfold side_of; cbn [brings a_or]; rewrite ?D4; try reflexivity; try assumption; try exact Cs.
  - rewrite Sn. apply starts_refl.
  - intros o E _. change (a_or a1) with (a_or a) in E. rewrite D4 in E. discriminate E.
  - destruct D9 as [X1 X2 X3 X4 (X5 & X5') X6 X7]. change (a_or a1) with (a_or a). rewrite D4. split; try assumption. split; [destruct X5 as (z & Z); exists (z ++ D.octz wup); rewrite app_assoc, <- Z; unfold D.octz; apply map_app|]. rewrite length_app. lia.
  - change (a_or a1) with (a_or a). rewrite D4. exact Cs.
  - apply Nat.ltb_lt. vm_compute. reflexivity.
  - exists s3, l'. do 4 (split; [assumption|]). intros e N. rewrite (Of e N). cbn. rewrite at_off by exact N. reflexivity.
Qed.

(** ** HAProxy, step by step: [HapPoolTwo], with the octets of nginx *)
Local Ltac tidy V := match type of V with At ?s ?d => let d1 := eval vm_compute in d in let E := fresh in let V2 := fresh in assert (E : d = d1) by (vm_compute; reflexivity); pose proof (eq_ind d (At s) V d1 E) as V2; clear V E; rename V2 into V end.
Local Ltac own := intros ? ? ?X; vm_compute in X; first [discriminate X|injection X as <- _; reflexivity].
Local Ltac holds := intros [] ? ?X; vm_compute in X; first [discriminate X|injection X as <-; vm_compute; discriminate].
Local Ltac plain := split; [split; vm_compute; intros; first [reflexivity|discriminate|assumption]|intros ?X; vm_compute in X; first [discriminate X|repeat split; vm_compute; reflexivity]].
Local Ltac same := intros [|[|?e]]; vm_compute; reflexivity.
Local Ltac step V k c t lem :=
  match type of V with At _ ?d => let p := eval vm_compute in (seen d k c) in let S := fresh "S" in let V2 := fresh "V" in
    eassert (S : Hstep p _) by t; pose proof (lem _ d k c _ V ltac:(own) S) as V2; clear S V; rename V2 into V end.
Local Ltac done V := specialize (V ltac:(holds) ltac:(same)); tidy V.
Local Ltac keep V k c t := step V k c t at_keep; specialize (V ltac:(plain)); done V.
Local Ltac put V k c t := keep V k c ltac:(eapply HBack; [eapply BPut; [reflexivity|reflexivity|discriminate|cbn [s_p s_h s_c hx_eom]; t]|intros []|exact Logic.I]).
Local Ltac take V k c a := step V k c ltac:(eapply HTake with (ph := phi0); [reflexivity|reflexivity|eapply BAttach; reflexivity]) at_take;
  specialize (V a _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
Local Ltac ask V k c a :=
  keep V k c ltac:(eapply HFeed; [apply XEnter; reflexivity|left; reflexivity]);
  keep V k c ltac:(eapply HFeed; [eapply (XHead unit stg (no_undo unit) 1024 _ 0 0 (length wreq) MDone 16%N 0%N (HLine (b "GET") (b "/") (b "HTTP/1.1")) [whost]); [reflexivity|discriminate|split; [split; [vm_compute; reflexivity|vm_compute; repeat split; reflexivity]|reflexivity]]|left; reflexivity]);
  keep V k c ltac:(eapply (HStream _ _ _ _ _ _ _ a true); [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|right; reflexivity]);
  keep V k c ltac:(eapply HFeed; [eapply XDone; reflexivity|right; reflexivity]);
  keep V k c ltac:(eapply HFeed; [eapply XLeave; discriminate|right; reflexivity]).
(** The request goes out. *)
Local Ltac sends V k c :=
  put V k c ltac:(eapply SReq; [reflexivity|vm_compute; reflexivity]); put V k c ltac:(eapply SHdr; [reflexivity|vm_compute; reflexivity]);
  put V k c ltac:(eapply SMode; reflexivity); put V k c ltac:(eapply SConn; reflexivity); put V k c ltac:(eapply SEnd; reflexivity);
  keep V k c ltac:(eapply HBack; [eapply (BSent _ _ []); [rewrite app_nil_r; reflexivity|discriminate|reflexivity|discriminate]|intros []|exact Logic.I]).
(** What has arrived of nginx is read ([I]: it is there), goes to the client,
    and the connection goes to the pool. *)
Local Ltac gets V k c a I :=
  step V k c ltac:(eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nback)) at_recv; specialize (V ltac:(plain) ltac:(holds) ltac:(I)); tidy V;
  step V k c ltac:(eapply HFinal with (t := nback) (rest := []) (q11 := true) (r := nresp); [reflexivity|reflexivity|discriminate|rewrite app_nil_r; reflexivity|discriminate|split; [vm_compute; reflexivity|split; [do 3 eexists; vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity]]|vm_compute; reflexivity]) at_read;
  specialize (V a _ _ _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)); done V;
  keep V k c ltac:(eapply HPut; [reflexivity|reflexivity|reflexivity|exact nresp_ok]);
  step V k c ltac:(eapply HBack with (v := EDetach (Rsp true true)); [eapply BDetach; reflexivity|intros []|split; intros _; vm_compute; reflexivity]) at_back;
  specialize (V _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)); done V;
  keep V k c ltac:(eapply HDone).
Local Ltac come H := first [rewrite H; exists []; vm_compute; reflexivity|eexists; reflexivity].
Local Ltac comes H0 H1 := intros [|[|?e]]; [come H0|come H1|eexists; reflexivity].
Local Ltac again V k c x :=
  match type of V with At _ ?d => let w0 := eval vm_compute in (snd (c_at (cs_cl (getc d k)))) in let w := fresh "w" in let N := fresh "N" in
    pose (w := w0); assert (N : Next 1024 (c_of w) x false (h1s_new junk (H1c x HapNext.CIdle false false None)));
    [ eapply NextNew; [reflexivity| | | | | |]; [|reflexivity|reflexivity|reflexivity|discriminate|intros (z & E); discriminate E];
      match goal with |- Idle _ ?q _ _ _ => change q with (H1c [] HapNext.CIdle false false None) end;
      exact (IdleRecv 1024 _ [] _ x (Idle0 1024 (H1c [] HapNext.CIdle false false None)) eq_refl eq_refl ltac:(discriminate) ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    | keep V k c ltac:(eapply (HReuse _ _ _ _ _ _ _ _ _ _ _ (c_of w) x false _ (set_buf unit (dst0 unit stg) x)); [reflexivity|reflexivity|discriminate| |exact N| |apply Nat.leb_le; vm_compute; reflexivity];
        [constructor; [reflexivity|reflexivity|reflexivity|]; eexists; split; [reflexivity|]; split; [repeat split|split; reflexivity]
        |constructor; [reflexivity|reflexivity|reflexivity|]; eexists; split; [reflexivity|]; split; [repeat split|split; reflexivity]]); clear N; clear w ] end.

(** What is to be read off the state of HAProxy. *)
Record Shape (d : view) : Prop := mkShape {
  sh_cl0 : c_had (cs_cl (vc0 d)) = wreq /\ cs_out (vc0 d) = wdown; sh_cl1 : c_had (cs_cl (vc1 d)) = wreq ++ wreq /\ cs_out (vc1 d) = wdown ++ wdown;
  sh_sent : b_sent (u_back (vu0 d)) = wup ++ wup; sh_in : u_in (vu0 d) = nback ++ nback; sh_for : u_for (vu0 d) = [(0, 0); (1, 1)]; sh_put : u_put (vu0 d) = [0; len wup];
  sh_rd : u_rd (vu0 d) = [RdEv 0 true (0, len nback); RdEv 1 true (len nback, len nback + len nback)];
  sh_for1 : u_for (vu1 d) = [(1, 0)]; sh_wr : exists p0 p1, cs_wr (vc1 d) = [WrEv 0 true p0 (Some 0); WrEv 1 true p1 (Some 1)];
  sh_own : u_own (vu0 d) = None /\ u_own (vu1 d) = None; sh_free : free (u_back (vu0 d)) = true; sh_line : vl d = [(1, false); (0, true)] }.
(** The state before the time passes. *)
Theorem both_served : exists s d l l' k, At s d /\ Shape d /\ Up s /\ Served (w_ln s 0) (wup ++ wup) (role2 l l') /\ Served (w_ln s 1) wup (role1 k) /\ (forall e, 2 <= e -> w_ln s e = line0) /\
  D.whole (D.l_end l) /\ D.whole (D.l_end l') /\ D.whole (D.l_end k).
Proof.
  assert (V : exists s, At s view0 /\ Up s /\ forall c, w_ln s c = line0).
  { set (s0 := Server 0 (fun _ => 0) (fun _ => Off) (fun _ => line0)). set (m := mstart_of unit stg (fun _ => wreq)).
    assert (I : jstart unit stg (J m s0)) by (split; [eexists; reflexivity|split; reflexivity]).
    assert (A : At s0 view0) by (exists m; split; [exists (fun _ => J m s0), 0; split; [split; [exact I|intros k K; lia]|reflexivity]|split; [exact start_seen|reflexivity]]).
    exists (Server 0 (at_ 0 0 (fun _ => 0)) (at_ 0 Run (fun _ => Off)) (fun _ => line0)). split; [|split; [repeat split; apply at_at|reflexivity]].
    apply (at_srv _ _ _ A (SsStart _ _ _ _ _ _ s0 0 eq_refl)); cbn; auto. intros c. eexists. reflexivity. }
  destruct V as (s & V & U & L0). unfold view0 in V.
  (* client 0 on connection 0 *)
  ask V false false 0. take V false false 0. specialize (V (or_introl eq_refl)). done V. sends V false false.
  destruct (serve_first _ _ 0 V U (L0 0) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (s1 & l & V1 & U1 & Wl & Sv0 & Of1). clear V. rename V1 into V. pose proof (served_here _ _ _ Sv0) as H0.
  assert (L1 : forall e, e <> 0 -> w_ln s1 e = line0) by (intros e N; rewrite (Of1 e N); apply L0).
  gets V false false 0 ltac:(comes H0 H0).
  (* client 1 on connection 1 *)
  ask V true true 0. take V true true 0. specialize (V (or_introl eq_refl)). done V. sends V true true.
  destruct (serve_first _ _ 1 V U1 (L1 1 ltac:(discriminate)) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (s2 & k & V2 & U2 & Wk & Sv1 & Of2). clear V. rename V2 into V. pose proof (served_here _ _ _ Sv1) as H1.
  rewrite <- (Of2 0 ltac:(discriminate)) in H0, Sv0.
  gets V true true 0 ltac:(comes H0 H1).
  (* client 1 on connection 0 *)
  again V true false wreq. ask V true false 1. take V true false 1. specialize (V ltac:(right; split; [vm_compute; discriminate|eexists; vm_compute; reflexivity])). done V. sends V true false.
  destruct (serve_next _ _ 0 l V U2 Sv0 ltac:(vm_compute; reflexivity)) as (s3 & l' & V3 & U3 & Wl' & Sv0' & Of3). clear V. rename V3 into V. pose proof (served_here _ _ _ Sv0') as H0'.
  rewrite <- (Of3 1 ltac:(discriminate)) in H1, Sv1.
  gets V true false 1 ltac:(comes H0' H1).
  match type of V with At _ ?d => exists s3, d, l, l', k end. split; [exact V|]. split; [split; try (vm_compute; reflexivity); [split; vm_compute; reflexivity|split; vm_compute; reflexivity|do 2 eexists; vm_compute; reflexivity|split; vm_compute; reflexivity]|]. repeat (split; [assumption|]). split; [|auto].
  intros e N. rewrite Of3, Of2 by lia. apply L1. lia.
Qed.

(** ** The time passes *)
Definition over (x : FR.role_st) : FR.role_st := FR.Role (D.N (D.s_cur (FR.f_st x)) (D.s_next (FR.f_st x)) (D.s_out (FR.f_st x)) true (D.s_got (FR.f_st x)) (D.s_wire (FR.f_st x)) (D.s_test (FR.f_st x)) (D.s_ctl (FR.f_st x)) (D.s_lives (FR.f_st x)) (D.s_resp (FR.f_st x)) (D.s_octs (FR.f_st x) ++ [D.Closed])) (FR.f_mode x) (FR.f_log x).
Record Timed_out (a : line) (x : FR.role_st) : Prop := mkTimedOut { to_or : a_or a = over x; to_why : a_why a = Some (ReTimer KKeep); to_told : a_told a = Some Fin; to_out : a_out a = len (D.s_wire (FR.f_st x)) }.
Theorem time_out s d i x : At s d -> Up s -> Served (w_ln s 0) i x -> FR.f_mode x = NgxFileRun.Live -> D.k_call (D.s_ctl (FR.f_st x)) = D.NotCalled -> D.s_cur (FR.f_st x) = None ->
  (forall e, e <> 0 -> w_ln s e = line0 \/ exists i' y, Served (w_ln s e) i' y) ->
  exists m s', Reach (J m s') /\ Sees m d /\ w_now s' = keep_ms /\ Timed_out (w_ln s' 0) x /\ forall e, e <> 0 -> w_ln s' e = w_ln s e.
Proof.
  intros A (U1 & U2 & U3) Sd Md Ca Cu Ot. pose proof Sd as [D1 D2 D3 D4 D5 D6 D7 D8 D9]. set (a := w_ln s 0) in *.
  assert (Kp : 0 < keep_ms) by (apply Nat.ltb_lt; vm_compute; reflexivity).
  assert (Tm : forall c wr e, a_acc (w_ln s c) = Some 0 -> ent_of (w_ln s c) wr = Some e -> e = Ent KKeep 0 keep_ms).
  { intros c wr e Ac E. destruct (Nat.eq_dec c 0) as [->|N]; [fold a in E; destruct wr; cbn in E; congruence|]. destruct (Ot c N) as [Z|(i' & y & [_ _ _ _ _ _ R W _])]; [rewrite Z in Ac; discriminate Ac|destruct wr; cbn in E; congruence]. }
  set (s1 := Server keep_ms (w_clk s) (w_ph s) (w_ln s)). assert (S1 : Sstep s s1) by (apply SsTick; rewrite U1; lia).
  assert (A1 : At s1 d) by (apply (at_srv _ _ _ A S1); cbn; auto; [intros c; exact (at_in _ _ c A)|intros c; exact (at_told _ _ c A)]).
  set (s2 := Server keep_ms (at_ 0 keep_ms (w_clk s)) (w_ph s) (w_ln s)).
  assert (S2 : Sstep s1 s2) by (apply (SsClock _ _ _ _ _ _ s1 0); [cbn; rewrite U2; reflexivity|]; cbn; intros c wr e Ac E; rewrite (Tm c wr e Ac E), U3, U2; cbn; split; [exact Kp|discriminate]).
  assert (A2 : At s2 d) by (apply (at_srv _ _ _ A1 S2); cbn; auto; [intros c; exact (at_in _ _ c A)|intros c; exact (at_told _ _ c A)]).
  destruct D9 as [X1 X2 X3 X4 X5 X6 X7]. destruct x as [n md L]. cbn [FR.f_st FR.f_mode FR.f_log] in *. subst md. destruct n as [cur nx out sh g w t k ls E F]. cbn [D.s_cur D.s_next D.s_out D.s_shut D.s_got D.s_wire D.s_test D.s_ctl D.s_lives D.s_resp D.s_octs] in *. subst cur sh.
  set (n' := D.N None nx out true g w t k ls E (F ++ [D.Closed])). set (x' := FR.Role n' NgxFileRun.Live L).
  assert (Cv : D.covers_down n' i /\ D.read_to n' = D.read_to (D.N None nx out false g w t k ls E F)).
  { assert (Q : D.read_to n' = D.read_to (D.N None nx out false g w t k ls E F)) by (unfold D.read_to; cbn [n' D.s_got D.s_octs]; rewrite NgxOctets.lost_app; cbn; lia). split; [|exact Q]. destruct X5 as (Y1 & Y2). split; [exact Y1|rewrite Q; exact Y2]. }
  assert (Sa : side_of a = D.N None nx out false g w t k ls E F) by (unfold side_of; rewrite D4; reflexivity).
  set (a3 := worked dcaps 0 keep_ms a x' None None (Some (ReTimer KKeep))). set (s3 := Server (w_now s2) (w_clk s2) (w_ph s2) (at_ 0 a3 (w_ln s2))).
  assert (S3 : Sstep s2 s3).
  { refine (SsWork _ _ _ _ _ _ s2 0 0 a3 D3 _). cbn [s2 w_clk w_ph w_ln]. rewrite at_at, U2. fold a. apply (Works _ _ _ _ _ _ keep_ms Run _ a x' None None (Some (ReTimer KKeep))); try rewrite Sa; cbn [x' FR.f_st].
    - rewrite D4. apply N2.quiet_role; [apply D.NShut|reflexivity|]. intros h0 _ E0. cbn [n' D.s_ctl] in E0. rewrite Ca in E0. discriminate E0.
    - split; try rewrite Sa; [rewrite D1; exact (proj1 Cv)|left; reflexivity|cbn; congruence].
    - exact Logic.I.
    - apply (CsTimer _ a n' false (Ent KKeep 0 keep_ms)); try rewrite Sa; try reflexivity; [exact D7|]. split; [cbn; unfold at_; cbn; lia|]. intros c wr y Ac Ey. cbn [s2 w_ln] in Ac, Ey. rewrite (Tm c wr y Ac Ey). apply le_n.
    - split; try rewrite Sa; [intros o o' Z; discriminate Z|intros y _ Z; destruct (Z (proj2 Cv))|intros y z _ Z; discriminate Z].
    - apply RsNone.
    - replace (kind_in Run (side_write n')) with (@None tkind) by reflexivity. apply RsNone. }
  assert (A3 : At s3 d) by (apply (at_one _ _ _ 0 a3 A2 S3 eq_refl); [exact (at_in _ _ 0 A)|reflexivity|auto|exact (at_told _ _ 0 A)]).
  set (a4 := carried a3 (a_out a3) (Some Fin) (a_rst a3) (a_cut a3)). set (s4 := Server (w_now s3) (w_clk s3) (w_ph s3) (at_ 0 a4 (w_ln s3))).
  assert (L3 : w_ln s3 0 = a3) by apply at_at.
  assert (S4 : Sstep s3 s4) by (apply SsOuter; rewrite L3; apply OuFin; [reflexivity|exact (at_told _ _ 0 A)|exact D5]).
  destruct A3 as (m & R & V & _). exists m, s4. split; [|split; [exact V|split; [reflexivity|split; [|intros e N; cbn; rewrite !at_off by exact N; reflexivity]]]].
  - assert (Ln : forall c, a_in (w_ln s4 c) = a_in (w_ln s3 c) /\ a_end (w_ln s4 c) = a_end (w_ln s3 c) /\ a_acc (w_ln s4 c) = a_acc (w_ln s3 c)) by (intros c; destruct (Nat.eq_dec c 0) as [->|N]; [change (w_ln s4 0) with (at_ 0 a4 (w_ln s3) 0); rewrite at_at, L3; auto|change (w_ln s4 c) with (at_ 0 a4 (w_ln s3) c); rewrite at_off by exact N; auto]).
    refine (reach_step _ _ R (JsSrv _ _ _ _ _ _ _ _ _ _ _ _ (J m s3) s4 S4 _)). split; intros c; destruct (Ln c) as (Q1 & Q2 & Q3); unfold line_at; cbn [j_srv]; rewrite ?Q1, ?Q2, ?Q3; auto. exact (ft_in _ _ (proj1 (reach_fit _ _ R)) c).
  - cbn [s4 w_ln]. rewrite at_at. split; try reflexivity. exact D5.
Qed.
(** HAProxy takes note, and the connection leaves the pool. *)
Theorem taken_out m s d : Reach (J m s) -> Sees m d -> Shape d -> a_told (w_ln s 0) <> None -> exists m', Reach (J m' s) /\ l_gone (m_pool m') 0 = Some Ended /\ l_line (m_pool m') 0 = [(1, false)] /\
  (forall k, m_cl m' k = m_cl m k) /\ m_src m' = m_src m /\ (forall c, u_for (m_up m' c) = u_for (m_up m c)) /\ (forall c, u_put (m_up m' c) = u_put (m_up m c)) /\ (forall c, u_rd (m_up m' c) = u_rd (m_up m c)) /\
  (forall c, from_server unit m' c = from_server unit m c) /\ forall c, to_server unit m' c = to_server unit m c.
Proof.
  intros R V Sh T. destruct Sh as [_ _ _ _ Fo _ _ _ _ (Ow & Ow1) Fr Li]. pose proof (se_up _ _ V) as Up_. pose proof (Up_ 0) as U0. cbn [getu] in U0. rewrite <- U0 in Fo, Ow, Fr.
  set (u := m_up m 0) in *. set (b' := Bst CClosing (b_cur (u_back u)) (b_buf (u_back u)) (b_err (u_back u)) (b_put (u_back u)) (b_sent (u_back u)) (b_lost (u_back u)) (b_log (u_back u))).
  assert (Bs : bstep (u_back u) EClose b') by (apply BClose; unfold free in Fr; destruct (b_ph (u_back u)); try discriminate Fr; reflexivity).
  pose proof (HBack unit stg kfw 1024 (cs_cl (m_cl m 0)) (cs_heap (m_cl m 0)) (cs_wait (m_cl m 0)) (cs_cur (m_cl m 0)) (mine u 0) (cs_sent (m_cl m 0)) (cs_end (m_cl m 0)) (cs_keep (m_cl m 0)) (u_back u) (u_res u) (u_in u) (u_pos u) (cs_got (m_cl m 0)) (cs_out (m_cl m 0))
    (Log (map snd (u_for u)) (u_put u) (u_whole u) (u_rd u) (cs_wr (m_cl m 0))) EClose b' Bs ltac:(intros []) Logic.I) as S.
  match type of S with hstep _ _ _ _ _ ?y0 => set (y := y0) in S end. set (L := lost 0 Ended (m_pool m)). set (m' := after unit m 0 0 y L).
  assert (Mi : mine u 0 = None) by (unfold mine; rewrite Ow; reflexivity).
  assert (Nw : news unit u y = []) by (unfold news; cbn [y h_log g_for]; apply skipn_all2; rewrite length_map; apply le_n).
  assert (Uo : forall c, u_own (m_up m c) = None) by (intros [|[|c]]; [exact Ow|rewrite Up_; exact Ow1|rewrite Up_; reflexivity]).
  assert (St : Mstep m m').
  { apply MRun; [intros j a E; rewrite Uo in E; discriminate E|exact S| |].
    - apply (TnShut _ _ _ _ _ _ Ended); [change (used u = true); unfold used; rewrite Fo; reflexivity|exact Fr|reflexivity|exact Mi|apply WyEnd].
    - intros c a E. exfalso. cbn in E. unfold put in E. destruct (c =? 0); [cbn in E; rewrite Mi in E; discriminate E|rewrite Uo in E; discriminate E]. }
  assert (U : forall c, u_for (m_up m' c) = u_for (m_up m c) /\ u_put (m_up m' c) = u_put (m_up m c) /\ u_rd (m_up m' c) = u_rd (m_up m c) /\ u_in (m_up m' c) = u_in (m_up m c) /\ b_sent (u_back (m_up m' c)) = b_sent (u_back (m_up m c))).
  { intros c. cbn [m' after m_up]. unfold put. destruct (Nat.eqb_spec c 0) as [->|N]; [|auto]. fold u. unfold up_of. cbn [u_for u_put u_rd u_in u_back]. rewrite Nw. cbn [map]. rewrite app_nil_r. auto. }
  exists m'. split; [|split; [reflexivity|split; [|split; [|split; [|split; [|split; [|split; [|split]]]; intros c; destruct (U c) as (Q1 & Q2 & Q3 & Q4 & Q5); assumption]]]]].
  - refine (reach_step _ _ R (JsHap _ _ _ _ _ _ _ _ _ _ _ _ (J m s) m' St _)). split; intros c.
    + unfold from_server. destruct (U c) as (_ & _ & _ & -> & _). exact (ft_read _ _ (proj1 (reach_fit _ _ R)) c).
    + left. apply (U c).
    + intros E. right. destruct (Nat.eq_dec c 0) as [Z|N]; [rewrite Z; exact T|]. change (put 0 (Some Ended) (l_gone (m_pool m)) c = Some Ended) in E. rewrite put_off, (se_gone _ _ V) in E by exact N. discriminate E.
  - cbn. rewrite (se_line _ _ V), Li. reflexivity.
  - intros k. cbn [m' after m_cl]. unfold put. destruct (Nat.eqb_spec k 0) as [->|N]; [|reflexivity]. destruct (m_cl m 0). reflexivity.
  - cbn [m' after m_src]. unfold src_of. fold u. rewrite Nw. reflexivity.
Qed.

(** ** The execution *)
Definition qup : request := mkRequest (b "GET") (b "/") (1, 1) (map NgxReq.tp [(b "host", b "a")]) [] [].
Lemma wup_text : Text wup qup false.
Proof. apply (TxPassed _ _ _ (b "GET") (b "/") [(b "host", b "a")] []); [apply NgxPassed.passable_b_ok; vm_compute; reflexivity|split; [vm_compute; reflexivity|left; split; [vm_compute; reflexivity|reflexivity]]|vm_compute; reflexivity|reflexivity|vm_compute; reflexivity]. Qed.
Local Abbreviation tells_ := (FR.tells N2.cdk).
(** Two clients on one connection, and each side by its own record. *)
Record Shared (j : joint unit) : Prop := mkShared {
  sa_clients : from_client unit (j_hap _ j) 0 = wreq /\ to_client unit (j_hap _ j) 0 = wdown /\ from_client unit (j_hap _ j) 1 = wreq ++ wreq /\ to_client unit (j_hap _ j) 1 = wdown ++ wdown;
  sa_line : to_server unit (j_hap _ j) 0 = wup ++ wup /\ D.s_got (srv_at unit j 0) = D.octz (wup ++ wup) /\ D.s_wire (srv_at unit j 0) = nback ++ nback /\ from_server unit (j_hap _ j) 0 = nback ++ nback;
  sa_for : u_for (m_up (j_hap _ j) 0) = [(0, 0); (1, 1)];
  sa_made : tells_ (a_or (line_at unit j 0)) (FR.Made 0 0 N2.the_entry) /\ tells_ (a_or (line_at unit j 0)) (FR.Made 1 1 N2.the_entry);
  sa_first : forall p, p < len wup -> Owner unit (j_hap _ j) 0 p 0 0 0; sa_second : forall p, len wup <= p -> p < len wup + len wup -> Owner unit (j_hap _ j) 0 p 1 1 1;
  sa_texts : Texts unit (j_hap _ j) 0 [wup; wup] [qup; qup]; sa_pairs : PairsAsMade unit j 0; sa_src : m_src (j_hap _ j) 1 1 = 0 }.
(** nginx has closed this connection after 65 s, and no other; and HAProxy has
    it no more. *)
Record Closed_65 (j : joint unit) : Prop := mkClosed65 {
  cl_now : w_now (j_srv _ j) = 65 * 1000; cl_why : a_why (line_at unit j 0) = Some (ReTimer KKeep); cl_told : a_told (line_at unit j 0) = Some Fin; cl_gone : l_gone (m_pool (j_hap _ j)) 0 = Some Ended;
  cl_else : a_why (line_at unit j 1) = None /\ l_line (m_pool (j_hap _ j)) 0 = [(1, false)] }.
Theorem shared_then_closed : exists h M, Jhist h M /\ Shared (h M) /\ Closed_65 (h M).
Proof.
  destruct both_served as (s & d & l & l' & k & A & Sh & U & S0 & S1 & Ls & _).
  destruct (time_out s d _ _ A U S0 eq_refl eq_refl eq_refl) as (m & s' & R & V & Nw & [T1 T2 T3 T4] & Of); [intros [|[|e]] N; [destruct (N eq_refl)|right; eauto|left; apply Ls; lia]|].
  destruct (taken_out m s' d R V Sh ltac:(congruence)) as (m' & R' & G & Gl & E1 & E2 & E3 & E4 & E5 & E6 & E7).
  pose proof (se_up _ _ V 0) as U0. pose proof (se_up _ _ V 1) as U1. pose proof (se_cl _ _ V false) as C0. pose proof (se_cl _ _ V true) as C1. cbn [getu getc no] in U0, U1, C0, C1.
  destruct Sh as [(H1 & H2) (H3 & H4) H5 H6 H7 H8 H9 H10 (p0 & p1 & H11) _ _ _]. rewrite <- U0 in H5, H6, H7, H8, H9. rewrite <- U1 in H10. rewrite <- C0 in H1, H2. rewrite <- C1 in H3, H4, H11. rewrite <- E3 in H7, H10. rewrite <- E4 in H8. rewrite <- E5 in H9. rewrite <- E1 in H1, H2, H3, H4, H11.
  pose proof (E6 0) as F6. pose proof (E7 0) as F7. unfold from_server at 2 in F6. unfold to_server at 2 in F7. rewrite H6 in F6. rewrite H5 in F7.
  destruct R' as (h & M & H & Eh). exists h, M. split; [exact H|]. pose proof (hap_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H (le_n M)) as Rm. rewrite Eh in *. cbn [j_hap] in Rm. split.
  - split; unfold srv_at, line_at, side_of; cbn [j_hap j_srv]; rewrite ?T1.
    + unfold from_client, to_client. auto.
    + split; [exact F7|]. split; [vm_compute; reflexivity|]. split; [reflexivity|exact F6].
    + exact H7.
    + split; [exact (FR.TlMade _ (over (role2 l l')) 0 N2.the_entry ev0 eq_refl eq_refl)|exact (FR.TlMade _ (over (role2 l l')) 1 N2.the_entry ev1 eq_refl eq_refl)].
    + intros p P. split; [|rewrite H7; reflexivity]. unfold Within. rewrite H8. split; [exists 0; split; [reflexivity|lia]|intros b0 [= <-]; exact P].
    + intros p P _. split; [|rewrite H7; reflexivity]. unfold Within. rewrite H8. split; [exists (len wup); split; [reflexivity|exact P]|intros b0 Z; discriminate Z].
    + split; [repeat constructor; exists false; exact wup_text|exists []; rewrite F7; vm_compute; reflexivity|rewrite H8; reflexivity].
    + intros r e. unfold srv_at, line_at, side_of. cbn [j_hap j_srv]. rewrite T1, H9. destruct r as [|[|r]]; cbn [nth_error]; [| |destruct r; discriminate]; intros [= <-] _; [exists 0, ev0|exists 1, ev1]; repeat split.
    + destruct (pool_paired _ _ _ _ _ _ _ 1 (WrEv 1 true p1 (Some 1)) 1 Rm) as (e & _ & _ & X); [rewrite H11; right; left; reflexivity|reflexivity|]. cbn [wv_no] in X. destruct (m_src m' 1 1) as [|[|c]]; [reflexivity| |]; exfalso.
      * rewrite H10 in X. destruct (rv_no e) as [|[|q]]; discriminate X.
      * rewrite E3, (se_up _ _ V) in X. destruct (rv_no e); discriminate X.
  - split; unfold line_at; cbn [j_hap j_srv]; [exact Nw|exact T2|exact T3|exact G|split; [|exact Gl]]. rewrite (Of 1 ltac:(discriminate)). exact (sd_why _ _ _ S1).
Qed.
(** The set of remembered connections here meets what [same_number] and
    [delivered] of [HapFileFacts] ask of it: with [sa_texts] and [sa_pairs],
    all their conditions hold of this execution. *)
Lemma cdk_contracts : ReqAgree.Contracts N2.cdk.
Proof.
  apply (ReqAgree.Ct FvNgxBridge.IVNgxSemRun.no_mod FvNgxBridge.IVNgxSemCall.gHost (FvNgxBridge.IVNgxSemCall.gCall 1001) (FvNgxBridge.IVNgxSemCall.gDisp FvNgxBridge.IVNgxSemRun.gT) FvNgxBridge.IVNgxSemCall.gPrh FvNgxBridge.IVNgxSemCall.gKeep _ (fun x => x = N2.kept_a \/ x = N2.kept_b) (fun _ => False) [] (fun _ => False));
    [exact (FvNgxBridge.IVNgxSemCall.g_calls FvNgxBridge.IVNgxSemRun.no_mod FvNgxBridge.IVNgxSemRun.gT (NginxFV.SpecHeadersIn.run_table_exists FvNgxBridge.IVNgxSemRun.no_mod))|auto|intros x [->| ->]; vm_compute; repeat split|intros x [->| ->]; vm_compute; lia|intros ? []|auto].
Qed.
