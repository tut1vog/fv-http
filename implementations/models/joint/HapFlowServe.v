(** * DELTA-O97 (file HapFlowServe): a file of nginx, sent on in parts

    An execution of [HapFlowWorld.ohist] with nginx's limits as in
    [HapFileTwo] (keepalive_timeout 65 s, the rest at the defaults), from the
    start ([sent_on]):

    - a client sends a request; HAProxy opens a connection; a worker of nginx
      accepts it, reads the request and has made the whole response;
    - three of the five octets of the content have arrived, HAProxy has read
      two, and has written its head and one to the client: four different places on
      one line, in one state;
    - the rest arrives, HAProxy reads it and writes it, the client is sent the whole
      file, and the connection is in the pool.

    So [HapFlowWorld] speaks of executions that exist, with parts.  The request
    and the file are chosen; no program was run.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders HapReq.
From FvHttp Require HapResp HapFwd PCHapStage.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapCandFns IVHapCand HapNext HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose Service Hist.
From DMHaproxy Require Import HapProxy HapFacts HapNormal HapPool HapPoolLine HapPoolFacts HapPoolTwo HapOwner HapPart HapFlow HapFlowFacts HapFlowSays HapFlowTwo.
From DMNginx Require NgxSide NgxFacts NgxChunkNormal NgxOrigin NgxFile NgxFileRun NgxFileTwo NgxServerTwo.
From DMNginx Require Import NgxTimes NgxCaps NgxServer.
From DMJoint Require Import HapFileWorld HapFlowWorld.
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
Local Abbreviation Ostep := (ostep unit stg kfw 1024 thr0 3 dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag).
Local Abbreviation Ohist := (ohist unit stg kfw 1024 thr0 3 dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag).
Local Abbreviation Sstep := (sstep dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag).
Local Abbreviation O := (Flows unit).

(** ** Both sides at once *)
Definition Reach (o : flows unit) : Prop := exists h M, Ohist h M /\ h M = o.
Lemma reach_step o o' : Reach o -> Ostep o o' -> Reach o'.
Proof. intros (h & M & H & <-) S. exists (goes_on h M o'), (Datatypes.S M). split; [exact (hist_on _ _ _ _ _ H S)|apply goes_last]. Qed.
Lemma reach_fit o : Reach o -> Fit unit (under unit o) /\ Good dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag (o_srv unit o) /\ frun unit stg kfw 1024 thr0 3 (o_hap unit o).
Proof.
  intros (h & M & H & <-). split; [exact (under_fit _ _ _ _ _ _ _ _ _ _ _ _ N2.one_req h M M H (le_n M))|]. split; [|exact (flow_runs _ _ _ _ _ _ _ _ _ _ _ _ h M M H (le_n M))].
  apply (under_at unit stg kfw 1024 thr0 3 dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag (fun j => Good dcaps 0 N2.cdk F2.no_date F2.a_page F2.a_tag (j_srv unit j))) with (M := M); [|exact H|apply le_n].
  intros g N n G L. exact (srv_good _ _ _ _ _ _ _ _ _ _ _ _ N2.one_req g N n G L).
Qed.
(** Nobody was told of an end. *)
Definition At (s : server) (f : flow unit) : Prop := Reach (O f s) /\ forall c, a_told (w_ln s c) = None.
(** HAProxy goes on, in any number of steps, and has read no more than what has
    arrived. *)
Lemma later_in f f' c : frun unit stg kfw 1024 thr0 3 f -> later f f' -> starts (from_server unit (f_m f) c) (from_server unit (f_m f') c).
Proof.
  intros R. induction 1 as [|f1 f2 _ IH S]; [apply starts_refl|]. refine (starts_trans _ _ _ IH _). destruct (pool_sees _ _ _ _ _ _ _ _ S) as [->|S']; [apply starts_refl|]. destruct (lo_in _ _ (proj1 (m_onward _ _ _ _ _ _ _ _ S') c)) as (z & Z). exists z. exact Z.
Qed.
Lemma gone_stays m m' c : mstep unit stg kfw 1024 thr0 3 m m' -> l_gone (m_pool m') c = None -> l_gone (m_pool m) c = None.
Proof.
  intros S. destruct S as [k d y L A S T Hl|k d a s sv r b' Od Wt Cu H Cs Pu Tr B F|t l d x r E]; cbn [after m_pool l_gone]; auto.
  destruct T as [a s _ _ _ _|L0 _ _ G|w _ _ _ _ _|_ _ _ _|a s r why L0 _ _ _ _ _ M|_ _]; cbn [leave lost l_gone]; auto.
  - destruct G; auto.
  - unfold put. destruct (Nat.eqb_spec c d); [discriminate|auto].
  - unfold put. destruct (Nat.eqb_spec c d); [discriminate|auto].
  - destruct M; auto.
Qed.
Lemma at_hap s f f' : At s f -> later f f' -> (forall c, l_gone (m_pool (f_m f')) c = None) -> (forall c, starts (from_server unit (f_m f') c) (here (w_ln s c))) -> At s f'.
Proof.
  intros (R & T) L. induction L as [|f1 f2 L IH S]; intros G I; [split; assumption|].
  assert (X : (forall c, starts (from_server unit (f_m f1) c) (from_server unit (f_m f2) c)) /\ forall c, l_gone (m_pool (f_m f1)) c = None).
  { destruct (pool_sees _ _ _ _ _ _ _ _ S) as [E|S']; [rewrite <- E; split; [intros c; apply starts_refl|exact G]|]. split; intros c; [|exact (gone_stays _ _ _ S' (G c))]. destruct (lo_in _ _ (proj1 (m_onward _ _ _ _ _ _ _ _ S') c)) as (z & Z). exists z. exact Z. }
  destruct X as (X1 & X2). destruct (IH X2 (fun c => starts_trans _ _ _ (X1 c) (I c))) as (R1 & _). split; [|exact T]. refine (reach_step _ _ R1 (OsHap _ _ _ _ _ _ _ _ _ _ _ _ (O f1 s) f2 S _)). split.
  - exact I.
  - intros c. right. left. exact (T c).
  - intros c E. rewrite (G c) in E. discriminate E.
Qed.

(** *** nginx goes on *)
Lemma at_srv s s' f : At s f -> Sstep s s' -> (forall c, starts (a_in (w_ln s' c)) (to_server unit (f_m f) c)) -> (forall c, a_end (w_ln s' c) = a_end (w_ln s c)) ->
  (forall c, a_acc (w_ln s' c) <> None -> a_acc (w_ln s c) <> None \/ used (m_up (f_m f) c) = true) -> (forall c, a_told (w_ln s' c) = None) -> At s' f.
Proof.
  intros (R & T) S I E N T'. split; [|exact T']. refine (reach_step _ _ R (OsSrv _ _ _ _ _ _ _ _ _ _ _ _ (O f s) s' S _)). split; [exact I| |exact N]. intros c. left. exact (E c).
Qed.
Lemma at_in s f c : At s f -> starts (a_in (w_ln s c)) (to_server unit (f_m f) c). Proof. intros (R & _). exact (ft_in _ _ (proj1 (reach_fit _ R)) c). Qed.
Lemma at_one s s' f c a' : At s f -> Sstep s s' -> w_ln s' = at_ c a' (w_ln s) -> starts (a_in a') (to_server unit (f_m f) c) -> a_end a' = a_end (w_ln s c) -> (a_acc a' <> None -> a_acc (w_ln s c) <> None \/ used (m_up (f_m f) c) = true) ->
  a_told a' = None -> At s' f.
Proof.
  intros A S E I En Ac T. apply (at_srv _ _ _ A S); intros e; rewrite E; unfold at_; destruct (Nat.eqb_spec e c) as [->|]; auto; [exact (at_in _ _ e A)|exact (proj2 A e)].
Qed.
Lemma at_inner s s' f c : At s f -> N2.inner c s s' -> At s' f.
Proof.
  intros A I. induction I as [|x y I IH S Q]; [exact A|]. destruct Q as [O1 O2 O3 O4 O5 O6 O7 O8 O9 O10].
  assert (Q : forall e, a_in (w_ln y e) = a_in (w_ln x e) /\ a_end (w_ln y e) = a_end (w_ln x e) /\ a_acc (w_ln y e) = a_acc (w_ln x e) /\ a_told (w_ln y e) = a_told (w_ln x e)) by (intros e; destruct (Nat.eq_dec e c) as [->|N]; [auto|rewrite (O4 e N); auto]).
  apply (at_srv _ _ _ IH S); intros e; destruct (Q e) as (Q1 & Q2 & Q3 & Q4); rewrite ?Q1, ?Q2, ?Q3, ?Q4; auto; [exact (at_in _ _ e IH)|exact (proj2 IH e)].
Qed.
(** nginx has answered the first request on connection 0, and [n] octets of it
    have arrived. *)
Record Sent (s : server) (n : nat) : Prop := mkSent { sn_wire : D.s_wire (side_of (w_ln s 0)) = F2.t_200; sn_resp : D.s_resp (side_of (w_ln s 0)) = [D.OutEv 0 true F2.t_200 D.Whole]; sn_out : a_out (w_ln s 0) = n }.
Lemma sent_here s n : Sent s n -> here (w_ln s 0) = firstn n F2.t_200. Proof. intros [A _ C]. unfold here. now rewrite A, C. Qed.
Theorem answers s f : At s f -> w_ph s 0 = Run -> w_clk s 0 = 0 -> w_ln s 0 = line0 -> to_server unit (f_m f) 0 = wup -> used (m_up (f_m f) 0) = true -> exists s', At s' f /\ Sent s' 0.
Proof.
  intros A U2 U3 E0 Sn Us. destruct N2.first_one as (l & _ & Cs). assert (Wu : D.zoct N2.g_up = wup) by (vm_compute; reflexivity). rewrite Wu in Cs.
  set (a1 := brings line0 wup). set (s1 := Server (w_now s) (w_clk s) (w_ph s) (at_ 0 a1 (w_ln s))).
  assert (S1 : Sstep s s1) by (apply SsOuter; rewrite E0; apply OuIn; [reflexivity|discriminate]).
  assert (A1 : At s1 f) by (apply (at_one _ _ _ 0 a1 A S1 eq_refl); [rewrite Sn; apply starts_refl|rewrite E0; reflexivity|intros X; destruct (X eq_refl)|reflexivity]).
  assert (L1 : w_ln s1 0 = a1) by apply at_at. set (a2 := taken (w_clk s1 0) 0 a1 (set_to (w_clk s1 0) None (side_read (side_of a1))) (set_to (w_clk s1 0) None (side_write (side_of a1)))). set (s2 := Server (w_now s1) (w_clk s1) (w_ph s1) (at_ 0 a2 (w_ln s1))).
  assert (S2 : Sstep s1 s2) by (unfold s2, a2; rewrite <- L1; apply SsAccept; [exact U2|rewrite L1; reflexivity|apply set_to_reset|apply set_to_reset]).
  assert (A2 : At s2 f) by (apply (at_one _ _ _ 0 a2 A1 S2 eq_refl); [cbn; rewrite Sn; apply starts_refl|rewrite L1; reflexivity|auto|reflexivity]).
  assert (L2 : w_ln s2 0 = a2) by apply at_at. destruct (reach_fit _ (proj1 A2)) as (_ & G & _). cbn [o_srv] in G.
  destruct (N2.inner_run s2 0 _ (N2.mkReady s2 0 G U2 U3 ltac:(rewrite L2; reflexivity) ltac:(rewrite L2; reflexivity) ltac:(rewrite L2; discriminate)
    ltac:(rewrite L2; split; try reflexivity; [split; [exists (D.octz wup); reflexivity|vm_compute; discriminate]|cbn; lia|discriminate])) ltac:(rewrite L2; exact Cs)) as (s3 & I & E1 & _).
  exists s3. split; [exact (at_inner _ _ _ _ A2 I)|]. split; unfold side_of; rewrite ?E1; try reflexivity. rewrite (N2.ol_out _ _ _ (N2.inner_only _ _ _ I)), L2. reflexivity.
Qed.
Theorem carries s f n n' : At s f -> Sent s n -> n < n' -> n' <= len F2.t_200 -> exists s', At s' f /\ Sent s' n'.
Proof.
  intros A [W1 W2 W3] L1 L2. set (a := w_ln s 0) in *. set (a' := carried a n' None (a_rst a) (a_cut a)). exists (Server (w_now s) (w_clk s) (w_ph s) (at_ 0 a' (w_ln s))).
  assert (S : Sstep s (Server (w_now s) (w_clk s) (w_ph s) (at_ 0 a' (w_ln s)))) by (apply SsOuter; apply OuOut; [exact (proj2 A 0)|fold a; lia|unfold wrote; fold a; rewrite W1; exact L2]).
  split; [apply (at_one _ _ _ 0 a' A S eq_refl); cbn [a' carried a_in a_end a_acc a_told]; auto; exact (at_in _ _ 0 A)|]. split; cbn [w_ln]; rewrite at_at; [exact W1|exact W2|reflexivity].
Qed.

(** ** The execution *)
(** The head of nginx's response. *)
Definition hn : bytes := Eval vm_compute in firstn (len F2.t_200 - 5) F2.t_200.
Definition hnh : ohead := Eval vm_compute in head_of hn.
Lemma h_may : may_write hnh.
Proof.
  unfold may_write. cbn [hnh oh_bound]. intros x L. split; try reflexivity; [split; [split; apply Nat.leb_le; vm_compute; reflexivity|discriminate]|].
  exists [], (b "Content-Length"), 5, []. repeat split; try (vm_compute; reflexivity). right. exact (eq_sym L).
Qed.
(** HAProxy's own steps ([HapFlowTwo.FAt]), here. *)
Lemma at_move s f0 d rd wr : At s f0 -> FAt f0 d rd wr -> starts (u_in (vu0 d)) (here (w_ln s 0)) -> u_in (vu1 d) = [] ->
  exists f, later f0 f /\ At s f /\ FAt f d rd wr /\ FAt f0 d rd wr /\ Sees (f_m f) d /\ f_wr f 0 = wr /\
  from_server unit (f_m f) 0 = u_in (vu0 d) /\ read_at unit f 0 = u_pos (vu0 d) + match rd with Some r => oh_len (r_head r) + r_k r | None => 0 end /\ to_client unit (f_m f) 0 = cs_out (vc0 d) /\
  out_at unit f 0 = cs_out (vc0 d) ++ match wr with Some w => firstn (w_n w) (full_out (w_ka w) (w_head w) (skipn (w_at w) (u_in (getu d (w_on w))))) | None => [] end.
Proof.
  intros A F I J. destruct (seen1 _ _ _ _ F) as (f & L & V & Rd & Wr & X). exists f. split; [exact L|]. split.
  - apply (at_hap _ _ _ A L); [exact (se_gone _ _ V)|]. intros c. unfold from_server. rewrite (se_up _ _ V). destruct c as [|[|c]]; cbn [getu]; [exact I|rewrite J; eexists; reflexivity|eexists; reflexivity].
  - split; [exists f; split; [apply LtHere|auto]|]. split; [exact F|]. split; [exact V|]. split; [exact (Wr 0)|exact X].
Qed.
Theorem sent_on : exists s1 f1 s2 f2,
  (* nginx has made the whole response, three octets of its content have arrived, HAProxy has read two, and the client has one *)
  Reach (O f1 s1) /\ wire unit (O f1 s1) 0 = hn ++ b "hello" /\ here (w_ln s1 0) = hn ++ b "hel" /\ from_server unit (f_m f1) 0 = hn ++ b "hel" /\ read_at unit f1 0 = len hn + 2 /\ out_at unit f1 0 = hd_down ++ b "h" /\
  (* then all of it *)
  Reach (O f2 s2) /\ later f1 f2 /\ from_server unit (f_m f2) 0 = hn ++ b "hello" /\ f_wr f2 0 = None /\ to_client unit (f_m f2) 0 = hd_down ++ b "hello" /\ l_line (m_pool (f_m f2)) 0 = [(0, false)].
Proof.
  (* before anything comes, with only HAProxy's own steps *)
  set (m0 := Server 0 (fun _ => 0) (fun _ => Off) (fun _ => line0)).
  assert (V0 : exists s, At s flow0 /\ w_ph s 0 = Run /\ w_clk s 0 = 0 /\ w_ln s = fun _ => line0).
  { assert (A : At m0 flow0) by (split; [exists (fun _ => O flow0 m0), 0; split; [split; [split; [eexists; split; [eexists; reflexivity|reflexivity]|split; reflexivity]|intros k K; lia]|reflexivity]|reflexivity]).
    exists (Server 0 (at_ 0 0 (fun _ => 0)) (at_ 0 Run (fun _ => Off)) (fun _ => line0)). split; [|repeat split; apply at_at]. apply (at_srv _ _ _ A (SsStart _ _ _ _ _ _ m0 0 eq_refl)); cbn; auto. intros c. eexists. reflexivity. }
  destruct V0 as (s0 & A0 & P0 & C0 & L0). pose proof fl_start as V. unfold view0 in V. fl_asks V.
  destruct (at_move s0 _ _ _ _ A0 V ltac:(eexists; reflexivity) eq_refl) as (f & _ & A1 & V1 & _ & S1 & _). clear V.
  (* nginx answers, and a part arrives *)
  destruct (answers s0 f A1 P0 C0 ltac:(now rewrite L0) ltac:(unfold to_server; rewrite (se_up _ _ S1); reflexivity) ltac:(rewrite (se_up _ _ S1); reflexivity)) as (s1 & A2 & N1).
  destruct (carries _ _ _ (len hn + 3) A2 N1 ltac:(fl_less) ltac:(fl_less)) as (s2 & A3 & N2_). pose proof (sent_here _ _ N2_) as H2. assert (E2 : firstn (len hn + 3) F2.t_200 = hn ++ b "hel") by (vm_compute; reflexivity). rewrite E2 in H2.
  (* HAProxy reads and writes a part of that *)
  rename V1 into V. fl_comes V (hn ++ b "hel"). fl_opened V. fl_reads V 2. fl_heads V h_may. fl_writes V (len hd_down + 1).
  destruct (at_move s2 _ _ _ _ A3 V ltac:(rewrite H2; eexists; vm_compute; reflexivity) eq_refl) as (f1 & L1 & A4 & V1 & _ & S2 & W2 & B1 & B2 & B3 & B4). clear V.
  exists s2, f1. destruct (carries _ _ _ (len F2.t_200) A4 N2_ ltac:(fl_less) ltac:(apply le_n)) as (s3 & A5 & N3). pose proof (sent_here _ _ N3) as H3. rewrite firstn_all in H3.
  rename V1 into V. fl_comes V (b "lo"). fl_reads V 5. fl_lasts V (hn ++ b "hello") wresp 5.
  fl_pools V ltac:(eapply HBack with (v := EDetach (Rsp true true)); [eapply BDetach; reflexivity|intros []|split; intros _; vm_compute; reflexivity]) (fun m d k c y W M S => see_back m d k c y W M S 1) ltac:(first [fl_holds|vm_compute; reflexivity]).
  fl_writes V (len hd_down + 5). fl_ends V wresp_ok. fl_keep V ltac:(eapply HDone).
  destruct (at_move s3 _ _ _ _ A5 V ltac:(rewrite H3; eexists; vm_compute; reflexivity) eq_refl) as (f2 & L2 & A6 & _ & _ & S3 & W3 & D1 & D2 & D3 & D4).
  exists s3, f2. split; [exact (proj1 A4)|]. split; [unfold wire, side_at, line_at, under; cbn [o_srv j_srv]; rewrite (sn_wire _ _ N2_); vm_compute; reflexivity|]. split; [exact H2|]. split; [rewrite B1; reflexivity|]. split; [rewrite B2; reflexivity|]. split; [rewrite B4; vm_compute; reflexivity|].
  split; [exact (proj1 A6)|]. split; [exact L2|]. split; [rewrite D1; reflexivity|]. split; [exact W3|]. split; [rewrite D3; vm_compute; reflexivity|]. exact (se_line _ _ S3).
Qed.
