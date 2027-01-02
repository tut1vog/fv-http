(** * DELTA-D2-C2-B (file LifeTwo): executions with a clock, and with workers
      that stop (D2-39)

    Each begins where [TcpTwo.timer_race] does: client 1 has sent a HEAD, nginx
    holds connection 0 for it, which client 0 used before, and the request is
    written whole.  The origin is that of the default baseline.

    - [late_answer] (O90): the origin has written its whole response, and
      nothing of it has arrived after 60 s.  The deadline passes, and nginx does
      not know; it reads the clock, and has not handled the timer; then the
      response arrives.  From this one state nginx may answer 504, or read.  The
      clock of the origin still says 0;
    - [part_answer] (D2-36): the worker of the origin is ended with its response
      made whole and written in part.  nginx has the part, and then the end; it
      takes it for no answer and may send the HEAD again, and the origin has
      carried out the request;
    - [reload_beside] (D2-37): the worker of nginx winds up while client 1
      waits.  It goes on with that request, and can not exit; a new worker
      takes the next client;
    - [killed_beside] (D2-37, D2-38): the worker of nginx is ended while client 1
      waits.  The origin has answered, its answer is never read, and client 1
      gets a closed connection with no octet.

    The octets are chosen, the steps are those of the model; no program was run.
    No axiom. *)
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
From IVPair Require Import TryBook TcpLine TcpWorld TcpFail TcpFacts TcpLift TcpTwo LifeWorld LifeTime LifeEnd LifeOld.
From IVPair Require ClientRun RefuseTwo ChunkTwo OuterTwo TryRule TryConn TryTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module NB := DMNginx.NgxChunk.

Section WIT.
Context {Tm : times}.
(** The time of a connection that waits for a request is not the shorter one:
    so it is with 75 s and with 65 s. *)
Hypothesis Long : 60 * 1000 <= keep_ms.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Local Abbreviation Step := (pstep_o rfc cdp cdr hostb).
Local Abbreviation Lstep := (lstep rfc cdp cdr hostb).
Local Abbreviation Reach := (TcpLift.Reach rfc cdp cdr hostb).
Local Abbreviation Tstep := (tstep rfc cdp cdr hostb).
Local Abbreviation Thist := (thist rfc cdp cdr hostb).
Definition TReach (t : tworld) : Prop := exists g N, Thist g N /\ g N = t.
Lemma treach_star t t' : TReach t -> star Tstep t t' -> TReach t'.
Proof. intros (g & N & [I G] & <-) S. destruct (star_on _ _ _ _ G S) as (g' & N' & L & A & G' & E). exists g', N'. split; [split; [rewrite A by lia; exact I|exact G']|exact E]. Qed.
Lemma treach_one t t' : TReach t -> Tstep t t' -> TReach t'. Proof. intros R S. exact (treach_star _ _ R (star_one _ _ _ S)). Qed.
Lemma treach_tidy t : TReach t -> Tidy t. Proof. intros (g & N & G & <-). exact (tidy_all _ _ _ _ _ _ N G (le_n N)). Qed.
Lemma treach_under t : TReach t -> Under cdp cdr hostb (t_l t). Proof. intros (g & N & G & <-). exact (life_base _ _ _ _ _ _ N G (le_n N)). Qed.

(** ** The origin works, and nothing arrives *)
Definition by_or (w w' : oworld) : Prop := Step w w' /\ o_px w' = o_px w /\ o_ev w' = o_ev w.
Lemma or_star w u a b : con_o w 0 = Some u -> o_or w 0 = a -> zs2 uk1 uk2 a b -> covers_down b (X.u_wire u) -> exists w', star by_or w w' /\ o_px w' = o_px w /\ o_ev w' = o_ev w /\ o_or w' 0 = b /\ forall c, c <> 0 -> o_or w' c = o_or w c.
Proof.
  intros U Ea Z. induction Z as [|b d _ IH S]; intros Cv; [exists w; split; [apply star_refl|auto]|]. destruct (IH (PR.covers_less _ _ _ _ S Cv)) as (v & Sv & P & E & B & O).
  exists (OWorld (o_ev v) (o_px v) (put 0 d (o_or v))). split; [|cbn [o_px o_ev o_or]; split; [exact P|]; split; [exact E|]; split; [apply put_at|intros c N; rewrite put_off by exact N; exact (O c N)]].
  refine (star_app _ _ _ _ Sv (star_one _ _ _ _)). split; [|split; reflexivity]. apply (OwOrigin rfc cdp cdr hostb v 0 u d); [unfold con_o in *; rewrite P; exact U|rewrite B; exact (side_body _ _ _ S)|]. exists (X.u_wire u). split; [apply starts_refl|exact Cv].
Qed.
(** It has read the second HEAD and made its answer, and has written [p] of it. *)
Lemma origin_part w u k G p q : con_o w 0 = Some u -> X.u_wire u = up1 ++ up1 -> o_or w 0 = kept_or k G -> lost G = 0%Z -> Calm w -> p <> [] -> wdown = p ++ q -> exists w' k', star by_or w w' /\ o_px w' = o_px w /\ o_ev w' = o_ev w /\ Calm w' /\
  s_lives (o_or w' 0) = [k; k'] /\ whole (l_end k') /\ s_wire (o_or w' 0) = wdown ++ p /\ s_out (o_or w' 0) = q /\ s_resp (o_or w' 0) = [e1; OutEv 1 true wdown Whole] /\ s_shut (o_or w' 0) = false /\ forall c, c <> 0 -> o_or w' c = o_or w c.
Proof.
  intros U Wu Eo LG Ca Np Epq. destruct TryTwo.u_again as (v2 & w2 & U2). destruct head_response as (_ & Hw & _). set (d2 := anew um1).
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
  destruct (or_star wa u (oo wdown wdown) (oo q (wdown ++ p))) as (w3 & S3 & P3 & E3 & B3 & Oo3); [unfold con_o in *; cbn [wa o_px]; rewrite P1; exact U|apply put_at| |apply Co|].
  { apply zs2_one; [refine (eq_rect _ (fun y => side _ (oo y wdown) _) (NSend cdr _ _ p q _ _ _ _ _ _ _ Np) _ (eq_sym Epq))|]. intros o [= <-]. unfold Fine. cbn [o_c]. rewrite En. exact Logic.I. }
  exists w3, k'. split; [refine (star_app _ _ _ _ S1 (star_app _ _ _ _ (star_one _ _ _ _) S3)); exact (conj Sa (conj eq_refl eq_refl))|]. cbn [wa o_px o_ev] in P3, E3. split; [congruence|]. split; [congruence|]. split.
  - destruct Ca as [A B C]. split; [intros j; rewrite E3, E1; apply A| |intros c v; unfold con_o; rewrite P3, P1; exact (C c v)]. intros [j|c]; cbn [back].
    + unfold side_o. rewrite P3, P1. exact (B (Dn j)).
    + destruct (Nat.eq_dec c 0) as [->|N]; [rewrite B3; intros [Q|Q]; discriminate Q|]. rewrite (Oo3 c N). cbn [wa o_or]. rewrite put_off by exact N. rewrite (Oo1 c N). exact (B (Up c)).
  - rewrite B3. split; [reflexivity|]. split; [exact (TryTwo.whole_of_read _ _ _ _ _ _ _ _ _ _ _ U2)|]. do 4 (split; [reflexivity|]). intros c N. rewrite (Oo3 c N). cbn [wa o_or]. rewrite put_off by exact N. exact (Oo1 c N).
Qed.
Lemma by_or_calm w w' : brun cdp zsb (o_px w) -> star by_or w w' -> Calm w' -> Calm w.
Proof.
  intros R S. revert R. induction S as [|a b (Sa & P & E) S0 IH]; intros R C; [exact C|]. apply (IH R). refine (calm_step _ _ _ _ _ _ _ Sa C).
  assert (Q : forall x, star by_or w x -> o_px x = o_px w) by (clear; intros x S; induction S as [|x y (_ & P & _) _ IH]; congruence). rewrite (Q _ S0). exact R.
Qed.
(** Such steps need nothing to arrive, if the requests are there. *)
Lemma still_there l w' : star by_or (l_w l) w' -> Reach l -> Clean l -> Calm w' -> (forall c, arrived l (Up c) Front = wrote (l_w l) (Up c) Front) ->
  exists l', star Lstep l l' /\ l_w l' = w' /\ Clean l' /\ l_dir l' = l_dir l /\ (forall k, l_saw l' k = l_saw l k) /\ (forall k, l_sent l' k = l_sent l k).
Proof.
  intros S R C Ca Ar. destruct (reach_runs _ _ _ _ _ R) as (Ld0 & Br0).
  induction S as [|a b (Sa & P & E) S0 IH]; [exists l; split; [apply star_refl|auto 6]|].
  assert (Pa : o_px a = o_px (l_w l)) by (clear - S0; induction S0 as [|x y (_ & P & _) _ IH]; congruence). assert (Bra : brun cdp zsb (o_px a)) by (rewrite Pa; exact Br0).
  pose proof (calm_step _ _ _ _ _ _ Bra Sa Ca) as Caa. destruct (IH Caa) as (m & Sm & Wm & Cm & Dm & Vm & Nm). pose proof (reach_star _ _ _ _ _ _ R Sm) as Rm. destruct (reach_runs _ _ _ _ _ Rm) as (Ldm & _). rewrite Wm in Ldm.
  assert (Ld : Lined b) by exact (lined_step _ _ _ _ _ _ Sa Ldm).
  assert (Front_ : forall c, wrote b (Up c) Front = wrote (l_w l) (Up c) Front) by (intros c; cbn [wrote]; unfold con_o; now rewrite P, Pa).
  assert (La : Lawful m b).
  { apply (lawful_calm rfc cdp cdr hostb _ _ (cl_fit _ Cm)); rewrite ?Wm; [exact Caa|exact Ca|exact Sa| | |].
    - intros i s. pose proof (fi_read _ (cl_fit _ Cm) i s) as Q. rewrite Wm in Q. destruct i as [j|c], s.
      + cbn [took] in *. rewrite E. exact Q.
      + cbn [took] in *. unfold side_o in *. rewrite P. exact Q.
      + cbn [took] in *. unfold con_o in *. rewrite P. exact Q.
      + unfold arrived. rewrite Dm. change (took b (Up c) Back <= arrived l (Up c) Front). rewrite Ar, <- Front_. exact (Ld (Up c) Back).
    - intros i s T. destruct (cl_told _ Cm _ _ T) as [Q|(c & -> & -> & _ & _)]; [auto|]. right. exists c. do 2 (split; [reflexivity|]). cbn [wrote]. unfold con_o. now rewrite P.
    - intros k _. split; [left; unfold tx_of; now rewrite P|]. split; [unfold side_o; now rewrite P|]. intros c _. cbn [wrote]. unfold con_o. now rewrite P. }
  assert (No : exists N, notes m b N).
  { assert (Ne : forall k c, ~ Ends (l_w m) b k c) by (intros k c (X1 & X2); rewrite Wm in X1; unfold tx_of in *; rewrite P in X2; congruence).
    destruct (shuts_dec _ _ _ _ _ _ Sa) as [(i & Q)|Q]; [exists [NtShut i ReOther]; apply NsShut; [exact Ne|rewrite Wm; exact Q|exact Logic.I]|exists []; apply NsNone; [exact Ne|rewrite Wm; exact Q]]. }
  destruct No as (N & No). assert (Sl : Lstep m (LW b (l_dir m) (l_cut m) (sent_next m b) (l_saw m) (l_log m ++ N))) by (apply LsDo; [rewrite Wm; exact Sa|exact La|exact No]).
  assert (Tx : forall k, tx_of b k = tx_of (l_w m) k) by (intros k; unfold tx_of; now rewrite P, Wm).
  assert (Sn : forall k, sent_next m b k = l_sent m k).
  { destruct Rm as (g & M & Gm & Em). pose proof (un_sent _ _ _ _ (under_all _ _ _ _ _ _ M Gm (le_n M))) as Us. rewrite Em in Us. intros k. unfold sent_next. rewrite Tx. specialize (Us k). destruct (X.tx_on (tx_of (l_w m) k)) as [c|]; [|destruct (l_sent m k); [contradiction Us; reflexivity|reflexivity]].
    cbn [wrote]. unfold con_o. rewrite P, Wm, Nat.ltb_irrefl. apply orb_false_r. }
  eexists. split; [exact (star_app _ _ _ _ Sm (star_one _ _ _ Sl))|]. cbn [l_w l_dir l_saw l_sent]. split; [reflexivity|]. split; [split; cbn [l_w l_sent]|split; [exact Dm|split; [exact Vm|intros k; rewrite Sn; apply Nm]]].
  - exact (fit_step _ _ _ _ _ _ Sl (cl_fit _ Cm)).
  - intros i s T. destruct (cl_told _ Cm _ _ T) as [Q|(c & -> & -> & Q & Q')]; [auto|]. right. exists c. do 2 (split; [reflexivity|]). split; [|exact Q']. rewrite Wm in Q. cbn [quit] in *. unfold con_o in *. rewrite P. exact Q.
  - intros k x Ex T Se. rewrite Sn in Se. rewrite Tx in Ex. exact (cl_sent _ Cm k x Ex T Se).
Qed.

(** ** The state that all begin with *)
(** Client 1 waits, and the origin has written [p] of its answer, and holds
    [q]; no octet of [p] has arrived. *)
Definition x1 : X.tx := X.Tx 0 up1 (len up1) (X.THead 0 true).
Record Waits (l : lworld) (n : st) (p q : bytes) : Prop := mkWaits {
  wt_side : Side1 n TryTwo.xhead up1 mhead; wt_clean : Clean l; wt_calm : Calm (l_w l); wt_ev : o_ev (l_w l) 1 = TryTwo.xhead;
  wt_cl : m_cl (o_px (l_w l)) 1 = Cl n (Some x1) []; wt_cs : m_cs (o_px (l_w l)) = [uw]; wt_tx : forall j, j <> 1 -> q_tx (m_cl (o_px (l_w l)) j) = None;
  wt_kept : forall j, j <> 1 -> s_ctl (side_o (l_w l) j) = c0; wt_none : forall i s, told l i s = None; wt_saw : forall k, l_saw l k = false;
  wt_wire : s_wire (o_or (l_w l) 0) = wdown ++ p; wt_out : s_out (o_or (l_w l) 0) = q; wt_resp : s_resp (o_or (l_w l) 0) = [e1; OutEv 1 true wdown Whole]; wt_open : s_shut (o_or (l_w l) 0) = false; wt_lives : len (s_lives (o_or (l_w l) 0)) = 2;
  wt_there : arrived l (Up 0) Back = len wdown; wt_front : forall c, arrived l (Up c) Front = wrote (l_w l) (Up c) Front }.
Lemma waits_there_all p q : p <> [] -> wdown = p ++ q -> exists l n, Reach l /\ Waits l n p q.
Proof.
  intros Np Epq. destruct head_side as (n & S1). destruct (held_start ro lv _ _ _ _ S1 ltac:(repeat constructor) eq_refl) as (l0 & k & G & R0 & Hd & C0 & Sa0 & T0 & Se0). pose proof (held_holds _ _ _ _ _ _ Hd) as Ho. destruct (kback_ctl _ (s1_ctl _ _ _ _ S1)) as (Kg & Kl).
  destruct (writes ro lv _ _ Ho (hd_calm _ _ _ _ _ _ Hd) Kg Kl) as (Sb & Cab & Hb).
  destruct (go_one rfc cdp cdr hostb l0 _ R0 C0 (hd_calm _ _ _ _ _ _ Hd) Cab Sb) as (lb & Rb & _ & Wb & Cb & Sab & Tb & Arb & _).
  { intros j Q. rewrite Sa0 in Q. discriminate Q. }
  rewrite <- Wb in Hb, Cab. destruct Hb as [Hc Hs Ht Hv Hw Hl].
  assert (Nb : forall i s, told lb i s = None).
  { intros i s. destruct (Tb i s) as [->|(_ & c & _ & _ & Q)]; [apply T0|]. cbn [quit] in Q. unfold con_o in Q. rewrite <- Wb, Hs in Q. destruct c as [|c]; [discriminate Q|destruct c; discriminate Q]. }
  destruct (carry rfc cdp cdr hostb lb (Up 0) Front Cb) as (lc & Xc & Wc & Cc & Ac & Tc & Kc & Sac & _ & _). pose proof (reach_star _ _ _ _ _ _ Rb Xc) as Rc. specialize (Ac (Nb _ _)).
  destruct (origin_part (l_w lb) uw k G p q) as (w4 & k' & S4 & P4 & E4 & Ca4 & Lv4 & _ & Wi4 & Ou4 & Rs4 & Op4 & _); [unfold con_o; rewrite Hs; reflexivity|reflexivity|rewrite Wb; exact (hd_or _ _ _ _ _ _ Hd 0)|exact (hd_lost _ _ _ _ _ _ Hd)|exact Cab|exact Np|exact Epq|].
  rewrite <- Wc in S4. destruct (still_there lc w4 S4 Rc Cc Ca4) as (l & Xl & Wl & Cl_ & Dl & Vl & Nl).
  { intros [|c]; [exact (eq_trans Ac (f_equal (fun z => wrote z (Up 0) Front) (eq_sym Wc)))|]. pose proof (fi_in _ (cl_fit _ Cc) (Up (Datatypes.S c)) Front) as Q. assert (Z : wrote (l_w lc) (Up (Datatypes.S c)) Front = 0) by (rewrite Wc; cbn [wrote]; unfold con_o; rewrite Hs; destruct c; reflexivity). lia. }
  exists l, n. split; [exact (reach_star _ _ _ _ _ _ Rc Xl)|]. split; auto.
  - rewrite Wl. exact Ca4.
  - rewrite Wl, E4, Wb. exact (hd_ev _ _ _ _ _ _ Hd).
  - rewrite Wl, P4. exact Hc.
  - rewrite Wl, P4. exact Hs.
  - rewrite Wl, P4. exact Ht.
  - intros j N. unfold side_o. rewrite Wl, P4, Wb. rewrite by_off by exact N. exact (hd_kept _ _ _ _ _ _ Hd j N).
  - intros i s. unfold told. rewrite Dl. change (told lc i s = None). rewrite Tc. apply Nb.
  - intros j. rewrite Vl, Sac, Sab. apply Sa0.
  - rewrite Wl. exact Wi4.
  - rewrite Wl. exact Ou4.
  - rewrite Wl. exact Rs4.
  - rewrite Wl. exact Op4.
  - rewrite Wl, Lv4. reflexivity.
  - unfold arrived. rewrite Dl. change (arrived lc (Up 0) Back = len wdown). rewrite Kc by discriminate. apply Nat.le_antisymm.
    + pose proof (fi_in _ (cl_fit _ Cb) (Up 0) Back) as Q. cbn [wrote] in Q. rewrite Wb in Q. cbn [by_px o_or] in Q. rewrite (hd_or _ _ _ _ _ _ Hd 0) in Q. exact Q.
    + pose proof (fi_read _ (cl_fit _ Cb) (Up 0) Front) as Q. cbn [took other] in Q. unfold con_o in Q. rewrite Hs in Q. refine (Nat.le_trans _ _ _ _ Q). apply Nat.leb_le. vm_compute. reflexivity.
  - intros c. unfold arrived. rewrite Dl. change (arrived lc (Up c) Front = wrote (l_w l) (Up c) Front). assert (Q : wrote (l_w l) (Up c) Front = wrote (l_w lb) (Up c) Front) by (cbn [wrote]; unfold con_o; now rewrite Wl, P4). rewrite Q. destruct c as [|c]; [exact Ac|].
    pose proof (fi_in _ (cl_fit _ Cc) (Up (Datatypes.S c)) Front) as Z. rewrite Wc in Z. assert (Z0 : wrote (l_w lb) (Up (Datatypes.S c)) Front = 0) by (cbn [wrote]; unfold con_o; rewrite Hs; destruct c; reflexivity). lia.
Qed.
Lemma waits_log l n p q L : Waits l n p q -> Waits (with_log l L) n p q.
Proof. intros [A [[F1 F2 F3 F4 F5 F6 F7] C2_ C3] B C D E F G H I J K M O P Q R]. split; auto. split; auto. split; auto. Qed.
(** In the model with a clock: nothing has taken any time. *)
Theorem timed_start p q : p <> [] -> wdown = p ++ q -> exists t n, TReach t /\ Steady t /\ At0 t /\ Waits (t_l t) n p q.
Proof.
  intros Np Epq. destruct (waits_there_all p q Np Epq) as (l & n & (h & M & H & <-) & W). destruct (timeless _ _ _ _ _ _ H) as (g & N & f & G & Fm & _ & A). destruct (A M (le_n M)) as (E & S & Z). exists (g N), n. rewrite Fm in *. split; [exists g, N; auto|]. split; [exact S|]. split; [exact Z|]. rewrite E. exact (waits_log _ _ _ _ _ W).
Qed.

(** ** What nginx does next, for client 1 *)
Record Front1 (l : lworld) (n : st) (u : X.uconn) : Prop := mkFront1 {
  f1_cl : m_cl (o_px (l_w l)) 1 = Cl n (Some x1) []; f1_cs : m_cs (o_px (l_w l)) = [u]; f1_tx : forall j, j <> 1 -> q_tx (m_cl (o_px (l_w l)) j) = None;
  f1_cov : covers_down n (sent (o_ev (l_w l) 1)); f1_whole : ChunkRun.ReadWhole n; f1_fit : Fit l; f1_saw : forall k, l_saw l k = false }.
Lemma front_step l n u p' v N : Front1 l n u -> X.pstep cdp zsb (X.P n [u] (Some x1) []) p' -> covers_down (X.p_n p') (sent (o_ev (l_w l) 1)) -> read_to (X.p_n p') = read_to n -> s_wire (X.p_n p') = s_wire n -> k_gone (s_ctl (X.p_n p')) = k_gone (s_ctl n) ->
  X.p_cs p' = [v] -> (exists z, octz (s_wire (o_or (l_w l) 0)) = X.u_got v ++ z) -> len (X.u_got v) <= arrived l (Up 0) Back -> X.u_wire v = X.u_wire u -> notes l (by_px (l_w l) p') N ->
  Lstep l (LW (by_px (l_w l) p') (l_dir l) (l_cut l) (sent_next l (by_px (l_w l) p')) (l_saw l) (l_log l ++ N)).
Proof.
  intros [Hc Hs Ht Hv Hw Fi Sa] S Cv Rd Wi Go Ec (z & Ez) Le Ew No. apply LsDo; [|split|exact No].
  - refine (px_one _ _ (l_w l) n _ _ _ p' Hc Hs Ht S Hw Cv _). rewrite Ec. intros [|c] y Y; [injection Y as <-; eauto|destruct c; discriminate Y].
  - intros i s. pose proof (fi_read _ Fi i s) as Q. destruct i as [j|c], s; try exact Q.
    + cbn [took] in *. unfold side_o in *. destruct (Nat.eq_dec j 1) as [->|N1]; [|rewrite by_off by exact N1; exact Q]. rewrite by_cl. rewrite Hc in Q. cbn [q_n] in *. rewrite Rd. exact Q.
    + cbn [took] in *. unfold con_o in *. cbn [by_px o_px after m_cs]. rewrite Ec. rewrite Hs in Q. destruct c as [|c]; [exact Le|destruct c; exact Q].
  - intros i s. left. destruct i as [j|c], s; try reflexivity.
    + cbn [wrote]. unfold side_o. destruct (Nat.eq_dec j 1) as [->|N1]; [|rewrite by_off by exact N1; reflexivity]. rewrite by_cl, Hc. cbn [q_n]. now rewrite Wi.
    + cbn [wrote]. unfold con_o. cbn [by_px o_px after m_cs]. rewrite Ec, Hs. destruct c as [|c]; [cbn [nth_error]; now rewrite Ew|destruct c; reflexivity].
  - intros k. left. reflexivity.
  - intros i B C _. exfalso. destruct i as [j|c]; cbn [back] in *; [|cbn [by_px o_or] in C; congruence]. unfold side_o in *. destruct (Nat.eq_dec j 1) as [->|N1]; [|rewrite by_off in C by exact N1; congruence]. rewrite by_cl in C. rewrite Hc in B. cbn [q_n] in *. congruence.
  - intros k Q. rewrite Sa in Q. discriminate Q.
Qed.
(** An error page of its own, and the connection is closed. *)
Lemma gives_page l n u m q : Front1 l n u -> Side1 n TryTwo.xhead up1 m -> o_ev (l_w l) 1 = TryTwo.xhead -> (exists z, octz (s_wire (o_or (l_w l) 0)) = X.u_got u ++ z) -> Found l 1 0 x1 q -> (forall o, TcpWorld.decide true (l_sent l 1) o q = false) -> length (X.u_att u) = 2 ->
  exists p', Alone (o_px (l_w l)) 1 p' /\ let w' := by_px (l_w l) p' in Lstep l (LW w' (l_dir l) (l_cut l) (sent_next l w') (l_saw l) (l_log l ++ [NtEnd 0 1 1 0 FOwn (Some q)])) /\ len (s_resp (side_o w' 1)) = 1 /\ s_wire (side_o w' 1) = [] /\ away w' (Up 0) Front = true /\ tx_of w' 1 = None.
Proof.
  intros F S1 Ev Ez Fo De At. pose proof F as [Hc Hs Ht Hv Hw Fi Sa]. destruct (s1_meth _ _ _ _ S1) as (o' & Cu' & Me).
  assert (Hr : resp_text m r504 <> []) by (unfold resp_text; destruct (r504) eqn:E; vm_compute in E; injection E as <-; vm_compute; discriminate).
  destruct (s1_ans _ _ _ _ S1 _ Hr) as (n' & An & Cn & Kn).
  assert (Ow : X.own n n').
  { exists (resp_text m r504), [], m, r504. split; [exact An|]. split; [split; [cbn; lia|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity]|]. split; [cbn; lia|]. split; [apply app_nil_r|]. destruct (s1_ready _ _ _ _ S1) as (o & Cu & _ & _ & _ & Kp_ & _). assert (o' = o) as -> by congruence. exists o. split; [exact Cu|]. split; [exact Me|]. symmetry. exact Kp_. }
  set (p' := X.P n' [X.closed u] None [(length (s_resp n), None)]). exists p'. split; [intros j c N T; rewrite (Ht j N) in T; discriminate T|]. cbv zeta.
  assert (Rest : exists o, s_resp n' = s_resp n ++ [o]) by (destruct An; eexists; reflexivity). destruct Rest as (oe & Re). assert (Sm : read_to n' = read_to n /\ s_wire n' = s_wire n) by (destruct An; split; reflexivity). destruct Sm as (Er & Ewi).
  split; [|split; [unfold side_o; rewrite by_cl; cbn [q_n p' X.p_n]; rewrite Re, (s1_none _ _ _ _ S1); reflexivity|split; [unfold side_o; rewrite by_cl; cbn [q_n p' X.p_n]; rewrite Ewi; exact (s1_wire _ _ _ _ S1)|split; [reflexivity|unfold tx_of; rewrite by_cl; reflexivity]]]].
  apply (front_step l n u p' (X.closed u)); [exact F|exact (X.PFail cdp zsb n n' [u] [] 0 up1 (len up1) 0 true u eq_refl Ow)|cbn [p' X.p_n]; rewrite Ev; exact Cn|exact Er|exact Ewi|cbn [p' X.p_n]; rewrite Kn, (s1_ctl _ _ _ _ S1); reflexivity|reflexivity|exact Ez| |reflexivity|].
  - pose proof (fi_read _ Fi (Up 0) Front) as Q. cbn [took] in Q. unfold con_o in Q. rewrite Hs in Q. exact Q.
  - replace [NtEnd 0 1 1 0 FOwn (Some q)] with [NtEnd 0 (pred (asked_on (m_cs (o_px (l_w l))) 0)) 1 (X.t_no x1) FOwn (Some q)] by (rewrite Hs; unfold asked_on; cbn [nth_error]; rewrite At; reflexivity).
    apply NsEnd; [unfold tx_of; rewrite Hc; reflexivity|split; unfold tx_of; [rewrite Hc; reflexivity|rewrite by_cl; reflexivity]| |].
    + unfold fate_of, as_one. rewrite by_cl, Hc. cbn [X.p_tx X.t_ph x1 p' q_tx X.p_n q_n]. now rewrite (s1_open _ _ _ _ S1).
    + apply (WhOwn _ _ _ _ true); [reflexivity|exact Fo|apply Sa|]. intros m0 _. apply De.
Qed.
(** It reads what has arrived. *)
Lemma reads_more l n u y : Front1 l n u -> y <> [] -> X.u_open u = true -> (exists z, octz (s_wire (o_or (l_w l) 0)) = (X.u_got u ++ y) ++ z) -> len (X.u_got u ++ y) <= arrived l (Up 0) Back ->
  let u' := X.Uc (X.u_got u ++ y) (X.u_used u) (X.u_wire u) true (X.u_att u) (X.u_rd u) in let p' := X.P n [u'] (Some x1) [] in let w' := by_px (l_w l) p' in
  Alone (o_px (l_w l)) 1 p' /\ Lstep l (LW w' (l_dir l) (l_cut l) (sent_next l w') (l_saw l) (l_log l ++ [])) /\ m_cl (o_px w') 1 = Cl n (Some x1) [] /\ m_cs (o_px w') = [u'].
Proof.
  intros F Ny Op Ez Le u' p' w'. pose proof F as [Hc Hs Ht Hv Hw Fi Sa]. split; [intros j c N T; rewrite (Ht j N) in T; discriminate T|]. split; [|split; [apply by_cl|reflexivity]].
  apply (front_step l n u p' u'); auto.
  - exact (X.PRecv cdp zsb n [u] [] (Some x1) 0 u y eq_refl eq_refl Op Ny).
  - apply NsNone; [intros k c (X1 & X2); unfold tx_of in *; destruct (Nat.eq_dec k 1) as [->|N]; [rewrite by_cl in X2; discriminate X2|rewrite by_off in X2 by exact N; congruence]|].
    intros i (B & B'). destruct i as [j|c]; cbn [back] in *; [|cbn [by_px w' o_or] in B'; congruence]. unfold side_o in *. destruct (Nat.eq_dec j 1) as [->|N]; [unfold w' in B'; rewrite by_cl in B'; rewrite Hc in B; cbn [q_n p' X.p_n] in *; congruence|unfold w' in B'; rewrite by_off in B' by exact N; congruence].
Qed.
(** The connection has ended, and it takes another. *)
Lemma asks_again l n u : Front1 l n u -> Side1 n TryTwo.xhead up1 mhead -> (exists z, octz (s_wire (o_or (l_w l) 0)) = X.u_got u ++ z) -> Found l 1 0 x1 (Stopped Fin) -> length (X.u_att u) = 2 ->
  let p' := X.P n [X.closed u] (Some (X.Tx 0 up1 0 X.TWait)) [] in let w' := by_px (l_w l) p' in
  Alone (o_px (l_w l)) 1 p' /\ Lstep l (LW w' (l_dir l) (l_cut l) (sent_next l w') (l_saw l) (l_log l ++ [NtEnd 0 1 1 0 FAgain (Some (Stopped Fin))])).
Proof.
  intros F S1 Ez Fo At p' w'. pose proof F as [Hc Hs Ht Hv Hw Fi Sa]. split; [intros j c N T; rewrite (Ht j N) in T; discriminate T|].
  assert (Nh : ~ X.once mhead) by (apply TryRule.once_not; vm_compute; reflexivity).
  apply (front_step l n u p' (X.closed u)); auto.
  - exact (X.PRetry cdp zsb n [u] [] 0 up1 (len up1) 0 u mhead eq_refl (s1_meth _ _ _ _ S1) (or_intror Nh)).
  - pose proof (fi_read _ Fi (Up 0) Front) as Q. cbn [took] in Q. unfold con_o in Q. rewrite Hs in Q. exact Q.
  - replace [NtEnd 0 1 1 0 FAgain (Some (Stopped Fin))] with [NtEnd 0 (pred (asked_on (m_cs (o_px (l_w l))) 0)) 1 (X.t_no x1) FAgain (Some (Stopped Fin))] by (rewrite Hs; unfold asked_on; cbn [nth_error]; rewrite At; reflexivity).
    apply NsEnd; [unfold tx_of; rewrite Hc; reflexivity|split; unfold tx_of, w'; [rewrite Hc; reflexivity|rewrite by_cl; reflexivity]| |].
    + unfold fate_of, as_one, w'. rewrite by_cl, Hc. reflexivity.
    + apply (WhAgain _ _ _ _ true _ mhead); [reflexivity|exact Fo|apply Sa|unfold side_o; rewrite Hc; exact (s1_meth _ _ _ _ S1)|]. apply decide_is. split; [reflexivity|]. split; [eauto|right; vm_compute; reflexivity].
Qed.
Lemma waits_front l n p q : Waits l n p q -> Front1 l n uw.
Proof. intros W. split; [exact (wt_cl _ _ _ _ W)|exact (wt_cs _ _ _ _ W)|exact (wt_tx _ _ _ _ W)|rewrite (wt_ev _ _ _ _ W); exact (s1_cov _ _ _ _ (wt_side _ _ _ _ W))|exact (s1_whole _ _ _ _ (wt_side _ _ _ _ W))|exact (cl_fit _ (wt_clean _ _ _ _ W))|exact (wt_saw _ _ _ _ W)]. Qed.

(** ** With the clock *)
Definition q0 : slot := Slot (Up 0) Front false.
Lemma holds_it t n p q : TReach t -> Waits (t_l t) n p q -> Steady t -> t_acc t (Dn 1) = Some (Px 0) /\ t_own t 0 = Some (Px 0) /\ t_ph t (Px 0) = Run /\ t_acc t (Up 0) = Some (Or 0) /\ t_ph t (Or 0) = Run.
Proof.
  intros R W S. assert (T : X.tx_on (tx_of (t_w t) 1) = Some 0) by (unfold tx_of, t_w; rewrite (wt_cl _ _ _ _ W); reflexivity).
  destruct (ho_tx _ (sy_tidy _ S) 1 0 T) as (A & B). destruct (sy_own _ S 0) as [C|C]; [contradiction|]. rewrite C in B. do 2 (split; [assumption|]).
  assert (Al : forall i, t_acc t i = Some (main i) -> t_ph t (main i) = Run).
  { intros i E. destruct (sy_ph _ S i) as [Q|Q]; [|exact Q]. exfalso. apply (td_off _ (sy_tidy _ S) _ Q (Slot i Back false)). destruct i; exact E. }
  split; [exact (Al (Dn 1) B)|]. destruct (sy_acc _ S (Up 0)) as [E|E]; [|split; [exact E|exact (Al (Up 0) E)]]. exfalso.
  destruct R as (g & N & G & <-). pose proof (unaccepted _ _ _ _ _ _ N (Up 0) G (le_n N) E) as Q. cbn [back] in Q. pose proof (wt_resp _ _ _ _ W) as Z. unfold t_w in Q. rewrite Q in Z. discriminate Z.
Qed.
Lemma calls_one l w' : Sentful l -> (forall j, j <> 1 -> q_tx (m_cl (o_px (l_w l)) j) = None) -> forall k, k <> 1 -> sent_next l w' k = l_sent l k.
Proof. intros F T k N. unfold sent_next, tx_of. specialize (F k). unfold tx_of in F. rewrite (T k N) in *. cbn in *. destruct (l_sent l k); [contradiction F; reflexivity|reflexivity]. Qed.
(** A step of nginx for client 1, by the worker that has it. *)
Lemma px_work t n u p' N fire : Home t -> Under cdp cdr hostb (t_l t) -> t_acc t (Dn 1) = Some (Px 0) -> (forall c, t_own t c = None \/ t_own t c = Some (Px 0)) -> Front1 (t_l t) n u -> let w' := by_px (t_w t) p' in let l' := LW w' (l_dir (t_l t)) (l_cut (t_l t)) (sent_next (t_l t) w') (l_saw (t_l t)) (l_log (t_l t) ++ N) in
  Lstep (t_l t) l' -> Obeys t (Px 0) l' -> Fires t (Px 0) fire l' -> exists t', Tstep t t' /\ t_l t' = l' /\ t_now t' = t_now t /\ t_clk t' = t_clk t /\ t_ph t' = t_ph t /\ t_acc t' = t_acc t /\ forall c, t_own t' c = None \/ t_own t' c = Some (Px 0).
Proof.
  intros Ho U A Ow F w' l' S Ob Fi. destruct (do_work _ _ _ _ t (Px 0) fire l' S (pool_on t (Px 0) 1 p' Ho A Ow)) as (t' & St & El & E1 & E2 & E3 & E4 & E5); [|exact Ob|exact Fi|].
  - intros k. destruct (Nat.eq_dec k 1) as [->|N1]; [right; exact A|left]. split; [|reflexivity]. exact (calls_one _ _ (un_sent _ _ _ _ U) (f1_tx _ _ _ F) k N1).
  - exists t'. do 6 (split; [assumption|]). intros c. rewrite E5. unfold own_next. destruct (Ow c) as [Q|Q]; rewrite Q; [destruct (con_o _ c); auto|auto].
Qed.
(** Octets, or the end, arrive. *)
Lemma line_work t i s d : Travels (t_l t) i s d -> Tstep t (TW (LW (t_w t) (set_dir i s d (l_dir (t_l t))) (l_cut (t_l t)) (l_sent (t_l t)) (l_saw (t_l t)) (l_log (t_l t))) (t_now t) (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t)).
Proof. intros T. apply TsQuiet; [exact (LsLine _ _ _ _ _ _ _ _ T)|]. split; auto. intros j s'. left. apply end_same. Qed.
Lemma no_drain l n p q i wr k : Waits l n p q -> kind_of l (Slot i Back wr) = Some k -> (exists j, i = Dn j) -> 60 * 1000 <= hi k.
Proof.
  intros W E (j & ->). unfold kind_of in E. cbn [q_i q_s q_wr back] in E. assert (Ct : k_ling (s_ctl (side_o (l_w l) j)) = false /\ k_disc (s_ctl (side_o (l_w l) j)) && negb (k_resp (s_ctl (side_o (l_w l) j))) = false).
  { destruct (Nat.eq_dec j 1) as [->|N]; [|rewrite (wt_kept _ _ _ _ W j N); split; reflexivity]. unfold side_o. rewrite (wt_cl _ _ _ _ W). cbn [q_n]. rewrite (s1_ctl _ _ _ _ (wt_side _ _ _ _ W)). split; reflexivity. }
  destruct Ct as (C1 & C2). apply Nat.leb_le. destruct wr; [unfold side_write in E|unfold side_read in E; rewrite C1, C2 in E]; destruct (s_shut _); try discriminate E.
  - destruct (s_out _); [discriminate E|]. injection E as <-. reflexivity.
  - destruct (k_read _); [injection E as <-; reflexivity|]. destruct (s_cur _) as [o|]; [destruct (o_hand o || o_sent o); [discriminate E|injection E as <-; reflexivity]|]. destruct (s_next _); injection E as <-; [apply Nat.leb_le; exact Long|reflexivity].
Qed.
Lemma reply_kind l n : Last_user (l_w l) -> m_cl (o_px (l_w l)) 1 = Cl n (Some x1) [] -> quit (l_w l) (Up 0) Front = false -> kind_of l q0 = Some KReply.
Proof.
  intros L C Q. unfold kind_of, q0, up_kind. cbn [q_i q_s q_wr]. rewrite Q. assert (T : tx_of (l_w l) 1 = Some x1) by (unfold tx_of; now rewrite C). rewrite (user_has _ 1 0 L) by (rewrite T; reflexivity). rewrite T. unfold up_read. cbn [x1 X.t_ph X.t_put X.t_text]. now rewrite Nat.eqb_refl.
Qed.
Lemma wd_split : wdown <> [] /\ (exists p q, wdown = p ++ q /\ p <> [] /\ q <> []).
Proof. split; [vm_compute; discriminate|]. exists (firstn 1 wdown), (skipn 1 wdown). split; [symmetry; apply firstn_skipn|]. split; vm_compute; discriminate. Qed.
Lemma wd_len : 0 < len wdown. Proof. apply Nat.ltb_lt. vm_compute. reflexivity. Qed.

Theorem late_answer : exists ta tb tc td lt lr, TReach ta /\ star Tstep ta tb /\ star Tstep tb tc /\ star Tstep tc td /\
  (t_now ta = 0 /\ s_resp (o_or (t_w ta) 0) = [e1; OutEv 1 true wdown Whole] /\ wrote (t_w ta) (Up 0) Back = len (wdown ++ wdown) /\ arrived (t_l ta) (Up 0) Back = len wdown) /\
  (* the deadline has passed, and nothing else has happened *)
  (t_l tb = t_l ta /\ t_now tb = 60 * 1000 /\ t_clk tb (Px 0) = 0 /\ t_ent tb q0 = Some (Ent KReply 0 (60 * 1000))) /\
  (* nginx knows the time, and has read all that had arrived by then *)
  (t_l tc = t_l ta /\ t_clk tc (Px 0) = 60 * 1000 /\ t_clk tc (Or 0) = 0 /\ arrived (t_l tc) (Up 0) Back = took (t_w tc) (Up 0) Front) /\
  (* the response arrives *)
  (t_w td = t_w ta /\ arrived (t_l td) (Up 0) Back = len (wdown ++ wdown) /\ told (t_l td) (Up 0) Back = None /\ First_due td (Px 0) q0 (Ent KReply 0 (60 * 1000))) /\
  (* it handles the timer *)
  (Tstep td lt /\ l_log (t_l lt) = l_log (t_l td) ++ [NtEnd 0 1 1 0 FOwn (Some (Timed TmRead))] /\ len (s_resp (side_o (t_w lt) 1)) = 1 /\ away (t_w lt) (Up 0) Front = true /\ o_or (t_w lt) = o_or (t_w td) /\ told (t_l lt) (Up 0) Front = None) /\
  (* or it reads *)
  (Tstep td lr /\ took (t_w lr) (Up 0) Front = len (wdown ++ wdown) /\ tx_of (t_w lr) 1 = Some x1 /\ t_clk lr (Px 0) = 60 * 1000).
Proof.
  destruct (timed_start wdown [] (proj1 wd_split) (eq_sym (app_nil_r _))) as (ta & n & Ra & S & (Z1 & Z2 & Z3) & W). destruct (holds_it _ _ _ _ Ra W S) as (A1 & O0 & P0 & _ & _). pose proof (sy_tidy _ S) as T. pose proof (treach_under _ Ra) as U.
  assert (Wr : wrote (t_w ta) (Up 0) Back = len (wdown ++ wdown)) by (cbn [wrote]; unfold t_w; now rewrite (wt_wire _ _ _ _ W)).
  assert (Op : quit (t_w ta) (Up 0) Front = false) by (cbn [quit]; unfold con_o, t_w; rewrite (wt_cs _ _ _ _ W); reflexivity).
  assert (Tk : took (t_w ta) (Up 0) Front = len wdown) by (cbn [took]; unfold con_o, t_w; rewrite (wt_cs _ _ _ _ W); vm_compute; reflexivity).
  assert (E0 : t_ent ta q0 = Some (Ent KReply 0 (60 * 1000))).
  { pose proof (td_right _ T q0) as R. unfold Right, has, clk_at, qowner, owner in R. cbn [q0 q_i q_s at_end] in R. rewrite O0, P0 in R. cbn [alive] in R. rewrite (reply_kind _ _ (un_last _ _ _ _ U) (wt_cl _ _ _ _ W) Op) in R. fold q0 in R.
    destruct (t_ent ta q0) as [[k s0 d]|] eqn:E; [|discriminate R]. destruct R as (K & So1 & _). injection K as <-. cbn [e_kind e_set] in So1. rewrite Z2 in So1. pose proof (Z3 _ _ E) as Q. cbn [e_due e_kind] in Q. rewrite Q. assert (s0 = 0) as -> by lia. reflexivity. }
  set (tb := TW (t_l ta) (60 * 1000) (t_clk ta) (t_ph ta) (t_acc ta) (t_own ta) (t_ent ta)). assert (Sb : Tstep ta tb) by (apply TsTick; rewrite Z1; lia).
  set (tc := TW (t_l ta) (60 * 1000) (set_w (Px 0) (60 * 1000) (t_clk ta)) (t_ph ta) (t_acc ta) (t_own ta) (t_ent ta)).
  assert (Sc : Tstep tb tc).
  { apply (TsClock _ _ _ _ tb (Px 0)); [cbn [tb t_ph]; now rewrite P0|]. intros q e _ E. cbn [tb t_clk t_ph] in *. rewrite Z2, (Z3 _ _ E). split; [pose proof (lo_least (e_kind e)); pose proof (lo_hi (e_kind e)); lia|congruence]. }
  assert (Tv : Travels (t_l tc) (Up 0) Back (Dir (len (wdown ++ wdown)) (d_rst (l_dir (t_l ta) (Up 0) Back)) None)).
  { apply TvOctets; [exact (wt_none _ _ _ _ W _ _)|change (t_l tc) with (t_l ta); rewrite (wt_there _ _ _ _ W), length_app; pose proof wd_len; lia|]. exact (Nat.eq_le_incl _ _ (eq_sym Wr)). }
  pose proof (line_work tc _ _ _ Tv) as Sd. match type of Sd with Tstep _ ?x => set (td := x) in * end.
  pose proof (treach_one _ _ (treach_one _ _ (treach_one _ _ Ra Sb) Sc) Sd) as Rd. pose proof (treach_under _ Rd) as Ud. pose proof (treach_tidy _ Rd) as Td.
  assert (Ad : arrived (t_l td) (Up 0) Back = len (wdown ++ wdown)) by (unfold arrived; cbn [td t_l l_dir]; now rewrite set_at).
  assert (Fd : Front1 (t_l td) n uw) by (destruct (waits_front _ _ _ _ W) as [F1 F2 F3 F4 F5 _ F7]; split; auto; exact (un_fit _ _ _ _ Ud)).
  assert (Du : First_due td (Px 0) q0 (Ent KReply 0 (60 * 1000))).
  { split; [exact O0|]. split; [exact E0|]. split; [cbn [td tc t_clk]; rewrite set_w_at; cbn [e_due]; lia|]. intros p x Op_ Ex. cbn [e_due]. change (t_ent td p) with (t_ent ta p) in Ex. change (qowner td p) with (qowner ta p) in Op_. rewrite (Z3 _ _ Ex).
    pose proof (td_right _ T p) as R. unfold Right in R. rewrite Ex in R. destruct R as (R & _). unfold has in R. rewrite Op_, P0 in R. cbn [alive] in R. destruct p as [[j|c] s wr]; unfold qowner, owner in Op_; cbn [q_i q_s at_end] in Op_; destruct s; try discriminate Op_.
    - apply (no_drain _ _ _ _ _ _ _ W R). eauto.
    - unfold kind_of, up_kind in R. cbn [q_i q_s q_wr] in R. destruct (quit (l_w (t_l ta)) (Up c) Front); [discriminate R|]. apply Nat.leb_le. destruct (user (l_w (t_l ta)) c) as [k|]; [destruct (tx_of (l_w (t_l ta)) k) as [y|]; [|discriminate R]; destruct wr|destruct (con_o (l_w (t_l ta)) c); [|discriminate R]; destruct wr; [discriminate R|injection R as <-; reflexivity]].
      + unfold up_write in R. destruct (X.t_ph y) as [|? ca|? ? ? ?|? ?]; try discriminate R; destruct (l_sent (t_l ta) k); cbn [andb] in R; try discriminate R; try (destruct ca; [discriminate R|injection R as <-; reflexivity]); (destruct (X.t_put y <? len (X.t_text y)); [injection R as <-; reflexivity|discriminate R]).
      + unfold up_read in R. destruct (X.t_ph y); try discriminate R; [destruct (X.t_put y =? len (X.t_text y)); [|discriminate R]|]; injection R as <-; reflexivity.
    - destruct (sy_acc _ S (Up c)) as [Q|Q]; rewrite Q in Op_; discriminate Op_. }
  assert (Aw : t_acc td (Dn 1) = Some (Px 0)) by exact A1. assert (Oww : forall c, t_own td c = None \/ t_own td c = Some (Px 0)) by exact (sy_own _ S). assert (Pd : t_ph td (Px 0) = Run) by exact P0.
  assert (Ezz : exists z, octz (s_wire (o_or (l_w (t_l td)) 0)) = X.u_got uw ++ z) by (cbn [td t_l l_w]; change (t_w tc) with (l_w (t_l ta)); rewrite (wt_wire _ _ _ _ W); exists (octz wdown); apply octz_app).
  destruct (gives_page (t_l td) n uw mhead (Timed TmRead) Fd (wt_side _ _ _ _ W) (wt_ev _ _ _ _ W) Ezz eq_refl) as (pt & _ & St & R1 & _ & R3 & _); [intros o; unfold TcpWorld.decide; cbn [kind]; apply TryRule.timed_out|reflexivity|].
  destruct (px_work td n uw pt _ (Some q0) Td Ud Aw Oww Fd St) as (lt & St' & El & _); [unfold Obeys; rewrite Pd; exact Logic.I|exists (Ent KReply 0 (60 * 1000)); split; [exact Du|]; cbn; do 4 eexists; reflexivity|].
  destruct (reads_more (t_l td) n uw (octz wdown) Fd ltac:(vm_compute; discriminate) eq_refl) as (_ & Sr & C1 & C2).
  { cbn [td t_l l_w]. change (t_w tc) with (l_w (t_l ta)). rewrite (wt_wire _ _ _ _ W). exists []. rewrite app_nil_r. apply octz_app. }
  { rewrite Ad. apply Nat.eq_le_incl. vm_compute. reflexivity. }
  destruct (px_work td n uw _ [] None Td Ud Aw Oww Fd Sr) as (lr & Sr' & Er & _ & Ck & _); [unfold Obeys; rewrite Pd; exact Logic.I|exists []; split; [reflexivity|constructor]|].
  exists ta, tb, tc, td, lt, lr. split; [exact Ra|]. split; [exact (star_one _ _ _ Sb)|]. split; [exact (star_one _ _ _ Sc)|]. split; [exact (star_one _ _ _ Sd)|].
  split; [split; [exact Z1|]; split; [exact (wt_resp _ _ _ _ W)|]; split; [exact Wr|exact (wt_there _ _ _ _ W)]|].
  split; [split; [reflexivity|]; split; [reflexivity|]; split; [apply Z2|exact E0]|].
  split; [split; [reflexivity|]; split; [apply set_w_at|]; split; [cbn [tc t_clk]; rewrite set_w_off by discriminate; apply Z2|change (arrived (t_l ta) (Up 0) Back = took (t_w ta) (Up 0) Front); rewrite Tk; exact (wt_there _ _ _ _ W)]|].
  split; [split; [reflexivity|]; split; [exact Ad|]; split; [unfold told; cbn [td t_l l_dir]; now rewrite set_at|exact Du]|]. split.
  - split; [exact St'|]. unfold t_w. rewrite El. split; [reflexivity|]. split; [exact R1|]. split; [exact R3|]. split; [reflexivity|]. unfold told. cbn [l_dir td t_l]. rewrite set_off by discriminate. exact (wt_none _ _ _ _ W _ _).
  - split; [exact Sr'|]. unfold t_w. rewrite Er. cbn [l_w]. split; [exact (eq_trans (f_equal (fun cs => match nth_error cs 0 with Some v => len (X.u_got v) | None => 0 end) C2) ltac:(vm_compute; reflexivity))|]. split; [exact (f_equal q_tx C1)|]. rewrite Ck. apply set_w_at.
Qed.

(** ** A worker ends *)
Lemma dies t W : alive (t_ph t W) = true -> exists t', Tstep t t' /\ t_l t' = t_l t /\ t_ph t' = set_w W Dead (t_ph t) /\ t_acc t' = t_acc t /\ t_own t' = t_own t.
Proof.
  intros A. set (t1 := fun E => TW (t_l t) (t_now t) (t_clk t) (set_w W Dead (t_ph t)) (t_acc t) (t_own t) E). exists (t1 (fun q => set_to (clk_at (t1 (t_ent t)) q) (t_ent t q) (has (t1 (t_ent t)) q))). split; [|auto].
  apply (TsDie _ _ _ _ t W _ A). intros q. exact (set_to_reset _ _ _).
Qed.
Theorem part_answer : exists t, TReach t /\ t_ph t (Or 0) = Dead /\ away (t_w t) (Up 0) Back = true /\
  (* the origin has read the request whole, and made its response whole *)
  s_resp (o_or (t_w t) 0) = [e1; OutEv 1 true wdown Whole] /\ len (s_lives (o_or (t_w t) 0)) = 2 /\
  (* nginx has had all that was written, which is not all *)
  len wdown < wrote (t_w t) (Up 0) Back < len (wdown ++ wdown) /\ took (t_w t) (Up 0) Front = wrote (t_w t) (Up 0) Back /\ told (t_l t) (Up 0) Back = Some Fin /\
  In (NtEnd 0 1 1 0 FAgain (Some (Stopped Fin))) (l_log (t_l t)) /\ tx_of (t_w t) 1 = Some (X.Tx 0 up1 0 X.TWait) /\ s_resp (side_o (t_w t) 1) = [].
Proof.
  destruct wd_split as (_ & p & q & Epq & Np & Nq). destruct (timed_start p q Np Epq) as (ta & n & Ra & S & _ & W). destruct (holds_it _ _ _ _ Ra W S) as (A1 & O0 & P0 & Au & Po).
  destruct (dies ta (Or 0) ltac:(rewrite Po; reflexivity)) as (tb & Sb & Lb & Pb & Ab & Ob). pose proof (treach_one _ _ Ra Sb) as Rb.
  assert (Wb : t_w tb = t_w ta) by (unfold t_w; now rewrite Lb).
  destruct (close_up rfc cdp cdr hostb tb (Or 0) 0) as (tc & Sc & Aw & Wr & Wc & [Rp Rac _ Rdi Rsa Row]).
  { rewrite Pb, set_w_at. discriminate. } { exact (treach_tidy _ Rb). } { exact (treach_under _ Rb). } { rewrite Ab. exact Au. } { rewrite Wb. unfold con_o, t_w. rewrite (wt_cs _ _ _ _ W). discriminate. } { rewrite Wb. exact (wt_open _ _ _ _ W). }
  rewrite Wb in Wr, Wc. rewrite Lb in Rdi, Rsa. pose proof (treach_one _ _ Rb Sc) as Rc.
  assert (Wi : wrote (t_w tc) (Up 0) Back = len (wdown ++ p)) by (rewrite Wr; cbn [wrote]; unfold t_w; now rewrite (wt_wire _ _ _ _ W)).
  assert (Oc : o_or (t_w tc) 0 = shut_now (o_or (t_w ta) 0)) by (rewrite Wc; cbn [o_or]; apply put_at).
  (* the part arrives, and then the end *)
  assert (Lp : 0 < len p) by (destruct p; [contradiction|cbn; lia]). assert (Lq : 0 < len q) by (destruct q; [contradiction|cbn; lia]).
  assert (Tv : Travels (t_l tc) (Up 0) Back (Dir (len (wdown ++ p)) (d_rst (l_dir (t_l tc) (Up 0) Back)) None)).
  { apply TvOctets; [unfold told; rewrite Rdi; exact (wt_none _ _ _ _ W _ _)|unfold arrived; rewrite Rdi; change (arrived (t_l ta) (Up 0) Back < len (wdown ++ p)); rewrite (wt_there _ _ _ _ W), length_app; lia|]. change (l_w (t_l tc)) with (t_w tc). now rewrite Wi. }
  pose proof (line_work tc _ _ _ Tv) as Sd. match type of Sd with Tstep _ ?x => set (td := x) in * end. pose proof (treach_one _ _ Rc Sd) as Rd.
  assert (Tf : Travels (t_l td) (Up 0) Back (Dir (len (wdown ++ p)) (d_rst (l_dir (t_l td) (Up 0) Back)) (Some Fin))).
  { replace (len (wdown ++ p)) with (arrived (t_l td) (Up 0) Back) by (unfold arrived; cbn [td t_l l_dir]; now rewrite set_at). apply TvFin; [exact (away_quit _ _ _ Aw)|unfold told; cbn [td t_l l_dir]; now rewrite set_at|]. unfold arrived. cbn [td t_l l_dir l_w]. rewrite set_at. now symmetry. }
  pose proof (line_work td _ _ _ Tf) as Se. match type of Se with Tstep _ ?x => set (te := x) in * end. pose proof (treach_one _ _ Rd Se) as Re. pose proof (treach_under _ Re) as Ue. pose proof (treach_tidy _ Re) as Te.
  assert (Ae : arrived (t_l te) (Up 0) Back = len (wdown ++ p)) by (unfold arrived; cbn [te t_l l_dir]; now rewrite set_at). assert (Toe : told (t_l te) (Up 0) Back = Some Fin) by (unfold told; cbn [te t_l l_dir]; now rewrite set_at).
  assert (We : t_w te = t_w tc) by reflexivity.
  assert (Fe : Front1 (t_l te) n uw).
  { destruct (waits_front _ _ _ _ W) as [F1 F2 F3 F4 F5 _ F7]. split; try (change (l_w (t_l te)) with (t_w tc); rewrite Wc; assumption); [exact F5|exact (un_fit _ _ _ _ Ue)|]. intros k. cbn [te td t_l l_saw]. rewrite Rsa. apply F7. }
  assert (Wio : octz (s_wire (o_or (l_w (t_l te)) 0)) = octz wdown ++ octz p) by (change (l_w (t_l te)) with (t_w tc); rewrite Oc; cbn [shut_now s_wire]; unfold t_w; rewrite (wt_wire _ _ _ _ W); apply octz_app).
  assert (Pe : t_ph te (Px 0) = Run) by (cbn [te td t_ph]; rewrite Rp, Pb, set_w_off by discriminate; exact P0). assert (Aue : t_acc te (Dn 1) = Some (Px 0)) by (cbn [te td t_acc]; rewrite Rac, Ab; exact A1).
  assert (Oe : forall c, t_own te c = None \/ t_own te c = Some (Px 0)).
  { intros c. cbn [te td t_own]. destruct (sy_own _ S c) as [Q|Q].
    - left. apply (ho_own _ (treach_tidy _ Rc)). apply (ho_own _ (sy_tidy _ S)) in Q. rewrite Wc. exact Q.
    - right. rewrite <- Ob in Q. exact (eq_trans (Row (Up c) Front ltac:(cbn; rewrite Q; discriminate)) Q). }
  assert (Lo : len (octz wdown) = len wdown /\ len (octz p) = len p) by (split; unfold octz; apply length_map). destruct Lo as (Lo1 & Lo2).
  destruct (reads_more (t_l te) n uw (octz p) Fe ltac:(destruct p; [contradiction|discriminate]) eq_refl) as (_ & Sr & C1 & C2).
  { exists []. rewrite app_nil_r. exact Wio. }
  { rewrite Ae. change (X.u_got uw) with (octz wdown). rewrite !length_app, Lo1, Lo2. lia. }
  destruct (px_work te n uw _ [] None Te Ue Aue Oe Fe Sr) as (tf & Sf & Lf & _ & _ & Pf & Af & Of); [unfold Obeys; rewrite Pe; exact Logic.I|exists []; split; [reflexivity|constructor]|].
  pose proof (treach_one _ _ Re Sf) as Rf. pose proof (treach_under _ Rf) as Uf. pose proof (treach_tidy _ Rf) as Tf'. set (u' := X.Uc (X.u_got uw ++ octz p) (X.u_used uw) (X.u_wire uw) true (X.u_att uw) (X.u_rd uw)) in *.
  assert (Ff : Front1 (t_l tf) n u').
  { rewrite Lf. split; cbn [l_w l_saw]; [exact C1|exact C2|apply by_tx; exact (f1_tx _ _ _ Fe)|exact (f1_cov _ _ _ Fe)|exact (f1_whole _ _ _ Fe)|rewrite <- Lf; exact (un_fit _ _ _ _ Uf)|exact (f1_saw _ _ _ Fe)]. }
  assert (Tkf : took (t_w tf) (Up 0) Front = len (wdown ++ p)).
  { refine (eq_trans (f_equal (fun l => took (l_w l) (Up 0) Front) Lf) (eq_trans (f_equal (fun cs => match nth_error cs 0 with Some v => len (X.u_got v) | None => 0 end) C2) _)). cbn [nth_error u' X.u_got]. change (X.u_got uw) with (octz wdown). rewrite !length_app, Lo1, Lo2. reflexivity. }
  destruct (asks_again (t_l tf) n u' Ff (wt_side _ _ _ _ W)) as (_ & Sg); [rewrite Lf; exists []; exact (eq_trans Wio (eq_sym (app_nil_r (octz wdown ++ octz p))))| |reflexivity|].
  { split; [unfold told; rewrite Lf; exact Toe|]. change (l_w (t_l tf)) with (t_w tf). rewrite Tkf. unfold arrived. rewrite Lf. symmetry. exact Ae. }
  assert (Pf' : t_ph tf (Px 0) = Run) by (rewrite Pf; exact Pe).
  destruct (px_work tf n u' _ _ None Tf' Uf ltac:(rewrite Af; exact Aue) Of Ff Sg) as (tg & Sg' & Lg & _ & _ & Pg & _); [unfold Obeys; rewrite Pf'; exact Logic.I|eexists; split; [reflexivity|repeat constructor]|].
  pose proof (treach_one _ _ Rf Sg') as Rg. exists tg. split; [exact Rg|].
  assert (Og : o_or (t_w tg) 0 = shut_now (o_or (t_w ta) 0)) by exact (eq_trans (f_equal (fun l => o_or (l_w l) 0) Lg) (eq_trans (f_equal (fun l => o_or (l_w l) 0) Lf) Oc)).
  split; [rewrite Pg, Pf; cbn [te td t_ph]; rewrite Rp, Pb; apply set_w_at|]. split; [cbn [away]; rewrite Og; reflexivity|]. split; [rewrite Og; exact (wt_resp _ _ _ _ W)|]. split; [rewrite Og; exact (wt_lives _ _ _ _ W)|].
  assert (Wg : wrote (t_w tg) (Up 0) Back = len (wdown ++ p)) by (cbn [wrote]; rewrite Og; cbn [shut_now s_wire]; unfold t_w; now rewrite (wt_wire _ _ _ _ W)). rewrite Wg.
  split; [rewrite !length_app; rewrite Epq at 4; rewrite length_app; lia|]. split.
  - refine (eq_trans (f_equal (fun l => took (l_w l) (Up 0) Front) Lg) _). change (len (octz wdown ++ octz p) = len (wdown ++ p)). rewrite !length_app, Lo1, Lo2. reflexivity.
  - split; [exact (eq_trans (f_equal (fun l => told l (Up 0) Back) Lg) (eq_trans (f_equal (fun l => told l (Up 0) Back) Lf) Toe))|]. split; [rewrite Lg; cbn [l_log]; apply in_or_app; right; left; reflexivity|].
    split; [exact (f_equal (fun l => tx_of (l_w l) 1) Lg)|]. exact (eq_trans (f_equal (fun l => s_resp (side_o (l_w l) 1)) Lg) (s1_none _ _ _ _ (wt_side _ _ _ _ W))).
Qed.
Theorem reload_beside : exists ta t j, TReach ta /\ star Tstep ta t /\ 1 < j /\
  (t_ph t (Px 0) = Quit /\ t_ph t (Px 1) = Run /\ t_acc t (Dn 1) = Some (Px 0) /\ t_acc t (Dn j) = Some (Px 1)) /\
  (* the old one reads the answer after it was told to wind up, and a timer of it is set, so that it does not exit *)
  (took (t_w ta) (Up 0) Front = len wdown /\ took (t_w t) (Up 0) Front = len (wdown ++ wdown) /\ tx_of (t_w t) 1 = Some x1 /\ exists e, t_ent t q0 = Some e /\ e_kind e = KReply) /\
  (* the new one waits for the head of the next client *)
  exists e, t_ent t (Slot (Dn j) Back false) = Some e /\ e_kind e = KHead.
Proof.
  destruct (timed_start wdown [] (proj1 wd_split) (eq_sym (app_nil_r _))) as (ta & n & Ra & S & _ & W). destruct (holds_it _ _ _ _ Ra W S) as (A1 & O0 & P0 & _ & _).
  destruct (sy_few _ S) as (B & Few). set (j := Nat.max B 2). specialize (Few j ltac:(lia)).
  set (tb := TW (t_l ta) (t_now ta) (set_w (Px 1) (t_now ta) (t_clk ta)) (set_w (Px 1) Run (t_ph ta)) (t_acc ta) (t_own ta) (t_ent ta)). assert (Sb : Tstep ta tb) by (apply TsStart; apply (sy_rest _ S); discriminate).
  set (tc := TW (t_l tb) (t_now tb) (t_clk tb) (set_w (Px 0) Quit (t_ph tb)) (t_acc tb) (t_own tb) (t_ent tb)). assert (Sc : Tstep tb tc) by (apply TsQuit; cbn [tb t_ph]; rewrite set_w_off by discriminate; exact P0).
  set (t1 := fun E => TW (t_l tc) (t_now tc) (t_clk tc) (t_ph tc) (fun i => if conn_eqb i (Dn j) then Some (Px 1) else t_acc tc i) (t_own tc) E). set (td := t1 (fun q => set_to (clk_at (t1 (t_ent tc)) q) (t_ent tc q) (has (t1 (t_ent tc)) q))).
  assert (Sd : Tstep tc td).
  { apply (TsAccept _ _ _ _ tc (Px 1) (Dn j) _); [cbn [tc tb t_ph]; rewrite set_w_off by discriminate; apply set_w_at|exact Logic.I|exact Few|discriminate|]. intros q. exact (set_to_reset _ _ _). }
  assert (Tv : Travels (t_l td) (Up 0) Back (Dir (len (wdown ++ wdown)) (d_rst (l_dir (t_l td) (Up 0) Back)) None)).
  { change (t_l td) with (t_l ta). apply TvOctets; [exact (wt_none _ _ _ _ W _ _)|rewrite (wt_there _ _ _ _ W), length_app; pose proof wd_len; lia|]. cbn [wrote]. rewrite (wt_wire _ _ _ _ W). lia. }
  pose proof (line_work td _ _ _ Tv) as Se. match type of Se with Tstep _ ?x => set (te := x) in * end.
  pose proof (treach_one _ _ (treach_one _ _ (treach_one _ _ (treach_one _ _ Ra Sb) Sc) Sd) Se) as Re. pose proof (treach_under _ Re) as Ue. pose proof (treach_tidy _ Re) as Te.
  assert (Ae : arrived (t_l te) (Up 0) Back = len (wdown ++ wdown)) by (unfold arrived; cbn [te t_l l_dir]; now rewrite set_at).
  assert (Fe : Front1 (t_l te) n uw) by (destruct (waits_front _ _ _ _ W) as [F1 F2 F3 F4 F5 _ F7]; split; auto; exact (un_fit _ _ _ _ Ue)).
  assert (Nj : conn_eqb (Dn 1) (Dn j) = false) by (cbn [conn_eqb]; apply Nat.eqb_neq; lia).
  assert (A1e : t_acc te (Dn 1) = Some (Px 0)) by (cbn [te td t1 t_acc]; rewrite Nj; exact A1). assert (Ajd : t_acc te (Dn j) = Some (Px 1)) by (cbn [te td t1 t_acc]; rewrite (proj2 (conn_is _ _) eq_refl); reflexivity).
  assert (P0e : t_ph te (Px 0) = Quit) by (cbn [te td t1 tc t_ph]; apply set_w_at). assert (P1e : t_ph te (Px 1) = Run) by (cbn [te td t1 tc tb t_ph]; rewrite set_w_off by discriminate; apply set_w_at).
  destruct (reads_more (t_l te) n uw (octz wdown) Fe ltac:(vm_compute; discriminate) eq_refl) as (_ & Sr & C1 & C2).
  { change (l_w (t_l te)) with (l_w (t_l ta)). rewrite (wt_wire _ _ _ _ W). exists []. rewrite app_nil_r. apply octz_app. }
  { rewrite Ae. apply Nat.eq_le_incl. vm_compute. reflexivity. }
  match type of Sr with lstep _ _ _ _ _ (LW (by_px _ ?p) _ _ _ _ _) => set (pr := p) in * end.
  assert (Cl : forall k, m_cl (o_px (by_px (l_w (t_l te)) pr)) k = m_cl (o_px (l_w (t_l te))) k) by (intros k; destruct (Nat.eq_dec k 1) as [->|N]; [rewrite by_cl; symmetry; exact (f1_cl _ _ _ Fe)|now apply by_off]).
  assert (Bk : forall i, back (by_px (l_w (t_l te)) pr) i = back (l_w (t_l te)) i) by (intros [k|c]; cbn [back]; [unfold side_o; now rewrite Cl|reflexivity]).
  destruct (px_work te n uw pr [] None Te Ue A1e (sy_own _ S) Fe Sr) as (tf & Sf & Lf & _ & _ & Pf & Af & _).
  { unfold Obeys. rewrite P0e. split; cbn [l_w].
    - intros i _ Q. rewrite Bk. exact Q.
    - intros i _ _. left. destruct i as [k|c]; [exact (Cl k)|reflexivity].
    - intros k c _ X1 X2. exfalso. unfold tx_of in X1, X2. change (t_w te) with (l_w (t_l te)) in X2. rewrite Cl in X2. congruence.
    - intros k c _ (X1 & X2). exfalso. unfold tx_of in X1, X2. change (t_w te) with (l_w (t_l te)) in X2. rewrite Cl in X2. congruence.
    - intros i o o' _ X1 X2 X3 X4. change (t_w te) with (l_w (t_l te)) in X2. rewrite Bk in X2. congruence. }
  { exists []. split; [reflexivity|constructor]. }
  pose proof (treach_one _ _ Re Sf) as Rf. pose proof (treach_tidy _ Rf) as Tf. pose proof (treach_under _ Rf) as Uf. exists ta, tf, j. split; [exact Ra|].
  split; [exact (star_app _ _ _ _ (star_one _ _ _ Sb) (star_app _ _ _ _ (star_one _ _ _ Sc) (star_app _ _ _ _ (star_one _ _ _ Sd) (star_app _ _ _ _ (star_one _ _ _ Se) (star_one _ _ _ Sf)))))|]. split; [lia|].
  split; [rewrite Pf, Af; auto|]. assert (Wf : t_w tf = by_px (l_w (t_l te)) pr) by (unfold t_w; now rewrite Lf). split.
  - split; [cbn [took]; unfold con_o, t_w; rewrite (wt_cs _ _ _ _ W); vm_compute; reflexivity|]. rewrite Wf. split; [exact (eq_trans (f_equal (fun cs => match nth_error cs 0 with Some v => len (X.u_got v) | None => 0 end) C2) ltac:(vm_compute; reflexivity))|]. split; [exact (f_equal q_tx C1)|].
    pose proof (td_right _ Tf q0) as R. unfold Right in R. assert (Hq : has tf q0 = Some KReply).
    { assert (Ow : t_own tf 0 = Some (Px 0)) by (assert (X : X.tx_on (tx_of (t_w tf) 1) = Some 0) by (rewrite Wf; exact (f_equal (fun y => X.tx_on (q_tx y)) C1)); destruct (ho_tx _ Tf 1 0 X) as (_ & Y); rewrite <- Y, Af; exact A1e).
      unfold has, qowner, owner. cbn [q0 q_i q_s at_end]. rewrite Ow, Pf, P0e. cbn [alive]. fold q0. apply (reply_kind _ n (un_last _ _ _ _ Uf)); change (l_w (t_l tf)) with (t_w tf); rewrite Wf; [exact C1|]. exact (f_equal (fun cs => match nth_error cs 0 with Some v => negb (X.u_open v) | None => false end) C2). }
    rewrite Hq in R. destruct (t_ent tf q0) as [e|]; [|discriminate R]. exists e. split; [reflexivity|]. destruct R as (R & _). congruence.
  - pose proof (td_right _ Tf (Slot (Dn j) Back false)) as R. unfold Right in R. assert (Hq : has tf (Slot (Dn j) Back false) = Some KHead).
    { unfold has, qowner, owner. cbn [q_i q_s at_end]. rewrite Af, Ajd, Pf, P1e. cbn [alive]. unfold kind_of. cbn [q_i q_s q_wr]. change (l_w (t_l tf)) with (t_w tf). rewrite Wf, Bk. destruct Ra as (g & N & G & <-). change (l_w (t_l te)) with (t_w (g N)). rewrite (unaccepted _ _ _ _ _ _ N (Dn j) G (le_n N) Few). reflexivity. }
    rewrite Hq in R. destruct (t_ent tf (Slot (Dn j) Back false)) as [e|]; [|discriminate R]. exists e. split; [reflexivity|]. destruct R as (R & _). congruence.
Qed.
Theorem killed_beside : exists ta t, TReach ta /\ star Tstep ta t /\ TReach t /\ t_ph t (Px 0) = Dead /\
  (* the origin has carried out the request and written the whole answer; it has been told nothing *)
  s_resp (o_or (t_w t) 0) = [e1; OutEv 1 true wdown Whole] /\ wrote (t_w t) (Up 0) Back = len (wdown ++ wdown) /\ told (t_l t) (Up 0) Front = None /\
  (* it is never read, and client 1 gets nothing; that its connection is closed has not reached it *)
  took (t_w t) (Up 0) Front = len wdown /\ away (t_w t) (Dn 1) Back = true /\ wrote (t_w t) (Dn 1) Back = 0 /\ s_resp (side_o (t_w t) 1) = [] /\ tx_of (t_w t) 1 = None /\ told (t_l t) (Dn 1) Back = None.
Proof.
  destruct (timed_start wdown [] (proj1 wd_split) (eq_sym (app_nil_r _))) as (ta & n & Ra & S & _ & W). destruct (holds_it _ _ _ _ Ra W S) as (A1 & O0 & P0 & _ & _).
  destruct (dies ta (Px 0) ltac:(rewrite P0; reflexivity)) as (tb & Sb & Lb & Pb & Ab & Ob). pose proof (treach_one _ _ Ra Sb) as Rb. assert (Wb : t_w tb = t_w ta) by (unfold t_w; now rewrite Lb).
  assert (Db : t_ph tb (Px 0) = Dead) by (rewrite Pb; apply set_w_at). assert (Ab1 : t_acc tb (Dn 1) = Some (Px 0)) by (rewrite Ab; exact A1).
  destruct (release rfc cdp cdr hostb tb (Px 0) 1 ltac:(rewrite Db; discriminate) (treach_tidy _ Rb) (treach_under _ Rb) Ab1) as (tc & Sc & Aw & Tx & Oc & [Rp _ _ Rdi _ _] & _).
  destruct (dead_star rfc cdp cdr hostb _ _ _ Sc Db) as (Dc & Dw & Dr). destruct (Dw (Dn 1) Back Ab1) as (_ & W1 & _). destruct (Dw (Up 0) Front ltac:(cbn; rewrite Ob; exact O0)) as (_ & _ & W2). specialize (Dr (Dn 1) Ab1). cbn [back] in Dr.
  exists ta, tc. split; [exact Ra|]. split; [exact (star_app _ _ _ _ (star_one _ _ _ Sb) Sc)|]. split; [exact (treach_star _ _ Rb Sc)|]. split; [exact Dc|]. rewrite Wb in *.
  split; [rewrite Oc; exact (wt_resp _ _ _ _ W)|]. split; [cbn [wrote]; rewrite Oc; unfold t_w; now rewrite (wt_wire _ _ _ _ W)|]. split; [unfold told; rewrite Rdi, Lb; exact (wt_none _ _ _ _ W _ _)|].
  split; [rewrite W2; cbn [took]; unfold con_o, t_w; rewrite (wt_cs _ _ _ _ W); vm_compute; reflexivity|]. split; [exact Aw|].
  split; [rewrite W1; cbn [wrote]; unfold side_o, t_w; rewrite (wt_cl _ _ _ _ W); cbn [q_n]; now rewrite (s1_wire _ _ _ _ (wt_side _ _ _ _ W))|].
  split; [rewrite Dr; unfold side_o, t_w; rewrite (wt_cl _ _ _ _ W); exact (s1_none _ _ _ _ (wt_side _ _ _ _ W))|]. split; [exact Tx|]. unfold told. rewrite Rdi, Lb. exact (wt_none _ _ _ _ W _ _).
Qed.
End WIT.
