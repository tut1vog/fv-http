(** * DELTA09: the independent HAProxy and the HAProxy of IV

    IV has its HAProxy as [HapFeed.sstep]: the demultiplexer, the streams
    with what is there of a request, the server connection, and beside them
    a record of the reads and writes ([HapInterim.lst]).  [HR] relates its
    states to those of [HapProxy].  The model keeps the 100s that wait, and
    the records of a stream, in the stream; IV keeps them in functions of
    the address.

    - [hap_there]: each step of IV's HAProxy is one of the model;
    - [hap_back]: each step of the model is one of IV's.
    So for HAProxy nothing is lost, and nothing comes in: the two have the
    same steps.  What is different is what they load and what they mention.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HapReqLine HapHeaders HapReq.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require HapProxy.
From IVLife Require Import HapReuse HapMany HapSafe HapOrigin HapFwdRec HapFwdObs HapRelay HapRespSrc HapRespObs RespText HapRespOut CloseRules HapClose HapPtr RespCut RespEvents HapInterim HapFeed HapFeedSrc HccExpand.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module M := DMHaproxy.HapProxy.

(** ** The same words *)
Definition mr (r : resp) : M.resp := M.Resp (rp_vsn r) (rp_code r) (rp_fields r) (rp_body r) (rp_trail r) (rp_close r).
Definition ur (r : M.resp) : resp := Resp (M.rp_vsn r) (M.rp_code r) (M.rp_fields r) (M.rp_body r) (M.rp_trail r) (M.rp_close r).
Lemma mr_ur r : mr (ur r) = r. Proof. destruct r. reflexivity. Qed.
Definition mch (c : option (resp * bytes)) : option (M.resp * bytes) := option_map (fun x => (mr (fst x), snd x)) c.
Definition mrd (e : ev) : M.rd_ev := M.RdEv (ev_no e) (ev_fin e) (ev_at e).
Definition mwr (e : wev) : M.wr_ev := M.WrEv (ev_no (fst e)) (ev_fin (fst e)) (ev_at (fst e)) (snd e).
Lemma same_kept f : M.kept_field f = plain_field f. Proof. reflexivity. Qed.
Lemma same_ok r : M.out_ok (mr r) <-> Out_ok r. Proof. split; intros [A B C D]; split; assumption. Qed.
Lemma same_text ka why r : M.final_text ka why (mr r) = hap_text ka why r. Proof. reflexivity. Qed.
Lemma same_100 why : M.text100 why = text100 why. Proof. reflexivity. Qed.
Lemma same_reads q m t rest r : M.reads_final q m t rest (mr r) <-> Reads1 q m t rest r. Proof. split; intros H; exact H. Qed.

(** ** The same state *)
(** The stream at [a]; an address without one has nothing. *)
Definition at_one (ic : nat -> list bytes) (l : lst) (a : nat) (o : option strm_obj) (s : option M.stream) : Prop :=
  match o, s with
  | Some o, Some s => M.so_req s = so_req o /\ M.so_int s = ic a /\ M.so_resp s = mch (so_ch o) /\ M.so_lab s = l_lab l a /\ M.so_fin s = l_fin l a /\ (so_ch o = None -> l_fin l a = None)
  | None, None => ic a = [] /\ l_lab l a = [] /\ l_fin l a = None
  | _, _ => False end.

Section CORR.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (B : octs).
Local Abbreviation Hstep := (sstep K Sg kf cap).
Local Abbreviation Mstep := (M.hstep K Sg kf cap).
Record PR (p : pst) (ic : nat -> list bytes) (l : lst) (q : M.prog) : Prop := mkPR {
  pr_heap : forall a, at_one ic l a (p_heap p a) (M.p_heap q a);
  pr_wait : M.p_wait q = p_wait p; pr_fcur : M.p_fcur q = p_fcur p; pr_bcur : M.p_bcur q = p_bcur p;
  pr_fsent : M.p_fsent q = p_fsent p; pr_fend : M.p_fend q = p_fend p; pr_keep : M.p_keep q = p_keep p; pr_back : M.p_back q = p_back p;
  pr_res : M.p_res q = p_res p; pr_in : M.p_in q = p_in p; pr_pos : M.p_pos q = p_pos p; pr_got : M.p_got q = p_got p; pr_out : M.p_out q = p_out p }.
Record HR (s : sst K) (l : lst) (h : M.st K) : Prop := mkHR {
  hr_at : M.c_at (M.h_c h) = f_at K (s_f K s); hr_had : M.c_had (M.h_c h) = had K B s; hr_n : M.c_n (M.h_c h) = nreq K (s_f K s);
  hr_p : PR (q_p (s_q K s)) (q_ic (s_q K s)) l (M.h_p h);
  hr_rd : M.g_rd (M.h_log h) = map mrd (l_R l); hr_wr : M.g_wr (M.h_log h) = map mwr (l_W l) }.
Lemma hr0 : HR (Sst K (front0 K (HapMany.begin K Sg false B)) q0) l0 (M.start K Sg B).
Proof. split; try reflexivity; [unfold had, later_got; cbn; symmetry; apply app_nil_r|]. split; try reflexivity. intros a. cbn. auto. Qed.
Lemma had_move f v y q q' : had K B (Sst K (move K f v y) q) = had K B (Sst K f q') ++ dev_recv K v.
Proof. unfold had, later_got, d_recvd. cbn. rewrite flat_map_app. cbn. rewrite app_nil_r, !app_assoc. reflexivity. Qed.

Ltac pr := split; cbn; try reflexivity; try assumption; auto.
Ltac look a := let X := fresh "At" in match goal with Hp : forall b, at_one _ _ b _ _ |- _ => pose proof (Hp a) as X; unfold at_one in X end.

Ltac un := repeat (progress (unfold live, HapRelay.upd, M.upd in *; cbn in * )).
Lemma longer (z t : bytes) : t <> [] -> (length (z ++ t) =? length z) = false.
Proof. intros N. apply Nat.eqb_neq. rewrite length_app. destruct t; [congruence|cbn; lia]. Qed.
Lemma further n (t : bytes) : t <> [] -> (n + length t =? n) = false.
Proof. intros N. apply Nat.eqb_neq. destruct t; [congruence|cbn; lia]. Qed.
(** An address that a step does not touch. *)
Lemma at_same ic l l2 p' b s : at_one ic l b (p_heap p' b) s -> l_lab l2 b = live p' (l_lab l) b ->
  l_fin l2 b = match p_heap p' b with Some o => match so_ch o with None => None | Some _ => l_fin l b end | None => None end -> at_one (live p' ic) l2 b (p_heap p' b) s.
Proof.
  intros A L F. unfold at_one, live in *. rewrite L, F. destruct (p_heap p' b) as [o|], s as [s|]; try contradiction; auto. destruct A as (A1 & A2 & A3 & A4 & A5 & A6). destruct (so_ch o); [auto 8|rewrite (A6 eq_refl) in *; auto 8].
Qed.
Ltac same_at b := eapply at_same; [match goal with Hp : forall b, at_one _ _ b _ _ |- _ => exact (Hp b) end|reflexivity|cbn; rewrite ?Nat.eqb_refl; reflexivity].
Ltac logs := cbn; rewrite ?Nat.eqb_refl, ?app_nil_r, ?map_app; auto.
Theorem hap_there s l s' l' h : Hstep s l s' l' -> HR s l h -> exists h', Mstep h h' /\ HR s' l' h'.
Proof.
  intros S R. destruct h as [c q g]. destruct R as [Ra Rh Rn Rp Rr Rw]. cbn [M.h_c M.h_p M.h_log] in *. destruct S as [f x l v y D C|f p ic l a kp G W F Fe N Dt p'|f p ic l v y h h' z a ch G D So So' Dd Z W F Hp|f p ic l v y h h' z a G D So So' Dd Z Bc F Cu|f p ic l p' S Ic|f p ic l a st t rest why Bc Hp Cu Pu V11 Rs Sk Rd|f p ic l a why r F Hp Fs Ic|f x l m c0 d e c' w' G F Rc Ao A1 Nx A2 Le];
    cbn [s_f s_q q_p q_ic] in *.
  - eexists. split; [apply M.HFeed; [rewrite Ra; exact D|rewrite (pr_got _ _ _ _ Rp), Rn, Ra; exact C]|].
    split; cbn; auto. { rewrite Rh, (had_move _ _ _ _ x). reflexivity. }
  - (* a stream *) subst p'. destruct q as [hp wt fc bc fs fe kp0 bk rs i pos got z]. destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]. cbn in *. subst.
    eexists. split; [apply (M.HStream K Sg kf cap c _ g a kp); cbn; try assumption; [congruence|look a; rewrite N in At; destruct (hp a); [destruct At|reflexivity]|rewrite Ra; exact Dt]|].
    split; cbn; auto; [|rewrite Nat.eqb_refl, app_nil_r; exact Rr|rewrite Nat.eqb_refl, app_nil_r; exact Rw]. split; cbn; auto; try (rewrite Ra; reflexivity).
    intros b. look b. unfold at_one in *. un. rewrite Nat.eqb_refl. destruct (b =? a) eqn:Q.
    + apply Nat.eqb_eq in Q as ->. rewrite N in At. destruct (hp a); [destruct At|]. destruct At as (Z1 & Z2 & Z3). cbn in *. rewrite ?Z1, ?Z2, ?Ra. auto 8.
    + destruct (p_heap p b) as [o|]; [|destruct (hp b); [exact At|auto]]. destruct (hp b) as [s|]; [|exact At]. destruct At as (A1 & A2 & A3 & A4 & A5 & A6). destruct (so_ch o) eqn:Q'; auto 8. rewrite (A6 eq_refl) in *. auto 8.
  - (* more, for a stream that waits *) destruct q as [hp wt fc bc fs fe kp0 bk rs i pos got z0]. destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]. cbn in *. subst.
    pose proof (P1 a) as Ata. rewrite Hp in Ata. cbn in Ata. destruct (hp a) as [s|] eqn:Es; [|destruct Ata]. destruct Ata as (A1 & A2 & A3 & A4 & A5 & A6).
    eexists. split; [apply (M.HWait K Sg kf cap c _ g v y h h' z a s); cbn; rewrite ?Ra; try assumption; congruence|].
    split; cbn; auto; [rewrite Rh, (had_move _ _ _ _ (Q p ic)); reflexivity|]. split; cbn; auto.
    intros b. look b. unfold at_one in *. un. destruct (b =? a) eqn:Q; [|exact At]. apply Nat.eqb_eq in Q as ->. cbn. auto 8.
  - (* and for one that has the connection *) destruct q as [hp wt fc bc fs fe kp0 bk rs i pos got z0]. destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]. cbn in *. subst.
    eexists. split; [apply (M.HMore K Sg kf cap c _ g v y h h' z a); cbn; rewrite ?Ra; try assumption; congruence|].
    split; cbn; auto; [rewrite Rh, (had_move _ _ _ _ (Q p ic)); reflexivity|]. split; cbn; auto.
  - (* the other steps *) destruct S;
      (destruct q as [hp0 wt0 fc0 bc0 fs0 fe0 kp0 bk0 rs0 i0 pos0 got0 z0]; destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]; cbn in P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13; subst).
    + exfalso. destruct H0 as [h1 D|w c1 En Er _]; [exact (none_decided _ _ _ _ D)|]. unfold ends, noreq in En. cbn in En. destruct g0 as [|g0]; [injection En as <-; discriminate Er|destruct g0; discriminate En].
    + (* take *) pose proof (P1 a) as Ata. cbn in Ata. rewrite H in Ata. destruct (hp0 a) as [s|] eqn:Es; [|destruct Ata]. destruct Ata as (A1 & A2 & A3 & A4 & A5 & A6).
      eexists. split; [eapply M.HTake; [exact Es|exact A1|eassumption]|]. split; logs. split; logs. intros b0. same_at b0.
    + eexists. split; [eapply M.HAway|]. split; logs. split; logs. intros b0. same_at b0.
    + eexists. split; [eapply M.HBack; eassumption|]. split; logs. split; logs. intros b0. same_at b0.
    + eexists. split; [apply (M.HRecv K Sg kf cap) with (x := x)|]. split; logs. split; logs. intros b0. same_at b0.
    + (* a final response read *) pose proof (P1 a) as Ata. cbn in Ata. rewrite H in Ata. destruct (hp0 a) as [s|] eqn:Es; [|destruct Ata]. destruct Ata as (A1 & A2 & A3 & A4 & A5 & A6).
      eexists. split; [eapply (M.HFinal K Sg kf cap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q11 t rest (mr r)); try eassumption|]. split; logs; rewrite ?(further _ _ H3); logs; [|rewrite Rr; reflexivity]. split; logs.
      intros b0. destruct (b0 =? a) eqn:Q0.
      * apply Nat.eqb_eq in Q0 as ->. unfold at_one. un. rewrite ?Nat.eqb_refl, ?(further _ _ H3), ?Nat.eqb_refl, ?Rr, ?length_map. cbn. repeat split; auto. discriminate.
      * assert (Q1 : (a =? b0) = false) by (rewrite Nat.eqb_sym; exact Q0). unfold at_one. look b0. un. rewrite Q0, (further _ _ H3), Q1. destruct (hp b0) as [o1|], (hp0 b0) as [s1|]; try contradiction; auto. destruct At as (B1 & B2 & B3 & B4 & B5 & B6). destruct (so_ch o1) eqn:Q2; [auto 8|rewrite (B6 eq_refl) in *; auto 8].
    + (* and written *) pose proof (P1 a) as Ata. cbn in Ata. rewrite H in Ata. destruct (hp0 a) as [s|] eqn:Es; [|destruct Ata]. destruct Ata as (A1 & A2 & A3 & A4 & A5 & A6). pose proof (Ic eq_refl eq_refl a eq_refl) as Ia.
      assert (Nt : hap_text kp why r <> []) by discriminate.
      eexists. split; [eapply (M.HPut K Sg kf cap _ _ _ _ _ _ _ _ _ _ _ _ _ a s (mr r) why); [exact Es|congruence|exact A3|apply same_ok; assumption]|].
      split; logs; rewrite ?(longer _ _ Nt); logs; [|rewrite Rw; unfold mwr; cbn; rewrite A5, (length_app z); reflexivity]. split; logs.
      intros b0. destruct (b0 =? a) eqn:Q0.
      * apply Nat.eqb_eq in Q0 as ->. unfold at_one. un. rewrite Nat.eqb_refl. rewrite A4, Ia. auto 8.
      * unfold at_one. look b0. un. rewrite Q0, Nat.eqb_refl. destruct (hp b0) as [o1|], (hp0 b0) as [s1|]; try contradiction; auto. destruct At as (B1 & B2 & B3 & B4 & B5 & B6). destruct (so_ch o1) eqn:Q2; [auto 8|rewrite (B6 eq_refl) in *; auto 8].
    + (* one of its own *) pose proof (P1 a) as Ata. cbn in Ata. rewrite H in Ata. destruct (hp0 a) as [s|] eqn:Es; [|destruct Ata]. destruct Ata as (A1 & A2 & A3 & A4 & A5 & A6). pose proof (Ic eq_refl eq_refl a eq_refl) as Ia.
      eexists. split; [eapply (M.HOwn K Sg kf cap _ _ _ _ _ _ _ _ _ _ _ _ _ a s t); [exact Es|congruence|exact A3|assumption]|].
      split; logs; rewrite ?(longer _ _ H0); logs; [|rewrite Rw; unfold mwr; cbn; rewrite (A6 eq_refl), (length_app z); reflexivity]. split; logs. intros b0. same_at b0.
    + eexists. split; [eapply M.HDone|]. split; logs. split; logs. intros b0. same_at b0.
    + eexists. split; [eapply M.HEnd|]. split; logs. split; logs. intros b0. same_at b0.
    + eexists. split; [eapply M.HDown|]. split; logs. split; logs. intros b0. same_at b0.
    + destruct (H eq_refl) as (N1 & N2 & N3). eexists. split; [apply (M.HFree K Sg kf cap) with (a := a); assumption|]. split; logs. split; logs. intros b0.
      unfold at_one. look b0. un. rewrite Nat.eqb_refl. destruct (b0 =? a); [auto|]. destruct (hp b0) as [o1|], (hp0 b0) as [s1|]; try contradiction; auto. destruct At as (B1 & B2 & B3 & B4 & B5 & B6). destruct (so_ch o1) eqn:Q2; [auto 8|rewrite (B6 eq_refl) in *; auto 8].
  - (* a 100 read *) destruct p as [hp1 wt1 fc1 bc1 fs1 fe1 kp1 bk1 rs1 i1 pos1 got1 z1]. destruct q as [hp wt fc bc fs fe kp0 bk rs i pos got z0]. destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]. cbn in *. subst.
    pose proof (P1 a) as Ata. destruct (hp1 a) as [o|] eqn:Eo; [|congruence]. destruct (hp a) as [s|] eqn:Es; [|destruct Ata]. destruct Ata as (A1 & A2 & A3 & A4 & A5 & A6).
    eexists. split; [eapply M.HInterim; eassumption|].
    split; cbn; auto; [|rewrite map_app, Rr; reflexivity]. split; cbn; auto.
    intros b. look b. unfold at_one in *. un. destruct (b =? a) eqn:Q; [|exact At]. apply Nat.eqb_eq in Q as ->. rewrite Eo. cbn. rewrite A2, A4, Rr, length_map. auto 8.
  - (* a 100 written *) destruct p as [hp1 wt1 fc1 bc1 fs1 fe1 kp1 bk1 rs1 i1 pos1 got1 z1]. destruct q as [hp wt fc bc fs fe kp0 bk rs i pos got z0]. destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]. cbn in *. subst.
    pose proof (P1 a) as Ata. destruct (hp1 a) as [o|] eqn:Eo; [|congruence]. destruct (hp a) as [s|] eqn:Es; [|destruct Ata]. destruct Ata as (A1 & A2 & A3 & A4 & A5 & A6).
    eexists. split; [eapply M.HRelay; [eassumption|rewrite A2; exact Ic]|].
    split; cbn; auto; [|rewrite map_app, Rw, A4; reflexivity]. split; cbn; auto.
    intros b. look b. unfold at_one in *. un. destruct (b =? a) eqn:Q; [|exact At]. apply Nat.eqb_eq in Q as ->. rewrite Eo. cbn. rewrite A4. auto 8.
  - (* the next request *) destruct c as [at0 hd n fr up]. cbn in *. subst. destruct f as [fm ke nw tr [lo w]]. cbn in *. subst.
    eexists. split; [eapply M.HReuse; [rewrite (pr_got _ _ _ _ Rp); exact G|rewrite (pr_fcur _ _ _ _ Rp); exact F|eassumption..]|].
    split; cbn; auto; [|unfold nreq; cbn; rewrite length_app; cbn; lia]. unfold had, later_got. cbn. rewrite !flat_map_app. cbn. rewrite !app_nil_r, !app_assoc. reflexivity.
Qed.

(** *** And back *)
Ltac at_a a s Es o Eo := let At := fresh "At" in match goal with Hp : forall b, at_one _ _ b _ _ |- _ => pose proof (Hp a) as At end; unfold at_one in At; cbn in At; rewrite Es in At;
  match type of At with match ?h a with _ => _ end => destruct (h a) as [o|] eqn:Eo end; [|destruct At]; destruct At as (A1 & A2 & A3 & A4 & A5 & A6).
Ltac opn := match goal with Rp : PR ?p _ _ _ |- _ => destruct p as [hp1 wt1 fc1 bc1 fs1 fe1 kp1 bk1 rs1 i1 pos1 got1 z1]; destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13] end; cbn [M.p_heap p_heap M.p_wait p_wait M.p_fcur p_fcur M.p_bcur p_bcur M.p_fsent p_fsent M.p_fend p_fend M.p_keep p_keep M.p_back p_back M.p_res p_res M.p_in p_in M.p_pos p_pos M.p_got p_got M.p_out p_out] in *; subst.
Ltac easy_ic := cbn; intros; congruence.
Theorem hap_back s l h h' : Mstep h h' -> HR s l h -> exists s' l', Hstep s l s' l' /\ HR s' l' h'.
Proof.
  intros S R. destruct s as [f [p ic]]. destruct R as [Ra Rh Rn Rp Rr Rw]. destruct S; cbn [M.h_c M.h_p M.h_log M.c_at M.c_had M.c_n s_f s_q q_p q_ic] in *.
  - do 2 eexists. split; [apply CQuiet; [rewrite <- Ra; eassumption|cbn; unfold cur; rewrite <- (pr_got _ _ _ _ Rp), <- Rn, <- Ra; assumption]|]. split; cbn; auto. rewrite Rh, (had_move _ _ _ _ (Q p ic)). reflexivity.
  - (* a stream *) destruct p0 as [hp wt fc bc fs fe kp0 bk rs i pos got z]. destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]. cbn in *. subst.
    assert (N : p_heap p a = None /\ ic a = [] /\ l_lab l a = []) by (pose proof (P1 a) as At; unfold at_one in At; rewrite H3 in At; destruct (p_heap p a); [destruct At|]; tauto). destruct N as (N & Z1 & Z2).
    do 2 eexists. split; [apply (CRead K Sg kf cap f p ic l a kp); auto; [congruence|unfold cur; rewrite <- Ra; assumption]|].
    split; cbn; auto; [|rewrite Nat.eqb_refl, app_nil_r; exact Rr|rewrite Nat.eqb_refl, app_nil_r; exact Rw]. split; cbn; auto; try (rewrite Ra; reflexivity).
    intros b. destruct (b =? a) eqn:Q0.
    + apply Nat.eqb_eq in Q0 as ->. unfold at_one. un. rewrite !Nat.eqb_refl, Z1, Z2, Ra. auto 8.
    + unfold at_one. look b. un. rewrite Q0, Nat.eqb_refl. destruct (p_heap p b) as [o|]; [|destruct (hp b); [exact At|auto]]. destruct (hp b) as [s|]; [|exact At]. destruct At as (A1 & A2 & A3 & A4 & A5 & A6). destruct (so_ch o) eqn:Q'; auto 8. rewrite (A6 eq_refl) in *. auto 8.
  - (* more, for a stream that waits *) destruct p0 as [hp wt fc bc fs fe kp0 bk rs i pos got z0]. destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]. cbn in *. subst. rewrite Ra in *.
    at_a a s H7 o Eo. rewrite H8 in A1. destruct o as [rq ch]. cbn in *. subst rq.
    do 2 eexists. split; [apply (CWait K Sg kf cap f p ic l v y h h' z a ch); auto; congruence|]. split; cbn; auto; [rewrite Rh, (had_move _ _ _ _ (Q p ic)); reflexivity|]. split; cbn; auto.
    intros b. look b. unfold at_one in *. un. destruct (b =? a) eqn:Q0; [|exact At]. apply Nat.eqb_eq in Q0 as ->. cbn. auto 8.
  - destruct p0 as [hp wt fc bc fs fe kp0 bk rs i pos got z0]. destruct Rp as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13]. cbn in *. subst. rewrite Ra in *.
    do 2 eexists. split; [apply (CMore K Sg kf cap f p ic l v y h h' z a); auto; congruence|]. split; cbn; auto; [rewrite Rh, (had_move _ _ _ _ (Q p ic)); reflexivity|]. split; cbn; auto.
  - (* the next request *) destruct f as [fm ke nw tr at0]. cbn in Ra. subst at0.
    pose proof (pr_got _ _ _ _ Rp) as Pg. pose proof (pr_fcur _ _ _ _ Rp) as Pf. unfold nreq in Rn. cbn in Rn.
    do 2 eexists. split; [apply (CNext K Sg kf cap (Fr K fm ke nw tr (LOut, w)) (Q p ic) l [] m d e m' w'); cbn; auto; congruence|].
    split; cbn; auto; [|unfold nreq; cbn; rewrite length_app; cbn; rewrite Rn; cbn; lia]. unfold HapFeedSrc.had, later_got in *. cbn in *. rewrite Rh, !flat_map_app. cbn. rewrite !app_nil_r, !app_assoc. reflexivity.
  - opn. at_a a s0 H o Eo. rewrite H0 in A1. destruct o as [rq ch]. cbn in *. subst rq. do 2 eexists. split; [eapply COther; [eapply PTake; [exact Eo|eassumption]|easy_ic]|]. split; logs. split; logs. intros b0. same_at b0.
  - opn. do 2 eexists. split; [eapply COther; [eapply PAway|easy_ic]|]. split; logs. split; logs. intros b0. same_at b0.
  - opn. do 2 eexists. split; [eapply COther; [eapply PBack; eassumption|easy_ic]|]. split; logs. split; logs. intros b0. same_at b0.
  - opn. do 2 eexists. split; [eapply COther; [apply PRecv with (x := x)|easy_ic]|]. split; logs. split; logs. intros b0. same_at b0.
  - (* a final response read *) opn. at_a a s0 H o Eo. rewrite <- (mr_ur r) in H4. apply same_reads in H4.
    do 2 eexists. split; [eapply COther; [eapply PResp with (r := ur r); try eassumption|easy_ic]|]. split; logs; rewrite ?(further _ _ H3); logs; [|rewrite Rr; reflexivity]. split; logs.
    intros b0. destruct (b0 =? a) eqn:Q0.
    + apply Nat.eqb_eq in Q0 as ->. unfold at_one. un. rewrite ?Nat.eqb_refl, ?(further _ _ H3), ?Nat.eqb_refl, ?Rr, ?length_map. cbn. rewrite mr_ur. repeat split; auto. discriminate.
    + assert (Q1 : (a =? b0) = false) by (rewrite Nat.eqb_sym; exact Q0). unfold at_one. look b0. un. rewrite Q0, (further _ _ H3), Q1. destruct (hp1 b0) as [o1|], (hp b0) as [s1|]; try contradiction; auto. destruct At as (B1 & B2 & B3 & B4 & B5 & B6). destruct (so_ch o1) eqn:Q2; [auto 8|rewrite (B6 eq_refl) in *; auto 8].
  - (* a 100 read *) opn. at_a a s0 H o Eo. do 2 eexists. split; [eapply CRead100; cbn; try eassumption; try reflexivity; congruence|].
    split; cbn; auto; [|rewrite map_app, Rr; reflexivity]. split; cbn; auto.
    intros b0. unfold at_one. look b0. un. destruct (b0 =? a) eqn:Q0; [|exact At]. apply Nat.eqb_eq in Q0 as ->. rewrite Eo. cbn. rewrite A2, A4, Rr, length_map. auto 8.
  - (* a 100 written *) opn. at_a a s0 H o Eo. do 2 eexists. split; [eapply (CWrite100 K Sg kf cap f _ ic l a why l0); cbn; auto; congruence|].
    split; cbn; auto; [|rewrite map_app, Rw, A4; reflexivity]. split; cbn; auto.
    intros b0. unfold at_one. look b0. un. destruct (b0 =? a) eqn:Q0; [|exact At]. apply Nat.eqb_eq in Q0 as ->. rewrite Eo. cbn. rewrite A4. auto 8.
  - (* a final response written *) opn. at_a a s0 H o Eo. destruct o as [rq ch]. cbn in A1, A3, A6. destruct ch as [[r0 w0]|]; [|cbn in A3; congruence]. rewrite H1 in A3. cbn in A3. injection A3 as -> ->.
    assert (Nt : hap_text kp1 w0 r0 <> []) by discriminate. apply same_ok in H2.
    do 2 eexists. split; [eapply COther; [eapply PPut; [exact Eo|exact H2]|cbn; intros _ _ a0 [= <-]; congruence]|].
    split; logs; rewrite ?(longer _ _ Nt); logs; [|rewrite Rw; unfold mwr; cbn; rewrite A5, (length_app z1); reflexivity]. split; logs.
    intros b0. destruct (b0 =? a) eqn:Q0.
    + apply Nat.eqb_eq in Q0 as ->. unfold at_one. un. rewrite ?Nat.eqb_refl, A4, <- A2, H0. auto 8.
    + unfold at_one. look b0. un. rewrite Q0, Nat.eqb_refl. destruct (hp1 b0) as [o1|], (hp b0) as [s1|]; try contradiction; auto. destruct At as (B1 & B2 & B3 & B4 & B5 & B6). destruct (so_ch o1) eqn:Q2; [auto 8|rewrite (B6 eq_refl) in *; auto 8].
  - (* one of its own *) opn. at_a a s0 H o Eo. destruct o as [rq ch]. cbn in A1, A3, A6. destruct ch as [[r0 w0]|]; [cbn in A3; congruence|].
    do 2 eexists. split; [eapply COther; [eapply POwn with (t := t); [exact Eo|assumption]|cbn; intros _ _ a0 [= <-]; congruence]|].
    split; logs; rewrite ?(longer _ _ H2); logs; [|rewrite Rw; unfold mwr; cbn; rewrite (A6 eq_refl), (length_app z1); reflexivity]. split; logs. intros b0. same_at b0.
  - opn. do 2 eexists. split; [eapply COther; [eapply PNext|easy_ic]|]. split; logs. split; logs. intros b0. same_at b0.
  - opn. do 2 eexists. split; [eapply COther; [eapply PEnd|easy_ic]|]. split; logs. split; logs. intros b0. same_at b0.
  - opn. do 2 eexists. split; [eapply COther; [eapply PDown|easy_ic]|]. split; logs. split; logs. intros b0. same_at b0.
  - opn. do 2 eexists. split; [eapply COther; [apply PFree with (a := a); auto|easy_ic]|]. split; logs. split; logs. intros b0.
    unfold at_one. look b0. un. rewrite Nat.eqb_refl. destruct (b0 =? a); [auto|]. destruct (hp1 b0) as [o1|], (hp b0) as [s1|]; try contradiction; auto. destruct At as (B1 & B2 & B3 & B4 & B5 & B6). destruct (so_ch o1) eqn:Q2; [auto 8|rewrite (B6 eq_refl) in *; auto 8].
Qed.
End CORR.
