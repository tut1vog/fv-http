(** * The reason text of a relayed response is one that was read (for IV895)

    [HapNums.Put] says that a final event to the client that was made from
    event [m] of the server is [hap_text kp why r], for the response [r]
    read as event [m] and some text [why].  Here: [why] is the reason text
    that [h1_parse_msg_hdrs] found in the octets of event [m]
    ([Reason_is]).  So a relayed response is a response text, and a client
    can be asked what it reads.  Nothing of who asked for it.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Spec.
From FvHttp Require HapResp.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From IVLife Require Import HapSafe HapOrigin HapFwdRec HapRelay HapRespSrc HapRespObs RespText HapRespOut CloseRules HapClose HapPtr RespCut RespEvents HccExpand HapInterim HapFeed HapNums.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition Reason_is (p : pst) (R : list ev) (m : nat) (why : bytes) : Prop :=
  exists e v code x, nth_error R m = Some e /\ HapResp.prun HapResp.PBefore (at_place (p_in p) (ev_at e)) = HapResp.PDone v code why x.
Definition ChanW (p : pst) (R : list ev) (o : strm_obj) (lf : option nat) : Prop := match so_ch o, lf with Some (_, why), Some m => Reason_is p R m why | _, _ => True end.
Definition PutW (p : pst) (R : list ev) (y : wev) : Prop := ev_fin (fst y) = true -> forall m, snd y = Some m ->
  exists r kp why, Read_as p R m r /\ Out_ok r /\ Reason_is p R m why /\ at_place (p_out p) (ev_at (fst y)) = hap_text kp why r.
Record Told (p : pst) (l : lst) : Prop := mkTold { td_ch : forall a o, p_heap p a = Some o -> ChanW p (l_R l) o (l_fin l a); td_put : forall y, In y (l_W l) -> PutW p (l_R l) y }.

Lemma reason_more p p' R Rx z m why : HapRelay.Run 0 (map ev_at R) (p_pos p) -> p_pos p <= length (p_in p) -> p_in p' = p_in p ++ z -> Reason_is p R m why -> Reason_is p' (R ++ Rx) m why.
Proof.
  intros Rr Lp Ei (e & v & c & x & E & P). exists e, v, c, x. split; [exact (nth_old _ _ _ _ E)|]. rewrite Ei, place_app; [exact P|]. pose proof (run_le _ _ _ Rr (ev_at e) (in_map ev_at _ _ (nth_error_In _ _ E))). lia.
Qed.
Section RUN.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (x : dst K).
Local Abbreviation Nlog := (nlog K Sg kf cap x).

(** A step that keeps the octets that were there. *)
Lemma told_more p ic l p' l' z t Rx Wx : Txs p ic l -> Told p l -> p_in p' = p_in p ++ z -> p_out p' = p_out p ++ t -> l_R l' = l_R l ++ Rx -> l_W l' = l_W l ++ Wx -> Kept_log p p' ->
  (forall a o, p_heap p' a = Some o -> ChanW p' (l_R l') o (l_fin l' a)) -> (forall y, In y Wx -> PutW p' (l_R l') y) -> Told p' l'.
Proof.
  intros [T1 T2 T3 _ _ _ _ _] [_ D2] Ei Eo ER EW Lg H1 H2. split; [exact H1|]. intros y I. rewrite EW in I. apply in_app_or in I as [I|I]; [|exact (H2 y I)].
  intros Fy m Em. destruct (D2 y I Fy m Em) as (r & kp & why & A & O & W & Tx). exists r, kp, why. rewrite ER. split; [exact (as_more p p' _ Rx z T1 T2 Ei Lg m r A)|]. split; [exact O|]. split; [exact (reason_more p p' _ Rx z m why T1 T2 Ei W)|].
  rewrite Eo, place_app; [exact Tx|]. pose proof (run_le _ _ _ T3 (ev_at (fst y)) (in_map ev_at _ _ (in_map fst _ _ I))). lia.
Qed.
Lemma chan_same p p' R Rx z o o' lf : HapRelay.Run 0 (map ev_at R) (p_pos p) -> p_pos p <= length (p_in p) -> p_in p' = p_in p ++ z -> so_ch o' = so_ch o \/ so_ch o' = None -> ChanW p R o lf -> ChanW p' (R ++ Rx) o' lf.
Proof.
  intros Rr Lp Ei [E|E] C; unfold ChanW in *; rewrite E; [|exact I]. destruct (so_ch o) as [(r & why)|]; [|exact I]. destruct lf as [m|]; [|exact I]. exact (reason_more p p' _ Rx z m why Rr Lp Ei C).
Qed.

Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out so_ch so_req] in *.
Lemma told_other f p p' ic l n : Own K (Sst K f (Q p ic)) l n -> Told p l -> pstep true K (noreq K Sg) p p' -> Told p' (base_l p p' l).
Proof.
  intros (P & C & T) D S. unfold p_of in *. cbn [s_f s_q q_p q_ic] in *. pose proof (log_kept K Sg p p' S) as Lg. pose proof T as [T1 T2 T3 T4 _ T6 _ _].
  destruct (kind K _ p p' S) as [Kp Ko (z & Ki) Kh|a o o' t Ba Rs Ho Ho' Oth Hc Kp Nt Ki Ko Kb _|a o o' t Fa Fs Fs' Ho Ho' Oth Hc Ko Nt Kp Ki Kb].
  - (* no octets *)
    apply (told_more p ic l p' _ z [] [] [] T D); auto; try (cbn; rewrite ?Kp, ?Ko, Nat.eqb_refl; reflexivity); try (rewrite app_nil_r; exact Ko); [|intros ? []].
    intros a o' Ea. cbn [base_l l_R l_fin]. rewrite Ea, Kp, Nat.eqb_refl, app_nil_r. destruct (so_ch o') as [(r & why)|] eqn:Eo'; [|unfold ChanW; rewrite Eo'; exact I].
    assert (X : exists o, p_heap p a = Some o /\ so_ch o = so_ch o').
    { destruct S; flat; try (exists o'; auto; fail).
      all: destruct (Nat.eq_dec a a0) as [->|Qa]; rewrite ?upd_at, ?upd_off in Ea by assumption; try discriminate Ea; try (exists o'; auto; fail); try (injection Ea as <-; discriminate Eo').
      all: try (exfalso; first [apply (f_equal (@length _)) in Ko; rewrite length_app in Ko; match goal with H : context [hap_text ?k ?w ?v] |- _ => pose proof (text_some k w v); destruct (hap_text k w v); [congruence|cbn in Ko; lia] end|match goal with H : ?t0 <> [] |- _ => destruct t0; [congruence|cbn in Kp; lia] end]). }
    destruct X as (o & Eo & Q). rewrite <- (app_nil_r (l_R l)). apply (chan_same p p' _ [] z o o' _ T1 T2 Ki); [left; congruence|exact (td_ch _ _ D a o Eo)].
  - (* a final response is read *)
    assert (Lt : 0 < length t) by (destruct t; [congruence|cbn; lia]). assert (Ne : (p_pos p' =? p_pos p) = false) by (apply Nat.eqb_neq; lia).
    apply (told_more p ic l p' _ [] [] [Ev (now_up p) true (p_pos p, p_pos p')] [] T D); auto; try (cbn; rewrite ?Ne, ?Ko, ?Nat.eqb_refl; reflexivity); try (rewrite app_nil_r; assumption); [|intros ? []].
    intros b ob Eb. cbn [base_l l_R l_fin]. rewrite Eb, Ne, Ba. destruct (so_ch ob) as [(r & why)|] eqn:Eo; [|unfold ChanW; rewrite Eo; exact I]. destruct (Nat.eqb_spec a b) as [<-|Q].
    + rewrite Ho' in Eb. injection Eb as ->. unfold ChanW. rewrite Eo.
      destruct S; flat; try (exfalso; lia); try (exfalso; apply (f_equal (@length _)) in Kp; lia). injection Ba as <-. rewrite upd_at in Ho'. injection Ho' as <-. cbn [so_ch] in Eo. injection Eo as -> ->.
      destruct (why_cut _ _ _ _ _ _ _ _ [] H4 H5) as (x' & W). rewrite app_nil_r in W. eexists _, v, _, x'. split; [apply nth_new|]. rewrite <- W. f_equal. cbn [ev_at]. unfold at_place. cbn [fst snd p_pos p_in]. rewrite H2, firstn_app.
      replace (pos + length t0 - pos) with (length t0) by lia. rewrite firstn_all, Nat.sub_diag. apply app_nil_r.
    + rewrite (Oth b) in Eb by congruence. apply (chan_same p p' _ _ [] ob ob _ T1 T2); [rewrite app_nil_r; exact Ki|left; reflexivity|exact (td_ch _ _ D b ob Eb)].
  - (* a final response is written *)
    assert (Lt : 0 < length t) by (destruct t; [congruence|cbn; lia]). assert (Ne : (length (p_out p') =? length (p_out p)) = false) by (apply Nat.eqb_neq; rewrite Ko, length_app; lia).
    apply (told_more p ic l p' _ [] t [] [(Ev (now_cl p) true (length (p_out p), length (p_out p')), l_fin l a)] T D); auto; try (cbn; rewrite ?Ne, ?Kp, ?Fa, ?Nat.eqb_refl, ?app_nil_r; reflexivity); try (rewrite app_nil_r; assumption).
    + intros b ob Eb. cbn [base_l l_R l_fin]. rewrite Eb, Kp, Nat.eqb_refl. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite Ho' in Eb; injection Eb as <-; unfold ChanW; rewrite Hc; exact I|]. rewrite (Oth b Q) in Eb. destruct (so_ch ob) as [(r & why)|] eqn:Eo; [|unfold ChanW; rewrite Eo; exact I].
      apply (chan_same p p' _ _ [] ob ob _ T1 T2); [rewrite app_nil_r; exact Ki|left; reflexivity|exact (td_ch _ _ D b ob Eb)].
    + intros y [<-|[]] _ m Em. cbn [fst snd ev_at] in *. pose proof (T6 a o Ho) as Ch. pose proof (td_ch _ _ D a o Ho) as Cw. unfold Chan, ChanW in *. rewrite Em in *. destruct (so_ch o) as [(r & why)|] eqn:Eo; [|destruct Ch].
      destruct (gave_text K Sg p p' a o r why S Fa Fs Fs' Ho Eo) as (kp & Ok & Et). exists r, kp, why. cbn [base_l l_R]. rewrite Kp, Nat.eqb_refl. assert (Ki' : p_in p' = p_in p ++ []) by (rewrite app_nil_r; exact Ki).
      split; [exact (as_more p p' _ [] [] T1 T2 Ki' Lg m r Ch)|]. split; [exact Ok|]. split; [exact (reason_more p p' _ [] [] m why T1 T2 Ki' Cw)|]. rewrite Et, length_app. apply at_new.
Qed.
Theorem told s l n : Nlog s l n -> Told (p_of K s) l.
Proof.
  induction 1 as [|s l n s' l' Nl IH St]; [split; [intros a o E; discriminate E|intros y []]|]. pose proof (owned K Sg kf cap x _ _ _ Nl) as Ow.
  destruct St as [f q l v y S E|f p ic l a kp G W Fc Fe Ha Md|f p ic l v y h h' z a ch G S Eh Eh' D Nz W Fc Ha|f p ic l v y h h' z a G S Eh Eh' D Nz Bc Fc Cu|f p ic l p' S Sil|f p ic l a st t rest why Ba A Cu Pu Ve Rs Sk Rd|f p ic l a why r Fa A Fs Ic|f q l m c d e c' w' G Fc Rc Lo A1 N1 A2 Le];
    unfold p_of in *; cbn [s_f s_q q_p] in *; try exact IH; try (destruct Ow as (P & C & T); unfold p_of in *; cbn [s_f s_q q_p q_ic] in *; pose proof T as [T1 T2 T3 T4 _ T6 _ _]).
  - (* a stream is made *) subst p'.
    apply (told_more p ic l _ _ [] [] [] [] T IH); try (cbn; rewrite ?Nat.eqb_refl, ?app_nil_r; reflexivity); [apply kept_refl; reflexivity| |intros ? []].
    intros b ob Eb. cbn [base_l l_R l_fin]. rewrite Eb, Nat.eqb_refl. unfold with_stream in Eb |- *. cbn [p_heap] in Eb. destruct (so_ch ob) as [(r & why)|] eqn:Eo; [|unfold ChanW; rewrite Eo; exact I]. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in Eb; injection Eb as <-; discriminate Eo|rewrite upd_off in Eb by exact Q].
    apply (chan_same p _ _ _ [] ob ob _ T1 T2); [rewrite app_nil_r; reflexivity|left; reflexivity|exact (td_ch _ _ IH b ob Eb)].
  - (* more of the body *)
    apply (told_more p ic l _ _ [] [] [] [] T IH); try (cbn; rewrite ?app_nil_r; reflexivity); [apply kept_refl; reflexivity| |intros ? []].
    intros b ob Eb. rewrite <- (app_nil_r (l_R l)). cbn [with_heap p_heap] in Eb. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in Eb; injection Eb as <-|rewrite upd_off in Eb by exact Q].
    + eapply (chan_same p _ _ _ [] _ _ _ T1 T2); [rewrite app_nil_r; reflexivity| |exact (td_ch _ _ IH a _ Ha)]. left. reflexivity.
    + eapply (chan_same p _ _ _ [] _ _ _ T1 T2); [rewrite app_nil_r; reflexivity| |exact (td_ch _ _ IH b _ Eb)]. left. reflexivity.
  - destruct (ptr_more K f p n _ _ v y h h' z a P G Eh Eh' (ds_meth K Sg cap _ _ _ _ _ _ S Eh Eh' D Nz) Bc Fc) as (_ & Lg).
    apply (told_more p ic l _ _ [] [] [] [] T IH); try (cbn; rewrite ?app_nil_r; reflexivity); [exact Lg| |intros ? []]. intros b ob Eb. rewrite <- (app_nil_r (l_R l)). cbn [with_heap p_heap] in Eb. eapply (chan_same p _ _ _ [] _ _ _ T1 T2); [rewrite app_nil_r; reflexivity|left; reflexivity|exact (td_ch _ _ IH b _ Eb)].
  - exact (told_other f p p' ic l n (conj P (conj C T)) IH S).
  - (* a 100 is read *)
    eapply (told_more p ic l _ _ [] [] [_] [] T IH); try (cbn; rewrite ?app_nil_r; reflexivity); [apply kept_refl; reflexivity| |intros ? []]. intros b ob Eb. cbn [took p_heap] in Eb. cbn [read_l l_R l_fin]. eapply (chan_same p _ _ _ [] _ _ _ T1 T2); [rewrite app_nil_r; reflexivity|left; reflexivity|exact (td_ch _ _ IH b _ Eb)].
  - (* a 100 is written *)
    eapply (told_more p ic l _ _ [] (text100 why) [] [_] T IH); try (cbn; rewrite ?app_nil_r; reflexivity); [apply kept_refl; reflexivity| |intros y0 [<-|[]] Fy; discriminate Fy]. intros b ob Eb. cbn [gave p_heap] in Eb. rewrite <- (app_nil_r (l_R (write_l _ _ _ _))). cbn [write_l l_R l_fin]. eapply (chan_same p _ _ _ [] _ _ _ T1 T2); [rewrite app_nil_r; reflexivity|left; reflexivity|exact (td_ch _ _ IH b _ Eb)].
Qed.
(** For each relayed final response: from which event, as what, with which
    reason text, and what was written. *)
Theorem written_as s l n y m : Nlog s l n -> In (y, Some m) (l_W l) -> ev_fin y = true ->
  exists r kp why, Read_as (p_of K s) (l_R l) m r /\ Out_ok r /\ Reason_is (p_of K s) (l_R l) m why /\ at_place (p_out (p_of K s)) (ev_at y) = hap_text kp why r.
Proof. intros Nl I Fy. exact (td_put _ _ (told _ _ _ Nl) _ I Fy m eq_refl). Qed.
End RUN.
