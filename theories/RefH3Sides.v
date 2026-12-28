(** The two controllers of [RefH3Wide], each by its side.

    What [RefH3Twin] uses of a run of the two, in one form for the client
    and the server: the shape of what each has written ([spoken_so]), the
    streams that it has opened ([lanes_right]) and how it stands after an
    end or a reset. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide RefH3Life RefH3Dynamic RefH3Link RefH3Whole RefH3Inlet.
Import ListNotations.

Lemma offered_no_end server ins es : offered server ins es -> ~ In H3Ends es.
Proof.
  induction 1; intros I; [exact I|apply in_app_or in I as [I|[I|[]]]; [auto|]..]; try discriminate. destruct H0 as [H0|(j & H0)]; congruence.
Qed.
Lemma sendless_apart a : Forall (fun a => ~ stream_act a) a -> Forall sendless a.
Proof. apply Forall_impl. intros [| | | |] N; try exact I. destruct (N I). Qed.
Lemma lane_once ls l : NoDup (map l_id ls) -> In l ls -> lane_of ls (l_id l) = Some l.
Proof. intros N I. apply in_split in I as (a & b & ->). rewrite map_app in N. cbn [map] in N. apply NoDup_remove_2 in N. apply lane_here. intros X. apply N. apply in_or_app. now left. Qed.
Section Sides.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3) (cuts : bool).
Hypothesis Oc : conn3_client there jobs = Some c0.
Let s0 := conn3_server here.
Let J := jobs_good _ _ _ Oc.
Definition base0 (w : bool) := if w then conn3_server here else c0.
(** What [w] is to read. *)
Definition parts (w : bool) := if w then up there jobs else down here there jobs.
Lemma side_player w : player (base0 w) (parts w) (parts (negb w)).
Proof. destruct w; [exact (server_player here there jobs J)|exact (client_player here there jobs J c0 Oc)]. Qed.
Lemma side_is w : c_server (base0 w) = w. Proof. destruct w; [reflexivity|exact (client_side _ _ _ Oc)]. Qed.
Lemma parts_messages w id ps : script (parts w) id = Some ps -> exists fs b, ps = message_parts fs b /\ fits fs = true.
Proof.
  destruct w; intros P; apply script_map in P as (k & j & _ & _ & N & ->); (assert (Jo : job3_ok there j = true) by (rewrite forallb_forall in J; exact (J _ (nth_error_In _ _ N)))); do 2 eexists; (split; [reflexivity|]).
  - exact (proj1 (job_sent _ _ Jo)).
  - exact (answer_fits _ _ _ _ (proj1 (ask_method there j))).
Qed.
Variables (t : history) (st : bool -> conn3).
Hypothesis W : wide_at cuts c0 s0 t st.
Lemma side_joined : wjoined here there jobs c0 t (st false) (st true). Proof. exact (wide3_joined here there jobs c0 Oc _ _ _ _ W). Qed.
Lemma side_stays w : stays (base0 w) (parts w) (of3 w t) (st w).
Proof. destruct side_joined. destruct w; assumption. Qed.
Lemma side_runs w : runs3 (base0 w) (of3 w t) (st w).
Proof. destruct (wj_runs _ _ _ _ _ _ _ side_joined). destruct w; assumption. Qed.
Lemma side_utters w : utters w (parts (negb w)) (acts3 (of3 w t)).
Proof. pose proof (stays_utters _ _ _ _ _ (side_player w) (side_stays w)) as U. now rewrite side_is in U. Qed.
Lemma side_orderly w : orderly (acts3 (of3 w t)). Proof. exact (stays_orderly _ _ _ _ (side_stays w)). Qed.
Lemma side_server w : c_server (st w) = w.
Proof.
  pose proof (stays_went _ _ _ _ (side_stays w)) as [[E _]|(t1 & t2 & x1 & [_ U E _])]; rewrite E; cbn [with_life c_server]; [apply side_is|]. rewrite (proj1 (wi_forth _ _ _ _ U)). apply side_is.
Qed.
(** Before it begins a side has opened nothing. *)
Lemma side_waits w : c_life (st w) = Waiting3 -> st w = base0 w /\ m_lanes (c_in (st w)) = [] /\ acts3 (of3 w t) = [] /\ Forall idle3 (events3 (of3 w t)).
Proof.
  intros L. pose proof (side_stays w) as S. destruct (opened_fresh _ (pl_opened _ _ _ (side_player w))) as (_ & M & _). inversion S as [t' Id E E1 E2|t' x' V Rn Fs E1 E2|t1 t2 x' V Sv D Q E1 E2|t1 t2 x' St1 Lx Q E1 E2]; subst.
  - auto.
  - congruence.
  - destruct D as [D _]. congruence.
  - rewrite <- E2 in L. discriminate.
Qed.
Lemma side_runs_on w : c_life (st w) = Running3 -> within (base0 w) (parts w) (of3 w t) (st w).
Proof.
  intros L. pose proof (side_stays w) as S. inversion S as [t' Id E E1 E2|t' x' V Rn Fs E1 E2|t1 t2 x' V Sv D Q E1 E2|t1 t2 x' St1 Lx Q E1 E2]; subst.
  - destruct (opened_fresh _ (pl_opened _ _ _ (side_player w))) as (W0 & _). congruence.
  - exact V.
  - destruct D as [D _]. congruence.
  - rewrite <- E2 in L. discriminate.
Qed.
Lemma side_life w : c_life (st w) = Waiting3 \/ c_life (st w) = Running3 \/ c_life (st w) = Finished3.
Proof. pose proof (stays_never _ _ _ _ (pl_opened _ _ _ (side_player w)) (side_stays w)) as N. destruct (c_life (st w)); auto. destruct (N _ eq_refl). Qed.
Lemma side_open w : c_life (st w) = Running3 -> open_for (of3 w t).
Proof. intros L. pose proof (side_runs_on w L) as V. split; [exact (wi_begun _ _ _ _ V)|exact (offered_no_end _ _ _ (wi_family _ _ _ _ V))]. Qed.
(** The streams that it has opened. *)
Theorem lanes_right w l : In l (m_lanes (c_in (st w))) -> req (l_id l) /\ lane_of (m_lanes (c_in (st w))) (l_id l) = Some l /\ forall ps, script (parts w) (l_id l) = Some ps -> exists s, scan (l_dir l) (meant ps) = Some s.
Proof.
  intros I. pose proof (stays_went _ _ _ _ (side_stays w)) as [[E _]|(t1 & t2 & x1 & [_ U E _])]; rewrite E in *; cbn [with_life c_in] in *.
  { destruct (opened_fresh _ (pl_opened _ _ _ (side_player w))) as (_ & M & _). rewrite M in I. destruct I. }
  pose proof (wi_sound _ _ _ _ U) as So. pose proof (proj1 (so_core _ _ _ So)) as K. assert (L : lane_of (m_lanes (c_in x1)) (l_id l) = Some l) by (apply lane_once; [exact (he_apart _ _ _ _ _ _ (co_in _ _ _ K))|exact I]).
  destruct (in_lane _ _ _ _ _ K L) as (Nu & _). split; [exact Nu|]. split; [exact L|]. intros ps P. destruct (wi_forth _ _ _ _ U) as (Sv & Nm & Jb & _). rewrite side_is in Sv.
  pose proof (proj2 (so_core _ _ _ So)) as Sd. unfold side in Sd. rewrite Sv in Sd. destruct w; cbn [parts base0] in *; apply script_map in P as (k & j & Ei & _ & N & ->);
    (assert (Jo : job3_ok there j = true) by (rewrite forallb_forall in J; exact (J _ (nth_error_In _ _ N)))).
  - destruct (se_lanes _ Sd _ _ L) as [-> _]. eexists. exact (sk_scan _ _ (asked_so _ _ Jo)).
  - destruct (client_way _ _ _ Oc _ (wi_forth _ _ _ _ U)) as (_ & _ & Jb'). assert (Lk : k < count x1) by (unfold count; rewrite Jb'; apply nth_error_Some; congruence). rewrite <- Jb' in N. destruct (as_jobs _ _ _ Sd _ _ Lk N) as (l' & _ & L' & D & _). rewrite <- Ei, L in L'. injection L' as <-. rewrite D. eexists. exact (sn_scan _ _ _ (answered_so here _ _ Jo)).
Qed.
Lemma client_opened id ps : c_life (st false) = Running3 -> script (parts true) id = Some ps -> exists l, lane_of (m_lanes (c_in (st false))) id = Some l.
Proof.
  intros L P. pose proof (side_runs_on false L) as V. apply script_map in P as (k & j & -> & _ & N & _). destruct (client_way _ _ _ Oc _ (wi_forth _ _ _ _ V)) as (A & B & C). destruct (c_lanes there jobs _ _ _ (wi_sound _ _ _ _ V) A B C _ _ N) as (l & _ & X & _). eauto.
Qed.
(** The end has been heard where a lane says so. *)
Lemma side_finned w id l : c_life (st w) = Running3 -> lane_of (m_lanes (c_in (st w))) id = Some l -> l_fin l = true -> finned (events3 (of3 w t)) id.
Proof. intros L X F. destruct (proj1 (wi_tidy _ _ _ _ (side_runs_on w L)) _ _ X F) as (e1 & d & e2 & E & A & B & _). exists d. split; [rewrite E; apply in_or_app; right; now left|auto]. Qed.
End Sides.

(** ** What a side has written *)
(** Its opening on the control stream, and after it whole messages. *)
Definition spoken_so w (es : list event3) (acts : list action3) := (~ begun es /\ Forall sendless acts) \/ (begun es /\ greets w acts).
Lemma plainly_right here there jobs c0 (Oc : conn3_client there jobs = Some c0) w : plainly_asked (base0 here c0 w) (parts here there jobs w).
Proof.
  intros Sv t x V. rewrite (side_is here _ _ _ Oc) in Sv. subst w. cbn [base0 parts] in V. destruct (wi_forth _ _ _ _ V) as (A & B & _). intros id l h L H.
  destruct (t_head there jobs (jobs_good _ _ _ Oc) _ _ _ (wi_sound _ _ _ _ V) A (wi_family _ _ _ _ V) _ _ _ L H) as (k & j & _ & _ & ->). apply ask_waits.
Qed.
Theorem side_spoken here there jobs c0 cuts t st (Oc : conn3_client there jobs = Some c0) : wide_at cuts c0 (conn3_server here) t st -> forall w, spoken_so w (events3 (of3 w t)) (acts3 (of3 w t)).
Proof.
  assert (Step : forall t c s who e (y := fun w : bool => if w then s else c), wide3 cuts c0 (conn3_server here) t c s -> idle3 e \/ carries cuts (of3 (negb who) t) (of3 who t) e ->
    spoken_so who (events3 (of3 who t)) (acts3 (of3 who t)) -> spoken_so who (events3 (of3 who t ++ [(e,snd (conn3_did (y who) e))])) (acts3 (of3 who t ++ [(e,snd (conn3_did (y who) e))]))).
  { intros t0 c s who e y V B S. assert (V' : wide_at cuts c0 (conn3_server here) t0 y) by exact V. pose proof (side_stays here there jobs c0 cuts Oc _ _ V' who) as St. pose proof (side_utters here there jobs c0 cuts Oc _ _ V' (negb who)) as Up. rewrite negb_involutive in Up.
    pose proof (stays_shaped cuts _ _ _ (of3 (negb who) t0) _ _ e (side_player here _ _ _ Oc who) (plainly_right here _ _ _ Oc who) (side_runs here there jobs c0 cuts Oc _ _ V' who) St) as Sh. rewrite (side_is here _ _ _ Oc) in Sh. specialize (Sh Up B). cbv zeta in Sh.
    rewrite events3_snoc, acts3_snoc. set (a := snd (conn3_did (y who) e)) in *. destruct Sh as [(L & -> & G)|(Wt & F)].
    - destruct (side_waits here there jobs c0 cuts Oc _ _ V' who L) as (_ & _ & E & _). rewrite E. right. split; [apply in_or_app; right; now left|exact G].
    - destruct S as [[Nb N]|[Bg (r & E & R)]]; [left|right; split; [apply in_or_app; now left|exists (r ++ a); split; [now rewrite E|now apply Forall_app]]].
      assert (Ne : ~ begun (events3 (of3 who t0) ++ [e])).
      { intros I. apply in_app_or in I as [I|[I|[]]]; [exact (Nb I)|]. subst e. destruct (side_life here there jobs c0 cuts Oc _ _ V' who) as [L|[L|L]].
        - destruct (side_waits here there jobs c0 cuts Oc _ _ V' who L) as (_ & M & _). unfold a in *. clear a. destruct (Wt L) as [X|X]; [|discriminate]. revert X. unfold conn3_did. rewrite L. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl).
          pose proof (side_waits here there jobs c0 cuts Oc _ _ V' who L) as (Eb & _ & Ea & Id). destruct (begin_right (events3 (of3 who t0)) (y who) alpn_h3) as (c' & b & Bn & _); [rewrite Eb; exact (pl_opened _ _ _ (side_player here _ _ _ Oc who))|intros id; exact (waiting_quiet _ id (conj Ea Id))|].
          rewrite Bn. destruct (begin_shaped _ _ _ _ eq_refl Bn) as (r & -> & _). discriminate.
        - destruct (side_open here there jobs c0 cuts Oc _ _ V' who L) as [Bg _]. exact (Nb Bg).
        - destruct B as [[I|(j & I)]|B]; try discriminate. inversion B as [Id| | | |]; subst. inversion St as [t' _ E E1 E2|t' x' V0 Rn Fs E1 E2|t1 t2 x' V0 Sv D Q E1 E2|t1 t2 x' St1 Lx Q E1 E2]; subst.
          + destruct (opened_fresh _ (pl_opened _ _ _ (side_player here _ _ _ Oc who))) as (W0 & _). congruence.
          + congruence.
          + apply Nb. rewrite <- E1, events3_app. apply in_or_app. left. exact (wi_begun _ _ _ _ V0).
          + rewrite <- E1, events3_app, Forall_app in Id. destruct Id as [_ Id]. inversion Id as [|? ? [X|(j & X)] _]; discriminate. }
      split; [exact Ne|]. apply Forall_app. split; [exact N|]. destruct (side_life here there jobs c0 cuts Oc _ _ V' who) as [L|[L|L]].
      + destruct (Wt L) as [->| ->]; [constructor|]. unfold a, conn3_did. rewrite L. apply sendless_apart, lost_apart.
      + destruct (side_open here there jobs c0 cuts Oc _ _ V' who L) as [Bg _]. destruct (Nb Bg).
      + unfold a. rewrite (dead_step _ _ L). constructor. }
  unfold wide_at. intros V. induction V as [|t c s e V IH B|t c s e V IH B]; intros w.
  - left. split; [intros []|constructor].
  - rewrite of3_snoc. destruct w; cbn [Bool.eqb]; [rewrite app_nil_r; apply (IH true)|]. exact (Step _ _ _ false e V B (IH false)).
  - rewrite of3_snoc. destruct w; cbn [Bool.eqb]; [|rewrite app_nil_r; apply (IH false)]. exact (Step _ _ _ true e V B (IH true)).
Qed.
Lemma spoken_whole w es acts id b fin : spoken_so w es acts -> In (H3Send id b fin) acts -> req id -> fin = true.
Proof.
  intros [[_ N]|[_ (r & -> & F)]] I Nu; [rewrite Forall_forall in N; destruct (N _ I)|]. destruct (apart w _ Nu) as (N1 & N2 & _). destruct I as [[= X _ _]|I]; [congruence|]. rewrite Forall_forall in F. destruct (F _ I) as [X|[(_ & X)|(_ & X & _)]]; [exact X|congruence..].
Qed.
