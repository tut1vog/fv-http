(** * IV211-IV219: the entry of a later request, from where nginx's buffer stands

    [IVNgxCaller.start w1] begins a request with [w1] at the start of the
    buffer.  That is the first request of a connection.  A later one
    begins inside a buffer: before [b->pos] there are octets [K] of the
    requests before it (or of whatever filled the buffer), and the octets
    not used start at [b->pos].  [start_in K r] is that state; its line
    phase is the configuration that the VST invariant of
    [ngx_http_process_request_line] gives for [p0 > 0]
    (Verif_process_line_hand.line_inv_init, run_headers_stream).

    The result is that the two starts cannot be told apart:

    - [sim_step], [entry_refines] (IV216, IV217): every run from
      [start_in K r] is, step for step, a run from [start r]: the same
      reads, parser calls, buffer changes and callees with the same
      answers; and the two states are related by [srel];
    - [srel]: the stream has [K] in front (IV215); every position in the
      buffer is moved by one offset, that of [K] as long as the first
      buffer is used and 0 once it was emptied or moved (IV214); the
      fields of the request are the same, and the pointers point at the
      same octets;

    [entry_line] (IV213): the runs of the line loop that the C contract
    gives are runs from [start_in].

    None of this says that nginx leaves [start_in K r] after a request:
    see [NgxReuse].  No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require SpecRequestLine SpecProcessLine SpecProcessLineMove SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller SpecLineCaller SpecHostCheck.
From FvNgxBridge Require CallerHeader CallerBody CallerHandoff.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse.
Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation blen := PL.blen.

(** ** Positions moved by an offset *)

Lemma pshift_inv a p : MV.pshift (- a) (MV.pshift a p) = p.
Proof. destruct p; cbn; try reflexivity. f_equal. lia. Qed.
Lemma pshift_comp a b p : MV.pshift a (MV.pshift b p) = MV.pshift (a + b) p.
Proof. destruct p; cbn; try reflexivity. f_equal. lia. Qed.
Lemma pshift_0 p : MV.pshift 0 p = p.
Proof. destruct p; cbn; try reflexivity. f_equal. lia. Qed.
Lemma shift_inv a m : MV.shift (- a) (MV.shift a m) = m.
Proof. destruct m. unfold MV.shift. cbn. rewrite !pshift_inv. reflexivity. Qed.
Lemma shift_comp a b m : MV.shift a (MV.shift b m) = MV.shift (a + b) m.
Proof. destruct m. unfold MV.shift. cbn. rewrite !pshift_comp. reflexivity. Qed.
Lemma shift_0 m : MV.shift 0 m = m.
Proof. destruct m. unfold MV.shift. cbn. rewrite !pshift_0. reflexivity. Qed.
Lemma oshift_comp a b o : HSC.oshift a (HSC.oshift b o) = HSC.oshift (a + b) o.
Proof. destruct o; cbn; try reflexivity. f_equal. lia. Qed.
Lemma shiftm_comp a b m : HSC.shiftm a (HSC.shiftm b m) = HSC.shiftm (a + b) m.
Proof. destruct m. unfold HSC.shiftm. cbn. rewrite !oshift_comp. reflexivity. Qed.

Lemma run_J a bs l : forall k s k' s', a <= k -> MV.J a s -> RL.run bs k l s = RL.OAgain k' s' -> MV.J a s'.
Proof.
  induction l as [|c l IH]; intros k s k' s' L J E; cbn [RL.run] in E; [injection E as _ <-; exact J|].
  destruct (RL.step bs k s c) as [s1|s1|rc s1] eqn:S; try discriminate E.
  exact (IH (k + 1) s1 k' s' ltac:(lia) (MV.step_J _ _ _ _ _ _ L J S) E).
Qed.

(** ** The two starts *)
Definition start_in (K r : list Z) (q0 : Q.req) : cst := St (PLine (CL.Cfg (K ++ r) 0 (blen K) RL.PNull (blen K) RL.fresh)) q0 [] [].

Lemma start_in_nil r q0 : start_in [] r q0 = start r q0.
Proof. reflexivity. Qed.

Section Entry.
  Variable K : list Z.

  (** Two buffers on the two streams: [w] is [w'] with [K] in front, and
      the first buffer has [j] octets more at its start. *)
  Definition al (w : list Z) (d : Z) (w' : list Z) (d' j : Z) : Prop :=
    w = K ++ w' /\ 0 <= d /\ 0 <= d' <= blen w' /\ 0 <= j /\ d + j = d' + blen K.

  Lemma al_buf w d w' d' j : al w d w' d' j -> skipn (Z.to_nat j) (skipn (Z.to_nat d) w) = skipn (Z.to_nat d') w'.
  Proof.
    intros (-> & D & D' & J & E). rewrite skipn_plus by lia. rewrite E, skipn_app. unfold PL.blen in *.
    rewrite skipn_all2 by lia. cbn [app]. f_equal. lia.
  Qed.
  Lemma al_len w d w' d' j : al w d w' d' j -> blen (skipn (Z.to_nat d) w) = blen (skipn (Z.to_nat d') w') + j.
  Proof. intros (-> & D & D' & J & E). pose proof (blen_pos K). rewrite (blen_skip d' w') by lia. rewrite blen_skip by (rewrite blen_app; lia). rewrite blen_app. lia. Qed.
  Lemma al_read w d w' d' j x : al w d w' d' j -> al (w ++ x) d (w' ++ x) d' j.
  Proof. intros (-> & D & D' & J & E). pose proof (blen_pos x). split; [symmetry; apply app_assoc|]. rewrite blen_app. repeat split; lia. Qed.
  Lemma al_move w d w' d' j a : al w d w' d' j -> 0 <= a -> a <= blen (skipn (Z.to_nat d') w') -> al w (d + (a + j)) w' (d' + a) 0.
  Proof. intros (-> & D & D' & J & E) A B. rewrite blen_skip in B by exact D'. repeat split; lia. Qed.
  Lemma al_rest w d w' d' j p : al w d w' d' j -> 0 <= p -> skipn (Z.to_nat (p + j)) (skipn (Z.to_nat d) w) = skipn (Z.to_nat p) (skipn (Z.to_nat d') w').
  Proof. intros A P. rewrite <- (al_buf _ _ _ _ _ A). destruct A as (_ & _ & _ & J & _). rewrite (skipn_plus j p) by lia. do 2 f_equal. lia. Qed.

  (** ** The line *)
  Definition mrel (j : Z) (m m' : RL.st) : Prop :=
    (m' = MV.shift j m /\ MV.J j m) \/ exists y y', m = PL.fresh_rs y /\ m' = PL.fresh_rs y'.
  Definition Lrel (j : Z) (c c' : CL.cfg) : Prop :=
    al (CL.c_w c) (CL.c_d c) (CL.c_w c') (CL.c_d c') j /\ CL.c_pos c = CL.c_pos c' + j /\ 0 <= CL.c_pos c' /\ mrel j (CL.c_m c) (CL.c_m c').

  Lemma J_fresh j y : MV.J j (PL.fresh_rs y).
  Proof. intros X. discriminate X. Qed.

  Lemma line_call_same j c c' : Lrel j c c' ->
    RL.r_rc (line_call c') = RL.r_rc (line_call c) /\ RL.r_version (line_call c') = RL.r_version (line_call c) /\
    RL.r_pos (line_call c) = option_map (fun k => k + j) (RL.r_pos (line_call c')) /\
    (RL.r_rc (line_call c) = RL.NGX_AGAIN -> mrel j (RL.r_st (line_call c)) (RL.r_st (line_call c'))) /\
    (RL.r_rc (line_call c) <> RL.NGX_AGAIN -> RL.r_st (line_call c') = MV.shift j (RL.r_st (line_call c))).
  Proof.
    intros (A & P & P0 & M). unfold line_call, RL.parse. rewrite P. unfold CL.cbuf. rewrite (al_rest _ _ _ _ _ _ A P0).
    assert (J0 : 0 <= j) by apply A. rewrite <- (al_buf _ _ _ _ _ A). set (B := skipn (Z.to_nat (CL.c_d c)) (CL.c_w c)). set (l := skipn _ (skipn _ B)).
    assert (G : forall m m', m' = MV.shift j m -> MV.J j m -> let o := RL.run B (CL.c_pos c' + j) l m in
      RL.run (skipn (Z.to_nat j) B) (CL.c_pos c') l m' = MV.shift_out j o /\ (forall k s, o = RL.OAgain k s -> MV.J j s)).
    { intros m m' -> Jm o. split; [|intros k s E; refine (run_J j B l (CL.c_pos c' + j) m k s _ Jm E); lia].
      replace (CL.c_pos c') with (CL.c_pos c' + j - j) at 1 by lia. apply MV.run_shift; [lia|exact Jm]. }
    assert (F : forall m m', m' = MV.shift j m -> MV.J j m -> let R := RL.finish (RL.run B (CL.c_pos c' + j) l m) in let R' := RL.finish (RL.run (skipn (Z.to_nat j) B) (CL.c_pos c') l m') in
      RL.r_rc R' = RL.r_rc R /\ RL.r_version R' = RL.r_version R /\ RL.r_pos R = option_map (fun k => k + j) (RL.r_pos R') /\
      (RL.r_rc R = RL.NGX_AGAIN -> mrel j (RL.r_st R) (RL.r_st R')) /\ (RL.r_rc R <> RL.NGX_AGAIN -> RL.r_st R' = MV.shift j (RL.r_st R))).
    { intros m m' Em Jm R R'. destruct (G m m' Em Jm) as [E Jo]. unfold R'. rewrite E. unfold R.
      split; [apply CL.finish_shift_rc|]. split; [apply CL.finish_shift_ver|]. split.
      { rewrite CL.finish_shift_pos. destruct (RL.r_pos _); cbn; [f_equal; lia|reflexivity]. }
      split; [|intros _; apply CL.finish_shift_st]. intros Ag. rewrite CL.finish_shift_st. left. split; [reflexivity|].
      destruct (RL.run B (CL.c_pos c' + j) l m) as [k s|k s|rc s] eqn:Er; cbn [RL.finish RL.r_st RL.r_rc] in *; [exact (Jo k s eq_refl)|destruct (_ && _); discriminate Ag|].
      apply RL.run_err_rc in Er. unfold RL.NGX_AGAIN in Ag. lia. }
    destruct M as [[Em Jm]|(y & y' & Ey & Ey')]; [exact (F _ _ Em Jm)|]. rewrite Ey, Ey'. destruct l as [|b l'] eqn:El.
    - cbn [RL.run RL.finish RL.r_rc RL.r_version RL.r_pos RL.r_st option_map]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [intros _; right; exists y, y'; auto|intros N; contradiction N; reflexivity].
    - rewrite (MV.run_start_any _ _ _ y' (MV.pshift j y)) by discriminate. exact (F (PL.fresh_rs y) (PL.fresh_rs (MV.pshift j y)) eq_refl (J_fresh j y)).
  Qed.

  Lemma sim_line j c c' c1 : CL.Inv 0 c' -> Lrel j c c' -> CL.LStep c c1 -> exists c1' j1, CL.LStep c' c1' /\ Lrel j1 c1 c1'.
  Proof.
    intros I R X. pose proof (line_call_same j c c' R) as (Rc & _ & _ & Ms & _). pose proof R as (A & P & P0 & M).
    pose proof (al_len _ _ _ _ _ A) as Ln. change (blen (CL.cbuf c) = blen (CL.cbuf c') + j) in Ln. assert (J0 : 0 <= j) by apply A.
    assert (St : RL.s_q (CL.c_m c') = RL.s_q (CL.c_m c)) by (destruct M as [[-> _]|(y & y' & -> & ->)]; reflexivity).
    destruct X as [c more|c Ag|c Pf Q0|c a Pf Q0 Ha].
    - eexists _, j. split; [exact (CL.LRead c' more)|]. split; [exact (al_read _ _ _ _ _ more A)|]. auto.
    - eexists _, j. split; [apply (CL.LAgain c'); unfold line_call in Rc; rewrite Rc; exact Ag|]. split; [exact A|]. cbn [CL.c_pos CL.c_m]. split; [exact Ln|]. split; [apply blen_pos|exact (Ms Ag)].
    - change (CL.c_pos c = blen (CL.cbuf c)) in Pf. eexists _, 0. split; [apply (CL.LClear c'); [change (CL.c_pos c' = blen (CL.cbuf c')); lia|rewrite St; exact Q0]|].
      split; [cbn [CL.c_w CL.c_d]; rewrite P; apply (al_move _ _ _ _ _ _ A P0); change (CL.c_pos c' <= blen (CL.cbuf c')); lia|]. cbn [CL.c_pos CL.c_m]. split; [reflexivity|]. split; [lia|]. right.
      destruct M as [[Em _]|M]; [|exact M]. destruct I as (_ & (_ & _ & _ & Er) & _). destruct (PL.run_start_stays _ _ _ _ _ _ Er ltac:(rewrite St; exact Q0)) as (y' & Ey' & _).
      change NginxFV.SpecProcessLine.fresh_rs with PL.fresh_rs in Ey'. exists (MV.pshift (- j) y'), y'. split; [|exact Ey']. rewrite <- (shift_inv j (CL.c_m c)), <- Em, Ey'. reflexivity.
    - change (CL.c_pos c = blen (CL.cbuf c)) in Pf. destruct M as [[Em Jm]|(y & y' & Ey & _)]; [|rewrite Ey in Q0; contradiction Q0; reflexivity].
      assert (Ha' : RL.s_rs (CL.c_m c') = RL.PAt (a - j)) by (rewrite Em; cbn; rewrite Ha; reflexivity).
      assert (Q0' : RL.s_q (CL.c_m c') <> RL.QStart) by (rewrite St; exact Q0).
      pose proof I as (_ & Re & _). destruct (MV.reach_move _ _ _ _ _ _ Re Q0' Ha') as (Ra & _). pose proof (CL.reach_bound _ _ _ _ _ Re) as (Rb & Rb2).
      eexists _, 0. split; [apply (CL.LMove c' (a - j)); [change (CL.c_pos c' = blen (CL.cbuf c')); lia|exact Q0'|exact Ha']|].
      split; [cbn [CL.c_w CL.c_d]; replace a with ((a - j) + j) at 1 by lia; apply (al_move _ _ _ _ _ _ A); [lia|change (a - j <= blen (CL.cbuf c')); lia]|].
      cbn [CL.c_pos CL.c_m]. split; [lia|]. split; [lia|]. left. rewrite Em, !shift_comp. split; [f_equal; lia|]. intros _. exists 0. cbn. rewrite Ha. cbn. split; [f_equal; lia|lia].
  Qed.

  (** ** The header lines *)
  Definition Hrel (j : Z) (h h' : HSC.hcfg) : Prop :=
    al (HSC.h_w h) (HSC.h_d h) (HSC.h_w h') (HSC.h_d h') j /\ HSC.h_pos h = HSC.h_pos h' + j /\ 0 <= HSC.h_pos h' /\
    HSC.obs (HSC.h_m h') = HSC.obs (HSC.shiftm j (HSC.h_m h)) /\ HSC.h_n h' = HSC.h_n h /\ HSC.h_fs h' = HSC.h_fs h.

  Lemma head_call_same j h h' : Hrel j h h' -> HSC.oobs (head_call h') = HSC.oobs (CallerHeader.shifto j (head_call h)).
  Proof.
    intros (A & P & P0 & M & _). unfold head_call. rewrite P. assert (J0 : 0 <= j) by apply A.
    assert (E : HD.parse false false (skipn (Z.to_nat j) (HSC.hbuf h)) (HSC.h_pos h') (HSC.shiftm j (HSC.h_m h)) =
      CallerHeader.shifto j (HD.parse false false (HSC.hbuf h) (HSC.h_pos h' + j) (HSC.h_m h))).
    { rewrite <- (CallerHandoff.parse_skipn _ j (HSC.h_pos h' + j) _ ltac:(lia)). f_equal. lia. }
    rewrite <- E. unfold HSC.hbuf in *. rewrite (al_buf _ _ _ _ _ A). exact (HSC.parse_obs _ _ _ _ _ eq_refl M).
  Qed.

  Lemma field_same j h h' k m m' : HI h' -> Hrel j h h' -> head_call h' = HD.ODone (k - j) m' -> HSC.obsD m' = HSC.obsD (HSC.shiftm j m) ->
    HSC.Fields m' /\ HSC.field (HSC.hbuf h') m' = HSC.field (HSC.hbuf h) m.
  Proof.
    intros I R Dn Eo. pose proof (head_call_run h' I) as T. rewrite Dn in T. destruct T as [_ F]. split; [exact (HSC.FieldsIn_Fields _ _ _ F)|].
    assert (F2 : HSC.FieldsIn (HSC.h_p0 h') (k - j) (HSC.shiftm j m)) by (apply (proj1 (HSC.FieldsIn_obsD _ _ _)); rewrite <- Eo; apply (proj2 (HSC.FieldsIn_obsD _ _ _)); exact F).
    rewrite (HSC.field_obsD _ _ _ Eo). destruct R as (A & _). assert (J0 : 0 <= j) by apply A. unfold HSC.hbuf. rewrite <- (al_buf _ _ _ _ _ A).
    destruct I as (_ & P0 & _). destruct F2 as (a & e & v & t & z & Ha & He & Hv & Ht & Hz & Ra & Re & Rv & Rt).
    destruct m as [q h0 i l iv x1 x2 x3 x4]. unfold HSC.field, HSC.shiftm, HSC.oshift in *. cbn [HD.hns HD.hne HD.hvs HD.hve HD.inv option_map] in *.
    destruct x1 as [x1|]; [|discriminate Ha]. destruct x2 as [x2|]; [|discriminate He]. destruct x3 as [x3|]; [|discriminate Hv]. destruct x4 as [x4|]; [|discriminate Ht].
    destruct iv as [iv|]; [|discriminate Hz]. cbn [option_map] in *. injection Ha as Ha. injection He as He. injection Hv as Hv. injection Ht as Ht.
    destruct (iv =? 0); [|reflexivity]. rewrite !CallerHeader.slice_skipn by lia. replace (x2 - j - (x1 - j)) with (x2 - x1) by lia. replace (x4 - j - (x3 - j)) with (x4 - x3) by lia. reflexivity.
  Qed.

  Lemma sim_head j h h' h1 : HI h' -> Hrel j h h' -> HSC.HStep h h1 -> HSC.h_n h1 = HSC.h_n h ->
    exists h1' j1, HSC.HStep h' h1' /\ HSC.h_n h1' = HSC.h_n h' /\ Hrel j1 h1 h1'.
  Proof.
    intros I R X N. pose proof (head_call_same j h h' R) as Hc. pose proof R as (A & P & P0 & M & N1 & F1).
    pose proof (al_len _ _ _ _ _ A) as Ln. change (blen (HSC.hbuf h) = blen (HSC.hbuf h') + j) in Ln. assert (J0 : 0 <= j) by apply A.
    assert (St : HD.st (HSC.h_m h') = HD.st (HSC.h_m h)) by (rewrite <- (HSC.obs_st (HSC.h_m h')), M, HSC.obs_st; reflexivity).
    destruct X as [h more|h m1 Ag|h Pf Q0|h a Pf Q0 Ha|h k m1 Dn F].
    - eexists _, j. split; [exact (HSC.HRead h' more)|]. split; [reflexivity|]. split; [exact (al_read _ _ _ _ _ more A)|]. auto 10.
    - unfold head_call in Hc. rewrite Ag in Hc. cbn [CallerHeader.shifto HSC.oobs] in Hc. destruct (HSC.oobs_again _ _ Hc) as (m1' & Ag' & Em).
      eexists _, j. split; [exact (HSC.HAgain h' m1' Ag')|]. split; [reflexivity|]. split; [exact A|]. cbn [HSC.h_pos HSC.h_m HSC.h_n HSC.h_fs]. split; [exact Ln|]. split; [apply blen_pos|]. auto.
    - change (HSC.h_pos h = blen (HSC.hbuf h)) in Pf. eexists _, 0. split; [apply (HSC.HClear h'); [change (HSC.h_pos h' = blen (HSC.hbuf h')); lia|rewrite St; exact Q0]|]. split; [reflexivity|].
      split; [cbn [HSC.h_w HSC.h_d]; rewrite P; apply (al_move _ _ _ _ _ _ A P0); change (HSC.h_pos h' <= blen (HSC.hbuf h')); lia|]. cbn [HSC.h_pos HSC.h_m HSC.h_n HSC.h_fs]. split; [reflexivity|]. split; [lia|].
      split; [|auto]. rewrite (HSC.obs_start (HSC.h_m h')) by (rewrite St; exact Q0). symmetry. apply (HSC.obs_start (HSC.shiftm 0 (HSC.h_m h))). exact Q0.
    - change (HSC.h_pos h = blen (HSC.hbuf h)) in Pf. destruct I as (_ & Pp & Pb & _ & [[Q1 _]|[Q1 Q2]]); [rewrite St in Q1; contradiction|].
      assert (Ns : HSC.NS (HSC.shiftm j (HSC.h_m h))) by (apply HSC.ns_shift; unfold HSC.NS in *; rewrite <- St; exact Q1).
      assert (Ea : a - j = HSC.h_p0 h').
      { pose proof (f_equal HD.hns M) as E. change NginxFV.SpecHeader.hns with HD.hns in E. rewrite !HSC.obs_hns, Q2 in E by assumption. cbn [HSC.shiftm HD.hns HSC.oshift] in E. rewrite Ha in E. cbn in E. injection E as E. lia. }
      eexists _, 0. split; [apply (HSC.HMove h' (a - j)); [change (HSC.h_pos h' = blen (HSC.hbuf h')); lia|rewrite St; exact Q0|rewrite Ea; exact Q2]|]. split; [reflexivity|].
      split; [cbn [HSC.h_w HSC.h_d]; replace a with ((a - j) + j) at 1 by lia; apply (al_move _ _ _ _ _ _ A); [lia|change (a - j <= blen (HSC.hbuf h')); lia]|].
      cbn [HSC.h_pos HSC.h_m HSC.h_n HSC.h_fs]. split; [lia|]. split; [lia|]. split; [|auto]. rewrite HSC.obs_shift, M, <- HSC.obs_shift, !shiftm_comp. do 2 f_equal. lia.
    - cbn [HSC.h_n] in N. exfalso. lia.
  Qed.

  (** ** The request *)
  Definition qrel (q q' : Q.req) : Prop :=
    (exists j, 0 <= j /\ Q.rq_line q' = skipn (Z.to_nat j) (Q.rq_line q) /\ Q.rq_p q' = MV.shift j (Q.rq_p q)) /\
    Q.rq_ver q' = Q.rq_ver q /\ Q.rq_srv q' = Q.rq_srv q /\ Q.rq_hin q' = Q.rq_hin q /\ Q.rq_cl q' = Q.rq_cl q /\ Q.rq_ch q' = Q.rq_ch q /\ Q.rq_ka q' = Q.rq_ka q /\ Q.rq_keep q' = Q.rq_keep q.

  Lemma qrel_refl q : qrel q q.
  Proof. split; [exists 0; split; [lia|]; split; [reflexivity|symmetry; apply shift_0]|]. auto 10. Qed.
  Lemma qrel_method q q' : qrel q q' -> Q.rq_method q' = Q.rq_method q.
  Proof. intros ((j & _ & _ & E) & _). unfold Q.rq_method. rewrite E. reflexivity. Qed.
  Lemma qrel_rec q q' x : qrel q q' -> Q.Rec q x -> Q.Rec q' x.
  Proof.
    intros R [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11]. pose proof (qrel_method _ _ R) as M. destruct R as (_ & R1 & R2 & R3 & R4 & R5 & R6 & R7).
    constructor; rewrite ?M, ?R1, ?R2, ?R3, ?R4, ?R5, ?R6, ?R7; assumption.
  Qed.
  Lemma qrel_ka q q' : qrel q q' -> Q.ka_of q' = Q.ka_of q.
  Proof. intros R. unfold Q.ka_of. rewrite (qrel_method _ _ R). destruct R as (_ & R1 & R2 & R3 & R4 & R5 & R6 & R7). rewrite R1, R3, R7. reflexivity. Qed.
  Local Ltac qr := intros R; destruct R as (J & R1 & R2 & R3 & R4 & R5 & R6 & R7); split; [exact J|]; cbn; auto 10.
  Lemma qrel_srv q q' n : qrel q q' -> qrel (Q.with_srv q n) (Q.with_srv q' n). Proof. qr. Qed.
  Lemma qrel_hin q q' x : qrel q q' -> qrel (Q.with_hin q x) (Q.with_hin q' x). Proof. qr. Qed.
  Lemma qrel_prh q q' o : qrel q q' -> qrel (Q.with_prh q o) (Q.with_prh q' o). Proof. qr. Qed.
  Lemma qrel_keep q q' r : qrel q q' -> qrel (with_keep q r) (with_keep q' r). Proof. qr. Qed.

  Lemma seg_skip j s a e : 0 <= j -> 0 <= a -> PL.seg (skipn (Z.to_nat j) s) a e = PL.seg s (a + j) (e + j).
  Proof. intros J A. unfold PL.seg. rewrite skipn_plus by lia. f_equal; [lia|]. do 2 f_equal. lia. Qed.

  (** The Host check reads the same octets; [host_seg] on the second side
      says that the pointers are inside its buffer. *)
  Lemma qrel_host V q q' b : qrel q q' -> (RL.s_he (Q.rq_p q') = RL.PNull \/ exists hs he, RL.s_hs (Q.rq_p q') = RL.PAt hs /\ RL.s_he (Q.rq_p q') = RL.PAt he /\ 0 <= hs <= he /\ he <= blen (Q.rq_line q')) ->
    HK.HostP V (Q.rq_line q) (Q.rq_p q) b -> HK.HostP V (Q.rq_line q') (Q.rq_p q') b.
  Proof.
    intros ((j & J0 & El & Ep) & _) G [N|hs he b' H1 H2 R1 R2 H3].
    - apply HK.HpNone. rewrite Ep. destruct N as [N|N]; [left|right]; cbn; rewrite N; reflexivity.
    - assert (E1 : RL.s_hs (Q.rq_p q') = RL.PAt (hs - j)) by (rewrite Ep; cbn; rewrite H1; reflexivity).
      assert (E2 : RL.s_he (Q.rq_p q') = RL.PAt (he - j)) by (rewrite Ep; cbn; rewrite H2; reflexivity).
      destruct G as [G|(hs' & he' & G1 & G2 & G3 & G4)]; [rewrite E2 in G; discriminate G|]. rewrite E1 in G1. rewrite E2 in G2. injection G1 as <-. injection G2 as <-.
      eapply HK.HpSome; [exact E1|exact E2|exact G3|exact G4|]. change NginxFV.SpecProcessLine.seg with PL.seg in *. rewrite El, seg_skip by lia. replace (hs - j + j) with hs by lia. replace (he - j + j) with he by lia. exact H3.
  Qed.

  (** ** The states *)
  Definition eadd (e : ending) : ending :=
    match e with
    | ELine w rc => ELine (K ++ w) rc | EHost w => EHost (K ++ w) | E09 w => E09 (K ++ w) | EHeader w => EHeader (K ++ w)
    | EHand w => EHand (K ++ w) | EPrh w o => EPrh (K ++ w) o | EBody w => EBody (K ++ w)
    | EAcc w pos out => EAcc (K ++ w) (blen K + pos) out | EEarly w y => EEarly (K ++ w) y
    end.

  Definition prel (p p' : phase) : Prop :=
    match p, p' with
    | PLine c, PLine c' => exists j, Lrel j c c'
    | PHost c k, PHost c' k' => exists j, al (CL.c_w c) (CL.c_d c) (CL.c_w c') (CL.c_d c') j /\ k = k' + j /\ 0 <= k'
    | PHead h, PHead h' => exists j, Hrel j h h'
    | PPrh h k, PPrh h' k' | PClose h k, PClose h' k' => exists j, al (HSC.h_w h) (HSC.h_d h) (HSC.h_w h') (HSC.h_d h') j /\ k = k' + j /\ 0 <= k'
    | PLen c, PLen c' => exists j, al (BSC.l_w c) (BSC.l_d c) (BSC.l_w c') (BSC.l_d c') j /\ BSC.l_p c = BSC.l_p c' + j /\ 0 <= BSC.l_p c' /\ BSC.l_rest c' = BSC.l_rest c /\ BSC.l_out c' = BSC.l_out c
    | PChunk c, PChunk c' => exists j, al (BSC.k_w c) (BSC.k_d c) (BSC.k_w c') (BSC.k_d c') j /\ BSC.k_p c = BSC.k_p c' + j /\ 0 <= BSC.k_p c' /\ BSC.k_q c' = BSC.k_q c /\ BSC.k_sz c' = BSC.k_sz c /\ BSC.k_out c' = BSC.k_out c
    | PEnd e, PEnd e' => e = eadd e'
    | _, _ => False
    end.

  Record srel (s s' : cst) : Prop := mkSrel {
    sr_ph : prel (c_ph s) (c_ph s');
    sr_rq : qrel (c_rq s) (c_rq s');
    sr_ls : c_ls s' = c_ls s;
    sr_tr : c_tr s' = c_tr s }.

  (** IV215: nothing that was read is lost or changed. *)
  Theorem srel_got s s' : srel s s' -> got (c_ph s) = K ++ got (c_ph s').
  Proof.
    intros [P _ _ _]. destruct (c_ph s) as [c|c k|h|h k|h k|c|c|e], (c_ph s') as [c'|c' k'|h'|h' k'|h' k'|c'|c'|e']; cbn [prel] in P; try contradiction; cbn [got];
      try (destruct P as (j & P); first [exact (proj1 P)|exact (proj1 (proj1 P))]). subst e. destruct e'; reflexivity.
  Qed.

  Lemma kcall_same j c c' : al (BSC.k_w c) (BSC.k_d c) (BSC.k_w c') (BSC.k_d c') j -> BSC.k_p c = BSC.k_p c' + j -> 0 <= BSC.k_p c' -> BSC.k_q c' = BSC.k_q c -> BSC.k_sz c' = BSC.k_sz c ->
    BSC.kcall c = CallerBody.kshift j (BSC.kcall c').
  Proof. intros A P P0 Eq Es. unfold BSC.kcall, BSC.kbuf. rewrite P, (al_rest _ _ _ _ _ _ A P0), Eq, Es. apply CallerBody.krun_shift. Qed.

  Section Steps.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Step := (CStep C V Call Disp PCall KR).
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).
  Local Abbreviation At := (IVNgxCallerRun.At C V Call Disp PCall KR).

  Lemma at_host c' k' q q' ls tr b : At (St (PHost c' k') q' ls tr) -> qrel q q' -> HK.HostP V (Q.rq_line q) (Q.rq_p q) b -> HK.HostP V (Q.rq_line q') (Q.rq_p q') b.
  Proof.
    intros (ver & q0 & L & _ & Eq & _) R H. refine (qrel_host V q q' _ R _ H). cbn [c_rq] in Eq. subst q'. cbn [Q.with_line Q.rq_line Q.rq_p].
    destruct (line_continuity c' k' ver [] L) as (_ & _ & _ & _ & Lb & _). destruct L as (_ & Rc & _). rewrite Lb in Rc |- *. exact (HK.host_seg _ Rc).
  Qed.

  Lemma next_same j h h' k m m' : Hrel j h h' -> 0 <= k - j -> HSC.field (HSC.hbuf h') m' = HSC.field (HSC.hbuf h) m -> Hrel j (next_line h k m) (next_line h' (k - j) m').
  Proof. intros (A & _ & _ & _ & N & F) K0 E. split; [exact A|]. cbn [next_line HSC.h_pos HSC.h_m HSC.h_n HSC.h_fs]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; congruence. Qed.

  Lemma cut_same p p' q' ls tr y : At (St p' q' ls tr) -> prel p p' -> may_cut p y -> may_cut p' y.
  Proof.
    intros I P N. destruct p as [c|c k|h|h k|h k|c|c|e], p' as [c'|c' k'|h'|h' k'|h' k'|c'|c'|e']; cbn [prel] in P; try contradiction; cbn [may_cut] in N |- *; try exact N.
    - destruct P as (j & R). destruct (line_call_same j c c' R) as (Rc & _). rewrite Rc. exact N.
    - destruct P as (j & R). destruct I as (c0 & k0 & ver0 & Hg & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as I. pose proof (head_call_same j h h' R) as Hc.
      destruct N as [[(m & Ag) Y]|[(k & m & l & Dn & Ef) Y]]; [left|right]; (split; [|exact Y]).
      + rewrite Ag in Hc. destruct (HSC.oobs_again _ _ Hc) as (m' & Ag' & _). exists m'. exact Ag'.
      + rewrite Dn in Hc. destruct (HSC.oobs_done _ _ _ Hc) as (m' & Dn' & Eo). exists (k - j), m', l. split; [exact Dn'|]. rewrite (proj2 (field_same j h h' k m m' I R Dn' Eo)). exact Ef.
  Qed.

  Local Ltac inv_rel R p' q' ls' tr' := let P := fresh "P" in let Qr := fresh "Qr" in destruct R as [P Qr El Et]; cbn [c_ph c_rq c_ls c_tr] in P, Qr, El, Et; subst ls' tr'.

  Theorem sim_step s s' t : At s' -> srel s s' -> Step s t -> exists t', Step s' t' /\ srel t t'.
  Proof.
    intros I R X. destruct s' as [p' q' ls' tr']. destruct X as
      [c c1 q ls tr X|c q ls tr N1 N2|c k ver q ls tr Rc Ps Vr|c k q ls tr H|c k q n ls tr H W|c k q n ls tr H W
      |h h1 q ls tr X N|h k m q ls tr Dn F E|h k m l x n q ls tr Dn F E Hd|h k m l q ls tr Dn F E Hd|h m q ls tr Iv|h k m q ls tr Dn
      |h k q x o ls tr Rr En Pc Rt|h k q x o ls tr Rr En Pc Rt|h k q r ls tr Kr|c c1 q ls tr X|c q ls tr Z0|c c1 q ls tr X|c kb sz q ls tr Dn|c sz q ls tr Iv|p y q ls tr N];
      inv_rel R p' q' ls' tr'.
    1-3: destruct p' as [c'| | | | | | |]; try contradiction P; destruct P as (j & R); destruct I as ([w1 St] & _);
      pose proof (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold PL.blen; lia)) St) as I; pose proof (line_call_same j c c' R) as (R1 & R2 & R3 & _ & R5).
    - destruct (sim_line j c c' c1 I R X) as (c1' & j1 & X' & R'). eexists. split; [apply SLine; exact X'|]. split; cbn; eauto.
    - eexists. split; [apply SLineErr; rewrite R1; assumption|]. split; cbn; auto. rewrite R1. f_equal. apply R.
    - rewrite Ps in R3. destruct (RL.r_pos (line_call c')) as [k'|] eqn:Ps'; [|discriminate R3]. cbn in R3. injection R3 as Ek.
      assert (L' : Line c' k' ver) by (split; [exists w1; exact St|]; rewrite R1, R2; auto).
      destruct (line_continuity c' k' ver [] L') as (_ & _ & _ & _ & _ & _ & K0).
      eexists. split; [apply (SLineOk _ _ _ _ _ _ c' k' ver); [rewrite R1; exact Rc|exact Ps'|rewrite R2; exact Vr]|]. destruct R as (A & _). split; cbn [c_ph c_rq c_ls c_tr prel]; auto; [exists j; split; [exact A|]; split; [exact Ek|lia]|].
      destruct Qr as (_ & _ & Q2 & Q3 & Q4 & Q5 & Q6 & Q7). split; [|cbn; auto 10]. exists j. split; [apply A|]. split; [symmetry; exact (al_buf _ _ _ _ _ A)|]. cbn [Q.with_line Q.rq_p]. apply R5. rewrite Rc. discriminate.
    - destruct p' as [|c' k'| | | | | |]; try contradiction P. eexists. split; [apply SHostNo; exact (at_host _ _ _ _ _ _ _ I Qr H)|]. destruct P as (j & A & _). split; cbn; auto. f_equal. apply A.
    - destruct p' as [|c' k'| | | | | |]; try contradiction P. eexists. split; [apply (SHost09 _ _ _ _ _ _ _ _ _ n); [exact (at_host _ _ _ _ _ _ _ I Qr H)|rewrite (proj1 (proj2 Qr)); exact W]|]. destruct P as (j & A & _). split; cbn; auto; [f_equal; apply A|exact (qrel_srv _ _ n Qr)].
    - destruct p' as [|c' k'| | | | | |]; try contradiction P. eexists. split; [apply (SHostOk _ _ _ _ _ _ _ _ _ n); [exact (at_host _ _ _ _ _ _ _ I Qr H)|rewrite (proj1 (proj2 Qr)); exact W]|]. destruct P as (j & A & Ek & K0).
      split; cbn [c_ph c_rq c_ls c_tr prel]; auto; [|exact (qrel_srv _ _ n Qr)]. exists j. split; [exact A|]. cbn [head_of HSC.h_pos HSC.h_m HSC.h_n HSC.h_fs]. auto.
    - destruct p' as [| |h'| | | | |]; try contradiction P; destruct P as (j & R); destruct I as (c0 & k0 & ver0 & Hg & _); pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as I;
      pose proof (head_call_same j h h' R) as Hc; pose proof (head_call_run h' I) as Rn; pose proof I as (_ & Pp & _).
      destruct (sim_head j h h' h1 I R X N) as (h1' & j1 & X' & N' & R'). eexists. split; [apply SHead; eassumption|]. split; cbn; eauto.
    - destruct p' as [| |h'| | | | |]; try contradiction P; destruct P as (j & R); destruct I as (c0 & k0 & ver0 & Hg & _); pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as I;
      pose proof (head_call_same j h h' R) as Hc; pose proof (head_call_run h' I) as Rn; pose proof I as (_ & Pp & _).
      rewrite Dn in Hc. cbn [CallerHeader.shifto HSC.oobs] in Hc. destruct (HSC.oobs_done _ _ _ Hc) as (m' & Dn' & Eo). change (head_call h' = HD.ODone (k - j) m') in Dn'.
      destruct (field_same j h h' k m m' I R Dn' Eo) as (F' & Ef). rewrite Dn' in Rn. destruct Rn as [Rn _]. assert (K0 : 0 <= k - j) by lia.
      eexists. split; [apply (SSkip _ _ _ _ _ _ h' (k - j) m'); [exact Dn'|exact F'|rewrite Ef; exact E]|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists j. exact (next_same _ _ _ _ _ _ R K0 Ef).
    - destruct p' as [| |h'| | | | |]; try contradiction P; destruct P as (j & R); destruct I as (c0 & k0 & ver0 & Hg & _); pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as I;
      pose proof (head_call_same j h h' R) as Hc; pose proof (head_call_run h' I) as Rn; pose proof I as (_ & Pp & _).
      rewrite Dn in Hc. cbn [CallerHeader.shifto HSC.oobs] in Hc. destruct (HSC.oobs_done _ _ _ Hc) as (m' & Dn' & Eo). change (head_call h' = HD.ODone (k - j) m') in Dn'.
      destruct (field_same j h h' k m m' I R Dn' Eo) as (F' & Ef). rewrite Dn' in Rn. destruct Rn as [Rn _]. assert (K0 : 0 <= k - j) by lia. pose proof Qr as (_ & _ & _ & Eh & _).
      eexists. split; [apply (SStore _ _ _ _ _ _ h' (k - j) m' l x n); [exact Dn'|exact F'|rewrite Ef; exact E|rewrite Eh; exact Hd]|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto; [exists j; exact (next_same _ _ _ _ _ _ R K0 Ef)|].
      exact (qrel_srv _ _ n (qrel_hin _ _ x Qr)).
    - destruct p' as [| |h'| | | | |]; try contradiction P; destruct P as (j & R); destruct I as (c0 & k0 & ver0 & Hg & _); pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as I;
      pose proof (head_call_same j h h' R) as Hc; pose proof (head_call_run h' I) as Rn; pose proof I as (_ & Pp & _).
      rewrite Dn in Hc. cbn [CallerHeader.shifto HSC.oobs] in Hc. destruct (HSC.oobs_done _ _ _ Hc) as (m' & Dn' & Eo). change (head_call h' = HD.ODone (k - j) m') in Dn'.
      destruct (field_same j h h' k m m' I R Dn' Eo) as (F' & Ef). pose proof Qr as (_ & _ & _ & Eh & _).
      eexists. split; [apply (SRefuse _ _ _ _ _ _ h' (k - j) m' l); [exact Dn'|exact F'|rewrite Ef; exact E|rewrite Eh; exact Hd]|]. split; cbn; auto. f_equal. apply R.
    - destruct p' as [| |h'| | | | |]; try contradiction P; destruct P as (j & R); destruct I as (c0 & k0 & ver0 & Hg & _); pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as I;
      pose proof (head_call_same j h h' R) as Hc; pose proof (head_call_run h' I) as Rn; pose proof I as (_ & Pp & _).
      rewrite Iv in Hc. cbn [CallerHeader.shifto HSC.oobs] in Hc. destruct (HSC.oobs_inval _ _ Hc) as (m' & Iv' & _). eexists. split; [exact (SInval _ _ _ _ _ _ h' m' _ _ _ Iv')|]. split; cbn; auto. f_equal. apply R.
    - destruct p' as [| |h'| | | | |]; try contradiction P; destruct P as (j & R); destruct I as (c0 & k0 & ver0 & Hg & _); pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as I;
      pose proof (head_call_same j h h' R) as Hc; pose proof (head_call_run h' I) as Rn; pose proof I as (_ & Pp & _).
      rewrite Dn in Hc. cbn [CallerHeader.shifto HSC.oobs] in Hc. destruct (HSC.oobs_hdone _ _ _ Hc) as (m' & Dn' & _). change (head_call h' = HD.OHDone (k - j) m') in Dn'. rewrite Dn' in Rn.
      eexists. split; [exact (SEmpty _ _ _ _ _ _ h' (k - j) m' _ _ _ Dn')|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists j. split; [apply R|lia].
    - destruct p' as [| | |h' k'| | | |]; try contradiction P. eexists. split; [eapply SPrhNo; [exact (qrel_rec _ _ _ Qr Rr)|exact En|exact Pc|exact Rt]|]. destruct P as (j & A & _). split; cbn; auto; [f_equal; apply A|exact (qrel_prh _ _ o Qr)].
    - destruct p' as [| | |h' k'| | | |]; try contradiction P. eexists. split; [eapply SPrhOk; [exact (qrel_rec _ _ _ Qr Rr)|exact En|exact Pc|exact Rt]|]. split; cbn [c_ph c_rq c_ls c_tr]; auto. exact (qrel_prh _ _ o Qr).
    - destruct p' as [| | | |h' k'| | |]; try contradiction P. eexists. split; [apply SClose; rewrite (qrel_ka _ _ Qr); exact Kr|]. split; cbn [c_ph c_rq c_ls c_tr]; auto; [|exact (qrel_keep _ _ r Qr)].
      destruct P as (j & A & Ek & K0). destruct Qr as (_ & _ & _ & _ & Q4 & Q5 & _). unfold body_of. rewrite Q4, Q5. destruct (Q.rq_ch q =? 1).
      { exists j. cbn. split; [exact A|]. split; [lia|]. split; [lia|]. auto. }
      destruct (Q.rq_cl q <? 0); cbn [prel eadd].
      { destruct A as (-> & _ & _ & _ & A). f_equal. lia. }
      exists j. cbn. split; [exact A|]. split; [lia|]. split; [lia|]. auto.
    - destruct p' as [| | | | |c'| |]; try contradiction P. destruct P as (j & A & Ep & P0 & Er & Eo). pose proof (al_len _ _ _ _ _ A) as Ln. change (blen (BSC.lbuf c) = blen (BSC.lbuf c') + j) in Ln. assert (J0 : 0 <= j) by apply A.
      destruct X as [c more|c t R0 T|c Pf].
      + eexists. split; [apply SLen; exact (BSC.LRead c' more)|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists j. split; [exact (al_read _ _ _ _ _ more A)|]. auto.
      + change (BSC.l_p c + t <= blen (BSC.lbuf c)) in T. eexists. split; [apply SLen; apply (BSC.LTake c' t); [rewrite Er; exact R0|change (BSC.l_p c' + t <= blen (BSC.lbuf c')); lia]|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists j.
        cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out]. split; [exact A|]. split; [lia|]. split; [lia|]. split; [lia|]. rewrite Eo. f_equal. unfold BSC.lbuf. rewrite <- (al_buf _ _ _ _ _ A). change BSC.seg with PL.seg. rewrite seg_skip by lia. f_equal; lia.
      + change (BSC.l_p c = blen (BSC.lbuf c)) in Pf. eexists. split; [apply SLen; apply (BSC.LReset c'); change (BSC.l_p c' = blen (BSC.lbuf c')); lia|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists 0.
        cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out]. split; [rewrite Ep; apply (al_move _ _ _ _ _ _ A P0); change (BSC.l_p c' <= blen (BSC.lbuf c')); lia|]. split; [reflexivity|]. split; [lia|]. auto.
    - destruct p' as [| | | | |c'| |]; try contradiction P. destruct P as (j & A & Ep & P0 & Er & Eo). eexists. split; [apply SLenEnd; rewrite Er; exact Z0|]. split; cbn [c_ph c_rq c_ls c_tr prel eadd]; auto.
      rewrite Eo. destruct A as (-> & _ & _ & _ & A). f_equal. lia.
    - destruct p' as [| | | | | |c'|]; try contradiction P. destruct P as (j & A & Ep & P0 & Eq & Es & Eo). pose proof (al_len _ _ _ _ _ A) as Ln. change (blen (BSC.kbuf c) = blen (BSC.kbuf c') + j) in Ln. assert (J0 : 0 <= j) by apply A.
      pose proof (kcall_same j c c' A Ep P0 Eq Es) as Kc.
      assert (Kp : forall rc k q1 sz1, BSC.kcall c = BC.OEnd rc k q1 sz1 -> BSC.kcall c' = BC.OEnd rc (k - j) q1 sz1 /\ 0 <= k - j).
      { intros rc k q1 sz1 E. rewrite Kc in E. destruct (BSC.kcall c') as [rc' k' q1' sz1'|k' sz'|sz'] eqn:E'; try discriminate E. injection E as <- <- <- <-. pose proof (chunk_pos _ _ _ _ _ _ _ _ _ E'). split; [f_equal; lia|lia]. }
      destruct X as [c more Bm|c k q1 sz1 Ag|c k q1 sz1 Ag|c t Q0 R0 T|c Pf].
      + eexists. split; [apply SChunk; exact (BSC.KRead c' more Bm)|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists j. split; [exact (al_read _ _ _ _ _ more A)|]. auto.
      + destruct (Kp _ _ _ _ Ag) as [Ag' K0]. eexists. split; [apply SChunk; exact (BSC.KAgain c' _ _ _ Ag')|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists j. split; [exact A|]. cbn. split; [lia|]. auto.
      + destruct (Kp _ _ _ _ Ag) as [Ag' K0]. eexists. split; [apply SChunk; exact (BSC.KData c' _ _ _ Ag')|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists j. split; [exact A|]. cbn. split; [lia|]. auto.
      + change (BSC.k_p c + t <= blen (BSC.kbuf c)) in T. eexists. split; [apply SChunk; apply (BSC.KTake c' t); [rewrite Eq; exact Q0|rewrite Es; exact R0|change (BSC.k_p c' + t <= blen (BSC.kbuf c')); lia]|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists j.
        cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out]. split; [exact A|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. rewrite Eo. f_equal. unfold BSC.kbuf. rewrite <- (al_buf _ _ _ _ _ A). change BSC.seg with PL.seg. rewrite seg_skip by lia. f_equal; lia.
      + change (BSC.k_p c = blen (BSC.kbuf c)) in Pf. eexists. split; [apply SChunk; apply (BSC.KReset c'); change (BSC.k_p c' = blen (BSC.kbuf c')); lia|]. split; cbn [c_ph c_rq c_ls c_tr prel]; auto. exists 0.
        cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out]. split; [rewrite Ep; apply (al_move _ _ _ _ _ _ A P0); change (BSC.k_p c' <= blen (BSC.kbuf c')); lia|]. split; [reflexivity|]. split; [lia|]. auto.
    - destruct p' as [| | | | | |c'|]; try contradiction P. destruct P as (j & A & Ep & P0 & Eq & Es & Eo). pose proof (kcall_same j c c' A Ep P0 Eq Es) as Kc. rewrite Dn in Kc.
      destruct (BSC.kcall c') as [rc' k' q1' sz1'|k' sz'|sz'] eqn:E'; try discriminate Kc. injection Kc as Ek _. eexists. split; [exact (SChunkEnd _ _ _ _ _ _ c' k' sz' _ _ _ E')|]. split; cbn [c_ph c_rq c_ls c_tr prel eadd]; auto.
      rewrite Eo. destruct A as (-> & _ & _ & _ & A). f_equal. lia.
    - destruct p' as [| | | | | |c'|]; try contradiction P. destruct P as (j & A & Ep & P0 & Eq & Es & Eo). pose proof (kcall_same j c c' A Ep P0 Eq Es) as Kc. rewrite Iv in Kc.
      destruct (BSC.kcall c') as [rc' k' q1' sz1'|k' sz'|sz'] eqn:E'; try discriminate Kc. eexists. split; [exact (SChunkBad _ _ _ _ _ _ c' sz' _ _ _ E')|]. split; cbn [c_ph c_rq c_ls c_tr prel eadd]; auto. f_equal. apply A.
    - assert (G : got p = K ++ got p') by exact (srel_got (St p q ls tr) (St p' q' ls tr) (mkSrel (St p q ls tr) (St p' q' ls tr) P Qr eq_refl eq_refl)).
      eexists. split; [apply SEarly; exact (cut_same _ _ _ _ _ _ I P N)|]. split; cbn [c_ph c_rq c_ls c_tr prel eadd]; auto. rewrite G. reflexivity.
  Qed.

  Lemma sim_star s t : Star s t -> forall s', At s' -> srel s s' -> exists t', Star s' t' /\ srel t t'.
  Proof.
    induction 1 as [s|s s1 s2 X _ IH]; intros s' I R; [exists s'; split; [constructor|exact R]|].
    destruct (sim_step _ _ _ I R X) as (s1' & X' & R1). destruct (IH s1' (at_step _ _ _ _ _ _ _ _ I X') R1) as (t' & St & Rt). exists t'. split; [exact (CS1 _ _ _ _ _ _ _ _ _ X' St)|exact Rt].
  Qed.

  Lemma start_rel r q0 : srel (start_in K r q0) (start r q0).
  Proof.
    split; cbn [start_in start c_ph c_rq c_ls c_tr prel]; auto; [|apply qrel_refl]. exists (blen K). pose proof (blen_pos K). pose proof (blen_pos r).
    split; [split; [reflexivity|]; cbn; repeat split; lia|]. cbn [CL.c_pos CL.c_m]. split; [lia|]. split; [lia|]. left. split; [reflexivity|]. intros X. discriminate X.
  Qed.

  (** IV217: a run that begins at [b->pos] behind [K] is a run of a new
      request on the octets from there. *)
  Theorem entry_refines r q0 t : Q.Fresh q0 -> Star (start_in K r q0) t -> exists t', Star (start r q0) t' /\ srel t t'.
  Proof. intros F St. exact (sim_star _ _ St _ (at_start _ _ _ _ _ _ r q0 F) (start_rel r q0)). Qed.

  (** ** What the finished request shows (IV216) *)

  (** The line that the request holds is one that the line loop ended. *)
  Definition FromLine (s : cst) : Prop :=
    exists c k ver, Line c k ver /\ Q.rq_line (c_rq s) = CL.cbuf c /\ Q.rq_p (c_rq s) = RL.r_st (line_call c) /\ exists z, got (c_ph s) = CL.c_w c ++ z.
  Definition has_line (p : phase) : bool := match p with PLine _ | PEnd (ELine _ _) | PEnd (EEarly _ _) => false | _ => true end.

  Lemma has_line_step s s' : At s -> Step s s' -> (has_line (c_ph s) = true -> FromLine s) -> has_line (c_ph s') = true -> FromLine s'.
  Proof.
    intros I X IH H. destruct (step_reads _ _ _ _ _ _ _ _ X) as (d & Eg & _).
    assert (Keep : FromLine s -> Q.rq_line (c_rq s') = Q.rq_line (c_rq s) -> Q.rq_p (c_rq s') = Q.rq_p (c_rq s) -> FromLine s').
    { intros (c & k & ver & L & E1 & E2 & z & E3) F1 F2. exists c, k, ver. rewrite F1, F2. split; [exact L|]. split; [exact E1|]. split; [exact E2|]. exists (z ++ d). rewrite Eg, E3, app_assoc. reflexivity. }
    destruct X; cbn [c_ph has_line] in IH, H; try discriminate H; try (apply Keep; [exact (IH eq_refl)|reflexivity|reflexivity]).
    destruct I as (St & _). exists c, k, ver. split; [split; [exact St|auto]|]. split; [reflexivity|]. split; [reflexivity|]. exists []. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma run_has_line r q0 t : Q.Fresh q0 -> Star (start r q0) t -> has_line (c_ph t) = true -> FromLine t.
  Proof.
    intros F St. pose proof (at_start C V Call Disp PCall KR r q0 F) as I. assert (H : has_line (c_ph (start r q0)) = true -> FromLine (start r q0)) by discriminate.
    revert I H. clear F. induction St as [s|s s1 s2 X _ IH]; intros I H; [exact H|]. exact (IH (at_step _ _ _ _ _ _ _ _ I X) (has_line_step _ _ I X H)).
  Qed.

  Lemma ptr_fwd j p a : MV.pshift j p = RL.PAt a -> p = RL.PAt (a + j).
  Proof. destruct p as [| |x]; cbn; intros E; try discriminate E. injection E as <-. f_equal. lia. Qed.

  Lemma shown_same t t' l : FromLine t' -> Forall ST.isb (got (c_ph t')) -> qrel (c_rq t) (c_rq t') -> LineShown (c_rq t') l -> LineShown (c_rq t) l.
  Proof.
    intros (c & k & ver & L & El & Ep & z & Eg) B ((j & J0 & Rl & Rp) & Rv & _) (f & a & e & Sp & ->).
    assert (Bb : Forall ST.isb (CL.cbuf c)) by (rewrite Eg in B; apply Forall_app in B; apply isb_skipn; apply B).
    destruct (line_continuity c k ver [] L) as (_ & _ & _ & _ & Lb & _). pose proof (proj1 (proj2 L)) as Rc. rewrite Lb in Rc, Ep.
    destruct (ST.target_end _ Bb Rc) as (f2 & a2 & e2 & Sp2 & ((A0 & _) & _) & _).
    assert (Sp' := Sp). rewrite Ep in Sp'. destruct (ST.span_det _ _ _ _ _ _ _ Sp' Sp2) as (_ & Ea & Ee). subst a2 e2. clear Sp2 Sp'.
    destruct (SpecRequestLineProps.ok_line _ Bb 0 ltac:(unfold SpecRequestLineProps.blen; lia) Rc) as (k0 & a1 & e1 & u & v & ver0 & H). cbv zeta in H.
    destruct H as (_ & _ & _ & _ & _ & H1 & H2 & H3 & H4 & _ & _ & _ & _ & H5 & H6 & _).
    change NginxFV.SpecRequestLine.parse with RL.parse in *. change NginxFV.SpecRequestLine.fresh with RL.fresh in *. change NginxFV.SpecRequestLine.r_st with RL.r_st in *.
    rewrite <- Ep in H1, H2, H5, H6.
    assert (G : forall g x, (forall m, g (MV.shift j m) = MV.pshift j (g m)) -> g (Q.rq_p (c_rq t')) = RL.PAt x -> g (Q.rq_p (c_rq t)) = RL.PAt (x + j)) by (intros g x Hg E; apply ptr_fwd; rewrite <- Hg, <- Rp; exact E).
    assert (N : forall g, (forall m, g (MV.shift j m) = MV.pshift j (g m)) -> g (Q.rq_p (c_rq t')) = RL.PNull -> g (Q.rq_p (c_rq t)) = RL.PNull).
    { intros g Hg E. rewrite Rp, Hg in E. destruct (g (Q.rq_p (c_rq t))); try discriminate E. reflexivity. }
    assert (Me : RL.s_method (Q.rq_p (c_rq t')) = RL.s_method (Q.rq_p (c_rq t))) by (rewrite Rp; reflexivity).
    exists f, (a + j), (e + j). split.
    - destruct Sp as [a e M S0 U1 U2|a z0 e M S0 T1 U1 U2|a u0 z0 M S0 T1 U1 Lt|a z0 M T0 T1]; change NginxFV.SpecRequestLine.s_method with RL.s_method in M; rewrite Me in M.
      + apply ST.SpOrigin; [exact M|exact (N RL.s_ss (fun _ => eq_refl) S0)|exact (G RL.s_us _ (fun _ => eq_refl) U1)|exact (G RL.s_ue _ (fun _ => eq_refl) U2)].
      + eapply ST.SpAbsPath; [exact M|exact (G RL.s_ss _ (fun _ => eq_refl) S0)|exact (G RL.s_he _ (fun _ => eq_refl) T1)|exact (G RL.s_us _ (fun _ => eq_refl) U1)|exact (G RL.s_ue _ (fun _ => eq_refl) U2)].
      + eapply ST.SpAbsBare; [exact M|exact (G RL.s_ss _ (fun _ => eq_refl) S0)|exact (G RL.s_he _ (fun _ => eq_refl) T1)|exact (G RL.s_us _ (fun _ => eq_refl) U1)|lia].
      + eapply ST.SpAuthority; [exact M|exact (G RL.s_hs _ (fun _ => eq_refl) T0)|exact (G RL.s_he _ (fun _ => eq_refl) T1)].
    - unfold lobs_of. rewrite Me, Rv. f_equal.
      + unfold method_bytes. change NginxFV.SpecRequestLine.s_rs with RL.s_rs in H1. change NginxFV.SpecRequestLine.s_me with RL.s_me in H2.
        rewrite H1, H2, (G RL.s_rs _ (fun _ => eq_refl) H1), (G RL.s_me _ (fun _ => eq_refl) H2), Rl. change NginxFV.SpecProcessLine.seg with PL.seg. rewrite seg_skip by lia. f_equal; lia.
      + rewrite Rl. apply seg_skip; lia.
      + unfold ST.uri_bytes. change NginxFV.SpecRequestLine.s_us with RL.s_us in *. change NginxFV.SpecRequestLine.s_ue with RL.s_ue in *.
        rewrite H5, H6, (G RL.s_us _ (fun _ => eq_refl) H5), (G RL.s_ue _ (fun _ => eq_refl) H6), Rl. apply seg_skip; lia.
  Qed.

  Theorem shows_same w t t' res : CallerRun C V Call Disp PCall KR w t' -> srel t t' -> Forall ST.isb w -> Agrees w t' res -> Agrees (K ++ w) t res.
  Proof.
    intros Rn R B A. pose proof Rn as (r & q0 & F & St' & z & Ew').
    assert (B' : Forall ST.isb (got (c_ph t'))) by (rewrite Ew' in B; apply Forall_app in B; apply B).
    pose proof (run_has_line r q0 t' F St') as HL. pose proof R as [P Qr El _]. unfold Agrees in A |- *.
    destruct (c_ph t') as [c'|c' k'|h'|h' k'|h' k'|c'|c'|e'] eqn:E'; try contradiction A.
    destruct (c_ph t) as [c|c k|h|h k|h k|c|c|e]; try contradiction P. cbn [prel] in P. subst e. destruct e' as [| |w'| | | | |w' pos out|]; cbn [eadd]; try exact A.
    - destruct A as (l & Sh & ->). exists l. split; [|reflexivity]. apply (shown_same t t'); [exact (HL eq_refl)|rewrite E'; exact B'|exact Qr|exact Sh].
    - destruct A as (l & Sh & ->). exists l. split; [apply (shown_same t t'); [exact (HL eq_refl)|rewrite E'; exact B'|exact Qr|exact Sh]|].
      destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn E') as (_ & _ & _ & _ & _ & _ & _ & Pp & _). destruct Qr as (_ & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
      rewrite El, Q3, Q4, Q5, Q7. f_equal. pose proof (blen_pos K). rewrite <- skipn_plus by lia. do 2 f_equal. unfold PL.blen. rewrite Nat2Z.id, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  Qed.

  (** A request that began behind [K], on the connection's octets [w], is
      a request on [w]; and what the program holds at its end shows the
      same result. *)
  Theorem entry_shows r q0 t w z : Q.Fresh q0 -> Star (start_in K r q0) t -> K ++ w = got (c_ph t) ++ z -> Forall ST.isb w ->
    exists t', CallerRun C V Call Disp PCall KR w t' /\ srel t t' /\ forall res, Agrees w t' res -> Agrees (K ++ w) t res.
  Proof.
    intros F St Ew B. destruct (entry_refines r q0 t F St) as (t' & St' & R). exists t'. rewrite (srel_got _ _ R), <- app_assoc in Ew. apply app_inv_head in Ew.
    assert (Rn : CallerRun C V Call Disp PCall KR w t') by (exists r, q0; split; [exact F|]; split; [exact St'|exists z; exact Ew]).
    split; [exact Rn|]. split; [exact R|]. intros res A. exact (shows_same w t t' res Rn R B A).
  Qed.

  (** ** The initial [headers_in.server] does not matter to the callers' semantics (IV212)

      [Q.Fresh] asks for six fields.  Whatever the length of the server
      name is at the start, the semantics has a corresponding run; until
      the Host check, which writes the field, the two states may differ in
      it ([but_srv]), and after it they are equal.  This is about the
      steps of [CStep].  It does not say which memory the C program
      reads. *)
  Definition before_host (p : phase) : bool :=
    match p with PLine _ | PHost _ _ | PEnd (ELine _ _) | PEnd (EHost _) | PEnd (EEarly _ _) => true | _ => false end.
  Definition but_srv (n : Z) (s s' : cst) : Prop :=
    s = s' \/ (before_host (c_ph s) = true /\ s' = St (c_ph s) (Q.with_srv (c_rq s) n) (c_ls s) (c_tr s)).

  Lemma srv_step n s s' t : but_srv n s s' -> Step s t -> exists t', Step s' t' /\ but_srv n t t'.
  Proof.
    intros [<-|[H ->]] X; [exists t; split; [exact X|left; reflexivity]|].
    destruct X; cbn [c_ph c_rq c_ls c_tr before_host] in *; try discriminate H.
    - eexists. split; [apply SLine; eassumption|]. right. auto.
    - eexists. split; [apply SLineErr; assumption|]. right. auto.
    - eexists. split; [eapply SLineOk; eassumption|]. right. auto.
    - eexists. split; [apply SHostNo; assumption|]. right. auto.
    - eexists. split; [eapply SHost09; eassumption|]. left. reflexivity.
    - eexists. split; [eapply SHostOk; eassumption|]. left. reflexivity.
    - eexists. split; [apply SEarly; eassumption|]. right. auto.
  Qed.

  Theorem srv_unread n q r t : Star (start_in K r q) t -> exists t', Star (start_in K r (Q.with_srv q n)) t' /\ but_srv n t t'.
  Proof.
    assert (G : forall s t, Star s t -> forall s', but_srv n s s' -> exists t', Star s' t' /\ but_srv n t t').
    { induction 1 as [s|s s1 s2 X _ IH]; intros s' B; [exists s'; split; [constructor|exact B]|].
      destruct (srv_step _ _ _ _ B X) as (s1' & X' & B1). destruct (IH _ B1) as (t' & St & Bt). exists t'. split; [exact (CS1 _ _ _ _ _ _ _ _ _ X' St)|exact Bt]. }
    intros St. apply (G _ _ St). right. split; reflexivity.
  Qed.
  End Steps.

  (** ** The line loop, from the C contract's configuration (IV213, IV214) *)
  Lemma sim_lines c c1 : CL.LStar c c1 -> forall j c', CL.Inv 0 c' -> Lrel j c c' -> exists c1' j1, CL.LStar c' c1' /\ CL.Inv 0 c1' /\ Lrel j1 c1 c1'.
  Proof.
    induction 1 as [c|c c1 c2 X _ IH]; intros j c' I R; [exists c', j; split; [constructor|auto]|].
    destruct (sim_line j c c' c1 I R X) as (c1' & j1 & X' & R1). destruct (IH j1 c1' (CL.inv_step 0 _ _ I X') R1) as (c2' & j2 & St & I2 & R2). exists c2', j2. split; [exact (CL.LS1 _ _ _ X' St)|auto].
  Qed.
End Entry.

(** [W]: the octets in the buffer when the first call of
    [ngx_http_process_request_line] is made, [p0 = b->pos].  The premise is
    what the C contract gives ([run_headers_stream]).  The loop is a run
    of the caller from [start_in]; the call at the end returns what it
    returns for the octets from [p0] on alone, with [b->pos] at the same
    octet. *)
Theorem entry_line C V Call Disp PCall KR W p0 c q0 : 0 <= p0 <= blen W -> CL.LStar (CL.Cfg W 0 p0 RL.PNull p0 RL.fresh) c ->
  let K := firstn (Z.to_nat p0) W in let r := skipn (Z.to_nat p0) W in
  CStar C V Call Disp PCall KR (start_in K r q0) (St (PLine c) q0 [] []) /\
  exists c' j, CL.LStar (CL.Cfg r 0 0 RL.PNull 0 RL.fresh) c' /\ CL.c_w c = K ++ CL.c_w c' /\ CL.c_d c + j = CL.c_d c' + p0 /\
    skipn (Z.to_nat j) (CL.cbuf c) = CL.cbuf c' /\ RL.r_rc (line_call c) = RL.r_rc (line_call c') /\ RL.r_version (line_call c) = RL.r_version (line_call c') /\
    RL.r_pos (line_call c) = option_map (fun k => k + j) (RL.r_pos (line_call c')).
Proof.
  intros B St K r. assert (Lk : blen K = p0) by (unfold K, PL.blen in *; rewrite length_firstn; lia).
  assert (Es : CL.Cfg W 0 p0 RL.PNull p0 RL.fresh = CL.Cfg (K ++ r) 0 (blen K) RL.PNull (blen K) RL.fresh) by (rewrite Lk; unfold K, r; rewrite firstn_skipn; reflexivity).
  rewrite Es in St. split.
  - unfold start_in. clear -St. induction St as [c|c c1 c2 X _ IH]; [constructor|]. exact (CS1 _ _ _ _ _ _ _ _ _ (SLine _ _ _ _ _ _ _ _ _ _ _ X) IH).
  - destruct (start_rel K r q0) as [(j0 & R0) _ _ _]. destruct (sim_lines K _ _ St j0 _ (CL.inv_init 0 r ltac:(unfold PL.blen; lia)) R0) as (c' & j & St' & _ & R).
    destruct (line_call_same K j c c' R) as (R1 & R2 & R3 & _). destruct R as (A & _). exists c', j. split; [exact St'|]. split; [apply A|]. split; [rewrite <- Lk; apply A|]. split; [exact (al_buf K _ _ _ _ _ A)|]. auto.
Qed.

(** ** Back to the reuse of a connection (IV219)

    [ReuseIn K]: as [NgxReuse.Reuse], but the buffer of the next request
    may hold anything, [K], before [b->pos], and nothing is asked of
    [headers_in.server] ([Zeroed]).  [Reuse] is a case of it, and is not
    needed any more. *)
Definition Zeroed (q : Q.req) : Prop := Q.Fresh (Q.with_srv q 0).
Definition ReuseIn (K : list Z) (s s' : cst) : Prop :=
  exists W pos out q0, c_ph s = PEnd (EAcc W pos out) /\ Q.rq_keep (c_rq s) <> 0 /\ Zeroed q0 /\ s' = start_in K (skipn (Z.to_nat pos) W) q0.

Lemma reuse_is_in s s' : Reuse s s' -> ReuseIn [] s s'.
Proof. intros (W & pos & out & q0 & E & N & [F1 F2 F3 F4 F5 F6] & ->). exists W, pos, out, q0. split; [exact E|]. split; [exact N|]. split; [split; try assumption; reflexivity|reflexivity]. Qed.

Section Two.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).

  (** Two requests on a connection whose octets are [w].  [z1], [z2]: the
      octets not read yet when the first, and when the second is done. *)
  Definition TwoIn (K w : list Z) (s1 s2 : cst) : Prop :=
    exists w1 q1 s' W pos out z1 z2, Q.Fresh q1 /\ Star (start w1 q1) s1 /\ c_ph s1 = PEnd (EAcc W pos out) /\ ReuseIn K s1 s' /\ Star s' s2 /\
      w = W ++ z1 /\ K ++ skipn (Z.to_nat pos) w = got (c_ph s2) ++ z2.

  Theorem two_in K w s1 s2 W2 p2 o2 : TwoIn K w s1 s2 -> c_ph s2 = PEnd (EAcc W2 p2 o2) -> exists s2', Two C V Call Disp PCall KR w s1 s2' /\ srel K s2 s2'.
  Proof.
    intros (w1 & q1 & s' & W & pos & out & z1 & z2 & F & St1 & E1 & (W' & pos' & out' & q00 & E1' & Kp & F0 & ->) & St20 & Ew & Er) Ac.
    rewrite E1 in E1'. injection E1' as <- <- <-. destruct (srv_unread K C V Call Disp PCall KR 0 _ _ _ St20) as (s20 & St2 & [<-|[Bh _]]); [|rewrite Ac in Bh; discriminate Bh]. unfold Zeroed in F0. set (q0 := Q.with_srv q00 0) in *. destruct (entry_refines K C V Call Disp PCall KR _ _ _ F0 St2) as (s2' & St2' & R). exists s2'. split; [|exact R].
    assert (Re : Reuse s1 (start (skipn (Z.to_nat pos) W) q0)) by (exists W, pos, out, q0; auto).
    exists w1, q1, (start (skipn (Z.to_nat pos) W) q0). split; [exact F|]. split; [exact St1|]. split; [exact Re|]. split; [exact St2'|].
    destruct (reuse_input _ _ _ _ _ _ _ _ _ _ _ _ E1 Re St2') as (d & Eg). exists W, pos, out, d, z2. split; [exact E1|]. split; [exact Eg|].
    assert (Rn : CallerRun C V Call Disp PCall KR w s1) by (exists w1, q1; split; [exact F|]; split; [exact St1|]; exists z1; rewrite E1; exact Ew).
    destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn E1) as (hd & bd & lat & z & EW & _ & _ & Pp & Lp & _).
    assert (B : pos <= blen W) by (rewrite EW, app_assoc, blen_app, Lp; pose proof (blen_pos lat); lia).
    rewrite (srel_got _ _ _ R), <- app_assoc in Er. apply app_inv_head in Er. rewrite Ew, skipn_app_z, Eg, <- app_assoc in Er by lia. apply app_inv_head in Er. rewrite Ew, Er. reflexivity.
  Qed.
End Two.
