(** Two HTTP/3 programs with the dynamic table on one connection.

    [deep3_twin] says that what they do is what the two controllers do on
    the static table alone ([RefH3Wide]), so that every result of
    [RefH3Life] holds.  [deep3_done]: when the transport has nothing more
    to bring, no stream waits for an insertion and the run is through as
    in [RefH3Through]; [deep3_completes]: it gets there from every state,
    whatever the user and the operator have done. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide RefH3Life RefH3Through RefH3Press RefH3Joint RefH3Dynamic RefH3Follow RefH3Link RefH3Whole RefH3Inlet RefH3Outlet RefH3Sides RefH3Twin.
From FvHttp Require HFQpackTransit.
Import ListNotations.

Section Deep.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3) (cuts : bool) (room wait : bool -> nat).
Hypothesis Oc : conn3_client there jobs = Some c0.
Hypothesis Small : forall w, room w < vlimit /\ wait w < vlimit.
Let s0 := conn3_server here.
Local Abbreviation start_ := (start here c0 room wait).
Local Abbreviation deep_ := (deep3 cuts (start_ false) (start_ true)).
Local Abbreviation wide_ := (wide3 cuts c0 s0).
Local Abbreviation twin_ := (twin here there jobs c0 cuts room wait).
Definition both {A} (c s : A) := fun w : bool => if w then s else c.
(** [T] is the run of the two programs and [t] that of the controllers; a
    side that has closed no longer hears what comes, and [d] is that. *)
Record mirrored (T : history) (Y : bool -> dyn3) (t : history) (l d : bool -> trace3) : Prop := {
  mi_twin : twin_ Y t l;
  mi_split : forall w, of3 w T = l w ++ d w /\ acts3 (d w) = [] /\ (d w = [] \/ c_life (y_base (Y w)) = Finished3);
  mi_users : forall w u, idle3 u -> In u (events3 (l w)) <-> In u (events3 (of3 w t)) }.
Lemma mirrored_same T Y Y' t l d : (forall w, Y w = Y' w) -> mirrored T Y t l d -> mirrored T Y' t l d.
Proof.
  intros E [[A B C] D F]. constructor; [constructor| |exact F].
  - unfold wide_at in *. now rewrite <- !E.
  - intros w. rewrite <- E. apply B.
  - intros w. rewrite <- !E. apply C.
  - intros w. rewrite <- E. apply D.
Qed.
Lemma mirrored_acts T Y t l d w : mirrored T Y t l d -> acts3 (of3 w T) = acts3 (l w).
Proof. intros M. destruct (mi_split _ _ _ _ _ M w) as (-> & E & _). now rewrite acts3_app, E, app_nil_r. Qed.
Theorem mirrored_step T Y t l d r e : mirrored T Y t l d -> idle3 e \/ carries cuts (of3 (negb r) T) (of3 r T) e ->
  exists tr l' d', mirrored (T ++ [(r,(e,snd (dyn3_did (Y r) e)))]) (set_at Y r (fst (dyn3_did (Y r) e))) (t ++ map (fun a => (r,a)) tr) l' d' /\ (~ idle3 e -> Forall (fun u => ~ idle3 u) (events3 tr)) /\ hushed r (Y r) e (events3 tr).
Proof.
  intros M B. pose proof M as [Tw Sp Us]. destruct (Sp r) as (E1 & E2 & E3).
  assert (T1 : forall x, of3 r (T ++ [(r,x)]) = of3 r T ++ [x]) by (intros x; rewrite of3_add; now destruct r).
  assert (T2 : forall x, of3 (negb r) (T ++ [(r,x)]) = of3 (negb r) T) by (intros x; rewrite of3_add; destruct r; cbn; apply app_nil_r).
  assert (Dec : c_life (y_base (Y r)) = Finished3 \/ (c_life (y_base (Y r)) = Waiting3 \/ c_life (y_base (Y r)) = Running3)) by (destruct (side_life here there jobs c0 cuts Oc _ _ (tw_wide _ _ _ _ _ _ _ _ _ _ Tw) r) as [L|[L|L]]; auto).
  destruct Dec as [L|L].
  - (* it has closed *)
    assert (D : dyn3_did (Y r) e = (Y r,[])) by (unfold dyn3_did; now rewrite L). rewrite D. cbn [fst snd]. exists [],l,(set_at d r (d r ++ [(e,[])])). cbn [map]. rewrite app_nil_r. split; [|split; [constructor|intros _; left; now rewrite D]].
    apply mirrored_same with Y; [intros w; unfold set_at; destruct (Bool.eqb_spec w r); congruence|]. constructor; [exact Tw| |exact Us].
    intros w. destruct (Bool.bool_dec w r) as [->|N].
    + rewrite T1, set_here, E1, <- app_assoc. split; [reflexivity|]. split; [now apply silent_end|now right].
    + assert (w = negb r) as -> by (destruct w, r; cbn; congruence). rewrite T2, set_there. apply Sp.
  - assert (E4 : d r = []) by (destruct E3 as [E3|E3]; [exact E3|destruct L; congruence]). rewrite E4, app_nil_r in E1.
    assert (B' : idle3 e \/ carries cuts (l (negb r)) (l r) e) by (destruct B as [B|B]; [now left|right]; rewrite E1 in B; eapply carries_acts; [exact (mirrored_acts _ _ _ _ _ _ M)|exact B]).
    assert (X : exists tr, (forall u, idle3 u -> In u (events3 tr) <-> u = e) /\ hushed r (Y r) e (events3 tr) /\ twin_ (set_at Y r (fst (dyn3_did (Y r) e))) (t ++ map (fun a => (r,a)) tr) (set_at l r (l r ++ [(e,snd (dyn3_did (Y r) e))]))).
    { destruct L as [L|L]; [exact (waits_right here there jobs c0 cuts room wait Oc Y t l r Tw e L B')|exact (runs_right here there jobs c0 cuts room wait Oc Small Y t l r Tw e L B')]. }
    destruct X as (tr & Uu & Hu & Tw'). do 3 eexists. split; [constructor; [exact Tw'| |]|split; [|exact Hu]].
    + instantiate (1 := d). intros w. destruct (Bool.bool_dec w r) as [->|N].
      * rewrite T1, !set_here, E1, E4, app_nil_r. auto.
      * assert (w = negb r) as -> by (destruct w, r; cbn; congruence). rewrite T2, !set_there. apply Sp.
    + intros w u U. destruct (Bool.bool_dec w r) as [->|N].
      * rewrite set_here, of3_add, of3_same, events3_snoc, events3_app, !in_app_iff, (Us r u U), (Uu u U). split; [intros [X|[X|[]]]; auto|intros [X|X]; [now left|right; now left]].
      * assert (w = negb r) as -> by (destruct w, r; cbn; congruence). rewrite set_there, of3_add, of3_across, app_nil_r. now apply Us.
    + intros Ni. apply Forall_forall. intros u I U. apply Uu in I; [|exact U]. now subst u.
Qed.
Lemma both_set {A} (c s c' s' : A) (r : bool) (v : A) : (if r then c' = c /\ s' = v else c' = v /\ s' = s) -> forall w, set_at (both c s) r v w = both c' s' w.
Proof. intros H w. unfold set_at, both. destruct r, w; cbn [Bool.eqb]; destruct H; congruence. Qed.
Theorem deep3_twin T c s : deep_ T c s -> exists t l d, mirrored T (both c s) t l d.
Proof.
  induction 1 as [|T c s e _ (t & l & d & M) B|T c s e _ (t & l & d & M) B].
  - exists [],(fun _ => []),(fun _ => []). constructor; [|intros w; split; [now destruct w|auto]|intros [|] u _; reflexivity].
    pose proof (twin_start here there jobs c0 cuts room wait Oc Small) as Tw. destruct Tw as [A X Y]. constructor; [exact A|intros [|]; apply X|intros [|]; [apply (Y true)|apply (Y false)]].
  - destruct (mirrored_step _ _ _ _ _ false e M B) as (tr & l' & d' & M' & _). do 3 eexists. eapply mirrored_same; [|exact M']. now apply both_set.
  - destruct (mirrored_step _ _ _ _ _ true e M B) as (tr & l' & d' & M' & _). do 3 eexists. eapply mirrored_same; [|exact M']. now apply both_set.
Qed.

(** ** Nothing is left waiting *)
Section Moment.
Variables (T : history) (Y : bool -> dyn3) (t : history) (l d : bool -> trace3).
Hypothesis M : mirrored T Y t l d.
Local Abbreviation st := (fun w => y_base (Y w)).
Lemma moment_wide : wide_at cuts c0 s0 t st. Proof. exact (tw_wide _ _ _ _ _ _ _ _ _ _ (mi_twin _ _ _ _ _ M)). Qed.
Lemma moment_beside w : beside here c0 room wait w (Y w) (l w) (of3 w t). Proof. exact (tw_beside _ _ _ _ _ _ _ _ _ _ (mi_twin _ _ _ _ _ M) w). Qed.
Lemma moment_live w : c_life (y_base (Y w)) <> Finished3 -> of3 w T = l w.
Proof. intros N. destruct (mi_split _ _ _ _ _ M w) as (E & _ & [D|D]); [now rewrite E, D, app_nil_r|contradiction]. Qed.
Lemma moment_open w : c_life (y_base (Y w)) = Running3 -> open_for (of3 w T).
Proof.
  intros L. rewrite moment_live by congruence. destruct (side_open here there jobs c0 cuts Oc _ _ moment_wide w L) as [A B]. pose proof (be_in _ _ _ _ _ _ _ _ (moment_beside w)) as I. split; [now apply (si_open _ _ _ _ _ _ I)|]. intros X. apply B. now apply (si_over _ _ _ _ _ _ I).
Qed.
Definition moves_on r := exists e, carries cuts (of3 (negb r) T) (of3 r T) e.
Lemma stream_start r id : req id -> exists z, heard (events3 (l r)) id ++ z = sent (acts3 (l (negb r))) id.
Proof.
  intros Nu. pose proof (tw_back _ _ _ _ _ _ _ _ _ _ r (mi_twin _ _ _ _ _ M)) as K. destruct (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (e0 & x & W & z & past & fb & due & [A _ _ _ _ _]).
  exists (z id). exact (rw_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ Nu).
Qed.
Lemma soon_told r id : c_life (y_base (Y r)) = Running3 -> req id -> ended_by (acts3 (of3 (negb r) T)) id \/ (exists code, In (H3Drop id code) (acts3 (of3 (negb r) T))) ->
  moves_on r \/ finned (events3 (of3 r T)) id \/ reset_in (events3 (of3 r T)) id.
Proof.
  intros L Nu En. destruct (finnedb (events3 (of3 r T)) id) eqn:Fb; [right; left; now apply finnedb_ok|]. destruct (resetb (events3 (of3 r T)) id) eqn:Rb; [right; right; now apply resetb_ok|]. left.
  assert (Nf : ~ finned (events3 (of3 r T)) id) by (rewrite <- finnedb_ok; congruence). assert (Nr : ~ reset_in (events3 (of3 r T)) id) by (rewrite <- resetb_ok; congruence). pose proof (moment_open r L) as Op. destruct En as [En|(code & I)].
  - destruct (stream_start r id Nu) as (z & Z). exists (H3Came (mkDelivery id z true)). apply C_came with (z := []); cbn [r3_sid r3_data r3_fin]; auto. rewrite app_nil_r, (mirrored_acts _ _ _ _ _ _ M), moment_live by congruence. exact Z.
  - exists (H3Reset id code). apply C_reset; auto.
Qed.
(** The numbers of the QPACK streams are nobody's requests. *)
Lemma encoder_kept r : c_life (y_base (Y r)) = Running3 -> ~ finned (events3 (l r)) (my_encoder (negb r)) /\ ~ reset_in (events3 (l r)) (my_encoder (negb r)).
Proof.
  intros L. assert (Na : forall w, script (parts here there jobs w) (my_encoder (negb r)) <> None -> False).
  { intros w N. apply peer_names in N. destruct (apart (negb r) _ N) as (_ & _ & X). now apply X. }
  pose proof (side_utters here there jobs c0 cuts Oc _ _ moment_wide) as Ut. split.
  - intros F. pose proof (tw_back _ _ _ _ _ _ _ _ _ _ r (mi_twin _ _ _ _ _ M)) as K. apply (wo_ended _ _ _ _ _ _ _ _ _ _ _ _ _ K) in F. apply (so_ended _ _ _ (be_out _ _ _ _ _ _ _ _ (moment_beside (negb r)))) in F as (b & I).
    destruct (ut_ends _ _ _ (Ut (negb r)) _ _ I) as (ps & P & _). apply (Na (negb (negb r))). congruence.
  - intros (code & I). apply (si_single _ _ _ _ _ _ (be_in _ _ _ _ _ _ _ _ (moment_beside r))) in I; [|exact Logic.I].
    destruct (wj_traced _ _ _ _ _ _ _ (side_joined here there jobs c0 cuts Oc _ _ moment_wide)) as [[T1 _] [T2 _]].
    assert (X : In (H3Drop (my_encoder (negb r)) code) (acts3 (of3 (negb r) t)) \/ In (H3Quit (my_encoder (negb r)) code) (acts3 (of3 r t))) by (destruct r; [exact (T2 _ _ I)|exact (T1 _ _ I)]).
    destruct X as [X|X]; [apply (Na (negb (negb r))), (ut_named _ _ _ (Ut (negb r)) _ code)|apply (Na (negb r)), (ut_named _ _ _ (Ut r) _ code)]; auto.
Qed.
(** A stream that has ended has been read by the controller too, unless
    the insertions that it waits for are still on their way. *)
Theorem gate_through r id : c_life (y_base (Y r)) = Running3 -> req id -> finned (events3 (of3 r T)) id \/ reset_in (events3 (of3 r T)) id -> moves_on r \/ through (y_base (Y r)) id.
Proof.
  intros L Nu H. pose proof (moment_open r L) as Op. unfold moves_on. assert (Lv : of3 r T = l r) by (apply moment_live; congruence). rewrite Lv in *. pose proof (side_runs_on here there jobs c0 cuts Oc _ _ moment_wide r L) as V. pose proof (moment_beside r) as Be. pose proof (be_in _ _ _ _ _ _ _ _ Be) as Bi.
  destruct H as [F|(code & R)]; [|right; apply (wi_through _ _ _ _ V _ Nu); right; exists code; apply (si_single _ _ _ _ _ _ Bi); [exact Logic.I|exact R]].
  destruct (si_came _ _ _ _ _ _ Bi _ F) as (lg & Lg & Sg). destruct (l_quit lg) eqn:Q; [right; apply (be_back _ _ _ _ _ _ _ _ Be); now exists lg|]. unfold spent in Sg. rewrite Q, orb_false_r in Sg.
  pose proof (tw_back _ _ _ _ _ _ _ _ _ _ r (mi_twin _ _ _ _ _ M)) as K. destruct (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (e0 & x & W & z & past & fb & due & [A St _ _ In0 _]). cbv beta in *.
  assert (Un : forall y, y <> [] -> heard (events3 (l r)) (my_encoder (negb r)) ++ y = sent (acts3 (l (negb r))) (my_encoder (negb r)) -> exists e, carries cuts (of3 (negb r) T) (l r) e).
  { intros y Ny E. destruct (encoder_kept r L) as [N1 N2]. exists (H3Came (mkDelivery (my_encoder (negb r)) y false)). apply C_came with (z := []); cbn [r3_sid r3_data r3_fin]; auto; [|discriminate]. now rewrite app_nil_r, (mirrored_acts _ _ _ _ _ _ M). }
  pose proof (rw_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A) as G.
  assert (X : (exists e, carries cuts (of3 (negb r) T) (l r) e) \/ x = []).
  { unfold ke in In0. destruct In0 as [(_ & Rn & [(_ & X & _)|Sn])|(b & rest & _ & Ex & _ & Sn & Rd)]; [now right|left; apply (Un (vint 2 ++ x)); [discriminate|now rewrite Rn, Sn]|].
    destruct rest as [|b0 rest]; [right|left; apply (Un (b0 :: rest)); [discriminate|now symmetry]]. rewrite app_nil_r in Ex. subst x. exact (replay_none _ _ _ (joined_replay _ _ _ _ _ _ _ (go_joined _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)) Rd). }
  destruct X as [X|X]; [now left|right]. pose proof (lane_in _ _ _ Lg) as [Il Ei]. subst id.
  pose proof (go_lanes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as Fl. rewrite Forall_forall in Fl. destruct (Fl _ Il) as [(told & todo & _ & _ & Rel) _]. rewrite Q in Rel. destruct Rel as (_ & _ & Fz). unfold still in St. rewrite Forall_forall in St.
  destruct (still_through _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Il Q (St _ Il) X (Fz Sg)) as (Hn & Rn & _). apply (wi_through _ _ _ _ V _ Nu). left. apply (si_fin _ _ _ _ _ _ Bi). exists lg. split; [exact Lg|]. unfold read_out. now rewrite Sg, Hn, Rn.
Qed.
End Moment.
End Deep.

(** ** The end of a run *)
Section Ends.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3) (room wait : bool -> nat).
Hypothesis Oc : conn3_client there jobs = Some c0.
Hypothesis Small : forall w, room w < vlimit /\ wait w < vlimit.
Local Abbreviation deep_ := (deep3 false (start here c0 room wait false) (start here c0 room wait true)).
Local Abbreviation mirrored_ := (mirrored here there jobs c0 false room wait).
(** Nothing comes before the beginning. *)
Lemma deep3_begun cuts cd sd T c s : deep3 cuts cd sd T c s -> forall w e, In e (events3 (of3 w T)) -> idle3 e \/ e = H3Ends \/ begun (events3 (of3 w T)).
Proof.
  assert (Go : forall p q e a, idle3 e \/ carries cuts p q e -> (forall x, In x (events3 q) -> idle3 x \/ x = H3Ends \/ begun (events3 q)) -> forall x, In x (events3 (q ++ [(e,a)])) -> idle3 x \/ x = H3Ends \/ begun (events3 (q ++ [(e,a)]))).
  { intros p q e a B H x I. unfold begun in *. rewrite events3_snoc in *. apply in_app_or in I as [I|[<-|[]]].
    - destruct (H _ I) as [X|[X|X]]; auto. right. right. apply in_or_app. now left.
    - destruct B as [B|B]; [now left|]. right. destruct B as [_|d z [Bg _]|id code [Bg _]|id code [Bg _]|_ _]; auto; right; apply in_or_app; [right|left..]; auto. now left. }
  induction 1 as [|T c s e _ IH B|T c s e _ IH B]; intros w x I; [destruct w; destruct I|..]; rewrite of3_snoc in *; destruct w; cbn [Bool.eqb] in *; rewrite ?app_nil_r in *; try (now apply IH); eapply Go; eauto.
Qed.
Theorem deep3_done T c s t l d : deep_ T c s -> mirrored_ T (both c s) t l d ->
  (exists r e, carries false (of3 (negb r) T) (of3 r T) e) \/ finished_well here there jobs t (y_base c) (y_base s).
Proof.
  intros D M. pose proof (moment_wide _ _ _ _ _ _ _ _ _ _ _ _ M) as W. unfold wide_at in W. cbn [both] in W. pose proof (ending_known here _ _ _ Oc _ _ _ W) as K. destruct (wide3_joined here _ _ _ Oc _ _ _ _ W) as [_ A1 A2 F1 F2 _ _].
  pose proof (side_player here there jobs c0 Oc false) as Pc. pose proof (side_player here there jobs c0 Oc true) as Ps. cbn [base0 parts negb] in Pc, Ps.
  assert (Go : (exists e, carries false (of3 true T) (of3 false T) e) \/ (exists e, carries false (of3 false T) (of3 true T) e) -> exists r e, carries false (of3 (negb r) T) (of3 r T) e) by (intros [(e & B)|(e & B)]; [exists false|exists true]; exists e; exact B).
  assert (Cl : c_life (y_base c) = Finished3 -> (exists r e, carries false (of3 (negb r) T) (of3 r T) e) \/ finished_well here there jobs t (y_base c) (y_base s)).
  { intros F. destruct (client3_settled here _ _ _ Oc _ _ _ W F) as (S & G & Z). destruct (RefH3Closed.over (events3 (of3 true T))) eqn:O.
    - right. split; [exact F|]. split; [|auto]. apply over_ok in O. destruct (mi_split _ _ _ _ _ _ _ _ _ _ _ _ M true) as (E & _ & [N|N]); [|exact N]. rewrite E, N, app_nil_r in O.
      apply (stays_over _ _ _ _ (pl_opened _ _ _ Ps) A2). now apply (si_over _ _ _ _ _ _ (be_in _ _ _ _ _ _ _ _ (moment_beside _ _ _ _ _ _ _ _ _ _ _ _ M true))).
    - left. apply Go. right. exists H3Ends. apply C_ends; [intros I; apply over_ok in I; congruence|]. right. left. rewrite (mirrored_acts _ _ _ _ _ _ _ _ _ _ _ _ false M). destruct Z as (k & Z). exists k. now apply (so_acts _ _ _ (be_out _ _ _ _ _ _ _ _ (moment_beside _ _ _ _ _ _ _ _ _ _ _ _ M false))). }
  assert (Bg : forall w, c_life (y_base (both c s w)) = Waiting3 -> Forall idle3 (events3 (of3 w T))).
  { intros w L. destruct (side_waits here there jobs c0 false Oc _ _ (moment_wide _ _ _ _ _ _ _ _ _ _ _ _ M) w L) as (_ & _ & _ & Id). pose proof (be_in _ _ _ _ _ _ _ _ (moment_beside _ _ _ _ _ _ _ _ _ _ _ _ M w)) as Bi. pose proof (deep3_begun _ _ _ _ _ _ D w) as X.
    rewrite (moment_live _ _ _ _ _ _ _ _ _ _ _ _ M w) in * by congruence. apply Forall_forall. intros e I. destruct (X e I) as [Y|[->|Y]]; [exact Y|exfalso..].
    - apply (si_over _ _ _ _ _ _ Bi) in I. exact (idle_open _ Id I).
    - apply (si_open _ _ _ _ _ _ Bi) in Y. exact (idle_begun _ Id Y). }
  destruct (stays_ways _ _ _ _ A1) as [(_ & E & _)|[(Uc & Lc & Fc)|[(_ & F & _)|(F & _)]]]; [left; apply Go; left; exists (H3Begin alpn_h3); apply C_begin, (Bg false); cbn [both]; rewrite E; exact (proj1 (opened_fresh _ (pl_opened _ _ _ Pc)))| |exact (Cl F)|exact (Cl F)].
  assert (Nf : forall who, ~ In H3Ends (events3 (of3 who t))) by (intros who I; exact (proj1 (no_close _ Fc) (K who I))).
  destruct (stays_ways _ _ _ _ A2) as [(_ & E & _)|[(Us & Ls & Fs)|[(X & _)|(_ & X)]]]; [left; apply Go; right; exists (H3Begin alpn_h3); apply C_begin, (Bg true); cbn [both]; rewrite E; reflexivity| |discriminate X|destruct (Nf true X)].
  left. destruct (client_within here _ _ _ Oc _ _ Uc) as (Sv & Nm & Jb). pose proof (wi_sound _ _ _ _ Uc) as So. pose proof (so_life _ _ _ So) as Lf. unfold lifeful in Lf. rewrite Sv, Lc in Lf. destruct (all_got (y_base c)) eqn:G; [discriminate|]. clear Lf.
  assert (X : exists id lb, lane_of (m_lanes (c_in (y_base c))) id = Some lb /\ got (y_base c) id = false).
  { unfold all_got in G. apply Bool.not_true_iff_false in G. destruct (existsb (fun id => negb (got (y_base c) id)) (lane_ids (c_in (y_base c)))) eqn:Z.
    - apply existsb_exists in Z as (id & I & Z). apply negb_true_iff in Z. exists id. destruct (lane_of (m_lanes (c_in (y_base c))) id) as [lb|] eqn:L; [eauto|]. apply lane_out in L. contradiction.
    - destruct G. apply forallb_forall. intros id I. destruct (got (y_base c) id) eqn:Q; [reflexivity|]. assert (existsb (fun id => negb (got (y_base c) id)) (lane_ids (c_in (y_base c))) = true) by (apply existsb_exists; exists id; split; [exact I|now rewrite Q]). congruence. }
  destruct X as (id & lb & L & Ng). destruct (as_only _ _ _ (a_asking _ _ _ So Sv) _ _ (or_introl L)) as (k & _ & A & ->). rewrite Jb in A. apply nth_error_Some in A. destruct (nth_error jobs k) as [j|] eqn:N; [|contradiction].
  destruct (client_asking here _ _ _ Oc _ _ _ _ Uc N) as (Nu & _ & En).
  assert (Out : forall w a, In a (acts3 (of3 w t)) -> sendless a -> In a (acts3 (of3 w T))).
  { intros w a I Sa. rewrite (mirrored_acts _ _ _ _ _ _ _ _ _ _ _ _ w M). now apply (so_acts _ _ _ (be_out _ _ _ _ _ _ _ _ (moment_beside _ _ _ _ _ _ _ _ _ _ _ _ M w))). }
  assert (Sent : forall w, ended_by (acts3 (of3 w t)) (stream_of k) -> ended_by (acts3 (of3 w T)) (stream_of k)).
  { intros w I. rewrite (mirrored_acts _ _ _ _ _ _ _ _ _ _ _ _ w M). now apply (so_ended _ _ _ (be_out _ _ _ _ _ _ _ _ (moment_beside _ _ _ _ _ _ _ _ _ _ _ _ M w))). }
  pose proof (soon_told here there jobs c0 false room wait Oc _ _ _ _ _ M true (stream_of k) Ls Nu (or_introl (Sent false En))) as [B|B]; [exists true; exact B|].
  destruct (gate_through here there jobs c0 false room wait Oc _ _ _ _ _ M true (stream_of k) Ls Nu B) as [B1|B1]; [exists true; exact B1|]. cbn [both] in B1.
  pose proof (through_server here _ _ _ Oc _ _ _ Us B1) as En2.
  assert (En3 : ended_by (acts3 (of3 true T)) (stream_of k) \/ exists code, In (H3Drop (stream_of k) code) (acts3 (of3 true T))) by (destruct En2 as [X|(code & X)]; [left; now apply Sent|right; exists code; now apply Out]).
  pose proof (soon_told here there jobs c0 false room wait Oc _ _ _ _ _ M false (stream_of k) Lc Nu En3) as [C|C]; [exists false; exact C|].
  destruct (gate_through here there jobs c0 false room wait Oc _ _ _ _ _ M false (stream_of k) Lc Nu C) as [C1|C1]; [exists false; exact C1|]. cbn [both] in C1.
  rewrite (through_client here _ _ _ Oc _ _ _ Uc C1) in Ng. discriminate.
Qed.
End Ends.
