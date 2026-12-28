(** * SD-TR: the joint histories of RT's executions (TR53)

    [walk_joint]: every execution of the two-hop system, with a gateway
    that may choose wrongly, at every moment, has a joint history.  One
    and the same history has
    - the account of the octets that [TRReal] builds for it ([Follows]),
    - an HF execution as its connection to the origin ([jn_run]), step by
      step with the account ([move_events], [news_spans]),
    - for each response that is relayed, and for nothing else, its
      conversion: from the response that was read there to the answer that
      was settled ([jn_convs], [Carried]).
    That says what happened.  That the conversions are right is a theorem
    of its own on this gateway ([carried_right], [joined_transforms]), and
    no clause of [Joined] asks it (TR55).

    [relay_clean]: in this domain a relayed response has none of the
    three fields of V-C13, on either side; its coding is kept, its length
    is kept or left out, and its request was not HEAD.  So the gateway
    makes no representations here, and TR50's two cases do not occur. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst XOneView XTwo
  RefH2Watch RefH2Run RTSys RTObs RTAbort RTAbortObs RTSettled RTGen RTHops RTProxy RTConv TREnd TRRep TRConv TRMach TRRun TREarly TRGround TRConsume TRBound TRReal TRJoint.
From Stdlib Require String.
From FvHttp Require HFXPairEx SpRun RefClient RefRelay RefLife RefBridge TRVerdict UConvR4 SNField.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation U0 := RefRelay.upc.
Local Abbreviation O0 := RefLife.origin.
Local Abbreviation hopof y := (g_up (y_g y), y_o y).

(** ** One move, on the connection *)
Lemma client_on (b : cconn * sconn) k : KStep U0 (fst b) k -> Begins (c_all k) (s_out (snd b)) -> c_end k = c_end (fst b) -> JStep U0 O0 b (k, snd b).
Proof. destruct b as [k0 s]. cbn. intros S B E. apply J_client; [exact S|exact B|]. rewrite E. apply fin_same. Qed.
Lemma origin_on (b : cconn * sconn) s : SRun O0 (snd b) s -> Begins (s_all s) (c_out (fst b)) -> s_end s = s_end (snd b) -> JRun U0 O0 b (fst b, s).
Proof. destruct b as [k s0]. cbn. intros S B E. apply lift_server; [exact S|exact B|]. rewrite E. apply fin_same. Qed.
Definition Quiet_ (b b' : cconn * sconn) : Prop := JRun U0 O0 b b' /\ c_sent (fst b') = c_sent (fst b) /\ c_got (fst b') = c_got (fst b).
Lemma quiet_here b : Quiet_ b b.
Proof. split; [constructor|auto]. Qed.
Lemma one_on b b' : JStep U0 O0 b b' -> JRun U0 O0 b b'.
Proof. intros S. eapply JR_step; [constructor|exact S]. Qed.
Lemma move_on m y y' es : step m y = Some (y', es) -> JRun U0 O0 jfresh (hopof y) ->
  (Quiet_ (hopof y) (hopof y') /\ fwds es = [] /\ gots es = []) \/
  (JStep U0 O0 (hopof y) (hopof y') /\ exists i u q, es = [EFwd i (len (c_sent (g_up (y_g y)))) (len (c_out (g_up (y_g y)) ++ c_left (g_up (y_g y)))) (len (c_out (g_up (y_g y)) ++ c_left (g_up (y_g y))) + len u)] /\
     c_sent (g_up (y_g y')) = c_sent (g_up (y_g y)) ++ [q] /\ c_left (g_up (y_g y')) = u) \/
  (JStep U0 O0 (hopof y) (hopof y') /\ exists r, es = [EGot (len (c_got (g_up (y_g y)))) (kpos (g_up (y_g y))) (kpos (g_up (y_g y')))] /\ c_got (g_up (y_g y')) = c_got (g_up (y_g y)) ++ [r]).
Proof.
  intros H J. pose proof (conn_ends _ _ _ _ J) as (_ & _ & Bu & Bd).
  destruct m as [n|n| |n|n| | |i|n|n| |i n|i st|i n st| |n|n];
    try (left; stepped H; cbn [set_c set_dn settle_with y_g y_o g_up]; split; [apply quiet_here|split; reflexivity]).
  - right. left. stepped H. cbn [set_up y_g y_o g_up] in *. split.
    + apply client_on; [|exact Bd|reflexivity]. cbn [fst].
      match goal with E : up_of _ _ = Some _ |- _ => destruct (up_of_ok _ _ _ _ E) as (c & R) end.
      match goal with E : RefClient.ready _ = true |- _ => revert E end. unfold RefClient.ready, RefClient.enqueue.
      destruct (c_mode _) eqn:M; try discriminate. destruct (c_left _) eqn:L; [|discriminate]. destruct (c_end _) eqn:Q; try discriminate. intros V.
      rewrite <- Q. eapply HFClientConn.K_start; [exact M|exact L|exact Q|exact R|intros X; discriminate X|].
      intros W. rewrite W in V. destruct (c_in _); [reflexivity|discriminate].
    + do 3 eexists. split; [reflexivity|]. split; reflexivity.
  - left. split; [|stepped H; split; reflexivity]. assert (S : HFClientConn.reads (g_up (y_g y)) /\ y' = set_up y (RTSys.up_wrote n (g_up (y_g y)))) by (stepped H; unfold HFClientConn.reads; auto).
    destruct S as (R & ->). cbn [set_up y_g y_o g_up]. split; [|split; reflexivity]. apply one_on, client_on; [|exact Bd|reflexivity].
    unfold RTSys.up_wrote. apply K_write; [exact R|symmetry; apply firstn_skipn].
  - left. split; [|stepped H; split; reflexivity]. assert (S : exists x, HFClientConn.reads (g_up (y_g y)) /\ c_end (g_up (y_g y)) = EOpen /\ RTSys.part n (c_all (g_up (y_g y))) (s_out (y_o y)) = Some x /\ y' = set_up y (RTSys.up_came x (g_up (y_g y))))
      by (stepped H; unfold HFClientConn.reads; eauto 8).
    destruct S as (x & R & Q & S & ->). cbn [set_up y_g y_o g_up]. apply part_ok in S as [S _]; [|exact Bd]. split; [|split; reflexivity].
    apply one_on, client_on; [|exact S|symmetry; exact Q]. unfold RTSys.up_came. apply K_arrive; [exact Q|]. cbn [fst]. destruct R as [R|R]; rewrite R; discriminate.
  - right. right. stepped H. match goal with E : up_poll _ = Some _ |- _ => pose proof (up_poll_step _ _ E) as (S & r & G & _ & A & _); pose proof (up_poll_end _ _ E) as Ce end.
    cbn [set_up y_g y_o g_up]. split; [|eexists; split; [reflexivity|exact G]]. apply client_on; [exact S|now rewrite A|exact Ce].
  - left. split; [|stepped H; split; reflexivity]. stepped H. match goal with E : serve _ = Some _ |- _ => destruct (serve_run _ _ _ _ E) as (S & A & Q & _) end.
    cbn [set_o y_g y_o]. split; [|split; reflexivity]. apply origin_on; [exact S|now rewrite A|exact Q].
  - left. split; [|stepped H; split; reflexivity]. stepped H. cbn [set_o y_g y_o]. split; [|split; reflexivity]. apply origin_on; [|exact Bu|reflexivity].
    eapply SR_step; [constructor|]. unfold o_wrote. apply W_write; [symmetry; apply firstn_skipn|auto].
  - left. split; [|stepped H; split; reflexivity]. stepped H. cbn [set_o y_g y_o]. match goal with E : RTSys.part _ _ _ = Some _ |- _ => apply part_ok in E as [B _]; [|exact Bu] end. split; [|split; reflexivity].
    apply origin_on; [|exact B|symmetry; assumption]. eapply SR_step; [constructor|]. unfold o_came. apply W_arrive; [assumption|congruence].
Qed.
Lemma begun_app t z : begun (t ++ z) = begun t ++ begun z.
Proof. apply flat_map_app. Qed.
Lemma reads_app t z : reads_in (t ++ z) = reads_in t ++ reads_in z.
Proof. apply flat_map_app. Qed.
Lemma run_counts t b : XRun U0 O0 t b -> len (begun t) = len (c_sent (fst b)) /\ len (reads_in t) = len (c_got (fst b)).
Proof.
  destruct b as [k s]. intros R. destruct (run_there _ _ _ _ _ R) as (_ & E & _). destruct (reads_got _ _ _ _ _ R) as (G & _). cbn [fst]. rewrite <- E, <- G, !length_map. auto.
Qed.
Definition snds {A B} (l : list (A * B)) := map snd l.
Lemma none {A} (l : list A) : len l = 0 -> l = [].
Proof. now destruct l. Qed.
Theorem move_events m y y' es t : step m y = Some (y', es) -> XRun U0 O0 t (hopof y) ->
  exists z, XRun U0 O0 (t ++ z) (hopof y') /\ begun_spans z = map snd (fwds es) /\ read_spans z = map snd (gots es).
Proof.
  intros H X. pose proof (xrun_jrun _ _ _ _ X) as J. destruct (run_counts _ _ X) as [N1 N2]. cbn [fst] in N1, N2. destruct (move_on _ _ _ _ H J) as [((Q & E1 & E2) & F1 & F2)|[(S & i & u & q & -> & E1 & E2)|(S & r & -> & E1)]].
  - destruct (xlift_from _ _ _ _ _ X Q) as (z & Z). exists z. split; [exact Z|]. destruct (run_counts _ _ Z) as [M1 M2]. cbn [fst] in *. rewrite begun_app, length_app, E1 in M1. rewrite reads_app, length_app, E2 in M2.
    unfold begun_spans, read_spans. rewrite F1, F2, (none (begun z)), (none (reads_in z)) by lia. split; reflexivity.
  - destruct (xstep_lift _ _ _ _ J S) as (e & St). exists [e]. split; [exact (XR_step _ _ _ _ _ _ X St)|]. destruct St as (_ & Eb & Fa). unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as Ek _. rewrite Ek in E1, E2.
    destruct e; cbn [kapply with_mode c_sent c_left] in E1, E2; try (apply (f_equal (@len _)) in E1; rewrite length_app in E1; cbn in E1; lia). subst u0. destruct Fa as (_ & -> & L & _). cbn [fst] in L. unfold begun_spans, read_spans. cbn. rewrite L, app_nil_r. split; reflexivity.
  - destruct (xstep_lift _ _ _ _ J S) as (e & St). exists [e]. split; [exact (XR_step _ _ _ _ _ _ X St)|]. destruct St as (_ & Eb & Fa). unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as Ek _. rewrite Ek in *.
    destruct e; cbn [kapply with_mode c_got] in E1; try (apply (f_equal (@len _)) in E1; rewrite length_app in E1; cbn in E1; lia). destruct Fa as (_ & Ea & Le & _). cbn [fst] in *. unfold begun_spans, read_spans. cbn. split; [reflexivity|]. rewrite Ea. do 2 f_equal.
    rewrite length_skipn. destruct (run_there _ _ _ _ _ X) as (_ & _ & Lk & Ei & _). subst a. unfold kpos in *.
    assert (len (c_in (g_up (y_g y))) <= len (c_all (g_up (y_g y)))). { destruct (conn_ends _ _ _ _ J) as (Rk & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv _) Rk)) as (v & ->). rewrite length_app. lia. } lia.
Qed.

(** ** What this gateway makes of a response *)
Local Abbreviation shown a := (fnview (fst a) (snd a) []).
Lemma names_free n fs : forallb (fun f => negb (bytes_eqb (lower (fst f)) n)) fs = true -> field_values n fs = [].
Proof. unfold field_values. induction fs as [|f fs IH]; [reflexivity|]. cbn [forallb filter]. intros H. apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H1. rewrite H1. exact (IH H2). Qed.
Lemma relay_clean q r w fs b : RefServer.reply q false = (r, w, CKeep) -> down_of (req_method q) r = Some (fs, b) ->
  TRVerdict.no_three (h1rsp r) /\ TRVerdict.no_three (fnview fs b []) /\ Describes (rsp_fields r) Relay_ (XOneView.regular fs) /\ req_method q <> Response.s_HEAD.
Proof.
  intros R D. assert (Sm : rsp_sim r r) by (unfold rsp_sim; repeat split; apply SpRun.fs_sim_refl). pose proof (origin_says _ _ _ _ _ _ R Sm D) as O. destruct (down_is _ _ _ _ D) as (-> & -> & T & _ & M & _ & Rg).
  assert (Mh : req_method q <> Response.s_HEAD) by (unfold RefBridge.simple in M; apply orb_true_iff in M as [M|M]; apply bytes_eqb_eq in M; rewrite M; discriminate).
  assert (Q : (forall n, In n TRVerdict.three -> field_values n (rsp_fields r) = [] /\ field_values n (RefBridge.regular (rsp_fields r)) = []) /\ coding (RefBridge.regular (rsp_fields r)) = coding (rsp_fields r) /\ lens (RefBridge.regular (rsp_fields r)) = []).
  { destruct O as [(p & _ & ->)|(b0 & _ & ->)].
    - split; [|destruct p; vm_compute; split; reflexivity]. intros n [<-|[<-|[<-|[]]]]; destruct p; vm_compute; split; reflexivity.
    - assert (E : RefBridge.regular (rsp_fields (RefServer.echo false b0)) = []) by reflexivity. rewrite E. split; [|split; reflexivity]. intros n I. split; [|reflexivity]. destruct I as [<-|[<-|[<-|[]]]]; reflexivity. }
  destruct Q as (Q1 & Q2 & Q3). split; [|split; [|split; [|exact Mh]]].
  - intros n I. split; intros f E; cbn in E; injection E as <-; [exact (proj1 (Q1 n I))|now rewrite T].
  - intros n I. split; intros f E; cbn [fnview vf vtr] in E; injection E as <-; [|reflexivity]. exact (eq_trans (f_equal (field_values n) Rg) (proj2 (Q1 n I))).
  - split; [exact (eq_trans (f_equal coding Rg) Q2)|right; exact (eq_trans (f_equal lens Rg) Q3)].
Qed.
Definition relay_of i n r (a : list field * bytes) : conv := Conv i (0, n) false Relay_ (h1rsp r) (shown a).
Lemma relay_faithful i n q r w a : RefServer.reply q false = (r, w, CKeep) -> down_of (req_method q) r = Some a -> fwd1 (h1rsp r) (shown a) -> Faithful (relay_of i n r a).
Proof.
  destruct a as [fs b]. intros R D K. destruct (relay_clean _ _ _ _ _ R D) as (_ & N & De & _). constructor.
  - intros q0 x y H Ex Ey Df. left. exact (kept_told _ _ (UConvR4.fwd_r3 _ _ N K) _ _ _ H Ex Ey Df).
  - intros f g Ef Eg. cbn in Ef, Eg. injection Ef as <-. injection Eg as <-. exact De.
  - exact I.
Qed.
Lemma relay_facts jobs p s i n : Walk jobs p s -> In (ERelay i n) (k_t s) -> exists q r a, nth_error (c_got (g_up (y_g (x_core (k_x s))))) n = Some (n, r) /\ nth_error (c_sent (g_up (y_g (x_core (k_x s))))) n = Some q /\
  slot (y_g (x_core (k_x s))) i = Some (i, a) /\ req_method q <> Response.s_HEAD /\ Faithful (relay_of i n r a).
Proof.
  intros W I. pose proof (desk_run _ _ (walk_at _ _ _ W)) as Rn. pose proof (run_reach _ _ _ _ Rn) as X. pose proof (run_asked _ _ _ _ Rn) as Ak.
  destruct (TRVerdict.relay_kept _ _ _ W _ _ I) as (q & r & a & D & Sl & G & Sq & K). exists q, r, a. split; [exact G|]. split; [exact Sq|]. split; [exact Sl|].
  destruct (got_same _ _ _ X Ak _ _ _ G) as (_ & q' & w & _ & Sq' & _ & Re & _). rewrite Sq in Sq'. injection Sq' as <-. destruct a as [fs b]. destruct (relay_clean _ _ _ _ _ Re D) as (_ & _ & _ & M). split; [exact M|]. exact (relay_faithful _ _ _ _ _ _ Re D K).
Qed.

(** ** What a deed does to the connection to the origin *)
Lemma deed_hop jobs d s s' : deed jobs d s = Some s' -> (exists m, RTSys.step m (x_core (k_x s)) = Some (x_core (k_x s'), since (k_t s) (k_t s'))) \/
  (hopof (x_core (k_x s')) = hopof (x_core (k_x s)) /\ since (k_t s) (k_t s') = []).
Proof.
  intros D. destruct d as [a|j]; cbn [deed] in D; [|destruct (may_leave s j); [|discriminate]; injection D as <-; right; cbn; rewrite since_same; auto].
  destruct (minds s a); [|discriminate]. destruct (acts jobs a (k_x s)) as [[[x' es] ns]|] eqn:A; [|discriminate]. injection D as <-. cbn [k_t k_x]. rewrite since_app.
  assert (C : forall os u v, c_does (k_x s) os u v = Some (x', es, ns) -> hopof (x_core x') = hopof (x_core (k_x s)) /\ es = []) by (intros os u v E; unfold c_does in E; destruct (noted _ _ _); [|discriminate E]; injection E as <- <- _; auto).
  assert (G : forall os u v, g_does (k_x s) os u v = Some (x', es, ns) -> hopof (x_core x') = hopof (x_core (k_x s)) /\ es = []) by (intros os u v E; unfold g_does in E; destruct (noted _ _ _); [|discriminate E]; injection E as <- <- _; auto).
  destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in A.
  1: { left. exists m. destruct (allowed (k_x s) m); [|discriminate]. destruct (RTSys.step m _) as [[y' es']|]; [|discriminate]. now injection A as <- <- _. }
  all: right; repeat match type of A with match ?q with _ => _ end = _ => destruct q; try discriminate A end; try (eapply C; exact A); try (eapply G; exact A); injection A as <- <- _; auto.
Qed.

(** ** The facts of a deed *)
Lemma mid_quiet c l : forallb stops l = true -> sent_at c (all_facts l) = [] /\ read_at c (all_facts l) = [].
Proof. induction l as [|x l IH]; [split; reflexivity|]. cbn [forallb]. intros H. apply andb_true_iff in H as [H1 H2]. destruct (IH H2) as [E1 E2]. unfold sent_at, read_at, all_facts in *. cbn [flat_map]. rewrite !flat_map_app, E1, E2. destruct x as [e|[j|j k]|j|w j| |j]; try discriminate H1; split; reflexivity. Qed.
Lemma put_quiet c l : sent_at c (all_facts (map Put l)) = [] /\ read_at c (all_facts (map Put l)) = [].
Proof. induction l as [|x l [E1 E2]]; split; try reflexivity; assumption. Qed.
Lemma note_quiet c l : sent_at c (all_facts (map Nt l)) = [] /\ read_at c (all_facts (map Nt l)) = [].
Proof. induction l as [|[j|j k] l [E1 E2]]; split; try reflexivity; assumption. Qed.
Lemma ev_facts c l : sent_at c (all_facts (map Ev l)) = (if c =? 0 then map snd (fwds l) else []) /\ read_at c (all_facts (map Ev l)) = (if c =? 0 then map snd (gots l) else []).
Proof.
  induction l as [|e l [E1 E2]]; [destruct (c =? 0); split; reflexivity|]. cbn [map]. unfold sent_at, read_at, all_facts, fwds, gots in *. cbn [flat_map]. rewrite !flat_map_app, E1, E2, !map_app. destruct c; destruct e; split; reflexivity.
Qed.
Lemma news_spans c s s' : sent_at c (all_facts (news s s')) = (if c =? 0 then map snd (fwds (since (k_t s) (k_t s'))) else []) /\ read_at c (all_facts (news s s')) = (if c =? 0 then map snd (gots (since (k_t s) (k_t s'))) else []).
Proof.
  destruct (news_are s s') as (mid & Sm & ->). destruct (ev_facts c (since (k_t s) (k_t s'))) as [E1 E2]. destruct (note_quiet c (since (k_u s) (k_u s'))) as [N1 N2]. destruct (mid_quiet c _ Sm) as [M1 M2].
  unfold puts. match goal with |- context [map Put ?l] => destruct (put_quiet c l) as [P1 P2] end.
  unfold sent_at, read_at in *. rewrite !facts_app, !flat_map_app. rewrite E1, E2, N1, N2, M1, M2, P1, P2, !app_nil_r. auto.
Qed.
Lemma events_in jobs p s : Walk jobs p s -> forall e, In e (k_t s) -> In (Ev e) p.
Proof.
  induction 1 as [s S|p s d s' W IH D]; intros e I; [unfold open_desk in S; destruct (begin jobs); [|discriminate S]; injection S as <-; destruct I|]. destruct (deed_more _ _ _ _ D) as (G & _). rewrite (since_grown _ _ G) in I. apply in_app_or in I as [I|I]; apply in_or_app; [left; exact (IH _ I)|right].
  destruct (news_are s s') as (mid & _ & ->). apply in_or_app. left. now apply in_map.
Qed.
Lemma relay_settles jobs p s r i n : Walk jobs p s -> Follows jobs p s r -> In (ERelay i n) (k_t s) -> by_nat i (f_ans (gather (st_log r))) = Some (Of 0 n).
Proof.
  intros W F I. rewrite (follows_log _ _ _ _ F), <- gather_unplaced. pose proof (walk_unplaced _ _ _ W) as K.
  assert (U : In (i, Of 0 n) (f_ans (gather (unplaced (all_facts p))))) by (rewrite gather_unplaced; apply in_used; apply in_flat_map; eexists; split; [exact (events_in _ _ _ W _ I)|now left]).
  destruct (by_nat i _) as [v|] eqn:E; [f_equal; exact (settle_one _ K _ _ _ (look_nat _ _ _ E) U)|]. exfalso. pose proof (proj2 (by_nat_in i _) (in_map fst _ _ U)) as Q. rewrite E in Q. discriminate Q.
Qed.

(** ** The joint history of an execution *)
(** What was done for a relayed answer, and nothing on whether it was
    right: the response read, the answer settled, the gateway's own
    conversion [down_of] from one to the other. *)
Definition Carried (s : desk) (v : conv) : Prop := let y := x_core (k_x s) in exists i n q r a, v = relay_of i n r a /\ In (ERelay i n) (k_t s) /\
  nth_error (c_got (g_up (y_g y))) n = Some (n, r) /\ nth_error (c_sent (g_up (y_g y))) n = Some q /\ slot (y_g y) i = Some (i, a) /\ down_of (req_method q) r = Some a.
Lemma carried_there jobs p s i n : Walk jobs p s -> In (ERelay i n) (k_t s) -> exists v, Carried s v /\ cv_to v = i /\ cv_key v = (0, n).
Proof. intros W I. destruct (TRVerdict.relay_kept _ _ _ W _ _ I) as (q & r & a & D & Sl & G & Sq & _). exists (relay_of i n r a). split; [exists i, n, q, r, a; auto 7|split; reflexivity]. Qed.
Lemma carried_one s v v' : Carried s v -> Carried s v' -> cv_to v = cv_to v' -> cv_key v = cv_key v' -> v = v'.
Proof. intros (i & n & q & r & a & -> & _ & G & _ & S & _) (i' & n' & q' & r' & a' & -> & _ & G' & _ & S' & _) E K. cbn in E, K. injection K as <-. subst i'. congruence. Qed.
(** The conversions of this gateway are all right: a theorem on it, not a
    part of what happened. *)
Theorem carried_right jobs p s v : Walk jobs p s -> Carried s v -> Faithful v /\ req_method (match nth_error (c_sent (g_up (y_g (x_core (k_x s))))) (snd (cv_key v)) with Some q => q | None => HFXPairEx.get_t String.EmptyString end) <> Response.s_HEAD.
Proof.
  intros W (i & n & q & r & a & -> & I & G & Sq & Sl & D). destruct (relay_facts _ _ _ _ _ W I) as (q' & r' & a' & G' & Sq' & Sl' & M & F). cbn [relay_of cv_key snd]. rewrite Sq in *. injection Sq' as <-. split; [|exact M].
  rewrite G in G'. injection G' as <-. rewrite Sl in Sl'. injection Sl' as <-. exact F.
Qed.
Lemma step_ans m y y' es : RTSys.step m y = Some (y', es) -> longer (g_ans (y_g y)) (g_ans (y_g y')).
Proof. intros H. destruct m; stepped H; cbn; first [apply longer_refl|eexists; reflexivity]. Qed.
Lemma deed_ans jobs d s s' : deed jobs d s = Some s' -> longer (g_ans (y_g (x_core (k_x s)))) (g_ans (y_g (x_core (k_x s')))).
Proof.
  intros D. destruct d as [a|j]; cbn [deed] in D; [|destruct (may_leave s j); [|discriminate]; injection D as <-; apply longer_refl].
  destruct (minds s a); [|discriminate]. destruct (acts jobs a (k_x s)) as [[[x' es] ns]|] eqn:A; [|discriminate]. injection D as <-. cbn [k_x].
  assert (C : forall os u v, c_does (k_x s) os u v = Some (x', es, ns) -> g_ans (y_g (x_core x')) = g_ans (y_g (x_core (k_x s)))) by (intros os u v E; unfold c_does in E; destruct (noted _ _ _); [|discriminate E]; injection E as <- <- _; auto).
  assert (G : forall os u v, g_does (k_x s) os u v = Some (x', es, ns) -> g_ans (y_g (x_core x')) = g_ans (y_g (x_core (k_x s)))) by (intros os u v E; unfold g_does in E; destruct (noted _ _ _); [|discriminate E]; injection E as <- <- _; auto).
  destruct a as [m|j k|j| |j k|j| | | |j st|j k]; cbn [acts] in A.
  1: { destruct (allowed (k_x s) m); [|discriminate]. destruct (RTSys.step m _) as [[y' es']|] eqn:M; [|discriminate]. injection A as <- <- _. exact (step_ans _ _ _ _ M). }
  all: repeat match type of A with match ?q with _ => _ end = _ => destruct q; try discriminate A end; try (rewrite (C _ _ _ A); apply longer_refl); try (rewrite (G _ _ _ A); apply longer_refl); injection A as <- <- _; apply longer_refl.
Qed.
Lemma nth_longer {A} (l l' : list A) n v : longer l l' -> nth_error l n = Some v -> nth_error l' n = Some v.
Proof. intros (z & ->) E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. now rewrite E. Qed.
Lemma carried_stays jobs d s s' v : deed jobs d s = Some s' -> longer (c_got (g_up (y_g (x_core (k_x s))))) (c_got (g_up (y_g (x_core (k_x s'))))) -> longer (c_sent (g_up (y_g (x_core (k_x s))))) (c_sent (g_up (y_g (x_core (k_x s'))))) -> Carried s v -> Carried s' v.
Proof.
  intros D Lg Ls (i & n & q & r & a & -> & I & G & Sq & Sl & Dn). exists i, n, q, r, a. split; [reflexivity|]. split; [destruct (proj1 (deed_more _ _ _ _ D)) as (z & ->); apply in_or_app; now left|].
  split; [exact (nth_longer _ _ _ _ Lg G)|]. split; [exact (nth_longer _ _ _ _ Ls Sq)|]. split; [|exact Dn]. destruct (deed_ans _ _ _ _ D) as (z & E). unfold slot in *. rewrite E. now apply find_first.
Qed.
(** An execution [(p, s)] and a joint history of it, with the state [r] of
    its octets.  Every clause says what happened.  None asks a response to
    be converted, or to be given, as it should. *)
Record Joined (jobs : list job) (p : list commit) (s : desk) (h : hist) (r : state) : Prop := {
  jn_actual : Actual h r;
  jn_follows : Follows jobs p s r;
  jn_run : XRun U0 O0 (wire 0 h) (hopof (x_core (k_x s)));
  jn_else : forall c, c <> 0 -> wire c h = [];
  jn_convs : forall v, In v (convs h) <-> Carried s v }.
Lemma relay_in es : {l : list (nat * nat) | forall i n, In (ERelay i n) es <-> In (i, n) l}.
Proof.
  exists (flat_map (fun e => match e with ERelay i n => [(i, n)] | _ => [] end) es). intros i n. rewrite in_flat_map. split; [intros I; eexists; split; [exact I|now left]|].
  intros (e & I & J). destruct e; cbn in J; try contradiction. destruct J as [J|[]]. now injection J as -> ->.
Qed.
Theorem walk_joint jobs p s : Walk jobs p s -> exists h r, Joined jobs p s h r.
Proof.
  induction 1 as [s S|p s d s' W (h & r & [A F X El Cv]) D].
  - exists [], start. constructor; try (intros; contradiction).
    + constructor.
    + exact (walk_starts _ _ S).
    + unfold open_desk in S. destruct (begin jobs) as [x|] eqn:B; [|discriminate]. injection S as <-. cbn. unfold begin, RTSys.start in B. destruct (mux_client jobs); [|discriminate]. destruct gate_link; [|discriminate]. injection B as <-. constructor.
    + intros c _. reflexivity.
    + intros v. unfold open_desk in S. destruct (begin jobs) as [x|] eqn:B; [|discriminate]. injection S as <-. split; [intros []|intros (i & n & q & r & a & _ & [] & _)].
  - pose proof (Wa_step _ _ _ _ _ W D) as W'. destruct (walk_step _ _ _ _ _ _ W F D) as (r' & (e & P & Lg) & F').
    assert (Z : exists z, XRun U0 O0 (wire 0 h ++ z) (hopof (x_core (k_x s'))) /\ begun_spans z = map snd (fwds (since (k_t s) (k_t s'))) /\ read_spans z = map snd (gots (since (k_t s) (k_t s')))).
    { destruct (deed_hop _ _ _ _ D) as [(m & M)|(Eh & Es)]; [exact (move_events _ _ _ _ _ M X)|]. exists []. rewrite app_nil_r, Eh, Es. auto. }
    destruct Z as (z & X' & Z1 & Z2). destruct (relay_in (since (k_t s) (k_t s'))) as (rl & Rl).
    assert (Kt : k_t s' = k_t s ++ since (k_t s) (k_t s')) by (apply since_grown; exact (proj1 (deed_more _ _ _ _ D))).
    assert (Lgr : longer (c_got (g_up (y_g (x_core (k_x s))))) (c_got (g_up (y_g (x_core (k_x s'))))) /\ longer (c_sent (g_up (y_g (x_core (k_x s))))) (c_sent (g_up (y_g (x_core (k_x s')))))).
    { destruct (x_core (k_x s)) as [yc yg yo], (x_core (k_x s')) as [yc' yg' yo']. cbn [y_g y_o] in *. destruct (reads_got _ _ _ _ _ X) as (G1 & _). destruct (reads_got _ _ _ _ _ X') as (G2 & _). destruct (run_there _ _ _ _ _ X) as (_ & S1 & _). destruct (run_there _ _ _ _ _ X') as (_ & S2 & _).
      rewrite <- G1, <- G2, <- S1, <- S2, reads_app, begun_app, !map_app. split; eexists; reflexivity. }
    assert (C : exists cs, forall v, In v cs <-> Carried s' v /\ In (cv_to v, snd (cv_key v)) rl).
    { assert (Q : forall i n, In (i, n) rl -> In (ERelay i n) (k_t s')) by (intros i n I; rewrite Kt; apply in_or_app; right; now apply Rl). clear -Q W'. induction rl as [|[i n] rl IH]; [exists []; intros v; split; [intros []|intros [_ []]]|].
      destruct IH as (cs & C); [intros; apply Q; now right|]. destruct (carried_there _ _ _ _ _ W' (Q i n (or_introl eq_refl))) as (v0 & Cv0 & T0 & K0). exists (v0 :: cs). intros v. split.
      - intros [<-|I]; [split; [exact Cv0|left; now rewrite T0, K0]|]. apply C in I as [I1 I2]. split; [exact I1|now right].
      - intros [Cv [E|I]]; [left|right; apply C; auto]. injection E as E1 E2. apply (carried_one s'); [exact Cv0|exact Cv|congruence|]. rewrite K0, E2. destruct Cv as (? & ? & ? & ? & ? & -> & _). reflexivity. }
    destruct C as (cs & Cs). set (x := Turn e (map (pair 0) z) cs).
    assert (Wz : forall c, on_wire c (map (pair 0) z) = if c =? 0 then z else []).
    { intros c. unfold on_wire. rewrite (Nat.eqb_sym c 0). clear. induction z as [|a z IH]; [now destruct (0 =? c)|]. cbn [map flat_map fst snd]. rewrite IH. now destruct (0 =? c). }
    assert (W0 : wire 0 (h ++ [x]) = wire 0 h ++ z) by (rewrite wire_app, wire_one; cbn [x tn_wire]; now rewrite Wz).
    exists (h ++ [x]), r'. constructor.
    + apply (Ac_more _ r); [exact A|exact P| |].
      * intros c. destruct (actual_tied _ _ A c) as [T1 T2]. destruct (news_spans c s s') as [N1 N2]. rewrite Lg, wire_app, wire_one. cbn [x tn_wire]. rewrite Wz. unfold sent_at, read_at, begun_spans, read_spans in *. rewrite !flat_map_app, begun_app, reads_app, !map_app, T1, T2, N1, N2. destruct (c =? 0); [now rewrite Z1, Z2|split; reflexivity].
      * intros v Iv. apply Cs in Iv as [Iv Irl]. pose proof (carried_right _ _ _ _ W' Iv) as [_ M]. destruct Iv as (i & n & q & r0 & a & -> & I & G & Sq & _). cbn [relay_of cv_to cv_key snd] in Irl, M. rewrite Sq in M. unfold Source. cbn [relay_of cv_key cv_to cv_in cv_head]. split; [exact (relay_settles _ _ _ _ _ _ W' F' I)|].
        rewrite W0. destruct (x_core (k_x s')) as [yc yg yo]. cbn [y_g y_o] in *. destruct (reads_got _ _ _ _ _ X') as (Eg & _). destruct (run_there _ _ _ _ _ X') as (_ & Es & _). rewrite <- Eg, nth_error_map in G. destruct (nth_error (reads_in _) n) as [y0|] eqn:N; [|discriminate G]. injection G as G1 G2.
        exists y0, q. split; [reflexivity|]. split; [unfold request_at; now rewrite Es, G1|]. split; [now rewrite G2|]. split; [discriminate|intros H; destruct (M H)].
    + exact F'.
    + now rewrite W0.
    + intros c Nc. rewrite wire_app, wire_one, (El _ Nc). cbn [x tn_wire]. rewrite Wz. now rewrite (proj2 (Nat.eqb_neq c 0) Nc).
    + intros v. rewrite convs_app, in_app_iff, Cv. unfold convs. cbn [flat_map x tn_convs]. rewrite app_nil_r, Cs. split.
      * intros [I|[I _]]; [exact (carried_stays _ _ _ _ _ D (proj1 Lgr) (proj2 Lgr) I)|exact I].
      * intros I. pose proof I as (i & n & q & r0 & a & -> & J & _). rewrite Kt in J. apply in_app_or in J as [J|J]; [left|right; split; [exact I|now apply Rl]].
        destruct (carried_there _ _ _ _ _ W J) as (v0 & C0 & T0 & K0). pose proof (carried_stays _ _ _ _ _ D (proj1 Lgr) (proj2 Lgr) C0) as C0'. rewrite (carried_one _ _ _ I C0'); [exact C0|now rewrite T0|now rewrite K0].
Qed.
(** On this system every conversion is right, whatever the gateway picks. *)
Theorem joined_transforms jobs p s h r : Walk jobs p s -> Joined jobs p s h r -> Transformation h /\ forall v, In v (convs h) -> cv_op v = Relay_.
Proof.
  intros W Jn. split; intros v I; apply (jn_convs _ _ _ _ _ Jn) in I; [exact (proj1 (carried_right _ _ _ _ W I))|]. now destruct I as (? & ? & ? & ? & ? & -> & _).
Qed.
Lemma joined_relays jobs p s h r i n : Walk jobs p s -> Joined jobs p s h r -> (In (ERelay i n) (k_t s) <-> exists v, In v (convs h) /\ cv_to v = i /\ cv_key v = (0, n)).
Proof.
  intros W Jn. split.
  - intros I. destruct (carried_there _ _ _ _ _ W I) as (v & C & E). exists v. split; [now apply (jn_convs _ _ _ _ _ Jn)|exact E].
  - intros (v & I & E1 & E2). apply (jn_convs _ _ _ _ _ Jn) in I as (i1 & n1 & q & r0 & a & -> & I & _). cbn in E1, E2. injection E2 as <-. now subst i.
Qed.
