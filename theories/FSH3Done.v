(** * FS-III-B, FS57: when a message is declared complete (HSD-H3-G5)

    Five things that happen at one half of a stream, each by itself:
    - [Started]: the reader has read a frame of a message and may work on it;
    - [Enough E]: it has what its application asks, whatever [E] that is;
    - [Declared]: it declares the message complete ([HFXH3End.CDone]);
    - [Told]: its transport has told it that the half is over ([CEnd]);
    - [Dropped]: the writer has reset the half, or the reader has stopped
      reading it.
    [acts_apart]: each one is there without [Declared] or [Told], and
    [Declared] and [Told] without each other.  [told_read]: the only one of
    them that gives anything of the other end is [Told].

    What is asked at a declaration, from the most to the least:
    - [HFXH3End.Prompted]: the reader has been told of the end;
    - [Read_out]: the writer has ended the half and the reader has read all
      of it.  [told_out], and [quiet_end]: less than the first;
    - [TRJust.Unmet]: what was declared to be the whole message is in the
      end all that there is of it, and its writer did not give it up.
      [out_unmet], and [lucky_end]: less than the second.
    - none: [cut_end], [more_end].  [all_come] has all octets there and the
      end as well, but not yet read.

    What they do under SD 2.1, for two ends that read alike, and so for
    every connection that conforms ([done21]):
    - [done_exact]: there is no desync if and only if nothing is [Astray]
      and the connection is [Unmet].  So [Unmet] is the exact condition,
      for SD 2.1 and for the connection by itself ([unmet_exact]), and
      [Prompted], the premise of [FSH3Use.conf21_verdict], is more than
      is needed;
    - [undeclared21]: where nothing is declared, desync is [Astray]
      whatever has been begun, used or dropped.  To work on a part of a
      message (RFC 9114 §4.1) needs no condition;
    - [hasty_breaks]: [Unmet] is not for the reader to know.  Whenever a
      reader declares a message that the writer has not ended and may still
      reset, there is a conforming continuation with a desync, and it has
      one for every source and every use.  [read_out_keeps]: after
      [Read_out] there is none.  So [Read_out] is what makes a declaration
      good whatever comes.

    Whether RFC 9114 asks any of them is not settled here. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint HFXH3JointEx HFXH3Cap HFXConform HFXBudget HFXH3End HFXBackH3 HXMade3 HSH3Fit HSH3Dom HSH3Inst HFXPairEx TRCommon TRConn3 TRDesync TRDesyncThree TRExact3 TRJust TRUnits TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Src FSH3Use.
From FvHttp Require HFXH2PairEx.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation ans := HFXH2PairEx.ans.
Local Abbreviation rd up := (opposite (wr up)).

(** ** The five *)
Definition Started (w : side) (i : nat) (c : list cev) : Prop := exists x, In x (heard w i (xs c)) /\ message_frame (snd x) = true.
Definition Enough (E : list (bytes * unit3) -> Prop) (w : side) (i : nat) (c : list cev) : Prop := E (heard w i (xs c)).
Definition Declared (w : side) (i : nat) (c : list cev) : Prop := In (CDone w i) c.
Definition Told (w : side) (i : nat) (c : list cev) : Prop := In (CEnd w i) c.
Definition Dropped (w : side) (i : nat) (c : list cev) : Prop := In (CX (XReset (opposite w) i)) c \/ In (CX (XStop w i)) c.

(** ** What may be asked at a declaration *)
Definition Out_by (w : side) (i : nat) (c : list cev) : Prop := In (XFin (opposite w) i) (xs c) /\ said (opposite w) i (xs c) = heard w i (xs c).
Definition Read_out (c : list cev) : Prop := forall w i c1 c2, c = c1 ++ CDone w i :: c2 -> Out_by w i c1.
Lemma fin_said c s w i c1 c2 : CRun c s -> c = c1 ++ c2 -> In (XFin w i) (xs c1) -> said w i (xs c) = said w i (xs c1).
Proof.
  intros R E I. pose proof (crun_x _ _ R) as Y. rewrite E in Y. destruct (crun_split c2 c1 s ltac:(now rewrite <- E)) as (s1 & R1). pose proof (crun_x _ _ R1) as X. apply in_split in I as (a & b & I).
  rewrite E, xs_app in *. rewrite I in *. rewrite <- app_assoc in Y |- *. cbn [app] in Y |- *. rewrite (closed_after_fin _ _ _ _ _ Y), (closed_after_fin _ _ _ _ _ X). reflexivity.
Qed.
Theorem told_before c s w i c1 c2 : CRun c s -> (forall w, Sound3 w (xs c)) -> c = c1 ++ c2 -> Told w i c1 -> Out_by w i c1.
Proof.
  intros R Sd E I. assert (X : exists up, w = rd up) by (destruct w; [exists false|exists true]; reflexivity). destruct X as (up & ->). unfold Out_by. rewrite opposite_twice.
  pose proof (told_fin _ _ _ _ _ _ R E I) as F. split; [exact F|]. rewrite <- (fin_said _ _ _ _ _ _ R E F). apply in_split in I as (a & b & I).
  destruct (took_all _ _ R Sd up i a (b ++ c2)) as [A _]; [rewrite E, I, <- app_assoc; reflexivity|]. destruct (read_part c Sd up i _ _ E) as (r & Er). rewrite A in Er |- *.
  assert (H : heard (rd up) i (xs c1) = heard (rd up) i (xs a) ++ heard (rd up) i (xs b)) by (rewrite I, xs_app, heard_app; reflexivity). rewrite H in Er |- *. apply (f_equal (@List.length _)) in Er. rewrite !length_app in Er.
  destruct (heard (rd up) i (xs b)) as [|y q]; [now rewrite app_nil_r|cbn in Er; lia].
Qed.
Corollary told_read c s w i : CRun c s -> (forall w, Sound3 w (xs c)) -> Told w i c -> Out_by w i c.
Proof. intros R Sd. exact (told_before _ _ _ _ _ [] R Sd (eq_sym (app_nil_r _))). Qed.
Theorem told_out c s : CRun c s -> (forall w, Sound3 w (xs c)) -> Prompted c -> Read_out c.
Proof. intros R Sd P w i c1 c2 E. exact (told_before _ _ _ _ _ _ R Sd E (P _ _ _ _ E)). Qed.

(** What a declaration takes for the whole message, and the end of it. *)
Lemma whole_late c s up i c1 c2 d f z : CRun c s -> (forall w, Sound3 w (xs c)) -> c = c1 ++ CDone (rd up) i :: c2 -> Decodes (rd up) i (xs c) d -> In (f, z, true, true) (msgs up true 0 (place 0 0 d (heard (rd up) i (xs c1)))) ->
  f < z /\ exists z', In (f, z', true, false) (msgs up false 0 (full3 c up i)) /\ z <= z' /\ (said (wr up) i (xs c) = heard (rd up) i (xs c1) -> z = z').
Proof.
  intros R Sd E D I. split; [exact (done_some _ Sd _ _ _ _ _ _ _ _ _ E I)|]. apply In_nth_error in I as (k & N). destruct (msgs_back _ _ _ _ _ _ _ _ N) as (_ & z0 & Ez & A). rewrite Nat.add_0_r in Ez. subst z0. specialize (A false 0). rewrite Nat.add_0_r in A.
  destruct (read3_said _ _ R Sd up i false _ _ _ _ _ _ _ _ E ltac:(discriminate) D A) as (z' & h' & N' & Le & _). pose proof (nth_error_In _ _ N') as I'. destruct (msgs_in _ _ _ _ _ _ _ _ I') as [[_ ->]|[Q _]]; [|discriminate Q]. exists z'. split; [exact I'|]. split; [exact Le|].
  intros Q. assert (L : true = true -> 0 = 0 /\ len (place 0 0 d (heard (rd up) i (xs c1))) = len (full3 c up i)) by (intros _; split; [reflexivity|unfold full3, wrote3; rewrite Q; apply place_length]).
  destruct (msgs_up up true true 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (read_below _ Sd up i _ _ _ E D) (place_sorted _ _ _ _) L N) as (z2 & h2 & N2 & _ & W & _). rewrite (W eq_refl). destruct (ended3 _ _ _ _ _ _ _ N2) as (_ & N3). rewrite N' in N3. now injection N3.
Qed.
Lemma fin_not_gone c up i : In (XFin (wr up) i) (xs c) -> ~ Gone up i c. Proof. intros F [N _]. exact (N F). Qed.
Theorem out_unmet c s : CRun c s -> (forall w, Sound3 w (xs c)) -> Read_out c -> Unmet c.
Proof.
  intros R Sd O up i c1 c2 d f z _ E _ D I. destruct (O _ _ _ _ E) as [F A]. rewrite opposite_twice in F, A. destruct (whole_late _ _ _ _ _ _ _ _ _ R Sd E D I) as (_ & z' & I' & _ & Q). rewrite (Q (eq_trans (fin_said _ _ _ _ _ _ R E F) A)).
  split; [exact I'|]. apply fin_not_gone. rewrite E, xs_app. apply in_or_app. now left.
Qed.
(** A half that no one has declared has nothing to answer for. *)
Theorem undeclared_unmet c : (forall w i, ~ Declared w i c) -> Unmet c.
Proof. intros N up i c1 c2 d f z _ E. destruct (N (rd up) i). unfold Declared. rewrite E. apply in_or_app. right. now left. Qed.

(** ** Under SD 2.1 *)
Lemma unmet_wire c s : CRun c s -> (forall w, Sound3 w (xs c)) -> Unmet c -> Core (Wire c).
Proof.
  intros R Sd U. constructor; try (intros; cbn [Wire] in *; contradiction).
  intros x y Hc Hd [ML M]. apply (conn3_there _ _ R Sd U) in Hc as (up & i & k & z & h & N & W & L & Le & Wh & Br). apply (conn3_there _ _ R Sd U) in Hd as (up' & i' & k' & z' & h' & N' & W' & L' & Le' & Wh' & Br').
  rewrite L, L' in ML. injection ML as <- <-. destruct (msgs_one _ _ _ _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N') as [K _]. specialize (K ltac:(lia)). subst k'. rewrite N in N'. injection N' as Ef <- El <-.
  unfold Agree, Within. split; [intros a b X Y; rewrite (W _ X), (W' _ Y); reflexivity|]. split; [exact Ef|]. split; [exact El|]. split; intros Q.
  - destruct (Wh Q) as [-> F]. split; [exact Le'|]. intros B. destruct (Br' B) as [B1 B2]. exact (F ltac:(congruence) B2).
  - destruct (Wh' Q) as [-> F]. split; [exact Le|]. intros B. destruct (Br B) as [B1 B2]. exact (F ltac:(congruence) B2).
Qed.
(** Declared too soon, and it shows: more came, or the rest was given up. *)
Theorem more_breaks c s up i c1 c2 d f z z' : CRun c s -> (forall w, Sound3 w (xs c)) -> is_req i -> c = c1 ++ CDone (rd up) i :: c2 -> Decodes (rd up) i (xs c) d -> In (f, z, true, true) (msgs up true 0 (place 0 0 d (heard (rd up) i (xs c1)))) ->
  In (f, z', true, false) (msgs up false 0 (full3 c up i)) -> z < z' \/ Gone up i c -> D_message (deeds3 c).
Proof.
  intros R Sd Rq E D I I' Q. destruct (whole_late _ _ _ _ _ _ _ _ _ R Sd E D I) as (Fz & z2 & I2 & Le & _). assert (G : deeds3 c (Got (i, up) f z true)) by exact (T_done c up i c1 c2 d f z true true Rq E D I Fz).
  destruct (Nat.eq_dec z z2) as [->|Ne].
  - destruct Q as [Q|[Nf J]]; [|refine (DM_cut _ (i, up) f z2 z2 _ G Fz); exact (T_cut c up i f z2 Rq J Nf I2)]. refine (DM_short _ (i, up) f z' _ z2 (T_put _ _ _ _ _ _ _ Rq I') G Q).
  - refine (DM_short _ (i, up) f z2 _ z (T_put _ _ _ _ _ _ _ Rq I2) G _). lia.
Qed.
Theorem unmet_needed c s : CRun c s -> (forall w, Sound3 w (xs c)) -> ~ D_message (deeds3 c) -> Unmet c.
Proof.
  intros R Sd Nm up i c1 c2 d f z Rq E _ D I. destruct (whole_late _ _ _ _ _ _ _ _ _ R Sd E D I) as (_ & z' & I' & Le & _). destruct (Nat.eq_dec z z') as [->|Ne].
  - split; [exact I'|]. intros G. apply Nm. exact (more_breaks _ _ _ _ _ _ _ _ _ _ R Sd Rq E D I I' (or_intror G)).
  - destruct Nm. apply (more_breaks _ _ _ _ _ _ _ _ _ _ R Sd Rq E D I I'). left. lia.
Qed.
Theorem unmet_desync t s : WRun t s -> (forall w, Sound3 w (xs (conn t))) -> Unmet (conn t) -> (Desync_plus t <-> Astray t).
Proof.
  intros W Sd U. pose proof (wrun_c _ _ W) as R. assert (Ff : Full_frames (conn t)) by (intros w i x; exact (proj2 (Sd w) i x)). destruct (wire_out _ _ R Ff (unmet_wire _ _ R Sd U)) as [Nm Ns].
  pose proof (sound_sourced _ Sd) as Nu. rewrite (desync_is _ _ W). tauto.
Qed.
(** [Unmet] is that the connection alone shows no desync. *)
Theorem unmet_exact c s : CRun c s -> (forall w, Sound3 w (xs c)) -> (Unmet c <-> ~ D_message (deeds3 c) /\ ~ D_state (deeds3 c) /\ ~ D_unsourced (Took3 c) (Unsent3 c)).
Proof.
  intros R Sd. split; [|intros (Nm & _); exact (unmet_needed _ _ R Sd Nm)]. intros U. assert (Ff : Full_frames c) by (intros w i x; exact (proj2 (Sd w) i x)).
  destruct (wire_out _ _ R Ff (unmet_wire _ _ R Sd U)) as [Nm Ns]. pose proof (sound_sourced _ Sd). tauto.
Qed.
Theorem done_exact t s : WRun t s -> (forall w, Sound3 w (xs (conn t))) -> (~ Desync_plus t <-> ~ Astray t /\ Unmet (conn t)).
Proof.
  intros W Sd. split.
  - intros N. split; [intros A; apply N; apply (desync_is _ _ W); auto|]. apply (unmet_needed _ _ (wrun_c _ _ W) Sd). intros D. apply N. apply (desync_is _ _ W). now left.
  - intros (A & U) D. exact (A (proj1 (unmet_desync _ _ W Sd U) D)).
Qed.
Section Conforming.
Context {ord : bool}.
Variables (v : side -> level) (r : timing) (cfg : config) (t : list wev).
Hypothesis C : Conf21_ ord v r cfg t.
Theorem done21 : ~ Desync_plus t <-> ~ Astray t /\ Unmet (conn t).
Proof. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (done_exact _ _ W Sd). Qed.
Theorem unmet21 : Unmet (conn t) -> (Desync_plus t <-> Astray t).
Proof. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (unmet_desync _ _ W Sd). Qed.
Theorem out21 : Read_out (conn t) -> (Desync_plus t <-> Astray t).
Proof. intros O. apply unmet21. pose proof (conf21_sound _ _ _ _ C) as Sd. destruct C as ((s & W) & _). exact (out_unmet _ _ (wrun_c _ _ W) Sd O). Qed.
Theorem undeclared21 : (forall w i, ~ Declared w i (conn t)) -> (Desync_plus t <-> Astray t).
Proof. intros N. apply unmet21. exact (undeclared_unmet _ N). Qed.
End Conforming.

(** ** What the reader cannot know *)
Lemma snoc_in (e : xev) l a b x : l ++ [e] = a ++ x :: b -> (exists b', b = b' ++ [e] /\ l = a ++ x :: b') \/ (b = [] /\ x = e /\ a = l).
Proof.
  intros E. destruct b as [|y b] using rev_ind; [right; apply app_inj_tail in E as [-> ->]; auto|left]. clear IHb. change (a ++ x :: b ++ [y]) with (a ++ (x :: b) ++ [y]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [-> ->]. eauto.
Qed.
Lemma req_kind i l : is_req i -> crit (kind_after (kind0 i) l) = false.
Proof.
  intros Rq. assert (K : kind0 i = Typed Requested) by (unfold is_req in Rq; unfold kind0, direction_of; now rewrite Rq). rewrite K. assert (Q : kind_after (Typed Requested) l = Typed Requested) by (induction l as [|[x u] l IH]; [reflexivity|exact IH]). now rewrite Q.
Qed.
(** An end may reset a request stream that it writes, whenever it has not. *)
Theorem reset_conf {ord : bool} v r cfg c s w i : Conf_ ord v r cfg c -> CRun c s -> is_req i -> in_range i -> x_live s w = true -> x_reset s w i = false -> Conf_ ord v r cfg (c ++ [CX (XReset w i)]).
Proof.
  intros (_ & C) R Rq Ir L Nr. split; [eexists; exact (CR_step _ _ _ _ R (CS_x _ _ _ (XS_reset _ _ _ L Nr)))|]. intros w'. rewrite own_app. cbn [own filter by_c by_x]. destruct (same_side w w') eqn:Q; [|rewrite app_nil_r; exact (C w')].
  apply same_side_iff in Q as <-. specialize (C w). unfold EndConf_ in *. destruct (cfg w) as [d e]. destruct C as (m & b & (p & q & o & O) & (p' & q' & j & I) & F & E & S). exists m, b. rewrite xs_app. change (xs [CX (XReset w i)]) with [XReset w i].
  assert (O' : forall p q m b t o, Out p q m b w t o -> Out p q m b w (t ++ [XReset w i]) o) by (intros; now apply Ou_else).
  split; [exists p, q, o; now apply O'|]. split; [exists p', q', j; now apply In_else|]. split; [|split].
  - intros t1 t2 id f n txt blk X J. apply snoc_in in X as [(b' & -> & X)|(_ & X & _)]; [|discriminate X]. apply in_app_or in J as [J|[J|[]]]; [|discriminate J]. exact (F _ _ _ _ _ _ _ X J).
  - intros t1 t2 X U. destruct t2 as [|y t2 _] using rev_ind.
    + rewrite app_nil_r in X. subst t1. destruct (E (xs (own w c)) [] (eq_sym (app_nil_r _))) as (p1 & q1 & o1 & O1); [|exists p1, q1, o1; now apply O']. intros sid pairs K. apply (U sid pairs). rewrite heard_app. cbn. now rewrite app_nil_r.
    + rewrite app_assoc in X. apply app_inj_tail in X as [X _]. exact (E _ _ X U).
  - rewrite each_app, S. cbn [app each step_ok_ andb]. rewrite andb_true_r. apply andb_true_iff. split.
    + unfold lane_ok. apply andb_true_iff. split; [apply Z.ltb_lt; unfold in_range in Ir; lia|]. unfold is_req in Rq. now rewrite Rq.
    + unfold said_kind. now rewrite (req_kind _ _ Rq).
Qed.
Lemma decodes_more who i a b d : Decodes who i (xs a) d -> Decodes who i (xs (a ++ b)) d.
Proof. intros D j fs E. destruct (D _ _ E) as (sc & f & I & S). exists sc, f. split; [rewrite xs_app; apply in_or_app; now left|exact S]. Qed.
Lemma not_yet t s w i : XRun t s -> x_reset s w i = false -> ~ In (XReset w i) t. Proof. intros R N I. rewrite (proj2 (flags_run _ _ R w i) I) in N. discriminate N. Qed.
(** The reader [rd up] declares a message, of which the writer has not
    ended the half.  The writer may reset it. *)
Theorem hasty_breaks {ord : bool} v r cfg c1 s up i d f z : let c := c1 ++ [CDone (rd up) i; CX (XReset (wr up) i)] in
  Conf_ ord v r cfg (c1 ++ [CDone (rd up) i]) -> CRun (c1 ++ [CDone (rd up) i]) s -> is_req i -> x_live s (wr up) = true -> x_reset s (wr up) i = false -> ~ In (XFin (wr up) i) (xs c1) ->
  Decodes (rd up) i (xs c1) d -> In (f, z, true, true) (msgs up true 0 (place 0 0 d (heard (rd up) i (xs c1)))) ->
  Conf_ ord v r cfg c /\ ~ Unmet c /\ (forall t, Conf21_ ord v r cfg t -> conn t = c -> Desync_plus t) /\ exists t, Conf21_ ord v r cfg t /\ conn t = c /\ Desync_plus t.
Proof.
  intros c C R Rq L Nr Nf D I. assert (Ec : c = (c1 ++ [CDone (rd up) i]) ++ [CX (XReset (wr up) i)]) by (unfold c; rewrite <- app_assoc; reflexivity).
  assert (Ir : in_range i).
  { apply (ids_ok _ _ _ _ C). destruct (heard (rd up) i (xs c1)) as [|[x u] l] eqn:H; [destruct up; destruct I|]. rewrite xs_app. unfold sids. rewrite flat_map_app. apply in_or_app. left. apply in_flat_map. exists (XRead (rd up) i x u). split; [|now left].
    assert (J : In (x, u) (heard (rd up) i (xs c1))) by (rewrite H; now left). clear - J. unfold heard in J. apply in_flat_map in J as (e & J & K). destruct e; try (destruct K; fail). destruct (same_side who (rd up) && (sid =? i)) eqn:Q; [|destruct K]. destruct K as [[= -> ->]|[]]. apply andb_true_iff in Q as [Q1 Q2]. apply same_side_iff in Q1 as ->. apply Nat.eqb_eq in Q2 as ->. exact J. }
  assert (Cf : Conf_ ord v r cfg c) by (rewrite Ec; exact (reset_conf _ _ _ _ _ _ _ C R Rq Ir L Nr)). pose proof (conf_sound _ _ _ _ Cf) as Sd. pose proof Cf as ((s' & R') & _).
  assert (E : c = c1 ++ CDone (rd up) i :: [CX (XReset (wr up) i)]) by reflexivity. assert (D' : Decodes (rd up) i (xs c) d) by (rewrite E; now apply decodes_more).
  assert (Ex : xs c = xs c1 ++ [XReset (wr up) i]) by (rewrite E, xs_app; reflexivity).
  assert (G : Gone up i c) by (split; rewrite Ex; [intros J; apply in_app_or in J as [J|[J|[]]]; [exact (Nf J)|discriminate J]|apply in_or_app; right; now left]).
  destruct (whole_late _ _ _ _ _ _ _ _ _ R' Sd E D' I) as (_ & z' & I' & _). pose proof (more_breaks _ _ _ _ _ _ _ _ _ _ R' Sd Rq E D' I I' (or_intror G)) as Dm.
  assert (Nc : ~ In (CEnd (rd up) i) c1) by (intros J; exact (Nf (told_fin _ _ _ _ _ _ R' E J))).
  split; [exact Cf|]. split; [intros U; exact (proj2 (U _ _ _ _ _ _ _ Rq E Nc D' I) G)|].
  assert (All : forall t, Conf21_ ord v r cfg t -> conn t = c -> Desync_plus t) by (intros t ((s1 & W) & _) Et; apply (desync_is _ _ W); left; now rewrite Et). split; [exact All|].
  destruct (conf21_onto v r cfg c 1 (fun _ _ => 0) (fun _ => None) Cf) as (t & Ct & Et & _); [intros; lia|intros n j Q; discriminate Q|]. exists t. auto.
Qed.
(** One that is made when all has been read stays good, whatever comes. *)
Theorem read_out_keeps {ord : bool} v r cfg c1 c2 up i d f z : let c := c1 ++ CDone (rd up) i :: c2 in Conf_ ord v r cfg c -> Out_by (rd up) i c1 -> is_req i ->
  Decodes (rd up) i (xs c) d -> In (f, z, true, true) (msgs up true 0 (place 0 0 d (heard (rd up) i (xs c1)))) -> In (f, z, true, false) (msgs up false 0 (full3 c up i)) /\ ~ Gone up i c.
Proof.
  intros c C [F A] Rq D I. rewrite opposite_twice in F, A. pose proof (conf_sound _ _ _ _ C) as Sd. destruct C as ((s & R) & _). assert (E : c = c1 ++ CDone (rd up) i :: c2) by reflexivity.
  destruct (whole_late _ _ _ _ _ _ _ _ _ R Sd E D I) as (_ & z' & I' & _ & Q). rewrite (Q (eq_trans (fin_said _ _ _ _ _ _ R E F) A)). split; [exact I'|]. apply fin_not_gone. rewrite E, xs_app. apply in_or_app. now left.
Qed.

(** ** The connections *)
Definition asked_ : list cev := greet ++ say_q 0 x61 qa ++ get_q 0 x61 qa.
Definition half_ : list cev := asked_ ++ [say_h 0; come 0 5; get_h 0; dec_h 0].
Definition got_all : list cev := asked_ ++ [say_h 0; say_d 0; come 0 10; get_h 0; dec_h 0; get_d 0].
Definition done0 : cev := CDone AtClient 0.
Definition working_ : list cev := half_.
Definition told_end : list cev := got_all ++ [fin_ 0; CEnd AtClient 0].
Definition given_up : list cev := half_ ++ [CX (XReset AtServer 0)].
Definition stopped_ : list cev := half_ ++ [CX (XStop AtClient 0)].
Definition quiet_end : list cev := got_all ++ [fin_ 0; done0].
Definition lucky_end : list cev := got_all ++ [done0; fin_ 0].
Definition cut_end : list cev := got_all ++ [done0; CX (XReset AtServer 0)].
Definition more_end : list cev := half_ ++ [done0; say_d 0; fin_ 0; come 0 5; get_d 0; CEnd AtClient 0].
Definition all_come : list cev := asked_ ++ [say_h 0; say_d 0; fin_ 0; come 0 10; get_h 0; dec_h 0; done0; get_d 0].
Definition these : list (list cev) := [working_; told_end; given_up; stopped_; quiet_end; lucky_end; cut_end; more_end; all_come].
Lemma these_play c : In c these -> plays c.
Proof. intros I. cbn [these In] in I. repeat (destruct I as [<-|I]; [ends_play|]). destruct I. Qed.
Theorem these_conf v r c : In c these -> Conf v r plain c.
Proof.
  intros I. apply plain_conf; [|exact (these_play _ I)|]; cbn [these In] in I.
  - repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]). destruct I.
  - unfold fits. generalize (v AtClient); generalize (v AtServer). intros a b. repeat (destruct I as [<-|I]; [destruct a, b, r; vm_compute; reflexivity|]). destruct I.
Qed.
Definition head0 : nat -> option (list field) := fun j => match j with 0 => Some (fst (fst ans)) | _ => None end.
Ltac there := vm_compute; repeat (first [left; reflexivity|right]).
Ltac absent := let H := fresh in intros H; vm_compute in H; repeat (destruct H as [H|H]; [discriminate H|]); solve [destruct H].
Ltac head_dec := let j := fresh in let fs := fresh in let E := fresh in intros [|j] fs E; [injection E as <-|discriminate E]; exists (sec_ 0 blk_ok), None; split; [there|reflexivity].

(** *** Each of the five without the others *)
Theorem acts_apart : (Started AtClient 0 working_ /\ ~ Declared AtClient 0 working_ /\ ~ Told AtClient 0 working_ /\ ~ Dropped AtClient 0 working_) /\
  (Started AtClient 0 told_end /\ Told AtClient 0 told_end /\ ~ Declared AtClient 0 told_end /\ ~ Dropped AtClient 0 told_end) /\
  (Started AtClient 0 given_up /\ Dropped AtClient 0 given_up /\ ~ Declared AtClient 0 given_up /\ ~ Told AtClient 0 given_up) /\
  (Started AtClient 0 stopped_ /\ Dropped AtClient 0 stopped_ /\ ~ Declared AtClient 0 stopped_ /\ ~ Told AtClient 0 stopped_) /\
  (Declared AtClient 0 lucky_end /\ ~ Told AtClient 0 lucky_end /\ ~ Dropped AtClient 0 lucky_end) /\
  (Declared AtServer 0 hasty_ /\ ~ Started AtServer 0 hasty_ /\ ~ Told AtServer 0 hasty_).
Proof.
  assert (St : forall c, existsb (fun x => message_frame (snd x)) (heard AtClient 0 (xs c)) = true -> Started AtClient 0 c) by (intros c H; apply existsb_exists in H; exact H).
  unfold Declared, Told, Dropped. repeat split; try (apply St; vm_compute; reflexivity); try (there; fail); try (absent; fail); try (intros [H|H]; revert H; absent); try (left; there; fail); try (right; there; fail).
  intros (x & I & _). vm_compute in I. exact I.
Qed.
(** Whatever it is that an application waits for, it may be there or not
    without a word about the end. *)
Theorem enough_apart (E : list (bytes * unit3) -> Prop) : E (heard AtClient 0 (xs got_all)) -> Enough E AtClient 0 told_end /\ Enough E AtClient 0 cut_end /\ Told AtClient 0 told_end /\ ~ Told AtClient 0 cut_end.
Proof. intros H. split; [exact H|]. split; [exact H|]. split; [unfold Told; there|unfold Told; absent]. Qed.

(** *** The conditions are not the same *)
(** *** The conditions are not the same *)
Lemma the_one w0 i0 : forall l a b, l = a ++ CDone w0 i0 :: b -> (forall w i, ~ In (CDone w i) b) -> forall w i c1 c2, l = c1 ++ CDone w i :: c2 -> (exists e, a = c1 ++ CDone w i :: e) \/ (w = w0 /\ i = i0 /\ c1 = a).
Proof.
  intros l a b -> Nb w i c1 c2 E. apply app_eq_app in E as (x & [[A B]|[A B]]).
  - destruct x as [|y x]; cbn in B; [injection B as <- <- _; rewrite app_nil_r in A; auto|]. injection B as <- B. left. eauto.
  - destruct x as [|y x]; cbn in B; [injection B as <- <- _; rewrite app_nil_r in A; auto|]. injection B as <- B. destruct (Nb w i). rewrite B. apply in_or_app. right. now left.
Qed.
Theorem told_strict v r : Conf v r plain quiet_end /\ Read_out quiet_end /\ ~ Prompted quiet_end.
Proof.
  assert (C : Conf v r plain quiet_end) by (apply these_conf; cbn; tauto). split; [exact C|]. split.
  - pose proof (conf_sound _ _ _ _ C) as Sd. destruct C as ((s & R) & _). intros w i c1 c2 E.
    destruct (the_one AtClient 0 quiet_end (got_all ++ [fin_ 0]) [] eq_refl (fun _ _ X => X) _ _ _ _ E) as [(e & A)|(-> & -> & ->)].
    + apply (told_before _ _ _ _ _ _ R Sd E). assert (P : Prompted (got_all ++ [fin_ 0])) by (apply promptb_right; vm_compute; reflexivity). exact (P _ _ _ _ A).
    + split; vm_compute; [tauto|reflexivity].
  - intros P. specialize (P AtClient 0 (got_all ++ [fin_ 0]) [] eq_refl). revert P. absent.
Qed.
Lemma d_first d c : Decodes AtClient 0 (xs c) d -> (forall s fs f, In (XDec AtClient (Deliver s fs f) 0) (xs c) -> fs = fst (fst ans)) -> d 0 = None \/ d 0 = Some (fst (fst ans)).
Proof. intros D H. destruct (d 0) as [fs|] eqn:E; [right|now left]. destruct (D _ _ E) as (s & f & I & _). now rewrite (H _ _ _ I). Qed.
Ltac only_dec := let I := fresh in intros ? ? ? I; vm_compute in I; repeat (destruct I as [I|I]; [first [discriminate I|injection I as _ <- _; reflexivity]|]); destruct I.
Theorem out_strict v r : Conf v r plain lucky_end /\ Unmet lucky_end /\ ~ Read_out lucky_end.
Proof.
  assert (C : Conf v r plain lucky_end) by (apply these_conf; cbn; tauto). split; [exact C|]. split.
  - intros up i c1 c2 d f z Rq E N D I.
    assert (Nb : forall w i, ~ In (CDone w i) [fin_ 0]) by (intros w j [X|[]]; discriminate X).
    destruct (the_one AtClient 0 lucky_end got_all [fin_ 0] eq_refl Nb _ _ _ _ E) as [(e & A)|(W & -> & ->)].
    + destruct N. assert (P : Prompted got_all) by (apply promptb_right; vm_compute; reflexivity). exact (P _ _ _ _ A).
    + destruct up; [discriminate W|]. split; [|apply fin_not_gone; there].
      destruct (d_first d _ D ltac:(only_dec)) as [Q|Q]; [exfalso|]; vm_compute in I; rewrite Q in I; cbn in I; [exact I|]. vm_compute in I. destruct I as [I|[]]. injection I as <- <-. there.
  - intros O. destruct (O AtClient 0 got_all [fin_ 0] eq_refl) as [F _]. revert F. absent.
Qed.
Lemma gone_or_more c s c1 c2 d z z' : CRun c s -> (forall w, Sound3 w (xs c)) -> c = c1 ++ done0 :: c2 -> Decodes AtClient 0 (xs c) d -> In (0, z, true, true) (msgs false true 0 (place 0 0 d (heard AtClient 0 (xs c1)))) ->
  In (0, z', true, false) (msgs false false 0 (full3 c false 0)) -> z < z' \/ Gone false 0 c -> ~ Unmet c.
Proof.
  intros R Sd E D I I' Q U. assert (Nc : ~ In (CEnd AtClient 0) c1 \/ Out_by AtClient 0 c1) by (destruct (noticed_dec AtClient 0 c1) as [J|J]; [right; exact (told_before _ _ _ _ _ _ R Sd E J)|now left]).
  assert (J : In (0, z, true, false) (msgs false false 0 (full3 c false 0)) /\ ~ Gone false 0 c).
  { destruct Nc as [Nc|[F A]]; [exact (U false 0 c1 c2 d 0 z eq_refl E Nc D I)|]. destruct (whole_late c s false 0 c1 c2 d 0 z R Sd E D I) as (_ & z2 & I2 & _ & Z). cbn [opposite] in F, A. rewrite (Z (eq_trans (fin_said _ _ _ _ _ _ R E F) A)). split; [exact I2|]. apply fin_not_gone. rewrite E, xs_app. apply in_or_app. now left. }
  destruct J as [J Ng]. destruct Q as [Q|Q]; [|exact (Ng Q)]. destruct (whole_late c s false 0 c1 c2 d 0 z R Sd E D I) as (Fz & _).
  apply In_nth_error in J as (k & J). apply In_nth_error in I' as (k' & I'). destruct (msgs_one false false 0 _ 0 _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) J I') as [One _]. specialize (One ltac:(lia)). subst k'. rewrite J in I'. injection I' as I'. lia.
Qed.
(** None of the three is enough: to have the whole content, to have begun,
    or that all octets have come and the half is over. *)
Theorem without_it v r c : c = cut_end \/ c = more_end \/ c = all_come -> Conf v r plain c /\ ~ Unmet c /\ (forall ord cfg t, Conf21_ ord v r cfg t -> conn t = c -> Desync_plus t).
Proof.
  intros H. assert (C : Conf v r plain c) by (apply these_conf; destruct H as [->|[->| ->]]; cbn; tauto). split; [exact C|]. pose proof (conf_sound _ _ _ _ C) as Sd. pose proof C as ((s & R) & _).
  assert (X : D_message (deeds3 c) /\ ~ Unmet c).
  { assert (D0 : Decodes AtClient 0 (xs c) head0) by (destruct H as [->|[->| ->]]; head_dec).
    assert (K : exists c1 c2 z z', c = c1 ++ done0 :: c2 /\ In (0, z, true, true) (msgs false true 0 (place 0 0 head0 (heard AtClient 0 (xs c1)))) /\ In (0, z', true, false) (msgs false false 0 (full3 c false 0)) /\ (z < z' \/ Gone false 0 c) /\ ~ In (CEnd AtClient 0) c1).
    { destruct H as [->|[->| ->]].
      - exists got_all, [CX (XReset AtServer 0)], 10, 10. split; [reflexivity|]. split; [there|]. split; [there|]. split; [right; split; [absent|there]|absent].
      - exists half_, [say_d 0; fin_ 0; come 0 5; get_d 0; CEnd AtClient 0], 5, 10. split; [reflexivity|]. split; [there|]. split; [there|]. split; [left; lia|absent].
      - exists (asked_ ++ [say_h 0; say_d 0; fin_ 0; come 0 10; get_h 0; dec_h 0]), [get_d 0], 5, 10. split; [reflexivity|]. split; [there|]. split; [there|]. split; [left; lia|absent]. }
    destruct K as (c1 & c2 & z & z' & E & I & I' & Q & Nc). pose proof (more_breaks c s false 0 c1 c2 head0 0 z z' R Sd eq_refl E D0 I I' Q) as Dm. split; [exact Dm|].
    exact (gone_or_more c s c1 c2 head0 z z' R Sd E D0 I I' Q). }
  destruct X as [Dm Nu]. split; [exact Nu|]. intros ord cfg t ((s1 & W) & _) Et. apply (desync_is _ _ W). left. now rewrite Et.
Qed.
(** What [Read_out] and the octets being there have between them: in
    [all_come] the half is over and every octet has come when the client
    declares, and it has not read the last frame. *)
Theorem come_not_read : exists c1 c2, all_come = c1 ++ done0 :: c2 /\ In (XFin AtServer 0) (xs c1) /\ x_come (state_ c1) AtServer 0 = len (x_txt (state_ c1) AtServer 0) /\ ~ Out_by AtClient 0 c1.
Proof.
  exists (asked_ ++ [say_h 0; say_d 0; fin_ 0; come 0 10; get_h 0; dec_h 0]), [get_d 0]. split; [reflexivity|]. split; [there|]. split; [vm_compute; reflexivity|]. intros [_ A]. vm_compute in A. discriminate A.
Qed.
