(** * FS-S10-D: SD 2.2 for the nine pairs of versions, and against SD 2.1
      (S10-D06, S10-D07)

    [FSFinal] for HTTP/1.1, HTTP/2 and HTTP/3 on either side.

    - [sideF_of]: what is read off a connection of each version;
      [lawfulF_of], [wider_of];
    - [final_exact], [final_is], [final_source], [final_more],
      [final_stays], [final_all]: for each of the nine;
    - [one_split]: one connection: SD 2.1 has a desync exactly where SD 2.2
      has, or an [Edge_of] (HTTP/1.1, an end past what was written), or an
      [Ahead_of] (HTTP/3, a request that was there but not begun);
    - [final_split]: the same through an intermediary, with [Some_edge] and
      [Some_ahead] apart.  It has one more term on the side of SD 2.1,
      [Newly_]: SD 2.2 finds wrong takings for a request of the client that
      SD 2.1 did not see yet.  [newly_h3]: only with HTTP/3 to the client;
      [final_target]: without that, SD 2.1 is SD 2.2 or [Some_edge] or
      [Some_ahead]; [newly_used]: and so it is once an octet of the answer
      is used;
    - [ahead_why]: what [Ahead_drawn] releases: the answer was taken from a
      response for a request that is on record as sent for the right one, or,
      if not every source is on record, for one that is not;
    - [final_headed]: where every client begins each of its streams with a
      frame of a message, [Some_ahead] and [Newly_] are empty;
    - [final_rc]: without HTTP/3, it is the candidate of [FSJoin];
    - [Final_viol], [Final_pending], [Final_safe]: a desync; none, but some
      end is open; neither.  [Bounds_safe]: with what a report has to say
      besides ([FSJoinAsk.Audited]); [final_attributed]: with the sources on
      record as well, what the client uses is of its own request.
    - [final_bounds]: with the standard rule for reading, what is left to
      check of the bounds is that no end was made for want of the method.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFXInst HFXOctets QARead QABound HFH2Control HFXH2Free TRHop TRCommon TROrigin TRGate TRDesync TRDesyncVia TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks FSEnd FSEnd21 FSCandSide FSCandState FSJoin FSJoinState FSJoinAsk FSJoinGap FSH3Side FSFinal.
From FvHttp Require TRMade1 TRMade2 TRMade3 HFXH3Free HFXH3End HXMade3 HFH3Control.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The octets that were made are finitely many *)
Lemma few1 r cc sc t : g_run (engine1 r cc sc) t -> exists l, forall x p, Is_made (g_side (engine1 r cc sc) t) x p -> In (x, p) l.
Proof. intros (b & R). exists (map (pair tt) (seq 0 (len (TRMade1.labels t)))). intros [] p M. apply (made1 _ _ _ _ _ tt p R) in M. apply in_map, in_seq. split; [apply Nat.le_0_l|exact M]. Qed.
Lemma few2 t : g_run engine2 t -> exists l, forall x p, Is_made (g_side engine2 t) x p -> In (x, p) l.
Proof.
  intros (s & R). exists (map (pair tt) (seq 0 (TRMade2.at2 (TRMade2.conn t)))). intros [] p M. apply (made2 _ _ tt p R) in M as (k & i & t1 & txt & x & t2 & kd & -> & _ & L). apply in_map, in_seq.
  rewrite TRMade2.conn_app, TRMade2.at2_app. change (TRMade2.conn (TRMade2.RSay k (ISay Server txt x) :: t2)) with ([ISay Server txt x] ++ TRMade2.conn t2). rewrite TRMade2.at2_app.
  assert (L1 : TRMade2.at2 [ISay Server txt x] = len txt) by (unfold TRMade2.at2; cbn; now rewrite app_nil_r). rewrite L1. lia.
Qed.
Section Few3.
Import HFXH3Free HXMade3 TRMade3 HFXH3End.
Lemma few3 t : g_run engine3 t -> exists l, forall x p, Is_made (g_side engine3 t) x p -> In (x, p) l.
Proof.
  intros (s & R). exists (flat_map (fun e => match e with MPut _ (CX (XSay HFH3Control.AtServer i _ _ _)) => map (pair i) (seq 0 (at_octet i (under (inner t)))) | _ => [] end) (inner t)).
  intros i p M. apply (made3 _ _ i p R) in M as (k & m1 & txt & u & fs & m2 & E & L). apply in_flat_map. exists (MPut k (CX (XSay HFH3Control.AtServer i txt u fs))). split; [rewrite E; apply in_or_app; right; now left|].
  apply in_map, in_seq. rewrite E, under_app, at_octet_app. change (under (MPut k (CX (XSay HFH3Control.AtServer i txt u fs)) :: m2)) with ([CX (XSay HFH3Control.AtServer i txt u fs)] ++ under m2). rewrite at_octet_app. unfold at_octet at 2. rewrite octets_say. cbn in *. lia.
Qed.
End Few3.

(** ** The three versions *)
Section Three.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation E := (engine_of r cc sc).
Definition sideF_of (v : version) : list (g_ev (E v)) -> side (g_L (E v)) (g_X (E v)) := match v with Http1 => side22 r cc sc | Http2 => g_side engine2 | Http3 => side3o end.
Definition engineF_of (v : version) : engine := with_side (E v) (sideF_of v).
Theorem lawfulF_of v : Lawful (engineF_of v).
Proof. destruct v; [exact (lawful22 _ _ _ So)|exact lawful2|exact lawful3o]. Qed.
Lemma like_wider g s : (forall t, Like (g_side g t) (s t)) -> (forall t, g_run g t -> exists l, forall x p, Is_made (g_side g t) x p -> In (x, p) l) -> Wider g s.
Proof.
  intros K Few. constructor; [| | | | | |exact Few]; intros.
  - now apply (lk_asked _ _ (K _)).
  - now apply (lk_for _ _ (K _)).
  - now apply (lk_none _ _ (K _)).
  - symmetry. apply (lk_takes _ _ (K _)).
  - now apply (like_is_made _ _ _ _ (K _)).
  - now apply (like_is_made _ _ _ _ (K _)).
Qed.
Theorem wider_of v : Wider (E v) (sideF_of v).
Proof.
  destruct v.
  - apply like_wider; [exact (like_of r cc sc Http1)|apply few1].
  - apply like_wider; [exact (like_of r cc sc Http2)|apply few2].
  - constructor; cbn [engine_of engine3 sideF_of g_ev g_L g_X g_side g_run side3 side3o s_deeds s_for s_none s_takes].
    + intros t q j H. now apply K_wire.
    + intros t i p q (j & F & ->). exists j. split; [now apply for_wider|reflexivity].
    + intros t i p. apply none_narrower.
    + reflexivity.
    + intros t i p (s & R). apply (made3o _ _ _ _ R).
    + intros t i p (s & R). apply (made3o _ _ _ _ R).
    + apply few3.
Qed.
(** What was there but not begun when the response was made for it. *)
Definition Ahead_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http3 => Ahead | _ => fun _ => False end.
Theorem one_split v t : g_run (E v) t -> g_good (E v) t -> (Desync_on (g_side (E v) t) <-> Desync_on (sideF_of v t) \/ Edge_of r cc sc v t \/ Ahead_of v t).
Proof.
  destruct v; cbn [engine_of sideF_of Edge_of Ahead_of].
  - intros (b & R) _. rewrite (old_new _ _ _ So _ _ R). cbn. tauto.
  - cbn. tauto.
  - intros (s & R) G. cbn [engine3 g_side]. rewrite (split3o _ _ R G). tauto.
Qed.
End Three.

(** ** The nine pairs *)
Section Pairs.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Variables vd vu : version.
Local Abbreviation A := (engine_of rd cd sd vd).
Local Abbreviation B := (engine_of ru cu su vu).
Local Abbreviation sA := (sideF_of rd cd sd vd).
Local Abbreviation sB := (sideF_of ru cu su vu).
Local Abbreviation La := (lawful_of rd cd sd Sd vd).
Local Abbreviation Lb := (lawful_of ru cu su Su vu).
Local Abbreviation La2 := (lawfulF_of rd cd sd Sd vd).
Local Abbreviation Lb2 := (lawfulF_of ru cu su Su vu).
Local Abbreviation Wa := (wider_of rd cd sd vd).
Local Abbreviation Wb := (wider_of ru cu su vu).
Definition Final_facts : list (jev A B) -> _ := FL_facts A B sA sB.
Definition Final_desync : list (jev A B) -> Prop := FL_desync A B sA sB.
Definition Early_ : list (jev A B) -> nat -> nat -> Prop := Early A B sA sB.
Theorem final_exact t : JRun A B t -> Goods A B t -> (Core (Final_facts t) <-> ~ Final_desync t).
Proof. exact (finalg_exact _ _ _ _ La Lb La2 Lb2 Wa t). Qed.
Theorem final_is t : JRun A B t -> Goods A B t -> (Final_desync t <-> Desync_on (sA (dn A B t)) \/ (exists c, Desync_on (sB (ups A B c t))) \/
  Misdrawn (sA (dn A B t)) (fun c => sB (ups A B c t)) (snt_ A B t) (drew_ A B t) \/ exists c j, Early_ t c j).
Proof. exact (finalg_is _ _ _ _ La Lb La2 Lb2 Wa t). Qed.
Theorem final_source t x p n : JRun A B t -> Goods A B t -> On_record A B t -> ~ Final_desync t -> s_takes (sA (dn A B t)) x p n -> exists l, Rec_of A B t x p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (sB (ups A B c t)) y p' q' /\ s_deeds (sB (ups A B c t)) (Asked q' j) /\ Is_asked (g_side B (ups A B c t)) j /\ snt_ A B t c j (ClientRequest n).
Proof. exact (finalg_source _ _ _ _ La Lb La2 Lb2 Wa t x p n). Qed.
Theorem final_more t t' : JRun A B (t ++ t') -> forall f, Final_facts t f -> Final_facts (t ++ t') f.
Proof. exact (finalg_more _ _ _ _ La Lb La2 Lb2 t t'). Qed.
Theorem final_stays t t' : JRun A B (t ++ t') -> Goods A B (t ++ t') -> Final_desync t -> Final_desync (t ++ t').
Proof. exact (finalg_stays _ _ _ _ La Lb La2 Lb2 Wa t t'). Qed.
Theorem final_all m : (forall m1 m2, m = m1 ++ m2 -> g_base_run A (bdn A B m1) /\ forall c, g_base_run B (bups A B c m1)) -> exists t, JRun A B t /\ g_conn A (dn A B t) = bdn A B m /\ forall c, g_conn B (ups A B c t) = bups A B c m.
Proof. exact (link_all _ _ La Lb m). Qed.

(** *** Against SD 2.1 *)
Local Abbreviation Some_edge := (Some_edge rd ru cd sd cu su vd vu).
Definition Drawn_ahead : list (jev A B) -> Prop := Ahead_drawn A B sB.
Definition Some_ahead (t : list (jev A B)) : Prop := Ahead_of rd cd sd vd (dn A B t) \/ (exists c, Ahead_of ru cu su vu (ups A B c t)) \/ Drawn_ahead t.
Definition Newly_ : list (jev A B) -> Prop := Newly A B sA sB.
Theorem final_split t : JRun A B t -> Goods A B t -> (Link_desync A B t \/ Newly_ t <-> Final_desync t \/ Some_edge t \/ Some_ahead t).
Proof.
  intros R G. pose proof (finalg_split _ _ _ _ La Lb La2 Lb2 Wa Wb _ _ (one_split _ _ _ Sd vd) (one_split _ _ _ Su vu) t R G) as Q. unfold Newly_, Final_desync, FSJoin.Some_edge, Some_ahead, Drawn_ahead. rewrite Q. split.
  - intros [X|[[X|X]|[(c & [X|X])|X]]]; eauto 7.
  - intros [X|[[X|(c & X)]|[X|[(c & X)|X]]]]; eauto 7.
Qed.
Theorem newly_h3 t : JRun A B t -> Goods A B t -> vd <> Http3 -> ~ Newly_ t.
Proof.
  intros R G N (x & p & q & i & c & y & p' & Z & F & _). assert (K : Like (g_side A (dn A B t)) (sA (dn A B t))) by (destruct vd; [exact (like_of rd cd sd Http1 _)|apply like_refl|congruence]).
  apply (lk_for _ _ K) in F. exact (f_not _ (fair_dn _ _ La t R G) _ _ _ F Z).
Qed.
Corollary newly_found_ t : JRun A B t -> Goods A B t -> Newly_ t -> Final_desync t.
Proof. exact (newly_found _ _ _ _ La Lb La2 Lb2 Wa t). Qed.
Corollary final_target t : JRun A B t -> Goods A B t -> ~ Newly_ t -> (Link_desync A B t <-> Final_desync t \/ Some_edge t \/ Some_ahead t).
Proof. intros R G N. rewrite <- (final_split t R G). tauto. Qed.
(** So nothing else that SD 2.1 finds is lost. *)
Corollary final_kept t : JRun A B t -> Goods A B t -> Link_desync A B t -> ~ Some_edge t -> ~ Some_ahead t -> Final_desync t.
Proof. intros R G L N1 N2. pose proof (proj1 (final_split t R G) (or_introl L)). tauto. Qed.
(** What SD 2.2 finds besides is of an answer that nobody has used. *)
Theorem newly_used t : JRun A B t -> Goods A B t -> Newly_ t -> exists x p q i c y p', s_none (g_side A (dn A B t)) x p /\ s_for (sA (dn A B t)) x p q /\ s_deeds (sA (dn A B t)) (Asked q i) /\ drew_ A B t x p c y p' /\
  forall n, s_takes (g_side A (dn A B t)) x p n -> Link_desync A B t.
Proof.
  intros R G (x & p & q & i & c & y & p' & Z & F & Aq & Dr & _). exists x, p, q, i, c, y, p'. repeat (split; [assumption|]). intros n T. apply (link_is _ _ La Lb t R G). left. exact (none_used _ _ _ _ (fair_dn _ _ La t R G) T Z).
Qed.
Theorem ahead_why t : JRun A B t -> Goods A B t -> Drawn_ahead t -> ~ Final_desync t -> exists x p q i c y p' q' j, s_for (sA (dn A B t)) x p q /\ s_deeds (sA (dn A B t)) (Asked q i) /\ drew_ A B t x p c y p' /\ s_for (sB (ups A B c t)) y p' q' /\ s_deeds (sB (ups A B c t)) (Asked q' j) /\
  (snt_ A B t c j (ClientRequest i) \/ Sent_as A B t c j None /\ ~ On_record A B t).
Proof.
  intros R G (x & p & q & i & c & y & p' & q' & F & Aq & Dr & _ & F') N. apply (wd_for _ _ Wa) in F. apply (wd_asked _ _ Wa) in Aq.
  destruct (f_req _ (fairf_up _ _ sB Lb Lb2 t R G c) _ _ _ F') as (j & A' & _). exists x, p, q, i, c, y, p', q', j. repeat (split; [assumption|]).
  destruct (g_asked_dec _ Lb _ j (jrun_up _ _ Lb t c R)) as [Y|Y].
  2: { exfalso. apply N. apply (final_is t R G). right. right. right. exists c, j. refine (unbegun_early _ _ _ _ La Lb La2 Lb2 Wa t x p c y p' q' j R G Dr (ex_intro _ q F) _ F' A' Y).
    intros X. apply N, (final_is t R G). right. left. exists c. apply (side_desync _ (fairf_up _ _ sB Lb Lb2 t R G c)). now right. }
  destruct (sent_there _ _ Lb _ _ _ R Y) as ([o|] & S); [|right; split; [exact S|intros [_ O]; exact (O _ _ S)]]. left.
  assert (Q : o = ClientRequest i \/ o <> ClientRequest i) by (destruct o as [|k]; [right; discriminate|destruct (Nat.eq_dec k i) as [->|X]; [now left|right; congruence]]). destruct Q as [->|Q]; [exact S|destruct N].
  apply (final_is t R G). right. right. left. exists x, p, q, i, c, y, p'. repeat (split; [assumption|]). right. exists q', j, o. auto.
Qed.

(** *** Without HTTP/3, the candidate of before *)
Theorem final_rc t : vd <> Http3 -> vu <> Http3 -> JRun A B t -> Goods A B t -> (Final_desync t <-> Link_desync _ _ (to22 rd ru cd sd cu su vd vu t)).
Proof.
  intros Nd Nu R G. assert (Ea : sA = side22_of rd cd sd vd) by (destruct vd; [reflexivity|reflexivity|congruence]). assert (Eb : sB = side22_of ru cu su vu) by (destruct vu; [reflexivity|reflexivity|congruence]).
  rewrite (final_is t R G), (join_is rd ru cd sd cu su Sd Su vd vu _ (proj1 (to22_run rd ru cd sd cu su vd vu t) R) (proj1 (to22_goods rd ru cd sd cu su vd vu t) G)).
  rewrite Ea, Eb. set (u := to22 rd ru cd sd cu su vd vu t).
  assert (M : Misdrawn (g_side A (dn A B t)) (fun c => g_side B (ups A B c t)) (snt_ A B t) (drew_ A B t) <-> Misdrawn (g_side (engine22_of rd cd sd vd) (dn _ _ u)) (fun c => g_side (engine22_of ru cu su vu) (ups _ _ c u)) (snt_ _ _ u) (drew_ _ _ u)) by exact (cast_mis A B _ _ (like_of rd cd sd vd) (like_of ru cu su vu) t).
  rewrite <- M. clear M. assert (Y : Desync_on (g_side (engine22_of rd cd sd vd) (dn _ _ u)) <-> Desync_on (side22_of rd cd sd vd (dn A B t))) by (unfold u; rewrite to22_dn; reflexivity). rewrite Y. clear Y.
  assert (M0 : Misdrawn (side22_of rd cd sd vd (dn A B t)) (fun c => side22_of ru cu su vu (ups A B c t)) (snt_ A B t) (drew_ A B t) <-> Misdrawn (g_side A (dn A B t)) (fun c => g_side B (ups A B c t)) (snt_ A B t) (drew_ A B t)).
  { pose proof (fun w => like_of rd cd sd vd w) as Ka. pose proof (fun w => like_of ru cu su vu w) as Kb. unfold Misdrawn. split; intros (x & p & q & i & c & y & p' & F & Aq & Dr & H); exists x, p, q, i, c, y, p'; (split; [now apply (lk_for _ _ (Ka _))|]); (split; [now apply (lk_asked _ _ (Ka _))|]); (split; [exact Dr|]);
      (destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [left; now apply (lk_none _ _ (Kb _))|right; exists q', j, o; split; [now apply (lk_for _ _ (Kb _))|]; split; [now apply (lk_asked _ _ (Kb _))|auto]]). }
  rewrite M0. assert (Ne : ~ exists c j, Early_ t c j).
  { intros (c & j & t1 & e & ds & t2 & _ & ? & ? & ? & ? & ? & q' & _ & _ & _ & _ & _ & X & N). apply N. exists q'. rewrite Eb in X. now apply (lk_asked _ _ (like_of ru cu su vu _)). }
  assert (Q : (exists c, Desync_on (side22_of ru cu su vu (ups A B c t))) <-> exists c, Desync_on (g_side (engine22_of ru cu su vu) (ups _ _ c u))) by (unfold u; split; intros (c & X); exists c; [rewrite to22_ups; exact X|rewrite to22_ups in X; exact X]).
  rewrite Q. tauto.
Qed.

(** *** Where every client begins with a message *)
Definition Headed_of (v : version) r c s : list (g_ev (engine_of r c s v)) -> Prop := match v with Http3 => fun t => Headfirst (TRMade3.conn t) | _ => fun _ => True end.
Lemma headed_same v r c s w x p q : g_run (engine_of r c s v) w -> g_good (engine_of r c s v) w -> Solid r -> Headed_of v r c s w -> s_for (sideF_of r c s v w) x p q -> ~ s_none (g_side (engine_of r c s v) w) x p.
Proof.
  intros R G Sr H F Z. pose proof (g_fair _ (lawful_of r c s Sr v) w R G) as Fa. destruct v.
  - exact (f_not _ Fa _ _ _ (proj2 (lk_for _ _ (like_of r c s Http1 w) _ _ _) F) Z).
  - exact (f_not _ Fa _ _ _ F Z).
  - destruct R as (b & R), F as (j & F & _). exact (proj2 (headfirst_same _ _ _ _ _ R H F) Z).
Qed.
Theorem final_headed t : JRun A B t -> Goods A B t -> Headed_of vd rd cd sd (dn A B t) -> (forall c, Headed_of vu ru cu su (ups A B c t)) -> ~ Newly_ t /\ ~ Some_ahead t /\ (Link_desync A B t <-> Final_desync t \/ Some_edge t).
Proof.
  intros R G Hd Hu. pose proof (jrun_dn _ _ La t R) as Rd. pose proof (fun c => jrun_up _ _ Lb t c R) as Rp.
  assert (N1 : ~ Newly_ t) by (intros (x & p & q & i & c & y & p' & Z & F & _); exact (headed_same _ _ _ _ _ _ _ _ Rd (proj1 G) Sd Hd F Z)).
  assert (K : forall v r c s w, g_run (engine_of r c s v) w -> Headed_of v r c s w -> ~ Ahead_of r c s v w) by (intros [| |] r c s w Rw Hw; [intros []|intros []|destruct Rw as (b & Rw); exact (headfirst_none _ _ Rw Hw)]).
  assert (N2 : ~ Some_ahead t).
  { intros [X|[(c & X)|(x & p & q & i & c & y & p' & q' & _ & _ & _ & Z & F)]]; [exact (K _ _ _ _ _ Rd Hd X)|exact (K _ _ _ _ _ (Rp c) (Hu c) X)|exact (headed_same _ _ _ _ _ _ _ _ (Rp c) (proj2 G c) Su (Hu c) F Z)]. }
  split; [exact N1|]. split; [exact N2|]. rewrite (final_target t R G N1). tauto.
Qed.

(** ** A desync, none, or not settled *)
Definition Final_open (t : list (jev A B)) : Prop := Unsettled_of vd rd cd sd (dn A B t) \/ exists c, Unsettled_of vu ru cu su (ups A B c t).
Definition Final_viol : list (jev A B) -> Prop := Final_desync.
Definition Final_pending (t : list (jev A B)) : Prop := ~ Final_viol t /\ Final_open t.
Definition Final_safe (t : list (jev A B)) : Prop := ~ Final_viol t /\ ~ Final_open t.
Theorem final_apart t : ~ (Final_viol t /\ Final_pending t) /\ ~ (Final_viol t /\ Final_safe t) /\ ~ (Final_pending t /\ Final_safe t).
Proof. unfold Final_pending, Final_safe. tauto. Qed.
Theorem final_some t : ~ ~ (Final_viol t \/ Final_pending t \/ Final_safe t).
Proof. unfold Final_pending, Final_safe. tauto. Qed.
Theorem final_safe_is t : JRun A B t -> Goods A B t -> (Final_safe t <-> Core (Final_facts t) /\ ~ Final_open t).
Proof. intros R G. unfold Final_safe, Final_viol. now rewrite (final_exact t R G). Qed.
Theorem final_settled t : JRun A B t -> Settles_of vd rd cd sd (dn A B t) -> (forall c, Settles_of vu ru cu su (ups A B c t)) -> ~ Final_open t.
Proof. intros R Qd Qu [X|(c & X)]; [exact (settles_of _ _ _ _ _ (jrun_dn _ _ La t R) Qd X)|exact (settles_of _ _ _ _ _ (jrun_up _ _ Lb t c R) (Qu c) X)]. Qed.

(** *** What a report may say *)
(** The ends are right as well: nothing that the rule of the ends passes
    over is there. *)
Definition Audited_of (v : version) r c s : list (g_ev (engine_of r c s v)) -> Prop := match v with Http1 => fun t => Audited (TRMade1.conn t) | _ => fun _ => True end.
Definition Bounds_safe (t : list (jev A B)) : Prop := Final_safe t /\ Audited_of vd rd cd sd (dn A B t) /\ forall c, Audited_of vu ru cu su (ups A B c t).
(** And every source is on record. *)
Definition Attributed (t : list (jev A B)) : Prop := Bounds_safe t /\ On_record A B t.
Theorem final_attributed t x p n : JRun A B t -> Goods A B t -> Attributed t -> s_takes (sA (dn A B t)) x p n -> exists l, Rec_of A B t x p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (sB (ups A B c t)) y p' q' /\ s_deeds (sB (ups A B c t)) (Asked q' j) /\ Is_asked (g_side B (ups A B c t)) j /\ snt_ A B t c j (ClientRequest n).
Proof. intros R G [[[N _] _] O]. exact (final_source t x p n R G O N). Qed.
End Pairs.

(** ** With the standard rule for reading *)
(** What is left to say of the bounds over HTTP/1.1 is that no end was made
    of a response whose method is not known. *)
Section Std.
Variables (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg) (vd vu : version).
Local Abbreviation A := (engine_of (std sd) cd sd vd).
Local Abbreviation B := (engine_of (std su) cu su vu).
Definition Unknown_method (v : version) r c s : list (g_ev (engine_of r c s v)) -> Prop := match v with Http1 => fun t => Method_open (TRMade1.conn t) | _ => fun _ => False end.
Lemma audited_of v c d t : g_run (engine_of (std d) c d v) t -> (Audited_of v (std d) c d t <-> ~ Unknown_method v (std d) c d t).
Proof. destruct v; [|cbn; tauto|cbn; tauto]. intros (x & Rx). exact (run_audited c d _ x (proj1 (run_std c d _ _) (TRMade1.rrun_x _ _ _ _ _ Rx))). Qed.
Theorem final_bounds t : JRun A B t -> (Bounds_safe (std sd) (std su) cd sd cu su vd vu t <-> Final_safe (std sd) (std su) cd sd cu su vd vu t /\ ~ Unknown_method vd (std sd) cd sd (dn A B t) /\ forall c, ~ Unknown_method vu (std su) cu su (ups A B c t)).
Proof.
  intros R. unfold Bounds_safe. rewrite (audited_of vd cd sd _ (jrun_dn _ _ (lawful_of (std sd) cd sd (solid_std sd) vd) _ R)).
  assert (Q : (forall c, Audited_of vu (std su) cu su (ups A B c t)) <-> forall c, ~ Unknown_method vu (std su) cu su (ups A B c t)) by (split; intros H c; apply (audited_of vu cu su _ (jrun_up _ _ (lawful_of (std su) cu su (solid_std su) vu) _ c R)), H). rewrite Q. reflexivity.
Qed.
End Std.
