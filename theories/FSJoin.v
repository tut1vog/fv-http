(** * FS-S10-C: SD 2.2 through an intermediary: the same executions, and
      what the new ends change (S10-C01 to S10-C05)

    [TRLink] composes any two kinds of connection that are [Lawful].  The
    candidate has another [side] for HTTP/1.1 ([FSCandSide.side22]) and
    nothing else.  So the theorems of [TRLink] are had again by instance.
    What has to be shown is that the executions are the same, for [JRun]
    looks at the side as well.

    - [with_side g s]: the kind [g], read off by [s] instead;
      [Like]: the two sides differ in what is said of the ends alone;
    - [cast]: an execution with the old sides as one with the new.
      [cast_run]: it is one exactly where the other is, and
      [cast_back]: every one is had so;
    - [cast_split]: if on each connection the old desync is the new one or
      an [Edge], so it is for the whole.  [cast_mis]: what was taken from
      what is judged alike by both;
    - [engine22_of]: the three versions.  [pure_same]: HTTP/2 and HTTP/3
      are the very same kinds, so a pair of these has nothing to move;
    - [join_exact]: for each of the nine pairs the core holds exactly where
      there is no desync; [join_is], [join_source], [join_stays],
      [join_more], [join_all];
    - [join_old_new], [join_withdrawn], [join_no_more], [join_finished]:
      the candidate against SD 2.1, of each of the nine.
    Nothing is asked of what a response was made for, of the method, or of
    a server that answers an idle connection.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFXInst HFXOctets QARead QABound TRCommon TROrigin TRGate TRCross TRDesync TRDesyncVia TRUnits TRSpots TRRelay TRTalk TRLink TRLinks FSEnd FSEnd21 FSCandSide.
From FvHttp Require TRHop TRMade1.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The same connection, read off otherwise *)
Definition with_side (g : engine) (s : list (g_ev g) -> side (g_L g) (g_X g)) : engine :=
  Engine (g_ev g) (g_L g) (g_X g) (g_run g) (g_good g) s (g_came g) (g_base g) (g_conn g) (g_base_run g).
Record Like {L X} (s s' : side L X) : Prop := {
  lk_asked : forall q j, s_deeds s (Asked q j) <-> s_deeds s' (Asked q j);
  lk_takes : forall x p n, s_takes s x p n <-> s_takes s' x p n;
  lk_for : forall x p q, s_for s x p q <-> s_for s' x p q;
  lk_none : forall x p, s_none s x p <-> s_none s' x p }.
Lemma like_refl {L X} (s : side L X) : Like s s. Proof. constructor; intros; reflexivity. Qed.
Lemma like_is_asked {L X} (s s' : side L X) j : Like s s' -> (Is_asked s j <-> Is_asked s' j).
Proof. intros K. split; intros (q & H); exists q; now apply (lk_asked _ _ K). Qed.
Lemma like_is_made {L X} (s s' : side L X) x p : Like s s' -> (Is_made s x p <-> Is_made s' x p).
Proof. intros K. split; (intros [(q & H)|H]; [left; exists q; now apply (lk_for _ _ K)|right; now apply (lk_none _ _ K)]). Qed.

Section Cast.
Variables (a b : engine) (sa : list (g_ev a) -> side (g_L a) (g_X a)) (sb : list (g_ev b) -> side (g_L b) (g_X b)).
Hypothesis Ka : forall t, Like (g_side a t) (sa t).
Hypothesis Kb : forall t, Like (g_side b t) (sb t).
Local Abbreviation a' := (with_side a sa).
Local Abbreviation b' := (with_side b sb).
Definition cast1 (e : jev a b) : jev a' b' := match e with JDn _ _ e ds => JDn a' b' e ds | JUp _ _ c e o => JUp a' b' c e o end.
Definition back1 (e : jev a' b') : jev a b := match e with JDn _ _ e ds => JDn a b e ds | JUp _ _ c e o => JUp a b c e o end.
Definition cast : list (jev a b) -> list (jev a' b') := map cast1.
Lemma cast_back t' : exists t, t' = cast t.
Proof. exists (map back1 t'). unfold cast. rewrite map_map. rewrite <- (map_id t') at 1. apply map_ext. now intros []. Qed.
Lemma cast_app t t' : cast (t ++ t') = cast t ++ cast t'. Proof. apply map_app. Qed.
Lemma cast_one t t' : cast t = cast t' -> t = t'.
Proof.
  intros E. apply (f_equal (map back1)) in E. unfold cast in E. rewrite !map_map in E. assert (Q : forall e, back1 (cast1 e) = e) by now intros [].
  rewrite (map_ext _ (fun e => e) Q t), (map_ext _ (fun e => e) Q t'), !map_id in E. exact E.
Qed.
Lemma cast_dn t : dn a' b' (cast t) = dn a b t.
Proof. induction t as [|[e ds|c e o] t IH]; [reflexivity| |]; cbn; [now f_equal|exact IH]. Qed.
Lemma cast_ups c t : ups a' b' c (cast t) = ups a b c t.
Proof. induction t as [|[e ds|c' e o] t IH]; [reflexivity|exact IH|]. cbn. destruct (c' =? c); cbn; [now f_equal|exact IH]. Qed.
Lemma new_made l e x p : New_made a l e x p <-> New_made a' l e x p.
Proof. unfold New_made. cbn [with_side g_side]. now rewrite !(like_is_made _ _ _ _ (Ka _)). Qed.
Lemma new_asked l e j : New_asked b l e j <-> New_asked b' l e j.
Proof. unfold New_asked. cbn [with_side g_side]. now rewrite !(like_is_asked _ _ _ (Kb _)). Qed.
Theorem cast_run t : JRun a b t <-> JRun a' b' (cast t).
Proof.
  split.
  - induction 1 as [|t e ds R IH S C|t c e o R IH S C]; [constructor| |]; rewrite cast_app; cbn [cast map cast1].
    + apply JR_dn; [exact IH|rewrite cast_dn; exact S|]. intros x p l c y p' M E I. rewrite cast_ups. rewrite cast_dn in M. exact (C x p l c y p' (proj2 (new_made _ _ _ _) M) E I).
    + apply JR_up; [exact IH|rewrite cast_ups; exact S|]. intros j i M E. rewrite cast_ups in M. rewrite cast_dn. apply (like_is_asked _ _ _ (Ka _)). exact (C j i (proj2 (new_asked _ _ _) M) E).
  - induction t as [|e t IH] using rev_ind; intros R; [constructor|]. rewrite cast_app in R. cbn [cast map] in R. inversion R as [Q|t0 e0 ds R0 S C Q|t0 c e0 o R0 S C Q]; [symmetry in Q; apply app_eq_nil in Q as [_ Q]; discriminate Q| |]; apply app_inj_tail in Q as [-> Q]; destruct e as [e1 ds1|c1 e1 o1]; try discriminate Q.
    + injection Q as -> ->. change (map cast1 t) with (cast t) in *. apply JR_dn; [exact (IH R0)|rewrite cast_dn in S; exact S|]. intros x p l c y p' M E I. rewrite <- cast_ups. apply (C x p l c y p'); [rewrite cast_dn; now apply new_made|exact E|exact I].
    + injection Q as -> -> ->. change (map cast1 t) with (cast t) in *. apply JR_up; [exact (IH R0)|rewrite cast_ups in S; exact S|]. intros j i M E. apply (like_is_asked _ _ _ (Ka _)). change (sa (dn a b t)) with (g_side a' (dn a b t)). rewrite <- cast_dn. apply (C j i); [rewrite cast_ups; now apply new_asked|exact E].
Qed.
Theorem cast_goods t : Goods a b t <-> Goods a' b' (cast t).
Proof. unfold Goods. rewrite cast_dn. split; (intros [A B]; split; [exact A|]; intros c; specialize (B c)); [rewrite cast_ups|rewrite cast_ups in B]; exact B. Qed.
Lemma cut_cast t t1 e t2 : cast t = t1 ++ e :: t2 -> exists u1 u2, t = u1 ++ back1 e :: u2 /\ t1 = cast u1.
Proof.
  intros E. unfold cast in E. apply map_eq_app in E as (u1 & u2 & -> & <- & E). apply map_eq_cons in E as (x & u3 & -> & <- & _). exists u1, u3. split; [|reflexivity]. now destruct x.
Qed.
(** The records are the same records. *)
Theorem cast_rec t x p r : Rec_of a b t x p r <-> Rec_of a' b' (cast t) x p r.
Proof.
  split.
  - intros (t1 & e & ds & t2 & -> & M & E). exists (cast t1), e, ds, (cast t2). split; [now rewrite cast_app|]. rewrite cast_dn. split; [now apply new_made|exact E].
  - intros (t1 & e & ds & t2 & Q & M & E). apply cut_cast in Q as (u1 & u2 & -> & ->). rewrite cast_dn in M. exists u1, e, ds, u2. split; [reflexivity|]. split; [now apply new_made|exact E].
Qed.
Theorem cast_sent t c j r : Sent_as a b t c j r <-> Sent_as a' b' (cast t) c j r.
Proof.
  split.
  - intros (t1 & e & o & t2 & -> & M & E). exists (cast t1), e, o, (cast t2). split; [now rewrite cast_app|]. rewrite cast_ups. split; [now apply new_asked|exact E].
  - intros (t1 & e & o & t2 & Q & M & E). apply cut_cast in Q as (u1 & u2 & -> & ->). rewrite cast_ups in M. exists u1, e, o, u2. split; [reflexivity|]. split; [now apply new_asked|exact E].
Qed.
Lemma cast_drew t x p c y p' : drew_ a b t x p c y p' <-> drew_ a' b' (cast t) x p c y p'.
Proof. unfold drew_. split; intros (l & R & I); exists l; (split; [now apply cast_rec|exact I]). Qed.
Lemma cast_record t : On_record a b t <-> On_record a' b' (cast t).
Proof. unfold On_record. split; (intros [A B]; split; [intros x p H; apply (A x p); now apply cast_rec|intros c j H; apply (B c j); now apply cast_sent]). Qed.
Local Abbreviation Mis t := (Misdrawn (g_side a (dn a b t)) (fun c => g_side b (ups a b c t)) (snt_ a b t) (drew_ a b t)).
Local Abbreviation Mis' t := (Misdrawn (g_side a' (dn a' b' t)) (fun c => g_side b' (ups a' b' c t)) (snt_ a' b' t) (drew_ a' b' t)).
(** What was taken from what: one judgement. *)
Theorem cast_mis t : Mis t <-> Mis' (cast t).
Proof.
  unfold Misdrawn. rewrite cast_dn. cbn [with_side g_side].
  split; intros (x & p & q & i & c & y & p' & F & A & D & H); exists x, p, q, i, c, y, p'; [rewrite cast_ups|rewrite cast_ups in H]; cbn [with_side g_side] in *;
    (split; [now apply (lk_for _ _ (Ka _))|]); (split; [now apply (lk_asked _ _ (Ka _))|]); (split; [now apply cast_drew|]);
    (destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [left; now apply (lk_none _ _ (Kb _))|right; exists q', j, o]);
    (split; [now apply (lk_for _ _ (Kb _))|]); (split; [now apply (lk_asked _ _ (Kb _))|]); (split; [now apply cast_sent|exact Ne]).
Qed.

(** ** The two verdicts *)
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Hypothesis La' : Lawful a'.
Hypothesis Lb' : Lawful b'.
Variables (Ea : list (g_ev a) -> Prop) (Eb : list (g_ev b) -> Prop).
Hypothesis Sa : forall t, g_run a t -> Desync_on (g_side a t) <-> Desync_on (sa t) \/ Ea t.
Hypothesis Sb : forall t, g_run b t -> Desync_on (g_side b t) <-> Desync_on (sb t) \/ Eb t.
Theorem cast_split t : JRun a b t -> Goods a b t -> (Link_desync a b t <-> Link_desync a' b' (cast t) \/ Ea (dn a b t) \/ exists c, Eb (ups a b c t)).
Proof.
  intros R G. rewrite (link_is _ _ La Lb _ R G), (link_is _ _ La' Lb' _ (proj1 (cast_run t) R) (proj1 (cast_goods t) G)). rewrite <- cast_mis, cast_dn, (Sa _ (jrun_dn _ _ La _ R)). cbn [with_side g_side].
  assert (Q : (exists c, Desync_on (g_side b (ups a b c t))) <-> (exists c, Desync_on (sb (ups a' b' c (cast t)))) \/ exists c, Eb (ups a b c t)).
  { split; [intros (c & D); apply (Sb _ (jrun_up _ _ Lb _ c R)) in D as [D|D]; [left; exists c; now rewrite cast_ups|right; eauto]|].
    intros [(c & D)|(c & D)]; exists c; apply (Sb _ (jrun_up _ _ Lb _ c R)); [left; now rewrite cast_ups in D|now right]. }
  rewrite Q. tauto.
Qed.
End Cast.

(** ** The three versions *)
Section Three.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation E := (engine_of r cc sc).
Definition side22_of (v : version) : list (g_ev (E v)) -> side (g_L (E v)) (g_X (E v)) := match v with Http1 => side22 r cc sc | Http2 => g_side engine2 | Http3 => g_side engine3 end.
Definition engine22_of (v : version) : engine := with_side (E v) (side22_of v).
Definition Edge_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => fun t => Edge (TRMade1.conn t) | _ => fun _ => False end.
Theorem h1_is : engine22_of Http1 = engine22 r cc sc. Proof. reflexivity. Qed.
Theorem pure_same v : v <> Http1 -> engine22_of v = E v. Proof. destruct v; [congruence|reflexivity|reflexivity]. Qed.
Theorem lawful22_of v : Lawful (engine22_of v).
Proof. destruct v; [exact (lawful22 _ _ _ So)|exact lawful2|exact lawful3]. Qed.
Theorem like_of v t : Like (g_side (E v) t) (side22_of v t).
Proof.
  destruct v; [|apply like_refl|apply like_refl]. constructor; try (intros; reflexivity). intros q j. cbn [side22_of engine_of engine1 g_side side22 pledge1 s_deeds].
  now rewrite (asked1 r cc sc), (asked22 r cc sc).
Qed.
Theorem split_of v t : g_run (E v) t -> Desync_on (g_side (E v) t) <-> Desync_on (side22_of v t) \/ Edge_of v t.
Proof. destruct v; [intros (b & R); exact (old_new _ _ _ So _ _ R)|cbn; tauto|cbn; tauto]. Qed.
End Three.

(** ** The nine pairs *)
Section Pairs.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Variables vd vu : version.
Local Abbreviation A := (engine_of rd cd sd vd).
Local Abbreviation B := (engine_of ru cu su vu).
Local Abbreviation A2 := (engine22_of rd cd sd vd).
Local Abbreviation B2 := (engine22_of ru cu su vu).
Local Abbreviation La := (lawful_of rd cd sd Sd vd).
Local Abbreviation Lb := (lawful_of ru cu su Su vu).
Local Abbreviation La2 := (lawful22_of rd cd sd Sd vd).
Local Abbreviation Lb2 := (lawful22_of ru cu su Su vu).
(** The execution of SD 2.1 as one of the candidate. *)
Definition to22 : list (jev A B) -> list (jev A2 B2) := cast A B (side22_of rd cd sd vd) (side22_of ru cu su vu).
Theorem join_exact t : JRun A2 B2 t -> Goods A2 B2 t -> (Core (Link_facts A2 B2 t) <-> ~ Link_desync A2 B2 t).
Proof. exact (link_exact _ _ La2 Lb2 t). Qed.
Theorem join_is t : JRun A2 B2 t -> Goods A2 B2 t -> (Link_desync A2 B2 t <-> Desync_on (g_side A2 (dn A2 B2 t)) \/ (exists c, Desync_on (g_side B2 (ups A2 B2 c t))) \/
  Misdrawn (g_side A2 (dn A2 B2 t)) (fun c => g_side B2 (ups A2 B2 c t)) (snt_ A2 B2 t) (drew_ A2 B2 t)).
Proof. exact (link_is _ _ La2 Lb2 t). Qed.
Theorem join_source t x p n : JRun A2 B2 t -> Goods A2 B2 t -> On_record A2 B2 t -> ~ Link_desync A2 B2 t -> s_takes (g_side A2 (dn A2 B2 t)) x p n -> exists l, Rec_of A2 B2 t x p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (g_side B2 (ups A2 B2 c t)) y p' q' /\ s_deeds (g_side B2 (ups A2 B2 c t)) (Asked q' j) /\ snt_ A2 B2 t c j (ClientRequest n).
Proof. exact (fun R G => link_source _ _ La2 Lb2 t R G x p n). Qed.
Theorem join_more t t' : JRun A2 B2 (t ++ t') -> forall f, Link_facts A2 B2 t f -> Link_facts A2 B2 (t ++ t') f.
Proof. exact (link_more _ _ La2 Lb2 t t'). Qed.
Theorem join_stays t t' : JRun A2 B2 (t ++ t') -> Goods A2 B2 (t ++ t') -> Link_desync A2 B2 t -> Link_desync A2 B2 (t ++ t').
Proof. exact (desync_stays _ _ La2 Lb2 t t'). Qed.
Theorem join_all m : (forall m1 m2, m = m1 ++ m2 -> g_base_run A2 (bdn A2 B2 m1) /\ forall c, g_base_run B2 (bups A2 B2 c m1)) -> exists t, JRun A2 B2 t /\ g_conn A2 (dn A2 B2 t) = bdn A2 B2 m /\ forall c, g_conn B2 (ups A2 B2 c t) = bups A2 B2 c m.
Proof. exact (link_all _ _ La2 Lb2 m). Qed.

(** *** Against SD 2.1 *)
Theorem to22_run t : JRun A B t <-> JRun A2 B2 (to22 t).
Proof. exact (cast_run _ _ _ _ (like_of _ _ _ _) (like_of _ _ _ _) t). Qed.
Theorem to22_goods t : Goods A B t <-> Goods A2 B2 (to22 t).
Proof. exact (cast_goods A B _ _ t). Qed.
Theorem to22_all t' : exists t, t' = to22 t. Proof. exact (cast_back A B _ _ t'). Qed.
Lemma to22_dn t : dn A2 B2 (to22 t) = dn A B t. Proof. exact (cast_dn A B _ _ t). Qed.
Lemma to22_ups c t : ups A2 B2 c (to22 t) = ups A B c t. Proof. exact (cast_ups A B _ _ c t). Qed.
Lemma to22_record t : On_record A B t <-> On_record A2 B2 (to22 t). Proof. exact (cast_record A B _ _ (like_of _ _ _ _) (like_of _ _ _ _) t). Qed.
(** An end of SD 2.1 past what was written, on some HTTP/1.1 connection. *)
Definition Some_edge (t : list (jev A B)) : Prop := Edge_of rd cd sd vd (dn A B t) \/ exists c, Edge_of ru cu su vu (ups A B c t).
Theorem join_old_new t : JRun A B t -> Goods A B t -> (Link_desync A B t <-> Link_desync A2 B2 (to22 t) \/ Some_edge t).
Proof. exact (cast_split _ _ _ _ (like_of _ _ _ _) (like_of _ _ _ _) La Lb La2 Lb2 _ _ (split_of _ _ _ Sd vd) (split_of _ _ _ Su vu) t). Qed.
Corollary join_withdrawn t : JRun A B t -> Goods A B t -> (Link_desync A B t /\ ~ Link_desync A2 B2 (to22 t) <-> Some_edge t /\ ~ Link_desync A2 B2 (to22 t)).
Proof. intros R G. rewrite (join_old_new _ R G). tauto. Qed.
Corollary join_no_more t : JRun A B t -> Goods A B t -> ~ Link_desync A B t -> ~ Link_desync A2 B2 (to22 t) /\ ~ Some_edge t.
Proof. intros R G N. split; intros D; apply N, (join_old_new _ R G); auto. Qed.
Corollary join_core_kept t : JRun A B t -> Goods A B t -> Core (Link_facts A B t) -> Core (Link_facts A2 B2 (to22 t)).
Proof. intros R G C. apply (join_exact _ (proj1 (to22_run _) R) (proj1 (to22_goods _) G)). apply (join_no_more _ R G). exact (proj1 (link_exact _ _ La Lb t R G) C). Qed.
(** Every HTTP/1.1 response that ends itself is written to its end. *)
Definition Finished_of (v : version) r c s : list (g_ev (engine_of r c s v)) -> Prop := match v with Http1 => fun t => Finished (TRMade1.conn t) | _ => fun _ => True end.
Theorem join_finished t : JRun A B t -> Goods A B t -> Finished_of vd rd cd sd (dn A B t) -> (forall c, Finished_of vu ru cu su (ups A B c t)) -> (Link_desync A B t <-> Link_desync A2 B2 (to22 t)).
Proof.
  intros R G Fd Fu. rewrite (join_old_new _ R G). assert (N : ~ Some_edge t); [|tauto]. intros [X|(c & X)]; [|specialize (Fu c)].
  - clear Fu. revert Fd X. generalize (dn A B t). clear. destruct vd; cbn; [|tauto|tauto]. intros t F (g & l & s & i & f & s' & I & Fr & _ & L). pose proof (F g (TRHop.gives_in _ _ _ _ I) Fr). lia.
  - clear Fd. revert Fu X. generalize (ups A B c t). clear. destruct vu; cbn; [|tauto|tauto]. intros t F (g & l & s & i & f & s' & I & Fr & _ & L). pose proof (F g (TRHop.gives_in _ _ _ _ I) Fr). lia.
Qed.
Theorem join_pure : vd <> Http1 -> vu <> Http1 -> A2 = A /\ B2 = B /\ forall t, JRun A B t -> Goods A B t -> (Link_desync A B t <-> Link_desync A2 B2 (to22 t)).
Proof.
  intros Nd Nu. split; [exact (pure_same _ _ _ _ Nd)|]. split; [exact (pure_same _ _ _ _ Nu)|]. intros t R G. apply (join_finished _ R G); [|intros c]; [destruct vd|destruct vu]; try congruence; exact I.
Qed.
End Pairs.
