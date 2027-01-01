(** * FS-S12: SD 2.2 with many clients, for the nine pairs of versions
      (DELTA-O66-A)

    [FSMany] with the three versions on either side, as [FSFinalNine] is for
    [FSFinal].  Every client's connection is of the one version, and any
    number of them share the connections upstream.

    - [ManyF_viol], [ManyF_pending], [ManyF_safe]: the three states;
      [ManyF_bounds], [ManyF_attributed]: what a report may say besides;
    - [viol_views], [open_views], [pending_views], [safe_views],
      [bounds_views], [attributed_views]: each is told by the views of the
      clients, of which every one is an execution of SD 2.2;
    - [manyF_source]: with the sources on record, what client [k] uses for
      its request [i] was made for a request sent for that very one;
    - [manyF_alone], [manyF_all]: with one client, all three states are
      those of SD 2.2;
    - [manyF_split], [manyF_kept]: against SD 2.1 with many clients.  What
      that found nothing in has no desync here, unless the clients speak
      HTTP/3;
    - [ManyRegisters]: [FSTake.Registers22] of many clients, and
      [many_reg_view], [many_reg_safe], [many_reg_source].
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn QARead QABound TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRLinkReal TRMany TRManyEx FSEnd21 FSCandSide FSJoin FSJoinState FSJoinEx FSJoinAsk FSJoinGap FSH3Side FSFinal FSFinalNine FSTake FSTakeNine FSMany.
Import ListNotations.
Set Default Goal Selector "!".

Lemma steady_any r c s v : Steady (engine_of r c s v). Proof. destruct v; [apply steady1|exact steady2|exact steady3]. Qed.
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
Local Abbreviation St := (steady_any rd cd sd vd).
Local Abbreviation M := (many A).
Local Abbreviation mev := (jev M B).
Local Abbreviation vw := (view A B).
Local Abbreviation Viol1 := (Final_viol rd ru cd sd cu su vd vu).
Local Abbreviation Open1 := (Final_open rd ru cd sd cu su vd vu).
Local Abbreviation Pending1 := (Final_pending rd ru cd sd cu su vd vu).
Local Abbreviation Safe1 := (Final_safe rd ru cd sd cu su vd vu).
Local Abbreviation Bounds1 := (Bounds_safe rd ru cd sd cu su vd vu).
Local Abbreviation Attributed1 := (Attributed rd ru cd sd cu su vd vu).

(** ** The states *)
Definition ManyF_viol : list mev -> Prop := Many_desync A B sA sB.
Definition ManyF_open (t : list mev) : Prop := (exists k, Unsettled_of vd rd cd sd (at_c k (dn M B t))) \/ exists c, Unsettled_of vu ru cu su (ups M B c t).
Definition ManyF_pending (t : list mev) : Prop := ~ ManyF_viol t /\ ManyF_open t.
Definition ManyF_safe (t : list mev) : Prop := ~ ManyF_viol t /\ ~ ManyF_open t.
Definition ManyF_bounds (t : list mev) : Prop := ManyF_safe t /\ (forall k, Audited_of vd rd cd sd (at_c k (dn M B t))) /\ forall c, Audited_of vu ru cu su (ups M B c t).
Definition ManyF_attributed (t : list mev) : Prop := ManyF_bounds t /\ On_record M B t.
Theorem manyF_exact t : JRun M B t -> Goods M B t -> (Core (Many_facts A B sA sB t) <-> ~ ManyF_viol t).
Proof. exact (many22_exact A B sA sB La Lb La2 Lb2 Wa St t). Qed.
Theorem manyF_stays t t' : JRun M B (t ++ t') -> Goods M B (t ++ t') -> ManyF_viol t -> ManyF_viol (t ++ t').
Proof. exact (many22_stays A B sA sB La Lb La2 Lb2 Wa St t t'). Qed.
Theorem manyF_apart t : ~ (ManyF_viol t /\ ManyF_pending t) /\ ~ (ManyF_viol t /\ ManyF_safe t) /\ ~ (ManyF_pending t /\ ManyF_safe t).
Proof. unfold ManyF_pending, ManyF_safe. tauto. Qed.

(** *** By the views *)
Lemma open_views t : ManyF_open t <-> exists k, Open1 (vw k t).
Proof.
  unfold ManyF_open, Final_open. split.
  - intros [(k & X)|(c & X)]; [exists k; left; now rewrite view_dn|exists 0; right; exists c; now rewrite view_up].
  - intros (k & [X|(c & X)]); [left; exists k; now rewrite view_dn in X|right; exists c; now rewrite view_up in X].
Qed.
Section Of.
Variable t : list mev.
Hypothesis R : JRun M B t.
Hypothesis G : Goods M B t.
Theorem view_ends k : JRun A B (vw k t) /\ Goods A B (vw k t) /\ dn A B (vw k t) = at_c k (dn M B t) /\ forall c, ups A B c (vw k t) = ups M B c t.
Proof. split; [exact (view_run A B k t R)|]. split; [exact (view_good A B k t G)|]. split; [apply view_dn|intros c; apply view_up]. Qed.
Theorem viol_views : ManyF_viol t <-> exists k, Viol1 (vw k t).
Proof. exact (many22_views A B sA sB La Lb La2 Lb2 Wa St t R G). Qed.
Theorem safe_views : ManyF_safe t <-> forall k, Safe1 (vw k t).
Proof.
  unfold ManyF_safe, Final_safe. rewrite viol_views, open_views. split; [intros [N O] k; split; eauto|]. intros H. split; intros (k & X); [exact (proj1 (H k) X)|exact (proj2 (H k) X)].
Qed.
Theorem pending_views : ManyF_pending t <-> (forall k, ~ Viol1 (vw k t)) /\ exists k, Pending1 (vw k t).
Proof.
  unfold ManyF_pending, Final_pending. rewrite viol_views, open_views. split.
  - intros [N (k & O)]. split; [intros k' X; eauto|]. exists k. split; [eauto|exact O].
  - intros [N (k & _ & O)]. split; [intros (k' & X); exact (N _ X)|eauto].
Qed.
Theorem bounds_views : ManyF_bounds t <-> forall k, Bounds1 (vw k t).
Proof.
  unfold ManyF_bounds, Bounds_safe. rewrite safe_views. split.
  - intros (S & Qd & Qu) k. split; [apply S|]. split; [rewrite view_dn; apply Qd|intros c; rewrite view_up; apply Qu].
  - intros H. split; [intros k; apply H|]. split; [intros k; rewrite <- (view_dn A B k t); apply H|intros c; rewrite <- (view_up A B 0 c t); apply H].
Qed.
Theorem attributed_views : ManyF_attributed t <-> forall k, Attributed1 (vw k t).
Proof. unfold ManyF_attributed, Attributed. rewrite bounds_views, (many_recorded A B t). split; [intros [S O] k; auto|intros H; split; intros k; apply H]. Qed.
Theorem manyF_source k x p i : On_record M B t -> ~ ManyF_viol t -> s_takes (sA (at_c k (dn M B t))) x p i -> exists l, Rec_of M B t (k, x) p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (sB (ups M B c t)) y p' q' /\ s_deeds (sB (ups M B c t)) (Asked q' j) /\ Is_asked (g_side B (ups M B c t)) j /\ Sent_for A B t c j k i.
Proof. exact (many22_source A B sA sB La Lb La2 Lb2 Wa St t R G k x p i). Qed.

(** *** With one client *)
Theorem manyF_alone k : Alone A B t k -> (ManyF_viol t <-> Viol1 (vw k t)) /\ (ManyF_pending t <-> Pending1 (vw k t)) /\ (ManyF_safe t <-> Safe1 (vw k t)).
Proof.
  intros Al. assert (V : ManyF_viol t <-> Viol1 (vw k t)) by exact (alone22_same A B sA sB La Lb La2 Lb2 Wa St t R G k Al). assert (O : ManyF_open t <-> Open1 (vw k t)).
  { rewrite open_views. split; [|eauto]. intros (k' & [X|(c & X)]); [|right; exists c; rewrite view_up in *; exact X]. destruct (Nat.eq_dec k' k) as [->|Ne]; [now left|]. rewrite view_dn, (Al _ Ne) in X. destruct (proj2 (plain_nil _ _ _ _) X). }
  split; [exact V|]. unfold ManyF_pending, ManyF_safe, Final_pending, Final_safe. rewrite V, O. tauto.
Qed.

(** *** Against SD 2.1 *)
Theorem manyF_split : Link_desync M B t \/ (exists k, Newly_ rd ru cd sd cu su vd vu (vw k t)) <->
  ManyF_viol t \/ exists k, Some_edge rd ru cd sd cu su vd vu (vw k t) \/ Some_ahead rd ru cd sd cu su vd vu (vw k t).
Proof.
  rewrite viol_views, (many_views A La St B Lb t R G). assert (Q := fun k => final_split rd ru cd sd cu su Sd Su vd vu (vw k t) (proj1 (view_ends k)) (proj1 (proj2 (view_ends k)))). split.
  - intros [(k & X)|(k & X)]; destruct (proj1 (Q k)) as [Y|Y]; eauto.
  - intros [(k & X)|(k & X)]; destruct (proj2 (Q k)) as [Y|Y]; eauto.
Qed.
Theorem manyF_kept : vd <> Http3 -> ~ Link_desync M B t -> ~ ManyF_viol t.
Proof.
  intros Nv N V. destruct (proj2 manyF_split (or_introl V)) as [X|(k & X)]; [exact (N X)|]. destruct (view_ends k) as (Rk & Gk & _). exact (newly_h3 rd ru cd sd cu su Sd vd vu _ Rk Gk Nv X).
Qed.
End Of.
(** Every execution of SD 2.2, with its state, is one of these. *)
Theorem manyF_all k t : JRun A B t -> Goods A B t -> let t' := lift A B k t in JRun M B t' /\ Goods M B t' /\ Alone A B t' k /\
  (ManyF_viol t' <-> Viol1 t) /\ (ManyF_pending t' <-> Pending1 t) /\ (ManyF_safe t' <-> Safe1 t).
Proof.
  intros R G. cbn zeta. destruct (alone22_all A B sA sB La Lb La2 Lb2 Wa St k t R G) as (R' & G' & Al & Ed & Eu & V). assert (V' : ManyF_viol (lift A B k t) <-> Viol1 t) by exact V. assert (O : ManyF_open (lift A B k t) <-> Open1 t).
  { unfold ManyF_open, Final_open. split.
    - intros [(k' & X)|(c & X)]; [|right; exists c; now rewrite Eu in X]. destruct (Nat.eq_dec k' k) as [->|Ne]; [left; now rewrite Ed in X|]. rewrite (Al _ Ne) in X. destruct (proj2 (plain_nil _ _ _ _) X).
    - intros [X|(c & X)]; [left; exists k; now rewrite Ed|right; exists c; now rewrite Eu]. }
  do 3 (split; [assumption|]). split; [exact V'|]. unfold ManyF_pending, ManyF_safe, Final_pending, Final_safe. rewrite V', O. tauto.
Qed.

(** ** The program beside the record *)
Definition ManyRegisters : list mev -> real22 M B -> Prop := Registers22 M B (sidesF A sA) sB ManyF_open.
Section Program.
Variables (t : list mev) (r : real22 M B).
Hypothesis K : ManyRegisters t r.
Hypothesis R : JRun M B t.
Hypothesis G : Goods M B t.
Theorem many_reg_view k So O : (forall c j, So c j <-> exists x p y p', r_took r (k, x) p c y p' /\ Soon_at M B (sidesF A sA) sB t (k, x) p c y p' j) -> (O <-> Open1 (vw k t)) -> Registers_ rd ru cd sd cu su vd vu (vw k t) (Mine22 A B k r So O).
Proof. exact (registers_view A B sA sB La La2 St ManyF_open Open1 t r K R G k So O). Qed.
Theorem many_reg_safe : ManyF_safe t -> ~ Real22_desync M B r /\ ~ r_open _ _ r.
Proof. exact (registers_safe A B sA sB La Lb La2 Lb2 Wa St ManyF_open t r K R G). Qed.
Theorem many_reg_source k x p i : ~ ManyF_viol t -> s_takes (Part A k (r_dn r)) x p i -> forall c y p', r_took r (k, x) p c y p' ->
  exists q' j, s_for (r_up r c) y p' q' /\ s_deeds (r_up r c) (Asked q' j) /\ Is_asked (g_side B (ups M B c t)) j /\ r_sent r c j (ClientRequest (code k i)).
Proof. exact (registers_source A B sA sB La Lb La2 Lb2 Wa St ManyF_open t r K R G k x p i). Qed.
End Program.
End Pairs.
