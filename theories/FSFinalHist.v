(** * FS-S10-D: SD 2.2: the executions of before (S10-D08)

    What [FSJoinEx] has of the candidate, of SD 2.2.
    - [nine_final]: the seven tales of [TRLinkNine], for each of the nine
      pairs: SD 2.2 has the verdict of SD 2.1 of each, and nothing is open.
      [final_record]: an execution that is safe, with a source not on
      record, and one with the very same connections and a desync.  So
      [Final_safe] is of what is on record, and no more;
    - [carried_final]: an HTTP/1.1 connection with an intermediary around
      it, on either side and with any version on the other: SD 2.2 has the
      state of it that [FSCandState] has;
    - [final_changed], [final_viol_kept], [final_safe_kept]: the header
      section for a HEAD, the ten of HSD-III, and the controls.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXPairEx QARead QABound TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRLinkEx TRLinkNine FSEnd FSEnd21 FSCandSide FSCandState FSCandEx FSJoin FSJoinState FSJoinEx FSH3Side FSFinal FSFinalNine FSFinalEx.
From FvHttp Require TRMade1 TRMade2 TRMade3 TRMade3Ex TRMade2Ex TRLinkHist TRNeed HSDHead2 HSDIdle2 HSDLate HSDClose HSDSent HSDHead HXOrder HXOrderEx FSHead FSHead21 FSEndEx HFXH3End HFXH3Free HFH3Control HSH3Core HSIdle HSRefuse HSDH1 HSDIdle HSDStrict.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The seven tales *)
Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Local Abbreviation So := (QABound.solid_std px).
Local Abbreviation law := (lawful_of (QARead.std px) cl2 px So).
Local Abbreviation ViolF vd vu := (Final_viol (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation SafeF vd vu := (Final_safe (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation OpenF vd vu := (Final_open (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Lemma mix_headed : Headfirst HSH3Core.mix_c.
Proof. intros j x l Rq E. do 16 (destruct j as [|j]; [first [discriminate Rq|vm_compute in E; discriminate E|vm_compute in E; injection E as <- _; reflexivity]|]). vm_compute in E. discriminate E. Qed.
Lemma samples_headed v w : Of_sample v (sample_of v) w -> Headed_of v (QARead.std px) cl2 px w.
Proof.
  destruct v; [intros _; exact I|intros _; exact I|]. intros H. cbn [Headed_of]. destruct H as [->|H]; [intros j x l _ E; discriminate E|].
  assert (Q : TRMade3.conn w = HSH3Core.mix_c) by (destruct H as [->|[->| ->]]; vm_compute; reflexivity). rewrite Q. exact mix_headed.
Qed.
Section Nine.
Variables vd vu : version.
Local Abbreviation A := (sample_of vd).
Local Abbreviation B := (sample_of vu).
Lemma told_final t up0 u : Told _ _ A B t up0 u -> u = z_use0 A \/ u = z_use1 A -> up0 = z_ask B ++ z_say B ++ [z_use0 B] \/ up0 = z_ask B ++ z_lost B -> Nine vd vu t /\ (Link_desync (E_ vd) (E_ vu) t <-> ViolF vd vu t) /\ ~ OpenF vd vu t.
Proof.
  intros (R & G & D & U & Nd & Nu) Hu H0. split; [split; [exact R|]; split; [exact G|]; split; [exact Nd|exact Nu]|].
  assert (Sd : Of_sample vd A (dn _ _ t)) by (rewrite D; destruct Hu as [->| ->]; [right; left|right; right; left]; reflexivity).
  assert (Su : forall c, Of_sample vu B (ups _ _ c t)) by (intros c; rewrite U; destruct c as [|[|c]]; [destruct H0 as [->| ->]; [right; left|do 3 right]; reflexivity|right; left; reflexivity|now left]).
  pose proof (samples_plain vd _ Sd) as Pd. pose proof (fun c => samples_plain vu _ (Su c)) as Pu. split.
  - destruct (final_headed (QARead.std px) (QARead.std px) cl2 px cl2 px So So vd vu t R G (samples_headed _ _ Sd) (fun c => samples_headed _ _ (Su c))) as (_ & _ & V). unfold Final_viol. rewrite V. split; [intros [X|[X|(c & X)]]; [exact X|destruct (proj1 Pd X)|destruct (proj1 (Pu c) X)]|now left].
  - intros [X|(c & X)]; [exact (proj2 Pd X)|exact (proj2 (Pu c) X)].
Qed.
Definition Bad_ t : Prop := Nine vd vu t /\ On_record _ _ t /\ Link_desync _ _ t /\ ViolF vd vu t /\ ~ OpenF vd vu t.
Definition Good_ t : Prop := Nine vd vu t /\ ~ Link_desync _ _ t /\ SafeF vd vu t.
Theorem nine_final : exists right_ wrong_ tail_ own_ unknown_ detour_ lost_ : list (jev (E_ vd) (E_ vu)),
  Good_ right_ /\ On_record _ _ right_ /\ Bad_ wrong_ /\ Bad_ tail_ /\ Good_ own_ /\ On_record _ _ own_ /\ Good_ unknown_ /\ ~ On_record _ _ unknown_ /\ Bad_ detour_ /\ Bad_ lost_ /\
  Same_seen vd vu wrong_ right_ /\ Same_seen vd vu wrong_ unknown_.
Proof.
  pose proof (law vd) as La. pose proof (law vu) as Lb. pose proof (lane_dec vd) as Ld.
  assert (Bad : forall t up0 u, Told _ _ A B t up0 u -> u = z_use0 A \/ u = z_use1 A -> up0 = z_ask B ++ z_say B ++ [z_use0 B] \/ up0 = z_ask B ++ z_lost B -> On_record _ _ t -> Link_desync _ _ t -> Bad_ t).
  { intros t up0 u T Hu H0 O D. destruct (told_final _ _ _ T Hu H0) as (N & V & X). split; [exact N|]. split; [exact O|]. split; [exact D|]. split; [exact (proj1 V D)|exact X]. }
  assert (Good : forall t up0 u, Told _ _ A B t up0 u -> u = z_use0 A \/ u = z_use1 A -> up0 = z_ask B ++ z_say B ++ [z_use0 B] \/ up0 = z_ask B ++ z_lost B -> ~ Link_desync _ _ t -> Good_ t).
  { intros t up0 u T Hu H0 D. destruct (told_final _ _ _ T Hu H0) as (N & V & X). split; [exact N|]. split; [exact D|]. split; [intros Y; exact (D (proj2 V Y))|exact X]. }
  assert (Sm : forall t t' up0 u, Told _ _ A B t up0 u -> Told _ _ A B t' up0 u -> Same_seen vd vu t t') by (intros t t' up0 u (_ & _ & E & F & _) (_ & _ & E' & F' & _); split; [now rewrite E, E'|intros c; now rewrite F, F']).
  destruct (right_fine _ _ La Lb A B Ld) as (T1 & O1 & N1 & _). destruct (wrong_seen _ _ La Lb A B Ld) as (T2 & O2 & D2 & _). destruct (tail_seen _ _ La Lb A B Ld) as (T3 & O3 & D3 & _).
  destruct (own_fine _ _ La Lb A B Ld) as (T4 & O4 & N4 & _). destruct (unknown_quiet _ _ La Lb A B Ld) as (T5 & N5 & _ & R5 & _). destruct (detour_seen _ _ La Lb A B Ld) as (T6 & O6 & D6 & _). destruct (lost_seen _ _ La Lb A B Ld) as (T7 & O7 & D7 & _).
  do 7 eexists. split; [exact (Good _ _ _ T1 (or_introl eq_refl) (or_introl eq_refl) N1)|]. split; [exact O1|]. split; [exact (Bad _ _ _ T2 (or_introl eq_refl) (or_introl eq_refl) O2 D2)|]. split; [exact (Bad _ _ _ T3 (or_introl eq_refl) (or_introl eq_refl) O3 D3)|].
  split; [exact (Good _ _ _ T4 (or_introl eq_refl) (or_introl eq_refl) N4)|]. split; [exact O4|]. split; [exact (Good _ _ _ T5 (or_introl eq_refl) (or_introl eq_refl) N5)|]. split; [intros [Q _]; exact (Q _ _ R5)|].
  split; [exact (Bad _ _ _ T6 (or_intror eq_refl) (or_introl eq_refl) O6 D6)|]. split; [exact (Bad _ _ _ T7 (or_introl eq_refl) (or_intror eq_refl) O7 D7)|]. split; [exact (Sm _ _ _ _ T2 T1)|exact (Sm _ _ _ _ T2 T5)].
Qed.
Corollary final_record : exists t t', SafeF vd vu t /\ ~ On_record _ _ t /\ ViolF vd vu t' /\ Same_seen vd vu t' t.
Proof. destruct nine_final as (_ & w & _ & _ & k & _ & _ & _ & _ & (_ & _ & _ & V & _) & _ & _ & _ & (_ & _ & S) & O & _ & _ & _ & X). exists k, w. auto. Qed.
End Nine.

(** ** What is carried *)
Section Carry.
Variables (r : rule) (c : ccfg) (s : scfg).
Hypothesis Sr : Solid r.
Definition FinalSame (e : list TRMade1.rev1) (vd vu : version) (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg) (t : list (jev (engine_of rd cd sd vd) (engine_of ru cu su vu))) : Prop :=
  JRun _ _ t /\ Goods _ _ t /\ On_record _ _ t /\ (Link_desync _ _ t <-> Desync_on (pledge1 r c s e)) /\
  (Final_viol rd ru cd sd cu su vd vu t <-> Viol r c s e) /\ (Final_pending rd ru cd sd cu su vd vu t <-> Pending r c s e) /\ (Final_safe rd ru cd sd cu su vd vu t <-> Safe r c s e).
Definition CarriedF (e : list TRMade1.rev1) : Prop := forall v : version,
  (exists t : list (jev (engine_of r c s Http1) (E_ v)), dn _ _ t = e /\ (forall k, ups _ _ k t = []) /\ FinalSame e Http1 v r (QARead.std px) c s cl2 px t) /\
  (exists t : list (jev (E_ v) (engine_of r c s Http1)), dn _ _ t = [] /\ (forall k, ups _ _ k t = match k with 0 => e | _ => [] end) /\ FinalSame e v Http1 (QARead.std px) r cl2 px c s t).
Theorem carried_final e : (exists b, TRMade1.RRun r c s e b) -> CarriedF e.
Proof.
  intros Re v. pose proof (proj1 (nothing1 r c s Sr)) as N1. split.
  - destruct (final_lift_dn r c s Http1 v Sr e Re I) as (R & G & O & D & U & V & V'). exists (lift_dn (engine_of r c s Http1) (E_ v) e). do 5 (split; [assumption|]). split; [exact V|].
    refine (@states_by _ _ _ _ _ (Unsettled (TRMade1.conn e)) _ _ _ _); [exact V'| |reflexivity|reflexivity].
    unfold Final_open. rewrite D. split; [intros [X|(k & X)]; [exact X|rewrite U in X; destruct (proj2 (plain_nil v _ _ _) X)]|intros X; left; exact X].
  - destruct (final_lift_up r c s Http1 v Sr e Re I I N1) as (R & G & O & D & U & V & V'). exists (lift_up (E_ v) (engine_of r c s Http1) e). do 5 (split; [assumption|]). split; [exact V|].
    refine (@states_by _ _ _ _ _ (Unsettled (TRMade1.conn e)) _ _ _ _); [exact V'| |reflexivity|reflexivity].
    unfold Final_open. rewrite D. split; [intros [X|(k & X)]; [destruct (proj2 (plain_nil v _ _ _) X)|rewrite U in X; destruct k; [exact X|destruct (proj2 (plain_nil Http1 r c s) X)]]|intros X; right; exists 0; rewrite U; exact X].
Qed.
Lemma carried_again e : Carried r c s e -> CarriedF e.
Proof. intros K. apply carried_final. destruct (K Http1) as [(t & D & _ & R & _) _]. rewrite <- D. exact (jrun_dn _ _ (lawful_of r c s Sr Http1) _ R). Qed.
End Carry.

(** ** Where the versions differ, and where not *)
Import FSHead FSHead21 FSEndEx HSIdle HSRefuse HSDHead HSDSent HSDH1 HSDHead2 HSDIdle HSDIdle2 HSDLate HSDClose HSDStrict TRLinkHist.
Local Abbreviation cz := cl_should.
Local Abbreviation dz := origin_late.
Definition Was_ r c s e : Prop := CarriedF r c s e /\ Desync_on (pledge1 r c s e).
Lemma was_again d c e : Was_bad (std d) c d e -> Was_ (std d) c d e.
Proof. intros [K D]. split; [exact (carried_again _ _ _ (solid_std d) _ K)|exact D]. Qed.
Theorem final_changed : (Was_ (std dz) cz dz (told head8s) /\ Safe (std dz) cz dz (told head8s)) /\ (Was_ (std dz) cz dz (told head8o) /\ Safe (std dz) cz dz (told head8o)) /\
  (Was_ (std dz) cz dz (told head8r) /\ Pending (std dz) cz dz (told head8r)).
Proof. destruct changed as ((K1 & S1) & (K2 & S2) & (K3 & S3)). split; [|split]; (split; [now apply was_again|assumption]). Qed.
Theorem final_viol_kept : Forall (fun t => exists c d, Was_ (std d) c d (enrich (in_turn t) t) /\ Viol (std d) c d (enrich (in_turn t) t)) [head8; head8c; head8w; head8k; head9] /\
  Forall (fun t => exists c d, Was_ (std d) c d (enrich [] t) /\ Viol (std d) c d (enrich [] t)) [TRNeed.stray_; idle2_; late_; closed_; pipe_].
Proof. destruct kept_viol as [V1 V2]. split; [eapply Forall_impl; [|exact V1]|eapply Forall_impl; [|exact V2]]; intros t (c & d & W & V); exists c, d; (split; [now apply was_again|exact V]). Qed.
Theorem final_safe_kept : Forall (fun e => exists c d, CarriedF (std d) c d e /\ ~ Desync_on (pledge1 (std d) c d e) /\ Safe (std d) c d e) [enrich (srcs HXOrderEx.straight) (HXOrder.wire HXOrderEx.straight); enrich (srcs HXOrderEx.ahead) (HXOrder.wire HXOrderEx.ahead); told unread_cut].
Proof. eapply Forall_impl; [|exact kept_safe]. intros e (c & d & K & N & S). exists c, d. split; [exact (carried_again _ _ _ (solid_std d) _ K)|auto]. Qed.
