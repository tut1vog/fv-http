(** * FS-V-C: what was taken and what is on record: the executions
      (FS93, FS94)

    - [nine_takings]: for each of the nine pairs, on the very same
      connections and event by event.  [extra_] has more on record than
      [right_] took: no desync in fact, one on record.  [wrong_] took from
      a wrong response; where that is on record as taken from nothing
      ([own_]), or not on record ([unknown_]), SD 2.2 finds it safe.  So the
      record has to be complete, and a source that is not on record must not
      be read as a right one;
    - [moment_matters]: HTTP/3 on both sides.  Two executions with the same
      connections, the same requests sent for the same ones, and the same
      takings: in one the request upstream was begun when its answer was
      passed on, in the other not yet.  The first is safe, the second has a
      desync.  So the takings alone do not fix the verdict;
    - [soon_only]: the second against one that took nothing: one more
      taking, from the response to the right request, and it is a desync for
      its moment alone ([FL_mis0] has nothing); and [SentF] changes from the
      client's request to nobody's, so it does not grow with the takings.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFXH3Free HFXH3End HXMade3 HFXPairEx HFMultiEx HFExpectConnEx TRCommon TROrigin TRGate TRDesync TRDesyncPair TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRLinkEx TRLinkNine TRLinkReal TRConn3 TRDesyncThree TRExact3 TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSJoin FSJoinState FSJoinEx FSJoinGap FSH3Side FSFinal FSFinalNine FSFinalEx FSFinalHist FSTake FSTakeNine.
From FvHttp Require QARead QABound.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Records beside each other *)
Section Any.
Variables (a b : engine).
Local Abbreviation takings := (g_X a -> nat -> option (list (nat * (g_X b * nat)))).
Lemma widens_dns s t ds ds' w : (forall x p, No_less (ds x p) (ds' x p)) -> Widens a b s t -> Widens a b (s ++ dns a b ds w) (t ++ dns a b ds' w).
Proof. intros H W. induction w as [|e w IH] using rev_ind; [cbn; now rewrite !app_nil_r|]. unfold dns. rewrite !map_app, !app_assoc. apply W_next; [exact IH|]. apply WE_dn. intros; apply H. Qed.
Lemma widens_upsw s t c o w : Widens a b s t -> Widens a b (s ++ upsw a b c o w) (t ++ upsw a b c o w).
Proof. intros W. induction w as [|e w IH] using rev_ind; [cbn; now rewrite !app_nil_r|]. unfold upsw. rewrite !map_app, !app_assoc. apply W_next; [exact IH|]. apply WE_up. reflexivity. Qed.
Lemma tale_widens (A : Sample a) (B : Sample b) ds ds' up0 u : (forall x p, No_less (ds x p) (ds' x p)) -> Widens a b (tale a b A B ds up0 u) (tale a b A B ds' up0 u).
Proof. intros H. unfold tale. apply widens_dns; [exact H|]. apply widens_upsw, widens_upsw. exact (widens_dns [] [] _ _ _ H (W_here _ _)). Qed.
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
(** With one record for all, the takings are those of the octets that were made. *)
Lemma drew_by ds o t x p c y p' : All_by a b ds o t -> JRun a b t -> (drew_ a b t x p c y p' <-> Is_made (g_side a (dn a b t)) x p /\ exists l, ds x p = Some l /\ In (c, (y, p')) l).
Proof.
  intros By R. split.
  - intros (l & Rl & I). pose proof (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By Rl) as E. split; [|exists l; auto]. destruct Rl as (t1 & e & d & t2 & -> & [M _] & _). change (JDn a b e d :: t2) with ([JDn a b e d] ++ t2) in *. rewrite app_assoc in *.
    refine (made_grows _ _ _ _ (dn_grows _ _ La _ _ R) _). cbn beta. rewrite dn_app. exact M.
  - intros (M & l & E & I). destruct (rec_there _ _ La _ _ _ R M) as (r & Rl). pose proof (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By Rl) as Er. exists l. split; [now rewrite <- E, <- Er|exact I].
Qed.
Lemma snt_by ds o t c j v : All_by a b ds o t -> JRun a b t -> (snt_ a b t c j v <-> Is_asked (g_side b (ups a b c t)) j /\ o c j = Some v).
Proof.
  intros By R. split.
  - intros S. split; [exact (sent_asked _ _ Lb _ _ _ _ R S)|exact (eq_sym (TRLinkEx.by_sent _ _ _ _ _ _ _ _ By S))].
  - intros (M & E). destruct (sent_there _ _ Lb _ _ _ R M) as (r & S). pose proof (TRLinkEx.by_sent _ _ _ _ _ _ _ _ By S) as Er. unfold snt_. now rewrite <- E, <- Er.
Qed.
End Any.

(** ** The nine pairs *)
Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Local Abbreviation So := (QABound.solid_std px).
Local Abbreviation law := (lawful_of (QARead.std px) cl2 px So).
Local Abbreviation ViolF vd vu := (Final_viol (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation SafeF vd vu := (Final_safe (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Reg vd vu := (Registers_ (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation prog vd vu := (program_of (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Wid vd vu := (Widens (E_ vd) (E_ vu)).
Theorem nine_takings vd vu : exists right_ extra_ wrong_ own_ unknown_ : list (jev (E_ vd) (E_ vu)),
  (Nine vd vu right_ /\ Nine vd vu extra_ /\ Nine vd vu wrong_ /\ Nine vd vu own_ /\ Nine vd vu unknown_) /\
  (Same_seen vd vu extra_ right_ /\ Same_seen vd vu wrong_ right_ /\ Same_seen vd vu own_ right_ /\ Same_seen vd vu unknown_ right_) /\
  (* more on record than was so *)
  (Wid vd vu right_ extra_ /\ On_record _ _ right_ /\ On_record _ _ extra_ /\ SafeF vd vu right_ /\ ViolF vd vu extra_ /\
    Reg vd vu extra_ (prog vd vu right_) /\ ~ Real22_desync _ _ (prog vd vu right_)) /\
  (* less, or nothing *)
  (On_record _ _ wrong_ /\ ViolF vd vu wrong_ /\ Real22_desync _ _ (prog vd vu wrong_)) /\
  (Wid vd vu own_ wrong_ /\ On_record _ _ own_ /\ SafeF vd vu own_ /\ ~ Reg vd vu own_ (prog vd vu wrong_)) /\
  (Wid vd vu unknown_ wrong_ /\ ~ On_record _ _ unknown_ /\ SafeF vd vu unknown_ /\ ~ Reg vd vu unknown_ (prog vd vu wrong_)).
Proof.
  set (A := sample_of vd). set (B := sample_of vu). pose proof (law vd) as La. pose proof (law vu) as Lb. pose proof (lane_dec vd) as Ld.
  assert (Sm : forall t t' up0 u, Told _ _ A B t up0 u -> Told _ _ A B t' up0 u -> Same_seen vd vu t t') by (intros t t' up0 u (_ & _ & E & F & _) (_ & _ & E' & F' & _); split; [now rewrite E, E'|intros c; now rewrite F, F']).
  destruct (TRLinkEx.right_fine _ _ La Lb A B Ld) as (T1 & O1 & N1 & _). destruct (TRLinkEx.wrong_seen _ _ La Lb A B Ld) as (T2 & O2 & D2 & _). destruct (TRLinkEx.own_fine _ _ La Lb A B Ld) as (T4 & O4 & N4 & _). destruct (TRLinkEx.unknown_quiet _ _ La Lb A B Ld) as (T5 & N5 & _ & R5 & _).
  pose proof (told _ _ La Lb A B (ds_both _ _ B) _ _ (whole_good _ B) (or_introl eq_refl) (well_both _ _ B)) as T3. pose proof (both_desync _ _ La Lb A B) as D3.
  assert (O3 : On_record _ _ (tale _ _ A B (ds_both _ _ B) (whole B (z_use0 B)) (z_use0 A))) by (apply recorded; discriminate).
  destruct (told_final vd vu _ _ _ T1 (or_introl eq_refl) (or_introl eq_refl)) as (I1 & V1 & X1). destruct (told_final vd vu _ _ _ T2 (or_introl eq_refl) (or_introl eq_refl)) as (I2 & V2 & X2).
  destruct (told_final vd vu _ _ _ T3 (or_introl eq_refl) (or_introl eq_refl)) as (I3 & V3 & X3). destruct (told_final vd vu _ _ _ T4 (or_introl eq_refl) (or_introl eq_refl)) as (I4 & V4 & X4). destruct (told_final vd vu _ _ _ T5 (or_introl eq_refl) (or_introl eq_refl)) as (I5 & V5 & X5).
  assert (S1 : SafeF vd vu (tale _ _ A B (ds_right _ _ A B) (whole B (z_use0 B)) (z_use0 A))) by (split; [intros V; exact (N1 (proj2 V1 V))|exact X1]).
  assert (S4 : SafeF vd vu (tale _ _ A B (ds_own _ _) (whole B (z_use0 B)) (z_use0 A))) by (split; [intros V; exact (N4 (proj2 V4 V))|exact X4]).
  assert (S5 : SafeF vd vu (tale _ _ A B (ds_none _ _) (whole B (z_use0 B)) (z_use0 A))) by (split; [intros V; exact (N5 (proj2 V5 V))|exact X5]).
  assert (W13 : Wid vd vu (tale _ _ A B (ds_right _ _ A B) (whole B (z_use0 B)) (z_use0 A)) (tale _ _ A B (ds_both _ _ B) (whole B (z_use0 B)) (z_use0 A))).
  { apply tale_widens. intros x p. exists [(0, (z_x B, z_p B)); (1, (z_x B, z_p B))]. split; [reflexivity|]. intros z [<-|[]]. destruct (z_own A x p); cbn; auto. }
  assert (No : forall t t' , Nine vd vu t -> SafeF vd vu t -> ViolF vd vu t' -> ~ Reg vd vu t (prog vd vu t')).
  { intros t t' (R & G & _) S V K. apply (proj1 (reg_safe (QARead.std px) (QARead.std px) cl2 px cl2 px So So vd vu t _ K R G S)). apply program_is. exact V. }
  exists (tale _ _ A B (ds_right _ _ A B) (whole B (z_use0 B)) (z_use0 A)), (tale _ _ A B (ds_both _ _ B) (whole B (z_use0 B)) (z_use0 A)), (tale _ _ A B (ds_wrong _ _ A B) (whole B (z_use0 B)) (z_use0 A)), (tale _ _ A B (ds_own _ _) (whole B (z_use0 B)) (z_use0 A)), (tale _ _ A B (ds_none _ _) (whole B (z_use0 B)) (z_use0 A)).
  split; [auto|]. split; [split; [exact (Sm _ _ _ _ T3 T1)|split; [exact (Sm _ _ _ _ T2 T1)|split; [exact (Sm _ _ _ _ T4 T1)|exact (Sm _ _ _ _ T5 T1)]]]|]. split; [|split; [|split]].
  - split; [exact W13|]. split; [exact O1|]. split; [exact O3|]. split; [exact S1|]. split; [exact (proj1 V3 D3)|]. split; [exact (program_registers _ _ _ _ _ _ So vd vu _ _ W13 (proj1 I3) O3)|]. rewrite program_is. exact (proj1 S1).
  - split; [exact O2|]. split; [exact (proj1 V2 D2)|]. apply program_is. exact (proj1 V2 D2).
  - split; [apply tale_widens; intros x p; eexists; split; [reflexivity|intros z []]|]. split; [exact O4|]. split; [exact S4|]. exact (No _ _ I4 S4 (proj1 V2 D2)).
  - split; [apply tale_widens; intros x p; exact I|]. split; [intros [Q _]; exact (Q _ _ R5)|]. split; [exact S5|]. exact (No _ _ I5 S5 (proj1 V2 D2)).
Qed.

(** ** The moment *)
Local Abbreviation E3 := engine3.
Local Abbreviation J3 := (jev engine3 engine3).
Local Abbreviation fin := (final_is (QARead.std px) (QARead.std px) cl2 px cl2 px So So Http3 Http3).
Local Abbreviation to_0 := (fun _ : nat => Some (ClientRequest 0)).
(** The stream is opened upstream, its response comes, and only then the
    request is sent. *)
Definition late_c : list cev := [strange_; CX (XArrive AtClient 0 2); say_h 0; come 0 5; get_h 0] ++ say_q 0 Byte.x61 qa.
Definition late_u : list wev := put_next late_c 2 (fun _ _ => 0) [Some 0] [].
Definition u1 : list wev := firstn 6 late_u.
Definition u2 : list wev := skipn 6 late_u.
Definition d1 : list wev := firstn 7 plain_d.
Definition d2 : list wev := skipn 7 plain_d.
(** Passed on before the request is sent, and after. *)
Definition before_ (ds : nat -> nat -> option (list (nat * (nat * nat)))) : list J3 := ((dns E3 E3 ds d1 ++ upsw E3 E3 0 to_0 u1) ++ dns E3 E3 ds d2) ++ upsw E3 E3 0 to_0 u2.
Definition after_ : list J3 := passed d1 d2 late_u 0.
Definition nothing_ : nat -> nat -> option (list (nat * (nat * nat))) := fun _ _ => Some [].
Lemma late_ends : (forall r, Sound3 r (xs (conn late_u))) /\ Prompted (conn late_u) /\ Good3 (conn late_u).
Proof. change (conn late_u) with late_c. ends3. Qed.
Lemma late_whole : Whole_run3 late_u.
Proof. apply whole_run3; [vm_compute; reflexivity|no_takes|exact late_ends]. Qed.
Lemma plain_whole : Whole_run3 (d1 ++ d2).
Proof. unfold d1, d2. rewrite firstn_skipn. apply whole_run3; [vm_compute; reflexivity|no_takes|exact plain_ends3]. Qed.
Lemma u_split : u1 ++ u2 = late_u. Proof. apply firstn_skipn. Qed.
Lemma d_split : d1 ++ d2 = plain_d. Proof. apply firstn_skipn. Qed.
Lemma heard_1 : forallb (in_message 0 (heard AtClient 0 (xs (conn u1)))) (seq 0 5) = true. Proof. vm_compute. reflexivity. Qed.
Lemma heard_all : forallb (in_message 0 (heard AtClient 0 (xs (conn late_u)))) (seq 0 5) = true. Proof. vm_compute. reflexivity. Qed.
Lemma d1_plain : inner d1 = map MConn (conn d1). Proof. vm_compute. reflexivity. Qed.
Lemma d1_begun : begunb 0 (conn d1) = true. Proof. vm_compute. reflexivity. Qed.
Lemma before_dn ds : dn E3 E3 (before_ ds) = plain_d.
Proof. unfold before_. rewrite !dn_app, !(proj1 (dns_is _ _ _ _)), !(proj1 (upsw_is _ _ _ _ _)), !app_nil_r. exact d_split. Qed.
Lemma before_up ds c : ups E3 E3 c (before_ ds) = match c with 0 => late_u | _ => [] end.
Proof. unfold before_. rewrite !ups_app, !(proj2 (dns_is _ _ _ _)), !(proj2 (upsw_is _ _ _ _ _)), !app_nil_r. destruct c; [exact u_split|reflexivity]. Qed.
Lemma before_by ds : All_by E3 E3 ds (fun _ => to_0) (before_ ds).
Proof. intros e I. unfold before_ in I. rewrite !in_app_iff in I. destruct I as [[[I|I]|I]|I]; apply in_map_iff in I as (e0 & <- & _); reflexivity. Qed.
Definition from_ds (ds : nat -> nat -> option (list (nat * (nat * nat)))) : Prop := forall i p l c y p', ds i p = Some l -> In (c, (y, p')) l -> i = 0 /\ c = 0 /\ y = 0 /\ p' = p /\ p < 5.
Lemma before_run ds : from_ds ds -> JRun E3 E3 (before_ ds) /\ Goods E3 E3 (before_ ds).
Proof.
  intros Ok. destruct plain_whole as (Rd & Gd & _), late_whole as (Ru & Gu & _). pose proof (g_front _ lawful3 d1 d2 Rd) as R1. destruct nil3 as (G0 & _). change (g_run E3 late_u) in Ru. rewrite <- u_split in Ru. pose proof (g_front _ lawful3 u1 u2 Ru) as Ru1.
  assert (S1 : JRun E3 E3 (dns E3 E3 ds d1)) by (apply (dns_run E3 E3 lawful3 ds [] d1 (JR_here _ _)); [exact R1|left; exact (none_first d1 d2 plain_whole d1_plain)]).
  assert (A0 : Is_asked (side3 d1) 0) by (apply asked_by; [reflexivity|exact d1_begun]).
  assert (S2 : JRun E3 E3 (dns E3 E3 ds d1 ++ upsw E3 E3 0 to_0 u1)) by (apply (upsw_run E3 E3 lawful3); [exact S1|rewrite (proj2 (dns_is _ _ _ _)); exact Ru1|]; intros j i [= <-]; rewrite (proj1 (dns_is _ _ _ _)); exact A0).
  assert (S3 : JRun E3 E3 ((dns E3 E3 ds d1 ++ upsw E3 E3 0 to_0 u1) ++ dns E3 E3 ds d2)).
  { apply (dns_run E3 E3 lawful3); [exact S2|rewrite dn_app, (proj1 (dns_is _ _ _ _)), (proj1 (upsw_is _ _ _ _ _)), app_nil_r; exact Rd|right]. intros x p l c y p' E I. destruct (Ok _ _ _ _ _ _ E I) as (_ & -> & -> & -> & L).
    rewrite ups_app, (proj2 (dns_is _ _ _ _)), (proj2 (upsw_is _ _ _ _ _)). exact (head_heard u1 5 heard_1 _ L). }
  split.
  - apply (upsw_run E3 E3 lawful3); [exact S3|rewrite !ups_app, !(proj2 (dns_is _ _ _ _)), !(proj2 (upsw_is _ _ _ _ _)), !app_nil_r; exact Ru|]. intros j i [= <-]. rewrite !dn_app, !(proj1 (dns_is _ _ _ _)), !(proj1 (upsw_is _ _ _ _ _)), !app_nil_r.
    exact (asked_grows _ _ _ (g_grows _ lawful3 _ _ Rd) A0).
  - split; [rewrite before_dn, <- d_split; exact Gd|intros c; rewrite before_up; destruct c; [exact Gu|exact G0]].
Qed.
Lemma from_0_ok : from_ds (from_0 0). Proof. exact (from_0_in 0). Qed.
Lemma nothing_ok : from_ds nothing_. Proof. intros i p l c y p' [= <-] []. Qed.
Lemma closed3 (t : list J3) : dn E3 E3 t = plain_d -> (forall c, ups E3 E3 c t = match c with 0 => late_u | _ => [] end) -> ~ Final_open (QARead.std px) (QARead.std px) cl2 px cl2 px Http3 Http3 t.
Proof.
  intros Ed Eu. assert (K : forall w, Whole_run3 w -> (forall r, Sound3 r (xs (conn w))) /\ Prompted (conn w) /\ Good3 (conn w) -> ~ Unsettled_of Http3 (QARead.std px) cl2 px w) by (intros w (R & _) (S & P & G); apply settles_of; [exact R|repeat split; first [assumption|apply S|apply G]]).
  intros [X|(c & X)]; [change (Unsettled_of Http3 (QARead.std px) cl2 px (dn E3 E3 t)) in X|change (Unsettled_of Http3 (QARead.std px) cl2 px (ups E3 E3 c t)) in X].
  - rewrite Ed in X. refine (K _ _ plain_ends3 X). rewrite <- d_split. exact plain_whole.
  - rewrite Eu in X. destruct c; [exact (K _ late_whole late_ends X)|exact (proj2 (plain_nil Http3 _ _ _) X)].
Qed.
Lemma quiet3 (t : list J3) : dn E3 E3 t = plain_d -> (forall c, ups E3 E3 c t = match c with 0 => late_u | _ => [] end) -> ~ Desync_on (side3o (dn E3 E3 t)) /\ forall c, ~ Desync_on (side3o (ups E3 E3 c t)).
Proof. intros Ed Eu. rewrite Ed, <- d_split. split; [apply plain_whole|]. intros c. rewrite Eu. destruct c; [apply late_whole|apply nil3]. Qed.
(** Each octet passed on is from the response to the request sent for its own. *)
Lemma right_ones (t : list J3) : dn E3 E3 t = plain_d -> (forall c, ups E3 E3 c t = match c with 0 => late_u | _ => [] end) -> All_by E3 E3 (from_0 0) (fun _ => to_0) t -> ~ FL_mis0 E3 E3 side3o side3o t.
Proof.
  intros Ed Eu By (x & p & q & i & c & y & p' & F & A & (l & Rl & I) & H). apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By) in Rl. destruct (from_0_in _ _ _ _ _ _ _ (eq_sym Rl) I) as (-> & -> & -> & -> & _). cbn beta in H. rewrite Ed in F, A. rewrite (Eu 0) in H.
  assert (Md : makes (inner plain_d) = [Some 0]) by (vm_compute; reflexivity). destruct F as (j0 & F & ->). apply asks3o_is in A as (Q & _). injection Q as ->. rewrite (one_make _ _ _ _ _ _ Md F) in H.
  destruct (one_open late_u 0 (firstn 2 (inner late_u)) (skipn 3 (inner late_u)) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as [Un _].
  destruct H as [Z|(q' & j & o & _ & _ & S & Ne)]; [apply (Un _ _ Z), openb_is; vm_compute; reflexivity|]. apply (TRLinkEx.by_sent _ _ _ _ _ _ _ _ By) in S. injection S as ->. now apply Ne.
Qed.
Lemma after_facts : JRun E3 E3 after_ /\ Goods E3 E3 after_ /\ On_record E3 E3 after_ /\ dn E3 E3 after_ = plain_d /\ (forall c, ups E3 E3 c after_ = match c with 0 => late_u | _ => [] end).
Proof.
  destruct (passed_run d1 d2 late_u 0 plain_whole late_whole d1_begun heard_all d1_plain) as (R & G & O). split; [exact R|]. split; [exact G|]. split; [exact O|]. split; [unfold after_; rewrite passed_dn; exact d_split|exact (passed_up d1 d2 late_u 0)].
Qed.
Lemma after_safe : SafeF Http3 Http3 after_.
Proof.
  destruct after_facts as (R & G & _ & Ed & Eu). split; [|exact (closed3 _ Ed Eu)]. destruct (quiet3 _ Ed Eu) as [Qd Qu]. intros X. apply (fin _ R G) in X as [X|[(c & X)|[X|(c & j & X)]]]; [exact (Qd X)|exact (Qu c X)|exact (right_ones _ Ed Eu (passed_by d1 d2 late_u 0) X)|].
  refine (passed_early d1 d2 late_u 0 plain_whole d1_plain c j _ _ X); [vm_compute; reflexivity|]. intros i p j0 F. refine (one_make _ _ _ _ _ _ _ F). vm_compute. reflexivity.
Qed.
Lemma recorded3 ds (t : list J3) : All_by E3 E3 ds (fun _ => to_0) t -> (forall x p, ds x p <> None) -> On_record E3 E3 t.
Proof. intros By N. split; [intros x p X; apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By) in X; exact (N _ _ (eq_sym X))|intros c j X; apply (TRLinkEx.by_sent _ _ _ _ _ _ _ _ By) in X; discriminate X]. Qed.
Lemma from_0_some x p : from_0 0 x p <> None.
Proof. unfold from_0. destruct ((x =? 0) && (p <? 5)); discriminate. Qed.
Lemma before_early : Early E3 E3 side3o side3o (before_ (from_0 0)) 0 0.
Proof.
  destruct (before_run _ from_0_ok) as [R G]. unfold before_ in *. apply early_more. pose proof (jrun_front _ _ _ _ R) as R1. pose proof (goods_front _ _ lawful3 lawful3 _ _ G) as G1. set (t := (dns E3 E3 (from_0 0) d1 ++ upsw E3 E3 0 to_0 u1) ++ dns E3 E3 (from_0 0) d2) in *.
  assert (By : All_by E3 E3 (from_0 0) (fun _ => to_0) t) by (intros e I; apply (before_by (from_0 0)); unfold before_; apply in_or_app; now left).
  assert (Ed : dn E3 E3 t = plain_d) by (unfold t; rewrite !dn_app, !(proj1 (dns_is _ _ _ _)), !(proj1 (upsw_is _ _ _ _ _)), !app_nil_r; exact d_split).
  assert (Eu : ups E3 E3 0 t = u1) by (unfold t; rewrite !ups_app, !(proj2 (dns_is _ _ _ _)), !(proj2 (upsw_is _ _ _ _ _)), !app_nil_r; reflexivity).
  assert (Fd : Made_for Begun plain_d 0 0 0) by (refine (for_begun _ _ _ _ (firstn 7 plain_c) _ _); vm_compute; reflexivity).
  assert (Fu : Made_for Opened u1 0 0 0) by (refine (for_opened _ _ _ _ (firstn 2 late_c) _ _); vm_compute; reflexivity).
  refine (unbegun_early _ _ _ _ lawful3 lawful3 lawful3o lawful3o (wider_of (QARead.std px) cl2 px Http3) t 0 0 0 0 0 ((0, true), 0) 0 R1 G1 _ _ _ _ _ _).
  - apply (drew_by E3 E3 lawful3 _ _ _ _ _ _ _ _ By R1). rewrite Ed. split; [left; exists ((0, true), 0), 0; auto|]. exists [(0, (0, 0))]. split; [reflexivity|now left].
  - exists ((0, true), 0), 0. split; [|reflexivity]. rewrite Ed. now apply for_wider.
  - intros (l & p & n & X & Y). rewrite Eu in X, Y. assert (Ru : g_run E3 (u1 ++ u2)) by (rewrite u_split; exact (proj1 late_whole)). assert (Gr : Grows (side3o u1) (side3o (u1 ++ u2))) by exact (g_grows _ lawful3o u1 u2 Ru). rewrite u_split in Gr.
    refine (sound_sourced (conn late_u) (proj1 late_ends) _). exists l, p, n. split; [exact (gr_took _ _ Gr _ _ _ X)|exact (gr_unsent _ _ Gr _ _ Y)].
  - cbn beta. rewrite Eu. exists 0. auto.
  - cbn beta. rewrite Eu. apply K_asked; [reflexivity|]. apply openb_is. vm_compute. reflexivity.
  - cbn beta. rewrite Eu. intros A. apply asked_begunb in A. vm_compute in A. discriminate A.
Qed.
Theorem moment_matters : exists s t : list J3, JRun E3 E3 s /\ Goods E3 E3 s /\ On_record E3 E3 s /\ JRun E3 E3 t /\ Goods E3 E3 t /\ On_record E3 E3 t /\ Same_seen Http3 Http3 s t /\
  (forall c j o, snt_ E3 E3 s c j o <-> snt_ E3 E3 t c j o) /\ (forall x p c y p', drew_ E3 E3 s x p c y p' <-> drew_ E3 E3 t x p c y p') /\ (exists x p c y p', drew_ E3 E3 s x p c y p') /\
  SafeF Http3 Http3 s /\ ViolF Http3 Http3 t.
Proof.
  destruct after_facts as (R & G & O & Ed & Eu). destruct (before_run _ from_0_ok) as [R' G']. assert (By : All_by E3 E3 (from_0 0) (fun _ => to_0) after_) by exact (passed_by d1 d2 late_u 0).
  exists after_, (before_ (from_0 0)).
  do 3 (split; [assumption|]). split; [exact R'|]. split; [exact G'|]. split; [exact (recorded3 _ _ (before_by _) from_0_some)|]. split; [split; [exact (eq_trans Ed (eq_sym (before_dn _)))|intros c; exact (eq_trans (Eu c) (eq_sym (before_up _ c)))]|].
  split; [|split; [|split; [|split; [exact after_safe|]]]].
  - intros c j o. rewrite (snt_by E3 E3 lawful3 _ _ _ _ _ _ By R), (snt_by E3 E3 lawful3 _ _ _ _ _ _ (before_by _) R'), Eu, before_up. reflexivity.
  - intros x p c y p'. rewrite (drew_by E3 E3 lawful3 _ _ _ _ _ _ _ _ By R), (drew_by E3 E3 lawful3 _ _ _ _ _ _ _ _ (before_by _) R'), Ed, before_dn. reflexivity.
  - exists 0, 0, 0, 0, 0. apply (drew_by E3 E3 lawful3 _ _ _ _ _ _ _ _ By R). rewrite Ed. split; [|exists [(0, (0, 0))]; split; [reflexivity|now left]].
    destruct plain_whole as ((s & Rs) & _). rewrite d_split in Rs. refine (made_by plain_d s 0 0 _ Rs _). vm_compute. reflexivity.
  - apply (fin _ R' G'). right. right. right. exists 0, 0. exact before_early.
Qed.
Theorem soon_only : let s := before_ nothing_ in let t := before_ (from_0 0) in Widens E3 E3 s t /\ JRun E3 E3 t /\ Goods E3 E3 t /\ On_record E3 E3 s /\ On_record E3 E3 t /\ SafeF Http3 Http3 s /\ ViolF Http3 Http3 t /\
  ~ FL_mis0 E3 E3 side3o side3o t /\ SentF E3 E3 side3o side3o s 0 0 (ClientRequest 0) /\ SentF E3 E3 side3o side3o t 0 0 ProxyOwn /\ ~ SentF E3 E3 side3o side3o t 0 0 (ClientRequest 0).
Proof.
  cbn zeta. destruct (before_run _ from_0_ok) as [R G]. destruct (before_run _ nothing_ok) as [Rs Gs]. pose proof before_early as Er.
  assert (W : Widens E3 E3 (before_ nothing_) (before_ (from_0 0))).
  { assert (N : forall x p, No_less (nothing_ x p) (from_0 0 x p)) by (intros x p; unfold from_0, nothing_; destruct ((x =? 0) && (p <? 5)); eexists; (split; [reflexivity|intros z []])). unfold before_. apply widens_upsw, widens_dns; [exact N|]. apply widens_upsw. exact (widens_dns E3 E3 [] [] _ _ d1 N (W_here _ _)). }
  assert (Nd : forall x p c y p', ~ drew_ E3 E3 (before_ nothing_) x p c y p') by (intros x p c y p' D; apply (drew_by E3 E3 lawful3 _ _ _ _ _ _ _ _ (before_by _) Rs) in D as (_ & l & [= <-] & [])).
  assert (Ne : forall c j, ~ Early E3 E3 side3o side3o (before_ nothing_) c j) by (intros c j E; apply (early_by E3 E3 side3o side3o lawful3 _ _ _ Rs) in E as (x & p & y & p' & D & _); exact (Nd _ _ _ _ _ D)).
  assert (S0 : SentF E3 E3 side3o side3o (before_ nothing_) 0 0 (ClientRequest 0)).
  { right. split; [apply Ne|]. apply (snt_by E3 E3 lawful3 _ _ _ _ _ _ (before_by _) Rs). split; [|reflexivity]. rewrite before_up. apply asked_by; [reflexivity|]. vm_compute. reflexivity. }
  split; [exact W|]. split; [exact R|]. split; [exact G|]. split; [apply (recorded3 _ _ (before_by _)); discriminate|]. split; [exact (recorded3 _ _ (before_by _) from_0_some)|]. split; [|split; [|split; [|split; [exact S0|]]]].
  - split; [|exact (closed3 _ (before_dn _) (before_up _))]. destruct (quiet3 _ (before_dn nothing_) (before_up nothing_)) as [Qd Qu]. intros X. apply (fin _ Rs Gs) in X as [X|[(c & X)|[(x & p & q & i & c & y & p' & _ & _ & D & _)|(c & j & X)]]]; [exact (Qd X)|exact (Qu c X)|exact (Nd _ _ _ _ _ D)|exact (Ne _ _ X)].
  - apply (fin _ R G). right. right. right. exists 0, 0. exact Er.
  - exact (right_ones _ (before_dn _) (before_up _) (before_by _)).
  - apply (sentf_flips E3 E3 side3o side3o (before_ nothing_) (before_ (from_0 0)) 0 0 (ClientRequest 0) S0); [discriminate|exact Er].
Qed.
