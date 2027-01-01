(** * FS-S10-C: SD 2.2 through an intermediary: the executions of before
      (S10-C09)

    - [nine_same]: the seven tales of [TRLinkNine.nine_seen], for each of
      the nine pairs: both versions give one verdict of each, and nothing
      is open.  [Join_safe] of the one with nothing on record as well: so
      [Safe] does not say that the sources are right, and a report has to
      say whether they are known ([nine_record]);
    - [lift_dn], [lift_up]: a connection as the client's of an intermediary
      that answers all by itself, or as the one to a server, whatever the
      version of the other side.  [carried_one]: the whole has the verdict
      of it, by both versions ([Carried]);
    - [changed]: where the versions differ: the header section for a HEAD;
      [kept_viol]: the ten of HSD-III; [kept_safe]: the controls that are
      executions of the standard reading.
    Not here: the twenty of [TRLinkHist.of_line], [trunc] and [chop], for
    one of their ends does not read by the standard, and so they are no
    executions of these kinds of connection.  [FSCandEx] has their
    verdicts.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXPairEx QARead QABound TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRLinkEx TRLinkNine FSEnd FSEnd21 FSCandSide FSCandState FSCandEx FSJoin FSJoinState.
From FvHttp Require TRMade1 TRMade2 TRMade3 TRMade3Ex TRMade2Ex TRLinkHist TRNeed TRHistEx HSDStrict HSDHead2 HSDIdle2 HSDLate HSDClose HSDIdle HSDSent HSDHead HXOrder HXOrderEx HSDOne HSDH1 HSIdle HSRefuse HSLimit HXOrder FSHead FSHead21 FSEndEx.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The seven tales *)
Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Local Abbreviation E2_ := (engine22_of (QARead.std px) cl2 px).
Local Abbreviation So := (QABound.solid_std px).
Local Abbreviation law := (lawful_of (QARead.std px) cl2 px So).
Local Abbreviation to_ vd vu := (to22 (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Viol_ vd vu := (Join_viol (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Safe_ vd vu := (Join_safe (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation Open_ vd vu := (Join_open (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
(** Neither an end of the old kind nor one that is open. *)
Definition Plain_ends v r c s (w : list (g_ev (engine_of r c s v))) : Prop := ~ Edge_of r c s v w /\ ~ Unsettled_of v r c s w.
Lemma plain1 r c s w : no_edge (TRMade1.conn w) = true -> Plain_ends Http1 r c s w.
Proof.
  intros H. apply no_edge_is in H as [_ N]. split; [|intros (g & X & _); exact (N g X)]. intros (g & l & a & i & f & a' & I & _ & K & L). apply (N g). exists l, a, i, f, a'. auto.
Qed.
Lemma plain2 r c s w : TRMade2.conn w = TRMade2Ex.two_c -> Plain_ends Http2 r c s w.
Proof. intros H. split; [intros []|]. cbn. apply same_closed2. rewrite H. exact (proj1 TRMade2Ex.two_co). Qed.
Lemma plain3 r c s w : g_run engine3 w -> TRMade3.conn w = HSH3Core.mix_c -> Plain_ends Http3 r c s w.
Proof. intros (b & R) H. split; [intros []|]. destruct TRMade3Ex.mix_ends as (_ & Sd & Pr & _). cbn. apply (same_closed3 _ _ R); now rewrite H. Qed.
Lemma plain_nil v r c s : Plain_ends v r c s [].
Proof.
  destruct v.
  - apply plain1. reflexivity.
  - split; [intros []|]. cbn. apply same_closed2. intros []; reflexivity.
  - split; [intros []|]. cbn. refine (same_closed3 [] _ (TRMade3.W_here) _ _).
    + intros w. split; [split; [reflexivity|intros t1 t2 ? ? ? ? E; destruct t1; discriminate E]|intros i x []].
    + intros who i t1 t2 E. destruct t1; discriminate E.
Qed.

(** The connections of the samples. *)
Definition Of_sample v (S : Sample (E_ v)) (w : list (g_ev (E_ v))) : Prop := w = [] \/ w = z_ask S ++ z_say S ++ [z_use0 S] \/ w = z_ask S ++ z_say S ++ [z_use1 S] \/ w = z_ask S ++ z_lost S.
Lemma samples_plain v w : Of_sample v (sample_of v) w -> Plain_ends v (QARead.std px) cl2 px w.
Proof.
  intros [->|H]; [apply plain_nil|].
  assert (R : g_run (E_ v) w) by (destruct H as [->|[->| ->]]; [apply (z_run _ (sample_of v)); now left|apply (z_run _ (sample_of v)); now right|apply (z_none _ (sample_of v))]).
  destruct v.
  - apply plain1. destruct H as [->|[->| ->]]; vm_compute; reflexivity.
  - apply plain2. destruct H as [->|[->| ->]]; vm_compute; reflexivity.
  - apply plain3; [exact R|]. destruct H as [->|[->| ->]]; vm_compute; reflexivity.
Qed.
Section Nine.
Variables vd vu : version.
Local Abbreviation A := (sample_of vd).
Local Abbreviation B := (sample_of vu).
Lemma told_alike t up0 u : Told _ _ A B t up0 u -> u = z_use0 A \/ u = z_use1 A -> up0 = z_ask B ++ z_say B ++ [z_use0 B] \/ up0 = z_ask B ++ z_lost B ->
  Nine vd vu t /\ JRun (E2_ vd) (E2_ vu) (to_ vd vu t) /\ Goods (E2_ vd) (E2_ vu) (to_ vd vu t) /\ (Link_desync (E_ vd) (E_ vu) t <-> Viol_ vd vu (to_ vd vu t)) /\ ~ Open_ vd vu (to_ vd vu t).
Proof.
  intros (R & G & D & U & Nd & Nu) Hu H0. split; [split; [exact R|]; split; [exact G|]; split; [exact Nd|exact Nu]|]. split; [now apply to22_run|]. split; [now apply to22_goods|].
  assert (Pd : Plain_ends vd (QARead.std px) cl2 px (dn _ _ t)) by (apply samples_plain; rewrite D; destruct Hu as [->| ->]; [right; left|right; right; left]; reflexivity).
  assert (Pu : forall c, Plain_ends vu (QARead.std px) cl2 px (ups _ _ c t)) by (intros c; apply samples_plain; rewrite U; destruct c as [|[|c]]; [destruct H0 as [->| ->]; [right; left|do 3 right]; reflexivity|right; left; reflexivity|now left]).
  split.
  - unfold Join_viol. rewrite (join_old_new _ _ _ _ _ _ So So vd vu t R G). split; [intros [X|[X|(c & X)]]; [exact X|destruct (proj1 Pd X)|destruct (proj1 (Pu c) X)]|now left].
  - unfold Join_open. intros [X|(c & X)].
    + apply (proj2 Pd). rewrite <- (to22_dn (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu t). exact X.
    + apply (proj2 (Pu c)). rewrite <- (to22_ups (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu c t). exact X.
Qed.
(** Both versions, and nothing open. *)
Definition Both_bad t : Prop := Nine vd vu t /\ On_record _ _ t /\ Link_desync _ _ t /\ JRun _ _ (to_ vd vu t) /\ Goods _ _ (to_ vd vu t) /\ Viol_ vd vu (to_ vd vu t) /\ ~ Open_ vd vu (to_ vd vu t).
Definition Both_good t : Prop := Nine vd vu t /\ ~ Link_desync _ _ t /\ JRun _ _ (to_ vd vu t) /\ Goods _ _ (to_ vd vu t) /\ Safe_ vd vu (to_ vd vu t).
Theorem nine_same : exists right_ wrong_ tail_ own_ unknown_ detour_ lost_ : list (jev (E_ vd) (E_ vu)),
  Both_good right_ /\ On_record _ _ right_ /\ Both_bad wrong_ /\ Both_bad tail_ /\ Both_good own_ /\ On_record _ _ own_ /\ Both_good unknown_ /\ ~ On_record _ _ unknown_ /\ Both_bad detour_ /\ Both_bad lost_ /\
  Same_seen vd vu wrong_ right_ /\ Same_seen vd vu wrong_ unknown_.
Proof.
  pose proof (law vd) as La. pose proof (law vu) as Lb. pose proof (lane_dec vd) as Ld.
  assert (Bad : forall t up0 u, Told _ _ A B t up0 u -> u = z_use0 A \/ u = z_use1 A -> up0 = z_ask B ++ z_say B ++ [z_use0 B] \/ up0 = z_ask B ++ z_lost B -> On_record _ _ t -> Link_desync _ _ t -> Both_bad t).
  { intros t up0 u T Hu H0 O D. destruct (told_alike _ _ _ T Hu H0) as (N & R & G & V & X). split; [exact N|]. split; [exact O|]. split; [exact D|]. split; [exact R|]. split; [exact G|]. split; [exact (proj1 V D)|exact X]. }
  assert (Good : forall t up0 u, Told _ _ A B t up0 u -> u = z_use0 A \/ u = z_use1 A -> up0 = z_ask B ++ z_say B ++ [z_use0 B] \/ up0 = z_ask B ++ z_lost B -> ~ Link_desync _ _ t -> Both_good t).
  { intros t up0 u T Hu H0 D. destruct (told_alike _ _ _ T Hu H0) as (N & R & G & V & X). split; [exact N|]. split; [exact D|]. split; [exact R|]. split; [exact G|]. split; [intros Y; exact (D (proj2 V Y))|exact X]. }
  assert (Sm : forall t t' up0 u, Told _ _ A B t up0 u -> Told _ _ A B t' up0 u -> Same_seen vd vu t t') by (intros t t' up0 u (_ & _ & E & F & _) (_ & _ & E' & F' & _); split; [now rewrite E, E'|intros c; now rewrite F, F']).
  destruct (right_fine _ _ La Lb A B Ld) as (T1 & O1 & N1 & _). destruct (wrong_seen _ _ La Lb A B Ld) as (T2 & O2 & D2 & _). destruct (tail_seen _ _ La Lb A B Ld) as (T3 & O3 & D3 & _).
  destruct (own_fine _ _ La Lb A B Ld) as (T4 & O4 & N4 & _). destruct (unknown_quiet _ _ La Lb A B Ld) as (T5 & N5 & _ & R5 & _). destruct (detour_seen _ _ La Lb A B Ld) as (T6 & O6 & D6 & _). destruct (lost_seen _ _ La Lb A B Ld) as (T7 & O7 & D7 & _).
  do 7 eexists. split; [exact (Good _ _ _ T1 (or_introl eq_refl) (or_introl eq_refl) N1)|]. split; [exact O1|]. split; [exact (Bad _ _ _ T2 (or_introl eq_refl) (or_introl eq_refl) O2 D2)|]. split; [exact (Bad _ _ _ T3 (or_introl eq_refl) (or_introl eq_refl) O3 D3)|].
  split; [exact (Good _ _ _ T4 (or_introl eq_refl) (or_introl eq_refl) N4)|]. split; [exact O4|]. split; [exact (Good _ _ _ T5 (or_introl eq_refl) (or_introl eq_refl) N5)|]. split; [intros [Q _]; exact (Q _ _ R5)|].
  split; [exact (Bad _ _ _ T6 (or_intror eq_refl) (or_introl eq_refl) O6 D6)|]. split; [exact (Bad _ _ _ T7 (or_introl eq_refl) (or_intror eq_refl) O7 D7)|]. split; [exact (Sm _ _ _ _ T2 T1)|exact (Sm _ _ _ _ T2 T5)].
Qed.
(** Safe, and the very same connections with a desync: what is seen does
    not tell them apart, so a report has to say if the sources are known. *)
Corollary nine_record : exists t t', Safe_ vd vu (to_ vd vu t) /\ ~ On_record _ _ t /\ Viol_ vd vu (to_ vd vu t') /\ Same_seen vd vu t' t.
Proof. destruct nine_same as (_ & w & _ & _ & k & _ & _ & _ & _ & (_ & _ & _ & _ & _ & V & _) & _ & _ & _ & (_ & _ & _ & _ & S) & O & _ & _ & _ & X). exists k, w. auto. Qed.
End Nine.

(** ** One connection, and an intermediary around it *)
Section Lift.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
(** It makes all its responses itself, and its requests. *)
Definition lift_dn (w : list (g_ev a)) : list (jev a b) := dns a b (fun _ _ => Some []) w.
Definition lift_up (w : list (g_ev b)) : list (jev a b) := upsw a b 0 (fun _ => Some ProxyOwn) w.
Lemma lift_dn_is w : g_run a w -> g_good a w -> g_good b [] -> ~ Desync_on (g_side b []) ->
  let t := lift_dn w in JRun a b t /\ Goods a b t /\ On_record a b t /\ dn a b t = w /\ (forall c, ups a b c t = []) /\ (Link_desync a b t <-> Desync_on (g_side a w)).
Proof.
  intros R G G0 N0 t. destruct (dns_is a b (fun _ _ => Some []) w) as [D U]. assert (Rt : JRun a b t) by (apply (dns_run a b La (fun _ _ => Some []) [] w (JR_here _ _)); [exact R|right; intros x p l c y p' [= <-] []]).
  assert (Gt : Goods a b t) by (split; [unfold t, lift_dn; rewrite D; exact G|intros c; unfold t, lift_dn; rewrite U; exact G0]).
  assert (By : All_by a b (fun _ _ => Some []) (fun _ _ => Some ProxyOwn) t) by (intros e I; unfold t, lift_dn, dns in I; apply in_map_iff in I as (e0 & <- & _); reflexivity).
  split; [exact Rt|]. split; [exact Gt|]. split; [split; [intros x p X; apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By) in X; discriminate X|intros c j X; apply (TRLinkEx.by_sent _ _ _ _ _ _ _ _ By) in X; discriminate X]|]. split; [exact D|]. split; [exact U|].
  rewrite (link_is _ _ La Lb _ Rt Gt). unfold t, lift_dn at 1. rewrite D. split; [|now left]. intros [X|[(c & X)|(x & p & q & i & c & y & p' & _ & _ & (l & Rl & I) & _)]]; [exact X|unfold t, lift_dn in X; rewrite U in X; destruct (N0 X)|]. apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By) in Rl. injection Rl as ->. destruct I.
Qed.
Lemma lift_up_is w : g_run b w -> g_good b w -> g_good a [] -> ~ Desync_on (g_side a []) -> g_good b [] -> ~ Desync_on (g_side b []) ->
  let t := lift_up w in JRun a b t /\ Goods a b t /\ On_record a b t /\ dn a b t = [] /\ (forall c, ups a b c t = match c with 0 => w | _ => [] end) /\ (Link_desync a b t <-> Desync_on (g_side b w)).
Proof.
  intros R G Ga Na Gb Nb t. destruct (upsw_is a b 0 (fun _ => Some ProxyOwn) w) as [D U0]. assert (U : forall c, ups a b c t = match c with 0 => w | _ => [] end) by (intros c; unfold t, lift_up; rewrite U0; now destruct c).
  assert (Rt : JRun a b t) by (apply (upsw_run a b Lb 0 (fun _ => Some ProxyOwn) [] w (JR_here _ _)); [exact R|discriminate]).
  assert (Gt : Goods a b t) by (split; [unfold t, lift_up; rewrite D; exact Ga|intros c; rewrite U; destruct c; assumption]).
  assert (By : All_by a b (fun _ _ => Some []) (fun _ _ => Some ProxyOwn) t) by (intros e I; unfold t, lift_up, upsw in I; apply in_map_iff in I as (e0 & <- & _); reflexivity).
  split; [exact Rt|]. split; [exact Gt|]. split; [split; [intros x p X; apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By) in X; discriminate X|intros c j X; apply (TRLinkEx.by_sent _ _ _ _ _ _ _ _ By) in X; discriminate X]|]. split; [exact D|]. split; [exact U|].
  rewrite (link_is _ _ La Lb _ Rt Gt). unfold t, lift_up at 1. rewrite D. split.
  - intros [X|[(c & X)|(x & p & q & i & c & y & p' & _ & _ & (l & Rl & I) & _)]]; [destruct (Na X)|rewrite U in X; destruct c; [exact X|destruct (Nb X)]|]. apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By) in Rl. injection Rl as ->. destruct I.
  - intros X. right. left. exists 0. rewrite U. exact X.
Qed.
End Lift.
Lemma nothing_yet v : g_good (E_ v) [] /\ ~ Desync_on (g_side (E_ v) []) /\ ~ Desync_on (side22_of (QARead.std px) cl2 px v []).
Proof.
  destruct (nil_good _ (law v) (sample_of v)) as [G N]. split; [exact G|]. split; [exact N|]. intros D. apply N. apply (split_of _ _ _ So v []); [exact (g_here _ (law v))|now left].
Qed.

(** *** What is carried *)
Lemma cast_lift_dn a b sa sb w : cast a b sa sb (lift_dn a b w) = lift_dn (with_side a sa) (with_side b sb) w.
Proof. unfold cast, lift_dn, dns. rewrite map_map. reflexivity. Qed.
Lemma cast_lift_up a b sa sb w : cast a b sa sb (lift_up a b w) = lift_up (with_side a sa) (with_side b sb) w.
Proof. unfold cast, lift_up, upsw. rewrite map_map. reflexivity. Qed.
Section Carry.
Variables (r : rule) (c : ccfg) (s : scfg).
Hypothesis Sr : Solid r.
(** The verdicts of [t] are those of the one HTTP/1.1 connection [e]. *)
Definition Same_as (e : list TRMade1.rev1) (vd vu : version) (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg) (t : list (jev (engine_of rd cd sd vd) (engine_of ru cu su vu))) : Prop :=
  let u := to22 rd ru cd sd cu su vd vu t in JRun _ _ t /\ Goods _ _ t /\ On_record _ _ t /\ JRun _ _ u /\ Goods _ _ u /\ (Link_desync _ _ t <-> Desync_on (pledge1 r c s e)) /\
  (Join_viol rd ru cd sd cu su vd vu u <-> Viol r c s e) /\ (Join_pending rd ru cd sd cu su vd vu u <-> Pending r c s e) /\ (Join_safe rd ru cd sd cu su vd vu u <-> Safe r c s e).
Definition Carried (e : list TRMade1.rev1) : Prop := forall v : version,
  (exists t : list (jev (engine_of r c s Http1) (E_ v)), dn _ _ t = e /\ (forall k, ups _ _ k t = []) /\ Same_as e Http1 v r (QARead.std px) c s cl2 px t) /\
  (exists t : list (jev (E_ v) (engine_of r c s Http1)), dn _ _ t = [] /\ (forall k, ups _ _ k t = match k with 0 => e | _ => [] end) /\ Same_as e v Http1 (QARead.std px) r cl2 px c s t).
Lemma states_by {V P S V' U U' : Prop} : (V <-> V') -> (U <-> U') -> (P <-> ~ V' /\ U') -> (S <-> ~ V' /\ ~ U') -> (V <-> V') /\ (~ V /\ U <-> P) /\ (~ V /\ ~ U <-> S).
Proof. tauto. Qed.
Lemma nothing1 : ~ Desync_on (pledge1 r c s []) /\ ~ Viol r c s [].
Proof.
  assert (N : ~ Desync_on (pledge1 r c s [])); [|split; [exact N|intros D; apply N; apply (split_of r c s Sr Http1 []); [exact (g_here _ (lawful_of r c s Sr Http1))|left; exact D]]].
  change ([] : list (g_ev (engine_of r c s Http1))) with (TRLinkHist.enrich [] []). apply TRLinkHist.owned_fine; [vm_compute; reflexivity|]. apply TRLinkHist.calm_bound; [vm_compute; reflexivity|].
  refine (proj2 (TRNeed.fine_none_ cl2 origin2 [] _ (XR_here _ _) _)). vm_compute. reflexivity.
Qed.
Theorem carried_one e : (exists b, TRMade1.RRun r c s e b) -> Carried e.
Proof.
  intros Re v. destruct (nothing_yet v) as (Gv & Nv & Nv2). destruct nothing1 as [N1 N2].
  pose proof (lawful_of r c s Sr Http1) as L1. pose proof (lawful22_of r c s Sr Http1) as L1'. pose proof (law v) as Lv. pose proof (lawful22_of (QARead.std px) cl2 px So v) as Lv'.
  split.
  - destruct (lift_dn_is (engine_of r c s Http1) (E_ v) L1 Lv e Re I Gv Nv) as (R & G & O & D & U & V). pose proof (lift_dn_is (engine22_of r c s Http1) (E2_ v) L1' Lv' e Re I Gv Nv2) as (_ & _ & _ & _ & _ & V').
    exists (lift_dn (engine_of r c s Http1) (E_ v) e). split; [exact D|]. split; [exact U|]. split; [exact R|]. split; [exact G|]. split; [exact O|]. split; [now apply to22_run|]. split; [now apply to22_goods|]. split; [exact V|].
    refine (@states_by _ _ _ _ _ (Unsettled (TRMade1.conn e)) _ _ _ _); [unfold Join_viol, to22; rewrite cast_lift_dn; exact V'| |reflexivity|reflexivity].
    unfold Join_open. rewrite to22_dn, D. split; [intros [X|(k & X)]; [exact X|rewrite to22_ups, U in X; destruct (proj2 (plain_nil v _ _ _) X)]|intros X; left; exact X].
  - destruct (lift_up_is (E_ v) (engine_of r c s Http1) Lv L1 e Re I Gv Nv I N1) as (R & G & O & D & U & V). pose proof (lift_up_is (E2_ v) (engine22_of r c s Http1) Lv' L1' e Re I Gv Nv2 I N2) as (_ & _ & _ & _ & _ & V').
    exists (lift_up (E_ v) (engine_of r c s Http1) e). split; [exact D|]. split; [exact U|]. split; [exact R|]. split; [exact G|]. split; [exact O|]. split; [now apply to22_run|]. split; [now apply to22_goods|]. split; [exact V|].
    refine (@states_by _ _ _ _ _ (Unsettled (TRMade1.conn e)) _ _ _ _); [unfold Join_viol, to22; rewrite cast_lift_up; exact V'| |reflexivity|reflexivity].
    unfold Join_open. rewrite to22_dn, D. split; [intros [X|(k & X)]; [destruct (proj2 (plain_nil v _ _ _) X)|rewrite to22_ups, U in X; destruct k; [exact X|destruct (proj2 (plain_nil Http1 r c s) X)]]|intros X; right; exists 0; rewrite to22_ups, U; exact X].
Qed.
End Carry.

(** ** Where the versions differ, and where not *)
Section Changed.
Import FSHead FSHead21 FSEndEx HSIdle HSRefuse HSDHead HSDSent HSDH1 HSDHead2 HSDIdle HSDIdle2 HSDLate HSDClose HSDStrict TRLinkHist.
Local Abbreviation cz := cl_should.
Local Abbreviation dz := origin_late.
(** With any version on the other side, and on either side: the verdict of
    SD 2.1, and the state by the candidate. *)
Definition Was_bad r c s e : Prop := Carried r c s e /\ Desync_on (pledge1 r c s e).
Theorem changed : (Was_bad (std dz) cz dz (told head8s) /\ Safe (std dz) cz dz (told head8s)) /\ (Was_bad (std dz) cz dz (told head8o) /\ Safe (std dz) cz dz (told head8o)) /\
  (Was_bad (std dz) cz dz (told head8r) /\ Pending (std dz) cz dz (told head8r)).
Proof.
  destruct head8s_state as (R1 & J1 & S1), head8o_state as (R2 & J2 & S2), head8r_state as (R3 & J3 & _ & S3 & _).
  split; [|split]; (split; [split; [now apply carried_one; [apply QABound.solid_std|]|assumption]|assumption]).
Qed.
Theorem kept_viol : Forall (fun t => exists c d, Was_bad (std d) c d (enrich (in_turn t) t) /\ Viol (std d) c d (enrich (in_turn t) t)) [head8; head8c; head8w; head8k; head9] /\
  Forall (fun t => exists c d, Was_bad (std d) c d (enrich [] t) /\ Viol (std d) c d (enrich [] t)) [TRNeed.stray_; idle2_; late_; closed_; pipe_].
Proof.
  destruct ten_run as [T1 T2]. rewrite Forall_forall in T1, T2. split; apply Forall_forall; intros t I.
  - destruct (T1 _ I) as (c & d & R). exists c, d. destruct (heads_both (std d) c d t I _ (enrich_conn (in_turn t) t)) as [J V]. split; [split; [apply carried_one; [apply QABound.solid_std|exact R]|exact J]|exact V].
  - destruct (T2 _ I) as (c & d & R). exists c, d. destruct (idle_both (std d) c d t I) as (_ & J & V). split; [split; [apply carried_one; [apply QABound.solid_std|exact R]|exact J]|exact V].
Qed.
(** Nothing in either version. *)
Theorem kept_safe : Forall (fun e => exists c d, Carried (std d) c d e /\ ~ Desync_on (pledge1 (std d) c d e) /\ Safe (std d) c d e) [enrich (srcs HXOrderEx.straight) (HXOrder.wire HXOrderEx.straight); enrich (srcs HXOrderEx.ahead) (HXOrder.wire HXOrderEx.ahead); told unread_cut].
Proof.
  assert (K : forall c d t b l, HFXRun.XRun c d t b -> Calm t l -> no_edge t = true -> exists c d, Carried (std d) c d (enrich l t) /\ ~ Desync_on (pledge1 (std d) c d (enrich l t)) /\ Safe (std d) c d (enrich l t)).
  { intros c d t b l X [T S] N. exists c, d. split; [apply carried_one; [apply QABound.solid_std|]; exists b; apply (told_run _ _ _ _ T); rewrite enrich_conn; exact (proj2 (QARead.run_std c d _ _) X)|]. split; [|apply S]. apply same_state; [rewrite enrich_conn; exact N|apply S]. }
  destruct HXOrderEx.in_turn as (b & b' & X & X'). destruct cut_unread as ((b2 & X2) & _ & _ & T & S).
  repeat (apply Forall_cons); try apply Forall_nil.
  - refine (K _ _ _ _ _ X _ _); [apply ordered_safe; now left|vm_compute; reflexivity].
  - refine (K _ _ _ _ _ X' _ _); [apply ordered_safe; right; now left|vm_compute; reflexivity].
  - refine (K _ _ _ _ _ X2 (conj T S) _). vm_compute. reflexivity.
Qed.
End Changed.
