(** What the layer with the dynamic table passes on, before any peer.

    As long as the connection is live, the controller has heard on every
    request stream just what the layer has read of it: the events of its
    lane, each as one frame ([RefH3Dynamic.retell_back]); and it has been
    told of the end of the stream exactly when the stream has ended and has
    been read to its end. So nothing is lost, added or changed in between,
    whatever the peer says and however it is cut. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Support RefH3Pair RefH3Press RefH3Dynamic RefH3Follow RefH3Link RefH3Inlet RefH3Heeds RefH3Lone.
Import ListNotations.
Local Abbreviation req := (identifiers AtClient Bidi).
Local Abbreviation uni_ := (fun y id => identifiers (opposite (me (y_base y))) Uni id).

Definition done_in m id := exists l, lane_of (m_lanes m) id = Some l /\ read_out l = true.
Definition passed (es : list event3) m := forall id, req id -> heard es id = told m id /\ (finned es id <-> done_in m id).

(** ** The reading goes on *)
Lemma chew_grown who : forall fuel d xs l d' xs' l', chew fuel who d xs l = inl (d',xs',l') -> grown l l'.
Proof.
  induction fuel as [|n IH]; intros d xs l d' xs' l'; cbn [chew]; [intros [= _ _ <-]; apply grown_refl|]. destruct (chew1 who d l) as [|f|d1 ys l1] eqn:C; [intros [= _ _ <-]; apply grown_refl|discriminate|]. intros E.
  exact (grown_trans _ _ _ (ate_grown _ _ _ _ _ _ C) (IH _ _ _ _ _ _ E)).
Qed.
Lemma swept_grown who m m' : swept who m = inl m' -> Forall2 grown (m_lanes m) (m_lanes m').
Proof.
  unfold swept. destruct (sweep _ _ _ _ _) as [[[d xs] ls]|] eqn:S; [|discriminate]. intros [= <-]. cbn [m_lanes].
  assert (K : forall todo d0 xs0 past d1 xs1 ls1, sweep who d0 xs0 past todo = inl (d1,xs1,ls1) -> exists new, ls1 = past ++ new /\ Forall2 grown todo new).
  { clear. induction todo as [|l todo IH]; intros d0 xs0 past d1 xs1 ls1; cbn [sweep]; [intros [= _ _ <-]; exists []; rewrite app_nil_r; auto|]. destruct (chew _ _ _ _ _) as [[[d2 xs2] l2]|f] eqn:C; [|discriminate].
    intros E. destruct (IH _ _ _ _ _ _ E) as (new & -> & F). exists (l2 :: new). rewrite <- app_assoc. split; [reflexivity|]. constructor; [exact (chew_grown _ _ _ _ _ _ _ _ C)|exact F]. }
  destruct (K _ _ _ [] _ _ _ S) as (new & -> & F). exact F.
Qed.
Lemma news_passes es m m' : passed es m -> onto m m' -> NoDup (map l_id (m_lanes m')) -> passed (es ++ news m m') m'.
Proof.
  intros P O N id Nu. destruct (P id Nu) as [A B]. split; [rewrite heard_app, A; symmetry; exact (told_grows _ _ _ O N)|].
  rewrite finned_app_iff, B, (finned_news _ _ _ N). specialize (O id). unfold done_in, now_out. split.
  - intros [(l & L & R)|(l' & L' & R)].
    + rewrite L in O. destruct O as (l' & L' & _ & _ & _ & _ & X). exists l'. split; [exact L'|]. now rewrite (X (or_introl R)).
    + apply andb_true_iff in R as [R _]. eauto.
  - intros (l' & L' & R). destruct (lane_of (m_lanes m) id) as [l|] eqn:L.
    + destruct (read_out l) eqn:Ro; [left; eauto|]. right. exists l'. split; [exact L'|]. rewrite R. rewrite (proj2 (lane_in _ _ _ L')), L, Ro. reflexivity.
    + right. exists l'. split; [exact L'|]. rewrite R, (proj2 (lane_in _ _ _ L')), L. reflexivity.
Qed.
Lemma refresh_passes es y0 m y1 pre inn : passed es (y_in y0) -> onto (y_in y0) m -> refresh y0 m = Brings y1 pre inn -> NoDup (ids y1) -> passed (es ++ inn) (y_in y1).
Proof.
  intros P O. unfold refresh. destruct (swept _ _) as [m1|[i f]] eqn:S; [|discriminate]. intros [= <- _ <-] N. cbn [set_in y_in] in *. apply news_passes; auto.
  apply onto_trans with m1; [exact (onto_grown _ _ _ O (swept_grown _ _ _ S))|]. apply onto_same. unfold counted. now destruct (owes_count _).
Qed.
Lemma passes_more es es' m : passed es m -> (forall id, req id -> heard es' id = [] /\ ~ finned es' id) -> passed (es ++ es') m.
Proof. intros P Q id Nu. destruct (P id Nu) as [A B], (Q id Nu) as [C D]. rewrite heard_app, C, app_nil_r, finned_app_iff. split; [exact A|]. tauto. Qed.

(** ** The controller's lanes *)
Lemma follow1_passes es m l : passed es m -> passed es (follow1 m l).
Proof.
  intros P. unfold follow1.
  assert (C : forall m0 l', passed es m0 -> lane_of (m_lanes m0) (l_id l) = Some l' -> passed es (if l_quit l && negb (l_quit l') then cease m0 (l_id l) else m0)).
  { intros m0 l' P0 L'. destruct (_ && _); [|exact P0]. intros id Nu. destruct (P0 id Nu) as [A B]. unfold told, done_in in *. cbn [cease m_lanes]. rewrite change_lookup by reflexivity.
    destruct (id =? l_id l); [|auto]. destruct (lane_of (m_lanes m0) id) as [q|]; cbn [option_map]; [|auto]. split; [exact A|]. rewrite B. split; intros (l0 & [= <-] & R); (eexists; split; [reflexivity|exact R]). }
  destruct (lane_of (m_lanes m) (l_id l)) as [l'|] eqn:L; [rewrite L; now apply C|].
  assert (P1 : passed es (enroll m (l_id l) (l_dir l))).
  { intros id Nu. destruct (P id Nu) as [A B]. unfold told, done_in in *. cbn [enroll m_lanes]. rewrite lane_app. destruct (lane_of (m_lanes m) id) as [q|]; [auto|]. unfold lane_of. cbn [find new_lane l_id]. destruct (_ =? _); [|auto].
    split; [exact A|]. rewrite B. split; [intros (? & X & _); discriminate|]. intros (? & [= <-] & X). discriminate X. }
  destruct (lane_of (m_lanes (enroll _ _ _)) _) eqn:L1; [now apply C|exact P1].
Qed.
Lemma follow_passes es ls : forall m, passed es m -> passed es (follow m ls).
Proof. induction ls as [|l ls IH]; intros m P; [exact P|]. exact (IH _ (follow1_passes _ _ l P)). Qed.

(** ** One event *)
Lemma uni_silent d id : req id -> ~ req (r3_sid d) -> heard [H3Came d] id = [] /\ ~ finned [H3Came d] id.
Proof. intros Nu N. split; [unfold heard; cbn [flat_map heard1]; destruct (Nat.eqb_spec (r3_sid d) id) as [E|]; [congruence|reflexivity]|]. rewrite finned_came. intros [E _]. congruence. Qed.
Lemma uni_passes es y d y1 pre inn : passed es (y_in y) -> ~ req (r3_sid d) -> NoDup (ids y1) -> came_uni y d = Brings y1 pre inn -> passed (es ++ inn) (y_in y1).
Proof.
  intros P N Nd. assert (Nil : passed (es ++ []) (y_in y)) by now rewrite app_nil_r.
  assert (One : forall b fin, passed (es ++ [H3Came (mkDelivery (r3_sid d) b fin)]) (y_in y)) by (intros b fin; apply passes_more; [exact P|]; intros id Nu; exact (uni_silent (mkDelivery (r3_sid d) b fin) id Nu N)).
  assert (St : forall b fin, straight y (r3_sid d) b fin = Brings y1 pre inn -> passed (es ++ inn) (y_in y1)) by (intros b fin; unfold straight; intros [= <- _ <-]; apply One).
  assert (Ty : forall w fin, came_typed y (r3_sid d) w fin = Brings y1 pre inn -> passed (es ++ inn) (y_in y1)).
  { intros w fin. destruct w as [b|b| |b|b]; cbn [came_typed]; try (intros [= <- _ <-]; exact Nil).
    - unfold greeting_came. destruct (read_one Open b) as [| | | |f z]; try (now apply St); try (destruct fin; [now apply St|intros [= <- _ <-]; exact Nil]). destruct f; try (now apply St). destruct (enter _ _ _); [|now apply St]. destruct (adopt _ _). intros [= <- _ <-]. apply One.
    - destruct fin; [discriminate|]. unfold instructions_came. destruct (instruct _ _ _ _) as [[m r]|] eqn:I; [|discriminate]. intros R. exact (refresh_passes es (set_ways y ((r3_sid d,Instructions r) :: y_ways y)) m y1 pre inn P (onto_same _ _ (instruct_lanes _ _ _ _ _ _ I)) R Nd).
    - destruct fin; [discriminate|]. unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] r]|]; [|discriminate]. intros [= <- _ <-]. exact Nil. }
  unfold came_uni. cbv zeta. destruct (way_of _ _); try (now apply Ty); [|intros [= <- _ <-]; destruct d; apply One].
  destruct (read_type _ _ _) as [q| |k r]; try (destruct (r3_fin d); [now apply St|intros [= <- _ <-]; exact Nil]). destruct k; try (now apply St); destruct (existsb _ _); try discriminate; now apply Ty.
Qed.
Lemma request_passes es y d y1 pre inn : passed es (y_in y) -> NoDup (ids y1) -> (lane_of (m_lanes (y_in y)) (r3_sid d) = None -> c_server (y_base y) = true) -> came_request y d = Brings y1 pre inn -> passed (es ++ inn) (y_in y1).
Proof.
  intros P Nd N. unfold came_request. cbv zeta. destruct (lane_of (m_lanes (y_in y)) (r3_sid d)) as [l|] eqn:L.
  - destruct (l_quit l) eqn:Q; [intros [= <- _ <-]; now rewrite app_nil_r|]. intros R. eapply refresh_passes; [exact P| |exact R|exact Nd]. apply onto_pour. intros l0 L0. congruence.
  - rewrite (N eq_refl). intros R. eapply refresh_passes; [exact P| |exact R|exact Nd]. apply onto_trans with (enroll (y_in y) (r3_sid d) Request); [apply onto_enroll; now apply lane_out|]. apply onto_pour.
    intros l0. cbn [enroll m_lanes]. rewrite lane_app, L. unfold lane_of. cbn [find new_lane l_id]. rewrite Nat.eqb_refl. now intros [= <-].
Qed.

(** ** The control stream and the other unidirectional streams *)
(** What the controller hears of a stream that is passed on, given what the
    peer has sent. The type may have been written in more octets than it
    needs; and valid SETTINGS have been taken out and stand as those of
    this program. The controller has no use for the peer's values: it is
    the layer that lives by them. All that comes after is untouched. *)
Inductive greets who (sent : bytes) : bytes -> Prop :=
| GR_same : greets who sent sent
| GR_type b : RefH3Door.typed sent Control b -> greets who sent (vint 0 ++ b)
| GR_settings ps b rest st : RefH3Door.typed sent Control b -> read_one Open b = Next (FSettings ps) rest -> enter who NeedSettings (FSettings ps) = Live st -> greets who sent (my_hello ++ rest).
Lemma greets_more who x y w : greets who x y -> greets who (x ++ w) (y ++ w).
Proof.
  destruct 1 as [|b T|ps b rest st T R E]; [constructor|rewrite <- app_assoc; constructor; now apply typed_more|]. rewrite <- app_assoc.
  apply (GR_settings _ _ ps (b ++ w) _ st); [now apply typed_more|now apply read_more|exact E].
Qed.
Definition wired es ies y := forall id, uni_ y id -> match way_of (y_ways y) id with
  | Straight => greets (me (y_base y)) (heard es id) (heard ies id) /\ (finned es id <-> finned ies id)
  | _ => heard ies id = [] /\ ~ finned ies id /\ ~ finned es id end.
Definition elsewhere (es ies : list event3) y := forall id, ~ uni_ y id -> ~ req id -> heard ies id = heard es id /\ (finned es id <-> finned ies id).
Definition came e := match e with H3Came _ => true | _ => false end.
Definition others es := filter (fun e => negb (came e)) es.
Definition fins es m := forall id l, lane_of (m_lanes m) id = Some l -> l_fin l = true -> finned es id.
Record relayed es ies y : Prop := {
  rl_requests : passed ies (y_in y);
  rl_uni : wired es ies y;
  rl_foreign : elsewhere es ies y;
  rl_others : others ies = others es;
  rl_fins : fins es (y_in y) }.

Lemma heard_only id0 b fin id : id0 <> id -> heard [H3Came (mkDelivery id0 b fin)] id = [] /\ ~ finned [H3Came (mkDelivery id0 b fin)] id.
Proof. intros N. split; [unfold heard; cbn [flat_map heard1 r3_sid]; now rewrite (proj2 (Nat.eqb_neq _ _) N)|]. rewrite finned_came. cbn [r3_sid]. tauto. Qed.
Lemma heard_one id b fin : heard [H3Came (mkDelivery id b fin)] id = b /\ (finned [H3Came (mkDelivery id b fin)] id <-> fin = true).
Proof. split; [unfold heard; cbn [flat_map heard1 r3_sid]; rewrite Nat.eqb_refl; apply app_nil_r|]. rewrite finned_came. cbn [r3_sid r3_fin]. tauto. Qed.
Lemma one_delivery d : H3Came d = H3Came (mkDelivery (r3_sid d) (r3_data d) (r3_fin d)). Proof. now destruct d. Qed.
Lemma news_requests m m' id : Forall (fun l => req (l_id l)) (m_lanes m') -> ~ req id -> heard (news m m') id = [] /\ ~ finned (news m m') id.
Proof.
  intros F N. unfold news. induction F as [|l ls Nl F IH]; [split; [reflexivity|intros (d & [] & _)]|]. cbn [flat_map]. rewrite heard_app, finned_app_iff. destruct IH as [-> IH]. rewrite app_nil_r.
  assert (Sh : news1 m l = [] \/ exists b f, news1 m l = [H3Came (mkDelivery (l_id l) b f)]) by (destruct (news1_shape m l) as [(-> & _)|(-> & _)]; eauto).
  destruct Sh as [->|(b & f & ->)]; [split; [reflexivity|intros [(d & [] & _)|X]; [exact (IH X)]]|]. destruct (heard_only (l_id l) b f id) as [A B]; [intros <-; contradiction|]. split; [exact A|tauto].
Qed.
Lemma news_came m m' : others (news m m') = [].
Proof. unfold news. induction (m_lanes m') as [|l ls IH]; [reflexivity|]. cbn [flat_map]. unfold others in *. rewrite filter_app, IH, app_nil_r. now destruct (news1_shape m l) as [(-> & _)|(-> & _)]. Qed.
Lemma refresh_shape y0 m y1 pre inn : refresh y0 m = Brings y1 pre inn -> inn = news (y_in y0) (y_in y1) /\ y_ways y1 = y_ways y0 /\ y_base y1 = y_base y0.
Proof. unfold refresh. destruct (swept _ _) as [m1|[? ?]]; [|discriminate]. now intros [= <- _ <-]. Qed.

(** The two views of one unidirectional stream after one event. *)
Definition viewed es ies y id := match way_of (y_ways y) id with
  | Straight => greets (me (y_base y)) (heard es id) (heard ies id) /\ (finned es id <-> finned ies id)
  | _ => heard ies id = [] /\ ~ finned ies id /\ ~ finned es id end.
Section Uni.
Variables (es ies : list event3) (y : dyn3) (d : ref3_delivery).
Hypothesis H : heeds es y.
Hypothesis U : uni_ y (r3_sid d).
Hypothesis V : viewed es ies y (r3_sid d).
Hypothesis Rq : Forall (fun l => req (l_id l)) (m_lanes (y_in y)).
Local Abbreviation id := (r3_sid d).
Local Abbreviation es' := (es ++ [H3Came d]).
Lemma fin_after : finned es' id <-> finned es id \/ r3_fin d = true.
Proof. rewrite finned_app_iff, finned_came. tauto. Qed.
Lemma uni_viewed y1 pre inn : came_uni y d = Brings y1 pre inn -> viewed es' (ies ++ inn) y1 id /\ (forall j, j <> id -> way_of (y_ways y1) j = way_of (y_ways y) j) /\ (forall j, ~ req j -> j <> id -> heard inn j = [] /\ ~ finned inn j) /\ others inn = [] /\ y_base y1 = y_base y.
Proof.
  pose proof (hd_wire _ _ H id U) as W. assert (Nr : ~ req id) by (intros X; exact (uni_request _ _ U X)). unfold viewed in V.
  assert (Aw : forall w l j, j <> id -> way_of ((id,w) :: l) j = way_of l j) by (intros w l j N; rewrite way_new, (proj2 (Nat.eqb_neq _ _)) by congruence; reflexivity).
  assert (Nh : forall j, ~ req j -> j <> id -> heard (@nil event3) j = [] /\ ~ finned [] j) by (intros j _ _; split; [reflexivity|intros (? & [] & _)]).
  (* nothing passed on *)
  assert (Mute : forall y2 inn2 w, heard ies id = [] -> ~ finned ies id -> ~ finned es id -> r3_fin d = false -> (heard inn2 id = [] /\ ~ finned inn2 id) -> way_of (y_ways y2) id = w -> (match w with Straight => False | _ => True end) -> viewed es' (ies ++ inn2) y2 id).
  { intros y2 inn2 w A B C F [I1 I2] E N. unfold viewed. rewrite E. assert (X : heard (ies ++ inn2) id = [] /\ ~ finned (ies ++ inn2) id /\ ~ finned es' id) by (rewrite heard_app, A, I1, finned_app_iff, fin_after, F; intuition congruence). destruct w; try exact X. destruct N. }
  assert (St : forall b, heard ies id = [] -> ~ finned ies id -> ~ finned es id -> greets (me (y_base y)) (heard es' id) b -> straight y id b (r3_fin d) = Brings y1 pre inn ->
    viewed es' (ies ++ inn) y1 id /\ (forall j, j <> id -> way_of (y_ways y1) j = way_of (y_ways y) j) /\ (forall j, ~ req j -> j <> id -> heard inn j = [] /\ ~ finned inn j) /\ others inn = [] /\ y_base y1 = y_base y).
  { intros b A B C G. unfold straight. intros [= <- _ <-]. cbn [set_ways y_ways y_base]. split; [|split; [intros j N; now apply Aw|split; [intros j _ N; apply heard_only; congruence|now split]]].
    unfold viewed. cbn [set_ways y_ways y_base]. rewrite way_new, Nat.eqb_refl. destruct (heard_one id b (r3_fin d)) as [X Y]. rewrite (heard_app ies), A, X, fin_after, finned_app_iff, Y. cbn [app]. split; [exact G|]. tauto. }
  assert (Gr : forall b, heard ies id = [] -> ~ finned ies id -> ~ finned es id -> RefH3Door.typed (heard es' id) Control b -> greeting_came y id b (r3_fin d) = Brings y1 pre inn ->
    viewed es' (ies ++ inn) y1 id /\ (forall j, j <> id -> way_of (y_ways y1) j = way_of (y_ways y) j) /\ (forall j, ~ req j -> j <> id -> heard inn j = [] /\ ~ finned inn j) /\ others inn = [] /\ y_base y1 = y_base y).
  { intros b A B C T. pose proof (GR_type (me (y_base y)) _ _ T) as G. unfold greeting_came.
    assert (Wt : (if r3_fin d then straight y id (vint 0 ++ b) (r3_fin d) else Brings (set_ways y ((id,Greeting b) :: y_ways y)) [] []) = Brings y1 pre inn ->
      viewed es' (ies ++ inn) y1 id /\ (forall j, j <> id -> way_of (y_ways y1) j = way_of (y_ways y) j) /\ (forall j, ~ req j -> j <> id -> heard inn j = [] /\ ~ finned inn j) /\ others inn = [] /\ y_base y1 = y_base y).
    { destruct (r3_fin d) eqn:F; [now apply St|]. intros [= <- _ <-]. cbn [set_ways y_ways y_base]. split; [|split; [intros j N; now apply Aw|split; [exact Nh|now split]]].
      eapply Mute with (w := Greeting b); auto; try (split; [reflexivity|intros (? & [] & _)]); cbn [set_ways y_ways]. now rewrite way_new, Nat.eqb_refl. }
    destruct (read_one Open b) as [| | | |f z] eqn:R; try (now apply Wt); [now apply St|]. destruct f; try (now apply St). destruct (enter _ _ _) as [st|] eqn:En; [|now apply St]. destruct (adopt _ _) as [e x]. set (hz := my_hello ++ z). intros [= <- _ <-].
    cbn [set_enc set_ways y_ways y_base]. split; [|split; [intros j N; now rewrite !Aw|split; [intros j _ N; apply heard_only; congruence|now split]]].
    unfold viewed. cbn [set_enc set_ways y_ways y_base]. rewrite way_new, Nat.eqb_refl. destruct (heard_one id hz (r3_fin d)) as [X Y]. rewrite (heard_app ies), A, X, fin_after, finned_app_iff, Y. cbn [app].
    split; [exact (GR_settings _ _ _ _ _ _ T R En)|tauto]. }
  assert (Ins : forall b, heard ies id = [] -> ~ finned ies id -> ~ finned es id -> r3_fin d = false -> instructions_came y id b = Brings y1 pre inn ->
    viewed es' (ies ++ inn) y1 id /\ (forall j, j <> id -> way_of (y_ways y1) j = way_of (y_ways y) j) /\ (forall j, ~ req j -> j <> id -> heard inn j = [] /\ ~ finned inn j) /\ others inn = [] /\ y_base y1 = y_base y).
  { intros b A B C F. unfold instructions_came. destruct (instruct _ _ _ _) as [[m r]|] eqn:I; [|discriminate]. intros R. pose proof (refresh_ids _ _ _ _ _ R) as (_ & _ & _ & Id). apply refresh_shape in R as (-> & E1 & E2). rewrite (instruct_lanes _ _ _ _ _ _ I) in Id. cbn [set_ways y_ways y_base y_in] in *.
    assert (Rq1 : Forall (fun l => req (l_id l)) (m_lanes (y_in y1))) by (apply Forall_map; unfold ids in Id; rewrite Id; apply Forall_map; exact Rq).
    split; [eapply Mute with (w := Instructions r); auto; [now apply news_requests|now rewrite E1, way_new, Nat.eqb_refl]|]. split; [intros j N; rewrite E1; now apply Aw|]. split; [intros j N _; now apply news_requests|]. split; [apply news_came|exact E2]. }
  assert (Fb : forall b, heard ies id = [] -> ~ finned ies id -> ~ finned es id -> r3_fin d = false -> feedback_came y id b = Brings y1 pre inn ->
    viewed es' (ies ++ inn) y1 id /\ (forall j, j <> id -> way_of (y_ways y1) j = way_of (y_ways y) j) /\ (forall j, ~ req j -> j <> id -> heard inn j = [] /\ ~ finned inn j) /\ others inn = [] /\ y_base y1 = y_base y).
  { intros b A B C F. unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] r]|]; [|discriminate]. intros [= <- _ <-]. cbn [set_ways set_deaf set_enc y_ways y_base]. split; [|split; [intros j N; now apply Aw|split; [exact Nh|now split]]].
    eapply Mute with (w := Feedback r); auto; try (split; [reflexivity|intros (? & [] & _)]); cbn [set_ways set_deaf set_enc y_ways]. now rewrite way_new, Nat.eqb_refl. }
  unfold came_uni. cbv zeta. destruct (way_of (y_ways y) id) as [b|b| |b|b] eqn:Wy.
  - destruct W as (W1 & _), V as (V1 & V2 & V3). assert (He : heard es' id = b ++ r3_data d) by (rewrite heard_here, W1; reflexivity).
    pose proof (St (b ++ r3_data d) V1 V2 V3 ltac:(rewrite He; constructor)) as Pl.
    destruct (read_type _ _ _) as [q| |k rest] eqn:R.
    + destruct (r3_fin d) eqn:F; [exact Pl|]. intros [= <- _ <-]. cbn [set_ways y_ways y_base]. split; [|split; [intros j N; now apply Aw|split; [exact Nh|now split]]].
      eapply Mute with (w := Untyped (b ++ r3_data d)); auto; try (split; [reflexivity|intros (? & [] & _)]); cbn [set_ways y_ways]. rewrite way_new, Nat.eqb_refl. reflexivity.
    + destruct (r3_fin d) eqn:F; [exact Pl|]. intros [= <- _ <-]. cbn [set_ways y_ways y_base]. split; [|split; [intros j N; now apply Aw|split; [exact Nh|now split]]].
      eapply Mute with (w := Untyped (b ++ r3_data d)); auto; try (split; [reflexivity|intros (? & [] & _)]); cbn [set_ways y_ways]. rewrite way_new, Nat.eqb_refl. reflexivity.
    + assert (Ty : RefH3Door.typed (heard es' id) k rest) by (rewrite He; exact R). destruct k; try exact Pl; destruct (existsb _ _); try discriminate; cbn [came_typed].
      * now apply Gr.
      * destruct (r3_fin d) eqn:F; [discriminate|]. now apply Ins.
      * destruct (r3_fin d) eqn:F; [discriminate|]. now apply Fb.
  - destruct W as (W1 & _), V as (V1 & V2 & V3). cbn [came_typed]. apply Gr; auto. rewrite heard_here. now apply typed_more.
  - destruct V as (V1 & V2). intros [= <- _ <-]. split; [|split; [auto|split; [intros j _ N; destruct d as [i b f]; apply heard_only; cbn [r3_sid] in *; congruence|now split]]].
    unfold viewed. rewrite Wy, heard_here, (heard_app ies), fin_after, finned_app_iff, finned_came, V2. unfold heard at 3. cbn [flat_map heard1]. rewrite Nat.eqb_refl, app_nil_r. split; [now apply greets_more|tauto].
  - destruct V as (V1 & V2 & V3). cbn [came_typed]. destruct (r3_fin d) eqn:F; [discriminate|]. now apply Ins.
  - destruct V as (V1 & V2 & V3). cbn [came_typed]. destruct (r3_fin d) eqn:F; [discriminate|]. now apply Fb.
Qed.
End Uni.

(** ** One event, passed on *)
Lemma quiet_relayed es ies y e : relayed es ies y -> came e = false -> relayed (es ++ [e]) (ies ++ [e]) y.
Proof.
  intros [A B C D E] N. assert (Q : forall id, heard [e] id = [] /\ ~ finned [e] id) by (intros id; destruct e; try discriminate; (split; [reflexivity|intros (d & [X|[]] & _); discriminate])).
  constructor.
  - now apply passes_more.
  - intros id U. specialize (B id U). destruct (Q id) as [Q1 Q2]. destruct (way_of _ _); rewrite !heard_app, Q1, !finned_app_iff, ?app_nil_r; intuition congruence.
  - intros id U R. specialize (C id U R). destruct (Q id) as [Q1 Q2]. rewrite !heard_app, Q1, !finned_app_iff, !app_nil_r. intuition congruence.
  - unfold others in *. now rewrite !filter_app, D.
  - intros id l L F. rewrite finned_app_iff. left. eauto.
Qed.
Lemma others_app a b : others (a ++ b) = others a ++ others b. Proof. apply filter_app. Qed.
Lemma fins_shape es m m' : fins es m -> (forall id l', lane_of (m_lanes m') id = Some l' -> l_fin l' = true -> exists l, lane_of (m_lanes m) id = Some l /\ l_fin l = true) -> fins es m'.
Proof. intros F S id l' L' X. destruct (S _ _ L' X) as (l & L & Y). eauto. Qed.
Lemma swept_fins es who m m' : fins es m -> swept who m = inl m' -> fins es (counted m').
Proof.
  intros F S. apply fins_shape with m; [exact F|]. intros id l' L' X. pose proof (swept_grown _ _ _ S) as G. replace (m_lanes (counted m')) with (m_lanes m') in L' by (unfold counted; now destruct (owes_count _)).
  clear -L' X G. induction G as [|a b ls ls' ((E1 & _ & E3 & _) & _) G IH]; [discriminate|]. unfold lane_of in *. cbn [find] in *. rewrite E1 in L'. destruct (_ =? _); [injection L' as ->; eexists; split; [reflexivity|]; congruence|exact (IH L')].
Qed.
Lemma refresh_fins es y0 m y1 pre inn : fins es m -> refresh y0 m = Brings y1 pre inn -> fins es (y_in y1).
Proof. intros F. unfold refresh. destruct (swept _ _) as [m1|[? ?]] eqn:S; [|discriminate]. intros [= <- _ _]. exact (swept_fins _ _ _ _ F S). Qed.
Lemma fins_more es e m : fins es m -> fins (es ++ e) m. Proof. intros F id l L X. rewrite finned_app_iff. left. eauto. Qed.
Lemma uni_fins es y d y1 pre inn : fins es (y_in y) -> came_uni y d = Brings y1 pre inn -> fins es (y_in y1).
Proof.
  intros F. assert (St : forall b fin, straight y (r3_sid d) b fin = Brings y1 pre inn -> fins es (y_in y1)) by (intros b fin; unfold straight; now intros [= <- _ _]).
  assert (Ty : forall w fin, came_typed y (r3_sid d) w fin = Brings y1 pre inn -> fins es (y_in y1)).
  { intros w fin. destruct w as [b|b| |b|b]; cbn [came_typed]; try (now intros [= <- _ _]).
    - unfold greeting_came. destruct (read_one Open b) as [| | | |f z]; try (now apply St); try (destruct fin; [now apply St|now intros [= <- _ _]]). destruct f; try (now apply St). destruct (enter _ _ _); [|now apply St]. destruct (adopt _ _). now intros [= <- _ _].
    - destruct fin; [discriminate|]. unfold instructions_came. destruct (instruct _ _ _ _) as [[m r]|] eqn:I; [|discriminate]. apply refresh_fins. unfold fins. now rewrite (instruct_lanes _ _ _ _ _ _ I).
    - destruct fin; [discriminate|]. unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] r]|]; [|discriminate]. now intros [= <- _ _]. }
  unfold came_uni. cbv zeta. destruct (way_of _ _); try (now apply Ty); [|now intros [= <- _ _]].
  destruct (read_type _ _ _) as [q| |k r]; try (destruct (r3_fin d); [now apply St|now intros [= <- _ _]]). destruct k; try (now apply St); destruct (existsb _ _); try discriminate; now apply Ty.
Qed.
Lemma pour_fins es m d : fins es m -> fins (es ++ [H3Came d]) (pour m (r3_sid d) (r3_data d) (r3_fin d)).
Proof.
  intros F id l'. cbn [pour m_lanes]. rewrite change_lookup by (intros q; unfold poured; now destruct (_ || _)). destruct (Nat.eqb_spec id (r3_sid d)) as [->|_]; [|intros L X; rewrite finned_app_iff; left; eauto].
  destruct (lane_of (m_lanes m) (r3_sid d)) as [l|] eqn:L; [|discriminate]. cbn [option_map]. intros [= <-] X. rewrite finned_app_iff, finned_came. unfold poured in X. destruct (_ || _); [left; eauto|right; auto].
Qed.
Lemma enroll_fins es m id dir : fins es m -> fins es (enroll m id dir).
Proof. intros F j l. cbn [enroll m_lanes]. rewrite lane_app. destruct (lane_of (m_lanes m) j) as [q|] eqn:L; [intros [= <-]; eauto|]. unfold lane_of. cbn [find new_lane l_id]. destruct (_ =? _); [|discriminate]. now intros [= <-]. Qed.
Lemma follow1_fins es m l : fins es m -> fins es (follow1 m l).
Proof.
  intros F. unfold follow1. set (m0 := match lane_of (m_lanes m) (l_id l) with Some _ => m | None => _ end). assert (F0 : fins es m0) by (unfold m0; destruct (lane_of _ _); [exact F|now apply enroll_fins]).
  clearbody m0. destruct (lane_of (m_lanes m0) (l_id l)) as [l'|] eqn:L; [|exact F0]. destruct (_ && _); [|exact F0]. intros id q. cbn [cease m_lanes]. rewrite change_lookup by reflexivity.
  destruct (_ =? _); [|apply F0]. destruct (lane_of (m_lanes m0) id) as [q0|] eqn:L0; [|discriminate]. cbn [option_map]. intros [= <-] X. exact (F0 _ _ L0 X).
Qed.
Lemma follow_fins es ls : forall m, fins es m -> fins es (follow m ls).
Proof. induction ls as [|l ls IH]; intros m F; [exact F|]. exact (IH _ (follow1_fins _ _ l F)). Qed.

Theorem inlet_relayed es ies y e y1 pre inn : heeds es y -> relayed es ies y -> NoDup (ids y1) ->
  (forall d, e = H3Came d -> req (r3_sid d) -> lane_of (m_lanes (y_in y)) (r3_sid d) = None -> c_server (y_base y) = true) ->
  inlet y e = Brings y1 pre inn -> relayed (es ++ [e]) (ies ++ inn) y1.
Proof.
  intros H R Nd Cl. assert (Rq : Forall (fun l => req (l_id l)) (m_lanes (y_in y))) by (eapply Forall_impl; [|exact (he_lanes _ _ _ _ _ _ (hd_mind _ _ H))]; intros l K; exact (lo_id _ _ _ K)).
  assert (Quiet : came e = false -> Brings y [] [e] = Brings y1 pre inn -> relayed (es ++ [e]) (ies ++ inn) y1) by (intros N [= <- _ <-]; now apply quiet_relayed).
  pose proof R as [A B C D E]. destruct e as [p|d|id code|id code| | |id]; cbn [inlet]; try (now apply Quiet).
  - destruct (peer_uni _ _) eqn:U.
    + apply peer_uni_right in U. intros I. destruct (uni_viewed es ies y d H U (B _ U) Rq _ _ _ I) as (V1 & V2 & V3 & V4 & V5). pose proof (fun X => uni_request _ _ U X) as Nr.
      constructor.
      * exact (uni_passes _ _ _ _ _ _ A Nr Nd I).
      * intros j Uj. destruct (Nat.eq_dec j (r3_sid d)) as [->|N]; [exact V1|]. rewrite V5 in *. assert (Nj : ~ req j) by (intros X; exact (uni_request _ _ Uj X)).
        destruct (V3 _ Nj N) as [X1 X2]. specialize (B _ Uj). rewrite (V2 _ N). destruct (way_of _ _); rewrite ?heard_elsewhere, heard_app, X1, app_nil_r, !finned_app_iff, finned_came by congruence; intuition congruence.
      * intros j Uj Nj. rewrite V5 in Uj. assert (N : j <> r3_sid d) by (intros ->; exact (Uj U)). destruct (V3 _ Nj N) as [X1 X2]. rewrite heard_elsewhere, heard_app, X1, app_nil_r, !finned_app_iff, finned_came by congruence. specialize (C _ Uj Nj). intuition congruence.
      * rewrite !others_app, V4, D. reflexivity.
      * apply (uni_fins _ y d y1 pre inn); [now apply fins_more|exact I].
    + assert (Nu0 : ~ uni_ y (r3_sid d)) by (intros X; apply peer_uni_right in X; congruence). destruct (request_id _) eqn:Q.
      * apply request_right in Q. intros I. pose proof (request_passes _ _ _ _ _ _ A Nd (Cl d eq_refl Q) I) as P1.
        assert (Sh : (inn = [] \/ exists m, inn = news m (y_in y1)) /\ y_ways y1 = y_ways y /\ y_base y1 = y_base y /\ fins (es ++ [H3Came d]) (y_in y1)).
        { unfold came_request in I. cbv zeta in I. destruct (lane_of _ _) as [l|] eqn:L; [destruct (l_quit l); [injection I as <- _ <-; repeat split; [now left|now apply fins_more]|]|rewrite (Cl d eq_refl Q L) in I];
            (destruct (refresh_shape _ _ _ _ _ I) as (E1 & E2 & E3); split; [right; eauto|]; split; [exact E2|]; split; [exact E3|]; refine (refresh_fins _ _ _ _ _ _ _ I); apply pour_fins; [exact E || now apply enroll_fins]). }
        destruct Sh as (Sh & E2 & E3 & Fi).
        assert (Rq1 : Forall (fun l => req (l_id l)) (m_lanes (y_in y1))).
        { assert (Q0 : ids y1 = ids y \/ ids y1 = ids y ++ [r3_sid d]). { unfold came_request in I. cbv zeta in I. destruct (lane_of _ _) as [l|] eqn:L; [destruct (l_quit l); [injection I as <- _ _; now left|]|rewrite (Cl d eq_refl Q L) in I]; destruct (refresh_ids _ _ _ _ _ I) as (_ & _ & _ & ->); cbn [pour enroll m_lanes]; rewrite change_ids by (intros q; unfold poured; now destruct (_ || _)); [now left|right; now rewrite map_app]. }
          apply Forall_map. change (map l_id (m_lanes (y_in y1))) with (ids y1). destruct Q0 as [-> | ->]; [|apply Forall_app; split; [|exact (Forall_cons _ Q (Forall_nil _))]]; apply Forall_map; exact Rq. }
        assert (Off : forall j, ~ req j -> heard inn j = [] /\ ~ finned inn j) by (intros j Nj; destruct Sh as [->|(m & ->)]; [split; [reflexivity|intros (? & [] & _)]|now apply news_requests]).
        constructor; [exact P1| | | |exact Fi].
        -- intros j Uj. rewrite E3 in *. assert (Nj : ~ req j) by (intros X; exact (uni_request _ _ Uj X)). assert (N : j <> r3_sid d) by (intros ->; contradiction). destruct (Off _ Nj) as [X1 X2]. specialize (B _ Uj).
           rewrite E2. destruct (way_of _ _); rewrite ?heard_elsewhere, heard_app, X1, app_nil_r, !finned_app_iff, finned_came by congruence; intuition congruence.
        -- intros j Uj Nj. rewrite E3 in Uj. assert (N : j <> r3_sid d) by (intros ->; contradiction). destruct (Off _ Nj) as [X1 X2]. rewrite heard_elsewhere, heard_app, X1, app_nil_r, !finned_app_iff, finned_came by congruence. specialize (C _ Uj Nj). intuition congruence.
        -- rewrite !others_app, D. destruct Sh as [->|(m & ->)]; [reflexivity|now rewrite news_came].
      * assert (Nq : ~ req (r3_sid d)) by (intros X; apply request_right in X; congruence). intros [= <- _ <-]. constructor.
        -- apply passes_more; [exact A|]. intros j Nj. now apply uni_silent.
        -- intros j Uj. assert (N : j <> r3_sid d) by (intros ->; contradiction). specialize (B _ Uj). destruct (way_of _ _); rewrite ?heard_elsewhere, !finned_app_iff, finned_came by congruence; intuition congruence.
        -- intros j Uj Nj. specialize (C _ Uj Nj) as [C1 C2]. rewrite !heard_app, C1, !finned_app_iff. split; [reflexivity|tauto].
        -- now rewrite !others_app, D.
        -- now apply fins_more.
  - destruct (way_of _ _); try discriminate; now apply Quiet.
  - destruct (_ =? _); [discriminate|now apply Quiet].
Qed.

(** ** Runs *)
Lemma relayed_on es ies y c e ls : relayed es ies y -> c_server c = c_server (y_base y) -> relayed es ies (set_enc (set_in (set_base y c) (follow (y_in y) ls)) e).
Proof.
  intros [A B C D E] S. assert (Me : me c = me (y_base y)) by (unfold me; now rewrite S). constructor; cbn [set_enc set_in set_base y_base y_in y_ways]; auto.
  - now apply follow_passes.
  - unfold wired in *. cbn [set_enc set_in set_base y_base y_in y_ways]. rewrite Me. exact B.
  - unfold elsewhere in *. cbn [set_enc set_in set_base y_base y_in y_ways]. rewrite Me. exact C.
  - now apply follow_fins.
Qed.
(** What the controller is given for an event, and its own run of it. *)
Definition given y e : list event3 := match c_life (y_base y) with
  | Finished3 | Failed3 _ => []
  | Waiting3 => [e]
  | Running3 => match inlet y e with Halts _ => [] | Brings _ _ es => es end end.
Fixpoint fed c (es : list event3) : trace3 := match es with [] => [] | e :: es => (e,snd (conn3_did c e)) :: fed (fst (conn3_did c e)) es end.
Lemma fed_right c0 : forall es t c, runs3 c0 t c -> runs3 c0 (t ++ fed c es) (fst (feed c es)) /\ events3 (fed c es) = es /\ acts3 (fed c es) = snd (feed c es).
Proof.
  induction es as [|e es IH]; intros t c R; cbn [feed fed]; [rewrite app_nil_r; auto|].
  pose proof (R3_step _ _ _ e R) as R1. destruct (IH _ _ R1) as (A & B & C). destruct (conn3_did c e) as [c1 a]. cbn [fst snd] in *. destruct (feed c1 es) as [c2 b]. cbn [fst snd] in *.
  rewrite <- app_assoc in A. split; [exact A|]. unfold events3, acts3 in *. cbn [map flat_map concat fst snd]. rewrite ?B, ?C. split; [now f_equal|]. first [reflexivity|now rewrite <- C].
Qed.
(** The run [T] of the program that ends in [y], and the run [t] of the
    controller inside. *)
Inductive nested (y0 : dyn3) : trace3 -> dyn3 -> trace3 -> Prop :=
| NS_open : nested y0 [] y0 []
| NS_step T y t e : nested y0 T y t -> nested y0 (T ++ [(e,snd (dyn3_did y e))]) (fst (dyn3_did y e)) (t ++ fed (y_base y) (given y e)).
Lemma nested_lone y0 T y t : nested y0 T y t -> lone y0 T y. Proof. induction 1; now constructor. Qed.
Lemma lone_nested y0 T y : lone y0 T y -> exists t, nested y0 T y t. Proof. induction 1 as [|T y e _ (t & N)]; [exists []; constructor|]. eexists. constructor. exact N. Qed.
Lemma inlet_base y e y1 pre inn : inlet y e = Brings y1 pre inn -> y_base y1 = y_base y /\ y_room y1 = y_room y /\ y_wait y1 = y_wait y.
Proof.
  assert (S : forall z, Brings y [] [z] = Brings y1 pre inn -> y_base y1 = y_base y /\ y_room y1 = y_room y /\ y_wait y1 = y_wait y) by (intros z [= <- _ _]; auto).
  destruct e as [p|d|id code|id code| | |id]; cbn [inlet]; try (now apply S).
  - destruct (peer_uni _ _); [intros I; destruct (uni_ids _ _ _ _ _ I) as (A & B & C & _); auto|]. destruct (request_id _); [|now apply S]. unfold came_request. cbv zeta.
    destruct (lane_of _ _) as [l|]; [destruct (l_quit l); [intros [= <- _ _]; auto|]|destruct (c_server _); [|now apply S]]; intros I; destruct (refresh_ids _ _ _ _ _ I) as (A & B & C & _); auto.
  - destruct (way_of _ _); try discriminate; now apply S.
  - destruct (_ =? _); [discriminate|now apply S].
Qed.
Lemma carry_base y0 y1 pre inn : y_base (fst (carry_on y0 y1 pre inn)) = fst (feed (y_base y1) inn).
Proof. unfold carry_on. destruct (feed (y_base y1) inn) as [c acts]. destruct (writes _ acts) as [y3 o] eqn:W. cbn [fst]. now rewrite (writes_same _ _ _ _ W). Qed.
Lemma did_base y e : y_base (fst (dyn3_did y e)) = fst (feed (y_base y) (given y e)) \/
  (c_life (y_base y) = Running3 /\ given y e = [] /\ exists w, inlet y e = Halts w /\ dyn3_did y e = (set_base y (with_life (y_base y) (Failed3 w)),lost (y_base y) ++ [H3Close (code3 w)])).
Proof.
  unfold dyn3_did, given. destruct (c_life (y_base y)) eqn:L; [left|destruct (inlet y e) as [w|y1 pre inn] eqn:I; [right; unfold ends3; eauto|left]|left; reflexivity|left; reflexivity].
  - destruct e; try (apply carry_base). destruct (bytes_eqb _ _); apply carry_base.
  - rewrite carry_base. now rewrite (proj1 (inlet_base _ _ _ _ _ I)).
Qed.

Section Runs.
Variables (c0 : conn3) (room wait : nat).
Hypothesis Op : opened3 c0.
Local Abbreviation y0 := (dyn3_open c0 room wait).
(** The controller inside runs as it would alone; it is as [y] has it,
    unless the layer has given up the connection before it did. *)
Theorem nested_runs T y t : nested y0 T y t -> exists c, runs3 c0 t c /\ (y_base y = c \/ live c /\ exists w, y_base y = with_life c (Failed3 w)).
Proof.
  induction 1 as [|T y t e N (c & R & B)]; [exists c0; split; [constructor|now left]|]. destruct B as [E|(L & w & E)].
  - destruct (did_base y e) as [D|(L & G & w & _ & D)].
    + exists (fst (feed (y_base y) (given y e))). split; [|now left]. rewrite E in *. exact (proj1 (fed_right _ _ _ _ R)).
    + exists c. rewrite G, D. cbn [fed fst set_base y_base]. rewrite app_nil_r, <- E in *. split; [exact R|]. right. split; [now right|eauto].
  - exists c. assert (F : c_life (y_base y) = Failed3 w) by now rewrite E. unfold given, dyn3_did. rewrite F. cbn [fed fst]. rewrite app_nil_r. split; [exact R|]. right. eauto.
Qed.
Corollary nested_live T y t : nested y0 T y t -> live (y_base y) -> runs3 c0 t (y_base y).
Proof. intros N L. destruct (nested_runs _ _ _ N) as (c & R & [->|(_ & w & E)]); [exact R|]. rewrite E in L. destruct L; discriminate. Qed.
Theorem nested_relayed T y t : nested y0 T y t -> live (y_base y) -> relayed (events3 T) (events3 t) y.
Proof.
  induction 1 as [|T y t e H IH].
  - intros _. constructor.
    + intros id _. split; [reflexivity|]. split; [intros (d & [] & _)|intros (l & [=] & _)].
    + intros id _. split; [reflexivity|]. split; intros (d & [] & _).
    + intros id _ _. split; [reflexivity|]. split; intros (d & [] & _).
    + reflexivity.
    + intros id l [=].
  - pose proof (nested_live _ _ _ H) as Rn. destruct (lone_reads c0 Op _ _ _ _ (nested_lone _ _ _ _ H)) as (_ & _ & Rd & _).
    assert (Es : events3 (T ++ [(e,snd (dyn3_did y e))]) = events3 T ++ [e]) by (unfold events3; now rewrite map_app). rewrite Es. clear Es. unfold dyn3_did, given.
    assert (Go : forall y1 pre inn, y_base y1 = y_base y -> runs3 c0 t (y_base y) -> (live (fst (feed (y_base y1) inn)) -> relayed (events3 T ++ [e]) (events3 t ++ inn) y1) -> let y2 := fst (carry_on y y1 pre inn) in live (y_base y2) -> relayed (events3 T ++ [e]) (events3 (t ++ fed (y_base y) inn)) y2).
    { intros y1 pre inn Eb R P. cbv zeta. rewrite carry_base. intros L. destruct (fed_right _ inn _ _ R) as (R' & Et & _). unfold carry_on. rewrite Eb in *. pose proof (feed_live inn (y_base y)) as Lb. destruct (feed (y_base y) inn) as [c acts]. cbn [fst] in *. destruct (writes _ acts) as [y3 o] eqn:W. cbn [fst]. rewrite (writes_same _ _ _ _ W).
      cbn [set_enc set_in set_base y_base y_in]. replace (events3 (t ++ fed (y_base y) inn)) with (events3 t ++ inn) by (unfold events3 in *; now rewrite map_app, Et).
      apply (relayed_on _ _ y1 c); [exact (P L)|]. rewrite Eb. destruct (live_lanes _ _ _ Op R' L) as [-> _]. destruct (live_lanes _ _ _ Op R (Lb L)) as [-> _]. reflexivity. }
    assert (Wq : forall pre, came e = false -> live (y_base y) -> live (y_base (fst (carry_on y y pre [e]))) -> relayed (events3 T ++ [e]) (events3 (t ++ fed (y_base y) [e])) (fst (carry_on y y pre [e]))).
    { intros pre N L. apply Go; auto. intros _. apply quiet_relayed; auto. }
    destruct (c_life (y_base y)) eqn:L.
    + assert (Lw : live (y_base y)) by now left. destruct e as [p|d|id code|id code| | |id]; try (now apply Wq).
      * destruct (bytes_eqb p alpn_h3); now apply Wq.
      * intros X. exfalso. rewrite carry_base in X. cbn [feed] in X. unfold conn3_did in X. rewrite L in X. cbn in X. destruct X; discriminate.
    + assert (Lw : live (y_base y)) by now right. specialize (IH Lw). specialize (Rn Lw). specialize (Rd Lw). destruct (inlet y e) as [w|y1 pre inn] eqn:I.
      * unfold ends3. cbn [fst set_base y_base]. intros [X|X]; discriminate.
      * destruct (inlet_reads c0 _ _ _ _ _ _ _ Rn L Rd I) as (E1 & _ & _ & X). apply (Go y1 pre inn E1 Rn). intros Lv. destruct (X Lv) as [Hd _]. pose proof (he_apart _ _ _ _ _ _ (hd_mind _ _ Hd)) as Nd.
        apply (inlet_relayed _ _ y e y1 pre inn (re_heeds _ _ Rd) IH Nd); [|exact I]. intros d -> Q La. destruct (c_server (y_base y)) eqn:Sv; [reflexivity|]. exfalso.
        assert (U : peer_uni (c_server (y_base y)) (r3_sid d) = false) by (destruct (peer_uni _ _) eqn:U; [apply peer_uni_right in U; destruct (uni_request _ _ U Q)|reflexivity]).
        cbn [inlet] in I. rewrite U in I. rewrite (proj2 (request_right _) Q) in I. unfold came_request in I. cbv zeta in I. rewrite La, Sv in I. injection I as <- _ <-. cbn [feed] in Lv.
        assert (K : known (y_base y) (r3_sid d) = false). { unfold known. destruct (lane_of (m_lanes (c_in (y_base y))) (r3_sid d)) as [l|] eqn:Z; [|reflexivity]. destruct (proj1 (lane_out _ _) La). apply (re_cover _ _ Rd). apply lane_in in Z as [Z <-]. now apply in_map. }
        assert (D : c_life (fst (conn3_did (y_base y) (H3Came d))) = Failed3 Misused) by (unfold conn3_did; rewrite L; unfold live_step, running_step; rewrite Sv in *; rewrite U, (proj2 (request_right _) Q); unfold request_step; rewrite K, Sv; reflexivity).
        destruct (conn3_did _ _) as [c1 a]. cbn [fst] in *. destruct Lv; congruence.
    + cbn [fst]. intros [X|X]; congruence.
    + cbn [fst]. intros [X|X]; congruence.
Qed.
End Runs.
