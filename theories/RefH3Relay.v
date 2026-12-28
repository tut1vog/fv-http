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

(** ** Runs *)
Section Runs.
Variables (c0 : conn3) (room wait : nat).
Hypothesis Op : opened3 c0.
Theorem lone_passes T y : lone (dyn3_open c0 room wait) T y -> live (y_base y) -> exists t, runs3 c0 t (y_base y) /\ passed (events3 t) (y_in y).
Proof.
  induction 1 as [|T y e H IH].
  - intros _. exists []. split; [constructor|]. intros id _. split; [reflexivity|]. split; [intros (d & [] & _)|intros (l & [=] & _)].
  - destruct (lone_reads c0 Op _ _ _ _ H) as (_ & _ & Rd & _). unfold dyn3_did.
    assert (Go : forall t y1 pre inn, runs3 c0 t (y_base y1) -> (live (fst (feed (y_base y1) inn)) -> passed (events3 t ++ inn) (y_in y1)) -> let y2 := fst (carry_on y y1 pre inn) in live (y_base y2) -> exists t, runs3 c0 t (y_base y2) /\ passed (events3 t) (y_in y2)).
    { intros t y1 pre inn R P. unfold carry_on. destruct (feed_run c0 inn _ _ R) as (t' & R' & Et & _). destruct (feed (y_base y1) inn) as [c acts]. cbn [fst] in *. destruct (writes _ acts) as [y3 o] eqn:W. cbv zeta. cbn [fst]. rewrite (writes_same _ _ _ _ W).
      cbn [set_enc set_in set_base y_base y_in]. intros L. exists (t ++ t'). split; [exact R'|]. replace (events3 (t ++ t')) with (events3 t ++ inn) by (unfold events3 in *; now rewrite map_app, Et). apply follow_passes. exact (P L). }
    assert (Up : forall pre inn, live (y_base (fst (carry_on y y pre inn))) -> live (y_base y)).
    { intros pre inn. unfold carry_on. pose proof (feed_live inn (y_base y)) as X. destruct (feed (y_base y) inn) as [c acts]. cbn [fst] in X. destruct (writes _ acts) as [y3 o] eqn:W. cbn [fst]. rewrite (writes_same _ _ _ _ W). exact X. }
    assert (Wq : forall pre, (forall d, e <> H3Came d) -> live (y_base y) -> live (y_base (fst (carry_on y y pre [e]))) -> exists t, runs3 c0 t (y_base (fst (carry_on y y pre [e]))) /\ passed (events3 t) (y_in (fst (carry_on y y pre [e])))).
    { intros pre N L. destruct (IH L) as (t & R & P). apply (Go t); [exact R|]. intros _. apply passes_more; [exact P|]. intros id _. split; [destruct e; try reflexivity; destruct (N _ eq_refl)|]. intros (d & [E|[]] & _). exact (N _ E). }
    destruct (c_life (y_base y)) eqn:L.
    + assert (Lw : live (y_base y)) by now left. destruct (IH Lw) as (t & R & P). destruct e as [p|d|id code|id code| | |id]; try (now apply Wq).
      * destruct (bytes_eqb p alpn_h3); now apply Wq.
      * intros X. exfalso. unfold carry_on in X. cbn [feed] in X. unfold conn3_did in X. rewrite L in X. cbn [ends3 app] in X. destruct (writes _ _) as [y3 o] eqn:W in X. cbn [fst] in X. rewrite (writes_same _ _ _ _ W) in X. cbn in X. destruct X; discriminate.
    + assert (Lw : live (y_base y)) by now right. destruct (IH Lw) as (t & R & P). specialize (Rd Lw). destruct (inlet y e) as [w|y1 pre inn] eqn:I.
      * unfold ends3. cbn [fst set_base y_base]. intros [X|X]; discriminate.
      * destruct (inlet_reads c0 _ _ _ _ _ _ _ R L Rd I) as (E1 & _ & _ & X). rewrite <- E1 in R. apply (Go t); [exact R|]. intros Lv. destruct (X Lv) as [Hd _]. pose proof (he_apart _ _ _ _ _ _ (hd_mind _ _ Hd)) as Nd.
        assert (Quiet : (forall d, e <> H3Came d) -> Brings y [] [e] = Brings y1 pre inn -> passed (events3 t ++ inn) (y_in y1)).
        { intros N [= <- _ <-]. apply passes_more; [exact P|]. intros id _. split; [destruct e; try reflexivity; destruct (N _ eq_refl)|]. intros (d & [E|[]] & _). exact (N _ E). }
        destruct e as [p|d|id code|id code| | |id]; cbn [inlet] in I; try (now apply Quiet).
        -- destruct (peer_uni _ _) eqn:U.
           ++ apply peer_uni_right in U. exact (uni_passes _ _ _ _ _ _ P (fun X => uni_request _ _ U X) Nd I).
           ++ destruct (request_id _) eqn:Q.
              ** apply (request_passes _ y d y1 pre); auto. intros La. destruct (c_server (y_base y)) eqn:Sv; [reflexivity|]. exfalso.
                 unfold came_request in I. cbv zeta in I. rewrite La, Sv in I. injection I as <- _ <-. cbn [feed] in Lv.
                 assert (K : known (y_base y) (r3_sid d) = false). { unfold known. destruct (lane_of (m_lanes (c_in (y_base y))) (r3_sid d)) as [l|] eqn:Z; [|reflexivity]. destruct (proj1 (lane_out _ _) La). apply (re_cover _ _ Rd). apply lane_in in Z as [Z <-]. now apply in_map. }
                 assert (D : c_life (fst (conn3_did (y_base y) (H3Came d))) = Failed3 Misused) by (unfold conn3_did; rewrite L; unfold live_step, running_step; rewrite Sv, U, Q; unfold request_step; rewrite K, Sv; reflexivity).
                 destruct (conn3_did _ _) as [c1 a]. cbn [fst] in *. destruct Lv; congruence.
              ** injection I as <- _ <-. apply passes_more; [exact P|]. intros id Nu. apply uni_silent; [exact Nu|]. intros Z. apply request_right in Z. congruence.
        -- destruct (way_of _ _); try discriminate; now apply Quiet.
        -- destruct (_ =? _); [discriminate|now apply Quiet].
    + cbn [fst]. intros [X|X]; congruence.
    + cbn [fst]. intros [X|X]; congruence.
Qed.
End Runs.
