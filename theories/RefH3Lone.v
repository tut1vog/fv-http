(** One program with the dynamic table, before any peer.

    The controller inside makes a run of its own ([RefH3Run.runs3]), on
    events of the layer's making, so all that is known of its runs holds
    of it.  Here is what ties that run to the octets that have come from
    the peer: as long as the connection is live, the layer has read them as
    [RefH3Heeds.heeds] says, every stream that the controller knows is one
    that the layer reads, and a request stream that the layer does not
    know has brought nothing. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Support RefH3Press RefH3Dynamic RefH3Follow RefH3Link RefH3Inlet RefH3Heeds.
Import ListNotations.
Local Abbreviation req := (identifiers AtClient Bidi).
Local Abbreviation uni_ := (fun y id => identifiers (opposite (me (y_base y))) Uni id).

(** ** The controller *)
Definition live c := c_life c = Waiting3 \/ c_life c = Running3.
Lemma opened_waits c0 : opened3 c0 -> c_life c0 = Waiting3 /\ m_lanes (c_in c0) = [].
Proof. intros [(name & ->)|(name & jobs & E)]; [split; reflexivity|]. unfold conn3_client in E. destruct (_ && _); [|discriminate]. injection E as <-. split; reflexivity. Qed.
Lemma live_alive c0 t c : opened3 c0 -> runs3 c0 t c -> live c -> alive c0 t c.
Proof.
  intros Op R L. pose proof (coursed _ _ _ Op R) as C. destruct C as [t c A|t c _ E _|t c A|t c e w A S N|t c e _ B]; [exact A|..]; exfalso.
  - destruct L; congruence.
  - destruct L; discriminate.
  - destruct L; discriminate.
  - destruct B as [B|(w & B)], L; congruence.
Qed.
Lemma live_lanes c0 t c : opened3 c0 -> runs3 c0 t c -> live c -> c_server c = c_server c0 /\ Forall (fun l => req (l_id l)) (m_lanes (c_in c)).
Proof.
  intros Op R L. pose proof (live_alive _ _ _ Op R L) as A. split; [exact (proj1 (opened_way _ _ _ Op A))|]. destruct A as [[_ ->]|(S & _)]; [rewrite (proj2 (opened_waits _ Op)); constructor|].
  pose proof (co_in _ _ _ (proj1 (so_core _ _ _ S))) as H. eapply Forall_impl; [|exact (he_lanes _ _ _ _ _ _ H)]. intros l K. exact (lo_id _ _ _ K).
Qed.
(** A connection that is over stays so. *)
Lemma over_stays c e : ~ live c -> conn3_did c e = (c,[]).
Proof. intros N. unfold conn3_did. destruct (c_life c) eqn:L; [destruct N; now left|destruct N; now right|reflexivity|reflexivity]. Qed.
Lemma live_before c e : live (fst (conn3_did c e)) -> live c.
Proof. intros L. destruct (c_life c) eqn:E; [now left|now right|..]; rewrite over_stays in L; auto; intros [X|X]; congruence. Qed.
Lemma feed_run c0 : forall es t c, runs3 c0 t c -> exists t', runs3 c0 (t ++ t') (fst (feed c es)) /\ events3 t' = es /\ acts3 t' = snd (feed c es).
Proof.
  induction es as [|e es IH]; intros t c R; cbn [feed].
  - exists []. rewrite app_nil_r. auto.
  - pose proof (R3_step _ _ _ e R) as R1. destruct (IH _ _ R1) as (t' & A & B & C). destruct (conn3_did c e) as [c1 a]. cbn [fst snd] in *. destruct (feed c1 es) as [c2 b]. cbn [fst snd] in *.
    exists ((e,a) :: t'). split; [now rewrite <- app_assoc in A|]. cbn [events3 acts3 map flat_map fst snd]. split; [f_equal; exact B|]. now rewrite <- C.
Qed.
Lemma feed_live : forall es c, live (fst (feed c es)) -> live c.
Proof.
  induction es as [|e es IH]; intros c; cbn [feed]; [auto|]. pose proof (live_before c e) as L. destruct (conn3_did c e) as [c1 a]. specialize (IH c1). destruct (feed c1 es) as [c2 b]. cbn [fst] in *. auto.
Qed.

(** ** What the controller knows, the layer reads *)
Definition ids (y : dyn3) := map l_id (m_lanes (y_in y)).
Lemma mind_only y m : y_in y = m -> set_in y m = y. Proof. intros <-. now destruct y. Qed.
Lemma lane_unique ls id l l' : NoDup (map l_id ls) -> In l' ls -> l_id l' = id -> lane_of ls id = Some l -> l' = l.
Proof.
  intros N I E L. induction ls as [|x ls IH]; [destruct I|]. cbn [map] in N. inversion N as [|? ? N1 N2]; subst. unfold lane_of in L. cbn [find] in L. destruct (Nat.eqb_spec (l_id x) (l_id l')) as [Ex|Ex].
  - injection L as ->. destruct I as [->|I]; [reflexivity|]. destruct N1. rewrite Ex. now apply in_map.
  - destruct I as [->|I]; [congruence|]. now apply IH.
Qed.
Lemma cease_heeds es y id l : heeds es y -> lane_of (m_lanes (y_in y)) id = Some l -> l_quit l = false -> heeds es (set_in y (cease (y_in y) id)).
Proof.
  intros [A B C D E F] L Q. pose proof (lane_in _ _ _ L) as [I El]. pose proof (he_lanes _ _ _ _ _ _ A) as Fl. rewrite Forall_forall in Fl.
  constructor; auto; cbn [set_in y_in y_ways y_base].
  - apply cease_held; [exact A|rewrite <- El; now apply in_map|rewrite <- El; exact (lo_id _ _ _ (Fl _ I))|]. intros l' I' E'.
    rewrite (lane_unique _ _ _ _ (he_apart _ _ _ _ _ _ A) I' E' L). exact Q.
  - intros j l0. cbn [cease m_lanes]. rewrite change_lookup by reflexivity. destruct (_ =? _); [|apply B]. destruct (lane_of (m_lanes (y_in y)) j) as [l1|] eqn:L1; [|discriminate]. cbn [option_map]. intros [= <-]. destruct (B _ _ L1) as (z & Z & _). exists z. cbn [RefH3Mind.left l_seen l_quit]. split; [exact Z|discriminate].
Qed.
Lemma enroll_heeds es y id dir : heeds es y -> req id -> ~ In id (ids y) -> heard es id = [] -> heeds es (set_in y (enroll (y_in y) id dir)).
Proof.
  intros [A B C D E F] Nu N H. constructor; auto; cbn [set_in y_in y_ways y_base].
  - now apply enroll_held.
  - intros j l0. cbn [enroll m_lanes]. rewrite lane_app. destruct (lane_of (m_lanes (y_in y)) j) as [l1|] eqn:L1; [intros [= <-]; now apply B|]. unfold lane_of. cbn [find new_lane l_id]. destruct (Nat.eqb_spec id j) as [<-|]; [|discriminate]. intros [= <-]. exists []. rewrite H. auto.
Qed.
Definition fresh_or es y := forall id, req id -> ~ In id (ids y) -> heard es id = [].
Lemma follow1_heeds es y l : heeds es y -> fresh_or es y -> req (l_id l) -> let y' := set_in y (follow1 (y_in y) l) in heeds es y' /\ fresh_or es y' /\ In (l_id l) (ids y') /\ incl (ids y) (ids y').
Proof.
  intros H N Nu. unfold follow1.
  assert (C : forall y0 l', heeds es y0 -> lane_of (m_lanes (y_in y0)) (l_id l) = Some l' -> let y' := set_in y0 (if l_quit l && negb (l_quit l') then cease (y_in y0) (l_id l) else y_in y0) in heeds es y' /\ ids y' = ids y0).
  { intros y0 l' H0 L'. destruct (l_quit l && negb (l_quit l')) eqn:Q; cbv zeta.
    - apply andb_true_iff in Q as [_ Q]. apply negb_true_iff in Q. split; [now apply cease_heeds with l'|]. unfold ids. cbn [set_in y_in cease m_lanes]. now apply change_ids.
    - rewrite mind_only by reflexivity. auto. }
  destruct (lane_of (m_lanes (y_in y)) (l_id l)) as [l'|] eqn:L.
  - rewrite L. destruct (C _ _ H L) as (A & B). cbv zeta in *. unfold fresh_or. rewrite B. split; [exact A|]. split; [exact N|]. split; [|apply incl_refl]. apply lane_in in L as [I <-]. now apply in_map.
  - pose proof (proj1 (lane_out _ _) L) as Ni. pose proof (enroll_heeds _ _ _ (l_dir l) H Nu Ni (N _ Nu Ni)) as H1.
    assert (L1 : lane_of (m_lanes (enroll (y_in y) (l_id l) (l_dir l))) (l_id l) = Some (new_lane (l_id l) (l_dir l))) by (cbn [enroll m_lanes]; rewrite lane_app, L; unfold lane_of; cbn [find new_lane l_id]; now rewrite Nat.eqb_refl).
    rewrite L1. destruct (C _ _ H1 L1) as (A & B). cbv zeta in *. cbn [set_in y_in] in *. change (set_in (set_in y (enroll (y_in y) (l_id l) (l_dir l)))) with (set_in y) in *.
    assert (Id : ids (set_in y (enroll (y_in y) (l_id l) (l_dir l))) = ids y ++ [l_id l]) by (unfold ids; cbn [set_in y_in enroll m_lanes]; now rewrite map_app).
    unfold fresh_or. rewrite B, Id. split; [exact A|]. split; [|split; [apply in_or_app; right; now left|intros j J; apply in_or_app; now left]].
    intros j Nj J. apply N; [exact Nj|]. intros X. apply J, in_or_app. now left.
Qed.
Lemma follow_heeds es ls : forall y, heeds es y -> fresh_or es y -> Forall (fun l => req (l_id l)) ls -> let y' := set_in y (follow (y_in y) ls) in heeds es y' /\ fresh_or es y' /\ incl (map l_id ls) (ids y') /\ incl (ids y) (ids y').
Proof.
  induction ls as [|l ls IH]; intros y H N F; cbv zeta.
  - cbn [follow fold_left]. rewrite mind_only by reflexivity. split; [exact H|]. split; [exact N|]. split; [intros ? []|apply incl_refl].
  - inversion F as [|? ? F1 F2]; subst. destruct (follow1_heeds _ _ _ H N F1) as (A & B & C & D). destruct (IH _ A B F2) as (A1 & B1 & C1 & D1). cbn [set_in y_in] in *.
    change (follow (y_in y) (l :: ls)) with (follow (follow1 (y_in y) l) ls). split; [exact A1|]. split; [exact B1|]. split; [|exact (incl_tran D D1)]. intros j [<-|J]; [exact (D1 _ C)|exact (C1 _ J)].
Qed.
Lemma press_same y e id b fin y' out : press_out y e id b fin = (y',out) -> y' = set_enc y (y_enc y').
Proof.
  unfold press_out. assert (S : forall o, (y,o) = (y',out) -> y' = set_enc y (y_enc y')) by (intros o [= <- _]; now destruct y).
  destruct (read_one Open b) as [| | | |f r]; try (now apply S). destruct f; try (now apply S). destruct (decompress _ _ _ _ _); try (now apply S). destruct (fits _); [|now apply S]. destruct (press _ _ _) as [[e' cmds] s]. intros [= <- _]. reflexivity.
Qed.
Lemma writes_same : forall acts y y' out, writes y acts = (y',out) -> y' = set_enc y (y_enc y').
Proof.
  induction acts as [|a acts IH]; intros y y' out; cbn [writes]; [intros [= <- _]; now destruct y|]. destruct (write1 y a) as [y1 b] eqn:W. destruct (writes y1 acts) as [y2 d] eqn:Ws. intros [= <- _].
  assert (E : y1 = set_enc y (y_enc y1)).
  { unfold write1 in W. assert (S : forall o, (y,o) = (y1,b) -> y1 = set_enc y (y_enc y1)) by (intros o [= <- _]; now destruct y). destruct a; try (now apply (S _ W)). destruct (_ =? _); [exact (S _ W)|]. destruct (_ =? _); [exact (S _ W)|].
    destruct (y_enc y) as [e|]; [|exact (S _ W)]. destruct (existsb _ _); [exact (S _ W)|]. exact (press_same _ _ _ _ _ _ _ W). }
  rewrite (IH _ _ _ Ws), E. reflexivity.
Qed.

(** ** One event *)
Record reads es y : Prop := {
  re_heeds : heeds es y;
  re_fresh : fresh_or es y;
  re_cover : incl (map l_id (m_lanes (c_in (y_base y)))) (ids y) }.
Lemma heeds_ext es es' y y' : heeds es y -> (forall id, uni_ y id \/ req id -> heard es' id = heard es id) -> c_server (y_base y') = c_server (y_base y) -> y_room y' = y_room y -> y_wait y' = y_wait y -> y_in y' = y_in y -> y_ways y' = y_ways y -> heeds es' y'.
Proof.
  intros [A B C D E F] H S R W I Y. assert (Me : me (y_base y') = me (y_base y)) by (unfold me; now rewrite S). assert (Nt : nothing_yet y' = nothing_yet y) by (unfold nothing_yet; now rewrite R, W).
  constructor; rewrite ?I, ?Y, ?Me, ?Nt; auto.
  - unfold coders. rewrite Y. exact A.
  - intros id l L. rewrite H; [now apply B|right]. apply lane_in in L as [J <-]. pose proof (he_lanes _ _ _ _ _ _ A) as Fl. rewrite Forall_forall in Fl. exact (lo_id _ _ _ (Fl _ J)).
  - intros id U. rewrite H by now left. exact (E id U).
Qed.
Section Step.
Variables (c0 : conn3).
Hypothesis Op : opened3 c0.
Theorem carry_reads es' t y0 y1 pre inn y2 out : runs3 c0 t (y_base y1) -> (live (fst (feed (y_base y1) inn)) -> heeds es' y1 /\ fresh_or es' y1) -> carry_on y0 y1 pre inn = (y2,out) ->
  (exists t', runs3 c0 (t ++ t') (y_base y2) /\ events3 t' = inn) /\ (live (y_base y2) -> reads es' y2) /\ y_room y2 = y_room y1 /\ y_wait y2 = y_wait y1.
Proof.
  intros R H Ca. unfold carry_on in Ca. destruct (feed_run c0 inn _ _ R) as (t' & R' & Et & _). destruct (feed (y_base y1) inn) as [c acts] eqn:Fe. cbn [fst] in *.
  destruct (writes _ acts) as [y3 o] eqn:W. injection Ca as <- _. pose proof (writes_same _ _ _ _ W) as E. rewrite E. cbn [set_enc set_in set_base y_base y_in y_room y_wait].
  split; [eauto|]. split; [|auto]. intros L. destruct (H L) as [A B]. assert (L1 : live (y_base y1)) by (apply (feed_live inn); now rewrite Fe).
  destruct (live_lanes _ _ _ Op R L1) as [S1 _]. destruct (live_lanes _ _ _ Op R' L) as [S2 Fl]. destruct (follow_heeds _ (m_lanes (c_in c)) _ A B Fl) as (F1 & F2 & F3 & _).
  constructor.
  - eapply heeds_ext; [exact F1|reflexivity| |reflexivity|reflexivity|reflexivity|reflexivity]. cbn [set_enc set_in set_base y_base]. congruence.
  - exact F2.
  - exact F3.
Qed.

(** What the inlet leaves alone. *)
Lemma chew1_id who d l d' ys l' : chew1 who d l = Ate d' ys l' -> l_id l' = l_id l.
Proof.
  unfold chew1, tell. destruct (l_quit l); [discriminate|]. repeat match goal with |- context [match ?x with _ => _ end] => destruct x; try discriminate end; now intros [= _ _ <-].
Qed.
Lemma chew_id who : forall fuel d xs l d' xs' l', chew fuel who d xs l = inl (d',xs',l') -> l_id l' = l_id l.
Proof.
  induction fuel as [|n IH]; intros d xs l d' xs' l'; cbn [chew]; [now intros [= _ _ <-]|]. destruct (chew1 who d l) as [|f|d1 ys l1] eqn:C; [now intros [= _ _ <-]|discriminate|]. intros E. rewrite (IH _ _ _ _ _ _ E). exact (chew1_id _ _ _ _ _ _ C).
Qed.
Lemma refresh_ids y0 m y1 pre inn : refresh y0 m = Brings y1 pre inn -> y_base y1 = y_base y0 /\ y_room y1 = y_room y0 /\ y_wait y1 = y_wait y0 /\ ids y1 = map l_id (m_lanes m).
Proof.
  unfold refresh, swept. destruct (sweep _ _ _ _ _) as [[[d xs] ls]|[i f]] eqn:S; [|discriminate]. intros [= <- _ _]. cbn [set_in y_base y_room y_wait]. repeat (split; [reflexivity|]).
  unfold ids. cbn [set_in y_in]. transitivity (map l_id ls); [unfold counted; now destruct (owes_count _)|].
  assert (K : forall todo d0 xs0 past d1 xs1 ls1, sweep (me (y_base y0)) d0 xs0 past todo = inl (d1,xs1,ls1) -> map l_id ls1 = map l_id (past ++ todo)); [|exact (K _ _ _ [] _ _ _ S)].
  clear. induction todo as [|l todo IH]; intros d0 xs0 past d1 xs1 ls1; cbn [sweep]; [intros [= _ _ <-]; now rewrite app_nil_r|]. destruct (chew _ _ _ _ _) as [[[d2 xs2] l2]|f] eqn:C; [|discriminate]. intros E. rewrite (IH _ _ _ _ _ _ E), !map_app. cbn [map app]. rewrite <- app_assoc. cbn [app].
  do 2 f_equal. exact (chew_id _ _ _ _ _ _ _ _ C).
Qed.
Lemma uni_ids y d y1 pre inn : came_uni y d = Brings y1 pre inn -> y_base y1 = y_base y /\ y_room y1 = y_room y /\ y_wait y1 = y_wait y /\ ids y1 = ids y.
Proof.
  assert (St : forall id b fin, straight y id b fin = Brings y1 pre inn -> y_base y1 = y_base y /\ y_room y1 = y_room y /\ y_wait y1 = y_wait y /\ ids y1 = ids y) by (intros id b fin; unfold straight; intros [= <- _ _]; repeat split).
  assert (Ty : forall id w fin, came_typed y id w fin = Brings y1 pre inn -> y_base y1 = y_base y /\ y_room y1 = y_room y /\ y_wait y1 = y_wait y /\ ids y1 = ids y).
  { intros id w fin. destruct w as [b|b| |b|b]; cbn [came_typed]; try (intros [= <- _ _]; repeat split; fail).
    - unfold greeting_came. destruct (read_one Open b) as [| | | |f z]; try (now apply St); try (destruct fin; [now apply St|intros [= <- _ _]; repeat split]). destruct f; try (now apply St). destruct (enter _ _ _); [|now apply St]. destruct (adopt _ _). intros [= <- _ _]. repeat split.
    - destruct fin; [discriminate|]. unfold instructions_came. destruct (instruct _ _ _ _) as [[m r]|] eqn:I; [|discriminate]. intros R. destruct (refresh_ids _ _ _ _ _ R) as (A & B & C & D). cbn [set_ways y_base y_room y_wait] in *. repeat (split; [assumption|]). rewrite D. unfold ids. now rewrite (instruct_lanes _ _ _ _ _ _ I).
    - destruct fin; [discriminate|]. unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] r]|]; [|discriminate]. intros [= <- _ _]. repeat split. }
  unfold came_uni. cbv zeta. destruct (way_of _ _); try (now apply Ty); [|intros [= <- _ _]; repeat split].
  destruct (read_type _ _ _) as [q| |k r]; try (destruct (r3_fin d); [now apply St|intros [= <- _ _]; repeat split]). destruct k; try (now apply St); destruct (existsb _ _); try discriminate; now apply Ty.
Qed.

Lemma quiet_reads es e y : reads es y -> (forall id, uni_ y id \/ req id -> heard1 id e = []) -> heeds (es ++ [e]) y /\ fresh_or (es ++ [e]) y.
Proof.
  intros [A B C] N. assert (S : forall id, uni_ y id \/ req id -> heard (es ++ [e]) id = heard es id) by (intros id I; now rewrite heard_snoc, (N _ I), app_nil_r).
  split; [now apply heeds_ext with es y|]. intros id Nu I. rewrite S by now right. now apply B.
Qed.
(** A client is spoken to on a request stream that it has not opened: QUIC
    excludes it, and the controller takes it as such. *)
Definition stranger y e := exists d, e = H3Came d /\ req (r3_sid d) /\ lane_of (m_lanes (y_in y)) (r3_sid d) = None /\ c_server (y_base y) = false.
Theorem inlet_heeds es y e y1 pre inn : reads es y -> inlet y e = Brings y1 pre inn ->
  y_base y1 = y_base y /\ y_room y1 = y_room y /\ y_wait y1 = y_wait y /\ (stranger y e /\ inn = [e] \/ heeds (es ++ [e]) y1 /\ fresh_or (es ++ [e]) y1).
Proof.
  intros Rd. pose proof Rd as [A B C].
  assert (Same : (forall id, uni_ y id \/ req id -> heard1 id e = []) -> Brings y [] [e] = Brings y1 pre inn ->
    y_base y1 = y_base y /\ y_room y1 = y_room y /\ y_wait y1 = y_wait y /\ (stranger y e /\ inn = [e] \/ heeds (es ++ [e]) y1 /\ fresh_or (es ++ [e]) y1)).
  { intros N [= <- _ _]. do 3 (split; [reflexivity|]). right. now apply quiet_reads. }
  destruct e as [p|d|id code|id code| | |id]; cbn [inlet]; try (now apply Same).
  - destruct (peer_uni _ _) eqn:U.
    + apply peer_uni_right in U. intros I. destruct (uni_ids _ _ _ _ _ I) as (E1 & E2 & E3 & E4). do 3 (split; [assumption|]). right. split; [exact (uni_heeds _ _ _ A U _ _ _ I)|].
      intros j Nu J. rewrite heard_elsewhere by (intros <-; exact (uni_request _ _ U Nu)). apply B; [exact Nu|now rewrite <- E4].
    + assert (Nu0 : ~ uni_ y (r3_sid d)) by (intros X; apply peer_uni_right in X; congruence). destruct (request_id _) eqn:Q.
      * apply request_right in Q. intros I. destruct (lane_of (m_lanes (y_in y)) (r3_sid d)) as [l|] eqn:La.
        -- destruct (request_heeds _ _ _ _ _ _ A Q (fun X => ltac:(congruence)) I) as [_ H]. unfold came_request in I. cbv zeta in I. rewrite La in I.
           assert (X : y_base y1 = y_base y /\ y_room y1 = y_room y /\ y_wait y1 = y_wait y /\ ids y1 = ids y).
           { destruct (l_quit l); [injection I as <- _ _; repeat split|]. destruct (refresh_ids _ _ _ _ _ I) as (E1 & E2 & E3 & E4). repeat (split; [assumption|]). rewrite E4. cbn [pour m_lanes]. apply change_ids. intros q. unfold poured. now destruct (_ || _). }
           destruct X as (E1 & E2 & E3 & E4). do 3 (split; [assumption|]). right. split; [exact H|]. intros j Nu J. rewrite E4 in J. rewrite heard_elsewhere; [now apply B|]. intros <-. apply J. apply lane_in in La as [Li <-]. now apply in_map.
        -- pose proof (proj1 (lane_out _ _) La) as Ni. pose proof (B _ Q Ni) as He. pose proof (request_heeds es y d y1 pre inn A Q) as H. pose proof I as I0. unfold came_request in I0. cbv zeta in I0. rewrite La in I0. destruct (c_server (y_base y)) eqn:Sv.
           ++ destruct (H (fun _ => conj eq_refl He) I) as [_ H1]. destruct (refresh_ids _ _ _ _ _ I0) as (E1 & E2 & E3 & E4). do 3 (split; [assumption|]). right. split; [exact H1|].
              assert (E5 : ids y1 = ids y ++ [r3_sid d]) by (rewrite E4; cbn [pour enroll m_lanes]; rewrite change_ids by (intros q; unfold poured; now destruct (_ || _)); now rewrite map_app).
              intros j Nu J. rewrite E5 in J. rewrite heard_elsewhere; [apply B; [exact Nu|]|]; [intros X|intros <-]; apply J, in_or_app; [now left|right; now left].
           ++ injection I0 as <- _ <-. do 3 (split; [reflexivity|]). left. split; [|reflexivity]. exists d. auto.
      * apply Same. intros id [I|I]; cbn [heard1]; destruct (Nat.eqb_spec (r3_sid d) id) as [E|]; auto; subst id; [contradiction|apply request_right in I; congruence].
  - destruct (way_of _ _); try discriminate; now apply Same.
  - destruct (_ =? _); [discriminate|now apply Same].
Qed.
Lemma stops_so c e w : c_life c = Running3 -> live_step c e = Stops w -> e <> H3Ends -> conn3_did c e = ends3 c w.
Proof. intros L S N. unfold conn3_did. rewrite L. destruct e; try (now rewrite S). contradiction. Qed.
Lemma stranger_misused es y e : reads es y -> stranger y e -> c_life (y_base y) = Running3 -> live_step (y_base y) e = Stops Misused /\ e <> H3Ends.
Proof.
  intros [_ _ C] (d & -> & Q & La & Sv) L. split; [|discriminate]. assert (U : peer_uni (c_server (y_base y)) (r3_sid d) = false) by (destruct (peer_uni _ _) eqn:U; [apply peer_uni_right in U; destruct (uni_request _ _ U Q)|reflexivity]).
  assert (K : known (y_base y) (r3_sid d) = false). { unfold known. destruct (lane_of (m_lanes (c_in (y_base y))) (r3_sid d)) as [l|] eqn:X; [|reflexivity]. destruct (proj1 (lane_out _ _) La). apply C. apply lane_in in X as [X <-]. now apply in_map. }
  unfold live_step, running_step. rewrite Sv in *. rewrite U, (proj2 (request_right _) Q). unfold request_step. rewrite K, Sv. reflexivity.
Qed.
Theorem inlet_reads es t y e y1 pre inn : runs3 c0 t (y_base y) -> c_life (y_base y) = Running3 -> reads es y -> inlet y e = Brings y1 pre inn ->
  y_base y1 = y_base y /\ y_room y1 = y_room y /\ y_wait y1 = y_wait y /\ (live (fst (feed (y_base y1) inn)) -> heeds (es ++ [e]) y1 /\ fresh_or (es ++ [e]) y1).
Proof.
  intros _ L Rd I. destruct (inlet_heeds _ _ _ _ _ _ Rd I) as (E1 & E2 & E3 & [[S ->]|H]); do 3 (split; [assumption|]); [|auto]. intros Lv. exfalso.
  rewrite E1 in Lv. cbn [feed] in Lv. rewrite (stops_so _ _ _ L (proj1 (stranger_misused _ _ _ Rd S L)) (proj2 (stranger_misused _ _ _ Rd S L))) in Lv. cbn in Lv. destruct Lv; discriminate.
Qed.

(** ** Runs *)
Inductive lone (y0 : dyn3) : trace3 -> dyn3 -> Prop :=
| LN_open : lone y0 [] y0
| LN_step t y e : lone y0 t y -> lone y0 (t ++ [(e,snd (dyn3_did y e))]) (fst (dyn3_did y e)).
Theorem lone_reads room wait T y : lone (dyn3_open c0 room wait) T y ->
  y_room y = room /\ y_wait y = wait /\ (live (y_base y) -> reads (events3 T) y) /\
  exists t c, runs3 c0 t c /\ (y_base y = c \/ live c /\ exists w, y_base y = with_life c (Failed3 w)).
Proof.
  destruct (opened_waits _ Op) as [W0 L0]. induction 1 as [|T y e H (Rm & Wt & Rd & t & c & R & Eb)].
  - split; [reflexivity|]. split; [reflexivity|]. split; [|exists [],c0; split; [constructor|now left]]. intros _. constructor; [now apply heeds_open|intros ? ? ?; reflexivity|]. cbn [dyn3_open y_base]. rewrite L0. intros ? [].
  - rewrite events3_snoc. unfold dyn3_did.
    assert (Dead : ~ live (y_base y) -> y_room y = room /\ y_wait y = wait /\ (live (y_base y) -> reads (events3 T ++ [e]) y) /\ exists t c, runs3 c0 t c /\ (y_base y = c \/ live c /\ exists w, y_base y = with_life c (Failed3 w))) by (intros N; repeat (split; [assumption|]); split; [intros X; destruct (N X)|eauto]).
    assert (Lv : live (y_base y) -> y_base y = c) by (intros Lv; destruct Eb as [E|(_ & w & E)]; [exact E|]; rewrite E in Lv; destruct Lv; discriminate).
    assert (Go : forall y1 pre inn, y_base y1 = c -> y_room y1 = y_room y -> y_wait y1 = y_wait y -> (live (fst (feed (y_base y1) inn)) -> heeds (events3 T ++ [e]) y1 /\ fresh_or (events3 T ++ [e]) y1) ->
      let y2 := fst (carry_on y y1 pre inn) in y_room y2 = room /\ y_wait y2 = wait /\ (live (y_base y2) -> reads (events3 T ++ [e]) y2) /\ exists t c, runs3 c0 t c /\ (y_base y2 = c \/ live c /\ exists w, y_base y2 = with_life c (Failed3 w))).
    { intros y1 pre inn E1 E2 E3 X. destruct (carry_on y y1 pre inn) as [y2 out] eqn:Ca. cbv zeta. cbn [fst]. rewrite <- E1 in R. destruct (carry_reads _ _ _ _ _ _ _ _ R X Ca) as ((t' & R' & _) & A & B1 & B2). split; [congruence|]. split; [congruence|]. split; [exact A|]. eauto. }
    destruct (c_life (y_base y)) eqn:L; [| |apply Dead; intros [X|X]; congruence|apply Dead; intros [X|X]; congruence].
    + assert (Lw : live (y_base y)) by now left. specialize (Lv Lw). specialize (Rd Lw).
      assert (W : live (fst (feed (y_base y) [e])) -> heeds (events3 T ++ [e]) y /\ fresh_or (events3 T ++ [e]) y).
      { intros X. apply quiet_reads; [exact Rd|]. destruct e; try reflexivity. exfalso. cbn [feed] in X. unfold conn3_did in X. rewrite L in X. destruct X; discriminate. }
      destruct e; try (now apply Go). destruct (bytes_eqb _ alpn_h3); now apply Go.
    + assert (Lw : live (y_base y)) by now right. specialize (Lv Lw). specialize (Rd Lw). destruct (inlet y e) as [w|y1 pre inn] eqn:I.
      * unfold ends3. cbn [fst set_base y_base y_room y_wait]. split; [exact Rm|]. split; [exact Wt|]. split; [intros [X|X]; discriminate|]. exists t,c. split; [exact R|]. right. rewrite <- Lv. eauto.
      * rewrite <- Lv in R. destruct (inlet_reads _ _ _ _ _ _ _ R L Rd I) as (E1 & E2 & E3 & X). apply Go; auto; congruence.
Qed.
End Step.
