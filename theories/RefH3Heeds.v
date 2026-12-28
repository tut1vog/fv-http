(** The layer with the dynamic table before any peer: the way in.

    [RefH3Twin] speaks of two of these programs.  Here the peer is
    arbitrary, and so are the events.  Whatever has come, the reading of
    the request streams and of the encoder stream is a trace of HF, from
    the table and the number of waiting streams that this side has
    announced; each lane holds the octets of its stream; and the table is
    the one that the octets of the encoder stream make. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Press RefH3Dynamic RefH3Follow RefH3Link RefH3Inlet.
Import ListNotations.

(** ** More streams of a known kind *)
Lemma carrier_more who a b id : incl a b -> carrier who a id -> carrier who b id.
Proof. intros I [H|(H & K & J)]; [now left|right]. split; [exact H|]. split; [exact K|now apply I]. Qed.
Lemma observed_more who a b d src op d' : incl a b -> observed lim who a d src op d' -> observed lim who b d src op d'.
Proof.
  intros I [S H]. split; [exact S|]. destruct src, op; try exact H.
  - destruct H as (H & K). split; [now apply carrier_more with a|exact K].
  - destruct H as ((H & J) & K). split; [split; [exact H|now apply I]|exact K].
  - now apply carrier_more with a.
Qed.
Lemma trace_more who a b d xs d' : incl a b -> trace lim who a d xs d' -> trace lim who b d xs d'.
Proof. intros I. induction 1 as [|d src op n tail final O F _ IH]; [constructor|]. eapply more; [exact (observed_more _ _ _ _ _ _ _ I O)|exact F|exact IH]. Qed.
Lemma minded_more who a b d0 m : incl a b -> minded who a d0 m -> minded who b d0 m.
Proof. intros I [A B C D E]. constructor; auto. now apply trace_more with a. Qed.

(** ** What has been read *)
Definition coders (y : dyn3) : registry := flat_map (fun p => if is_instructions p then [(fst p,HFH3Control.Encoder)] else []) (y_ways y).
Lemma coders_in y id : In (id,HFH3Control.Encoder) (coders y) <-> exists b, In (id,Instructions b) (y_ways y).
Proof.
  unfold coders. rewrite in_flat_map. split.
  - intros ([i w] & I & J). destruct w; cbn in J; try destruct J as [J|[]]; try contradiction. injection J as ->. eauto.
  - intros (b & I). exists (id,Instructions b). split; [exact I|now left].
Qed.
Local Abbreviation uni_ := (fun y id => identifiers (opposite (me (y_base y))) Uni id).
Local Abbreviation req := (identifiers AtClient Bidi).
Definition nothing_yet (y : dyn3) := init_decoder (y_room y) (y_wait y).
Record heeds (es : list event3) (y : dyn3) : Prop := {
  hd_mind : minded (me (y_base y)) (coders y) (nothing_yet y) (y_in y);
  hd_lanes : forall id l, lane_of (m_lanes (y_in y)) id = Some l -> exists z, heard es id = l_seen l ++ z /\ (l_quit l = false -> l_fin l = false -> z = []);
  hd_ways : forall id w, In (id,w) (y_ways y) -> uni_ y id;
  hd_one : forall i j b c, In (i,Instructions b) (y_ways y) -> In (j,Instructions c) (y_ways y) -> i = j;
  hd_wire : forall id, uni_ y id -> match way_of (y_ways y) id with
    | Untyped b => heard es id = b /\ (forall k r, ~ RefH3Door.typed b k r) /\ forall w, In (id,w) (y_ways y) -> exists b, w = Untyped b
    | Greeting b => RefH3Door.typed (heard es id) Control b /\ forall b, ~ In (id,Instructions b) (y_ways y)
    | Instructions b => exists rest, RefH3Door.typed (heard es id) HFH3Control.Encoder rest /\ drained (resident_table (nothing_yet y)) rest (resident_table (m_dec (y_in y))) b
    | Feedback b => (exists rest, RefH3Door.typed (heard es id) HFH3Control.Decoder rest) /\ forall b, ~ In (id,Instructions b) (y_ways y)
    | Straight => forall b, ~ In (id,Instructions b) (y_ways y) end;
  hd_table : (forall id b, ~ In (id,Instructions b) (y_ways y)) -> resident_table (m_dec (y_in y)) = resident_table (nothing_yet y) }.

Theorem heeds_open c room wait : m_lanes (c_in c) = [] -> heeds [] (dyn3_open c room wait).
Proof.
  intros _. constructor; cbn [dyn3_open y_in y_ways y_base].
  - apply mind_begins. reflexivity.
  - discriminate.
  - intros ? ? [].
  - intros ? ? ? ? [].
  - intros id _. cbn. split; [reflexivity|]. split; [intros k r; discriminate|]. intros ? [].
  - reflexivity.
Qed.

(** ** The reading goes on *)
Lemma swept_right who seen d0 m m1 : minded who seen d0 m -> swept who m = inl m1 -> let m' := counted m1 in
  minded who seen d0 m' /\ resident_table (m_dec m') = resident_table (m_dec m) /\ Forall2 same_stream (m_lanes m) (m_lanes m') /\ Forall (fun l => chew1 who (m_dec m1) l = Still) (m_lanes m').
Proof.
  intros H S m'. destruct (swept_held _ _ _ _ _ H S) as (A & B & _ & D & E). split; [now apply counted_held|]. unfold m', counted. destruct (owes_count _); cbn [m_dec m_lanes resident_table]; auto.
Qed.
Lemma lanes_kept ls ls' id l' : Forall2 same_stream ls ls' -> lane_of ls' id = Some l' -> exists l, lane_of ls id = Some l /\ same_stream l l'.
Proof.
  induction 1 as [|a b ls ls' S F IH]; [discriminate|]. unfold lane_of in *. cbn [find]. pose proof S as (E & _). rewrite E. destruct (_ =? _); [intros [= <-]; eauto|exact IH].
Qed.
(** One more event, that leaves the unidirectional streams as they are. *)
Lemma refresh_heeds es y y0 m y1 pre inn : (forall m', heeds es (set_in y0 m') <-> heeds es (set_in y m')) -> y_base y0 = y_base y ->
  heeds es (set_in y m) -> refresh y0 m = Brings y1 pre inn -> pre = [] /\ heeds es y1 /\ y1 = set_in y0 (y_in y1) /\ inn = news (y_in y0) (y_in y1).
Proof.
  intros X Eb H. unfold refresh. rewrite Eb. destruct (swept _ m) as [m1|[i f]] eqn:S; [|discriminate]. intros [= <- <- <-]. split; [reflexivity|]. split; [|split; reflexivity]. apply X. destruct H as [A B C D E F].
  destruct (swept_right _ _ _ _ _ A S) as (A1 & A2 & A3 & _). constructor; auto; cbn [set_in y_in y_ways y_base] in *; unfold nothing_yet in *; cbn [y_room y_wait] in *.
  - intros id l' L. destruct (lanes_kept _ _ _ _ A3 L) as (l & L0 & (S1 & S2 & S3 & S4 & S5)). destruct (B _ _ L0) as (z & Z & Z'). exists z. rewrite S5, S3, S4. auto.
  - intros id U. specialize (E id U). destruct (way_of (y_ways y) id); auto. now rewrite A2.
  - intros N. rewrite A2. auto.
Qed.
Lemma heard_elsewhere es d id : r3_sid d <> id -> heard (es ++ [H3Came d]) id = heard es id.
Proof. intros N. rewrite heard_snoc. cbn [heard1]. rewrite (proj2 (Nat.eqb_neq _ _) N). apply app_nil_r. Qed.
Lemma heard_here es d : heard (es ++ [H3Came d]) (r3_sid d) = heard es (r3_sid d) ++ r3_data d.
Proof. now rewrite heard_snoc, heard1_here. Qed.

(** ** The request streams *)
Theorem request_poured es y d : heeds es y -> req (r3_sid d) -> (lane_of (m_lanes (y_in y)) (r3_sid d) = None -> c_server (y_base y) = true /\ heard es (r3_sid d) = []) ->
  (exists m, came_request y d = refresh y m /\ heeds (es ++ [H3Came d]) (set_in y m) /\ m_dec m = m_dec (y_in y) /\
    (m = pour (y_in y) (r3_sid d) (r3_data d) (r3_fin d) \/ (lane_of (m_lanes (y_in y)) (r3_sid d) = None /\ m = pour (enroll (y_in y) (r3_sid d) Request) (r3_sid d) (r3_data d) (r3_fin d)))) \/
  (came_request y d = Brings y [] [] /\ heeds (es ++ [H3Came d]) y).
Proof.
  intros H Nu Nw. set (id := r3_sid d) in *. pose proof H as [A B C D E F].
  assert (Un : forall j, uni_ y j -> heard (es ++ [H3Came d]) j = heard es j).
  { intros j U. apply heard_elsewhere. intros J. subst j. exact (uni_request _ _ U Nu). }
  assert (Go : forall m, minded (me (y_base y)) (coders y) (nothing_yet y) m -> resident_table (m_dec m) = resident_table (m_dec (y_in y)) ->
    (forall j l, lane_of (m_lanes m) j = Some l -> exists z, heard (es ++ [H3Came d]) j = l_seen l ++ z /\ (l_quit l = false -> l_fin l = false -> z = [])) ->
    heeds (es ++ [H3Came d]) (set_in y m)).
  { intros m M T L. constructor; auto; cbn [set_in y_in y_ways y_base].
    - intros j U. rewrite (Un j U). change (nothing_yet (set_in y m)) with (nothing_yet y). rewrite T. exact (E j U).
    - intros N. rewrite T. exact (F N). }
  assert (Po : forall m, minded (me (y_base y)) (coders y) (nothing_yet y) m -> (forall j l, lane_of (m_lanes m) j = Some l -> exists z, heard es j = l_seen l ++ z /\ (l_quit l = false -> l_fin l = false -> z = [])) ->
    forall j l, lane_of (m_lanes (pour m id (r3_data d) (r3_fin d))) j = Some l -> exists z, heard (es ++ [H3Came d]) j = l_seen l ++ z /\ (l_quit l = false -> l_fin l = false -> z = [])).
  { intros m _ L j l. cbn [pour m_lanes]. rewrite change_lookup by (intros q; unfold poured; now destruct (_ || _)). destruct (Nat.eqb_spec j id) as [->|N].
    - destruct (lane_of (m_lanes m) id) as [l0|] eqn:L0; [|discriminate]. cbn [option_map]. intros [= <-]. destruct (L _ _ L0) as (z & Z & Z'). unfold id. rewrite heard_here. fold id. rewrite Z. unfold poured. destruct (l_fin l0 || l_quit l0) eqn:Q.
      + exists (z ++ r3_data d). split; [now rewrite app_assoc|]. intros Q1 Q2. rewrite Q1, Q2 in Q. discriminate.
      + apply orb_false_iff in Q as [Q1 Q2]. rewrite (Z' Q2 Q1), app_nil_r. exists []. cbn [l_seen]. rewrite app_nil_r. auto.
    - intros L1. rewrite heard_elsewhere by (fold id; congruence). exact (L _ _ L1). }
  unfold came_request. cbv zeta. fold id. destruct (lane_of (m_lanes (y_in y)) id) as [l|] eqn:L.
  - destruct (l_quit l) eqn:Q.
    + right. split; [reflexivity|]. constructor; auto.
      * intros j l1 L1. destruct (B _ _ L1) as (z & Z & Z'). destruct (Nat.eq_dec id j) as [<-|N]; [|rewrite heard_elsewhere by exact N; eauto].
        unfold id. rewrite heard_here. fold id. rewrite Z. exists (z ++ r3_data d). split; [now rewrite app_assoc|]. assert (l1 = l) by congruence. subst l1. congruence.
      * intros j U. rewrite (Un j U). exact (E j U).
    + left. eexists. split; [reflexivity|]. split; [apply Go; [now apply pour_held|reflexivity|now apply Po]|]. split; [reflexivity|now left].
  - destruct (Nw eq_refl) as [-> He].
    assert (Ni : ~ In id (map l_id (m_lanes (y_in y)))) by now apply lane_out.
    left. eexists. split; [reflexivity|]. split; [|split; [reflexivity|right; auto]]. apply Go; [now apply pour_held, enroll_held|reflexivity|]. apply Po; [now apply enroll_held|]. intros j l1. cbn [enroll m_lanes]. rewrite lane_app. destruct (lane_of (m_lanes (y_in y)) j) as [l2|] eqn:L2; [intros [= <-]; now apply B|].
    unfold lane_of. cbn [find new_lane l_id]. destruct (Nat.eqb_spec id j) as [<-|]; [|discriminate]. intros [= <-]. exists []. rewrite He. auto.
Qed.
Theorem request_heeds es y d y1 pre inn : heeds es y -> req (r3_sid d) -> (lane_of (m_lanes (y_in y)) (r3_sid d) = None -> c_server (y_base y) = true /\ heard es (r3_sid d) = []) ->
  came_request y d = Brings y1 pre inn -> pre = [] /\ heeds (es ++ [H3Came d]) y1.
Proof.
  intros H Nu Nw. destruct (request_poured es y d H Nu Nw) as [(m & -> & Hm & _)|[-> Hm]]; [|now intros [= <- <- <-]].
  intros R. destruct (refresh_heeds (es ++ [H3Came d]) y y m y1 pre inn) as (P & Q & _); auto; tauto.
Qed.

(** ** The peer's unidirectional streams *)
Section Uni.
Variables (es : list event3) (y : dyn3) (d : ref3_delivery).
Hypothesis H : heeds es y.
Local Abbreviation id := (r3_sid d).
Local Abbreviation es' := (es ++ [H3Came d]).
Hypothesis U : uni_ y id.
Lemma lanes_there : forall j l, lane_of (m_lanes (y_in y)) j = Some l -> exists z, heard es' j = l_seen l ++ z /\ (l_quit l = false -> l_fin l = false -> z = []).
Proof.
  intros j l L. rewrite heard_elsewhere; [exact (hd_lanes _ _ H _ _ L)|]. intros <-. apply (uni_request _ _ U). apply lane_in in L as [I <-].
  pose proof (he_lanes _ _ _ _ _ _ (hd_mind _ _ H)) as F. rewrite Forall_forall in F. exact (lo_id _ _ _ (F _ I)).
Qed.
Lemma coders_quiet y' added : y_ways y' = added ++ y_ways y -> Forall (fun p => is_instructions p = false) added -> coders y' = coders y.
Proof. intros E F. unfold coders. rewrite E, flat_map_app. induction F as [|p added N F IH]; [reflexivity|]. cbn [flat_map]. rewrite N. exact (IH eq_refl) || (cbn [app]; clear IH E; induction F as [|q added M F IH]; [reflexivity|cbn [flat_map]; now rewrite M]). Qed.
Lemma moved_on y' added : y_base y' = y_base y -> y_room y' = y_room y -> y_wait y' = y_wait y -> y_in y' = y_in y -> y_ways y' = added ++ y_ways y -> Forall (fun p => fst p = id /\ is_instructions p = false) added ->
  match way_of (y_ways y') id with
  | Untyped b => heard es' id = b /\ (forall k r, ~ RefH3Door.typed b k r) /\ forall w, In (id,w) (y_ways y') -> exists b, w = Untyped b
  | Greeting b => RefH3Door.typed (heard es' id) Control b /\ forall b, ~ In (id,Instructions b) (y_ways y')
  | Instructions b => False
  | Feedback b => (exists rest, RefH3Door.typed (heard es' id) HFH3Control.Decoder rest) /\ forall b, ~ In (id,Instructions b) (y_ways y')
  | Straight => forall b, ~ In (id,Instructions b) (y_ways y') end -> heeds es' y'.
Proof.
  intros E1 E2 E3 E4 E5 F W. pose proof H as [A B C D E G].
  assert (Fq : Forall (fun p => is_instructions p = false) added) by (eapply Forall_impl; [|exact F]; intros p X; apply X).
  assert (Ni : nothing_yet y' = nothing_yet y) by (unfold nothing_yet; now rewrite E2, E3).
  assert (Old : forall j w, In (j,w) (y_ways y') -> In (j,w) (y_ways y) \/ (j = id /\ is_instructions (j,w) = false)).
  { intros j w I. rewrite E5 in I. apply in_app_or in I as [I|I]; [right|now left]. rewrite Forall_forall in F. exact (F _ I). }
  assert (Oi : forall j b, In (j,Instructions b) (y_ways y') <-> In (j,Instructions b) (y_ways y)).
  { intros j b. split; [intros I; destruct (Old _ _ I) as [X|[_ X]]; [exact X|discriminate]|]. intros I. rewrite E5. apply in_or_app. now right. }
  assert (Wo : forall j, j <> id -> way_of (y_ways y') j = way_of (y_ways y) j).
  { intros j N. rewrite E5. clear -F N. induction F as [|[i w] added [P _] F IH]; [reflexivity|]. cbn [app fst] in *. rewrite way_new, (proj2 (Nat.eqb_neq _ _)) by congruence. exact IH. }
  constructor; rewrite ?E1, ?E4, ?Ni.
  - rewrite (coders_quiet _ _ E5 Fq). exact A.
  - exact lanes_there.
  - intros j w I. destruct (Old _ _ I) as [X|[-> _]]; [exact (C _ _ X)|exact U].
  - intros i j b c I J. apply Oi in I, J. eauto.
  - intros j Uj. destruct (Nat.eq_dec j id) as [->|N]; [destruct (way_of (y_ways y') id); auto; contradiction|].
    rewrite heard_elsewhere, (Wo _ N) by congruence. specialize (E j Uj). destruct (way_of (y_ways y) j); auto.
    + destruct E as (X1 & X2 & X3). split; [exact X1|]. split; [exact X2|]. intros w I. destruct (Old _ _ I) as [X|[X _]]; [eauto|contradiction].
    + destruct E as (X1 & X2). split; [exact X1|]. intros c I. exact (X2 c (proj1 (Oi _ _) I)).
    + intros c I. exact (E c (proj1 (Oi _ _) I)).
    + destruct E as (X1 & X2). split; [exact X1|]. intros c I. exact (X2 c (proj1 (Oi _ _) I)).
  - intros N. apply G. intros j b I. exact (N j b (proj2 (Oi _ _) I)).
Qed.
(** The peer's encoder stream. *)
Lemma instructions_read b m z : (exists rest, RefH3Door.typed (heard es' id) HFH3Control.Encoder rest /\ drained (resident_table (nothing_yet y)) rest (resident_table (m_dec (y_in y))) b) ->
  (forall j c, In (j,Instructions c) (y_ways y) -> j = id) -> instruct (S (length b)) (y_in y) id b = inl (m,z) -> heeds es' (set_in (set_ways y ((id,Instructions z) :: y_ways y)) m).
Proof.
  intros (rest & Ty & Dr) On. pose proof H as [A B C D E G]. set (yn := fun r => set_ways y ((id,Instructions r) :: y_ways y)).
  assert (Inc : forall r, incl (coders y) (coders (yn r))) by (intros r q I; unfold coders in *; cbn [yn set_ways y_ways flat_map]; apply in_or_app; now right).
  assert (Ct : forall r, HFH3Audit.typed (me (y_base y)) (coders (yn r)) id HFH3Control.Encoder) by (intros r; split; [exact U|now left]).
  pose proof (instruct_right (me (y_base y)) (coders (yn [])) (nothing_yet y) id (Ct []) (S (length b)) (y_in y) b (minded_more _ _ _ _ _ (Inc []) A)) as X.
  intros In_. rewrite In_ in X. destruct X as (X1 & X2 & _ & X4 & _). clear In_. change (heeds es' (set_in (yn z) m)). constructor; cbn [set_in yn set_ways y_in y_ways y_base].
    - exact X1.
    - rewrite X2. exact lanes_there.
    - intros j w [[= <- _]|I]; [exact U|exact (C _ _ I)].
    - intros i j b1 b2 [[= <- _]|I] [[= <- _]|J]; [reflexivity|symmetry; exact (On _ _ J)|exact (On _ _ I)|exact (D _ _ _ _ I J)].
    - intros j Uj. rewrite way_new. change (nothing_yet (set_in (yn z) m)) with (nothing_yet y). destruct (Nat.eqb_spec id j) as [<-|N].
      + exists rest. split; [exact Ty|]. exact (drained_trans _ _ _ _ _ _ Dr X4).
      + rewrite heard_elsewhere by exact N. specialize (E j Uj).
        assert (Q : forall c, In (j,Instructions c) ((id,Instructions z) :: y_ways y) -> False) by (intros c [[= I _]|I]; [exact (N I)|apply N; symmetry; exact (On _ _ I)]).
        destruct (way_of (y_ways y) j) as [| | |c|] eqn:W; auto.
        * destruct E as (Y1 & Y2 & Y3). split; [exact Y1|]. split; [exact Y2|]. intros w [[= I _]|I]; [contradiction|eauto].
        * destruct E as (Y1 & _). auto.
        * exfalso. apply (Q c). right. unfold way_of in W. destruct (find _ _) as [[i v]|] eqn:Fd; [|discriminate]. apply find_some in Fd as [Fd Fe]. apply Nat.eqb_eq in Fe. cbn in Fe, W. subst. exact Fd.
        * destruct E as (Y1 & _). auto.
    - intros N. destruct (N id z). now left.
Qed.
Lemma instructions_heeds b y1 pre inn : (exists rest, RefH3Door.typed (heard es' id) HFH3Control.Encoder rest /\ drained (resident_table (nothing_yet y)) rest (resident_table (m_dec (y_in y))) b) ->
  (forall j c, In (j,Instructions c) (y_ways y) -> j = id) -> instructions_came y id b = Brings y1 pre inn -> pre = [] /\ heeds es' y1.
Proof.
  intros A On. unfold instructions_came. destruct (instruct _ _ _ _) as [[m z]|w] eqn:I; [|discriminate]. pose proof (instructions_read _ _ _ A On I) as Hm. intros R.
  set (yn := set_ways y ((id,Instructions z) :: y_ways y)) in *. destruct (refresh_heeds es' yn yn m y1 pre inn) as (P & Q & _); auto; tauto.
Qed.
Theorem uni_heeds y1 pre inn : came_uni y d = Brings y1 pre inn -> heeds es' y1.
Proof.
  pose proof (hd_wire _ _ H id U) as W. unfold came_uni. cbv zeta.
  assert (Keep : (match way_of (y_ways y) id with Straight => True | _ => False end) -> heeds es' y).
  { intros K. apply moved_on with (added := []); auto. destruct (way_of (y_ways y) id); try contradiction. exact W. }
  assert (St : forall b fin, (forall c, ~ In (id,Instructions c) (y_ways y)) -> straight y id b fin = Brings y1 pre inn -> heeds es' y1).
  { intros b fin N. unfold straight. intros [= <- _ _]. apply moved_on with (added := [(id,Straight)]); auto; cbn [set_ways y_ways]. rewrite way_new, Nat.eqb_refl. intros c [I|I]; [discriminate|exact (N c I)]. }
  assert (Gr : forall b fin, RefH3Door.typed (heard es' id) Control b -> (forall c, ~ In (id,Instructions c) (y_ways y)) -> greeting_came y id b fin = Brings y1 pre inn -> heeds es' y1).
  { intros b fin Ty N. unfold greeting_came.
    assert (Wt : (if fin then straight y id (vint 0 ++ b) fin else Brings (set_ways y ((id,Greeting b) :: y_ways y)) [] []) = Brings y1 pre inn -> heeds es' y1).
    { destruct fin; [now apply St|]. intros [= <- _ _]. apply moved_on with (added := [(id,Greeting b)]); auto; cbn [set_ways y_ways]. rewrite way_new, Nat.eqb_refl. split; [exact Ty|]. intros c [I|I]; [discriminate|exact (N c I)]. }
    destruct (read_one Open b) as [| | | |f z]; auto; [now apply St|]. destruct f; try (now apply St). destruct (enter _ _ _); [|now apply St].
    destruct (adopt _ _) as [e x]. intros [= <- _ _]. apply moved_on with (added := [(id,Straight);(id,Greeting [])]); auto; cbn [set_enc set_ways y_ways]. rewrite way_new, Nat.eqb_refl. intros c [I|[I|I]]; [discriminate|discriminate|exact (N c I)]. }
  assert (Fb : forall b, (exists rest, RefH3Door.typed (heard es' id) HFH3Control.Decoder rest) -> (forall c, ~ In (id,Instructions c) (y_ways y)) -> feedback_came y id b = Brings y1 pre inn -> heeds es' y1).
  { intros b Ty N. unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] z]|]; [|discriminate]. intros [= <- _ _]. apply moved_on with (added := [(id,Feedback z)]); auto; cbn [set_ways set_deaf set_enc y_ways]. rewrite way_new, Nat.eqb_refl.
    split; [exact Ty|]. intros c [I|I]; [discriminate|exact (N c I)]. }
  destruct (way_of (y_ways y) id) as [b|b| |b|b] eqn:Wy.
  - destruct W as (W1 & W2 & W3). assert (N : forall c, ~ In (id,Instructions c) (y_ways y)) by (intros c I; destruct (W3 _ I); discriminate).
    assert (He : heard es' id = b ++ r3_data d) by (rewrite heard_here, W1; reflexivity).
    destruct (read_type _ _ _) as [q| |k rest] eqn:R; [|exfalso; unfold read_type in R; destruct (take_integer _) as [[? ?]|]; discriminate|].
    + destruct (r3_fin d) eqn:Fi; [now apply St|]. intros [= <- _ _]. apply moved_on with (added := [(id,Untyped (b ++ r3_data d))]); auto; cbn [set_ways y_ways]. rewrite way_new, Nat.eqb_refl. split; [exact He|]. split.
      * intros k r T. unfold RefH3Door.typed in T. congruence.
      * intros w [[= <-]|I]; eauto.
    + assert (Ty : RefH3Door.typed (heard es' id) k rest) by (rewrite He; exact R). destruct k; try (now apply St).
      * destruct (existsb is_control _); [discriminate|]. cbn [came_typed]. now apply Gr.
      * destruct (existsb is_instructions (y_ways y)) eqn:Ei; [discriminate|]. cbn [came_typed]. destruct (r3_fin d); [discriminate|].
        assert (No : forall j c, ~ In (j,Instructions c) (y_ways y)) by (intros j c I; assert (X : existsb is_instructions (y_ways y) = true) by (apply existsb_exists; eexists; split; [exact I|reflexivity]); congruence).
        intros Q. apply (instructions_heeds rest y1 pre inn); auto; [|intros j c I; destruct (No _ _ I)]. exists rest. split; [exact Ty|]. rewrite (hd_table _ _ H No). constructor.
      * destruct (existsb is_feedback _); [discriminate|]. cbn [came_typed]. destruct (r3_fin d); [discriminate|]. apply Fb; eauto.
  - destruct W as (W1 & W2). cbn [came_typed]. apply Gr; [rewrite heard_here; now apply typed_more|exact W2].
  - intros [= <- _ _]. now apply Keep.
  - destruct W as (rest & W1 & W2). cbn [came_typed]. destruct (r3_fin d); [discriminate|].
    assert (I : In (id,Instructions b) (y_ways y)). { unfold way_of in Wy. destruct (find _ _) as [[i v]|] eqn:Fd; [|discriminate]. apply find_some in Fd as [Fd Fe]. apply Nat.eqb_eq in Fe. cbn in Fe, Wy. subst. exact Fd. }
    intros Q. apply (instructions_heeds (b ++ r3_data d) y1 pre inn); auto.
    + exists (rest ++ r3_data d). split; [rewrite heard_here; now apply typed_more|now apply drained_more].
    + intros j c J. exact (hd_one _ _ H _ _ _ _ J I).
  - destruct W as ((rest & W1) & W2). cbn [came_typed]. destruct (r3_fin d); [discriminate|]. apply Fb; [|exact W2]. exists (rest ++ r3_data d). rewrite heard_here. now apply typed_more.
Qed.
End Uni.
