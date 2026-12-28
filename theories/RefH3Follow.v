(** Reading sections that refer to the dynamic table, in whatever order the
    streams and the instructions come.

    [goes] ties the lanes of [RefH3Mind] to the messages that the peer has
    written and to [RefH3Joint.joined]: what a lane has read is the start of
    what was written on its stream; the rest is still to come, or waits for
    insertions.  [sweep_goes]: the lanes go on without an error, whatever
    has come.  [still_through]: once nothing is under way, none waits. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Frames HFH3Transport HFH3Audit RefH3Message
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Press RefH3Joint RefH3Support RefH3Talk RefH3Dynamic.
From FvHttp Require HFInterimSeries.
Import ListNotations.

(** ** What is written on a request stream *)
Inductive cell := Fields (s : section) (fs : list field) | Bulk (b : bytes).
Definition said c := match c with Fields _ fs => Headers fs | Bulk b => Data b end.
Definition raw max c := match c with Fields s _ => put_frame 1 (block_in max s) | Bulk b => put_frame 0 b end.
Definition raw_frame max c := match c with Fields s _ => FHeaders (block_in max s) | Bulk b => FData b end.
Definition secs (cs : list cell) := flat_map (fun c => match c with Fields s fs => [(s,fs)] | Bulk _ => [] end) cs.
Definition cell_ok max c := match c with Fields s _ => length (block_in max s) < vlimit | Bulk b => length b < vlimit end.
Lemma raw_back max c r : cell_ok max c -> read_one Open (raw max c ++ r) = Next (raw_frame max c) r.
Proof. destruct c; intros L; [exact (headers_back Open _ r L)|exact (data_back Open _ r L)]. Qed.
Lemma read_part (fin : bool) x z f r : read_one Open (x ++ z) = Next f r -> (fin = true -> z = []) ->
  match read_one (if fin then Fin else Open) x with Next g y => g = f /\ y ++ z = r | FrameError => False | _ => z <> [] end.
Proof.
  intros R F. unfold read_one in *. destruct (envelope x) as [[q y]|] eqn:E.
  - rewrite (HFInterimSeries.suffix3 _ _ _ z E) in R. destruct (decode q); [|discriminate]. injection R as -> ->. auto.
  - assert (Z : z <> []) by (intros ->; rewrite app_nil_r, E in R; discriminate). destruct fin; [destruct (Z (F eq_refl))|exact Z].
Qed.

(** ** One lane *)
(** [z] is on its way; the cells [told] have been told, [todo] have not. *)
Definition follows max z l (told todo : list cell) :=
  l_events l = map said told /\ match l_halt l with None => l_rest l ++ z = flat_map (raw max) todo | Some s => exists fs t, todo = Fields s fs :: t /\ l_rest l ++ z = flat_map (raw max) t end.
Definition grown l l' := same_stream l l' /\ (exists more, l_events l' = l_events l ++ more) /\ (read_out l = true \/ l_quit l = true -> l' = l).
Lemma grown_refl l : grown l l.
Proof. split; [repeat split|]. split; [exists []; now rewrite app_nil_r|auto]. Qed.
Lemma grown_trans a b c : grown a b -> grown b c -> grown a c.
Proof.
  intros ((A1 & A2 & A3 & A4 & A5) & (m & A6) & A7) ((B1 & B2 & B3 & B4 & B5) & (n & B6) & B7). split; [repeat split; congruence|]. split; [exists (m ++ n); now rewrite B6, A6, app_assoc|]. intros R. pose proof (A7 R) as X. subst b. auto.
Qed.
Lemma ate_grown who d l d' ys l' : chew1 who d l = Ate d' ys l' -> grown l l'.
Proof.
  unfold chew1. destruct (l_quit l) eqn:Q; [discriminate|]. destruct (l_halt l) as [s|] eqn:H.
  - destruct (decode_section _ _ _); try discriminate. destruct (step _ _ _); [|discriminate]. intros [= _ _ <-]. split; [repeat split|]. split; [eexists; reflexivity|]. unfold read_out. rewrite H, andb_false_r, Q. intros [X|X]; discriminate.
  - assert (Ro : read_out l = true -> l_fin l = true /\ l_rest l = []).
    { unfold read_out. rewrite H. intros X. apply andb_true_iff in X as [X Y]. now destruct (l_rest l). }
    destruct (read_one _ _) as [| | | |f rest] eqn:R; try discriminate.
    assert (N : read_out l = true -> False) by (intros X; destruct (Ro X) as [A B]; rewrite A, B in R; discriminate). destruct (placement _ _ _); [|discriminate].
    assert (K : forall e, tell d l e rest f = Ate d' ys l' -> grown l l').
    { intros e. unfold tell. destruct (step _ _ _); [|discriminate]. intros [= _ _ <-]. split; [repeat split|]. split; [eexists; reflexivity|]. intros [X|X]; [destruct (N X)|congruence]. }
    destruct f; try discriminate; try exact (K _). destruct (parse_section _ _ _ _); [|discriminate]. destruct (enqueue _ _); [|discriminate]. intros [= _ _ <-].
    split; [repeat split|]. split; [exists []; now rewrite app_nil_r|]. intros [X|X]; [destruct (N X)|congruence].
Qed.

Section Goes.
Variables (who : HFH3Control.side) (seen : registry) (d0 : decoder) (max bound : nat) (e : encoder) (x : bytes) (W : nat -> list cell) (z : nat -> bytes) (past : list feedback).
Record lane_goes due l : Prop := {
  lg_ways : exists told todo, W (l_id l) = told ++ todo /\ l_events l = map said told /\
    if l_quit l then due (l_id l) = [] else due (l_id l) = secs todo /\ follows max (z (l_id l)) l told todo /\ (l_fin l = true -> z (l_id l) = []);
  lg_scan : exists s, scan (l_dir l) (map said (W (l_id l))) = Some s }.
Record goes d xs ls fb due : Prop := {
  go_held : held who seen d0 d xs ls;
  go_joined : joined max bound e x fb d due;
  go_told : reports xs = past ++ fb;
  go_cells : forall id, Forall (cell_ok max) (W id);
  go_lanes : Forall (lane_goes due) ls;
  go_new : forall id, ~ In id (map l_id ls) -> due id = secs (W id);
  go_quit : forall l, In l ls -> l_quit l = true -> In (Cancel (l_id l)) (reports xs) }.
Lemma lane_goes_ext due due' l : due' (l_id l) = due (l_id l) -> lane_goes due l -> lane_goes due' l.
Proof. intros E [(a & b & A & B & C) S]. constructor; [|exact S]. exists a,b. rewrite E. auto. Qed.
Lemma scan_next dir told c t s : scan dir (map said (told ++ c :: t)) = Some s -> forall p, scan dir (map said told) = Some p -> exists q, step dir p (said c) = Some q.
Proof.
  unfold scan. rewrite map_app, resume. intros S p P. rewrite P in S. cbn [map consume] in S. destruct (step dir p (said c)) as [q|]; [eauto|discriminate].
Qed.
Lemma reports_app a b : reports (a ++ b) = reports a ++ reports b. Proof. apply flat_map_app. Qed.
Lemma requested f : match f with FHeaders _ | FData _ => True | _ => False end -> placement who Requested f = true.
Proof. destruct f; try contradiction; now destruct who. Qed.
Theorem chew1_goes d xs a l b fb due : goes d xs (a ++ l :: b) fb due ->
  match chew1 who d l with
  | Foul _ => False
  | Still => True
  | Ate d' ys l' => exists fb' due', goes d' (xs ++ ys) (a ++ l' :: b) fb' due' end.
Proof.
  intros G. pose proof G as [H J T C Ls Nw Qt]. pose proof (he_lanes _ _ _ _ _ _ H) as Lo. apply Forall_app in Lo as [_ Lo]. apply Forall_inv in Lo. pose proof Ls as Ls'. apply Forall_app in Ls' as [La Lb]. pose proof (Forall_inv Lb) as [(told & todo & Ew & Ev & Rel) (s0 & Sc)]. apply Forall_inv_tail in Lb.
  destruct (chew1 who d l) as [|f|d' ys l'] eqn:Ch; [exact I| |].
  - unfold chew1 in Ch. destruct (l_quit l) eqn:Q; [discriminate|]. destruct Rel as (Du & (_ & Fo) & Fz). pose proof (lo_scan _ _ _ Lo) as Ph. rewrite Ev in Ph. rewrite Ew in Sc.
    destruct (l_halt l) as [s|] eqn:Hl.
    + destruct Fo as (fs & t & -> & Re). assert (I : In (s,fs) (due (l_id l))) by (rewrite Du; now left). rewrite (joined_says _ _ _ _ _ _ _ J _ _ _ I) in Ch. destruct (_ <? _); [discriminate|].
      destruct (scan_next _ _ _ _ _ Sc _ Ph) as (q & Sq). cbn [said] in Sq. rewrite Sq in Ch. discriminate.
    + destruct todo as [|c t].
      { cbn in Fo. apply app_eq_nil in Fo as [Fo _]. rewrite Fo in Ch. destruct (l_fin l); discriminate. }
      assert (Oc : cell_ok max c) by (pose proof (C (l_id l)) as X; rewrite Ew in X; apply Forall_app in X as [_ X]; exact (Forall_inv X)). cbn [flat_map] in Fo.
      pose proof (raw_back _ _ (flat_map (raw max) t) Oc) as R. rewrite <- Fo in R. pose proof (read_part _ _ _ _ _ R Fz) as P. destruct (scan_next _ _ _ _ _ Sc _ Ph) as (q & Sq).
      destruct (read_one _ _) as [| | | |g y]; try discriminate; [destruct P|]. destruct P as [-> Y]. rewrite requested in Ch by (now destruct c).
      destruct c as [s fs|bs]; cbn [raw_frame said] in *; [|unfold tell in Ch; rewrite Sq in Ch; discriminate].
      assert (I : In (s,fs) (due (l_id l))) by (rewrite Du; now left). rewrite (joined_parses _ _ _ _ _ _ _ J _ _ _ I), (joined_begins _ _ _ _ _ _ _ J _ _ _ I) in Ch. discriminate.
  - destruct (chew1_held _ _ _ _ _ _ _ _ _ _ _ H Ch) as (H' & Id & Di & Fi & Qu & Se & _). pose proof (lo_pending _ _ _ Lo) as Pe.
    assert (Rest : forall fb' due' told' todo', joined max bound e x fb' d' due' -> reports (xs ++ ys) = past ++ fb' -> (forall j, j <> l_id l -> due' j = due j) -> W (l_id l) = told' ++ todo' -> l_events l' = map said told' ->
      due' (l_id l) = secs todo' -> follows max (z (l_id l)) l' told' todo' -> l_quit l = false -> (l_fin l = true -> z (l_id l) = []) -> exists fb1 due1, goes d' (xs ++ ys) (a ++ l' :: b) fb1 due1).
    { intros fb' due' told' todo' J' T' O' Ew' Ev' Du' Fo' Q' Fz'. exists fb',due'. pose proof (he_apart _ _ _ _ _ _ H) as Nd. rewrite map_app in Nd. cbn [map] in Nd. apply NoDup_remove_2 in Nd. rewrite <- map_app in Nd.
      assert (Ex : forall l0, In l0 (a ++ b) -> lane_goes due l0 -> lane_goes due' l0) by (intros l0 I0; apply lane_goes_ext, O'; intros E; apply Nd; rewrite <- E; now apply in_map).
      constructor; auto.
      - rewrite Forall_forall in La, Lb. apply Forall_app. split; [|constructor]; [apply Forall_forall; intros l0 I0; apply Ex; [apply in_or_app; now left|auto]| |apply Forall_forall; intros l0 I0; apply Ex; [apply in_or_app; now right|auto]].
        constructor; [|exists s0; now rewrite Di, Id]. exists told',todo'. rewrite Id, Qu, Q', Fi. auto.
      - intros id N. rewrite O'; [apply Nw|]; intros E; apply N; rewrite map_app in *; cbn [map] in *; rewrite Id; [exact E|subst id; apply in_or_app; right; now left].
      - intros l0 I0 Q0. rewrite reports_app. apply in_or_app. left. apply in_app_or in I0 as [I0|[<-|I0]]; [apply Qt; [apply in_or_app; now left|exact Q0]|congruence|apply Qt; [apply in_or_app; right; now right|exact Q0]]. }
    unfold chew1 in Ch. destruct (l_quit l) eqn:Q; [discriminate|]. destruct Rel as (Du & (_ & Fo) & Fz).
    destruct (l_halt l) as [s|] eqn:Hl.
    + destruct Fo as (fs & t & -> & Re). assert (I : In (s,fs) (due (l_id l))) by (rewrite Du; now left). rewrite (joined_says _ _ _ _ _ _ _ J _ _ _ I) in Ch. destruct (_ <? _) eqn:Lt; [discriminate|].
      destruct (step _ _ _) as [q|]; [|discriminate]. injection Ch as <- <- <-. unfold waits in Pe. rewrite Hl in Pe. cbn [secs flat_map app] in Du.
      apply Rest with (fb' := fb ++ match acknowledge s with Some f => [f] | None => [] end) (due' := put_at due (l_id l) (secs t)) (told' := told ++ [Fields s fs]) (todo' := t); auto.
      * apply (joined_delivers _ _ _ _ _ _ _ J _ _ fs _ Du Pe). now rewrite (joined_says _ _ _ _ _ _ _ J _ _ _ I), Lt.
      * rewrite reports_app, T, <- app_assoc. f_equal. f_equal. unfold reports. cbn [flat_map report1 snd]. rewrite app_nil_r. now destruct (acknowledge s).
      * intros j Nj. unfold put_at. now rewrite (proj2 (Nat.eqb_neq _ _) Nj).
      * now rewrite Ew, <- app_assoc.
      * cbn [resumed l_events]. rewrite Ev, map_app. reflexivity.
      * unfold put_at. now rewrite Nat.eqb_refl.
      * split; [cbn [resumed l_events]; rewrite Ev, map_app; reflexivity|exact Re].
    + destruct todo as [|c t].
      { cbn in Fo. apply app_eq_nil in Fo as [Fo _]. rewrite Fo in Ch. destruct (l_fin l); discriminate. }
      assert (Oc : cell_ok max c) by (pose proof (C (l_id l)) as X; rewrite Ew in X; apply Forall_app in X as [_ X]; exact (Forall_inv X)). cbn [flat_map] in Fo.
      pose proof (raw_back _ _ (flat_map (raw max) t) Oc) as R. rewrite <- Fo in R. pose proof (read_part _ _ _ _ _ R Fz) as P.
      destruct (read_one _ _) as [| | | |g y]; try discriminate. destruct P as [-> Y]. rewrite requested in Ch by (now destruct c).
      destruct c as [s fs|bs]; cbn [raw_frame] in *.
      * assert (I : In (s,fs) (due (l_id l))) by (rewrite Du; now left). rewrite (joined_parses _ _ _ _ _ _ _ J _ _ _ I), (joined_begins _ _ _ _ _ _ _ J _ _ _ I) in Ch. injection Ch as <- <- <-.
        apply Rest with (fb' := fb) (due' := due) (told' := told) (todo' := Fields s fs :: t); auto; [exact (joined_begun _ _ _ _ _ _ _ J _ _ _ I)|rewrite reports_app, T; now rewrite app_nil_r|]. split; [exact Ev|]. cbn [halted l_halt l_rest]. eauto.
      * unfold tell in Ch. destruct (step _ _ _) as [q|]; [|discriminate]. injection Ch as <- <- <-.
        apply Rest with (fb' := fb) (due' := due) (told' := told ++ [Bulk bs]) (todo' := t); auto; [now rewrite app_nil_r, T|now rewrite Ew, <- app_assoc|cbn [told_event l_events]; rewrite Ev, map_app; reflexivity|].
        split; [cbn [told_event l_events]; rewrite Ev, map_app; reflexivity|]. cbn [told_event l_halt l_rest]. now rewrite Hl.
Qed.
Lemma chew_goes a b : forall fuel d xs l fb due, goes d xs (a ++ l :: b) fb due ->
  exists d' xs' l' fb' due', chew fuel who d xs l = inl (d',xs',l') /\ goes d' xs' (a ++ l' :: b) fb' due' /\ grown l l' /\ (weight l < fuel -> chew1 who d' l' = Still) /\ resident_table d' = resident_table d /\ exists ys, xs' = xs ++ ys.
Proof.
  induction fuel as [|n IH]; intros d xs l fb due G; cbn [chew].
  - exists d,xs,l,fb,due. split; [reflexivity|]. split; [exact G|]. split; [apply grown_refl|]. split; [lia|]. split; [reflexivity|]. exists []. now rewrite app_nil_r.
  - pose proof (chew1_goes _ _ _ _ _ _ _ G) as C. destruct (chew1 who d l) as [|f|d1 ys l1] eqn:Ch; [|destruct C|].
    + exists d,xs,l,fb,due. split; [reflexivity|]. split; [exact G|]. split; [apply grown_refl|]. split; [auto|]. split; [reflexivity|]. exists []. now rewrite app_nil_r.
    + destruct C as (fb1 & due1 & G1). destruct (IH _ _ _ _ _ G1) as (d' & xs' & l' & fb' & due' & E & G' & Gr & St & Tb & zs & Ez). pose proof (ate_lighter _ _ _ _ _ _ Ch).
      destruct (chew1_held _ _ _ _ _ _ _ _ _ _ _ (go_held _ _ _ _ _ G) Ch) as (_ & _ & _ & _ & _ & _ & _ & Tb1).
      exists d',xs',l',fb',due'. split; [exact E|]. split; [exact G'|]. split; [exact (grown_trans _ _ _ (ate_grown _ _ _ _ _ _ Ch) Gr)|]. split; [intros L; apply St; lia|]. split; [congruence|]. exists (ys ++ zs). now rewrite Ez, app_assoc.
Qed.
Theorem sweep_goes : forall todo d xs before fb due, goes d xs (before ++ todo) fb due ->
  exists d' xs' ls fb' due', sweep who d xs before todo = inl (d',xs',ls) /\ goes d' xs' ls fb' due' /\ resident_table d' = resident_table d /\ (exists ys, xs' = xs ++ ys) /\
    exists new, ls = before ++ new /\ Forall2 grown todo new /\ Forall (fun l => chew1 who d' l = Still) new.
Proof.
  induction todo as [|l todo IH]; intros d xs before fb due G; cbn [sweep].
  - rewrite app_nil_r in G. exists d,xs,before,fb,due. split; [reflexivity|]. split; [exact G|]. split; [reflexivity|]. split; [exists []; now rewrite app_nil_r|]. exists []. rewrite app_nil_r. auto.
  - destruct (chew_goes _ _ (S (weight l)) _ _ _ _ _ G) as (d1 & xs1 & l1 & fb1 & due1 & E & G1 & Gr & St & Tb & ys & Ey). rewrite E. change (l1 :: todo) with ([l1] ++ todo) in G1. rewrite app_assoc in G1.
    destruct (IH _ _ _ _ _ G1) as (d' & xs' & ls & fb' & due' & E' & G' & Tb' & (zs & Ez) & new & En & Fn & Sn). exists d',xs',ls,fb',due'. split; [exact E'|]. split; [exact G'|]. split; [congruence|]. split; [exists (ys ++ zs); now rewrite Ez, Ey, app_assoc|].
    exists (l1 :: new). split; [now rewrite En, <- app_assoc|]. split; [now constructor|]. constructor; [|exact Sn]. apply still_table with d1; [exact Tb'|apply St; lia].
Qed.
(** A lane that cannot go on has got everything, or lacks octets of its
    own stream or of the encoder stream. *)
Theorem still_through d xs ls fb due l : goes d xs ls fb due -> In l ls -> l_quit l = false -> chew1 who d l = Still -> x = [] -> z (l_id l) = [] ->
  l_halt l = None /\ l_rest l = [] /\ l_events l = map said (W (l_id l)).
Proof.
  intros G I Q Ch Ex Ez. pose proof (go_joined _ _ _ _ _ G) as J. pose proof (go_lanes _ _ _ _ _ G) as F. rewrite Forall_forall in F. destruct (F _ I) as [(told & todo & Ew & Ev & Rel) (s0 & Sc)]. rewrite Q in Rel. destruct Rel as (Du & (_ & Fo) & Fz).
  unfold chew1 in Ch. rewrite Q in Ch. destruct (l_halt l) as [s|] eqn:Hl.
  - exfalso. destruct Fo as (fs & t & -> & Re). assert (Is : In (s,fs) (due (l_id l))) by (rewrite Du; now left). rewrite (joined_says _ _ _ _ _ _ _ J _ _ _ Is), (joined_ready _ _ _ _ _ _ _ J _ _ _ Ex Is) in Ch. destruct (step _ _ _); discriminate.
  - split; [reflexivity|]. rewrite Ez, app_nil_r in Fo. destruct todo as [|c t]; [split; [exact Fo|]; now rewrite Ew, app_nil_r|]. exfalso.
    assert (Oc : cell_ok max c) by (pose proof (go_cells _ _ _ _ _ G (l_id l)) as X; rewrite Ew in X; apply Forall_app in X as [_ X]; exact (Forall_inv X)). cbn [flat_map] in Fo.
    pose proof (raw_back _ _ (flat_map (raw max) t) Oc) as R. rewrite <- Fo, <- (app_nil_r (l_rest l)) in R. pose proof (read_part (l_fin l) _ _ _ _ R (fun _ => eq_refl)) as P.
    destruct (read_one _ _) as [| | | |g y]; try (now apply P). destruct P as [-> _]. rewrite requested in Ch by (now destruct c).
    destruct c as [s fs|bs]; cbn [raw_frame] in Ch; [|unfold tell in Ch; destruct (step _ _ _); discriminate].
    destruct (parse_section _ _ _ _); [|discriminate]. destruct (enqueue _ _); discriminate.
Qed.
End Goes.

(** ** What either end does besides *)
Definition put_z (z : nat -> bytes) id v := fun j => if j =? id then v else z j.
Definition put_w (W : nat -> list cell) id v := fun j => if j =? id then v else W j.
Lemma change_app ls id g l0 : map l_id (change ls id g) = map l_id ls -> In l0 (change ls id g) -> exists l, In l ls /\ l0 = if l_id l =? id then g l else l.
Proof. intros _ I. apply in_map_iff in I as (l & <- & I). eauto. Qed.
Section Doings.
Variables (who : HFH3Control.side) (seen : registry) (d0 : decoder) (max bound : nat).
Local Abbreviation goes_ := (goes who seen d0 max bound).

Theorem pour_goes e x W z past m fb due id data z1 fin : goes_ e x W z past (m_dec m) (m_log m) (m_lanes m) fb due -> z id = data ++ z1 -> (fin = true -> z1 = []) ->
  goes_ e x W (put_z z id z1) past (m_dec (pour m id data fin)) (m_log (pour m id data fin)) (m_lanes (pour m id data fin)) fb due.
Proof.
  intros [H J T C Ls Nw Qt] Z F. assert (M : map l_id (change (m_lanes m) id (poured data fin)) = map l_id (m_lanes m)) by (apply change_ids; intros l; unfold poured; now destruct (_ || _)).
  constructor; auto.
  - exact (pour_held _ _ _ _ id data fin H).
  - cbn [pour m_lanes]. unfold change. apply Forall_map. eapply Forall_impl; [|exact Ls]. intros l [(told & todo & Ew & Ev & Rel) Sc]. destruct (Nat.eqb_spec (l_id l) id) as [E|N].
    + unfold poured. destruct (l_fin l) eqn:Fi; cbn [orb].
      { constructor; [|exact Sc]. exists told,todo. split; [exact Ew|]. split; [exact Ev|]. destruct (l_quit l); [exact Rel|]. destruct Rel as (Du & Fo & Fz). specialize (Fz ltac:(first [exact Fi|reflexivity])). unfold put_z. rewrite E, Nat.eqb_refl. rewrite E in Fz, Fo, Du. rewrite Fz in Z. symmetry in Z. apply app_eq_nil in Z as [-> ->]. rewrite Fz in Fo. auto. }
      destruct (l_quit l) eqn:Q; [constructor; [|exact Sc]; exists told,todo; now rewrite Q|]. constructor; [|exact Sc]. exists told,todo. cbn [l_id l_events l_quit l_fin l_halt l_rest]. split; [exact Ew|]. split; [exact Ev|]. destruct Rel as (Du & (_ & Fo) & Fz).
      split; [exact Du|]. unfold put_z. rewrite E, Nat.eqb_refl. split; [|exact F]. split; [exact Ev|]. cbn [l_halt l_rest]. rewrite E, Z in Fo. destruct (l_halt l); rewrite <- app_assoc; exact Fo.
    + constructor; [|exact Sc]. exists told,todo. unfold put_z. rewrite (proj2 (Nat.eqb_neq _ _) N). auto.
  - intros j Nj. cbn [pour m_lanes] in Nj. rewrite M in Nj. auto.
  - intros l0 I Q. cbn [pour m_lanes m_log] in *. unfold change in I. apply in_map_iff in I as (l & <- & I). revert Q. unfold poured. destruct (_ =? _); [destruct (_ || _) eqn:O|]; intros Q; [now apply Qt| |now apply Qt]. cbn [l_quit l_id] in *. now apply Qt.
Qed.
Theorem enroll_goes e x W z past m fb due id dir : goes_ e x W z past (m_dec m) (m_log m) (m_lanes m) fb due -> identifiers AtClient Bidi id -> ~ In id (map l_id (m_lanes m)) ->
  z id = flat_map (raw max) (W id) -> (exists s, scan dir (map said (W id)) = Some s) -> goes_ e x W z past (m_dec (enroll m id dir)) (m_log (enroll m id dir)) (m_lanes (enroll m id dir)) fb due.
Proof.
  intros [H J T C Ls Nw Qt] Nu N Z Sc. constructor; auto; cbn [enroll m_lanes m_log].
  - exact (enroll_held _ _ _ _ id dir H Nu N).
  - apply Forall_app. split; [exact Ls|]. constructor; [|constructor]. constructor; [|exact Sc]. exists [],(W id). cbn [l_id new_lane l_events l_quit l_fin]. split; [reflexivity|]. split; [reflexivity|]. split; [now apply Nw|]. split; [|discriminate]. split; [reflexivity|exact Z].
  - intros j Nj. apply Nw. intros I. apply Nj. rewrite map_app. apply in_or_app. now left.
  - intros l I Q. apply in_app_or in I as [I|[<-|[]]]; [now apply Qt|discriminate].
Qed.
Theorem cease_goes e x W z past m fb due id l : goes_ e x W z past (m_dec m) (m_log m) (m_lanes m) fb due -> lane_of (m_lanes m) id = Some l -> l_quit l = false -> identifiers AtClient Bidi id ->
  goes_ e x W z past (m_dec (cease m id)) (m_log (cease m id)) (m_lanes (cease m id)) (fb ++ [Cancel id]) (put_at due id []).
Proof.
  intros [H J T C Ls Nw Qt] L Q Nu. assert (M : map l_id (change (m_lanes m) id RefH3Mind.left) = map l_id (m_lanes m)) by now apply change_ids. unfold lane_of in L. apply find_some in L as [I E]. apply Nat.eqb_eq in E.
  assert (R : reports (m_log m ++ [(Local,Abandon id (Some (Cancel id)))]) = reports (m_log m) ++ [Cancel id]) by (rewrite reports_app; reflexivity).
  constructor; auto; cbn [cease m_lanes m_log m_dec].
  - apply cease_held; auto; [rewrite <- E; now apply in_map|]. intros l1 I1 E1. enough (l1 = l) by congruence. pose proof (he_apart _ _ _ _ _ _ H) as Nd. revert I I1 Nd. rewrite <- E1 in E. clear - E. induction (m_lanes m) as [|a ls IH]; [intros []|]. cbn [map]. intros [->|I] [->|I1] Nd; auto; inversion Nd as [|? ? N1 N2]; subst.
    + destruct N1. rewrite E. now apply in_map.
    + destruct N1. rewrite <- E. now apply in_map.
    + auto.
  - exact (joined_ceases _ _ _ _ _ _ _ J id).
  - rewrite R, T, app_assoc. reflexivity.
  - unfold change. apply Forall_map. eapply Forall_impl; [|exact Ls]. intros a [(told & todo & Ew & Ev & Rel) Sc]. destruct (Nat.eqb_spec (l_id a) id) as [Ea|Na].
    + constructor; [|exact Sc]. exists told,todo. cbn [RefH3Mind.left l_id l_events l_quit]. unfold put_at. rewrite Ea, Nat.eqb_refl. rewrite Ea in Ew. auto.
    + constructor; [|exact Sc]. exists told,todo. unfold put_at. rewrite (proj2 (Nat.eqb_neq _ _) Na). auto.
  - intros j Nj. rewrite M in Nj. unfold put_at. destruct (Nat.eqb_spec j id) as [->|_]; [|now apply Nw]. destruct Nj. rewrite <- E. now apply in_map.
  - intros a Ia Qa. rewrite R. apply in_or_app. unfold change in Ia. apply in_map_iff in Ia as (b & <- & Ib). destruct (Nat.eqb_spec (l_id b) id) as [Eb|Nb]; [right; left; cbn [RefH3Mind.left l_id]; now rewrite Eb|left; now apply Qt].
Qed.
Theorem counted_goes e x W z past m fb due : goes_ e x W z past (m_dec m) (m_log m) (m_lanes m) fb due -> exists fb', goes_ e x W z past (m_dec (counted m)) (m_log (counted m)) (m_lanes (counted m)) fb' due.
Proof.
  intros [H J T C Ls Nw Qt]. pose proof (counted_held _ _ _ _ H) as H'. unfold counted in *. destruct (owes_count (m_dec m)) eqn:O; [|exists fb; now constructor]. exists (fb ++ [Increment (catch_up (m_dec m))]).
  assert (R : reports (m_log m ++ [(Local,Notify (catch_up (m_dec m)))]) = reports (m_log m) ++ [Increment (catch_up (m_dec m))]) by (rewrite reports_app; reflexivity).
  constructor; auto; cbn [m_lanes m_log m_dec].
  - apply Nat.ltb_lt in O. exact (joined_counts _ _ _ _ _ _ _ J O).
  - now rewrite R, T, app_assoc.
  - intros l I Q. rewrite R. apply in_or_app. left. now apply Qt.
Qed.
(** The sender of the messages. *)
Theorem update_goes e x W z past m fb due c e' wire : goes_ e x W z past (m_dec m) (m_log m) (m_lanes m) fb due -> update e c e' -> read_instruction lim wire = Some (c,[]) ->
  goes_ e' (x ++ wire) W z past (m_dec m) (m_log m) (m_lanes m) fb due.
Proof. intros [H J T C Ls Nw Qt] U R. constructor; auto. exact (joined_updates _ _ _ _ _ _ _ J _ _ _ U R). Qed.
Theorem hears_goes e x W z past m f fb due : goes_ e x W z past (m_dec m) (m_log m) (m_lanes m) (f :: fb) due -> exists e', respond e f = Some e' /\ goes_ e' x W z (past ++ [f]) (m_dec m) (m_log m) (m_lanes m) fb due.
Proof.
  intros [H J T C Ls Nw Qt]. destruct (joined_hears _ _ _ _ _ _ _ J _ _ eq_refl) as (e' & R & J'). exists e'. split; [exact R|]. constructor; auto. now rewrite <- app_assoc.
Qed.
(** Whether the peer has given up a stream can be told from what it said. *)
Lemma cancel_lane e x W z past m fb due id : goes_ e x W z past (m_dec m) (m_log m) (m_lanes m) fb due -> In (Cancel id) (reports (m_log m)) <-> exists l, lane_of (m_lanes m) id = Some l /\ l_quit l = true.
Proof.
  intros [H _ _ _ _ _ Qt]. split.
  - intros I. pose proof (he_trace _ _ _ _ _ _ H) as Tr. apply in_flat_map in I as ((src & op) & I & D).
    assert (A : In (Local,Abandon id (Some (Cancel id))) (m_log m)).
    { destruct op as [s|c|s fs [f|]|i [f|]|n]; cbn in D; try contradiction; destruct D as [D|[]]; try discriminate.
      - exfalso. subst f. clear - Tr I. induction Tr as [|? ? ? ? ? ? [O _] _ _ IH]; [destruct I|]. destruct I as [E|I]; [|auto]. injection E as -> ->. inversion O; subst. unfold acknowledge in *. destruct (_ =? 0); discriminate.
      - pose proof (dropped_cancel _ _ _ _ _ _ Tr _ _ _ I) as E. rewrite D in E. injection E as <-. subst f. pose proof (dropped_local _ _ _ _ _ _ Tr _ _ _ I) as ->. exact I. }
    destruct (lane_of (m_lanes m) id) as [l|] eqn:L.
    + exists l. split; [reflexivity|]. destruct (l_quit l) eqn:Q; [reflexivity|]. exfalso. unfold lane_of in L. apply find_some in L as [Il E]. apply Nat.eqb_eq in E. pose proof (he_lanes _ _ _ _ _ _ H) as F. rewrite Forall_forall in F. pose proof (lo_quit _ _ _ (F _ Il) Q (Some (Cancel id))) as X. rewrite E in X. contradiction.
    + exfalso. assert (N : ~ In id (map l_id (m_lanes m))) by (intros J; apply in_map_iff in J as (l & E & J); unfold lane_of in L; pose proof (find_none _ _ L _ J) as X; cbv beta in X; rewrite E, Nat.eqb_refl in X; discriminate).
      exact (proj2 (proj2 (he_only _ _ _ _ _ _ H _ N)) _ A).
  - intros (l & L & Q). unfold lane_of in L. apply find_some in L as [I E]. apply Nat.eqb_eq in E. rewrite <- E. now apply Qt.
Qed.
Lemma mine_none ls id : ~ In id (map l_id ls) <-> lane_of ls id = None.
Proof.
  unfold lane_of. split.
  - intros N. destruct (find _ ls) as [l|] eqn:F; [|reflexivity]. apply find_some in F as [I E]. apply Nat.eqb_eq in E. destruct N. rewrite <- E. now apply in_map.
  - intros F I. apply in_map_iff in I as (l & E & I). pose proof (find_none _ _ F _ I) as X. cbv beta in X. rewrite E, Nat.eqb_refl in X. discriminate.
Qed.
Lemma follows_more z y l told todo more : follows max z l told todo -> flat_map (raw max) more = y -> follows max (z ++ y) l told (todo ++ more).
Proof.
  intros [A B] E. split; [exact A|]. destruct (l_halt l) as [s|]; [destruct B as (fs & t & -> & B); exists fs,(t ++ more); split; [reflexivity|]|]; now rewrite app_assoc, B, flat_map_app, E.
Qed.
Theorem emit_goes e x W z past m fb due e' s fs more id : goes_ e x W z past (m_dec m) (m_log m) (m_lanes m) fb due -> emit e s fs e' -> written_section max id s -> Forall (cell_ok max) more -> secs more = [] ->
  (forall l, lane_of (m_lanes m) id = Some l -> l_quit l = false -> l_fin l = false) -> (forall l, lane_of (m_lanes m) id = Some l -> exists p, scan (l_dir l) (map said (W id ++ Fields s fs :: more)) = Some p) ->
  (In (Cancel id) past -> ric s = 0) ->
  exists due', goes_ e' x (put_w W id (W id ++ Fields s fs :: more)) (put_z z id (z id ++ flat_map (raw max) (Fields s fs :: more))) past (m_dec m) (m_log m) (m_lanes m) fb due'.
Proof.
  intros G Em Ws Cm Sm Nf Sc Pa. pose proof G as [H J T C Ls Nw Qt]. pose proof (cancel_lane _ _ _ _ _ _ _ _ id G) as Cl. rewrite T in Cl.
  assert (Ce : Forall (cell_ok max) (Fields s fs :: more)) by (constructor; [exact (ws_short _ _ _ Ws)|exact Cm]).
  assert (Cells : forall j, Forall (cell_ok max) (put_w W id (W id ++ Fields s fs :: more) j)) by (intros j; unfold put_w; destruct (j =? id); [apply Forall_app; auto|apply C]).
  assert (In_id : forall l, In l (m_lanes m) -> l_id l = id -> lane_of (m_lanes m) id = Some l).
  { intros l I E. pose proof (he_apart _ _ _ _ _ _ H) as Nd. unfold lane_of. revert I Nd. clear - E. induction (m_lanes m) as [|a ls IH]; [intros []|]. cbn [map find]. intros [->|I] Nd; [now rewrite E, Nat.eqb_refl|]. inversion Nd as [|? ? N1 N2]; subst.
    destruct (Nat.eqb_spec (l_id a) (l_id l)) as [X|_]; [destruct N1; rewrite X; now apply in_map|auto]. }
  assert (Dead : forall due', joined max bound e' x fb (m_dec m) due' -> (forall j, j <> id -> due' j = due j) -> (forall l, lane_of (m_lanes m) id = Some l -> if l_quit l then due' id = [] else due' id = due id ++ [(s,fs)]) -> (lane_of (m_lanes m) id = None -> due' id = due id ++ [(s,fs)]) ->
    goes_ e' x (put_w W id (W id ++ Fields s fs :: more)) (put_z z id (z id ++ flat_map (raw max) (Fields s fs :: more))) past (m_dec m) (m_log m) (m_lanes m) fb due').
  { intros due' J' O L1 L0. constructor; auto.
    - rewrite Forall_forall in *. intros l I. destruct (Ls _ I) as [(told & todo & Ew & Ev & Rel) S0]. destruct (Nat.eq_dec (l_id l) id) as [E|N].
      + pose proof (In_id _ I E) as L. constructor; [|unfold put_w; rewrite E, Nat.eqb_refl; exact (Sc _ L)]. exists told,(todo ++ Fields s fs :: more). unfold put_w, put_z. rewrite E, Nat.eqb_refl. rewrite E in Ew, Rel. split; [now rewrite Ew, <- app_assoc|]. split; [exact Ev|].
        specialize (L1 _ L). destruct (l_quit l) eqn:Q; [exact L1|]. destruct Rel as (Du & Fo & _). split; [rewrite L1, Du; unfold secs; rewrite flat_map_app; cbn [flat_map app]; fold (secs more); now rewrite Sm|]. split; [now apply follows_more|]. rewrite (Nf _ L Q). discriminate.
      + constructor; [|unfold put_w; now rewrite (proj2 (Nat.eqb_neq _ _) N)]. exists told,todo. unfold put_w, put_z. rewrite (proj2 (Nat.eqb_neq _ _) N), O by exact N. auto.
    - intros j Nj. unfold put_w. destruct (Nat.eqb_spec j id) as [->|N]; [|rewrite O by exact N; now apply Nw]. rewrite L0 by now apply mine_none. rewrite Nw by exact Nj. unfold secs. rewrite flat_map_app. cbn [flat_map app]. fold (secs more). now rewrite Sm. }
  destruct (lane_of (m_lanes m) id) as [l|] eqn:L; [destruct (l_quit l) eqn:Q|].
  - assert (I : In (Cancel id) (past ++ fb)) by (apply Cl; eauto). exists due. apply Dead; auto; [|intros l0 E; injection E as <-; rewrite Q|discriminate].
    + apply (joined_wasted _ _ _ _ _ _ _ J id _ _ _ Em (ws_stream _ _ _ Ws)). apply in_app_or in I as [I|I]; auto.
    + rewrite Forall_forall in Ls. unfold lane_of in L. apply find_some in L as [Il E]. apply Nat.eqb_eq in E. destruct (Ls _ Il) as [(told & todo & _ & _ & Rel) _]. now rewrite Q, E in Rel.
  - assert (N : ~ In (Cancel id) (past ++ fb)) by (rewrite Cl; intros (l0 & E & Q0); congruence). exists (put_at due id (due id ++ [(s,fs)])). apply Dead; [|intros j Nj; unfold put_at; now rewrite (proj2 (Nat.eqb_neq _ _) Nj)| |discriminate].
    + apply (joined_emits _ _ _ _ _ _ _ J _ _ _ _ Em Ws). intros I. apply N, in_or_app. now right.
    + intros l0 E. injection E as <-. rewrite Q. unfold put_at. now rewrite Nat.eqb_refl.
  - assert (N : ~ In (Cancel id) (past ++ fb)) by (rewrite Cl; intros (l0 & E & Q0); congruence). exists (put_at due id (due id ++ [(s,fs)])). apply Dead; [|intros j Nj; unfold put_at; now rewrite (proj2 (Nat.eqb_neq _ _) Nj)|discriminate|].
    + apply (joined_emits _ _ _ _ _ _ _ J _ _ _ _ Em Ws). intros I. apply N, in_or_app. now right.
    + intros _. unfold put_at. now rewrite Nat.eqb_refl.
Qed.
End Doings.

(** ** The encoder stream *)
Import HFHpackWire.
Lemma number_hopeless p k x y : number p k x = None -> short_number k x = false -> number p k (x ++ y) = None.
Proof.
  unfold number, integer, short_number. destruct (raw_integer k x) as [[n t]|] eqn:R; [|discriminate]. rewrite (HFQpackInput.raw_stable k _ _ _ R y). rewrite !length_app. replace (length x + length y - (length t + length y)) with (length x - length t) by lia.
  destruct (within p n (length x - length t)); [discriminate|reflexivity].
Qed.
Lemma literal_hopeless p k x y : literal p k x = None -> short_text k x = false -> literal p k (x ++ y) = None.
Proof.
  unfold literal, short_text. destruct x as [|b x]; [cbn; discriminate|]. unfold integer. destruct (raw_integer k (b :: x)) as [[n t]|] eqn:R; [|discriminate].
  pose proof (HFQpackInput.raw_stable k _ _ _ R y) as R'. cbn [app] in *. rewrite R'. replace (length (b :: x ++ y) - length (t ++ y)) with (length (b :: x) - length t) by (cbn [length]; rewrite !length_app; lia).
  destruct (within p n (length (b :: x) - length t)); [|reflexivity]. destruct (N.leb n (N.of_nat (length t))) eqn:L; [|discriminate]. apply N.leb_le in L. rewrite (proj2 (N.leb_le _ _)) by (rewrite length_app; lia).
  rewrite firstn_app, skipn_app. replace (N.to_nat n - length t) with 0 by lia. cbn [firstn skipn]. rewrite app_nil_r. destruct (if flag b (N.of_nat k) then _ else _); [discriminate|reflexivity].
Qed.
Lemma number_lim k x n t : number lim k x = Some (n,t) -> number HFHpackWire.unlimited k x = Some (n,t).
Proof. unfold number, integer. destruct (raw_integer k x) as [[a b]|]; [|discriminate]. destruct (within lim _ _); [auto|discriminate]. Qed.
Lemma literal_lim k x n t : literal lim k x = Some (n,t) -> literal HFHpackWire.unlimited k x = Some (n,t).
Proof. unfold literal. destruct x as [|b x]; [auto|]. unfold integer. destruct (raw_integer k (b :: x)) as [[a c]|]; [|discriminate]. destruct (within lim _ _); [auto|discriminate]. Qed.
Theorem never_whole x y : read_instruction lim x = None -> short x = false -> read_instruction lim (x ++ y) = None.
Proof.
  destruct x as [|b x]; [discriminate|]. cbn [app read_instruction short]. change (b :: x ++ y) with ((b :: x) ++ y). destruct (flag b 7).
  - destruct (number lim 6 (b :: x)) as [[n t]|] eqn:R; [|intros _ S; rewrite (number_hopeless _ _ _ y R); [reflexivity|]; unfold short_number; unfold number, integer in S; destruct (raw_integer 6 (b :: x)) as [[? ?]|]; [reflexivity|discriminate]].
    rewrite (number_lim _ _ _ _ R). rewrite (HFQpackInput.number_stable _ _ _ _ _ R y). destruct (literal lim 7 t) as [[v u]|] eqn:V; [discriminate|]. intros _ S. now rewrite (literal_hopeless _ _ _ y V S).
  - destruct (flag b 6).
    + destruct (literal lim 5 (b :: x)) as [[v t]|] eqn:R.
      * rewrite (literal_lim _ _ _ _ R). rewrite (HFQpackInput.literal_stable _ _ _ _ _ R y). destruct (literal lim 7 t) as [[w u]|] eqn:V; [discriminate|]. intros _ S. now rewrite (literal_hopeless _ _ _ y V S).
      * intros _ S. rewrite (literal_hopeless _ _ _ y R); [reflexivity|]. destruct (literal HFHpackWire.unlimited 5 (b :: x)) as [[v t]|] eqn:V; [|exact S]. unfold short_text. unfold literal, integer in V. destruct (raw_integer 5 (b :: x)) as [[a c]|]; [|discriminate]. cbn [within HFHpackWire.unlimited value_limit byte_limit andb] in V.
        destruct (N.leb a _); [reflexivity|discriminate].
    + destruct (number lim 5 (b :: x)) as [[n t]|] eqn:R; [discriminate|]. intros _ S. now rewrite (number_hopeless _ _ _ y R S).
Qed.
Lemma replay_first t w v : HFQpackTransit.replay lim t w v -> w <> [] -> exists c r u, read_instruction lim w = Some (c,r) /\ apply_instruction t c = Some u.
Proof.
  destruct 1 as [|t packet u suffix v E _]; [now intros []|]. intros _. unfold encoder_input in E. destruct (read_instruction lim packet) as [[c r]|] eqn:R; [|discriminate]. destruct (apply_instruction t c) as [u'|] eqn:A; [|discriminate].
  rewrite (HFQpackInput.instruction_stable _ _ _ _ R suffix). eauto 6.
Qed.
Lemma replay_none t w v : HFQpackTransit.replay lim t w v -> read_instruction lim w = None -> w = [].
Proof. intros R N. destruct w as [|b w]; [reflexivity|]. destruct (replay_first _ _ _ R ltac:(discriminate)) as (c & r & u & X & _). congruence. Qed.
Theorem instruct_goes who seen d0 max bound e W z past sid tail : typed who seen sid HFH3Control.Encoder -> forall fuel m y fb due, length y < fuel -> goes who seen d0 max bound e (y ++ tail) W z past (m_dec m) (m_log m) (m_lanes m) fb due ->
  exists m' rest, instruct fuel m sid y = inl (m',rest) /\ goes who seen d0 max bound e (rest ++ tail) W z past (m_dec m') (m_log m') (m_lanes m') fb due /\ m_lanes m' = m_lanes m /\ read_instruction lim rest = None /\ exists ys, m_log m' = m_log m ++ ys.
Proof.
  intros Ty. induction fuel as [|n IH]; intros m y fb due L G; [lia|]. cbn [instruct]. pose proof (joined_replay _ _ _ _ _ _ _ (go_joined _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)) as Rp.
  destruct (read_instruction lim y) as [[c r]|] eqn:R.
  - pose proof (HFQpackInput.instruction_stable _ _ _ _ R tail) as R'. assert (Ne : y ++ tail <> []) by (intros E; rewrite E in R'; discriminate). destruct (replay_first _ _ _ Rp Ne) as (c' & r' & u & X & A). rewrite R' in X. injection X as <- <-. rewrite A.
    destruct (IH (instructed m sid y r c u) r fb due) as (m' & rest & I & G' & Ls & N & ys & Ey).
    + pose proof (HFQpackInput.instruction_stable). assert (length r < length y); [|lia]. clear - R. destruct y as [|b y]; [discriminate|]. cbn [read_instruction] in R. destruct (flag b 7).
      * destruct (number lim 6 (b :: y)) as [[i t]|] eqn:E; [|discriminate]. destruct (literal lim 7 t) as [[v u]|] eqn:V; [|discriminate]. injection R as _ <-. apply number_shorter in E. apply literal_shorter in V. cbn [snd]. lia.
      * destruct (flag b 6).
        -- destruct (literal lim 5 (b :: y)) as [[i t]|] eqn:E; [|discriminate]. destruct (literal lim 7 t) as [[v u]|] eqn:V; [|discriminate]. injection R as _ <-. apply literal_shorter in E. apply literal_shorter in V. cbn [snd]. lia.
        -- destruct (number lim 5 (b :: y)) as [[i t]|] eqn:E; [|discriminate]. injection R as _ <-. apply number_shorter in E. exact E.
    + destruct G as [H J T C Ls Nw Qt]. constructor; auto; cbn [instructed m_dec m_log m_lanes].
      * exact (instructed_held _ _ _ _ _ _ _ _ _ H Ty R A).
      * exact (joined_reads _ _ _ _ _ _ _ J _ _ _ _ _ eq_refl R A).
      * rewrite reports_app, T. cbn. now rewrite app_nil_r.
      * intros l I Q. rewrite reports_app. apply in_or_app. left. now apply Qt.
    + exists m',rest. split; [exact I|]. split; [exact G'|]. split; [exact Ls|]. split; [exact N|]. exists ((Update sid y r,Instruction c) :: ys). rewrite Ey. cbn [instructed m_log]. now rewrite <- app_assoc.
  - assert (S : short y = true).
    { destruct (short y) eqn:S; [reflexivity|]. exfalso. pose proof (never_whole _ tail R S) as N. apply (replay_none _ _ _ Rp) in N. apply app_eq_nil in N as [-> _]. discriminate. }
    rewrite S. exists m,y. split; [reflexivity|]. split; [exact G|]. split; [reflexivity|]. split; [exact R|]. exists []. now rewrite app_nil_r.
Qed.
