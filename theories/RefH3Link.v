(** One direction between two programs of [RefH3Dynamic].

    There the same message is on two wires: as the program writes it, with
    the dynamic table, and as its controller and that of the peer know it,
    without.  [rows] ties the two on every request stream: what has been
    written, what has come, and what the peer's controller has been told.
    Every step of either program keeps it ([rows_swept], [rows_emits] and
    the others); what the gateway passes on is always the start of what the
    controller of the sender wrote ([rows_start]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit RefH3 RefH3Message
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Support RefH3Talk RefH3Press RefH3Joint RefH3Dynamic RefH3Follow.
Import ListNotations.

(** ** What the lanes have told *)
Definition told m id : bytes := match lane_of (m_lanes m) id with Some l => flat_map retell (l_events l) | None => [] end.
Definition retold cs : bytes := flat_map retell (map said cs).
Lemma retold_app a b : retold (a ++ b) = retold a ++ retold b. Proof. unfold retold. now rewrite map_app, flat_map_app. Qed.
Lemma raw_some max c : raw max c <> []. Proof. destruct c; cbn [raw]; unfold put_frame, vint; destruct (_ <? _); discriminate. Qed.
Lemma raws_none max cs : flat_map (raw max) cs = [] -> cs = [].
Proof. destruct cs as [|c cs]; [auto|]. cbn. intros E. apply app_eq_nil in E as [E _]. destruct (raw_some _ _ E). Qed.
(** The lanes after a reading, and those before. *)
Definition onto (a b : mind) := forall id, match lane_of (m_lanes a) id with
  | Some l => exists l', lane_of (m_lanes b) id = Some l' /\ l_dir l' = l_dir l /\ l_quit l' = l_quit l /\ (l_fin l = true -> l_fin l' = true) /\ (exists more, l_events l' = l_events l ++ more) /\ (read_out l = true \/ l_quit l = true -> l' = l)
  | None => match lane_of (m_lanes b) id with Some l' => l_quit l' = false | None => True end end.
Local Ltac same := split; [first [reflexivity|assumption]|]; split; [reflexivity|]; split; [reflexivity|]; split; [auto|]; split; [exists []; now rewrite app_nil_r|auto].
Lemma onto_grown a b c : onto a b -> Forall2 grown (m_lanes b) (m_lanes c) -> onto a c.
Proof.
  intros A F id. specialize (A id).
  assert (G : match lane_of (m_lanes b) id with Some l => exists l', lane_of (m_lanes c) id = Some l' /\ grown l l' | None => lane_of (m_lanes c) id = None end).
  { clear A. induction F as [|l l' x y G F IH]; [reflexivity|]. unfold lane_of in *. cbn [find]. rewrite (proj1 (proj1 G)). destruct (_ =? _); [eauto|exact IH]. }
  destruct (lane_of (m_lanes a) id) as [l|].
  - destruct A as (l1 & L1 & A1 & A2 & A3 & (m & A4) & A5). rewrite L1 in G. destruct G as (l2 & L2 & (_ & G2 & G3 & G4 & _) & (n & G5) & G6). exists l2. split; [exact L2|]. split; [congruence|]. split; [congruence|]. split; [intros X; rewrite G3; auto|].
    split; [exists (m ++ n); now rewrite G5, A4, app_assoc|]. intros X. pose proof (A5 X) as Y. subst l1. auto.
  - destruct (lane_of (m_lanes b) id) as [l|].
    + destruct G as (l2 & -> & (_ & _ & _ & G4 & _) & _). congruence.
    + now rewrite G.
Qed.
Lemma onto_refl m : onto m m.
Proof. intros id. destruct (lane_of (m_lanes m) id) as [l|]; [|exact I]. exists l. same. Qed.
Lemma onto_pour m id data fin : (forall l, lane_of (m_lanes m) id = Some l -> l_quit l = false) -> onto m (pour m id data fin).
Proof.
  intros Q j. cbn [pour m_lanes]. rewrite change_lookup by (intros l; unfold poured; now destruct (_ || _)). destruct (lane_of (m_lanes m) j) as [l|] eqn:L; [|now destruct (_ =? _)].
  destruct (Nat.eqb_spec j id) as [->|_]; [|exists l; same]. eexists. split; [reflexivity|]. unfold poured. rewrite (Q _ L), orb_false_r.
  destruct (l_fin l) eqn:F; cbn [l_dir l_quit l_fin l_events]; (split; [reflexivity|]); (split; [auto|]); (split; [congruence|]); (split; [exists []; now rewrite app_nil_r|]); [auto|]. unfold read_out. rewrite F. intros [X|X]; discriminate X.
Qed.
Lemma onto_enroll m id dir : ~ In id (map l_id (m_lanes m)) -> onto m (enroll m id dir).
Proof.
  intros N j. cbn [enroll m_lanes]. rewrite lane_app. destruct (lane_of (m_lanes m) j) as [l|] eqn:L; [exists l; same|].
  unfold lane_of. cbn. now destruct (_ =? _).
Qed.
Lemma onto_same m m' : m_lanes m' = m_lanes m -> onto m m'. Proof. intros E. pose proof (onto_refl m) as X. unfold onto in *. now rewrite E. Qed.
Lemma onto_trans a b c : onto a b -> onto b c -> onto a c.
Proof.
  intros A B id. specialize (A id). specialize (B id). destruct (lane_of (m_lanes a) id) as [l|].
  - destruct A as (l1 & L1 & A1 & A2 & A3 & (m & A4) & A5). rewrite L1 in B. destruct B as (l2 & L2 & B1 & B2 & B3 & (n & B4) & B5). exists l2. split; [exact L2|]. split; [congruence|]. split; [congruence|]. split; [auto|].
    split; [exists (m ++ n); now rewrite B4, A4, app_assoc|]. intros X. pose proof (A5 X) as Y. subst l1. auto.
  - destruct (lane_of (m_lanes b) id) as [l|]; [|exact B]. destruct B as (l2 & -> & _ & B2 & _). congruence.
Qed.

(** ** The news *)
Definition fresh_news m l' := skipn (match lane_of (m_lanes m) (l_id l') with Some l => length (l_events l) | None => 0 end) (l_events l').
Definition now_out m l' := read_out l' && negb (match lane_of (m_lanes m) (l_id l') with Some l => read_out l | None => false end).
Lemma news1_shape m l' : (news1 m l' = [] /\ flat_map retell (fresh_news m l') = [] /\ now_out m l' = false) \/
  (news1 m l' = [H3Came (mkDelivery (l_id l') (flat_map retell (fresh_news m l')) (now_out m l'))] /\ (flat_map retell (fresh_news m l') <> [] \/ now_out m l' = true)).
Proof. unfold news1. fold (fresh_news m l'). fold (now_out m l'). destruct (flat_map retell (fresh_news m l')) as [|b x], (now_out m l'); first [left; repeat split; reflexivity|right; split; [reflexivity|first [now right|left; discriminate]]]. Qed.
Lemma news_from m m' e : In e (news m m') -> exists l', In l' (m_lanes m') /\ news1 m l' = [e] /\ e = H3Came (mkDelivery (l_id l') (flat_map retell (fresh_news m l')) (now_out m l')) /\ (flat_map retell (fresh_news m l') <> [] \/ now_out m l' = true).
Proof. intros I. apply in_flat_map in I as (l' & I & J). exists l'. split; [exact I|]. destruct (news1_shape m l') as [(E & _)|(E & X)]; rewrite E in J; [destruct J|]. destruct J as [<-|[]]. auto. Qed.
Definition sids (es : list event3) := flat_map (fun e => match e with H3Came d => [r3_sid d] | _ => [] end) es.
Lemma news_apart m m' : NoDup (map l_id (m_lanes m')) -> NoDup (sids (news m m')).
Proof.
  unfold news, sids. induction (m_lanes m') as [|l ls IH]; [constructor|]. cbn [map flat_map]. intros N. inversion N as [|? ? N1 N2]; subst. rewrite flat_map_app.
  assert (H : forall j, In j (flat_map (fun e => match e with H3Came d => [r3_sid d] | _ => [] end) (flat_map (news1 m) ls)) -> In j (map l_id ls)).
  { intros j I. apply in_flat_map in I as (e & I & J). apply in_flat_map in I as (l' & I & K). destruct (news1_shape m l') as [(E & _)|(E & _)]; rewrite E in K; [destruct K|]. destruct K as [<-|[]]. destruct J as [<-|[]]. exact (in_map l_id _ _ I). }
  destruct (news1_shape m l) as [(-> & _)|(-> & _)]; cbn; [auto|]. constructor; [|auto]. intros I. apply N1, H. exact I.
Qed.
Lemma told_grows m m' id : onto m m' -> NoDup (map l_id (m_lanes m')) -> told m' id = told m id ++ heard (news m m') id.
Proof.
  intros O N. assert (E : heard (news m m') id = match lane_of (m_lanes m') id with Some l' => flat_map retell (fresh_news m l') | None => [] end).
  { clear O. unfold news. induction (m_lanes m') as [|l ls IH]; [reflexivity|]. cbn [flat_map map] in *. inversion N as [|? ? N1 N2]; subst. rewrite heard_app, (IH N2). unfold lane_of at 2. cbn [find].
    assert (H1 : heard (news1 m l) id = if l_id l =? id then flat_map retell (fresh_news m l) else []).
    { destruct (news1_shape m l) as [(-> & E & _)|(-> & _)]; [rewrite E; now destruct (_ =? _)|]. unfold heard. cbn. destruct (_ =? _); [apply app_nil_r|reflexivity]. }
    rewrite H1. destruct (Nat.eqb_spec (l_id l) id) as [<-|_]; [|reflexivity]. rewrite (proj2 (lane_out _ _) N1). apply app_nil_r. }
  rewrite E. unfold told, fresh_news. specialize (O id). destruct (lane_of (m_lanes m) id) as [l|] eqn:L.
  - destruct O as (l' & L' & _ & _ & _ & (more & Ev) & _). rewrite L'. destruct (lane_in _ _ _ L') as [_ ->]. rewrite L, Ev, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. now rewrite flat_map_app.
  - destruct (lane_of (m_lanes m') id) as [l'|] eqn:L'; [|reflexivity]. destruct (lane_in _ _ _ L') as [_ ->]. now rewrite L.
Qed.

(** ** Both wires *)
Section Rows.
Variables (rd : HFH3Control.side) (seen : registry) (d0 : decoder) (room bound : nat) (outs : list (list part)).
Local Abbreviation goes_ := (goes rd seen d0 room bound).
Local Abbreviation req := (identifiers AtClient Bidi).
(** [S], [R]: written and read, on the wire; [s]: written by the controller.
    What has been told to the peer's controller is in the lanes. *)
Record rows (m : mind) e x W z past fb due (S s R : nat -> bytes) : Prop := {
  rw_goes : goes_ e x W z past (m_dec m) (m_log m) (m_lanes m) fb due;
  rw_sent : forall id, req id -> S id = flat_map (raw room) (W id) /\ s id = retold (W id);
  rw_read : forall id, req id -> R id ++ z id = S id;
  rw_new : forall id, req id -> lane_of (m_lanes m) id = None -> R id = [];
  rw_whole : forall id, req id -> W id = [] \/ exists ps, script outs id = Some ps /\ map said (W id) = meant ps;
  rw_dirs : forall l ps, In l (m_lanes m) -> script outs (l_id l) = Some ps -> exists p, scan (l_dir l) (meant ps) = Some p }.
Definition still m := Forall (fun l => chew1 rd (m_dec m) l = Still) (m_lanes m).
Lemma rows_ext m e x W z past fb due S s R S' s' R' : rows m e x W z past fb due S s R -> (forall id, req id -> S' id = S id /\ s' id = s id /\ R' id = R id) -> rows m e x W z past fb due S' s' R'.
Proof. intros [A B C D E F] X. constructor; auto; intros id Nu; destruct (X id Nu) as (X1 & X2 & X3); rewrite ?X1, ?X2, ?X3; auto. Qed.
Lemma lane_req m e x W z past fb due S s R id l : rows m e x W z past fb due S s R -> lane_of (m_lanes m) id = Some l -> req id /\ l_id l = id /\ In l (m_lanes m).
Proof. intros H L. apply lane_in in L as [I <-]. pose proof (he_lanes _ _ _ _ _ _ (go_held _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rw_goes _ _ _ _ _ _ _ _ _ _ _ H))) as F. rewrite Forall_forall in F. split; [exact (lo_id _ _ _ (F _ I))|auto]. Qed.
Lemma lanes_apart m e x W z past fb due S s R : rows m e x W z past fb due S s R -> NoDup (map l_id (m_lanes m)).
Proof. intros H. exact (he_apart _ _ _ _ _ _ (go_held _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rw_goes _ _ _ _ _ _ _ _ _ _ _ H))). Qed.
(** What has been told is the start of what was written; and all of it,
    once the lane has got to its end. *)
Lemma rows_start m e x W z past fb due S s R id l : rows m e x W z past fb due S s R -> lane_of (m_lanes m) id = Some l ->
  exists rest, flat_map retell (l_events l) ++ rest = s id /\ (read_out l = true -> l_quit l = false -> rest = []).
Proof.
  intros H L. destruct (lane_req _ _ _ _ _ _ _ _ _ _ _ _ _ H L) as (Nu & Id & I). pose proof (go_lanes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rw_goes _ _ _ _ _ _ _ _ _ _ _ H)) as F. rewrite Forall_forall in F. destruct (F _ I) as [(a & b & Ew & Ev & Rel) _]. rewrite Id in *.
  exists (retold b). rewrite (proj2 (rw_sent _ _ _ _ _ _ _ _ _ _ _ H _ Nu)), Ew, retold_app, Ev. split; [reflexivity|]. intros Ro Q. rewrite Q in Rel. destruct Rel as (_ & (_ & Fo) & Fz). unfold read_out in Ro. destruct (l_fin l); [|discriminate]. rewrite (Fz eq_refl) in Fo.
  destruct (l_halt l); [discriminate|]. destruct (l_rest l); [|discriminate]. symmetry in Fo. apply raws_none in Fo as ->. reflexivity.
Qed.
Lemma rows_told m e x W z past fb due S s R id : rows m e x W z past fb due S s R -> req id -> exists rest, told m id ++ rest = s id.
Proof. intros H Nu. unfold told. destruct (lane_of (m_lanes m) id) as [l|] eqn:L; [|exists (s id); reflexivity]. destruct (rows_start _ _ _ _ _ _ _ _ _ _ _ _ _ H L) as (rest & E & _). eauto. Qed.

(** *** The reader *)
Lemma poured_ids m id data fin : map l_id (m_lanes (pour m id data fin)) = map l_id (m_lanes m).
Proof. apply change_ids. intros l. unfold poured. now destruct (_ || _). Qed.
Lemma none_change ls id g j : (forall l, l_id (g l) = l_id l) -> lane_of (change ls id g) j = None <-> lane_of ls j = None.
Proof. intros G. rewrite change_lookup by exact G. destruct (_ =? _); [|reflexivity]. destruct (lane_of ls j); cbn; split; congruence. Qed.
Theorem rows_pour m e x W z past fb due S s R id data z1 fin : rows m e x W z past fb due S s R -> req id -> lane_of (m_lanes m) id <> None -> R id ++ data ++ z1 = S id -> (fin = true -> z1 = []) ->
  rows (pour m id data fin) e x W (put_z z id z1) past fb due S s (fun j => if j =? id then R id ++ data else R j).
Proof.
  intros [A B C D E F] Nu L Eq Fi. assert (Z : z id = data ++ z1) by (apply (app_inv_head (R id)); now rewrite C). constructor; auto.
  - exact (pour_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Z Fi).
  - intros j Nj. unfold put_z. destruct (Nat.eqb_spec j id) as [->|_]; [now rewrite <- app_assoc|auto].
  - intros j Nj Lj. cbn [pour m_lanes] in Lj. apply none_change in Lj; [|intros l; unfold poured; now destruct (_ || _)]. destruct (Nat.eqb_spec j id) as [->|_]; [contradiction|auto].
  - intros l ps I. cbn [pour m_lanes] in I. unfold change in I. apply in_map_iff in I as (l0 & <- & I). specialize (F l0 ps I). destruct (_ =? _); [|exact F]. unfold poured. destruct (_ || _); exact F.
Qed.
(** A stream that is no longer read. *)
Theorem rows_unread m e x W z past fb due S s R id data z1 l : rows m e x W z past fb due S s R -> lane_of (m_lanes m) id = Some l -> l_quit l = true -> R id ++ data ++ z1 = S id ->
  rows m e x W (put_z z id z1) past fb due S s (fun j => if j =? id then R id ++ data else R j).
Proof.
  intros H L Q Eq. destruct (lane_req _ _ _ _ _ _ _ _ _ _ _ _ _ H L) as (Nu & Id & I).
  assert (X : pour m id data false = m).
  { unfold pour. replace (change (m_lanes m) id (poured data false)) with (m_lanes m); [now destruct m|]. pose proof (lanes_apart _ _ _ _ _ _ _ _ _ _ _ H) as Nd. unfold change. rewrite <- (map_id (m_lanes m)) at 1. apply map_ext_in. intros a Ia. destruct (Nat.eqb_spec (l_id a) id) as [Ea|_]; [|reflexivity].
    assert (a = l) as -> by (apply (f_equal Some) in Ea; revert I Ia Nd; rewrite <- Id in Ea; injection Ea as Ea; clear - Ea; induction (m_lanes m) as [|b ls IH]; [intros []|]; cbn [map]; intros [->|I] [->|J] Nd; auto; inversion Nd as [|? ? N1 N2]; subst; [destruct N1; rewrite <- Ea; now apply in_map|destruct N1; rewrite Ea; now apply in_map|auto]).
    unfold poured. now rewrite Q, orb_true_r. }
  rewrite <- X at 1. apply rows_pour with (z1 := z1); auto; [congruence|discriminate].
Qed.
Theorem rows_enroll m e x W z past fb due S s R id dir : rows m e x W z past fb due S s R -> req id -> lane_of (m_lanes m) id = None -> (forall ps, script outs id = Some ps -> exists p, scan dir (meant ps) = Some p) ->
  rows (enroll m id dir) e x W z past fb due S s R.
Proof.
  intros [A B C D E F] Nu L Sc. constructor; auto.
  - apply enroll_goes; auto; [now apply lane_out|rewrite <- (proj1 (B _ Nu)), <- (C _ Nu), (D _ Nu L); reflexivity|]. destruct (E _ Nu) as [->|(ps & P & ->)]; [now exists (Await [])|auto].
  - intros j Nj Lj. cbn [enroll m_lanes] in Lj. rewrite lane_app in Lj. destruct (lane_of (m_lanes m) j) eqn:X; [discriminate|auto].
  - intros l ps I P. cbn [enroll m_lanes] in I. apply in_app_or in I as [I|[<-|[]]]; [exact (F _ _ I P)|exact (Sc _ P)].
Qed.
Theorem rows_cease m e x W z past fb due S s R id l : rows m e x W z past fb due S s R -> lane_of (m_lanes m) id = Some l -> l_quit l = false -> rows (cease m id) e x W z past (fb ++ [Cancel id]) (put_at due id []) S s R.
Proof.
  intros H L Q. destruct (lane_req _ _ _ _ _ _ _ _ _ _ _ _ _ H L) as (Nu & Id & _). destruct H as [A B C D E F]. constructor; auto.
  - now apply cease_goes with l.
  - intros j Nj Lj. cbn [cease m_lanes] in Lj. apply none_change in Lj; [auto|reflexivity].
  - intros l0 ps I. cbn [cease m_lanes] in I. unfold change in I. apply in_map_iff in I as (l1 & <- & I). specialize (F l1 ps I). destruct (_ =? _); exact F.
Qed.
Theorem rows_swept m e x W z past fb due S s R : rows m e x W z past fb due S s R -> exists m1 fb' due', swept rd m = inl m1 /\ rows (counted m1) e x W z past fb' due' S s R /\ still (counted m1) /\ onto m (counted m1) /\ exists ys, m_log (counted m1) = m_log m ++ ys.
Proof.
  intros [A B C D E F]. pose proof (sweep_goes _ _ _ _ _ _ _ _ _ _ (m_lanes m) (m_dec m) (m_log m) [] fb due A) as (d' & xs' & ls & fb1 & due' & Sw & G & Tb & (ys & Ey) & new & En & Gr & St). cbn [app] in En. subst new.
  assert (Sw' : swept rd m = inl (Mind d' xs' ls)) by (unfold swept; now rewrite Sw). pose proof (counted_goes _ _ _ _ _ _ _ _ _ _ (Mind d' xs' ls) _ _ G) as (fb' & G'). destruct (counted_facts (Mind d' xs' ls)) as (F1 & F2 & zs & F3). cbn [m_lanes m_dec m_log] in *.
  exists (Mind d' xs' ls),fb',due'. split; [exact Sw'|]. split; [|split; [|split]].
  - constructor; auto; [|].
    + intros id Nu L. rewrite F1 in L. apply D; [exact Nu|]. pose proof (swept_lookup _ _ _ Sw' id) as X. cbn [m_lanes] in X. destruct (lane_of (m_lanes m) id); [destruct X as (l' & X & _); congruence|reflexivity].
    + intros l' ps I P. rewrite F1 in I. assert (X : exists l, In l (m_lanes m) /\ l_id l' = l_id l /\ l_dir l' = l_dir l) by (clear - Gr I; induction Gr as [|a b x y ((G1 & G2 & _) & _) _ IH]; [destruct I|]; destruct I as [<-|I]; [exists a; split; [now left|auto]|destruct (IH I) as (l & J & K); exists l; split; [now right|exact K]]).
      destruct X as (l & J & X1 & X2). rewrite X1 in P. rewrite X2. exact (F _ _ J P).
  - unfold still. rewrite F1. eapply Forall_impl; [|exact St]. intros l. now apply still_table.
  - apply onto_grown with m; [apply onto_refl|]. now rewrite F1.
  - exists (ys ++ zs). now rewrite F3, Ey, app_assoc.
Qed.
Theorem rows_instruct m e W z past fb due S s R sid tail y : rows m e (y ++ tail) W z past fb due S s R -> typed rd seen sid HFH3Control.Encoder ->
  exists m' rest, instruct (Datatypes.S (length y)) m sid y = inl (m',rest) /\ rows m' e (rest ++ tail) W z past fb due S s R /\ m_lanes m' = m_lanes m /\ read_instruction lim rest = None /\ exists ys, m_log m' = m_log m ++ ys.
Proof.
  intros [A B C D E F] Ty. destruct (instruct_goes _ _ _ _ _ _ _ _ _ _ tail Ty (Datatypes.S (length y)) m y fb due (Nat.lt_succ_diag_r _) A) as (m' & rest & I & G & L & N & Lg).
  exists m',rest. split; [exact I|]. split; [|auto]. constructor; auto; intros; rewrite L in *; eauto.
Qed.

(** *** The writer *)
Theorem rows_hears m e x W z past f fb due S s R : rows m e x W z past (f :: fb) due S s R -> exists e', respond e f = Some e' /\ rows m e' x W z (past ++ [f]) fb due S s R.
Proof. intros [A B C D E F]. destruct (hears_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ A) as (e' & Re & G). exists e'. split; [exact Re|]. now constructor. Qed.
Theorem rows_updates cmds : forall m e e' x W z past fb due S s R, rows m e x W z past fb due S s R -> updates e cmds e' -> Forall (fun c => read_instruction lim (put_instruction c) = Some (c,[])) cmds ->
  rows m e' (x ++ flat_map put_instruction cmds) W z past fb due S s R.
Proof.
  induction cmds as [|c cmds IH]; intros m e e' x W z past fb due S s R H U F; inversion U; subst; cbn [flat_map]; [now rewrite app_nil_r|]. inversion F; subst. rewrite app_assoc. eapply IH; [|eassumption|assumption].
  destruct H as [A B C D E G]. constructor; auto. eapply update_goes; eassumption.
Qed.
Definition put_s (f : nat -> bytes) id v : nat -> bytes := fun j => if j =? id then v else f j.
Definition cells sec fs b := Fields sec fs :: map Bulk (pieces b).
Theorem rows_emits m e x W z past fb due S s R e' sec fs b id : rows m e x W z past fb due S s R -> req id -> W id = [] -> script outs id = Some (message_parts fs b) -> emit e sec fs e' -> written_section room id sec ->
  (forall l, lane_of (m_lanes m) id = Some l -> l_quit l = false -> l_fin l = false) -> (In (Cancel id) past -> ric sec = 0) ->
  exists due', rows m e' x (put_w W id (cells sec fs b)) (put_z z id (z id ++ flat_map (raw room) (cells sec fs b))) past fb due' (put_s S id (S id ++ flat_map (raw room) (cells sec fs b))) (put_s s id (s id ++ retold (cells sec fs b))) R.
Proof.
  intros [A B C D E F] Nu W0 P Em Ws Nf Pa. assert (Mt : map said (cells sec fs b) = meant (message_parts fs b)) by (unfold cells, meant, message_parts; cbn [map said part_event]; now rewrite !map_map).
  assert (Cm : Forall (cell_ok room) (map Bulk (pieces b))) by (apply Forall_map; eapply Forall_impl; [|exact (chop_short (length b) b (le_n _))]; intros p L; apply L).
  assert (Sm : secs (map Bulk (pieces b)) = []) by (clear; induction (pieces b) as [|p q IH]; [reflexivity|exact IH]).
  destruct (emit_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Em Ws Cm Sm Nf) as (due' & G); [|exact Pa|].
  { intros l L. rewrite W0. cbn [app]. fold (cells sec fs b). rewrite Mt. destruct (lane_in _ _ _ L) as [I Id]. apply (F l); [exact I|now rewrite Id]. }
  rewrite W0 in G. cbn [app] in G. fold (cells sec fs b) in G. exists due'. constructor; auto; unfold put_s, put_w, put_z.
  - intros j Nj. destruct (Nat.eqb_spec j id) as [->|_]; [|auto]. destruct (B _ Nu) as [-> ->]. rewrite W0. auto.
  - intros j Nj. destruct (Nat.eqb_spec j id) as [->|_]; [|auto]. now rewrite app_assoc, C.
  - intros j Nj. destruct (Nat.eqb_spec j id) as [->|_]; [|auto]. right. eauto.
Qed.
End Rows.

(** ** All the streams of one direction *)
Lemma feedback_next y rest fb : y ++ rest = flat_map write_feedback fb -> match read_feedback HFHpackWire.unlimited y with None => True | Some (f,r) => exists fb', fb = f :: fb' /\ r ++ rest = flat_map write_feedback fb' end.
Proof.
  intros E. destruct (read_feedback _ y) as [[f r]|] eqn:R; [|exact I]. pose proof (HFQpackInput.feedback_stable _ _ _ _ R rest) as R'. rewrite E in R'. destruct fb as [|f' fb']; [discriminate|]. cbn [flat_map] in R'. rewrite feedback_roundtrip in R'. injection R' as <- <-. eauto.
Qed.
Lemma feedback_shorter p x f r : read_feedback p x = Some (f,r) -> length r < length x.
Proof.
  destruct x as [|b x]; [discriminate|]. cbn [read_feedback]. intros H. repeat match type of H with context [if ?c then _ else _] => destruct c end; match type of H with context [number p ?k ?y] => destruct (number p k y) as [[n t]|] eqn:N; [|discriminate] end; injection H as _ <-; exact (number_shorter _ _ _ _ _ N).
Qed.
(** The encoder of the program before the SETTINGS have come stands for one
    that has not inserted anything. *)
Definition stands room bound (enc : option encoder) e := match enc with Some e' => e' = e | None => e = fresh room bound end.
Lemma fresh_responds room bound f e' : respond (fresh room bound) f = Some e' -> e' = fresh room bound /\ forall r b, respond (fresh r b) f = Some (fresh r b).
Proof. destruct f as [i|i|n]; cbn; [discriminate|intros [= <-]; auto|]. rewrite andb_false_iff || idtac. destruct n; cbn; discriminate. Qed.

Section Link.
Variables (w : bool) (room bound : nat) (outs : list (list part)).
Definition ke := my_encoder w.
Definition reader := side3 (negb w).
Definition encoder_seen : registry := [(ke,HFH3Control.Encoder)].
Local Abbreviation rows_ := (rows reader encoder_seen (init_decoder room bound) room bound outs).
Local Abbreviation still_ := (still reader).
Local Abbreviation req := (identifiers AtClient Bidi).
Lemma encoder_apart id : req id -> id <> ke.
Proof. intros [_ M] ->. unfold ke in M. destruct w; vm_compute in M; discriminate. Qed.
Lemma encoder_typed : typed reader encoder_seen ke HFH3Control.Encoder.
Proof. split; [|now left]. unfold reader, ke. destruct w; split; vm_compute; reflexivity. Qed.
(** [enc], [deaf], [wf] and [G] are at the writer: its encoder, the streams
    that the reader has given up, what the reader's decoder stream is for
    and what has come on it.  [m] and [wi] are at the reader. *)
Record linked (enc : option encoder) (deaf : list nat) (wf : way) (m : mind) (wi : way) (S s R : nat -> bytes) (G : bytes) e x W z past fb due : Prop := {
  ln_rows : rows_ m e x W z past fb due S s R;
  ln_still : still_ m;
  ln_enc : stands room bound enc e;
  ln_deaf : forall i, In i deaf <-> In (Cancel i) past;
  ln_inst : (wi = Untyped [] /\ R ke = [] /\ ((S ke = [] /\ x = [] /\ enc = None) \/ S ke = vint 2 ++ x)) \/ exists b rest, wi = Instructions b /\ x = b ++ rest /\ R ke <> [] /\ S ke = R ke ++ rest /\ read_instruction lim b = None;
  ln_feed : (wf = Untyped [] /\ G = [] /\ past = []) \/ exists b rest, wf = Feedback b /\ G <> [] /\ G ++ rest = vint 3 ++ flat_map write_feedback (reports (m_log m)) /\ flat_map write_feedback fb = b ++ rest }.
Definition link enc deaf wf m wi S s R G := exists e x W z past fb due, linked enc deaf wf m wi S s R G e x W z past fb due.
Lemma link_ext enc deaf wf m wi S s R G S' s' R' : link enc deaf wf m wi S s R G -> (forall id, req id -> S' id = S id /\ s' id = s id /\ R' id = R id) -> S' ke = S ke -> R' ke = R ke -> link enc deaf wf m wi S' s' R' G.
Proof.
  intros (e & x & W & z & past & fb & due & [A B C D E F]) X Es Er. exists e,x,W,z,past,fb,due. constructor; auto; [|now rewrite Es, Er]. eapply rows_ext; [exact A|exact X].
Qed.
Lemma past_reports m e x W z past fb due S s R : rows_ m e x W z past fb due S s R -> reports (m_log m) = past ++ fb.
Proof. intros H. exact (go_told _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rw_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)). Qed.
(** The reader has more to tell: it comes after what is on its way. *)
Lemma feed_more m m' e x W z past fb due S s R e' x' W' z' fb' due' S' s' R' wf G : rows_ m e x W z past fb due S s R -> rows_ m' e' x' W' z' past fb' due' S' s' R' -> (exists ys, m_log m' = m_log m ++ ys) ->
  ((wf = Untyped [] /\ G = [] /\ past = []) \/ exists b rest, wf = Feedback b /\ G <> [] /\ G ++ rest = vint 3 ++ flat_map write_feedback (reports (m_log m)) /\ flat_map write_feedback fb = b ++ rest) ->
  (wf = Untyped [] /\ G = [] /\ past = []) \/ exists b rest, wf = Feedback b /\ G <> [] /\ G ++ rest = vint 3 ++ flat_map write_feedback (reports (m_log m')) /\ flat_map write_feedback fb' = b ++ rest.
Proof.
  intros H H' (ys & Ey) [A|(b & rest & A & B & C & D)]; [now left|right]. apply past_reports in H, H'. exists b,(rest ++ flat_map write_feedback (reports ys)). split; [exact A|]. split; [exact B|]. rewrite Ey, reports_app in *. split.
  - now rewrite app_assoc, C, flat_map_app, <- app_assoc.
  - rewrite H, <- app_assoc in H'. apply app_inv_head in H' as <-. now rewrite flat_map_app, D, app_assoc.
Qed.

(** *** The reader *)
Lemma still_enrolled m id dir : still_ m -> still_ (enroll m id dir).
Proof. intros St. unfold still. cbn [enroll m_lanes m_dec]. apply Forall_app. split; [exact St|]. repeat constructor. Qed.
Theorem link_enrolls enc deaf wf m wi S s R G id dir : link enc deaf wf m wi S s R G -> req id -> lane_of (m_lanes m) id = None -> (forall ps, script outs id = Some ps -> exists p, scan dir (meant ps) = Some p) ->
  link enc deaf wf (enroll m id dir) wi S s R G.
Proof. intros (e & x & W & z & past & fb & due & [A B C D E F]) Nu L Sc. exists e,x,W,z,past,fb,due. constructor; auto; [now apply rows_enroll|now apply still_enrolled]. Qed.
Theorem link_ceases enc deaf wf m wi S s R G id l : link enc deaf wf m wi S s R G -> lane_of (m_lanes m) id = Some l -> l_quit l = false -> link enc deaf wf (cease m id) wi S s R G.
Proof.
  intros (e & x & W & z & past & fb & due & [A B C D E F]) L Q. pose proof (rows_cease _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A L Q) as A'. do 7 eexists. constructor; [exact A'| | | | |]; auto.
  - unfold still in *. cbn [cease m_lanes m_dec]. unfold change. apply Forall_map. eapply Forall_impl; [|exact B]. intros l0 X. destruct (_ =? _); [reflexivity|]. now apply still_table with (m_dec m).
  - eapply feed_more; [exact A|exact A'| |exact F]. now eexists.
Qed.
Theorem link_unread enc deaf wf m wi S s R G id data z1 l : link enc deaf wf m wi S s R G -> lane_of (m_lanes m) id = Some l -> l_quit l = true -> R id ++ data ++ z1 = S id ->
  link enc deaf wf m wi S s (put_s R id (R id ++ data)) G.
Proof.
  intros (e & x & W & z & past & fb & due & [A B C D E F]) L Q Eq. exists e,x,W,(put_z z id z1),past,fb,due. destruct (lane_req _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A L) as (Nu & _ & _). constructor; auto.
  - eapply rows_unread; eauto.
  - unfold put_s. rewrite (proj2 (Nat.eqb_neq _ _)) by (intros X; exact (encoder_apart _ Nu (eq_sym X))). exact E.
Qed.
(** What a reading leaves: [m] was there before, [m1] has all that has come. *)
Definition reads enc deaf wf wi S s R G m m1 := exists m2, swept reader m1 = inl m2 /\ link enc deaf wf (counted m2) wi S s R G /\ onto m (counted m2) /\ exists ys, m_log (counted m2) = m_log m ++ ys.
Theorem link_pours enc deaf wf m wi S s R G id data z1 (fin : bool) l : link enc deaf wf m wi S s R G -> lane_of (m_lanes m) id = Some l -> l_quit l = false -> R id ++ data ++ z1 = S id -> (fin = true -> z1 = []) ->
  reads enc deaf wf wi S s (put_s R id (R id ++ data)) G m (pour m id data fin).
Proof.
  intros (e & x & W & z & past & fb & due & [A B C D E F]) L Q Eq Fi. destruct (lane_req _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A L) as (Nu & _ & _).
  pose proof (rows_pour _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ data z1 fin A Nu ltac:(congruence) Eq Fi) as A1. destruct (rows_swept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A1) as (m2 & fb' & due' & Sw & A2 & St & On & Lg). exists m2. split; [exact Sw|]. split; [|split; [|exact Lg]].
  - do 7 eexists. constructor; [exact A2|exact St|exact C|exact D| |].
    + unfold put_s. rewrite (proj2 (Nat.eqb_neq _ _)) by (intros X; exact (encoder_apart _ Nu (eq_sym X))). exact E.
    + eapply feed_more; [exact A|exact A2|exact Lg|exact F].
  - eapply onto_trans; [|exact On]. apply onto_pour. intros l0 L0. congruence.
Qed.
Theorem link_instructs enc deaf wf m wi S s R G b y rest R' : link enc deaf wf m wi S s R G -> (forall id, req id -> R' id = R id) -> R' ke <> [] -> S ke = R' ke ++ rest ->
  (wi = Instructions b \/ (wi = Untyped [] /\ b = [])) -> (R' ke = R ke ++ y \/ (R ke = [] /\ R' ke = vint 2 ++ y)) -> (wi = Untyped [] -> R' ke = vint 2 ++ y) ->
  exists m1 r, instruct (Datatypes.S (length (b ++ y))) m ke (b ++ y) = inl (m1,r) /\ reads enc deaf wf (Instructions r) S s R' G m m1.
Proof.
  intros (e & x & W & z & past & fb & due & [A B C D E F]) Er Ne Es Wi Ry Un.
  assert (X : x = (b ++ y) ++ rest).
  { destruct E as [(E1 & E2 & [(E3 & _ & _)|E3])|(b0 & r0 & E1 & E2 & E3 & E4 & _)].
    - exfalso. rewrite E3 in Es. symmetry in Es. now apply app_eq_nil in Es as [Es _].
    - destruct Wi as [Wi|[_ ->]]; [congruence|]. rewrite (Un E1), E3, <- app_assoc in Es. now apply app_inv_head in Es.
    - destruct Wi as [Wi|[Wi _]]; [|congruence]. assert (b0 = b) as -> by congruence. destruct Ry as [Ry|[Ry _]]; [|congruence]. rewrite E4, Ry, <- app_assoc in Es. apply app_inv_head in Es as ->. now rewrite E2, app_assoc. }
  subst x. assert (A0 : rows_ m e ((b ++ y) ++ rest) W z past fb due S s R') by (eapply rows_ext; [exact A|auto]). destruct (rows_instruct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A0 encoder_typed) as (m1 & r & I & A1 & L1 & N & ys & Lg).
  exists m1,r. split; [exact I|]. destruct (rows_swept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A1) as (m2 & fb' & due' & Sw & A2 & St & On & zs & Lg2). exists m2. split; [exact Sw|]. assert (Lg3 : exists us, m_log (counted m2) = m_log m ++ us) by (exists (ys ++ zs); now rewrite Lg2, Lg, app_assoc). split; [|split; [|exact Lg3]].
  - do 7 eexists. constructor; [exact A2|exact St|exact C|exact D| |].
    + right. exists r,rest. auto.
    + eapply feed_more; [exact A|exact A2|exact Lg3|exact F].
  - eapply onto_trans; [apply onto_same; exact L1|exact On].
Qed.

(** *** The writer *)
Lemma put_s_same f id v : put_s f id v id = v. Proof. unfold put_s. now rewrite Nat.eqb_refl. Qed.
Lemma put_s_other f id v j : j <> id -> put_s f id v j = f j. Proof. intros N. unfold put_s. now rewrite (proj2 (Nat.eqb_neq _ _) N). Qed.
(** The type of the encoder stream goes out. *)
Theorem link_opens deaf wf m wi S s R G : link None deaf wf m wi S s R G -> S ke = [] -> link None deaf wf m wi (put_s S ke (vint 2)) s R G.
Proof.
  intros (e & x & W & z & past & fb & due & [A B C D E F]) Es. exists e,x,W,z,past,fb,due. constructor; auto.
  - eapply rows_ext; [exact A|]. intros id Nu. rewrite put_s_other by now apply encoder_apart. auto.
  - rewrite put_s_same. destruct E as [(E1 & E2 & [(_ & E3 & _)|E3])|(b & r & _ & _ & E3 & E4 & _)].
    + left. subst x. split; [exact E1|]. split; [exact E2|]. right. now rewrite app_nil_r.
    + rewrite Es in E3. discriminate.
    + rewrite Es in E4. symmetry in E4. now apply app_eq_nil in E4 as [E4 _].
Qed.
(** The SETTINGS of the reader have come. *)
Lemma adopt_steps e x : adopt room bound = (e,x) -> exists cmds, updates (fresh room bound) cmds e /\ x = flat_map put_instruction cmds /\ Forall (fun c => read_instruction lim (put_instruction c) = Some (c,[])) cmds.
Proof.
  unfold adopt. destruct (Nat.eqb_spec room 0) as [->|N]; intros [= <- <-]; [exists []; repeat constructor|]. set (n := Nat.min room own_room). exists [SetCapacity n]. split; [|split; [cbn [flat_map]; now rewrite app_nil_r|]].
  - econstructor; [|constructor]. split; [cbn; lia|]. eexists. split; [cbn [apply_instruction fresh dynamic start maximum]; rewrite (proj2 (Nat.leb_le _ _)) by apply Nat.le_min_l; reflexivity|]. split; [|reflexivity]. intros i _ L. cbn in L. lia.
  - constructor; [|constructor]. rewrite <- (app_nil_r (put_instruction _)). apply instruction_back. unfold small, n, own_room. lia.
Qed.
Lemma link_spread m e e' x W z past fb due S s R cmds S' (enc : option encoder) wi : rows_ m e x W z past fb due S s R -> updates e cmds e' -> Forall (fun c => read_instruction lim (put_instruction c) = Some (c,[])) cmds ->
  ((wi = Untyped [] /\ R ke = [] /\ ((S ke = [] /\ x = [] /\ enc = None) \/ S ke = vint 2 ++ x)) \/ exists b rest, wi = Instructions b /\ x = b ++ rest /\ R ke <> [] /\ S ke = R ke ++ rest /\ read_instruction lim b = None) -> S ke <> [] ->
  (forall id, req id -> S' id = S id) -> S' ke = S ke ++ flat_map put_instruction cmds -> let x' := x ++ flat_map put_instruction cmds in
  rows_ m e' x' W z past fb due S' s R /\ forall (enc' : option encoder), (wi = Untyped [] /\ R ke = [] /\ ((S' ke = [] /\ x' = [] /\ enc' = None) \/ S' ke = vint 2 ++ x')) \/ exists b rest, wi = Instructions b /\ x' = b ++ rest /\ R ke <> [] /\ S' ke = R ke ++ rest /\ read_instruction lim b = None.
Proof.
  intros A U F E Ne So Sk x'. split.
  - eapply rows_ext; [eapply rows_updates; eassumption|]. intros id Nu. auto.
  - intros enc'. rewrite Sk. destruct E as [(E1 & E2 & [(E3 & _)|E3])|(b & r & E1 & E2 & E3 & E4 & E5)]; [contradiction|left; split; [exact E1|]; split; [exact E2|]; right; now rewrite E3, <- app_assoc|].
    right. exists b,(r ++ flat_map put_instruction cmds). subst x x'. rewrite E4, <- !app_assoc. auto.
Qed.
Theorem link_adopts deaf wf m wi S s R G e x : link None deaf wf m wi S s R G -> S ke <> [] -> adopt room bound = (e,x) -> link (Some e) deaf wf m wi (put_s S ke (S ke ++ x)) s R G.
Proof.
  intros (e0 & x0 & W & z & past & fb & due & [A B C D E F]) Ne Ad. destruct (adopt_steps _ _ Ad) as (cmds & U & -> & Fc). cbn [stands] in C. subst e0.
  destruct (link_spread _ _ _ _ _ _ _ _ _ _ _ _ _ (put_s S ke (S ke ++ flat_map put_instruction cmds)) _ _ A U Fc E Ne) as [A' E']; [intros id Nu; apply put_s_other; now apply encoder_apart|apply put_s_same|].
  do 7 eexists. constructor; [exact A'|exact B|reflexivity|exact D|apply E'|exact F].
Qed.
(** Acknowledgments and the streams given up. *)
Lemma hears_all m S s R : forall fuel (enc : option encoder) deaf y e x W z past fb due tail, length y < fuel ->
  rows_ m e x W z past fb due S s R -> stands room bound enc e -> (forall i, In i deaf <-> In (Cancel i) past) -> flat_map write_feedback fb = y ++ tail ->
  exists ep deaf' y' e' past' fb', hear fuel (match enc with Some e => e | None => fresh 0 0 end) deaf y = Some (ep,deaf',y') /\ rows_ m e' x W z past' fb' due S s R /\ stands room bound (match enc with Some _ => Some ep | None => None end) e' /\
    (forall i, In i deaf' <-> In (Cancel i) past') /\ flat_map write_feedback fb' = y' ++ tail.
Proof.
  induction fuel as [|n IH]; intros enc deaf y e x W z past fb due tail L A C D E; [lia|]. cbn [hear]. pose proof (feedback_next y tail fb (eq_sym E)) as X. destruct (read_feedback HFHpackWire.unlimited y) as [[f r]|] eqn:R1.
  - destruct X as (fb1 & -> & E1). destruct (rows_hears _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A) as (e' & Re & A'). apply feedback_shorter in R1.
    assert (X : exists ep, respond (match enc with Some e => e | None => fresh 0 0 end) f = Some ep /\ stands room bound (match enc with Some _ => Some ep | None => None end) e' /\ ep = match (match enc with Some _ => Some ep | None => None end) with Some e => e | None => fresh 0 0 end).
    { destruct enc as [e1|]; cbn [stands] in *; [subst e1; exists e'; auto|]. subst e. destruct (fresh_responds _ _ _ _ Re) as [-> Z]. exists (fresh 0 0). auto. }
    destruct X as (ep & Rp & C' & Ep). rewrite Rp, Ep.
    destruct (IH (match enc with Some _ => Some ep | None => None end) (match f with Cancel i => i :: deaf | _ => deaf end) r e' x W z (past ++ [f]) fb1 due tail ltac:(lia) A' C') as (ep2 & deaf' & y' & e2 & past' & fb' & H1 & H2 & H3 & H4 & H5); [|now symmetry|].
    + intros i. rewrite in_app_iff, <- D. destruct f as [j|j|j]; cbn [In]; split; intros H; try (intuition congruence).
    + exists ep2,deaf',y',e2,past',fb'. split; [exact H1|]. split; [exact H2|]. split; [now destruct enc|auto].
  - do 6 eexists. split; [reflexivity|]. split; [exact A|]. split; [now destruct enc|]. split; [exact D|exact E].
Qed.
Theorem link_hears enc deaf wf m wi S s R G b y rest G' : link enc deaf wf m wi S s R G -> G' <> [] -> G' ++ rest = vint 3 ++ flat_map write_feedback (reports (m_log m)) ->
  (wf = Feedback b \/ (wf = Untyped [] /\ b = [])) -> (wf = Untyped [] -> G' = vint 3 ++ y) -> (wf <> Untyped [] -> G' = G ++ y) ->
  exists ep deaf' r, hear (Datatypes.S (length (b ++ y))) (match enc with Some e => e | None => fresh 0 0 end) deaf (b ++ y) = Some (ep,deaf',r) /\ link (match enc with Some _ => Some ep | None => None end) deaf' (Feedback r) m wi S s R G'.
Proof.
  intros (e & x & W & z & past & fb & due & [A B C D E F]) Ne Eg Wf Un Fe. pose proof (past_reports _ _ _ _ _ _ _ _ _ _ _ A) as Pr.
  assert (X : flat_map write_feedback fb = (b ++ y) ++ rest).
  { destruct F as [(F1 & F2 & F3)|(b0 & r0 & F1 & F2 & F3 & F4)].
    - destruct Wf as [Wf|[_ ->]]; [congruence|]. rewrite (Un F1), <- app_assoc in Eg. apply app_inv_head in Eg. cbn [app]; now rewrite Eg, Pr, F3.
    - destruct Wf as [Wf|[Wf _]]; [|congruence]. assert (b0 = b) as -> by congruence. rewrite Fe in Eg by congruence. rewrite <- F3, <- app_assoc in Eg. apply app_inv_head in Eg as <-. now rewrite F4, app_assoc. }
  destruct (hears_all m S s R (Datatypes.S (length (b ++ y))) enc deaf (b ++ y) e x W z past fb due rest (Nat.lt_succ_diag_r _) A C D X) as (ep & deaf' & y' & e' & past' & fb' & H1 & H2 & H3 & H4 & H5).
  exists ep,deaf',y'. split; [exact H1|]. do 7 eexists. constructor; [exact H2|exact B|exact H3|exact H4| |right; exists y',rest; auto].
  destruct E as [(E1 & E2 & [(E3 & E4 & ->)|E3])|E]; [left; auto 6|left; auto 6|right; exact E].
Qed.

(** A message goes out. *)
Lemma sized_small f : sized f = true -> read_instruction lim (put_instruction (Insert f)) = Some (Insert f,[]).
Proof. destruct f as [n v]. unfold sized. cbn [fst snd]. rewrite andb_true_iff, !Nat.ltb_lt. unfold vlimit. intros [A B]. rewrite <- (app_nil_r (put_instruction _)). apply instruction_back. unfold small. lia. Qed.
Lemma retold_message fs b : fits fs = true -> flat_map retell (meant (message_parts fs b)) = written (message_parts fs b).
Proof.
  intros F. unfold fits in F. apply andb_true_iff in F as [_ F]. apply Nat.ltb_lt in F.
  unfold meant, message_parts, written. cbn [map flat_map part_event retell put_part]. rewrite long_short by exact F. f_equal.
  pose proof (chop_short (length b) b (le_n _)) as C. change (chop (length b) b) with (pieces b) in C. induction (pieces b) as [|p l IH]; [reflexivity|].
  inversion C as [|? ? [_ L] C']; subst. cbn [map flat_map part_event retell put_part]. now rewrite IH, long_short.
Qed.
Lemma retold_none W : retold W = [] -> W = [].
Proof. destruct W as [|[sec fs|b] W]; [auto|..]; unfold retold; cbn [map said flat_map retell]; unfold long_frame, vint; cbn; discriminate. Qed.
Lemma cells_raw sec fs b : flat_map (raw room) (cells sec fs b) = put_frame 1 (block_in room sec) ++ put_content b.
Proof. unfold cells. cbn [flat_map raw]. f_equal. unfold put_content. induction (pieces b) as [|p l IH]; [reflexivity|]. cbn [map flat_map raw]. now rewrite IH. Qed.
Lemma cells_retold sec fs b : fits fs = true -> retold (cells sec fs b) = written (message_parts fs b).
Proof. intros F. rewrite <- retold_message by exact F. unfold retold, cells, meant, message_parts. cbn [map said part_event]. now rewrite !map_map. Qed.
Lemma plain_written id fs : fits fs = true -> written_section room id (plain_section id fs).
Proof.
  intros F. unfold fits in F. apply andb_true_iff in F as [Z L]. apply Nat.ltb_lt in L. constructor; [reflexivity| |reflexivity| |exact L].
  - unfold needed, refs. cbn [plain_section HFQpackSection.base lines]. now rewrite plain_none.
  - apply Forall_map, Forall_forall. intros f I. rewrite forallb_forall in Z. now apply plain_tame, Z.
Qed.
Lemma plain_emits e id fs : encoder_ok e -> emit e (plain_section id fs) fs e.
Proof.
  intros (_ & _ & _ & Bd). split; [unfold needed, refs; cbn [plain_section ric HFQpackSection.base lines]; now rewrite plain_none|]. split; [apply plain_says|]. split; [exact Bd|]. now destruct e.
Qed.
Theorem link_emits enc deaf wf m wi S s R G id fs b y : link enc deaf wf m wi S s R G -> req id -> s id = [] -> script outs id = Some (message_parts fs b) -> fits fs = true -> S ke <> [] ->
  (forall l, lane_of (m_lanes m) id = Some l -> l_quit l = false -> l_fin l = false) -> y_enc y = enc -> y_deaf y = deaf -> c_server (y_base y) = w ->
  exists enc' out, write1 y (H3Send id (written (message_parts fs b)) true) = (set_enc y enc',out) /\ link enc' deaf wf m wi (fun j => S j ++ sent out j) (put_s s id (written (message_parts fs b))) R G /\
    (exists front back, out = front ++ [H3Send id back true] /\ back <> [] /\ (front = [] \/ exists c, front = [H3Send ke c false])).
Proof.
  intros Lk Nu S0 P Ft Ne Nf Ey Dy Sv. pose proof Lk as (e & x & W & z & past & fb & due & [A B C D E F]). pose proof (go_joined _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rw_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A)) as J.
  pose proof (jn_ok _ _ _ _ _ _ _ J) as Ok. destruct (jn_max _ _ _ _ _ _ _ J) as [Mx Lt].
  assert (W0 : W id = []) by (apply retold_none; rewrite <- (proj2 (rw_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ Nu)); exact S0).
  assert (Wr : written (message_parts fs b) = put_frame 1 (block_of fs) ++ put_content b) by exact (proj1 (message_written fs b)).
  assert (N1 : id <> my_decoder w /\ id <> my_control w) by (destruct (control_apart w _ Nu); auto). pose proof (encoder_apart _ Nu) as N2.
  assert (Un : forall enc0 out, write1 y (H3Send id (written (message_parts fs b)) true) = (y,out) -> out = [H3Send id (written (message_parts fs b)) true] -> enc0 = y_enc y ->
    exists enc' out', (y,out) = (set_enc y enc',out') /\ link enc' deaf wf m wi (fun j => S j ++ sent out' j) (put_s s id (written (message_parts fs b))) R G /\
    (exists front back, out' = front ++ [H3Send id back true] /\ back <> [] /\ (front = [] \/ exists c, front = [H3Send ke c false]))).
  { intros enc0 out _ -> ->. exists (y_enc y),[H3Send id (written (message_parts fs b)) true]. split; [f_equal; now destruct y|]. split.
    - destruct (rows_emits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Nu W0 P (plain_emits e id fs Ok) (plain_written id fs Ft) Nf (fun _ => eq_refl)) as (due' & A').
      do 7 eexists. rewrite Ey. constructor; [|exact B|exact C|exact D| |exact F].
      + eapply rows_ext; [exact A'|]. intros j Nj. unfold put_s. unfold sent. cbn [flat_map sent1]. rewrite app_nil_r. rewrite cells_raw, cells_retold, Wr by exact Ft. rewrite (Nat.eqb_sym id j), S0. destruct (Nat.eqb_spec j id) as [->|_]; [auto|]. now rewrite app_nil_r.
      + replace (S ke ++ sent [H3Send id (written (message_parts fs b)) true] ke) with (S ke); [exact E|]. unfold sent. cbn [flat_map sent1]. now rewrite (proj2 (Nat.eqb_neq _ _) N2), app_nil_r.
    - exists [],(written (message_parts fs b)). split; [reflexivity|]. split; [rewrite Wr; unfold put_frame, vint; discriminate|now left]. }
  assert (W1 : write1 y (H3Send id (written (message_parts fs b)) true) = match y_enc y with Some e => if existsb (Nat.eqb id) (y_deaf y) then (y,[H3Send id (written (message_parts fs b)) true]) else press_out y e id (written (message_parts fs b)) true | None => (y,[H3Send id (written (message_parts fs b)) true]) end).
  { unfold write1. rewrite Sv, (proj2 (Nat.eqb_neq _ _) (proj1 N1)), (proj2 (Nat.eqb_neq _ _) (proj2 N1)). reflexivity. }
  destruct enc as [e1|]; [|rewrite W1, Ey in *; now apply (Un None)]. cbn [stands] in C. subst e1. rewrite Ey, Dy in W1. destruct (existsb (Nat.eqb id) deaf) eqn:Df; [rewrite W1 in *; now apply (Un (Some e))|]. clear Un.
  assert (Nc : ~ In (Cancel id) past) by (rewrite <- D; intros I; assert (existsb (Nat.eqb id) deaf = true) by (apply existsb_exists; exists id; split; [exact I|apply Nat.eqb_refl]); congruence).
  assert (Po : press_out y e id (written (message_parts fs b)) true = let '(e',cmds,s0) := press e id fs in (set_enc y (Some e'),match cmds with [] => [] | _ => [H3Send ke (flat_map put_instruction cmds) false] end ++ [H3Send id (put_frame 1 (block_in room s0) ++ put_content b) true])).
  { unfold press_out. rewrite Wr. assert (L : length (block_of fs) < vlimit) by (unfold fits in Ft; apply andb_true_iff in Ft as [_ L]; now apply Nat.ltb_lt). rewrite (headers_back Open _ (put_content b) L).
    unfold decompress. rewrite (RefH3Support.section_back _ id fs Ft), any_decoded, Ft, Mx, Sv. reflexivity. }
  rewrite W1, Po. destruct (press e id fs) as [[e' cmds] sec] eqn:Pe. destruct (press_right _ _ _ _ _ _ Ok Ft Pe) as (e1 & U & Em & Ws & Fc). rewrite Mx in Ws.
  assert (Fc' : Forall (fun c => read_instruction lim (put_instruction c) = Some (c,[])) cmds) by (eapply Forall_impl; [|exact Fc]; intros c (f & -> & I); apply sized_small; unfold fits in Ft; apply andb_true_iff in Ft as [Z _]; rewrite forallb_forall in Z; auto).
  set (S1 := put_s S ke (S ke ++ flat_map put_instruction cmds)).
  destruct (link_spread _ _ _ _ _ _ _ _ _ _ _ _ _ S1 _ _ A U Fc' E Ne) as [A1 E1]; [intros j Nj; unfold S1; apply put_s_other; now apply encoder_apart|unfold S1; apply put_s_same|].
  destruct (rows_emits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A1 Nu W0 P Em Ws Nf (fun I => match Nc I with end)) as (due' & A').
  set (front := match cmds with [] => [] | _ => [H3Send ke (flat_map put_instruction cmds) false] end). set (back := put_frame 1 (block_in room sec) ++ put_content b).
  assert (Sf : forall j, sent front j = if j =? ke then flat_map put_instruction cmds else []).
  { intros j. unfold front. destruct cmds; [now destruct (_ =? _)|]. unfold sent. cbn [flat_map sent1]. rewrite app_nil_r, (Nat.eqb_sym ke j). reflexivity. }
  exists (Some e'),(front ++ [H3Send id back true]). split; [reflexivity|]. split.
  - do 7 eexists. constructor; [|exact B|reflexivity|exact D| |exact F].
    + eapply rows_ext; [exact A'|]. intros j Nj. rewrite sent_app, Sf, (proj2 (Nat.eqb_neq _ _) (encoder_apart _ Nj)). unfold sent. cbn [flat_map sent1 app]. rewrite app_nil_r, (Nat.eqb_sym id j), cells_raw, cells_retold by exact Ft. fold back. unfold put_s, S1. rewrite S0.
      destruct (Nat.eqb_spec j id) as [->|_]; [rewrite put_s_other by exact N2; auto|rewrite app_nil_r, put_s_other by (now apply encoder_apart); auto].
    + replace (S ke ++ sent (front ++ [H3Send id back true]) ke) with (S1 ke); [apply E1|]. rewrite sent_app, Sf, Nat.eqb_refl. unfold sent. cbn [flat_map sent1]. rewrite (proj2 (Nat.eqb_neq _ _) N2). cbn [app]. rewrite app_nil_r. unfold S1. apply put_s_same.
  - exists front,back. split; [reflexivity|]. split; [unfold back, put_frame, vint; discriminate|]. unfold front. destruct cmds; [now left|right; eauto].
Qed.
End Link.
