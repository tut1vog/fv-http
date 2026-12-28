(** What a program of [RefH3Dynamic] does after its controller has had the
    events: it opens and gives up streams as the controller does
    ([follow_right]), and it writes what the controller writes
    ([writes_right]).  Both wires stay together. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide RefH3Life RefH3Press RefH3Joint RefH3Dynamic RefH3Follow RefH3Link RefH3Whole RefH3Inlet.
Import ListNotations.

(** ** Streams of the controller *)
Section Follow.
Variables (r : bool) (room wait room' wait' : nat) (theirs : list (list part)) (yp : dyn3) (A A' : list action3) (E E' : list event3) (Gp : bytes).
Definition reading y := side_in r room wait E E' y /\ way_over (negb r) room' wait' room wait theirs yp y A A' E E' Gp.
Lemma enroll_reading y id dir : reading y -> req id -> lane_of (m_lanes (y_in y)) id = None -> (forall ps, script theirs id = Some ps -> exists s, scan dir (meant ps) = Some s) -> reading (set_in y (enroll (y_in y) id dir)).
Proof.
  intros [[A1 A2 A3 A4 A5 A6 A7 A8 A9] [B1 B2 B3 B4 B5]] Nu L Sc.
  assert (Lk : forall j, lane_of (m_lanes (enroll (y_in y) id dir)) j = if j =? id then Some (new_lane id dir) else lane_of (m_lanes (y_in y)) j).
  { intros j. cbn [enroll m_lanes]. rewrite lane_app. unfold lane_of at 2. cbn [find new_lane l_id]. rewrite (Nat.eqb_sym id j). destruct (Nat.eqb_spec j id) as [->|_]; [now rewrite L|]. now destruct (lane_of _ j). }
  split; constructor; auto; cbn [set_in y_in y_ways].
  - intros j. rewrite A4, Lk. destruct (Nat.eqb_spec j id) as [->|_]; [|reflexivity]. rewrite L. split; intros (l & X & Y); [discriminate|]. injection X as <-. discriminate.
  - intros j F. rewrite Lk. destruct (Nat.eqb_spec j id) as [->|_]; [|auto]. destruct (A5 _ F) as (l & X & _). congruence.
  - intros j l. rewrite Lk. destruct (_ =? _); [intros [= <-]; discriminate|apply A6].
  - now apply link_enrolls.
  - intros j Nj. rewrite (B4 _ Nj). unfold told. rewrite Lk. destruct (Nat.eqb_spec j id) as [->|_]; [now rewrite L|reflexivity].
Qed.
Lemma cease_reading y id l : reading y -> lane_of (m_lanes (y_in y)) id = Some l -> l_quit l = false -> reading (set_in y (cease (y_in y) id)).
Proof.
  intros [[A1 A2 A3 A4 A5 A6 A7 A8 A9] [B1 B2 B3 B4 B5]] L Q.
  assert (Lk : forall j, lane_of (m_lanes (cease (y_in y) id)) j = if j =? id then Some (RefH3Mind.left l) else lane_of (m_lanes (y_in y)) j).
  { intros j. cbn [cease m_lanes]. rewrite change_lookup by reflexivity. destruct (Nat.eqb_spec j id) as [->|_]; [now rewrite L|reflexivity]. }
  split; constructor; auto; cbn [set_in y_in y_ways].
  - intros j. rewrite A4, Lk. destruct (Nat.eqb_spec j id) as [->|_]; [|reflexivity]. rewrite L. split; intros (l0 & [= <-] & Y); eexists; (split; [reflexivity|]); exact Y.
  - intros j F. rewrite Lk. destruct (Nat.eqb_spec j id) as [->|_]; [|auto]. eexists. split; [reflexivity|]. unfold spent. cbn. apply orb_true_r.
  - intros j l0. rewrite Lk. destruct (Nat.eqb_spec j id) as [->|_]; [|apply A6]. intros [= <-]. cbn. now apply A6.
  - now apply link_ceases with l.
  - intros j Nj. rewrite (B4 _ Nj). unfold told. rewrite Lk. destruct (Nat.eqb_spec j id) as [->|_]; [now rewrite L|reflexivity].
Qed.
Definition gone_in m j := exists l, lane_of (m_lanes m) j = Some l /\ l_quit l = true.
Definition has_in m j := lane_of (m_lanes m) j <> None.
Lemma follow1_right y l : reading y -> req (l_id l) -> (forall ps, script theirs (l_id l) = Some ps -> exists s, scan (l_dir l) (meant ps) = Some s) ->
  let m := follow1 (y_in y) l in reading (set_in y m) /\ (exists ys, m_log m = m_log (y_in y) ++ ys) /\ has_in m (l_id l) /\ (l_quit l = true -> gone_in m (l_id l)) /\
    (forall j, has_in (y_in y) j -> has_in m j) /\ (forall j, gone_in (y_in y) j -> gone_in m j) /\ (forall j, gone_in m j -> gone_in (y_in y) j \/ (j = l_id l /\ l_quit l = true)).
Proof.
  intros R Nu Sc. set (id := l_id l) in *.
  assert (C : forall y0 l', reading y0 -> lane_of (m_lanes (y_in y0)) id = Some l' -> let m := if l_quit l && negb (l_quit l') then cease (y_in y0) id else y_in y0 in
    reading (set_in y0 m) /\ (exists ys, m_log m = m_log (y_in y0) ++ ys) /\ has_in m id /\ (l_quit l = true -> gone_in m id) /\ (forall j, has_in (y_in y0) j -> has_in m j) /\ (forall j, gone_in (y_in y0) j -> gone_in m j) /\ (forall j, gone_in m j -> gone_in (y_in y0) j \/ (j = id /\ l_quit l = true))).
  { intros y0 l' R0 L'. destruct (l_quit l) eqn:Q, (l_quit l') eqn:Q'; cbn [andb negb]; cbv zeta.
    2: { pose proof (cease_reading _ _ _ R0 L' Q') as R1. assert (Lk : forall j, lane_of (m_lanes (cease (y_in y0) id)) j = if j =? id then Some (RefH3Mind.left l') else lane_of (m_lanes (y_in y0)) j).
      { intros j. cbn [cease m_lanes]. rewrite change_lookup by reflexivity. destruct (Nat.eqb_spec j id) as [->|_]; [now rewrite L'|reflexivity]. }
      split; [exact R1|]. split; [eexists; reflexivity|]. unfold has_in, gone_in. split; [rewrite Lk, Nat.eqb_refl; discriminate|]. split; [intros _; rewrite Lk, Nat.eqb_refl; eauto|].
      split; [intros j; rewrite Lk; destruct (_ =? _); [discriminate|auto]|]. split; [intros j; rewrite Lk; destruct (_ =? _); [eauto|auto]|]. intros j. rewrite Lk. destruct (Nat.eqb_spec j id) as [->|_]; [auto|now left]. }
    all: split; [destruct y0; exact R0|]; split; [exists []; now rewrite app_nil_r|]; unfold has_in, gone_in; split; [congruence|]; split; [first [intros _; eauto; fail|discriminate]|]; auto. }
  unfold follow1. fold id. destruct (lane_of (m_lanes (y_in y)) id) as [l'|] eqn:L.
  - rewrite L. exact (C y l' R L).
  - pose proof (enroll_reading _ _ (l_dir l) R Nu L Sc) as R1. assert (Lk : forall j, lane_of (m_lanes (enroll (y_in y) id (l_dir l))) j = if j =? id then Some (new_lane id (l_dir l)) else lane_of (m_lanes (y_in y)) j).
    { intros j. cbn [enroll m_lanes]. rewrite lane_app. unfold lane_of at 2. cbn [find new_lane l_id]. rewrite (Nat.eqb_sym id j). destruct (Nat.eqb_spec j id) as [->|_]; [now rewrite L|]. now destruct (lane_of _ j). }
    assert (L1 : lane_of (m_lanes (enroll (y_in y) id (l_dir l))) id = Some (new_lane id (l_dir l))) by now rewrite Lk, Nat.eqb_refl. rewrite L1. destruct (C _ _ R1 L1) as (D1 & D2 & D3 & D4 & D5 & D6 & D7). cbn [set_in y_in] in *. cbv zeta.
    split; [exact D1|]. split; [exact D2|]. split; [exact D3|]. split; [exact D4|]. split; [|split].
    + intros j H. apply D5. unfold has_in in *. rewrite Lk. destruct (_ =? _); [discriminate|exact H].
    + intros j (l0 & X & Y). apply D6. exists l0. split; [|exact Y]. rewrite Lk. destruct (Nat.eqb_spec j id) as [->|_]; [congruence|exact X].
    + intros j H. destruct (D7 _ H) as [(l0 & X & Y)|X]; [|now right]. rewrite Lk in X. destruct (_ =? _); [injection X as <-; discriminate|left; now exists l0].
Qed.
Theorem follow_right ls : forall y, reading y -> (forall l, In l ls -> req (l_id l) /\ forall ps, script theirs (l_id l) = Some ps -> exists s, scan (l_dir l) (meant ps) = Some s) ->
  let m := follow (y_in y) ls in reading (set_in y m) /\ (exists ys, m_log m = m_log (y_in y) ++ ys) /\ (forall l, In l ls -> has_in m (l_id l) /\ (l_quit l = true -> gone_in m (l_id l))) /\
    (forall j, has_in (y_in y) j -> has_in m j) /\ (forall j, gone_in (y_in y) j -> gone_in m j) /\ (forall j, gone_in m j -> gone_in (y_in y) j \/ exists l, In l ls /\ j = l_id l /\ l_quit l = true).
Proof.
  induction ls as [|l ls IH]; intros y R H; cbv zeta.
  - cbn [follow fold_left]. split; [destruct y; exact R|]. split; [exists []; now rewrite app_nil_r|]. split; [intros ? []|]. auto.
  - destruct (H l (or_introl eq_refl)) as [Nu Sc]. destruct (follow1_right y l R Nu Sc) as (A1 & (ys & A2) & A3 & A4 & A5 & A6 & A7). destruct (IH (set_in y (follow1 (y_in y) l)) A1 (fun l0 I => H l0 (or_intror I))) as (B1 & (zs & B2) & B3 & B4 & B5 & B6). cbn [set_in y_in] in *.
    change (follow (y_in y) (l :: ls)) with (follow (follow1 (y_in y) l) ls). split; [exact B1|]. split; [exists (ys ++ zs); now rewrite B2, A2, app_assoc|]. split; [|split; [auto|split; [auto|]]].
    + intros l0 [<-|I]; [split; auto|now apply B3].
    + intros j G. destruct (B6 _ G) as [G1|(l0 & I & X)]; [|right; exists l0; split; [now right|exact X]]. destruct (A7 _ G1) as [G2|(-> & Q)]; [now left|right; exists l; split; [now left|auto]].
Qed.
End Follow.

(** ** Writes of the controller *)
Lemma sent_none A id a : sent [a] id = [] -> sent (A ++ [a]) id = sent A id. Proof. intros H. rewrite sent_app, H. apply app_nil_r. Qed.
Lemma ended_snoc A a id : ended_by (A ++ [a]) id <-> ended_by A id \/ exists b, a = H3Send id b true.
Proof. unfold ended_by. split; [intros (b & I); apply in_app_or in I as [I|[I|[]]]; eauto|intros [(b & I)|(b & ->)]; exists b; apply in_or_app; [now left|right; now left]]. Qed.
Section Writes.
Variables (r : bool) (room wait room' wait' : nat) (mine_ : list (list part)) (yp : dyn3) (Ep Ep' : list event3) (G : bytes).
Hypothesis Mine : forall id ps, script mine_ id = Some ps -> exists fs b, ps = message_parts fs b /\ fits fs = true.
Hypothesis Heard_out : forall id l, lane_of (m_lanes (y_in yp)) id = Some l -> l_fin l = true -> finned Ep id.
(** Everything but the encoder stays. *)
Definition same_but_enc y y' := y' = set_enc y (y_enc y') /\ (y_enc y = None -> y_enc y' = None).
Lemma same_enc_refl y : same_but_enc y y. Proof. split; [now destruct y|auto]. Qed.
Lemma same_enc_trans a b c : same_but_enc a b -> same_but_enc b c -> same_but_enc a c.
Proof. intros [A1 A2] [B1 B2]. split; [rewrite B1, A1; reflexivity|auto]. Qed.
Definition writing y A A' := way_over r room wait room' wait' mine_ y yp A A' Ep Ep' G /\ side_out r A A'.
Lemma writing_more y A A' a : writing y A A' -> sendless a -> writing y (A ++ [a]) (A' ++ [a]).
Proof.
  intros [[B1 B2 B3 B4 B5] [C1 C2 C3 C4]] N. assert (Sn : forall X id, sent (X ++ [a]) id = sent X id) by (intros X id; apply sent_none; now destruct a).
  assert (En : forall X id, ended_by (X ++ [a]) id <-> ended_by X id) by (intros X id; rewrite ended_snoc; split; [intros [H|(b & ->)]; [exact H|destruct N]|auto]).
  split; constructor; auto; try (intros; rewrite ?Sn, ?En in *; eauto; fail).
  - eapply link_ext; [exact B1| | |]; try reflexivity; [intros; repeat split; apply Sn|apply Sn].
  - intros x Sx. now rewrite !snoc_in, C1.
  - intros id b fin I Nu. apply snoc_in in I as [I| ->]; [eauto|destruct N].
Qed.
Lemma mirrored_drop y A A' b : writing y A A' -> writing y A (A' ++ [H3Send (my_decoder r) b false]).
Proof.
  intros [[B1 B2 B3 B4 B5] [C1 C2 C3 C4]]. assert (Sn : forall id, id <> my_decoder r -> sent (A' ++ [H3Send (my_decoder r) b false]) id = sent A' id) by (intros id N; apply sent_none; unfold sent; cbn [flat_map sent1]; now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence).
  split; constructor; auto.
  - eapply link_ext; [exact B1| | |]; try reflexivity. intros id Nu. split; [reflexivity|]. split; [|reflexivity]. apply Sn, apart, Nu.
  - rewrite Sn; [exact B2|apply uni_apart].
  - intros x Sx. rewrite snoc_in, C1 by exact Sx. split; [auto|intros [X|<-]; [exact X|destruct Sx]].
  - intros id. rewrite ended_snoc, C2. split; [auto|intros [X|(c & [=])]; exact X].
  - intros id c fin I Nu. apply snoc_in in I as [I|[= <- _ _]]; [eauto|]. now destruct (apart r _ Nu) as (_ & X & _).
Qed.
Theorem write1_right y A A' a rest : c_server (y_base y) = r -> writing y A A' -> sent A (my_encoder r) <> [] -> sent A (my_control r) <> [] -> shaped r a -> utters r mine_ (A' ++ a :: rest) -> orderly (A' ++ a :: rest) ->
  (forall id x f, In (H3Send id x f) (A' ++ a :: rest) -> req id -> f = true) ->
  exists y' out, write1 y a = (y',out) /\ same_but_enc y y' /\ writing y' (A ++ out) (A' ++ [a]) /\ sent out (my_decoder r) = [].
Proof.
  intros Sv W On Oc Sh Ut Or Wh. destruct (uni_apart r) as (U1 & U2 & U3).
  assert (Pass : sendless a -> write1 y a = (y,[a]) -> exists y' out, write1 y a = (y',out) /\ same_but_enc y y' /\ writing y' (A ++ out) (A' ++ [a]) /\ sent out (my_decoder r) = []).
  { intros N E. exists y,[a]. split; [exact E|]. split; [apply same_enc_refl|]. split; [now apply writing_more|]. now destruct a. }
  destruct a as [id b fin|id code|id code|rs|code]; try (now apply Pass). clear Pass. destruct Sh as [->|[(-> & ->)|(-> & -> & Nh)]].
  - (* a message *)
    destruct (ut_ends _ _ _ Ut id b) as (ps0 & P0 & _); [apply in_or_app; right; now left|]. destruct (script_request _ _ _ P0) as (Nu & _). clear ps0 P0.
    destruct (whole_sends _ _ _ _ _ _ _ Ut Or Nu (fun x f I => Wh id x f I Nu)) as (_ & S0 & Na & ps & P & ->). destruct (Mine _ _ P) as (fs & b & -> & Ft). pose proof W as [[B1 B2 B3 B4 B5] [C1 C2 C3 C4]].
    destruct (link_emits _ _ _ _ _ _ _ _ _ _ _ _ _ id fs b y B1 Nu S0 P Ft On) as (enc' & out & E & Lk & front & back & Eo & Nb & Fr); try reflexivity; [|exact Sv|].
    { intros l L Q. destruct (l_fin l) eqn:F; [|reflexivity]. exfalso. destruct (proj1 (C2 id) (B5 _ (Heard_out _ _ L F))) as (x & I). exact (Na _ _ I). }
    destruct (apart r _ Nu) as (N1 & N2 & N3).
    assert (So : forall j, j <> id -> j <> my_encoder r -> sent out j = []) by (intros j X1 X2; rewrite Eo, sent_app; unfold sent at 2; cbn [flat_map sent1]; rewrite (proj2 (Nat.eqb_neq _ _)) by congruence; destruct Fr as [->|(c & ->)]; [reflexivity|]; unfold sent; cbn [flat_map sent1]; change (RefH3Link.ke r) with (my_encoder r); rewrite (proj2 (Nat.eqb_neq _ _)) by congruence; reflexivity).
    exists (set_enc y enc'),out. split; [exact E|]. split; [|split; [|apply So; congruence]].
    + split; [reflexivity|]. cbn [set_enc y_enc]. intros Z. clear - E Z Sv N1 N2. unfold write1 in E. rewrite Sv, (proj2 (Nat.eqb_neq _ _) N2), (proj2 (Nat.eqb_neq _ _) N1), Z in E. injection E as E _. apply (f_equal y_enc) in E. cbn in E. congruence.
    + split; constructor; cbn [set_enc y_enc y_deaf y_ways]; auto.
      * eapply link_ext; [exact Lk| | |reflexivity].
        -- intros j Nj. rewrite !sent_app. split; [reflexivity|]. split; [|reflexivity]. unfold put_s, sent. cbn [flat_map sent1]. rewrite (Nat.eqb_sym id j). destruct (Nat.eqb_spec j id) as [->|_]; [|now rewrite app_nil_r]. fold (sent A' id). now rewrite S0, app_nil_r.
        -- apply sent_app.
      * rewrite !sent_app, (So (my_control r)) by congruence. unfold sent at 3. cbn [flat_map sent1]. rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. now rewrite !app_nil_r.
      * intros j F. destruct (B5 _ F) as (x & I). exists x. apply in_or_app. now left.
      * intros x Sx. rewrite snoc_in, in_app_iff, (C1 _ Sx). split; (intros [X|X]; [now left|exfalso]); [rewrite Eo in X; apply in_app_or in X as [X|[<-|[]]]; [destruct Fr as [->|(c & ->)]; [destruct X|destruct X as [<-|[]]; exact Sx]|exact Sx]|subst x; exact Sx].
      * intros j. rewrite ended_snoc, <- C2, Eo, app_assoc, ended_snoc. assert (X : ended_by (A ++ front) j <-> ended_by A j).
        { unfold ended_by. split; [intros (x & I); apply in_app_or in I as [I|I]; [eauto|destruct Fr as [->|(c & ->)]; [destruct I|destruct I as [I|[]]; discriminate]]|intros (x & I); exists x; apply in_or_app; now left]. }
        rewrite X. split; (intros [Y|(x & Y)]; [now left|right; injection Y as -> _; eauto]).
      * intros j x f I Nj. apply (Wh j x f); [|exact Nj]. apply in_app_or in I as [I|[I|[]]]; apply in_or_app; [now left|right; now left].
      * intros j X. rewrite sent_app in X. destruct (Nat.eq_dec j id) as [->|Y1]; [now left|]. destruct (Nat.eq_dec j (my_encoder r)) as [->|Y2]; [auto|]. rewrite (So _ Y1 Y2), app_nil_r in X. auto.
  - exists y,[]. split; [unfold write1; rewrite Sv; now rewrite Nat.eqb_refl|]. split; [apply same_enc_refl|]. split; [|reflexivity]. rewrite app_nil_r. now apply mirrored_drop.
  - exists y,[H3Send (my_control r) b false]. split; [unfold write1; rewrite Sv, (proj2 (Nat.eqb_neq _ _) U1), Nat.eqb_refl, Nh; reflexivity|]. split; [apply same_enc_refl|]. pose proof W as [[B1 B2 B3 B4 B5] [C1 C2 C3 C4]].
    assert (Sn : forall X id, id <> my_control r -> sent (X ++ [H3Send (my_control r) b false]) id = sent X id) by (intros X id N; apply sent_none; unfold sent; cbn [flat_map sent1]; now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence).
    assert (En : forall X id, ended_by (X ++ [H3Send (my_control r) b false]) id <-> ended_by X id) by (intros X id; rewrite ended_snoc; split; [intros [H|(c & [=])]; exact H|auto]).
    split; [split; constructor; auto|unfold sent; cbn [flat_map sent1]; now rewrite (proj2 (Nat.eqb_neq _ _) U1)].
    + eapply link_ext; [exact B1| | |]; try reflexivity; [intros id Nu; repeat split; apply Sn, apart, Nu|apply Sn; exact (not_eq_sym U2)].
    + rewrite !sent_app. replace (sent [H3Send (my_control r) b false] (my_control r)) with b by (unfold sent; cbn [flat_map sent1]; now rewrite Nat.eqb_refl, app_nil_r). destruct B2 as [(X & _)|(q & X & Y)]; [contradiction|]. right. exists (q ++ b). rewrite X, Y, <- !app_assoc. auto.
    + intros id F. apply En. auto.
    + intros x Sx. now rewrite !snoc_in, C1.
    + intros id. now rewrite !En.
    + intros id c fin I Nu. apply snoc_in in I as [I|[= <- _ _]]; [eauto|]. now destruct (apart r _ Nu) as (X & _).
    + intros id X. destruct (Nat.eq_dec id (my_control r)) as [->|N]; [auto|]. rewrite Sn in X by exact N. auto.
Qed.
Lemma sent_grows A b id : sent A id <> [] -> sent (A ++ b) id <> []. Proof. rewrite sent_app. intros N X. now apply app_eq_nil in X as [X _]. Qed.
Theorem writes_right acts : forall y A A', c_server (y_base y) = r -> writing y A A' -> sent A (my_encoder r) <> [] -> sent A (my_control r) <> [] -> Forall (shaped r) acts -> utters r mine_ (A' ++ acts) -> orderly (A' ++ acts) ->
  (forall id x f, In (H3Send id x f) (A' ++ acts) -> req id -> f = true) ->
  exists y' out, writes y acts = (y',out) /\ same_but_enc y y' /\ writing y' (A ++ out) (A' ++ acts) /\ sent out (my_decoder r) = [].
Proof.
  induction acts as [|a acts IH]; intros y A A' Sv W On Oc F Ut Or Wh; cbn [writes].
  - exists y,[]. rewrite !app_nil_r. split; [reflexivity|]. split; [apply same_enc_refl|auto].
  - inversion F as [|? ? F1 F2]; subst. destruct (write1_right _ _ _ _ acts Sv W On Oc F1 Ut Or Wh) as (y1 & o1 & E1 & S1 & W1 & D1). rewrite E1. change (a :: acts) with ([a] ++ acts) in Ut, Or, Wh. rewrite app_assoc in Ut, Or, Wh.
    assert (Sv1 : c_server (y_base y1) = c_server (y_base y)) by (destruct S1 as [-> _]; reflexivity).
    destruct (IH y1 (A ++ o1) (A' ++ [a]) (eq_trans Sv1 Sv) W1 (sent_grows _ _ _ On) (sent_grows _ _ _ Oc) F2 Ut Or Wh) as (y2 & o2 & E2 & S2 & W2 & D2). rewrite E2. exists y2,(o1 ++ o2). split; [reflexivity|]. split; [exact (same_enc_trans _ _ _ S1 S2)|].
    rewrite <- app_assoc in W2. rewrite <- app_assoc in W2. split; [exact W2|]. now rewrite sent_app, D1, D2.
Qed.
End Writes.
