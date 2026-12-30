(** * SD-2.1-C (file TRLinkOld): against the frozen SD 2.0, SD21-30

    [Old_on]: what SD 2.0 has a desync of on one connection, from its events
    alone; for HTTP/1.1 with what the server is bound to take.

    - [old_kept]: whatever SD 2.0 has against the messages, the ends and the
      units of no message, stands.  All that may go is what it says of the
      source and the use ([Old_source]); [new_only]: and all that may come
      is of those ([Stray_on]).  Of any execution, on any condition;
    - [side_old]: where the rule by which SD 2.0 takes the source and the
      use from the events is right about them ([Rule_on]), the two verdicts
      are the same;
    - [frozen_split]: the desync of SD 2.0 through an intermediary is one on
      a connection, or a response begun for a request and taken from one
      that was made for something else ([Old_from]);
    - [nine_old]: for each of the nine pairs, let a frozen execution and one
      of [TRLinks] have the same events on every connection.  Where the rule
      is right on each, and the two agree on what the responses to each
      request were taken from, the verdicts are the same, and so is whether
      the core holds. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFXRun HFXProxy HFXH2Free HFXH3End QARead QABound TRHop TROnePlace HFXH2Front TRVia3 TRCommon TROrigin TRGate TRPledge TRShape TRBack TRCross TRDesync TRDesyncVia TRFreeTwo TRFreeRun TRFreeSide TRUnits TRUnits2 TRUnits3 TRDesyncThree TRConn3 TRDesyncPair TRBreachVia TRBreachPair TRUnitsPair TRTalk TRStand TRFreePair TRSpots TRRelay TRSides TRPrefix TRLink TRLinks HFXBack.
From FvHttp Require TRMade TRMade1 TRMade2 TRMade3.
Import ListNotations.
Set Default Goal Selector "!".

(** ** One connection *)
Section One.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation E_ v := (engine_of r cc sc v).
Definition Old_on (v : version) : list (g_base (E_ v)) -> Prop := match v with Http1 => fun c => Desync (deeds_ r cc sc c) | Http2 => Desync2 | Http3 => Desync3 end.
(** The part of it that is of the source and the use. *)
Definition Old_source (v : version) : list (g_base (E_ v)) -> Prop := match v with
  | Http1 => fun c => D_consumption (deeds1 c) \/ D_attribution (deeds1 c) | Http2 => TRMade2.Old_out | Http3 => fun c => D_attribution (deeds3 c) end.
Definition Rule_on (v : version) : list (g_ev (E_ v)) -> Prop := match v with
  | Http1 => fun t => TRMade1.Uses_filed t /\ TRMade1.Place_rule t | Http2 => fun t => TRMade2.Uses_read t /\ TRMade2.Read_rule t | Http3 => fun t => TRMade3.Uses_read t /\ TRMade3.Read_rule t end.
(** On each side, all but that part. *)
Definition Rest_on (v : version) : list (g_base (E_ v)) -> Prop := match v with
  | Http1 => fun c => Desync (pledged_deeds r cc sc c) | Http2 => fun c => Desync_u (TRMade2.wire_deeds c) (Took2 c) (Unsent2 c) | Http3 => fun c => D_message (deeds3 c) \/ D_state (deeds3 c) \/ D_unsourced (Took3 c) (Unsent3 c) end.
Lemma one_split c : Desync (deeds_ r cc sc c) <-> Desync (pledged_deeds r cc sc c) \/ D_consumption (deeds1 c) \/ D_attribution (deeds1 c).
Proof.
  assert (Up : forall d, pledged_deeds r cc sc c d -> deeds_ r cc sc c d) by (intros d [[d0 _ W|g q I F|g I F]|H]; [now left|destruct F|destruct F|now right]).
  assert (Dw : forall d, plain d -> deeds_ r cc sc c d -> pledged_deeds r cc sc c d) by (intros d P [H|H]; [left; constructor; [now destruct d|exact H]|now right]).
  assert (Old : forall d, deeds_ r cc sc c d -> (forall a z, d <> Got true a z true) -> deeds1 c d) by (intros d [H|(a & n & _ & ->)] N; [exact H|now destruct (N _ _ eq_refl)]).
  split.
  - intros [D|[D|[D|D]]]; [left; left; exact (TRMade1.message_less _ _ Dw D)|right; left|right; right|left; right; right; right; exact (TRMade1.state_less _ _ Dw D)].
    + destruct D as (l & a & z & e & p & q & n & n' & P & L & M & Q & U & Ne). apply Old in P, M, Q, U; try discriminate. exists l, a, z, e, p, q, n, n'. auto 8.
    + destruct D as [m q n n' M A U Ne|l a z e p n P L M U|m m1 q q' q0 P M B Ne|m m1 q q' P M B|m m1 q P M]; repeat match goal with H : deeds_ _ _ _ _ _ |- _ => apply Old in H; [|discriminate] end; [eapply DA_other|eapply DA_none|eapply DA_passed|eapply DA_own|eapply DA_passed_none]; eauto.
  - intros [D|D]; [exact (desync_more _ _ Up D)|]. refine (desync_more (deeds1 c) _ _ _); [intros d H; now left|]. destruct D as [D|D]; [right; left; exact D|right; right; left; exact D].
Qed.
Lemma old_split v c : Old_on v c <-> Rest_on v c \/ Old_source v c.
Proof. destruct v; cbn; [apply one_split|apply TRMade2.old_is|rewrite TRMade3.old_is; tauto]. Qed.
Lemma new_split v t : g_run (E_ v) t -> g_good (E_ v) t -> (Desync_on (g_side (E_ v) t) <-> Rest_on v (g_conn (E_ v) t) \/ Stray_on (g_side (E_ v) t)).
Proof.
  intros R G. pose proof (g_fair _ (lawful_of r cc sc So v) _ R G) as F. rewrite (side_desync _ F). unfold Acts_of. rewrite (acts_desync _ _ _ _ (f_plain _ F)). fold (Stray_on (g_side (E_ v) t)). unfold Loose_on. destruct v.
  - split; [intros [H|(? & ? & ? & [] & _)]; exact H|now left].
  - cbn [Rest_on]. rewrite desync_u_is. change (s_deeds (g_side (E_ Http2) t)) with (TRMade2.wire_deeds (TRMade2.conn t)). change (g_conn (E_ Http2) t) with (TRMade2.conn t). cbn [g_side engine_of engine2 side2 s_took s_unsent]. tauto.
  - cbn [Rest_on]. change (s_deeds (g_side (E_ Http3) t)) with (deeds3w (TRMade3.conn t)). rewrite wire3_all. change (g_conn (E_ Http3) t) with (TRMade3.conn t). cbn [g_side engine_of engine3 side3 s_took s_unsent]. tauto.
Qed.
Theorem old_kept v t : g_run (E_ v) t -> g_good (E_ v) t -> Old_on v (g_conn (E_ v) t) -> Desync_on (g_side (E_ v) t) \/ Old_source v (g_conn (E_ v) t).
Proof. intros R G. rewrite old_split, (new_split v t R G). tauto. Qed.
Theorem new_only v t : g_run (E_ v) t -> g_good (E_ v) t -> Desync_on (g_side (E_ v) t) -> Old_on v (g_conn (E_ v) t) \/ Stray_on (g_side (E_ v) t).
Proof. intros R G. rewrite old_split, (new_split v t R G). tauto. Qed.
Theorem side_old v t : g_run (E_ v) t -> g_good (E_ v) t -> Rule_on v t -> (Desync_on (g_side (E_ v) t) <-> Old_on v (g_conn (E_ v) t)).
Proof.
  intros R G Ru. rewrite old_split, (new_split v t R G). pose proof (g_fair _ (lawful_of r cc sc So v) _ R G) as F. destruct v; destruct R as (s & R), Ru as [U K].
  - assert (S : Stray_on (g_side (E_ Http1) t) <-> TRMade1.Astray t).
    { rewrite <- (TRMade1.astray_is _ _ _ So _ _ R). split; intros (x & p & n & T & [Z|(q & j & X & A & Ne)]); exists x, p, n; (split; [exact T|]); try (now left); right; exists q, j; (split; [exact X|]); (split; [|exact Ne]); [apply deeds_only in A; [exact A|discriminate]|now left]. }
    rewrite S. pose proof (TRMade1.same_rule _ _ _ So _ _ R U K) as Q. rewrite (TRMade1.desync_is _ _ _ So _ _ R), TRMade1.old_is in Q. cbn [Rest_on Old_source]. change (g_conn (E_ Http1) t) with (TRMade1.conn t).
    assert (W : Desync (TRMade1.wire_deeds (TRMade1.conn t)) -> Desync (pledged_deeds r cc sc (TRMade1.conn t))) by (apply desync_more; intros d H; now left). tauto.
  - cbn [Rest_on Old_source]. change (g_conn (E_ Http2) t) with (TRMade2.conn t). rewrite <- (TRMade2.same_rule _ _ R U K).
    assert (S : Desync_u (TRMade2.wire_deeds (TRMade2.conn t)) (Took2 (TRMade2.conn t)) (Unsent2 (TRMade2.conn t)) \/ Stray_on (side2 t) <-> Desync_on (side2 t)) by (symmetry; exact (new_split Http2 t (ex_intro _ s R) G)).
    change (g_side (E_ Http2) t) with (side2 t). rewrite S, desync2. exact (TRMade2.desync_is _ _ R).
  - cbn [Rest_on Old_source]. change (g_conn (E_ Http3) t) with (TRMade3.conn t). rewrite <- (TRMade3.same_rule _ _ R U K). pose proof (new_split Http3 t (ex_intro _ s R) G) as S. change (g_side (E_ Http3) t) with (side3 t) in *. rewrite <- S. destruct G as (Ow & Dt & Ff). rewrite (desync3 _ _ R Ff Ow Dt), (TRMade3.desync_is _ _ R). tauto.
Qed.
End One.

(** ** Through an intermediary, in SD 2.0 *)
Section Split.
Variables (a : side_down) (b : side_up) (G : plan (dw_F a) (uw_B b)).
Variables (Td : list (f_ev (dw_F a)) -> dw_L a -> nat -> nat -> Prop) (Ud : list (f_ev (dw_F a)) -> dw_L a -> nat -> Prop) (Tu : list (b_ev (uw_B b)) -> uw_L b -> nat -> nat -> Prop) (Uu : list (b_ev (uw_B b)) -> uw_L b -> nat -> Prop).
Variables (t : list (bev (dw_F a) (uw_B b))) (s : bst (dw_F a) (uw_B b)).
Hypothesis R : BRun G (dw_0 a) t s.
Local Abbreviation Asked_ := (dw_Asked a (downs_b t)).
Local Abbreviation Sent := (SentB (dw_F a) (uw_B b) (uw_q b) t).
Local Abbreviation Gave := (Told (dw_K a (downs_b t)) (GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) t)).
(** A response begun for request [i] was taken from connection [c], from one
    made for none ([None]), or for a request that was sent for [o]. *)
Definition Old_from (i c : nat) (w : option (Origin nat)) : Prop := exists m p x, Gave m i (Some (c, p)) /\ Asked_ i x /\
  match w with None => uw_E b (ups_b c t) (Made_unasked p) | Some o => exists q, uw_E b (ups_b c t) (Made_at p q) /\ Sent c q o end.
Definition Old_mis : Prop := exists i c w, Old_from i c w /\ w <> Some (ClientRequest i).
Lemma frozen_told : Desync (told_all a b t) <-> Desync (dw_E a (downs_b t)) \/ (exists c, Desync (uw_E b (ups_b c t))) \/ Old_mis.
Proof.
  pose proof (run_down _ _ G _ _ _ _ _ (uw_q b) (uw_p b) (dw_ok a) _ _ R : Down_side _ _ Sent _) as Ds. pose proof (run_held _ _ G _ _ _ _ _ (uw_q b) (dw_ok a) _ _ R) as Hd.
  pose proof (dw_in a (downs_b t)) as Id. pose proof (fun c => uw_in b (ups_b c t)) as Iu. split.
  - intros D. apply split_ in D as [D|[D|(m & r & x & q' & P & H)]]; [auto|auto|right; right]. apply (passed_inv _ _ _ _ _ Id Iu) in P as (m0 & i & c & p & x0 & Gv & Ax & -> & -> & ->). destruct H as [(y & M & B & N)|[(M & O)|M]].
    + apply made_up in M as (q & -> & M). apply (behalf_inv _ _ _ _ _ Id Iu) in B as (c1 & q1 & k & x1 & S & A1 & E & ->). apply up_same in E as [<- <-]. exists i, c, (Some (ClientRequest k)). split; [exists m0, p, x0; repeat split; auto; try apply Gv; now exists q|]. intros [= ->]. apply N. now rewrite (dn_place _ _ _ _ Ds _ _ _ A1 Ax).
    + apply made_up in M as (q & -> & M). apply (own_inv _ _ _ _ _ Id Iu) in O as (c1 & q1 & S & E). apply up_same in E as [<- <-]. exists i, c, (Some ProxyOwn). split; [exists m0, p, x0; repeat split; auto; try apply Gv; now exists q|discriminate].
    + apply none_up in M. exists i, c, None. split; [exists m0, p, x0; repeat split; auto; apply Gv|discriminate].
  - intros [D|[(c & D)|(i & c & w & (m & p & x & Gv & Ax & H) & Ne)]].
    + refine (map_real _ _ _ _ _ _ _ Id _ D). intros e He. now apply V_down.
    + refine (map_real _ _ _ _ _ _ _ (Iu c) _ D). intros e He. exact (V_up _ _ _ (dw_E a (downs_b t)) (fun c => uw_E b (ups_b c t)) c _ He).
    + pose proof (V_passed Asked_ Sent Gave (dw_E a (downs_b t)) (fun c => uw_E b (ups_b c t)) _ _ _ _ _ Gv Ax) as P. right. right. left. destruct w as [o|].
      * destruct H as (q & M & S). pose proof (V_up Asked_ Sent Gave (dw_E a (downs_b t)) (fun c => uw_E b (ups_b c t)) c _ M) as M'. destruct o as [|k].
        -- exact (DA_own _ _ _ _ _ P M' (V_own _ _ _ _ _ _ _ S)).
        -- destruct (Hd _ _ _ S) as (y & Ay). refine (DA_passed _ _ _ _ _ (dn_ y) P M' (V_behalf _ _ _ _ _ _ _ _ _ S Ay) _). intros E. apply dn_same in E as ->. apply Ne. do 2 f_equal. symmetry. exact (dn_owner _ _ _ _ Ds _ _ _ _ _ S Ax Ay).
      * exact (DA_passed_none _ _ _ _ P (V_up Asked_ Sent Gave (dw_E a (downs_b t)) (fun c => uw_E b (ups_b c t)) c _ H)).
Qed.
Theorem frozen_split : Desync_all a b Td Ud Tu Uu t <-> Desync_u (dw_E a (downs_b t)) (Td (downs_b t)) (Ud (downs_b t)) \/ (exists c, Desync_u (uw_E b (ups_b c t)) (Tu (ups_b c t)) (Uu (ups_b c t))) \/ Old_mis.
Proof.
  unfold Desync_all. rewrite desync_u_is, frozen_told, unsourced_split, desync_u_is. split.
  - intros [[D|[(c & D)|D]]|[D|(c & D)]]; auto; right; left; exists c; apply desync_u_is; auto.
  - intros [[D|D]|[(c & D)|D]]; auto. apply desync_u_is in D as [D|D]; [left; right; left; eauto|right; right; eauto].
Qed.
End Split.

(** ** Both, of the same connections *)
Section Nine.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Md : Moves rd.
Hypothesis Td : Stops rd.
Hypothesis Su : Solid ru.
Variable Fit : nat -> list answer2 -> list meaning -> Prop.
Variables (vd vu : version).
Local Abbreviation Dn := (down_any rd cd sd Sd Md Td Fit).
Local Abbreviation Up := (up_any ru cu su Su).
Variable G : plan (dw_F (Dn vd)) (uw_B (Up vu)).
Local Abbreviation A := (engine_of rd cd sd vd).
Local Abbreviation B := (engine_of ru cu su vu).
(** The events that a front, or a back, has on the connection. *)
Definition down_seen (v : version) : list (f_ev (dw_F (Dn v))) -> list (g_base (engine_of rd cd sd v)) := match v with Http1 => fun l => l | Http2 => fun l => ievs_of l | Http3 => fun l => cevs_of l end.
Definition up_seen (v : version) : list (b_ev (uw_B (Up v))) -> list (g_base (engine_of ru cu su v)) := match v with Http1 => fun l => l | Http2 => fun l => l | Http3 => fun l => l end.
Variables (t : list (bev (dw_F (Dn vd)) (uw_B (Up vu)))) (s : bst (dw_F (Dn vd)) (uw_B (Up vu))) (j : list (jev A B)).
Hypothesis R : BRun G (dw_0 (Dn vd)) t s.
Hypothesis J : JRun A B j.
Hypothesis Gj : Goods A B j.
Hypothesis Ed : g_conn A (dn A B j) = down_seen vd (downs_b t).
Hypothesis Eu : forall c, g_conn B (ups A B c j) = up_seen vu (ups_b c t).
Lemma old_down l : Desync_u (dw_E (Dn vd) l) (took_dn rd cd sd Sd Md Td Fit vd l) (unsent_dn rd cd sd Sd Md Td Fit vd l) <-> Old_on rd cd sd vd (down_seen vd l).
Proof. destruct vd; [|reflexivity|reflexivity]. rewrite desync_u_is. split; [intros [D|(? & ? & ? & [] & _)]; exact D|now left]. Qed.
Lemma old_up l : Desync_u (uw_E (Up vu) l) (took_up ru cu su Su vu l) (unsent_up ru cu su Su vu l) <-> Old_on ru cu su vu (up_seen vu l).
Proof. destruct vu; [|reflexivity|reflexivity]. rewrite desync_u_is. split; [intros [D|(? & ? & ? & [] & _)]; exact D|now left]. Qed.
(** As [Old_from], from the octets and the record. *)
Definition New_from (i c : nat) (w : option (Origin nat)) : Prop := exists x p q y p', s_for (g_side A (dn A B j)) x p q /\ s_deeds (g_side A (dn A B j)) (Asked q i) /\ drew_ A B j x p c y p' /\
  match w with None => s_none (g_side B (ups A B c j)) y p' | Some o => exists q' k, s_for (g_side B (ups A B c j)) y p' q' /\ s_deeds (g_side B (ups A B c j)) (Asked q' k) /\ snt_ A B j c k o end.
Lemma mis_new : Misdrawn (g_side A (dn A B j)) (fun c => g_side B (ups A B c j)) (snt_ A B j) (drew_ A B j) <-> exists i c w, New_from i c w /\ w <> Some (ClientRequest i).
Proof.
  split.
  - intros (x & p & q & i & c & y & p' & F & Q & Dr & [Z|(q' & k & o & F' & Q' & S & Ne)]); [exists i, c, None|exists i, c, (Some o)]; (split; [exists x, p, q, y, p'; repeat split; auto; now exists q', k|congruence]).
  - intros (i & c & w & (x & p & q & y & p' & F & Q & Dr & H) & Ne). exists x, p, q, i, c, y, p'. repeat split; auto. destruct w as [o|]; [right|now left]. destruct H as (q' & k & F' & Q' & S). exists q', k, o. repeat split; auto. congruence.
Qed.
Theorem nine_old : Rule_on rd cd sd vd (dn A B j) -> (forall c, Rule_on ru cu su vu (ups A B c j)) -> (forall i c w, Old_from _ _ t i c w <-> New_from i c w) ->
  (Link_desync A B j <-> nine_desync rd ru cd sd cu su Sd Md Td Su Fit vd vu t) /\
  (dw_Good (Dn vd) (downs_b t) -> (forall c, uw_Good (Up vu) (ups_b c t)) -> (Core (Link_facts A B j) <-> Core (nine_facts rd ru cd sd cu su Sd Md Td Su Fit vd vu t))).
Proof.
  intros Rd Ru Same. pose proof (lawful_of rd cd sd Sd vd) as La. pose proof (lawful_of ru cu su Su vu) as Lb.
  assert (Q : Link_desync A B j <-> nine_desync rd ru cd sd cu su Sd Md Td Su Fit vd vu t).
  { rewrite (link_is _ _ La Lb _ J Gj). unfold nine_desync. rewrite (frozen_split _ _ G _ _ _ _ _ _ R), old_down, mis_new, <- Ed, <- (side_old rd cd sd Sd vd _ (jrun_dn _ _ La _ J) (proj1 Gj) Rd).
    assert (E : forall c, Desync_on (g_side B (ups A B c j)) <-> Desync_u (uw_E (Up vu) (ups_b c t)) (took_up ru cu su Su vu (ups_b c t)) (unsent_up ru cu su Su vu (ups_b c t))) by (intros c; rewrite old_up, <- Eu; exact (side_old ru cu su Su vu _ (jrun_up _ _ Lb _ c J) (proj2 Gj c) (Ru c))).
    assert (M : Old_mis _ _ t <-> exists i c w, New_from i c w /\ w <> Some (ClientRequest i)) by (split; intros (i & c & w & H & Ne); exists i, c, w; (split; [now apply Same|exact Ne])).
    rewrite M. split; (intros [D|[(c & D)|D]]; [now left|right; left; exists c; now apply E|now right; right]). }
  split; [exact Q|]. intros Gd Gu. rewrite (nine_exact rd ru cd sd cu su Sd Su vd vu j J Gj), Q. symmetry. exact (nine_units_core rd ru cd sd cu su Sd Md Td Su Fit vd vu G t s R Gd Gu).
Qed.
End Nine.
