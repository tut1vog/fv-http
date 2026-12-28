(** What each event makes the HTTP/3 programs do to single streams, and
    whole runs.

    [act_right] gives the ground of every reset, every end of reading, the
    close and the report, at the event at which they are done.  From there
    follow the entries of HF on error codes and cancellation
    ([codes_right]).  [tidy] says that a stream is taken for ended only
    after the transport has said so, and why a request is without an
    answer.  [http3_holds] puts every run into relation to one state with
    [RefH3Conform.Facts3]. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri H3Stream2 HFH3ControlWire HFH3Control HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle
  HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Conform.
From FvHttp Require RefH2App HFH3Shutdown HFH3CancelWire HFH3SignalPolicy HFGoaway Server.
Import ListNotations String.StringSyntax.

(** ** Later states *)
(** A whole request that calls for no answer. *)
Definition unfit l := whole l = true /\ match head_of l with None => True | Some h => request_ok (method3 h) (l_events l) && willing h = false end.
Record ext c c' : Prop := {
  x_server : c_server c' = c_server c;
  x_door : c_door c' = c_door c;
  x_cut : c_cut c' = c_cut c;
  x_gone : incl (c_gone c) (c_gone c');
  x_got : incl (c_got c) (c_got c');
  x_lane : forall id l, lane_of (m_lanes (c_in c)) id = Some l -> frozen l = true -> lane_of (m_lanes (c_in c')) id = Some l;
  x_said : forall id, replied c id = true -> replied c' id = true;
  x_new : forall id, In id (c_gone c') -> In id (c_gone c) \/ exists l, lane_of (m_lanes (c_in c')) id = Some l /\ unfit l;
  x_fin : forall id l', lane_of (m_lanes (c_in c')) id = Some l' -> l_fin l' = true -> exists l, lane_of (m_lanes (c_in c)) id = Some l /\ l_fin l = true /\ l_seen l = l_seen l' }.
Lemma ext_refl c : ext c c.
Proof. constructor; auto using incl_refl. intros id l L F. eauto. Qed.
Lemma ext_trans a b c : ext a b -> ext b c -> ext a c.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A0 A8] [B1 B2 B3 B4 B5 B6 B7 B0 B8]. constructor; try congruence; auto; try (eapply incl_tran; eassumption).
  - intros id I. destruct (B0 _ I) as [I'|X]; [|now right]. destruct (A0 _ I') as [|(l & L & W)]; [now left|right]. exists l. split; [|exact W]. apply B6; [exact L|]. unfold frozen. rewrite (proj1 W). apply orb_true_r.
  - intros id l L F. destruct (B8 _ _ L F) as (l1 & L1 & F1 & S1). destruct (A8 _ _ L1 F1) as (l2 & L2 & F2 & S2). exists l2. split; [exact L2|]. split; [exact F2|congruence].
Qed.

(** ** The grounds *)
(** Why the server gives up a request. The first three are about a whole
    request that it cannot pass on; the last about one that the client has
    taken back, that the operator declines, or that is excluded by the
    server's GOAWAY. *)
Inductive refused3 e c id l : nat -> Prop :=
| RF_short : whole l = true -> head_of l = None -> ~ complete_shape Request (l_events l) -> refused3 e c id l incomplete_code
| RF_malformed : whole l = true -> (forall other, ~ accepted unextended nohop other Request (l_events l)) -> refused3 e c id l malformed_code
| RF_foreign h : whole l = true -> head_of l = Some h -> RefH2App.is_connect h = false -> secure h = false -> refused3 e c id l rejected_code
| RF_withdrawn code : l_quit l = true -> e = H3Reset id code \/ e = H3Stopped id code -> refused3 e c id l rejected_code
| RF_declined : l_quit l = true -> e = H3Cancel id -> refused3 e c id l rejected_code
| RF_late n : l_quit l = true -> c_cut c = Some n -> n <= id -> refused3 e c id l rejected_code.
Definition act_ok e c a : Prop :=
  match a with
  | H3Send id _ fin => fin = true -> c_server c = true -> replied c id = true
  | H3Drop id k => c_server c = true /\ In id (c_gone c) /\ exists l, lane_of (m_lanes (c_in c)) id = Some l /\ frozen l = true /\ refused3 e c id l k
  | H3Quit id k => if c_server c
      then (k = finished_code /\ replied c id = true /\ exists l h, lane_of (m_lanes (c_in c)) id = Some l /\ frozen l = true /\ head_of l = Some h /\ RefH2App.is_connect h = true) \/
           (k = rejected_code /\ In id (c_gone c))
      else k = cancelled_code /\ ((In (id,Unprocessed3) (c_got c) /\ exists n, peer_cut c = Some n /\ n <= id) \/ (In (id,Cancelled3) (c_got c) /\ e = H3Cancel id))
  | H3Give rs => rs = outcomes c /\ c_server c = false
  | H3Close k => k = finished_code /\ c_server c = false /\ all_got c = true end.
Definition stream_act a := match a with H3Give _ | H3Close _ => False | _ => True end.
Lemma act_ext e c c' a : ext c c' -> stream_act a -> act_ok e c a -> act_ok e c' a.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A0 A8] S. destruct a as [| | | |]; cbn [act_ok stream_act] in *; auto; try contradiction.
  - rewrite A1. auto.
  - intros (B1 & B2 & l & B3 & B4 & B5). split; [congruence|]. split; [auto|]. exists l. split; [auto|]. split; [exact B4|]. destruct B5; [now apply RF_short|now apply RF_malformed|now apply RF_foreign with h|now apply RF_withdrawn with code|now apply RF_declined|apply RF_late with n; congruence].
  - rewrite A1. destruct (c_server c).
    + intros [(B1 & B2 & l & h & B3 & B4 & B5)|(B1 & B2)]; [left|right; auto]. split; [exact B1|]. split; [auto|]. exists l,h. auto.
    + intros (B1 & [(B2 & n & B3 & B4)|(B2 & B3)]); (split; [exact B1|]); [left|right; auto]. split; [auto|]. exists n. unfold peer_cut in *. now rewrite A2.
Qed.
Definition steps_right e c r := match r with Stops _ => True | Goes c' a => ext c c' /\ Forall (fun x => stream_act x /\ act_ok e c' x) a end.
Lemma right_then e c r k : steps_right e c r -> (forall c' a, r = Goes c' a -> steps_right e c' (k c')) -> steps_right e c (and_then r k).
Proof.
  destruct r as [c1 a1|w]; [|constructor]. intros [X F] K. specialize (K _ _ eq_refl). cbn [and_then]. destruct (k c1) as [c2 a2|w]; [|constructor]. destruct K as [X2 F2].
  split; [now apply ext_trans with c1|]. apply Forall_app. split; [|exact F2]. eapply Forall_impl; [|exact F]. intros x [A B]. split; [exact A|]. now apply act_ext with c1.
Qed.

(** ** The server *)
Lemma say_ext c id dir data fin c' a : say c id dir data fin = Goes c' a -> (forall j, replied c j = true -> replied c' j = true) -> ext c c' /\ a = [H3Send id data fin] /\ c_in c' = c_in c.
Proof. unfold say. destruct (swept _ _); [|discriminate]. intros [= <- <-] R. split; [|auto]. constructor; auto using incl_refl. intros j l L F. eauto. Qed.
Lemma whole_flat l : whole l = true -> l_halt l = None /\ l_rest l = [] /\ l_quit l = false /\ l_fin l = true.
Proof. unfold whole. rewrite !andb_true_iff, negb_true_iff. intros [[F Q] R]. destruct (l_halt l), (l_rest l); auto; discriminate. Qed.
Lemma cease_ext c id l : lane_of (m_lanes (c_in c)) id = Some l -> frozen l = false -> ext c (with_in c (cease (c_in c) id)).
Proof.
  intros L Fz. constructor; auto using incl_refl.
  - intros j x X F. change (m_lanes (c_in (with_in c (cease (c_in c) id)))) with (change (m_lanes (c_in c)) id RefH3Mind.left). rewrite change_lookup by reflexivity.
    destruct (Nat.eqb_spec j id) as [->|]; [congruence|exact X].
  - intros j x. change (m_lanes (c_in (with_in c (cease (c_in c) id)))) with (change (m_lanes (c_in c)) id RefH3Mind.left). rewrite change_lookup by reflexivity.
    destruct (Nat.eqb_spec j id) as [->|]; [|eauto]. rewrite L. cbn [option_map]. intros [= <-] F. exists l. split; [reflexivity|]. split; [exact F|reflexivity].
Qed.
Lemma short_shape l : l_dir l = Request -> scan (l_dir l) (l_events l) = Some (l_phase l) -> head_of l = None -> ~ complete_shape Request (l_events l).
Proof. intros D S H (s & E & X). rewrite D in S. rewrite S in E. injection E as <-. unfold head_of in H. destruct (l_phase l); [exact X|discriminate|discriminate]. Qed.
Lemma malformed_shape l h : l_dir l = Request -> scan (l_dir l) (l_events l) = Some (l_phase l) -> head_of l = Some h -> RefH2App.is_connect h = false -> strange h = false ->
  request_ok (method3 h) (l_events l) = false -> forall other, ~ accepted unextended nohop other Request (l_events l).
Proof.
  intros D S H C St Q other A. rewrite D in S. enough (request_ok (method3 h) (l_events l) = true) by congruence. pose proof A as (i & h0 & bs & X).
  assert (M : field_values method_name h = [method3 h]).
  { assert (E : h0 = h /\ exists tr, HFH3Frames.whole unextended nohop other Request i h0 bs tr) by (unfold head_of in H; destruct X as [[X W]|(t & X & W)]; rewrite X in S; injection S as S; rewrite <- S in H; injection H as ->; eauto).
    destruct E as (-> & tr & _ & m & [_ [Mt _]] & _). unfold method3, RefH2App.the. change (HFUri.B ":method") with method_name. now rewrite Mt. }
  apply (request_full other); [exact A| |].
  - intros E. rewrite (connect_is _ M), E in C. discriminate.
  - intros h1 bs1 Y. assert (h1 = h) as ->; [|auto]. rewrite S in Y. unfold head_of in H. destruct (l_phase l); destruct Y as [Y|(t & Y)]; cbn [RefH3Message.settled] in Y; try discriminate; congruence.
Qed.
Lemma malformed_tunnel l h : l_dir l = Request -> scan (l_dir l) (l_events l) = Some (l_phase l) -> head_of l = Some h -> RefH2App.is_connect h = true -> tunnel_ok h = false ->
  forall other, ~ accepted unextended nohop other Request (l_events l).
Proof.
  intros D S H C T other (i & h0 & bs & X). rewrite D in S.
  assert (E : h0 = h /\ exists tr, HFH3Frames.whole unextended nohop other Request i h0 bs tr) by (unfold head_of in H; destruct X as [[X W]|(t & X & W)]; rewrite X in S; injection S as S; rewrite <- S in H; injection H as ->; eauto).
  destruct E as (-> & tr & _ & m & [L [Mt R]] & _). assert (Q : m = s_CONNECT).
  { unfold RefH2App.is_connect, RefH2App.the in C. change (HFUri.B ":method") with method_name in C. rewrite Mt in C. now apply bytes_eqb_eq in C. }
  subst m. rewrite (tunnel_full other h) in T; [discriminate|]. split; [exact L|split; [exact Mt|exact R]].
Qed.
Lemma strange_not_ours h : strange h = true -> secure h = false.
Proof.
  unfold strange, secure, RefH2App.the. change (HFUri.B ":scheme") with scheme_name. destruct (field_values scheme_name h) as [|s [|]]; try discriminate. intros X. apply negb_true_iff, orb_false_iff in X as [_ X]. exact X.
Qed.
(** A stream that was written to its end holds the answer. *)
Lemma said_whole es acts n c c' id data x : core es (acts ++ H3Send id data true :: x) n c' -> over3 c id = false -> c_gone c' = c_gone c -> replied c' id = true.
Proof.
  intros [K _] O G. apply over3_split in O as [O _]. assert (Sh : over3 c' id = true).
  { rewrite <- (co_shut _ _ _ K), shut_app. cbn [shut existsb shut1]. now rewrite Nat.eqb_refl, orb_true_r. }
  apply over_in in Sh as [I|I]; [rewrite G in I; contradiction|exact I].
Qed.
Lemma say_gone c id dir data fin c' a : say c id dir data fin = Goes c' a -> c_gone c' = c_gone c.
Proof. unfold say. destruct (swept _ _); [|discriminate]. now intros [= <- _]. Qed.
Lemma serve3_acts e es acts n c id : core es acts n c -> c_server c = true -> stillness c -> steps_right e c (serve3 c id).
Proof.
  intros K Sv St. destruct (serve3_right _ _ _ _ id K Sv St) as (c' & a & E & K' & _ & _ & _ & As & _). pose proof K as [B S]. unfold side in S. rewrite Sv in S.
  assert (Triv : steps_right e c (Goes c [])) by (split; [apply ext_refl|constructor]).
  assert (Rp : over3 c id = false -> forall j, replied c j = true -> replied c' j = true).
  { intros O j R. destruct (Nat.eq_dec j id) as [->|N]; [assert (over3 c id = true) by (apply over_in; now right); congruence|]. destruct (proj2 As _ N) as (_ & X & _). unfold replied in *. now rewrite X. }
  unfold serve3 in *. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|exact Triv]. destruct (in_lane _ _ _ _ _ B L) as (Nu & Il & Ok). destruct (se_lanes _ S _ _ L) as [Dl _]. pose proof (lo_scan _ _ _ Ok) as Sc.
  destruct (due c l) as [|m|h b stop|code] eqn:Du; [exact Triv| | |].
  - rewrite E. assert (O : over3 c id = false) by (unfold due in Du; rewrite Il in Du; destruct (over3 c id); [rewrite orb_true_r in Du; discriminate|reflexivity]).
    destruct (say_ext _ _ _ _ _ _ _ E (Rp O)) as (X & -> & _). split; [exact X|]. constructor; [split; [exact I|discriminate]|constructor].
  - destruct (due_answer _ _ _ _ _ Dl Sc Du) as (Q & O & H & M & Cs). rewrite Il in O. specialize (Rp O).
    destruct (say c id _ _ true) as [c1 a1|w] eqn:Y; [|discriminate]. cbn [and_then] in *. destruct stop as [code|]; cbn [leave] in *; injection E as <- <-.
    + assert (W : frozen l = false) by (unfold frozen; rewrite Q; destruct Cs as [(_ & _ & _ & C)|(_ & _ & _ & _ & _ & C)]; [now destruct (whole l)|discriminate]).
      assert (Co : code = finished_code /\ RefH2App.is_connect h = true).
      { destruct Cs as [(C1 & _ & _ & C)|(_ & _ & _ & _ & _ & C)]; [|discriminate]. split; [|exact C1]. destruct (whole l); [discriminate|now injection C]. }
      destruct (say_ext _ _ _ _ _ _ _ Y) as (X & -> & Ic); [intros j R; exact (Rp j R)|]. assert (L1 : lane_of (m_lanes (c_in c1)) id = Some l) by now rewrite Ic.
      pose proof (cease_ext c1 id l L1 W) as X2. split; [now apply ext_trans with c1|]. constructor; [split; [exact I|intros _ _; exact (said_whole _ _ _ c _ _ _ _ K' O (say_gone _ _ _ _ _ _ _ Y))]|]. constructor; [|constructor]. split; [exact I|]. cbn [act_ok]. rewrite (x_server _ _ X2), (x_server _ _ X), Sv. left. split; [apply Co|].
      split.
      * destruct K' as [K' S']. unfold side in S'. rewrite (x_server _ _ X2), (x_server _ _ X), Sv in S'.
        assert (Li : lane_of (m_lanes (c_in (with_in c1 (cease (c_in c1) id)))) id = Some (RefH3Mind.left l)).
        { change (m_lanes (c_in (with_in c1 (cease (c_in c1) id)))) with (change (m_lanes (c_in c1)) id RefH3Mind.left). rewrite change_lookup, Nat.eqb_refl, L1 by reflexivity. reflexivity. }
        destruct (se_lanes _ S' _ _ Li) as [_ Z]. specialize (Z eq_refl). apply over_in in Z as [Z|Z]; [|exact Z]. exfalso. apply over3_split in O as [O _]. apply O.
        unfold say in Y. destruct (swept _ _); [|discriminate]. injection Y as <-. exact Z.
      * exists (RefH3Mind.left l),h. split; [|split; [reflexivity|split; [exact H|apply Co]]].
        change (m_lanes (c_in (with_in c1 (cease (c_in c1) id)))) with (change (m_lanes (c_in c1)) id RefH3Mind.left). rewrite change_lookup, Nat.eqb_refl, L1 by reflexivity. reflexivity.
    + destruct (say_ext _ _ _ _ _ _ _ Y Rp) as (X & -> & _). split; [exact X|]. constructor; [split; [exact I|intros _ _; exact (said_whole _ _ _ c _ _ _ _ K' O (say_gone _ _ _ _ _ _ _ Y))]|constructor].
  - injection E as <- <-. split; [constructor; auto using incl_refl; [intros x I; now right| |intros j x Z F; eauto]|].
    { intros j [<-|I]; [right|now left]. exists l. split; [exact L|]. unfold due in Du. destruct (_ || _) in Du; [discriminate|]. unfold unfit. destruct (head_of l) as [h|].
      - destruct (RefH2App.is_connect h && _); [discriminate|]. destruct (whole l); [|destruct (well_begun h && _ && _); discriminate]. split; [reflexivity|]. destruct (_ && willing h); [discriminate|reflexivity].
      - destruct (whole l); [auto|discriminate]. }
    constructor; [|constructor]. split; [exact I|]. cbn [act_ok]. split; [exact Sv|]. split; [now left|].
    exists l. split; [exact L|]. unfold due in Du. destruct (_ || _) in Du; [discriminate|]. destruct (head_of l) as [h|] eqn:H.
    + destruct (RefH2App.is_connect h && tunnel_ok h) eqn:Co; [discriminate|]. destruct (whole l) eqn:W; [|destruct (well_begun h && _ && _); discriminate]. split; [unfold frozen; rewrite W; apply orb_true_r|].
      destruct (request_ok (method3 h) (l_events l)) eqn:Q.
      * destruct (willing h) eqn:Wi; [discriminate|]. cbn [andb orb] in Du. injection Du as <-. pose proof (asked_plain _ _ _ Q (request_head _ _ _ Dl Sc H Q)) as Np. apply RF_foreign with h; auto. unfold willing in Wi. now rewrite Np in Wi.
      * cbn [andb orb] in Du. injection Du as <-. destruct (RefH2App.is_connect h) eqn:Cn; [rewrite andb_false_r; apply RF_malformed; [exact W|]; now apply malformed_tunnel with h|]. rewrite andb_true_r.
        destruct (strange h) eqn:Sg; [apply RF_foreign with h; auto; now apply strange_not_ours|]. apply RF_malformed; [exact W|]. now apply malformed_shape with h.
    + destruct (whole l) eqn:W; [|discriminate]. injection Du as <-. split; [unfold frozen; rewrite W; apply orb_true_r|]. apply RF_short; [exact W|exact H|]. now apply short_shape.
Qed.

(** ** The client *)
Lemma got_ext c x : ext c (with_got c x).
Proof. constructor; auto using incl_refl. - apply incl_appl, incl_refl. - intros j l L F. eauto. Qed.
Lemma collect3_acts e es acts n c id : core es acts n c -> c_server c = false -> steps_right e c (collect3 c id).
Proof.
  intros [B S] Sv. unfold side in S. rewrite Sv in S. assert (Triv : steps_right e c (Goes c [])) by (split; [apply ext_refl|constructor]).
  unfold collect3. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|exact Triv]. destruct (got c id) eqn:G; [exact Triv|]. destruct (whole l) eqn:W; [split; [apply got_ext|constructor]|].
  destruct (peer_cut c) as [k|] eqn:P; [|exact Triv]. destruct (k <=? id) eqn:Le; [|exact Triv]. apply Nat.leb_le in Le. unfold leave.
  assert (Fz : frozen l = false) by (unfold frozen; rewrite W; destruct (l_quit l) eqn:Q; [rewrite (as_quit _ _ _ S _ _ L Q) in G; discriminate|reflexivity]).
  pose proof (cease_ext (with_got c (id,Unprocessed3)) id l L Fz) as X. split; [eapply ext_trans; [apply got_ext|exact X]|]. constructor; [|constructor]. split; [exact I|]. cbn [act_ok].
  rewrite (x_server _ _ X). change (c_server (with_got c (id,Unprocessed3))) with (c_server c). rewrite Sv. split; [reflexivity|]. left. split; [apply in_or_app; right; now left|]. exists k. split; [exact P|exact Le].
Qed.
Lemma each_acts e es n server (k : conn3 -> nat -> result3) : (forall acts c id, core es acts n c -> c_server c = server -> stillness c ->
    exists c' a, k c id = Goes c' a /\ core es (acts ++ a) n c' /\ stillness c' /\ c_server c' = server) ->
  (forall acts c id, core es acts n c -> c_server c = server -> stillness c -> steps_right e c (k c id)) ->
  forall ids acts c, core es acts n c -> c_server c = server -> stillness c -> steps_right e c (each k ids c).
Proof.
  intros H1 H2. induction ids as [|id ids IH]; intros acts c K Sv St; cbn [each]; [split; [apply ext_refl|constructor]|].
  destruct (H1 _ _ id K Sv St) as (c1 & a1 & E & K1 & St1 & Sv1). apply right_then; [now apply (H2 acts)|]. intros c' a E'. rewrite E in E'. injection E' as <- <-. exact (IH _ _ K1 Sv1 St1).
Qed.
Lemma life_ext c l : ext c (with_life c l).
Proof. constructor; auto using incl_refl. intros j x L F. eauto. Qed.
Definition all_right e c r := match r with Stops _ => True | Goes c' a => ext c c' /\ Forall (act_ok e c') a end.
Lemma then_finish e c r : steps_right e c r -> (forall c' a, r = Goes c' a -> c_server c' = false) -> all_right e c (and_then r finish).
Proof.
  destruct r as [c1 a1|w]; [|constructor]. intros [X F] Sv. specialize (Sv _ _ eq_refl). cbn [and_then]. unfold finish. fold (all_got c1). destruct (all_got c1) eqn:G.
  - pose proof (life_ext c1 Finished3) as Y. split; [now apply ext_trans with c1|]. apply Forall_app. split; [eapply Forall_impl; [|exact F]; intros x [A B]; now apply act_ext with c1|].
    constructor; [split; [reflexivity|exact Sv]|]. constructor; [|constructor]. split; [reflexivity|]. split; [exact Sv|]. exact G.
  - rewrite app_nil_r. split; [exact X|]. eapply Forall_impl; [|exact F]. now intros x [_ B].
Qed.
Lemma steps_all e c r : steps_right e c r -> all_right e c r.
Proof. destruct r; [|auto]. intros [X F]. split; [exact X|]. eapply Forall_impl; [|exact F]. now intros x [_ B]. Qed.
Lemma ext_all e c c1 r : ext c c1 -> all_right e c1 r -> all_right e c r.
Proof. destruct r as [c' a|]; [|auto]. intros X [Y F]. split; [now apply ext_trans with c1|exact F]. Qed.

(** ** Reading on *)
Lemma swept_ext c m : swept (me c) (c_in c) = inl m -> minded (me c) (d_kinds (c_door c)) (m_dec fresh_in) (c_in c) -> ext c (with_in c (counted m)).
Proof.
  intros E _. destruct (counted_facts m) as (F1 & _ & _).
  assert (Q : forall id, match lane_of (m_lanes (c_in c)) id with Some l => exists l', lane_of (m_lanes (counted m)) id = Some l' /\ evolves l l' /\ same_stream l l' | None => lane_of (m_lanes (counted m)) id = None end) by (intros id; rewrite F1; exact (swept_lookup _ _ _ E id)).
  constructor; auto using incl_refl; intros id l L F; specialize (Q id); change (c_in (with_in c (counted m))) with (counted m) in *.
  - rewrite L in Q. destruct Q as (l' & Q1 & Q2 & _). now rewrite <- (ev_frozen _ _ Q2 F).
  - destruct (lane_of (m_lanes (c_in c)) id) as [x|]; [|congruence]. destruct Q as (l' & Q1 & _ & (_ & _ & Q3 & _ & Q5)). exists x. split; [reflexivity|]. split; congruence.
Qed.
Lemma settle_acts e es acts n c : core es acts n c -> c_life c = Running3 -> all_right e c (settle c).
Proof.
  intros K0 R. pose proof K0 as [K S]. unfold settle. destruct (swept (me c) (c_in c)) as [m|[id f]] eqn:E; [|constructor]. set (c1 := with_in c (counted m)).
  pose proof (swept_ext c m E (co_in _ _ _ K)) as X. fold c1 in X. apply ext_all with c1; [exact X|].
  destruct (counted_facts m) as (F1 & F2 & ys & F3). destruct (swept_held _ _ _ _ _ (co_in _ _ _ K) E) as (H1 & H2 & _ & _ & H5).
  assert (On : onward c c1).
  { intros id. change (c_in c1) with (counted m). rewrite F1. pose proof (swept_lookup _ _ _ E id) as Y. destruct (lane_of (m_lanes (c_in c)) id) as [l|]; [|exact Y]. destruct Y as (l' & X1 & X2 & (_ & _ & _ & X3 & _)). eauto. }
  assert (K1 : core es acts n c1).
  { split; [|apply side_onward with c; [exact S|repeat split|exact On|now apply cut_same]]. destruct K as [A B C D E0 F G H I J]. constructor; auto.
    - now apply counted_held.
    - intros id l' Y. change (c_in c1) with (counted m) in Y. rewrite F1 in Y. pose proof (swept_lookup _ _ _ E id) as Z. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|congruence].
      destruct Z as (l1 & Y1 & _ & (_ & _ & Y2 & Y3 & Y4)). assert (l' = l1) as -> by congruence. rewrite Y2, Y3, Y4. auto.
    - intros id N Y. apply F; [exact N|]. specialize (On id). destruct (lane_of (m_lanes (c_in c)) id); [|reflexivity]. destruct On as (l' & Z & _). congruence. }
  assert (S1 : stillness c1).
  { unfold stillness. change (c_in c1) with (counted m). change (me c1) with (me c). rewrite F1. eapply Forall_impl; [|exact H5]. intros l. now apply still_table. }
  change (c_server c1) with (c_server c). destruct (c_server c) eqn:Sv.
  - apply steps_all. apply each_acts with (es := es) (n := n) (server := true) (acts := acts); auto.
    + intros a0 c0 id X1 X2 X3. destruct (serve3_right _ _ _ _ id X1 X2 X3) as (c' & a & B1 & B2 & B3 & B4 & _). exists c',a. repeat (split; [assumption|]). rewrite <- X2. apply B3.
    + intros a0 c0 id X1 X2 X3. now apply serve3_acts with (es := es) (acts := a0) (n := n).
  - apply then_finish.
    + apply each_acts with (es := es) (n := n) (server := false) (acts := acts); auto.
      * intros a0 c0 id X1 X2 X3. destruct (collect3_right _ _ _ _ id X1 X2 X3) as (c' & a & B1 & B2 & B3 & B4 & _). exists c',a. repeat (split; [assumption|]). rewrite <- X2. apply B3.
      * intros a0 c0 id X1 X2 _. now apply collect3_acts with (es := es) (acts := a0) (n := n).
    + intros c' a Y. pose proof (each_acts e es n false collect3) as Z. assert (W : steps_right e c1 (each collect3 (lane_ids (c_in c1)) c1)).
      { apply Z with (acts := acts); auto.
        * intros a0 c0 id X1 X2 X3. destruct (collect3_right _ _ _ _ id X1 X2 X3) as (c2 & a2 & B1 & B2 & B3 & B4 & _). exists c2,a2. repeat (split; [assumption|]). rewrite <- X2. apply B3.
        * intros a0 c0 id X1 X2 _. now apply collect3_acts with (es := es) (acts := a0) (n := n). }
      rewrite Y in W. destruct W as [W _]. rewrite (x_server _ _ W). exact Sv.
Qed.

(** ** Ends *)
(** A stream is taken for ended after the transport has said so, and holds
    what had come by then; and a
    request without an answer was taken back by the client, or came after
    the GOAWAY, or was whole and [unfit]. *)
Definition fins (es : list event3) c := forall id l, lane_of (m_lanes (c_in c)) id = Some l -> l_fin l = true ->
  exists es1 d es2, es = es1 ++ H3Came d :: es2 /\ r3_sid d = id /\ r3_fin d = true /\ heard (es1 ++ [H3Came d]) id = l_seen l.
Definition given es c := forall id, In id (c_gone c) -> (exists code, In (H3Reset id code) es \/ In (H3Stopped id code) es \/ In (H3Cancel id) es) \/ (exists k, c_cut c = Some k /\ k <= id) \/
  exists l, lane_of (m_lanes (c_in c)) id = Some l /\ unfit l.
Definition tidy es c := fins es c /\ given es c.
Lemma unfit_frozen l : unfit l -> frozen l = true.
Proof. intros [W _]. unfold frozen. rewrite W. apply orb_true_r. Qed.
Lemma tidy_ext es c c' : ext c c' -> tidy es c -> tidy es c'.
Proof.
  intros X [F G]. split.
  - intros id l L Fi. destruct (x_fin _ _ X _ _ L Fi) as (x & A & B & C). rewrite <- C. exact (F _ _ A B).
  - intros id I. destruct (x_new _ _ X _ I) as [J|J]; [|auto]. destruct (G _ J) as [A|[A|(l & L & U)]]; [auto|rewrite (x_cut _ _ X); auto|right; right]. exists l. split; [|exact U]. apply (x_lane _ _ X); [exact L|now apply unfit_frozen].
Qed.
Lemma tidy_app es x c : tidy es c -> tidy (es ++ x) c.
Proof.
  intros [F G]. split.
  - intros id l L Fi. destruct (F _ _ L Fi) as (es1 & d & es2 & -> & B). exists es1,d,(es2 ++ x). split; [now rewrite <- app_assoc|exact B].
  - intros id I. destruct (G _ I) as [(code & A)|A]; [left; exists code; rewrite !in_app_iff; tauto|auto].
Qed.
Lemma tidy_more es e c : tidy es c -> tidy (es ++ [e]) c.
Proof. apply tidy_app. Qed.
Lemma tidy_pour es c d : (forall l, lane_of (m_lanes (c_in c)) (r3_sid d) = Some l -> l_fin l || l_quit l = false -> heard es (r3_sid d) = l_seen l) -> tidy es c -> tidy (es ++ [H3Came d]) (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))).
Proof.
  intros Hd T. pose proof (tidy_more _ (H3Came d) _ T) as [F' G']. destruct T as [F _].
  assert (Li : forall j, lane_of (m_lanes (c_in (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))))) j = if j =? r3_sid d then option_map (poured (r3_data d) (r3_fin d)) (lane_of (m_lanes (c_in c)) j) else lane_of (m_lanes (c_in c)) j).
  { intros j. change (m_lanes (c_in (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))))) with (change (m_lanes (c_in c)) (r3_sid d) (poured (r3_data d) (r3_fin d))). apply change_lookup. intros x. unfold poured. now destruct (_ || _). }
  split.
  - intros id l. rewrite Li. destruct (Nat.eqb_spec id (r3_sid d)) as [->|N]; [|apply F'].
    destruct (lane_of (m_lanes (c_in c)) (r3_sid d)) as [x|] eqn:L; [|discriminate]. cbn [option_map]. intros [= <-]. unfold poured. destruct (l_fin x || l_quit x) eqn:Q; [intros Fi; exact (F' _ _ L Fi)|].
    cbn [l_fin l_seen]. intros Fi. exists es,d,[]. repeat (split; [first [reflexivity|assumption]|]). rewrite heard_snoc, heard1_here. now rewrite (Hd _ eq_refl Q).
  - intros id I. destruct (G' _ I) as [A|[A|(l & L & U)]]; auto. right. right. exists l. split; [|exact U]. rewrite Li, L. destruct (id =? r3_sid d); [|reflexivity]. cbn [option_map]. now rewrite (frozen_poured _ _ _ (unfit_frozen _ U)).
Qed.
Lemma tidy_enroll es c id dir : tidy es c -> tidy es (with_in c (enroll (c_in c) id dir)).
Proof.
  intros [F G].
  assert (Li : forall j, lane_of (m_lanes (c_in (with_in c (enroll (c_in c) id dir)))) j = match lane_of (m_lanes (c_in c)) j with Some l => Some l | None => lane_of [new_lane id dir] j end).
  { intros j. change (m_lanes (c_in (with_in c (enroll (c_in c) id dir)))) with (m_lanes (c_in c) ++ [new_lane id dir]). apply lane_app. }
  split.
  - intros j l. rewrite Li. destruct (lane_of (m_lanes (c_in c)) j) as [x|] eqn:L; [intros [= <-]; exact (F _ _ L)|]. unfold lane_of. cbn. destruct (id =? j); [|discriminate]. intros [= <-]. discriminate.
  - intros j I. destruct (G _ I) as [A|[A|(l & L & U)]]; auto. right. right. exists l. split; [|exact U]. now rewrite Li, L.
Qed.
(** A server reads no more of a request that is whole or left. *)
Definition holds_on c c' := c_server c = true -> forall id l, lane_of (m_lanes (c_in c)) id = Some l -> frozen l = true -> lane_of (m_lanes (c_in c')) id = Some l.
Lemma poured_holds c d : holds_on c (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))).
Proof.
  intros _ id l L F. change (m_lanes (c_in (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))))) with (change (m_lanes (c_in c)) (r3_sid d) (poured (r3_data d) (r3_fin d))).
  rewrite change_lookup by (intros x; unfold poured; now destruct (_ || _)). rewrite L. destruct (id =? r3_sid d); [|reflexivity]. cbn [option_map]. now rewrite (frozen_poured _ _ _ F).
Qed.
Definition event_right es e c r := match r with Stops _ => True | Goes c' a => (tidy es c -> tidy (es ++ [e]) c') /\ holds_on c c' /\ Forall (act_ok e c') a end.
Lemma event_ext es e c c1 r : (tidy es c -> tidy (es ++ [e]) c1) -> holds_on c c1 -> all_right e c1 r -> event_right es e c r.
Proof. destruct r as [c' a|]; [|auto]. intros H Ho [X F]. split; [intros Z; now apply tidy_ext with c1; auto|]. split; [|exact F]. intros Sv id l L Z. exact (x_lane _ _ X _ _ (Ho Sv _ _ L Z) Z). Qed.
Lemma event_none es e c : event_right es e c (Goes c []).
Proof. split; [apply tidy_more|]. split; [intros _ id l L _; exact L|constructor]. Qed.
(** What the server has not dealt with is neither whole nor left. *)
Lemma unmet es acts c id l : sound es acts c -> c_server c = true -> over3 c id = false -> lane_of (m_lanes (c_in c)) id = Some l -> frozen l = false.
Proof.
  intros So Sv O L. pose proof (so_core _ _ _ So) as K. destruct (frozen l) eqn:F; [exfalso|reflexivity]. assert (X : over3 c id = true); [|congruence]. apply orb_true_iff in F as [F|F].
  - destruct K as [_ S]. unfold side in S. rewrite Sv in S. exact (proj2 (se_lanes _ S _ _ L) F).
  - pose proof (content_done _ _ _ _ K (so_content _ _ _ So) _ _ L) as U. rewrite Sv in U. apply over_in. destruct (U (or_introl F)); auto.
Qed.
Lemma refuse3_acts es e c id stop acts n : core es acts n c -> c_server c = true -> over3 c id = false -> (forall l, lane_of (m_lanes (c_in c)) id = Some l -> frozen l = false) ->
  ((exists code, e = H3Reset id code \/ e = H3Stopped id code \/ e = H3Cancel id) \/ exists k, c_cut c = Some k /\ k <= id) -> event_right es e c (refuse3 c id stop).
Proof.
  intros [K S] Sv O Nf W. unfold side in S. rewrite Sv in S. unfold refuse3. set (c0 := match lane_of (m_lanes (c_in c)) id with Some _ => c | None => with_in c (enroll (c_in c) id Request) end).
  assert (X : (tidy es c -> tidy (es ++ [e]) c0) /\ c_server c0 = true /\ c_cut c0 = c_cut c /\ exists l, lane_of (m_lanes (c_in c0)) id = Some l).
  { unfold c0. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [split; [apply tidy_more|]; eauto|]. split; [intros F; now apply tidy_enroll, tidy_more|]. split; [exact Sv|]. split; [reflexivity|].
    exists (new_lane id Request). change (m_lanes (c_in (with_in c (enroll (c_in c) id Request)))) with (m_lanes (c_in c) ++ [new_lane id Request]). rewrite lane_app, L. unfold lane_of. cbn. now rewrite Nat.eqb_refl. }
  destruct X as (X1 & X2 & X3 & l & X4). set (c1 := with_gone (with_in c0 (cease (c_in c0) id)) id).
  assert (Li : forall j, lane_of (m_lanes (c_in c1)) j = if j =? id then option_map RefH3Mind.left (lane_of (m_lanes (c_in c0)) j) else lane_of (m_lanes (c_in c0)) j).
  { intros j. change (m_lanes (c_in c1)) with (change (m_lanes (c_in c0)) id RefH3Mind.left). now rewrite change_lookup by reflexivity. }
  split.
  - intros F. destruct (X1 F) as [F1 G1]. split.
    + intros j x. rewrite Li. destruct (j =? id); [|apply F1]. destruct (lane_of (m_lanes (c_in c0)) j) as [y|] eqn:Y; [|discriminate]. cbn [option_map]. intros [= <-] Fi. exact (F1 _ _ Y Fi).
    + intros j I. destruct (Nat.eq_dec j id) as [->|N].
      * destruct W as [(code & W)|(k & W1 & W2)]; [left; exists code; rewrite !in_app_iff; cbn [In]; tauto|right; left; exists k; split; [change (c_cut c0 = Some k); congruence|exact W2]].
      * destruct I as [I|I]; [congruence|]. destruct (G1 _ I) as [A|[A|(y & Y & U)]]; [now left|right; now left|]. right. right. exists y. split; [|exact U]. rewrite Li. now rewrite (proj2 (Nat.eqb_neq _ _) N).
  - split.
    { intros _ j x L F. rewrite Li. destruct (Nat.eqb_spec j id) as [->|_]; [rewrite (Nf _ L) in F; discriminate|]. unfold c0. destruct (lane_of (m_lanes (c_in c)) id); [exact L|].
      change (m_lanes (c_in (with_in c (enroll (c_in c) id Request)))) with (m_lanes (c_in c) ++ [new_lane id Request]). now rewrite lane_app, L. }
    assert (D : act_ok e c1 (H3Drop id rejected_code)).
    { split; [exact X2|]. split; [now left|]. exists (RefH3Mind.left l). split; [rewrite Li, Nat.eqb_refl, X4; reflexivity|]. split; [reflexivity|]. destruct W as [(code & [W|[W|W]])|(k & W1 & W2)]; [apply RF_withdrawn with code; auto|apply RF_withdrawn with code; auto|now apply RF_declined|].
      apply RF_late with k; [reflexivity|change (c_cut c0 = Some k); congruence|exact W2]. }
    constructor; [exact D|]. destruct stop; [|constructor]. constructor; [|constructor]. cbn [act_ok]. change (c_server c1) with (c_server c0). rewrite X2. right. split; [reflexivity|now left].
Qed.
Lemma steps_event es e c r : all_right e c r -> event_right es e c r.
Proof. apply event_ext; [apply tidy_more|intros _ id l L _; exact L]. Qed.
Theorem act_right es acts c e : sound es acts c -> c_life c = Running3 -> event_right es e c (running_step c e).
Proof.
  intros So R. pose proof So as [K0 St Co Ch Lf To]. pose proof K0 as [K S]. assert (Nf : c_server c = true -> forall id, over3 c id = false -> forall l, lane_of (m_lanes (c_in c)) id = Some l -> frozen l = false) by (intros Sv id O l; now apply unmet with (es := es) (acts := acts)).
  destruct e as [p|d|id code|id code| | |id]; cbn [running_step]; try constructor.
  - cbv zeta. destruct (peer_uni _ _) eqn:U.
    + apply peer_uni_right in U. unfold uni_came. cbv zeta. destruct (uni_step _ _ _ _ _) as [dr'|b] eqn:Us; [|constructor]. pose proof (uni_core _ _ _ _ _ _ K0 U Us) as Uc. set (c1 := with_door c dr') in *.
      assert (F1 : tidy es c -> tidy (es ++ [H3Came d]) c1) by (intros F; exact (tidy_more _ _ _ F)).
      assert (H1 : holds_on c c1) by (intros _ j x Y _; exact Y).
      assert (Se : event_right es (H3Came d) c (settle c1)) by (apply event_ext with c1; [exact F1|exact H1|]; now apply settle_acts with (es := es ++ [H3Came d]) (acts := acts) (n := count c)).
      destruct (kind_of (d_kinds dr') (r3_sid d)) as [k|] eqn:Kd; [|exact Se]. destruct k; try exact Se.
      * assert (Ty : HFH3Audit.typed (me c) (d_kinds dr') (r3_sid d) HFH3Control.Encoder) by (split; [exact U|now apply kind_in]).
        set (y := c_ins c1 ++ payload (c_door c) (r3_sid d) (r3_data d)) in *. change (c_in c1) with (c_in c).
        pose proof (instruct_right (me c) (d_kinds dr') (m_dec fresh_in) (r3_sid d) Ty (Datatypes.S (length y)) (c_in c) y (co_in _ _ _ (proj1 Uc))) as I.
        destruct (instruct _ _ _ _) as [[m z]|w']; [|constructor]. destruct I as (I1 & I2 & _).
        assert (K2 : core (es ++ [H3Came d]) acts (count c) (with_ins (with_in c1 m) z)).
        { destruct Uc as [K1 S1]. split.
          - destruct K1 as [X1 X2 X3 X4 X5 X6 X7 X8 X9 X10]. constructor; auto; change (c_in (with_ins (with_in c1 m) z)) with m; rewrite I2; auto.
          - apply side_onward with c1; [exact S1|repeat split| |now apply cut_same]. intros j. change (c_in (with_ins (with_in c1 m) z)) with m. rewrite I2. change (c_in c1) with (c_in c). destruct (lane_of _ j) as [x|]; [|reflexivity]. exists x. split; [reflexivity|]. split; [apply evolves_refl|reflexivity]. }
        apply event_ext with (with_ins (with_in c1 m) z); [|intros _ j x Y _; change (c_in (with_ins (with_in c1 m) z)) with m; rewrite I2; exact Y|now apply settle_acts with (es := es ++ [H3Came d]) (acts := acts) (n := count c)].
        intros F. destruct (F1 F) as [F2 G2]. split; [intros j x|intros j Ij; destruct (G2 _ Ij) as [A|[A|(x & A & Uf)]]; [now left|right; now left|right; right; exists x; split; [|exact Uf]]]; change (c_in (with_ins (with_in c1 m) z)) with m; rewrite I2; [exact (F2 j x)|exact A].
      * destruct (attend _ _); constructor; [exact F1|split; [exact H1|constructor]].
    + destruct (request_id _) eqn:Q; [|destruct (_ && _); constructor]. apply request_right in Q. unfold request_step. cbv zeta. unfold known. destruct (lane_of (m_lanes (c_in c)) (r3_sid d)) as [l|] eqn:L.
      * apply event_ext with (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))); [apply tidy_pour; intros l0 E0 Q0; apply orb_false_iff in Q0 as [Q1 Q2]; destruct (co_heard _ _ _ K _ _ E0) as (z & Z & Z0); rewrite Z, (Z0 Q2 Q1); apply app_nil_r|now apply poured_holds|]. apply settle_acts with (es := es ++ [H3Came d]) (acts := acts) (n := count c); [|exact R].
        split; [now apply base_pour with l|]. apply side_more. apply side_onward with c; [exact S|repeat split| |now apply cut_same]. now apply poured_onward.
      * destruct (c_server c) eqn:Sv; [|constructor]. cbn [negb]. destruct (late c (r3_sid d)) eqn:La.
        -- unfold late in La. destruct (c_cut c) as [k|] eqn:Ct; [|discriminate]. apply Nat.leb_le in La. apply refuse3_acts with (acts := acts) (n := count c); auto; [now apply unknown_open with (es := es) (acts := acts) (n := count c)|intros l Y; congruence|]. right. eauto.
        -- apply event_ext with (with_in c (pour (enroll (c_in c) (r3_sid d) Request) (r3_sid d) (r3_data d) (r3_fin d))); [| |].
           ++ intros F. apply (tidy_pour es (with_in c (enroll (c_in c) (r3_sid d) Request)) d); [|exact (tidy_enroll _ _ _ _ F)].
              intros l0 E0 _. rewrite (co_new _ _ _ K _ Q L). change (m_lanes (c_in (with_in c (enroll (c_in c) (r3_sid d) Request)))) with (m_lanes (c_in c) ++ [new_lane (r3_sid d) Request]) in E0. rewrite lane_app, L in E0.
              unfold lane_of in E0. cbn [find new_lane l_id] in E0. rewrite Nat.eqb_refl in E0. now injection E0 as <-.
           ++ intros Sv' j x Y F. apply (poured_holds (with_in c (enroll (c_in c) (r3_sid d) Request)) d Sv'); [|exact F]. change (m_lanes (c_in (with_in c (enroll (c_in c) (r3_sid d) Request)))) with (m_lanes (c_in c) ++ [new_lane (r3_sid d) Request]). now rewrite lane_app, Y.
           ++ apply settle_acts with (es := es ++ [H3Came d]) (acts := acts) (n := count c); [|exact R]. now apply enrolled_core.
  - destruct (peer_uni _ _); [destruct (uni_reset _ _); [constructor|apply event_none]|]. destruct (request_id _); [|destruct (_ && _); constructor]. destruct (c_server c) eqn:Sv.
    + destruct (over3 c id) eqn:O; [apply event_none|]. apply refuse3_acts with (acts := acts) (n := count c); auto; [exact (Nf eq_refl _ O)|]. left. exists code. now left.
    + unfold known. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|constructor]. destruct (got c id) eqn:G; [apply event_none|]. set (c1 := with_got (with_in c (cease (c_in c) id)) (id,WasReset3 code)).
      assert (F1 : tidy es c -> tidy (es ++ [H3Reset id code]) c1).
      { intros F. split; [|intros j Ij; exfalso; unfold side in S; rewrite Sv in S; change (In j (c_gone c)) in Ij; rewrite (proj1 (as_plain _ _ _ S)) in Ij; destruct Ij].
        intros j x. change (m_lanes (c_in c1)) with (change (m_lanes (c_in c)) id RefH3Mind.left). rewrite change_lookup by reflexivity. destruct (j =? id); [|apply (proj1 (tidy_more _ (H3Reset id code) _ F))].
        destruct (lane_of (m_lanes (c_in c)) j) as [y|] eqn:Y; [|discriminate]. cbn [option_map]. intros [= <-] Fi. exact (proj1 (tidy_more _ (H3Reset id code) _ F) _ _ Y Fi). }
      apply event_ext with c1; [exact F1|intros Sv'; congruence|]. assert (Z : all_right (H3Reset id code) c1 (and_then (Goes c1 []) finish)) by (apply then_finish; [split; [apply ext_refl|constructor]|intros c' a [= <- _]; exact Sv]). cbn [and_then] in Z. destruct (finish c1); exact Z.
  - destruct (my_critical c id); [constructor|]. destruct (_ && _) eqn:Q; [|apply event_none]. rewrite !andb_true_iff, negb_true_iff in Q. destruct Q as [[Q1 Q2] Q3].
    apply refuse3_acts with (acts := acts) (n := count c); auto; [exact (Nf Q1 _ Q3)|]. left. exists code. now right; left.
  - unfold leave3. destruct (c_server c), (c_cut c) eqn:Ct; try apply event_none. destruct (_ <? _)%Z; [|apply event_none].
    split; [intros F; destruct (tidy_more _ H3Leave _ F) as [F1 G1]; split; [exact F1|intros j Ij; destruct (G1 j Ij) as [A|[(k & A & _)|A]]; [now left|congruence|now right; right]]|]. split; [intros _ j x Y _; exact Y|]. constructor; [discriminate|constructor].
  - unfold cancel3, known. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; cbn [negb]; [|apply event_none]. destruct (c_server c) eqn:Sv.
    + destruct (over3 c id) eqn:O; [apply event_none|]. apply refuse3_acts with (acts := acts) (n := count c); auto; [exact (Nf eq_refl _ O)|]. left. exists 0. auto.
    + destruct (got c id) eqn:G; [apply event_none|]. set (c1 := with_got (with_in c (cease (c_in c) id)) (id,Cancelled3)).
      assert (F1 : tidy es c -> tidy (es ++ [H3Cancel id]) c1).
      { intros F. split; [|intros j Ij; exfalso; unfold side in S; rewrite Sv in S; change (In j (c_gone c)) in Ij; rewrite (proj1 (as_plain _ _ _ S)) in Ij; destruct Ij].
        intros j x. change (m_lanes (c_in c1)) with (change (m_lanes (c_in c)) id RefH3Mind.left). rewrite change_lookup by reflexivity. destruct (j =? id); [|apply (proj1 (tidy_more _ (H3Cancel id) _ F))].
        destruct (lane_of (m_lanes (c_in c)) j) as [y|] eqn:Y; [|discriminate]. cbn [option_map]. intros [= <-] Fi. exact (proj1 (tidy_more _ (H3Cancel id) _ F) _ _ Y Fi). }
      change (event_right es (H3Cancel id) c (and_then (Goes c1 [H3Quit id cancelled_code]) finish)). apply event_ext with c1; [exact F1|intros Sv'; congruence|]. apply then_finish; [|intros c' a [= <- _]; exact Sv].
      split; [apply ext_refl|]. constructor; [|constructor]. split; [exact I|]. cbn [act_ok]. change (c_server c1) with (c_server c). rewrite Sv. split; [reflexivity|]. right. split; [apply in_or_app; right; now left|reflexivity].
Qed.

(** ** The error codes *)
(** What the server has done with a request: before it has answered it has
    only kept it, afterwards the service has seen it. *)
Definition seen_by c id := if replied c id then [HFH3Shutdown.Passed true] else [HFH3Shutdown.Buffered].
(** A whole request that no server could act on. *)
Definition useless c id := exists l, lane_of (m_lanes (c_in c)) id = Some l /\ whole l = true /\ forall other, ~ accepted unextended nohop other Request (l_events l).
Definition signalled c a : Prop :=
  match a with
  | H3Drop id k => c_server c = true /\ ~ HFH3Shutdown.processed (seen_by c id) /\ HFH3SignalPolicy.origin_action (seen_by c id) False (HFH3Shutdown.ResetSending k) (useless c id) False
  | H3Quit id k => if c_server c then HFH3SignalPolicy.origin_action (seen_by c id) False (HFH3Shutdown.StopReading k) (useless c id) False
      else HFH3CancelWire.client_signal False (HFH3Shutdown.StopReading k) False
  | H3Close k => graceful (all_got c = true) (CloseNow k) False
  | _ => True end.
Lemma unseen : ~ HFH3Shutdown.processed [HFH3Shutdown.Buffered].
Proof. intros [[X|[]]|[X|[]]]; discriminate. Qed.
Theorem codes_right es acts n e c a : core es acts n c -> act_ok e c a -> signalled c a.
Proof.
  intros [K S] A. unfold side in S. destruct a as [| id k|id k|rs|k]; cbn [act_ok signalled] in *; try exact I.
  - destruct A as (Sv & G & l & L & F & Rf). rewrite Sv in S. destruct (se_gone _ S _ G) as [R _]. unfold seen_by. rewrite R. split; [exact Sv|]. split; [exact unseen|].
    unfold HFH3SignalPolicy.origin_action, HFH3CancelWire.server_signal, server_code, advised. cbn [HFH3CancelWire.code_of]. split; [contradiction|]. split; [intros X; destruct (unseen X)|]. split; [|contradiction]. intros _.
    destruct Rf as [W _ N|W N|h W H _ X|code Q E|Q E|m Q Ct Le].
    + right. exists l. split; [exact L|]. split; [exact W|]. intros other (i & h & bs & [[E _]|(t & E & _)]); apply N; eexists; (split; [exact E|exact I]).
    + right. exists l. auto.
    + left. reflexivity.
    + left. reflexivity.
    + left. reflexivity.
    + left. reflexivity.
  - destruct (c_server c) eqn:Sv.
    + destruct A as [(-> & R & _)|(-> & G)]; (split; [contradiction|]).
      * intros _. discriminate.
      * destruct (se_gone _ S _ G) as [R _]. unfold seen_by. rewrite R. intros X. destruct (unseen X).
    + destruct A as (-> & _). split; [discriminate|]. left. reflexivity.
  - destruct A as (-> & _ & G). split; [exact G|]. now left.
Qed.

(** ** Runs *)
(** What a step may do besides: say why it gives up, and hand over the
    report when the connection ends. *)
Definition act3 e c a : Prop := (act_ok e c a /\ signalled c a) \/
  (a = H3Give (outcomes c) /\ c_server c = false /\ (e = H3Ends \/ exists w, c_life c = Failed3 w)) \/ exists w, a = H3Close (code3 w) /\ c_life c = Failed3 w.
Lemma ask_acts e : forall ps c c' a, each ask_one ps c = Goes c' a -> c_server c = false -> c_server c' = c_server c /\ Forall (fun x => stream_act x /\ act_ok e c' x) a /\ forall es, tidy es c -> tidy es c'.
Proof.
  induction ps as [|[k j] ps IH]; intros c c' a; cbn [each]; [intros [= <- <-] _; auto|]. unfold ask_one at 1. cbv zeta. set (id := HFH3Transport.number AtClient Bidi k). set (c0 := with_in c (enroll (c_in c) id (Reply (job_method j)))).
  destruct (say c0 id _ _ true) as [c1 a1|] eqn:Y; [|discriminate]. cbn [and_then]. destruct (each ask_one ps c1) as [c2 a2|] eqn:Z; [|discriminate]. intros [= <- <-] Sv.
  unfold say in Y. destruct (swept _ _); [|discriminate]. injection Y as <- <-. destruct (IH _ _ _ Z Sv) as (A & B & C). split; [exact A|]. split; [cbn [app]; constructor; [split; [exact I|intros _ X; rewrite A in X; change (c_server c = true) in X; congruence]|exact B]|]. intros es F. apply C. exact (tidy_enroll es c id (Reply (job_method j)) F).
Qed.
Lemma lost_acts e c l : (e = H3Ends \/ exists w, l = Failed3 w) -> Forall (act3 e (with_life c l)) (lost c).
Proof. intros H. unfold lost. destruct (c_server c) eqn:Sv; constructor; [|constructor]. right. left. split; [reflexivity|]. auto. Qed.
Lemma ends3_acts e c w : Forall (act3 e (fst (ends3 c w))) (snd (ends3 c w)).
Proof. unfold ends3. cbn [fst snd]. apply Forall_app. split; [apply lost_acts; right; eauto|]. constructor; [|constructor]. right. right. exists w. auto. Qed.
Lemma opened_fresh c0 : opened3 c0 -> c_life c0 = Waiting3 /\ m_lanes (c_in c0) = [] /\ c_gone c0 = [] /\ honest c0.
Proof.
  intros [(name & ->)|(name & jobs & E)]; [repeat split; constructor|]. unfold conn3_client in E. destruct (_ && _) eqn:J; [|discriminate]. injection E as <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  apply andb_true_iff in J as [J _]. unfold honest. apply Forall_forall. intros j I. rewrite forallb_forall in J. exact (J _ I).
Qed.
Lemma tidy_none es c : m_lanes (c_in c) = [] -> c_gone c = [] -> tidy es c.
Proof. intros E G. split; [intros id l L; rewrite E in L; discriminate|]. intros id I. rewrite G in I. destruct I. Qed.
Lemma begin_acts e es c c' a : begin3 c = Goes c' a -> m_lanes (c_in c) = [] -> c_gone c = [] -> Forall (act_ok e c') a /\ tidy es c'.
Proof.
  unfold begin3. cbn [and_then]. set (c1 := with_life c Running3). intros E M Gn. assert (F1 : tidy es c1) by (now apply tidy_none). destruct (c_server c1) eqn:Sv.
  - injection E as <- <-. split; [repeat (constructor; [discriminate|]); constructor|exact F1].
  - destruct (each ask_one _ c1) as [c2 a2|] eqn:Z; [|discriminate]. cbn [and_then] in E. destruct (ask_acts e _ _ _ _ Z Sv) as (A & B & C).
    assert (X : all_right e c2 (and_then (Goes c2 a2) finish)) by (apply then_finish; [split; [apply ext_refl|exact B]|intros x y [= <- _]; congruence]). cbn [and_then] in X.
    destruct (finish c2) as [c3 a3|]; [|discriminate]. injection E as <- <-. destruct X as [X Y]. split; [repeat (constructor; [discriminate|]); exact Y|]. apply tidy_ext with c2; [exact X|]. now apply C.
Qed.
Lemma live_acts es acts c e : sound es acts c -> c_life c = Running3 -> event_right es e c (live_step c e).
Proof.
  intros So R. pose proof (act_right _ _ _ e So R) as A. unfold live_step. destruct (running_step c e) as [c' a|]; [|constructor]. destruct A as (A & H & B). split; [exact A|]. split; [exact H|]. apply Forall_app. split; [|exact B].
  unfold tell_back. destruct (flat_map _ _); constructor; [discriminate|constructor].
Qed.
(** One state behind every run: [c1] is the last one with the connection
    open, and after it nothing goes on any stream. *)
Record kept3 c0 t c es acts c1 : Prop := {
  ke_sound : sound es acts c1;
  ke_fins : tidy es c1;
  ke_forth : forth c0 c1;
  ke_state : c = with_life c1 (c_life c);
  ke_events : exists x, events3 t = es ++ x;
  ke_acts : exists y, acts3 t = acts ++ y /\ Forall (fun a => ~ stream_act a) y }.
Definition never_open c0 (t : trace3) c := c = with_life c0 (c_life c) /\ Forall (fun a => ~ stream_act a) (acts3 t).
Lemma life_same c : c = with_life c (c_life c). Proof. now destruct c. Qed.
Theorem h3_run c0 t c : opened3 c0 -> runs3 c0 t c -> (never_open c0 t c \/ exists es acts c1, kept3 c0 t c es acts c1) /\
  forall e, Forall (act3 e (fst (conn3_did c e))) (snd (conn3_did c e)).
Proof.
  intros Op R. destruct (opened_fresh _ Op) as (W0 & M0 & Gn0 & J0).
  assert (Lo : forall c, Forall (fun a => ~ stream_act a) (lost c)) by (intros x; unfold lost; destruct (c_server x); repeat constructor; intros []).
  assert (Core : forall t c, runs3 c0 t c -> (never_open c0 t c \/ exists es acts c1, kept3 c0 t c es acts c1) -> forall e,
    let c' := fst (conn3_did c e) in let a := snd (conn3_did c e) in Forall (act3 e c') a /\ (never_open c0 (t ++ [(e,a)]) c' \/ exists es acts c1, kept3 c0 (t ++ [(e,a)]) c' es acts c1)).
  { clear t c R. intros t c R IH e. cbv zeta.
    assert (Quiet : forall c' a, c' = with_life c (c_life c') -> Forall (fun a => ~ stream_act a) a -> never_open c0 (t ++ [(e,a)]) c' \/ exists es acts c1, kept3 c0 (t ++ [(e,a)]) c' es acts c1).
    { intros c' a E F. destruct IH as [[A B]|(es & acts & c1 & [K1 K2 K3 K4 (x & K5) (y & K6 & K7)])].
      - left. split; [rewrite E; rewrite A at 1; reflexivity|]. rewrite acts3_snoc. now apply Forall_app.
      - right. exists es,acts,c1. constructor; auto; [rewrite E; rewrite K4 at 1; reflexivity|exists (x ++ [e]); now rewrite events3_snoc, K5, app_assoc|exists (y ++ a); rewrite acts3_snoc, K6, app_assoc; split; [reflexivity|now apply Forall_app]]. }
    unfold conn3_did. destruct (c_life c) as [| | |w] eqn:Li.
    - assert (C0 : waiting t /\ c = c0).
      { pose proof (coursed _ _ _ Op R) as Co. inversion Co as [t1 c1 [A|(_ & X & _)] E1 E2|t1 c1 _ X _ E1 E2|t1 c1 A E1 E2|t1 c1 e1 w A B D E1 E2|t1 c1 e1 A [B|(w & B)] E1 E2]; subst; try congruence; discriminate. }
      destruct C0 as [Wt ->]. pose proof (Quiet c0 []) as Q0.
      assert (Fail : Forall (act3 e (fst (ends3 c0 Misused))) (snd (ends3 c0 Misused)) /\ (never_open c0 (t ++ [(e,snd (ends3 c0 Misused))]) (fst (ends3 c0 Misused)) \/ exists es acts c1, kept3 c0 (t ++ [(e,snd (ends3 c0 Misused))]) (fst (ends3 c0 Misused)) es acts c1)).
      { split; [apply ends3_acts|]. apply Quiet; [reflexivity|]. cbn [ends3 snd]. apply Forall_app. split; [apply Lo|]. repeat constructor. intros []. }
      destruct e as [p|d|id code|id code| | |id]; try exact Fail.
      + destruct (bytes_eqb p alpn_h3); [|exact Fail]. destruct (begin_right (events3 t) c0 p Op (fun id => waiting_quiet t id Wt)) as (c' & a & E & S & F). rewrite E. cbn [fst snd].
        destruct (begin_acts (H3Begin p) (events3 t ++ [H3Begin p]) _ _ _ E M0 Gn0) as [A B]. split; [eapply Forall_impl; [|exact A]; intros x X; left; split; [exact X|exact (codes_right _ _ _ _ _ _ (so_core _ _ _ S) X)]|]. right. exists (events3 t ++ [H3Begin p]),a,c'.
        constructor; auto; [apply life_same|exists []; now rewrite events3_snoc, app_nil_r|exists []; rewrite acts3_snoc, (proj1 Wt), app_nil_r; auto].
      + split; [constructor|]. apply Q0; [apply life_same|constructor].
      + split; [apply lost_acts; now left|]. apply Quiet; [reflexivity|apply Lo].
      + split; [constructor|]. apply Q0; [apply life_same|constructor].
    - assert (C0 : sound (events3 t) (acts3 t) c /\ forth c0 c /\ tidy (events3 t) c).
      { pose proof (coursed _ _ _ Op R) as Co. assert (X : sound (events3 t) (acts3 t) c /\ forth c0 c) by (inversion Co as [t1 c1 [[_ A]|(A & _ & B)] E1 E2|t1 c1 _ X _ E1 E2|t1 c1 A E1 E2|t1 c1 e1 w A B D E1 E2|t1 c1 e1 A [B|(w & B)] E1 E2]; subst; try congruence; try discriminate; auto).
        destruct X as [X1 X2]. split; [exact X1|]. split; [exact X2|]. destruct IH as [[A _]|(es & acts & c1 & [K1 K2 K3 K4 (x & K5) _])].
        - apply tidy_none; rewrite A; [exact M0|exact Gn0].
        - rewrite K5, K4. apply tidy_app. exact K2. }
      destruct C0 as (So & Fo & Fi). pose proof (live_right _ _ _ e So Li) as L. pose proof (live_acts _ _ _ e So Li) as A.
      assert (E : e = H3Ends \/ e <> H3Ends) by (destruct e; auto; right; discriminate). destruct E as [->|E].
      { cbn [fst snd]. split; [apply lost_acts; now left|]. apply Quiet; [reflexivity|apply Lo]. }
      replace (match e with H3Ends => (with_life c Finished3,lost c) | _ => match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end end)
        with (match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end) by (destruct e; try reflexivity; contradiction).
      destruct (live_step c e) as [c' a|w].
      + cbn [fst snd]. destruct L as [S F], A as (A & _ & B). split; [eapply Forall_impl; [|exact B]; intros x X; left; split; [exact X|exact (codes_right _ _ _ _ _ _ (so_core _ _ _ S) X)]|]. right. exists (events3 t ++ [e]),(acts3 t ++ a),c'.
        constructor; auto; [now apply forth_trans with c|apply life_same|exists []; now rewrite events3_snoc, app_nil_r|exists []; rewrite acts3_snoc, app_nil_r; auto].
      + split; [apply ends3_acts|]. apply Quiet; [reflexivity|]. cbn [ends3 snd]. apply Forall_app. split; [apply Lo|]. repeat constructor. intros [].
    - split; [constructor|]. apply Quiet; [apply life_same|constructor].
    - split; [constructor|]. apply Quiet; [apply life_same|constructor]. }
  split.
  - induction R as [|t c e R IH]; [left; split; [apply life_same|constructor]|]. exact (proj2 (Core _ _ R IH e)).
  - intros e. apply (Core t c R). clear e. induction R as [|t c e R IH]; [left; split; [apply life_same|constructor]|]. exact (proj2 (Core _ _ R IH e)).
Qed.

(** ** Together *)
(** What every run of an HTTP/3 program keeps, whether the connection is
    open, over, or given up, and whatever the peer does. *)
Record Http3 c0 (t : trace3) c : Prop := {
  h3_state : never_open c0 t c \/ exists es acts c1, kept3 c0 t c es acts c1 /\ Facts3 es acts c1 /\
    (** both directions of an exchange have ended with FIN *)
    forall id, ended3 c1 id -> (exists d, In (H3Came d) es /\ r3_sid d = id /\ r3_fin d = true) /\ shut acts id = true;
  h3_steps : forall t1 e a t2, t = t1 ++ (e,a) :: t2 -> exists c1 c2, runs3 c0 t1 c1 /\ conn3_did c1 e = (c2,a) /\ Forall (act3 e c2) a }.
Lemma forth_honest c0 c : honest c0 -> forth c0 c -> honest c.
Proof. intros J (_ & N & B & _). unfold honest in *. now rewrite N, B. Qed.
Lemma runs_split c0 t c : runs3 c0 t c -> forall t1 e a t2, t = t1 ++ (e,a) :: t2 -> exists c1, runs3 c0 t1 c1 /\ a = snd (conn3_did c1 e).
Proof.
  induction 1 as [|t c e R IH]; intros t1 e1 a1 t2 E; [destruct t1; discriminate|]. destruct t2 as [|p t2 _] using rev_ind.
  - apply app_inj_tail in E as [-> E]. injection E as <- <-. eauto.
  - change (t1 ++ (e1,a1) :: t2 ++ [p]) with (t1 ++ ((e1,a1) :: t2) ++ [p]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [E _]. eauto.
Qed.
Theorem http3_holds c0 t c : opened3 c0 -> runs3 c0 t c -> Http3 c0 t c.
Proof.
  intros Op R. destruct (opened_fresh _ Op) as (_ & _ & _ & J0). constructor.
  - destruct (proj1 (h3_run _ _ _ Op R)) as [N|(es & acts & c1 & K)]; [now left|right]. exists es,acts,c1. split; [exact K|]. destruct K as [K1 K2 K3 _ _ _]. pose proof (forth_honest _ _ J0 K3) as J.
    pose proof (sound_facts _ _ _ K1 J) as F. split; [exact F|]. intros id E. destruct (ended_right _ _ _ _ _ (so_core _ _ _ K1) eq_refl J E) as [Nu _ (l & o & L & O & W & Wo & _)].
    split; [destruct (proj1 K2 _ _ L (proj2 (proj2 (proj2 (whole_flat _ W))))) as (es1 & d & es2 & -> & Q1 & Q2 & _); exists d; split; [apply in_or_app; right; now left|auto]|]. rewrite (co_shut _ _ _ (proj1 (so_core _ _ _ K1))). apply over_in. right. unfold replied. rewrite O. exact (proj2 (proj2 (proj2 (whole_flat _ Wo)))).
  - intros t1 e a t2 E. destruct (runs_split _ _ _ R _ _ _ _ E) as (c1 & R1 & ->). exists c1,(fst (conn3_did c1 e)). split; [exact R1|]. split; [now destruct (conn3_did c1 e)|]. exact (proj2 (h3_run _ _ _ Op R1) e).
Qed.

(** ** CONNECT *)
(** The only CONNECT requests that get an answer are those that RFC 9114
    §4.4 allows: with an authority, without a scheme or a path, and
    without a name that was not agreed on. Any other is malformed, and
    [RF_malformed] is then the ground of the reset. *)
Theorem connects_lawful c0 t c id : opened3 c0 -> runs3 c0 t c -> c_server c = true -> replied c id = true -> RefH2App.is_connect (head_at c id) = true ->
  initial_request unextended nohop noweb s_CONNECT (head_at c id).
Proof.
  intros Op R Sv Re Co. destruct (proj1 (h3_run _ _ _ Op R)) as [N|(es & acts & c1 & K)].
  - exfalso. rewrite (proj1 N) in Sv, Re. destruct Op as [(name & ->)|(name & jobs & O)]; [discriminate Re|]. change (c_server c0 = true) in Sv. exfalso. revert O. unfold conn3_client. destruct (_ && _); [|discriminate]. intros [= <-]. discriminate Sv.
  - destruct K as [K1 _ _ E _ _]. rewrite E in Sv, Re, Co |- *. pose proof (so_core _ _ _ K1) as [B S]. change (c_server c1 = true) in Sv. change (replied c1 id = true) in Re. change (RefH2App.is_connect (head_at c1 id) = true) in Co.
    change (initial_request unextended nohop noweb s_CONNECT (head_at c1 id)). unfold side in S. rewrite Sv in S. unfold replied in Re. destruct (lane_of (m_lanes (c_out c1)) id) as [o|] eqn:O; [|discriminate].
    destruct (se_said _ S _ _ O) as (l & h & L & H & A). destruct (answered_said _ _ _ _ A Re) as (i & b & _ & _ & _ & X). unfold head_at in *. rewrite L, H in *. destruct X as [(_ & T & _)|(N & _)]; [now apply tunnel_right|congruence].
Qed.

(** The other direction. A whole CONNECT that RFC 9114 §4.4 does not allow
    is always answered with a stream error of type H3_MESSAGE_ERROR. What
    is supposed is about the state of the run alone: the stream has been
    read to its end, which also says that neither side had taken it back,
    and its head asks for CONNECT. *)
Lemma over_lane es acts c id : sound es acts c -> c_server c = true -> over3 c id = true -> exists l, lane_of (m_lanes (c_in c)) id = Some l /\ frozen l = true.
Proof.
  intros So Sv O. pose proof (proj2 (so_core _ _ _ So)) as S. unfold side in S. rewrite Sv in S. apply over_in in O as [O|O].
  - destruct (se_gone _ S _ O) as (_ & l & L & F). eauto.
  - unfold replied in O. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:X; [|discriminate]. destruct (se_said _ S _ _ X) as (l & h & L & _ & [(i & _ & A)]). rewrite O in A. destruct A as (b & F & _). eauto.
Qed.
Lemma shut_still id a : Forall (fun x => ~ stream_act x) a -> shut a id = false.
Proof. induction 1 as [|x a N _ IH]; [reflexivity|]. change (shut (x :: a) id) with (shut1 id x || shut a id). rewrite IH. destruct x; cbn [stream_act] in N; try tauto; reflexivity. Qed.
Lemma running_sound c0 t c : opened3 c0 -> runs3 c0 t c -> c_life c = Running3 -> sound (events3 t) (acts3 t) c.
Proof.
  intros Op R Li. destruct (opened_fresh _ Op) as (W0 & _). pose proof (coursed _ _ _ Op R) as Co.
  inversion Co as [t1 c1 [(_ & A)|(A & _)] E1 E2|t1 c1 _ X _ E1 E2|t1 c1 A E1 E2|t1 c1 e1 w A B D E1 E2|t1 c1 e1 A [B|(w & B)] E1 E2]; subst; try congruence; try discriminate; exact A.
Qed.
Lemma waiting_mute c0 t c : opened3 c0 -> runs3 c0 t c -> c_life c = Waiting3 -> acts3 t = [].
Proof.
  intros Op R Li. pose proof (coursed _ _ _ Op R) as Co.
  inversion Co as [t1 c1 [((A & _) & _)|(_ & A & _)] E1 E2|t1 c1 _ X _ E1 E2|t1 c1 A E1 E2|t1 c1 e1 w A B D E1 E2|t1 c1 e1 A [B|(w & B)] E1 E2]; subst; try congruence; discriminate.
Qed.
Lemma server_kept c0 t c : opened3 c0 -> runs3 c0 t c -> c_server c = c_server c0.
Proof.
  intros Op R. destruct (proj1 (h3_run _ _ _ Op R)) as [[N _]|(es & acts & c1 & K)]; [now rewrite N|]. rewrite (ke_state _ _ _ _ _ _ K). exact (proj1 (ke_forth _ _ _ _ _ _ K)).
Qed.
(** The request on the stream [id] has been read to its end, and it is a
    CONNECT that HF does not take for a request. *)
Definition bad_tunnel c id := exists l h, lane_of (m_lanes (c_in c)) id = Some l /\ whole l = true /\ head_of l = Some h /\ RefH2App.is_connect h = true /\
  ~ initial_request unextended nohop noweb s_CONNECT h.
Theorem connects_refused c0 t c id : opened3 c0 -> runs3 c0 t c -> c_server c = true -> bad_tunnel c id -> In (H3Drop id malformed_code) (acts3 t) /\ replied c id = false.
Proof.
  intros Op R Sv Bad. split.
  2: { destruct (replied c id) eqn:Re; [exfalso|reflexivity]. destruct Bad as (l & h & L & _ & H & C & N). apply N. assert (E : head_at c id = h) by (unfold head_at; now rewrite L, H).
    rewrite <- E. apply (connects_lawful c0 t); auto. now rewrite E. }
  destruct (opened_fresh _ Op) as (W0 & M0 & G0 & J0).
  induction R as [|t c e R IH]; [destruct Bad as (l & h & L & _); rewrite M0 in L; discriminate|].
  rewrite acts3_snoc. apply in_or_app. pose proof (R3_step _ _ _ e R) as R'. destruct (shut (acts3 t) id) eqn:Sh.
  - left. assert (Sc : c_server c = true) by (rewrite (server_kept _ _ _ Op R), <- (server_kept _ _ _ Op R'); exact Sv).
    assert (Same : (c_server (fst (conn3_did c e)) = c_server c) /\ (bad_tunnel (fst (conn3_did c e)) id -> bad_tunnel c id)); [|destruct Same as [S1 S2]; apply IH; [congruence|auto]].
    unfold conn3_did. destruct (c_life c) as [| | |w] eqn:Li; [exfalso; rewrite (waiting_mute _ _ _ Op R Li) in Sh; discriminate| |split; auto..].
    pose proof (running_sound _ _ _ Op R Li) as So. pose proof (live_right _ _ _ e So Li) as Fo. pose proof (live_acts _ _ _ e So Li) as A.
    assert (Go : let r := match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end in c_server (fst r) = c_server c /\ (bad_tunnel (fst r) id -> bad_tunnel c id)).
    { cbv zeta. destruct (live_step c e) as [c' a|w]; [|split; auto]. cbn [fst]. destruct Fo as [_ (F1 & _)], A as (_ & Ho & _). split; [exact F1|]. intros (l & h & L & X). exists l,h. split; [|exact X].
      rewrite (co_shut _ _ _ (proj1 (so_core _ _ _ So))) in Sh. destruct (over_lane _ _ _ _ So Sc Sh) as (y & Y & Fz). pose proof (Ho Sc _ _ Y Fz) as Z. congruence. }
    destruct e; exact Go.
  - right. destruct (proj1 (h3_run _ _ _ Op R')) as [[N _]|(es & acts & c1 & K)]; [exfalso; destruct Bad as (l & h & L & _); rewrite N in L; change (lane_of (m_lanes (c_in c0)) id = Some l) in L; rewrite M0 in L; discriminate|].
    pose proof (proj2 (h3_run _ _ _ Op R) e) as A. set (c' := fst (conn3_did c e)) in *. set (a := snd (conn3_did c e)) in *.
    destruct Bad as (l & h & L & W & H & C & N). destruct K as [So _ _ E _ (y & Ey & Qy)]. pose proof (so_core _ _ _ So) as K. pose proof (proj1 K) as B.
    assert (L1 : lane_of (m_lanes (c_in c1)) id = Some l) by (rewrite E in L; exact L). assert (Sv1 : c_server c1 = true) by (rewrite E in Sv; exact Sv).
    assert (Nr : replied c' id = false).
    { destruct (replied c' id) eqn:Re; [exfalso|reflexivity]. assert (Eh : head_at c' id = h) by (unfold head_at; now rewrite L, H). apply N. rewrite <- Eh. apply (connects_lawful c0 _ _ _ Op R'); auto. now rewrite Eh. }
    assert (Sa : shut a id = true).
    { assert (O : over3 c1 id = true).
      { pose proof (content_done _ _ _ _ K (so_content _ _ _ So) _ _ L1) as U. rewrite Sv1 in U. apply over_in. destruct (U (or_introl W)); auto. }
      rewrite <- (co_shut _ _ _ B) in O. assert (X : shut (acts3 (t ++ [(e,a)])) id = true) by (rewrite Ey, shut_app, O; reflexivity). rewrite acts3_snoc, shut_app, Sh in X. exact X. }
    unfold shut in Sa. apply existsb_exists in Sa as (x & I & X). rewrite Forall_forall in A. pose proof (A _ I) as Ax.
    destruct x as [i b [|]|i k|i k|rs|k]; cbn [shut1] in X; try discriminate X; apply Nat.eqb_eq in X; subst i; destruct Ax as [[Ax _]|[(Q & _)|(w & Q & _)]]; try discriminate; cbn [act_ok] in Ax.
    + rewrite (Ax eq_refl Sv) in Nr. discriminate.
    + destruct Ax as (_ & _ & l2 & L2 & _ & Gr). assert (l2 = l) as -> by congruence. destruct (whole_flat _ W) as (_ & _ & Q & _). destruct Gr as [_ Q1 _|_ _|h2 _ Q1 Q2 _|code Q1 _|Q1 _|n Q1 _ _]; try congruence.
Qed.
