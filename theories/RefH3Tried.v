(** When the controller inside the layer gives up.

    Its reasons are about what it has been told, not about what the peer
    has sent. Here they are carried back: each is a reason on the octets of
    the peer ([RefH3Blame.told_off]), and those that would be this
    program's own doing do not occur. The controller never finds fault with
    a request stream, for the layer has read it before; it never sees an
    encoder stream or a decoder stream; and what it objects to on the
    control stream is there on the peer's control stream too. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Support RefH3Conform RefH3Acts RefH3Pair RefH3Whole RefH3Press RefH3Joint RefH3Dynamic
  RefH3Follow RefH3Link RefH3Inlet RefH3Heeds RefH3Lone RefH3Relay RefH3Sends RefH3Encodes RefH3Writes RefH3Clean RefH3Blame.
Import ListNotations.
Local Abbreviation req := (identifiers AtClient Bidi).
Local Abbreviation uni_ := (fun y id => identifiers (opposite (me (y_base y))) Uni id).

(** ** The control stream *)
(** What this side's reading of the control stream says does not hang on
    the peer's settings. *)
Lemma same_step who p q g m f : (forall st, transition (plain who) (Active p g m) f (Live st) -> exists g' m', st = Active p g' m' /\ transition (plain who) (Active q g m) f (Live (Active q g' m'))) /\
  (forall r, transition (plain who) (Active p g m) f (Fatal r) -> transition (plain who) (Active q g m) f (Fatal r)).
Proof.
  unfold transition. destruct (placement (receiver (plain who)) Control f); [|split; [discriminate|auto]]. destruct f; try (split; [discriminate|auto; fail]).
  - split; [intros st [[C E]|[_ E]]; [injection E as ->; exists g,m; auto|discriminate]|intros r [[_ E]|[C E]]; [discriminate|right; auto]].
  - unfold goaway_update. destruct (HFGoaway.receive _ _ _ _); (split; [intros st E; try discriminate; injection E as ->; eexists _,_; split; reflexivity|intros r E; try discriminate; exact E]).
  - unfold increase. destruct (max_update m id); (split; [intros st E; try discriminate; injection E as ->; eexists _,_; split; reflexivity|intros r E; try discriminate; exact E]).
  - split; [intros st [= ->]; exists g,m; auto|discriminate].
Qed.
Lemma never_first who r g : ~ refused_frame who NeedSettings (put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) my_settings) ++ g) r.
Proof.
  destruct (settings_back who g) as [R T]. intros [[E _]|(f & z & E & Tr)]; [congruence|]. rewrite R in E. injection E as <- _. cbn [transition] in T, Tr.
  destruct Tr as [(p & _ & X)|[B _]]; [discriminate|]. destruct T as [(p & C & _)|[_ X]]; [|discriminate]. destruct B as [B|(q & _ & B)]; [|apply B; exact I].
  inversion B as [i v I P|N|]; subst.
  - destruct I as [I|[I|[]]]; injection I as <- <-; cbn in P; intuition discriminate.
  - apply N. repeat constructor; cbn; intuition discriminate.
Qed.
Local Abbreviation hello_frame := (put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) my_settings)).
(** Behind the SETTINGS both readings go the same way. *)
Lemma hello_drunk who b ps g st0 : read_one Open b = Next (FSettings ps) g -> enter who NeedSettings (FSettings ps) = Live st0 -> forall st y, drunk who NeedSettings (hello_frame ++ g) st y ->
  (st = NeedSettings /\ y = hello_frame ++ g) \/ exists p q g' m, st = Active p g' m /\ drunk who NeedSettings b (Active q g' m) y.
Proof.
  intros R En. induction 1 as [|st1 y f z st2 _ IH R1 T U]; [now left|]. right. destruct IH as [[-> ->]|(p & q & g' & m & -> & D)].
  - destruct (settings_back who g) as [R2 _]. rewrite R2 in R1. injection R1 as <- <-. destruct (first_is_settings _ _ _ T) as (fs & p & _ & _ & ->).
    pose proof (enter_right who NeedSettings (FSettings ps)) as T0. rewrite En in T0. destruct (first_is_settings _ _ _ T0) as (fs0 & q & _ & _ & ->). exists p,q,None,None. split; [reflexivity|].
    exact (DR_next _ _ _ _ _ _ _ _ (DR_here _ _ _) R T0 (enter_undoubled _ _ _ _ En)).
  - destruct (same_step who p q g' m f) as [S _]. destruct (S _ T) as (g2 & m2 & -> & T2). exists p,q,g2,m2. split; [reflexivity|]. exact (DR_next _ _ _ _ _ _ _ _ D R1 T2 U).
Qed.
Lemma hello_refused who b ps g st0 : read_one Open b = Next (FSettings ps) g -> enter who NeedSettings (FSettings ps) = Live st0 -> forall st y r, drunk who NeedSettings (hello_frame ++ g) st y -> refused_frame who st y r ->
  exists st' y', drunk who NeedSettings b st' y' /\ refused_frame who st' y' r.
Proof.
  intros R En st y r D F. destruct (hello_drunk _ _ _ _ _ R En _ _ D) as [[-> ->]|(p & q & g' & m & -> & D')]; [destruct (never_first _ _ _ F)|]. exists (Active q g' m),y. split; [exact D'|].
  destruct F as [F|(f & z & R1 & T)]; [now left|]. right. exists f,z. split; [exact R1|]. exact (proj2 (same_step who p q g' m f) _ T).
Qed.
(** What the controller hears of a stream has the kind that the stream has,
    and a refusal of a control frame carries over. *)
Lemma greets_typed who X x k r : greets who X x -> RefH3Door.typed x k r -> (k = Control /\ exists b, RefH3Door.typed X Control b /\ forall st y f, drunk who NeedSettings r st y -> refused_frame who st y f -> exists st' y', drunk who NeedSettings b st' y' /\ refused_frame who st' y' f) \/ (k <> Control /\ RefH3Door.typed X k r).
Proof.
  assert (Z : forall w, RefH3Door.typed (vint 0 ++ w) Control w) by (intros w; unfold RefH3Door.typed, read_type; rewrite vint_read by (unfold vlimit; lia); reflexivity).
  intros [|b T|ps b rest st T R En] Ty.
  - assert (D : k = Control \/ k <> Control) by (destruct k; auto; right; discriminate). destruct D as [->|D]; [left; split; [reflexivity|]; exists r; split; [exact Ty|]; eauto|right; auto].
  - destruct (typed_same _ _ _ _ _ Ty (Z b)) as [-> ->]. left. split; [reflexivity|]. exists b. split; [exact T|]. eauto.
  - unfold my_hello in Ty. rewrite <- app_assoc in Ty. destruct (typed_same _ _ _ _ _ Ty (Z _)) as [-> ->]. left. split; [reflexivity|]. exists b. split; [exact T|]. exact (fun st y f => hello_refused _ _ _ _ _ R En st y f).
Qed.
Theorem faulted_carried who seen id X x over b : greets who X x -> faulted who seen id x over b -> faulted who seen id X over b.
Proof.
  intros G. assert (Ct : forall f, (exists rest st y, RefH3Door.typed x Control rest /\ drunk who NeedSettings rest st y /\ refused_frame who st y f) -> exists rest st y, RefH3Door.typed X Control rest /\ drunk who NeedSettings rest st y /\ refused_frame who st y f).
  { intros f (r & st & y & T & D & R). destruct (greets_typed _ _ _ _ _ G T) as [(_ & b0 & T0 & C)|[N _]]; [|contradiction]. destruct (C _ _ _ D R) as (st' & y' & D' & R'). exists b0,st',y'. auto. }
  assert (Kd : forall k r, RefH3Door.typed x k r -> exists r', RefH3Door.typed X k r') by (intros k r T; destruct (greets_typed _ _ _ _ _ G T) as [(-> & b0 & T0 & _)|[_ T0]]; eauto).
  destruct b as [f]. destruct f; cbn [faulted]; try (apply Ct).
  all: try (intros [O (k & C & [I|(r & T)])]; (split; [exact O|]); exists k; (split; [exact C|]); [now left|right; eauto]; fail).
  - intros (k & r & T & N & R). destruct (Kd _ _ T) as (r' & T'). exists k,r'. auto.
  - intros [(r & T)|H]; [left; eauto|right; now apply Ct].
Qed.

(** ** The other streams *)
Lemma nothing_typed k r : ~ RefH3Door.typed [] k r. Proof. discriminate. Qed.
(** A stream of this type is none that the controller hears of, unless
    octets have come behind the end of a stream. *)
Lemma no_coder es ies y id k r : relayed es ies y -> filed es y -> uni_ y id -> RefH3Door.typed (heard ies id) k r -> ~ plain_kind k -> past_end es.
Proof.
  intros Re F U T N. pose proof (rl_uni _ _ _ Re id U) as W. destruct (way_of (y_ways y) id) as [b|b| |b|b] eqn:Wy; try (destruct W as [E _]; rewrite E in T; destruct (nothing_typed _ _ T)).
  destruct W as [G _]. destruct (greets_typed _ _ _ _ _ G T) as [(-> & _)|[_ T']]; [destruct N; split; discriminate|].
  destruct (fl_straight _ _ F _ Wy) as [P|[[_ X]|(k' & (r' & X) & Pl)]]; [exact P|destruct (X _ _ T')|]. destruct (typed_same _ _ _ _ _ T' X) as [-> _]. contradiction.
Qed.
Lemma kind_carried es ies y id k : relayed es ies y -> uni_ y id -> kind_told ies id k -> kind_told es id k.
Proof.
  intros Re U (r & T). pose proof (rl_uni _ _ _ Re id U) as W. destruct (way_of (y_ways y) id) as [b|b| |b|b]; try (destruct W as [E _]; rewrite E in T; destruct (nothing_typed _ _ T)).
  destruct W as [G _]. destruct (greets_typed _ _ _ _ _ G T) as [(-> & b & T' & _)|[_ T']]; [exists b|exists r]; assumption.
Qed.
Section Carried.
Variables (c0 : conn3) (t : trace3) (es : list event3) (y y1 : dyn3) (e e' : event3) (w : why3) (A : list action3).
Local Abbreviation c := (y_base y).
Local Abbreviation es' := (es ++ [e]).
Local Abbreviation ies' := (events3 t ++ [e']).
Hypothesis Op : opened3 c0.
Hypothesis Al : alive c0 t c.
Hypothesis St : stopped c e' w.
Hypothesis Bs : y_base y1 = c.
Hypothesis Re : relayed es' ies' y1.
Hypothesis Fl : filed es' y1.
(** The event of the layer and the one that it makes of it. *)
Hypothesis Cl : forall id, closing e' id -> closing e id.
Hypothesis Sp : forall id code, e' = H3Stopped id code -> e = H3Stopped id code.
Hypothesis Th : forall id, ((exists d, e' = H3Came d /\ r3_sid d = id) \/ exists code, e' = H3Reset id code) -> (exists d, e = H3Came d /\ r3_sid d = id) \/ exists code, e = H3Reset id code.
Hypothesis Ou : outside c e' -> outside c e.
Theorem ground_carried : (forall id f, w <> Flawed id f) -> past_end es' \/ told_off (y_room y) (y_wait y) es A c e w.
Proof.
  intros Nf. pose proof (stops_grounded _ _ _ _ _ Op Al St) as G. assert (Me : me (y_base y1) = me c) by now rewrite Bs.
  assert (Un : forall id, identifiers (opposite (me c)) Uni id -> uni_ y1 id) by (intros id U; now rewrite Me).
  assert (Enc : forall seen u v, instruction_at (me c) ies' seen u v -> past_end es').
  { intros seen u v (id & r & U & _ & T & _). apply (no_coder _ _ _ id _ _ Re Fl (Un _ U) T). intros [X _]. now apply X. }
  destruct w as [id b| | | |id f|id|id| |]; cbn [ground told_off] in *.
  - destruct G as [U F]. right. split; [exact U|]. pose proof (rl_uni _ _ _ Re id (Un _ U)) as W.
    assert (Sn : forall j k, In (j,k) (d_kinds (c_door c)) -> identifiers (opposite (me c)) Uni j /\ kind_told es' j k).
    { intros j k I. destruct Al as [[_ E]|(So & R & _)]; [unfold stopped in St; rewrite E in St, I; destruct (opened_fresh _ Op) as (X & _); rewrite X in St; exfalso; clear -St I Op E; revert I; destruct Op as [(name & ->)|(name & jobs & J)]; [intros []|unfold conn3_client in J; destruct (_ && _); [|discriminate]; injection J as <-; intros []]|].
      pose proof (co_door _ _ _ (proj1 (so_core _ _ _ So))) as D. pose proof (dr_numbers _ _ _ D _ _ I) as Uj. destruct (dr_typed _ _ _ D _ _ I) as (r & T & _). split; [exact Uj|].
      apply (kind_carried es' ies' y1 j k Re (Un _ Uj)). apply told_more. now exists r. }
    exists (d_kinds (c_door c)). split; [exact Sn|]. assert (Ov : faulted (me c) (d_kinds (c_door c)) id (heard ies' id) (closing e id) b).
    { destruct b as [g]. destruct g; try exact F. destruct F as [O F]. split; [now apply Cl|exact F]. }
    destruct (way_of (y_ways y1) id) as [z|z| |z|z]; try (destruct W as [W _]; rewrite W in Ov; revert Ov; clear; destruct b as [g]; destruct g; cbn [faulted]; intros H;
      repeat match goal with H : _ /\ _ |- _ => destruct H | H : ex _ |- _ => destruct H | H : _ \/ _ |- _ => destruct H | T : RefH3Door.typed [] _ _ |- _ => destruct (nothing_typed _ _ T) end; split; [assumption|eauto]).
    destruct W as [W _]. rewrite Me in W. exact (faulted_carried _ _ _ _ _ _ _ W Ov).
  - destruct G as (seen & u & v & I & _). left. exact (Enc _ _ _ I).
  - destruct G as (seen & u & v & I & _). left. exact (Enc _ _ _ I).
  - destruct G as (id & r & v & f & z & U & T & _). left. apply (no_coder _ _ _ id _ _ Re Fl (Un _ U) T). intros [_ X]. now apply X.
  - destruct (Nf _ _ eq_refl).
  - destruct G as (M & code & E). right. split; [tauto|]. exists code. now apply Sp.
  - destruct G as (Sv & M & X). right. auto.
  - right. auto.
  - destruct G.
Qed.
End Carried.

(** ** Which way the request streams go *)
Lemma grown_lookup a b : Forall2 grown a b -> forall id l', lane_of b id = Some l' -> exists l, lane_of a id = Some l /\ grown l l'.
Proof.
  induction 1 as [|x x' a b G F IH]; intros id l'; [discriminate|]. unfold lane_of in *. cbn [find]. pose proof G as ((E & _) & _). rewrite E. destruct (_ =? _); [intros [= <-]; eauto|apply IH].
Qed.
Lemma refresh_lanes y0 m y1 pre inn : refresh y0 m = Brings y1 pre inn -> forall id l', lane_of (m_lanes (y_in y1)) id = Some l' -> exists l, lane_of (m_lanes m) id = Some l /\ l_dir l' = l_dir l.
Proof.
  unfold refresh. destruct (swept _ _) as [m1|[i f]] eqn:S; [|discriminate]. intros [= <- _ _] id l'. cbn [set_in y_in]. assert (E : m_lanes (counted m1) = m_lanes m1) by (unfold counted; now destruct (owes_count _)). rewrite E. intros L.
  destruct (grown_lookup _ _ (swept_grown _ _ _ S) _ _ L) as (l & L0 & ((_ & D & _) & _)). eauto.
Qed.
Lemma inlet_ways es y e y1 pre inn : fins es (y_in y) -> ways_in y -> inlet y e = Brings y1 pre inn -> ways_in y1.
Proof.
  intros Fi W. assert (Sm : forall z, y_base z = y_base y -> y_in z = y_in y -> ways_in z) by (intros z E1 E2; unfold ways_in; now rewrite E1, E2).
  assert (Q : forall z, Brings y [] [z] = Brings y1 pre inn -> ways_in y1) by (now intros z [= <- _ _]).
  assert (Rf : forall m, (forall j l, lane_of (m_lanes m) j = Some l -> way_in (y_base y) j (l_dir l)) -> forall y0, y_base y0 = y_base y -> refresh y0 m = Brings y1 pre inn -> ways_in y1).
  { intros m G y0 E R id l' L. destruct (refresh_ids _ _ _ _ _ R) as (Eb & _). rewrite Eb, E. destruct (refresh_lanes _ _ _ _ _ R _ _ L) as (l & L0 & ->). eauto. }
  destruct e as [p|d|id code|id code| | |id]; cbn [inlet]; try (now apply Q).
  - destruct (peer_uni _ _).
    + assert (S : forall b f, straight y (r3_sid d) b f = Brings y1 pre inn -> ways_in y1) by (intros b f [= <- _ _]; now apply Sm).
      assert (T : forall v f, came_typed y (r3_sid d) v f = Brings y1 pre inn -> ways_in y1).
      { intros v f. destruct v as [b|b| |b|b]; cbn [came_typed]; try (now intros [= <- _ _]).
        - unfold greeting_came. assert (Wt : (if f then straight y (r3_sid d) (vint 0 ++ b) f else Brings (set_ways y ((r3_sid d,Greeting b) :: y_ways y)) [] []) = Brings y1 pre inn -> ways_in y1) by (destruct f; [apply S|intros [= <- _ _]; now apply Sm]).
          destruct (read_one Open b) as [| | | |g z]; try exact Wt; try (apply S). destruct g; try (apply S). destruct (enter _ _ _); [|apply S]. destruct (adopt _ _) as [e x]. set (hz := my_hello ++ z). intros [= <- _ _]. now apply Sm.
        - destruct f; [discriminate|]. unfold instructions_came. destruct (instruct _ _ _ _) as [[m z]|] eqn:I; [|discriminate]. apply Rf; [|reflexivity]. replace (m_lanes m) with (m_lanes (y_in y)); [exact W|]. symmetry. clear -I. revert I. generalize (S (length b)) as n. intros n. generalize (y_in y) as m0. revert b.
          induction n as [|n IH]; intros b m0; cbn [instruct]; [now intros [= <- _]|]. destruct (read_instruction _ _) as [[cmd r]|]; [|destruct (short b); [now intros [= <- _]|discriminate]]. destruct (apply_instruction _ _); [|discriminate]. intros E. now rewrite (IH _ _ E).
        - destruct f; [discriminate|]. unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] z]|]; [|discriminate]. intros [= <- _ _]. now apply Sm. }
      unfold came_uni. cbv zeta. destruct (way_of _ _) as [b|b| |b|b]; try (apply T); [|now apply Q].
      assert (Un : (if r3_fin d then straight y (r3_sid d) (b ++ r3_data d) (r3_fin d) else Brings (set_ways y ((r3_sid d,Untyped (b ++ r3_data d)) :: y_ways y)) [] []) = Brings y1 pre inn -> ways_in y1) by (destruct (r3_fin d); [apply S|intros [= <- _ _]; now apply Sm]).
      destruct (read_type _ _ _) as [| |k z]; [exact Un|exact Un|]. destruct k; try (apply S); (destruct (existsb _ _); [discriminate|apply T]).
    + destruct (request_id _); [|now apply Q]. unfold came_request. cbv zeta. destruct (lane_of (m_lanes (y_in y)) (r3_sid d)) as [q|] eqn:La.
      * destruct (l_quit q); [now intros [= <- _ _]|]. apply Rf; [|reflexivity]. apply (poured_fine y (r3_sid d) (r3_data d) (r3_fin d) (es ++ [H3Came d])); auto; [intros j x L X; apply finned_app_iff; left; exact (Fi _ _ L X)|intros X; apply finned_app_iff; right; now apply finned_came].
      * destruct (c_server (y_base y)) eqn:Sv; [|now apply Q]. apply Rf; [|reflexivity]. apply (poured_fine y (r3_sid d) (r3_data d) (r3_fin d) (es ++ [H3Came d])); auto; [intros j x L X; apply finned_app_iff; left; exact (Fi _ _ L X)|intros X; apply finned_app_iff; right; now apply finned_came].
  - destruct (way_of _ _); try discriminate; now apply Q.
  - destruct (_ =? _); [discriminate|now apply Q].
Qed.
Lemma follow_ways c m ls : (forall j l, lane_of (m_lanes m) j = Some l -> way_in c j (l_dir l)) -> Forall (fun l => way_in c (l_id l) (l_dir l)) ls -> forall j l, lane_of (m_lanes (follow m ls)) j = Some l -> way_in c j (l_dir l).
Proof.
  revert m. induction ls as [|q ls IH]; intros m W F; [exact W|]. inversion F as [|? ? F1 F2]; subst. apply (IH (follow1 m q)); [|exact F2]. clear IH.
  unfold follow1. set (m0 := match lane_of (m_lanes m) (l_id q) with Some _ => m | None => _ end).
  assert (W0 : forall j l, lane_of (m_lanes m0) j = Some l -> way_in c j (l_dir l)).
  { unfold m0. destruct (lane_of (m_lanes m) (l_id q)) eqn:L; [exact W|]. intros j l. cbn [enroll m_lanes]. rewrite lane_app. destruct (lane_of (m_lanes m) j) as [x|] eqn:Lj; [intros [= <-]; eauto|]. unfold lane_of. cbn [find new_lane l_id]. destruct (Nat.eqb_spec (l_id q) j) as [<-|]; [|discriminate]. intros [= <-]. exact F1. }
  clearbody m0. destruct (lane_of (m_lanes m0) (l_id q)) as [l'|]; [|exact W0]. destruct (_ && _); [|exact W0]. intros j l. cbn [cease m_lanes]. rewrite change_lookup by reflexivity.
  destruct (_ =? _); [|apply W0]. destruct (lane_of (m_lanes m0) j) as [x|] eqn:Lj; [|discriminate]. cbn [option_map]. intros [= <-]. exact (W0 _ _ Lj).
Qed.
Lemma way_same c c' id dir : c_server c' = c_server c -> c_jobs c' = c_jobs c -> way_in c' id dir <-> way_in c id dir.
Proof. unfold way_in. now intros -> ->. Qed.
Lemma way_once c id a b : way_in c id a -> way_in c id b -> a = b.
Proof. unfold way_in. destruct (c_server c); [congruence|]. intros (j & J & ->) (i & I & ->). congruence. Qed.

(** ** Where the controller stops *)
Lemma stops_here c0 t c e w : opened3 c0 -> runs3 c0 t c -> live c -> c_life (fst (conn3_did c e)) = Failed3 w -> alive c0 t c /\ stopped c e w /\ conn3_did c e = ends3 c w.
Proof.
  intros Op R L F. pose proof (live_alive _ _ _ Op R L) as Al. split; [exact Al|]. destruct (opened_fresh _ Op) as (Wt & _). destruct L as [L|L].
  - assert (C : c = c0) by (destruct Al as [[_ E]|(_ & X & _)]; [exact E|congruence]). unfold conn3_did, stopped in *. rewrite L in *. destruct e as [p| | | | | |i]; cbn [ends3 fst with_life c_life] in F; try discriminate; try congruence.
    + destruct (bytes_eqb p alpn_h3) eqn:P.
      * exfalso. rewrite C in F. destruct (begin_right (events3 []) c0 p Op (fun _ => eq_refl)) as (c2 & a2 & B2 & S & _). rewrite B2 in F. cbn [fst] in F. pose proof (so_life _ _ _ S) as Lf. unfold lifeful in Lf. destruct (c_server c2); [|destruct (all_got c2)]; congruence.
      * injection F as <-. split; [|reflexivity]. split; [reflexivity|]. split; [intros q [= <-]; exact P|]. split; [now intros [|(? & ?)]|discriminate].
    + injection F as <-. split; [|reflexivity]. split; [reflexivity|]. split; [discriminate|]. split; [now intros [|(? & ?)]|discriminate].
    + injection F as <-. split; [|reflexivity]. split; [reflexivity|]. split; [discriminate|]. split; [now intros [|(? & ?)]|discriminate].
    + injection F as <-. split; [|reflexivity]. split; [reflexivity|]. split; [discriminate|]. split; [now intros [|(? & ?)]|discriminate].
  - assert (So : sound (events3 t) (acts3 t) c) by (destruct Al as [[_ ->]|(A & _)]; [congruence|exact A]). assert (Ne : e <> H3Ends) by (intros ->; unfold conn3_did in F; rewrite L in F; discriminate).
    pose proof (live_right _ _ _ e So L) as Lr. assert (D : conn3_did c e = match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end) by (unfold conn3_did; rewrite L; destruct e; try reflexivity; contradiction).
    rewrite D in *. unfold stopped. rewrite L. destruct (live_step c e) as [c' a|w1].
    + exfalso. destruct Lr as [S _]. pose proof (so_life _ _ _ S) as Lf. unfold lifeful in Lf. cbn [fst] in F. destruct (c_server c'); [|destruct (all_got c')]; congruence.
    + cbn [ends3 fst with_life c_life] in F. injection F as <-. auto.
Qed.
Lemma feed_over c : ~ live c -> forall es, feed c es = (c,[]).
Proof. intros N. induction es as [|e es IH]; [reflexivity|]. cbn [feed]. rewrite (over_stays _ e N), IH. reflexivity. Qed.
Lemma feed_stops c0 : opened3 c0 -> forall inn t c w, runs3 c0 t c -> live c -> c_life (fst (feed c inn)) = Failed3 w ->
  exists a e' b, inn = a ++ e' :: b /\ runs3 c0 (t ++ fed c a) (fst (feed c a)) /\ live (fst (feed c a)) /\ stopped (fst (feed c a)) e' w /\ alive c0 (t ++ fed c a) (fst (feed c a)) /\ fst (feed c inn) = with_life (fst (feed c a)) (Failed3 w).
Proof.
  intros Op. induction inn as [|e inn IH]; intros t c w R L F; cbn [feed] in *; [destruct L; cbn in F; congruence|].
  pose proof (R3_step _ _ _ e R) as R1. destruct (conn3_did c e) as [c1 a1] eqn:D. destruct (feed c1 inn) as [c2 a2] eqn:Fe. cbn [fst snd] in *.
  destruct (c_life c1) as [| | |w1] eqn:L1.
  1,2: destruct (IH _ _ w R1 ltac:(first [now left|now right])) as (a & e' & b & -> & A1 & A2 & A3 & A4 & A5); [now rewrite Fe|]; exists (e :: a),e',b; (split; [reflexivity|]); cbn [feed fed]; rewrite D; cbn [fst snd]; destruct (feed c1 a) as [c3 a3]; cbn [fst] in *;
    rewrite <- app_assoc in A1, A4; cbn [app] in A1, A4; rewrite Fe in A5; auto.
  - exfalso. rewrite (feed_over c1) in Fe by (intros [X|X]; congruence). injection Fe as <- _. congruence.
  - rewrite (feed_over c1) in Fe by (intros [X|X]; congruence). injection Fe as <- _. rewrite L1 in F. injection F as ->. destruct (stops_here _ _ _ e w Op R L) as (Al & S & E); [now rewrite D|]. exists [],e,inn. cbn [feed fed fst app]. rewrite app_nil_r.
    split; [reflexivity|]. split; [exact R|]. split; [exact L|]. split; [exact S|]. split; [exact Al|]. rewrite D in E. unfold ends3 in E. now injection E as -> _.
Qed.
