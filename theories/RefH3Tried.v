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

(** ** The request streams *)
Lemma each_stops {X} (k : conn3 -> X -> result3) : (forall c x w, k c x = Stops w -> w = Stuck) -> forall l c w, each k l c = Stops w -> w = Stuck.
Proof.
  intros K. induction l as [|x l IH]; intros c w; cbn [each]; [discriminate|]. unfold and_then. destruct (k c x) as [c1 a|v] eqn:E; [|intros [= <-]; exact (K _ _ _ E)]. destruct (each k l c1) eqn:E1; [discriminate|]. intros [= <-]. exact (IH _ _ E1).
Qed.
Lemma say_stops c id dir data fin w : say c id dir data fin = Stops w -> w = Stuck.
Proof. unfold say. destruct (swept _ _); [discriminate|now intros [= <-]]. Qed.
Lemma settle_stops c w : settle c = Stops w -> (exists id f, w = Flawed id f) \/ w = Stuck.
Proof.
  unfold settle. destruct (swept _ _) as [m|[i f]]; [|intros [= <-]; left; eauto]. cbv zeta. destruct (c_server _); intros H; right.
  - revert H. apply each_stops. intros c1 id v. unfold serve3. destruct (lane_of _ _) as [l|]; [|discriminate]. destruct (due _ _); try discriminate; [apply say_stops|].
    cbv zeta. unfold and_then. destruct (say _ _ _ _ _) eqn:E; [destruct stop; discriminate|]. intros [= <-]. exact (say_stops _ _ _ _ _ _ E).
  - unfold and_then in H. destruct (each _ _ _) eqn:E; [unfold finish in H; destruct (forallb _ _); discriminate|]. injection H as <-. revert E. apply each_stops. intros c1 id v. unfold collect3. destruct (lane_of _ _); [|discriminate].
    destruct (got _ _); [discriminate|]. destruct (whole _); [discriminate|]. destruct (peer_cut _); [|discriminate]. destruct (_ <=? _); discriminate.
Qed.
Definition modest m := forall id l, lane_of (m_lanes m) id = Some l -> forallb clean (l_events l) = true.
Lemma apart_app (a b : list nat) x : NoDup (a ++ b) -> In x a -> ~ In x b.
Proof. induction a as [|y a IH]; [intros _ []|]. cbn [app]. intros N. inversion N as [|? ? N1 N2]; subst. intros [->|I]; [intros J; apply N1, in_or_app; now right|now apply IH]. Qed.
Lemma part_heard : forall p q id, NoDup (sids (p ++ q)) -> (forall e, In e (p ++ q) -> exists d, e = H3Came d) -> heard p id = [] \/ heard p id = heard (p ++ q) id.
Proof.
  intros p q id N C. rewrite heard_app. destruct (in_dec Nat.eq_dec id (sids p)) as [I|I].
  - right. replace (heard q id) with (@nil Byte.byte); [now rewrite app_nil_r|]. symmetry. unfold sids in *. rewrite flat_map_app in N. assert (J : ~ In id (flat_map (fun e => match e with H3Came d => [r3_sid d] | _ => [] end) q)) by (exact (apart_app _ _ _ N I)).
    clear -J. induction q as [|e q IH]; [reflexivity|]. unfold heard in *. cbn [flat_map] in *. rewrite in_app_iff in J. rewrite IH by tauto. destruct e as [|d| | | | |]; try reflexivity. cbn [heard1]. destruct (Nat.eqb_spec (r3_sid d) id) as [E|]; [|reflexivity]. destruct J. left. now left.
  - left. clear -I. induction p as [|e p IH]; [reflexivity|]. unfold heard, sids in *. cbn [flat_map] in *. rewrite in_app_iff in I. rewrite IH by tauto. destruct e as [|d| | | | |]; try reflexivity. cbn [heard1]. destruct (Nat.eqb_spec (r3_sid d) id) as [E|]; [|reflexivity]. destruct I. left. now left.
Qed.
Lemma told_fed es y ies id c : heeds es y -> modest (y_in y) -> ways_in y -> req id -> c_server c = c_server (y_base y) -> c_jobs c = c_jobs (y_base y) -> heard ies id = told (y_in y) id -> nourished c ies id.
Proof.
  intros H Mo W R Sv Jb E. unfold told in E. destruct (lane_of (m_lanes (y_in y)) id) as [l|] eqn:L; [|exists []; repeat (split; [first [exact E|reflexivity]|]); intros dir _; exists (Await []); reflexivity].
  exists (l_events l). split; [exact E|]. split; [exact (Mo _ _ L)|]. pose proof (he_lanes _ _ _ _ _ _ (hd_mind _ _ H)) as F. rewrite Forall_forall in F. pose proof (F _ (proj1 (lane_in _ _ _ L))) as Lo.
  destruct (lo_tells _ _ _ Lo) as (fs & T & _). split; [exact (tells_plain _ _ _ _ _ T)|]. intros dir D. apply (way_same (y_base y)) in D; [|assumption|assumption]. rewrite (way_once _ _ _ _ D (W _ _ L)). exists (l_phase l). exact (lo_scan _ _ _ Lo).
Qed.
Theorem requests_clean c0 t es es' y y1 : opened3 c0 -> runs3 c0 t (y_base y) -> c_life (y_base y) = Running3 -> heeds es y -> heeds es' y1 -> y_base y1 = y_base y -> passed (events3 t) (y_in y) -> onto (y_in y) (y_in y1) ->
  ways_in y -> ways_in y1 -> modest (y_in y1) -> forall w, c_life (fst (feed (y_base y) (news (y_in y) (y_in y1)))) <> Failed3 w.
Proof.
  intros Op R L H H1 Eb P On W W1 M1 w F. pose proof (he_apart _ _ _ _ _ _ (hd_mind _ _ H1)) as Nd.
  assert (M : modest (y_in y)).
  { intros id l Ll. specialize (On id). rewrite Ll in On. destruct On as (l' & L' & _ & _ & _ & (more & E) & _). specialize (M1 _ _ L'). rewrite E, forallb_app in M1. now apply andb_true_iff in M1. }
  destruct (feed_stops _ Op _ _ _ _ R (or_intror L) F) as (a & e' & b & E & R' & L' & S & Al & _). set (c' := fst (feed (y_base y) a)) in *.
  assert (Nw : c_life c' <> Waiting3).
  { clear -Op R L. unfold c'. assert (Q : forall a t c, runs3 c0 t c -> c_life c <> Waiting3 -> c_life (fst (feed c a)) <> Waiting3); [|apply (Q a t); [exact R|congruence]].
    clear c' R L t a. induction a as [|e a IH]; intros t c R N; cbn [feed]; [exact N|]. pose proof (woken _ _ _ e Op R N) as N1. specialize (IH _ _ (R3_step _ _ _ e R) N1). destruct (conn3_did c e) as [c1 x]. cbn [fst] in *. now destruct (feed c1 a). }
  assert (Ru : c_life c' = Running3) by (destruct L' as [X|X]; [congruence|exact X]).
  assert (Way : c_server c' = c_server (y_base y) /\ c_jobs c' = c_jobs (y_base y)).
  { destruct (opened_way _ _ _ Op Al) as (A1 & _ & A2). destruct (opened_way _ _ _ Op (live_alive _ _ _ Op R (or_intror L))) as (B1 & _ & B2). split; congruence. }
  destruct Way as [Sv Jb].
  assert (Nr : forall id, req id -> nourished c' (events3 (t ++ fed (y_base y) a) ++ [e']) id).
  { intros id Nu. assert (Ev : events3 (t ++ fed (y_base y) a) ++ [e'] = events3 t ++ (a ++ [e'])) by (unfold events3; rewrite map_app; rewrite <- app_assoc; do 2 f_equal; exact (proj1 (proj2 (fed_right _ a _ _ R)))). rewrite Ev.
    assert (Nn : NoDup (sids ((a ++ [e']) ++ b))) by (rewrite <- app_assoc; cbn [app]; rewrite <- E; now apply news_apart).
    assert (Cm : forall x, In x ((a ++ [e']) ++ b) -> exists d, x = H3Came d) by (intros x; rewrite <- app_assoc; cbn [app]; rewrite <- E; intros I; destruct (news_from _ _ _ I) as (l' & _ & _ & -> & _); eauto).
    destruct (part_heard _ _ id Nn Cm) as [Q|Q].
    - apply (told_fed es y); auto. rewrite heard_app, Q, app_nil_r. exact (proj1 (P id Nu)).
    - apply (told_fed es' y1); auto; [now rewrite Eb|now rewrite Eb|]. rewrite heard_app, Q, (told_grows _ _ _ On Nd), <- app_assoc. cbn [app]. rewrite <- E. f_equal. exact (proj1 (P id Nu)). }
  pose proof (told_clean _ _ _ _ _ Op Al Nr S) as Nf. assert (I : In e' (news (y_in y) (y_in y1))) by (rewrite E; apply in_or_app; right; now left).
  destruct (news_from _ _ _ I) as (l' & Il & _ & -> & _). pose proof (he_lanes _ _ _ _ _ _ (hd_mind _ _ H1)) as Fl. rewrite Forall_forall in Fl. pose proof (lo_id _ _ _ (Fl _ Il)) as Nu.
  assert (So : sound (events3 (t ++ fed (y_base y) a)) (acts3 (t ++ fed (y_base y) a)) c') by (destruct Al as [[_ X]|(X & _)]; [destruct (opened_fresh _ Op); congruence|exact X]).
  unfold stopped in S. rewrite Ru in S. destruct S as [S _]. pose proof (live_right _ _ _ (H3Came (mkDelivery (l_id l') (flat_map retell (fresh_news (y_in y) l')) (now_out (y_in y) l'))) So Ru) as Ns. rewrite S in Ns.
  unfold live_step in S. destruct (running_step _ _) as [|v] eqn:X; [discriminate|]. injection S as ->. cbn [running_step r3_sid] in X. cbv zeta in X.
  assert (U : peer_uni (c_server c') (l_id l') = false) by (destruct (peer_uni _ _) eqn:U; [apply peer_uni_right in U; destruct (uni_request _ _ U Nu)|reflexivity]). rewrite U, (proj2 (request_right _) Nu) in X. unfold request_step in X. cbn [r3_sid r3_data r3_fin] in X. cbv zeta in X.
  destruct (known c' (l_id l')) eqn:Kn; [destruct (settle_stops _ _ X) as [(i & f & Y)|Y]; [exact (Nf _ _ Y)|contradiction]|].
  destruct (c_server c') eqn:Sc; cbn [negb] in X.
  - destruct (late _ _); [unfold refuse3 in X; destruct (lane_of _ _); discriminate|]. destruct (settle_stops _ _ X) as [(i & f & Y)|Y]; [exact (Nf _ _ Y)|contradiction].
  - pose proof (W1 _ _ (lane_alone _ _ Nd Il)) as Wy. rewrite Eb in Wy. apply (way_same (y_base y) c') in Wy; [|congruence|congruence]. unfold way_in in Wy. rewrite Sc in Wy. destruct Wy as (j & J & _).
    pose proof (proj2 (so_core _ _ _ So)) as Sd. unfold side in Sd. rewrite Sc in Sd. assert (Lq : l_id l' / 4 < count c') by (unfold count; apply nth_error_Some; congruence). destruct (as_jobs _ _ _ Sd _ _ Lq J) as (q & _ & Lk & _).
    assert (Es : stream_of (l_id l' / 4) = l_id l') by (unfold stream_of, HFH3Transport.number; destruct Nu as [_ Nu]; cbn [residue] in *; pose proof (Nat.div_mod_eq (l_id l') 4); lia). rewrite Es in Lk. unfold known in Kn. rewrite Lk in Kn. discriminate.
Qed.

(** ** One event *)
(** What the controller is given for an event is the event itself, or the
    same delivery with other octets, or news of the request streams. *)
Definition alike e e' := e' = e \/ exists d b, e = H3Came d /\ e' = H3Came (mkDelivery (r3_sid d) b (r3_fin d)).
Lemma alike_closing e e' id : alike e e' -> closing e' id -> closing e id.
Proof. intros [->|(d & b & -> & ->)] C; [exact C|]. destruct C as [(d' & [= <-] & E & F)|(code & [=])]. left. exists d. auto. Qed.
Lemma alike_stopped e e' id code : alike e e' -> e' = H3Stopped id code -> e = H3Stopped id code.
Proof. intros [->|(d & b & -> & ->)] E; [exact E|discriminate]. Qed.
Lemma alike_theirs e e' id : alike e e' -> (exists d, e' = H3Came d /\ r3_sid d = id) \/ (exists code, e' = H3Reset id code) -> (exists d, e = H3Came d /\ r3_sid d = id) \/ exists code, e = H3Reset id code.
Proof. intros [->|(d & b & -> & ->)] C; [exact C|]. destruct C as [(d' & [= <-] & E)|(code & [=])]. left. exists d. auto. Qed.
Lemma alike_outside c e e' : alike e e' -> outside c e' -> outside c e.
Proof. intros [->|(d & b & -> & ->)] C; [exact C|]. unfold outside in *. destruct (c_life c); exact C. Qed.
Lemma refresh_onto y0 m y1 pre inn : onto (y_in y0) m -> refresh y0 m = Brings y1 pre inn -> inn = news (y_in y0) (y_in y1) /\ onto (y_in y0) (y_in y1).
Proof.
  intros O R. split; [exact (proj1 (refresh_shape _ _ _ _ _ R))|]. unfold refresh in R. destruct (swept _ _) as [m1|[i f]] eqn:S; [|discriminate]. injection R as <- _ _. cbn [set_in y_in].
  apply onto_trans with m1; [exact (onto_grown _ _ _ O (swept_grown _ _ _ S))|]. apply onto_same. unfold counted. now destruct (owes_count _).
Qed.
Lemma instruct_lanes_ : forall n b m sid m' z, instruct n m sid b = inl (m',z) -> m_lanes m' = m_lanes m.
Proof.
  induction n as [|n IH]; intros b m0 sid m' z; cbn [instruct]; [now intros [= <- _]|]. destruct (read_instruction _ _) as [[cmd r]|]; [|destruct (short b); [now intros [= <- _]|discriminate]]. destruct (apply_instruction _ _); [|discriminate]. intros E. now rewrite (IH _ _ _ _ _ E).
Qed.
Theorem inlet_shape y e y1 pre inn : inlet y e = Brings y1 pre inn -> inn = [] \/ (exists e', inn = [e'] /\ alike e e') \/ (inn = news (y_in y) (y_in y1) /\ onto (y_in y) (y_in y1)).
Proof.
  assert (Q : Brings y [] [e] = Brings y1 pre inn -> inn = [] \/ (exists e', inn = [e'] /\ alike e e') \/ (inn = news (y_in y) (y_in y1) /\ onto (y_in y) (y_in y1))) by (intros [= _ _ <-]; right; left; exists e; split; [reflexivity|now left]).
  destruct e as [p|d|id code|id code| | |id]; cbn [inlet]; try exact Q.
  - destruct (peer_uni _ _).
    + assert (S : forall b, straight y (r3_sid d) b (r3_fin d) = Brings y1 pre inn -> inn = [] \/ (exists e', inn = [e'] /\ alike (H3Came d) e') \/ (inn = news (y_in y) (y_in y1) /\ onto (y_in y) (y_in y1))) by (intros b [= _ _ <-]; right; left; eexists; split; [reflexivity|]; right; exists d,b; auto).
      assert (T : forall v, came_typed y (r3_sid d) v (r3_fin d) = Brings y1 pre inn -> inn = [] \/ (exists e', inn = [e'] /\ alike (H3Came d) e') \/ (inn = news (y_in y) (y_in y1) /\ onto (y_in y) (y_in y1))).
      { intros v. destruct v as [b|b| |b|b]; cbn [came_typed]; try (intros [= _ _ <-]; now left).
        - unfold greeting_came. assert (Wt : (if r3_fin d then straight y (r3_sid d) (vint 0 ++ b) (r3_fin d) else Brings (set_ways y ((r3_sid d,Greeting b) :: y_ways y)) [] []) = Brings y1 pre inn -> inn = [] \/ (exists e', inn = [e'] /\ alike (H3Came d) e') \/ (inn = news (y_in y) (y_in y1) /\ onto (y_in y) (y_in y1))) by (destruct (r3_fin d) eqn:F; [rewrite <- F in *; apply S|intros [= _ _ <-]; now left]).
          destruct (read_one Open b) as [| | | |g z]; try exact Wt; try (apply S). destruct g; try (apply S). destruct (enter _ _ _); [|apply S]. destruct (adopt _ _) as [e x]. set (hz := my_hello ++ z). intros [= _ _ <-]. right. left. eexists. split; [reflexivity|]. right. exists d,hz. auto.
        - destruct (r3_fin d); [discriminate|]. unfold instructions_came. destruct (instruct _ _ _ _) as [[m z]|] eqn:I; [|discriminate]. intros R. right. right. apply (refresh_onto _ m _ pre) in R; [exact R|]. cbn [set_ways y_in]. apply onto_same. now rewrite (instruct_lanes_ _ _ _ _ _ _ I).
        - destruct (r3_fin d); [discriminate|]. unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] z]|]; [|discriminate]. intros [= _ _ <-]. now left. }
      unfold came_uni. cbv zeta. destruct (way_of _ _) as [b|b| |b|b]; try (apply T); [|exact Q].
      assert (Un : (if r3_fin d then straight y (r3_sid d) (b ++ r3_data d) (r3_fin d) else Brings (set_ways y ((r3_sid d,Untyped (b ++ r3_data d)) :: y_ways y)) [] []) = Brings y1 pre inn -> inn = [] \/ (exists e', inn = [e'] /\ alike (H3Came d) e') \/ (inn = news (y_in y) (y_in y1) /\ onto (y_in y) (y_in y1))) by (destruct (r3_fin d) eqn:F; [rewrite <- F in *; apply S|intros [= _ _ <-]; now left]).
      destruct (read_type _ _ _) as [| |k z]; [exact Un|exact Un|]. destruct k; try (apply S); (destruct (existsb _ _); [discriminate|apply T]).
    + destruct (request_id _); [|exact Q]. unfold came_request. cbv zeta. destruct (lane_of (m_lanes (y_in y)) (r3_sid d)) as [l|] eqn:L.
      * destruct (l_quit l) eqn:Qt; [intros [= _ _ <-]; now left|]. intros R. right. right. eapply refresh_onto; [|exact R]. apply onto_pour. intros l0 L0. congruence.
      * destruct (c_server _); [|exact Q]. intros R. right. right. eapply refresh_onto; [|exact R]. apply onto_trans with (enroll (y_in y) (r3_sid d) Request); [apply onto_enroll; now apply lane_out|]. apply onto_pour.
        intros l0. cbn [enroll m_lanes]. rewrite lane_app, L. unfold lane_of. cbn [find new_lane l_id]. rewrite Nat.eqb_refl. now intros [= <-].
  - destruct (way_of _ _); try discriminate; exact Q.
  - destruct (_ =? _); [discriminate|exact Q].
Qed.
Theorem step_grounded c0 t es y e y1 pre inn A w : opened3 c0 -> runs3 c0 t (y_base y) -> c_life (y_base y) = Running3 -> reads es y -> relayed es (events3 t) y -> filed es y -> ways_in y ->
  inlet y e = Brings y1 pre inn -> modest (y_in y1) -> c_life (fst (feed (y_base y) inn)) = Failed3 w -> past_end (es ++ [e]) \/ told_off (y_room y) (y_wait y) es A (y_base y) e w.
Proof.
  intros Op R L Rd Re Fl W I Mo F. pose proof (live_alive _ _ _ Op R (or_intror L)) as Al. destruct (inlet_heeds _ _ _ _ _ _ Rd I) as (Eb & _ & _ & [[S ->]|[H1 _]]).
  - right. destruct (stranger_misused _ _ _ Rd S L) as [D Ne]. cbn [feed] in F. rewrite (stops_so _ _ _ L D Ne) in F. injection F as <-. cbn [told_off].
    assert (St : stopped (y_base y) e Misused) by (unfold stopped; rewrite L; auto). exact (stops_grounded _ _ _ _ _ Op Al St).
  - pose proof (he_apart _ _ _ _ _ _ (hd_mind _ _ H1)) as Nd. pose proof (inlet_ways _ _ _ _ _ _ (rl_fins _ _ _ Re) W I) as W1. destruct (inlet_shape _ _ _ _ _ I) as [->|[(e' & -> & Ak)|(-> & On)]].
    + cbn [feed fst] in F. congruence.
    + assert (Cl : (forall d, e = H3Came d -> req (r3_sid d) -> lane_of (m_lanes (y_in y)) (r3_sid d) = None -> c_server (y_base y) = true) \/ stranger y e).
      { destruct e as [p|d|id code|id code| | |id]; try (left; discriminate). destruct (c_server (y_base y)) eqn:Sv; [left; auto|]. destruct (request_id (r3_sid d)) eqn:Q; [apply request_right in Q|left; intros d' [= <-] Nu; apply request_right in Nu; congruence].
        destruct (lane_of (m_lanes (y_in y)) (r3_sid d)) eqn:La; [left; intros d' [= <-] _ X; congruence|]. right. exists d. auto. }
      cbn [feed] in F. destruct (stops_here _ _ _ e' w Op R (or_intror L)) as (_ & St & _); [destruct (conn3_did (y_base y) e'); exact F|]. destruct Cl as [Cl|S].
      * pose proof (inlet_relayed _ _ _ _ _ _ _ (re_heeds _ _ Rd) Re Nd Cl I) as R1. pose proof (inlet_filed _ _ _ _ _ _ Rd Fl I) as F1. 
        refine (ground_carried c0 t es y y1 e e' w A Op Al St Eb R1 F1 _ _ _ _ _); [intros id; now apply alike_closing|intros id code; now apply alike_stopped|intros id; now apply alike_theirs|now apply alike_outside|].
        apply (told_clean c0 t (y_base y) e' w Op Al); [|exact St]. intros id Nu. apply (told_fed (es ++ [e]) y1); auto; [now rewrite Eb|now rewrite Eb|exact (proj1 (rl_requests _ _ _ R1 id Nu))].
      * right. destruct (stranger_misused _ _ _ Rd S L) as [D Ne]. assert (e' = e) as ->. { destruct S as (d & -> & Q & La & Sv). cbn [inlet] in I. rewrite Sv in I. assert (U : peer_uni false (r3_sid d) = false) by (destruct (peer_uni _ _) eqn:U; [rewrite <- Sv in U; apply peer_uni_right in U; destruct (uni_request _ _ U Q)|reflexivity]). rewrite U, (proj2 (request_right _) Q) in I. unfold came_request in I. cbv zeta in I. rewrite La, Sv in I. now injection I as _ _ <-. }
        unfold stopped in St. rewrite L in St. destruct St as [St _]. assert (w = Misused) as -> by congruence. cbn [told_off]. assert (St' : stopped (y_base y) e Misused) by (unfold stopped; rewrite L; auto). exact (stops_grounded _ _ _ _ _ Op Al St').
    + destruct (requests_clean c0 t es (es ++ [e]) y y1 Op R L (re_heeds _ _ Rd) H1 Eb (rl_requests _ _ _ Re) On W W1 Mo w F).
Qed.

(** ** Runs *)
Lemma follow_events ls : forall m id l, lane_of (m_lanes m) id = Some l -> exists l', lane_of (m_lanes (follow m ls)) id = Some l' /\ l_events l' = l_events l.
Proof.
  induction ls as [|q ls IH]; intros m id l L; [exists l; auto|]. assert (X : exists l', lane_of (m_lanes (follow1 m q)) id = Some l' /\ l_events l' = l_events l).
  { unfold follow1. set (m0 := match lane_of (m_lanes m) (l_id q) with Some _ => m | None => _ end). assert (L0 : lane_of (m_lanes m0) id = Some l) by (unfold m0; destruct (lane_of (m_lanes m) (l_id q)); [exact L|cbn [enroll m_lanes]; now rewrite lane_app, L]).
    clearbody m0. destruct (lane_of (m_lanes m0) (l_id q)) as [x|]; [|eauto]. destruct (_ && _); [|eauto]. cbn [cease m_lanes]. rewrite change_lookup by reflexivity. rewrite L0. destruct (_ =? _); cbn [option_map]; eauto. }
  destruct X as (l1 & L1 & E1). destruct (IH _ _ _ L1) as (l2 & L2 & E2). exists l2. split; [exact L2|congruence].
Qed.
Lemma carry_parts y0 y1 pre inn : let y2 := fst (carry_on y0 y1 pre inn) in y_ways y2 = y_ways y1 /\ y_in y2 = follow (y_in y1) (m_lanes (c_in (y_base y2))).
Proof. cbv zeta. unfold carry_on. destruct (feed (y_base y1) inn) as [c acts]. destruct (writes _ acts) as [y3 o] eqn:W. cbn [fst]. rewrite (writes_same _ _ _ _ W). auto. Qed.
Section Runs.
Variables (c0 : conn3) (room wait : nat).
Hypothesis Op : opened3 c0.
Local Abbreviation y0 := (dyn3_open c0 room wait).
Lemma inner_ways t c : runs3 c0 t c -> live c -> Forall (fun l => way_in c (l_id l) (l_dir l)) (m_lanes (c_in c)).
Proof.
  intros R L. pose proof (live_alive _ _ _ Op R L) as Al. destruct Al as [[_ ->]|(So & _)]; [destruct (opened_fresh _ Op) as (_ & -> & _); constructor|].
  pose proof (he_apart _ _ _ _ _ _ (co_in _ _ _ (proj1 (so_core _ _ _ So)))) as Nd. apply Forall_forall. intros l I. exact (lane_way _ _ _ _ _ _ (so_core _ _ _ So) (lane_alone _ _ Nd I)).
Qed.
Theorem nested_filed T y t : nested y0 T y t -> live (y_base y) -> filed (events3 T) y /\ ways_in y.
Proof.
  induction 1 as [|T y t e N IH]; intros L.
  - split; [constructor; [intros ? ? []|intros ? [=]]|intros ? ? [=]].
  - pose proof (nested_live _ _ _ _ _ _ (NS_step _ _ _ _ e N) L) as R2. rewrite events3_snoc.
    assert (Go : forall y1 pre inn, y_base y1 = y_base y -> filed (events3 T ++ [e]) y1 -> ways_in y1 -> live (y_base y) -> dyn3_did y e = carry_on y y1 pre inn -> filed (events3 T ++ [e]) (fst (dyn3_did y e)) /\ ways_in (fst (dyn3_did y e))).
    { intros y1 pre inn Eb F W Ly D. rewrite D in *. destruct (carry_parts y y1 pre inn) as [Ew Ei]. set (y2 := fst (carry_on y y1 pre inn)) in *. split.
      - destruct F as [F1 F2]. constructor; rewrite Ew; auto.
      - unfold ways_in. rewrite Ei. pose proof (nested_live _ _ _ _ _ _ N Ly) as R1. destruct (opened_way _ _ _ Op (live_alive _ _ _ Op R1 Ly)) as (A1 & _ & A2). destruct (opened_way _ _ _ Op (live_alive _ _ _ Op R2 L)) as (B1 & _ & B2).
        apply follow_ways; [|exact (inner_ways _ _ R2 L)]. intros j l Lj. apply (way_same (y_base y)); [congruence|congruence|]. rewrite <- Eb. exact (W _ _ Lj). }
    unfold dyn3_did in *. destruct (c_life (y_base y)) eqn:Li; [| |destruct L; cbn [fst] in *; congruence|destruct L; cbn [fst] in *; congruence].
    + assert (Ly : live (y_base y)) by now left. destruct (IH Ly) as [F W]. pose proof (filed_same _ _ e y F eq_refl) as F'. destruct e as [p| | | | | |]; try (now apply (Go y [] _ eq_refl F' W Ly eq_refl)). destruct (bytes_eqb p alpn_h3); now eapply (Go y _ _ eq_refl F' W Ly eq_refl).
    + assert (Ly : live (y_base y)) by now right. destruct (IH Ly) as [F W]. destruct (inlet y e) as [w|y1 pre inn] eqn:I; [cbn in L; destruct L; discriminate|].
      destruct (lone_reads c0 Op _ _ _ _ (nested_lone _ _ _ _ N)) as (_ & _ & Rd & _). specialize (Rd Ly). pose proof (nested_relayed _ _ _ Op _ _ _ N Ly) as Re.
      apply (Go y1 pre inn (proj1 (inlet_base _ _ _ _ _ I)) (inlet_filed _ _ _ _ _ _ Rd F I) (inlet_ways _ _ _ _ _ _ (rl_fins _ _ _ Re) W I) Ly eq_refl).
Qed.
(** The connection is given up at one event, for a reason that is in what
    has come up to there; nothing is done afterwards. *)
Theorem nested_grounds T y t w : nested y0 T y t -> modest (y_in y) -> c_life (y_base y) = Failed3 w ->
  exists T1 y' t1 e T2, T = T1 ++ (e,snd (dyn3_did y' e)) :: T2 /\ nested y0 T1 y' t1 /\ live (y_base y') /\ y = fst (dyn3_did y' e) /\ Forall (fun p => snd p = []) T2 /\
    (past_end (events3 T1 ++ [e]) \/ told_off room wait (events3 T1) (acts3 T1) (y_base y') e w).
Proof.
  induction 1 as [|T y t e N IH]; intros Mo F; [unfold dyn3_open in F; cbn [y_base] in F; rewrite (proj1 (opened_waits _ Op)) in F; discriminate|].
  assert (Dead : ~ live (y_base y) -> dyn3_did y e = (y,[])) by (intros L; unfold dyn3_did; destruct (c_life (y_base y)) eqn:Li; [destruct L; now left|destruct L; now right|reflexivity|reflexivity]).
  destruct (c_life (y_base y)) as [| | |v] eqn:Li.
  3,4: assert (D : dyn3_did y e = (y,[])) by (apply Dead; intros [X|X]; congruence); rewrite D in *; cbn [fst snd] in *; rewrite Li in F; try discriminate; destruct (IH Mo F) as (T1 & y' & t1 & e1 & T2 & -> & A & B & C & G & H); exists T1,y',t1,e1,(T2 ++ [(e,[])]); rewrite <- app_assoc; repeat (split; [first [reflexivity|assumption|apply Forall_app; auto]|]); exact H.
  - assert (Ly : live (y_base y)) by now left. exists T,y,t,e,[]. repeat (split; [first [reflexivity|assumption|constructor]|]). right. pose proof (nested_live _ _ _ _ _ _ N Ly) as R.
    destruct (did_base y e) as [D|(X & _)]; [|congruence]. rewrite D in F. unfold given in F. rewrite Li in F. cbn [feed] in F. destruct (stops_here _ _ _ e w Op R Ly) as (Al & S & _); [destruct (conn3_did (y_base y) e); exact F|].
    pose proof (stops_grounded _ _ _ _ _ Op Al S) as G. unfold stopped in S. rewrite Li in S. destruct S as [-> _]. exact G.
  - assert (Ly : live (y_base y)) by now right. exists T,y,t,e,[]. repeat (split; [first [reflexivity|assumption|constructor]|]). pose proof (nested_live _ _ _ _ _ _ N Ly) as R. destruct (nested_filed _ _ _ N Ly) as [Fl W].
    destruct (lone_reads c0 Op _ _ _ _ (nested_lone _ _ _ _ N)) as (Rm & Wt & Rd & _). specialize (Rd Ly). pose proof (nested_relayed _ _ _ Op _ _ _ N Ly) as Re. rewrite <- Rm, <- Wt.
    destruct (inlet y e) as [v|y1 pre inn] eqn:I.
    + right. unfold dyn3_did in F. rewrite Li, I in F. cbn [ends3 fst set_base y_base with_life c_life] in F. injection F as ->.
      destruct (nested_wrote _ _ _ Op _ _ _ N) as [X|X|A tail l Ev late _ Ea Wr Ee Lt K Tl]; [congruence|contradiction|]. rewrite (Lt Ly), app_nil_r in Ee. subst Ev. assert (tail = []) as -> by (destruct Tl as [->|(u & X & _)]; [reflexivity|congruence]). rewrite app_nil_r in Ea. rewrite Ea.
      rewrite <- Rm, <- Wt in Wr. rewrite <- (runs_server _ _ _ Op R) in Wr. exact (halts_grounded _ _ _ _ _ _ _ Rd Fl K Wr (rl_fins _ _ _ Re) W I).
    + destruct (did_base y e) as [D|(_ & _ & u & X & _)]; [|congruence]. rewrite D in F. unfold given in F. rewrite Li, I in F.
      apply (step_grounded c0 t _ _ _ y1 pre inn); auto. intros id l L. unfold dyn3_did in Mo. rewrite Li, I in Mo. destruct (carry_parts y y1 pre inn) as [_ Ei]. rewrite Ei in Mo. destruct (follow_events (m_lanes (c_in (y_base (fst (carry_on y y1 pre inn))))) _ _ _ L) as (l' & L' & <-). exact (Mo _ _ L').
Qed.
End Runs.
