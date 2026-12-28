(** Two programs with the dynamic table, and the two controllers inside.

    [deep3] is the closed system of [RefH3Wide] with the programs of
    [RefH3Dynamic]: the same transport between them, on every stream, those
    of QPACK included.  [deep3_twin]: to every run of it there is a run of
    [wide3] for the two controllers, whose events are what the layers have
    passed on.  Both runs have the same controllers in the same states, and
    what the user and the transport are asked to do is the same.  So the
    results on [wide3] hold here, however the insertions, the sections and
    the acknowledgments are interleaved, and for any two SETTINGS. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide RefH3Life RefH3Press RefH3Joint RefH3Dynamic RefH3Follow RefH3Link RefH3Whole RefH3Inlet RefH3Outlet RefH3Sides.
Import ListNotations.

(** ** The system *)
Inductive deep3 (cuts : bool) (c0 s0 : dyn3) : history -> dyn3 -> dyn3 -> Prop :=
| D_open : deep3 cuts c0 s0 [] c0 s0
| D_client t c s e : deep3 cuts c0 s0 t c s -> idle3 e \/ carries cuts (of3 true t) (of3 false t) e -> deep3 cuts c0 s0 (t ++ [(false,(e,snd (dyn3_did c e)))]) (fst (dyn3_did c e)) s
| D_server t c s e : deep3 cuts c0 s0 t c s -> idle3 e \/ carries cuts (of3 false t) (of3 true t) e -> deep3 cuts c0 s0 (t ++ [(true,(e,snd (dyn3_did s e)))]) c (fst (dyn3_did s e)).

(** ** Small steps *)
Lemma carries_acts cuts p p' q e : acts3 p = acts3 p' -> carries cuts p q e -> carries cuts p' q e.
Proof. intros E B. destruct B as [Id|d z Oo Nf Nr Eq S F|id code Oo Nf Nr X|id code Oo N X|N X]; [apply C_begin|apply C_came with z|apply C_reset|apply C_stopped|apply C_ends]; try rewrite <- E; assumption. Qed.
Lemma did_through c e j : c_life c = Waiting3 /\ m_lanes (c_in c) = [] \/ c_life c = Running3 \/ c_life c = Finished3 -> req j -> through c j -> through (fst (conn3_did c e)) j.
Proof.
  intros L Nu T. destruct L as [[_ M]|[L|L]].
  - destruct T as (l & X & _). rewrite M in X. discriminate.
  - unfold conn3_did. rewrite L. assert (X : through (fst (match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end)) j); [|destruct e; exact X]. destruct (live_step c e) as [c' a|w] eqn:E; [|exact T].
    unfold live_step in E. destruct (running_step c e) as [c1 a1|] eqn:E1; [|discriminate]. injection E as <- _. exact (step_through _ _ _ _ _ Nu E1 T).
  - rewrite (dead_step _ _ L). exact T.
Qed.
Lemma writes_sendless acts : forall y, Forall sendless acts -> writes y acts = (y,acts).
Proof. induction acts as [|a acts IH]; intros y F; [reflexivity|]. inversion F; subst. destruct a as [i b f| | | |]; [contradiction|..]; cbn [writes write1]; now rewrite IH. Qed.
Lemma sendless_sent a id : Forall sendless a -> sent a id = [].
Proof. induction 1 as [|x a N F IH]; [reflexivity|]. unfold sent in *. cbn [flat_map]. rewrite IH. now destruct x. Qed.
Lemma closes_same w A A' : side_out w A A' -> closes A -> closes A'.
Proof. intros [So _ _ _] (k & I). exists k. now apply So. Qed.

(** Nothing has been written. *)
Lemma link_starts w room bound outs : room < vlimit -> link w room bound outs None [] (Untyped []) (Mind (init_decoder room bound) [] []) (Untyped []) (fun _ => []) (fun _ => []) (fun _ => []) [].
Proof.
  intros L. exists (fresh room bound),[],(fun _ => []),(fun _ => []),[],[],(fun _ => []). constructor.
  - constructor; cbn [m_dec m_log m_lanes]; auto.
    + constructor; try reflexivity; try (intros; auto; fail).
      * constructor; [constructor|constructor|constructor|intros s []|intros id _; repeat split; intros f []].
      * now apply joined_start.
    + intros l0 ps [].
  - constructor.
  - reflexivity.
  - intros i. split; intros [].
  - left. auto 6.
  - left. auto.
Qed.

(** The layer passes on what the user and the operator do, and makes up
    nothing of the kind. *)
Lemma news_came m m' u : idle3 u -> ~ In u (news m m').
Proof. intros U I. unfold news in I. apply in_flat_map in I as (l0 & _ & I). unfold news1 in I. cbv zeta in I. assert (N : forall d, u <> H3Came d) by (intros d ->; destruct U as [X|(j & X)]; discriminate). destruct (flat_map _ _); [destruct (_ && _); [|destruct I]|]; destruct I as [I|[]]; exact (N _ (eq_sym I)). Qed.
Lemma inlet_user y e y1 pre es : inlet y e = Brings y1 pre es -> forall u, idle3 u -> In u es <-> u = e.
Proof.
  intros H u U. assert (Nu : forall d, u <> H3Came d) by (intros d ->; destruct U as [X|(j & X)]; discriminate).
  assert (Same : es = [e] -> In u es <-> u = e) by (intros ->; split; [intros [->|[]]; reflexivity|intros ->; now left]).
  destruct e as [p|d|id code|id code| | |id]; cbn [inlet] in H; try (injection H as _ _ <-; now apply Same).
  - enough (N : ~ In u es) by (split; [contradiction|intros X; destruct (Nu _ X)]).
    assert (One : forall x, es = [H3Came x] -> ~ In u es) by (intros x -> [X|[]]; exact (Nu _ (eq_sym X))).
    assert (Rf : forall y0 m, refresh y0 m = Brings y1 pre es -> ~ In u es) by (intros y0 m; unfold refresh; destruct (swept _ _) as [m1|[i f]]; [|discriminate]; intros [= _ _ <-]; now apply news_came).
    assert (Gr : forall i b f, greeting_came y i b f = Brings y1 pre es -> ~ In u es).
    { intros i b f. unfold greeting_came, straight. destruct (read_one Open b) as [| | | |g rest]; try (destruct f; intros [= _ _ <-]; [now eapply One|now intros []]); try (intros [= _ _ <-]; now eapply One).
      destruct g; try (intros [= _ _ <-]; now eapply One). destruct (enter _ _ _); [|intros [= _ _ <-]; now eapply One]. destruct (adopt _ _). intros [= _ _ <-]. now eapply One. }
    assert (Ty : forall i w f, came_typed y i w f = Brings y1 pre es -> ~ In u es).
    { intros i w f. unfold came_typed. destruct w; try (intros [= _ _ <-]; intros []); [apply Gr| |]; destruct f; try discriminate.
      - unfold instructions_came. destruct (instruct _ _ _ _) as [[m r]|]; [apply Rf|discriminate].
      - unfold feedback_came. destruct (hear _ _ _ _) as [[[a b0] c]|]; [|discriminate]. intros [= _ _ <-]. intros []. }
    destruct (peer_uni _ _).
    + unfold came_uni, straight in H. cbv zeta in H. destruct (way_of _ _); try (now apply Ty in H); [|injection H as _ _ <-; now eapply One].
      destruct (read_type _ _ _) as [| |k rest]; try (destruct (r3_fin d); injection H as _ _ <-; [now eapply One|now intros []]).
      destruct k; try (injection H as _ _ <-; now eapply One); destruct (existsb _ _); try discriminate; try (now apply Ty in H); injection H as _ _ <-; now eapply One.
    + destruct (request_id _); [|injection H as _ _ <-; now eapply One]. unfold came_request in H. cbv zeta in H. destruct (lane_of _ _) as [l0|].
      * destruct (l_quit l0); [injection H as _ _ <-; intros []|now apply Rf in H].
      * destruct (c_server _); [now apply Rf in H|injection H as _ _ <-; now eapply One].
  - destruct (way_of _ _); try discriminate; injection H as _ _ <-; now apply Same.
  - destruct (_ =? _); [discriminate|]. injection H as _ _ <-. now apply Same.
Qed.
(** Where nothing is passed on nothing is written, except acknowledgments. *)
Lemma inlet_quiet y e y1 pre : inlet y e = Brings y1 pre [] -> pre = [].
Proof.
  intros H. destruct e as [p|d|id code|id code| | |id]; cbn [inlet] in H; try discriminate.
  - assert (Rf : forall y0 m, refresh y0 m = Brings y1 pre [] -> pre = []) by (intros y0 m; unfold refresh; destruct (swept _ _) as [m1|[i f]]; [|discriminate]; now intros [= _ <- _]).
    assert (Gr : forall i b f, greeting_came y i b f = Brings y1 pre [] -> pre = []).
    { intros i b f. unfold greeting_came, straight. destruct (read_one Open b) as [| | | |g rest]; try (destruct f; [discriminate|now intros [= _ <-]]); try discriminate.
      destruct g; try discriminate. destruct (enter _ _ _); [|discriminate]. destruct (adopt _ _). discriminate. }
    assert (Ty : forall i w f, came_typed y i w f = Brings y1 pre [] -> pre = []).
    { intros i w f. unfold came_typed. destruct w; try (now intros [= _ <-]); [apply Gr| |]; destruct f; try discriminate.
      - unfold instructions_came. destruct (instruct _ _ _ _) as [[m r]|]; [apply Rf|discriminate].
      - unfold feedback_came. destruct (hear _ _ _ _) as [[[a b0] c]|]; [|discriminate]. now intros [= _ <-]. }
    destruct (peer_uni _ _).
    + unfold came_uni, straight in H. cbv zeta in H. destruct (way_of _ _); try (now apply Ty in H); try discriminate.
      destruct (read_type _ _ _) as [| |k rest]; try (destruct (r3_fin d); [discriminate|now injection H as _ <-]).
      destruct k; try discriminate; destruct (existsb _ _); try discriminate; now apply Ty in H.
    + destruct (request_id _); [|discriminate]. unfold came_request in H. cbv zeta in H. destruct (lane_of _ _) as [l0|].
      * destruct (l_quit l0); [now injection H as _ <-|now apply Rf in H].
      * destruct (c_server _); [now apply Rf in H|discriminate].
  - destruct (way_of _ _); discriminate.
  - destruct (_ =? _); discriminate.
Qed.
Lemma follow_done ls : forall m, (forall l, In l ls -> has_in m (l_id l) /\ (l_quit l = true -> gone_in m (l_id l))) -> follow m ls = m.
Proof.
  induction ls as [|l ls IH]; intros m H; [reflexivity|]. change (follow m (l :: ls)) with (follow (follow1 m l) ls). assert (E : follow1 m l = m); [|rewrite E; apply IH; intros l0 I; apply H; now right].
  destruct (H l (or_introl eq_refl)) as [A B]. unfold has_in in A. unfold follow1. destruct (lane_of (m_lanes m) (l_id l)) as [l'|] eqn:L; [|now destruct A]. rewrite L. destruct (l_quit l) eqn:Q; [|reflexivity]. destruct (B eq_refl) as (l0 & L0 & Q0). rewrite L in L0. injection L0 as ->. now rewrite Q0.
Qed.
Definition hushed r y e (es : list event3) := es = [] -> snd (dyn3_did y e) = [] \/ (exists b, snd (dyn3_did y e) = [H3Send (my_decoder r) b false]) /\ forall d, e = H3Came d -> r3_sid d <> my_decoder (negb r).

Section Twin.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3) (cuts : bool) (room wait : bool -> nat).
Hypothesis Oc : conn3_client there jobs = Some c0.
Hypothesis Small : forall w, room w < vlimit /\ wait w < vlimit.
Let s0 := conn3_server here.
Local Abbreviation base_ := (base0 here c0).
Local Abbreviation parts_ := (parts here there jobs).
Definition start w := dyn3_open (base_ w) (room w) (wait w).

(** ** One side, with its layer and without *)
Definition resting w y (A : list action3) (q : trace3) := ~ begun (events3 q) /\ y = set_base (start w) (y_base y) /\ Forall sendless A.
Definition speaking w y (A : list action3) (q : trace3) :=
  begun (events3 q) /\ sent A (my_decoder w) = vint 3 ++ flat_map write_feedback (reports (m_log (y_in y))) /\ sent A (my_encoder w) <> [] /\ sent A (my_control w) <> [].
Record beside w y (l q : trace3) : Prop := {
  be_in : side_in w (room w) (wait w) (events3 l) (events3 q) y;
  be_out : side_out w (acts3 l) (acts3 q);
  be_half : forall l0, In l0 (m_lanes (c_in (y_base y))) -> has_in (y_in y) (l_id l0) /\ (l_quit l0 = true -> gone_in (y_in y) (l_id l0));
  be_back : forall j, gone_in (y_in y) j -> through (y_base y) j;
  be_phase : resting w y (acts3 l) q \/ speaking w y (acts3 l) q }.
Definition over w yw yr (lw lr qw qr : trace3) := way_over w (room w) (wait w) (room (negb w)) (wait (negb w)) (parts_ (negb w)) yw yr (acts3 lw) (acts3 qw) (events3 lr) (events3 qr) (heard (events3 lw) (my_decoder (negb w))).
(** The same, the other way round. *)
Definition back w yr yw (lr lw qr qw : trace3) := way_over (negb w) (room (negb w)) (wait (negb w)) (room w) (wait w) (parts_ w) yw yr (acts3 lw) (acts3 qw) (events3 lr) (events3 qr) (heard (events3 lw) (my_decoder w)).
Record twin (Y : bool -> dyn3) (t : history) (l : bool -> trace3) : Prop := {
  tw_wide : wide_at cuts c0 s0 t (fun w => y_base (Y w));
  tw_beside : forall w, beside w (Y w) (l w) (of3 w t);
  tw_over : forall w, over w (Y w) (Y (negb w)) (l w) (l (negb w)) (of3 w t) (of3 (negb w) t) }.
Lemma tw_back Y t l w : twin Y t l -> back w (Y w) (Y (negb w)) (l w) (l (negb w)) (of3 w t) (of3 (negb w) t).
Proof. intros [_ _ O]. specialize (O (negb w)). destruct w; exact O. Qed.
Lemma twin_builds Y t l who y2 tr x : twin Y t l -> wide_at cuts c0 s0 (t ++ map (fun a => (who,a)) tr) (set_at (fun w => y_base (Y w)) who (y_base y2)) -> beside who y2 (l who ++ [x]) (of3 who t ++ tr) ->
  over who y2 (Y (negb who)) (l who ++ [x]) (l (negb who)) (of3 who t ++ tr) (of3 (negb who) t) -> back who y2 (Y (negb who)) (l who ++ [x]) (l (negb who)) (of3 who t ++ tr) (of3 (negb who) t) ->
  twin (set_at Y who y2) (t ++ map (fun a => (who,a)) tr) (set_at l who (l who ++ [x])).
Proof.
  intros [A B C] W Be Ov Ba.
  assert (T1 : of3 who (t ++ map (fun a => (who,a)) tr) = of3 who t ++ tr) by now rewrite of3_add, of3_same.
  assert (T2 : of3 (negb who) (t ++ map (fun a => (who,a)) tr) = of3 (negb who) t) by now rewrite of3_add, of3_across, app_nil_r.
  constructor.
  - unfold wide_at, set_at in *. destruct who; exact W.
  - intros w. destruct (Bool.bool_dec w who) as [->|N]; [rewrite T1; unfold set_at; rewrite Bool.eqb_reflx; exact Be|]. assert (w = negb who) as -> by (destruct w, who; cbn; congruence). rewrite T2, !set_there. apply B.
  - intros w. destruct who, w; cbn [negb] in *; unfold set_at; cbn [Bool.eqb]; rewrite ?T1, ?T2; first [exact Ov|exact Ba].
Qed.

(** A side that has got to the end of a stream stays there. *)
Lemma feed_through r j es t st : req j -> wide_at cuts c0 s0 t st -> batch cuts (of3 (negb r) t) (of3 r t) es -> through (st r) j -> through (fst (feed (st r) es)) j.
Proof.
  intros Nu.
  assert (One : forall t st e, wide_at cuts c0 s0 t st -> through (st r) j -> through (fst (conn3_did (st r) e)) j).
  { intros t0 st0 e W Th. apply did_through; auto. destruct (side_life here there jobs c0 cuts Oc _ _ W r) as [L|[L|L]]; auto. left. split; [exact L|]. exact (proj1 (proj2 (side_waits here there jobs c0 cuts Oc _ _ W r L))). }
  intros W B. destruct B as [e B|es H N]; [intros Th; cbn [feed]; pose proof (One _ _ e W Th) as X; destruct (conn3_did (st r) e); exact X|].
  revert t st W H N. induction es as [|e es IH]; intros t st W H N Th; [exact Th|]. destruct (H e (or_introl eq_refl)) as [(d & ->) B]. pose proof (One _ _ (H3Came d) W Th) as Th1. unfold sids in N. cbn [flat_map app] in N. fold (sids es) in N. inversion N as [|? ? N1 N2]; subst.
  pose proof (wide_at_step cuts c0 s0 t st r (H3Came d) W (or_intror B)) as W1. specialize (IH _ _ W1). rewrite set_here in IH. cbn [feed]. destruct (conn3_did (st r) (H3Came d)) as [c1 a1]. cbn [fst snd] in *. destruct (feed c1 es) as [c2 a2] eqn:F. cbn [fst] in *. apply IH; [|exact N2|exact Th1].
  intros e I. destruct (H e (or_intror I)) as [(d' & ->) B']. split; [eauto|]. rewrite !of3_add. replace (of3 (negb r) [(r,(H3Came d,a1))]) with (@nil (event3 * list action3)) by now destruct r. replace (of3 r [(r,(H3Came d,a1))]) with [(H3Came d,a1)] by now destruct r.
  rewrite app_nil_r. apply carries_past; [|exact B']. intros X. apply N1. unfold sids. apply in_flat_map. exists (H3Came d'). split; [exact I|now left].
Qed.

(** ** A step of one side *)
Section Step.
Variables (Y : bool -> dyn3) (t : history) (l : bool -> trace3) (r : bool).
Hypothesis Tw : twin Y t l.
Local Abbreviation y := (Y r).
Local Abbreviation yp := (Y (negb r)).
Local Abbreviation q := (of3 r t).
Local Abbreviation p := (of3 (negb r) t).
Local Abbreviation stb := (fun w => y_base (Y w)).
Local Abbreviation brings_ := (brought cuts r (room r) (wait r) (room (negb r)) (wait (negb r)) (parts_ r) (parts_ (negb r)) (l (negb r)) (l r) p q y yp (events3 (l (negb r))) (events3 p) (heard (events3 (l (negb r))) (my_decoder r))).
Lemma step_wide : wide_at cuts c0 s0 t stb. Proof. exact (tw_wide _ _ _ Tw). Qed.
Lemma step_server : c_server (y_base y) = r. Proof. exact (side_server here there jobs c0 cuts Oc _ _ step_wide r). Qed.
Lemma pass e : (forall d, e <> H3Came d) -> idle3 e \/ carries cuts p q e -> inlet y e = Brings y [] [e] -> brings_ e y [] [e].
Proof. intros N B I. apply passed; auto; [exact (be_in _ _ _ _ (tw_beside _ _ _ Tw r))|exact (tw_back _ _ _ r Tw)|exact (tw_over _ _ _ Tw r)]. Qed.
(** What it takes to put a step together: what goes out, and what comes
    to stand in the state. *)
Lemma closes_up e y1 pre es y2 out m (c' := fst (feed (y_base y) es)) (acts := snd (feed (y_base y) es)) : brings_ e y1 pre es -> m = follow (y_in y1) (m_lanes (c_in c')) ->
  y_base y2 = c' -> y_in y2 = m -> y_ways y2 = y_ways y1 -> (y_enc y1 = None -> y_enc y2 = None) -> y_room y2 = y_room y1 -> y_wait y2 = y_wait y1 ->
  writing r (room r) (wait r) (room (negb r)) (wait (negb r)) (parts_ (negb r)) yp (events3 (l (negb r))) (events3 p) (heard (events3 (l r) ++ [e]) (my_decoder (negb r))) y2 (acts3 (l r) ++ out) (acts3 q ++ acts) ->
  (forall tr, events3 tr = es -> acts3 tr = acts -> resting r y2 (acts3 (l r) ++ out) (q ++ tr) \/ speaking r y2 (acts3 (l r) ++ out) (q ++ tr)) ->
  exists tr, events3 tr = es /\ twin (set_at Y r y2) (t ++ map (fun a => (r,a)) tr) (set_at l r (l r ++ [(e,out)])).
Proof.
  intros [B1 B2 B3 B4 (ys & B5) B6 B7 B8] Em Eb Ei Ew Ee Er1 Er2 [Wo So] Ph. destruct (wide3_fed cuts c0 s0 r es t stb step_wide B2) as (tr & T1 & T2 & T3). cbv beta in T2, T3. fold c' in T3. fold acts in T2.
  exists tr. split; [exact T1|].
  assert (La : forall l0, In l0 (m_lanes (c_in c')) -> req (l_id l0) /\ lane_of (m_lanes (c_in c')) (l_id l0) = Some l0 /\ forall ps, script (parts_ r) (l_id l0) = Some ps -> exists s, scan (l_dir l0) (meant ps) = Some s).
  { intros l0. pose proof (lanes_right here there jobs c0 cuts Oc _ _ T3 r l0) as X. rewrite set_here in X. exact X. }
  destruct (follow_right r (room r) (wait r) (room (negb r)) (wait (negb r)) (parts_ r) yp _ _ _ _ _ (m_lanes (c_in c')) y1 (conj B3 B6)) as ((R1 & R2) & (zs & R3) & R4 & R5 & R6 & R7); [intros l0 I; destruct (La _ I) as (X1 & _ & X2); auto|].
  rewrite <- Em in *. rewrite <- Ei in R1, R2, R3, R4, R5, R6, R7. apply twin_builds; [exact Tw|rewrite Eb; exact T3| | |].
  - constructor.
    + rewrite events3_snoc, events3_app, T1. destruct R1 as [A1 A2 A3 A4 A5 A6 A7 A8 [A9 A10]]. cbn [set_in y_in y_ways y_enc y_room y_wait] in *. constructor; auto; rewrite ?Ew; auto. split; congruence.
    + rewrite acts3_snoc, acts3_app, T2. exact So.
    + rewrite Eb. exact R4.
    + intros j G. rewrite Eb. destruct (R7 _ G) as [G1|(l0 & I & -> & Q)].
      * assert (G0 : gone_in (y_in y) j).
        { destruct G1 as (l1 & L1 & Q1). specialize (B4 j). destruct (lane_of (m_lanes (y_in y)) j) as [l0|] eqn:L0; [destruct B4 as (l' & L' & _ & Q' & _); exists l0; split; [exact L0|congruence]|rewrite L1 in B4; congruence]. }
        apply (be_back _ _ _ _ (tw_beside _ _ _ Tw r)) in G0. unfold c'. assert (Nu : req j).
        { destruct G0 as (l0 & L0 & _). apply lane_in in L0 as [I0 <-]. exact (proj1 (lanes_right here there jobs c0 cuts Oc _ _ step_wide r l0 I0)). }
        exact (feed_through r j es t stb Nu step_wide B2 G0).
      * destruct (La _ I) as (_ & X & _). exists l0. split; [exact X|]. unfold spent. rewrite Q. apply orb_true_r.
    + rewrite acts3_snoc. now apply Ph.
  - unfold over. rewrite !acts3_snoc, events3_snoc, acts3_app, T2. exact Wo.
  - unfold back. rewrite events3_snoc, events3_app, T1. destruct R2 as [A1 A2 A3 A4 A5]. cbn [set_in y_in y_ways] in *. constructor; auto; rewrite ?Ew; auto.
Qed.
Local Abbreviation writing_ := (writing r (room r) (wait r) (room (negb r)) (wait (negb r)) (parts_ (negb r)) yp (events3 (l (negb r))) (events3 p)).
Lemma writing_report G y0 A A' b : writing_ G y0 A A' -> writing_ G y0 (A ++ [H3Send (my_decoder r) b false]) A'.
Proof.
  intros [[B1 B2 B3 B4 B5] [C1 C2 C3 C4]]. destruct (uni_apart r) as (U1 & U2 & U3).
  assert (Sn : forall X id, id <> my_decoder r -> sent (X ++ [H3Send (my_decoder r) b false]) id = sent X id) by (intros X id N; apply sent_none; unfold sent; cbn [flat_map sent1]; now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence).
  assert (En : forall id, ended_by (A ++ [H3Send (my_decoder r) b false]) id <-> ended_by A id) by (intros id; rewrite ended_snoc; split; [intros [H|(c & [=])]; exact H|auto]).
  split; constructor; auto.
  - eapply link_ext; [exact B1| | |]; try reflexivity; [intros id Nu; repeat split; apply Sn, apart, Nu|apply Sn; exact (not_eq_sym U3)].
  - rewrite Sn by exact U1. exact B2.
  - intros id F. apply En. auto.
  - intros a Sl. rewrite snoc_in, C1 by exact Sl. split; [intros [X|X]; [exact X|subst a; destruct Sl]|auto].
  - intros id. now rewrite En.
  - intros id X. destruct (Nat.eq_dec id (my_decoder r)) as [->|N]; [auto|]. rewrite Sn in X by exact N. auto.
Qed.
Lemma writing_same G y0 y1 A A' : writing_ G y0 A A' -> y_enc y1 = y_enc y0 -> y_deaf y1 = y_deaf y0 -> y_ways y1 = y_ways y0 -> writing_ G y1 A A'.
Proof. intros [[B1 B2 B3 B4 B5] So] E1 E2 E3. split; [constructor; rewrite ?E1, ?E2, ?E3; auto|exact So]. Qed.
Theorem speaks e y1 pre es pre0 hd rest : brings_ e y1 pre es -> snd (feed (y_base y) es) = hd ++ rest -> (forall y0, c_server (y_base y0) = r -> writes y0 (hd ++ rest) = writes y0 rest) ->
  writing_ (heard (events3 (l r) ++ [e]) (my_decoder (negb r))) y1 (acts3 (l r) ++ pre0) (acts3 q ++ hd) ->
  sent (acts3 (l r) ++ pre0) (my_encoder r) <> [] -> sent (acts3 (l r) ++ pre0) (my_control r) <> [] -> sent (acts3 (l r) ++ pre0) (my_decoder r) = vint 3 ++ flat_map write_feedback (reports (m_log (y_in y))) ->
  Forall (shaped r) rest -> begun (events3 q ++ es) -> exists tr, events3 tr = es /\ twin (set_at Y r (fst (carry_on y y1 pre0 es))) (t ++ map (fun a => (r,a)) tr) (set_at l r (l r ++ [(e,snd (carry_on y y1 pre0 es))])).
Proof.
  intros Br Ac Wr Wo Oe Oc' Od Sh Bg. pose proof Br as [B1 B2 B3 B4 (ys & B5) B6 B7 B8].
  destruct (wide3_fed cuts c0 s0 r es t stb step_wide B2) as (tr & T1 & T2 & T3). cbv beta in T2, T3.
  pose proof (side_utters here there jobs c0 cuts Oc _ _ T3 r) as Ut. pose proof (side_orderly here there jobs c0 cuts Oc _ _ T3 r) as Od'. pose proof (side_spoken here there jobs c0 cuts _ _ Oc T3 r) as Sp. pose proof (side_server here there jobs c0 cuts Oc _ _ T3 r) as Sv'.
  rewrite set_here in Sv'. rewrite of3_add, of3_same, acts3_app, T2, Ac, app_assoc in Ut, Od', Sp.
  pose proof (lanes_right here there jobs c0 cuts Oc _ _ T3 r) as La. rewrite set_here in La.
  unfold carry_on. rewrite B1. destruct (feed (y_base y) es) as [c' acts] eqn:Fe. cbn [fst snd] in *. subst acts.
  destruct (follow_right r (room r) (wait r) (room (negb r)) (wait (negb r)) (parts_ r) yp _ _ _ _ _ (m_lanes (c_in c')) y1 (conj B3 B6)) as (_ & (zs & R3) & _); [intros l0 I; destruct (La _ I) as (X1 & _ & X2); auto|].
  set (m := follow (y_in y1) (m_lanes (c_in c'))) in *. set (G := heard (events3 (l r) ++ [e]) (my_decoder (negb r))) in *.
  assert (Rp : writing_ G y1 ((acts3 (l r) ++ pre0) ++ report_out y m) (acts3 q ++ hd) /\ sent (report_out y m) (my_decoder r) = flat_map write_feedback (reports (ys ++ zs))).
  { unfold report_out. assert (Lg : m_log m = m_log (y_in y) ++ ys ++ zs) by (now rewrite R3, B5, app_assoc). rewrite step_server, Lg, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. destruct (flat_map write_feedback (reports (ys ++ zs))) as [|b x]; [rewrite app_nil_r; auto|]. split; [now apply writing_report|]. unfold sent. cbn [flat_map sent1]. now rewrite Nat.eqb_refl, app_nil_r. }
  destruct Rp as [W1 Sr]. set (y0 := set_in (set_base y1 c') m).
  destruct (writes_right r (room r) (wait r) (room (negb r)) (wait (negb r)) (parts_ (negb r)) yp (events3 (l (negb r))) (events3 p) G (parts_messages here there jobs c0 Oc (negb r)) (si_ended _ _ _ _ _ _ (be_in _ _ _ _ (tw_beside _ _ _ Tw (negb r)))) rest y0
    ((acts3 (l r) ++ pre0) ++ report_out y m) (acts3 q ++ hd) Sv' (writing_same G y1 y0 _ _ W1 eq_refl eq_refl eq_refl)) as (y2 & out & Ew & [Eo En] & W2 & Dn); auto.
  1,2: now apply sent_grows.
  { intros id x f I Nu. exact (spoken_whole _ _ _ _ _ _ Sp I Nu). }
  rewrite Wr by exact Sv'. rewrite Ew. cbn [fst snd].
  apply (closes_up e y1 pre es _ _ m); auto; fold y0 in Eo; rewrite ?Fe; try (rewrite Eo; reflexivity); try reflexivity.
  - cbn [snd]. rewrite <- !app_assoc in W2. exact W2.
  - intros tr' E1 E2. right. split; [rewrite events3_app, E1; exact Bg|]. rewrite !app_assoc. split; [|split; now do 2 apply sent_grows].
    rewrite sent_app, Dn, app_nil_r, sent_app, Od, Sr, Eo. cbn [set_enc y0 set_in y_in]. rewrite R3, B5. unfold reports. now rewrite !flat_map_app, <- !app_assoc.
Qed.
Lemma writing_quiet G y0 a : Forall sendless a -> forall A A', writing_ G y0 A A' -> writing_ G y0 (A ++ a) (A' ++ a).
Proof.
  induction 1 as [|x a N F IH]; intros A A' W; [now rewrite !app_nil_r|]. change (x :: a) with ([x] ++ a). rewrite !app_assoc. apply IH. now apply writing_more.
Qed.
Lemma inner_ends : carries cuts (l (negb r)) (l r) H3Ends -> carries cuts p q H3Ends.
Proof.
  intros B. inversion B as [| | | |N X]; subst. pose proof (tw_beside _ _ _ Tw r) as Be. pose proof (tw_beside _ _ _ Tw (negb r)) as Bp. apply C_ends.
  - intros I. apply N. now apply (si_over _ _ _ _ _ _ (be_in _ _ _ _ Be)).
  - destruct X as [X|[X|X]]; [now left|right; left; exact (closes_same _ _ _ (be_out _ _ _ _ Bp) X)|right; right; exact (closes_same _ _ _ (be_out _ _ _ _ Be) X)].
Qed.
Lemma feed_one c e : feed c [e] = conn3_did c e. Proof. cbn [feed]. destruct (conn3_did c e). now rewrite app_nil_r. Qed.
(** What the user or the operator does is passed on, and nothing is made up. *)
Lemma alone tr e : events3 tr = [e] -> forall u, idle3 u -> In u (events3 tr) <-> u = e.
Proof. intros -> u _. split; [intros [->|[]]; reflexivity|intros ->; now left]. Qed.
(** Before it begins. *)
Lemma waits_right e : c_life (y_base y) = Waiting3 -> idle3 e \/ carries cuts (l (negb r)) (l r) e ->
  exists tr, (forall u, idle3 u -> In u (events3 tr) <-> u = e) /\ hushed r y e (events3 tr) /\ twin (set_at Y r (fst (dyn3_did y e))) (t ++ map (fun a => (r,a)) tr) (set_at l r (l r ++ [(e,snd (dyn3_did y e))])).
Proof.
  intros L B. destruct (side_waits here there jobs c0 cuts Oc _ _ step_wide r L) as (Eb & Ln & Ea & Id). pose proof (tw_beside _ _ _ Tw r) as [Bi Bo Bh Bb Bp].
  destruct Bp as [(Nb & Ey & Ns)|(Bg & _)]; [|destruct (idle_begun _ Id Bg)].
  assert (Nb' : ~ begun (events3 (l r))) by (intros X; apply Nb; now apply (si_open _ _ _ _ _ _ Bi)).
  assert (In' : idle3 e \/ carries cuts p q e).
  { destruct B as [B|B]; [now left|right]. pose proof B as B0. destruct B as [_|d z [Bg _]|id code [Bg _]|id code [Bg _]|_ _]; [now apply C_begin|destruct (Nb' Bg)..|now apply inner_ends]. }
  assert (Ke : (idle3 e \/ e = H3Ends) \/ e = H3Begin alpn_h3) by (destruct In' as [X|X]; [auto|]; destruct X as [_|d z [Bg _]|id code [Bg _]|id code [Bg _]|_ _]; auto; destruct (Nb Bg)).
  assert (Nc : forall d, e <> H3Came d) by (intros d ->; destruct Ke as [[[X|(j & X)]|X]|X]; discriminate).
  assert (Br : brings_ e y [] [e]) by (apply pass; [exact Nc|exact In'|destruct Ke as [[[->|(j & ->)]| ->]| ->]; reflexivity]).
  pose proof Br as [_ _ _ _ _ _ Wo _]. rewrite app_nil_r in Wo. assert (W0 : writing_ (heard (events3 (l r) ++ [e]) (my_decoder (negb r))) y (acts3 (l r)) (acts3 q)) by (split; [exact Wo|exact Bo]).
  destruct Ke as [Ke| ->].
  - assert (X : m_lanes (c_in (fst (conn3_did (y_base y) e))) = [] /\ Forall sendless (snd (conn3_did (y_base y) e))).
    { unfold conn3_did. rewrite L. destruct Ke as [[->|(j & ->)]| ->]; cbn [fst snd with_life c_in]; (split; [exact Ln|]); [constructor..|]. apply sendless_apart, lost_apart. }
    destruct X as [Ln' Sl]. assert (D : dyn3_did y e = (set_in (set_base y (fst (conn3_did (y_base y) e))) (y_in y),snd (conn3_did (y_base y) e))).
    { assert (D : dyn3_did y e = carry_on y y [] [e]) by (unfold dyn3_did; rewrite L; destruct Ke as [[->|(j & ->)]| ->]; reflexivity). rewrite D. unfold carry_on. rewrite feed_one. destruct (conn3_did (y_base y) e) as [c' a]. cbn [fst snd] in *. rewrite Ln'. cbn [follow fold_left].
      unfold report_out. rewrite skipn_all. cbn [reports flat_map app]. now rewrite writes_sendless. }
    rewrite D. cbn [fst snd]. enough (X : exists tr, events3 tr = [e] /\ twin (set_at Y r (set_in (set_base y (fst (conn3_did (y_base y) e))) (y_in y))) (t ++ map (fun a => (r,a)) tr) (set_at l r (l r ++ [(e,snd (conn3_did (y_base y) e))]))) by (destruct X as (tr & E1 & X); exists tr; split; [now apply alone|split; [rewrite E1; discriminate|exact X]]).
    apply (closes_up e y [] [e] _ _ (y_in y)); try reflexivity; auto.
    + rewrite feed_one, Ln'. reflexivity.
    + rewrite feed_one. reflexivity.
    + rewrite feed_one. apply writing_quiet; [exact Sl|]. eapply writing_same; [exact W0|..]; reflexivity.
    + intros tr E1 _. left. split; [|split; [rewrite Ey; reflexivity|apply Forall_app; auto]]. rewrite events3_app, E1. intros I. apply in_app_or in I as [I|[I|[]]]; [exact (Nb I)|]. destruct Ke as [[->|(j & ->)]| ->]; discriminate.
  - (* it begins *)
    assert (D : dyn3_did y (H3Begin alpn_h3) = carry_on y y (openings y) [H3Begin alpn_h3]) by (unfold dyn3_did; now rewrite L, (proj2 (bytes_eqb_eq _ _) eq_refl)). rewrite D.
    pose proof (wide_at_step cuts c0 s0 t stb r (H3Begin alpn_h3) step_wide In') as W1. cbv beta in W1. pose proof (side_spoken here there jobs c0 cuts _ _ Oc W1 r) as Sp. rewrite of3_add in Sp. replace (of3 r [(r,(H3Begin alpn_h3,snd (conn3_did (y_base y) (H3Begin alpn_h3))))]) with [(H3Begin alpn_h3,snd (conn3_did (y_base y) (H3Begin alpn_h3)))] in Sp by now destruct r.
    rewrite acts3_snoc, events3_snoc, Ea in Sp. cbn [app] in Sp. destruct Sp as [[N _]|[_ (rest & Er & Sh)]]; [destruct N; apply in_or_app; right; now left|].
    destruct (uni_apart r) as (U1 & U2 & U3). assert (Op : forall id, sent (acts3 (l r) ++ openings y) id = sent (openings y) id) by (intros id; now rewrite sent_app, sendless_sent).
    assert (Rm : y_room y = room r /\ y_wait y = wait r) by exact (si_room _ _ _ _ _ _ Bi). assert (En : y_enc y = None) by now rewrite Ey.
    assert (Oa : openings y = [H3Send (my_control r) (vint 0 ++ settings_of (room r) (wait r)) false; H3Send (my_decoder r) (vint 3) false; H3Send (my_encoder r) (vint 2) false]) by (unfold openings; rewrite step_server; now destruct Rm as [-> ->]).
    assert (S1 : sent (openings y) (my_control r) = vint 0 ++ settings_of (room r) (wait r)) by (rewrite Oa; unfold sent; cbn [flat_map sent1]; rewrite Nat.eqb_refl, !(proj2 (Nat.eqb_neq _ _)) by congruence; now rewrite !app_nil_r).
    assert (S2 : sent (openings y) (my_decoder r) = vint 3) by (rewrite Oa; unfold sent; cbn [flat_map sent1]; rewrite Nat.eqb_refl, !(proj2 (Nat.eqb_neq _ _)) by congruence; reflexivity).
    assert (S3 : sent (openings y) (my_encoder r) = vint 2) by (rewrite Oa; unfold sent; cbn [flat_map sent1]; rewrite Nat.eqb_refl, !(proj2 (Nat.eqb_neq _ _)) by congruence; reflexivity).
    assert (S4 : forall id, id <> my_control r -> id <> my_decoder r -> id <> my_encoder r -> sent (openings y) id = []) by (intros id N1 N2 N3; rewrite Oa; unfold sent; cbn [flat_map sent1]; now rewrite !(proj2 (Nat.eqb_neq _ _)) by congruence).
    enough (X : exists tr, events3 tr = [H3Begin alpn_h3] /\ twin (set_at Y r (fst (carry_on y y (openings y) [H3Begin alpn_h3]))) (t ++ map (fun a => (r,a)) tr) (set_at l r (l r ++ [(H3Begin alpn_h3,snd (carry_on y y (openings y) [H3Begin alpn_h3]))]))) by (destruct X as (tr & E1 & X); exists tr; split; [now apply alone|split; [rewrite E1; discriminate|exact X]]).
    apply (speaks (H3Begin alpn_h3) y [] [H3Begin alpn_h3] (openings y) [H3Send (my_control r) my_hello false] rest); auto; rewrite ?Op, ?S1, ?S2, ?S3.
    + rewrite feed_one. exact Er.
    + intros y0 Sv. cbn [app writes write1]. rewrite Sv, (proj2 (Nat.eqb_neq _ _) U1), Nat.eqb_refl, (proj2 (bytes_eqb_eq _ _) eq_refl). now destruct (writes y0 rest).
    + rewrite Ea. cbn [app]. rewrite Ea in W0. destruct W0 as [[B1 B2 B3 B4 B5] [C1 C2 C3 C4]]. split; constructor; auto.
      * rewrite En in *. eapply link_ext; [apply link_opens; [exact B1|now apply sendless_sent]| | |reflexivity].
        -- intros id Nu. destruct (apart r _ Nu) as (N1 & N2 & N3). rewrite Op, S4 by assumption. rewrite put_s_other by exact N3. rewrite sendless_sent by exact Ns. split; [reflexivity|]. split; [|reflexivity]. unfold sent. cbn [flat_map sent1]. now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence.
        -- rewrite Op. unfold ke. rewrite S3. symmetry. apply put_s_same.
      * rewrite Op, S1. right. exists []. rewrite app_nil_r. split; [reflexivity|]. unfold sent. cbn [flat_map sent1]. now rewrite Nat.eqb_refl.
      * intros id F. destruct (B5 _ F) as (b & I). exists b. apply in_or_app. now left.
      * intros a Sa. rewrite in_app_iff, C1 by exact Sa. rewrite Oa. split; [intros [[]|[X|[X|[X|[]]]]]|intros [X|[]]]; subst a; destruct Sa.
      * intros id. split; intros (b & I); [apply in_app_or in I as [I|I]; [rewrite Forall_forall in Ns; destruct (Ns _ I)|rewrite Oa in I; destruct I as [I|[I|[I|[]]]]; discriminate]|destruct I as [I|[]]; discriminate].
      * intros id b fin [[= <- _ _]|[]] Nu. destruct (apart r _ Nu) as (X & _). congruence.
      * intros id N. rewrite Op in N. destruct (Nat.eq_dec id (my_control r)); [auto|]. destruct (Nat.eq_dec id (my_decoder r)); [auto|]. destruct (Nat.eq_dec id (my_encoder r)); [auto|]. destruct N. now apply S4.
    + discriminate.
    + discriminate.
    + rewrite Ey. reflexivity.
    + apply in_or_app. right. now left.
Qed.
Lemma peer_names w id : script (parts_ w) id <> None -> req id.
Proof. intros N. destruct (script (parts_ w) id) as [ps|] eqn:P; [exact (proj1 (script_request _ _ _ P))|now destruct N]. Qed.
(** Under way. *)
Lemma runs_right e : c_life (y_base y) = Running3 -> idle3 e \/ carries cuts (l (negb r)) (l r) e ->
  exists tr, (forall u, idle3 u -> In u (events3 tr) <-> u = e) /\ hushed r y e (events3 tr) /\ twin (set_at Y r (fst (dyn3_did y e))) (t ++ map (fun a => (r,a)) tr) (set_at l r (l r ++ [(e,snd (dyn3_did y e))])).
Proof.
  intros L B. pose proof (tw_beside _ _ _ Tw r) as Be. pose proof (tw_beside _ _ _ Tw (negb r)) as Bp. destruct (side_open here there jobs c0 cuts Oc _ _ step_wide r L) as [Bg Ne].
  destruct (be_phase _ _ _ _ Be) as [(Nb & _)|(_ & Sd & Se & Sc)]; [destruct (Nb Bg)|].
  (* what the controller writes comes in whole messages *)
  assert (Sh : forall es, batch cuts p q es -> Forall (shaped r) (snd (feed (y_base y) es))).
  { intros es Ba. destruct (wide3_fed cuts c0 s0 r es t stb step_wide Ba) as (tr & T1 & T2 & T3). cbv beta in T2, T3. pose proof (side_spoken here there jobs c0 cuts _ _ Oc step_wide r) as S1. pose proof (side_spoken here there jobs c0 cuts _ _ Oc T3 r) as S2.
    rewrite of3_add, of3_same, events3_app, acts3_app, T2 in S2. destruct S1 as [[N _]|[_ (r1 & E1 & _)]]; [destruct (N Bg)|]. destruct S2 as [[N _]|[_ (r2 & E2 & F2)]]; [destruct N; apply in_or_app; now left|].
    rewrite E1 in E2. injection E2 as E2. rewrite <- E2 in F2. now apply Forall_app in F2 as [_ F2]. }
  assert (Go : forall y1 pre es, brings_ e y1 pre es -> dyn3_did y e = carry_on y y1 pre es -> (forall u, idle3 u -> In u es <-> u = e) -> hushed r y e es -> exists tr, (forall u, idle3 u -> In u (events3 tr) <-> u = e) /\ hushed r y e (events3 tr) /\ twin (set_at Y r (fst (dyn3_did y e))) (t ++ map (fun a => (r,a)) tr) (set_at l r (l r ++ [(e,snd (dyn3_did y e))]))).
  { intros y1 pre es Br D Us Hu. enough (X : exists tr, events3 tr = es /\ twin (set_at Y r (fst (dyn3_did y e))) (t ++ map (fun a => (r,a)) tr) (set_at l r (l r ++ [(e,snd (dyn3_did y e))]))) by (destruct X as (tr & E1 & X); exists tr; split; [now rewrite E1|split; [now rewrite E1|exact X]]).
    rewrite D. pose proof Br as [B1 B2 B3 B4 B5 B6 B7 B8]. pose proof (uni_apart r) as (U1 & U2 & U3).
    assert (Sp : forall id, id <> my_encoder r -> sent pre id = []) by (intros id N; destruct B8 as [->|(x & ->)]; [reflexivity|]; unfold sent; cbn [flat_map sent1]; now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence).
    apply (speaks e y1 pre es pre [] (snd (feed (y_base y) es))); auto.
    - rewrite app_nil_r. split; [exact B7|]. destruct (be_out _ _ _ _ Be) as [C1 C2 C3 C4]. constructor; auto.
      + intros a Sa. rewrite in_app_iff, <- C1 by exact Sa. split; [intros [X|X]; [exact X|]|auto]. destruct B8 as [->|(x & ->)]; [destruct X|]. destruct X as [<-|[]]. destruct Sa.
      + intros id. rewrite <- C2. split; intros (b & I); [|exists b; apply in_or_app; now left]. apply in_app_or in I as [I|I]; [now exists b|]. destruct B8 as [->|(x & ->)]; [destruct I|]. destruct I as [I|[]]. discriminate.
      + intros id N. rewrite sent_app in N. destruct (Nat.eq_dec id (my_encoder r)) as [->|X]; [auto|]. rewrite (Sp _ X), app_nil_r in N. auto.
    - now apply sent_grows.
    - now apply sent_grows.
    - rewrite sent_app, Sp, app_nil_r by exact U3. exact Sd.
    - apply in_or_app. now left. }
  assert (Ee : e = H3Ends \/ e <> H3Ends) by (destruct e; auto; right; discriminate). destruct Ee as [->|Nf].
  - apply Go with y [] [H3Ends]; [|unfold dyn3_did; now rewrite L|intros u _; split; [intros [->|[]]; reflexivity|intros ->; now left]|discriminate]. apply pass; [discriminate| |reflexivity]. right. apply inner_ends. destruct B as [[X|(j & X)]|B]; [discriminate..|exact B].
  - pose proof (side_utters here there jobs c0 cuts Oc _ _ step_wide) as Ut. pose proof (side_runs_on here there jobs c0 cuts Oc _ _ step_wide r L) as V.
    assert (In0 : exists y1 pre es, inlet y e = Brings y1 pre es /\ brings_ e y1 pre es /\ aside r y e y1 es).
    { apply inlet_right; try assumption.
      - exact step_server.
      - split; [exact (Small r)|exact (Small (negb r))].
      - exact (be_in _ _ _ _ Be).
      - exact (be_out _ _ _ _ Be).
      - exact (be_out _ _ _ _ Bp).
      - exact (tw_back _ _ _ r Tw).
      - exact (tw_over _ _ _ Tw r).
      - split; assumption.
      - intros id (b & I). destruct (ut_ends _ _ _ (Ut (negb r)) _ _ I) as (ps & P & _). exact (proj1 (script_request _ _ _ P)).
      - intros id code [I|[I|I]]; [apply (peer_names (negb (negb r))), (ut_named _ _ _ (Ut (negb r)) id code)|apply (peer_names (negb (negb r))), (ut_named _ _ _ (Ut (negb r)) id code)|apply (peer_names (negb r)), (ut_named _ _ _ (Ut r) id code)]; auto.
      - intros id Rs. assert (Nu : req id).
        { destruct (wj_traced _ _ _ _ _ _ _ (side_joined here there jobs c0 cuts Oc _ _ step_wide)) as [[T1 _] [T2 _]]. destruct Rs as (code & I).
          assert (X : In (H3Drop id code) (acts3 p) \/ In (H3Quit id code) (acts3 q)) by (destruct r; [exact (T2 _ _ I)|exact (T1 _ _ I)]).
          destruct X as [X|X]; [apply (peer_names (negb (negb r))), (ut_named _ _ _ (Ut (negb r)) id code)|apply (peer_names (negb r)), (ut_named _ _ _ (Ut r) id code)]; auto. }
        destruct (wi_through _ _ _ _ V id Nu (or_intror Rs)) as (lb & Lb & Sb). pose proof (lane_in _ _ _ Lb) as [I Eid]. destruct (be_half _ _ _ _ Be _ I) as [H1 H2]. rewrite Eid in *. unfold spent in Sb. destruct (l_quit lb) eqn:Q.
        + destruct (H2 eq_refl) as (l0 & L0 & Q0). eauto.
        + rewrite orb_false_r in Sb. pose proof (side_finned here there jobs c0 cuts Oc _ _ step_wide r _ _ L Lb Sb) as F. destruct (proj1 (si_fin _ _ _ _ _ _ (be_in _ _ _ _ Be) id) F) as (l0 & L0 & R0). eauto.
      - intros Er id Nu X. subst r.
        assert (S : script (parts_ false) id <> None).
        { destruct X as [X|X].
          - pose proof (tw_back _ _ _ false Tw) as K. destruct (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (e0 & x & W & z & past & fb & due & [A _ _ _ _ _]). destruct (rw_whole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ Nu) as [E|(ps & P & _)]; [|congruence].
            rewrite (proj1 (rw_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ Nu)), E in X. now destruct X.
          - apply (so_ended _ _ _ (be_out _ _ _ _ Bp)) in X as (b & I). destruct (ut_ends _ _ _ (Ut true) _ _ I) as (ps & P & _). cbn [negb] in P. congruence. }
        cbn [parts] in S. apply names_both in S. destruct (script (up there jobs) id) as [ps|] eqn:P; [|now destruct S].
        destruct (client_opened here there jobs c0 cuts Oc _ _ step_wide id ps L P) as (lb & Lb). pose proof (lane_in _ _ _ Lb) as [I Eid]. destruct (be_half _ _ _ _ Be _ I) as [H1 _]. rewrite Eid in H1. exact H1.
      - intros Er id ps P. subst r. cbn [parts] in P. apply script_map in P as (k & j & _ & _ & N & ->). assert (Jo : job3_ok there j = true) by (pose proof (jobs_good _ _ _ Oc) as J; rewrite forallb_forall in J; exact (J _ (nth_error_In _ _ N))). eexists. exact (sk_scan _ _ (asked_so _ _ Jo)).
      - destruct (be_phase _ _ _ _ Bp) as [(_ & _ & X)|(_ & X & _)]; [left; now apply sendless_sent|right; exact X]. }
    destruct In0 as (y1 & pre & es & I & Br & As). assert (D : dyn3_did y e = carry_on y y1 pre es) by (unfold dyn3_did; rewrite L; destruct e; try (now rewrite I); now destruct Nf).
    apply Go with y1 pre es; [exact Br|exact D|exact (inlet_user _ _ _ _ _ I)|]. intros ->. rewrite D. apply inlet_quiet in I as ->. pose proof Br as [B1 _ _ B4 _ _ _ _]. unfold carry_on. cbn [feed]. rewrite B1.
    assert (Fo : follow (y_in y1) (m_lanes (c_in (y_base y))) = y_in y1).
    { apply follow_done. intros l0 Il. destruct (be_half _ _ _ _ Be _ Il) as [H1 H2]. specialize (B4 (l_id l0)). unfold has_in, gone_in in *. destruct (lane_of (m_lanes (y_in y)) (l_id l0)) as [lx|] eqn:Lx; [|now destruct H1]. destruct B4 as (l' & L' & _ & Q' & _).
      split; [congruence|]. intros Q. destruct (H2 Q) as (l2 & E2 & Q2). exists l'. split; [exact L'|]. congruence. }
    rewrite Fo. cbn [writes snd]. rewrite app_nil_r. cbn [app]. unfold report_out. rewrite step_server. destruct (flat_map write_feedback (reports (skipn _ _))) as [|b x] eqn:Rp; [now left|right]. split; [eexists; reflexivity|]. intros d Ed Ei.
    destruct (As d Ed Ei) as [_ X]. rewrite X, skipn_all in Rp. discriminate.
Qed.
End Step.

(** ** Every run *)
Definition deep_at T (Y : bool -> dyn3) := deep3 cuts (start false) (start true) T (Y false) (Y true).
Lemma twin_start : twin start [] (fun _ => []).
Proof.
  assert (R : forall w, resting w (start w) [] []) by (intros w; split; [intros []|split; [reflexivity|constructor]]).
  constructor.
  - apply W_open.
  - intros w. destruct (opened_fresh _ (pl_opened _ _ _ (side_player here _ _ _ Oc w))) as (_ & M & _). constructor.
    + constructor; try reflexivity; try (intros; reflexivity); try (intros; cbn in *; contradiction); try (split; reflexivity).
      * intros id. split; [intros (d & [] & _)|intros (l0 & X & _); discriminate].
      * intros id (d & [] & _).
      * intros id l0 X. discriminate.
    + constructor; try reflexivity; try (intros; reflexivity); intros; cbn in *; contradiction.
    + cbn [start dyn3_open y_base]. rewrite M. intros ? [].
    + intros j (l0 & X & _). discriminate.
    + left. apply R.
  - intros w. constructor; cbn [start dyn3_open y_enc y_deaf y_ways y_in way_of find].
    + apply (link_starts w (room (negb w)) (wait (negb w)) (parts_ (negb w))), Small.
    + left. auto.
    + cbn. auto.
    + reflexivity.
    + intros id (d & [] & _).
Qed.
End Twin.
