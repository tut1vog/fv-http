(** The closed system with refusals, cancellation and GOAWAY.

    [RefH3Pair] has the two HTTP/3 programs of this repository on one QUIC
    connection, with nobody to interfere.  Here the user of the client may
    take requests back and the operator of the server may decline them or
    announce that it takes no more, whenever they like.  So streams are
    reset and no longer read, and [carries] says what QUIC makes of that:
    a reset overtakes what is on its way and nothing comes after it; the
    side that no longer reads a stream may see it reset (RFC 9000 §3.5);
    neither is reported twice.

    [wide3_joined]: neither program gives up the connection all the same,
    what one has read is always the start of what the other has written,
    and every refusal goes back to an act of the user or of the operator. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side.
Import ListNotations.

(** ** What the transport does *)
Definition stopped_in (es : list event3) id := exists code, In (H3Stopped id code) es.
Definition open_for q := begun (events3 q) /\ ~ In H3Ends (events3 q).
(** What may come next to the side whose history is [q], when that of the
    other is [p]. *)
Inductive carries (cuts : bool) (p q : trace3) : event3 -> Prop :=
| C_begin : Forall idle3 (events3 q) -> carries cuts p q (H3Begin alpn_h3)
| C_came d z : open_for q -> ~ finned (events3 q) (r3_sid d) -> ~ reset_in (events3 q) (r3_sid d) ->
    heard (events3 q) (r3_sid d) ++ r3_data d ++ z = sent (acts3 p) (r3_sid d) ->
    r3_data d <> [] \/ r3_fin d = true -> (r3_fin d = true -> z = [] /\ ended_by (acts3 p) (r3_sid d)) -> carries cuts p q (H3Came d)
| C_reset id code : open_for q -> ~ finned (events3 q) id -> ~ reset_in (events3 q) id ->
    In (H3Drop id code) (acts3 p) \/ In (H3Quit id code) (acts3 q) -> carries cuts p q (H3Reset id code)
| C_stopped id code : open_for q -> ~ stopped_in (events3 q) id -> In (H3Quit id code) (acts3 p) -> carries cuts p q (H3Stopped id code)
| C_ends : ~ In H3Ends (events3 q) -> cuts = true \/ closes (acts3 p) \/ closes (acts3 q) -> carries cuts p q H3Ends.
(** Besides, the user of the client and the operator of the server may act. *)
Inductive wide3 (cuts : bool) c0 s0 : history -> conn3 -> conn3 -> Prop :=
| W_open : wide3 cuts c0 s0 [] c0 s0
| W_client t c s e : wide3 cuts c0 s0 t c s -> idle3 e \/ carries cuts (of3 true t) (of3 false t) e -> wide3 cuts c0 s0 (t ++ [(false,(e,snd (conn3_did c e)))]) (fst (conn3_did c e)) s
| W_server t c s e : wide3 cuts c0 s0 t c s -> idle3 e \/ carries cuts (of3 false t) (of3 true t) e -> wide3 cuts c0 s0 (t ++ [(true,(e,snd (conn3_did s e)))]) c (fst (conn3_did s e)).

(** ** The two programs *)
Section Players.
Variables (here there : bytes) (jobs : list job3).
Hypothesis J : forallb (job3_ok there) jobs = true.
Lemma names_both id : script (up there jobs) id <> None <-> script (down here there jobs) id <> None.
Proof. unfold script, up, down. destruct (request_id id); [|reflexivity]. rewrite !nth_error_map. destruct (nth_error jobs (id / 4)); cbn; split; congruence. Qed.
Lemma job_named k j : identifiers AtClient Bidi (stream_of k) -> nth_error jobs k = Some j -> script (up there jobs) (stream_of k) <> None.
Proof. intros Nu N E. assert (X : script (up there jobs) (stream_of k) = Some (ask_parts there j)) by (apply script_map; eauto 6). congruence. Qed.
Theorem server_player : player (conn3_server here) (up there jobs) (down here there jobs).
Proof.
  constructor.
  - left. eauto.
  - exact (pa_script _ _ _ (server_party here there jobs J)).
  - apply names_both.
  - intros t x [Bg Fa So Fo Ti Gn Ac La Th]. cbn [conn3_server conn3_open c_server] in *. destruct Fo as (Sv & Nm & _). change (c_server x = true) in Sv. change (c_name x = here) in Nm.
    destruct (t_streams here there jobs J _ _ _ So Sv Nm Fa Ti Gn) as [A B]. constructor; [|exact B| |].
    + intros id. destruct (A id) as [X|[X|[[-> X]|[-> X]]]]; [now left|right; now left|right; right; left|right; right; right].
      * split; [reflexivity|]. exists (c_cut x). split; [exact (t_cut _ _ _ So Sv)|exact X].
      * split; [reflexivity|]. eauto.
    + intros id code X. apply names_both. rewrite Forall_forall in Ac. destruct X as [X|X]; pose proof (Ac _ X) as Y; cbn [act_fine] in Y; [|exact (proj1 Y)]. destruct Y as (_ & _ & G).
      pose proof (proj2 (so_core _ _ _ So)) as S. unfold side in S. rewrite Sv in S. destruct (se_gone _ S _ G) as (_ & l & L & _). exact (La _ _ L).
    + right. destruct (told_ids _ _ _ _ _ So Sv Fa (up_parts there jobs J) La) as (ids & N & I & E). exists ids. split; [exact N|]. split; [|exact E]. intros i Ii. apply names_both. auto.
  - discriminate.
  - cbn [conn3_server conn3_open c_server]. intros es acts x e a So (Sv & Nm & _) Fa Ti La A. change (c_server x = true) in Sv. destruct a as [| id code|id code| |]; cbn [act_fine]; auto.
    + destruct (t_drop there jobs J _ _ _ So Sv Fa Ti _ _ _ A) as (B & C & _). auto.
    + destruct (t_quit there jobs J _ _ _ So Sv Fa _ _ _ A) as (B & C). split; [|auto]. pose proof (proj2 (so_core _ _ _ So)) as S. unfold side in S. rewrite Sv in S. destruct (se_gone _ S _ C) as (_ & l & L & _). exact (La _ _ L).
Qed.
Variable c0 : conn3.
Hypothesis Oc : conn3_client there jobs = Some c0.
Lemma client_way x : forth c0 x -> c_server x = false /\ c_name x = there /\ c_jobs x = jobs.
Proof. intros (A & B & C & _). destruct (client_open _ _ _ Oc) as [E _]. rewrite E in A, B, C. auto. Qed.
Theorem client_player : player c0 (down here there jobs) (up there jobs).
Proof.
  destruct (client_open _ _ _ Oc) as [E _]. assert (Sv0 : c_server c0 = false) by now rewrite E.
  assert (Ln : forall es acts x, sound es acts x -> forth c0 x -> forall id l, lane_of (m_lanes (c_in x)) id = Some l -> script (down here there jobs) id <> None).
  { intros es acts x So Fo id l L. destruct (client_way _ Fo) as (Sv & Nm & Jb). apply names_both. destruct (in_lane _ _ _ _ _ (proj1 (so_core _ _ _ So)) L) as (Nu & _).
    destruct (as_only _ _ _ (a_asking _ _ _ So Sv) _ _ (or_introl L)) as (k & _ & A & ->). rewrite Jb in A. apply nth_error_Some in A. destruct (nth_error jobs k) as [j|] eqn:N; [|contradiction]. exact (job_named _ _ Nu N). }
  constructor.
  - right. eauto.
  - exact (pa_script _ _ _ (client_party here there jobs c0 Oc)).
  - intros id. symmetry. apply names_both.
  - intros t x [Bg Fa So Fo Ti Gn Ac La Th]. rewrite Sv0 in *. destruct (client_way _ Fo) as (Sv & Nm & Jb). destruct (a_streams here there jobs J _ _ _ So Sv Nm Jb Fa) as [A B]. constructor; [|exact B| |].
    + intros id. destruct (A id) as [X|[X|[[-> X]|[-> X]]]]; [now left|right; now left|right; right; left|right; right; right].
      * split; [reflexivity|]. exists None. split; [discriminate|exact X].
      * split; [reflexivity|]. eauto.
    + intros id code X. rewrite Forall_forall in Ac. destruct X as [X|X]; pose proof (Ac _ X) as Y; cbn [act_fine] in Y; [destruct Y; discriminate|]. apply names_both. exact (proj1 Y).
    + right. destruct (told_ids _ _ _ _ _ So Sv Fa (down_parts here there jobs J) La) as (ids & N & I & Es). exists ids. split; [exact N|]. split; [|exact Es]. intros i Ii. apply names_both. auto.
  - intros _. exact Ln.
  - rewrite Sv0. intros es acts x e a So Fo Fa Ti La A. destruct (client_way _ Fo) as (Sv & Nm & Jb). destruct a as [| id code|id code| |]; cbn [act_fine]; auto.
    + cbn [act_ok] in A. destruct A as (A & _). congruence.
    + destruct (a_quit _ Sv _ _ _ A) as (B & (x0 & C & D) & _). split; [|eauto]. destruct (as_got _ _ _ (a_asking _ _ _ So Sv) _ _ C) as (l & L & _). exact (Ln _ _ _ So Fo _ _ L).
Qed.
End Players.

(** ** Where one side stands *)
Inductive stays x0 ins : trace3 -> conn3 -> Prop :=
| SY_idle t : Forall idle3 (events3 t) -> acts3 t = [] -> stays x0 ins t x0
| SY_on t x : within x0 ins t x -> c_life x = Running3 -> Forall stream_act (acts3 t) -> stays x0 ins t x
(** the client has every outcome and has closed *)
| SY_done t t2 x : within x0 ins t x -> c_server x0 = false -> done_with x (acts3 t) -> acts3 t2 = [] -> stays x0 ins (t ++ t2) x
(** the connection has ended *)
| SY_over t t2 x : stays x0 ins t x -> c_life x = Waiting3 \/ c_life x = Running3 -> acts3 t2 = [] -> stays x0 ins (t ++ (H3Ends,lost x) :: t2) (with_life x Finished3).
Lemma silent_end t e : acts3 t = [] -> acts3 (t ++ [(e,[])]) = [].
Proof. intros E. now rewrite acts3_snoc, E. Qed.
Lemma idle_family server ins es : Forall idle3 es -> offered server ins es.
Proof. induction es as [|e es IH] using rev_ind; [constructor|]. intros F. apply Forall_app in F as [F1 F2]. inversion F2; subst. constructor; auto. Qed.
Lemma idle_begun es : Forall idle3 es -> ~ begun es.
Proof. intros F I. rewrite Forall_forall in F. destruct (F _ I) as [X|(j & X)]; discriminate. Qed.
Lemma ended_nothing (t t2 : trace3) a : ~ In H3Ends (events3 (t ++ (H3Ends,a) :: t2)) -> False.
Proof. intros N. apply N. rewrite events3_app. apply in_or_app. right. now left. Qed.
Lemma dead_step x e : c_life x = Finished3 -> conn3_did x e = (x,[]).
Proof. intros L. unfold conn3_did. now rewrite L. Qed.
Lemma with_same x l l' : with_life (with_life x l) l' = with_life x l'. Proof. reflexivity. Qed.
(** What comes belongs to the family. *)
Lemma carried_family server ins outs p q e cuts : utters (negb server) ins (acts3 p) -> utters server outs (acts3 q) -> (forall id, script ins id <> None <-> script outs id <> None) ->
  offered server ins (events3 q) -> idle3 e \/ carries cuts p q e -> e <> H3Ends -> offered server ins (events3 q ++ [e]).
Proof.
  intros [Up En Nm _] [_ _ Nm' _] Bo S [I|B] NE; [now apply OF_idle|]. destruct B as [Id|d z [Bg _] Nf _ E Some Fin|id code [Bg _] _ _ X|id code [Bg _] _ X|_ _].
  - now apply OF_begin.
  - apply OF_came; [exact S|exact Bg|]. assert (H : heard (events3 q ++ [H3Came d]) (r3_sid d) ++ z = sent (acts3 p) (r3_sid d)) by (rewrite heard_snoc; cbn [heard1]; now rewrite Nat.eqb_refl, <- app_assoc).
    destruct (r3_fin d) eqn:F.
    + destruct (Fin eq_refl) as [-> (x & I)]. destruct (En _ _ I) as (ps & P & W). rewrite app_nil_r in H. left. exists ps. split; [exact P|]. rewrite H, W. split; [exists []; now rewrite app_nil_r|auto].
    + destruct Some as [D|]; [|discriminate]. destruct (Up (r3_sid d)) as [N|[(ps & P & W)|O]].
      * exfalso. rewrite N in E. apply app_eq_nil in E as [_ E]. now apply app_eq_nil in E as [E _].
      * left. exists ps. split; [exact P|]. split; [exists z; now rewrite H|congruence].
      * right. rewrite negb_involutive in O. exists (sent (acts3 p) (r3_sid d)). split; [exact O|]. split; [exists z; now rewrite H|exact F].
  - apply OF_reset; auto. destruct X as [X|X]; [eauto|]. apply Bo. eauto.
  - apply OF_stopped; eauto.
  - congruence.
Qed.
Lemma utters_none server outs : utters server outs [].
Proof. constructor; [intros id; now left|intros id x []|intros id code [[]|[]]|now left]. Qed.
Lemma utters_still server outs acts y : utters server outs acts -> Forall (fun a => ~ stream_act a) y -> utters server outs (acts ++ y).
Proof.
  intros [A B C D] F. pose proof F as F'. rewrite Forall_forall in F'. constructor.
  - intros id. rewrite (proj1 (sent_still acts y id F)). apply A.
  - intros id x I. rewrite (proj1 (sent_still acts y id F)). apply in_app_or in I as [I|I]; [exact (B _ _ I)|destruct (F' _ I); constructor].
  - intros id code I. apply (C id code). destruct I as [I|I]; apply in_app_or in I as [I|I]; auto; destruct (F' _ I); constructor.
  - rewrite (proj1 (sent_still acts y (my_decoder server) F)). exact D.
Qed.
Theorem stays_utters x0 ins outs t x : player x0 ins outs -> stays x0 ins t x -> utters (c_server x0) outs (acts3 t).
Proof.
  intros P. induction 1 as [t _ E|t x W _ _|t t2 x W _ _ E|t t2 x _ IH _ E].
  - rewrite E. apply utters_none.
  - exact (pl_says _ _ _ P _ _ W).
  - rewrite acts3_app, E, app_nil_r. exact (pl_says _ _ _ P _ _ W).
  - rewrite acts3_app. change (acts3 ((H3Ends,lost x) :: t2)) with (lost x ++ acts3 t2). rewrite E, app_nil_r. apply utters_still; [exact IH|apply lost_apart].
Qed.
Lemma stays_never x0 ins t x : opened3 x0 -> stays x0 ins t x -> forall w, c_life x <> Failed3 w.
Proof. intros Op [t' _ _|t' x' _ L _|t1 t2 x' _ _ [L _] _|t' t2 x' _ _ _] w E; try congruence; [rewrite (proj1 (opened_fresh _ Op)) in E; discriminate|discriminate E]. Qed.
Lemma stays_on x0 ins t x a0 a : within x0 ins t x -> acts3 t = a0 ++ a -> Forall stream_act a0 -> (c_life x = Running3 /\ Forall stream_act a) \/ done_with x a -> stays x0 ins t x.
Proof.
  intros U E F0 D. pose proof (wi_forth _ _ _ _ U) as (Sv & _). destruct D as [[L F]|(L & a1 & -> & F)].
  - apply SY_on; auto. rewrite E. now apply Forall_app.
  - rewrite <- (app_nil_r t). apply SY_done; auto.
    + pose proof (so_life _ _ _ (wi_sound _ _ _ _ U)) as Lf. unfold lifeful in Lf. rewrite Sv in Lf. destruct (c_server x0); [congruence|reflexivity].
    + split; [exact L|]. exists (a0 ++ a1). split; [now rewrite E, app_assoc|now apply Forall_app].
Qed.
Theorem stays_step cuts x0 ins outs p t x e : player x0 ins outs -> runs3 x0 t x -> stays x0 ins t x -> utters (negb (c_server x0)) ins (acts3 p) -> idle3 e \/ carries cuts p t e ->
  stays x0 ins (t ++ [(e,snd (conn3_did x e))]) (fst (conn3_did x e)).
Proof.
  intros Pl R St Up B. pose proof (pl_opened _ _ _ Pl) as Op. destruct (opened_fresh _ Op) as (W0 & _). pose proof (stays_utters _ _ _ _ _ Pl St) as Ut.
  assert (Dead : c_life x = Finished3 -> (exists t1 t2, t = t1 ++ t2) -> True) by trivial. clear Dead.
  inversion St as [t' Id E E1 E2|t' x' W Rn Fs E1 E2|t1 t2 x' W Sv D Q E1 E2|t1 t2 x' St1 Lx Q E1 E2]; subst.
  - (* it has not begun *)
    assert (Fa : offered (c_server x) ins (events3 t)) by now apply idle_family.
    destruct B as [I|B]; [|destruct B as [_|d z [Bg _]|id code [Bg _]|id code [Bg _]|_ _]; try (destruct (idle_begun _ Id Bg))].
    + assert (X : conn3_did x e = (x,[])) by (unfold conn3_did; rewrite W0; destruct I as [->|(j & ->)]; reflexivity). rewrite X. cbn [fst snd]. apply SY_idle; [rewrite events3_snoc; apply Forall_app; auto|now apply silent_end].
    + unfold conn3_did. rewrite W0, (proj2 (bytes_eqb_eq _ _) eq_refl). destruct (begin_right (events3 t) x alpn_h3 Op (fun id => waiting_quiet t id (conj E Id))) as (c' & a & Bn & _). rewrite Bn. cbn [fst snd].
      pose proof (begin_ends x) as En. rewrite Bn in En. cbn [ends_so with_life c_life] in En.
      apply stays_on with (a0 := []) (a := a); [exact (within_begins _ _ _ _ _ _ Pl Id E Fa Bn)|now rewrite acts3_snoc, E|constructor|exact En].
    + unfold conn3_did. rewrite W0. cbn [fst snd]. apply (SY_over x ins t [] x); [exact St|now left|reflexivity].
  - (* it is running *)
    destruct (match e with H3Ends => true | _ => false end) eqn:Ee.
    { destruct e; try discriminate. unfold conn3_did. rewrite Rn. cbn [fst snd]. apply (SY_over x0 ins t [] x); [exact St|now right|reflexivity]. }
    assert (NE : e <> H3Ends) by (intros ->; discriminate). pose proof (carried_family _ _ _ _ _ _ _ Up Ut (pl_named _ _ _ Pl) (wi_family _ _ _ _ W) B NE) as Fa'.
    assert (Al : alive x0 t x) by (right; split; [exact (wi_sound _ _ _ _ W)|split; [exact Rn|exact (wi_forth _ _ _ _ W)]]).
    pose proof (live_ends x e) as En. assert (D : conn3_did x e = match live_step x e with Goes c' a => (c',a) | Stops w => ends3 x w end) by (unfold conn3_did; rewrite Rn; destruct e; try reflexivity; discriminate). rewrite D.
    destruct (live_step x e) as [c' a|w] eqn:Ls; [|destruct (offered_lives _ _ _ _ _ w Op (pl_script _ _ _ Pl) R Al Fa'); unfold stopped; rewrite Rn; auto].
    cbn [fst snd]. apply stays_on with (a0 := acts3 t) (a := a); [exact (within_step _ _ _ _ _ _ _ _ Pl R W Rn Fa' Ls)|apply acts3_snoc|exact Fs|rewrite <- Rn; exact En].
  - (* it has closed *)
    rewrite (dead_step _ _ (proj1 D)). cbn [fst snd]. rewrite <- app_assoc. apply SY_done; auto. now apply silent_end.
  - (* it knows that the connection has ended *)
    rewrite (dead_step (with_life x' Finished3) e eq_refl). cbn [fst snd]. rewrite <- app_assoc. cbn [app]. apply SY_over; auto. now apply silent_end.
Qed.

(** ** What is on its way *)
Lemma carried_read cuts p q e a : flows p q -> idle3 e \/ carries cuts p q e -> flows p (q ++ [(e,a)]).
Proof.
  intros F B id. rewrite events3_snoc, heard_snoc. destruct (F id) as [(z & Z) Fi].
  assert (Calm : heard1 id e = [] -> (forall d, e = H3Came d -> r3_sid d <> id) -> (exists z0, (heard (events3 q) id ++ heard1 id e) ++ z0 = sent (acts3 p) id) /\ (finned (events3 q ++ [e]) id -> heard (events3 q) id ++ heard1 id e = sent (acts3 p) id /\ ended_by (acts3 p) id)).
  { intros E N. rewrite E, app_nil_r. split; [eauto|]. intros X. apply finned_snoc in X as [X|(d & X & Y & _)]; [auto|destruct (N _ X Y)]. }
  destruct B as [[->|(j & ->)]|B]; [apply Calm; [reflexivity|discriminate]..|]. destruct B as [|d z' _ Nf _ E Some Fin| | |]; try (apply Calm; [reflexivity|discriminate]).
  destruct (Nat.eq_dec (r3_sid d) id) as [<-|N1]; [|apply Calm; [cbn; now rewrite (proj2 (Nat.eqb_neq _ _) N1)|intros d' [= <-]; exact N1]].
  cbn [heard1]. rewrite Nat.eqb_refl. split; [exists z'; now rewrite <- app_assoc|]. intros X. apply finned_snoc in X as [X|(d' & [= <-] & _ & X)]; [contradiction|]. destruct (Fin X) as [-> I]. rewrite app_nil_r in E. auto.
Qed.
Lemma uttered_write server outs p q e a : flows p q -> utters server outs (acts3 p) -> utters server outs (acts3 (p ++ [(e,a)])) -> flows (p ++ [(e,a)]) q.
Proof.
  intros F S S' id. destruct (F id) as [(z & Z) Fi]. rewrite acts3_snoc in *. split; [exists (z ++ sent a id); now rewrite sent_app, app_assoc, Z|].
  intros X. destruct (Fi X) as [A (x & I)]. assert (I' : In (H3Send id x true) (acts3 p ++ a)) by (apply in_or_app; now left). split; [|exists x; exact I'].
  destruct (ut_ends _ _ _ S _ _ I) as (ps & P & W), (ut_ends _ _ _ S' _ _ I') as (ps' & P' & W'). congruence.
Qed.

(** ** Where a refusal comes from *)
Definition breaks a := exists id code, a = H3Drop id code \/ a = H3Quit id code.
Lemma lost_whole x a : In a (lost x) -> ~ breaks a.
Proof. unfold lost. destruct (c_server x); [intros []|]. intros [<-|[]] (i & k & [E|E]); discriminate. Qed.
Theorem stays_new cuts x0 ins outs p t x e : player x0 ins outs -> runs3 x0 t x -> stays x0 ins t x -> utters (negb (c_server x0)) ins (acts3 p) -> idle3 e \/ carries cuts p t e ->
  forall a, In a (snd (conn3_did x e)) -> breaks a -> within x0 ins (t ++ [(e,snd (conn3_did x e))]) (fst (conn3_did x e)) /\ act_ok e (fst (conn3_did x e)) a.
Proof.
  intros Pl R St Up B a Ia Br. pose proof (pl_opened _ _ _ Pl) as Op. destruct (opened_fresh _ Op) as (W0 & M0 & G0 & _). pose proof (stays_utters _ _ _ _ _ Pl St) as Ut.
  inversion St as [t' Id E E1 E2|t' x' W Rn Fs E1 E2|t1 t2 x' W Sv D Q E1 E2|t1 t2 x' St1 Lx Q E1 E2]; subst.
  - destruct B as [I|B]; [|destruct B as [_|d z [Bg _]|id code [Bg _]|id code [Bg _]|_ _]; try (destruct (idle_begun _ Id Bg))].
    + exfalso. assert (X : conn3_did x e = (x,[])) by (unfold conn3_did; rewrite W0; destruct I as [->|(j & ->)]; reflexivity). rewrite X in Ia. destruct Ia.
    + assert (Fa : offered (c_server x) ins (events3 t)) by now apply idle_family. revert Ia.
      unfold conn3_did. rewrite W0, (proj2 (bytes_eqb_eq _ _) eq_refl). destruct (begin_right (events3 t) x alpn_h3 Op (fun id => waiting_quiet t id (conj E Id))) as (c' & b & Bn & _). rewrite Bn. cbn [fst snd]. intros Ia.
      destruct (begin_acts (H3Begin alpn_h3) (events3 t ++ [H3Begin alpn_h3]) _ _ _ Bn M0 G0) as [Ac _]. rewrite Forall_forall in Ac. split; [exact (within_begins _ _ _ _ _ _ Pl Id E Fa Bn)|exact (Ac _ Ia)].
    + unfold conn3_did in Ia. rewrite W0 in Ia. destruct (lost_whole _ _ Ia Br).
  - destruct (match e with H3Ends => true | _ => false end) eqn:Ee.
    { destruct e; try discriminate. unfold conn3_did in Ia. rewrite Rn in Ia. destruct (lost_whole _ _ Ia Br). }
    assert (NE : e <> H3Ends) by (intros ->; discriminate). pose proof (carried_family _ _ _ _ _ _ _ Up Ut (pl_named _ _ _ Pl) (wi_family _ _ _ _ W) B NE) as Fa'.
    assert (Al : alive x0 t x) by (right; split; [exact (wi_sound _ _ _ _ W)|split; [exact Rn|exact (wi_forth _ _ _ _ W)]]).
    pose proof (live_acts _ _ _ e (wi_sound _ _ _ _ W) Rn) as A. assert (D : conn3_did x e = match live_step x e with Goes c' a => (c',a) | Stops w => ends3 x w end) by (unfold conn3_did; rewrite Rn; destruct e; try reflexivity; discriminate). rewrite D in *.
    destruct (live_step x e) as [c' b|w] eqn:Ls; [|destruct (offered_lives _ _ _ _ _ w Op (pl_script _ _ _ Pl) R Al Fa'); unfold stopped; rewrite Rn; auto].
    cbn [fst snd] in *. destruct A as (_ & _ & A). rewrite Forall_forall in A. split; [exact (within_step _ _ _ _ _ _ _ _ Pl R W Rn Fa' Ls)|exact (A _ Ia)].
  - rewrite (dead_step _ _ (proj1 D)) in Ia. destruct Ia.
  - rewrite (dead_step (with_life x' Finished3) e eq_refl) in Ia. destruct Ia.
Qed.
Lemma opened_uncut x0 : opened3 x0 -> c_cut x0 = None.
Proof. intros [(name & ->)|(name & jobs & E)]; [reflexivity|]. destruct (client_open _ _ _ E) as [-> _]. reflexivity. Qed.
Lemma did_cut x0 ins t x e n : opened3 x0 -> stays x0 ins t x -> c_cut x = Some n -> c_cut (fst (conn3_did x e)) = Some n.
Proof.
  intros Op St Ct. destruct (c_life x) eqn:L; unfold conn3_did; rewrite L; try exact Ct.
  - inversion St; subst; [rewrite (opened_uncut _ Op) in Ct; discriminate|congruence| |discriminate L]. destruct H1 as [X _]. congruence.
  - assert (X : c_cut (fst (match live_step x e with Goes c' a => (c',a) | Stops w => ends3 x w end)) = Some n) by (destruct (live_step x e) eqn:Ls; [exact (live_cut _ _ _ _ _ Ls Ct)|exact Ct]). destruct e; try exact X.
Qed.
(** What a side is told of single streams goes back to what one of the two did. *)
Definition traced3 (p q : trace3) := (forall id code, In (H3Reset id code) (events3 q) -> In (H3Drop id code) (acts3 p) \/ In (H3Quit id code) (acts3 q)) /\
  forall id code, In (H3Stopped id code) (events3 q) -> In (H3Quit id code) (acts3 p).
Lemma traced_read cuts p q e a : traced3 p q -> idle3 e \/ carries cuts p q e -> traced3 p (q ++ [(e,a)]).
Proof.
  intros [A C] B. split; intros id code I; rewrite events3_snoc in I; rewrite ?acts3_snoc; apply in_app_or in I as [I|[->|[]]].
  - destruct (A _ _ I); [now left|right; apply in_or_app; now left].
  - destruct B as [[B|(j & B)]|B]; try discriminate. inversion B as [| |? ? _ _ _ X| |]; subst. destruct X; [now left|right; apply in_or_app; now left].
  - exact (C _ _ I).
  - destruct B as [[B|(j & B)]|B]; try discriminate. inversion B; subst. assumption.
Qed.
Lemma traced_write p q e a : traced3 p q -> traced3 (p ++ [(e,a)]) q.
Proof. intros [A C]. split; intros id code I; rewrite acts3_snoc; [destruct (A _ _ I); [left; apply in_or_app; now left|now right]|apply in_or_app; left; eauto]. Qed.

(** ** The state behind a run *)
(** The last one with the connection open; after it nothing is written. *)
Record went x0 ins (t : trace3) x t1 t2 x1 : Prop := {
  wn_run : t = t1 ++ t2;
  wn_within : within x0 ins t1 x1;
  wn_state : x = with_life x1 (c_life x);
  wn_acts : Forall (fun a => ~ stream_act a) (acts3 t2) }.
Lemma stays_went x0 ins t x : stays x0 ins t x -> (x = with_life x0 (c_life x) /\ Forall (fun a => ~ stream_act a) (acts3 t)) \/ exists t1 t2 x1, went x0 ins t x t1 t2 x1.
Proof.
  induction 1 as [t _ E|t x W _ _|t t2 x W _ _ E|t t2 x _ IH _ E].
  - left. rewrite E. split; [apply life_same|constructor].
  - right. exists t,[],x. constructor; [now rewrite app_nil_r|exact W|apply life_same|constructor].
  - right. exists t,t2,x. constructor; [reflexivity|exact W|apply life_same|rewrite E; constructor].
  - assert (L : Forall (fun a => ~ stream_act a) (acts3 ((H3Ends,lost x) :: t2))) by (change (acts3 ((H3Ends,lost x) :: t2)) with (lost x ++ acts3 t2); rewrite E, app_nil_r; apply lost_apart).
    destruct IH as [[X F]|(t1 & u & x1 & [-> W X F])].
    + left. split; [rewrite X; reflexivity|rewrite acts3_app; now apply Forall_app].
    + right. exists t1,(u ++ (H3Ends,lost x) :: t2),x1. constructor; [now rewrite app_assoc|exact W|rewrite X; reflexivity|rewrite acts3_app; now apply Forall_app].
Qed.
Lemma still_out acts id code : Forall (fun a => ~ stream_act a) acts -> ~ In (H3Drop id code) acts /\ ~ In (H3Quit id code) acts.
Proof. intros F. rewrite Forall_forall in F. split; intros I; destruct (F _ I); constructor. Qed.

(** ** Both sides *)
Theorem wide3_runs cuts c0 s0 t c s : wide3 cuts c0 s0 t c s -> runs3 c0 (of3 false t) c /\ runs3 s0 (of3 true t) s.
Proof. induction 1 as [|t c s e _ [A B] _|t c s e _ [A B] _]; [split; constructor|..]; rewrite !of3_snoc; cbn [Bool.eqb]; rewrite app_nil_r; split; auto; now constructor. Qed.
(** The runs of [RefH3Pair] are among these. *)
Definition plainly (q : trace3) := (q <> [] -> begun (events3 q) \/ In H3Ends (events3 q)) /\ forall id, ~ reset_in (events3 q) id.
Lemma brings_carries cuts p q e a : mild (acts3 p) -> plainly q -> brings cuts p q e -> carries cuts p q e /\ plainly (q ++ [(e,a)]).
Proof.
  intros M [P1 P2] B. assert (Op : q <> [] -> ~ In H3Ends (events3 q) -> open_for q) by (intros Ne N; split; [destruct (P1 Ne); [assumption|contradiction]|exact N]).
  assert (Go : q = [] \/ q <> []) by (destruct q; [now left|right; discriminate]).
  assert (Pl : (forall id code, e <> H3Reset id code) -> (q = [] -> e = H3Begin alpn_h3 \/ e = H3Ends) -> plainly (q ++ [(e,a)])).
  { intros Nr E0. unfold plainly, begun. rewrite events3_snoc. split; [intros _|intros id (code & I); apply in_app_or in I as [I|[I|[]]]; [apply (P2 id); now exists code|exact (Nr _ _ I)]].
    destruct Go as [->|Ne]; [destruct (E0 eq_refl) as [->| ->]; [left|right]; now left|]. destruct (P1 Ne) as [X|X]; [left|right]; apply in_or_app; now left. }
  destruct B as [->|d z Ne N Nf E Some Fin|id code Ne N I|id code Ne N I|N X]; [| |destruct (proj1 (M id code) I)|destruct (proj2 (M id code) I)|]; (split; [|apply Pl; [discriminate|auto; try (intros ->; now destruct Ne)]]).
  - apply C_begin. constructor.
  - apply C_came with z; auto.
  - now apply C_ends.
Qed.
Theorem closed3_wide cuts here there jobs c0 t c s : conn3_client there jobs = Some c0 -> closed3 cuts c0 (conn3_server here) t c s -> wide3 cuts c0 (conn3_server here) t c s.
Proof.
  intros Oc C. enough (X : wide3 cuts c0 (conn3_server here) t c s /\ forall who, plainly (of3 who t)) by exact (proj1 X).
  induction C as [|t c s e C [IH P] B|t c s e C [IH P] B]; [split; [apply W_open|intros [|]; split; [intros Ne; now destruct Ne|intros id (code & [])|intros Ne; now destruct Ne|intros id (code & [])]]|..];
    destruct (joined_says _ _ _ _ Oc _ _ _ (closed3_joined here _ _ _ Oc _ _ _ _ C)) as [Sc Ss].
  - destruct (brings_carries _ _ _ _ (snd (conn3_did c e)) (sp_never _ _ _ Ss) (P false) B) as [Ca Pl]. split; [constructor; auto|]. intros who. rewrite of3_snoc. destruct who; cbn [Bool.eqb]; [rewrite app_nil_r; apply P|exact Pl].
  - destruct (brings_carries _ _ _ _ (snd (conn3_did s e)) (sp_never _ _ _ Sc) (P true) B) as [Ca Pl]. split; [constructor; auto|]. intros who. rewrite of3_snoc. destruct who; cbn [Bool.eqb]; [exact Pl|rewrite app_nil_r; apply P].
Qed.

Section System.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3).
Hypothesis Oc : conn3_client there jobs = Some c0.
Let s0 := conn3_server here.
Let J := jobs_good _ _ _ Oc.
Let Pc : player c0 (down here there jobs) (up there jobs) := client_player here there jobs J c0 Oc.
Let Ps : player s0 (up there jobs) (down here there jobs) := server_player here there jobs J.
Let Cs : c_server c0 = false := client_side _ _ _ Oc.
Local Abbreviation up_ := (up there jobs).
Local Abbreviation down_ := (down here there jobs).
(** The user has taken the request back, the operator has declined it, or
    it is past the number in the GOAWAY of the server. *)
Definition cause (t : history) s id := In (H3Cancel id) (events3 (of3 false t)) \/ In (H3Cancel id) (events3 (of3 true t)) \/ exists n, c_cut s = Some n /\ n <= id.
Record wjoined (t : history) c s : Prop := {
  wj_runs : runs3 c0 (of3 false t) c /\ runs3 s0 (of3 true t) s;
  wj_client : stays c0 down_ (of3 false t) c;
  wj_server : stays s0 up_ (of3 true t) s;
  wj_up : flows (of3 false t) (of3 true t);
  wj_down : flows (of3 true t) (of3 false t);
  wj_traced : traced3 (of3 true t) (of3 false t) /\ traced3 (of3 false t) (of3 true t);
  wj_cause : forall who id code, In (H3Drop id code) (acts3 (of3 who t)) \/ In (H3Quit id code) (acts3 (of3 who t)) -> cause t s id }.
Lemma client_utters t c : stays c0 down_ t c -> utters false up_ (acts3 t).
Proof. intros A. pose proof (stays_utters _ _ _ _ _ Pc A) as X. rewrite Cs in X. exact X. Qed.
Lemma server_utters t s : stays s0 up_ t s -> utters true down_ (acts3 t).
Proof. intros A. exact (stays_utters _ _ _ _ _ Ps A). Qed.
Lemma client_within t x : within c0 down_ t x -> c_server x = false /\ c_name x = there /\ c_jobs x = jobs.
Proof. intros U. exact (client_way _ _ _ Oc _ (wi_forth _ _ _ _ U)). Qed.
Lemma server_within t x : within s0 up_ t x -> c_server x = true /\ c_name x = here.
Proof. intros U. destruct (wi_forth _ _ _ _ U) as (A & B & _). auto. Qed.
Lemma client_offered t x : within c0 down_ t x -> offered false down_ (events3 t).
Proof. intros U. rewrite <- Cs. exact (wi_family _ _ _ _ U). Qed.
(** The number that the client has read is the one that the server wrote. *)
Theorem cut_known t1 t2 c p s n : within c0 down_ t1 c -> stays s0 up_ p s -> flows p (t1 ++ t2) -> peer_cut c = Some n -> c_cut s = Some n.
Proof.
  intros U Ss F Pk. destruct (client_within _ _ U) as (Sv & _). pose proof (proj1 (so_core _ _ _ (wi_sound _ _ _ _ U))) as K. unfold peer_cut in Pk. destruct (d_st (c_door c)) as [|q [m|] r] eqn:D; try discriminate. injection Pk as ->.
  destruct (RefH3Door.settled _ _ _ _ _ _ (co_door _ _ _ K) D) as (id & rest & I & T & Dr). pose proof (dr_numbers _ _ _ (co_door _ _ _ K) _ _ I) as Nu.
  assert (Ei : id = my_control true).
  { destruct (offered_typed _ _ _ (client_offered _ _ U) id Control rest) as [(_ & E & _)|(E & _)]; [|exact T|exact E|discriminate]. unfold me in Nu. rewrite Sv in Nu. exact Nu. }
  subst id. destruct (F (my_control true)) as [(z & Z) _]. rewrite events3_app, heard_app, <- app_assoc in Z. set (z' := heard (events3 t2) (my_control true) ++ z) in *.
  assert (Sn : sent (acts3 p) (my_control true) = my_hello ++ notice3 (c_cut s) /\ cut_ok true (c_cut s)).
  { destruct (stays_went _ _ _ _ Ss) as [[_ A]|(u1 & u2 & y & [-> V E A])].
    - exfalso. rewrite (proj1 (sent_still [] _ _ A) : sent (acts3 p) _ = []) in Z. apply app_eq_nil in Z as [Z _]. rewrite Z in T. discriminate.
    - destruct (server_within _ _ V) as [Sy _]. pose proof (wi_sound _ _ _ _ V) as So. rewrite acts3_app, (proj1 (sent_still _ _ _ A)), E. change (c_cut (with_life y (c_life s))) with (c_cut y). split; [|exact (t_cut _ _ _ So Sy)].
      pose proof (co_control _ _ _ (proj1 (so_core _ _ _ So))) as X. rewrite Sy in X. exact X. }
  destruct Sn as [Sn Ok]. rewrite Sn in Z. unfold me in Dr. rewrite Sv in Dr.
  destruct (typed_split 0 _ (settings_frame ++ notice3 (c_cut s)) Control rest ltac:(unfold vlimit; lia) (eq_sym (app_assoc _ _ _)) _ eq_refl _ _ Z T) as [_ W].
  destruct (opening_drunk true (c_cut s) rest z' _ _ Ok W Dr) as [[X _]|[(p' & X & _)|(p' & n' & X & Y & _)]]; try discriminate. now injection Y as _ -> _.
Qed.
Theorem wide3_joined cuts t c s : wide3 cuts c0 s0 t c s -> wjoined t c s.
Proof.
  intros C. induction C as [|t c s e C IH B|t c s e C IH B].
  - constructor; [split; constructor|apply SY_idle; [constructor|reflexivity]..| | |split; split; intros ? ? []|intros [|] id code [[]|[]]]; intros id; (split; [exists []; reflexivity|intros (d & [] & _)]).
  - destruct IH as [[Rc Rs] A1 A2 F1 F2 [T1 T2] Ca]. pose proof (client_utters _ _ A1) as Uc. pose proof (server_utters _ _ A2) as Us. assert (Us' : utters (negb (c_server c0)) down_ (acts3 (of3 true t))) by now rewrite Cs.
    pose proof (stays_step _ _ _ _ _ _ _ _ Pc Rc A1 Us' B) as A. pose proof (stays_new _ _ _ _ _ _ _ _ Pc Rc A1 Us' B) as New. pose proof (carried_read _ _ _ _ (snd (conn3_did c e)) F2 B) as F2'.
    constructor; rewrite ?of3_snoc; cbn [Bool.eqb]; rewrite ?app_nil_r; auto.
    + split; [now constructor|exact Rs].
    + exact (uttered_write _ _ _ _ _ _ F1 Uc (client_utters _ _ A)).
    + split; [exact (traced_read _ _ _ _ _ T1 B)|exact (traced_write _ _ _ _ T2)].
    + intros who id code I. unfold cause. rewrite !of3_snoc. cbn [Bool.eqb]. rewrite app_nil_r, events3_snoc.
      assert (Old : cause t s id -> In (H3Cancel id) (events3 (of3 false t) ++ [e]) \/ In (H3Cancel id) (events3 (of3 true t)) \/ exists n, c_cut s = Some n /\ n <= id) by (intros [X|X]; [left; apply in_or_app; now left|now right]).
      rewrite of3_snoc in I. destruct who; cbn [Bool.eqb] in I; [rewrite app_nil_r in I; exact (Old (Ca _ _ _ I))|]. rewrite acts3_snoc, !in_app_iff in I.
      assert (Y : (In (H3Drop id code) (acts3 (of3 false t)) \/ In (H3Quit id code) (acts3 (of3 false t))) \/ In (H3Drop id code) (snd (conn3_did c e)) \/ In (H3Quit id code) (snd (conn3_did c e))) by tauto. clear I. destruct Y as [Y|Y]; [exact (Old (Ca _ _ _ Y))|].
      destruct Y as [Y|Y]; destruct (New _ Y ltac:(exists id,code; auto)) as [W Ok]; destruct (client_within _ _ W) as (Sv & _).
      * cbn [act_ok] in Ok. destruct Ok as [Ok _]. congruence.
      * destruct (a_quit _ Sv _ _ _ Ok) as (_ & _ & [->|(n & P & L)]); [left; apply in_or_app; right; now left|]. right. right. exists n. split; [|exact L]. apply (cut_known _ [] _ _ _ _ W A2); [now rewrite app_nil_r|exact P].
  - destruct IH as [[Rc Rs] A1 A2 F1 F2 [T1 T2] Ca]. pose proof (client_utters _ _ A1) as Uc. pose proof (server_utters _ _ A2) as Us.
    pose proof (stays_step _ _ _ _ _ _ _ _ Ps Rs A2 Uc B) as A. pose proof (stays_new _ _ _ _ _ _ _ _ Ps Rs A2 Uc B) as New. pose proof (carried_read _ _ _ _ (snd (conn3_did s e)) F1 B) as F1'.
    constructor; rewrite ?of3_snoc; cbn [Bool.eqb]; rewrite ?app_nil_r; auto.
    + split; [exact Rc|now constructor].
    + exact (uttered_write _ _ _ _ _ _ F2 Us (server_utters _ _ A)).
    + split; [exact (traced_write _ _ _ _ T1)|exact (traced_read _ _ _ _ _ T2 B)].
    + intros who id code I. unfold cause. rewrite !of3_snoc. cbn [Bool.eqb]. rewrite app_nil_r, events3_snoc.
      assert (Old : cause t s id -> In (H3Cancel id) (events3 (of3 false t)) \/ In (H3Cancel id) (events3 (of3 true t) ++ [e]) \/ exists n, c_cut (fst (conn3_did s e)) = Some n /\ n <= id).
      { intros [X|[X|(n & X & L)]]; [now left|right; left; apply in_or_app; now left|]. right. right. exists n. split; [exact (did_cut _ _ _ _ _ _ (pl_opened _ _ _ Ps) A2 X)|exact L]. }
      rewrite of3_snoc in I. destruct who; cbn [Bool.eqb] in I; [|rewrite app_nil_r in I; exact (Old (Ca _ _ _ I))]. rewrite acts3_snoc, !in_app_iff in I.
      assert (Y : (In (H3Drop id code) (acts3 (of3 true t)) \/ In (H3Quit id code) (acts3 (of3 true t))) \/ In (H3Drop id code) (snd (conn3_did s e)) \/ In (H3Quit id code) (snd (conn3_did s e))) by tauto. clear I. destruct Y as [Y|Y]; [exact (Old (Ca _ _ _ Y))|].
      assert (D : exists k, In (H3Drop id k) (acts3 (of3 true t ++ [(e,snd (conn3_did s e))]))).
      { destruct Y as [Y|Y]; [exists code; rewrite acts3_snoc; apply in_or_app; now right|]. destruct (New _ Y ltac:(exists id,code; auto)) as [W Ok]. destruct (server_within _ _ W) as (Sv & _).
        destruct (t_quit there jobs J _ _ _ (wi_sound _ _ _ _ W) Sv (wi_family _ _ _ _ W) _ _ _ Ok) as [_ G]. exact (wi_gone _ _ _ _ W _ G). }
      destruct D as (k & D). rewrite acts3_snoc in D. apply in_app_or in D as [D|D]; [exact (Old (Ca true id k (or_introl D)))|]. destruct (New _ D ltac:(exists id,k; auto)) as [W Ok]. destruct (server_within _ _ W) as (Sv & _).
      destruct (t_drop there jobs J _ _ _ (wi_sound _ _ _ _ W) Sv (wi_family _ _ _ _ W) (wi_tidy _ _ _ _ W) _ _ _ Ok) as (_ & _ & [(k' & [->| ->])|[->|X]]).
      * destruct B as [[B|(j & B)]|B]; try discriminate. inversion B as [| |? ? _ _ _ X| |]; subst. destruct X as [X|X]; [exact (Old (Ca false id k' (or_introl X)))|exact (Old (Ca true id k' (or_intror X)))].
      * destruct B as [[B|(j & B)]|B]; try discriminate. inversion B as [| | |? ? _ _ X|]; subst. exact (Old (Ca false id k' (or_intror X))).
      * right. left. apply in_or_app. right. now left.
      * right. now right.
Qed.
End System.
