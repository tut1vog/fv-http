(** What a step of one of the two HTTP/3 programs hands to the transport,
    write by write.

    [RefH3Talk] knows the octets on every stream.  A layer that writes the
    messages anew ([RefH3Dynamic]) needs more: that each write on a request
    stream is one whole message and the end of the stream
    ([whole_sends]).  [wide3_fed]: a program of [RefH3Wide] may be given
    several events at once. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide RefH3Life RefH3Dynamic RefH3Link.
From FvHttp Require RefH2App Server.
Import ListNotations.

(** ** The writes of one step *)
Definition shaped (sv : bool) a := match a with
  | H3Send id b fin => fin = true \/ (fin = false /\ id = my_decoder sv) \/ (fin = false /\ id = my_control sv /\ bytes_eqb b my_hello = false)
  | _ => True end.
Definition heads c c' := forall j l, lane_of (m_lanes (c_in c)) j = Some l -> exists l', lane_of (m_lanes (c_in c')) j = Some l' /\ l_phase l' = l_phase l.
Definition unasking c := forall j l h, lane_of (m_lanes (c_in c)) j = Some l -> head_of l = Some h -> Server.expects_continue (as3 [] h []) = false.
Lemma heads_unasking c c' : heads c c' -> unasking c' -> unasking c.
Proof. intros H U j l h L E. destruct (H _ _ L) as (l' & L' & P). apply (U _ _ _ L'). unfold head_of in *. now rewrite P. Qed.
Lemma say_whole sv c id dir data c' a : say c id dir data true = Goes c' a -> Forall (shaped sv) a /\ m_lanes (c_in c') = m_lanes (c_in c).
Proof. unfold say. destruct (swept _ _); [|discriminate]. intros [= <- <-]. split; [repeat constructor|reflexivity]. Qed.
Lemma serve3_heads c id c' a : serve3 c id = Goes c' a -> heads c c'.
Proof.
  assert (Same : forall c', m_lanes (c_in c') = m_lanes (c_in c) -> heads c c') by (intros c1 E j l L; rewrite E; eauto). unfold serve3. destruct (lane_of _ id) as [l|] eqn:L; [|intros [= <- _]; now apply Same].
  destruct (due c l) as [|m|h b stop|code]; [intros [= <- _]; now apply Same| | |intros [= <- _]; now apply Same].
  - unfold say. destruct (swept _ _); [|discriminate]. intros [= <- _]. now apply Same.
  - cbv zeta. destruct (say _ _ _ _ _) as [c1 a1|] eqn:Y; [|discriminate]. apply (say_whole true) in Y as [_ Y]. cbn [and_then]. destruct stop; cbn [leave]; intros [= <- _]; [|now apply Same]. intros j x X. cbn [with_in c_in cease m_lanes]. rewrite change_lookup, Y, X by reflexivity. destruct (_ =? _); cbn [option_map]; eauto.
Qed.
Lemma serve3_shaped c id c' a : unasking c' -> serve3 c id = Goes c' a -> Forall (shaped true) a.
Proof.
  intros U E. pose proof (heads_unasking _ _ (serve3_heads _ _ _ _ E) U) as U0. revert E. unfold serve3. destruct (lane_of _ id) as [l|] eqn:L; [|now intros [= _ <-]].
  destruct (due c l) as [|m|h b stop|code] eqn:Du; [now intros [= _ <-]| | |intros [= _ <-]; repeat constructor].
  - exfalso. unfold due in Du. destruct (_ || _); [discriminate|]. destruct (head_of l) as [h|] eqn:H; [|destruct (whole l); discriminate]. rewrite (U0 _ _ _ L H), andb_false_r in Du. cbn [andb] in Du. destruct (RefH2App.is_connect h && _); [discriminate|]. destruct (whole l); [destruct (request_ok _ _ && _); discriminate|discriminate].
  - cbv zeta. destruct (say _ _ _ _ _) as [c1 a1|] eqn:Y; [|discriminate]. apply (say_whole true) in Y as [Y _]. cbn [and_then]. destruct stop; cbn [leave]; intros [= _ <-]; apply Forall_app; (split; [exact Y|repeat constructor]).
Qed.
Lemma serves_shaped ids : forall c c' a, unasking c' -> each serve3 ids c = Goes c' a -> heads c c' /\ Forall (shaped true) a.
Proof.
  induction ids as [|id ids IH]; intros c c' a U; cbn [each]; [intros [= <- <-]; split; [intros j l L; eauto|constructor]|].
  destruct (serve3 c id) as [c1 a1|] eqn:E; [|discriminate]. cbn [and_then]. destruct (each serve3 ids c1) as [c2 a2|] eqn:F; [|discriminate]. intros [= <- <-]. destruct (IH _ _ _ U F) as [H S]. split.
  - intros j l L. destruct (serve3_heads _ _ _ _ E _ _ L) as (l1 & L1 & P1). destruct (H _ _ L1) as (l2 & L2 & P2). exists l2. split; [exact L2|congruence].
  - apply Forall_app. split; [|exact S]. apply serve3_shaped with c id c1; [exact (heads_unasking _ _ H U)|exact E].
Qed.
Definition sendless a := match a with H3Send _ _ _ => False | _ => True end.
Lemma sendless_shaped sv a : Forall sendless a -> Forall (shaped sv) a.
Proof. apply Forall_impl. now intros [| | | |]. Qed.
Lemma collects_sendless ids : forall c c' a, each collect3 ids c = Goes c' a -> Forall sendless a.
Proof.
  induction ids as [|id ids IH]; intros c c' a; cbn [each]; [intros [= _ <-]; constructor|]. destruct (collect3 c id) as [c1 a1|] eqn:E; [|discriminate]. cbn [and_then]. destruct (each collect3 ids c1) as [c2 a2|] eqn:F; [|discriminate]. intros [= _ <-].
  apply Forall_app. split; [|eauto]. revert E. unfold collect3. destruct (lane_of _ _); [|now intros [= _ <-]]. destruct (got _ _); [now intros [= _ <-]|]. destruct (whole _); [now intros [= _ <-]|]. destruct (peer_cut _); [destruct (_ <=? _)|]; intros [= _ <-]; repeat constructor.
Qed.
Lemma finish_sendless c c' a : finish c = Goes c' a -> Forall sendless a.
Proof. unfold finish. destruct (forallb _ _); intros [= _ <-]; repeat constructor. Qed.
Lemma settle_shaped sv c c' a : c_server c = sv -> (sv = true -> unasking c') -> settle c = Goes c' a -> Forall (shaped sv) a.
Proof.
  intros Sv U. unfold settle. destruct (swept _ _) as [m|[id f]]; [|discriminate]. cbv zeta. change (c_server (with_in c (counted m))) with (c_server c). rewrite Sv. destruct sv.
  - intros E. exact (proj2 (serves_shaped _ _ _ _ (U eq_refl) E)).
  - destruct (each collect3 _ _) as [c1 a1|] eqn:E; [|discriminate]. cbn [and_then]. destruct (finish c1) as [c2 a2|] eqn:F; [|discriminate]. intros [= _ <-]. apply sendless_shaped, Forall_app. split; [exact (collects_sendless _ _ _ _ E)|exact (finish_sendless _ _ _ F)].
Qed.
Lemma refuse3_sendless c id stop c' a : refuse3 c id stop = Goes c' a -> Forall sendless a.
Proof. unfold refuse3. intros [= _ <-]. constructor; [exact I|]. destruct stop; repeat constructor. Qed.
Lemma frame_not_hello n : bytes_eqb (put_frame 7 (vint62 n)) my_hello = false.
Proof.
  apply not_true_iff_false. rewrite bytes_eqb_eq. intros E. apply (f_equal take_integer) in E. unfold put_frame, my_hello in E. rewrite !vint_read in E by (unfold vlimit; lia). apply (f_equal (option_map fst)) in E. cbn [option_map fst] in E. discriminate.
Qed.
Theorem step_shaped sv c e c' a : c_server c = sv -> (sv = true -> unasking c') -> running_step c e = Goes c' a -> Forall (shaped sv) a.
Proof.
  intros Sv U. assert (Idle : Goes c [] = Goes c' a -> Forall (shaped sv) a) by (intros [= _ <-]; constructor). assert (Settle : forall c1, c_server c1 = c_server c -> settle c1 = Goes c' a -> Forall (shaped sv) a) by (intros c1 E; apply settle_shaped; [congruence|exact U]).
  assert (Rf : forall c1 id stop, refuse3 c1 id stop = Goes c' a -> Forall (shaped sv) a) by (intros c1 id stop E; apply sendless_shaped; exact (refuse3_sendless _ _ _ _ _ E)).
  destruct e as [p|d|id code|id code| | |id]; cbn [running_step]; try discriminate; cbv zeta.
  - destruct (peer_uni _ _).
    + unfold uni_came. cbv zeta. destruct (uni_step _ _ _ _ _) as [dr|]; [|discriminate]. destruct (kind_of _ _) as [k|]; [|now apply Settle]. destruct k; try now apply Settle.
      * destruct (instruct _ _ _ _) as [[m z]|]; [|discriminate]. now apply Settle.
      * destruct (attend _ _); [|discriminate]. intros [= _ <-]. constructor.
    + destruct (request_id _); [|destruct (_ && _); discriminate]. unfold request_step. cbv zeta. destruct (known _ _); [now apply Settle|]. destruct (negb _); [discriminate|]. destruct (late _ _); [apply Rf|now apply Settle].
  - destruct (peer_uni _ _); [destruct (uni_reset _ _); [discriminate|exact Idle]|]. destruct (request_id _); [|destruct (_ && _); discriminate]. destruct (c_server c); [destruct (over3 _ _); [exact Idle|apply Rf]|].
    destruct (known _ _); [|discriminate]. destruct (got _ _); [exact Idle|]. intros E. apply sendless_shaped. exact (finish_sendless _ _ _ E).
  - destruct (my_critical _ _); [discriminate|]. destruct (_ && _); [apply Rf|exact Idle].
  - unfold leave3. destruct (c_server c) eqn:S1, (c_cut c); try exact Idle. cbv zeta. destruct (_ <? _)%Z; [|exact Idle]. intros [= _ <-]. constructor; [|constructor]. right. right. subst sv. split; [reflexivity|]. split; [reflexivity|]. apply frame_not_hello.
  - unfold cancel3. destruct (negb _); [exact Idle|]. destruct (c_server c); [destruct (over3 _ _); [exact Idle|apply Rf]|]. destruct (got _ _); [exact Idle|]. cbn [leave and_then]. destruct (finish _) as [c2 a2|] eqn:F; [|discriminate]. intros [= _ <-]. apply sendless_shaped. constructor; [exact I|exact (finish_sendless _ _ _ F)].
Qed.
Lemma live_shaped sv c e c' a : c_server c = sv -> (sv = true -> unasking c') -> live_step c e = Goes c' a -> Forall (shaped sv) a.
Proof.
  intros Sv U. unfold live_step. destruct (running_step c e) as [c1 a1|] eqn:E; [|discriminate]. intros [= <- <-]. apply Forall_app. split; [|exact (step_shaped _ _ _ _ _ Sv U E)].
  unfold tell_back. destruct (flat_map _ _); [constructor|]. constructor; [|constructor]. right. left. rewrite Sv. auto.
Qed.
Definition greets sv a := exists r, a = H3Send (my_control sv) my_hello false :: r /\ Forall (shaped sv) r.
Lemma begin_shaped sv c c' a : c_server c = sv -> begin3 c = Goes c' a -> greets sv a.
Proof.
  intros Sv. unfold begin3. cbn [and_then]. change (c_server (with_life c Running3)) with (c_server c). change (c_jobs (with_life c Running3)) with (c_jobs c). rewrite Sv.
  assert (D : shaped sv (H3Send (my_decoder sv) (vint 3) false)) by (right; left; auto).
  destruct sv; [intros [= _ <-]; eexists; split; [reflexivity|]; constructor; [exact D|constructor]|].
  assert (X : forall l x x' b, each ask_one l x = Goes x' b -> Forall (shaped false) b).
  { induction l as [|[k j] l IH]; intros x x' b; cbn [each]; [intros [= _ <-]; constructor|]. destruct (ask_one x (k,j)) as [x1 b1|] eqn:E; [|discriminate]. cbn [and_then]. destruct (each ask_one l x1) as [x2 b2|] eqn:F; [|discriminate]. intros [= _ <-].
    apply Forall_app. split; [|eauto]. unfold ask_one in E. cbv zeta in E. exact (proj1 (say_whole false _ _ _ _ _ _ E)). }
  destruct (each ask_one _ _) as [c1 a1|] eqn:E; [|discriminate]. cbn [and_then]. destruct (finish c1) as [c2 a2|] eqn:F; [|discriminate]. intros [= _ <-]. eexists. split; [reflexivity|]. constructor; [exact D|]. apply Forall_app. split; [exact (X _ _ _ _ E)|]. apply sendless_shaped. exact (finish_sendless _ _ _ F).
Qed.

(** ** One side of the system *)
Lemma nonstream_shaped sv a : Forall (fun a => ~ stream_act a) a -> Forall (shaped sv) a.
Proof. apply Forall_impl. intros [| | | |] N; try exact I. destruct (N I). Qed.
(** For a server: no request asks to be told to go on. *)
Definition plainly_asked x0 ins := c_server x0 = true -> forall t x, within x0 ins t x -> unasking x.
Theorem stays_shaped cuts x0 ins outs p t x e : player x0 ins outs -> plainly_asked x0 ins -> runs3 x0 t x -> stays x0 ins t x -> utters (negb (c_server x0)) ins (acts3 p) -> idle3 e \/ carries cuts p t e ->
  let a := snd (conn3_did x e) in
  (c_life x = Waiting3 /\ e = H3Begin alpn_h3 /\ greets (c_server x0) a) \/ ((c_life x = Waiting3 -> a = [] \/ e = H3Ends) /\ Forall (shaped (c_server x0)) a).
Proof.
  intros Pl Pn R St Up B. pose proof (pl_opened _ _ _ Pl) as Op. destruct (opened_fresh _ Op) as (W0 & M0 & G0 & _). pose proof (stays_utters _ _ _ _ _ Pl St) as Ut.
  assert (Lo : forall x, Forall (shaped (c_server x0)) (lost x)) by (intros y; apply nonstream_shaped, lost_apart).
  inversion St as [t' Id E E1 E2|t' x' W Rn Fs E1 E2|t1 t2 x' W Sv D Q E1 E2|t1 t2 x' St1 Lx Q E1 E2]; subst.
  - destruct B as [I|B]; [|destruct B as [_|d z [Bg _]|id code [Bg _]|id code [Bg _]|_ _]; try (destruct (idle_begun _ Id Bg))].
    + right. assert (X : conn3_did x e = (x,[])) by (unfold conn3_did; rewrite W0; destruct I as [->|(j & ->)]; reflexivity). rewrite X. cbn [snd]. auto.
    + left. split; [exact W0|]. split; [reflexivity|].
      unfold conn3_did. rewrite W0, (proj2 (bytes_eqb_eq _ _) eq_refl). destruct (begin_right (events3 t) x alpn_h3 Op (fun id => waiting_quiet t id (conj E Id))) as (c' & b & Bn & _). rewrite Bn. cbn [snd]. exact (begin_shaped _ _ _ _ eq_refl Bn).
    + right. unfold conn3_did. rewrite W0. cbn [snd]. auto.
  - right. split; [congruence|]. destruct (match e with H3Ends => true | _ => false end) eqn:Ee.
    { destruct e; try discriminate. unfold conn3_did. rewrite Rn. apply Lo. }
    assert (NE : e <> H3Ends) by (intros ->; discriminate). pose proof (carried_family _ _ _ _ _ _ _ Up Ut (pl_named _ _ _ Pl) (wi_family _ _ _ _ W) B NE) as Fa'.
    assert (Al : alive x0 t x) by (right; split; [exact (wi_sound _ _ _ _ W)|split; [exact Rn|exact (wi_forth _ _ _ _ W)]]).
    assert (D : conn3_did x e = match live_step x e with Goes c' a => (c',a) | Stops w => ends3 x w end) by (unfold conn3_did; rewrite Rn; destruct e; try reflexivity; discriminate). rewrite D in *.
    destruct (live_step x e) as [c' b|w] eqn:Ls; [|destruct (offered_lives _ _ _ _ _ w Op (pl_script _ _ _ Pl) R Al Fa'); unfold stopped; rewrite Rn; auto].
    cbn [snd]. pose proof (proj1 (wi_forth _ _ _ _ W)) as Sv. pose proof (within_step _ _ _ _ _ _ _ _ Pl R W Rn Fa' Ls) as W'. apply live_shaped with x e c'; [exact Sv|intros X; exact (Pn X _ _ W')|exact Ls].
  - right. rewrite (dead_step _ _ (proj1 D)). cbn [snd]. split; [auto|constructor].
  - right. rewrite (dead_step (with_life x' Finished3) e eq_refl). cbn [snd]. split; [auto|constructor].
Qed.
Lemma stays_orderly x0 ins t x : stays x0 ins t x -> orderly (acts3 t).
Proof.
  assert (App : forall b a, orderly a -> Forall (fun a => ~ stream_act a) b -> orderly (a ++ b)).
  { induction b as [|y b IH]; intros a O F; [now rewrite app_nil_r|]. inversion F; subst. change (y :: b) with ([y] ++ b). rewrite app_assoc. apply IH; [|assumption]. apply orderly_idle; [exact O|]. intros id. destruct y; try reflexivity; destruct H1; exact I. }
  intros S. destruct (stays_went _ _ _ _ S) as [[_ F]|(t1 & t2 & x1 & [-> W _ F])]; [exact (App _ [] orderly_none F)|]. rewrite acts3_app. apply App; [|exact F]. exact (co_orderly _ _ _ (proj1 (so_core _ _ _ (wi_sound _ _ _ _ W)))).
Qed.

(** ** Whole messages *)
Lemma shut_by acts id b : In (H3Send id b true) acts -> shut acts id = true.
Proof. intros I. unfold shut. apply existsb_exists. exists (H3Send id b true). split; [exact I|]. cbn. apply Nat.eqb_refl. Qed.
Lemma silent_unless acts id : (forall b fin, ~ In (H3Send id b fin) acts) -> sent acts id = [].
Proof.
  induction acts as [|a acts IH]; intros N; [reflexivity|]. cbn. fold (sent acts id). rewrite IH by (intros b fin I; apply (N b fin); now right). rewrite app_nil_r. destruct a as [i b fin| | | |]; try reflexivity. cbn. destruct (Nat.eqb_spec i id) as [->|]; [|reflexivity]. destruct (N b fin). now left.
Qed.
Theorem whole_sends sv outs a id b fin c : utters sv outs (a ++ H3Send id b fin :: c) -> orderly (a ++ H3Send id b fin :: c) -> identifiers AtClient Bidi id ->
  (forall x f, In (H3Send id x f) (a ++ H3Send id b fin :: c) -> f = true) -> fin = true /\ sent a id = [] /\ (forall x f, ~ In (H3Send id x f) a) /\ exists ps, script outs id = Some ps /\ b = written ps.
Proof.
  intros U O Nu Al. assert (F : fin = true) by (apply (Al b); apply in_or_app; right; now left). subst fin.
  assert (Na : forall x f, ~ In (H3Send id x f) a).
  { intros x f I. pose proof (Al x f (in_or_app _ _ _ (or_introl I))) as ->. apply shut_by in I. pose proof (O a (H3Send id b true) c id eq_refl) as X. cbn [uses] in X. rewrite Nat.eqb_refl in X. rewrite X in I by reflexivity. discriminate. }
  assert (Nc : forall x f, ~ In (H3Send id x f) c).
  { intros x f I. apply in_split in I as (c1 & c2 & ->). assert (E : a ++ H3Send id b true :: c1 ++ H3Send id x f :: c2 = (a ++ H3Send id b true :: c1) ++ H3Send id x f :: c2) by now rewrite <- app_assoc.
    pose proof (O _ _ _ id E) as X. cbn [uses] in X. rewrite Nat.eqb_refl in X. specialize (X eq_refl). rewrite shut_app in X. cbn in X. rewrite Nat.eqb_refl, orb_true_r in X. discriminate. }
  split; [reflexivity|]. pose proof (silent_unless _ _ Na) as Sa. split; [exact Sa|]. split; [exact Na|]. destruct (ut_ends _ _ _ U id b) as (ps & P & W); [apply in_or_app; right; now left|]. exists ps. split; [exact P|].
  rewrite <- W, sent_app, Sa. cbn. rewrite Nat.eqb_refl. fold (sent c id). now rewrite (silent_unless _ _ Nc), app_nil_r.
Qed.

(** ** Several events at once *)
Lemma feed_life es : forall c, c_life c = Finished3 -> feed c es = (c,[]).
Proof. induction es as [|e es IH]; intros c F; [reflexivity|]. cbn [feed]. now rewrite (dead_step _ _ F), IH. Qed.
Lemma of3_same who (tr : trace3) : of3 who (map (fun x => (who,x)) tr) = tr.
Proof. unfold of3. induction tr as [|x tr IH]; [reflexivity|]. cbn. now rewrite Bool.eqb_reflx, IH. Qed.
Lemma of3_across who (tr : trace3) : of3 (negb who) (map (fun x => (who,x)) tr) = [].
Proof. unfold of3. induction tr as [|x tr IH]; [reflexivity|]. cbn. destruct who; exact IH. Qed.
Lemma of3_add who t u : of3 who (t ++ u) = of3 who t ++ of3 who u. Proof. apply flat_map_app. Qed.
(** The two sides by name. *)
Definition wide_at cuts c0 s0 t (st : bool -> conn3) := wide3 cuts c0 s0 t (st false) (st true).
Definition set_at {A} (f : bool -> A) who v := fun b => if Bool.eqb b who then v else f b.
Lemma set_here {A} (f : bool -> A) who v : set_at f who v who = v. Proof. unfold set_at. now rewrite Bool.eqb_reflx. Qed.
Lemma set_there {A} (f : bool -> A) who v : set_at f who v (negb who) = f (negb who). Proof. unfold set_at. now destruct who. Qed.
Lemma wide_at_step cuts c0 s0 t st who e : wide_at cuts c0 s0 t st -> idle3 e \/ carries cuts (of3 (negb who) t) (of3 who t) e ->
  wide_at cuts c0 s0 (t ++ [(who,(e,snd (conn3_did (st who) e)))]) (set_at st who (fst (conn3_did (st who) e))).
Proof. unfold wide_at, set_at. intros W B. destruct who; cbn [Bool.eqb negb] in *; now constructor. Qed.
(** Events of different streams do not stand in each other's way. *)
Inductive batch cuts p q : list event3 -> Prop :=
| BA_one e : idle3 e \/ carries cuts p q e -> batch cuts p q [e]
| BA_news es : (forall e, In e es -> (exists d, e = H3Came d) /\ carries cuts p q e) -> NoDup (sids es) -> batch cuts p q es.
Lemma carries_past cuts p q d d' a : r3_sid d' <> r3_sid d -> carries cuts p q (H3Came d') -> carries cuts p (q ++ [(H3Came d,a)]) (H3Came d').
Proof.
  intros N B. inversion B as [|? z [Bg En] Nf Nr E Some Fin| | |]; subst. apply C_came with z; auto.
  - unfold open_for, begun. rewrite events3_snoc. split; [apply in_or_app; now left|]. intros I. apply in_app_or in I as [I|[I|[]]]; [exact (En I)|discriminate].
  - rewrite events3_snoc. intros X. apply finned_snoc in X as [X|(x & [= <-] & X & _)]; [exact (Nf X)|congruence].
  - rewrite events3_snoc. intros (code & I). apply in_app_or in I as [I|[I|[]]]; [apply Nr; now exists code|discriminate].
  - rewrite events3_snoc, heard_other by congruence. exact E.
Qed.
Theorem wide3_fed cuts c0 s0 who es : forall t st, wide_at cuts c0 s0 t st -> batch cuts (of3 (negb who) t) (of3 who t) es ->
  exists tr, events3 tr = es /\ acts3 tr = snd (feed (st who) es) /\ wide_at cuts c0 s0 (t ++ map (fun x => (who,x)) tr) (set_at st who (fst (feed (st who) es))).
Proof.
  assert (One : forall t st e, wide_at cuts c0 s0 t st -> idle3 e \/ carries cuts (of3 (negb who) t) (of3 who t) e -> forall u st', st' who = fst (conn3_did (st who) e) -> (forall b, b <> who -> st' b = st b) ->
    u = t ++ [(who,(e,snd (conn3_did (st who) e)))] -> wide_at cuts c0 s0 u st').
  { intros t st e W B u st' H1 H2 ->. pose proof (wide_at_step _ _ _ _ _ _ _ W B) as X. unfold wide_at in *. unfold set_at in X. destruct who; cbn [Bool.eqb] in X; [rewrite H1, (H2 false) by discriminate|rewrite H1, (H2 true) by discriminate]; exact X. }
  assert (News : forall es t st, wide_at cuts c0 s0 t st -> (forall e, In e es -> (exists d, e = H3Came d) /\ carries cuts (of3 (negb who) t) (of3 who t) e) -> NoDup (sids es) ->
    exists tr, events3 tr = es /\ acts3 tr = snd (feed (st who) es) /\ wide_at cuts c0 s0 (t ++ map (fun x => (who,x)) tr) (set_at st who (fst (feed (st who) es)))).
  { clear es. induction es as [|e es IH]; intros t st W H N.
    - exists []. split; [reflexivity|]. split; [reflexivity|]. cbn [map feed fst]. rewrite app_nil_r. unfold wide_at, set_at in *. destruct who; exact W.
    - destruct (H e (or_introl eq_refl)) as [(d & ->) B]. unfold sids in N. cbn [flat_map app] in N. fold (sids es) in N. inversion N as [|? ? N1 N2]; subst.
      set (a1 := snd (conn3_did (st who) (H3Came d))). set (c1 := fst (conn3_did (st who) (H3Came d))). set (t1 := t ++ [(who,(H3Came d,a1))]).
      assert (W1 : wide_at cuts c0 s0 t1 (set_at st who c1)) by (eapply (One t st); [exact W|right; exact B|apply set_here|intros b Nb; unfold set_at; destruct (Bool.eqb_spec b who); congruence|reflexivity]).
      destruct (IH t1 (set_at st who c1) W1) as (tr & E1 & E2 & E3).
      + intros e I. destruct (H e (or_intror I)) as [(d' & ->) B']. split; [eauto|]. unfold t1. rewrite !of3_add. replace (of3 (negb who) [(who,(H3Came d,a1))]) with (@nil (event3 * list action3)) by now destruct who. replace (of3 who [(who,(H3Came d,a1))]) with [(H3Came d,a1)] by now destruct who.
        rewrite app_nil_r. apply carries_past; [|exact B']. intros X. apply N1. unfold sids. apply in_flat_map. exists (H3Came d'). split; [exact I|now left].
      + exact N2.
      + rewrite set_here in E2, E3. exists ((H3Came d,a1) :: tr). cbn [feed]. rewrite (surjective_pairing (conn3_did (st who) (H3Came d))). fold a1 c1. rewrite (surjective_pairing (feed c1 es)). cbn [fst snd]. split; [cbn; now rewrite <- E1|]. split; [change (acts3 ((H3Came d,a1) :: tr)) with (a1 ++ acts3 tr); now rewrite E2|].
        cbn [map]. unfold t1 in E3. rewrite <- app_assoc in E3. cbn [app] in E3. unfold wide_at, set_at in *. destruct who; exact E3. }
  intros t st W B. destruct B as [e B|es H N]; [|now apply News].
  exists [(e,snd (conn3_did (st who) e))]. split; [reflexivity|]. cbn [feed]. destruct (conn3_did (st who) e) as [c1 a1] eqn:E. cbn [fst snd]. split; [reflexivity|]. cbn [map]. eapply (One t st e W B); [rewrite set_here, E; reflexivity|intros b Nb; unfold set_at; destruct (Bool.eqb_spec b who); congruence|now rewrite E].
Qed.
