(** One of the two HTTP/3 programs on its own, when requests may be
    refused, taken back, or ruled out by a GOAWAY: what holds of it after
    any events of the family of [RefH3Offer], and that it goes on. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Offer RefH3Talk.
Import ListNotations.

(** ** Which streams there are *)
Definition same_ids c c' := forall id, lane_of (m_lanes (c_in c')) id = None <-> lane_of (m_lanes (c_in c)) id = None.
Lemma ids_trans a b c : same_ids a b -> same_ids b c -> same_ids a c.
Proof. intros A B id. now rewrite (B id), (A id). Qed.
Lemma ids_same c c' : m_lanes (c_in c') = m_lanes (c_in c) -> same_ids c c'.
Proof. intros E id. now rewrite E. Qed.
Lemma ids_change c c' id g : (forall x, l_id (g x) = l_id x) -> m_lanes (c_in c') = change (m_lanes (c_in c)) id g -> same_ids c c'.
Proof. intros G E j. rewrite E, change_lookup by exact G. destruct (j =? id); [|reflexivity]. now destruct (lane_of _ j). Qed.
Lemma then_ids c r k c' a : and_then r k = Goes c' a -> (forall c1 b, r = Goes c1 b -> same_ids c c1) -> (forall c1 c2 b, k c1 = Goes c2 b -> same_ids c1 c2) -> same_ids c c'.
Proof. destruct r as [c1 b1|]; cbn [and_then]; [|discriminate]. destruct (k c1) as [c2 b2|] eqn:E; [|discriminate]. intros [= <- _] A B. eapply ids_trans; eauto. Qed.
Lemma each_ids {A} (k : conn3 -> A -> result3) : (forall c x c' a, k c x = Goes c' a -> same_ids c c') -> forall l c c' a, each k l c = Goes c' a -> same_ids c c'.
Proof. intros H. induction l as [|x l IH]; intros c c' a; cbn [each]; [intros [= <- _]; now apply ids_same|]. intros E. eapply then_ids; eauto. Qed.
Lemma say_ids c id dir data fin c' a : say c id dir data fin = Goes c' a -> same_ids c c'.
Proof. unfold say. destruct (swept _ _); [|discriminate]. intros [= <- _]. now apply ids_same. Qed.
Lemma serve3_ids c id c' a : serve3 c id = Goes c' a -> same_ids c c'.
Proof.
  unfold serve3. destruct (lane_of _ _); [|intros [= <- _]; now apply ids_same]. destruct (due c l) as [|m|h b stop|code]; [intros [= <- _]; now apply ids_same|apply say_ids| |intros [= <- _]; now apply ids_same].
  cbv zeta. intros E. eapply then_ids; [exact E|intros c1 b1; apply say_ids|]. intros c1 c2 b1. destruct stop; cbn [leave]; intros [= <- _]; [|now apply ids_same]. now apply ids_change with id RefH3Mind.left.
Qed.
Lemma collect3_ids c id c' a : collect3 c id = Goes c' a -> same_ids c c'.
Proof.
  unfold collect3. destruct (lane_of _ _); [|intros [= <- _]; now apply ids_same]. destruct (got c id); [intros [= <- _]; now apply ids_same|]. destruct (whole l); [intros [= <- _]; now apply ids_same|].
  destruct (peer_cut c) as [n|]; [|intros [= <- _]; now apply ids_same]. destruct (n <=? id); cbn [leave]; intros [= <- _]; [|now apply ids_same]. now apply ids_change with id RefH3Mind.left.
Qed.
Lemma finish_ids c c' a : finish c = Goes c' a -> same_ids c c'.
Proof. unfold finish. destruct (forallb _ _); intros [= <- _]; now apply ids_same. Qed.
Lemma settle_ids c c' a : settle c = Goes c' a -> same_ids c c'.
Proof.
  unfold settle. destruct (swept _ _) as [m|[id f]] eqn:Sw; [|discriminate]. cbv zeta. intros E. apply ids_trans with (with_in c (counted m)).
  { intros id. change (c_in (with_in c (counted m))) with (counted m). rewrite (proj1 (counted_facts m)). pose proof (swept_lookup _ _ _ Sw id) as X. destruct (lane_of (m_lanes (c_in c)) id); [destruct X as (l' & -> & _); split; discriminate|rewrite X; reflexivity]. }
  revert E. destruct (c_server _); [apply each_ids, serve3_ids|]. intros E. eapply then_ids; [exact E|apply each_ids, collect3_ids|apply finish_ids].
Qed.
Lemma refuse3_ids c id stop c' a : refuse3 c id stop = Goes c' a -> forall j, lane_of (m_lanes (c_in c)) j = None -> j <> id -> lane_of (m_lanes (c_in c')) j = None.
Proof.
  unfold refuse3. intros [= <- _] j L N. set (c0 := match lane_of (m_lanes (c_in c)) id with Some _ => c | None => with_in c (enroll (c_in c) id Request) end).
  change (m_lanes (c_in (with_gone (with_in c0 (cease (c_in c0) id)) id))) with (change (m_lanes (c_in c0)) id RefH3Mind.left). rewrite change_lookup by reflexivity. rewrite (proj2 (Nat.eqb_neq _ _) N).
  unfold c0. destruct (lane_of (m_lanes (c_in c)) id); [exact L|]. change (m_lanes (c_in (with_in c (enroll (c_in c) id Request)))) with (m_lanes (c_in c) ++ [new_lane id Request]). rewrite lane_app, L. unfold lane_of. cbn. now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence.
Qed.
Definition names e id := match e with H3Came d => r3_sid d = id | H3Reset j _ | H3Stopped j _ => j = id | _ => False end.
Lemma step_ids c e c' a : running_step c e = Goes c' a -> forall j, lane_of (m_lanes (c_in c)) j = None -> lane_of (m_lanes (c_in c')) j = None \/ names e j.
Proof.
  intros H j L. destruct (Nat.eq_dec j match e with H3Came d => r3_sid d | H3Reset i _ | H3Stopped i _ => i | _ => S j end) as [E|N].
  { destruct e; try (now right); lia. }
  left. assert (Same : same_ids c c' -> lane_of (m_lanes (c_in c')) j = None) by (intros X; now apply X).
  destruct e as [p|d|id code|id code| | |id]; cbn [running_step] in H; try discriminate; cbv zeta in H.
  - destruct (peer_uni _ _).
    + apply Same. unfold uni_came in H. cbv zeta in H. destruct (uni_step _ _ _ _ _) as [dr|]; [|discriminate]. assert (Q : forall c1, m_lanes (c_in c1) = m_lanes (c_in c) -> settle c1 = Goes c' a -> same_ids c c') by (intros c1 E X; eapply ids_trans; [exact (ids_same _ _ E)|exact (settle_ids _ _ _ X)]).
      destruct (kind_of _ _) as [k|]; [|exact (Q (with_door c dr) eq_refl H)]. destruct k; try exact (Q (with_door c dr) eq_refl H).
      * destruct (instruct _ _ _ _) as [[m z]|] eqn:I; [|discriminate]. apply instruct_lanes in I. exact (Q (with_ins (with_in (with_door c dr) m) z) I H).
      * destruct (attend _ _); [|discriminate]. injection H as <- _. now apply ids_same.
    + destruct (request_id _); [|destruct (_ && _); discriminate]. unfold request_step in H. cbv zeta in H.
      assert (P : forall c1, lane_of (m_lanes (c_in c1)) j = None -> settle (with_in c1 (pour (c_in c1) (r3_sid d) (r3_data d) (r3_fin d))) = Goes c' a -> lane_of (m_lanes (c_in c')) j = None).
      { intros c1 L1 X. apply (settle_ids _ _ _ X). change (m_lanes (c_in (with_in c1 (pour (c_in c1) (r3_sid d) (r3_data d) (r3_fin d))))) with (change (m_lanes (c_in c1)) (r3_sid d) (poured (r3_data d) (r3_fin d))).
        rewrite change_lookup by (intros x; unfold poured; now destruct (_ || _)). now rewrite (proj2 (Nat.eqb_neq _ _) N). }
      destruct (known _ _); [exact (P c L H)|]. destruct (negb _); [discriminate|]. destruct (late _ _); [exact (refuse3_ids _ _ _ _ _ H _ L N)|].
      apply (P (with_in c (enroll (c_in c) (r3_sid d) Request))); [|exact H]. change (m_lanes (c_in (with_in c (enroll (c_in c) (r3_sid d) Request)))) with (m_lanes (c_in c) ++ [new_lane (r3_sid d) Request]). rewrite lane_app, L. unfold lane_of. cbn. now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence.
  - destruct (peer_uni _ _); [destruct (uni_reset _ _); [discriminate|now injection H as <- _]|]. destruct (request_id _); [|destruct (_ && _); discriminate]. destruct (c_server c).
    + destruct (over3 _ _); [now injection H as <- _|exact (refuse3_ids _ _ _ _ _ H _ L N)].
    + destruct (known _ _); [|discriminate]. destruct (got _ _); [now injection H as <- _|]. apply Same. eapply ids_trans; [|exact (finish_ids _ _ _ H)]. now apply ids_change with id RefH3Mind.left.
  - destruct (my_critical _ _); [discriminate|]. destruct (_ && _); [exact (refuse3_ids _ _ _ _ _ H _ L N)|now injection H as <- _].
  - unfold leave3 in H. destruct (c_server c), (c_cut c); try (now injection H as <- _). cbv zeta in H. destruct (_ <? _)%Z; now injection H as <- _.
  - unfold cancel3, known in H. destruct (lane_of (m_lanes (c_in c)) id) eqn:Li; cbn [negb] in H; [|now injection H as <- _]. destruct (c_server c).
    + destruct (over3 _ _); [now injection H as <- _|]. apply (refuse3_ids _ _ _ _ _ H _ L). congruence.
    + destruct (got _ _); [now injection H as <- _|]. apply Same. eapply then_ids; [exact H| |apply finish_ids]. cbn [leave]. intros c1 b [= <- _]. now apply ids_change with id RefH3Mind.left.
Qed.

(** ** What has ended *)
Definition reset_in (es : list event3) id := exists code, In (H3Reset id code) es.
(** A stream that has ended for the reader, one way or the other. *)
Definition through c id := exists l, lane_of (m_lanes (c_in c)) id = Some l /\ spent l = true.
Lemma step_through c e c' a id : identifiers AtClient Bidi id -> running_step c e = Goes c' a -> through c id -> through c' id.
Proof.
  intros Nu H T. assert (C : closing [H3Leave; H3Came (mkDelivery id [] true)] c).
  { split; [|intros N; destruct N; now left]. intros d [I|[I|[]]]; [discriminate|]. injection I as <-. intros _ _. exact T. }
  destruct (step_closing _ _ _ _ _ H C) as [X _]. exact (X (mkDelivery id [] true) (or_intror (or_introl eq_refl)) eq_refl Nu).
Qed.
Lemma whole_spent l : whole l = true -> spent l = true.
Proof. intros W. destruct (whole_flat _ W) as (_ & _ & _ & F). unfold spent. now rewrite F. Qed.
Lemma frozen_spent l : frozen l = true -> spent l = true.
Proof. unfold frozen. intros F. apply orb_true_iff in F as [F|F]; [unfold spent; rewrite F; apply orb_true_r|now apply whole_spent]. Qed.
Lemma over_through es acts c id : sound es acts c -> (if c_server c then over3 c id else got c id) = true -> through c id.
Proof.
  intros So O. pose proof (proj2 (so_core _ _ _ So)) as S. unfold side in S. destruct (c_server c) eqn:Sv.
  - apply over_in in O as [O|O].
    + destruct (se_gone _ S _ O) as (_ & l & L & F). exists l. split; [exact L|now apply frozen_spent].
    + unfold replied in O. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:X; [|discriminate]. destruct (se_said _ S _ _ X) as (l & h & L & _ & [(i & _ & A)]). rewrite O in A. destruct A as (b & F & _). exists l. split; [exact L|now apply frozen_spent].
  - unfold got in O. apply existsb_exists in O as ((j & x) & G & E). cbn [fst] in E. apply Nat.eqb_eq in E. subst j. destruct (as_got _ _ _ S _ _ G) as (l & L & R). exists l. split; [exact L|].
    destruct x; cbn [outcome_right] in R; try contradiction; try (now apply whole_spent); unfold spent; destruct R as [-> _]; apply orb_true_r.
Qed.
Lemma step_reset es acts c id code c' a : sound es acts c -> identifiers AtClient Bidi id -> running_step c (H3Reset id code) = Goes c' a -> through c' id.
Proof.
  intros So Nu H. pose proof H as H0. cbn [running_step] in H. destruct (peer_uni _ _) eqn:U; [apply peer_uni_right in U; destruct (uni_request _ _ U Nu)|]. rewrite (proj2 (request_right _) Nu) in H.
  assert (Ov : (if c_server c then over3 c id else got c id) = true -> through c' id) by (intros O; exact (step_through _ _ _ _ _ Nu H0 (over_through _ _ _ _ So O))).
  destruct (c_server c).
  - destruct (over3 c id); [now apply Ov|]. exact (proj2 (refuse3_keeps _ _ _ _ _ H)).
  - unfold known in H. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|discriminate]. destruct (got c id); [now apply Ov|]. destruct (finish_keeps _ _ _ H) as [_ F]. destruct (F id (RefH3Mind.left l)) as (l' & L' & S'); [|exists l'; split; [exact L'|apply S'; unfold spent; cbn; apply orb_true_r]].
    change (m_lanes (c_in (with_got (with_in c (cease (c_in c) id)) (id,WasReset3 code)))) with (change (m_lanes (c_in c)) id RefH3Mind.left). rewrite change_lookup, Nat.eqb_refl, L by reflexivity. reflexivity.
Qed.
Lemma step_fin c d c' a : identifiers AtClient Bidi (r3_sid d) -> r3_fin d = true -> running_step c (H3Came d) = Goes c' a -> through c' (r3_sid d).
Proof.
  intros Nu F H. assert (C : closing [H3Leave] c) by (split; [intros x [I|[]]; discriminate|intros N; destruct N; now left]).
  destruct (step_closing _ _ _ _ _ H C) as [X _]. exact (X d (or_intror (or_introl eq_refl)) F Nu).
Qed.

Lemma told_ids server msgs es acts c : sound es acts c -> c_server c = server -> offered server msgs es -> (forall ps, In ps msgs -> forallb part_ok ps = true) -> (forall id l, lane_of (m_lanes (c_in c)) id = Some l -> script msgs id <> None) ->
  exists ids, NoDup ids /\ (forall i, In i ids -> script msgs i <> None) /\ sent acts (my_decoder server) = vint 3 ++ cancels ids.
Proof.
  intros So Sv S Ok La. destruct (cancels_told _ _ _ _ _ So Sv S Ok) as (E & N & L). exists (dropped (m_log (c_in c))). split; [exact N|]. split.
  - intros i I. destruct (L _ I) as (l & X). exact (La _ _ X).
  - pose proof (so_told _ _ _ So) as X. rewrite Sv, E, cancels_said in X. exact X.
Qed.

(** ** Where one program stands *)
(** What this side may do to single streams, in these runs. *)
Definition act_fine server ins c a := match a with
  | H3Drop id code => server = true /\ code = rejected_code /\ In id (c_gone c)
  | H3Quit id code => script ins id <> None /\ if server then code = rejected_code /\ In id (c_gone c) else code = cancelled_code /\ exists x, In (id,x) (c_got c) /\ (x = Unprocessed3 \/ x = Cancelled3)
  | _ => True end.
Definition begun es := In (H3Begin alpn_h3) es.
Record within x0 (ins : list (list part)) (t : trace3) x : Prop := {
  wi_begun : begun (events3 t);
  wi_family : offered (c_server x0) ins (events3 t);
  wi_sound : sound (events3 t) (acts3 t) x;
  wi_forth : forth x0 x;
  wi_tidy : tidy (events3 t) x;
  wi_gone : forall id, In id (c_gone x) -> exists code, In (H3Drop id code) (acts3 t);
  wi_acts : Forall (act_fine (c_server x0) ins x) (acts3 t);
  wi_lanes : forall id l, lane_of (m_lanes (c_in x)) id = Some l -> script ins id <> None;
  wi_through : forall id, identifiers AtClient Bidi id -> finned (events3 t) id \/ reset_in (events3 t) id -> through x id }.
(** What one side writes and does, as the other side meets it. *)
Record utters server (outs : list (list part)) (acts : list action3) : Prop := {
  ut_streams : forall id, sent acts id = [] \/ (exists ps, script outs id = Some ps /\ sent acts id = written ps) \/ opening3 (negb server) id (sent acts id);
  ut_ends : forall id x, In (H3Send id x true) acts -> exists ps, script outs id = Some ps /\ sent acts id = written ps;
  ut_named : forall id code, In (H3Drop id code) acts \/ In (H3Quit id code) acts -> script outs id <> None;
  ut_told : sent acts (my_decoder server) = [] \/ exists ids, NoDup ids /\ (forall i, In i ids -> script outs i <> None) /\ sent acts (my_decoder server) = vint 3 ++ cancels ids }.
(** Facts about a program that do not depend on the run. *)
Record player x0 (ins outs : list (list part)) : Prop := {
  pl_opened : opened3 x0;
  pl_script : script_ok x0 ins = true;
  pl_named : forall id, script ins id <> None <-> script outs id <> None;
  pl_says : forall t x, within x0 ins t x -> utters (c_server x0) outs (acts3 t);
  pl_lanes : c_server x0 = false -> forall es acts x, sound es acts x -> forth x0 x -> forall id l, lane_of (m_lanes (c_in x)) id = Some l -> script ins id <> None;
  pl_acts : forall es acts x e a, sound es acts x -> forth x0 x -> offered (c_server x0) ins es -> tidy es x -> (forall id l, lane_of (m_lanes (c_in x)) id = Some l -> script ins id <> None) -> act_ok e x a -> act_fine (c_server x0) ins x a }.
Lemma fine_grows server ins c a c' b : grows c b c' -> act_fine server ins c a -> act_fine server ins c' a.
Proof.
  intros [(g & G) I _ _]. destruct a as [| | | |]; cbn [act_fine]; auto.
  - intros (A & B & C). auto.
  - intros (A & B). split; [exact A|]. destruct server; [destruct B; auto|]. destruct B as (B & x & C & D). split; [exact B|]. exists x. split; [rewrite G; apply in_or_app; now left|exact D].
Qed.
Lemma offered_named server ins es : offered server ins es -> forall e id, In e es -> names e id -> identifiers AtClient Bidi id -> script ins id <> None.
Proof.
  induction 1 as [|es e _ IH I|es _ IH _|es d _ IH _ A|es j code _ IH _ P|es j code _ IH _ P]; intros e0 id; [intros []|..]; intros I0 N Nu; apply in_app_or in I0 as [I0|[<-|[]]]; eauto; cbn [names] in N.
  - destruct I as [->|(j & ->)]; cbn in N; contradiction.
  - subst id. destruct A as [(ps & P & _)|(y & G & _)]; [congruence|destruct (uni_request _ _ (opening_uni _ _ _ G) Nu)].
  - now subst.
  - now subst.
Qed.
Lemma finned_or_reset es e id : finned (es ++ [e]) id \/ reset_in (es ++ [e]) id -> (finned es id \/ reset_in es id) \/ (exists d, e = H3Came d /\ r3_sid d = id /\ r3_fin d = true) \/ exists code, e = H3Reset id code.
Proof.
  intros [F|(code & I)]; [apply finned_snoc in F as [F|F]; auto|]. apply in_app_or in I as [I|[I|[]]]; [left; right; now exists code|]. right. right. eauto.
Qed.
(** One step with the connection open. *)
Theorem within_step x0 ins outs t x e c' a : player x0 ins outs -> runs3 x0 t x -> within x0 ins t x -> c_life x = Running3 -> offered (c_server x0) ins (events3 t ++ [e]) -> live_step x e = Goes c' a -> within x0 ins (t ++ [(e,a)]) c'.
Proof.
  intros Pl R [Bg Fa So Fo Ti Gn Ac La Th] Rn Fa' Ls. pose proof (live_right _ _ _ e So Rn) as L. pose proof (live_acts _ _ _ e So Rn) as A. rewrite Ls in L, A. destruct L as [S' F'], A as (T' & _ & A'). specialize (T' Ti). pose proof (forth_trans _ _ _ Fo F') as Fo'.
  pose proof (live_grows _ _ _ _ Ls) as G. assert (St : exists a1, running_step x e = Goes c' a1) by (unfold live_step in Ls; destruct (running_step x e) as [c1 a1|]; [injection Ls as -> _; eauto|discriminate]). destruct St as (a1 & St).
  assert (La' : forall id l, lane_of (m_lanes (c_in c')) id = Some l -> script ins id <> None).
  { destruct (c_server x0) eqn:Sv; [|exact (pl_lanes _ _ _ Pl Sv _ _ _ S' Fo')]. intros id l L. destruct (in_lane _ _ _ _ _ (proj1 (so_core _ _ _ S')) L) as (Nu & _). destruct (lane_of (m_lanes (c_in x)) id) as [l0|] eqn:L0; [exact (La _ _ L0)|].
    destruct (step_ids _ _ _ _ St _ L0) as [X|X]; [congruence|]. exact (offered_named _ _ _ Fa' e id (in_or_app _ _ _ (or_intror (in_eq _ _))) X Nu). }
  constructor; rewrite ?events3_snoc, ?acts3_snoc; auto.
  - apply in_or_app. now left.
  - intros id I. destruct (gr_new _ _ _ G _ I) as [I'|(k & I')]; [destruct (Gn _ I') as (k & I2)|]; exists k; apply in_or_app; auto.
  - apply Forall_app. split; [eapply Forall_impl; [|exact Ac]; intros b; now apply fine_grows with a|]. eapply Forall_impl; [|exact A']. intros b B. exact (pl_acts _ _ _ Pl _ _ _ _ _ S' Fo' Fa' T' La' B).
  - intros id Nu X. apply finned_or_reset in X as [X|[(d & -> & <- & F)|(k & ->)]]; [exact (step_through _ _ _ _ _ Nu St (Th _ Nu X))|exact (step_fin _ _ _ _ Nu F St)|exact (step_reset _ _ _ _ _ _ _ So Nu St)].
Qed.
(** The first one. *)
Theorem within_begins x0 ins outs t c' a : player x0 ins outs -> Forall idle3 (events3 t) -> acts3 t = [] -> offered (c_server x0) ins (events3 t) -> begin3 x0 = Goes c' a -> within x0 ins (t ++ [(H3Begin alpn_h3,a)]) c'.
Proof.
  intros Pl Id E Fa B. pose proof (pl_opened _ _ _ Pl) as Op. destruct (opened_fresh _ Op) as (_ & M0 & G0 & _).
  assert (Wt : waiting t) by (split; assumption). destruct (begin_right (events3 t) x0 alpn_h3 Op (fun id => waiting_quiet t id Wt)) as (c2 & a2 & B2 & So & Fo). rewrite B in B2. injection B2 as <- <-.
  destruct (begin_acts (H3Begin alpn_h3) (events3 t ++ [H3Begin alpn_h3]) _ _ _ B M0 G0) as [Ac Ti].
  assert (Fa' : offered (c_server x0) ins (events3 t ++ [H3Begin alpn_h3])) by now apply OF_begin.
  assert (Gr : grows x0 a c').
  { unfold begin3 in B. eapply then_grows; [exact B|intros c1 b [= <- <-]; apply grows_same; auto; intros i k [I|[I|[]]]; discriminate|]. intros c1 c2 b. cbv beta. destruct (c_server c1); [intros [= <- <-]; now apply grows_same; auto|].
    intros X. eapply then_grows; [exact X| |apply finish_grows]. apply each_grows. clear. intros c [k j] c' a. unfold ask_one. cbv zeta. intros E. change a with ([] ++ a). eapply grows_trans; [|exact (say_grows _ _ _ _ _ _ _ E)]. now apply grows_same; auto. }
  assert (La : forall id l, lane_of (m_lanes (c_in c')) id = Some l -> script ins id <> None).
  { destruct (c_server x0) eqn:Sv; [|exact (pl_lanes _ _ _ Pl Sv _ _ _ So Fo)]. intros id l L. unfold begin3 in B. cbn [and_then with_life c_server] in B. rewrite Sv in B. injection B as <- _. change (m_lanes (c_in (with_life x0 Running3))) with (m_lanes (c_in x0)) in L. rewrite M0 in L. discriminate. }
  constructor; rewrite ?events3_snoc, ?acts3_snoc, ?E; auto.
  - apply in_or_app. right. now left.
  - intros id I. destruct (gr_new _ _ _ Gr _ I) as [I'|I']; [rewrite G0 in I'; destruct I'|exact I'].
  - eapply Forall_impl; [|exact Ac]. intros b X. exact (pl_acts _ _ _ Pl _ _ _ _ _ So Fo Fa' Ti La X).
  - intros id _ X. exfalso. rewrite Forall_forall in Id. apply finned_or_reset in X as [[(d & I & _)|(k & I)]|[(d & X & _)|(k & X)]]; try discriminate; destruct (Id _ I) as [Y|(j & Y)]; discriminate.
Qed.
