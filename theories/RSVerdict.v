(** When HCC-X calls an HTTP/1.1 execution of the REF closed system safe. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelay RefRelayJoint RefClosed.
From FvHttp Require Import Grammar Abnf LastHop SenderRules HFTargetUri RCore5.
From FvHttp Require SNTarget XOneH13 RefRender RefUser RefRelayConform RefRefusals RefWalk RefSeat RefOriginRun RefLife RefClient.
From FvHttp Require Import XOne XOneView XTwo RSLedger RSRows RSReads RSH1 RSRelay RSConv RSHops RSTwo.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The connections of a hop, and the hop *)
Lemma moved_at c bs b (part : book -> list line) x k : nth_error bs c = Some b -> (forall y, In y (part b) -> lone_line y) -> at_key (part b) k x ->
  at_key (flat_map (fun p => map (moved (fst p)) (part (snd p))) (indexed bs)) c (moved c x).
Proof. intros N _ [I _]. split; [|reflexivity]. apply in_all. eauto 6. Qed.
Lemma found_at c bs b (part : book -> list line) x : nth_error bs c = Some b ->
  at_key (flat_map (fun p => map (moved (fst p)) (part (snd p))) (indexed bs)) c x -> exists y, In y (part b) /\ x = moved c y.
Proof. intros N [I K]. apply in_all in I as (c0 & b0 & y & N0 & Y & ->). cbn in K. subst c0. rewrite N in N0. injection N0 as <-. eauto. Qed.
Lemma marked_final c l : (exists m, In m (map (mark c) l) /\ final1 (snd m) = true) <-> exists m, In m l /\ final1 (snd m) = true.
Proof.
  split; [intros (m & I & F); apply in_map_iff in I as (m0 & <- & I); exists m0; auto|intros (m & I & F); exists (mark c m); split; [now apply in_map|exact F]].
Qed.

Theorem gathered_settled cs ss : length cs = length ss -> (forall c a b, nth_error cs c = Some a -> nth_error ss c = Some b -> Linked a b /\ lone_book a /\ lone_book b) ->
  (Settled (gathered cs) (gathered ss) <-> forall c a b, nth_error cs c = Some a -> nth_error ss c = Some b -> Settled a b).
Proof.
  intros Ln H.
  assert (Pa : forall c a, nth_error cs c = Some a -> exists b, nth_error ss c = Some b).
  { intros c a N. destruct (nth_error ss c) eqn:M; [eauto|]. apply nth_error_None in M. apply nth_lt in N. lia. }
  assert (Pb : forall c b, nth_error ss c = Some b -> exists a, nth_error cs c = Some a).
  { intros c b N. destruct (nth_error cs c) eqn:M; [eauto|]. apply nth_error_None in M. apply nth_lt in N. lia. }
  split.
  - intros [(K1 & K2 & K3 & K4) (O1 & O2 & O3 & O4) Me [A1 A2] Fi] c a b Na Nb. destruct (H _ _ _ Na Nb) as (_ & [La1 La2] & [Lb1 Lb2]).
    assert (Kn : forall (part : book -> list line) bs b0, nth_error bs c = Some b0 -> known (flat_map (fun p => map (moved (fst p)) (part (snd p))) (indexed bs)) -> known (part b0)).
    { intros part bs b0 N K x m X M. apply (K (moved c x) (mark c m)); [apply in_all; eauto 6|cbn; now apply in_map]. }
    assert (Ov : forall (part : book -> list line) bs b0, nth_error bs c = Some b0 -> over (flat_map (fun p => map (moved (fst p)) (part (snd p))) (indexed bs)) -> over (part b0)).
    { intros part bs b0 N K x X. apply (K (moved c x)). apply in_all. eauto 6. }
    assert (Ar : forall (p q : book -> list line) l l' a0 b0, nth_error l c = Some a0 -> nth_error l' c = Some b0 -> (forall x, In x (p a0) -> lone_line x) -> (forall x, In x (q b0) -> lone_line x) ->
      arrived (flat_map (fun x => map (moved (fst x)) (p (snd x))) (indexed l)) (flat_map (fun x => map (moved (fst x)) (q (snd x))) (indexed l')) -> arrived (p a0) (q b0)).
    { intros p q l l' a0 b0 N M Lp Lq A x m X Mm. destruct (A (moved c x) (mark c m)) as [I|[E|(y & Y & E)]]; [apply in_all; eauto 6|cbn; now apply in_map| | |].
      - left. apply in_ids in I as (z & n & Z & Zn & E). apply in_all in Z as (c0 & b1 & y & N0 & Y & ->). cbn in Zn. apply in_map_iff in Zn as (n0 & <- & Zn). unfold mark in E. cbn in E. injection E as <- E.
        rewrite M in N0. injection N0 as <-. apply in_ids. exists y, n0. split; [exact Y|]. split; [exact Zn|]. pose proof (proj2 (Lp _ X) _ Mm) as Z1. pose proof (proj2 (Lq _ Y) _ Zn) as Z2. destruct (fst m), (fst n0). cbn in *. congruence.
      - now right; left.
      - right. right. apply (found_at _ _ _ _ _ M) in Y as (y0 & Y & ->). exists y0. split; [split; [exact Y|]|exact E]. now rewrite (proj1 (Lp _ X)), (proj1 (Lq _ Y)). }
    constructor.
    + split; [|split; [|split]]; first [exact (Kn _ _ _ Na K1)|exact (Kn _ _ _ Nb K2)|exact (Kn _ _ _ Nb K3)|exact (Kn _ _ _ Na K4)].
    + split; [|split; [|split]]; first [exact (Ov _ _ _ Na O1)|exact (Ov _ _ _ Nb O2)|exact (Ov _ _ _ Nb O3)|exact (Ov _ _ _ Na O4)].
    + intros x X. rewrite (proj1 (La1 _ X)). destruct (Me (moved c x)) as [(y & Y) Z]; [apply in_all; eauto 6|].
      apply (found_at _ _ _ _ _ Na) in Y as (y0 & Y & ->). split; [exists y0; split; [exact Y|exact (proj1 (La2 _ Y))]|].
      destruct Z as [(z & t & Z & T)|[E Z]].
      * left. apply (found_at _ _ _ _ _ Nb) in Z as (z0 & Z & ->). apply (found_at _ _ _ _ _ Nb) in T as (t0 & T & ->). exists z0, t0. split; split; auto; [exact (proj1 (Lb2 _ Z))|exact (proj1 (Lb1 _ T))].
      * right. split; [exact E|]. intros z [Iz Kz]. apply (Z (moved c z)). split; [|reflexivity]. apply in_all. eauto 6.
    + split; [exact (Ar _ _ _ _ _ _ Na Nb La1 Lb2 A1)|exact (Ar _ _ _ _ _ _ Nb Na Lb1 La2 A2)].
    + intros x X E. apply (marked_final c). apply (Fi (moved c x)); [apply in_all; eauto 6|exact E].
  - intros S.
    assert (Kn : forall (part : book -> list line) bs, (forall c b, nth_error bs c = Some b -> known (part b)) -> known (flat_map (fun p => map (moved (fst p)) (part (snd p))) (indexed bs))).
    { intros part bs K x m X M. apply in_all in X as (c & b & y & N & Y & ->). cbn in M. apply in_map_iff in M as (m0 & <- & M). exact (K _ _ N _ _ Y M). }
    assert (Ov : forall (part : book -> list line) bs, (forall c b, nth_error bs c = Some b -> over (part b)) -> over (flat_map (fun p => map (moved (fst p)) (part (snd p))) (indexed bs))).
    { intros part bs K x X. apply in_all in X as (c & b & y & N & Y & ->). exact (K _ _ N _ Y). }
    assert (Sa : forall c a, nth_error cs c = Some a -> exists b, nth_error ss c = Some b /\ Settled a b) by (intros c a N; destruct (Pa _ _ N) as (b & M); eauto).
    assert (Sb : forall c b, nth_error ss c = Some b -> exists a, nth_error cs c = Some a /\ Settled a b) by (intros c b N; destruct (Pb _ _ N) as (a & M); eauto).
    assert (Ar : forall (p q : book -> list line) l l', (forall c a, nth_error l c = Some a -> exists b, nth_error l' c = Some b /\ arrived (p a) (q b)) ->
      arrived (flat_map (fun x => map (moved (fst x)) (p (snd x))) (indexed l)) (flat_map (fun x => map (moved (fst x)) (q (snd x))) (indexed l'))).
    { intros p q l l' K x m X M. apply in_all in X as (c & a & y & N & Y & ->). cbn in M. apply in_map_iff in M as (m0 & <- & M). destruct (K _ _ N) as (b & Nb & A). destruct (A _ _ Y M) as [I|[E|(z & [Z _] & E)]].
      - left. apply in_ids in I as (z & n & Z & Zn & E). apply in_ids. exists (moved c z), (mark c n). split; [apply in_all; eauto 6|]. split; [cbn; now apply in_map|]. unfold mark. cbn. now rewrite E.
      - now right; left.
      - right. right. exists (moved c z). split; [|exact E]. split; [apply in_all; eauto 6|reflexivity]. }
    constructor.
    + split; [|split; [|split]]; apply Kn; intros c b N; first [destruct (Sa _ _ N) as (? & _ & [(? & ? & ? & ?) _ _ _ _])|destruct (Sb _ _ N) as (? & _ & [(? & ? & ? & ?) _ _ _ _])]; assumption.
    + split; [|split; [|split]]; apply Ov; intros c b N; first [destruct (Sa _ _ N) as (? & _ & [_ (? & ? & ? & ?) _ _ _])|destruct (Sb _ _ N) as (? & _ & [_ (? & ? & ? & ?) _ _ _])]; assumption.
    + intros x X. apply in_all in X as (c & a & y & N & Y & ->). destruct (Sa _ _ N) as (b & Nb & [_ _ Me _ _]). destruct (Me _ Y) as [(z & Z & _) T]. cbn [key moved stage].
      split; [exists (moved c z); split; [apply in_all; eauto 6|reflexivity]|]. destruct T as [(u & v & [U _] & [V _])|[E T]].
      * left. exists (moved c u), (moved c v). split; split; try reflexivity; apply in_all; eauto 6.
      * right. split; [exact E|]. intros u Iu. apply (found_at _ _ _ _ _ Nb) in Iu as (u0 & U & ->). apply (T u0). split; [exact U|]. destruct (H _ _ _ N Nb) as (_ & [L1 _] & [_ L2]). now rewrite (proj1 (L1 _ Y)), (proj1 (L2 _ U)).
    + split; apply Ar; intros c a N; [destruct (Sa _ _ N) as (b & M & [_ _ _ [A _] _])|destruct (Sb _ _ N) as (b & M & [_ _ _ [_ A] _])]; eauto.
    + intros x X E. apply in_all in X as (c & a & y & N & Y & ->). destruct (Sa _ _ N) as (b & _ & [_ _ _ _ Fi]). apply (marked_final c). exact (Fi _ Y E).
Qed.

(** ** Whom an answer in the 200s belongs to
    Neither a refusal nor a decision taken before the content has come is
    one, so it answers a request that was read whole. *)
Definition fine_status st := 200 <= st < 300.
Lemma fine_final st : fine_status st -> interim st = false.
Proof. intros [A B]. unfold interim. destruct (Nat.ltb_spec st 200); [lia|]. now rewrite andb_false_r. Qed.
Lemma pre_decided c dec lv ss : EPath c dec lv ss -> forall s l, ss = s :: l -> forall r t, In (r, t) (s_pre s) -> interim (rsp_status r) = false -> exists h, dec h r.
Proof.
  induction 1 as [|s ss s' P IH H _ E]; intros s0 l [= <- <-] r t I F; [destruct I|]. specialize (IH _ _ eq_refl).
  destruct H as [| | | | | |q r0 t0 k0 cl O L Mq Dn Pf Ro T Ir Cc Cl| | |]; cbn [s_pre] in I; try exact (IH _ _ I F); try (destruct I; fail).
  apply in_app_iff in I as [I|[[= <- <-]|[]]]; [exact (IH _ _ I F)|]. exists (req_head q). exact (E q r0 t0 Mq eq_refl F).
Qed.
Lemma refused_status c s st a : SRun c sfresh s -> In (Refused st a) (s_log s) -> ~ fine_status st.
Proof.
  intros R I. destruct (log_refused _ _ _ _ R I) as (e & x & S & _). intros [A B]. inversion S as [|st0 [Al _]| |a0 _ _ _ D _|]; subst; [|destruct D as [D|[D|D]]; try discriminate D; injection D as ->; lia].
  cbn [Allowed] in Al. repeat match goal with H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end; subst; lia.
Qed.
Theorem fine_taken c dec lv s l i g r : (forall x, ~ k_late c x) -> (forall h r, dec h r -> ~ fine_status (rsp_status r)) -> EPath c dec lv (s :: l) ->
  nth_error (vgroups s) i = Some g -> In r g -> fine_status (rsp_status r) -> exists q, nth_error (s_log s) i = Some (Took q).
Proof.
  intros La Nd P G I F. pose proof (epath_srun _ _ _ _ _ P) as R. unfold vgroups in G. destruct (Nat.lt_ge_cases i (length (s_said s))) as [L|L].
  - rewrite nth_error_app1 in G by exact L. destruct (server_reply _ _ _ _ R G) as (a & w0 & k & N & Rp & _). destruct a as [q|st m|m]; [eauto| |].
    + destruct Rp as (r0 & d & -> & <- & _). destruct I as [<-|[]]. destruct (refused_status _ _ _ _ R (nth_error_In _ _ N) F).
    + destruct (never_idle _ _ La R _ _ N).
  - rewrite nth_error_app2 in G by exact L. destruct (s_pre s) as [|e t] eqn:E; [destruct (i - _); discriminate G|]. destruct (i - _) as [|[|?]]; try discriminate G. injection G as <-.
    change (fst e :: map fst t) with (map fst (e :: t)) in I. rewrite <- E in I. apply in_map_iff in I as ([r0 t0] & <- & I). destruct (pre_decided _ _ _ _ P _ _ eq_refl _ _ I (fine_final _ F)) as (h & D). destruct (Nd _ _ D F).
Qed.
Lemma relay_decides h r : relay_dec h r -> ~ fine_status (rsp_status r).
Proof. intros (q & _ & [[_ ->]|[_ ->]]); unfold fine_status; cbn; lia. Qed.
Lemma origin_decides h r : RefOriginRun.early_decision h r -> ~ fine_status (rsp_status r).
Proof. intros [(q & f & _ & _ & ->)|I]; unfold fine_status; [rewrite RefRender.same_status; cbn; lia|]. cbn [In] in I. lia. Qed.

(** ** A target that is passed on as it stands *)
Definition direct (q : request) := form_of (req_method q) (req_target q) = FOrigin /\ ~ In s_host (conn_options (req_fields q)).
Definition plain (q : request) := target_known q /\ direct q.
Lemma plain_passed p x q z c q' : Req p x q z c -> forwarded_as q q' -> plain q -> target_known q'.
Proof.
  intros R (F & _) [(_ & T & _) [Fo Nh]]. split; [discriminate|]. split; [|repeat split; discriminate]. intros _. destruct (T eq_refl) as (t & u & E & Ct & Ti). cbn [vt h1req req_view] in E. injection E as <-.
  assert (Ok : target_ok p (req_method q) (req_target q) = true) by (inversion R; subst; cbn [req_method req_target]; assumption).
  destruct (form_ok _ _ _ Ok) as (M & _). rewrite Fo in M. destruct (origin_slash _ M) as (r & Er). destruct (slash_first_rest r) as [R1 R2].
  pose proof (fq_target _ _ _ _ F) as Tq. unfold next_target in Tq. cbn [gateway px_next] in Tq. assert (Tt : req_target q' = req_target q) by (rewrite Tq, Er; unfold origin_target; now rewrite R1).
  assert (Fh : forward_host (req_method q) (req_target q) = None) by (unfold forward_host; rewrite Fo, Er; exact R2).
  pose proof (fq_host_kept _ _ _ _ F Fh Nh) as H. pose proof (fq_method _ _ _ _ F) as Mq.
  exists (tview_of XOneH13.cx1 (req_method q, req_target q, req_fields q, [])), u. split; [|split; assumption]. unfold req_view, h1req. cbn [vt]. f_equal. rewrite Mq, Tt.
  unfold tview_of, SNTarget.tclass_of, SNTarget.hident, SNTarget.hreq, HFTargetUri.target_of, HFTargetUri.host_field. cbn [req_method req_target req_fields SNTarget.supported]. now rewrite H.
Qed.

(** ** Of a state of the closed system *)
Definition served_at (svs : list (sconn * list sconn)) c k := Served k (fst (server_at svs c)).
Theorem hop_b_verdict y svs w : stands y svs w ->
  (Fulfils (hop_b w svs) <-> forall c i k, nth_error (w_ups w) c = Some (i, k) -> served_at svs c k).
Proof.
  intros St0. pose proof (up_books _ _ _ St0) as Bk. destruct (stands_joined _ _ _ St0) as (_ & _ & Up).
  assert (Ln : Linked (gathered (up_clients w)) (gathered (up_servers w svs))) by (apply gathered_linked; [apply up_length|intros c a b Na Nb; exact (proj2 (Bk _ _ _ Na Nb))]).
  unfold hop_b. rewrite (fulfils_settled _ _ Ln), gathered_settled; [|apply up_length|intros c a b Na Nb; exact (proj2 (Bk _ _ _ Na Nb))].
  assert (One : forall c i k, nth_error (w_ups w) c = Some (i, k) -> (Settled (client_book k) (server_book (fst (server_at svs c))) <-> served_at svs c k)).
  { intros c i k N. destruct (Up _ _ _ N) as (_ & J & _). rewrite <- (fulfils_settled _ _ (joined_links _ _ J)). exact (h1_verdict _ _ J). }
  split.
  - intros S c i k N. destruct (up_at _ svs _ _ _ N) as [Ea Eb]. exact (proj1 (One _ _ _ N) (S _ _ _ Ea Eb)).
  - intros S c a b Na Nb. destruct (Bk _ _ _ Na Nb) as [(i & k & N & -> & ->) _]. exact (proj2 (One _ _ _ N) (S _ _ _ N)).
Qed.
(** One exchange on either hop that has not come to its end, and the whole
    is open: never a violation. *)
Theorem stands_open y svs w : stands y svs w ->
  ~ Served (side y) (w_srv w) \/ (exists c i k, nth_error (w_ups w) c = Some (i, k) /\ ~ served_at svs c k) -> TGap J11 (both_hops (side y) w svs).
Proof.
  intros St0 O. destruct (stands_two _ _ _ St0) as [Wf Nc]. split; [exact Wf|]. split; [exact Nc|]. intros (Ca & Cb & _).
  pose proof St0 as St1. destruct (stands_joined _ _ _ St0) as (_ & Jd & _).
  assert (F : forall o, Agrees o -> Complete vfull1 final1 o -> pc o = FromHF -> ps o = FromHF -> Fulfils o) by (intros o [W0 N0] C0 P Q; split; [split; [exact W0|split; [exact N0|exact C0]]|auto]).
  destruct O as [O|(c & i & k & N & O)]; apply O.
  - apply (h1_verdict _ _ Jd). apply F; [exact (h1_agrees _ _ Jd)|exact Ca|reflexivity|reflexivity].
  - refine (proj1 (hop_b_verdict _ _ _ St1) _ _ _ _ N). apply F; [|exact Cb|reflexivity|reflexivity].
    destruct Wf as (_ & Wb & _). split; [exact Wb|]. intros X. apply Nc. left. right. exact X.
Qed.

(** The user has an answer in the 200s to every request that it made, each
    with a target that HCC-X can name; and the proxy opened no connection
    more than there were requests. *)
Definition Answered y := forall i q, nth_error (c_sent (side y)) i = Some q -> plain q /\ exists r, In (i, r) (c_got (side y)) /\ fine_status (rsp_status r).
Definition one_each y := length (d_ups (shown (r_phase (y_relay y)) (ledger (y_trace y)))) <= length (c_sent (side y)).
Lemma own_not_fine r : own_answer r -> ~ fine_status (rsp_status r).
Proof. unfold fine_status. intros [(m & st & I & ->)|(st & I & ->)]; cbn [In] in I; repeat (destruct I as [<-|I]; [cbn; lia|]); destruct I. Qed.
Lemma passed_status m u d : passed_as m u d -> rsp_status d = rsp_status u.
Proof. intros (a & last & Ra & _ & ->). unfold relay_resp in Ra. cbn [gateway px_clock px_name] in Ra. destruct (_ && _ && _ && _); [|discriminate Ra]. injection Ra as <-. unfold relayed_as. now destruct (last && _). Qed.
Lemma final_has i l r : In (i, r) l -> 200 <= rsp_status r -> has_final (got_of i l) = true.
Proof. intros I F. apply existsb_exists. exists r. split; [now apply in_got_of|now apply Nat.leb_le]. Qed.

Lemma place_of gs : forall a i h g r, nth_error gs i = Some g -> nth_error g h = Some r -> exists n, nth_error (places a gs) n = Some (a + i, h) /\ nth_error (tag a gs) n = Some (a + i, r).
Proof.
  induction gs as [|g0 gs IH]; intros a i h g r G H; [destruct i; discriminate G|]. destruct i as [|i]; cbn [nth_error] in G.
  - injection G as ->. rewrite Nat.add_0_r. exists h. pose proof (nth_lt _ _ _ H) as L. cbn [places tag]. rewrite !nth_error_app1 by (rewrite length_map, ?length_seq; exact L).
    rewrite !nth_error_map, H, nth_error_seq. destruct (Nat.ltb_spec h (length g)); [auto|lia].
  - destruct (IH (S a) _ _ _ _ G H) as (n & P & T). exists (length g0 + n). cbn [places tag]. rewrite !nth_error_app2 by (rewrite length_map, ?length_seq; lia).
    rewrite !length_map, length_seq. replace (length g0 + n - length g0) with n by lia. rewrite <- Nat.add_succ_comm. auto.
Qed.
Theorem stands_safe y svs w : stands y svs w -> Answered y -> one_each y -> TSafe J11 (both_hops (side y) w svs).
Proof.
  intros St0 An Oe. destruct (stands_two _ _ _ St0) as [Wf Nc]. split; [exact Wf|]. split; [exact Nc|].
  pose proof St0 as St1. destruct (stands_joined _ _ _ St0) as (Jr & Jd & Up). destruct St0 as (B & R & _ & _ & Ds).
  pose proof (RefRelayConform.rr_world _ _ _ R) as Rw. pose proof (relays_linked _ Rw) as Lk.
  pose proof (RefWalk.walk_expects _ _ _ (RefRelayConform.rr_machine _ _ _ R)) as Ep.
  (* the client's side *)
  assert (A : forall i, i < length (c_sent (side y)) -> exists q r, nth_error (c_sent (side y)) i = Some q /\ plain q /\ nth_error (s_log (w_srv w)) i = Some (Took q) /\
    nth_error (vgroups (w_srv w)) i = Some (got_of i (c_got (side y))) /\ In r (got_of i (c_got (side y))) /\ fine_status (rsp_status r) /\ has_final (got_of i (c_got (side y))) = true).
  { intros i L. destruct (nth_error (c_sent (side y)) i) as [q|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (An _ _ Q) as (Pq & r & I & F).
    pose proof (final_has _ _ _ I (proj1 F)) as Hf. pose proof (jo_whole _ _ Jd _ Hf) as G. apply in_got_of in I. exists q, r. do 2 (split; [assumption || reflexivity|]). split; [|auto].
    destruct (fine_taken hop relay_dec BySent _ _ _ _ _ (fun _ X => X) relay_decides Ep G I F) as (q1 & T). pose proof (jo_taken _ _ Jd _ _ T) as Q1. rewrite Q in Q1. now injection Q1 as <-. }
  (* the connection of each request *)
  assert (C : forall i, i < length (c_sent (side y)) -> exists c k h r q' u, nth_error (w_ups w) c = Some (i, k) /\ w_org w i h = Some (c, 0) /\ nth_error (nth i (vgroups (w_srv w)) []) h = Some r /\
    c_sent k = [q'] /\ c_got k = [(0, u)] /\ fine_status (rsp_status u) /\ target_known q').
  { intros i L. destruct (A _ L) as (q & r & Q & Pq & T & G & I & F & _). apply In_nth_error in I as (h & H).
    pose proof (lk_replies _ Lk i h r (ex_intro _ _ (conj G H))) as Y. destruct (w_org w i h) as [[c n]|] eqn:O; [|destruct (own_not_fine _ Y F)].
    destruct Y as (k & q0 & q' & u & N & Sn & Sk & Gu & _ & Fw & Pa & _). pose proof (seen_taken _ _ _ Sn (nth_lt _ _ _ T)) as T0. rewrite T in T0. injection T0 as <-.
    destruct (Up _ _ _ N) as (_ & _ & [Z|(r0 & Z & _)]); [rewrite Z in Gu; destruct n; discriminate Gu|]. rewrite Z in Gu. destruct n as [|[|?]]; try discriminate Gu. injection Gu as ->.
    exists c, k, h, r, q', u. do 2 (split; [assumption|]). split; [now rewrite (nth_error_nth _ _ _ G)|]. do 2 (split; [assumption|]). split; [now rewrite <- (passed_status _ _ _ Pa)|].
    destruct (conn_request_text _ _ _ _ _ _ _ Jr T (taken_exact _ _ _ _ _ _ Jr T)) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Rq & _). exact (plain_passed _ _ _ _ _ _ Rq Fw Pq). }
  (* and there is no other *)
  assert (Ix : NoDup (map fst (w_ups w)) /\ incl (map fst (w_ups w)) (seq 0 (length (c_sent (side y))))).
  { assert (I1 : incl (seq 0 (length (c_sent (side y)))) (map fst (w_ups w))).
    { intros i I. apply in_seq in I. destruct (C i ltac:(lia)) as (c & k & _ & _ & _ & _ & N & _). exact (in_map fst _ _ (nth_error_In _ _ N)). }
    assert (I2 : length (map fst (w_ups w)) <= length (seq 0 (length (c_sent (side y))))).
    { rewrite length_seq, length_map, <- (length_map wire_of). change (map wire_of (w_ups w)) with (d_ups (wires_of w)). rewrite (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R)). exact Oe. }
    split; [eapply NoDup_incl_NoDup|eapply NoDup_length_incl]; first [apply seq_NoDup|exact I2|exact I1]. }
  assert (D : forall c i k, nth_error (w_ups w) c = Some (i, k) -> exists h r q' u, i < length (c_sent (side y)) /\ w_org w i h = Some (c, 0) /\ nth_error (nth i (vgroups (w_srv w)) []) h = Some r /\
    c_sent k = [q'] /\ c_got k = [(0, u)] /\ fine_status (rsp_status u) /\ target_known q').
  { intros c i k N. pose proof (proj2 Ix _ (in_map fst _ _ (nth_error_In _ _ N))) as I. apply in_seq in I. cbn [fst] in I. destruct (C i ltac:(lia)) as (c1 & k1 & h & r & q' & u & N1 & H).
    assert (c1 = c) as ->. { apply (proj1 (NoDup_nth_error _) (proj1 Ix)); [rewrite length_map; exact (nth_lt _ _ _ N1)|now rewrite !nth_error_map, N, N1]. }
    rewrite N in N1. injection N1 as <-. exists h, r, q', u. split; [lia|exact H]. }
  assert (Sa : Fulfils (hop_a (side y) w)).
  { apply (h1_verdict _ _ Jd). intros i L. destruct (A _ L) as (q & r & _ & Pq & T & G & _ & _ & Hf). split; [exists q; split; [exact T|exact (proj1 Pq)]|]. split; [exact (nth_lt _ _ _ G)|].
    split; left; [now rewrite (nth_error_nth _ _ _ G)|exact Hf]. }
  assert (Sb : Fulfils (hop_b w svs)).
  { apply (hop_b_verdict _ _ _ St1). intros c i k N j L. destruct (D _ _ _ N) as (h & r & q' & u & _ & _ & _ & Sk & Gk & F & Kq). rewrite Sk in L. cbn in L. assert (j = 0) as -> by lia.
    destruct (Up _ _ _ N) as (_ & J & _). assert (Hf : has_final (got_of 0 (c_got k)) = true) by (apply (final_has _ _ u); [rewrite Gk; now left|exact (proj1 F)]).
    pose proof (jo_whole _ _ J _ Hf) as G. assert (I : In u (got_of 0 (c_got k))) by (rewrite Gk; now left).
    destruct (nth_error svs c) as [[s past]|] eqn:N2; [|unfold server_at in G; rewrite nth_overflow in G by (now apply nth_error_None); discriminate G].
    destruct (nth_error (y_desks y) c) as [[ev k1]|] eqn:N1; [|apply nth_error_None in N1; rewrite (be_count _ _ B) in N1; pose proof (nth_lt _ _ _ N2); lia].
    destruct (Ds _ _ _ _ _ N1 N2) as (_ & Du & _). assert (E : server_at svs c = (s, past)) by exact (nth_error_nth _ _ _ N2). rewrite E in *. cbn [fst] in *.
    destruct (fine_taken RefLife.origin RefOriginRun.early_decision BySent _ _ _ _ _ (fun _ X => X) origin_decides (RefWalk.du_expects _ _ _ _ Du) G I F) as (q2 & T). pose proof (jo_taken _ _ J _ _ T) as Q2. rewrite Sk in Q2. injection Q2 as <-.
    split; [exists q'; auto|]. split; [exact (nth_lt _ _ _ G)|]. split; left; [now rewrite (nth_error_nth _ _ _ G)|exact Hf]. }
  split; [exact (proj2 (proj2 (proj1 Sa)))|]. split; [exact (proj2 (proj2 (proj1 Sb)))|]. split; [reflexivity|]. split; [reflexivity|].
  split; [|split; [|split]].
  - (* every response has its source *)
    intros v V. change (In v (writes (out (server_book (w_srv w))))) in V. apply in_writes in V as (x & m & X & M & ->). cbn [out server_book] in X. apply in_map_iff in X as (i & <- & _). destruct (exchange_in _ _ _ _ M) as (n & d & N & ->).
    destruct (tag_place _ _ _ _ _ N) as (h & g & P & _). exists (source_at w (i, h)). cbn [wi fst]. apply sources_in. eauto.
  - (* every request read was forwarded *)
    intros i I. left. change (In i (rkeys (rqs (hop_a (side y) w)))) in I. apply reads_keys in I as (x & X & <- & _). assert (L : key x < length (c_sent (side y))).
    { apply taken_in in X as [(j & a & N & ->)|X]; [|apply begun_at in X as (Bg & -> & _); exact (jo_early _ _ Jd Bg)]. pose proof (jo_logged _ _ Jd). apply nth_lt in N. destruct a; cbn; lia. }
    destruct (C _ L) as (c & k & _ & _ & q' & _ & N & _ & _ & Sk & _). exists c. cbn [fq both_hops]. apply forwards_in. exists k. split; [exact N|]. rewrite Sk. discriminate.
  - intros (i & c & x & v & Fq & X & Kx & V & Kv & Nf & _). apply Nf. exact (stands_asked _ _ _ St1 _ _ _ _ Fq X Kx V Kv).
  - (* every response read upstream was passed on *)
    intros x X _ i' Sx. left. change (In x (reads (into (gathered (up_clients w))))) in X. apply in_reads in X as (z & m & Z & M & _ & Sm & _). apply heard_lines in Z as (c & i & k & j & N & _ & ->).
    cbn [msgs moved heard_line] in M. apply in_map_iff in M as (m0 & <- & M). destruct (exchange_in _ _ _ _ M) as (d & u0 & G & ->). destruct (D _ _ _ N) as (h & r & q' & u & L & O & H & _ & Gk & _).
    rewrite Gk in G. destruct d as [|[|?]]; try discriminate G. rewrite Sx in Sm. cbn in Sm. injection Sm as ->.
    destruct (A _ L) as (_ & _ & _ & _ & _ & Gg & _). rewrite (nth_error_nth _ _ _ Gg) in H. destruct (place_of _ 0 _ _ _ _ Gg H) as (n & P & Tg). cbn [Nat.add] in P, Tg.
    exists (Wr (0, n) (Some i) (h1rsp r)). split.
    + change (In (Wr (0, n) (Some i) (h1rsp r)) (writes (out (server_book (w_srv w))))). apply in_writes. exists (said_line (w_srv w) i), ((0, n), h1rsp r).
      split; [cbn [out server_book]; apply in_map, in_seq; pose proof (nth_lt _ _ _ Gg); lia|]. split; [exact (in_exchange 0 _ _ _ _ Tg)|reflexivity].
    + cbn [wi]. apply sources_in. exists (i, h). split; [exact P|]. unfold source_at. cbn [fst snd]. now rewrite O.
Qed.

(** What HCC-X says of an execution in which every request had its answer:
    safe on both hops, and in what the proxy did between them. *)
Theorem closed_safe u0 y : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y -> Answered y -> one_each y ->
  exists svs w, behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\ TSafe J11 (both_hops (side y) w svs).
Proof.
  intros U C A O. destruct (closed_stands _ _ U C) as (svs & w & S). exists svs, w. pose proof (stands_safe _ _ _ S A O) as T. destruct S as (B & R & _). auto.
Qed.
