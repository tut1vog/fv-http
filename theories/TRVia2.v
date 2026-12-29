(** * SD-2.0-VII: an HTTP/2 client before HTTP/1.1 servers

    [TRStreams] has an HTTP/2 connection keep to the common core.  Its
    facts name an exchange by its stream and say that what is on a stream
    answers what is on it.  That is what the connection itself settles; it
    does not say whose request the response was made for, and here that is
    asked of the whole execution of the intermediary ([HFXH2Front]).

    - [Conn2]: the facts of the connection.  Next to those of
      [TRStreams] there are the two ends' readings of each run of frames:
      whose stream it is of.  Without them an end that files a frame under
      another stream is out of step with nothing.  [conn2_core]: in HF-X's
      executions they agree.
    - [misfiled_out], [ended_out]: in any list of events, an execution of
      HF-X's or not, a frame filed under another stream, and a message
      taken for whole where the other end goes on, are seen.
    - [Stood2], [stood_given]: a response has its place as soon as
      something of it was said, and then there is the act that gave it.
    - [front2_ok]: so [TRGate] applies.  [via_is], [via_wrong],
      [via_right]: in step is the core and known origins; a response made
      for another's request is seen, on the same frames; and what the
      client reads on a stream was made for the request on it, whether or
      not anything was read to its end.
    - [via_right2]: for responses read to their ends that is what HF-X's
      [Right2] says (F308).
    - [via_exact]: when the core alone holds;
    - [via_cause], [via_unknown]: what is wrong and what is not known are
      kept apart; [via_twice]: one response given on two streams.
    - [reset_one_way]: a reset breaks off one direction only.
    - [one_line]: on such a connection an exchange has one line each way,
      so that [TRCommon.k_life], which speaks of one line, says all there
      is to say on one connection (SD2-F26). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFUri HFH2Push HFH2Control HFH2State HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front QARead QAPair TRSafe TRBook TRCommon TRHop TRNumber TROrigin TRStreams TRGate.
From FvHttp Require HFH2Frames HFH2Message HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The connection *)
Definition line2 : Type := (nat * bool) + bool.      (* one way of a stream; one way of the connection, by its frames *)
Definition filed_ (up : bool) (u : uinst) : @claim nat line2 := Claim (Some (u_sid u)) (inr up) (u_from u) (S (u_to u)) Whole false.
Inductive Conn2 (t : list wev) : @fact nat line2 -> Prop :=
| C_stream f : Re inl (Streams t) f -> Conn2 t f
| C_said up u : In u (uinsts (HFXH2Wire.said_ (sender up) t)) -> Conn2 t (Says (filed_ up u))
| C_read up u : In u (read_units (other (sender up)) t) -> Conn2 t (Says (filed_ up u)).
Lemma l_one (a b : nat * bool) : @inl _ bool a = inl b -> a = b. Proof. now intros [= ->]. Qed.
Lemma conn2_says t c : Conn2 t (Says c) -> (exists c0, c = re_claim inl c0 /\ Streams t (Says c0)) \/ exists up u, c = filed_ up u /\ (In u (uinsts (HFXH2Wire.said_ (sender up) t)) \/ In u (read_units (other (sender up)) t)).
Proof. intros H. inversion H as [f R|up u I|up u I]; subst; [left; exact (re_says_ _ _ _ R)|right; eauto|right; eauto]. Qed.
Lemma conn2_answers t m q : Conn2 t (Answers m q) -> exists i f z l h, In (f, z, l, h) (spans true 0 (said_units Server i t)) /\ m = (inl (i, false), f) /\ q = (inl (i, true), 0).
Proof. intros H. inversion H as [f R| |]; subst. apply re_answers_ in R as (m0 & q0 & -> & -> & R). inversion R; subst. eauto 8. Qed.
Lemma conn2_plain t m r : ~ Conn2 t (Relays m r).
Proof. intros H. inversion H as [f R| |]; subst. apply re_relays_ in R as (? & ? & _ & _ & R). inversion R. Qed.

(** ** What puts it out of step, whatever the events *)
Lemma unit_some l u : In u (uinsts l) -> u_from u <= u_to u.
Proof. intros I. pose proof (proj1 (Forall_forall _ _) (proj2 (units_apart l)) _ I) as L. cbv beta in L. destruct L as [L _]. exact L. Qed.
Theorem misfiled_out t up u v : In u (uinsts (HFXH2Wire.said_ (sender up) t)) -> In v (read_units (other (sender up)) t) -> Nat.max (u_from u) (u_from v) <= Nat.min (u_to u) (u_to v) -> u_sid u <> u_sid v -> ~ Core (Conn2 t).
Proof. intros I J M N C. destruct (k_line _ C _ _ (C_said _ _ _ I) (C_read _ _ _ J)) as (W & _); [split; [reflexivity|cbn [filed_ re_claim c_from c_to]; lia]|]. exact (N (W _ _ eq_refl eq_refl)). Qed.
Theorem ended_out t up i f z l f' z' l' h' : In (f, z, l, true) (spans (negb up) 0 (kept_units (other (sender up)) i t)) -> In (f', z', l', h') (spans (negb up) 0 (said_units (sender up) i t)) -> f' <= f < z' -> z < z' -> ~ Core (Conn2 t).
Proof.
  intros I J M L C. pose proof (spans_low _ _ _ _ _ _ _ I) as Lf.
  destruct (k_line _ C _ _ (C_stream _ _ (R_says inl _ _ (T_kept _ up i _ [] _ _ _ _ (eq_sym (app_nil_r _)) I))) (C_stream _ _ (R_says inl _ _ (T_said _ up i _ [] _ _ _ _ (eq_sym (app_nil_r _)) J)))) as (_ & _ & _ & W & _); [split; [reflexivity|cbn [filed_ re_claim c_from c_to]; lia]|].
  destruct (W eq_refl) as [W0 _]. cbn in W0. lia.
Qed.
Theorem one_line t c x : Conn2 t (Says c) -> c_who c = Some x -> c_last c = true -> exists up, c_line c = inl (x, up).
Proof.
  intros H W L. apply conn2_says in H as [(c0 & -> & S)|(up & u & -> & _)]; [|discriminate L]. cbn in *. inversion S; subst; cbn in *; injection W as <-; eauto.
Qed.

Section Two.
Variables (pol : HFHpack.policy) (limit : Z).
Lemma read_was_said t s who u : WRun pol limit t s -> In u (read_units who t) -> In u (uinsts (HFXH2Wire.said_ (other who) t)).
Proof.
  intros R I. unfold read_units in I. rewrite (uinsts_seen _ _ (same_seen _ _ _ _ who R)) in I. destruct (uscan_more (firstn (w_got s who) (HFXH2Wire.said_ (other who) t)) (skipn (w_got s who) (HFXH2Wire.said_ (other who) t))) as (us & E). rewrite firstn_skipn in E. rewrite E. apply in_or_app. now left.
Qed.
Lemma order_one l u v : Order l -> In u l -> In v l -> u_from u <= u_to u -> u_from v <= u_to v -> Nat.max (u_from u) (u_from v) <= Nat.min (u_to u) (u_to v) -> u = v.
Proof.
  induction 1 as [|x l F O IH]; [intros []|]. rewrite Forall_forall in F. intros [<-|I] [<-|J] Lu Lv M; [reflexivity|specialize (F _ J); lia|specialize (F _ I); lia|auto].
Qed.
Theorem conn2_core t s : WRun pol limit t s -> Core (Conn2 t).
Proof.
  intros R. pose proof (proj2 (re_core _ l_one _) (streams_core _ _ _ _ R)) as C.
  assert (Fd : forall up u, In u (uinsts (HFXH2Wire.said_ (sender up) t)) \/ In u (read_units (other (sender up)) t) -> In u (uinsts (HFXH2Wire.said_ (sender up) t))).
  { intros up u [I|I]; [exact I|]. pose proof (read_was_said _ _ _ _ R I) as J. replace (other (other (sender up))) with (sender up) in J by (now destruct up). exact J. }
  assert (Sp : forall c, Conn2 t (Says c) -> (exists a, c_line c = inl a) -> Re inl (Streams t) (Says c)) by (intros c H (a & E); inversion H; subst; [assumption|discriminate E|discriminate E]).
  assert (An : forall m q, Conn2 t (Answers m q) -> Re inl (Streams t) (Answers m q)) by (intros m q H; now inversion H).
  constructor.
  - intros c d Hc Hd M. pose proof (conn2_says _ _ Hc) as [(c0 & Ec & Sc)|(up & u & -> & I)]; pose proof (conn2_says _ _ Hd) as [(e0 & Ed & Sd)|(up' & v & -> & J)].
    + apply (k_line _ C); [apply Sp; [exact Hc|rewrite Ec; cbn; eauto]|apply Sp; [exact Hd|rewrite Ed; cbn; eauto]|exact M].
    + destruct M as [E _]. rewrite Ec in E. discriminate E.
    + destruct M as [E _]. rewrite Ed in E. discriminate E.
    + destruct M as [E M]. cbn [filed_ c_line c_from c_to] in E, M. injection E as <-. apply Fd in I, J. assert (u = v) as <- by (apply (order_one _ _ _ (proj1 (units_apart _)) I J); [exact (unit_some _ _ I)|exact (unit_some _ _ J)|lia]).
      split; [intros; congruence|]. repeat split; cbn; auto; discriminate.
  - intros m q c d x y A Hc Hd Ec Ed. pose proof (conn2_answers _ _ _ A) as (i & f & z & l & h & _ & Em & Eq). apply (k_answer _ C m q c d x y (An _ _ A)); [apply Sp; [exact Hc|]|apply Sp; [exact Hd|]|exact Ec|exact Ed].
    + rewrite Em in Ec. unfold c_at in Ec. injection Ec as Ec _. eauto.
    + rewrite Eq in Ed. unfold c_at in Ed. injection Ed as Ed _. eauto.
  - intros m q r _ Re. destruct (conn2_plain _ _ _ Re).
  - intros m c H. exfalso. inversion H as [f Q| |]; subst. apply re_stray_ in Q as (? & _ & Q). inversion Q.
  - intros c d x Hc Hd Wc Wd El Sc Sd La. destruct (one_line _ _ _ Hc Wc La) as (up & E). apply (k_life _ C c d x); auto; apply Sp; auto; [eauto|]. rewrite <- El. eauto.
  - intros m b b' H. exfalso. inversion H as [f Q| |]; subst. apply re_exits_ in Q as (? & _ & Q). inversion Q.
Qed.

(** ** Where a response stands *)
Local Abbreviation F := (h2_front pol limit).
Definition Dn2 (t : list (pev F)) : @fact nat line2 -> Prop := Conn2 (down_conn pol limit t).
Definition Stood2 (t : list (pev F)) (x : nat * nat * answer2) (m : @spot line2) : Prop :=
  exists f z l h, nth_error (spans true 0 (said_units Server (fst (fst x)) (down_conn pol limit t))) (snd (fst x)) = Some (f, z, l, h) /\ m = (inl (fst (fst x), false), f).
Definition Asked2 (t : list (pev F)) (i : nat) (a : @spot line2) : Prop := a = (inl (i, true), 0).
Lemma spans_parts us : forall a k, nth_error (spans true a us) k = None <-> nth_error (parts us) k = None.
Proof.
  induction us as [|u us IH]; intros a k; [destruct k; cbn; tauto|]. cbn [spans parts andb]. destruct (interim_unit u); (destruct k as [|k]; cbn [nth_error]; [split; discriminate|]); [apply IH|destruct k; cbn; tauto].
Qed.
Lemma parts_given : forall us rest l rs k, Plain_ us -> events_of us ++ rest = List.concat rs -> Forall2 Renders l rs -> k < len (parts us) -> k < len l.
Proof.
  induction us as [|u us IH]; intros rest l rs k P E R L; [cbn in L; lia|]. inversion P as [|? ? [Pm Po] P']; subst. destruct (unit_event_one _ Pm Po) as (e & Ev & En & Ei & En').
  unfold events_of in E. cbn [flat_map] in E. rewrite Ev in E. cbn [app] in E. fold (events_of us) in E. inversion R as [|a r l' rs' Ra Rs Ea Er]; subst; [discriminate E|]. cbn [List.length]. cbn [parts] in L. destruct (interim_unit u) eqn:J; [|cbn in L; lia]. cbn in L.
  destruct k as [|k]; [lia|]. apply -> Nat.succ_lt_mono. refine (IH rest l' rs' k P' _ Rs ltac:(lia)). destruct a as [[fs b] tr]. unfold Renders in Ra. cbn [List.concat] in E.
  destruct (interim_fields fs) eqn:Jf; [destruct Ra as (-> & _); now injection E as _ E|]. exfalso. destruct Ra as (fin & lr & -> & _ & _ & Hl). injection E as -> E. destruct fin; [enough (true = false) by discriminate; apply En'; intros q; discriminate|]. pose proof (Ei fs eq_refl) as Q. congruence.
Qed.

Section Whole.
Variables (G : program F) (cu : ccfg) (su : scfg).
Local Abbreviation Run := (PRun (F := F) G cu su hst0).
Lemma via_wire t s : Run t s -> exists w, WRun pol limit (down_conn pol limit t) w.
Proof. intros R. destruct (front_wire _ _ _ _ (run_down _ _ _ _ _ _ _ R)) as (A & _ & C). rewrite A in C. eauto. Qed.
Theorem stood_given t s i k v : Run t s -> nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v -> exists a src, In (((i, k), a), src) (gives t).
Proof.
  intros R N. pose proof (run_down _ _ _ _ _ _ _ R) as Rf. destruct (front_wire _ _ _ _ Rf) as (A & B & C). destruct (run_follows _ _ _ _ Rf i) as (l0 & l1 & E & rest & rs & Er & Fr). rewrite A in *. unfold down_conn in N.
  assert (L : k < len l0). { refine (parts_given _ rest _ rs k (said_plain _ _ _ _ Server i C) Er Fr _). apply nth_error_Some. intros Z. apply (spans_parts _ 0) in Z. congruence. }
  destruct (nth_error l0 k) as [a|] eqn:Na; [|apply nth_error_None in Na; lia]. assert (I : In ((i, k), a) (given_of pol limit (down_ev t))).
  { apply (given_numbers _ _ _ _ Rf). rewrite <- B, E. rewrite nth_error_app1 by exact L. exact Na. }
  rewrite <- (gives_given _ _ _ _ _ _ _ R) in I. apply in_map_iff in I as ([x src] & E1 & I). cbn in E1. subst x. eauto.
Qed.
Theorem front2_ok : Front_ok F G cu su hst0 Dn2 Stood2 Asked2.
Proof.
  constructor.
  - intros t m r. apply conn2_plain.
  - intros t s x src m q _ _ (f & z & l & h & _ & ->) A. apply conn2_answers in A as (i & f' & z' & l' & h' & _ & E & ->). injection E as <- _. reflexivity.
  - intros t s i a a' _ -> ->. reflexivity.
  - intros t s i j a _ -> E. now injection E.
  - intros t s i v _ _. eexists. reflexivity.
  - intros t s i a c R -> H Ec Sc. apply conn2_says in H as [(c0 & -> & S)|(up & u & -> & _)]; [|discriminate Ec]. unfold c_at, re_claim in Ec. cbn in Ec. injection Ec as Ec _. destruct (via_wire _ _ R) as (w & W). cbn.
    destruct (of_said _ _ _ _ _ W S) as (up & j & v & r & f & z & l & h & _ & I & _ & L & _ & _ & La & _). rewrite L in Ec. injection Ec as _ ->. rewrite La. cbn [negb] in I. destruct v; [destruct I|]. destruct I as [I|[]]. now injection I.
Qed.

(** ** In step *)
Definition All2 (t : list (pev F)) := All F Dn2 Stood2 Asked2 t.
Definition InStep2 (t : list (pev F)) : Prop := (forall c, Up_ok (up_ev c t)) /\
  (forall i k a src h v, In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v -> CausedBy F t h (ClientRequest i)).
Theorem instep2_step t s : Run t s -> (InStep2 t <-> Step_ok F Dn2 Stood2 t).
Proof.
  intros R. destruct (via_wire _ _ R) as (w & W). split.
  - intros (U & D). split; [exact (conn2_core _ _ W)|]. split; [exact U|]. intros [[i k] a] src h m q I (f & z & l & h' & N & _) H _. exact (D _ _ _ _ _ _ I H N).
  - intros (_ & U & D). split; [exact U|]. intros i k a src h [[[f z] l] w0] I H N. refine (D (i, k, a) src h _ (inl (i, true), 0) I _ H _); [exists f, z, l, w0; split; [exact N|reflexivity]|].
    apply C_stream. exact (R_answers inl _ ((i, false), f) ((i, true), 0) (T_for _ _ _ _ _ _ (nth_error_In _ _ N))).
Qed.
Theorem via_is t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> (InStep2 t <-> Core (All2 t) /\ Known (All2 t)).
Proof. intros R St. rewrite (instep2_step _ _ R). exact (gate_is _ _ _ _ _ _ _ _ front2_ok _ _ R St). Qed.
Theorem via_core t s : Run t s -> InStep2 t -> Core (All2 t).
Proof. intros R I. exact (gate_core _ _ _ _ _ _ _ _ front2_ok _ _ R (proj1 (instep2_step _ _ R) I)). Qed.
Theorem via_wrong t s i k a src h o v : Run t s -> (forall c, Straight_ (up_ev c t)) -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v ->
  CausedBy F t h o -> o <> ClientRequest i -> ~ Core (All2 t).
Proof.
  intros R St I H N Ca No. destruct v as [[[f z] l] w]. refine (gate_wrong _ _ _ _ _ _ _ _ front2_ok _ _ (i, k, a) src h _ (inl (i, true), 0) o R St I _ H _ Ca No); [exists f, z, l, w; split; [exact N|reflexivity]|].
  apply C_stream. exact (R_answers inl _ ((i, false), f) ((i, true), 0) (T_for _ _ _ _ _ _ (nth_error_In _ _ N))).
Qed.
(** What the client has kept as its [k]-th message on stream [i], to the
    end or not, begins the one that was given for that stream; and where
    that was made of a response in hand, this answers a request sent for
    the client's request on stream [i]. *)
Theorem via_right t s i k m : Run t s -> InStep2 t -> nth_error (parts (kept_units Client i (down_conn pol limit t))) k = Some m ->
  exists a src m', In (((i, k), a), src) (gives t) /\ nth_error (parts (said_units Server i (down_conn pol limit t))) k = Some (m ++ m') /\ (Whole_ m -> m' = [] /\ Renders a (events_of m)) /\
    forall h, in_hand F t src = Some h -> CausedBy F t h (ClientRequest i).
Proof.
  intros R (_ & D) N. destruct (via_wire _ _ R) as (w & W). destruct (kept_said _ _ _ _ Client i W) as (r & Er). cbn [other] in Er. destruct (parts_more _ r _ _ N) as (m' & N' & _). rewrite <- Er in N'.
  destruct (nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k) as [v|] eqn:Nv; [|apply spans_parts in Nv; congruence]. destruct (stood_given _ _ _ _ _ R Nv) as (a & src & I).
  exists a, src, m'. split; [exact I|]. split; [exact N'|]. split.
  - intros Wm. destruct (delivered_said _ _ _ _ Client i k m W (conj N Wm)) as [N1 _]. cbn [other] in N1. rewrite N' in N1. injection N1 as N1. assert (m' = []) as -> by (rewrite <- (app_nil_r m) in N1 at 2; now apply app_inv_head in N1). split; [reflexivity|].
    destruct (h2_origin _ _ _ _ _ _ _ _ _ _ R (conj N Wm)) as (a' & src' & _ & _ & Re & I' & _). pose proof (in_map (@fst (f_rs F) HFXProxy.source) _ _ I) as I1. pose proof (in_map (@fst (f_rs F) HFXProxy.source) _ _ I') as I2. rewrite (gives_given _ _ _ _ _ _ _ R) in I1, I2. clear I I'. rename I1 into I. rename I2 into I'. change (In ((i, k), a) (given_of pol limit (down_ev t))) in I. change (In ((i, k), a') (given_of pol limit (down_ev t))) in I'.
    pose proof (run_down _ _ _ _ _ _ _ R) as Rf. apply (given_numbers _ _ _ _ Rf) in I, I'. congruence.
  - intros h H. exact (D _ _ _ _ _ _ I H Nv).
Qed.
(** So HF-X's [Right2] holds of all that was begun and read to its end. *)
Theorem via_right2 t s i k a k' h n r v : Run t s -> (forall c, Straight_ (up_ev c t)) -> InStep2 t -> In (((i, k), a), OfHand k') (gives t) -> nth_error (picks t) k' = Some h -> h_view h = Read n r ->
  nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v -> PickedFor F t k' i.
Proof.
  intros R St (U & D) I H V N. exists h. split; [exact H|]. apply (proj1 (made_caused _ _ _ _ _ _ _ (OfHand k') _ _ _ _ R (proj1 (proj2 (U _))) (St _) H V)). exact (D _ _ _ _ _ _ I H N).
Qed.
(** ** Not known, wrong, and twice *)
Lemma put_out t s i k a src v : Run t s -> In (((i, k), a), src) (gives t) -> nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v ->
  exists m, Stood2 t ((i, k), a) m /\ Dn2 t (Answers m (inl (i, true), 0)).
Proof. intros R I N. destruct v as [[[f z] l] w]. exists (inl (i, false), f). split; [exists f, z, l, w; split; [exact N|reflexivity]|]. apply C_stream. exact (R_answers inl _ ((i, false), f) ((i, true), 0) (T_for _ _ _ _ _ _ (nth_error_In _ _ N))). Qed.
Theorem via_cause t s i k a src h o v : Run t s -> (forall c, Straight_ (up_ev c t)) -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v ->
  Core (All2 t) -> CausedBy F t h o -> o = ClientRequest i.
Proof. intros R St I H N C Ca. destruct (put_out _ _ _ _ _ _ _ R I N) as (m & S1 & A). exact (gate_cause _ _ _ _ _ _ _ _ front2_ok _ _ (i, k, a) src h _ _ _ R St I S1 H A C Ca). Qed.
(** The core alone: a response that answers a request at all answers the
    one on its stream, and none is one that answers none.  Where it cannot
    be told the core does not object; [Known] is what is missing then. *)
Definition Undisputed2 (t : list (pev F)) : Prop := (forall c, Up_ok (up_ev c t)) /\
  (forall i k a src h o v, In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v -> CausedBy F t h o -> o = ClientRequest i) /\
  (forall i k a src h v, In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v -> ~ Wire (up_ev (h_conn h) t) (Stray (false, h_at h))).
Theorem via_exact t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> (Core (All2 t) <-> Undisputed2 t).
Proof.
  intros R St. destruct (via_wire _ _ R) as (w & W). unfold All2. rewrite (gate_exact _ _ _ _ _ _ _ _ front2_ok _ _ R St). split.
  - intros (_ & U & D & Na). split; [exact U|]. split; [intros i k a src h o v I H N Ca|intros i k a src h v I H N]; destruct (put_out _ _ _ _ _ _ _ R I N) as (m & S1 & A); [exact (D _ _ _ _ _ _ I S1 H A Ca)|exact (Na _ _ _ _ _ I S1 H A)].
  - intros (U & D & Na). split; [exact (conn2_core _ _ W)|]. split; [exact U|]. split; [intros [[i k] a] src h m q o I (f & z & l & h' & N & _) H _ Ca; exact (D _ _ _ _ _ _ _ I H N Ca)|intros [[i k] a] src h m q I (f & z & l & h' & N & _) H _; exact (Na _ _ _ _ _ _ I H N)].
Qed.
Theorem via_unknown t s i k a src h v : Run t s -> (forall c, Straight_ (up_ev c t)) -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v ->
  (forall o, ~ CausedBy F t h o) -> ~ InStep2 t /\ (Core (All2 t) -> ~ Known (All2 t)).
Proof. intros R St I H N Ca. destruct (put_out _ _ _ _ _ _ _ R I N) as (m & S1 & A). rewrite (instep2_step _ _ R). exact (gate_unknown _ _ _ _ _ _ _ _ front2_ok _ _ (i, k, a) src h _ _ R St I S1 H A Ca). Qed.
Theorem via_twice t s i k a src h v i' k' a' src' h' v' o : Run t s -> (forall c, Straight_ (up_ev c t)) ->
  In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v ->
  In (((i', k'), a'), src') (gives t) -> in_hand F t src' = Some h' -> nth_error (spans true 0 (said_units Server i' (down_conn pol limit t))) k' = Some v' ->
  h_conn h = h_conn h' -> h_at h = h_at h' -> i <> i' -> CausedBy F t h o -> ~ Core (All2 t).
Proof.
  intros R St I H N I' H' N' Ec Ea Ni Ca. destruct (put_out _ _ _ _ _ _ _ R I N) as (m & S1 & A). destruct (put_out _ _ _ _ _ _ _ R I' N') as (m' & S1' & A').
  exact (gate_twice _ _ _ _ _ _ _ _ front2_ok _ _ (i, k, a) (i', k', a') src src' h h' _ _ _ _ _ R St I S1 H A I' S1' H' A' Ec Ea Ni Ca).
Qed.
End Whole.
End Two.
(** A reset breaks off what its sender was saying, and nothing that the
    other end says on the stream. *)
Theorem reset_one_way t c : Streams t (Says c) -> c_ext c = Broken -> exists up i, c_line c = (i, up) /\ HSH2Proj.own_rst (sender up) t i = true.
Proof. intros S B. inversion S; subst; cbn [c_ext c_line] in *; [destruct h; discriminate B|destruct h; discriminate B|eauto]. Qed.
