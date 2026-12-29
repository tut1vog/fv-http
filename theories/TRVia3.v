(** * SD-2.0-VIII: an HTTP/3 client before HTTP/1.1 servers

    [HFXProxy] takes the client's side of an intermediary through
    [front].  [h3_front] is HTTP/3 on HF-X's executions of one connection
    ([HFXH3Free]); a request is before the intermediary with the header
    section that it has decoded itself, and to its end only once it has
    held it to be all there itself ([Shows3]); what it
    says on a stream is a beginning of the responses that it has decided
    on for that stream ([Follows3]).  Nothing is asked of how either end
    reads: not by the front, not by [front3_ok].

    - [front3_ok]: the six premises of [TRGate.Front_ok] hold.
    - [via3_is]: in step, with the facts of the client's connection
      consistent, is the core and known origins.  [via3_exact]: the core
      alone.  [via3_wrong], [via3_cause], [via3_unknown], [via3_twice]: a
      response made for another's request is out of step; one of which it is
      not known what it answers is not, and is not in step either.
    - [via3_right]: if both ends read what was written ([Sound3]), what the
      client holds to be its [k]-th message on stream [i] is the [k]-th
      given for that stream, and was made of an answer to a request sent
      for the client's request on stream [i].
    - [sound_plays]: [Sound3] from the two ends' own parts, by HF-X's
      [HFXH3Life.consistent3]: here enter frames, QPACK, its capacity, and
      the count window, and this is all that is asked of them.

    The front asks nothing of when the intermediary ends its half: it may
    do so before all that it decided on is out ([TRVia3Ex.short3_run]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HSH3Dom HSH3Inst QARead QAPair TRSafe TRBook TRCommon TRHop TRNumber TROrigin TRGate TRConn3.
From FvHttp Require HFXH2Front.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation answer2 := HFXH2Front.answer2.
Local Abbreviation for_ := HFXH2Front.for_.
Local Abbreviation interim := HFXH2Front.interim_fields.

(** ** The front *)
(** A response, in the frames that carry it.  Its end is no frame. *)
Definition Renders3 (a : answer2) (es : list part3) : Prop := let '(fs, b, tr) := a in
  if interim fs then es = [PHead (Some fs)] /\ b = [] /\ tr = [] else
  exists ds rest, es = PHead (Some fs) :: map PData ds ++ rest /\ List.concat ds = b /\ (rest = [] /\ tr = [] \/ rest = [PHead (Some tr)]).
Definition Final_last (l : list answer2) : Prop := forall l1 a l2, l = l1 ++ a :: l2 -> interim (fst (fst a)) = false -> l2 = [].
Definition Follows3 (l : list answer2) (es : list part3) : Prop := exists l1 l2 rest rs, l = l1 ++ l2 /\ es ++ rest = List.concat rs /\ Forall2 Renders3 l1 rs /\ Final_last l1.
Definition out3 (i : nat) (t : list cev) : list part3 := map snd (wrote3 false i t t).
Record hst3 := Hst3 { q_t : list cev; q_w : ist; q_ans : list (nat * nat * answer2) }.
Definition hst30 := Hst3 [] ist0 [].
Inductive hev3 := QConn (e : cev) | QGive (i k : nat) (a : answer2).
Inductive hview3 := QHeaded (fs : list field) | QWhole (fs : list field) (b : bytes) (tr : list field).
Inductive QStep : hst3 -> hev3 -> hst3 -> Prop :=
| QS_conn t s l e s' : CStep s e s' -> (forall i, is_req i -> Follows3 (for_ i l) (out3 i (t ++ [e]))) -> QStep (Hst3 t s l) (QConn e) (Hst3 (t ++ [e]) s' l)
| QS_give t s l i a : is_req i -> QStep (Hst3 t s l) (QGive i (len (for_ i l)) a) (Hst3 t s (l ++ [((i, len (for_ i l)), a)])).
Definition Shows3 (d : hst3) (i : nat) (v : hview3) : Prop := is_req i /\ exists d0, Decodes AtServer i (xs (q_t d)) d0 /\
  match v with
  | QHeaded fs => exists l, map snd (place 0 0 d0 (heard AtServer i (xs (q_t d)))) = PHead (Some fs) :: l
  | QWhole fs b tr => In (CDone AtServer i) (q_t d) /\ exists ds rest, map snd (place 0 0 d0 (heard AtServer i (xs (q_t d)))) = PHead (Some fs) :: map PData ds ++ rest /\ List.concat ds = b /\ (rest = [] /\ tr = [] \/ rest = [PHead (Some tr)]) end.
Definition h3_front : front := mkFront hst3 hev3 hview3 (nat * nat * answer2) QStep Shows3 (fun e => match e with QGive i k a => [((i, k), a)] | _ => [] end) fst.
Local Abbreviation F := h3_front.
Definition cevs_of (l : list hev3) : list cev := flat_map (fun e => match e with QConn e => [e] | _ => [] end) l.
Definition given3 (l : list hev3) : list (nat * nat * answer2) := flat_map (f_puts F) l.
Lemma cevs_app a b : cevs_of (a ++ b) = cevs_of a ++ cevs_of b.
Proof. apply flat_map_app. Qed.
Lemma given3_app a b : given3 (a ++ b) = given3 a ++ given3 b.
Proof. apply flat_map_app. Qed.
Theorem front3_wire l d : FRun F hst30 l d -> q_t d = cevs_of l /\ q_ans d = given3 l /\ CRun (q_t d) (q_w d).
Proof.
  induction 1 as [|l d e d' R (A & B & C) S]; [split; [reflexivity|]; split; [reflexivity|constructor]|]. rewrite cevs_app, given3_app. destruct S as [t s q e s' W _|t s q i a _]; cbn [q_t q_w q_ans] in *; rewrite <- A, <- B.
  - split; [reflexivity|]. split; [symmetry; apply app_nil_r|]. exact (CR_step _ _ _ _ C W).
  - split; [symmetry; apply app_nil_r|]. split; [reflexivity|]. exact C.
Qed.
Lemma run_follows3 l d : FRun F hst30 l d -> forall i, is_req i -> exists l0 l1 rest rs, for_ i (q_ans d) = l0 ++ l1 /\ out3 i (q_t d) ++ rest = List.concat rs /\ Forall2 Renders3 l0 rs /\ Final_last l0.
Proof.
  induction 1 as [|l d e d' R IH S]; intros i Rq.
  - exists [], [], [], []. do 2 (split; [reflexivity|]). split; [constructor|]. intros l1 a l2 E. destruct l1; discriminate E.
  - destruct S as [t s q e s' W Fo|t s q j a]; cbn [q_t q_ans] in *; [exact (Fo i Rq)|]. destruct (IH i Rq) as (l0 & l1 & rest & rs & E & P). rewrite HFXH2Front.for_app, E, <- app_assoc. eauto 6.
Qed.
Lemma given3_at l d i k a : FRun F hst30 l d -> nth_error (for_ i (q_ans d)) k = Some a -> In ((i, k), a) (given3 l).
Proof.
  intros R. destruct (front3_wire _ _ R) as (_ & B & _). rewrite <- B. clear B. revert k a. induction R as [|l d e d' R IH S]; intros k a N; [destruct k; discriminate N|]. destruct S as [t s q e s' W _|t s q j b]; cbn [q_ans] in *; [auto|].
  rewrite HFXH2Front.for_app in N. unfold for_ at 2 in N. cbn [filter fst] in N. destruct (j =? i) eqn:J; [|cbn [map] in N; rewrite app_nil_r in N; apply in_or_app; left; auto]. apply Nat.eqb_eq in J as ->. cbn [map snd] in N. apply in_or_app.
  destruct (Nat.lt_ge_cases k (len (for_ i q))) as [L|L]; [rewrite nth_error_app1 in N by exact L; left; auto|]. rewrite nth_error_app2 in N by exact L. right. destruct (k - _) as [|m] eqn:M; [|destruct m; discriminate N]. injection N as ->. left. do 2 f_equal. lia.
Qed.
Lemma spans3_given : forall L rest l rs k v, map snd L ++ rest = List.concat rs -> Forall2 Renders3 l rs -> nth_error (spans3 false 0 L) k = Some v -> k < len l.
Proof.
  induction L as [|[[a z] p] L IH]; intros rest l rs k v E R N; [destruct k; discriminate N|]. cbn [map snd app] in E. inversion R as [|x r l' rs' Rx Rs Ex Er]; subst; [discriminate E|]. cbn [List.length List.concat] in *. destruct k as [|k]; [lia|]. apply -> Nat.succ_lt_mono.
  destruct p as [[fs|]|b0]; cbn [spans3] in N; [destruct (interim fs) eqn:J|..]; try (destruct k; discriminate N). refine (IH rest l' rs' k v _ Rs N). destruct x as [[fs' b] tr]. unfold Renders3 in Rx.
  destruct (interim fs') eqn:J'; [destruct Rx as (-> & _); now injection E|]. destruct Rx as (ds & r0 & -> & _). injection E as E _. congruence.
Qed.

Section Whole.
Variables (G : program F) (cu : ccfg) (su : scfg).
Local Abbreviation Run := (PRun (F := F) G cu su hst30).
Definition conn_ (t : list (pev F)) : list cev := cevs_of (down_ev t).
Lemma via3_wire t s : Run t s -> CRun (conn_ t) (q_w (p_dn s)).
Proof. intros R. destruct (front3_wire _ _ (down_proj _ _ _ _ _ _ _ R)) as (A & _ & C). rewrite A in C. exact C. Qed.
Lemma gives3 t s : Run t s -> map fst (gives t) = given3 (down_ev t).
Proof.
  induction 1 as [|t s e s' R IH S]; [reflexivity|]. unfold gives, given3, down_ev in *. rewrite !flat_map_app, map_app, IH. f_equal. cbn [flat_map]. rewrite !app_nil_r.
  destruct S as [d ups e d' St N|d ups e d' srcs St N Fo| | | | |]; cbn [ev_down flat_map]; rewrite ?app_nil_r; try reflexivity; [symmetry; exact N|]. clear - Fo. induction Fo as [|x src l l' _ _ IH]; [reflexivity|]. cbn. f_equal. exact IH.
Qed.
Definition Dn3 (t : list (pev F)) : @fact nat line3 -> Prop := Conn3 (conn_ t).
Definition put3 (t : list (pev F)) (i k : nat) : option (nat * nat * bool * bool) := nth_error (spans3 false 0 (wrote3 false i (conn_ t) (conn_ t))) k.
(** It was given for the request on its stream, and not begun before any of
    that request had been read. *)
Definition owed3 (t : list (pev F)) (i k : nat) (v : nat * nat * bool * bool) : Prop := put3 t i k = Some v /\ ~ Unasked_at (conn_ t) i (fst (fst (fst v))).
Definition Stood3 (t : list (pev F)) (x : nat * nat * answer2) (m : @spot line3) : Prop := is_req (fst (fst x)) /\ exists f z l h, put3 t (fst (fst x)) (snd (fst x)) = Some (f, z, l, h) /\ m = ((fst (fst x), false), f).
Definition Asked3 (t : list (pev F)) (i : nat) (a : @spot line3) : Prop := a = ((i, true), 0).
(** What was begun on a stream was given for it. *)
Theorem stood3_given t s i k v : Run t s -> is_req i -> put3 t i k = Some v -> exists a src, In (((i, k), a), src) (gives t).
Proof.
  intros R Rq N. pose proof (down_proj _ _ _ _ _ _ _ R) as Rf. destruct (front3_wire _ _ Rf) as (A & _ & _). destruct (run_follows3 _ _ Rf i Rq) as (l0 & l1 & rest & rs & E & Er & Fr & _). rewrite A in Er. pose proof (spans3_given _ _ _ _ _ _ Er Fr N) as L.
  destruct (nth_error l0 k) as [a|] eqn:Na; [|apply nth_error_None in Na; lia]. assert (I : In ((i, k), a) (given3 (down_ev t))) by (apply (given3_at _ _ _ _ _ Rf); rewrite E, nth_error_app1 by exact L; exact Na).
  rewrite <- (gives3 _ _ R) in I. apply in_map_iff in I as ([x src] & E1 & I). cbn in E1. subst x. eauto.
Qed.
Theorem front3_ok : Front_ok F G cu su hst30 Dn3 Stood3 Asked3.
Proof.
  constructor.
  - intros t m r. apply conn3_plain.
  - intros t s x src m q _ _ (_ & f & z & l & h & _ & ->) A. apply conn3_answers in A as (i & f' & z' & l' & h' & _ & _ & E & -> & _). injection E as <- _. reflexivity.
  - intros t s i a a' _ -> ->. reflexivity.
  - intros t s i j a _ -> E. now injection E.
  - intros t s i v _ _. eexists. reflexivity.
  - intros t s i a c _ -> H Ec _. unfold c_at in Ec. injection Ec as Ec _. exact (proj2 (asks_whole _ _ _ H Ec)).
Qed.

(** ** In step *)
Definition All3 (t : list (pev F)) := All F Dn3 Stood3 Asked3 t.
Definition InStep3 (t : list (pev F)) : Prop := (forall c, Up_ok (up_ev c t)) /\
  (forall i k a src h v, is_req i -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> owed3 t i k v -> CausedBy F t h (ClientRequest i)).
Definition Undisputed3 (t : list (pev F)) : Prop := (forall c, Up_ok (up_ev c t)) /\
  (forall i k a src h o v, is_req i -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> owed3 t i k v -> CausedBy F t h o -> o = ClientRequest i) /\ (forall i k a src h v, is_req i -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> owed3 t i k v -> ~ Wire (up_ev (h_conn h) t) (Stray (false, h_at h))).
Lemma put3_out t i k v a : is_req i -> owed3 t i k v -> exists m, Stood3 t ((i, k), a) m /\ Dn3 t (Answers m ((i, true), 0)).
Proof. intros Rq [N U]. destruct v as [[[f z] l] w]. exists ((i, false), f). split; [split; [exact Rq|exists f, z, l, w; auto]|]. exact (N_for _ _ _ _ _ _ Rq (nth_error_In _ _ N) U). Qed.
Lemma owed3_in t i k a m q : Stood3 t ((i, k), a) m -> Dn3 t (Answers m q) -> is_req i /\ exists v, owed3 t i k v.
Proof.
  intros (Rq & f & z & l & w & N & ->) A. split; [exact Rq|]. exists (f, z, l, w). split; [exact N|]. apply conn3_answers in A as (i' & f' & ? & ? & ? & _ & _ & E & _ & U). injection E as <- <-. exact U.
Qed.
Theorem instep3_step t : (Core (Dn3 t) /\ InStep3 t) <-> Step_ok F Dn3 Stood3 t.
Proof.
  split.
  - intros (C & U & D). split; [exact C|]. split; [exact U|]. intros [[i k] a] src h m q I S H A. destruct (owed3_in _ _ _ _ _ _ S A) as (Rq & v & N). exact (D _ _ _ _ _ _ Rq I H N).
  - intros (C & U & D). split; [exact C|]. split; [exact U|]. intros i k a src h v Rq I H N. destruct (put3_out _ _ _ _ a Rq N) as (m & S1 & A). exact (D _ _ _ _ _ I S1 H A).
Qed.
Theorem via3_is t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> ((Core (Dn3 t) /\ InStep3 t) <-> Core (All3 t) /\ Known (All3 t)).
Proof. intros R St. rewrite instep3_step. exact (gate_is _ _ _ _ _ _ _ _ front3_ok _ _ R St). Qed.
Theorem via3_exact t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> (Core (All3 t) <-> Core (Dn3 t) /\ Undisputed3 t).
Proof.
  intros R St. unfold All3. rewrite (gate_exact _ _ _ _ _ _ _ _ front3_ok _ _ R St). split.
  - intros (C & U & D & Na). split; [exact C|]. split; [exact U|]. split; [intros i k a src h o v Rq I H N Ca|intros i k a src h v Rq I H N]; destruct (put3_out _ _ _ _ a Rq N) as (m & S1 & A); [exact (D _ _ _ _ _ _ I S1 H A Ca)|exact (Na _ _ _ _ _ I S1 H A)].
  - intros (C & U & D & Na). split; [exact C|]. split; [exact U|]. split; [intros [[i k] a] src h m q o I S H A Ca; destruct (owed3_in _ _ _ _ _ _ S A) as (Rq & v & N); exact (D _ _ _ _ _ _ _ Rq I H N Ca)|intros [[i k] a] src h m q I S H A; destruct (owed3_in _ _ _ _ _ _ S A) as (Rq & v & N); exact (Na _ _ _ _ _ _ Rq I H N)].
Qed.
Theorem via3_core t s : Run t s -> Core (Dn3 t) -> InStep3 t -> Core (All3 t).
Proof. intros R C I. exact (gate_core _ _ _ _ _ _ _ _ front3_ok _ _ R (proj1 (instep3_step _) (conj C I))). Qed.
Theorem via3_wrong t s i k a src h o v : Run t s -> (forall c, Straight_ (up_ev c t)) -> is_req i -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> owed3 t i k v ->
  CausedBy F t h o -> o <> ClientRequest i -> ~ Core (All3 t).
Proof. intros R St Rq I H N Ca No. destruct (put3_out _ _ _ _ a Rq N) as (m & S1 & A). exact (gate_wrong _ _ _ _ _ _ _ _ front3_ok _ _ (i, k, a) src h _ _ o R St I S1 H A Ca No). Qed.
Theorem via3_cause t s i k a src h o v : Run t s -> (forall c, Straight_ (up_ev c t)) -> is_req i -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> owed3 t i k v ->
  Core (All3 t) -> CausedBy F t h o -> o = ClientRequest i.
Proof. intros R St Rq I H N C Ca. destruct (put3_out _ _ _ _ a Rq N) as (m & S1 & A). exact (gate_cause _ _ _ _ _ _ _ _ front3_ok _ _ (i, k, a) src h _ _ _ R St I S1 H A C Ca). Qed.
Theorem via3_unknown t s i k a src h v : Run t s -> (forall c, Straight_ (up_ev c t)) -> is_req i -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> owed3 t i k v ->
  (forall o, ~ CausedBy F t h o) -> ~ InStep3 t /\ (Core (All3 t) -> ~ Known (All3 t)).
Proof.
  intros R St Rq I H N Ca. split; [intros (_ & D); exact (Ca _ (D _ _ _ _ _ _ Rq I H N))|]. destruct (put3_out _ _ _ _ a Rq N) as (m & S1 & A). exact (proj2 (gate_unknown _ _ _ _ _ _ _ _ front3_ok _ _ (i, k, a) src h _ _ R St I S1 H A Ca)).
Qed.
Theorem via3_twice t s i k a src h v i' k' a' src' h' v' o : Run t s -> (forall c, Straight_ (up_ev c t)) ->
  is_req i -> In (((i, k), a), src) (gives t) -> in_hand F t src = Some h -> owed3 t i k v ->
  is_req i' -> In (((i', k'), a'), src') (gives t) -> in_hand F t src' = Some h' -> owed3 t i' k' v' ->
  h_conn h = h_conn h' -> h_at h = h_at h' -> i <> i' -> CausedBy F t h o -> ~ Core (All3 t).
Proof.
  intros R St Rq I H N Rq' I' H' N' Ec Ea Ni Ca. destruct (put3_out _ _ _ _ a Rq N) as (m & S1 & A). destruct (put3_out _ _ _ _ a' Rq' N') as (m' & S1' & A').
  exact (gate_twice _ _ _ _ _ _ _ _ front3_ok _ _ (i, k, a) (i', k', a') src src' h h' _ _ _ _ _ R St I S1 H A I' S1' H' A' Ec Ea Ni Ca).
Qed.

(** ** What the client reads *)
(** [e]: it has learnt that the server's half is over.  It has read an octet
    of the message at least; what it reads had been asked for, or its
    connection is out of step. *)
Theorem via3_right t s i e t1 t2 d k f z l h : Run t s -> (forall w, Sound3 w (xs (conn_ t))) -> Core (Dn3 t) -> InStep3 t -> is_req i ->
  conn_ t = t1 ++ t2 -> (e = true -> In (CEnd AtClient i) t1) -> Decodes AtClient i (xs (conn_ t)) d ->
  nth_error (spans3 e 0 (place 0 0 d (heard AtClient i (xs t1)))) k = Some (f, z, l, h) -> f < z ->
  exists a src z' h', In (((i, k), a), src) (gives t) /\ put3 t i k = Some (f, z', l, h') /\ z <= z' /\ (h = true -> z = z') /\ forall hd, in_hand F t src = Some hd -> CausedBy F t hd (ClientRequest i).
Proof.
  intros R Sd C (_ & D) Rq E He De N Fz. destruct (read3_said _ _ (via3_wire _ _ R) Sd false i e t1 t2 d k f z l h E He De N) as (z' & h' & N' & Le & Wh). change (put3 t i k = Some (f, z', l, h')) in N'. destruct (stood3_given _ _ _ _ _ R Rq N') as (a & src & I).
  assert (U : ~ Unasked_at (conn_ t) i f).
  { intros U. assert (N0 : exists h0, In (f, z, l, h0) (msgs false false 0 (place 0 0 d (heard AtClient i (xs t1))))) by (destruct e; [destruct (ended3 false _ _ _ _ _ _ N) as [_ N0]|pose proof N as N0]; eexists; exact (nth_error_In _ _ N0)). destruct N0 as (h0 & N0).
    pose proof (k_stray _ C _ _ (N_none (conn_ t) i f _ _ _ Rq (nth_error_In _ _ N') U) (N_read (conn_ t) false i t1 t2 d _ Rq E De N0) eq_refl Fz) as W. discriminate W. }
  exists a, src, z', h'. repeat split; auto. intros hd H. exact (D i k a src hd (f, z', l, h') Rq I H (conj N' U)).
Qed.
Theorem via3_sound t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> (forall w, Sound3 w (xs (conn_ t))) -> Prompted (conn_ t) -> In_turn (conn_ t) -> (InStep3 t <-> Core (All3 t) /\ Known (All3 t)).
Proof. intros R St Sd Pr Tu. rewrite <- (via3_is _ _ R St). pose proof (conn3_core _ _ (via3_wire _ _ R) Sd Pr Tu) as C. unfold Dn3. tauto. Qed.
End Whole.

(** ** From the two ends' own parts *)
Lemma units_some p k l x : Units p k l -> In x l -> fst x <> [].
Proof. induction 1 as [|k txt u l R U IH]; [intros []|]. intros [<-|I]; [|auto]. cbn. intros ->. exact (unit_nonempty _ _ _ _ R). Qed.
Theorem sound_plays t st w p1 q1 m b1 o p2 q2 b2 i : XRun t st -> Out p1 q1 m b1 w t o -> In_ p2 q2 m b2 (opposite w) t i -> CountWindow m w t -> Sound3 w t.
Proof. intros R O I W. split; [exact (consistent3 _ _ _ _ _ _ _ _ _ _ _ _ R O I W)|]. intros sid x J. exact (units_some _ _ _ _ (proj1 (out_units _ _ _ _ _ _ _ O sid)) J). Qed.
