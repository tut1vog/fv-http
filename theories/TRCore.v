(** * SD-2.0-I: the core by its octets (SD2-01, SD2-03, SD2-07)

    [TRWhen.Sync2] asks what the gateway has on record.  [Core] asks where
    the octets came from.  It is the candidate for the core of SD 2.0;
    [Sync2] is kept as it was, to compare with.

    - [sync2_core], [core_sync2]: [Sync2] gives [Core]; the other way
      round needs the record to be in order.
    - [hop_linked_right]: what [Judge] says of the hop and [HopLinked]
      does not.  [HopRight] says it by the octets.
    - [core_facts]: [Core] against the seven facts of losing step, with
      nothing asked of the record.
    - [core_stays]: what is wrong stays wrong.
    - [kind_over], [kind_lives]: the kind of an answer is right exactly if
      both hops hold the exchange to be over, or both do not. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRFacts.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What was sent, by its octets (SD2-03) *)
Definition Delivered (h : hist) : Prop := exists s, account h = Some s /\ Right s.
Lemma out_step s x s' : does s x = Some s' -> exists z, st_out s' = st_out s ++ z.
Proof.
  destruct s as [f o l r]. destruct x; cbn [does]; intros D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_out];
    first [eexists; reflexivity|exists []; symmetry; apply app_nil_r].
Qed.
Lemma out_grows b e : forall s s', play b s e = Some s' -> exists z, st_out s' = st_out s ++ z.
Proof.
  induction e as [|x e IH]; intros s s'; cbn [play]; [intros [= <-]; exists []; symmetry; apply app_nil_r|]. destruct (_ || _); [|discriminate]. destruct (does s x) as [s1|] eqn:D; [|discriminate]. intros P.
  destruct (IH _ _ P) as (z & Z). destruct (out_step _ _ _ D) as (z1 & Z1). exists (z1 ++ z). now rewrite Z, Z1, app_assoc.
Qed.
Theorem delivered_prefix h h' s' : Actual (h ++ h') s' -> Delivered (h ++ h') -> Delivered h.
Proof.
  intros A' (s1 & E & R). rewrite (actual_account _ _ A') in E. injection E as <-. destruct (actual_prefix _ _ _ A') as (s & A & P). destruct (out_grows _ _ _ _ P) as (z & Z). exists s. split; [exact (actual_account _ _ A)|].
  intros i B I. apply (R i). rewrite Z. apply in_or_app. now left.
Qed.
Theorem judged_delivered h : Real h -> Attribution h -> Delivered h.
Proof. intros (s & A) (s1 & E & J). rewrite (actual_account _ _ A) in E. injection E as <-. exists s. split; [exact (actual_account _ _ A)|exact (right_sound _ (account_run _ _ A) J)]. Qed.

(** ** The hop, by its octets (SD2-07) *)
(** Every octet of a response read as the answer to a request was written
    while answering that request: it is of no other, and it is not of
    none. *)
Definition Answers (s : state) (h : hist) : Prop := forall c k y p A, nth_error (reads_in (wire c h)) k = Some y -> rd_from y <= p < rd_to y -> nth_error (p_back (st_pipe s c)) p = Some A ->
  A <> [] /\ forall q i, In q A -> nth_error (sent_ids c (st_log s)) (rd_owner y) = Some i -> q = i.
Definition HopRight (h : hist) : Prop := exists s, account h = Some s /\ Answers s h.
Lemma span_there h s c k y : Actual h s -> nth_error (reads_in (wire c h)) k = Some y -> nth_error (p_heard (st_pipe s c)) k = Some (rd_from y, rd_to y).
Proof. intros A N. rewrite (one_key _ _ c A). unfold read_spans. now rewrite nth_error_map, N. Qed.
(** Where a response has an owner on record, its octets start with it. *)
Lemma owner_label h s c k y e : Actual h s -> nth_error (reads_in (wire c h)) k = Some y -> owner (gather (st_log s)) c k = Some e -> rd_from y < rd_to y /\ forall p, rd_from y <= p < rd_to y -> exists A, nth_error (p_back (st_pipe s c)) p = Some (e :: A).
Proof.
  intros A N O. pose proof (account_run _ _ A) as R. pose proof (told_run _ _ R) as T. pose proof (span_there _ _ _ _ _ A N) as Sp. unfold owner in O.
  destruct (by_span (c, k) _) as [[u1 u2]|] eqn:F1; [|discriminate O]. destruct (by_msg _ _) as [j|] eqn:F2; [|discriminate O]. destruct (by_span (c, j) _) as [a|] eqn:F3; [|discriminate O]. destruct (by_span (c, a) _) as [[b i]|] eqn:F4; [|discriminate O]. injection O as <-.
  apply look_span, in_read in F1. rewrite (t_heard _ _ _ T _ _ _ _ F1) in Sp. injection Sp as -> ->. apply look_msg, in_said in F2. apply look_span, in_began in F3. apply look_span, in_sent in F4.
  destruct (t_said _ _ _ T _ _ _ _ F2) as (L & a' & m & B1 & B2 & B3 & _ & B4). pose proof (began_same _ _ _ _ _ _ R F3 B1) as Ea. split; [exact L|]. intros p Lp. rewrite (B4 _ Lp).
  pose proof (sent_in _ _ R _ _ _ _ F4) as La. pose proof (t_up _ _ _ T _ _ _ _ a' F4 ltac:(subst; lia)) as U. pose proof (slice_hd a' m (p_up (st_pipe s c)) B2) as Hd. rewrite U in Hd. destruct (slice a' m _) as [|q A']; [discriminate Hd|]. injection Hd as ->. eauto.
Qed.
Theorem hop_right_linked h : Real h -> HopRight h -> HopLinked h.
Proof.
  intros (s & A) (s1 & E & An). rewrite (actual_account _ _ A) in E. injection E as <-. exists s. split; [exact (actual_account _ _ A)|]. intros c k (y & e & i & N & O & Si & D). destruct (owner_label _ _ _ _ _ _ A N O) as [L Al].
  destruct (Al (rd_from y) (conj (Nat.le_refl _) L)) as (B & Eb). destruct (An _ _ _ _ _ N (conj (Nat.le_refl _) L) Eb) as [_ Q]. exact (D (Q e i (or_introl eq_refl) Si)).
Qed.
Lemma back_step s x s' c : does s x = Some s' -> exists z, p_back (st_pipe s' c) = p_back (st_pipe s c) ++ z.
Proof.
  destruct s as [f o l r]. destruct x; cbn [does]; intros D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe];
    try (exists []; symmetry; apply app_nil_r);
    match goal with |- context [set f ?k _ c] => destruct (Nat.eq_dec c k) as [->|N]; [rewrite set_same; cbn [p_back]; first [eexists; reflexivity|exists []; symmetry; apply app_nil_r]|rewrite (set_other _ _ _ _ N); exists []; symmetry; apply app_nil_r] end.
Qed.
Lemma back_grows b e : forall s s', play b s e = Some s' -> forall c, exists z, p_back (st_pipe s' c) = p_back (st_pipe s c) ++ z.
Proof.
  induction e as [|x e IH]; intros s s'; cbn [play]; [intros [= <-] c; exists []; symmetry; apply app_nil_r|]. destruct (_ || _); [|discriminate]. destruct (does s x) as [s1|] eqn:D; [|discriminate]. intros P c.
  destruct (IH _ _ P c) as (z & Z). destruct (back_step _ _ _ c D) as (z1 & Z1). exists (z1 ++ z). now rewrite Z, Z1, app_assoc.
Qed.
Theorem hop_right_prefix h h' s' : Actual (h ++ h') s' -> HopRight (h ++ h') -> HopRight h.
Proof.
  intros A' (s1 & E1 & An). rewrite (actual_account _ _ A') in E1. injection E1 as <-. destruct (actual_prefix _ _ _ A') as (s & A & P). exists s. split; [exact (actual_account _ _ A)|]. intros c k y p B N Lp Eb.
  destruct (play_grows _ _ _ _ P) as ((z & Z) & _). destruct (back_grows _ _ _ _ P c) as (w & Bw).
  assert (Eb' : nth_error (p_back (st_pipe s' c)) p = Some B) by (rewrite Bw, nth_error_app1; [exact Eb|]; apply nth_error_Some; now rewrite Eb).
  destruct (An _ _ _ _ _ (reads_first _ _ h' _ _ N) Lp Eb') as [Ne Al]. split; [exact Ne|]. intros q i Iq Ei. apply (Al q i Iq). rewrite Z. now apply ids_first.
Qed.

Lemma find_span {A} k (l : list (RTSys.span * A)) v : In (k, v) l -> exists v', by_span k l = Some v'.
Proof. intros I. unfold by_span. destruct (find _ l) as [p|] eqn:F; [cbn; eauto|]. pose proof (find_none _ _ F _ I) as N. cbn [fst] in N. now rewrite (proj2 (eqs_ok k k) eq_refl) in N. Qed.
Lemma find_msg {A} k (l : list (msg * A)) v : In (k, v) l -> exists v', by_msg k l = Some v'.
Proof. intros I. unfold by_msg. destruct (find _ l) as [p|] eqn:F; [cbn; eauto|]. pose proof (find_none _ _ F _ I) as N. cbn [fst] in N. now rewrite (proj2 (eqm_ok k k) eq_refl) in N. Qed.
Lemma heard_in b s : Run b s -> forall c k f t, nth_error (p_heard (st_pipe s c)) k = Some (f, t) -> In (Read_ c k f t) (st_log s).
Proof.
  induction 1 as [|[f o l r] x s' _ IH D _]; intros c n u v N; [destruct n; discriminate N|]. cbn [st_pipe st_log] in IH.
  destruct x as [i0 c0 n0|c0 n0|c0 n0|c0 n0|c0|c0 k n0|c0 n0|c0 n0|i0 c0 k|i0 c0 k|i0|i0 c0 x n0|i0 n0|]; cbn [does] in D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe st_log] in *; rewrite ?in_app_iff;
    try (left; exact (IH _ _ _ _ N)); try exact (IH _ _ _ _ N); unfold set in N; destruct (Nat.eqb_spec c c0) as [->|Ne]; cbn [p_heard] in N; try (left; exact (IH _ _ _ _ N)); try exact (IH _ _ _ _ N).
  destruct (Nat.lt_ge_cases n (len (p_heard (f c0)))) as [L|L]; [rewrite nth_error_app1 in N by exact L; left; exact (IH _ _ _ _ N)|right; left]. rewrite nth_error_app2 in N by exact L. destruct (n - len (p_heard (f c0))) as [|j] eqn:E; [|destruct j; discriminate N]. injection N as <- <-. f_equal. lia.
Qed.
Lemma said_one p c s e j j' : EOK p -> In (Answered c j s e) p -> In (Answered c j' s e) p -> j = j'.
Proof.
  intros K I J. destruct (two_places _ _ _ I J) as [E|[(a & b & -> & I')|(a & b & -> & I')]]; [congruence| |];
    pose proof (proj1 (eok_iff _) K a _ b eq_refl) as F; cbn [allowed_ fits] in F; apply andb_true_iff in F as [_ F]; apply in_said in I'; destruct (find_msg _ _ _ I') as (v & V); rewrite V in F; discriminate F.
Qed.
Lemma owner_made w c k u j a b e : by_span (c, k) (f_read w) = Some u -> by_msg (c, u) (f_said w) = Some j -> by_span (c, j) (f_began w) = Some a -> by_span (c, a) (f_sent w) = Some (b, e) -> owner w c k = Some e.
Proof. intros F1 F2 F3 F4. unfold owner. now rewrite F1, F2, F3, F4. Qed.
(** The other way round it takes the record: every response read is one
    that the origin wrote as the answer to a request.  This much of
    [Judge] is not about the gateway's record but about the hop. *)
Theorem hop_linked_right h : Real h -> Boundary h -> Attribution h -> HopLinked h -> HopRight h.
Proof.
  intros (s & A) (s0 & E0 & (St & Wi & _)) (s1 & E1 & [K _]) (s2 & E2 & H). pose proof (actual_account _ _ A) as Q. rewrite Q in E0, E1, E2. injection E0 as <-. injection E1 as <-. injection E2 as <-. exists s. split; [exact Q|]. intros c k y p B N Lp Eb.
  pose proof (account_run _ _ A) as R. pose proof (told_run _ _ R) as T. pose proof (heard_in _ _ R _ _ _ _ (span_there _ _ _ _ _ A N)) as Ir.
  assert (Sd : exists j, In (Answered c j (rd_from y) (rd_to y)) (st_log s)).
  { apply in_split in Ir as (u & v & E). rewrite E in K. pose proof (proj1 (eok_iff _) K u _ v eq_refl) as F. cbn [allowed_ fits] in F. apply andb_true_iff in F as [F _]. apply andb_true_iff in F as [F _]. destruct (by_msg _ _) as [j|] eqn:M; [|discriminate F]. apply look_msg, in_said in M. exists j. rewrite E. apply in_or_app. now left. }
  destruct Sd as (j0 & Sd). apply in_said in Sd. destruct (find_msg _ _ _ Sd) as (j & M). pose proof (look_msg _ _ _ M) as Sj. apply in_said in Sj. destruct (t_said _ _ _ T _ _ _ _ Sj) as (_ & a & m & B1 & B2 & B3 & B5 & B4).
  destruct (read_then _ _ R _ _ _ B5) as (j2 & a2 & m2 & J2 & N2 & Lm). cbn [fst snd] in J2. pose proof (said_one _ _ _ _ _ _ K Sj J2) as <-. destruct (t_began _ _ _ T _ _ _ B1) as (m3 & N3). rewrite N2 in N3. injection N3 as -> <-.
  destruct (St _ _ _ _ N2) as (i0 & b0 & I0). apply in_sent in I0. destruct (find_span _ _ _ I0) as ([b e] & F4). pose proof (look_span _ _ _ F4) as Is. apply in_sent in Is.
  assert (O : owner (gather (st_log s)) c k = Some e).
  { apply in_read in Ir. destruct (find_span _ _ _ Ir) as ([v1 v2] & F1). pose proof (look_span _ _ _ F1) as I1. apply in_read in I1. pose proof (t_heard _ _ _ T _ _ _ _ I1) as H1. rewrite (span_there _ _ _ _ _ A N) in H1. injection H1 as <- <-.
    apply in_began in B1. destruct (find_span _ _ _ B1) as (a4 & F3). pose proof (look_span _ _ _ F3) as I3. apply in_began in I3, B1. pose proof (began_same _ _ _ _ _ _ R B1 I3) as ->.
    exact (owner_made _ _ _ _ _ _ _ _ F1 M F3 F4). }
  rewrite (B4 _ Lp) in Eb. injection Eb as <-. pose proof (sent_in _ _ R _ _ _ _ Is) as Ls. pose proof (Wi _ _ _ _ _ _ _ N2 Is ltac:(lia)) as Lw. split.
  - intros Z. apply (f_equal (@len _)) in Z. rewrite slice_len in Z by exact B3. cbn in Z. lia.
  - intros q i Iq Ei. apply slice_in in Iq as (z & Lz & Ez). rewrite (t_up _ _ _ T _ _ _ _ z Is) in Ez by lia. injection Ez as <-. destruct (Nat.eq_dec e i) as [D|D]; [exact D|]. destruct (H c k). exists y, e, i. auto.
Qed.

(** The core with what was sent in place of what was recorded.  What an
    answer is made of is still asked, of the conversion. *)
Record Core (h : hist) : Prop := {
  co_boundary : Boundary h; co_sent : Delivered h; co_link : TransactionLink h; co_once : OnceGiven h; co_kind : KindTold h; co_switch : forall c, ~ BadSwitch (wire c h);
  co_hop : HopRight h; co_ends : EndGrounded h }.
Theorem sync2_core h : Real h -> Sync2 h -> Core h.
Proof. intros R [B J O K W H E]. constructor; try assumption; [now apply judged_delivered|now apply link_from_hop|now apply hop_linked_right]. Qed.
(** The other way the record must hang together: what is lost is
    [EOK] and [Shown], and they are about the record. *)
Theorem core_sync2 h s : Actual h s -> Shown s -> EOK (unplaced (st_log s)) -> Core h -> Sync2 h.
Proof.
  intros A Sh U [B (s1 & E & R) L O K W H N]. pose proof (actual_account _ _ A) as Q. rewrite Q in E. injection E as <-. constructor; try assumption; [|apply hop_right_linked; [now exists s|exact H]]. exists s. split; [exact Q|].
  destruct B as (s2 & E & B). rewrite Q in E. injection E as <-. now apply (right_bound _ (account_run _ _ A) Sh U B).
Qed.
Theorem core_prefix h h' : Real (h ++ h') -> Core (h ++ h') -> Core h.
Proof.
  intros (s' & A') [B J L O K W H E]. constructor.
  - exact (boundary_prefix _ _ _ A' B).
  - exact (delivered_prefix _ _ _ A' J).
  - exact (link_prefix _ _ _ A' L).
  - exact (once_prefix _ _ O).
  - exact (kind_prefix _ _ K).
  - intros c X. apply (W c). rewrite wire_app. now apply bad_switch_stays.
  - exact (hop_right_prefix _ _ _ A' H).
  - exact (grounded_prefix _ _ E).
Qed.
Theorem core_stays h h' : Real (h ++ h') -> ~ Core h -> ~ Core (h ++ h').
Proof. intros R N C. exact (N (core_prefix _ _ R C)). Qed.
(** Against the facts, without a condition on the record: [Core] is that
    none of the seven is there, that every response read was written while
    answering the request it is read for, and that every answer is made
    of the response to its own request. *)
Theorem core_facts h s : Actual h s -> (Core h <-> ~ OutOfStep h s /\ HopRight h /\ TransactionLink h).
Proof.
  intros A. pose proof (actual_account _ _ A) as Q. split.
  - intros [B J L O K W Hr E]. split; [|auto]. pose proof (hop_right_linked h (ex_intro _ s A) Hr) as H. destruct B as (s0 & Q0 & B). destruct J as (s1 & Q1 & J). destruct H as (s2 & Q2 & H). rewrite Q in Q0, Q1, Q2. injection Q0 as <-. injection Q1 as <-. injection Q2 as <-.
    intros [F|F|F|v C F|c F|c k F|c F]; [exact (proj1 (bound_exactly _ _ (play_free _ _ _ _ Q)) B F)|exact (F J)|exact (O F)|exact (F (K _ C))|exact (W _ F)|exact (H _ _ F)|exact (E _ F)].
  - intros (N & Hr & L). constructor; [| |exact L| | | |exact Hr|].
    + exists s. split; [exact Q|]. apply (bound_exactly _ _ (play_free _ _ _ _ Q)). intros M. apply N. now constructor 1.
    + exists s. split; [exact Q|]. destruct (rightb s) eqn:Rb; [now apply rightb_ok|]. destruct N. constructor 2. intros R. apply rightb_ok in R. congruence.
    + intros R. apply N. now constructor 3.
    + intros v C. destruct (kind_dec v) as [K|K]; [exact K|]. destruct N. now apply (Os_kind _ _ v).
    + intros c W. apply N. now apply (Os_switch _ _ c).
    + intros c E. apply N. now apply (Os_end _ _ c).
Qed.

(** ** The life of an exchange, on both hops (SD2-07) *)
(** Over between the gateway and the origin: the response that a told
    answer is made of is a final one.  Over between the client and the
    gateway: the answer told is. *)
Definition OverUp (h : hist) (i : nat) : Prop := exists v, Committed h v /\ cv_to v = i /\ final_ (cv_in v).
Definition OverDown (h : hist) (i : nat) : Prop := exists v, Committed h v /\ cv_to v = i /\ final_ (cv_out v).
Theorem kind_over h i : KindTold h -> (OverUp h i <-> OverDown h i).
Proof. intros K. split; intros (v & C & E & F); exists v; (split; [exact C|]); (split; [exact E|]); pose proof (K _ C) as S; unfold SameKind, final_ in *; congruence. Qed.
(** Of one answer the kinds say no more than this. *)
Theorem kind_lives v : vrole (cv_in v) <> QReq -> vrole (cv_out v) <> QReq -> (SameKind v <-> (final_ (cv_in v) <-> final_ (cv_out v))).
Proof. unfold SameKind, final_. destruct (vrole (cv_in v)), (vrole (cv_out v)); intros N1 N2; try congruence; split; intros H; try tauto; try congruence; destruct H as [H1 H2]; first [discriminate (H1 eq_refl)|discriminate (H2 eq_refl)]. Qed.
