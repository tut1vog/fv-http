(** * SD-TR: the conflicts of HCC-X v0.2, by what they establish (TR83)

    v0.2 has one verdict of violation for three things: the two ends are
    out of step, what is told is not right, and there is not enough on
    record to say.  Here an observation is given classes.  The
    observation, the conflicts and Safe are those of v0.2 ([UFinalI]),
    which stays frozen: this is derived from it.

    - [DesyncConflict]: a response at the wrong exchange, an interim
      response told as a final one or the other way round, a request
      boundary, and those conflicts of one hop that are left when all
      disagreement on content is ignored ([HopTx]).
    - [IntegrityConflict]: something is told wrongly that no operation of
      a gateway makes right ([FirmAt]), a length, a request told otherwise
      than it was read, any other conflict of one hop.
    - [EvidenceGap]: a response of the origin is not on record, the
      content or its coding differs and the record does not say whether
      the gateway made it so ([LooseAt]), or v0.2 itself finds something
      not settled.

    One observation can be in several classes, and none of them takes
    another away ([classes_free]).  [classes_all]: what is a violation or
    a gap of v0.2 is in a class, and what is Safe is in none.

    On the domain where the gateway makes representations, for any
    gateway:

    - [desync_exact]: [DesyncConflict] is Desync, neither more nor less;
      [desync_dark]: with no response on record it is still a Desync, and
      the ones missed are those of a changed kind only.
    - [integrity_sound], [integrity_dark]: under [IntegrityConflict] no
      history of the execution is right on what is told.
    - [loose_relayed]: what is loose is an error as soon as it is known
      that the gateway relays.
    [first_exact]: the first domain.

    [recoding_open]: a right recoding, a violation of v0.2, is a gap and
    nothing else.  [gap_undecided]: two executions with one observation,
    a gap; one is right and the other is not.  [desync_and_gap],
    [desync_and_integrity]: the classes together.  [assoc_not_all]: a
    Desync without a conflict of association. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RHop4 Bytes Spec Response XOne XOneView XOneH1B XTwo TREnd TRRep TRConv TRMach TRJoint TRMake TRMakeObs TRMakeJudge TRMakeEx TRMakeDark TRSettle TRHcc TRJointHcc TRSync TRSyncMake TRSyncRun TRSyncEx.
From FvHttp Require UObsC UObsD UFinalI UV02 UV02T UViewC UCand UCand2 UBoundOK UConvR3 UConvR5 TRRun TRBegun.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation cut f := (UObsD.od_cut (UObsC.oc_obs (UFinalI.of_c f))).
Local Abbreviation Jr := UConvR5.J21r.

(** ** The kinds, for any observation *)
(** Two views of one message agree on all that the state of the exchange
    hangs on: whether it is a request, interim or final; on the wire also
    the method it answers, the rule that ends it, and whether the
    connection closes after it. *)
Definition okA (a b : view1) : Prop := vrole a = vrole b.
Definition okB (a b : hv) : Prop := agree eq (h1k a) (h1k b) /\ agree eq (h1me a) (h1me b) /\ agree eq (h1bd a) (h1bd b) /\ agree eq (h1cl a) (h1cl b).
Definition HConfK (o : hobs) : Prop :=
  Conflict okB hfinal (xone o) \/ XOneH1B.Boundary (hq o) \/ XOneH1B.Boundary (hr o) \/ Overlap (hq o) \/ Overlap (hr o) \/ CompConflict (hq o) (hcomp o).
(** On hop B with the exception of v0.2 for a 408 of the connection. *)
Definition HopTxB (o : hobs) : Prop := (HConfK o /\ forall k, UViewC.Res408C o k -> HConfK (strip o)) \/ UCand.SameStartD o.
Definition HopTx (t : two (@obs view1) hobs) : Prop := Conflict okA final1 (ta t) \/ HopTxB (tb t).
Definition PhaseAt (t : two (@obs view1) hobs) : Prop :=
  exists y i x a, In y (w (rsp (oa Jr t))) /\ In (wi y, Relayed i) (fr t) /\ In x (r (rsp (ob Jr t))) /\ rs x = Some i /\ v1of (rv x) = Some a /\ vrole a <> vrole (wv y).
Definition TxConf f : Prop := UFinalI.FConfA f \/ PhaseAt (cut f) \/ HopTx (cut f) \/ UFinalI.FConfB f.
(** A length is judged by the request that the answer goes to, so a
    length conflict says nothing on the content where the exchanges are
    mixed up. *)
(** What the reader is told wrongly, on a matter that no operation
    replaces; and on one that a recoding does replace. *)
Definition Firm (a b : view1) : Prop := exists q x y, q <> Kind /\ q <> Content /\ q <> Field ce_name /\ his a q /\ reply a q = Some x /\ reply b q = Some y /\ x <> y /\ ~ excused b q.
Definition Loose (a b : view1) : Prop := exists q x y, (q = Content \/ q = Field ce_name) /\ his a q /\ reply a q = Some x /\ reply b q = Some y /\ x <> y /\ ~ excused b q.
Definition ReadAs (D : view1 -> view1 -> Prop) (t : two (@obs view1) hobs) : Prop :=
  exists y i x a, In y (w (rsp (oa Jr t))) /\ In (wi y, Relayed i) (fr t) /\ In x (r (rsp (ob Jr t))) /\ rs x = Some i /\ v1of (rv x) = Some a /\ D a (wv y).
Definition FirmAt := ReadAs Firm.
Definition LooseAt := ReadAs Loose.
Definition ToldConf f : Prop := ConvQ UV02T.J21q (cut f) \/ FirmAt (cut f) \/ (UObsC.CLConf (UFinalI.of_c f) /\ ~ UFinalI.FConfA f) \/ (UFinalI.FConfH f /\ ~ HopTx (cut f)).
Definition OpenAt f : Prop := UnheardAt (cut f) \/ LooseAt (cut f) \/ (UObsC.CLConf (UFinalI.of_c f) /\ UFinalI.FConfA f) \/ ~ UFinalI.FDone f.
Definition DesyncConflict f := UFinalI.FValid f /\ TxConf f.
Definition IntegrityConflict f := UFinalI.FValid f /\ ToldConf f.
Definition EvidenceGap f := UFinalI.FValid f /\ OpenAt f.

Lemma conflict_weaker {V} (ok ok' : V -> V -> Prop) fin (o : @obs V) : (forall a b, ok a b -> ok' a b) -> Conflict ok' fin o -> Conflict ok fin o.
Proof.
  intros K. assert (D : forall d, DirConflict ok' d -> DirConflict ok d).
  { intros d [C|[C|[C|[C|C]]]]; [now left| |do 2 right; now left|do 3 right; now left|].
    - right. left. destruct C as (x & y & X & Y & S & E & N). exists x, y. repeat (split; [assumption|]). intros O. exact (N (K _ _ O)).
    - do 4 right. destruct C as (W & x & X & S & N). split; [exact W|]. exists x. repeat (split; [assumption|]). intros y Y E O. exact (N y Y E (K _ _ O)). }
  intros [C|[C|C]]; [left; now apply D|right; left; now apply D|now do 2 right].
Qed.
Lemma ok_a a b : vok1 a b -> okA a b.
Proof. now intros [E _]. Qed.
Lemma ok_b a b : hok a b -> okB a b.
Proof. unfold hok, okB. tauto. Qed.
Lemma hconf_weaker o : HConfK o -> HConflict0 o.
Proof. intros [C|C]; [left; exact (conflict_weaker _ _ _ _ ok_b C)|now right]. Qed.
Lemma hop_conflict f : HopTx (cut f) -> UFinalI.FConfH f.
Proof.
  intros [C|[[C S]|C]].
  - left. exact (conflict_weaker _ _ _ _ ok_a C).
  - right. left. split; [now apply hconf_weaker|]. intros k R. exact (hconf_weaker _ (S _ R)).
  - right. right. exact C.
Qed.
Lemma phase_convr t : PhaseAt t -> ConvR Jr t.
Proof. intros (y & i & x & a & Y & F & X & S & E & N). exists y, i, x. repeat (split; [assumption|]). intros (a' & b & Ea & Eb & (K & _)). injection Eb as <-. rewrite E in Ea. injection Ea as <-. exact (N K). Qed.
Theorem tx_conflict f : TxConf f -> UFinalI.FConf f.
Proof. intros [C|[C|[C|C]]]; [now left|right; left; right; left; now apply phase_convr|right; right; left; now apply hop_conflict|now do 3 right]. Qed.
Lemma known_parts t : KnownR t -> PhaseAt t \/ FirmAt t \/ LooseAt t.
Proof.
  intros (y & i & x & a & Y & F & X & S & E & (q & u & v & H & Eu & Ev & D & N)).
  assert (K : q = Kind \/ (q = Content \/ q = Field ce_name) \/ (q <> Kind /\ q <> Content /\ q <> Field ce_name)).
  { destruct q as [| | |n|n]; [now left|right; right; repeat split; discriminate|right; left; now left| |right; right; repeat split; discriminate].
    destruct (list_eq_dec Byte.byte_eq_dec n ce_name) as [->|M]; [right; left; now right|]. right. right. split; [discriminate|]. split; [discriminate|]. intros [= Q]. exact (M Q). }
  destruct K as [->|[K|(K1 & K2 & K3)]].
  - left. exists y, i, x, a. do 5 (split; [assumption|]). cbn in Eu, Ev. congruence.
  - do 2 right. exists y, i, x, a. do 5 (split; [assumption|]). exists q, u, v. auto 10.
  - right. left. exists y, i, x, a. do 5 (split; [assumption|]). exists q, u, v. auto 12.
Qed.
Lemma known_whole t : FirmAt t \/ LooseAt t -> KnownR t.
Proof.
  intros [C|C]; destruct C as (y & i & x & a & Y & F & X & S & E & (q & u & v & C)); exists y, i, x, a; do 5 (split; [assumption|]); exists q, u, v; tauto.
Qed.
(** The two questions that the classes ask have an answer. *)
Definition Known_ f : Prop := (HopTx (cut f) \/ ~ HopTx (cut f)) /\ (UFinalI.FConfA f \/ ~ UFinalI.FConfA f).
Theorem kinds_all f : NoPush (cut f) -> Known_ f -> (UFinalI.FConf f <-> TxConf f \/ ToldConf f \/ UnheardAt (cut f) \/ LooseAt (cut f) \/ (UObsC.CLConf (UFinalI.of_c f) /\ UFinalI.FConfA f)).
Proof.
  intros Q [Dc Da]. split.
  - intros C. apply (two_causes _ Q) in C. unfold RConf in C. unfold TxConf, ToldConf. pose proof (known_parts (cut f)). tauto.
  - intros [C|C]; [now apply tx_conflict|]. apply (two_causes _ Q). pose proof (known_whole (cut f)). unfold ToldConf in C. unfold RConf. tauto.
Qed.
(** Every violation and every gap is in a class; Safe is in none. *)
Theorem classes_all f : NoPush (cut f) -> Known_ f ->
  (UFinalI.FViol f \/ UFinalI.FGap f -> DesyncConflict f \/ IntegrityConflict f \/ EvidenceGap f) /\ (UFinalI.FSafe f -> ~ DesyncConflict f /\ ~ IntegrityConflict f /\ ~ EvidenceGap f).
Proof.
  intros Q Dc. pose proof (kinds_all f Q Dc) as K. unfold UFinalI.FViol, UFinalI.FGap, UFinalI.FSafe, DesyncConflict, IntegrityConflict, EvidenceGap, OpenAt. split; [|tauto]. intros [[V C]|(V & _ & D)]; [|tauto]. apply K in C. tauto.
Qed.
(** The first two are violations of v0.2; a gap says nothing on them. *)
Theorem classes_viol f : NoPush (cut f) -> DesyncConflict f \/ IntegrityConflict f -> UFinalI.FViol f.
Proof.
  intros Q [[V C]|[V C]]; (split; [exact V|]); [now apply tx_conflict|]. apply (two_causes _ Q). pose proof (known_whole (cut f)). unfold ToldConf in C. unfold RConf. tauto.
Qed.
Theorem classes_free f : DesyncConflict f -> EvidenceGap f \/ IntegrityConflict f -> DesyncConflict f /\ UFinalI.FConf f.
Proof. intros [V C] _. split; [now split|now apply tx_conflict]. Qed.

(** ** Where the gateway makes representations *)
Section System.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
Local Abbreviation Shape := (TRMake.Shape jobs site able).
Local Abbreviation Reached := (TRMake.Reached jobs site able).
Local Abbreviation Realizes := (TRMake.Realizes jobs site able).
Local Abbreviation done_conv := (TRMake.done_conv jobs site).
Theorem tx_is known e seal : Shape e -> (TxConf (see_ jobs site known e seal) <-> exists g, In g (x_given e) /\ (~ matched e g \/ (known = true /\ ~ SameKind (done_conv e g)))).
Proof.
  intros Sh. unfold TxConf. change (cut (see_ jobs site known e seal)) with (both jobs site known e). split.
  - intros [[C|[C|[C|C]]]|[C|[C|[C|C]]]].
    + apply (assoc_is _ _ _ P known _ Sh) in C as (g & I & N). eauto.
    + destruct (no_orphan _ _ _ P known _ Sh C).
    + destruct (dup_wrong _ _ _ known _ Sh C) as (g & I & N). eauto.
    + destruct (mis_wrong _ _ known _ C) as (g & I & N). eauto.
    + destruct C as (y & i & x & a & Y & F & X & S & E & N). destruct (relay_in _ _ _ P known _ Sh _ _ _ Y F X S) as (g & I & -> & -> & ->). cbn [rv wv] in E, N. rewrite v1_hrv in E. destruct known; [|discriminate E]. injection E as <-. exists g. split; [exact I|]. right. split; [reflexivity|exact N].
    + destruct (hop_conflict (see_ jobs site known e seal) C) as [C'|C']; [destruct (hop_a_clean _ _ _ _ Sh C')|destruct (hop_b_clean _ _ _ P known _ Sh C')].
    + destruct (C (hop_b_bound _ _ _ P known _ Sh)).
    + discriminate C.
  - intros (g & I & [N|[-> N]]); [left; left; apply (assoc_is _ _ _ P known _ Sh); eauto|]. right. left. destruct (in_relay jobs site able P true _ Sh _ I) as (Y & F & X).
    exists (Wr (gv_to g, 0) (Some (gv_to g)) (h1rsp (gv_out g))), (0, gv_from g), (Rd (gv_from g) (Some (gv_from g)) (Some (0, gv_from g)) (hrv jobs site true e (gv_from g))), (cv_in (done_conv e g)).
    split; [exact Y|]. split; [exact F|]. split; [exact X|]. split; [reflexivity|]. split; [cbn [rv]; now rewrite v1_hrv|exact N].
Qed.
(** The transaction conflicts are the Desyncs, neither more nor fewer. *)
Theorem desync_exact e seal : Reached e -> (DesyncConflict (see jobs site e seal) <-> Desync Realizes e).
Proof.
  intros (h & R). pose proof (shape_of _ _ _ _ _ R) as Sh. rewrite (desync_is _ _ _ P _ _ R), (sync_is _ _ _ P _ _ R). unfold DesyncConflict. unfold see. rewrite (tx_is true _ _ Sh). split.
  - intros (_ & g & I & [N|[_ N]]) S; [exact (N (proj1 (S _ I)))|exact (N (proj2 (S _ I)))].
  - intros N. split; [exact (valid_k _ _ _ P true _ Sh seal)|].
    destruct (Forall_Exists_dec (fun g => matched e g /\ SameKind (done_conv e g)) (fun g => ltac:(unfold matched, SameKind; destruct (nth_error (x_sent e) (gv_from g)) as [k|]; [destruct (Nat.eq_dec k (gv_to g)) as [->|D]; [|right; intros [X _]; congruence]|right; intros [X _]; discriminate X]; assert (K : {vrole (cv_in (done_conv e g)) = vrole (cv_out (done_conv e g))} + {vrole (cv_in (done_conv e g)) <> vrole (cv_out (done_conv e g))}) by decide equality; destruct K; [now left|right; tauto])) (x_given e)) as [F|F].
    + exfalso. apply N. intros g I. rewrite Forall_forall in F. auto.
    + apply Exists_exists in F as (g & I & M). exists g. split; [exact I|]. assert (K : {vrole (cv_in (done_conv e g)) = vrole (cv_out (done_conv e g))} + {vrole (cv_in (done_conv e g)) <> vrole (cv_out (done_conv e g))}) by decide equality. destruct K as [K|K]; [left; intros X; apply M; now split|right; now split].
Qed.
Theorem desync_dark e seal : Reached e -> (DesyncConflict (dim jobs site e seal) -> Desync Realizes e) /\ (Desync Realizes e -> (forall g, In g (x_given e) -> SameKind (done_conv e g)) -> DesyncConflict (dim jobs site e seal)).
Proof.
  intros R0. pose proof R0 as (h & R). pose proof (shape_of _ _ _ _ _ R) as Sh. unfold DesyncConflict, dim. rewrite (tx_is false _ _ Sh). split.
  - intros (_ & g & I & [N|[X _]]); [|discriminate X]. apply (desync_is _ _ _ P _ _ R). rewrite (sync_is _ _ _ P _ _ R). intros S. exact (N (proj1 (S _ I))).
  - intros D K. split; [exact (valid_k _ _ _ P false _ Sh seal)|]. apply (desync_exact _ seal R0) in D as [_ D]. apply (tx_is true _ _ Sh) in D as (g & I & [N|[_ N]]); [eauto|destruct (N (K _ I))].
Qed.
(** What is told is not right, of any history of the execution. *)
Definition NotRight (e : ex) : Prop := forall h, Realizes e h -> ~ (Representation h /\ FieldSemantics h).
Lemma not_right_by e g : In g (x_given e) -> ~ (DescribesIt (done_conv e g) /\ KeepsSense (done_conv e g)) -> NotRight e.
Proof. intros I N h R [Rp Fs]. apply N. assert (J : In (done_conv e g) (convs h)) by (rewrite (says_convs _ _ _ _ _ R); now apply in_map). split; [exact (Rp _ J)|exact (Fs _ J)]. Qed.
Lemma firm_wrong v : KeepsSense v -> ~ Firm (cv_in v) (cv_out v).
Proof.
  intros K (q & x & y & N1 & N2 & N3 & H & Ex & Ey & D & N). destruct (K q N1 x y H Ex Ey D) as [X|X]; [exact (N X)|]. destruct (cv_op v), q; cbn in X; try contradiction. apply N3. now rewrite X.
Qed.
(** A right length is never refused ([TRMakeJudge.length_right]), and the
    kind of the message has no part in that. *)
Lemma length_told v f g c m st : vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> vc (cv_out v) = Some c -> (cv_head v = true <-> m = Response.s_HEAD) -> DescribesIt v -> KeepsSense v -> judged v f g c m st = UConvR3.COK.
Proof.
  destruct v as [i k hd o a b]. intros Ef Eg Ec Hd D K. cbn [cv_in cv_out cv_head] in *. set (a' := V1 (vrole b) (vm a) (vt a) (vf a) (vc a) (vtr a)).
  apply (length_right (Conv i k hd o a' b) f g c Ef Eg Ec m st Hd). apply faithful_split. split; [reflexivity|]. split; [|exact D]. intros q N x y. destruct q; try congruence; exact (K _ N x y).
Qed.
Lemma head_is q : is_head q = true <-> req_method q = Response.s_HEAD.
Proof. unfold is_head. apply bytes_eqb_eq. Qed.
Lemma told_wrong known e seal : Shape e -> ToldConf (see_ jobs site known e seal) -> exists g, In g (x_given e) /\ ~ (DescribesIt (done_conv e g) /\ KeepsSense (done_conv e g)).
Proof.
  intros Sh. unfold ToldConf. change (cut (see_ jobs site known e seal)) with (both jobs site known e). intros [C|[C|[[C N]|[C _]]]].
  - destruct (no_convq _ _ _ P known _ Sh C).
  - destruct C as (y & i & x & a & Y & F & X & S & E & M). destruct (relay_in _ _ _ P known _ Sh _ _ _ Y F X S) as (g & I & -> & -> & ->). cbn [rv wv] in E, M. rewrite v1_hrv in E. destruct known; [|discriminate E]. injection E as <-. exists g. split; [exact I|]. intros [_ K]. exact (firm_wrong _ K M).
  - apply (length_k _ _ _ P known _ Sh) in C as (_ & g & I & L). exists g. split; [exact I|]. intros [D K].
    assert (M : matched e g). { unfold matched. destruct (nth_error (x_sent e) (gv_from g)) as [k|] eqn:Ek; [destruct (Nat.eq_dec k (gv_to g)) as [->|Nk]; [reflexivity|]|]; destruct N; left; apply (assoc_is _ _ _ P known _ Sh); exists g; (split; [exact I|]); unfold matched; congruence. }
    assert (Z : judged (done_conv e g) (rsp_fields (jobr jobs site (from_job e g))) (rsp_fields (gv_out g)) (rsp_body (gv_out g)) (req_method (jobq jobs (gv_to g))) (rsp_status (gv_out g)) = UConvR3.COK).
    { apply length_told; [reflexivity|reflexivity|reflexivity| |exact D|exact K]. cbn [done_conv cv_head]. rewrite head_is. unfold from_job. unfold matched in M. rewrite (nth_error_nth _ _ 0 M). reflexivity. }
    unfold judged in Z. unfold len_of in L. cbn [done_conv cv_op] in Z. rewrite Z in L. discriminate L.
  - destruct C as [C|C]; [destruct (hop_a_clean _ _ _ _ Sh C)|destruct (hop_b_clean _ _ _ P known _ Sh C)].
Qed.
Theorem integrity_sound known e seal : Reached e -> IntegrityConflict (see_ jobs site known e seal) -> NotRight e.
Proof. intros (h & R) [_ C]. pose proof (shape_of _ _ _ _ _ R) as Sh. apply (told_wrong _ _ _ Sh) in C as (g & I & N). exact (not_right_by _ _ I N). Qed.
Lemma known_there known e seal : Shape e -> Known_ (see_ jobs site known e seal).
Proof.
  intros Sh. split.
  - right. intros C. apply hop_conflict in C as [C|C]; [exact (hop_a_clean _ _ _ _ Sh C)|exact (hop_b_clean _ _ _ P known _ Sh C)].
  - destruct (Forall_Exists_dec (matched e) (fun g => ltac:(unfold matched; destruct (nth_error (x_sent e) (gv_from g)) as [k|]; [destruct (Nat.eq_dec k (gv_to g)) as [->|D]; [now left|right; congruence]|right; discriminate])) (x_given e)) as [F|F].
    + right. rewrite Forall_forall in F. intros [C|[C|[C|C]]].
      * apply (assoc_is _ _ _ P known _ Sh) in C as (g & I & N). exact (N (F _ I)).
      * exact (no_orphan _ _ _ P known _ Sh C).
      * destruct (dup_wrong _ _ _ known _ Sh C) as (g & I & N). exact (N (F _ I)).
      * destruct (mis_wrong _ _ known _ C) as (g & I & N). exact (N (F _ I)).
    + left. left. apply (assoc_is _ _ _ P known _ Sh). apply Exists_exists in F. exact F.
Qed.
(** On this domain a violation or a gap is always in a class. *)
Theorem classes_there known e seal : Shape e -> let f := see_ jobs site known e seal in
  (UFinalI.FViol f \/ UFinalI.FGap f -> DesyncConflict f \/ IntegrityConflict f \/ EvidenceGap f) /\ (UFinalI.FSafe f -> ~ DesyncConflict f /\ ~ IntegrityConflict f /\ ~ EvidenceGap f).
Proof. intros Sh f. exact (classes_all f (pushed_none _ _ _ P known _ Sh) (known_there known e seal Sh)). Qed.
(** What is loose is an error where the gateway is known to relay. *)
Theorem loose_relayed v : cv_op v = Relay_ -> Loose (cv_in v) (cv_out v) -> ~ KeepsSense v.
Proof.
  intros O (q & x & y & Q & H & Ex & Ey & D & N) K. assert (Nk : q <> Kind) by (destruct Q as [->| ->]; discriminate). destruct (K q Nk x y H Ex Ey D) as [X|X]; [exact (N X)|]. rewrite O in X. destruct q; destruct X.
Qed.
(** In step and yet a violation of v0.2: it is not a [DesyncConflict]. *)
Theorem in_step_viol e seal : Reached e -> InStep Realizes e -> UFinalI.FViol (see jobs site e seal) -> ~ DesyncConflict (see jobs site e seal) /\ (IntegrityConflict (see jobs site e seal) \/ EvidenceGap (see jobs site e seal)).
Proof.
  intros R0 (h & R & S) V. pose proof (shape_of _ _ _ _ _ R) as Sh. assert (N : ~ DesyncConflict (see jobs site e seal)) by (intros T; apply (proj1 (desync_exact _ seal R0) T); now exists h).
  split; [exact N|]. destruct (proj1 (classes_there true _ seal Sh) (or_introl V)) as [C|C]; [destruct (N C)|exact C].
Qed.
End System.

(** ** The first domain *)
Theorem first_exact jobs f : forall e, FDom jobs e -> Shows_ e f -> (TxConf f <-> Desync (TRJointHcc.Realizes jobs) e).
Proof.
  intros e D S. rewrite <- (conflicts_desync _ _ _ D S). split; [apply tx_conflict|]. intros C. pose proof S as [E L].
  apply (conflict_wrong _ _ D _ E L) in C. left. right. right. right. rewrite E. exact (proj1 (TRBegun.mis_exactly _ _ (proj1 D)) C).
Qed.

(** ** The executions of before *)
Local Abbreviation J2 := [head_q; get_q].
Theorem recoding_open i : i < 2 -> let f := see J2 shelf (ended_ i (Made in_br) (edit (jobq J2 i) (shelf (jobq J2 i)) (Made in_br) New New)) false in
  UFinalI.FViol f /\ ~ DesyncConflict f /\ ~ IntegrityConflict f /\ EvidenceGap f.
Proof.
  intros L f. destruct (recoding_refused i L) as (R & (h & Rh & G) & V). split; [exact V|]. destruct (in_step_viol _ _ _ proper_shelf _ false R (proj1 (refused_in_step i L)) V) as [N C]. split; [exact N|].
  assert (K : ~ IntegrityConflict f). { intros I. apply (integrity_sound _ _ _ proper_shelf true _ false R I h Rh). destruct G as (_ & _ & T & _). apply transformation_split in T as (_ & A & B). now split. }
  split; [exact K|]. destruct C as [C|C]; [destruct (K C)|exact C].
Qed.
Local Abbreviation R2 := (TRMake.Realizes J2 shelf editor).
Local Abbreviation dim := (TRMakeObs.dim J2 shelf).
Theorem gap_undecided : dim right_e false = dim wrong_e false /\ (~ DesyncConflict (dim right_e false) /\ ~ IntegrityConflict (dim right_e false) /\ EvidenceGap (dim right_e false)) /\
  (exists h, R2 right_e h /\ Sync h /\ Representation h /\ FieldSemantics h) /\ NotRight J2 shelf editor wrong_e.
Proof.
  destruct same_seen as (R & W & _ & (h & Rh & G) & N & _). destruct false_violation as (_ & _ & _ & V & _). pose proof (shape_of _ _ _ _ _ Rh) as Sh. pose proof G as (_ & _ & T & _). apply transformation_split in T as (_ & A & B).
  assert (S : Sync h) by (apply (good_in_step _ _ _ proper_shelf _ _ Rh) in G; tauto).
  split; [vm_compute; reflexivity|]. split; [|split; [now exists h|]].
  - assert (N1 : ~ DesyncConflict (dim right_e false)) by (intros D; apply (proj1 (desync_dark _ _ _ proper_shelf _ false R) D); now exists h). assert (N2 : ~ IntegrityConflict (dim right_e false)) by (intros D; now apply (integrity_sound _ _ _ proper_shelf false _ false R D h Rh)).
    split; [exact N1|]. split; [exact N2|]. destruct (proj1 (classes_there _ _ _ proper_shelf false _ false Sh) (or_introl V)) as [C|[C|C]]; [destruct (N1 C)|destruct (N2 C)|exact C].
  - intros h' Rh' [A' B']. apply (not_right _ _ N (fun _ => True)). exists h'. split; [exact Rh'|]. split; [apply (sync_is _ _ _ proper_shelf _ _ Rh'); intros g [<-|[]]; split; reflexivity|]. split; [exact A'|exact B'|now intros v I].
Qed.
(** Not on record, and out of step all the same: the gap covers nothing. *)
Theorem desync_and_gap : DesyncConflict (dim astray false) /\ EvidenceGap (dim astray false).
Proof.
  assert (R : TRMake.Reached J2 shelf editor astray) by (apply run_crossed; now exists Old, Old). pose proof R as (h & Rh). pose proof (shape_of _ _ _ _ _ Rh) as Sh. split.
  - apply (desync_dark _ _ _ proper_shelf _ false R); [exact (proj1 astray_out)|]. intros g [<-|[]]. reflexivity.
  - split; [exact (valid_k _ _ _ proper_shelf false _ Sh false)|]. left. pose proof (in_relay J2 shelf editor proper_shelf false _ Sh _ (or_introl eq_refl)) as (Y & F & X). do 3 eexists. split; [exact Y|]. split; [exact F|]. split; [exact X|]. split; reflexivity.
Qed.
Definition any_ (_ : request) (_ : response) (_ : op) (_ : response) : Prop := True.
(** The answer to another request, and told with another status. *)
Definition missing : response := mkResponse (1, 1) 404 (rsp_reason (shelf head_q)) up5 [] [].
Lemma cross_any o out : TRMake.Reached J2 shelf any_ (crossed o out).
Proof.
  eexists. unfold crossed.
  eapply (Re_more _ _ _ (Ex [0; 1] 1 1 []) _ (MGive (Give 1 0 o out)) _); [|apply (S_give _ _ _ (Ex [0; 1] 1 1 []) (Give 1 0 o out)); [right; now left|intros []|apply Nat.ltb_lt; reflexivity|exact I]].
  eapply (Re_more _ _ _ (Ex [0; 1] 1 0 []) _ MFetch _); [|apply (S_fetch _ _ _ (Ex [0; 1] 1 0 [])); apply Nat.ltb_lt; reflexivity].
  eapply (Re_more _ _ _ (Ex [0; 1] 0 0 []) _ MServe _); [|apply (S_serve _ _ _ (Ex [0; 1] 0 0 [])); apply Nat.ltb_lt; reflexivity].
  eapply (Re_more _ _ _ (Ex [0] 0 0 []) _ (MSend_ 1) _); [|apply (S_send _ _ _ (Ex [0] 0 0 []) 1); [apply Nat.ltb_lt; reflexivity|intros [E|[]]; discriminate E]].
  eapply (Re_more _ _ _ x_start _ (MSend_ 0) _); [constructor|]. apply (S_send _ _ _ x_start 0); [apply Nat.ltb_lt; reflexivity|intros []].
Qed.
Theorem desync_and_integrity : TRMake.Reached J2 shelf any_ (crossed Relay_ missing) /\ DesyncConflict (see J2 shelf (crossed Relay_ missing) false) /\ IntegrityConflict (see J2 shelf (crossed Relay_ missing) false).
Proof.
  assert (R : TRMake.Reached J2 shelf any_ (crossed Relay_ missing)) by (apply cross_any; exact I). split; [exact R|]. pose proof R as (h & Rh). pose proof (shape_of _ _ _ _ _ Rh) as Sh. split.
  - apply (desync_exact _ _ _ proper_shelf _ false R). now apply crossed_out.
  - split; [exact (valid_k _ _ _ proper_shelf true _ Sh false)|]. right. left. pose proof (in_relay J2 shelf any_ proper_shelf true _ Sh _ (or_introl eq_refl)) as (Y & F & X). do 4 eexists. split; [exact Y|]. split; [exact F|]. split; [exact X|]. split; [reflexivity|]. split; [reflexivity|].
    exists Status. do 2 eexists. repeat (split; [discriminate|]). split; [exact I|]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; discriminate|now intros []].
Qed.
(** An interim answer in place of the final one: out of step, and every
    answer is at its exchange. *)
Definition go_on : response := mkResponse (1, 1) 100 [] [] [] [].
Theorem assoc_not_all : let e := ended_ asks_get Relay_ go_on in TRMake.Reached J2 shelf any_ e /\ DesyncConflict (see J2 shelf e false) /\ ~ UFinalI.FConfA (see J2 shelf e false).
Proof.
  intros e. assert (R : TRMake.Reached J2 shelf any_ e) by (apply run_one; [apply Nat.ltb_lt; reflexivity|exact I]). split; [exact R|]. pose proof R as (h & Rh). pose proof (shape_of _ _ _ _ _ Rh) as Sh. split.
  - split; [exact (valid_k _ _ _ proper_shelf true _ Sh false)|]. apply (tx_is _ _ _ proper_shelf true _ false Sh). eexists. split; [now left|]. right. split; [reflexivity|]. vm_compute. discriminate.
  - intros [C|[C|[C|C]]].
    + apply (assoc_is _ _ _ proper_shelf true _ Sh) in C as (g & [<-|[]] & N). now apply N.
    + exact (no_orphan _ _ _ proper_shelf true _ Sh C).
    + destruct (dup_wrong _ _ _ true _ Sh C) as (g & [<-|[]] & N). now apply N.
    + destruct (mis_wrong _ _ true _ C) as (g & [<-|[]] & N). now apply N.
Qed.
