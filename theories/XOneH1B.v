(** * SD-II-T-III-A, T41-T52: HTTP/1.1 byte intervals as instance source and boundary evidence of HCC-X1

    HCC-X1 ([XOne]) judges message instances, their attribution, views
    and lifecycle; on HTTP/1.1 it had no message boundaries
    ([docs/sd-ii-t2.md], T2-3).  This file adds them as the protocol's own
    evidence, inside the candidate's judgment, not as a second verdict
    beside it (T41):

    - every written message and every take carries its byte interval on
      the connection ([bw], [br]); the reader's last take may be partial
      ([bp]);
    - an instance is identified by its position in the writer's output,
      [(0, j)], and the delivery evidence of a take is the written
      instance whose interval is the take's interval ([srcof], T42): on
      HTTP/1.1 the bytes are the only evidence of which message was taken;
    - the boundary clause [Boundary] (H1-specific, T43): with the writer's
      record complete, a complete take whose interval is no written
      message's interval, or a partial take that does not start at a
      written message's start and stop inside it, is a violation; with
      the writer's record not known to be complete it is not
      ([boundary_needs_record]);
    - a relevant component's division of the same bytes ([hcomp]) conflicts
      when one of its parts starts inside a read or holds two reads
      ([CompConflict]): HCC v1's [XViol], kept as an H1 clause;
    - the partial take is a take of the written message it starts with
      ([srcpre]); its view has no complete content, so an observation
      with a partial take is never complete (an early response: a gap,
      not a violation, T47); a connection-level
      response the reader never took is excused once the reader saw the
      connection close ([hclose], the 408 case, T51).

    Everything else is HCC-X1's: [Misattr], [Changed], [Dup],
    [Unwritten], [Unmatched], [Orphan], [ExtraFinal], [EndConflict].  The
    views are HCC v1's request and response views, the target compared by
    identity only when both are determined ([SFinal.tok_u], as HCC-X0
    and HCC-X1). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFUri RHop4 RField5 RResp5 XOne XOneDec.
From FvHttp Require H1Joint SMCore SLHist SFinal SNTarget XOneView RCore5.
Import ListNotations.

Local Notation span := (nat * nat)%type.

(** ** Views *)
Definition qok1 (a b : qview) : Prop :=
  agree eq (qm a) (qm b) /\ agree SFinal.tok_u (qt a) (qt b) /\ agree fsame (qf a) (qf b) /\
  agree eq (qc a) (qc b) /\ agree fsame (qtr a) (qtr b) /\ agree eq (qs a) (qs b).

Inductive hv := HQ (v : qview) | HR (v : rview).

Definition hok (a b : hv) : Prop :=
  match a, b with HQ x, HQ y => qok1 x y | HR x, HR y => rokc x y | _, _ => False end.
(** A response view is full without its request's method (a
    connection-level response has none, HCC v1's [lfull]); a response of
    an exchange must also carry the method ([MethFull]). *)
Definition lfull1 (x : rview) : Prop := RResp5.rs x <> None /\ rrole x <> None /\ rbnd x <> None /\ rclose x <> None.
Definition hfull (a : hv) : Prop := match a with HQ x => qfull x | HR x => lfull1 x end.
Definition hmeth (a : hv) : Prop := match a with HR x => rmeth x <> None | HQ _ => True end.

Definition qfullb (a : qview) : bool :=
  XOneView.is_some (qm a) && match qt a with Some t => XOneView.tident t | None => false end &&
  XOneView.is_some (qf a) && XOneView.is_some (qc a) && XOneView.is_some (qtr a) && XOneView.is_some (qs a).
Definition hfullb (a : hv) : bool :=
  match a with
  | HQ x => qfullb x
  | HR x => XOneView.is_some (RResp5.rs x) && XOneView.is_some (rrole x) && XOneView.is_some (rbnd x) && XOneView.is_some (rclose x)
  end.

Lemma is_some_ok {A} (x : option A) : XOneView.is_some x = true -> x <> None.
Proof. destruct x; [discriminate|discriminate 1]. Qed.

Lemma hfullb_ok a : hfullb a = true -> hfull a.
Proof.
  destruct a as [x|x]; cbn; unfold qfullb; intros H; rewrite !andb_true_iff in H.
  - destruct H as (((((M & T) & F) & C) & R) & S).
    split; [exact (is_some_ok _ M)|split; [|repeat split; apply is_some_ok; assumption]].
    destruct (qt x) as [t|]; [|discriminate T]. unfold XOneView.tident in T.
    destruct (RCore5.tcls t) eqn:K; try discriminate T. destruct (RCore5.tid t) as [i|] eqn:I; [|discriminate T]. exists t, i. auto.
  - destruct H as (((S & R) & B) & C). repeat split; apply is_some_ok; assumption.
Qed.
Definition hfinal (a : hv) : bool := match a with HR x => match rrole x with Some Final => true | _ => false end | HQ _ => false end.

Lemma fsame_refl' fs : fsame fs fs.
Proof. exact (XOneView.fsame_refl fs). Qed.

Lemma qok1_refl a : qok1 a a.
Proof.
  split; [intros x y E F; congruence|split; [intros x y E F; rewrite E in F; injection F as <-; apply SFinal.tok_u_of_eq; reflexivity|]].
  split; [intros x y E F; rewrite E in F; injection F as <-; apply fsame_refl'|split; [intros x y E F; congruence|split]].
  - intros x y E F. rewrite E in F. injection F as <-. apply fsame_refl'.
  - intros x y E F. congruence.
Qed.

Lemma hok_refl a : hok a a.
Proof. destruct a; [apply qok1_refl|apply rokc_refl]. Qed.

(** ** Directions with byte intervals *)
Record bdir := BDir { bw : list (span * option nat * hv); br : list (span * option nat * hv); bp : option (span * option nat * hv); bwc : bool; brc : bool }.

Definition bsp (x : span * option nat * hv) : span := fst (fst x).
Definition bkey (x : span * option nat * hv) : option nat := snd (fst x).
Definition bval (x : span * option nat * hv) : hv := snd x.

Definition span_eqb (a b : span) : bool := Nat.eqb (fst a) (fst b) && Nat.eqb (snd a) (snd b).
Lemma span_eqb_ok a b : span_eqb a b = true <-> a = b.
Proof. destruct a, b. unfold span_eqb. cbn. rewrite andb_true_iff, !Nat.eqb_eq. split; [intros (-> & ->); reflexivity|intros E; injection E as -> ->; auto]. Qed.

(** The delivery evidence of a take: the written message with its bytes. *)
Definition srcof (l : list (span * option nat * hv)) (s : span) : option iid :=
  match find (fun p => span_eqb (bsp (snd p)) s) (indexed l) with Some p => Some (0, fst p) | None => None end.

(** A partial take: the written message starting where it starts and
    ending at or after where it stops. *)
Definition srcpre (l : list (span * option nat * hv)) (s : span) : option iid :=
  match find (fun p => Nat.eqb (fst (bsp (snd p))) (fst s) && Nat.leb (snd s) (snd (bsp (snd p)))) (indexed l) with
  | Some p => Some (0, fst p) | None => None end.

Definition xdir (b : bdir) : @dir hv :=
  Dir (map (fun p => Wr (0, fst p) (bkey (snd p)) (bval (snd p))) (indexed (bw b)))
      (map (fun p => Rd (fst p) (bkey (snd p)) (srcof (bw b) (bsp (snd p))) (bval (snd p))) (indexed (br b)) ++
       match bp b with Some x => [Rd (length (br b)) (bkey x) (srcpre (bw b) (bsp x)) (bval x)] | None => [] end)
      (bwc b) (brc b).

(** The boundary clause. *)
Definition Boundary (b : bdir) : Prop :=
  bwc b = true /\
  ((exists x, In x (br b) /\ ~ In (bsp x) (map bsp (bw b))) \/
   (exists p, bp b = Some p /\ ~ exists y, In y (bw b) /\ fst (bsp y) = fst (bsp p) /\ snd (bsp p) <= snd (bsp y))).

(** A relevant component's division against the reads. *)
Definition CompConflict (b : bdir) (xs : list (list span)) : Prop :=
  exists c, In c xs /\ (SLHist.StartInside c (map bsp (br b)) \/ SLHist.TwoInOne c (map bsp (br b))).

(** Each record a sequential use of the connection (HCC v1's [ObsWF]). *)
Definition Seq (l : list span) : Prop := H1Joint.Excl l /\ SMCore.NonEmptyReads l.
Definition BSeq (b : bdir) : Prop := Seq (map bsp (bw b)) /\ Seq (map bsp (br b)).

Record hobs := HObs { hq : bdir; hr : bdir; hcomp : list (list span); hcq : list (nat * st); hcr : list (nat * st);
  hsq : list (nat * st); hsr : list (nat * st); hpc : origin; hps : origin; hclose : bool }.

Definition xone (o : hobs) : @obs hv := Obs (xdir (hq o)) (xdir (hr o)) (hcq o) (hcr o) (hsq o) (hsr o) (hpc o) (hps o).

Definition HWF (o : hobs) : Prop := WF (xone o) /\ BSeq (hq o) /\ BSeq (hr o).
Definition HConflict (o : hobs) : Prop := Conflict hok hfinal (xone o) \/ Boundary (hq o) \/ Boundary (hr o) \/ CompConflict (hq o) (hcomp o).

(** Responses: every written instance taken, its exchange aborted, or a
    connection-level instance after the reader saw the connection close. *)
Definition TakenR (o : hobs) : Prop :=
  let d := xdir (hr o) in
  forall y, In y (w d) -> (exists x, In x (r d) /\ rs x = Some (wi y)) \/
    (exists k, wk y = Some k /\ (lookup (hsr o) k = Some Aborted \/ lookup (hcr o) k = Some Aborted)) \/
    (wk y = None /\ hclose o = true).

Definition HFinished (o : hobs) : Prop :=
  let e := xone o in let ks := wkeys (rqs e) in let rd := rkeys (rqs e) in
  Closed (cq e) ks /\ Closed (cr e) ks /\
  (forall k, In k ks -> (In k rd /\ Closed (sq e) [k] /\ Closed (sr e) [k]) \/ (~ In k rd /\ lookup (cq e) k = Some Aborted)) /\
  Taken (rqs e) (cq e) (sq e) /\ TakenR o /\
  (forall k, lookup (cr e) k = Some Ended -> exists x, In x (r (rsp e)) /\ rk x = Some k /\ hfinal (rv x) = true) /\
  bp (hr o) = None.

Definition MethFull (o : hobs) : Prop :=
  (forall y, In y (w (rsp (xone o))) -> wk y <> None -> hmeth (wv y)) /\
  (forall x, In x (r (rsp (xone o))) -> rk x <> None -> hmeth (rv x)).

Definition HComplete (o : hobs) : Prop := Evidence hfull (xone o) /\ MethFull o /\ HFinished o.

Definition HSafe (o : hobs) := HWF o /\ ~ HConflict o /\ HComplete o.
Definition HViol (o : hobs) := HWF o /\ HConflict o.
Definition HGap (o : hobs) := HWF o /\ ~ HConflict o /\ ~ HComplete o.
Definition HIll (o : hobs) := ~ HWF o.

Theorem hverdicts_disjoint o :
  ~ (HSafe o /\ HViol o) /\ ~ (HSafe o /\ HGap o) /\ ~ (HSafe o /\ HIll o) /\
  ~ (HViol o /\ HGap o) /\ ~ (HViol o /\ HIll o) /\ ~ (HGap o /\ HIll o).
Proof. unfold HSafe, HViol, HGap, HIll. tauto. Qed.

(** Every HCC-X1 conflict on the H1 observation is a violation, and so is
    every boundary or component conflict. *)
Theorem x1_viol o : HWF o -> Conflict hok hfinal (xone o) -> HViol o.
Proof. intros W C. split; [exact W|left; exact C]. Qed.

Theorem boundary_viol o : HWF o -> Boundary (hq o) \/ Boundary (hr o) -> HViol o.
Proof. intros W [B|B]; split; [exact W|right; left; exact B|exact W|right; right; left; exact B]. Qed.

(** Without the writer's complete record, a take with no matching
    written interval is not a boundary violation (F215, F220). *)
Theorem boundary_needs_record b : bwc b = false -> ~ Boundary b.
Proof. intros E (T & _). congruence. Qed.

Lemma keyed_xdir b : (forall x, In x (bw b) -> bkey x <> None) -> (forall x, In x (br b) -> bkey x <> None) ->
  (forall x, bp b = Some x -> bkey x <> None) -> Keyed (xdir b).
Proof.
  intros A B C. split.
  - intros y Y. unfold xdir in Y. cbn [w] in Y. apply in_map_iff in Y as ([n z] & <- & Y). cbn [wk fst snd]. exact (A _ (indexed_in _ _ _ Y)).
  - intros x X. unfold xdir in X. cbn [r] in X. apply in_app_or in X as [X|X].
    + apply in_map_iff in X as ([n z] & <- & X). cbn [rk fst snd]. exact (B _ (indexed_in _ _ _ X)).
    + destruct (bp b) as [z|] eqn:E; [|destruct X]. destruct X as [<-|[]]. cbn [rk]. exact (C z eq_refl).
Qed.

(** ** The delivery evidence *)
Lemma find_indexed_some (l : list (span * option nat * hv)) s n y :
  find (fun p => span_eqb (bsp (snd p)) s) (indexed l) = Some (n, y) -> nth_error l n = Some y /\ bsp y = s.
Proof.
  intros F. apply find_some in F as (I & E). cbn in E. apply span_eqb_ok in E. split; [exact (indexed_nth _ _ _ I)|exact E].
Qed.

Lemma srcof_some l s i : srcof l s = Some i -> exists n y, i = (0, n) /\ nth_error l n = Some y /\ bsp y = s.
Proof.
  unfold srcof. destruct (find _ (indexed l)) as [[n y]|] eqn:F; [|discriminate]. intros E. injection E as <-.
  destruct (find_indexed_some l s n y F) as (N & B). exists n, y. auto.
Qed.

Lemma combine_seq_of_nth {A} (l : list A) b n a : nth_error l n = Some a -> In (b + n, a) (combine (seq b (length l)) l).
Proof.
  revert b n. induction l as [|c l IH]; intros b n N; [destruct n; discriminate|]. destruct n as [|n]; cbn in N |- *.
  - injection N as ->. left. f_equal. lia.
  - right. replace (b + S n) with (S b + n) by lia. exact (IH (S b) n N).
Qed.

Lemma indexed_of_nth {A} (l : list A) n a : nth_error l n = Some a -> In (n, a) (indexed l).
Proof. intros N. exact (combine_seq_of_nth l 0 n a N). Qed.

Lemma srcof_none l s : srcof l s = None -> ~ In s (map bsp l).
Proof.
  unfold srcof. destruct (find _ (indexed l)) as [[n y]|] eqn:F; [discriminate|]. intros _ I.
  apply in_map_iff in I as (y & E & I). apply In_nth_error in I as (n & N).
  pose proof (find_none _ _ F _ (indexed_of_nth l n y N)) as X. cbn in X. rewrite E, (proj2 (span_eqb_ok s s) eq_refl) in X. discriminate X.
Qed.

(** ** Safe by X1 plus the H1 clauses *)
Lemma hfinished_of o : Finished hfinal (xone o) -> bp (hr o) = None -> HFinished o.
Proof.
  intros (A & B & C & D & E & F) P. refine (conj A (conj B (conj C (conj D (conj _ (conj F P)))))).
  intros y Y. destruct (E y Y) as [T|T]; [left; exact T|right; left; exact T].
Qed.

Theorem hsafe_of o : WF (xone o) -> ~ Conflict hok hfinal (xone o) -> Evidence hfull (xone o) -> MethFull o -> HFinished o ->
  BSeq (hq o) -> BSeq (hr o) -> ~ Boundary (hq o) -> ~ Boundary (hr o) -> ~ CompConflict (hq o) (hcomp o) -> HSafe o.
Proof. intros W C E M F Bq Br Nq Nr Nc. split; [exact (conj W (conj Bq Br))|split; [intros [X|[X|[X|X]]]; auto|exact (conj E (conj M F))]]. Qed.

Theorem hsafe_of_safe o : Safe hok hfull hfinal (xone o) -> MethFull o -> bp (hr o) = None ->
  BSeq (hq o) -> BSeq (hr o) -> ~ Boundary (hq o) -> ~ Boundary (hr o) -> ~ CompConflict (hq o) (hcomp o) -> HSafe o.
Proof.
  intros (W & C & E & F) M P. apply hsafe_of; try assumption. exact (hfinished_of o F P).
Qed.
