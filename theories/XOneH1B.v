(** * SD-II-T-III-A, T41-T52: HTTP/1.1 byte intervals as instance source and boundary evidence of HCC-X1

    The HTTP/1.1 instance of HCC-X1 ([XOne]): HCC-X1 judges message
    instances, their attribution, views and lifecycle; on HTTP/1.1 it had
    no message boundaries ([docs/sd-ii-t2.md], T2-3).  This file adds them
    as the protocol's own evidence, inside the candidate's judgment, not as
    a second verdict beside it (T41).  It is not a new candidate version.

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
    - the partial take (F224): its interval is nonempty (well-formedness,
      HCC v1's [RResp5.IpOK]); one that starts before the end of an
      earlier complete take of the same reader is a conflict ([Overlap]:
      the reader put the same octets into two messages; HCC v1 judges the
      same record inconsistent through [RHccI.CompatRI]); it is a take of
      the written message it starts with ([srcpre]); an observation with a
      partial take, in either direction, is not finished
      ([partial_not_safe]): what the rest of that message became is not in
      the observation;
    - a relevant component's division of the same bytes ([hcomp]) conflicts
      when one of its parts starts inside a read or holds two reads
      ([CompConflict]): HCC v1's [XViol], kept as an H1 clause;
    - the connection's own 408 (F223, HCC v1's [RResolve.Resolves0],
      [StatOK], [FinalOK]): a response the server wrote for no exchange,
      the last it wrote, a 408 with the connection closed after it, taken
      by the client as its last take, for the first exchange the server
      never read, which the client wrote, every earlier exchange with its
      final response, is resolved ([Res408]).  F228: the exception is
      for the attribution alone: the client's view of the 408 must agree
      with the server's ([hok], content, fields, delimitation, close), the
      take must be the only take of those octets, and its exchange must be
      one the client wrote, so that removing the take ([strip]) removes
      only its misattribution ([res408_view]); the observation is then
      consistent if it is consistent without that take.  Nothing else lets a
      response written for no exchange be taken for one
      ([conn_misattr_viol]).  A connection-level response the client never
      took is excused once the client saw the connection close ([hclose]).

    Everything else is HCC-X1's: [Misattr], [Changed], [Dup],
    [Unwritten], [Unmatched], [Orphan], [ExtraFinal], [EndConflict].

    Views (F225): the components of HCC-X1's own view
    ([XOneView.view1]: role, method or status, target, fields, content,
    trailer fields, compared as [XOneView.vok1] compares them, the target
    by identity only when both are determined, [SFinal.tok_u]), each
    possibly unknown, with the HTTP/1.1 delimitation evidence beside them:
    a request's content start, the method a response answers, a
    response's delimitation and close flag ([hok_v1]). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFUri RCore5 RHop4 RField5 RResp5 XOneView XOne XOneDec.
From FvHttp Require H1Joint SMCore SLHist SFinal SNTarget H1Ser.
Import ListNotations.

Local Notation span := (nat * nat)%type.

(** ** Views *)
Definition qok1 (a b : qview) : Prop :=
  agree eq (qm a) (qm b) /\ agree SFinal.tok_u (qt a) (qt b) /\ agree fsame (qf a) (qf b) /\
  agree eq (qc a) (qc b) /\ agree fsame (qtr a) (qtr b) /\ agree eq (qs a) (qs b).

Record hv := HV { h1k : option role1; h1m : option bytes; h1t : option tview; h1f : option (list field);
  h1c : option bytes; h1tr : option (list field);
  h1st : option nat; h1me : option bytes; h1bd : option bnd; h1cl : option bool }.

Definition hok (a b : hv) : Prop :=
  agree eq (h1k a) (h1k b) /\ agree eq (h1m a) (h1m b) /\ agree SFinal.tok_u (h1t a) (h1t b) /\
  agree fsame (h1f a) (h1f b) /\ agree eq (h1c a) (h1c b) /\ agree fsame (h1tr a) (h1tr b) /\
  agree eq (h1st a) (h1st b) /\ agree eq (h1me a) (h1me b) /\ agree eq (h1bd a) (h1bd b) /\ agree eq (h1cl a) (h1cl b).

(** The HCC-X1 view inside, when the role is known. *)
Definition v1of (a : hv) : option view1 :=
  match h1k a with Some k => Some (V1 k (h1m a) (h1t a) (h1f a) (h1c a) (h1tr a)) | None => None end.

Theorem hok_v1 a b x y : v1of a = Some x -> v1of b = Some y ->
  (hok a b <-> vok1 x y /\ agree eq (h1st a) (h1st b) /\ agree eq (h1me a) (h1me b) /\ agree eq (h1bd a) (h1bd b) /\ agree eq (h1cl a) (h1cl b)).
Proof.
  unfold v1of. destruct (h1k a) as [ka|] eqn:Ka; [|discriminate]. destruct (h1k b) as [kb|] eqn:Kb; [|discriminate].
  intros E F. injection E as <-. injection F as <-. unfold hok, vok1. rewrite Ka, Kb. cbn. split.
  - intros (K & M & T & Fl & C & Tr & R). split; [|exact R]. split; [exact (K _ _ eq_refl eq_refl)|split; [exact M|split; [exact T|split; [exact Fl|split; [exact C|exact Tr]]]]].
  - intros ((K & M & T & Fl & C & Tr) & R). split; [intros u v U V; injection U as <-; injection V as <-; exact K|].
    split; [exact M|split; [exact T|split; [exact Fl|split; [exact C|split; [exact Tr|exact R]]]]].
Qed.

Definition hfull (a : hv) : Prop :=
  h1k a <> None /\ h1m a <> None /\ h1f a <> None /\ h1c a <> None /\ h1tr a <> None /\
  (h1k a = Some QReq -> (exists t x, h1t a = Some t /\ tcls t = SNTarget.TIdent /\ tid t = Some x) /\ h1st a <> None) /\
  (h1k a <> Some QReq -> h1bd a <> None /\ h1cl a <> None).

(** The method a response of an exchange answers ([MethFull]); a
    connection-level response has none. *)
Definition hmeth (a : hv) : Prop := h1k a <> Some QReq -> h1me a <> None.
Definition hfinal (a : hv) : bool := match h1k a with Some QFinal => true | _ => false end.

Definition hfullb (a : hv) : bool :=
  is_some (h1k a) && is_some (h1m a) && is_some (h1f a) && is_some (h1c a) && is_some (h1tr a) &&
  match h1k a with
  | Some QReq => match h1t a with Some t => tident t | None => false end && is_some (h1st a)
  | _ => is_some (h1bd a) && is_some (h1cl a)
  end.

Lemma is_some_ok {A} (x : option A) : is_some x = true -> x <> None.
Proof. destruct x; [discriminate|discriminate 1]. Qed.

Lemma hfullb_ok a : hfullb a = true -> hfull a.
Proof.
  unfold hfullb, hfull. intros H. rewrite !andb_true_iff in H. destruct H as (((((K & M) & F) & C) & Tr) & R).
  split; [exact (is_some_ok _ K)|split; [exact (is_some_ok _ M)|split; [exact (is_some_ok _ F)|split; [exact (is_some_ok _ C)|split; [exact (is_some_ok _ Tr)|]]]]].
  destruct (h1k a) as [[| |]|] eqn:Ek.
  - apply andb_true_iff in R as (T & S). split; [intros _|intros E; exfalso; apply E; reflexivity].
    split; [|exact (is_some_ok _ S)].
    destruct (h1t a) as [t|]; [|discriminate T]. unfold tident in T.
    destruct (tcls t) eqn:Kt; try discriminate T. destruct (tid t) as [i|] eqn:It; [|discriminate T]. exists t, i. auto.
  - apply andb_true_iff in R as (B & L). split; [intros E; discriminate E|intros _; split; apply is_some_ok; assumption].
  - apply andb_true_iff in R as (B & L). split; [intros E; discriminate E|intros _; split; apply is_some_ok; assumption].
  - apply andb_true_iff in R as (B & L). split; [intros E; discriminate E|intros _; split; apply is_some_ok; assumption].
Qed.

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
Proof.
  split; [intros x y E F; congruence|split; [intros x y E F; congruence|split; [intros x y E F; rewrite E in F; injection F as <-; apply SFinal.tok_u_of_eq; reflexivity|]]].
  split; [intros x y E F; rewrite E in F; injection F as <-; apply fsame_refl'|split; [intros x y E F; congruence|split]].
  - intros x y E F. rewrite E in F. injection F as <-. apply fsame_refl'.
  - repeat split; intros x y E F; congruence.
Qed.

(** HCC v1's views inside: a request view has no response evidence; a
    response view has no fields, content or trailer fields (unknown). *)
Definition role_of (x : RResp5.role) : role1 := match x with Interim => QInterim | Final => QFinal end.
Definition HQ (v : qview) : hv := HV (Some QReq) (qm v) (qt v) (qf v) (qc v) (qtr v) (qs v) None None None.
Definition HR (v : rview) : hv :=
  HV (option_map role_of (rrole v)) (option_map H1Ser.dec (RResp5.rs v)) None None None None None (rmeth v) (rbnd v) (rclose v).

Lemma hok_HQ a b : hok (HQ a) (HQ b) -> qok1 a b.
Proof. intros (_ & M & T & F & C & Tr & S & _). exact (conj M (conj T (conj F (conj C (conj Tr S))))). Qed.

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
(** The partial take's interval is nonempty (HCC v1's [RResp5.IpOK]). *)
Definition PartOK (b : bdir) : Prop := forall p, bp b = Some p -> fst (bsp p) < snd (bsp p).
Definition BSeq (b : bdir) : Prop := Seq (map bsp (bw b)) /\ Seq (map bsp (br b)) /\ PartOK b.

(** A partial take starting before an earlier complete take ends. *)
Definition Overlap (b : bdir) : Prop := exists p x, bp b = Some p /\ In x (br b) /\ fst (bsp p) < snd (bsp x).

Record hobs := HObs { hq : bdir; hr : bdir; hcomp : list (list span); hcq : list (nat * st); hcr : list (nat * st);
  hsq : list (nat * st); hsr : list (nat * st); hpc : origin; hps : origin; hclose : bool }.

Definition xone (o : hobs) : @obs hv := Obs (xdir (hq o)) (xdir (hr o)) (hcq o) (hcr o) (hsq o) (hsr o) (hpc o) (hps o).

Definition HWF (o : hobs) : Prop := WF (xone o) /\ BSeq (hq o) /\ BSeq (hr o).
Definition HConflict0 (o : hobs) : Prop :=
  Conflict hok hfinal (xone o) \/ Boundary (hq o) \/ Boundary (hr o) \/ Overlap (hq o) \/ Overlap (hr o) \/ CompConflict (hq o) (hcomp o).

(** The connection's own 408 resolving exchange [k] (F223). *)
Definition s408 : bytes := H1Ser.dec 408.
Definition Res408 (o : hobs) (k : nat) : Prop :=
  exists pre z prew y,
    br (hr o) = pre ++ [z] /\ bp (hr o) = None /\ bkey z = Some k /\
    bw (hr o) = prew ++ [y] /\ bkey y = None /\ bsp y = bsp z /\
    h1m (bval y) = Some s408 /\ (h1m (bval z) = None \/ h1m (bval z) = Some s408) /\ h1cl (bval y) = Some true /\
    hok (bval y) (bval z) /\ (forall x, In x pre -> bsp x <> bsp z) /\ (exists x, In x (bw (hq o)) /\ bkey x = Some k) /\
    brc (hq o) = true /\ bp (hq o) = None /\ length (br (hq o)) = k /\ k < length (bw (hq o)) /\
    (forall x, In x pre -> bkey x <> Some k) /\
    (forall j, j < k -> exists x, In x pre /\ bkey x = Some j /\ hfinal (bval x) = true).

Definition strip (o : hobs) : hobs :=
  HObs (hq o) (BDir (bw (hr o)) (removelast (br (hr o))) (bp (hr o)) (bwc (hr o)) (brc (hr o)))
       (hcomp o) (hcq o) (hcr o) (hsq o) (hsr o) (hpc o) (hps o) (hclose o).

Definition HConflict (o : hobs) : Prop := HConflict0 o /\ forall k, Res408 o k -> HConflict0 (strip o).

(** Requests: every written instance taken, its exchange aborted, or
    resolved by the connection's 408. *)
Definition TakenQ (o : hobs) : Prop :=
  let d := xdir (hq o) in
  forall y, In y (w d) -> (exists x, In x (r d) /\ rs x = Some (wi y)) \/
    (exists k, wk y = Some k /\ (lookup (hcq o) k = Some Aborted \/ lookup (hsq o) k = Some Aborted \/ Res408 o k)).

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
  (forall k, In k ks -> (In k rd /\ Closed (sq e) [k] /\ Closed (sr e) [k]) \/ (~ In k rd /\ (lookup (cq e) k = Some Aborted \/ Res408 o k))) /\
  TakenQ o /\ TakenR o /\
  (forall k, lookup (cr e) k = Some Ended -> exists x, In x (r (rsp e)) /\ rk x = Some k /\ hfinal (rv x) = true) /\
  bp (hq o) = None /\ bp (hr o) = None.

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

(** A partial take in either direction: not safe (F224). *)
Theorem partial_not_safe o : bp (hq o) <> None \/ bp (hr o) <> None -> ~ HSafe o.
Proof. intros [N|N] (_ & _ & _ & _ & F); apply N; apply F. Qed.

Lemma strip_hq o : hq (strip o) = hq o.
Proof. reflexivity. Qed.

Lemma strip_rqs o : rqs (xone (strip o)) = rqs (xone o).
Proof. reflexivity. Qed.

(** What the resolution keeps: every take but the client's last, which
    is a take of a written instance. *)
Lemma boundary_strip o k : Res408 o k -> Boundary (hr o) -> Boundary (hr (strip o)).
Proof.
  intros (pre & z & prew & y & Er & _ & _ & Ew & _ & Sy & _) (T & [(x & X & N)|(p & P & N)]).
  - split; [exact T|left]. cbn. rewrite Er in X |- *. rewrite removelast_last. apply in_app_or in X as [X|[<-|[]]]; [exists x; auto|].
    exfalso. apply N. rewrite Ew, map_app. apply in_or_app. right. left. exact Sy.
  - split; [exact T|right]. exists p. split; [exact P|exact N].
Qed.

Lemma conflict0_strip o : HConflict0 o -> (forall k, Res408 o k -> HConflict0 (strip o)) -> HConflict o.
Proof. intros C S. split; assumption. Qed.

(** Conflicts the resolution cannot touch. *)
Theorem req_viol o : HWF o -> DirConflict hok (rqs (xone o)) -> HViol o.
Proof. intros W C. split; [exact W|split; [left; left; exact C|intros k _; left; left; exact C]]. Qed.

Theorem boundary_viol o : HWF o -> Boundary (hq o) \/ Boundary (hr o) -> HViol o.
Proof.
  intros W [B|B]; (split; [exact W|split]).
  - right. left. exact B.
  - intros k _. right. left. exact B.
  - right. right. left. exact B.
  - intros k R. right. right. left. exact (boundary_strip o k R B).
Qed.

Theorem comp_viol o : HWF o -> CompConflict (hq o) (hcomp o) -> HViol o.
Proof. intros W C. split; [exact W|split; [right; right; right; right; right; exact C|intros k _; right; right; right; right; right; exact C]]. Qed.

Theorem overlap_viol o : HWF o -> Overlap (hq o) -> HViol o.
Proof. intros W C. split; [exact W|split; [right; right; right; left; exact C|intros k _; right; right; right; left; exact C]]. Qed.

(** The resolution makes an observation consistent only when it is
    consistent without the resolved take. *)
Theorem res408_consistent o k : Res408 o k -> ~ HConflict0 (strip o) -> ~ HConflict o.
Proof. intros R N (_ & S). exact (N (S k R)). Qed.

(** F228: a resolved take agrees with the written 408 in every known
    component; a take whose view conflicts with it is never resolved. *)
Theorem res408_view o k : Res408 o k ->
  exists pre z prew y, br (hr o) = pre ++ [z] /\ bw (hr o) = prew ++ [y] /\ hok (bval y) (bval z).
Proof. intros (pre & z & prew & y & Er & _ & _ & Ew & _ & _ & _ & _ & _ & O & _). exists pre, z, prew, y. auto. Qed.

(** No other response written for no exchange may be taken for one. *)
Theorem conn_misattr_viol o : HWF o -> Misattr (rsp (xone o)) -> (forall k, ~ Res408 o k) -> HViol o.
Proof. intros W M N. split; [exact W|split; [left; right; left; left; exact M|intros k R; destruct (N k R)]]. Qed.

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
Lemma hfinished_of o : Finished hfinal (xone o) -> bp (hq o) = None -> bp (hr o) = None -> HFinished o.
Proof.
  intros (A & B & C & D & E & F) Pq Pr. refine (conj A (conj B (conj _ (conj _ (conj _ (conj F (conj Pq Pr))))))).
  - intros k K. destruct (C k K) as [X|(X & Y)]; [left; exact X|right; split; [exact X|left; exact Y]].
  - intros y Y. destruct (D y Y) as [T|(k & K & [T|T])]; [left; exact T|right; exists k; split; [exact K|left; exact T]|right; exists k; split; [exact K|right; left; exact T]].
  - intros y Y. destruct (E y Y) as [T|T]; [left; exact T|right; left; exact T].
Qed.

Theorem hsafe_of o : WF (xone o) -> ~ Conflict hok hfinal (xone o) -> Evidence hfull (xone o) -> MethFull o -> HFinished o ->
  BSeq (hq o) -> BSeq (hr o) -> ~ Boundary (hq o) -> ~ Boundary (hr o) -> ~ Overlap (hq o) -> ~ Overlap (hr o) ->
  ~ CompConflict (hq o) (hcomp o) -> HSafe o.
Proof.
  intros W C E M F Bq Br Nq Nr Oq Or Nc. split; [exact (conj W (conj Bq Br))|split; [|exact (conj E (conj M F))]].
  intros ([X|[X|[X|[X|[X|X]]]]] & _); auto.
Qed.

Theorem hsafe_of_safe o : Safe hok hfull hfinal (xone o) -> MethFull o -> bp (hq o) = None -> bp (hr o) = None ->
  BSeq (hq o) -> BSeq (hr o) -> ~ Boundary (hq o) -> ~ Boundary (hr o) -> ~ CompConflict (hq o) (hcomp o) -> HSafe o.
Proof.
  intros (W & C & E & F) M Pq Pr Bq Br Nq Nr Nc. apply hsafe_of; try assumption.
  - exact (hfinished_of o F Pq Pr).
  - intros (p & x & P & _). congruence.
  - intros (p & x & P & _). congruence.
Qed.
