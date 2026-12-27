(** * HS494–HS495: the end-of-connection flag, taken from each side

    F215: HS490 gives both components' response views the same [rend],
    an outside boolean, so "the two sides agree that the connection ends
    here" holds by the parameter and not by the run.  SD-II's frozen
    reading of [RResp5]'s [rclose] (the answer to HS's F215 question) is:

    - the responder's value is its own end decision on its last response
      ([RResp5.EndWF]: [rend = true] and [last_resp]), that is, the
      responder announced a close or reuse is forbidden, not that the
      transport connection has ended;
    - the reader's value is its own reading of whether the connection
      ends after that response, with no [EndWF] constraint;
    - agreement on one connection comes only from [RResp5.rokc]'s
      [RHop4.agree eq], so it has to be proved, not assumed.

    This file takes each side's value from its own state.  HF records the
    responder's decision in [HFServerConn.s_write] ([WLast] once the last
    response is written and the connection is to close, [WShut]/[WGone]
    once it is gone) and the reader's in [HFClientConn.c_mode]
    ([MClosed] once the client has taken the connection to be over).
    Neither side's number is read off the other's state.

    The runs then separate: on the HS-V-B witnesses and on
    [HFMultiEx.idle_crosses] the two values coincide, and on HS274's run
    ([HSIdle.lax_crossing_run]) they differ — the server wrote the 408
    with [CClose] while the client archived the smuggled 200 with
    [CKeep].  So on that run the two response views cannot satisfy
    [RResp5.rokc] whatever intervals they carry ([cross_rclose_viol]):
    a second, independent reason for the [Viol] of HS479. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RHop4 RResp5 HSRview
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSFixed HSProjEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The two sides' own flags *)

Definition wclose (w : wmode) : bool :=
  match w with WOpen | WSwitched => false | WLast | WShut | WGone => true end.

Definition gclose (m : cmode) : bool :=
  match m with MClosed => true | MSend | MQuiet | MSwitched => false end.

(** HS494: the responder's value for the response at position [last] of
    group [i] — its end decision, and only on its last group. *)
Definition said_rclose (s : sconn) (i : nat) (last : bool) : bool :=
  wclose (s_write s) && last && Nat.eqb (s_done s) (S i).

(** HS495: the reader's value — its own reading, and only on the last
    response it archived (nothing was archived after request [i]). *)
Definition got_rclose (k : cconn) (i : nat) (last : bool) : bool :=
  gclose (c_mode k) && last && forallb (fun e => Nat.leb (fst e) i) (c_got k).

(** The shape [RResp5.EndWF] asks of the responder's value: true exactly
    when its end decision holds and the response is the last one. *)
Theorem said_endwf_shape m s i l r :
  rclose (rv_of m (said_rclose s i l) true r) = Some true <->
  (wclose (s_write s) = true /\ l = true /\ s_done s = S i).
Proof.
  unfold rv_of, said_rclose. cbn [rclose].
  split.
  - intros E. injection E as E. rewrite andb_true_r in E.
    apply andb_true_iff in E as (E1 & E2). apply andb_true_iff in E1 as (E3 & E4).
    split; [exact E3|]. split; [exact E4|]. exact (proj1 (Nat.eqb_eq _ _) E2).
  - intros (E1 & E2 & E3). rewrite E1, E2, (proj2 (Nat.eqb_eq _ _) E3).
    cbn [andb]. reflexivity.
Qed.

(** An open connection: neither side says it ends here. *)
Theorem open_said_false s i l : s_write s = WOpen -> said_rclose s i l = false.
Proof. intros E. unfold said_rclose. rewrite E. cbn [wclose andb]. reflexivity. Qed.

Theorem reading_got_false k i l : reads k -> got_rclose k i l = false.
Proof.
  intros [E|E]; unfold got_rclose; rewrite E; cbn [gclose andb]; reflexivity.
Qed.

(** ** When the two values agree, the views agree on [rclose] *)

Theorem rclose_same m b l r : rokc (rv_of m b l r) (rv_of m b l r).
Proof. exact (rokc_refl _). Qed.

Theorem rclose_diff m b b' r : b <> b' -> ~ rokc (rv_of m b true r) (rv_of m b' true r).
Proof.
  intros Ne (_ & _ & _ & _ & A).
  pose proof (A (b && true) (b' && true) eq_refl eq_refl) as E.
  rewrite !andb_true_r in E. exact (Ne E).
Qed.

(** The normal case: the server has not closed and the client is still
    reading, so both sides' values are [false] and agree. *)
Theorem normal_end_agree k s i l : s_write s = WOpen -> reads k ->
  said_rclose s i l = got_rclose k i l.
Proof.
  intros Ew Rd. rewrite (open_said_false s i l Ew), (reading_got_false k i l Rd). reflexivity.
Qed.

(** ** The runs *)

Theorem one_end_agree : said_rclose one_done_s 0 true = false /\ got_rclose one_done_k 0 true = false.
Proof. split; reflexivity. Qed.

Theorem two_end_agree : forall i l, said_rclose two_s i l = false /\ got_rclose two_k i l = false.
Proof.
  intros i l. split.
  - exact (open_said_false two_s i l eq_refl).
  - exact (reading_got_false two_k i l (or_introl eq_refl)).
Qed.

(** The idle 408: the server wrote it with [CClose] and the client read
    the connection as over, so both sides say the connection ends. *)
Theorem idle_end_agree : exists k s (m : bytes),
  Steady cl2 origin_idle (k, s) /\ s_log s = [Idled m] /\ s_said s = [[r408]] /\ c_got k = [(0, r408)] /\
  said_rclose s 0 true = true /\ got_rclose k 0 true = true /\
  said_rclose s 0 true = got_rclose k 0 true.
Proof.
  destruct idle_crosses as (k & s & m & Sy & _ & Elog & _ & Esaid & _ & Ew & _ & _ & _ & Egot & Em & _).
  exists k, s, m. split; [exact Sy|]. split; [exact Elog|]. split; [exact Esaid|]. split; [exact Egot|].
  assert (Ed : s_done s = 1).
  { pose proof (said_done _ _ (proj1 (proj2 (conn_ends _ _ _ _ (steady_run _ _ _ Sy))))) as Ls.
    rewrite Esaid in Ls. cbn [length] in Ls. exact (eq_sym Ls). }
  assert (Es : said_rclose s 0 true = true).
  { unfold said_rclose. rewrite Ew, Ed. cbn [wclose andb Nat.eqb]. reflexivity. }
  assert (Eg : got_rclose k 0 true = true)
    by (unfold got_rclose; rewrite Em, Egot; reflexivity).
  split; [exact Es|]. split; [exact Eg|]. rewrite Es, Eg. reflexivity.
Qed.

(** HS274: the two sides differ. *)
Theorem cross_end_differ : exists m,
  JRun cl_lax origin_late jfresh (km5, sm4 m) /\
  said_rclose (sm4 m) 0 true = true /\ got_rclose km5 0 true = false.
Proof.
  destruct lax_crossing_run as (m & R). exists m.
  split; [exact R|]. split; reflexivity.
Qed.

(** So on that run no pair of response views built from the two sides'
    own end flags can satisfy [RResp5.rokc], whatever else they carry. *)
Theorem cross_rclose_viol : exists m,
  JRun cl_lax origin_late jfresh (km5, sm4 m) /\
  forall mth r, ~ rokc (rv_of mth (said_rclose (sm4 m) 0 true) true r)
                       (rv_of mth (got_rclose km5 0 true) true r).
Proof.
  destruct cross_end_differ as (m & R & Es & Eg). exists m. split; [exact R|].
  intros mth r. rewrite Es, Eg. exact (rclose_diff mth true false r ltac:(discriminate)).
Qed.
