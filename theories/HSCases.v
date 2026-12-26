(** * HS-IV-S (fourth batch): HS398 to HS400, the three classes, decided by one predicate

    HS-F170 left three classes of state where the sufficient condition can
    fail inside the frozen domains: a request-level 408, an [Idled]
    entry coinciding with a HEAD, and a 400 refused after the read side
    had closed.  They were listed as three separate questions.

    They are not three questions.  [HSFiled.run_file_strict] closes the
    clause at such an index whenever the head of the response settles the
    whole of [HFDuplex.SentAs], and that happens exactly when the record
    the client keeps has no body -- which is a decidable property of the
    method and the status, and of nothing else.  So the three classes are
    one question asked at three statuses, and the answer is a table.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS398: the predicate that decides

    [HeadDecides] is what [HSFiled.run_file_strict] asks of the method and
    the status: the exchange is not a tunnel, and the record carries no
    body.  Where it holds, the head of the response is the whole of
    [HFDuplex.SentAs] ([HSHeadTail.sentas_of_head]); where it fails, the
    body half is a real obligation and nothing in HS-IV-S discharges it. *)
Definition HeadDecides (m : bytes) (st : nat) : Prop :=
  tunnel m st = false /\ no_body m st = true.

(** A HEAD decides at every status but the one that makes a tunnel of any
    method ([HSHeadTail.head_no_body], [head_not_tunnel]). *)
Theorem decides_head st : st <> 101 -> HeadDecides s_HEAD st.
Proof. intros N. split; [exact (head_not_tunnel st N)|exact (head_no_body st)]. Qed.

(** And at a refusal, a HEAD is the only method that does.  A 4xx is
    neither 1xx, nor 204, nor 304, and it makes no tunnel, so [no_body] is
    exactly "the method is HEAD". *)
Lemma refusal_no_body m st : 200 <= st -> st <> 204 -> st <> 304 ->
  no_body m st = bytes_eqb m s_HEAD.
Proof.
  intros Le N4 N3. unfold no_body.
  assert (E1 : (100 <=? st) && (st <? 200) = false)
    by (apply andb_false_iff; right; apply Nat.ltb_ge; exact Le).
  assert (E4 : (st =? 204) = false) by (apply Nat.eqb_neq; exact N4).
  assert (E3 : (st =? 304) = false) by (apply Nat.eqb_neq; exact N3).
  rewrite E1, E4, E3, !orb_false_r. reflexivity.
Qed.

Lemma refusal_no_tunnel m st : 300 <= st -> tunnel m st = false.
Proof.
  intros Le. unfold tunnel.
  assert (E1 : (st <? 300) = false) by (apply Nat.ltb_ge; exact Le).
  assert (E2 : (st =? 101) = false) by (apply Nat.eqb_neq; lia).
  rewrite E1, E2, andb_false_r. reflexivity.
Qed.

(** 304 is at or above 300 and still carries no body, so it has to be
    taken out: [decides_304] is the statement that every method decides
    there. *)
Theorem refusal_decides_iff m st : 300 <= st -> st <> 304 ->
  (HeadDecides m st <-> m = s_HEAD).
Proof.
  intros Le N3. split.
  - intros (_ & Nb).
    assert (L2 : 200 <= st) by lia.
    assert (N4 : st <> 204) by lia.
    rewrite (refusal_no_body m st L2 N4 N3) in Nb.
    exact (proj1 (bytes_eqb_eq m s_HEAD) Nb).
  - intros ->. apply decides_head. lia.
Qed.

(** ** HS399: the three classes at their three statuses

    The request-level 408, the 400 refused after the read side closed, and
    an [Idled] entry answered at a HEAD's index are the same
    question.  The first two are refusals, so by [refusal_decides_iff] the
    head decides there exactly for a HEAD. *)
Theorem case_408 m : HeadDecides m 408 <-> m = s_HEAD.
Proof. apply refusal_decides_iff; lia. Qed.

Theorem case_400 m : HeadDecides m 400 <-> m = s_HEAD.
Proof. apply refusal_decides_iff; lia. Qed.

(** The [Idled] class is the one that is settled outright: it is the
    class where the entry is framed for a HEAD, and a HEAD decides. *)
Theorem case_idle_head st : st <> 101 -> HeadDecides s_HEAD st.
Proof. exact (decides_head st). Qed.

(** For completeness, the two statuses at which any method decides: a 304
    always, and a 204 for any method that is not a CONNECT. *)
Theorem decides_304 m : HeadDecides m 304.
Proof.
  split; [exact (refusal_no_tunnel m 304 ltac:(lia))|].
  unfold no_body. rewrite Nat.eqb_refl, orb_true_r. reflexivity.
Qed.

Theorem decides_204 m : bytes_eqb m s_CONNECT = false -> HeadDecides m 204.
Proof.
  intros Nc. split.
  - unfold tunnel. rewrite Nc. cbn [andb].
    assert (E : (204 =? 101) = false) by reflexivity. rewrite E. reflexivity.
  - unfold no_body. assert (E : (204 =? 204) = true) by reflexivity.
    rewrite E, orb_true_r. reflexivity.
Qed.

(** ** HS400: the verdict on the three classes

    Where the predicate holds, the clause at that index is discharged at
    the level of runs -- that is [HSFiled.run_file_strict], restated with
    the predicate in place of its two conditions.  Where it fails, this
    development does not discharge it, and HS-IV-R's third batch
    ([HSStrong.strict_without_minvc]) is a reachable state where the
    client has in fact mis-split a refusal's body. *)
Corollary run_file_strict_decides c d k k' s q r r2 rq eof m2 x2 c2 :
  JRun c d jfresh (k, s) -> JRun c d jfresh (k', s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> got_of (c_owner k) (c_got k) = [] ->
  c_owner k < vdone s -> nth_error (vgroups s) (c_owner k) = Some [r] ->
  (forall w dd kk, Wrote (req_method q) (offers_upgrade q) [r] w dd kk -> exists z, c_in k = w ++ z) ->
  Resp rq eof m2 (c_in k) r2 x2 c2 -> HeadDecides m2 (rsp_status r2) ->
  GotInvBut (c_owner k) k s ->
  c_got k' = c_got k ++ [(c_owner k, r2)] -> c_owner k' = c_owner k ->
  StrictAttrib k' s.
Proof.
  intros R R' M Rd Q Eg Lt Nw Hin H2 (Nt & Nb) B Eg' Eo.
  exact (run_file_strict c d k k' s q r r2 rq eof m2 x2 c2 R R' M Rd Q Eg Lt Nw Hin H2 Nt Nb B Eg' Eo).
Qed.

(** The table.  Read it as: at a refusal the head decides for a HEAD and
    for no other method; the [Idled] class is a HEAD class, so it is
    decided; the two classes at a refusal of a method with a body are not,
    and what is missing there is the body half of [HFDuplex.SentAs], not
    anything about framing. *)
Theorem three_classes :
  (forall m, HeadDecides m 408 <-> m = s_HEAD) /\
  (forall m, HeadDecides m 400 <-> m = s_HEAD) /\
  (forall st, st <> 101 -> HeadDecides s_HEAD st) /\
  (forall m st, 300 <= st -> st <> 304 -> m <> s_HEAD -> ~ HeadDecides m st).
Proof.
  split; [exact case_408|]. split; [exact case_400|]. split; [exact decides_head|].
  intros m st Le N3 Ne H. exact (Ne (proj1 (refusal_decides_iff m st Le N3) H)).
Qed.

(** What this batch does not do: it does not say that the two undecided
    classes are reachable inside [HSFixed.DomKeep] with a record filed at
    that index, and it does not close them.  It says that if they are,
    what has to be proved there is the body half, and that the head-only
    argument of HS-IV-R's fifth batch cannot reach it. *)
