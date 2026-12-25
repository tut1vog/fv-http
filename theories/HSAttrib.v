(** * HS-IV-L B: three propositions about where a recorded response came from

    HS-O44c lets a server answer a connection it never got a request on
    ([HFSeq.entry]'s [Idled] constructor, the connection's own 408).  The
    client files that response under its own first request.  The frozen
    proposition [HSParse.StrictAttrib] matches [c_sent] against [s_said] at
    the same index, and a connection-level response sits at an index like
    any other, so it does not notice.  The cross review asked for three
    propositions, published separately:

    - [HSParse.StrictAttrib]: the frozen same-index correspondence (HS236).
    - [RequestAttrib]: the response came from a **request-level** record of
      the server's own log (HS237).
    - [ExceptionAttrib]: the same, with the connection's own record allowed
      as a named exception (HS238).

    The answers here are: [StrictAttrib] YES and it does **not** see the
    crossing (it holds on HF's idle witness); [RequestAttrib] **NO** in
    general, with that witness as the machine-checked counterexample, and
    YES on runs where the server never refused and never idled;
    [ExceptionAttrib] YES wherever the strict one holds.  Nothing was
    removed, relabelled or strengthened to get there. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Lemma sent_as_refl r : SentAs r r.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply fs_sim_refl|]. exists []. symmetry. apply app_nil_r.
Qed.

(** ** HS235: how many records of each kind a connection can have

    A log is request-level records, one per request the client sent, and
    at most one record of the connection's own — which is the last one, and
    the server has halted there. *)
Theorem log_bounds c d k s : JRun c d jfresh (k, s) ->
  (forall i a, nth_error (s_log s) i = Some a -> asked a = true -> i < length (c_sent k)) /\
  (forall i a, nth_error (s_log s) i = Some a -> asked a = false ->
     (exists m, a = Idled m) /\ S i = length (s_log s) /\ s_mode s = Halted) /\
  length (s_log s) <= S (length (c_sent k)).
Proof.
  intros R. destruct (conn_log_split _ _ _ _ R) as (l & o & El & Fl & Ll & Eo).
  split; [intros i a Ea Aa; exact (conn_asked _ _ _ _ _ _ R Ea Aa)|].
  assert (Lo : length o <= 1) by (destruct Eo as [->|(m & -> & _)]; cbn [length]; lia).
  split.
  - intros i a Ea Aa.
    destruct (Nat.lt_ge_cases i (length l)) as [Li|Li].
    + exfalso. rewrite El, nth_error_app1 in Ea by exact Li.
      rewrite Forall_forall in Fl. rewrite (Fl a (nth_error_In _ _ Ea)) in Aa. discriminate Aa.
    + rewrite El, nth_error_app2 in Ea by exact Li.
      destruct Eo as [->|(m & -> & Hm)]; [destruct (i - length l); discriminate Ea|].
      destruct (i - length l) as [|n] eqn:En; [|destruct n; discriminate Ea].
      injection Ea as <-. split; [exists m; reflexivity|].
      rewrite El, length_app. cbn [length]. split; [lia|exact Hm].
  - rewrite El, length_app. lia.
Qed.

(** ** HS237: the response came from a request-level record *)
Definition RequestAttrib (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' ->
    exists q r a, nth_error (c_sent k) i = Some q /\ nth_error (s_log s) i = Some a /\ asked a = true /\
      RespDecided s i r /\ SentAs r r'.

(** ** HS238: the same, with the connection's own record as a named exception *)
Definition ExceptionAttrib (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' ->
    exists q r a, nth_error (c_sent k) i = Some q /\ nth_error (s_log s) i = Some a /\
      RespDecided s i r /\ SentAs r r' /\
      (asked a = true \/ (exists m, a = Idled m /\ S i = length (s_log s) /\ s_mode s = Halted)).

(** A recorded response always has a log record at its own index: the
    client's index is below [s_done], and the log is at least that long. *)
Lemma resp_read_entry c d k s i r : JRun c d jfresh (k, s) -> RespDecided s i r ->
  exists a, nth_error (s_log s) i = Some a.
Proof.
  intros R (ws & Ews & _). destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  assert (Li : i < length (s_said s)) by (apply nth_error_Some; congruence).
  rewrite (said_done _ _ R2) in Li.
  pose proof (si_done _ _ (run_inv _ _ _ (fresh_inv d) R2)) as Ld.
  destruct (nth_error (s_log s) i) as [a|] eqn:Ea; [exists a; reflexivity|].
  exfalso. apply nth_error_None in Ea. lia.
Qed.

(** ** The two positive answers *)

(** Where the server neither refused nor idled, every record is a request
    the client itself sent: [RequestAttrib] holds, and no exception is
    needed. *)
Theorem request_attrib_no_refusal c d k s : JRun c d jfresh (k, s) -> NoRefusal s -> RequestAttrib k s.
Proof.
  intros R N i r' I0.
  destruct (strict_attrib_no_refusal _ _ _ _ R N i r' I0) as (q & r & Eq & Dc & Sa).
  destruct (resp_read_entry _ _ _ _ _ _ R Dc) as (a & Ea).
  destruct (N i a Ea) as (q0 & ->).
  exists q, r, (Took q0). split; [exact Eq|]. split; [exact Ea|]. split; [reflexivity|].
  split; [exact Dc|exact Sa].
Qed.

(** Wherever the frozen proposition holds, so does the one with the named
    exception: a record that is not request-level is the connection's own,
    it is the last one, and the server has halted. *)
Theorem exception_attrib_head c d k s : Steady c d (k, s) -> HeadKnown k s -> ExceptionAttrib k s.
Proof.
  intros Sy Hk i r' I0. pose proof (steady_run _ _ _ Sy) as R.
  destruct (strict_attrib_head _ _ _ _ Sy Hk i r' I0) as (q & r & Eq & Dc & Sa).
  destruct (resp_read_entry _ _ _ _ _ _ R Dc) as (a & Ea).
  destruct (log_bounds _ _ _ _ R) as (_ & Bi & _).
  exists q, r, a. split; [exact Eq|]. split; [exact Ea|]. split; [exact Dc|]. split; [exact Sa|].
  destruct (asked a) eqn:Aa; [left; reflexivity|].
  right. destruct (Bi i a Ea Aa) as ((m & ->) & Hl & Hm). exists m. split; [reflexivity|]. split; [exact Hl|exact Hm].
Qed.

Theorem exception_attrib_no_refusal c d k s : JRun c d jfresh (k, s) -> NoRefusal s -> ExceptionAttrib k s.
Proof.
  intros R N i r' I0. destruct (request_attrib_no_refusal _ _ _ _ R N i r' I0) as (q & r & a & Eq & Ea & Aa & Dc & Sa).
  exists q, r, a. split; [exact Eq|]. split; [exact Ea|]. split; [exact Dc|]. split; [exact Sa|left; exact Aa].
Qed.

(** ** The negative answer

    HF's idle witness ([HFMultiEx.idle_crosses]: a server that got no
    request at all answers the connection with a 408, and the client files
    it under its own first request) is a reachable [HFMulti.Steady] state
    with [HFMulti.Framings].  The frozen proposition holds there, so it
    does not see the crossing; [RequestAttrib] fails there. *)
Theorem request_attrib_fails :
  exists c d k s, Steady c d (k, s) /\ Framings k s /\ StrictAttrib k s /\ ExceptionAttrib k s /\ ~ RequestAttrib k s.
Proof.
  destruct idle_crosses as (k & s & m & Sy & Fr & Lg & _ & Sd & _ & _ & Sn & _ & _ & Cg & _).
  assert (Ig : RespRead k 0 r408) by (unfold RespRead; rewrite Cg; left; reflexivity).
  assert (Dc : RespDecided s 0 r408) by (exists [r408]; rewrite Sd; split; [reflexivity|left; reflexivity]).
  assert (Ea : nth_error (s_log s) 0 = Some (Idled m)) by (rewrite Lg; reflexivity).
  assert (St : StrictAttrib k s).
  { intros i r' I0. unfold RespRead in I0. rewrite Cg in I0. destruct I0 as [E|[]].
    injection E as <- <-. exists gq, r408. rewrite Sn. split; [reflexivity|].
    split; [exact Dc|apply sent_as_refl]. }
  assert (Ex : ExceptionAttrib k s).
  { intros i r' I0. unfold RespRead in I0. rewrite Cg in I0. destruct I0 as [E|[]].
    injection E as <- <-. exists gq, r408, (Idled m). rewrite Sn. split; [reflexivity|].
    split; [exact Ea|]. split; [exact Dc|]. split; [apply sent_as_refl|].
    right. exists m. split; [reflexivity|].
    destruct (log_bounds _ _ _ _ (steady_run _ _ _ Sy)) as (_ & Bi & _).
    destruct (Bi 0 (Idled m) Ea eq_refl) as (_ & Hl & Hm).
    split; [exact Hl|exact Hm]. }
  exists cl2, origin_idle, k, s. split; [exact Sy|]. split; [exact Fr|]. split; [exact St|].
  split; [exact Ex|].
  intros H. destruct (H 0 r408 Ig) as (q & r & a & _ & Ea' & Aa & _).
  rewrite Ea in Ea'. injection Ea' as <-. discriminate Aa.
Qed.

(** ** HS234: [JRun] still does not give [HFMulti.Steady]

    Re-judged on HS-O44's definitions, and the answer has not changed: the
    witness is a run where the server decided a response group before the
    client sent anything ([HSRefuse.done_can_pass_sent], whose statement is
    unchanged and which HF now proves from its new [ref_run]).  Nothing in
    this file assumes [Steady] of an arbitrary run. *)
Corollary jrun_not_steady : exists c d k s, JRun c d jfresh (k, s) /\ ~ Steady c d (k, s).
Proof.
  destruct done_can_pass_sent as (c & d & k & s & J & _ & _ & _ & _ & _ & N).
  exists c, d, k, s. split; [exact J|exact N].
Qed.

(** ** HS239: the crossing is not request smuggling

    On the very run where [RequestAttrib] fails, the request direction's
    boundary safety still holds: the SD 1.0 proposition for this
    connection's observation is still a NO ([HSJoint.hs_conn_no], which
    needs only [HFConn.JRun]).  So a response recorded under a request the
    server never got is **not**, by itself, an SD 1.0 request smuggling;
    the response direction is not part of that observation.  What it is,
    and whether SD-II should call it unsafe, stays open. *)
Corollary idle_no_smuggling :
  exists c d k s, Steady c d (k, s) /\ Framings k s /\ StrictAttrib k s /\ ExceptionAttrib k s /\
    ~ RequestAttrib k s /\ ~ ChainSmuggling (conn_obs k s) 0.
Proof.
  destruct request_attrib_fails as (c & d & k & s & Sy & Fr & St & Ex & Nr).
  exists c, d, k, s. split; [exact Sy|]. split; [exact Fr|]. split; [exact St|].
  split; [exact Ex|]. split; [exact Nr|].
  exact (hs_conn_no _ _ _ _ (steady_run _ _ _ Sy)).
Qed.

(** ** HS240: the three answers in one place *)
Theorem hs_attrib_three c d k s : Steady c d (k, s) -> HeadKnown k s ->
  StrictAttrib k s /\ ExceptionAttrib k s /\ (NoRefusal s -> RequestAttrib k s).
Proof.
  intros Sy Hk. split; [exact (strict_attrib_head _ _ _ _ Sy Hk)|].
  split; [exact (exception_attrib_head _ _ _ _ Sy Hk)|].
  intros N. exact (request_attrib_no_refusal _ _ _ _ (steady_run _ _ _ Sy) N).
Qed.
