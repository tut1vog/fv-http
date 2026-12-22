(** * MT38 (file MTHttpBuf): a buffered back-end connection, exact with its Profile v3 back end

    An implementation of the back-end connection written as servers
    keep their input: a receive queue (bytes sent and not yet delivered,
    [b_pend]), a delivery counter ([b_dlv]), and an input buffer of
    delivered bytes not yet consumed ([b_buf]).  A read runs the parser
    on the buffer and deletes the bytes it consumed from the front of
    the buffer.  The profile [BStep mr] ([PCComp], over
    [CompTrace.Step]) keeps instead the whole wire of committed writes
    and two positions into it ([s_dlv], [s_pos]); its buffer is computed
    ([CompTrace.avail]).  [BBStep] is defined without [BStep],
    [CompTrace.Step], [avail] or [wire].

    The two share the reader [mr] (the parser), as a server and its
    model share the parsing function; what differs is the connection:
    the state types ([bst] against [pst]), the representation of
    undelivered and unconsumed bytes, and the transition rules.

    - [buf_sim]: [BStep mr] simulates [BBStep mr]; [buf_rev_sim]:
      [BBStep mr] simulates [BStep mr]; both through [BRel], which
      relates the buffer and the queue to the wire and the positions
      ([skipn s_pos wire = b_buf ++ b_pend]).
    - [buf_traceeq]: equal port traces, for every reader, in the full
      environment (no restriction: [henv] is [True]).
    - [buf_ctx]: equal observations in every H1 context, alone and behind
      every front end [CFront f] ([MTHttpCompose.traceeqp_ctx]);
      [buf_seceq]: security equivalence in [H1 Q] for every criterion;
      [buf_repr]: the component is in the representable subdomain.
    - [buf_hap_exec]: with HAProxy's parser [hap_full_mr], an alone run
      that commits one request, transferred from the profile run of
      [MTHttpHap.hap_alone_read] by the reverse inclusion.

    Scope.  The HAProxy staged model [PCHapImpl.IStepH] is only shown to
    be over-approximated ([MTHttpHap.hap_over]).  Its reverse inclusion
    is open: it needs every [BStep hap_full_mr] trace to be a trace of
    the staged connection in [IEnv], that is, stage completeness (from a
    buffer on which [hap_full_mr] accepts, the stage calls reach [SFin]
    with the same request; on [MMore] they wait) and the reachability of
    the profile's reads in [IEnv] (no give-up).  docs/mt-v4.md lists it.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd ReqFwdSp INVCore INVEvent PCCore PCComp HapFull
  MTUniverse MTSemantics MTContext MTExpressiveness MTPortTrace MTHttp MTHttpHap MTHttpCompose.
Import ListNotations.

Record bst := BS { b_pend : bytes; b_dlv : nat; b_buf : bytes; b_got : list request; b_closed : bool }.

Definition binit : bst := BS [] 0 [] [] false.

Section Buf.
  Variable mr : rdr.

  Inductive BBStep : bst -> bev -> bst -> Prop :=
  | BBRecv b w : qw_ok w ->
      BBStep b (BRecv w) (BS (b_pend b ++ qw_bytes_sp w) (b_dlv b) (b_buf b) (b_got b) (b_closed b))
  | BBDlv b d : b_dlv b <= d -> d <= b_dlv b + length (b_pend b) ->
      BBStep b (BDlv d) (BS (skipn (d - b_dlv b) (b_pend b)) d (b_buf b ++ firstn (d - b_dlv b) (b_pend b)) (b_got b) (b_closed b))
  | BBAcc b q r c : b_closed b = false -> mr (b_buf b) = MAcc q r c ->
      BBStep b (BRead (b_got b ++ [q]) c)
        (BS (b_pend b) (b_dlv b) (skipn (length (b_buf b) - length r) (b_buf b)) (b_got b ++ [q]) c)
  | BBRej b : b_closed b = false -> mr (b_buf b) = MRej ->
      BBStep b (BRead (b_got b) true) (BS (b_pend b) (b_dlv b) (b_buf b) (b_got b) true)
  | BBMore b : b_closed b = false -> mr (b_buf b) = MMore -> BBStep b (BRead (b_got b) false) b
  | BBClose b : BBStep b BClose (BS (b_pend b) (b_dlv b) (b_buf b) (b_got b) true).

  Definition bufC : HComp := HC bst bev (fun b => b = binit) BBStep (@Some bev) (fun _ => True).
End Buf.

Definition pwire (s : pst) : bytes := wire byte qwrite request qw_bytes_sp s.

Definition BRel (b : bst) (s : pst) : Prop :=
  s_tail _ _ _ s = [] /\ s_fclosed _ _ _ s = false /\ s_pos _ _ _ s <= s_dlv _ _ _ s /\ s_dlv _ _ _ s <= length (pwire s) /\
  b_dlv b = s_dlv _ _ _ s /\ b_got b = s_got _ _ _ s /\ b_closed b = s_bclosed _ _ _ s /\
  skipn (s_pos _ _ _ s) (pwire s) = b_buf b ++ b_pend b /\ length (b_buf b) = s_dlv _ _ _ s - s_pos _ _ _ s.

Lemma brel_avail b s : BRel b s -> avail byte qwrite request qw_bytes_sp s = b_buf b.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & Sk & Ln). unfold avail. fold (pwire s).
  rewrite Sk, <- Ln, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Lemma brel_len b s : BRel b s -> length (pwire s) = s_dlv _ _ _ s + length (b_pend b).
Proof.
  intros (_ & _ & Hp & Hd & _ & _ & _ & Sk & Ln).
  assert (L : length (skipn (s_pos _ _ _ s) (pwire s)) = length (b_buf b ++ b_pend b)) by (rewrite Sk; reflexivity).
  rewrite length_skipn, length_app in L. lia.
Qed.

Lemma pwire_snoc s w : s_tail _ _ _ s = [] ->
  pwire (CompTrace.St byte qwrite request (s_fwd _ _ _ s ++ [w]) (s_tail _ _ _ s) false (s_dlv _ _ _ s) (s_got _ _ _ s)
    (s_pos _ _ _ s) (s_bclosed _ _ _ s)) = pwire s ++ qw_bytes_sp w.
Proof.
  intros T. unfold pwire, wire, carrier. cbn. rewrite T, flat_map_app. cbn. rewrite !app_nil_r. reflexivity.
Qed.

Lemma pwire_keep s fc d g p c :
  pwire (CompTrace.St byte qwrite request (s_fwd _ _ _ s) (s_tail _ _ _ s) fc d g p c) = pwire s.
Proof. reflexivity. Qed.

Lemma brel_init : BRel binit (CompTrace.init byte qwrite request).
Proof. repeat split; cbn; lia. Qed.

(** The step lemmas, one per event. *)
Section Steps.
  Variable mr : rdr.

  Lemma brel_recv b s w : BRel b s -> qw_ok w ->
    BRel (BS (b_pend b ++ qw_bytes_sp w) (b_dlv b) (b_buf b) (b_got b) (b_closed b))
      (CompTrace.St byte qwrite request (s_fwd _ _ _ s ++ [w]) (s_tail _ _ _ s) false (s_dlv _ _ _ s) (s_got _ _ _ s)
        (s_pos _ _ _ s) (s_bclosed _ _ _ s)).
  Proof.
    intros Hr Hw. pose proof Hr as (T & Fc & Hp & Hd & Ed & Eg & Ec & Sk & Ln).
    unfold BRel. cbn [s_tail s_fclosed s_pos s_dlv s_got s_bclosed b_dlv b_got b_closed b_buf b_pend].
    rewrite pwire_snoc by exact T. repeat split; try assumption.
    - rewrite length_app. lia.
    - rewrite skipn_app, Sk. replace (s_pos _ _ _ s - length (pwire s)) with 0 by lia. rewrite skipn_O, app_assoc. reflexivity.
  Qed.

  Lemma brel_dlv b s d : BRel b s -> b_dlv b <= d -> d <= b_dlv b + length (b_pend b) ->
    BRel (BS (skipn (d - b_dlv b) (b_pend b)) d (b_buf b ++ firstn (d - b_dlv b) (b_pend b)) (b_got b) (b_closed b))
      (CompTrace.St byte qwrite request (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) d (s_got _ _ _ s)
        (s_pos _ _ _ s) (s_bclosed _ _ _ s)).
  Proof.
    intros Hr H1 H2. pose proof (brel_len b s Hr) as Lw. pose proof Hr as (T & Fc & Hp & Hd & Ed & Eg & Ec & Sk & Ln).
    unfold BRel. rewrite pwire_keep. cbn [s_tail s_fclosed s_pos s_dlv s_got s_bclosed b_dlv b_got b_closed b_buf b_pend].
    repeat split; try assumption; try lia.
    - rewrite Sk, <- app_assoc, firstn_skipn. reflexivity.
    - rewrite length_app, length_firstn. lia.
  Qed.

  Lemma brel_acc b s q (r : bytes) c : BRel b s ->
    BRel (BS (b_pend b) (b_dlv b) (skipn (length (b_buf b) - length r) (b_buf b)) (b_got b ++ [q]) c)
      (CompTrace.St byte qwrite request (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) (s_dlv _ _ _ s)
        (s_got _ _ _ s ++ [q]) (s_pos _ _ _ s + (length (avail byte qwrite request qw_bytes_sp s) - length r)) c).
  Proof.
    intros Hr. rewrite (brel_avail b s Hr). pose proof Hr as (T & Fc & Hp & Hd & Ed & Eg & Ec & Sk & Ln).
    unfold BRel. rewrite pwire_keep. cbn [s_tail s_fclosed s_pos s_dlv s_got s_bclosed b_dlv b_got b_closed b_buf b_pend].
    repeat split; try assumption; try lia.
    - rewrite Eg. reflexivity.
    - rewrite Nat.add_comm, <- skipn_skipn, Sk, skipn_app.
      replace (length (b_buf b) - length r - length (b_buf b)) with 0 by lia. rewrite skipn_O. reflexivity.
    - rewrite length_skipn. lia.
  Qed.

  Lemma brel_closed b s : BRel b s ->
    BRel (BS (b_pend b) (b_dlv b) (b_buf b) (b_got b) true)
      (CompTrace.St byte qwrite request (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) (s_dlv _ _ _ s)
        (s_got _ _ _ s) (s_pos _ _ _ s) true).
  Proof.
    intros Hr. pose proof Hr as (T & Fc & Hp & Hd & Ed & Eg & Ec & Sk & Ln).
    unfold BRel. rewrite pwire_keep. cbn [s_tail s_fclosed s_pos s_dlv s_got s_bclosed b_dlv b_got b_closed b_buf b_pend].
    repeat split; assumption.
  Qed.
End Steps.

Lemma one_step (S E : Type) (Step : S -> E -> S -> Prop) a e a' : Step a e a' -> StarT S E Step a [e] a'.
Proof. intros St. exact (STStep _ _ _ _ _ _ _ _ St (STRefl _ _ _ _)). Qed.

(** ** The two simulations *)
Section Sims.
  Variable mr : rdr.

  Theorem buf_sim : ObsFwdSim pst bev bst bev bev SInit (BStep mr) (fun b => b = binit) (hstepE (bufC mr))
    (@Some bev) (@Some bev) BRel.
  Proof.
    split.
    - intros b ->. exists (CompTrace.init byte qwrite request). split; [reflexivity|exact brel_init].
    - intros b s e b' _ Hr (St & _). pose proof Hr as (T & Fc & Hp & Hd & Ed & Eg & Ec & Sk & Ln).
      pose proof (brel_avail b s Hr) as Av. pose proof (brel_len b s Hr) as Lw.
      destruct St as [b w Hw|b d H1 H2|b q r c Cl M|b Cl M|b Cl M|b].
      + eexists [_], _. split; [apply one_step, BSRecv; apply SWrite; [exact Hw|exact Fc]|].
        split; [exact (brel_recv b s w Hr Hw)|reflexivity].
      + eexists [_], _. split; [apply one_step, BSDlv; apply SDeliver; [rewrite <- Ed; exact H1|change (d <= length (pwire s)); lia]|].
        split; [exact (brel_dlv b s d Hr H1 H2)|reflexivity].
      + eexists [_], _. split; [apply one_step, BSRead; apply SReadAcc; [rewrite <- Ec; exact Cl|rewrite Av; exact M]|].
        split; [exact (brel_acc b s q r c Hr)|cbn; rewrite Eg; reflexivity].
      + eexists [_], _. split; [apply one_step, BSRead; apply SReadRej; [rewrite <- Ec; exact Cl|rewrite Av; exact M]|].
        split; [exact (brel_closed b s Hr)|cbn; rewrite Eg; reflexivity].
      + eexists [_], _. split; [apply one_step, BSRead; apply SReadMore; [rewrite <- Ec; exact Cl|rewrite Av; exact M]|].
        split; [exact Hr|rewrite <- Eg, <- Ec, Cl; reflexivity].
      + eexists [_], _. split; [apply one_step, BSClose; apply SBClose|].
        split; [exact (brel_closed b s Hr)|reflexivity].
  Qed.

  Theorem buf_rev_sim : ObsFwdSim bst bev pst bev bev (fun b => b = binit) (hstepE (bufC mr)) SInit (BStep mr)
    (@Some bev) (@Some bev) (fun s b => BRel b s).
  Proof.
    split.
    - intros s ->. exists binit. split; [reflexivity|exact brel_init].
    - intros s b e s' _ Hr St. pose proof Hr as (T & Fc & Hp & Hd & Ed & Eg & Ec & Sk & Ln).
      pose proof (brel_avail b s Hr) as Av. pose proof (brel_len b s Hr) as Lw.
      inversion St as [? ? w Sx|? ? d Sx|? ? Sx|? ? Sx]; subst; inversion Sx; subst.
      + eexists [_], _. split; [apply one_step; split; [exact (BBRecv mr b w ltac:(assumption))|exact Logic.I]|].
        split; [exact (brel_recv b s w Hr ltac:(assumption))|reflexivity].
      + assert (Hdw : d <= length (pwire s)) by assumption. assert (Hds : s_dlv _ _ _ s <= d) by assumption.
        assert (G1 : b_dlv b <= d) by lia. assert (G2 : d <= b_dlv b + length (b_pend b)) by lia.
        eexists [_], _. split; [apply one_step; split; [exact (BBDlv mr b d G1 G2)|exact Logic.I]|].
        split; [exact (brel_dlv b s d Hr G1 G2)|reflexivity].
      + match goal with H : mr _ = MAcc ?q ?r ?c |- _ => rename H into M end. rewrite Av in M.
        eexists [_], _. split; [apply one_step; split; [apply BBAcc; [rewrite Ec; assumption|exact M]|exact Logic.I]|].
        split; [exact (brel_acc b s _ _ _ Hr)|cbn; rewrite Eg; reflexivity].
      + match goal with H : mr _ = MRej |- _ => rename H into M end. rewrite Av in M.
        eexists [_], _. split; [apply one_step; split; [apply BBRej; [rewrite Ec; assumption|exact M]|exact Logic.I]|].
        split; [exact (brel_closed b s Hr)|cbn; rewrite Eg; reflexivity].
      + match goal with H : mr _ = MMore |- _ => rename H into M end. rewrite Av in M.
        eexists [_], _. split; [apply one_step; split; [apply BBMore; [rewrite Ec; assumption|exact M]|exact Logic.I]|].
        split; [exact Hr|cbn; rewrite Eg; match goal with H : s_bclosed _ _ _ _ = false |- _ => rewrite H end; reflexivity].
      + eexists [_], _. split; [apply one_step; split; [apply BBClose|exact Logic.I]|].
        split; [exact (brel_closed b s Hr)|reflexivity].
  Qed.

  Theorem buf_traceeq : TraceEqP (bufC mr) mr.
  Proof.
    intros t0. split.
    - exact (conforms_sim bst bev pst bev bev _ _ _ _ _ _ _ buf_sim t0).
    - exact (conforms_sim pst bev bst bev bev _ _ _ _ _ _ _ buf_rev_sim t0).
  Qed.

  Theorem buf_dom : HDom (bufC mr).
  Proof. intros b e b' _ _. exact Logic.I. Qed.

  Theorem buf_ctx C t : ctrace (bufC mr) C t <-> ptrace mr C t.
  Proof. exact (traceeqp_ctx (bufC mr) mr buf_traceeq C t). Qed.

  Theorem buf_seceq Q : SecEq (U := H1 Q) (PS := P3B Q) (bufC mr) mr.
  Proof. exact (proj2 (seceq_iff_traceeqp Q (bufC mr) mr buf_dom) buf_traceeq). Qed.

  Theorem buf_repr Q : InDom (H1X Q) (bufC mr).
  Proof. split; [exact buf_dom|exists mr; exact buf_traceeq]. Qed.
End Sims.

(** ** Non-vacuity with HAProxy's parser *)
Theorem buf_hap_exec : exists t0, AloneTr (bufC hap_full_mr) t0 /\ existsb read1 t0 = true /\
  HasInit (bufC hap_full_mr) /\ HasExec (bufC hap_full_mr).
Proof.
  destruct (hap_alone_read (fun _ => false)) as (t0 & _ & P & K).
  assert (A : AloneTr (bufC hap_full_mr) t0) by (apply (buf_traceeq hap_full_mr); exact (proj1 (palone_iff _ _) P)).
  assert (X : HasExec (bufC hap_full_mr)) by (exists t0; split; [intros ->; discriminate K|exact A]).
  exists t0. split; [exact A|split; [exact K|split; [exact (exec_init _ X)|exact X]]].
Qed.
