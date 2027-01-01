(** * FS-V-D, FS95: executions where the grammar decides

    [FSGrammar.ends_split] leaves one place where a wrong grammar would
    change a verdict.  It is a real one:

    - [judge_decides]: [FSHead.head8s], an execution of HF: a HEAD refused
      as a GET, and the header section written.  By the method of the
      request the response is whole and there is no desync; by the method
      that the server had assumed it was given up, and there is one.  The
      grammar is the same, the method is not;
    - [loose_misses]: [FSEndEx.trunc]: three of five octets, and a client
      that has them for whole.  A desync by [FSEnd.by_request]; none if
      whatever was written is whole, and none if no text is held to end
      itself.  What was done alone shows none;
    - [blank_tells]: [FSGrammar.head_len] on the two;
    - [served], [served_run], [three_apart] (FS95-B): a HEAD that is served in
      full, [head8s], and [trunc], told apart by [FSGrammar.by_blank], that
      parses no text.
    The client of [trunc] is not HF's ([FSEndEx.ends_all]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRSync TRSurplusEx QARead QAKeep QARecv QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop TRDesync TRNumber TRStandard TRBind TRBindEx TRCommitEx HXWrite HXReply HSDOne HSDIdle HSDInterp TRNeed HSDHead HSDSent HSDH1 HSDHead2 HSDIdle2 HSDLate HSDClose HSDStrict TRHistRsp FSHead FSEnd FSEndEx FSCandState FSGrammar.
From FvHttp Require HFFlowEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Ltac nums := first [reflexivity | apply Nat.leb_le; vm_compute; reflexivity | apply Nat.ltb_lt; vm_compute; reflexivity].

Lemma bare_deeds t d : put_rsp d = false -> bare t d -> deeds1 t d.
Proof. intros N H. destruct H; try discriminate N; [eapply H_ask|eapply H_asked|eapply H_take|eapply H_then_s|eapply H_read|eapply H_used|eapply H_then_c]; eassumption. Qed.
Lemma put_old J t d : put_by Framed J t d -> effective J (deeds1 t) t d.
Proof. intros H. destruct H; [apply F_rest; [assumption|now apply bare_deeds]|eapply F_sent|eapply F_full|eapply F_shut|eapply F_whole|eapply F_cut]; eassumption. Qed.

Theorem judge_decides : (exists b, XRun cl_should origin_late head8s b) /\ At_close head8s /\ ~ Desync (put_by Framed by_request head8s) /\ Desync (put_by Framed by_server head8s).
Proof.
  split; [exists (replay head8s); exact head8s_xrun|]. destruct head8s_edge as (g & l & s & i & f & s' & I & Fr & K & L).
  assert (Sh : In XsShut head8s) by (vm_compute; tauto). assert (E : Ended_here head8s g) by (exists l, s, i, f, s'; auto).
  split; [split; eauto|]. split; [intros D; exact (head8s_calm (desync_more _ _ (put_old _ _) D))|]. apply given_desync. split; [exact Sh|]. exists g. split; [exact E|]. split; [exact Fr|].
  vm_compute in I. destruct I as [[= <- _ _]|[]]. exists as_get. split.
  - exists (firstn 5 head8), (XsAnswer 0 [g8] false), [XsWrite h8; XsShut; XcArrive h8; XcRead 0 r408h 0 z8 true MSend]. split; [reflexivity|]. split; [now left|vm_compute; reflexivity].
  - change (~ Whole_for as_get (put_of head8s g8)). apply (part_not _ _ smug_t r408c CKeep); [|vm_compute; discriminate]. replace (put_of head8s g8 ++ smug_t) with t408c by (vm_compute; reflexivity). exact t408c_text.
Qed.

Lemma trunc_at : Ended_here trunc g5 /\ In XsShut trunc.
Proof.
  split; [|vm_compute; tauto]. destruct (stops_edge some_t some_r) as (_ & _ & E). destruct E as (g & l & s & i & f & s' & I & _ & K & L); [split; nums|]. cbn in I. destruct I as [[= <- <- <-]|[]]. exists true, false, i, f, s'. split; [now left|auto].
Qed.
Theorem loose_misses : At_close trunc /\ Desync (put_by Framed by_request trunc) /\ ~ Desync (put_by Framed by_sent trunc) /\ ~ Desync (put_by (fun _ => False) by_request trunc) /\ ~ Desync (bare trunc).
Proof.
  destruct trunc_at as [E Sh]. split; [split; eauto|].
  assert (M : ~ Desync (put_by Framed by_sent trunc)) by (intros D; exact (trunc_missed (desync_more _ _ (put_old _ _) D))).
  assert (N : ~ Desync (bare trunc)) by (intros D; exact (M (desync_more _ _ (bare_put _ _ _) D))). split.
  - apply given_desync. split; [exact Sh|]. exists g5. split; [exact E|]. split; [exact g5_framed|]. exists (mkQinst 0 qa ga 0). split; [reflexivity|].
    assert (W : wrote_ trunc = len some_t) by (vm_compute; reflexivity). unfold put_of. rewrite W. apply (part_not _ _ (skipn (len some_t) hello) hello_r CKeep); [|vm_compute; discriminate].
    replace (firstn (len some_t - ri_at g5) (ri_text g5) ++ skipn (len some_t) hello) with hello by (vm_compute; reflexivity). exact hello_text.
  - split; [exact M|]. split; [|exact N]. intros D. apply M. refine (desync_more _ _ _ D). intros d H. destruct H as [d N0 H|g l s I|g l s I [] _|g l s I _ _|g l s I [] _ _ _|g l s I [] _ _ _]; [now apply P_bare|now apply (P_sent _ _ _ _ l s)|].
    cbn in I. destruct I as [[= <- <- <-]|[]]. destruct E as (_ & _ & _ & _ & _ & _ & _ & L). rewrite Nat.min_r by lia. apply (P_whole _ _ _ g5 true false); [now left|exact g5_framed|exact Sh|exact L|exact I].
Qed.
(** ** Three answers, told apart without the grammar (FS95-B) *)
(** [served]: a HEAD is served, the answer is its header section and no more
    was made, and the server shuts. *)
Definition gh : rinst := mkRinst 0 0 head5_r head5_t 0.
Definition served : list xev := [XcStart 0 head_q head_u 0; XcWrite head_u; XsArrive head_u; XsTake 0 (Took head_q) 0 (len head_u) Reading false; XsAnswer 0 [gh] false; XsWrite head5_t; XsShut; XcArrive head5_t; XcRead 0 head5_r 0 (len head5_t) true MSend].
Lemma head5_text : RspOctets rstrict (req_method head_q) head5_t head5_r CKeep.
Proof. eapply octets_by. vm_compute. reflexivity. Qed.
Lemma fine_h : Fine head_q. Proof. apply fine; vm_compute; reflexivity. Qed.
Local Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_h | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity].
Local Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Theorem served_run : exists b, XRun cl2 origin2 served b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by apply XR_here; unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 head_q head_u 0). { side. }
  step (XcWrite head_u). { side. }
  step (XsArrive head_u). { side. }
  step (XsTake 0 (Took head_q) 0 (len head_u) Reading false). { side. }
  step (XsAnswer 0 [gh] false). { match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_answer c d k s head_q head5_r head5_t _ _ _ _ _ _ head5_text _ _ _) end; yes. }
  step (XsWrite head5_t). { plain; [split; [|now left]|]; exists []; vm_compute; reflexivity. }
  step XsShut. { plain; [vm_compute; discriminate|exact I]. }
  step (XcArrive head5_t). { side. }
  step (XcRead 0 head5_r 0 (len head5_t) true MSend).
  { plain.
    - split; [now left|]. exists head_q, [], CKeep. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists head_q, []. split; vm_compute; reflexivity. }
  match goal with R : XRun _ _ ?t ?b |- _ => exists b; exact R end.
Qed.
(** By [by_blank], that asks for the method, the status, the first empty
    line, and no more: the HEAD that was served, the HEAD whose answer
    stopped behind its header section, the answer that was cut off. *)
Theorem three_apart :
  (~ At_close served /\ ~ Desync (put_by Framed by_blank served)) /\
  (At_close head8s /\ ~ Desync (put_by Framed by_blank head8s)) /\
  (At_close trunc /\ Desync (put_by Framed by_blank trunc)).
Proof.
  assert (Same : forall t, Desync (put_by Framed by_blank t) <-> Desync (put_by Framed by_request t)) by (intros t; apply FSPledge.desync_same; intros d; symmetry; apply blank_deeds).
  rewrite !Same. split; [|split].
  - split; [intros (_ & g & l & s & i & f & s' & I & _ & L); vm_compute in I; destruct I as [[= <- _ _]|[]]; apply (Nat.lt_irrefl (wrote_ served)); eapply Nat.lt_le_trans; [exact (proj2 L)|nums]|].
    intros D. assert (Fg : Framed gh) by (exists s_HEAD, CKeep; exact head5_text). apply (desync_more _ _ (put_old _ _)) in D. revert D.
    eapply (single_calm _ _ _ gh (len head5_t)); try exact (deeds_only _); try (vm_compute; reflexivity); [exact Fg|].
    intros (y & Y & N). injection Y as <-. apply N. replace (put_of served gh) with head5_t by (vm_compute; reflexivity). exists head5_r, CKeep. exact head5_text.
  - destruct judge_decides as (_ & A & N & _). auto.
  - destruct loose_misses as (A & D & _). auto.
Qed.
Theorem blank_tells : head_len (put_of head8s g8) = Some (len (put_of head8s g8)) /\ bare_for (B "HEAD") 408 = true /\ head_len (put_of trunc g5) <> Some (len (put_of trunc g5)) /\ bare_for (B "GET") 200 = false.
Proof. repeat split; vm_compute; first [reflexivity|discriminate]. Qed.
