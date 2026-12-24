(** * IV201-IV204: a second request on nginx's connection

    [IVNgxCaller] describes one request.  Between two of them nginx runs
    [ngx_http_finalize_connection], [ngx_http_set_keepalive] and
    [ngx_http_create_request], none of which has a contract here.  This
    file does not describe them.  [Reuse] is what a contract of the three
    together would have to give, for a request that ended normally; the
    results are about states so related.  That nginx's reuse of a
    connection is within [Reuse] is an open obligation (IV-O204-1).

    - [keep_handed], [keep_ends] (IV202): a request that nginx decided to
      keep the connection for was handed over; it ended by acceptance, or
      by a bad chunk or by a cut after the decision: the decision alone
      does not make a state one to go on from;
    - [reuse_input] (IV203): with [Reuse], the input of the second request
      is what the connection's octets are after the first one, and what
      was already in the buffer comes first;
    - [two_runs]: so both are runs of the one-request caller, the second
      on the rest of the octets.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife.
Import ListNotations.
Local Open Scope Z_scope.

(** From an accepted request, kept: a zeroed request, a fresh parser, and
    a buffer that holds what the first request left of the octets read.
    The values are those of [IVNgxReqState.Fresh]. *)
Definition Reuse (s s' : cst) : Prop :=
  exists W pos out q0, c_ph s = PEnd (EAcc W pos out) /\ Q.rq_keep (c_rq s) <> 0 /\ Q.Fresh q0 /\ s' = start (skipn (Z.to_nat pos) W) q0.

Section Conn.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.
  Local Abbreviation Step := (CStep C V Call Disp PCall KR).
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).
  Local Abbreviation Run := (CallerRun C V Call Disp PCall KR).
  Local Abbreviation At := (IVNgxCallerRun.At C V Call Disp PCall KR).

  (** ** Which states can be gone on from (IV202) *)
  Lemma keep_step s s' : Step s s' -> (Q.rq_keep (c_rq s) <> 0 -> handed s) -> Q.rq_keep (c_rq s') <> 0 -> handed s'.
  Proof.
    unfold handed. intros X. destruct X; cbn [c_rq c_tr]; intros I N; rewrite ?in_app_iff; try (right; left; reflexivity); try (left; apply I; exact N); apply I; exact N.
  Qed.
  Theorem keep_handed w s : Run w s -> Q.rq_keep (c_rq s) <> 0 -> handed s.
  Proof.
    intros (w1 & q0 & F & St & _). assert (I : Q.rq_keep (c_rq (start w1 q0)) <> 0 -> handed (start w1 q0)) by (cbn; rewrite (Q.fr_keep _ F); lia).
    clear F. induction St as [s|s s1 s2 X _ IH]; [exact I|]. apply IH. exact (keep_step _ _ X I).
  Qed.
  Definition kept_phase (p : phase) : Prop :=
    match p with PLen _ | PChunk _ | PEnd (EAcc _ _ _) | PEnd (EBody _) | PEnd (EEarly _ CutAfter) => True | _ => False end.
  Lemma kept_step s s' : Step s s' -> (Q.rq_keep (c_rq s) <> 0 -> kept_phase (c_ph s)) -> Q.rq_keep (c_rq s') <> 0 -> kept_phase (c_ph s').
  Proof.
    intros X. destruct X; cbn [c_rq c_ph]; intros I N; try exact Logic.I; try (exfalso; exact (I N)).
    - unfold body_of. destruct (_ =? 1); [exact Logic.I|]. destruct (_ <? 0); exact Logic.I.
    - destruct p; try contradiction (I N); try contradiction H; cbn in H; rewrite H; exact Logic.I.
  Qed.
  Theorem keep_ends w s e : Run w s -> c_ph s = PEnd e -> Q.rq_keep (c_rq s) <> 0 ->
    (exists W pos out, e = EAcc W pos out) \/ (exists W, e = EBody W) \/ exists W, e = EEarly W CutAfter.
  Proof.
    intros (w1 & q0 & F & St & _) E N. assert (I : Q.rq_keep (c_rq (start w1 q0)) <> 0 -> kept_phase (c_ph (start w1 q0))) by (cbn; rewrite (Q.fr_keep _ F); lia).
    assert (J : kept_phase (c_ph s)).
    { clear F E. induction St as [s|s s1 s2 X _ IH]; [exact (I N)|]. exact (IH N (kept_step _ _ X I)). }
    rewrite E in J. destruct e as [| | | | | | | |? y]; try contradiction J; eauto. destruct y; try contradiction J; eauto.
  Qed.

  (** ** What the next request reads (IV203) *)
  Lemma star_reads s s' : Star s s' -> exists d, got (c_ph s') = got (c_ph s) ++ d.
  Proof.
    induction 1 as [s|s s1 s2 X _ (d & E)]; [exists []; rewrite app_nil_r; reflexivity|].
    destruct (step_reads _ _ _ _ _ _ _ _ X) as (d1 & E1 & _). exists (d1 ++ d). rewrite E, E1, app_assoc. reflexivity.
  Qed.

  (** Two requests on a connection whose octets are [w]. *)
  Definition Two (w : list Z) (s1 s2 : cst) : Prop :=
    exists w1 q1 s', Q.Fresh q1 /\ Star (start w1 q1) s1 /\ Reuse s1 s' /\ Star s' s2 /\
      exists W pos out d z, c_ph s1 = PEnd (EAcc W pos out) /\ got (c_ph s2) = skipn (Z.to_nat pos) W ++ d /\ w = W ++ d ++ z.

  (** The last clause of [Two] says only that what the second request read
      beyond the first one's buffer are the connection's next octets. *)
  Theorem reuse_input s1 s' s2 W pos out : c_ph s1 = PEnd (EAcc W pos out) -> Reuse s1 s' -> Star s' s2 ->
    exists d, got (c_ph s2) = skipn (Z.to_nat pos) W ++ d.
  Proof.
    intros E (W' & pos' & out' & q0 & E' & _ & _ & ->) St. rewrite E in E'. injection E' as <- <- <-. exact (star_reads _ _ St).
  Qed.

  Theorem two_runs w s1 s2 W pos out : Two w s1 s2 -> c_ph s1 = PEnd (EAcc W pos out) ->
    Run w s1 /\ Run (skipn (Z.to_nat pos) w) s2 /\ 0 < pos <= PL.blen W /\ exists d, got (c_ph s2) = skipn (Z.to_nat pos) W ++ d.
  Proof.
    intros (w1 & q1 & s' & F & St & (W' & pos' & out' & q0 & E' & _ & F0 & ->) & St2 & W2 & pos2 & out2 & d & z & E2 & Eg & Ew) E.
    rewrite E in E', E2. injection E' as <- <- <-. injection E2 as <- <- <-.
    assert (R1 : Run w s1) by (exists w1, q1; split; [exact F|]; split; [exact St|]; exists (d ++ z); rewrite E; exact Ew).
    destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ R1 E) as (hd & bd & lat & z' & EW & _ & _ & Pp & Lp & _).
    assert (B : pos <= PL.blen W) by (rewrite EW, app_assoc, blen_app, Lp; pose proof (blen_pos lat); lia).
    split; [exact R1|]. split; [|split; [lia|exists d; exact Eg]].
    exists (skipn (Z.to_nat pos) W), q0. split; [exact F0|]. split; [exact St2|]. exists z. rewrite Ew, Eg, skipn_app_z, app_assoc by lia. reflexivity.
  Qed.
End Conn.
