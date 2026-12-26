(** * HS-IV-N: HS309 and HS310, the corrected refusal subdomain

    HF-O51 is closed (PR #709).  It leaves the base execution semantics as
    they were and adds, above them, conditions with a specification basis
    of their own: [HFLimits.LimitsOk] (a limit the server meets rests on
    the protocol object it is about) and [HFLimits.RefusalStep] (where the
    octets in fix a method, the refusal is framed for that method), the
    two together along a server path being [HFLimits.RfcRefusalPath].

    The ruling for HS is explicit: excluding one counterexample does not
    prove the universal statement.  HS291's own witness is excluded
    ([HFLimits.short_not_ok]: its limit fires on "HE", which fixes no
    method), so HS310 has to judge the corrected subdomain again.

    This file does that.  It is the same joint run throughout: the server
    path the conditions are asked of is the path of server states that the
    joint run actually went through ([JPathD]), not another path that
    reaches the same final server state.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS309a: the server path of the joint run itself

    [JPathD] is [HFConn.JStep] with the two conditions of this round
    carried on the steps that have them: the client's steps do not drift
    (HS292, [HSIdle.Drifts]) and the server's steps keep
    [HFLimits.RefusalStep].  It records the server states it passes
    through, newest first, so the path it hands to [HFLimits] is the one
    this run took. *)
Inductive JPathD (c : ccfg) (d : scfg) : cconn * sconn -> list sconn -> Prop :=
| JPD_here : JPathD c d jfresh [sfresh]
| JPD_client k k' s ss : JPathD c d (k, s) ss -> KStep c k k' -> Begins (c_all k') (s_out s) ->
    FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> ~ Drifts k k' -> JPathD c d (k', s) ss
| JPD_server k s s' ss : JPathD c d (k, s) ss -> SStep d s s' -> Begins (s_all s') (c_out k) ->
    FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> RefusalStep d s s' -> JPathD c d (k, s') (s' :: ss).

Lemma nodrift_same k : ~ Drifts k k.
Proof. intros (_ & Bl & Ek). rewrite Ek in Bl. vm_compute in Bl. discriminate. Qed.

Lemma jpathd_jrund c d b ss : JPathD c d b ss -> JRunD c d jfresh b.
Proof.
  intros P. induction P as [|k k' s ss _ IH H Bg Fn Nd|k s s' ss _ IH H Bg Fn _]; [apply JD_here| |].
  - exact (JD_step c d jfresh (k, s) (k', s) IH (J_client c d k k' s H Bg Fn) Nd).
  - exact (JD_step c d jfresh (k, s) (k, s') IH (J_server c d k s s' H Bg Fn) (nodrift_same k)).
Qed.

Corollary jpathd_jrun c d b ss : JPathD c d b ss -> JRun c d jfresh b.
Proof. intros P. exact (jrund_jrun c d jfresh b (jpathd_jrund c d b ss P)). Qed.

Lemma jpathd_head c d b ss : JPathD c d b ss -> exists ss0, ss = snd b :: ss0.
Proof.
  intros P. induction P as [|k k' s ss P IH H Bg Fn Nd|k s s' ss P IH H Bg Fn Rs]; cbn [snd] in *.
  - exists []. reflexivity.
  - exact IH.
  - exists ss. reflexivity.
Qed.

Lemma jpathd_refusal c d b ss : JPathD c d b ss -> RefusalPath d ss.
Proof.
  intros P. induction P as [|k k' s ss P IH H Bg Fn Nd|k s s' ss P IH H Bg Fn Rs].
  - apply KP_one.
  - exact IH.
  - destruct (jpathd_head c d (k, s) ss P) as (ss0 & E). cbn [snd] in E. subst ss.
    exact (KP_step RefusalStep d s ss0 s' IH H Rs).
Qed.

(** The correspondence asked for: one joint run, and the server path the
    [HFLimits] conditions hold of is its own. *)
Theorem jpathd_rfc c d k s ss : LimitsOk (k_lim d) -> JPathD c d (k, s) ss ->
  RfcRefusalPath d ss /\ hd_error ss = Some s /\ JRunD c d jfresh (k, s) /\ JRun c d jfresh (k, s) /\ SRun d sfresh s.
Proof.
  intros Lo P. destruct (jpathd_head c d (k, s) ss P) as (ss0 & E). cbn [snd] in E.
  split; [split; [exact Lo|exact (jpathd_refusal c d (k, s) ss P)]|].
  split; [rewrite E; reflexivity|].
  split; [exact (jpathd_jrund c d (k, s) ss P)|].
  split; [exact (jpathd_jrun c d (k, s) ss P)|].
  exact (proj1 (proj2 (conn_ends c d k s (jpathd_jrun c d (k, s) ss P)))).
Qed.

(** ** HS309b: the input of a refusal, against the client's request

    First, the step itself: only [HFServerConn.W_take] adds to the log,
    and what it adds it decided on the octets it then had in. *)
Lemma refusal_step_shape d s s' st f : SStep d s s' -> s_log s' = s_log s ++ [Refused st f] ->
  s_mode s = Reading /\ s_all s' = s_all s /\ MayRefuse d (s_end s) (s_in s) st f.
Proof.
  intros H E.
  destruct H as [y _ _|e0 _ _|a m z b O R0 En|m z _ _|a ws w k0 cl _ _ _ _ _ _ _ _ _ _|a ws w _ _ _ _ _ _ _|q r t k0 cl _ _ _ _ _ _ _ _ _ _|v u _ _|_|_];
    cbn [s_log s_all] in E |- *; try (apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia).
  apply app_inv_head in E. injection E as ->.
  split; [inversion R0; reflexivity|]. split; [reflexivity|]. inversion En; subst; assumption.
Qed.

(** Then the bridge (HS309b): in the joint run, the octets the server had
    in when it logged the [i]-th entry are exactly where the client's
    [i]-th request begins -- [HFConn.conn_split] places the input after
    the first [i] requests' texts, and [HFSeq.sequence_boundary] says the
    state before the step reads on at that very point. *)
Lemma step_request_start c d k s s' i q st f :
  JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
  s_log s' = s_log s ++ [Refused st f] -> length (s_log s) = i ->
  nth_error (c_sent k) i = Some q ->
  exists y tt v x1, ReqStart lenient_req (s_in s ++ y) (req_method q, tt, v) x1.
Proof.
  intros R H Bg Fn El Li Q.
  destruct (refusal_step_shape d s s' st f H El) as (Mr & Ea & My).
  pose proof (JR_step c d jfresh (k, s) (k, s') R (J_server c d k s s' H Bg Fn)) as R'.
  assert (N : nth_error (s_log s') i = Some (Refused st f)).
  { rewrite El, <- Li, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  destruct (conn_split c d k s' i (Refused st f) R' N) as (u & y1 & Eall & Tx & Sq & _).
  destruct (conn_ends c d k s R) as (R1 & R2 & (b & Bo) & _).
  pose proof (server_log d s R2) as Qs. rewrite Mr in Qs.
  assert (Efi : firstn i (s_log s') = s_log s).
  { rewrite El, <- Li, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. reflexivity. }
  rewrite Efi, Ea in Sq.
  pose proof (sequence_boundary _ _ _ _ _ _ _ _ _ _ _ Sq Qs eq_refl) as Ey.
  rewrite Ea, Ey in Eall.
  destruct (texts_nth (c_sent k) (c_out k ++ c_left k) i q (client_texts c k R1) Q) as (u0 & ui & rest & cl & Ev & T0 & Ui).
  assert (Ex : u ++ (s_in s ++ (b ++ c_left k)) = u0 ++ (ui ++ rest)).
  { rewrite <- Ev, Bo, Eall, <- !app_assoc. reflexivity. }
  pose proof (texts_unique _ _ _ _ _ Tx T0 Ex) as <-. apply app_inv_head in Ex.
  pose proof (proj2 (octets_strict lenient_req _ _ _ Ui) rest) as Rq. cbv beta in Rq.
  inversion Rq as [? m0 t maj minor fs x1 b0 tr ? forced ? Hh _ _ _ _ _ _]; subst.
  destruct (Head_start _ _ _ _ _ Hh) as (x2 & S0).
  rewrite <- Ex in S0. exists (b ++ c_left k), t, (maj, minor), x2. cbn [req_method]. exact S0.
Qed.

(** ** HS309c: from the limit conditions to the framing

    Where the status is a limit, the two conditions of #709 together give
    what [HSRefuse.HeadKnown] asks at that index, with no assumption: the
    limit rests on an object ([LimitsOk]), so the octets in fix a method
    ([HFLimits.basis_fixed]); the client's request at that index begins in
    those octets (HS309b), so the method fixed is its method; and the step
    framed its refusal for the method that is fixed ([RefusalStep]). *)
Theorem limit_refusal_method c d k s s' i q st f :
  LimitsOk (k_lim d) -> JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> RefusalStep d s s' ->
  s_log s' = s_log s ++ [Refused st f] -> length (s_log s) = i -> limit st ->
  nth_error (c_sent k) i = Some q -> f = req_method q.
Proof.
  intros Lo R H Bg Fn Rs El Li L Q.
  destruct (refusal_step_shape d s s' st f H El) as (Mr & Ea & My).
  destruct (step_request_start c d k s s' i q st f R H Bg Fn El Li Q) as (y & tt & v & x1 & S0).
  assert (St : Stopped (k_lim d) st (s_in s)).
  { destruct My as (Sy & _). inversion Sy as [|st0 Rf| |a0 _ _ _ Ia _|]; subst.
    - exact (proj1 (proj2 Rf) L).
    - exfalso. destruct Ia as [X|[X|X]]; [discriminate X|injection X as X|injection X as X];
        subst; destruct L as [X|[X|X]]; discriminate X. }
  destruct St as (u1 & z1 & Ei & Lu & _).
  pose proof (Lo _ _ L Lu) as Bs.
  destruct (basis_fixed _ _ z1 L Bs) as ((m0 & _ & Uq) & Bx). rewrite <- Ei in Bx.
  assert (S1 : ReqStart lenient_req (u1 ++ (z1 ++ y)) (req_method q, tt, v) x1) by (rewrite app_assoc, <- Ei; exact S0).
  pose proof (Uq _ _ _ _ _ S1) as Em.
  pose proof (Rs _ El) as Fr. cbn [RefusalEntry] in Fr.
  apply (Fr Bx). split; [exists y, tt, v, x1; exact S0|].
  intros y' m' t' v' x1' R0. rewrite Ei, <- app_assoc in R0. rewrite (Uq _ _ _ _ _ R0). exact (eq_sym Em).
Qed.

(** ** From the step to the log of the final state *)
Lemma kstep_sent_pre c k k' : KStep c k k' -> exists w, c_sent k' = c_sent k ++ w.
Proof.
  intros H. destruct H as [y _ _|e0 _ _|q u cl M0 L0 E0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|];
    try (exists []; cbn [c_sent]; rewrite app_nil_r; reflexivity).
  - exists [q]. cbn [c_sent]. reflexivity.
  - exists []. destruct (interim_up (offers_upgrade q) st); cbn [c_sent]; rewrite app_nil_r; reflexivity.
Qed.

(** The step of this run that logged the [i]-th refusal, with the client
    state it then had: the client's request list only grows, so what the
    client has at that index then it still has at the end. *)
Lemma jpathd_refused_step c d b ss i st f : JPathD c d b ss -> nth_error (s_log (snd b)) i = Some (Refused st f) ->
  exists kt t t', JRun c d jfresh (kt, t) /\ SStep d t t' /\ Begins (s_all t') (c_out kt) /\
    FinFrom (s_end t) (s_end t') (SendEnded kt) (s_all t') (c_out kt) /\ RefusalStep d t t' /\
    s_log t' = s_log t ++ [Refused st f] /\ length (s_log t) = i /\ exists w, c_sent (fst b) = c_sent kt ++ w.
Proof.
  intros P. induction P as [|k k' s ss P IH H Bg Fn Nd|k s s' ss P IH H Bg Fn Rs]; cbn [fst snd] in *; intros N.
  - destruct i; discriminate N.
  - destruct (IH N) as (kt & t & t' & R & S1 & B1 & F1 & Rs1 & El & Li & (w & Ew)).
    destruct (kstep_sent_pre c k k' H) as (w0 & Ew0).
    exists kt, t, t'. do 6 (split; [assumption|]). split; [exact Li|].
    exists (w ++ w0). rewrite Ew0, Ew, <- app_assoc. reflexivity.
  - destruct (HFLimits.sstep_log d s s' H) as [Es|(a & Es)]; rewrite Es in N.
    + destruct (IH N) as (kt & t & t' & R & S1 & B1 & F1 & Rs1 & El & Li & Ew).
      exists kt, t, t'. do 6 (split; [assumption|]). split; [exact Li|exact Ew].
    + destruct (Nat.lt_ge_cases i (length (s_log s))) as [Lt|Ge].
      * rewrite nth_error_app1 in N by exact Lt. destruct (IH N) as (kt & t & t' & R & S1 & B1 & F1 & Rs1 & El & Li & Ew).
        exists kt, t, t'. do 6 (split; [assumption|]). split; [exact Li|exact Ew].
      * rewrite nth_error_app2 in N by exact Ge. destruct (i - length (s_log s)) as [|j] eqn:D; [|destruct j; discriminate N].
        cbn in N. injection N as <-.
        exists k, s, s'. split; [exact (jpathd_jrun c d (k, s) ss P)|]. split; [exact H|]. split; [exact Bg|].
        split; [exact Fn|]. split; [exact Rs|]. split; [exact Es|]. split; [lia|exists []; rewrite app_nil_r; reflexivity].
Qed.

(** At a refusal whose octets are not blank the client has already
    registered the request at that index: were its list shorter, the
    first [i] texts would be all of them and the octets in would be
    empty. *)
Lemma step_request_exists c d k s s' i st f :
  JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
  s_log s' = s_log s ++ [Refused st f] -> length (s_log s) = i -> blank (s_in s) = false ->
  exists q, nth_error (c_sent k) i = Some q.
Proof.
  intros R H Bg Fn El Li Bk.
  destruct (nth_error (c_sent k) i) as [q|] eqn:Eq; [exists q; reflexivity|exfalso].
  apply nth_error_None in Eq.
  destruct (refusal_step_shape d s s' st f H El) as (Mr & Ea & My).
  pose proof (JR_step c d jfresh (k, s) (k, s') R (J_server c d k s s' H Bg Fn)) as R'.
  assert (N : nth_error (s_log s') i = Some (Refused st f)).
  { rewrite El, <- Li, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  destruct (conn_split c d k s' i (Refused st f) R' N) as (u & y1 & Eall & Tx & Sq & _).
  destruct (conn_ends c d k s R) as (R1 & R2 & (b & Bo) & _).
  pose proof (server_log d s R2) as Qs. rewrite Mr in Qs.
  assert (Efi : firstn i (s_log s') = s_log s).
  { rewrite El, <- Li, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. reflexivity. }
  rewrite Efi, Ea in Sq.
  pose proof (sequence_boundary _ _ _ _ _ _ _ _ _ _ _ Sq Qs eq_refl) as Ey.
  rewrite Ea, Ey in Eall.
  rewrite (firstn_all2 _ Eq) in Tx.
  assert (Ex : u ++ (s_in s ++ (b ++ c_left k)) = (c_out k ++ c_left k) ++ []).
  { rewrite app_nil_r, Bo, Eall, <- !app_assoc. reflexivity. }
  pose proof (texts_unique _ _ _ _ _ Tx (client_texts c k R1) Ex) as E2.
  rewrite E2 in Ex. apply app_inv_head in Ex.
  destruct (app_eq_nil _ _ Ex) as (E3 & _). rewrite E3 in Bk. vm_compute in Bk. discriminate Bk.
Qed.

(** So on the path of the run itself, a limit refusal is framed for the
    method of the request at its index -- no assumption left. *)
Theorem path_limit_method c d k s ss i st f q : LimitsOk (k_lim d) -> JPathD c d (k, s) ss ->
  nth_error (s_log s) i = Some (Refused st f) -> limit st -> nth_error (c_sent k) i = Some q -> f = req_method q.
Proof.
  intros Lo P N L Q.
  destruct (jpathd_refused_step c d (k, s) ss i st f P N) as (kt & t & t' & R & S1 & B1 & F1 & Rs1 & El & Li & (w & Ew)).
  cbn [fst snd] in Ew.
  destruct (refusal_step_shape d t t' st f S1 El) as (Mr & Ea & My).
  assert (St : Stopped (k_lim d) st (s_in t)).
  { destruct My as (Sy & _). inversion Sy as [|st0 Rf| |a0 _ _ _ Ia _|]; subst.
    - exact (proj1 (proj2 Rf) L).
    - exfalso. destruct Ia as [X|[X|X]]; [discriminate X|injection X as X|injection X as X];
        subst; destruct L as [X|[X|X]]; discriminate X. }
  destruct St as (u1 & z1 & Ei & Lu & _).
  destruct (basis_fixed _ _ z1 L (Lo _ _ L Lu)) as (_ & Bx). rewrite <- Ei in Bx.
  destruct (step_request_exists c d kt t t' i st f R S1 B1 F1 El Li Bx) as (q0 & Q0).
  assert (Q1 : nth_error (c_sent kt) i = Some q).
  { rewrite Ew, nth_error_app1 in Q by (apply nth_error_Some; rewrite Q0; discriminate). exact Q. }
  exact (limit_refusal_method c d kt t t' i q st f Lo R S1 B1 F1 Rs1 El Li L Q1).
Qed.

(** ** HS310c and HS310d: what the corrected subdomain carries by itself

    Where every refusal in the log has a limit status, the conditions of
    #709 give [HSRefuse.HeadKnown] -- and with it [HFMulti.Framings] and
    the attribution results -- with no compliance level on either side and
    no [HeadKnown] assumed.  What stays as an extra condition is exactly
    the two kinds of entry that [HFLimits.RefusalStep] and [LimitsOk] say
    nothing about: a refusal whose status is not a limit, and the
    connection's own [Idled] record (HS310d).  Only the first of the two
    is shown below to be non-removable ([rfc_head_desync]); for the second
    the question is open (HS-F145), because the witness that has such an
    entry ([head_known_rfc]) fails the client's condition as well, so it
    does not show that this premise alone cannot go. *)
Corollary path_head_known c d k s ss : LimitsOk (k_lim d) -> JPathD c d (k, s) ss ->
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> limit st) ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  HeadKnown k s.
Proof.
  intros Lo P Lm Id i a m q N Fa Q Hq.
  destruct a as [q0|st f|m0]; cbn [framed] in Fa; [discriminate Fa| |].
  - injection Fa as Ef. subst m. rewrite <- Hq. exact (path_limit_method c d k s ss i st f q Lo P N (Lm i st f N) Q).
  - injection Fa as Ef. subst m. destruct (Id i m0 q N Q Hq).
Qed.

Theorem path_strict_limits c d k s ss : LimitsOk (k_lim d) -> JPathD c d (k, s) ss ->
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> limit st) ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s).
Proof.
  intros Lo P Lm Id. pose proof (path_head_known c d k s ss Lo P Lm Id) as Hk.
  pose proof (jpathd_jrund c d (k, s) ss P) as RD.
  pose proof (conn_framings c d k s (jrund_jrun _ _ _ _ RD) Hk) as Fr.
  split; [exact Fr|]. split; [exact (strict_attrib_nodrift c d k s RD Fr)|].
  intros Lv. exact (sim_attrib_nodrift c d k s RD Fr Lv).
Qed.

(** ** HS309d: HS291's own witness is outside the corrected subdomain

    [HSIdle.srv_lim] answers 414 once two octets are in, and those two
    octets are "HE": with them in, no method is fixed yet
    ([HFLimits.he_unfixed]), so the limit it meets has no protocol object
    behind it.  [HFLimits.short_not_ok] turns that into the failure of
    [HFLimits.LimitsOk], and with it of [HFLimits.RfcRefusalPath] on every
    path of that server, whatever the path is.  The witness is excluded by
    the configuration alone, not by the run. *)
Lemma pre2_he : pre2 = B "HE".
Proof. vm_compute. reflexivity. Qed.

Theorem head_desync_excluded :
  lim_pre2 414 (B "HE") /\ ~ LimitsOk (k_lim srv_lim) /\ (forall ss, ~ RfcRefusalPath srv_lim ss).
Proof.
  assert (L : lim_pre2 414 (B "HE")) by (unfold lim_pre2; split; [reflexivity|symmetry; exact pre2_he]).
  assert (N : ~ LimitsOk (k_lim srv_lim)).
  { cbn [k_lim srv_lim]. exact (short_not_ok lim_pre2 414 ltac:(right; left; reflexivity) L). }
  split; [exact L|]. split; [exact N|]. intros ss [Ok _]. exact (N Ok).
Qed.

(** ** HS310a: the same two octets, judged again in the corrected subdomain

    What HS291 needed of the server was a refusal decided with "HE" in and
    framed for a method that is not HEAD.  A limit cannot give it
    ([head_desync_excluded]), but §8 can: with two octets in, no request
    is complete, so the server may answer 408 ([HFServerRead.MayWait]) and
    go on reading ([HFServerConn.E_waits]).  That server has no limits at
    all, so [HFLimits.LimitsOk] holds of it ([HFLimits.no_limits_ok]); and
    its log entry is framed for a GET while "HE" fixes no method, which is
    exactly what [HFLimits.RefusalEntry] permits.

    Everything below is about [HSRefuse.origin_late], the server of HS274:
    no limits, [Should], and prepared to call any input late. *)
Lemma no_req_pre2 : ~ exists r rest cl, Req strict pre2 r rest cl.
Proof.
  intros (r & rest & cl & R). inversion R.
  match goal with H : Head _ _ _ _ _ |- _ =>
    destruct (Head_start _ _ _ _ _ H) as (x2 & S0); exact (no_start_pre2 _ _ _ S0) end.
Qed.

Lemma not_head_ended_pre2 : ~ HeadEnded pre2.
Proof. intros H. inversion H as [x x1 E|x b c x1 E]; vm_compute in E; discriminate E. Qed.

Lemma not_head_dead_pre2 : ~ HeadDead pre2.
Proof.
  intros H. inversion H as [u S D|x x1 E|x b c x1 E];
    [vm_compute in D; discriminate D|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
Qed.

Lemma not_body_dead_pre2 : ~ BodyDead pre2.
Proof.
  intros (m & t & minor & fs & x1 & Hd & _).
  destruct (Head_start _ _ _ _ _ Hd) as (x2 & S0). exact (no_start_pre2 _ _ _ S0).
Qed.

Lemma not_early_bad_pre2 : ~ HeadEarlyBad pre2.
Proof. intros (m & t & maj & minor & x1 & S0 & _). exact (no_start_pre2 _ _ _ S0). Qed.

Lemma not_req_over_pre2 : ~ ReqOver pre2.
Proof.
  intros (m & t & minor & fs & x1 & Hd & _).
  destruct (Head_start _ _ _ _ _ Hd) as (x2 & S0). exact (no_start_pre2 _ _ _ S0).
Qed.

(** Two octets of a request-line: more may still come, and no completion
    is dead yet.  This is the source of the 408 (RFC 9110 §15.5.9). *)
Lemma may_wait_pre2 : MayWait pre2.
Proof.
  split; [|exact not_req_over_pre2]. cbn [Allowed].
  split; [exact no_req_pre2|].
  split; [intros H; destruct (not_head_ended_pre2 H)|].
  split; [exact not_head_dead_pre2|].
  split; [exact not_body_dead_pre2|exact not_early_bad_pre2].
Qed.

Lemma refusal_408_pre2 : Refusal no_limits Should pre2 408.
Proof.
  split; [|split; [|split; [|split]]].
  - cbn [Allowed]. right; right; right; right; right; right; left.
    split; [reflexivity|exact no_req_pre2].
  - intros [L|[L|L]]; discriminate L.
  - intros O. destruct (not_only400_pre2 O).
  - intros _. exact may_wait_pre2.
  - intros _ x' E. vm_compute in E. discriminate E.
Qed.

Lemma may_refuse_408 : MayRefuse origin_late EOpen pre2 408 as_get.
Proof.
  split; [|split; [|split]].
  - cbn [k_lim k_lv origin_late]. apply SS_refuse. exact refusal_408_pre2.
  - exact answers_pre2.
  - intros _. exact I.
  - apply (blank_begun Should pre2). vm_compute. reflexivity.
Qed.

Lemma then_drain_408 : ServerThen Should pre2 (SRefuse (Some 408)) Drain.
Proof.
  apply (ST_drain Should pre2 408 pre_rest []);
    [exact not_passed_pre2|rewrite <- head_u_split; exact passed_head_u].
Qed.

Lemma ends_408 : Ends origin_late EOpen pre2 (Refused 408 as_get) Passing false.
Proof. apply E_waits; [exact may_refuse_408|exact then_drain_408]. Qed.

(** The 408 the server writes: framed for a GET, with a complete 200 as
    its content, and it does not say "close" -- the connection goes on,
    which is what lets the client read again.  [r408h] is what a client
    that reads it against a HEAD takes: the same response without the
    content. *)
Definition r408c : response := mkResponse (1, 1) 408 [] [(s_Content_Length, dec (length smug_t))] smug_t [].
Definition t408c : bytes := rser r408c.
Definition r408h : response := mkResponse (1, 1) 408 [] [(s_Content_Length, dec (length smug_t))] [] [].

Lemma r408c_ok : rser_ok as_get r408c = true /\ tunnel as_get 408 = false.
Proof. vm_compute. split; reflexivity. Qed.

Lemma r408c_wrote : Wrote as_get false [r408c] t408c false CKeep.
Proof.
  destruct r408c_ok as [Ok Tn]. pose proof (octets_of as_get r408c Ok) as U.
  cbn [rsp_status r408c] in U. rewrite Tn in U.
  assert (Pz : persistent 1 (rsp_fields r408c) = true) by (vm_compute; reflexivity).
  rewrite Pz in U.
  apply (W_final as_get false r408c t408c CKeep U ltac:(vm_compute; reflexivity) ltac:(discriminate)).
Qed.

Definition es2 : sconn := mkSconn pre2 pre2 EOpen [Refused 408 as_get] Passing false 0 [] [] [] WOpen [].
Definition es3 : sconn := mkSconn pre2 pre2 EOpen [Refused 408 as_get] Passing false 1 [[r408c]] [] t408c WOpen [].
Definition es4 : sconn := mkSconn pre2 pre2 EOpen [Refused 408 as_get] Passing false 1 [[r408c]] t408c [] WOpen [].
Definition ek4 : cconn := mkCconn t408c t408c EOpen [head_q; gq] [head_q; gq] [] head_u gu MSend.
Definition ek5 : cconn := mkCconn t408c smug_t EOpen [head_q; gq] [gq] [(0, r408h)] head_u gu MSend.
Definition ek6 : cconn := mkCconn t408c [] EOpen [head_q; gq] [] [(0, r408h); (1, smug_r)] head_u gu MSend.

(** The run, as a path: ten steps, every client step without drift and
    every server step keeping [HFLimits.RefusalStep].  The client sends a
    HEAD and pipelines a GET behind it; two octets reach the server; the
    server answers 408, framed for a GET, with content; the client reads
    the head of it against its HEAD and the content as the answer to the
    GET. *)
Lemma rfc_desync_path : JPathD cl_should origin_late (ek6, es4) [es4; es3; es2; ds1; sfresh].
Proof.
  assert (Bp : Begins pre2 head_u) by (exists pre_rest; exact head_u_split).
  assert (ND : forall k k' : cconn, c_wait k <> [] -> ~ Drifts k k') by (intros k k' W (Wq & _); exact (W Wq)).
  assert (RSsame : forall s s' : sconn, s_log s' = s_log s -> RefusalStep origin_late s s').
  { intros s0 s0' E a E2. rewrite E in E2. apply (f_equal (@length (entry))) in E2.
    rewrite length_app in E2. cbn [length] in E2. lia. }
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (P1 : JPathD cl_should origin_late (dk1, sfresh) [sfresh]).
  { apply (JPD_client cl_should origin_late cfresh dk1 sfresh).
    - apply JPD_here.
    - exact (K_start cl_should cfresh head_q head_u false eq_refl eq_refl eq_refl head_u_octets ltac:(discriminate) ltac:(reflexivity)).
    - exists []. reflexivity.
    - apply fin_same.
    - intros (_ & Bl & _). vm_compute in Bl. discriminate Bl. }
  assert (P2 : JPathD cl_should origin_late (dk2, sfresh) [sfresh]).
  { apply (JPD_client cl_should origin_late dk1 dk2 sfresh _ P1).
    - exact (K_write cl_should dk1 head_u [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
    - exists []. reflexivity.
    - apply fin_same.
    - apply ND. discriminate. }
  assert (P3 : JPathD cl_should origin_late (dk3, sfresh) [sfresh]).
  { apply (JPD_client cl_should origin_late dk2 dk3 sfresh _ P2).
    - exact (K_start cl_should dk2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate)).
    - exists []. reflexivity.
    - apply fin_same.
    - apply ND. discriminate. }
  assert (P4 : JPathD cl_should origin_late (dk3, ds1) [ds1; sfresh]).
  { apply (JPD_server cl_should origin_late dk3 sfresh ds1 [sfresh] P3).
    - exact (W_arrive origin_late sfresh pre2 eq_refl ltac:(discriminate)).
    - exact Bp.
    - apply fin_same.
    - apply RSsame. reflexivity. }
  assert (P5 : JPathD cl_should origin_late (dk3, es2) [es2; ds1; sfresh]).
  { apply (JPD_server cl_should origin_late dk3 ds1 es2 [ds1; sfresh] P4).
    - refine (W_take origin_late ds1 (Refused 408 as_get) Passing pre2 false eq_refl _ ends_408).
      apply (R1_refuse false no_limits Should 408 as_get Passing pre2 pre2); [|left; split; [reflexivity|left; reflexivity]].
      exists pre2, [], EOpen. split; [symmetry; apply app_nil_r|].
      split; [split; [vm_compute; discriminate|intros _; vm_compute; discriminate]|].
      apply SS_refuse. exact refusal_408_pre2.
    - exact Bp.
    - apply fin_same.
    - intros a E. cbn [s_log ds1 es2] in E. injection E as Ea. subst a.
      cbn [RefusalEntry s_in ds1]. intros _ f' F. rewrite pre2_he in F. destruct (he_unfixed f' F). }
  assert (P6 : JPathD cl_should origin_late (dk3, es3) [es3; es2; ds1; sfresh]).
  { apply (JPD_server cl_should origin_late dk3 es2 es3 [es2; ds1; sfresh] P5).
    - refine (W_answer origin_late es2 (Refused 408 as_get) [r408c] t408c CKeep false eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
      + exists r408c, false. split; [reflexivity|]. split; [reflexivity|exact r408c_wrote].
      + discriminate.
      + intros E. discriminate E.
      + intros E. discriminate E.
      + intros _ E. discriminate E.
      + intros E. discriminate E.
      + intros E. discriminate E.
    - exact Bp.
    - apply fin_same.
    - apply RSsame. reflexivity. }
  assert (P7 : JPathD cl_should origin_late (dk3, es4) [es4; es3; es2; ds1; sfresh]).
  { apply (JPD_server cl_should origin_late dk3 es3 es4 [es3; es2; ds1; sfresh] P6).
    - exact (W_write origin_late es3 t408c [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
    - exact Bp.
    - apply fin_same.
    - apply RSsame. reflexivity. }
  assert (P8 : JPathD cl_should origin_late (ek4, es4) [es4; es3; es2; ds1; sfresh]).
  { apply (JPD_client cl_should origin_late dk3 ek4 es4 _ P7).
    - exact (K_arrive cl_should dk3 t408c eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same.
    - apply ND. discriminate. }
  assert (Cs1 : ClientSays (c_role cl_should) (c_end ek4) (req_method head_q) (c_in ek4) (CRead r408h smug_t CKeep)).
  { cbn [c_role c_end c_in cl_should ek4]. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. }
  assert (P9 : JPathD cl_should origin_late (ek5, es4) [es4; es3; es2; ds1; sfresh]).
  { apply (JPD_client cl_should origin_late ek4 ek5 es4 _ P8).
    - exact (K_final cl_should ek4 head_q [gq] r408h smug_t CKeep ltac:(left; reflexivity) eq_refl Cs1 ltac:(vm_compute; reflexivity)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same.
    - apply ND. discriminate. }
  assert (Cs2 : ClientSays (c_role cl_should) (c_end ek5) (req_method gq) (c_in ek5) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_should ek5]. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. }
  apply (JPD_client cl_should origin_late ek5 ek6 es4 _ P9).
  - exact (K_final cl_should ek5 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs2 ltac:(vm_compute; reflexivity)).
  - exists []. rewrite app_nil_r. reflexivity.
  - apply fin_same.
  - apply ND. discriminate.
Qed.

(** HS310a, as a two-valued answer.  In the corrected subdomain -- both
    ends at [Should], [HFLimits.LimitsOk] of the server's limits,
    [HFLimits.RefusalStep] on every server step of this very run -- strict
    attribution still fails, and so does every weaker attribution
    proposition.  The refusal is not a limit refusal, so HS309c's bridge
    ([path_limit_method]) says nothing about it: §8's 408 is decided with
    two octets in, before any method is fixed, and
    [HFLimits.RefusalEntry] is then satisfied by any framing at all. *)
Theorem rfc_head_desync : exists c d k s ss,
  obeys (c_lv c) Should /\ obeys (k_lv d) Should /\
  JPathD c d (k, s) ss /\ RfcRefusalPath d ss /\ LimitsOk (k_lim d) /\ hd_error ss = Some s /\
  JRunD c d jfresh (k, s) /\ JRun c d jfresh (k, s) /\ live k /\ c_end k <> EFin /\
  nth_error (c_sent k) 0 = Some head_q /\ req_method head_q = s_HEAD /\ length (c_sent k) = 2 /\
  c_out k = head_u /\ s_all s = pre2 /\
  nth_error (s_log s) 0 = Some (Refused 408 as_get) /\ framed (Refused 408 as_get) = Some as_get /\ as_get <> s_HEAD /\
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> ~ limit st) /\
  length (s_log s) = 1 /\ length (s_said s) = 1 /\ NoPre s /\
  RespRead k 1 smug_r /\ rsp_status smug_r = 200 /\ nth_error (vgroups s) 1 = None /\
  ~ ChainSmuggling (conn_obs k s) 0 /\
  ~ Framings k s /\ ~ BodyAgrees k s /\ ~ HeadKnown k s /\
  ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\ ~ ExceptionAttrib k s /\ ~ RequestAttrib k s.
Proof.
  pose proof rfc_desync_path as P.
  destruct (jpathd_rfc cl_should origin_late ek6 es4 _ no_limits_ok P) as (Rfc & Hd & RD & J & _).
  assert (Rr : RespRead ek6 1 smug_r) by (cbn [RespRead c_got ek6 In]; tauto).
  assert (Nd : forall r, ~ RespDecided es4 1 r).
  { intros r (ws & N & _). vm_compute in N. discriminate N. }
  assert (NRA : ~ RespAttrib ek6 es4) by (intros H; destruct (H 1 smug_r Rr) as (r & D & _); exact (Nd r D)).
  assert (NSA : ~ SimAttrib ek6 es4) by (intros H; destruct (H 1 smug_r Rr) as (r & D & _); exact (Nd r D)).
  assert (NSt : ~ StrictAttrib ek6 es4) by (intros H; destruct (H 1 smug_r Rr) as (q & r & _ & D & _); exact (Nd r D)).
  assert (NF : ~ Framings ek6 es4).
  { intros F. pose proof (F 0 (Refused 408 as_get) as_get head_q eq_refl eq_refl eq_refl) as E.
    vm_compute in E. discriminate E. }
  exists cl_should, origin_late, ek6, es4, [es4; es3; es2; ds1; sfresh].
  split; [exact I|]. split; [exact I|]. split; [exact P|]. split; [exact Rfc|].
  split; [cbn [k_lim origin_late]; exact no_limits_ok|]. split; [exact Hd|].
  split; [exact RD|]. split; [exact J|]. split; [right; discriminate|]. split; [discriminate|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; discriminate|].
  split.
  { intros i st f N. destruct i as [|i]; [|destruct i; cbn in N; discriminate N].
    cbn in N. injection N as <- _. intros [L|[L|L]]; discriminate L. }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Rr|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact (hs_conn_no _ _ _ _ J)|].
  split; [exact NF|].
  split; [intros B; exact (NF (proj2 (framings_body_rule ek6 es4) B))|].
  split.
  { intros H. pose proof (H 0 (Refused 408 as_get) as_get head_q eq_refl eq_refl eq_refl ltac:(vm_compute; reflexivity)) as E.
    vm_compute in E. discriminate E. }
  split; [exact NSt|]. split; [exact NSA|]. split; [exact NRA|].
  split; [intros H; exact (NSt (proj1 (exception_strict_iff _ _ _ _ J eq_refl) H))|].
  intros H. exact (NSt (proj1 (proj1 (request_strict_iff _ _ _ _ J eq_refl) H))).
Qed.

(** ** The same path with the client left free (HS-F142)

    [JPathD] carries the client's obligation of this round as well.  A
    verdict about the server's side alone has to leave the client free,
    and still keep the server path the one the run took: [JPath] is
    [JPathD] without the no-drift condition, and with nothing else
    changed.  Every [JPathD] is one ([jpathd_jpath]), so the results below
    about [JPath] cover the runs of the previous sections too. *)
Inductive JPath (c : ccfg) (d : scfg) : cconn * sconn -> list sconn -> Prop :=
| JP_here : JPath c d jfresh [sfresh]
| JP_client k k' s ss : JPath c d (k, s) ss -> KStep c k k' -> Begins (c_all k') (s_out s) ->
    FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> JPath c d (k', s) ss
| JP_server k s s' ss : JPath c d (k, s) ss -> SStep d s s' -> Begins (s_all s') (c_out k) ->
    FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> RefusalStep d s s' ->
    JPath c d (k, s') (s' :: ss).

Lemma jpathd_jpath c d b ss : JPathD c d b ss -> JPath c d b ss.
Proof.
  intros P. induction P as [|k k' s ss0 P IH H Bg Fn Nd|k s s' ss0 P IH H Bg Fn Rs].
  - apply JP_here.
  - exact (JP_client c d k k' s ss0 IH H Bg Fn).
  - exact (JP_server c d k s s' ss0 IH H Bg Fn Rs).
Qed.

Lemma jpath_jrun c d b ss : JPath c d b ss -> JRun c d jfresh b.
Proof.
  intros P. induction P as [|k k' s ss0 P IH H Bg Fn|k s s' ss0 P IH H Bg Fn Rs]; [apply JR_here| |].
  - exact (JR_step c d jfresh (k, s) (k', s) IH (J_client c d k k' s H Bg Fn)).
  - exact (JR_step c d jfresh (k, s) (k, s') IH (J_server c d k s s' H Bg Fn)).
Qed.

Lemma jpath_head c d b ss : JPath c d b ss -> exists ss0, ss = snd b :: ss0.
Proof.
  intros P. induction P as [|k k' s ss0 P IH H Bg Fn|k s s' ss0 P IH H Bg Fn Rs]; cbn [snd] in *.
  - exists []. reflexivity.
  - exact IH.
  - exists ss0. reflexivity.
Qed.

Lemma jpath_refusal c d b ss : JPath c d b ss -> RefusalPath d ss.
Proof.
  intros P. induction P as [|k k' s ss0 P IH H Bg Fn|k s s' ss0 P IH H Bg Fn Rs].
  - apply KP_one.
  - exact IH.
  - destruct (jpath_head c d (k, s) ss0 P) as (ss1 & E). cbn [snd] in E. subst ss0.
    exact (KP_step RefusalStep d s ss1 s' IH H Rs).
Qed.

Theorem jpath_rfc c d k s ss : LimitsOk (k_lim d) -> JPath c d (k, s) ss ->
  RfcRefusalPath d ss /\ hd_error ss = Some s /\ JRun c d jfresh (k, s) /\ SRun d sfresh s.
Proof.
  intros Lo P. destruct (jpath_head c d (k, s) ss P) as (ss0 & E). cbn [snd] in E.
  split; [split; [exact Lo|exact (jpath_refusal c d (k, s) ss P)]|].
  split; [rewrite E; reflexivity|].
  split; [exact (jpath_jrun c d (k, s) ss P)|].
  exact (proj1 (proj2 (conn_ends c d k s (jpath_jrun c d (k, s) ss P)))).
Qed.

(** ** HS310b: HS274, judged again

    HS274's witness ([HSIdle.lax_crossing_run]) is the connection's own
    408: the server logs an [HFSeq.Idled] record, never a [Refused] one.
    [HFLimits.RefusalEntry] holds of an [Idled] record whatever its
    framing, and the server has no limits, so its path is in the corrected
    subdomain unchanged -- the server-side corrections of HF-O51 exclude
    none of it.  The run is the same one, with the server path it took.

    The proof repeats [HSIdle.lax_crossing_run] with the framing method
    left open, so that the same method serves the run and the path. *)
Lemma lax_cross_path m : AnswersFor [] m ->
  JPath cl_lax origin_late (km5, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh].
Proof.
  intros Am.
  destruct (idle_framed [] m eq_refl Am) as (NH & NC).
  pose proof (r408b_wrote m NH NC) as Wr.
  assert (Rp : Replied (Idled m) [r408b] t408b CClose) by (exists r408b, false; split; [reflexivity|split; [reflexivity|exact Wr]]).
  assert (RSsame : forall s s' : sconn, s_log s' = s_log s -> RefusalStep origin_late s s').
  { intros s0 s0' E a E2. rewrite E in E2. apply (f_equal (@length (entry))) in E2.
    rewrite length_app in E2. cbn [length] in E2. lia. }
  assert (S1 : SStep origin_late sfresh (ref_s2 m)).
  { refine (W_take origin_late sfresh (Idled m) Halted [] true eq_refl _ _).
    - apply R1_idle. reflexivity.
    - apply E_idle; [reflexivity|exact I|exact Am]. }
  assert (S2 : SStep origin_late (ref_s2 m) (sm2 m)).
  { refine (W_answer origin_late (ref_s2 m) (Idled m) [r408b] t408b CClose true eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
    - exact Rp.
    - discriminate.
    - intros _. reflexivity.
    - intros _ _. reflexivity.
    - intros _ _. vm_compute. reflexivity.
    - intros D. discriminate D.
    - intros X. discriminate X. }
  assert (S3 : SStep origin_late (sm2 m) (sm3 m)).
  { refine (W_write origin_late (sm2 m) head408 smug_t _ _); [exact split408|right; left; reflexivity]. }
  assert (S4 : SStep origin_late (sm3 m) (sm4 m)).
  { refine (W_write origin_late (sm3 m) smug_t [] _ _); [symmetry; apply app_nil_r|right; left; reflexivity]. }
  assert (RS1 : RefusalStep origin_late sfresh (ref_s2 m)).
  { intros a E. cbn [s_log ref_s2 sfresh] in E. injection E as Ea. subst a. exact I. }
  (* the joint path: the server writes its own 408, the client throws the
     head of it away and reads the content as the answer to a request of
     its own.  Every server step carries [HFLimits.RefusalStep]. *)
  assert (P1 : JPath cl_lax origin_late (cfresh, ref_s2 m) [ref_s2 m; sfresh]).
  { apply (JP_server cl_lax origin_late cfresh sfresh (ref_s2 m) [sfresh] (JP_here cl_lax origin_late));
      [exact S1|exists []; reflexivity|apply fin_same|exact RS1]. }
  assert (P2 : JPath cl_lax origin_late (cfresh, sm2 m) [sm2 m; ref_s2 m; sfresh]).
  { apply (JP_server cl_lax origin_late cfresh (ref_s2 m) (sm2 m) [ref_s2 m; sfresh] P1);
      [exact S2|exists []; reflexivity|apply fin_same|apply RSsame; reflexivity]. }
  assert (P3 : JPath cl_lax origin_late (cfresh, sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JP_server cl_lax origin_late cfresh (sm2 m) (sm3 m) [sm2 m; ref_s2 m; sfresh] P2);
      [exact S3|exists []; reflexivity|apply fin_same|apply RSsame; reflexivity]. }
  assert (P4 : JPath cl_lax origin_late (km1, sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JP_client cl_lax origin_late cfresh km1 (sm3 m) _ P3).
    - exact (K_arrive cl_lax cfresh head408 eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (P5 : JPath cl_lax origin_late (km2, sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JP_client cl_lax origin_late km1 km2 (sm3 m) _ P4).
    - apply (K_extra cl_lax km1 CAdrift); [left; reflexivity|reflexivity| |discriminate].
      apply U_adrift. exact lax_adrift.
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (P6 : JPath cl_lax origin_late (km3, sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JP_client cl_lax origin_late km2 km3 (sm3 m) _ P5).
    - exact (K_start cl_lax km2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (P7 : JPath cl_lax origin_late (km3, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JP_server cl_lax origin_late km3 (sm3 m) (sm4 m) [sm3 m; sm2 m; ref_s2 m; sfresh] P6);
      [exact S4|exists []; reflexivity|apply fin_same|apply RSsame; reflexivity]. }
  assert (P8 : JPath cl_lax origin_late (km4, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JP_client cl_lax origin_late km3 km4 (sm4 m) _ P7).
    - exact (K_arrive cl_lax km3 smug_t eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (Cs : ClientSays (c_role cl_lax) (c_end km4) (req_method gq) (c_in km4) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_lax km4]. apply CS_read. rewrite <- (app_nil_r smug_t).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (smug_octets false) [])). }
  apply (JP_client cl_lax origin_late km4 km5 (sm4 m) _ P8).
  - exact (K_final cl_lax km4 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs ltac:(vm_compute; reflexivity)).
  - exists []. rewrite app_nil_r. reflexivity.
  - apply fin_same.
Qed.

(** HS310b, as a two-valued answer: on the corrected subdomain
    [HSRefuse.HeadKnown] is still not sufficient.  The verdict of HS274
    stands, and the reason is on the client's side: nothing the server does
    on that run is outside [HFLimits.RfcRefusalPath]. *)
Theorem head_known_rfc : exists c d k s ss,
  JPath c d (k, s) ss /\ RfcRefusalPath d ss /\ hd_error ss = Some s /\ JRun c d jfresh (k, s) /\
  HeadKnown k s /\ Framings k s /\ BodyAgrees k s /\ live k /\ c_end k <> EFin /\
  (forall i st f, nth_error (s_log s) i <> Some (Refused st f)) /\
  RespRead k 0 smug_r /\ rsp_status smug_r = 200 /\ nth_error (s_said s) 0 = Some [r408b] /\
  ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\ ~ obeys (c_lv c) Should.
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (lax_cross_path m Am) as Pth.
  destruct (jpath_rfc cl_lax origin_late km5 (sm4 m) _ ltac:(cbn [k_lim origin_late]; exact no_limits_ok) Pth)
    as (Rfc & Hd & J & _).
  assert (Hk : HeadKnown km5 (sm4 m)).
  { intros i a m' q N Fa Q Hq. pose proof (nth_some_lt _ _ _ Q) as LQ. cbn [c_sent km5 length] in LQ.
    assert (i = 0) as -> by lia. cbn [nth_error c_sent km5] in Q. injection Q as Eq. subst q.
    vm_compute in Hq. discriminate. }
  assert (Lv : live km5) by (left; discriminate).
  assert (Rr : RespRead km5 0 smug_r) by (cbn [RespRead c_got km5 In]; tauto).
  assert (Ns : forall r, RespDecided (sm4 m) 0 r -> rsp_status r = 408).
  { intros r (ws & N & I0). cbn [nth_error s_said sm4] in N. injection N as <-.
    cbn [In] in I0. destruct I0 as [<-|[]]. reflexivity. }
  assert (NSA : ~ SimAttrib km5 (sm4 m)).
  { intros H. destruct (H 0 smug_r Rr) as (r & D & Sm). pose proof (Ns r D) as St.
    destruct Sm as (_ & E2 & _). rewrite St in E2. vm_compute in E2. discriminate. }
  assert (NRA : ~ RespAttrib km5 (sm4 m)).
  { intros H. destruct (H 0 smug_r Rr) as (r & D & Sa). pose proof (Ns r D) as St.
    destruct Sa as (_ & E2 & _). rewrite St in E2. vm_compute in E2. discriminate. }
  exists cl_lax, origin_late, km5, (sm4 m), [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh].
  split; [exact Pth|]. split; [exact Rfc|]. split; [exact Hd|]. split; [exact J|].
  split; [exact Hk|].
  pose proof (conn_framings cl_lax origin_late km5 (sm4 m) J Hk) as Fr.
  split; [exact Fr|]. split; [exact (proj1 (framings_body_rule _ _) Fr)|].
  split; [exact Lv|]. split; [discriminate|].
  split.
  { intros i st f. destruct i as [|i]; [cbn; discriminate|destruct i; cbn; discriminate]. }
  split; [exact Rr|]. split; [reflexivity|]. split; [reflexivity|].
  split.
  { intros H. apply NRA. intros i r' R. destruct (H i r' R) as (q & r & _ & D & Sa). exists r. split; assumption. }
  split; [exact NSA|]. split; [exact NRA|]. exact lax_adrift.
Qed.

(** The step that puts HS274's run outside HS310c's hypotheses is on the
    client: the one where it throws away the head of the 408 is a drift
    (HS292), and so does not keep [HSIdle.Keeps]. *)
Lemma idle_cross_drifts : Drifts km1 km2 /\ ~ Keeps km1 km2.
Proof.
  assert (D : Drifts km1 km2).
  { split; [reflexivity|]. split; [vm_compute; reflexivity|reflexivity]. }
  split; [exact D|intros K; exact (keeps_nodrift km1 km2 K D)].
Qed.

(** ** HS310d: what the corrected conditions still leave open

    Three places, each witnessed above.

    - A refusal decided before any method is fixed.  With "HE" in,
      [HFLimits.RefusalEntry] holds of a [Refused 408] record whatever
      method it is framed for: the condition constrains nothing there.
      That is HF-O51d, and it is what [rfc_head_desync] uses.
    - The connection's own record.  [HFLimits.RefusalEntry] holds of every
      [HFSeq.Idled] record, so [head_known_rfc] is untouched by it.
    - The close that goes with a 408 ([HFLimits.CloseOn408]).  This is a
      policy of its own, not a SHOULD of the current specification
      (HS-F143): RFC 7231 §6.5.7 recommended sending the "close"
      connection option with a 408, RFC 9110 §15.5.9, which replaces it,
      no longer says so, and RFC 9112 §9.6 asks for "close" from a sender
      that intends to close the connection.  HF-O51 places it
      accordingly: it is not part of [HFLimits.RfcRefusalPath].  The
      witness of [rfc_head_desync] does not keep it, since the server goes
      on reading after its 408 -- which is what lets the client read the
      content of that 408 as the next response.  What is proved here is
      that **this witness** does not satisfy it (HS-F144); whether every
      run of this shape fails it, and whether the three together --
      [LimitsOk], [RefusalStep], [CloseOn408] -- close the gap, is open,
      and HS claims neither either way. *)
Theorem rfc_gaps :
  (forall f, RefusalEntry pre2 (Refused 408 f)) /\
  (forall a x, RefusalEntry x (Idled a)) /\
  ~ CloseOn408 origin_late ds1 es2.
Proof.
  split.
  { intros f. cbn [RefusalEntry]. intros _ f' F. rewrite pre2_he in F. destruct (he_unfixed f' F). }
  split; [intros a x; exact I|].
  intros H. destruct (H as_get eq_refl) as (E & _). discriminate E.
Qed.

(** ** The answer to the question of the round

    Can the corrected protocol semantics themselves give the cross-end
    framing agreement of HS304?  No: there is a run of the corrected
    subdomain, both ends at [Should], on which it fails -- so neither
    [HSIdle.BodyAgrees] nor [HSParse.StrictAttrib] follows from the two
    HF-O51 conditions on the server path together with the client's
    freedom from drift.  What HS291 showed is not only an artefact of the
    limits HF has now given a basis to. *)
Corollary rfc_not_body :
  ~ (forall c d k s ss, obeys (c_lv c) Should -> obeys (k_lv d) Should ->
       JPathD c d (k, s) ss -> RfcRefusalPath d ss -> BodyAgrees k s).
Proof.
  intros H. destruct rfc_head_desync as (c & d & k & s & ss & Oc & Od & P & Rfc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NB & _ & _ & _ & _ & _ & _).
  exact (NB (H c d k s ss Oc Od P Rfc)).
Qed.

Corollary rfc_not_strict :
  ~ (forall c d k s ss, obeys (c_lv c) Should -> obeys (k_lv d) Should ->
       JPathD c d (k, s) ss -> RfcRefusalPath d ss -> StrictAttrib k s).
Proof.
  intros H. destruct rfc_head_desync as (c & d & k & s & ss & Oc & Od & P & Rfc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NSt & _ & _ & _ & _).
  exact (NSt (H c d k s ss Oc Od P Rfc)).
Qed.

(** HS310b, in the form the round asks for: the cross-end framing
    agreement of HS304 holds on that run, and strict attribution still
    fails.  So in the corrected subdomain the two obligations of HS303 and
    HS304 are still mutually non-implying: [rfc_not_body] is one
    direction, this is the other. *)
Corollary rfc_body_not_enough :
  ~ (forall c d k s ss, JPath c d (k, s) ss -> RfcRefusalPath d ss -> BodyAgrees k s -> StrictAttrib k s).
Proof.
  intros H. destruct head_known_rfc as (c & d & k & s & ss & Pth & Rfc & _ & _ & _ & _ & Ba & _ & _ & _ & _ & _ & _ & NSt & _).
  exact (NSt (H c d k s ss Pth Rfc Ba)).
Qed.
