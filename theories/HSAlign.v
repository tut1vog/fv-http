(** * HS-IV-Q, second batch: the client's side of the alignment

    [theories/HSRHead.v] left the bridge at one premise about octet
    positions ([HSRHead.GotAtGroup]): that the record a client filed
    under a number was read at the octets of that group's last response.
    The server's half of it holds outright ([HSRHead.server_last_head]).
    This file is the client's half.

    It cannot hold outright -- [HSFixed.close_not_kept] is a run where it
    fails -- so what is wanted is its structure: what the octets a client
    has consumed are made of.  [HFClientConn.KInv]'s [ki_suffix] says
    only that the unread tail is a suffix of what arrived.  Here that is
    sharpened: the consumed part is a sequence of whole segments, each of
    which either spells a response header or was dropped as unowned, and
    for a [Should] client every dropped one is blank.  That is the
    client-side counterpart of [HFServerConn.Replies], and it is what any
    proof of the remaining premise has to be an induction over.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** Cutting a read off the front

    A response the client read is octets at the front of what it had:
    [HFOctets.rsp_octets] says so for an open connection, and the cut
    itself needs no such condition. *)
Lemma rbody_cut p eof m st minor fs x b tr x' cc :
  RBody p eof m st minor fs x b tr x' cc -> exists v, x = v ++ x'.
Proof.
  destruct 1 as [x0 ?|x0 ? ?|x0 ? ? ? ?|x0 ? ? ? ? ?|x0 body0 tr0 x1 f ? ? ? B].
  - exists []. reflexivity.
  - exists []. reflexivity.
  - exists x0. symmetry. apply app_nil_r.
  - exists x0. symmetry. apply app_nil_r.
  - destruct (body_cut _ _ _ _ _ _ _ _ B) as (v & E & _). exists v. exact E.
Qed.

(** What one segment of the consumed octets is: the start of a response
    the client read there.  The profile is the client's own
    ([Spec.lenient] under [Response.rlenient]). *)
Definition ChunkHead (u : bytes) : Prop :=
  u <> [] /\ exists ver st rs fs x', RHead rlenient u ver st rs fs x'.

Lemma resp_chunk rp eof m x r x' cc : Resp rp eof m x r x' cc ->
  exists u, x = u ++ x' /\ ChunkHead u.
Proof.
  intros H.
  inversion H as [x0 maj minor st rs fs x1 body tr x2 c0 c1 Hh Em Hb Hc]; subst.
  destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (uh & Ex & Nu & G).
  destruct (rbody_cut _ _ _ _ _ _ _ _ _ _ _ Hb) as (v & Ev).
  exists (uh ++ v). split; [rewrite Ex, Ev, app_assoc; reflexivity|].
  split; [destruct uh; [congruence|discriminate]|].
  exists (1, minor), st, rs, fs, v.
  exact (RHead_mono rp rlenient (rprofile_le_lenient rp) _ _ _ _ _ _ (G v)).
Qed.

Lemma skipped_chunk m x st x' : Skipped m x st x' -> exists u, x = u ++ x' /\ ChunkHead u.
Proof.
  intros (minor & rs & fs & x1 & b & tr & Hh & Hb & _).
  destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (uh & Ex & Nu & G).
  destruct (rbody_cut _ _ _ _ _ _ _ _ _ _ _ Hb) as (v & Ev).
  exists (uh ++ v). split; [rewrite Ex, Ev, app_assoc; reflexivity|].
  split; [destruct uh; [congruence|discriminate]|].
  exists (1, minor), st, rs, fs, v.
  exact (G v).
Qed.

(** ** The trace

    A segment is either a response the client read there, or octets it
    dropped as unowned ([HFAssoc.Unowned], the [K_extra] step). *)
Definition Seg (lv : level) (u : bytes) : Prop :=
  ChunkHead u \/ exists n, Unowned lv u n /\ n <> CStop.

Definition ReadTrace (c : ccfg) (k : cconn) : Prop :=
  exists us, c_all k = concat us ++ c_in k /\ Forall (Seg (c_lv c)) us.

Lemma readtrace_fresh c : ReadTrace c cfresh.
Proof. exists []. split; [reflexivity|exact (Forall_nil _)]. Qed.

Lemma readtrace_step c k k' : ReadTrace c k -> KStep c k k' -> ReadTrace c k'.
Proof.
  intros (us & E & F) H.
  assert (keep : forall a i, a = c_all k -> i = c_in k -> exists vs, a = concat vs ++ i /\ Forall (Seg (c_lv c)) vs)
    by (intros a i -> ->; exists us; split; [exact E|exact F]).
  destruct H as [y Eo Em|e Eo Ne|q u cl Em El Eo Ro Sa Ew|v u Rd El
                |q os r x' ck Rd Ew Cs Fi|q os r x' ck Rd Ew Cs Fi|q os st x' Rd Ew Cs Sk
                |n Rd Ew Un Nn|Em|];
    cbn [c_all c_in] in *.
  - exists us. cbn [c_all c_in]. split; [rewrite E; rewrite <- app_assoc; reflexivity|exact F].
  - exact (keep _ _ eq_refl eq_refl).
  - exact (keep _ _ eq_refl eq_refl).
  - exact (keep _ _ eq_refl eq_refl).
  - inversion Cs as [r0 x0 c0 Hr| | | | |]; subst.
    destruct (resp_chunk _ _ _ _ _ _ _ Hr) as (u & Eu & Ch).
    exists (us ++ [u]). cbn [c_all c_in]. split; [rewrite E, Eu, concat_app; cbn [concat]; rewrite app_nil_r, app_assoc; reflexivity|].
    exact (proj2 (Forall_app _ _ _) (conj F (Forall_cons _ (or_introl Ch) (Forall_nil _)))).
  - inversion Cs as [r0 x0 c0 Hr| | | | |]; subst.
    destruct (resp_chunk _ _ _ _ _ _ _ Hr) as (u & Eu & Ch).
    exists (us ++ [u]). cbn [c_all c_in]. split; [rewrite E, Eu, concat_app; cbn [concat]; rewrite app_nil_r, app_assoc; reflexivity|].
    exact (proj2 (Forall_app _ _ _) (conj F (Forall_cons _ (or_introl Ch) (Forall_nil _)))).
  - destruct (skipped_chunk _ _ _ _ Sk) as (u & Eu & Ch).
    destruct (interim_up (offers_upgrade q) st); cbn [c_all c_in];
      (exists (us ++ [u]); cbn [c_all c_in]; split;
       [rewrite E, Eu, concat_app; cbn [concat]; rewrite app_nil_r, app_assoc; reflexivity
       |exact (proj2 (Forall_app _ _ _) (conj F (Forall_cons _ (or_introl Ch) (Forall_nil _))))]).
  - exists (us ++ [c_in k]). cbn [c_all c_in]. split;
      [rewrite E, concat_app; cbn [concat]; rewrite !app_nil_r; reflexivity
      |exact (proj2 (Forall_app _ _ _) (conj F (Forall_cons _ (or_intror (ex_intro _ n (conj Un Nn))) (Forall_nil _))))].
  - exact (keep _ _ eq_refl eq_refl).
  - exact (keep _ _ eq_refl eq_refl).
Qed.

(** HS353 (the client's half, structure): everything a client has read
    past is a sequence of whole segments. *)
Theorem client_read_trace c k : KRun c cfresh k -> ReadTrace c k.
Proof.
  induction 1 as [|k1 k2 _ IH S1]; [exact (readtrace_fresh c)|exact (readtrace_step c k1 k2 IH S1)].
Qed.

(** For a [Should] client the dropped segments are blank, so the
    consumed octets are response after response with only blank filling
    between them. *)
Theorem client_read_trace_should c k : KRun c cfresh k -> obeys (c_lv c) Should ->
  exists us, c_all k = concat us ++ c_in k /\ Forall (fun u => ChunkHead u \/ blank u = true) us.
Proof.
  intros R Ob. destruct (client_read_trace c k R) as (us & E & F).
  exists us. split; [exact E|].
  refine (Forall_impl _ _ F). intros u [Ch|(n & Un & Nn)]; [left; exact Ch|right].
  destruct Un as [|B'|N]; [congruence|exact B'|destruct (N Ob)].
Qed.

(** ** HS359 and HS360: are the two guards consequences of the run?

    [HSFixed.SeenRefusalStep] asks two things of a refusal that is
    neither a limit one nor 408: that the read side was still open, and
    that octets had actually come.  HS-F151 left both undecided, and with
    them a third class of runs in [HSFixed.DomKeep] that
    [HSFixed.DomKeepSeen] does not cover.  The answer is split.

    The second guard is **free**.  [HFServerConn.MayRefuse], which every
    refusal step carries, already contains [HFServerRead.ReqBegun], and
    its first half is exactly that the octets in are not empty -- which
    is all the bridge uses the guard for: [HSLimit.step_request_exists]
    ends by deriving [s_in s = []] and contradicting it.  Blankness never
    enters. *)
Lemma mayrefuse_nonempty d e x st f : MayRefuse d e x st f -> x <> [].
Proof. intros (_ & _ & _ & Rb). exact (proj1 Rb). Qed.

Lemma step_request_ne c d k s s' i st f :
  JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
  s_log s' = s_log s ++ [Refused st f] -> length (s_log s) = i -> s_in s <> [] ->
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
  destruct (app_eq_nil _ _ Ex) as (E3 & _). exact (Bk E3).
Qed.

(** The first guard is **not** free, and what it is needed for is exactly
    one status.  [HSFixed.refusal_or_closing]'s second branch -- §8's
    permission to answer an incomplete request while the connection is
    being wound up -- only ever carries 400 or 408, so for any other
    status it dies without the guard. *)
Theorem any_refusal_method d e x st f u q cl w rest :
  ReqOctets strict u q cl -> x ++ w = u ++ rest -> MayRefuse d e x st f ->
  ~ limit st -> st <> 408 -> (e = EOpen \/ st <> 400) ->
  exists m t v x1, ReqStart lenient_req x (m, t, v) x1 /\ f = m.
Proof.
  intros Ro E My Nl N8 G.
  destruct (refusal_or_closing d e x st f My) as [Rf|(Ne & _ & [E4|E8])].
  - destruct (refusal_line (k_lim d) (k_lv d) u q cl x w rest st Ro E Rf Nl N8) as (m & t & v & x1 & S0).
    exists m, t, v, x1. split; [exact S0|exact (mayrefuse_line_method d e x st f m t v x1 My S0)].
  - exfalso. destruct G as [->|N4]; [exact (Ne eq_refl)|exact (N4 E4)].
  - exfalso. exact (N8 E8).
Qed.

(** So the guard that the run has to supply is only this one, and only
    where the status is 400. *)
Definition Seen400Step (c : scfg) (s s' : sconn) : Prop :=
  forall st f, s_log s' = s_log s ++ [Refused st f] ->
    limit st \/ st = 408 \/ st <> 400 \/ s_end s = EOpen.

Theorem seen_of_seen400 c s s' : SeenRefusalStep c s s' -> Seen400Step c s s'.
Proof.
  intros Sn st f E. destruct (Sn st f E) as [L|[E8|(Eo & _)]];
    [left; exact L|right; left; exact E8|right; right; right; exact Eo].
Qed.

(** HS332 again, with that weaker guard in place of both. *)
Theorem path_refusal_method_400 c d k s ss i st f q : LimitsOk (k_lim d) ->
  JPathG NoDriftStep (BothStep RefusalStep Seen400Step) c d (k, s) ss ->
  nth_error (s_log s) i = Some (Refused st f) -> st <> 408 ->
  nth_error (c_sent k) i = Some q -> f = req_method q.
Proof.
  intros Lo G N N8 Q.
  assert (PD : JPathD c d (k, s) ss).
  { apply (proj1 (jpathg_jpathd c d (k, s) ss)).
    exact (jpathg_both_left NoDriftStep RefusalStep Seen400Step c d (k, s) ss G). }
  destruct (Nat.eq_dec st 413) as [->|N13]; [exact (path_limit_method c d k s ss i 413 f q Lo PD N ltac:(left; reflexivity) Q)|].
  destruct (Nat.eq_dec st 414) as [->|N14]; [exact (path_limit_method c d k s ss i 414 f q Lo PD N ltac:(right; left; reflexivity) Q)|].
  destruct (Nat.eq_dec st 431) as [->|N31]; [exact (path_limit_method c d k s ss i 431 f q Lo PD N ltac:(right; right; reflexivity) Q)|].
  assert (Nl : ~ limit st) by (intros [X|[X|X]]; [exact (N13 X)|exact (N14 X)|exact (N31 X)]).
  destruct (jpathg_refused_step NoDriftStep (BothStep RefusalStep Seen400Step) c d (k, s) ss i st f G N)
    as (kt & t & t' & R & S1 & B1 & F1 & (Rs1 & Sn1) & El & Li & (w & Ew)).
  cbn [fst snd] in Ew.
  destruct (Sn1 st f El) as [Li1|[E8|G4]]; [destruct (Nl Li1)|destruct (N8 E8)|].
  destruct (refusal_step_shape d t t' st f S1 El) as (Mr & Ea & My).
  destruct (step_request_ne c d kt t t' i st f R S1 B1 F1 El Li (mayrefuse_nonempty d (s_end t) (s_in t) st f My)) as (q0 & Q0).
  assert (Q1 : nth_error (c_sent kt) i = Some q).
  { rewrite Ew, nth_error_app1 in Q by (apply nth_error_Some; rewrite Q0; discriminate). exact Q. }
  destruct (step_request_text c d kt t t' i q st f R S1 B1 F1 El Li Q1) as (u0 & cl0 & w0 & rest0 & Ui & Ex).
  assert (G5 : s_end t = EOpen \/ st <> 400)
    by (destruct G4 as [N4|Eo]; [right; exact N4|left; exact Eo]).
  destruct (any_refusal_method d (s_end t) (s_in t) st f u0 q cl0 w0 rest0 Ui Ex My Nl N8 G5)
    as (m & tt0 & v0 & x1 & S0 & Ef).
  destruct (step_request_start c d kt t t' i q st f R S1 B1 F1 El Li Q1) as (y & tt1 & v1 & x2 & Sq1).
  rewrite Ef. exact (eq_sym (reqstart_one _ _ _ _ _ _ _ _ _ _ Sq1 (reqstart_more _ _ _ _ y S0))).
Qed.

Theorem path_head_known_400 c d k s ss : LimitsOk (k_lim d) ->
  JPathG NoDriftStep (BothStep RefusalStep Seen400Step) c d (k, s) ss ->
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> st <> 408) ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  HeadKnown k s.
Proof.
  intros Lo G N8 Id i a m q N Fa Q Hq.
  destruct a as [q0|st f|m0]; cbn [framed] in Fa; [discriminate Fa| |].
  - injection Fa as Ef. subst m. rewrite <- Hq.
    exact (path_refusal_method_400 c d k s ss i st f q Lo G N (N8 i st f N) Q).
  - injection Fa as Ef. subst m. destruct (Id i m0 q N Q Hq).
Qed.

Theorem path_strict_400 c d k s ss : LimitsOk (k_lim d) ->
  JPathG NoDriftStep (BothStep RefusalStep Seen400Step) c d (k, s) ss ->
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> st <> 408) ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s).
Proof.
  intros Lo G N8 Id. pose proof (path_head_known_400 c d k s ss Lo G N8 Id) as Hk.
  assert (PD : JPathD c d (k, s) ss).
  { apply (proj1 (jpathg_jpathd c d (k, s) ss)).
    exact (jpathg_both_left NoDriftStep RefusalStep Seen400Step c d (k, s) ss G). }
  pose proof (jpathd_jrund c d (k, s) ss PD) as RD.
  pose proof (conn_framings c d k s (jrund_jrun _ _ _ _ RD) Hk) as Fr.
  split; [exact Fr|]. split; [exact (strict_attrib_nodrift c d k s RD Fr)|].
  intros Lv. exact (sim_attrib_nodrift c d k s RD Fr Lv).
Qed.

(** The domain of HS341 with the weaker guard, and the YES on it.  The
    class HS-F151 left outside [HSFixed.DomKeepSeen] therefore shrinks to
    one case: a 400 refusal made after the read side had closed, which is
    §8's branch and so the question HS323 hands to HF. *)
Definition DomKeep400 (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  LimitsOk (k_lim d) /\
  JPathG NoDriftStep (BothStep (BothStep RefusalStep CloseOn408) Seen400Step) c d b ss.

Theorem dom_keep_seen_400 c d b ss : DomKeepSeen c d b ss -> DomKeep400 c d b ss.
Proof.
  intros (Lo & G). split; [exact Lo|].
  refine (jpathg_weaken NoDriftStep NoDriftStep
            (BothStep (BothStep RefusalStep CloseOn408) SeenRefusalStep)
            (BothStep (BothStep RefusalStep CloseOn408) Seen400Step) c d b ss _ _ G);
    [intros c0 k k' Hp; exact Hp|].
  intros d0 s s' (Hq & Sn). exact (conj Hq (seen_of_seen400 d0 s s' Sn)).
Qed.

Theorem dom_keep_400_strict c d k s ss : DomKeep400 c d (k, s) ss ->
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> st <> 408) ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s).
Proof.
  intros (Lo & G) N8 Id.
  refine (path_strict_400 c d k s ss Lo _ N8 Id).
  refine (jpathg_weaken NoDriftStep NoDriftStep
            (BothStep (BothStep RefusalStep CloseOn408) Seen400Step)
            (BothStep RefusalStep Seen400Step) c d (k, s) ss _ _ G);
    [intros c0 k0 k' Hp; exact Hp|].
  intros d0 s0 s' ((Hq & _) & Sn). exact (conj Hq Sn).
Qed.

(** ** HS-F160: what each segment is

    [ReadTrace] says the consumed octets split into segments, but not
    which record each one is of, nor which kind of step consumed it, so
    the two splittings are not yet matched up.  The trace below keeps
    that: each segment is one of three things -- a response the client
    read and filed, with the number and the record it filed
    ([CS_got]); a response it refused and skipped over ([CS_skipped]);
    or octets it dropped as unowned ([CS_dropped]).  The interim and the
    final ones are told apart by the record's own status
    ([Response.interim]), so three tags are enough.

    What is still missing is the one thing [HSRHead.GotPlaced] names: the
    octet interval each segment occupies, matched against the server's
    group boundaries.  That is the next round's work, and SD-II's
    [SOResp.Piece] is where the group side of it already is. *)
Inductive CSeg (lv : level) (k : cconn) : bytes -> Prop :=
| CS_got i r u : In (i, r) (c_got k) -> ChunkHead u -> CSeg lv k u
| CS_skipped u : ChunkHead u -> CSeg lv k u
| CS_dropped u n : Unowned lv u n -> n <> CStop -> CSeg lv k u.

Definition CTrace (c : ccfg) (k : cconn) : Prop :=
  exists us, c_all k = concat us ++ c_in k /\ Forall (CSeg (c_lv c) k) us.

Lemma cseg_seg lv k u : CSeg lv k u -> Seg lv u.
Proof.
  destruct 1 as [i r u0 _ Ch|u0 Ch|u0 n Un Nn];
    [left; exact Ch|left; exact Ch|right; exists n; exact (conj Un Nn)].
Qed.

Lemma ctrace_readtrace c k : CTrace c k -> ReadTrace c k.
Proof.
  intros (us & E & F). exists us. split; [exact E|].
  refine (Forall_impl _ _ F). intros u H. exact (cseg_seg _ _ _ H).
Qed.

(** Records are only added, so a segment stays a segment of the next
    state. *)
Lemma kstep_got c k k' : KStep c k k' -> exists gs, c_got k' = c_got k ++ gs.
Proof.
  destruct 1 as [y Eo Em|e Eo Ne|q u cl Em El Eo Ro Sa Ew|v u Rd El
                |q os r x' ck Rd Ew Cs Fi|q os r x' ck Rd Ew Cs Fi|q os st x' Rd Ew Cs Sk
                |n Rd Ew Un Nn|Em|];
    cbn [c_got]; try (exists []; symmetry; apply app_nil_r).
  - exists [(c_owner k, r)]. reflexivity.
  - exists [(c_owner k, r)]. reflexivity.
  - destruct (interim_up (offers_upgrade q) st); cbn [c_got]; exists []; symmetry; apply app_nil_r.
Qed.

Lemma cseg_mono lv k k' u : (exists gs, c_got k' = c_got k ++ gs) -> CSeg lv k u -> CSeg lv k' u.
Proof.
  intros (gs & Eg). destruct 1 as [i r u0 I0 Ch|u0 Ch|u0 n Un Nn];
    [exact (CS_got lv k' i r u0 ltac:(rewrite Eg; apply in_or_app; left; exact I0) Ch)
    |exact (CS_skipped lv k' u0 Ch)|exact (CS_dropped lv k' u0 n Un Nn)].
Qed.

Lemma ctrace_fresh c : CTrace c cfresh.
Proof. exists []. split; [reflexivity|exact (Forall_nil _)]. Qed.

Lemma ctrace_step c k k' : CTrace c k -> KStep c k k' -> CTrace c k'.
Proof.
  intros (us & E & F0) H.
  assert (F : Forall (CSeg (c_lv c) k') us)
    by (refine (Forall_impl _ _ F0); intros u X; exact (cseg_mono _ k k' u (kstep_got c k k' H) X)).
  assert (keep : forall a i, a = c_all k -> i = c_in k -> exists vs, a = concat vs ++ i /\ Forall (CSeg (c_lv c) k') vs)
    by (intros a i -> ->; exists us; split; [exact E|exact F]).
  destruct H as [y Eo Em|e Eo Ne|q u cl Em El Eo Ro Sa Ew|v u Rd El
                |q os r x' ck Rd Ew Cs Fi|q os r x' ck Rd Ew Cs Fi|q os st x' Rd Ew Cs Sk
                |n Rd Ew Un Nn|Em|];
    cbn [c_all c_in] in *.
  - exists us. cbn [c_all c_in]. split; [rewrite E; rewrite <- app_assoc; reflexivity|exact F].
  - exact (keep _ _ eq_refl eq_refl).
  - exact (keep _ _ eq_refl eq_refl).
  - exact (keep _ _ eq_refl eq_refl).
  - inversion Cs as [r0 x0 c0 Hr| | | | |]; subst.
    destruct (resp_chunk _ _ _ _ _ _ _ Hr) as (u & Eu & Ch).
    exists (us ++ [u]). cbn [c_all c_in]. split; [rewrite E, Eu, concat_app; cbn [concat]; rewrite app_nil_r, app_assoc; reflexivity|].
    refine (proj2 (Forall_app _ _ _) (conj F (Forall_cons _ _ (Forall_nil _)))).
    refine (CS_got _ _ (c_owner k) r u _ Ch). cbn [c_got]. apply in_or_app. right. left. reflexivity.
  - inversion Cs as [r0 x0 c0 Hr| | | | |]; subst.
    destruct (resp_chunk _ _ _ _ _ _ _ Hr) as (u & Eu & Ch).
    exists (us ++ [u]). cbn [c_all c_in]. split; [rewrite E, Eu, concat_app; cbn [concat]; rewrite app_nil_r, app_assoc; reflexivity|].
    refine (proj2 (Forall_app _ _ _) (conj F (Forall_cons _ _ (Forall_nil _)))).
    refine (CS_got _ _ (c_owner k) r u _ Ch). cbn [c_got]. apply in_or_app. right. left. reflexivity.
  - destruct (skipped_chunk _ _ _ _ Sk) as (u & Eu & Ch).
    destruct (interim_up (offers_upgrade q) st); cbn [c_all c_in];
      (exists (us ++ [u]); cbn [c_all c_in]; split;
       [rewrite E, Eu, concat_app; cbn [concat]; rewrite app_nil_r, app_assoc; reflexivity
       |exact (proj2 (Forall_app _ _ _) (conj F (Forall_cons _ (CS_skipped _ _ u Ch) (Forall_nil _))))]).
  - exists (us ++ [c_in k]). cbn [c_all c_in]. split;
      [rewrite E, concat_app; cbn [concat]; rewrite !app_nil_r; reflexivity
      |exact (proj2 (Forall_app _ _ _) (conj F (Forall_cons _ (CS_dropped _ _ (c_in k) n Un Nn) (Forall_nil _))))].
  - exact (keep _ _ eq_refl eq_refl).
  - exact (keep _ _ eq_refl eq_refl).
Qed.

Theorem client_ctrace c k : KRun c cfresh k -> CTrace c k.
Proof.
  induction 1 as [|k1 k2 _ IH S1]; [exact (ctrace_fresh c)|exact (ctrace_step c k1 k2 IH S1)].
Qed.

(** ** HS-F162: the two sources of a 400 at the end of a connection

    [Seen400Step] lets a 400 through only where the read side is still
    open, and the §8 permission is one reason a 400 may be made after it
    has closed -- but not the only one: [HFServerRead.ServerSays] refuses
    through [HFServerRead.Refusal] as well, and that constructor says
    nothing about the ending.  So the two are kept apart here, and only
    the §8 one is the question HS323 hands to HF. *)
Theorem close_400_cases d e x f : MayRefuse d e x 400 f ->
  Refusal (k_lim d) (k_lv d) x 400 \/ (e <> EOpen /\ NoRequest x /\ ReqBegun (k_lv d) x).
Proof.
  intros My. destruct (refusal_or_closing d e x 400 f My) as [Rf|(Ne & Nr & _)];
    [left; exact Rf|right]. split; [exact Ne|]. split; [exact Nr|].
  exact (proj2 (proj2 (proj2 My))).
Qed.

(** An ordinary refusal of 400 does not need the read side at all, so it
    is not the §8 case: on octets that are a prefix of a request, or hold
    one, it was decided with the request-line in. *)
Theorem close_400_ordinary lim lv u q cl x w rest : ReqOctets strict u q cl -> x ++ w = u ++ rest ->
  Refusal lim lv x 400 -> exists m t v x1, ReqStart lenient_req x (m, t, v) x1.
Proof.
  intros Ro E Rf.
  exact (refusal_line lim lv u q cl x w rest 400 Ro E Rf
           ltac:(intros [X|[X|X]]; discriminate X) ltac:(discriminate)).
Qed.
