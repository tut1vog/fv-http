(** * HF-O51: a server's limits and its refusals before the method (RFC 9112 §3; RFC 9110 §5.4, §9.3.2, §15.5.9, §15.5.14, §15.5.15)

    HS291 ([HSIdle], PR #706) reached a run of two [Should] ends where the
    responses are misfiled: the server met a limit it answers with 414
    when two octets of a request line were in, framed that 414 for a
    method that is not HEAD, gave it content and read on; the request was
    a HEAD.  This file is HF's review of what made the run possible.

    - [HFServerRead.limits] is any predicate: [lim st u] says the limit
      answered with [st] was met with [u] in.  RFC 9112 §3 asks a 414 of
      "a server that receives a request-target longer than any URI it
      wishes to parse"; RFC 9110 §5.4 a 4xx (431, RFC 6585 §5) of one that
      "receives a request header field line, field value, or set of
      fields larger than it wishes to process"; RFC 9110 §15.5.14 a 413
      for "request content ... larger than the server is willing or able
      to process".  How large is the server's to choose; that the object
      has come is not.  [LimitBasis] states the object each status rests
      on: for 414, the request-target has begun after a method that is
      fixed ([Basis414]), and at [Should] the request line received is
      over the 8000 octets that §3 RECOMMENDS a recipient support; for
      431, the request line is in and a field line has begun
      ([Basis431]); for 413, the header section is in and its framing
      says content follows ([Basis413]).  [LimitsOk] is a condition on a
      server's configuration: every limit it has rests on its object.
      The base relation is not changed: a server whose limits are not
      [LimitsOk] is in HF's domain and not in the RFC's
      ([short_not_ok]).
    - [HFDuplex.AnswersFor] read the method from a complete request line
      only.  A 414 is for a request line that is not complete, so a
      HEAD with a long target could only be answered as if it were not a
      HEAD.  It now also allows the method fixed by what has come
      ([HFDuplex.MethodFixed]): a widening, so every earlier run is still
      a run ([HFDuplex.refused_method] and [HFServerConn.idle_framed] keep
      their statements).
    - [RfcEntry]: two conditions on the step that logs a refusal.  It is
      framed for the method fixed by what has come, if one is
      (RFC 9112 §6.3 item 1 frames a response by its request's method;
      RFC 9110 §9.3.2: no content in a response to HEAD).  And at
      [Should], a 408 ends the connection (RFC 9110 §15.5.9: the server
      SHOULD send "close", "since 408 implies that the server has decided
      to close the connection rather than continue waiting").
    - [RPath c ss]: a run of [SStep] whose every step keeps [RfcEntry]
      ([rpath_spath]); [RfcServer c ss] adds [LimitsOk].  This is the part
      of the RFC-conforming domain this review is about, as a predicate on
      HF's runs, as [HFExpectConn.EPath] is.

    What it gives:
    - [rfc_limit_framed]: a 413, 414 or 431 in the log of an [RfcServer]
      run was framed for the method that every request line its message
      can still become has; [rfc_limit_head]: for a message that can
      still be a HEAD, it is framed for HEAD, and a refusal framed for
      HEAD has no content ([HFDuplex.refused_framing]);
    - [rfc_late_halts]: at [Should], a 408 is the last entry, the
      connection is due to close, and nothing more is read;
    - [no_limits_ok], [rfc_answers], [rfc_quiet]: the conditions take
      nothing away that the RFC allows: a server without limits has
      [LimitsOk], the framing [RfcEntry] asks for is always one
      [AnswersFor] allows, and a step that logs nothing is unconstrained;
    - [he_unfixed], [short_not_ok]: with "HE" in, no method is fixed, so
      no limit met there has its basis: the configuration of HS291 is
      outside [LimitsOk].

    What is left (O51d): a refusal decided before any method is fixed
    (400, 301 on a request line that can no longer be valid, 408 below
    [Should]) has no method to be framed for; whether its content breaks
    RFC 9110 §9.3.2 depends on what the message turns out to be, which
    the server does not know when it decides.  That is a condition on the
    joint run, against the client's request, not on the server's step:
    HS's [HSRefuse.HeadKnown] is such a condition, slightly stronger (it
    asks for the HEAD framing, where §9.3.2 asks only for no content).

    No axiom. *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Sound Exec Response HFContext HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFUri.
Import ListNotations.

(** ** The object a limit rests on *)
(** The request-target has begun: after any empty lines and whitespace,
    a method, whitespace, and at least one octet of the target. *)
Definition TargetBegun (u : bytes) : Prop :=
  exists e w0 m w1 t0 z, u = e ++ w0 ++ m ++ w1 ++ t0 ++ z /\ blank e = true /\ forallb is_lenient_ws w0 = true /\
    m <> [] /\ forallb is_tchar m = true /\ w1 <> [] /\ forallb is_lenient_ws w1 = true /\
    t0 <> [] /\ forallb (fun b => negb (is_lenient_ws b) && negb (byte_eqb b LF)) t0 = true.
(** More than [n] octets of the request line are in. *)
Definition LineOver (n : nat) (u : bytes) : Prop :=
  exists e l z, u = e ++ l ++ z /\ blank e = true /\ forallb (fun b => negb (byte_eqb b LF)) l = true /\ n < length l.
Definition Basis414 (lv : level) (u : bytes) : Prop :=
  (exists m, MethodFixed u m) /\ TargetBegun u /\ (obeys lv Should -> LineOver 8000 u).
Definition Basis431 (u : bytes) : Prop :=
  exists rl x1 b x2, ReqStart lenient_req u rl x1 /\ x1 = b :: x2 /\ b <> CR /\ b <> LF.
(** A Content-Length with a digit other than 0. *)
Definition nonzero_cl (fs : list field) : bool :=
  existsb (fun v => negb (forallb (fun b => byte_eqb b x30) v)) (field_values s_content_length fs).
Definition Basis413 (u : bytes) : Prop :=
  exists m t v fs x1, Head lenient_req u (m, t, v) fs x1 /\ req_kind m fs <> KEmpty /\ (req_kind m fs = KCount -> nonzero_cl fs = true).
Definition LimitBasis (lv : level) (st : nat) (u : bytes) : Prop :=
  (st = 414 -> Basis414 lv u) /\ (st = 431 -> Basis431 u) /\ (st = 413 -> Basis413 u).
Definition LimitsOk (lv : level) (lim : limits) : Prop := forall st u, limit st -> lim st u -> LimitBasis lv st u.

Lemma no_limits_ok lv : LimitsOk lv no_limits.
Proof. intros st u _ []. Qed.

(** At [Should], a 414 is for a request line over 8000 octets. *)
Theorem should_414_long lv u : obeys lv Should -> Basis414 lv u -> 8000 < length u.
Proof.
  intros O (_ & _ & L). destruct (L O) as (e & l & z & -> & _ & _ & N). rewrite !length_app. lia.
Qed.

(** ** The method a limit leaves fixed *)
Lemma method_fixed_start x m t v x1 : ReqStart lenient_req x (m, t, v) x1 -> MethodFixed x m.
Proof.
  intros R. split; [exists [], t, v, x1; rewrite app_nil_r; exact R|].
  intros y m' t' v' x2 R'. exact (eq_sym (reqstart_one _ _ _ _ _ _ _ _ _ _ (reqstart_more _ _ _ _ y R) R')).
Qed.

Lemma blank_crlf x : blank x = true -> forall b, In b x -> b = CR \/ b = LF.
Proof.
  revert x. fix IH 1. intros [|a [|b r]] B c I; [destruct I| discriminate B|].
  cbn [blank] in B. apply andb_true_iff in B as [B R]. apply andb_true_iff in B as [Ba Bb].
  apply byte_eqb_eq in Ba, Bb. subst a b. destruct I as [<-|[<-|I]]; [left; reflexivity|right; reflexivity|exact (IH r R c I)].
Qed.

Lemma begun_not_blank u z : TargetBegun u -> blank (u ++ z) = false.
Proof.
  intros (e & w0 & m & w1 & t0 & z0 & -> & _ & _ & Nm & Tm & _). destruct (blank _) eqn:B; [exfalso|reflexivity].
  destruct m as [|a m]; [exact (Nm eq_refl)|]. cbn [forallb] in Tm. apply andb_true_iff in Tm as [Ta _].
  assert (I : In a (((e ++ w0 ++ (a :: m) ++ w1 ++ t0 ++ z0) ++ z))).
  { apply in_or_app. left. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  destruct (blank_crlf _ B a I) as [->| ->]; vm_compute in Ta; discriminate Ta.
Qed.

(** Every limit, once it rests on its object, leaves the method fixed, and
    no blank input. *)
Theorem basis_fixed lv st u z : limit st -> LimitBasis lv st u -> (exists m, MethodFixed u m) /\ blank (u ++ z) = false.
Proof.
  intros L (B4 & B1 & B3). destruct L as [-> | [-> | ->]].
  - destruct (B3 eq_refl) as (m & t & v & fs & x1 & H & _). destruct (Head_start _ _ _ _ _ H) as (x2 & R).
    split; [exists m; exact (method_fixed_start _ _ _ _ _ R)|].
    destruct (blank _) eqn:B; [|reflexivity]. destruct (blank_no_start _ _ _ _ B (reqstart_more _ _ _ _ z R)).
  - destruct (B4 eq_refl) as (F & T & _). split; [exact F|exact (begun_not_blank _ _ T)].
  - destruct (B1 eq_refl) as ([[m t] v] & x1 & b & x2 & R & _). split; [exists m; exact (method_fixed_start _ _ _ _ _ R)|].
    destruct (blank _) eqn:B; [|reflexivity]. destruct (blank_no_start _ _ _ _ B (reqstart_more _ _ _ _ z R)).
Qed.

(** ** The steps that log a refusal *)
Definition RfcEntry (lv : level) (x : bytes) (a : entry) (m : smode) (b : bool) : Prop :=
  match a with
  | Refused st f => (blank x = false -> forall f', MethodFixed x f' -> f = f') /\ (st = 408 -> obeys lv Should -> m = Halted /\ b = true)
  | _ => True
  end.
Definition RfcStep (c : scfg) (s s' : sconn) : Prop :=
  forall a, s_log s' = s_log s ++ [a] -> RfcEntry (k_lv c) (s_in s) a (s_mode s') (s_due s').

Inductive RPath (c : scfg) : list sconn -> Prop :=
| RP_one : RPath c [sfresh]
| RP_step s ss s' : RPath c (s :: ss) -> SStep c s s' -> RfcStep c s s' -> RPath c (s' :: s :: ss).
Definition RfcServer (c : scfg) (ss : list sconn) : Prop := LimitsOk (k_lv c) (k_lim c) /\ RPath c ss.

Lemma rpath_srun c s ss : RPath c (s :: ss) -> SRun c sfresh s.
Proof.
  remember (s :: ss) as l eqn:El. intros P. revert s ss El.
  induction P as [|s0 ss0 s' P IH H _]; intros s1 ss1 El; injection El as E1 E2; subst; [apply SR_here|].
  exact (SR_step _ _ _ _ (IH _ _ eq_refl) H).
Qed.

(** What is not a refusal logged is not constrained. *)
Theorem rfc_quiet c s s' : s_log s' = s_log s -> RfcStep c s s'.
Proof.
  intros E a E'. rewrite E in E'. apply (f_equal (@length _)) in E'. rewrite length_app in E'. cbn in E'. lia.
Qed.

(** The framing asked for is always one the server may choose. *)
Theorem rfc_answers x m : blank x = false -> MethodFixed x m -> AnswersFor x m.
Proof.
  intros B F. split.
  - intros m' t v x1 R. symmetry. apply (proj2 F [] m' t v x1). rewrite app_nil_r. exact R.
  - intros _. right. split; assumption.
Qed.

(** A refusal in the log: where it was decided. *)
Lemma log_refusal c s ss st f : RPath c (s :: ss) -> In (Refused st f) (s_log s) ->
  exists e x m b, MayRefuse c e x st f /\ RfcEntry (k_lv c) x (Refused st f) m b.
Proof.
  remember (s :: ss) as l eqn:El. intros P. revert s ss El.
  induction P as [|s0 ss0 s' P IH H Rs]; intros s1 ss1 El I0; injection El as E1 E2; subst; [destruct I0|].
  destruct H as [y _ _|e0 _ _|a m z b O R0 En|m z _ _|a ws w k0 cl _ _ _ _ _ _ _ _ _ _|a ws w _ _ _ _ _ _ _|q r t k0 cl _ _ _ _ _ _ _ _ _ _|v u _ _|_|_];
    cbn [s_log] in I0; try exact (IH _ _ eq_refl I0).
  apply in_app_or in I0 as [I0|[I0|[]]]; [exact (IH _ _ eq_refl I0)|subst a].
  pose proof (Rs (Refused st f) eq_refl) as Re. cbn [s_in s_mode s_due] in Re.
  exists (s_end s0), (s_in s0), m, b. split; [|exact Re]. inversion En; subst; assumption.
Qed.

(** A limit refusal of an [RfcServer] run was framed for the method that
    every request line its message can still become has. *)
Theorem rfc_limit_framed c s ss st f : RfcServer c (s :: ss) -> In (Refused st f) (s_log s) -> limit st ->
  exists x, AnswersFor x f /\ blank x = false /\ forall y m' t v x1, ReqStart lenient_req (x ++ y) (m', t, v) x1 -> m' = f.
Proof.
  intros [Lo P] I0 L. destruct (log_refusal _ _ _ _ _ P I0) as (e & x & m & b & (Sy & A & _) & (Fr & _)).
  exists x. split; [exact A|].
  assert (St : Stopped (k_lim c) st x).
  { inversion Sy as [| st0 Rf| |a0 _ _ _ Ia _|]; subst.
    - exact (proj1 (proj2 Rf) L).
    - exfalso. destruct Ia as [X|[X|X]]; [discriminate X|injection X as X|injection X as X];
        subst; destruct L as [X|[X|X]]; discriminate X. }
  destruct St as (u & z & -> & Lu & _). destruct (basis_fixed _ _ _ z L (Lo _ _ L Lu)) as ((m0 & _ & U) & Bx).
  split; [exact Bx|]. intros y m' t v x1 R.
  assert (E0 : m' = m0) by (rewrite <- app_assoc in R; exact (U _ _ _ _ _ R)).
  subst m'. symmetry. apply (Fr Bx). split; [exists y, t, v, x1; exact R|].
  intros y' m'' t' v' x1' R'. rewrite <- app_assoc in R'. exact (U _ _ _ _ _ R').
Qed.

(** So a message that can still be a HEAD is refused, at a limit, as a
    HEAD: with no content. *)
Corollary rfc_limit_head c s ss st f : RfcServer c (s :: ss) -> In (Refused st f) (s_log s) -> limit st ->
  exists x, AnswersFor x f /\ ((exists y t v x1, ReqStart lenient_req (x ++ y) (s_HEAD, t, v) x1) -> f = s_HEAD /\ no_body f st = true).
Proof.
  intros P I0 L. destruct (rfc_limit_framed _ _ _ _ _ P I0 L) as (x & A & _ & F). exists x. split; [exact A|].
  intros (y & t & v & x1 & R). pose proof (F _ _ _ _ _ R) as <-. split; [reflexivity|].
  assert (I1 : In st [301; 400; 408; 411; 413; 414; 417; 431; 501; 505]) by (destruct L as [-> | [-> | ->]]; cbn; tauto).
  rewrite (proj2 (refused_framing s_HEAD st I1)). apply bytes_eqb_eq. reflexivity.
Qed.

(** ** A 408 at [Should] ends the connection *)
Lemma halted_due c s s' : SStep c s s' -> s_mode s = Halted -> s_mode s' = Halted /\ s_log s' = s_log s /\ s_due s' = s_due s.
Proof.
  intros H M. destruct H as [y _ _|e0 _ _|a m z b O R0 En|m z O R0|a ws w k0 cl _ _ _ _ _ _ _ _ _ _|a ws w _ _ _ _ _ _ _|q r t k0 cl _ _ Mq _ _ _ _ _ _ _|v u _ _|_|_];
    cbn [s_mode s_log s_due]; rewrite ?M; try (split; [reflexivity|split; reflexivity]).
  - rewrite M in R0. destruct (halted_stays _ _ _ _ _ _ _ R0) as (X & _). discriminate X.
  - rewrite M in R0. destruct (halted_stays _ _ _ _ _ _ _ R0) as (_ & -> & _). auto.
  - destruct cl; auto.
  - rewrite M in Mq. discriminate Mq.
Qed.

Theorem rfc_late_halts c s ss f : obeys (k_lv c) Should -> RPath c (s :: ss) -> In (Refused 408 f) (s_log s) ->
  (exists l, s_log s = l ++ [Refused 408 f]) /\ s_mode s = Halted /\ s_due s = true.
Proof.
  intros O. remember (s :: ss) as l eqn:El. intros P. revert s ss El.
  induction P as [|s0 ss0 s' P IH H Rs]; intros s1 ss1 El I0; [injection El as <- <-; destruct I0|injection El as <- <-].
  assert (Old : In (Refused 408 f) (s_log s0) -> (exists l, s_log s' = l ++ [Refused 408 f]) /\ s_mode s' = Halted /\ s_due s' = true).
  { intros I1. destruct (IH _ _ eq_refl I1) as (Lg & M & D). destruct (halted_due _ _ _ H M) as (M' & L' & D').
    rewrite L', M', D'. auto. }
  destruct H as [y Ee Ge|e0 Ee Ne|a m z b O0 R0 En|m z O0 R0|a ws w k0 cl O0 L0 N0 Rp Tn Cc Cd To Sa Pf|a ws w O0 L0 N0 Ls Rp Sa Sw Pf|q r t k0 cl O0 L0 Mq Dq Pf Rt Tn Ii Cc Cl|v u L0 O0|G0|G0];
    cbn [s_log] in I0 |- *; try exact (Old I0).
  apply in_app_or in I0 as [I0|[I0|[]]]; [exact (Old I0)|subst a].
  destruct (Rs (Refused 408 f) eq_refl) as (_ & X). cbn [s_mode s_due] in X. destruct (X eq_refl O) as (-> & ->).
  cbn [s_mode s_due]. split; [exists (s_log s0); reflexivity|auto].
Qed.

(** ** HS291's limit *)
Local Open Scope string_scope.
Local Open Scope list_scope.
(** With "HE" in, the request line can be a HEAD's or another's. *)
Lemma he_unfixed m : ~ MethodFixed (B "HE") m.
Proof.
  intros [_ F].
  destruct (head_pre_sound lenient_req 64 (B "HE" ++ B "AD / HTTP/1.1" ++ [CR; LF; CR; LF]) (B "HEAD", B "/", (1, 1)) [] ltac:(vm_compute; reflexivity)) as (x1 & R1).
  destruct (head_pre_sound lenient_req 64 (B "HE" ++ B "X / HTTP/1.1" ++ [CR; LF; CR; LF]) (B "HEX", B "/", (1, 1)) [] ltac:(vm_compute; reflexivity)) as (x2 & R2).
  pose proof (F _ _ _ _ _ R1) as E1. pose proof (F _ _ _ _ _ R2) as E2. rewrite <- E1 in E2. vm_compute in E2. discriminate E2.
Qed.

Theorem short_not_ok lv lim st : limit st -> lim st (B "HE") -> ~ LimitsOk lv lim.
Proof.
  intros L M Ok. destruct (basis_fixed _ _ _ [] L (Ok _ _ L M)) as ((m & F) & _). exact (he_unfixed m F).
Qed.
