(** * HF-O51: a server's limits and its refusals before the method (RFC 9112 §3, §6.3; RFC 9110 §5.4, §9.3.2, §15.5.14, §15.5.15)

    HS291 ([HSIdle], PR #706) reached a run of two [Should] ends where the
    responses are misfiled: the server met a limit it answers with 414
    when two octets of a request line were in, framed that 414 for a
    method that is not HEAD, gave it content and read on; the request was
    a HEAD.  This file is HF's review of what made the run possible.  The
    texts are those of RFC 9110 and RFC 9112, not of RFC 7230 to 7235
    (HF-F103: RFC 7231 §6.5.7 asked a server to send "close" with a 408;
    RFC 9110 §15.5.9 no longer does).

    - The limits.  [HFServerRead.limits] is any predicate: [lim st u] says
      the limit answered with [st] was met with [u] in.  That is the
      server's judgement that an object exceeds what it is willing to
      process ([LimitExceeded]): an external contract, as HF keeps it, of
      the server's configuration and resources, which HF does not
      decide.  What RFC 9112 §3, RFC 9110 §5.4 and §15.5.14 do decide is
      that the object exists: [LimitBasis] is that necessary condition,
      not a sufficient one.  414: the request-target has begun after a
      method that is fixed ([Basis414]); 431 (RFC 6585 §5): the request line
      is in and a field line has begun ([Basis431]); 413: the request line is in
      ([Basis413]).  [LimitsOk] asks every limit to rest on its object.
      The minimal request line a recipient supports (RFC 9112 §3,
      RECOMMENDED: 8000 octets) is about the request line, not the
      target: a configuration condition of its own ([LineSupport]), not
      part of [LimitBasis] (HF-F104).
    - [HFDuplex.AnswersFor] read the method from a complete request line
      only.  A 414 is often for a request line that is not complete, so a
      HEAD with a long target could only be answered as if it were not a
      HEAD.  It now also allows the method fixed by what has come
      ([HFDuplex.MethodFixed]): a widening, so every earlier run is still
      a run.
    - [RefusalEntry]: on the step that logs a refusal, it is framed for
      the method fixed by what has come, if one is (RFC 9112 §6.3 item 1;
      RFC 9110 §9.3.2).  [RefusalPath c ss]: a run of [SStep] whose every
      step keeps it; [RfcRefusalPath c ss] adds [LimitsOk].  These are
      the refusal and limit conditions this review states, on HF's runs,
      as [HFExpectConn.EPath] is: not the whole of a conforming server
      (HF-F107; what they leave out is in docs/hf-o51-v1.md).
    - [CloseOn408]: a policy, not an RFC 9110 duty: a 408 for a request
      ends the connection.  [late_halts] is what it gives.  The
      connection's own 408 on an idle connection ([HFSeq.Idled],
      [HFServerConn.E_idle]) ends it in every run, as HS-O44 decided.

    What it gives:
    - [refusal_source]: the [i]-th entry of the log, a refusal, was made by
      a step of the run, on the input then; under [RfcRefusalPath] a limit
      met there rests on its object, and, if that input can still become a
      HEAD, the refusal was framed for HEAD, with no content
      ([rfc_limit_head]);
    - [limit_run]: a run that meets a 414 limit and keeps every condition;
    - [no_limits_ok], [rfc_answers], [refusal_quiet]: a server without
      limits has [LimitsOk], the framing asked for is always one
      [AnswersFor] allows, and a step that logs nothing is unconstrained;
    - [he_unfixed], [short_not_ok]: with "HE" in, no method is fixed, so
      no limit met there has its basis: HS291's configuration is outside
      [LimitsOk].

    What is left (O51d): a refusal decided before any method is fixed has
    no method to be framed for; whether its content breaks RFC 9110
    §9.3.2 depends on what the message turns out to be, which the server
    does not know when it decides.  That is a condition on the joint run,
    against the client's request: HS's [HSRefuse.HeadKnown] is one,
    slightly stronger (it asks for the HEAD framing, where §9.3.2 asks
    only for no content).

    No axiom. *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Sound Complete Exec Response HFContext HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFUri.
Import ListNotations.

(** ** The object a limit rests on *)
(** The server's judgement that the object exceeds what it will process:
    given by its configuration ([k_lim]), from the status and the octets
    in; HF does not decide it. *)
Definition LimitExceeded (lim : limits) (st : nat) (u : bytes) : Prop := lim st u.

(** The request-target has begun: after any empty lines and whitespace,
    a method, whitespace, and at least one octet of the target. *)
Definition TargetBegun (u : bytes) : Prop :=
  exists e w0 m w1 t0 z, u = e ++ w0 ++ m ++ w1 ++ t0 ++ z /\ blank e = true /\ forallb is_lenient_ws w0 = true /\
    m <> [] /\ forallb is_tchar m = true /\ w1 <> [] /\ forallb is_lenient_ws w1 = true /\
    t0 <> [] /\ forallb (fun b => negb (is_lenient_ws b) && negb (byte_eqb b LF)) t0 = true.
Definition Basis414 (u : bytes) : Prop := (exists m, MethodFixed u m) /\ TargetBegun u.
Definition Basis431 (u : bytes) : Prop :=
  exists rl x1 b x2, ReqStart lenient_req u rl x1 /\ x1 = b :: x2 /\ b <> CR /\ b <> LF.
(** The request line is in: where the content's framing is to be found.
    Whether the framing field has come is not asked (a server may judge
    on a Content-Length before the header section ends). *)
Definition Basis413 (u : bytes) : Prop := exists rl x1, ReqStart lenient_req u rl x1.
Definition LimitBasis (st : nat) (u : bytes) : Prop :=
  (st = 414 -> Basis414 u) /\ (st = 431 -> Basis431 u) /\ (st = 413 -> Basis413 u).
Definition LimitsOk (lim : limits) : Prop := forall st u, limit st -> LimitExceeded lim st u -> LimitBasis st u.

Lemma no_limits_ok : LimitsOk no_limits.
Proof. intros st u _ []. Qed.

(** RFC 9112 §3 RECOMMENDS a recipient support request lines of 8000
    octets: a 414 limit is not met while the request line can still be one
    of at most [n] octets.  A condition on the configuration, apart from
    [LimitsOk]. *)
Definition LineSupport (n : nat) (lim : limits) : Prop :=
  forall u y e w c x1 rl, lim 414 u -> u ++ y = e ++ w -> blank e = true -> pline lenient_req PStart w = LOk c x1 -> ReqLine lenient_req c rl -> n < length c.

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
  destruct (blank_crlf _ B a I) as [-> | ->]; vm_compute in Ta; discriminate Ta.
Qed.

Lemma start_not_blank u z rl x1 : ReqStart lenient_req u rl x1 -> blank (u ++ z) = false.
Proof. intros R. destruct (blank _) eqn:B; [|reflexivity]. destruct (blank_no_start _ _ _ _ B (reqstart_more _ _ _ _ z R)). Qed.

(** Every limit, once it rests on its object, leaves the method fixed, and
    no blank input. *)
Theorem basis_fixed st u z : limit st -> LimitBasis st u -> (exists m, MethodFixed u m) /\ blank (u ++ z) = false.
Proof.
  intros L (B4 & B1 & B3). destruct L as [-> | [-> | ->]].
  - destruct (B3 eq_refl) as ([[m t] v] & x1 & R). split; [exists m; exact (method_fixed_start _ _ _ _ _ R)|exact (start_not_blank _ _ _ _ R)].
  - destruct (B4 eq_refl) as (F & T). split; [exact F|exact (begun_not_blank _ _ T)].
  - destruct (B1 eq_refl) as ([[m t] v] & x1 & b & x2 & R & _). split; [exists m; exact (method_fixed_start _ _ _ _ _ R)|exact (start_not_blank _ _ _ _ R)].
Qed.

(** ** The steps that log a refusal *)
Definition RefusalEntry (x : bytes) (a : entry) : Prop :=
  match a with
  | Refused st f => blank x = false -> forall f', MethodFixed x f' -> f = f'
  | _ => True
  end.
Definition RefusalStep (c : scfg) (s s' : sconn) : Prop := forall a, s_log s' = s_log s ++ [a] -> RefusalEntry (s_in s) a.
(** The policy: a 408 for a request ends the connection. *)
Definition CloseOn408 (c : scfg) (s s' : sconn) : Prop :=
  forall f, s_log s' = s_log s ++ [Refused 408 f] -> s_mode s' = Halted /\ s_due s' = true.

(** The runs of [SStep] whose every step keeps [P]. *)
Inductive KeepPath (P : scfg -> sconn -> sconn -> Prop) (c : scfg) : list sconn -> Prop :=
| KP_one : KeepPath P c [sfresh]
| KP_step s ss s' : KeepPath P c (s :: ss) -> SStep c s s' -> P c s s' -> KeepPath P c (s' :: s :: ss).
Definition RefusalPath := KeepPath RefusalStep.
Definition RfcRefusalPath (c : scfg) (ss : list sconn) : Prop := LimitsOk (k_lim c) /\ RefusalPath c ss.

Lemma keep_srun P c s ss : KeepPath P c (s :: ss) -> SRun c sfresh s.
Proof.
  remember (s :: ss) as l eqn:El. intros K. revert s ss El.
  induction K as [|s0 ss0 s' K IH H _]; intros s1 ss1 El; injection El as E1 E2; subst; [apply SR_here|].
  exact (SR_step _ _ _ _ (IH _ _ eq_refl) H).
Qed.

(** What is not a refusal logged is not constrained. *)
Theorem refusal_quiet c s s' : s_log s' = s_log s -> RefusalStep c s s' /\ CloseOn408 c s s'.
Proof.
  intros E. split; intros a E'; rewrite E in E'; apply (f_equal (@length _)) in E'; rewrite length_app in E'; cbn in E'; lia.
Qed.

(** The framing asked for is always one the server may choose. *)
Theorem rfc_answers x m : blank x = false -> MethodFixed x m -> AnswersFor x m.
Proof.
  intros B F. split.
  - intros m' t v x1 R. symmetry. apply (proj2 F [] m' t v x1). rewrite app_nil_r. exact R.
  - intros _. right. split; assumption.
Qed.

Lemma sstep_log c s s' : SStep c s s' -> s_log s' = s_log s \/ exists a, s_log s' = s_log s ++ [a].
Proof. intros H. destruct H; cbn [s_log]; eauto. Qed.

(** ** Where a refusal in the log comes from (HF-F106) *)
Lemma refusal_made P c s ss i st f : KeepPath P c (s :: ss) -> nth_error (s_log s) i = Some (Refused st f) ->
  exists t t' l1 l2, s :: ss = l1 ++ t' :: t :: l2 /\ SStep c t t' /\ P c t t' /\ s_log t' = s_log t ++ [Refused st f] /\ length (s_log t) = i /\
    MayRefuse c (s_end t) (s_in t) st f.
Proof.
  remember (s :: ss) as l eqn:El. intros K. revert s ss El.
  induction K as [|s0 ss0 s' K IH H Ps]; intros s1 ss1 El N; [injection El as <- <-; destruct i; discriminate N|injection El as <- <-].
  assert (Old : nth_error (s_log s0) i = Some (Refused st f) -> exists t t' l1 l2, s' :: s0 :: ss0 = l1 ++ t' :: t :: l2 /\ SStep c t t' /\ P c t t' /\
      s_log t' = s_log t ++ [Refused st f] /\ length (s_log t) = i /\ MayRefuse c (s_end t) (s_in t) st f).
  { intros N0. destruct (IH _ _ eq_refl N0) as (t & t' & l1 & l2 & E & R).
    exists t, t', (s' :: l1), l2. split; [rewrite E; reflexivity|exact R]. }
  destruct (sstep_log _ _ _ H) as [E|(a & E)]; rewrite E in N; [exact (Old N)|].
  destruct (Nat.lt_ge_cases i (length (s_log s0))) as [Lt|Ge].
  - rewrite nth_error_app1 in N by exact Lt. exact (Old N).
  - rewrite nth_error_app2 in N by exact Ge. destruct (i - length (s_log s0)) eqn:D; [|destruct n; discriminate N].
    cbn in N. injection N as ->. exists s0, s', [], ss0. split; [reflexivity|]. split; [exact H|]. split; [exact Ps|]. split; [exact E|]. split; [lia|].
    destruct H as [y _ _|e0 _ _|a m z b O R0 En|m z _ _|a ws w k0 cl _ _ _ _ _ _ _ _ _ _|a ws w _ _ _ _ _ _ _|q r t k0 cl _ _ _ _ _ _ _ _ _ _|v u _ _|_|_];
      cbn [s_log] in E; try (apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia);
      apply app_inv_head in E; injection E as ->; inversion En; subst; assumption.
Qed.

Theorem refusal_source c s ss i st f : RfcRefusalPath c (s :: ss) -> nth_error (s_log s) i = Some (Refused st f) ->
  exists t t' l1 l2, s :: ss = l1 ++ t' :: t :: l2 /\ SStep c t t' /\ s_log t' = s_log t ++ [Refused st f] /\ length (s_log t) = i /\
    MayRefuse c (s_end t) (s_in t) st f /\
    (blank (s_in t) = false -> forall f', MethodFixed (s_in t) f' -> f = f') /\
    (limit st -> exists u z, s_in t = u ++ z /\ LimitExceeded (k_lim c) st u /\ LimitBasis st u /\
       forall y m' tt v x1, ReqStart lenient_req (s_in t ++ y) (m', tt, v) x1 -> m' = f).
Proof.
  intros [Lo P] N. destruct (refusal_made _ _ _ _ _ _ _ P N) as (t & t' & l1 & l2 & E & H & Ps & Lg & Li & My).
  pose proof (Ps _ Lg) as Fr. cbn [RefusalEntry] in Fr.
  exists t, t', l1, l2. split; [exact E|]. split; [exact H|]. split; [exact Lg|]. split; [exact Li|]. split; [exact My|]. split; [exact Fr|].
  intros L. destruct My as (Sy & _).
  assert (St : Stopped (k_lim c) st (s_in t)).
  { inversion Sy as [| st0 Rf| |a0 _ _ _ Ia _|]; subst.
    - exact (proj1 (proj2 Rf) L).
    - exfalso. destruct Ia as [X|[X|X]]; [discriminate X|injection X as X|injection X as X];
        subst; destruct L as [X|[X|X]]; discriminate X. }
  destruct St as (u & z & Ex & Lu & _). pose proof (Lo _ _ L Lu) as Bs. exists u, z. split; [exact Ex|]. split; [exact Lu|]. split; [exact Bs|].
  destruct (basis_fixed _ _ z L Bs) as ((m0 & _ & U) & Bx). rewrite <- Ex in Bx.
  intros y m' tt v x1 R. rewrite Ex, <- app_assoc in R. pose proof (U _ _ _ _ _ R) as ->.
  symmetry. apply (Fr Bx). split; [exists y, tt, v, x1; rewrite Ex, <- app_assoc; exact R|].
  intros y' m'' t'' v' x1' R'. rewrite Ex, <- app_assoc in R'. exact (U _ _ _ _ _ R').
Qed.

(** So the input of a limit refusal that can still become a HEAD is
    answered as a HEAD: with no content. *)
Corollary rfc_limit_head c s ss i st f : RfcRefusalPath c (s :: ss) -> nth_error (s_log s) i = Some (Refused st f) -> limit st ->
  exists t, In t ss /\ MayRefuse c (s_end t) (s_in t) st f /\
    ((exists y tt v x1, ReqStart lenient_req (s_in t ++ y) (s_HEAD, tt, v) x1) -> f = s_HEAD /\ no_body f st = true).
Proof.
  intros P N L. destruct (refusal_source _ _ _ _ _ _ P N) as (t & t' & l1 & l2 & E & _ & _ & _ & My & _ & X).
  exists t. split.
  - destruct l1 as [|a l1]; injection E as _ E; [rewrite E; left; reflexivity|]. rewrite E. apply in_or_app. right. right. left. reflexivity.
  - split; [exact My|]. intros (y & tt & v & x1 & R). destruct (X L) as (_ & _ & _ & _ & _ & F). pose proof (F _ _ _ _ _ R) as <-. split; [reflexivity|].
    assert (I1 : In st [301; 400; 408; 411; 413; 414; 417; 431; 501; 505]) by (destruct L as [-> | [-> | ->]]; cbn; tauto).
    rewrite (proj2 (refused_framing s_HEAD st I1)). apply bytes_eqb_eq. reflexivity.
Qed.

(** ** The policy that a 408 for a request closes *)
Lemma halted_due c s s' : SStep c s s' -> s_mode s = Halted -> s_mode s' = Halted /\ s_log s' = s_log s /\ s_due s' = s_due s.
Proof.
  intros H M. destruct H as [y _ _|e0 _ _|a m z b O R0 En|m z O R0|a ws w k0 cl _ _ _ _ _ _ _ _ _ _|a ws w _ _ _ _ _ _ _|q r t k0 cl _ _ Mq _ _ _ _ _ _ _|v u _ _|_|_];
    cbn [s_mode s_log s_due]; rewrite ?M; try (split; [reflexivity|split; reflexivity]).
  - rewrite M in R0. destruct (halted_stays _ _ _ _ _ _ _ R0) as (X & _). discriminate X.
  - rewrite M in R0. destruct (halted_stays _ _ _ _ _ _ _ R0) as (_ & -> & _). auto.
  - destruct cl; auto.
  - rewrite M in Mq. discriminate Mq.
Qed.

Theorem late_halts c s ss f : KeepPath CloseOn408 c (s :: ss) -> In (Refused 408 f) (s_log s) ->
  (exists l, s_log s = l ++ [Refused 408 f]) /\ s_mode s = Halted /\ s_due s = true.
Proof.
  remember (s :: ss) as l eqn:El. intros P. revert s ss El.
  induction P as [|s0 ss0 s' P IH H Rs]; intros s1 ss1 El I0; [injection El as <- <-; destruct I0|injection El as <- <-].
  assert (Old : In (Refused 408 f) (s_log s0) -> (exists l, s_log s' = l ++ [Refused 408 f]) /\ s_mode s' = Halted /\ s_due s' = true).
  { intros I1. destruct (IH _ _ eq_refl I1) as (Lg & M & D). destruct (halted_due _ _ _ H M) as (M' & L' & D').
    rewrite L', M', D'. auto. }
  destruct (sstep_log _ _ _ H) as [E|(a & E)]; rewrite E in I0; [exact (Old I0)|].
  apply in_app_or in I0 as [I0|[I0|[]]]; [exact (Old I0)|subst a].
  destruct (Rs f E) as (M & D). rewrite E, M, D. split; [exists (s_log s0); reflexivity|auto].
Qed.

(** ** A run that meets a limit *)
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition xh : bytes := B "HEAD /aaaa HTTP/1.1" ++ [CR; LF].
Definition lim414 : limits := fun st u => st = 414 /\ u = xh.
Definition c414 : scfg := mkScfg false true lim414 Should (fun _ => False).
Definition s414a : sconn := mkSconn xh xh EOpen [] Reading false 0 [] [] [] WOpen [].
Definition s414b : sconn := mkSconn xh xh EOpen [Refused 414 s_HEAD] Halted true 0 [] [] [] WOpen [].

Lemma xh_start : ReqStart lenient_req xh (s_HEAD, B "/aaaa", (1, 1)) [].
Proof.
  apply (RS_line lenient_req xh (B "HEAD /aaaa HTTP/1.1") []); [vm_compute; reflexivity|].
  change (B "HEAD /aaaa HTTP/1.1") with (s_HEAD ++ SP :: B "/aaaa" ++ SP :: B "HTTP/1.1").
  change (1, 1) with (version_of (B "HTTP/1.1")).
  apply RL_strict; apply matchb_spec; vm_compute; reflexivity.
Qed.

Lemma xh_basis : LimitBasis 414 xh.
Proof.
  split; [intros _|split; intros X; discriminate X]. split; [exists s_HEAD; exact (method_fixed_start _ _ _ _ _ xh_start)|].
  exists [], [], s_HEAD, [SP], (B "/aaaa"), (B " HTTP/1.1" ++ [CR; LF]). split; [reflexivity|].
  vm_compute. repeat split; discriminate || reflexivity.
Qed.

Lemma lim414_ok : LimitsOk lim414.
Proof. intros st u _ (-> & ->). exact xh_basis. Qed.

Lemma xh_not_only400 : ~ Only400 xh.
Proof.
  intros [(m & t & minor & fs & x1 & H & _)|((m & t & minor & fs & x1 & H) & _)];
    destruct (head_loop_complete _ _ _ _ _ H 64 ltac:(vm_compute; lia)) as (fs' & E & _); vm_compute in E; discriminate E.
Qed.

Lemma xh_refuse : MayRefuse c414 EOpen xh 414 s_HEAD.
Proof.
  split; [|split; [|split]].
  - apply SS_refuse. split; [cbn [Allowed]; do 8 right; left; reflexivity|]. split; [intros _; exists xh, []; split; [symmetry; apply app_nil_r|split; [split; reflexivity|exact xh_not_only400]]|].
    split; [intros O; destruct (xh_not_only400 O)|]. split; [intros X; discriminate X|]. intros _ x' X. discriminate X.
  - apply rfc_answers; [vm_compute; reflexivity|exact (method_fixed_start _ _ _ _ _ xh_start)].
  - intros X; discriminate X.
  - apply blank_begun. vm_compute. reflexivity.
Qed.

Theorem limit_run : RfcRefusalPath c414 [s414b; s414a; sfresh] /\ nth_error (s_log s414b) 0 = Some (Refused 414 s_HEAD).
Proof.
  split; [|reflexivity]. split; [exact lim414_ok|].
  apply KP_step; [apply KP_step; [apply KP_one|exact (W_arrive c414 sfresh xh eq_refl ltac:(discriminate))|exact (proj1 (refusal_quiet c414 sfresh s414a eq_refl))]| |].
  - apply (W_take c414 s414a (Refused 414 s_HEAD) Halted xh true eq_refl).
    + apply (R1_refuse _ _ _ 414 s_HEAD Halted xh xh); [exists xh, [], EOpen; split; [symmetry; apply app_nil_r|split; [apply blank_begun; vm_compute; reflexivity|exact (proj1 xh_refuse)]]|].
      left. split; [reflexivity|right; reflexivity].
    + apply E_stops. exact xh_refuse.
  - intros a E. injection E as <-. cbn [RefusalEntry s_in s414a]. intros _ f' F. apply (proj2 F [] s_HEAD (B "/aaaa") (1, 1) []).
    rewrite app_nil_r. exact xh_start.
Qed.

(** ** HS291's limit *)
(** With "HE" in, the request line can be a HEAD's or another's. *)
Lemma he_unfixed m : ~ MethodFixed (B "HE") m.
Proof.
  intros [_ F].
  destruct (head_pre_sound lenient_req 64 (B "HE" ++ B "AD / HTTP/1.1" ++ [CR; LF; CR; LF]) (B "HEAD", B "/", (1, 1)) [] ltac:(vm_compute; reflexivity)) as (x1 & R1).
  destruct (head_pre_sound lenient_req 64 (B "HE" ++ B "X / HTTP/1.1" ++ [CR; LF; CR; LF]) (B "HEX", B "/", (1, 1)) [] ltac:(vm_compute; reflexivity)) as (x2 & R2).
  pose proof (F _ _ _ _ _ R1) as E1. pose proof (F _ _ _ _ _ R2) as E2. rewrite <- E1 in E2. vm_compute in E2. discriminate E2.
Qed.

Theorem short_not_ok lim st : limit st -> lim st (B "HE") -> ~ LimitsOk lim.
Proof.
  intros L M Ok. destruct (basis_fixed _ _ [] L (Ok _ _ L M)) as ((m & F) & _). exact (he_unfixed m F).
Qed.
