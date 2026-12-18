(** * EA3: behavioural refinement and two-way transfer

    - EA3-01 [ImplEA2.StepCoverage] (formerly [FwdSim]),
      [ImplEA2.stepcov_iff_covered]: the old "forward simulation" never
      uses the current model state and is equivalent to coverage;
      [stepcov_not_fsim]: it is strictly weaker than [FSimStd].
    - EA3-02, EA3-03 [MR], [MStar], [FSimStd], [fsim_std_covered],
      [fsim_std_stepcov], [ea3_transfer]: forward simulation with the
      model's step relation and its reflexive-transitive closure: from a
      related pair, an implementation step is matched by model steps that
      start at the related model state.
    - EA3-04 [raw_step_star], [raw_fsim_std]: [ImplRaw] simulates into the
      pool in this sense: one [ImplRaw] step from [c] embedded in [p] is
      matched by pool steps from [p].
    - EA3-05 [OutputExact], [raw_impl_secure_exact]: every byte nginx wrote
      upstream, not only the part the back end consumed, is the
      serialisation of the forwarded requests, in order.
    - EA3-06 [BObs], [bo]: one observation type for both directions of
      one upstream connection, as plain data.
    - EA3-07 [VReq], [VResp], [BSafe], [req_safe_iff], [resp_safe_iff],
      [int_safe_decomp]: [IntSafe] of a state is exactly [BSafe] of the
      observation of each of its connections.
    - EA3-08 [rr_transfer]: any implementation that simulates (in the
      sense of [FSimStd]) into the request/response model, with the
      relation keeping the two-way observation of a connection, is safe
      in both directions on its own states.  The instance is in
      [ImplBi]. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompRefine CompTrace ReqFwd ReqFwdSp
  InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDExecution SDCorrespondence SDCarrier SDH1 SDMsg SDContract SDSyntax SDControls SDSpec SDCausal.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplTiles ImplRaw ImplPool ImplRR ImplSD ImplEA ImplEA2.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplSD FvNgxBridge.ImplEA FvNgxBridge.ImplEA2.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module R := FvNgxBridge.ImplRaw.

(** ** EA3-02, EA3-03: forward simulation with model steps *)

Section Std.
  Variables (Im M O : Type) (Rel : Im -> M -> Prop).
  Variables (oi : Im -> O) (om : M -> O) (SafeO : O -> Prop) (DepI : Im -> Prop) (DepM : M -> Prop).
  Variables (init : Im) (step : Im -> Im -> Prop) (minit : M) (mstep : M -> M -> Prop).

  Inductive MR : M -> Prop :=
  | MR0 : MR minit
  | MR1 s s' : MR s -> mstep s s' -> MR s'.

  Inductive MStar : M -> M -> Prop :=
  | MS0 s : MStar s s
  | MS1 s s1 s2 : mstep s s1 -> MStar s1 s2 -> MStar s s2.

  Lemma mstar_snoc s s1 s2 : MStar s s1 -> mstep s1 s2 -> MStar s s2.
  Proof.
    induction 1 as [s|s s0 s1' St _ IH]; intros St2.
    - exact (MS1 s s2 s2 St2 (MS0 s2)).
    - exact (MS1 s s0 s2 St (IH St2)).
  Qed.

  Lemma mstar_mr s s' : MR s -> MStar s s' -> MR s'.
  Proof. intros R St. induction St as [s|s s1 s2 St _ IH]; [exact R|]. exact (IH (MR1 s s1 R St)). Qed.

  (** EA3-02: one implementation step from a related pair is matched by
      zero or more model steps from the related model state. *)
  Definition FSimStd : Prop :=
    (exists s0, MStar minit s0 /\ Rel init s0) /\
    forall x x' s, IR Im init step x -> MR s -> Rel x s -> step x x' -> exists s', MStar s s' /\ Rel x' s'.

  (** EA3-03 *)
  Theorem fsim_std_covered : FSimStd -> Covered Im M (IR Im init step) MR Rel.
  Proof.
    intros [(s0 & S0 & E0) H1]. induction 1 as [|x x' Rx IH St].
    - exists s0. split; [exact (mstar_mr minit s0 MR0 S0)|exact E0].
    - destruct IH as (s & Rs & E). destruct (H1 x x' s Rx Rs E St) as (s' & S' & E').
      exists s'. split; [exact (mstar_mr s s' Rs S')|exact E'].
  Qed.

  Theorem fsim_std_stepcov : FSimStd -> StepCoverage Im M MR Rel init step.
  Proof. intros F. apply covered_stepcov. exact (fsim_std_covered F). Qed.

  (** Forward simulation /\ observation preservation /\ model security /\
      deployment transfer ==> implementation security. *)
  Theorem ea3_transfer :
    FSimStd -> ObsPreserved Im M O (IR Im init step) MR Rel oi om -> ModelSecure M O MR om SafeO DepM ->
    DeployTransfer Im M (IR Im init step) MR Rel DepI DepM -> ImplSecure Im O (IR Im init step) oi SafeO DepI.
  Proof. intros F. exact (transfer Im M O (IR Im init step) MR Rel oi om SafeO DepI DepM (fsim_std_covered F)). Qed.
End Std.

(** EA3-01: step coverage does not give a forward simulation.  The
    implementation steps [false -> true]; the model branches [0 -> 1],
    [0 -> 2]; [false] is related to [1] and [true] to [2].  Every
    implementation state is covered, but [2] is not reached from [1]. *)
Definition ex_step (a b : bool) : Prop := a = false /\ b = true.
Definition ex_mstep (a b : nat) : Prop := a = 0 /\ (b = 1 \/ b = 2).
Definition ex_rel (x : bool) (s : nat) : Prop := s = if x then 2 else 1.

Theorem stepcov_not_fsim :
  StepCoverage bool nat (MR nat 0 ex_mstep) ex_rel false ex_step /\
  ~ FSimStd bool nat ex_rel false ex_step 0 ex_mstep.
Proof.
  assert (R1 : MR nat 0 ex_mstep 1) by (apply (MR1 _ _ _ 0 1 (MR0 _ _ _)); split; [reflexivity|left; reflexivity]).
  assert (R2 : MR nat 0 ex_mstep 2) by (apply (MR1 _ _ _ 0 2 (MR0 _ _ _)); split; [reflexivity|right; reflexivity]).
  split.
  - split; [exists 1; split; [exact R1|reflexivity]|].
    intros x x' s _ _ _ [_ ->]. exists 2. split; [exact R2|reflexivity].
  - intros [_ H]. destruct (H false true 1 (IR0 _ _ _) R1 eq_refl (conj eq_refl eq_refl)) as (s' & St & E).
    unfold ex_rel in E. subst s'. inversion St as [|a b c Sb _ Ea Eb]. destruct Sb as [D _]. discriminate D.
Qed.

(** ** EA3-04: [ImplRaw] simulates into the pool *)

Lemma preach_mr early hostv mr2 p : PReach early hostv mr2 p <-> MR pst pinit (PStep early hostv mr2) p.
Proof.
  split; induction 1 as [|p p' _ IH St].
  - apply MR0.
  - exact (MR1 _ _ _ p p' IH St).
  - apply PRInit.
  - exact (PRStep _ _ _ p p' IH St).
Qed.

Section RawStd.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.
  Abbreviation mr := (spec_full_mr prof).
  Abbreviation PSt := (PStep early hostv mr).
  Abbreviation MRp := (MR pst pinit PSt).

  (** EA3-04: one [ImplRaw] step is matched by pool steps that start at
      the embedding pool state. *)
  Theorem raw_step_star c c' p : R.RStep early hostv mr c c' -> Emb c p ->
    exists p', MStar pst PSt p p' /\ Emb c' p'.
  Proof.
    intros St E. apply (raw_step_emb_gen early hostv mr (MStar pst PSt p) c c' p); [|exact St|apply MS0|exact E].
    intros a b Ha Sb. exact (mstar_snoc pst PSt p a b Ha Sb).
  Qed.

  Definition p0 : pst := PS 1 (fset (fun _ => cfresh) 0 cfresh) 1 (fset (fun _ => ufresh) 0 ufresh) [].

  Lemma emb_p0 : Emb R.rinit p0.
  Proof. unfold Emb. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists []. split; reflexivity. Qed.

  Theorem raw_fsim_std : FSimStd R.rst pst Emb R.rinit (R.RStep early hostv mr) pinit PSt.
  Proof.
    split.
    - exists p0. split; [|exact emb_p0].
      eapply MS1; [apply (PConnect early hostv mr pinit)|].
      eapply MS1; [apply (PUpOpen early hostv mr (PS 1 (fset (fun _ => cfresh) 0 cfresh) 0 (fun _ => ufresh) []))|].
      apply MS0.
    - intros c c' p _ _ E St. exact (raw_step_star c c' p St E).
  Qed.

  (** EA3-05: the whole output, not only the consumed part. *)
  Definition OutputExact (o : RObs) : Prop := D.bs (o_out o) = flat_map qw_bytes_sp (ows hostv part o).

  Definition SafeExact (o : RObs) : Prop := SafeObs early hostv part prof o /\ OutputExact o.

  Theorem raw_model_secure_exact : ModelSecure pst RObs MRp om SafeExact DepM.
  Proof.
    intros p Rp Dp. apply preach_mr in Rp. split; [exact (raw_model_secure early hostv part prof Hc Hp p Rp Dp)|].
    destruct Dp as (Nc & Nu & Bd & Sc).
    destruct (pu_reach early hostv part mr Hc Hp p Rp Bd Sc 0 Nu) as (Ho & _).
    unfold OutputExact. rewrite om_ows. cbn [om o_out]. rewrite Ho, D.bs_zs. reflexivity.
  Qed.

  Lemma raw_ir' c : R.RReach early hostv mr c -> IR R.rst R.rinit (R.RStep early hostv mr) c.
  Proof. induction 1 as [|c c' _ IH St]; [apply IR0|exact (IR1 _ _ _ _ _ IH St)]. Qed.

  (** EA3-04, EA3-05: [raw_impl_secure] through the forward simulation, with
      the whole output. *)
  Theorem raw_impl_secure_exact c : R.RReach early hostv mr c -> DepI c ->
    SafeObs early hostv part prof (oi c) /\ OutputExact (oi c).
  Proof.
    intros Rc Dc.
    refine (ea3_transfer R.rst pst RObs Emb oi om SafeExact DepI DepM R.rinit (R.RStep early hostv mr) pinit PSt
              raw_fsim_std _ raw_model_secure_exact _ c (raw_ir' c Rc) Dc).
    - intros x s _ _ E. exact (emb_obs x s E).
    - intros x s Rx Rs E Dx. apply preach_mr in Rs.
      exact (raw_deploy_transfer early hostv prof x s Rx Rs E Dx).
  Qed.
End RawStd.

(** ** EA3-06: the two-way observation of one upstream connection *)

(** Plain data: the number of clients; for each request forwarded on the
    connection, its client, the request, that client's bytes and that
    client's commits; the forwarding queue, the bytes written and the
    back end's reader; the responses handed out on the connection, the
    bytes the back end wrote, its answers, whether it wrote anything
    else. *)
Record BObs := BO {
  v_nc : nat; v_log : list (nat * D.creq * bytes * list D.creq);
  v_fq : list (nat * D.creq); v_out : list Z;
  v_dlv : nat; v_got : list request; v_pos : nat; v_bclosed : bool;
  v_ev : list ev; v_in : bytes; v_ans : list (list response); v_bad : bool }.

Definition lent (p : pst) (e : nat * nat * D.creq) : nat * D.creq * bytes * list D.creq :=
  (fst (fst e), snd e, cwire (p_cl p (fst (fst e))), c_reqs (p_cl p (fst (fst e)))).

(** The model's observation of connection [u]. *)
Definition bo (s : rrs) (u : nat) : BObs :=
  let p := r_p s in let y := p_up p u in let z := r_u s u in
  BO (p_nc p) (map (lent p) (filter (up_is u) (p_log p))) (u_fq y) (u_out y)
     (I.u_dlv (u_be y)) (I.u_got (u_be y)) (I.u_pos (u_be y)) (I.u_bclosed (u_be y))
     (filter (ev_on u) (r_ev s)) (r_in z) (r_ans z) (r_bad z).

(** ** EA3-07: [IntSafe] on the observation *)

Section BSafe.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Abbreviation mr := (spec_full_mr prof).

  Definition vbeta (o : BObs) : CompTrace.st byte qwrite request :=
    St byte qwrite request (map (wr hostv part) (v_fq o)) [] false (v_dlv o) (v_got o) (v_pos o) (v_bclosed o).

  Definition VRec (o : BObs) (es : list nat) : Prop := RunRec byte qwrite request qw_bytes_sp qw_ok mr (vbeta o) es.

  Definition vce (o : BObs) : list nat := map e_t (v_ev o).

  Definition VReq (o : BObs) (es : list nat) : Prop :=
    VRec o es /\ (forall es', VRec o es' -> es' = es) /\
    SDSafe (ends byte qwrite qw_bytes_sp (map (wr hostv part) (v_fq o))) es es /\
    forall j, j < length es -> exists i q w rq a,
      nth_error (v_log o) j = Some (i, q, w, rq) /\ i < v_nc o /\ In q rq /\ R.FromWire early w q /\
      nth_error (v_got o) j = Some a /\ req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
      firstn (nth j es 0 - prev es j) (skipn (prev es j) (D.bs (v_out o))) = qw_bytes_sp (I.fw hostv part (T.fwq q)).

  Definition VResp (o : BObs) (es : list nat) : Prop :=
    v_bad o = false ->
    SDSafe (rends (v_ans o)) (vce o) (vce o) /\
    forall e, In e (v_ev o) ->
      exists j q w rq a ans,
        nth_error (v_ev o) j = Some e /\
        nth_error (v_log o) j = Some (e_cl e, q, w, rq) /\ R.FromWire early w q /\
        firstn (nth j es 0 - prev es j) (skipn (prev es j) (D.bs (v_out o))) =
          qw_bytes_sp (I.fw hostv part (T.fwq q)) /\
        nth_error (v_got o) j = Some a /\ req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
        prev (vce o) j = e_s e /\ nth j (vce o) 0 = e_t e /\
        nth_error (v_ans o) j = Some ans /\
        firstn (e_t e - e_s e) (skipn (e_s e) (v_in o)) = concat (map rser ans) /\
        server_ok a ans = true /\ Forall2 rsp_sim ans (e_rs e).

  (** EA3-07: the two-way safety property of an observation. *)
  Definition BSafe (o : BObs) : Prop := exists es, VReq o es /\ VResp o es.

  Lemma lent_fwd p u l j i q : nth_error (filter (up_is u) l) j = Some (i, u, q) ->
    nth_error (map (lent p) (filter (up_is u) l)) j = Some (i, q, cwire (p_cl p i), c_reqs (p_cl p i)).
  Proof. intros H. rewrite nth_error_map, H. reflexivity. Qed.

  Lemma lent_back p u l j i q w rq : nth_error (map (lent p) (filter (up_is u) l)) j = Some (i, q, w, rq) ->
    nth_error (filter (up_is u) l) j = Some (i, u, q) /\ w = cwire (p_cl p i) /\ rq = c_reqs (p_cl p i).
  Proof.
    intros H. rewrite nth_error_map in H. destruct (nth_error (filter (up_is u) l) j) as [[[i' u'] q']|] eqn:N;
      [|discriminate]. cbn in H. injection H as <- <- <- <-.
    pose proof N as N2. apply nth_error_In, filter_In in N2 as [_ U]. unfold up_is in U. cbn in U.
    apply Nat.eqb_eq in U. subst u'. split; [reflexivity|split; reflexivity].
  Qed.

  Theorem req_safe_iff s u es : ReqSafe early hostv part prof (r_p s) u es <-> VReq (bo s u) es.
  Proof.
    split.
    - intros (Hr & Un & Sf & Src). split; [exact Hr|]. split; [exact Un|]. split; [exact Sf|].
      intros j Lj. destruct (Src j Lj) as (i & q & a & El & Hi & Hq & Fw & Ea & Sa & Sl).
      exists i, q, (cwire (p_cl (r_p s) i)), (c_reqs (p_cl (r_p s) i)), a.
      split; [exact (lent_fwd _ _ _ _ _ _ El)|]. auto 10.
    - intros (Hr & Un & Sf & Src). split; [exact Hr|]. split; [exact Un|]. split; [exact Sf|].
      intros j Lj. destruct (Src j Lj) as (i & q & w & rq & a & El & Hi & Hq & Fw & Ea & Sa & Sl).
      destruct (lent_back _ _ _ _ _ _ _ _ El) as (El' & -> & ->).
      exists i, q, a. auto 10.
  Qed.

  Theorem resp_safe_iff s u es : RespSafe early hostv part s u es <-> VResp (bo s u) es.
  Proof.
    split.
    - intros H Hb. destruct (H Hb) as (Sf & Own). split; [exact Sf|].
      intros e He. cbn [bo v_ev] in He. apply filter_In in He as [He U]. unfold ev_on in U. apply Nat.eqb_eq in U.
      destruct (Own e He U) as (j & q & a & ans & Ee & El & Fw & Sl & Ea & Sa & Ps & Pt & Ans & Bi & Ok & Fa).
      exists j, q, (cwire (p_cl (r_p s) (e_cl e))), (c_reqs (p_cl (r_p s) (e_cl e))), a, ans.
      split; [exact Ee|]. split; [exact (lent_fwd _ _ _ _ _ _ El)|]. auto 20.
    - intros H Hb. destruct (H Hb) as (Sf & Own). split; [exact Sf|].
      intros e He U.
      assert (He' : In e (v_ev (bo s u))) by (cbn [bo v_ev]; apply filter_In; split; [exact He|unfold ev_on; apply Nat.eqb_eq; exact U]).
      destruct (Own e He') as (j & q & w & rq & a & ans & Ee & El & Fw & Sl & Ea & Sa & Ps & Pt & Ans & Bi & Ok & Fa).
      destruct (lent_back _ _ _ _ _ _ _ _ El) as (El' & -> & _).
      exists j, q, a, ans. auto 20.
  Qed.

  (** EA3-07: [IntSafe] is [BSafe] of every connection's observation. *)
  Theorem int_safe_decomp s :
    IntSafe early hostv part prof s <-> forall u, u < p_nu (r_p s) -> BSafe (bo s u).
  Proof.
    split.
    - intros H u Hu. destruct (H u Hu) as (es & Q & P). exists es.
      split; [exact (proj1 (req_safe_iff s u es) Q)|exact (proj1 (resp_safe_iff s u es) P)].
    - intros H u Hu. destruct (H u Hu) as (es & Q & P). exists es.
      split; [exact (proj2 (req_safe_iff s u es) Q)|exact (proj2 (resp_safe_iff s u es) P)].
  Qed.
End BSafe.

(** ** EA3-08: two-way transfer into the request/response model *)

Lemma rrreach_mr early hostv part mr2 xr s :
  RRReach early hostv part mr2 xr s <-> MR rrs rinit (RRStep early hostv part mr2 xr) s.
Proof.
  split; induction 1 as [|s s' _ IH St].
  - apply MR0.
  - exact (MR1 _ _ _ s s' IH St).
  - apply RR0.
  - exact (RR1 _ _ _ _ _ s s' IH St).
Qed.

Section RRTransfer.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Variables (rp : RProfile) (xr : xreader).
  Abbreviation mr := (spec_full_mr prof).
  Abbreviation RSt := (RRStep early hostv part mr xr).

  (** The model's deployment for connection [u0]: [Env], and [u0] is open. *)
  Definition DepRR (u0 : nat) (s : rrs) : Prop := Env s /\ u0 < p_nu (r_p s).

  Theorem rr_model_secure u0 : Deploy hostv part rp xr ->
    ModelSecure rrs BObs (MR rrs rinit RSt) (fun s => bo s u0) (BSafe early hostv part prof) (DepRR u0).
  Proof.
    intros [Hc Hp Hx] s Rs ((Bd & Sc) & Hu). apply rrreach_mr in Rs.
    exact (proj1 (int_safe_decomp early hostv part prof s) (int_safe early hostv part prof Hc Hp rp xr Hx s Rs Bd Sc) u0 Hu).
  Qed.

  Variables (Im : Type) (init : Im) (step : Im -> Im -> Prop) (Rel : Im -> rrs -> Prop).
  Variables (ob : Im -> BObs) (DepI : Im -> Prop) (u0 : nat).

  (** EA3-08: an implementation that simulates into the model with model
      steps, whose relation keeps the two-way observation of connection
      [u0], is safe in both directions on its own states. *)
  Theorem rr_transfer : Deploy hostv part rp xr ->
    FSimStd Im rrs Rel init step rinit RSt ->
    ObsPreserved Im rrs BObs (IR Im init step) (MR rrs rinit RSt) Rel ob (fun s => bo s u0) ->
    DeployTransfer Im rrs (IR Im init step) (MR rrs rinit RSt) Rel DepI (DepRR u0) ->
    ImplSecure Im BObs (IR Im init step) ob (BSafe early hostv part prof) DepI.
  Proof.
    intros Dp F Op Dt.
    exact (ea3_transfer Im rrs BObs Rel ob (fun s => bo s u0) (BSafe early hostv part prof) DepI (DepRR u0)
             init step rinit RSt F Op (rr_model_secure u0 Dp) Dt).
  Qed.
End RRTransfer.
