(** * SR3: a characterization of reader safety

    SR2 proved that [BoundaryContentOn ResponseDomain] suffices for
    [XSafe].  SR3 asks what is also necessary, and answers it in the
    request/response model (RR), where every reader input is produced by
    a run:

    - SR3-01 [RRSafeIn], [RRReaderSafe] (RR) next to [ImplSR2.ReaderSafe]
      (Bi); [rr_bi_safe]: RR safety gives Bi safety.
    - SR3-02 [EnabledRead]: the inputs of the read steps a run enables
      ([RRead]'s premises, including [r_dead = false] and the lease);
      [enabled_read_step], [read_step_enabled].
    - SR3-03/04 [ObservableBoundaryContentOn]: the boundary asked as the
      length of the rest, since a step keeps only [length x'];
      [obs_bc_iff]: under [XSuffixOn] it is [BoundaryContentOn];
      [xpad]: without the suffix property it is strictly weaker.
    - SR3-05/06 [ReadObs], [SameObs], [rrstep_obs]: runs see a reader
      only through [ReadObs]; [xnorm], [obs_sufficient].
    - SR3-07/08 [obs_necessary]: from [XSafe] on reachable states alone,
      every enabled read with a clean back end meets the observable
      contract (no contract assumed).
    - SR3-09 [safety_characterization]: in each deployment,
      [RRSafeIn <-> ObservableBoundaryContentOn (EnabledRead ...)].

    Scope: the model's back end does not model close or protocol switch
    beyond [r_fin] (as in ImplRR). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace ReqFwd ReqFwdSp InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvHttp Require NgxResp Grammar ExpectResp ChainRun.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplRaw ImplPool ImplRR ImplSD
  ImplEA ImplEA2 ImplEA3 ImplBi ImplExact ImplRRWit ImplRC ImplRI ImplSR ImplSRWit ImplSR2.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplSD FvNgxBridge.ImplEA FvNgxBridge.ImplEA2
  FvNgxBridge.ImplEA3 FvNgxBridge.ImplBi FvNgxBridge.ImplExact.

Module D := FvNgxBridge.ImplDecide.
Module S := FvNgxBridge.ImplScope.
Module SR2 := FvNgxBridge.ImplSR2.
Module RI := FvNgxBridge.ImplRI.
Module W := FvNgxBridge.ImplSRWit.

(** ** SR3-03/04: the boundary as bytes and as a length *)

(** The contract as the model observes it: the RFC reader reads the same
    responses up to [rsp_sim] and leaves a rest of the same length. *)
Definition ObservableBoundaryContentOn (D : bool -> bool -> bytes -> bytes -> Prop) (xr : xreader) (rp : RProfile) : Prop :=
  forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
    exists rs' c' x'', spec_exchange rp eof up m x = Ok (rs', c') x'' /\ length x'' = length x' /\ Forall2 rsp_sim rs rs'.

(** What a reader reads is a prefix of its input, on [D]. *)
Definition XSuffixOn (D : bool -> bool -> bytes -> bytes -> Prop) (xr : xreader) : Prop :=
  forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' -> exists q, x = q ++ x'.

Lemma xsuffix_on D xr : XSuffix xr -> XSuffixOn D xr.
Proof. intros H eof up m x rs c x' _ X. destruct (H _ _ _ _ _ _ _ X) as (q & E & _). exists q. exact E. Qed.

Theorem bc_obs D xr rp : BoundaryContentOn D xr rp -> ObservableBoundaryContentOn D xr rp.
Proof.
  intros H eof up m x rs c x' Dx X. destruct (H _ _ _ _ _ _ _ Dx X) as (rs' & c' & E & Sm).
  exists rs', c', x'. split; [exact E|split; [reflexivity|exact Sm]].
Qed.

(** Two suffixes of one list with the same length are equal. *)
Lemma suffix_len_eq (x a b q1 q2 : bytes) : x = q1 ++ a -> x = q2 ++ b -> length a = length b -> a = b.
Proof.
  intros E1 E2 L.
  assert (Lq : length q1 = length q2) by (apply (f_equal (@length _)) in E1, E2; rewrite length_app in E1, E2; lia).
  assert (Ea : skipn (length q1) x = a) by (rewrite E1; apply skipn_len_app).
  assert (Eb : skipn (length q2) x = b) by (rewrite E2; apply skipn_len_app).
  rewrite <- Ea, <- Eb, Lq. reflexivity.
Qed.

(** SR3-04: for a reader that reads a prefix (as [spec_exchange] does,
    [exchange_suffix]), the two contracts are the same. *)
Theorem obs_bc_iff D xr rp : XSuffixOn D xr ->
  ObservableBoundaryContentOn D xr rp <-> BoundaryContentOn D xr rp.
Proof.
  intros Sx. split; [|apply bc_obs].
  intros H eof up m x rs c x' Dx X.
  destruct (H _ _ _ _ _ _ _ Dx X) as (rs' & c' & x'' & E & L & Sm).
  destruct (Sx _ _ _ _ _ _ _ Dx X) as (q1 & E1).
  destruct (exchange_suffix rp _ _ _ _ _ _ _ E) as (q2 & E2 & _).
  rewrite (suffix_len_eq x x'' x' q2 q1 E2 E1 L) in E. exists rs', c'. split; [exact E|exact Sm].
Qed.

(** SR3-03: without the suffix property the byte contract is strictly
    stronger.  [xpad] reads what the RFC reader reads and hands back the
    rest reversed. *)
Definition xpad (rp : RProfile) : xreader := fun eof up m x =>
  match spec_exchange rp eof up m x with
  | Ok a x'' => Ok a (rev x'')
  | o => o
  end.

Theorem xpad_obs D rp : ObservableBoundaryContentOn D (xpad rp) rp.
Proof.
  intros eof up m x rs c x' _ X. unfold xpad in X.
  destruct (spec_exchange rp eof up m x) as [[rs0 c0] x0| | |] eqn:E; try discriminate.
  injection X as E1 E2 E3. subst. do 3 eexists. split; [reflexivity|split; [rewrite length_rev; reflexivity|apply SR2.f2_refl]].
Qed.

Definition xtail : bytes := concat (map rser [SR2.rC]).

Lemma btail_one : BTail xtail.
Proof.
  exists [[SR2.rC]], []. split; [unfold W, xtail; cbn; rewrite ?app_nil_r; reflexivity|].
  split; [constructor; [exists RI.a1; exact SR2.okC|constructor]|]. exists rq0. constructor.
Qed.

Theorem xpad_not_bc : ~ BoundaryContentOn ResponseDomain (xpad rstrict) rstrict.
Proof.
  intros H.
  assert (Dx : ResponseDomain false (offers_upgrade RI.a1) (req_method RI.a1) (concat (map rser [SR2.rC]) ++ xtail))
    by exact (RDAns _ _ _ RI.a1 [SR2.rC] xtail SR2.okC eq_refl eq_refl btail_one).
  assert (X : exists rs c x', xpad rstrict false (offers_upgrade RI.a1) (req_method RI.a1) (concat (map rser [SR2.rC]) ++ xtail) =
                              Ok (rs, c) x' /\ x' = rev xtail) by (do 3 eexists; split; [vm_compute; reflexivity|reflexivity]).
  destruct X as (rs & c & x' & X & ->). destruct (H _ _ _ _ _ _ _ Dx X) as (rs' & c' & E & _).
  revert E. vm_compute. intros E. injection E as _ _ E. revert E. vm_compute. discriminate.
Qed.

(** ** SR3-05: what a run sees of a reader *)

(** A step keeps the responses, the connection state and the length of
    the rest; a read that is not [Ok] is no step. *)
Definition ReadObs (o : res (list response * conn)) : option (list response * conn * nat) :=
  match o with Ok (rs, c) x' => Some (rs, c, length x') | _ => None end.

Definition SameObs (xr1 xr2 : xreader) : Prop := forall eof up m x, ReadObs (xr1 eof up m x) = ReadObs (xr2 eof up m x).

Lemma sameobs_sym xr1 xr2 : SameObs xr1 xr2 -> SameObs xr2 xr1.
Proof. intros H eof up m x. symmetry. apply H. Qed.

Lemma sameobs_ok xr1 xr2 eof up m x rs c x' : SameObs xr1 xr2 -> xr1 eof up m x = Ok (rs, c) x' ->
  exists x2, xr2 eof up m x = Ok (rs, c) x2 /\ length x2 = length x'.
Proof.
  intros H X. specialize (H eof up m x). rewrite X in H.
  destruct (xr2 eof up m x) as [[rs2 c2] x2| | |]; cbn in H; try discriminate.
  injection H as E1 E2 E3. subst. exists x2. split; [reflexivity|exact (eq_sym E3)].
Qed.

Theorem rrstep_obs early hostv part mr2 xr1 xr2 s s' : SameObs xr1 xr2 ->
  RRStep early hostv part mr2 xr1 s s' -> RRStep early hostv part mr2 xr2 s s'.
Proof.
  intros H St.
  destruct St as [s p' St Lg Ll|s i u q r c w Hu St Pe De Po Fo|s u Hu St Pe De Po Fo|s u Hu St
                 |s u r Hu Fi La Ir Ok|s u r Hu Fi La Ir Ok|s u b Hu Fi|s u Hu|s u k ks i rs c x' Hu Pe De Li X].
  - apply RPool; assumption.
  - apply RAccept; assumption.
  - apply RRelease; assumption.
  - apply RUpClose; assumption.
  - apply RAnsI; assumption.
  - apply RAnsF; assumption.
  - apply RJunk; assumption.
  - apply RFin; assumption.
  - destruct (sameobs_ok _ _ _ _ _ _ _ _ _ H X) as (x2 & X2 & Lx).
    cbv zeta. rewrite <- Lx.
    exact (RRead early hostv part mr2 xr2 s u k ks i rs c x2 Hu Pe De Li X2).
Qed.

Theorem rrreach_obs early hostv part mr2 xr1 xr2 s : SameObs xr1 xr2 ->
  RRReach early hostv part mr2 xr1 s -> RRReach early hostv part mr2 xr2 s.
Proof.
  intros H R. induction R as [|s s' _ IH St]; [apply RR0|].
  exact (RR1 _ _ _ _ _ s s' IH (rrstep_obs _ _ _ _ _ _ _ _ H St)).
Qed.

(** The reader with the rest of the RFC reader, when it has the same
    length: the same observations. *)
Definition xnorm (rp : RProfile) (xr : xreader) : xreader := fun eof up m x =>
  match xr eof up m x with
  | Ok a x' =>
      match spec_exchange rp eof up m x with
      | Ok _ x'' => if Nat.eqb (length x'') (length x') then Ok a x'' else Ok a x'
      | _ => Ok a x'
      end
  | o => o
  end.

Lemma xnorm_obs rp xr : SameObs xr (xnorm rp xr).
Proof.
  intros eof up m x. unfold xnorm.
  destruct (xr eof up m x) as [[rs c] x'| | |]; try reflexivity.
  destruct (spec_exchange rp eof up m x) as [a2 x''| | |]; try reflexivity.
  destruct (Nat.eqb_spec (length x'') (length x')) as [E|_]; cbn; [rewrite E|]; reflexivity.
Qed.

Lemma xnorm_bc D rp xr : ObservableBoundaryContentOn D xr rp -> BoundaryContentOn D (xnorm rp xr) rp.
Proof.
  intros H eof up m x rs c x2 Dx X. unfold xnorm in X.
  destruct (xr eof up m x) as [[rs0 c0] x'| | |] eqn:E; try discriminate.
  destruct (H _ _ _ _ _ _ _ Dx E) as (rs' & c' & x'' & S0 & L & Sm).
  rewrite S0, L, Nat.eqb_refl in X. injection X as <- <- <-.
  exists rs', c'. split; [exact S0|exact Sm].
Qed.

(** ** SR3-01: reader safety in the RR model *)

(** [XSafe] on every reachable state of the deployment, for every open
    connection. *)
Definition RRSafeIn early hostv part prof (xr : xreader) : Prop :=
  forall s u, RRReach early hostv part (spec_full_mr prof) xr s -> DepRR u s -> XSafe early hostv part prof (xo s u).

Definition RRReaderSafe (xr : xreader) : Prop :=
  forall early hostv part prof, S.HostCfg hostv -> (forall b, concat (part b) = b) -> RRSafeIn early hostv part prof xr.

Lemma rrsafe_obs early hostv part prof xr1 xr2 : SameObs xr1 xr2 ->
  RRSafeIn early hostv part prof xr2 -> RRSafeIn early hostv part prof xr1.
Proof. intros H S2 s u Rs Dp. exact (S2 s u (rrreach_obs _ _ _ _ _ _ _ H Rs) Dp). Qed.

(** RR safety gives the safety of the deployed implementation
    ([ImplSR2.ReaderSafe], on [ImplBi]) through the forward simulation
    of EA3. *)
Theorem rr_bi_safe xr : RRReaderSafe xr -> SR2.ReaderSafe xr.
Proof.
  intros H early hostv part prof x Hc Hp Rx Dx.
  exact (ea3_transfer bst rrs XObs BEmb boix (fun s => xo s 0) (XSafe early hostv part prof) DepB (DepRR 0)
           binit (BStep early hostv part (spec_full_mr prof) xr) rinit (RRStep early hostv part (spec_full_mr prof) xr)
           (bi_fsim early hostv part (spec_full_mr prof) xr) (bi_xobs_preserved early hostv part prof xr)
           (fun s Rs D0 => H early hostv part prof Hc Hp s 0 (proj2 (rrreach_mr _ _ _ _ _ s) Rs) D0)
           (bi_deploy_transfer early hostv part prof xr) x Rx Dx).
Qed.

(** ** SR3-02: the enabled reads *)

(** The inputs of the reads a run enables: a reachable state in scope,
    a connection whose back end wrote only answers, an id waiting for it,
    nginx still using it ([r_dead = false]), a client holding it; the
    input is what [RRead] passes to the reader. *)
Definition EnabledRead early hostv part prof (xr : xreader) (eof up : bool) (m x : bytes) : Prop :=
  exists s u k ks i, RRReach early hostv part (spec_full_mr prof) xr s /\ Env s /\ u < p_nu (r_p s) /\
    r_bad (r_u s u) = false /\ r_pend (r_u s u) = k :: ks /\ r_dead (r_u s u) = false /\
    u_lease (p_up (r_p s) u) = LBusy i /\
    eof = r_fin (r_u s u) /\ up = offers_upgrade (fr hostv part (r_p s) k) /\
    m = req_method (fr hostv part (r_p s) k) /\ x = skipn (r_pos (r_u s u)) (r_in (r_u s u)).

(** The state after a read. *)
Definition rpost (s : rrs) (u k i : nat) (ks : list nat) (rs : list response) (c : conn) (x' : bytes) : rrs :=
  let y := r_u s u in
  RR (r_p s) (fset (r_u s) u (RU (r_in y) (length (r_in y) - length x') ks (negb (is_keep c)) (r_fin y)
                                 (r_ans y) (r_cur y) (r_bad y)))
     (r_ev s ++ [EV i k u rs c (r_pos y) (length (r_in y) - length x')]) (r_mk s).

(** The premises of [EnabledRead], with the reader answering [Ok], are
    those of a read step; and every step that hands out a response is
    such a read. *)
Theorem enabled_read_step early hostv part mr2 xr s u k ks i rs c x' :
  u < p_nu (r_p s) -> r_pend (r_u s u) = k :: ks -> r_dead (r_u s u) = false -> u_lease (p_up (r_p s) u) = LBusy i ->
  xr (r_fin (r_u s u)) (offers_upgrade (fr hostv part (r_p s) k)) (req_method (fr hostv part (r_p s) k))
     (skipn (r_pos (r_u s u)) (r_in (r_u s u))) = Ok (rs, c) x' ->
  RRStep early hostv part mr2 xr s (rpost s u k i ks rs c x').
Proof. intros Hu Pe De Li X. exact (RRead early hostv part mr2 xr s u k ks i rs c x' Hu Pe De Li X). Qed.

Theorem read_step_enabled early hostv part mr2 xr s s' : RRStep early hostv part mr2 xr s s' ->
  length (r_ev s) < length (r_ev s') ->
  exists u k ks i rs c x', u < p_nu (r_p s) /\ r_pend (r_u s u) = k :: ks /\ r_dead (r_u s u) = false /\
    u_lease (p_up (r_p s) u) = LBusy i /\
    xr (r_fin (r_u s u)) (offers_upgrade (fr hostv part (r_p s) k)) (req_method (fr hostv part (r_p s) k))
       (skipn (r_pos (r_u s u)) (r_in (r_u s u))) = Ok (rs, c) x' /\ s' = rpost s u k i ks rs c x'.
Proof.
  intros St L.
  destruct St as [s p' St Lg Ll|s i u q r c w Hu St Pe De Po Fo|s u Hu St Pe De Po Fo|s u Hu St
                 |s u r Hu Fi La Ir Ok|s u r Hu Fi La Ir Ok|s u b Hu Fi|s u Hu|s u k ks i rs c x' Hu Pe De Li X];
    cbn [setp setr r_ev] in L; try lia.
  exists u, k, ks, i, rs, c, x'. repeat split; assumption.
Qed.

Lemma enabled_rc early hostv part prof rp xr :
  BoundaryContentOn (EnabledRead early hostv part prof xr) xr rp -> ReadContractOn early hostv part prof rp xr.
Proof.
  intros H s u k ks i Rs Bd Sc Hu Hb Pe De Li. revert H. apply bc_mono.
  intros eof up m x (-> & -> & -> & -> & _).
  exists s, u, k, ks, i. repeat split; assumption.
Qed.

Lemma enabled_reach_read early hostv part prof xr eof up m x :
  EnabledRead early hostv part prof xr eof up m x -> SR2.ReachRead early hostv part prof xr eof up m x.
Proof.
  intros (s & u & k & ks & i & Rs & (Bd & Sc) & Hu & Hb & Pe & _ & _ & E1 & E2 & E3 & E4).
  exists s, u, k, ks. repeat split; assumption.
Qed.

Lemma enabled_obs early hostv part prof xr1 xr2 eof up m x : SameObs xr1 xr2 ->
  EnabledRead early hostv part prof xr1 eof up m x -> EnabledRead early hostv part prof xr2 eof up m x.
Proof.
  intros H (s & u & k & ks & i & Rs & R). exists s, u, k, ks, i.
  split; [exact (rrreach_obs _ _ _ _ _ _ _ H Rs)|exact R].
Qed.

(** ** SR3-06: sufficiency *)

Section Suff.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.

  (** [XSafe] from the contract at the enabled reads alone (the SR2
      sections now assume only [ReadContractOn]). *)
  Theorem rc_xsafe rp xr : ReadContractOn early hostv part prof rp xr -> RRSafeIn early hostv part prof xr.
  Proof.
    intros Hx s u Rs ((Bd & Sc) & Hu).
    assert (Bs : BSafe early hostv part prof (bo s u))
      by exact (proj1 (int_safe_decomp early hostv part prof s) (int_safe_rc early hostv part prof Hc Hp rp xr Hx s Rs Bd Sc) u Hu).
    split; [split; [exact Bs|]|split].
    - destruct (pu_reach early hostv part (spec_full_mr prof) Hc Hp (r_p s)
                  (rr_pool early hostv part (spec_full_mr prof) xr s Rs) Bd Sc u Hu) as (Ho & _).
      unfold OutExact. cbn [xo x_b bo v_out v_fq]. rewrite Ho, D.bs_zs. reflexivity.
    - intros j e He. cbn [xo x_b x_ids bo v_ev] in *.
      destruct (rr_queue early hostv part (spec_full_mr prof) xr s u Rs Hu) as (Q & _).
      rewrite Q. exact (ids_exact_app _ _ _ _ He).
    - cbn [xo x_ids]. apply ids_on_nodup.
  Qed.

  Theorem obs_sufficient rp xr :
    ObservableBoundaryContentOn (EnabledRead early hostv part prof xr) xr rp -> RRSafeIn early hostv part prof xr.
  Proof.
    intros H. apply (rrsafe_obs _ _ _ _ xr (xnorm rp xr) (xnorm_obs rp xr)).
    apply (rc_xsafe rp). apply enabled_rc.
    apply (bc_mono _ (EnabledRead early hostv part prof xr)); [|exact (xnorm_bc _ _ _ H)].
    intros eof up m x. apply enabled_obs. apply sameobs_sym, xnorm_obs.
  Qed.

  (** The observable contract on all of [ResponseDomain] suffices too. *)
  Theorem obs_dom_sufficient rp xr :
    ObservableBoundaryContentOn ResponseDomain xr rp -> RRSafeIn early hostv part prof xr.
  Proof.
    intros H. apply (rrsafe_obs _ _ _ _ xr (xnorm rp xr) (xnorm_obs rp xr)).
    apply (rc_xsafe rp). apply bc_rc. exact (xnorm_bc _ _ _ H).
  Qed.
End Suff.

(** ** SR3-07/08: necessity *)

Lemma f2_sym a b : Forall2 rsp_sim a b -> Forall2 rsp_sim b a.
Proof. induction 1; constructor; auto using rsp_sim_sym. Qed.

Lemma server_ok_ne a ans : server_ok a ans = true -> concat (map rser ans) <> [].
Proof.
  destruct ans as [|r ans]; [discriminate|]. intros _. cbn [map concat].
  intros E. apply (f_equal (@length _)) in E. rewrite length_app in E. cbn in E.
  pose proof (rser_ne r) as N. destruct (rser r); [exact (N eq_refl)|cbn in E; lia].
Qed.

(** Safety on the reachable states of the deployment alone (no reader
    contract) gives the observable contract at every enabled read.  The
    proof runs the read, takes [XSafe] of the state after it, and reads
    off the new response's entry: the back end's request [a] there is,
    by [IdsExact], the one nginx wrote for the id it read for; its answer
    [ans] is the bytes the read consumed; [server_exchange_roundtrip]
    makes the RFC reader read [ans] off the same input and stop where the
    reader stopped. *)
Theorem obs_necessary early hostv part prof rp xr :
  RRSafeIn early hostv part prof xr -> ObservableBoundaryContentOn (EnabledRead early hostv part prof xr) xr rp.
Proof.
  intros Hs eof up m x rs c x' (s & u & k & ks & i & Rs & Ev & Hu & Hb & Pe & De & Li & -> & -> & -> & ->) X.
  pose proof (RR1 _ _ _ _ _ s _ Rs (enabled_read_step early hostv part (spec_full_mr prof) xr s u k ks i rs c x' Hu Pe De Li X)) as Rs'.
  destruct (Hs _ u Rs' (conj Ev Hu)) as (((es & _ & Vr) & _) & Ids & _).
  set (y := r_u s u) in *.
  set (e := EV i k u rs c (r_pos y) (length (r_in y) - length x')).
  assert (Vb : v_bad (bo (rpost s u k i ks rs c x') u) = false) by (cbn; rewrite fset_eq; exact Hb).
  destruct (Vr Vb) as (_ & Own).
  assert (He : In e (v_ev (bo (rpost s u k i ks rs c x') u))).
  { cbn [bo v_ev rpost r_ev]. apply filter_In. split; [apply in_or_app; right; left; reflexivity|].
    unfold ev_on. cbn. apply Nat.eqb_refl. }
  destruct (Own e He) as (j & q & w & rq & a & ans & E1 & E2 & _ & _ & _ & E6 & _ & _ & _ & E10 & E11 & E12).
  (* the request the back end answered is the one nginx wrote for [k] *)
  change (r_p (rpost s u k i ks rs c x')) with (r_p s) in *.
  pose proof (Ids j e E1) as Ik. cbn [xo x_ids rpost r_p e_id e] in Ik.
  cbn [bo v_log rpost r_p] in E2.
  destruct (lent_back _ _ _ _ _ _ _ _ E2) as (Ef & _).
  change (r_p (rpost s u k i ks rs c x')) with (r_p s) in Ef.
  rewrite <- ids_on_map, nth_error_map, Ik in Ef. cbn in Ef. injection Ef as Nk.
  assert (Sa : req_sim a (fr hostv part (r_p s) k)) by (unfold fr; rewrite Nk; exact E6).
  rewrite <- (offers_upgrade_sim _ _ Sa), <- (proj1 Sa).
  (* the bytes the read consumed are the answer *)
  cbn [e e_s e_t] in E10.
  assert (Vi : v_in (x_b (xo (rpost s u k i ks rs c x') u)) = r_in y) by (cbn; rewrite fset_eq; reflexivity).
  rewrite Vi in E10.
  cbn [e e_rs] in E12.
  fold y in E10.
  set (n := length (r_in y) - length x' - r_pos y) in *.
  set (x0 := skipn (r_pos y) (r_in y)).
  assert (Ne := server_ok_ne _ _ E11).
  assert (Lx : length (firstn n x0) = Nat.min n (length x0)) by apply length_firstn.
  assert (L0 : length x0 = length (r_in y) - r_pos y) by apply length_skipn.
  assert (Lc : length (concat (map rser ans)) > 0) by (destruct (concat (map rser ans)); [exfalso; exact (Ne eq_refl)|cbn; lia]).
  fold x0 in E10. rewrite E10 in Lx.
  assert (Ex : x0 = concat (map rser ans) ++ skipn n x0) by (rewrite <- E10; symmetry; apply firstn_skipn).
  assert (Ly : length (skipn n x0) = length x') by (rewrite length_skipn; unfold n in *; lia).
  rewrite Ex.
  destruct (server_exchange_roundtrip rp (r_fin y) a ans (skipn n x0) E11) as (rs' & c' & Ex' & Sm).
  exists rs', c', (skipn n x0). split; [exact Ex'|split; [exact Ly|]].
  exact (f2_sim_trans _ _ _ (f2_sym _ _ E12) (f2_sym _ _ Sm)).
Qed.

(** ** SR3-09: the characterization *)

Theorem safety_characterization early hostv part prof rp xr :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  RRSafeIn early hostv part prof xr <-> ObservableBoundaryContentOn (EnabledRead early hostv part prof xr) xr rp.
Proof.
  intros Hc Hp. split; [apply obs_necessary|apply (obs_sufficient early hostv part prof Hc Hp)].
Qed.

(** The byte form, for readers that read a prefix. *)
Theorem safety_characterization_bytes early hostv part prof rp xr :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> XSuffixOn (EnabledRead early hostv part prof xr) xr ->
  RRSafeIn early hostv part prof xr <-> BoundaryContentOn (EnabledRead early hostv part prof xr) xr rp.
Proof.
  intros Hc Hp Sx. rewrite <- (obs_bc_iff _ _ _ Sx). exact (safety_characterization early hostv part prof rp xr Hc Hp).
Qed.

Theorem reader_characterization rp xr :
  RRReaderSafe xr <-> forall early hostv part prof, S.HostCfg hostv -> (forall b, concat (part b) = b) ->
    ObservableBoundaryContentOn (EnabledRead early hostv part prof xr) xr rp.
Proof.
  split; intros H early hostv part prof Hc Hp.
  - exact (obs_necessary early hostv part prof rp xr (H early hostv part prof Hc Hp)).
  - exact (obs_sufficient early hostv part prof Hc Hp rp xr (H early hostv part prof Hc Hp)).
Qed.

(** In the Bi model: the observable contract at the enabled reads
    suffices for [ImplSR2.ReaderSafe]. *)
Theorem obs_reader_safe rp xr :
  (forall early hostv part prof, S.HostCfg hostv -> (forall b, concat (part b) = b) ->
     ObservableBoundaryContentOn (EnabledRead early hostv part prof xr) xr rp) -> SR2.ReaderSafe xr.
Proof. intros H. apply rr_bi_safe. exact (proj2 (reader_characterization rp xr) H). Qed.

(** The byte boundary is not necessary: [xpad] is safe in both models
    and misses [BoundaryContentOn]. *)
Theorem byte_boundary_unnecessary :
  exists xr, RRReaderSafe xr /\ SR2.ReaderSafe xr /\ ~ BoundaryContentOn ResponseDomain xr rstrict.
Proof.
  assert (H : RRReaderSafe (xpad rstrict)).
  { intros early hostv part prof Hc Hp. exact (obs_dom_sufficient early hostv part prof Hc Hp rstrict _ (xpad_obs _ _)). }
  exists (xpad rstrict). split; [exact H|split; [exact (rr_bi_safe _ H)|exact xpad_not_bc]].
Qed.

(** ** SR3-01: the SR2 witnesses, in the unified RR model *)

Module RW := FvNgxBridge.ImplRRWit.

Lemma pt_cat b : concat (RW.pt b) = b.
Proof. cbn. apply app_nil_r. Qed.

Lemma env14 : Env RW.w14.
Proof.
  split.
  - intros i Hi. vm_compute in Hi. destruct i as [|[|[|i]]]; try lia; vm_compute; reflexivity.
  - intros i q Hi Hq. vm_compute in Hi. destruct i as [|[|[|i]]]; try lia;
      vm_compute in Hq; repeat destruct Hq as [<-|Hq]; try contradiction; vm_compute; reflexivity.
Qed.

Lemma dep15 xr : DepRR 0 (RW.rd xr RW.w14 0 0 0).
Proof. split; [exact env14|vm_compute; lia]. Qed.

(** The SR2 witnesses run in a deployment in scope: neither is safe in
    the RR model, and each misses the observable contract at an enabled
    read. *)
Theorem short_not_rrsafe : ~ RRReaderSafe W.xshort.
Proof.
  intros H. destruct W.short_unsafe as (R & _ & N). apply N.
  exact (H RW.never RW.hv RW.pt strict RW.PW.host15 pt_cat W.sh15 0 R (dep15 W.xshort)).
Qed.

Theorem drop_not_rrsafe : ~ RRReaderSafe W.xdrop.
Proof.
  intros H. destruct W.drop_unsafe as (R & _ & N). apply N.
  exact (H RW.never RW.hv RW.pt strict RW.PW.host15 pt_cat W.dr15 0 R (dep15 W.xdrop)).
Qed.

Theorem boundary_indispensable_rr :
  exists xr, (forall D, ImplSR.XContentOn D xr rstrict /\ ImplSR.XConnOn D xr rstrict) /\
    ~ ImplSR.XBoundaryOn ResponseDomain xr rstrict /\ ~ RRReaderSafe xr.
Proof.
  exists W.xshort. split; [intros D; destruct (W.xshort_parts D) as (A & B & _); split; assumption|].
  split; [exact (proj2 (proj2 (W.xshort_parts ResponseDomain)))|exact short_not_rrsafe].
Qed.

Theorem content_indispensable_rr :
  exists xr, (forall D, ImplSR.XBoundaryOn D xr rstrict /\ ImplSR.XConnOn D xr rstrict) /\
    ~ ImplSR.XContentOn ResponseDomain xr rstrict /\ ~ RRReaderSafe xr.
Proof.
  exists W.xdrop. split; [intros D; destruct (W.xdrop_parts D) as (A & B & _); split; assumption|].
  split; [exact (proj2 (proj2 (W.xdrop_parts ResponseDomain)))|exact drop_not_rrsafe].
Qed.

(** ** The error close of nginx ([ImplSR.BStepE])

    [BEErr] and [BEWait] reach the same state, and the error code is not
    kept; SR's simulation ([drel_reach], [drel_xsafe], reader [xr] on both
    sides) carries safety from the model without them.  So reader safety
    is the same with and without nginx's error close. *)
Definition ReaderSafeErr (xr : xreader) : Prop :=
  forall early hostv part prof x, S.HostCfg hostv -> (forall b, concat (part b) = b) ->
    IR bst binit (ImplSR.BStepE early hostv part (spec_full_mr prof) xr) x -> DepB x ->
    XSafe early hostv part prof (boix x).

Theorem reader_safe_err xr : SR2.ReaderSafe xr <-> ReaderSafeErr xr.
Proof.
  split.
  - intros H early hostv part prof x Hc Hp Rx Dx.
    assert (K : ImplSR.XKeepSim xr xr) by (intros eof up m y rs c y' X; exists c; split; [exact X|exact (fun K => K)]).
    destruct (ImplSR.drel_reach early hostv part (spec_full_mr prof) xr xr K x Rx) as (x' & Rx' & Dr).
    apply (ImplSR.drel_xsafe early hostv part prof x x' Dr). apply (H early hostv part prof x' Hc Hp Rx').
    destruct Dr as (Ec & _). unfold DepB in *. rewrite Ec. exact Dx.
  - intros H early hostv part prof x Hc Hp Rx Dx. apply (H early hostv part prof x Hc Hp); [|exact Dx].
    clear Dx. induction Rx as [|x x' _ IH St]; [apply IR0|].
    exact (IR1 _ _ _ x x' IH (ImplSR.BEStep _ _ _ _ _ x x' St)).
Qed.

Theorem obs_reader_safe_err rp xr :
  (forall early hostv part prof, S.HostCfg hostv -> (forall b, concat (part b) = b) ->
     ObservableBoundaryContentOn (EnabledRead early hostv part prof xr) xr rp) -> ReaderSafeErr xr.
Proof. intros H. apply reader_safe_err. exact (obs_reader_safe rp xr H). Qed.
