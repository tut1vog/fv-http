(** * SR: safety-relevant refinement of the response reader

    RI showed that nginx's exchange reader does not meet
    [ExchangeRefinesOn ResponseDomain] (ImplRI.ngx_not_refines_on).  The
    contract is a sufficient condition for [XSafe]; this file asks which
    of its parts [XSafe] needs.  [XSafe], [rsp_sim], [ResponseDomain] and
    [ExchangeRefinesOn] are unchanged; new, weaker notions get new names.

    - SR01 [reach_read_enabled_on], [guarded_read_enabled]: coverage on a
      sub-domain makes the read step enabled on states whose next answer
      lies in that sub-domain.
    - SR02 [BStepE], [err_xsafe]: the model has no step for a reader that
      answers [Err] or [More]; with nginx's error handling added (the
      upstream connection is closed) [XSafe] still holds.
    - SR03 [XBoundaryOn], [XContentOn], [XConnOn], [refines_on_iff]: the
      contract is the conjunction of three separate properties.
    - SR04 [xsafe_cnorm]: [XSafe] does not observe the connection state an
      exchange was read with.
    - SR05 [XConnMonoOn], [SafeRefinesOn]: the safety-relevant contract:
      boundary, content, and a connection state that may close where the
      RFC reader keeps, never the reverse.
    - SR06 [refines_safe]: the full contract implies it.
    - SR07 [safe_xsafe], [safe_xsafe_err]: it suffices for [XSafe].
    - SR08 [safe_not_refines], [relaxed_safe], [relaxed_xsafe], and the
      witnesses in ImplSRWit.v: which parts are necessary.
    - SR09/SR10: docs/safety-refinement.md. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace ReqFwd ReqFwdSp InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvHttp Require NgxResp Grammar.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplRaw ImplPool ImplRR ImplSD
  ImplEA ImplEA2 ImplEA3 ImplBi ImplExact ImplRRWit ImplRC ImplRI.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplSD FvNgxBridge.ImplEA FvNgxBridge.ImplEA2
  FvNgxBridge.ImplEA3 FvNgxBridge.ImplBi FvNgxBridge.ImplExact.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module R := FvNgxBridge.ImplRaw.

(** ** SR04: [XSafe] does not observe the connection state of an event *)

Definition cnorm (e : ev) : ev := EV (e_cl e) (e_id e) (e_u e) (e_rs e) CClose (e_s e) (e_t e).

Definition oset (o : BObs) (l : list ev) : BObs :=
  BO (v_nc o) (v_log o) (v_fq o) (v_out o) (v_dlv o) (v_got o) (v_pos o) (v_bclosed o) l (v_in o) (v_ans o) (v_bad o).

Lemma nth_cnorm l l' j e : map cnorm l = map cnorm l' -> nth_error l j = Some e ->
  exists e', nth_error l' j = Some e' /\ cnorm e' = cnorm e.
Proof.
  intros El H. assert (H' : nth_error (map cnorm l') j = Some (cnorm e)) by (rewrite <- El, nth_error_map, H; reflexivity).
  rewrite nth_error_map in H'. destruct (nth_error l' j) as [e'|]; [|discriminate]. exists e'. split; [reflexivity|]. cbn in H'. congruence.
Qed.

Theorem xsafe_cnorm early hostv part prof o l ids :
  map cnorm l = map cnorm (v_ev o) -> XSafe early hostv part prof (XO o ids) -> XSafe early hostv part prof (XO (oset o l) ids).
Proof.
  intros El (((es & Hreq & Hresp) & Hout) & Hid & Hnd). unfold IdsExact in Hid. cbn [x_b x_ids] in Hid, Hnd.
  assert (Hi : forall j e, nth_error l j = Some e -> exists e', nth_error (v_ev o) j = Some e' /\ cnorm e' = cnorm e /\
                 nth_error ids j = Some (e_id e)).
  { intros j e H. destruct (nth_cnorm _ _ _ _ El H) as (e' & H' & C). exists e'. split; [exact H'|]. split; [exact C|].
    replace (e_id e) with (e_id (cnorm e)) by reflexivity. rewrite <- C. exact (Hid j e' H'). }
  split; [split|split].
  - exists es. split; [exact Hreq|]. intros Hbad. cbn [x_b] in *. destruct (Hresp Hbad) as (Hsd & He).
    change (v_ans (oset o l)) with (v_ans o). change (v_in (oset o l)) with (v_in o).
    change (v_log (oset o l)) with (v_log o). change (v_out (oset o l)) with (v_out o).
    change (v_got (oset o l)) with (v_got o). change (v_ev (oset o l)) with l in *.
    assert (Et : vce (oset o l) = vce o).
    { unfold vce. cbn [v_ev oset]. change (map e_t l) with (map (fun e => e_t (cnorm e)) l).
      rewrite <- (map_map cnorm e_t), El, map_map. reflexivity. }
    split; [cbv beta; rewrite Et; exact Hsd|].
    intros e Hin. destruct (In_nth_error _ _ Hin) as [j Ej].
    destruct (Hi j e Ej) as (e0 & E0 & C & Ij).
    destruct (He e0 (nth_error_In _ _ E0)) as (j' & q & w & rq & a & ans & E0' & R).
    assert (Jj : j' = j).
    { pose proof (Hid _ _ E0') as I'. pose proof (Hid _ _ E0) as I0.
      apply (proj1 (NoDup_nth_error ids) Hnd); [apply nth_error_Some; congruence|congruence]. }
    subst j'. exists j, q, w, rq, a, ans. split; [exact Ej|].
    replace (e_cl e) with (e_cl (cnorm e)) by reflexivity. replace (e_s e) with (e_s (cnorm e)) by reflexivity.
    replace (e_t e) with (e_t (cnorm e)) by reflexivity. replace (e_rs e) with (e_rs (cnorm e)) by reflexivity.
    rewrite <- C. cbn [cnorm e_cl e_s e_t e_rs]. rewrite Et. exact R.
  - exact Hout.
  - intros j e H. destruct (Hi j e H) as (_ & _ & _ & Ij). exact Ij.
  - exact Hnd.
Qed.

(** ** SR02: what the model does when the reader does not answer [Ok]

    [BStep]'s only response step is [BRead], which needs the reader to
    answer [Ok].  On [Err] (a malformed response: nginx sends a 502 to
    the client) and on [More] that never completes (proxy_read_timeout:
    a 504) the model has no step: the connection waits forever.  nginx
    closes the upstream connection.  [BStepE] adds that close. *)

Section Err.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variable xr : xreader.

  Definition bxo (x : bst) (k : nat) : res (list response * conn) :=
    xr (r_fin (b_y x)) (offers_upgrade (bfr hostv part (b_c x) k)) (req_method (bfr hostv part (b_c x) k))
       (skipn (r_pos (b_y x)) (r_in (b_y x))).

  Inductive BStepE : bst -> bst -> Prop :=
  | BEStep x x' : BStep early hostv part mr2 xr x x' -> BStepE x x'
  | BEErr x k ks n : b_busy x = true -> r_pend (b_y x) = k :: ks -> r_dead (b_y x) = false ->
      bxo x k = Err n -> BStepE x (setb x (setdead (b_y x)))
  | BEWait x k ks : b_busy x = true -> r_pend (b_y x) = k :: ks -> r_dead (b_y x) = false ->
      bxo x k = More -> BStepE x (setb x (setdead (b_y x))).

  (** SR02 audit: a step that hands out a response is a read that
      answered [Ok]; on [Err] or [More] for the waiting id no step of the
      model hands anything out. *)
  Lemma bstep_ev x x' : BStep early hostv part mr2 xr x x' -> b_ev x' <> b_ev x ->
    exists k ks rs cn x'', r_pend (b_y x) = k :: ks /\ bxo x k = Ok (rs, cn) x''.
  Proof.
    intros St Ne. destruct St; cbn [b_ev setb] in Ne; try (exfalso; apply Ne; reflexivity).
    exists k, ks, rs, cn, x'. split; assumption.
  Qed.

  Theorem err_no_read x k ks : r_pend (b_y x) = k :: ks -> (forall rs cn x'', bxo x k <> Ok (rs, cn) x'') ->
    forall x', BStep early hostv part mr2 xr x x' -> b_ev x' = b_ev x.
  Proof.
    intros Pe N x' St. destruct St; cbn [b_ev setb]; try reflexivity.
    match goal with H : r_pend _ = _ :: _, X : xr _ _ _ _ = Ok _ _ |- _ =>
      rewrite Pe in H; injection H as <- _; exfalso; exact (N _ _ _ X) end.
  Qed.
End Err.

(** ** The simulation behind SR02 and SR07

    A run with reader [xr] and nginx's error close ([BStepE]) is matched
    by a run with a reader [xr2] that reads the same responses up to the
    same byte and keeps the connection at least where [xr] keeps it.
    The two runs agree on everything but the connection state of each
    event and the dead flag of the connection, which is set in the run
    of [xr] whenever it is set in the run of [xr2]. *)

Definition DRel (x x' : bst) : Prop :=
  b_c x' = b_c x /\ b_busy x' = b_busy x /\ map cnorm (b_ev x') = map cnorm (b_ev x) /\
  exists d, b_y x' = (let y := b_y x in RU (r_in y) (r_pos y) (r_pend y) d (r_fin y) (r_ans y) (r_cur y) (r_bad y)) /\
            (d = true -> r_dead (b_y x) = true).

Definition XKeepSim (xr xr2 : xreader) : Prop :=
  forall eof up m x rs c x', xr eof up m x = Ok (rs, c) x' ->
    exists c', xr2 eof up m x = Ok (rs, c') x' /\ (is_keep c = true -> is_keep c' = true).

Section Sim.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variables xr xr2 : xreader.
  Hypothesis Hsim : XKeepSim xr xr2.

  Lemma drel_step x x' x2 : DRel x x' -> BStepE early hostv part mr2 xr x x2 ->
    exists x2', (x2' = x' \/ BStep early hostv part mr2 xr2 x' x2') /\ DRel x2 x2'.
  Proof.
    intros (Ec & Eb & Ee & d & Ey & Hd) St.
    destruct x' as [c' y' ev' bz']. cbn [b_c b_busy b_ev b_y] in Ec, Eb, Ee, Ey. subst c' bz' y'.
    destruct St as [x x2 St|x k ks n Hb Pe De X|x k ks Hb Pe De X].
    2, 3: exists (BS (b_c x) (RU (r_in (b_y x)) (r_pos (b_y x)) (r_pend (b_y x)) d (r_fin (b_y x)) (r_ans (b_y x))
                         (r_cur (b_y x)) (r_bad (b_y x))) ev' (b_busy x));
          split; [left; reflexivity|];
          split; [reflexivity|]; split; [reflexivity|]; split; [exact Ee|];
          exists d; split; [reflexivity|]; intros _; reflexivity.
    destruct St as [x c2 Rs Nr|k0 n u y ev q r cl Ncl Cq Em Bi|c y ev Bi|x r Fi Lt Hi Ok1|x r Fi Lt Hi Ok1|x b Fi|x|
                    x k ks rs cn x'' Hb Pe De X].
    - (* BRaw *)
      eexists. split; [right; apply BRaw; [exact Rs|exact Nr]|].
      cbn [b_c b_y b_ev b_busy]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ee|].
      exists d. split; [reflexivity|exact Hd].
    - (* BAccept *)
      cbn [b_c b_y b_ev b_busy] in *. destruct Bi as (B1 & B2 & B3 & B4).
      assert (d = false) by (destruct d; [specialize (Hd eq_refl); congruence|reflexivity]). subst d.
      destruct y as [i0 p0 pe0 de0 fi0 an0 cu0 ba0]. cbn [r_in r_pos r_pend r_dead r_fin r_ans r_cur r_bad] in *. subst de0.
      eexists. split; [right; apply BAccept; [exact Ncl|exact Cq|exact Em|repeat split; assumption]|].
      cbn [b_c b_y b_ev b_busy]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ee|].
      exists false. split; [reflexivity|discriminate].
    - (* BRelease *)
      cbn [b_c b_y b_ev b_busy] in *. destruct Bi as (B1 & B2 & B3 & B4).
      assert (d = false) by (destruct d; [specialize (Hd eq_refl); congruence|reflexivity]). subst d.
      destruct y as [i0 p0 pe0 de0 fi0 an0 cu0 ba0]. cbn [r_in r_pos r_pend r_dead r_fin r_ans r_cur r_bad] in *. subst de0.
      eexists. split; [right; apply BRelease; repeat split; assumption|].
      cbn [b_c b_y b_ev b_busy]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ee|].
      exists false. split; [reflexivity|discriminate].
    - (* BAnsI *)
      eexists. split; [right; refine (BAnsI _ _ _ _ _ _ r _ _ _ _); cbn [b_c b_y]; eassumption|].
      cbn [b_c b_y b_ev b_busy setb]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ee|].
      exists d. split; [reflexivity|exact Hd].
    - (* BAnsF *)
      eexists. split; [right; refine (BAnsF _ _ _ _ _ _ r _ _ _ _); cbn [b_c b_y]; eassumption|].
      cbn [b_c b_y b_ev b_busy setb]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ee|].
      exists d. split; [reflexivity|exact Hd].
    - (* BJunk *)
      eexists. split; [right; refine (BJunk _ _ _ _ _ _ b _); cbn [b_c b_y]; eassumption|].
      cbn [b_c b_y b_ev b_busy setb]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ee|].
      exists d. split; [reflexivity|exact Hd].
    - (* BFin *)
      eexists. split; [right; exact (BFin _ _ _ _ _ _)|].
      cbn [b_c b_y b_ev b_busy setb]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ee|].
      exists d. split; [reflexivity|exact Hd].
    - (* BRead *)
      assert (d = false) by (destruct d; [specialize (Hd eq_refl); congruence|reflexivity]). subst d.
      destruct (Hsim _ _ _ _ _ _ _ X) as (cn2 & X2 & Hk).
      eexists. split; [right; refine (BRead _ _ _ _ _ _ k ks rs cn2 x'' _ _ _ _); cbn [b_c b_y b_busy r_pend r_dead r_fin r_pos r_in]; first [eassumption|reflexivity]|].
      cbv zeta. cbn [b_c b_y b_ev b_busy]. split; [reflexivity|]. split; [reflexivity|].
      split; [simpl; rewrite !map_app, Ee; reflexivity|].
      exists (negb (is_keep cn2)). split; [reflexivity|]. cbn [r_dead].
      destruct (is_keep cn) eqn:K; [rewrite (Hk eq_refl); discriminate|reflexivity].
  Qed.

  Lemma drel_reach x : IR bst binit (BStepE early hostv part mr2 xr) x ->
    exists x', IR bst binit (BStep early hostv part mr2 xr2) x' /\ DRel x x'.
  Proof.
    induction 1 as [|x x2 Rx IH St].
    - exists binit. split; [constructor|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists false. split; [reflexivity|discriminate].
    - destruct IH as (x' & Rx' & Dr). destruct (drel_step x x' x2 Dr St) as (x2' & [->|St'] & Dr2).
      + exists x'. split; [exact Rx'|exact Dr2].
      + exists x2'. split; [exact (IR1 _ _ _ _ _ Rx' St')|exact Dr2].
  Qed.
End Sim.

Lemma drel_obs x x' : DRel x x' -> boix x = XO (oset (x_b (boix x')) (b_ev x)) (x_ids (boix x')).
Proof.
  intros (Ec & Eb & Ee & d & Ey & _). destruct x as [c y ev bz], x' as [c' y' ev' bz'].
  cbn [b_c b_y b_ev b_busy] in *. subst c' bz' y'. reflexivity.
Qed.

Theorem drel_xsafe early hostv part prof x x' : DRel x x' ->
  XSafe early hostv part prof (boix x') -> XSafe early hostv part prof (boix x).
Proof.
  intros Dr H. rewrite (drel_obs x x' Dr). apply xsafe_cnorm; [|exact H].
  destruct Dr as (_ & _ & Ee & _). symmetry. exact Ee.
Qed.

(** ** SR03: the contract, decomposed *)

Section Parts.
  Variables (D : bool -> bool -> bytes -> bytes -> Prop) (xr : xreader) (rp : RProfile).

  (** Boundary: the RFC reader reads an exchange and stops at the same byte. *)
  Definition XBoundaryOn : Prop :=
    forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
      exists rs' c', spec_exchange rp eof up m x = Ok (rs', c') x'.

  (** Content: the RFC reader reads the same responses, up to [rsp_sim]. *)
  Definition XContentOn : Prop :=
    forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
      exists rs' c' x'', spec_exchange rp eof up m x = Ok (rs', c') x'' /\ Forall2 rsp_sim rs rs'.

  (** Connection: the RFC reader leaves the connection in the same state. *)
  Definition XConnOn : Prop :=
    forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
      exists rs' x'', spec_exchange rp eof up m x = Ok (rs', c) x''.

  (** SR05.  Connection, safety-relevant: where the reader keeps the
      connection, the RFC reader keeps it.  The reader may close where
      the RFC reader keeps. *)
  Definition XConnMonoOn : Prop :=
    forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
      exists rs' c' x'', spec_exchange rp eof up m x = Ok (rs', c') x'' /\ (is_keep c = true -> is_keep c' = true).

  Theorem refines_on_iff : ExchangeRefinesOn D xr rp <-> XBoundaryOn /\ XContentOn /\ XConnOn.
  Proof.
    split.
    - intros H. split; [|split]; intros eof up m x rs c x' Dx X; destruct (H _ _ _ _ _ _ _ Dx X) as (rs' & E & Sm).
      + exists rs', c. exact E.
      + exists rs', c, x'. split; [exact E|exact Sm].
      + exists rs', x'. exact E.
    - intros (Hb & Hc & Hn) eof up m x rs c x' Dx X.
      destruct (Hb _ _ _ _ _ _ _ Dx X) as (rs1 & c1 & E1).
      destruct (Hc _ _ _ _ _ _ _ Dx X) as (rs2 & c2 & x2 & E2 & Sm).
      destruct (Hn _ _ _ _ _ _ _ Dx X) as (rs3 & x3 & E3).
      rewrite E1 in E2, E3. injection E2 as <- <- <-. injection E3 as <- <- _.
      exists rs1. split; [exact E1|exact Sm].
  Qed.

  (** SR05: the safety-relevant contract. *)
  Definition SafeRefinesOn : Prop := XBoundaryOn /\ XContentOn /\ XConnMonoOn.

  Lemma safe_on_single : SafeRefinesOn ->
    forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
      exists rs' c', spec_exchange rp eof up m x = Ok (rs', c') x' /\ Forall2 rsp_sim rs rs' /\
                     (is_keep c = true -> is_keep c' = true).
  Proof.
    intros (Hb & Hc & Hn) eof up m x rs c x' Dx X.
    destruct (Hb _ _ _ _ _ _ _ Dx X) as (rs1 & c1 & E1).
    destruct (Hc _ _ _ _ _ _ _ Dx X) as (rs2 & c2 & x2 & E2 & Sm).
    destruct (Hn _ _ _ _ _ _ _ Dx X) as (rs3 & c3 & x3 & E3 & K).
    rewrite E1 in E2, E3. injection E2 as <- <- <-. injection E3 as <- <- _.
    exists rs1, c1. split; [exact E1|]. split; [exact Sm|exact K].
  Qed.

  (** SR06: the full contract implies the safety-relevant one. *)
  Theorem refines_safe : ExchangeRefinesOn D xr rp -> SafeRefinesOn.
  Proof.
    intros H. apply refines_on_iff in H as (Hb & Hc & Hn). split; [exact Hb|]. split; [exact Hc|].
    intros eof up m x rs c x' Dx X. destruct (Hn _ _ _ _ _ _ _ Dx X) as (rs' & x'' & E).
    exists rs', c, x''. split; [exact E|exact (fun K => K)].
  Qed.
End Parts.

(** ** SR07: the safety-relevant contract suffices for [XSafe] *)

(** The reader that takes [xr]'s responses and boundary and, where the
    RFC reader agrees on the boundary and keeps at least as often, the
    RFC reader's connection state. *)
Definition xstar (xr : xreader) (rp : RProfile) : xreader := fun eof up m x =>
  match xr eof up m x with
  | Ok (rs, c) x' =>
      match spec_exchange rp eof up m x with
      | Ok (_, c') x'' => if bytes_eqb x'' x' && implb (is_keep c) (is_keep c') then Ok (rs, c') x' else Ok (rs, c) x'
      | _ => Ok (rs, c) x'
      end
  | o => o
  end.

Lemma xstar_keep xr rp : XKeepSim xr (xstar xr rp).
Proof.
  intros eof up m x rs c x' X. unfold xstar. rewrite X.
  destruct (spec_exchange rp eof up m x) as [[rs' c'] x''| | |]; try (exists c; split; [reflexivity|exact (fun K => K)]).
  destruct (bytes_eqb x'' x' && implb (is_keep c) (is_keep c')) eqn:G.
  - exists c'. split; [reflexivity|]. apply andb_true_iff in G as [_ G]. intros K. rewrite K in G. exact G.
  - exists c. split; [reflexivity|exact (fun K => K)].
Qed.

Lemma xstar_refines D xr rp : SafeRefinesOn D xr rp -> ExchangeRefinesOn D (xstar xr rp) rp.
Proof.
  intros H eof up m x rs c x' Dx X. unfold xstar in X.
  destruct (xr eof up m x) as [[rs0 c0] x0| | |] eqn:E0; try discriminate.
  destruct (safe_on_single D xr rp H _ _ _ _ _ _ _ Dx E0) as (rs' & c' & Es & Sm & K).
  rewrite Es in X. replace (bytes_eqb x0 x0) with true in X by (symmetry; apply bytes_eqb_eq; reflexivity).
  replace (implb (is_keep c0) (is_keep c')) with true in X by (destruct (is_keep c0); [rewrite (K eq_refl)|]; reflexivity).
  cbn [andb] in X. injection X as <- <- <-. exists rs'. split; [exact Es|exact Sm].
Qed.

Theorem safe_xsafe_err early hostv part prof rp xr x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> SafeRefinesOn ResponseDomain xr rp ->
  IR bst binit (BStepE early hostv part (spec_full_mr prof) xr) x -> DepB x ->
  XSafe early hostv part prof (boix x).
Proof.
  intros Hc Hp Hs Rx Dx.
  destruct (drel_reach early hostv part (spec_full_mr prof) xr (xstar xr rp) (xstar_keep xr rp) x Rx) as (x' & Rx' & Dr).
  apply (drel_xsafe early hostv part prof x x' Dr).
  apply (ImplRC.bi_impl_secure_exact_on early hostv part prof rp (xstar xr rp) x' Hc Hp (xstar_refines _ _ _ Hs) Rx').
  destruct Dr as (Ec & _). unfold DepB in *. rewrite Ec. exact Dx.
Qed.

Lemma ir_lift early hostv part mr2 xr x :
  IR bst binit (BStep early hostv part mr2 xr) x -> IR bst binit (BStepE early hostv part mr2 xr) x.
Proof. induction 1; [constructor|]. eapply IR1; [eassumption|]. apply BEStep. assumption. Qed.

Theorem safe_xsafe early hostv part prof rp xr x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> SafeRefinesOn ResponseDomain xr rp ->
  IR bst binit (BStep early hostv part (spec_full_mr prof) xr) x -> DepB x ->
  XSafe early hostv part prof (boix x).
Proof. intros Hc Hp Hs Rx. exact (safe_xsafe_err early hostv part prof rp xr x Hc Hp Hs (ir_lift _ _ _ _ _ _ Rx)). Qed.

(** SR02: the error close keeps [XSafe] under the existing contract. *)
Corollary err_xsafe early hostv part prof rp xr x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> ExchangeRefinesOn ResponseDomain xr rp ->
  IR bst binit (BStepE early hostv part (spec_full_mr prof) xr) x -> DepB x ->
  XSafe early hostv part prof (boix x).
Proof. intros Hc Hp Hx. exact (safe_xsafe_err early hostv part prof rp xr x Hc Hp (refines_safe _ _ _ Hx)). Qed.

(** ** SR08: nginx's reader with only the necessary connection guard

    [ImplRI.ngx_guarded] refuses a response whose Connection header nginx
    and the RFC read differently, in either direction.  By SR07 only one
    direction matters: nginx keeping a connection the RFC reader closes.
    [ngx_relaxed] refuses only that direction; it reads the
    "Connection: x-close" witness, which [ngx_guarded] refuses. *)

Module RI := FvNgxBridge.ImplRI.
Module NR := FvHttp.NgxResp.

Definition keep_ok (r : response) : bool :=
  implb (negb (RI.has_close (rsp_fields r))) (persistent (snd (rsp_version r)) (rsp_fields r)).

Definition ngx_relaxed : xreader := fun eof up m x =>
  if bytes_eqb m Grammar.s_CONNECT then Err 502 else
  let go := match RI.ngx_exchange eof up m x with
            | Ok ([r], c) rest => if keep_ok r then Ok ([r], c) rest else Err 502
            | o => o
            end in
  match NR.srun NR.SStart x with
  | NR.SOk _ _ code _ => if (100 <=? code) && (code <? 200) then Err 502 else go
  | _ => go
  end.

Lemma relaxed_single rp eof up m x rs c x' : ResponseDomain eof up m x -> ngx_relaxed eof up m x = Ok (rs, c) x' ->
  exists rs' c', spec_exchange rp eof up m x = Ok (rs', c') x' /\ Forall2 rsp_sim rs rs' /\
                 (is_keep c = true -> is_keep c' = true).
Proof.
  intros Dx X. unfold ngx_relaxed in X.
  destruct (bytes_eqb m Grammar.s_CONNECT) eqn:Ecn; [discriminate|]. cbv zeta in X.
  destruct Dx as [a ans y Ok Eu Em Ty|a cur Eu Em Fi|].
  - subst m. pose proof Ok as Ok'. unfold server_ok in Ok'. rewrite !andb_true_iff in Ok'.
    destruct Ok' as [[Hsh Hall] _].
    destruct ans as [|r0 rest]; [discriminate|].
    assert (Or : rser_ok (req_method a) r0 = true).
    { apply one_ok_rser. cbn [forallb] in Hall. apply andb_true_iff in Hall. tauto. }
    replace (concat (map rser (r0 :: rest)) ++ y) with (rser r0 ++ (concat (map rser rest) ++ y)) in X
      by (cbn [map concat]; rewrite app_assoc; reflexivity).
    rewrite (RI.srun_rser_r _ _ _ Or) in X.
    destruct (RI.rser_ok_facts _ _ Or) as (Hv & Hs & _).
    destruct ((100 <=? rsp_status r0) && (rsp_status r0 <? 200)) eqn:E1; [discriminate|].
    assert (Hst : 200 <= rsp_status r0).
    { apply andb_false_iff in E1 as [E1|E1]; [apply Nat.leb_gt in E1; lia|apply Nat.ltb_ge in E1; lia]. }
    assert (Er : rest = []).
    { destruct rest as [|r1 rest]; [reflexivity|]. exfalso. cbn [shape_ok] in Hsh.
      unfold interim in Hsh. replace (rsp_status r0 <? 200) with false in Hsh by (symmetry; apply Nat.ltb_ge; lia).
      rewrite andb_false_r in Hsh. discriminate Hsh. }
    subst rest. cbn [map concat app] in X.
    rewrite (RI.ngx_exchange_rser eof up (req_method a) r0 y Or Hst Ecn) in X.
    destruct (NR.uhandle_all NR.uix0 (rsp_fields r0)); [|discriminate].
    destruct (keep_ok r0) eqn:Ek; [|discriminate]. injection X as <- <- <-.
    destruct (RI.spec_exchange_rser rp eof up (req_method a) r0 y Or Hst Ecn) as (r' & E & Sm).
    exists [r'], (if persistent 1 (rsp_fields r0) then Response.CKeep else Response.CClose).
    split; [|split; [constructor; [exact Sm|constructor]|]].
    + replace (concat (map rser [r0]) ++ y) with (rser r0 ++ y) by (cbn; rewrite List.app_nil_r; reflexivity). exact E.
    + unfold keep_ok in Ek. rewrite Hv in Ek. cbn [snd] in Ek.
      destruct (RI.has_close (rsp_fields r0)); [discriminate|]. cbn in Ek. rewrite Ek. reflexivity.
  - exfalso. destruct cur as [|r0 cur]; cbn [map concat] in X.
    + cbn [NR.srun] in X. destruct (RI.ngx_exchange eof up m []) eqn:E; try discriminate.
      destruct eof; discriminate E.
    + inversion Fi as [|? ? [Hi Ho] _]; subst.
      rewrite (RI.srun_rser_r _ _ _ (one_ok_rser _ _ Ho)) in X.
      unfold interim in Hi. apply andb_true_iff in Hi as [Hi _]. rewrite Hi in X. discriminate.
  - exfalso. cbn [NR.srun] in X. destruct (RI.ngx_exchange eof up m []) eqn:E; try discriminate.
    destruct eof; discriminate E.
Qed.

Lemma single_safe D xr rp :
  (forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
     exists rs' c', spec_exchange rp eof up m x = Ok (rs', c') x' /\ Forall2 rsp_sim rs rs' /\
                    (is_keep c = true -> is_keep c' = true)) -> SafeRefinesOn D xr rp.
Proof.
  intros H. split; [|split]; intros eof up m x rs c x' Dx X; destruct (H _ _ _ _ _ _ _ Dx X) as (rs' & c' & E & Sm & K).
  - exists rs', c'. exact E.
  - exists rs', c', x'. split; [exact E|exact Sm].
  - exists rs', c', x'. split; [exact E|exact K].
Qed.

Theorem relaxed_safe rp : SafeRefinesOn ResponseDomain ngx_relaxed rp.
Proof. apply single_safe. intros. eapply relaxed_single; eassumption. Qed.

(** It reads every exchange the guarded reader reads, the same way. *)
Lemma ca_keep r : RI.conn_agrees r = true -> keep_ok r = true.
Proof.
  unfold RI.conn_agrees, keep_ok. intros Ea. apply Bool.eqb_prop in Ea. rewrite Ea, negb_involutive.
  destruct (persistent _ _); reflexivity.
Qed.

Lemma guarded_relaxed eof up m x rs c x' : RI.ngx_guarded eof up m x = Ok (rs, c) x' -> ngx_relaxed eof up m x = Ok (rs, c) x'.
Proof.
  unfold RI.ngx_guarded, ngx_relaxed. destruct (bytes_eqb m Grammar.s_CONNECT); [discriminate|]. cbv zeta.
  destruct (RI.ngx_exchange eof up m x) as [[[|r [|r1 l]] c0] rest| | |];
    [ | destruct (RI.conn_agrees r) eqn:Ea; [rewrite (ca_keep r Ea)|] | | | | ];
    destruct (NR.srun NR.SStart x); try (destruct (_ && _)); intros H; try discriminate H; exact H.
Qed.

Theorem relaxed_adequate rp : ExchangeAdequate ngx_relaxed rp RI.CoverDomain.
Proof.
  intros eof up m x rs c x' Dx E. destruct (RI.guarded_adequate rp _ _ _ _ _ _ _ Dx E) as (rs' & X).
  exists rs'. exact (guarded_relaxed _ _ _ _ _ _ _ X).
Qed.

(** The "x-close" witness: in [ResponseDomain], refused by the guarded
    reader, read by the relaxed one; there the relaxed reader closes and
    the RFC reader keeps.  So [SafeRefinesOn] is strictly weaker than
    [ExchangeRefinesOn], and the relaxed reader meets only the former. *)
Theorem relaxed_reads_x eof up :
  RI.ngx_guarded eof up (req_method RI.a1) (rser RI.rX) = Err 502 /\
  ngx_relaxed eof up (req_method RI.a1) (rser RI.rX) = Ok ([RI.rX], Response.CClose) [].
Proof. destruct eof; split; vm_compute; reflexivity. Qed.

Theorem relaxed_not_refines rp : ~ ExchangeRefinesOn ResponseDomain ngx_relaxed rp.
Proof.
  intros H.
  assert (Dx : ResponseDomain false (offers_upgrade RI.a1) (req_method RI.a1) (concat (map rser [RI.rX]) ++ []))
    by exact (RDAns _ _ _ RI.a1 [RI.rX] [] RI.okX eq_refl eq_refl ImplRC.btail_nil).
  replace (concat (map rser [RI.rX]) ++ []) with (rser RI.rX) in Dx by (cbn [map concat]; rewrite !List.app_nil_r; reflexivity).
  destruct (relaxed_reads_x false (offers_upgrade RI.a1)) as [_ Xn].
  destruct (RI.ngx_conn_substring false (offers_upgrade RI.a1) rp) as [_ (r' & Xs & _)].
  destruct (H _ _ _ _ _ _ _ Dx Xn) as (rs' & Xs' & _). rewrite Xs in Xs'. discriminate Xs'.
Qed.

Corollary safe_not_refines rp : exists xr, SafeRefinesOn ResponseDomain xr rp /\ ~ ExchangeRefinesOn ResponseDomain xr rp.
Proof. exists ngx_relaxed. split; [exact (relaxed_safe rp)|exact (relaxed_not_refines rp)]. Qed.

(** End to end: nginx's relaxed reader, with its error close. *)
Theorem relaxed_xsafe early hostv part prof x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  IR bst binit (BStepE early hostv part (spec_full_mr prof) ngx_relaxed) x -> DepB x ->
  XSafe early hostv part prof (boix x).
Proof. intros Hc Hp. exact (safe_xsafe_err early hostv part prof rstrict ngx_relaxed x Hc Hp (relaxed_safe rstrict)). Qed.

(** The guarded reader, with its error close (SR02 for RI10). *)
Theorem guarded_xsafe_err early hostv part prof x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  IR bst binit (BStepE early hostv part (spec_full_mr prof) RI.ngx_guarded) x -> DepB x ->
  XSafe early hostv part prof (boix x).
Proof. intros Hc Hp. exact (err_xsafe early hostv part prof rstrict RI.ngx_guarded x Hc Hp (RI.guarded_refines_on rstrict)). Qed.

(** ** SR01: coverage on a sub-domain, and when the read step is enabled

    [ImplRC.reach_read_enabled] needs adequacy on all of [ResponseDomain].
    The guarded reader is adequate on [CoverDomain] only, and adequacy on
    a sub-domain does not give adequacy on the domain.  The theorem below
    takes adequacy on any [D], and asks that the state's unread bytes lie
    in [D]. *)

Theorem reach_read_enabled_on (D : bool -> bool -> bytes -> bytes -> Prop) early hostv part prof rp xr s u k ks i :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  ExchangeRefinesOn ResponseDomain xr rp -> ExchangeAdequate xr rp D ->
  RRReach early hostv part (spec_full_mr prof) xr s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
  r_bad (r_u s u) = false -> r_pend (r_u s u) = k :: ks -> r_dead (r_u s u) = false ->
  u_lease (p_up (r_p s) u) = LBusy i ->
  length (filter (ev_on u) (r_ev s)) < length (r_ans (r_u s u)) ->
  D (r_fin (r_u s u)) (offers_upgrade (fr hostv part (r_p s) k)) (req_method (fr hostv part (r_p s) k))
    (skipn (r_pos (r_u s u)) (r_in (r_u s u))) ->
  exists ans rs c rest s',
    nth_error (r_ans (r_u s u)) (length (filter (ev_on u) (r_ev s))) = Some ans /\
    skipn (r_pos (r_u s u)) (r_in (r_u s u)) = concat (map rser ans) ++ rest /\
    xr (r_fin (r_u s u)) (offers_upgrade (fr hostv part (r_p s) k)) (req_method (fr hostv part (r_p s) k))
       (skipn (r_pos (r_u s u)) (r_in (r_u s u))) = Ok (rs, c) rest /\
    Forall2 rsp_sim rs ans /\
    RRStep early hostv part (spec_full_mr prof) xr s s'.
Proof.
  intros Hc Hp Hx Ha Rs Bd Sc Hu Hb Pe De Li Lt HD.
  pose proof (ci_reach early hostv part prof rp xr Hc Hp Hx s Rs Bd Sc u Hu) as C.
  destruct (ImplRC.ciy_ans _ _ _ C Hb Lt) as (ans & rest & Ea & Lg & Ok & Ex).
  pose proof (ctx_head early hostv part prof xr Hc Hp s u k ks Rs Bd Sc Hu Pe Lg) as Sim.
  pose proof (ImplRC.reach_dom early hostv part prof rp xr s u k ks (r_fin (r_u s u)) Hc Hp Hx Rs Bd Sc Hu Hb Pe) as Dx.
  set (a := nth (length (filter (ev_on u) (r_ev s))) (gl (r_p s) u) rq0) in *.
  assert (Eu : offers_upgrade (fr hostv part (r_p s) k) = offers_upgrade a) by (symmetry; exact (offers_upgrade_sim _ _ Sim)).
  assert (Em : req_method (fr hostv part (r_p s) k) = req_method a) by (exact (eq_sym (proj1 Sim))).
  destruct (ImplRC.dom_spec_reads rp (r_fin (r_u s u)) a ans rest Ok) as (rs' & c & X' & S').
  rewrite <- Eu, <- Em, <- Ex in X'.
  destruct (Ha _ _ _ _ _ _ _ HD X') as (rs & X).
  destruct (Hx _ _ _ _ _ _ _ Dx X) as (rs2 & X2 & S2). rewrite X' in X2. injection X2 as <-.
  exists ans, rs, c, rest. eexists.
  split; [exact Ea|]. split; [exact Ex|]. split; [exact X|]. split; [exact (f2_sim_trans _ _ _ S2 S')|].
  exact (RRead early hostv part (spec_full_mr prof) xr s u k ks i rs c rest Hu Pe De Li X).
Qed.

(** The unread bytes of a reachable connection: the next answer, then
    whole answers and interim responses ([BTail]). *)
Lemma ciy_ans_tail y evs g :
  CIy y evs g -> r_bad y = false -> length evs < length (r_ans y) ->
  exists ans rest, nth_error (r_ans y) (length evs) = Some ans /\ length evs < length g /\
    server_ok (nth (length evs) g rq0) ans = true /\
    skipn (r_pos y) (r_in y) = concat (map rser ans) ++ rest /\ BTail rest.
Proof.
  intros C Hb Lt. destruct (C Hb) as (E1 & D1 & P1 & F1 & L1 & S1 & C1 & F2).
  set (D := length evs) in *.
  assert (Fa : Forall (fun rs => exists a, server_ok a rs = true) (r_ans y)).
  { apply Forall_forall. intros rs Hi. destruct (In_nth_error _ _ Hi) as [j Ej].
    assert (Lj : j < length g) by (assert (j < length (r_ans y)) by (apply nth_error_Some; congruence); lia).
    exists (nth j g rq0). exact (S1 j _ rs (nth_error_nth' g rq0 Lj) Ej). }
  destruct (nth_error (r_ans y) D) as [aD|] eqn:Ea; [|apply nth_error_None in Ea; lia].
  assert (Lg : D < length g) by lia.
  exists aD, (W (skipn (S D) (r_ans y)) ++ concat (map rser (r_cur y))).
  split; [reflexivity|]. split; [exact Lg|]. split; [exact (S1 D _ aD (nth_error_nth' g rq0 Lg) Ea)|]. split.
  - rewrite E1, P1, (W_split (r_ans y) D), <- app_assoc, skipn_len_app.
    rewrite (skipn_cons_nth _ _ _ Ea), W_cons, <- app_assoc. reflexivity.
  - exists (skipn (S D) (r_ans y)), (r_cur y). split; [reflexivity|]. split; [exact (forall_skipn _ _ _ Fa)|].
    exists (nth (length (r_ans y)) g rq0). exact F2.
Qed.

(** The deployment condition for the guarded reader, on the back end's
    next answer alone: one final response, not to CONNECT, with the two
    Connection readings agreeing and a Content-Length nginx can parse. *)
Definition CoverAns (a : request) (ans : list response) : Prop :=
  exists r, ans = [r] /\ 200 <= rsp_status r /\ bytes_eqb (req_method a) Grammar.s_CONNECT = false /\
            RI.conn_agrees r = true /\ RI.CLFits (rsp_fields r).

Theorem guarded_read_enabled early hostv part prof s u k ks i :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  RRReach early hostv part (spec_full_mr prof) RI.ngx_guarded s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
  r_bad (r_u s u) = false -> r_pend (r_u s u) = k :: ks -> r_dead (r_u s u) = false ->
  u_lease (p_up (r_p s) u) = LBusy i ->
  length (filter (ev_on u) (r_ev s)) < length (r_ans (r_u s u)) ->
  (forall ans, nth_error (r_ans (r_u s u)) (length (filter (ev_on u) (r_ev s))) = Some ans ->
     CoverAns (nth (length (filter (ev_on u) (r_ev s))) (gl (r_p s) u) rq0) ans) ->
  exists ans rs c rest s',
    nth_error (r_ans (r_u s u)) (length (filter (ev_on u) (r_ev s))) = Some ans /\
    skipn (r_pos (r_u s u)) (r_in (r_u s u)) = concat (map rser ans) ++ rest /\
    RI.ngx_guarded (r_fin (r_u s u)) (offers_upgrade (fr hostv part (r_p s) k)) (req_method (fr hostv part (r_p s) k))
       (skipn (r_pos (r_u s u)) (r_in (r_u s u))) = Ok (rs, c) rest /\
    Forall2 rsp_sim rs ans /\
    RRStep early hostv part (spec_full_mr prof) RI.ngx_guarded s s'.
Proof.
  intros Hc Hp Rs Bd Sc Hu Hb Pe De Li Lt Hcov.
  pose proof (RI.guarded_refines_on rstrict) as Hx.
  apply (reach_read_enabled_on RI.CoverDomain early hostv part prof rstrict RI.ngx_guarded s u k ks i
           Hc Hp Hx (RI.guarded_adequate rstrict) Rs Bd Sc Hu Hb Pe De Li Lt).
  pose proof (ci_reach early hostv part prof rstrict RI.ngx_guarded Hc Hp Hx s Rs Bd Sc u Hu) as C.
  destruct (ciy_ans_tail _ _ _ C Hb Lt) as (ans & rest & Ea & Lg & Ok & Ex & Ty).
  pose proof (ctx_head early hostv part prof RI.ngx_guarded Hc Hp s u k ks Rs Bd Sc Hu Pe Lg) as Sim.
  set (a := nth (length (filter (ev_on u) (r_ev s))) (gl (r_p s) u) rq0) in *.
  destruct (Hcov ans Ea) as (r & -> & Hst & Hcn & Hca & Hfit).
  assert (Eu : offers_upgrade (fr hostv part (r_p s) k) = offers_upgrade a) by (symmetry; exact (offers_upgrade_sim _ _ Sim)).
  assert (Em : req_method (fr hostv part (r_p s) k) = req_method a) by (exact (eq_sym (proj1 Sim))).
  rewrite Eu, Em, Ex. cbn [map concat]. rewrite List.app_nil_r.
  exact (RI.CD _ a r rest Ok Hst Hcn Hca Hfit Ty).
Qed.
