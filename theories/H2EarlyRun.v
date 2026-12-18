(** * F6: concrete runs of the early-forwarding HTTP/2 chain

    [estep_fn]/[erun]: an executable step of [H2Early.EStep], sound
    ([erun_sound]).  Two runs on the frames of [H2Run] (lenient profile,
    HPACK [p_std], the RFC back end [spec_full_mr strict]):

    - [early_run_witness]: stream 1 (POST /a) is started after its
      HEADERS frame; after its first DATA frame nginx has sent bytes of a
      request that is not finished ([s_tail] non-empty, nothing in
      [s_fwd]); END_STREAM finishes it, the back end takes one request
      with content "hi", and [early_corresp_sp] applies to the run;
    - [early_reset_witness]: the same stream is reset (RST_STREAM) after
      its first DATA frame; nginx aborts the request and closes the
      connection with the bytes of an unfinished request on it.
      [early_reset_no_commit]: whatever the back end does afterwards
      (any sequence of deliveries, reads and closes), it takes no
      request. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair ReqFwdSp CompSpec CompStream CompTrace ChainRun
  InstIdent InstH1 NgxPolicy NgxH2Pair H2Chain H2Run StreamTrace H2Early.
From FvHttp Require H2State H2Wire H2Frame Hpack.
Import ListNotations.

Inductive eev := EVFrame (f : H2Wire.frame) | EVCommit (s : nat) | EVBack (e : ev qwrite).

Section Fn.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat).
  Variables (hostv : bytes) (hp : Hpack.hprofile).
  Variable mr2 : mreader request byte.

  Definition estep_fn (S : ej) (e : eev) : option ej :=
    match e with
    | EVFrame f =>
        let res := H2State.conn_recv p r limit (e_c S) f in
        match c_of res, in_frame hp (e_hp S) (e_in S) f (ok_of res) with
        | Some c', Some (hst', I') =>
            match e_cur S with
            | Some s =>
                if Nat.eqb (H2Wire.f_sid f) s then
                  if in_dec Nat.eq_dec s (reset_by f res) then
                    Some (fr_upd S c' hst' I' f res None (e_done S) (abort2 (e_s2 S)))
                  else
                    match ew_of hostv (I' s) with
                    | Some w =>
                        if s_fclosed _ _ _ (e_s2 S) then None
                        else if in_dec Nat.eq_dec s (ended_by (e_c S) c' f) then
                          Some (fr_upd S c' hst' I' f res None (e_done S ++ [(s, I' s)]) (done2 (e_s2 S) w))
                        else Some (fr_upd S c' hst' I' f res (Some s) (e_done S) (part2 (e_s2 S) (pend w)))
                    | None => None
                    end
                else Some (fr_upd S c' hst' I' f res (e_cur S) (e_done S) (e_s2 S))
            | None => Some (fr_upd S c' hst' I' f res (e_cur S) (e_done S) (e_s2 S))
            end
        | _, _ => None
        end
    | EVCommit s =>
        match e_cur S with
        | Some _ => None
        | None =>
            if in_dec Nat.eq_dec s (e_cm S) then None
            else if in_dec Nat.eq_dec s (e_rs S) then None
            else match ew_of hostv (e_in S s) with
                 | None => None
                 | Some w =>
                     if s_fclosed _ _ _ (e_s2 S) then None
                     else if in_dec Nat.eq_dec s (e_en S) then
                       Some (EJ (e_c S) (e_hp S) (e_in S) (e_fr S) (e_en S) (e_rs S) (e_cm S ++ [s]) None
                                (e_done S ++ [(s, e_in S s)]) (e_heads S ++ [w]) (done2 (e_s2 S) w))
                     else
                       Some (EJ (e_c S) (e_hp S) (e_in S) (e_fr S) (e_en S) (e_rs S) (e_cm S ++ [s]) (Some s)
                                (e_done S) (e_heads S ++ [w]) (part2 (e_s2 S) (pend w)))
                 end
        end
    | EVBack e =>
        match e with
        | EWrite _ _ | EAbort _ _ _ => None
        | _ => option_map (fun s2' => EJ (e_c S) (e_hp S) (e_in S) (e_fr S) (e_en S) (e_rs S) (e_cm S) (e_cur S)
                                         (e_done S) (e_heads S) s2')
                 (step_fn byte qwrite request qw_bytes_sp mr2 (e_s2 S) e)
        end
    end.

  Fixpoint erun (S : ej) (es : list eev) : option ej :=
    match es with
    | [] => Some S
    | e :: es => match estep_fn S e with Some S' => erun S' es | None => None end
    end.

  Lemma estep_fn_sound S e S' : estep_fn S e = Some S' -> EStep p r limit hostv hp mr2 S S'.
  Proof.
    intros H. destruct e as [f|s|e]; cbn [estep_fn] in H.
    - destruct (c_of _) as [c'|] eqn:Ec; [|discriminate].
      destruct (in_frame hp (e_hp S) (e_in S) f _) as [[hst' I']|] eqn:Ei; [|discriminate].
      pose proof (c_of_survives _ _ Ec) as Sv.
      destruct (e_cur S) as [s|] eqn:Ecur.
      + destruct (Nat.eqb_spec (H2Wire.f_sid f) s) as [Es|Ns].
        * destruct (in_dec Nat.eq_dec s (reset_by f _)) as [Rs|Rs].
          -- injection H as <-. eapply EFrameReset; eauto.
          -- destruct (ew_of hostv (I' s)) as [w|] eqn:Ew; [|discriminate].
             destruct (s_fclosed _ _ _ (e_s2 S)) eqn:Fc; [discriminate|].
             destruct (in_dec Nat.eq_dec s (ended_by (e_c S) c' f)) as [En|En]; injection H as <-.
             ++ eapply EFrameEnd; eauto.
             ++ eapply EFrameMore; eauto.
        * injection H as <-. rewrite <- Ecur. eapply EFrameOther; eauto.
          rewrite Ecur. intros E. injection E as E. exact (Ns (eq_sym E)).
      + injection H as <-. rewrite <- Ecur. eapply EFrameOther; eauto. rewrite Ecur. discriminate.
    - destruct (e_cur S) eqn:Ecur; [discriminate|].
      destruct (in_dec Nat.eq_dec s (e_cm S)) as [|Nm]; [discriminate|].
      destruct (in_dec Nat.eq_dec s (e_rs S)) as [|Nr]; [discriminate|].
      destruct (ew_of hostv (e_in S s)) as [w|] eqn:Ew; [|discriminate].
      destruct (s_fclosed _ _ _ (e_s2 S)) eqn:Fc; [discriminate|].
      destruct (in_dec Nat.eq_dec s (e_en S)) as [En|En]; injection H as <-.
      + eapply ECommitWhole; eauto.
      + eapply ECommit; eauto.
    - destruct e as [w|w k|d| |]; try discriminate H;
        destruct (step_fn _ _ _ _ _ _ _) as [s2'|] eqn:E; try discriminate H; injection H as <-;
        (refine (EBack _ _ _ _ _ _ S _ s2' _ (step_fn_sound _ _ _ _ qw_ok_ws_rt _ _ _ _ _ E)); exact I).
  Qed.

  Theorem erun_sound es : forall S S', EReach p r limit hostv hp mr2 S -> erun S es = Some S' ->
    EReach p r limit hostv hp mr2 S'.
  Proof.
    induction es as [|e es IH]; intros S S' R H; cbn in H.
    - injection H as <-. exact R.
    - destruct (estep_fn S e) as [S1|] eqn:E; [|discriminate H].
      exact (IH S1 S' (ERS _ _ _ _ _ _ _ _ R (estep_fn_sound S e S1 E)) H).
  Qed.

  (** Back-end events change neither the finished streams nor the
      started requests. *)
  Lemma erun_back es : forall S S', erun S (map EVBack es) = Some S' ->
    e_done S' = e_done S /\ e_heads S' = e_heads S.
  Proof.
    induction es as [|e es IH]; intros S S' H; cbn [erun map] in H.
    - injection H as <-. auto.
    - destruct e; cbn [estep_fn] in H; try discriminate H;
        destruct (step_fn _ _ _ _ _ _ _) as [s2'|]; cbn [option_map] in H; try discriminate H;
        destruct (IH _ _ H) as [A B]; cbn in A, B; auto.
  Qed.
End Fn.

(** [early_corresp] with the RFC back end on nginx's bytes. *)
Corollary early_corresp_sp p r limit hostv hp q S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true ->
  EReach p r limit hostv hp (spec_full_mr q) S -> rt_ok (e_heads S) ->
  (forall i a, nth_error (s_got _ _ _ (e_s2 S)) i = Some a ->
     exists s x rin, nth_error (e_done S) i = Some (s, x) /\ In s (e_cm S) /\ In s (e_en S) /\
       h2_req x = Some rin /\ R_h2 hostv rin a) /\
  NoDup (map fst (e_done S)) /\
  length (s_got _ _ _ (e_s2 S)) <= length (e_done S).
Proof.
  intros Hh H Rt.
  exact (early_corresp p r limit hostv hp (spec_full_mr q) Hh (spec_full_tr_ws_sp q) (spec_full_stable q) S H Rt).
Qed.

(** ** The runs *)
Abbreviation erun_h2 := (erun H2State.p_lenient H2State.RServer 100 hostv_h2 Hpack.p_std (spec_full_mr strict)).
Abbreviation ER := (EReach H2State.p_lenient H2State.RServer 100 hostv_h2 Hpack.p_std (spec_full_mr strict)).
Abbreviation einit_h2 := (einit Hpack.p_std).

Definition f_rst1 := H2Wire.mkFrame H2Frame.FT_RST_STREAM 0 1 [Byte.x00; Byte.x00; Byte.x00; Byte.x08].

(** Deliver everything on the connection, then read. *)
Definition eread (S : ej) : list eev :=
  [EVBack (EDeliver qwrite (length (wire byte qwrite request qw_bytes_sp (e_s2 S)))); EVBack (ERead qwrite)].

Definition ea : option ej := erun_h2 einit_h2 [EVFrame f_open1; EVCommit 1; EVFrame f_d1].
Definition eb : option ej := match ea with Some X => erun_h2 X [EVFrame f_end1] | None => None end.
Definition ec : option ej := match eb with Some X => erun_h2 X (eread X) | None => None end.
Definition er : option ej := match ea with Some X => erun_h2 X [EVFrame f_rst1] | None => None end.
Definition er2 : option ej := match er with Some X => erun_h2 X (eread X) | None => None end.

Definition eobserve (S : ej) :=
  (e_cm S, map fst (e_done S), length (s_fwd _ _ _ (e_s2 S)), nonempty _ (s_tail _ _ _ (e_s2 S)),
   s_fclosed _ _ _ (e_s2 S), map req_body (s_got _ _ _ (e_s2 S)), forallb rt_target (e_heads S)).

Lemma hostv_ok : H1Ser.field_ok (host_hdr hostv_h2) && Abnf.matchb host_value hostv_h2 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma erun_chain S0 es S : ER S0 -> erun_h2 S0 es = Some S -> ER S.
Proof. intros R E. exact (erun_sound _ _ _ _ _ _ es S0 S R E). Qed.

Lemma ea_obs : option_map eobserve ea = Some ([1], [], 0, true, false, [], true).
Proof. vm_compute. reflexivity. Qed.
Lemma ec_obs : option_map eobserve ec = Some ([1], [1], 1, false, false, [[Byte.x68; Byte.x69]], true).
Proof. vm_compute. reflexivity. Qed.
Lemma er_obs : option_map eobserve er = Some ([1], [], 0, true, true, [], true).
Proof. vm_compute. reflexivity. Qed.
Lemma er2_obs : option_map (fun S => length (s_got _ _ _ (e_s2 S))) er2 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Lemma rt_of_forallb l : forallb rt_target l = true -> rt_ok l.
Proof. intros H. apply Forall_forall. intros w Iw. exact (proj1 (forallb_forall _ _) H w Iw). Qed.

Lemma nonempty_ne (l : bytes) : nonempty _ l = true -> l <> [].
Proof. destruct l; cbn; [discriminate|intros _; discriminate]. Qed.

Theorem early_run_witness :
  exists Sa Sc, ER Sa /\ ER Sc /\
    (** after the first DATA frame: bytes of an unfinished request on the wire *)
    e_cm Sa = [1] /\ e_done Sa = [] /\ s_fwd _ _ _ (e_s2 Sa) = [] /\ s_tail _ _ _ (e_s2 Sa) <> [] /\
    s_fclosed _ _ _ (e_s2 Sa) = false /\ s_got _ _ _ (e_s2 Sa) = [] /\
    (** after END_STREAM and a read: one request, content "hi" *)
    map fst (e_done Sc) = [1] /\ length (s_fwd _ _ _ (e_s2 Sc)) = 1 /\
    map req_body (s_got _ _ _ (e_s2 Sc)) = [[Byte.x68; Byte.x69]] /\
    rt_ok (e_heads Sc) /\
    (forall i a, nth_error (s_got _ _ _ (e_s2 Sc)) i = Some a ->
       exists s x rin, nth_error (e_done Sc) i = Some (s, x) /\ In s (e_cm Sc) /\ In s (e_en Sc) /\
         h2_req x = Some rin /\ R_h2 hostv_h2 rin a).
Proof.
  destruct ea as [Sa|] eqn:Ea; [|pose proof ea_obs as X; rewrite Ea in X; discriminate X].
  pose proof ea_obs as Oa. rewrite Ea in Oa. cbn in Oa. unfold eobserve in Oa.
  injection Oa as Cm Dn Fw Tl Fc Gt _.
  destruct eb as [Sb|] eqn:Eb; [|pose proof ec_obs as X; unfold ec in X; rewrite Eb in X; discriminate X].
  destruct ec as [Sc|] eqn:Ec; [|pose proof ec_obs as X; rewrite Ec in X; discriminate X].
  pose proof ec_obs as Oc. rewrite Ec in Oc. cbn in Oc. unfold eobserve in Oc.
  injection Oc as _ Dc Fc' _ _ Gc Rc.
  assert (Ra : ER Sa) by (unfold ea in Ea; exact (erun_chain _ _ _ (ER0 _ _ _ _ _ _) Ea)).
  assert (Rb : ER Sb) by (unfold eb in Eb; rewrite Ea in Eb; exact (erun_chain _ _ _ Ra Eb)).
  assert (Rr : ER Sc) by (unfold ec in Ec; rewrite Eb in Ec; exact (erun_chain _ _ _ Rb Ec)).
  assert (Rt : rt_ok (e_heads Sc)) by exact (rt_of_forallb _ Rc).
  exists Sa, Sc. split; [exact Ra|]. split; [exact Rr|].
  split; [exact Cm|]. split; [destruct (e_done Sa); [reflexivity|discriminate Dn]|].
  split; [destruct (s_fwd _ _ _ (e_s2 Sa)); [reflexivity|discriminate Fw]|].
  split; [exact (nonempty_ne _ Tl)|]. split; [exact Fc|].
  split; [destruct (s_got _ _ _ (e_s2 Sa)); [reflexivity|discriminate Gt]|].
  split; [exact Dc|]. split; [exact Fc'|]. split; [exact Gc|]. split; [exact Rt|].
  exact (proj1 (early_corresp_sp _ _ _ _ _ _ _ hostv_ok Rr Rt)).
Qed.

Theorem early_reset_witness :
  exists Sr, ER Sr /\ e_cm Sr = [1] /\ e_done Sr = [] /\ s_fclosed _ _ _ (e_s2 Sr) = true /\
    s_tail _ _ _ (e_s2 Sr) <> [] /\ rt_ok (e_heads Sr) /\
    (** the back end, delivered everything and reading, takes nothing *)
    (exists S2, erun_h2 Sr (eread Sr) = Some S2 /\ s_got _ _ _ (e_s2 S2) = []) /\
    (** nor after any back-end events *)
    (forall es S', erun_h2 Sr (map EVBack es) = Some S' -> s_got _ _ _ (e_s2 S') = []).
Proof.
  destruct ea as [Sa|] eqn:Ea; [|pose proof ea_obs as X; rewrite Ea in X; discriminate X].
  destruct er as [Sr|] eqn:Er; [|pose proof er_obs as X; rewrite Er in X; discriminate X].
  pose proof er_obs as Or. rewrite Er in Or. cbn in Or. unfold eobserve in Or.
  injection Or as Cm Dn _ Tl Fc _ Rh.
  assert (Dn' : e_done Sr = []) by (destruct (e_done Sr); [reflexivity|discriminate Dn]).
  assert (Ra : ER Sa) by (unfold ea in Ea; exact (erun_chain _ _ _ (ER0 _ _ _ _ _ _) Ea)).
  assert (Rr : ER Sr) by (unfold er in Er; rewrite Ea in Er; exact (erun_chain _ _ _ Ra Er)).
  assert (Rt : rt_ok (e_heads Sr)) by exact (rt_of_forallb _ Rh).
  exists Sr. split; [exact Rr|]. split; [exact Cm|]. split; [exact Dn'|]. split; [exact Fc|].
  split; [exact (nonempty_ne _ Tl)|]. split; [exact Rt|]. split.
  - pose proof er2_obs as O2. unfold er2 in O2. rewrite Er in O2.
    destruct (erun_h2 Sr (eread Sr)) as [S2|]; [|discriminate O2]. cbn in O2. injection O2 as L.
    exists S2. split; [reflexivity|]. destruct (s_got _ _ _ (e_s2 S2)); [reflexivity|discriminate L].
  - intros es S' E. destruct (erun_back _ _ _ _ _ _ es Sr S' E) as [Ed Eh].
    rewrite <- Eh in Rt.
    destruct (early_corresp_sp _ _ _ _ _ _ _ hostv_ok (erun_chain _ _ _ Rr E) Rt) as (_ & _ & L).
    rewrite Ed, Dn' in L. cbn in L. destruct (s_got _ _ _ (e_s2 S')); [reflexivity|cbn in L; lia].
Qed.
