(** * F5/F6: concrete runs of the early-forwarding HTTP/3 chain

    [qstep_fn]/[qrun]: an executable step of [H3Early.QStep], sound
    ([qrun_sound]).  Runs on [H3Run]'s QPACK setting (static table
    [sget3], the section of stream 0 a POST /a):

    - [early3_run_witness]: stream 0's HEADERS frame arrives and nginx
      starts the request; after a DATA frame "h" nginx has sent bytes of a
      request that is not finished; a DATA frame "i" with FIN finishes it,
      the back end takes one request with content "hi", and
      [early3_corresp_sp] applies;
    - [early3_reset_witness]: the stream is reset after "h"; nginx aborts
      and closes with the bytes of an unfinished request on the
      connection, and after that no sequence of back-end events yields a
      request. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair ReqFwdSp CompSpec CompStream CompTrace ChainRun
  InstIdent InstH1 NgxPolicy NgxH2Pair DownOrder H2Chain H3Chain H3Run StreamTrace H2Early H3Early.
From FvHttp Require H3Wire H3Msg QpackH3 Qpack.
Import ListNotations.

Inductive qev := Q3Frame (sid : nat) (d : bytes) (fin : bool) | Q3Reset (sid : nat) | Q3Qpack (e : QpackH3.qcev)
               | Q3Commit (s : nat) | Q3Back (e : ev qwrite).

Section Fn.
  Variables (reject : nat -> bool) (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (mr2 : mreader request byte).

  Definition other_frame (S : ej3) (sid : nat) (d : bytes) (fin : bool) : option ej3 :=
    if Nat.eqb (sid mod 4) 0 then
      if in_dec Nat.eq_dec sid (q_sk S) then None else Some (fupd S sid d fin (q_cur S) (q_done S) (q_s2 S))
    else None.

  Definition qstep_fn (S : ej3) (e : qev) : option ej3 :=
    match e with
    | Q3Frame sid d fin =>
        match q_cur S with
        | Some (s0, c0, hs) =>
            if Nat.eqb sid s0 then
              if in_dec Nat.eq_dec sid (q_sk S) then None
              else if s_fclosed _ _ _ (q_s2 S) then None
              else if fin then
                match H3Wire.h3_front reject true (q_rb S sid ++ d) with
                | H3Wire.NOk m =>
                    match ew3 hostv hs (H3Wire.n_data m) with
                    | Some w => Some (fupd S sid d true None (q_done S ++ [(sid, c0, q_rb S sid ++ d)]) (done2 (q_s2 S) w))
                    | None => None
                    end
                | _ => None
                end
              else
                match cview reject (upd3 (q_rb S) sid (q_rb S sid ++ d)) sid with
                | Some (hdr, dd) =>
                    match ew3 hostv hs dd with
                    | Some w => Some (fupd S sid d false (q_cur S) (q_done S) (part2 (q_s2 S) (pend w)))
                    | None => None
                    end
                | None => None
                end
            else other_frame S sid d fin
        | None => other_frame S sid d fin
        end
    | Q3Reset sid =>
        match q_cur S with
        | Some (s0, c0, hs) =>
            if Nat.eqb sid s0 then
              Some (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S ++ [sid]) (q_cm S) None (q_done S) (q_heads S) (abort2 (q_s2 S)))
            else Some (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S ++ [sid]) (q_cm S) (q_cur S) (q_done S) (q_heads S) (q_s2 S))
        | None => Some (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S ++ [sid]) (q_cm S) (q_cur S) (q_done S) (q_heads S) (q_s2 S))
        end
    | Q3Qpack ev =>
        match QpackH3.qc_step qpf sget promised (q_c S) ev with
        | Some c' => Some (EJ3 c' (q_rb S) (q_sk S) (q_rs S) (q_cm S) (q_cur S) (q_done S) (q_heads S) (q_s2 S))
        | None => None
        end
    | Q3Commit s =>
        match q_cur S with
        | Some _ => None
        | None =>
            if in_dec Nat.eq_dec s (q_cm S) then None
            else if in_dec Nat.eq_dec s (q_rs S) then None
            else if s_fclosed _ _ _ (q_s2 S) then None
            else if in_dec Nat.eq_dec s (q_sk S) then
              match H3Wire.h3_front reject true (q_rb S s) with
              | H3Wire.NOk m =>
                  match QpackH3.dq_conn s (q_c S) 0 (H3Wire.n_header m) with
                  | H3Msg.QdOk hs =>
                      match ew3 hostv hs (H3Wire.n_data m) with
                      | Some w => Some (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S) (q_cm S ++ [s]) None
                                            (q_done S ++ [(s, q_c S, q_rb S s)]) (q_heads S ++ [w]) (done2 (q_s2 S) w))
                      | None => None
                      end
                  | _ => None
                  end
              | _ => None
              end
            else
              match cview reject (q_rb S) s with
              | Some (hdr, dd) =>
                  match QpackH3.dq_conn s (q_c S) 0 hdr with
                  | H3Msg.QdOk hs =>
                      match ew3 hostv hs dd with
                      | Some w => Some (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S) (q_cm S ++ [s]) (Some (s, q_c S, hs))
                                            (q_done S) (q_heads S ++ [w]) (part2 (q_s2 S) (pend w)))
                      | None => None
                      end
                  | _ => None
                  end
              | None => None
              end
        end
    | Q3Back e =>
        match e with
        | EWrite _ _ | EAbort _ _ _ => None
        | _ => option_map (fun s2' => EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S) (q_cm S) (q_cur S) (q_done S) (q_heads S) s2')
                 (step_fn byte qwrite request qw_bytes_sp mr2 (q_s2 S) e)
        end
    end.

  Fixpoint qrun (S : ej3) (es : list qev) : option ej3 :=
    match es with
    | [] => Some S
    | e :: es => match qstep_fn S e with Some S' => qrun S' es | None => None end
    end.

  Abbreviation QS := (QStep reject qpf sget promised hostv mr2).

  Lemma other_frame_sound S sid d fin S' : cur_sid S <> Some sid -> other_frame S sid d fin = Some S' -> QS S S'.
  Proof.
    unfold other_frame. intros Nc H.
    destruct (Nat.eqb_spec (sid mod 4) 0) as [Hm|]; [|discriminate].
    destruct (in_dec Nat.eq_dec sid (q_sk S)) as [|Nk]; [discriminate|]. injection H as <-.
    apply QFrameOther; assumption.
  Qed.

  Lemma qstep_fn_sound S e S' : qstep_fn S e = Some S' -> QS S S'.
  Proof.
    intros H. destruct e as [sid d fin|sid|ev|s|e]; cbn [qstep_fn] in H.
    - destruct (q_cur S) as [[[s0 c0] hs]|] eqn:Ec.
      + destruct (Nat.eqb_spec sid s0) as [<-|Ne].
        * destruct (in_dec Nat.eq_dec sid (q_sk S)) as [|Nk]; [discriminate|].
          destruct (s_fclosed _ _ _ (q_s2 S)) eqn:Fc; [discriminate|].
          destruct fin.
          -- destruct (H3Wire.h3_front reject true (q_rb S sid ++ d)) eqn:Ef; try discriminate.
             destruct (ew3 hostv hs (H3Wire.n_data m)) as [w|] eqn:Ew; [|discriminate]. injection H as <-.
             eapply QFrameEnd; eassumption.
          -- destruct (cview reject (upd3 (q_rb S) sid (q_rb S sid ++ d)) sid) as [[hdr dd]|] eqn:V; [|discriminate].
             destruct (ew3 hostv hs dd) as [w|] eqn:Ew; [|discriminate]. injection H as <-.
             rewrite <- Ec. eapply QFrameMore; eassumption.
        * apply (other_frame_sound S sid d fin); [|exact H].
          unfold cur_sid. rewrite Ec. cbn. intros E. injection E as E. exact (Ne (eq_sym E)).
      + apply (other_frame_sound S sid d fin); [|exact H]. unfold cur_sid. rewrite Ec. discriminate.
    - destruct (q_cur S) as [[[s0 c0] hs]|] eqn:Ec.
      + destruct (Nat.eqb_spec sid s0) as [<-|Ne]; injection H as <-.
        * eapply QResetCur; eassumption.
        * rewrite <- Ec. apply QResetOther. unfold cur_sid. rewrite Ec. cbn. intros E. injection E as E. exact (Ne (eq_sym E)).
      + injection H as <-. rewrite <- Ec. apply QResetOther. unfold cur_sid. rewrite Ec. discriminate.
    - destruct (QpackH3.qc_step qpf sget promised (q_c S) ev) as [c'|] eqn:Eq; [|discriminate]. injection H as <-.
      eapply QQpack; eassumption.
    - destruct (q_cur S) eqn:Ec; [discriminate|].
      destruct (in_dec Nat.eq_dec s (q_cm S)) as [|Nm]; [discriminate|].
      destruct (in_dec Nat.eq_dec s (q_rs S)) as [|Nr]; [discriminate|].
      destruct (s_fclosed _ _ _ (q_s2 S)) eqn:Fc; [discriminate|].
      destruct (in_dec Nat.eq_dec s (q_sk S)) as [Ik|Nk].
      + destruct (H3Wire.h3_front reject true (q_rb S s)) eqn:Ef; try discriminate.
        destruct (QpackH3.dq_conn s (q_c S) 0 (H3Wire.n_header m)) eqn:Dq; try discriminate.
        destruct (ew3 hostv fs (H3Wire.n_data m)) as [w|] eqn:Ew; [|discriminate]. injection H as <-.
        eapply QCommitWhole; eassumption.
      + destruct (cview reject (q_rb S) s) as [[hdr dd]|] eqn:V; [|discriminate].
        destruct (QpackH3.dq_conn s (q_c S) 0 hdr) eqn:Dq; try discriminate.
        destruct (ew3 hostv fs dd) as [w|] eqn:Ew; [|discriminate]. injection H as <-.
        eapply QCommit; eassumption.
    - destruct e as [w|w k|d| |]; try discriminate H;
        destruct (step_fn _ _ _ _ _ _ _) as [s2'|] eqn:E; try discriminate H; injection H as <-;
        (refine (QBack _ _ _ _ _ _ S _ s2' _ (step_fn_sound _ _ _ _ qw_ok_ws_rt _ _ _ _ _ E)); exact I).
  Qed.

  Theorem qrun_sound t0 es : forall S S', QReach reject qpf sget promised hostv mr2 t0 S -> qrun S es = Some S' ->
    QReach reject qpf sget promised hostv mr2 t0 S'.
  Proof.
    induction es as [|e es IH]; intros S S' R H; cbn in H.
    - injection H as <-. exact R.
    - destruct (qstep_fn S e) as [S1|] eqn:E; [|discriminate H].
      exact (IH S1 S' (QRS _ _ _ _ _ _ _ _ _ R (qstep_fn_sound S e S1 E)) H).
  Qed.

  Lemma qrun_back es : forall S S', qrun S (map Q3Back es) = Some S' ->
    q_done S' = q_done S /\ q_heads S' = q_heads S.
  Proof.
    induction es as [|e es IH]; intros S S' H; cbn [qrun map] in H.
    - injection H as <-. auto.
    - destruct e; cbn [qstep_fn] in H; try discriminate H;
        destruct (step_fn _ _ _ _ _ _ _) as [s2'|]; cbn [option_map] in H; try discriminate H;
        destruct (IH _ _ H) as [A B]; cbn in A, B; auto.
  Qed.
End Fn.

Corollary early3_corresp_sp reject qpf sget promised hostv q t0 S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true ->
  QReach reject qpf sget promised hostv (spec_full_mr q) t0 S -> rt_ok (q_heads S) ->
  (forall i a, nth_error (s_got _ _ _ (q_s2 S)) i = Some a ->
     exists s c0 x rin, nth_error (q_done S) i = Some (s, c0, x) /\ In s (q_cm S) /\ In s (q_sk S) /\
       H3Req reject c0 s x rin /\ R_h2 hostv rin a) /\
  NoDup (map sid3 (q_done S)) /\
  length (s_got _ _ _ (q_s2 S)) <= length (q_done S).
Proof.
  intros Hh H Rt.
  exact (early3_corresp reject qpf sget promised hostv (spec_full_mr q) t0 Hh (spec_full_tr_ws_sp q) (spec_full_stable q) S H Rt).
Qed.

(** ** The runs *)
Abbreviation qrun3 := (qrun reject3 Qpack.q_impatient sget3 1 hostv3 (spec_full_mr strict)).
Abbreviation QR := (QReach reject3 Qpack.q_impatient sget3 1 hostv3 (spec_full_mr strict) QpackH3.ex_t0).
Abbreviation qinit3 := (qinit QpackH3.ex_t0).

(** DATA frames "h" and "i" (type 0, length 1). *)
Definition b_h : bytes := [Byte.x00; Byte.x01; Byte.x68].
Definition b_i : bytes := [Byte.x00; Byte.x01; Byte.x69].

Definition qread (S : ej3) : list qev :=
  [Q3Back (EDeliver qwrite (length (wire byte qwrite request qw_bytes_sp (q_s2 S)))); Q3Back (ERead qwrite)].

Definition qa : option ej3 :=
  qrun3 qinit3 [Q3Qpack (QpackH3.CSection 0 0 sec_post); Q3Frame 0 b_hdr false; Q3Commit 0; Q3Frame 0 b_h false].
Definition qb : option ej3 := match qa with Some X => qrun3 X [Q3Frame 0 b_i true] | None => None end.
Definition qc : option ej3 := match qb with Some X => qrun3 X (qread X) | None => None end.
Definition qr : option ej3 := match qa with Some X => qrun3 X [Q3Reset 0] | None => None end.
Definition qr2 : option ej3 := match qr with Some X => qrun3 X (qread X) | None => None end.

Definition qobserve (S : ej3) :=
  (q_cm S, map sid3 (q_done S), length (s_fwd _ _ _ (q_s2 S)), nonempty _ (s_tail _ _ _ (q_s2 S)),
   s_fclosed _ _ _ (q_s2 S), map req_body (s_got _ _ _ (q_s2 S)), forallb rt_target (q_heads S)).

Lemma rt3_of_forallb l : forallb rt_target l = true -> rt_ok l.
Proof. intros H. apply Forall_forall. intros w Iw. exact (proj1 (forallb_forall _ _) H w Iw). Qed.

Lemma hostv3_ok : H1Ser.field_ok (host_hdr hostv3) && Abnf.matchb host_value hostv3 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma qrun_chain S0 es S : QR S0 -> qrun3 S0 es = Some S -> QR S.
Proof. intros R E. exact (qrun_sound _ _ _ _ _ _ _ es S0 S R E). Qed.

Lemma qa_obs : option_map qobserve qa = Some ([0], [], 0, true, false, [], true).
Proof. vm_compute. reflexivity. Qed.
Lemma qc_obs : option_map qobserve qc = Some ([0], [0], 1, false, false, [[Byte.x68; Byte.x69]], true).
Proof. vm_compute. reflexivity. Qed.
Lemma qr_obs : option_map qobserve qr = Some ([0], [], 0, true, true, [], true).
Proof. vm_compute. reflexivity. Qed.
Lemma qr2_obs : option_map (fun S => length (s_got _ _ _ (q_s2 S))) qr2 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Theorem early3_run_witness :
  exists Sa Sc, QR Sa /\ QR Sc /\
    q_cm Sa = [0] /\ q_done Sa = [] /\ s_fwd _ _ _ (q_s2 Sa) = [] /\ s_tail _ _ _ (q_s2 Sa) <> [] /\
    s_fclosed _ _ _ (q_s2 Sa) = false /\ s_got _ _ _ (q_s2 Sa) = [] /\
    map sid3 (q_done Sc) = [0] /\ length (s_fwd _ _ _ (q_s2 Sc)) = 1 /\
    map req_body (s_got _ _ _ (q_s2 Sc)) = [[Byte.x68; Byte.x69]] /\
    rt_ok (q_heads Sc) /\
    (forall i a, nth_error (s_got _ _ _ (q_s2 Sc)) i = Some a ->
       exists s c0 x rin, nth_error (q_done Sc) i = Some (s, c0, x) /\ In s (q_cm Sc) /\ In s (q_sk Sc) /\
         H3Req reject3 c0 s x rin /\ R_h2 hostv3 rin a).
Proof.
  destruct qa as [Sa|] eqn:Ea; [|pose proof qa_obs as X; rewrite Ea in X; discriminate X].
  pose proof qa_obs as Oa. rewrite Ea in Oa. cbn in Oa. unfold qobserve in Oa.
  injection Oa as Cm Dn Fw Tl Fc Gt _.
  destruct qb as [Sb|] eqn:Eb; [|pose proof qc_obs as X; unfold qc in X; rewrite Eb in X; discriminate X].
  destruct qc as [Sc|] eqn:Ec; [|pose proof qc_obs as X; rewrite Ec in X; discriminate X].
  pose proof qc_obs as Oc. rewrite Ec in Oc. cbn in Oc. unfold qobserve in Oc.
  injection Oc as _ Dc Fc' _ _ Gc Rc.
  assert (Ra : QR Sa) by (unfold qa in Ea; exact (qrun_chain _ _ _ (QR0 _ _ _ _ _ _ _) Ea)).
  assert (Rb : QR Sb) by (unfold qb in Eb; rewrite Ea in Eb; exact (qrun_chain _ _ _ Ra Eb)).
  assert (Rr : QR Sc) by (unfold qc in Ec; rewrite Eb in Ec; exact (qrun_chain _ _ _ Rb Ec)).
  assert (Rt : rt_ok (q_heads Sc)) by exact (rt3_of_forallb _ Rc).
  exists Sa, Sc. split; [exact Ra|]. split; [exact Rr|].
  split; [exact Cm|]. split; [destruct (q_done Sa); [reflexivity|discriminate Dn]|].
  split; [destruct (s_fwd _ _ _ (q_s2 Sa)); [reflexivity|discriminate Fw]|].
  split; [destruct (s_tail _ _ _ (q_s2 Sa)); [discriminate Tl|discriminate]|]. split; [exact Fc|].
  split; [destruct (s_got _ _ _ (q_s2 Sa)); [reflexivity|discriminate Gt]|].
  split; [exact Dc|]. split; [exact Fc'|]. split; [exact Gc|]. split; [exact Rt|].
  exact (proj1 (early3_corresp_sp _ _ _ _ _ _ _ _ hostv3_ok Rr Rt)).
Qed.

Theorem early3_reset_witness :
  exists Sr, QR Sr /\ q_cm Sr = [0] /\ q_done Sr = [] /\ s_fclosed _ _ _ (q_s2 Sr) = true /\
    s_tail _ _ _ (q_s2 Sr) <> [] /\ rt_ok (q_heads Sr) /\
    (exists S2, qrun3 Sr (qread Sr) = Some S2 /\ s_got _ _ _ (q_s2 S2) = []) /\
    (forall es S', qrun3 Sr (map Q3Back es) = Some S' -> s_got _ _ _ (q_s2 S') = []).
Proof.
  destruct qa as [Sa|] eqn:Ea; [|pose proof qa_obs as X; rewrite Ea in X; discriminate X].
  destruct qr as [Sr|] eqn:Er; [|pose proof qr_obs as X; rewrite Er in X; discriminate X].
  pose proof qr_obs as Or. rewrite Er in Or. cbn in Or. unfold qobserve in Or.
  injection Or as Cm Dn _ Tl Fc _ Rh.
  assert (Dn' : q_done Sr = []) by (destruct (q_done Sr); [reflexivity|discriminate Dn]).
  assert (Ra : QR Sa) by (unfold qa in Ea; exact (qrun_chain _ _ _ (QR0 _ _ _ _ _ _ _) Ea)).
  assert (Rr : QR Sr) by (unfold qr in Er; rewrite Ea in Er; exact (qrun_chain _ _ _ Ra Er)).
  assert (Rt : rt_ok (q_heads Sr)) by exact (rt3_of_forallb _ Rh).
  exists Sr. split; [exact Rr|]. split; [exact Cm|]. split; [exact Dn'|]. split; [exact Fc|].
  split; [destruct (s_tail _ _ _ (q_s2 Sr)); [discriminate Tl|discriminate]|]. split; [exact Rt|]. split.
  - pose proof qr2_obs as O2. unfold qr2 in O2. rewrite Er in O2.
    destruct (qrun3 Sr (qread Sr)) as [S2|]; [|discriminate O2]. cbn in O2. injection O2 as L.
    exists S2. split; [reflexivity|]. destruct (s_got _ _ _ (q_s2 S2)); [reflexivity|discriminate L].
  - intros es S' E. destruct (qrun_back _ _ _ _ _ _ es Sr S' E) as [Ed Eh].
    rewrite <- Eh in Rt.
    destruct (early3_corresp_sp _ _ _ _ _ _ _ _ hostv3_ok (qrun_chain _ _ _ Rr E) Rt) as (_ & _ & L).
    rewrite Ed, Dn' in L. cbn in L. destruct (s_got _ _ _ (q_s2 S')); [reflexivity|cbn in L; lia].
Qed.
