(** * X09: HTTP/3 client -> nginx -> HTTP/1.1 back end, one execution

    The HTTP/3 counterpart of [H2Chain], reusing what exists:
    [DownOrder.H3XF] (the QPACK connection, stream arrival, decoding
    decisions and the commit step that writes), nginx's translation
    [DownOrder.ngx_h3_fwd] ([NgxH3.ngx3_section] on the decoded field
    section, the DATA concatenation, [ngx_v2_fwd]), the write class
    [qw_ok_ws_rt] and the RFC back end's faithfulness on it
    ([H2Chain.spec_full_exact_ws]).

    - [H3S]: one step of [H3XF] (frame, all bytes, QPACK event, commit),
      with the writes it makes; [h3s_h3xf]: a step from an [H3XF] state
      reaches an [H3XF] state;
    - [J3Step]/[J3Reach]: an HTTP/3 step, its writes appended on hop 2,
      or a back-end delivery, read or close;
    - [h3_chain_safe]: hop 2's [Inv], and the back end's commits a
      [req_sim] prefix of [qw_full_ws] of nginx's writes;
    - [h3_chain_corresp]: the back end's i-th commit is the i-th stream
      nginx committed, opened on the connection, translated (with the
      QPACK state at commit) into the i-th write, and [H2Chain.R_h2]-
      related to the request nginx accepted on it; distinct commits come
      from distinct streams.

    The target condition is [H2Chain.rt_ok] of the run's own writes (Y02;
    the global form fails with [reject := fun _ => false],
    [h3_hrt_global_false]); the configuration
    conditions are as in [H2Chain]; hop 2's serializer is a parameter
    ([h3_chain_corresp_sp]: nginx's [qw_bytes_sp]); QPACK decoding
    correctness stays A7/A9. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd ReqFwdDev Pair
  CompSpec CompStream CompRefine CompTrace InstIdent InstH1 CrossId DownOrder NgxPolicy
  NgxH2Pair ChainTrace H2Chain.
From FvHttp Require Import Exec Main.
From FvHttp Require H2Msg NgxH3 H3Wire H3Msg QpackH3 Qpack H1Ser Abnf.
Import ListNotations.

(** nginx's write for a section, and the request it read. *)
Lemma v2fwd_policy sec hostv buffering part hs chunked body w v :
  ngx_v2_fwd sec hostv buffering part hs chunked body = Some w ->
  exists ps kept m t, sec hs = Some (ps, kept) /\ H2Msg.ps_method ps = Some m /\ H2Msg.ps_path ps = Some t /\
    NgxPolicy hostv (mkRequest m t v kept body []) (qw_full w).
Proof.
  unfold ngx_v2_fwd. destruct (sec hs) as [[ps kept]|]; [|discriminate].
  destruct (H2Msg.ps_method ps) as [m|] eqn:Em; [|discriminate]. destruct (H2Msg.ps_path ps) as [t|] eqn:Et; [|discriminate].
  intros E. injection E as <-. exists ps, kept, m, t. split; [reflexivity|]. split; [exact Em|]. split; [exact Et|]. apply ngx_fwd_policy.
Qed.

Section H3Chain.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).

  Abbreviation F := (ngx_h3_fwd reject hostv buffering part).

  Record h3st := H3St {
    t_n : nat; t_sk : list nat; t_dr : list nat; t_cm : list nat; t_c : QpackH3.qconn;
    t_rb : nat -> bytes; t_log : list (nat * QpackH3.qconn * bytes); t_ws : list qwrite;
  }.

  Definition H3XFs (t : h3st) : Prop :=
    H3XF lim early reject mp qpf sget promised F (t_n t) (t_sk t) (t_dr t) (t_cm t) (t_c t) (t_rb t) (t_log t) (t_ws t).

  Inductive H3S : h3st -> h3st -> list qwrite -> Prop :=
  | SFrame t sid (d : bytes) (fin : bool) :
      sid mod 4 = 0 -> sid / 4 < lim -> ~ In sid (t_sk t) ->
      H3S t (H3St (Nat.max (t_n t) (S (sid / 4))) (t_sk t ++ (if fin then [sid] else [])) (t_dr t) (t_cm t) (t_c t)
                  (upd (t_rb t) sid (t_rb t sid ++ d)) (t_log t) (t_ws t)) []
  | SAll t sid : In sid (t_sk t) -> ~ In sid (t_dr t) ->
      H3S t (H3St (t_n t) (t_sk t) (t_dr t ++ [sid]) (t_cm t) (t_c t) (t_rb t) (t_log t) (t_ws t)) []
  | SQpack t ev c' : QpackH3.qc_step qpf sget promised (t_c t) ev = Some c' ->
      H3S t (H3St (t_n t) (t_sk t) (t_dr t) (t_cm t) c' (t_rb t) (t_log t) (t_ws t)) []
  | SCommit t sid w : In sid (h3_opened (t_n t)) -> ~ In sid (t_cm t) ->
      commit_ok early reject mp (t_c t) (t_dr t) (t_rb t) sid -> F (t_c t) sid (t_rb t sid) w ->
      H3S t (H3St (t_n t) (t_sk t) (t_dr t) (t_cm t ++ [sid]) (t_c t) (t_rb t)
                  (t_log t ++ [(sid, t_c t, t_rb t sid)]) (t_ws t ++ [w])) [w].

  Lemma h3s_h3xf t t' nw : H3XFs t -> H3S t t' nw -> H3XFs t' /\ t_ws t' = t_ws t ++ nw.
  Proof.
    intros R S. destruct S; unfold H3XFs in *; cbn [t_n t_sk t_dr t_cm t_c t_rb t_log t_ws];
      (split; [|rewrite ?app_nil_r; reflexivity]).
    - eapply FFrame; eassumption.
    - eapply FAll; eassumption.
    - eapply FQpack; eassumption.
    - eapply FCommit; eassumption.
  Qed.

  Abbreviation st := (CompTrace.st byte qwrite request).
  Variable wb : qwrite -> bytes.
  Variable mr2 : mreader request byte.
  Abbreviation Step2 := (CompTrace.Step byte qwrite request wb qw_ok_ws_rt mr2).

  Record j3 := J3 { j_h3 : h3st; j_s2 : st }.

  Inductive J3Step : j3 -> j3 -> Prop :=
  | J3Front S t' nw : H3S (j_h3 S) t' nw -> s_fclosed _ _ _ (j_s2 S) = false ->
      J3Step S (J3 t' (write_all (j_s2 S) nw))
  | J3Back S e s2' : back_ev e -> Step2 (j_s2 S) e s2' -> J3Step S (J3 (j_h3 S) s2').

  Variable t0 : Qpack.dqtable.
  Definition j3init : j3 := J3 (H3St 0 [] [] [] (QpackH3.qc0 t0) (fun _ => []) [] []) (init _ _ _).

  Inductive J3Reach : j3 -> Prop :=
  | J3R0 : J3Reach j3init
  | J3RS S S' : J3Reach S -> J3Step S S' -> J3Reach S'.

  Theorem j3reach_h3xf S : J3Reach S ->
    H3XFs (j_h3 S) /\ s_fwd _ _ _ (j_s2 S) = t_ws (j_h3 S) /\ s_tail _ _ _ (j_s2 S) = [] /\
    s_fclosed _ _ _ (j_s2 S) = false.
  Proof.
    induction 1 as [|S S' _ (Hf & Ef & Et & Ec) St].
    - split; [apply F0|]. cbn. auto.
    - inversion St as [S0 t' nw Hs Fc | S0 e s2' Be S2]; subst; cbn [j_h3 j_s2].
      + destruct (h3s_h3xf _ _ _ Hf Hs) as [Hf' Ew]. split; [exact Hf'|].
        unfold write_all. cbn. rewrite Ef, Ew. auto.
      + split; [exact Hf|]. destruct (step_back_frame_P _ _ _ _ _ _ S2 Be) as (E1 & E2 & E3). rewrite E1, E2, E3. auto.
  Qed.

  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  (** Y02: no global hypothesis on targets.  The condition the RFC back
      end needs ([rt_target]) is asked of the writes of the run at hand
      only; [h3_hrt_global_false] shows the global form (every write nginx
      could make, on any QPACK state and bytes) fails when
      [reject := fun _ => false]. *)
  Lemma f_ws c0 s x w : F c0 s x w -> qw_ok_ws w.
  Proof.
    intros H. apply ngx_h3_front_ws.
    destruct H as (m & hs & chunked & _ & _ & Ew).
    exists hostv, buffering, part, hs, chunked, (concat (H3Wire.n_data m)).
    split; [exact Ew|]. split; [exact Hhost|]. intros _. apply Hpart.
  Qed.

  Lemma h3s_ws t t' nw : H3S t t' nw -> Forall qw_ok_ws nw.
  Proof. intros S. destruct S; [constructor|constructor|constructor|constructor; [eapply f_ws; eassumption|constructor]]. Qed.

  Theorem j3reach_reach2 S : J3Reach S -> rt_ok (t_ws (j_h3 S)) -> Reach _ _ _ wb qw_ok_ws_rt mr2 (j_s2 S).
  Proof.
    induction 1 as [|S S' H IH St]; intros Rt; [apply CompTrace.RInit|].
    inversion St as [S0 t' nw Hs Fc | S0 e s2' Be S2]; subst; cbn [j_s2 j_h3] in *.
    - destruct (j3reach_h3xf S H) as (Hf & _). destruct (h3s_h3xf _ _ _ Hf Hs) as [_ Ew].
      unfold rt_ok in Rt. rewrite Ew in Rt. apply Forall_app in Rt as [R1 R2].
      apply write_all_reach; [exact (IH R1)|exact Fc|exact (ok_rt_ok _ (h3s_ws _ _ _ Hs) R2)].
    - eapply CompTrace.RStep; [exact (IH Rt)|exact S2].
  Qed.

  Hypothesis Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2.
  Hypothesis Hs2 : accept_stable mr2.

  Theorem h3_chain_safe S : J3Reach S -> rt_ok (t_ws (j_h3 S)) ->
    Inv byte qwrite request request wb qw_full_ws req_sim qw_ok_ws_rt (j_s2 S) /\
    prefix_by req_sim (s_got _ _ _ (j_s2 S)) (map qw_full_ws (t_ws (j_h3 S))).
  Proof.
    intros H Rt. pose proof (trace_safe _ _ _ _ _ _ _ _ _ Hf2 Hs2 _ (j3reach_reach2 S H Rt)) as I.
    destruct (j3reach_h3xf S H) as (_ & Ef & _).
    split; [exact I|]. destruct I as (_ & P & _). rewrite <- Ef. exact P.
  Qed.

  (** The request nginx accepted on stream [s], decoded with the QPACK
      state [c0] it committed under. *)
  Definition H3Req (c0 : QpackH3.qconn) (s : nat) (x : bytes) (rin : request) : Prop :=
    exists m hs ps kept mm t, H3Wire.h3_front reject true x = H3Wire.NOk m /\
      QpackH3.dq_conn s c0 0 (H3Wire.n_header m) = H3Msg.QdOk hs /\
      NgxH3.ngx3_section hs = Some (ps, kept) /\ H2Msg.ps_method ps = Some mm /\ H2Msg.ps_path ps = Some t /\
      rin = mkRequest mm t (3, 0) kept (concat (H3Wire.n_data m)) [].

  Lemma f_policy c0 s x w : F c0 s x w -> exists rin, H3Req c0 s x rin /\ NgxPolicy hostv rin (qw_full w).
  Proof.
    intros (m & hs & chunked & Ef & Ed & Ew).
    destruct (v2fwd_policy _ _ _ _ _ _ _ _ (3, 0) Ew) as (ps & kept & mm & t & Es & Em & Et & Pol).
    eexists. split; [|exact Pol]. exists m, hs, ps, kept, mm, t. repeat split; assumption.
  Qed.

  Theorem h3_chain_corresp S : J3Reach S -> rt_ok (t_ws (j_h3 S)) ->
    (forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
       exists s w c0 x rin, nth_error (t_cm (j_h3 S)) i = Some s /\ nth_error (t_ws (j_h3 S)) i = Some w /\
         nth_error (t_log (j_h3 S)) i = Some (s, c0, x) /\ F c0 s x w /\ In s (h3_opened (t_n (j_h3 S))) /\
         H3Req c0 s x rin /\ R_h2 hostv rin a) /\
    (forall i j, i < length (s_got _ _ _ (j_s2 S)) -> j < length (s_got _ _ _ (j_s2 S)) ->
       nth i (t_cm (j_h3 S)) 0 = nth j (t_cm (j_h3 S)) 0 -> i = j).
  Proof.
    intros H Rt. destruct (h3_chain_safe S H Rt) as (_ & P).
    destruct (j3reach_h3xf S H) as (Hf & _). unfold H3XFs in Hf.
    destruct (h3xf_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) as [Hm Fl].
    destruct (h3x_downgrade_id lim early reject mp qpf sget promised 0 _ _ _ _ _ _ _ (h3xf_h3x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf))
      as [Inj Dom].
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
    assert (Lw : length (t_ws (j_h3 S)) = length (t_cm (j_h3 S)))
      by (rewrite <- Hm, length_map; symmetry; exact (Forall2_length Fl)).
    split.
    - intros i a Ea. destruct (Forall2_nth_l _ _ _ (prefix_by_k _ _ _ P) i a Ea) as (v & Ev & Hs).
      apply nth_error_firstn_some in Ev. rewrite nth_error_map in Ev.
      destruct (nth_error (t_ws (j_h3 S)) i) as [w|] eqn:Ew; [|discriminate Ev]. injection Ev as <-.
      destruct (forall2_nth_error _ _ _ _ _ Fl Ew) as ([[s c0] x] & El & Fw).
      unfold ent_fwd in Fw. cbn in Fw.
      assert (Es : nth_error (t_cm (j_h3 S)) i = Some s) by (rewrite <- Hm, nth_error_map, El; reflexivity).
      assert (Li : i < length (t_cm (j_h3 S))) by (apply nth_error_Some; congruence).
      destruct (f_policy c0 s x w Fw) as (rin & Hr & Pol).
      exists s, w, c0, x, rin. split; [exact Es|]. split; [first [exact Ew|reflexivity]|]. split; [exact El|].
      split; [exact Fw|]. split; [pose proof (Dom i Li) as D; rewrite (nth_error_nth _ _ 0 Es) in D; exact D|].
      split; [exact Hr|]. exists (qw_full w). split; [exact Pol|exact Hs].
    - intros i j Li Lj E. apply Inj; [lia|lia|exact E].
  Qed.
End H3Chain.

(** Y03: with the bytes nginx sends and an RFC back end of any profile. *)
Corollary h3_chain_corresp_sp lim early reject mp qpf sget promised hostv buffering part q t0 S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
  J3Reach lim early reject mp qpf sget promised hostv buffering part ReqFwdSp.qw_bytes_sp (spec_full_mr q) t0 S ->
  rt_ok (t_ws (j_h3 S)) ->
  (forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
     exists s w c0 x rin, nth_error (t_cm (j_h3 S)) i = Some s /\ nth_error (t_ws (j_h3 S)) i = Some w /\
       nth_error (t_log (j_h3 S)) i = Some (s, c0, x) /\ ngx_h3_fwd reject hostv buffering part c0 s x w /\
       In s (h3_opened (t_n (j_h3 S))) /\ H3Req reject c0 s x rin /\ R_h2 hostv rin a) /\
  (forall i j, i < length (s_got _ _ _ (j_s2 S)) -> j < length (s_got _ _ _ (j_s2 S)) ->
     nth i (t_cm (j_h3 S)) 0 = nth j (t_cm (j_h3 S)) 0 -> i = j).
Proof.
  intros Hh Hp H Rt.
  exact (h3_chain_corresp lim early reject mp qpf sget promised hostv buffering part ReqFwdSp.qw_bytes_sp (spec_full_mr q) t0
           Hh Hp (spec_full_tr_ws_sp q) (spec_full_stable q) S H Rt).
Qed.

(** Y02: the global form of the target condition fails.  On a QPACK
    connection whose static table holds the four fields of
    [NgxH2.w_path_high] (":path" with a byte above 0x7F, which nginx's
    byte-class check accepts: [NgxH3.ngx3_path_is_not_h3_conforming]),
    stream 0's section decodes to them, nginx translates the request, and
    the write's target is not a [request-target].  So a hypothesis
    "every [ngx_h3_fwd] write has [rt_target]", quantified over all QPACK
    states and bytes, is false for every configuration with
    [reject := fun _ => false] (the lemma fixes [reject]; other values of
    [reject] are not covered): for that class of configurations the
    earlier [H3Chain] statement under it held vacuously.  [h3_chain_safe] and
    [h3_chain_corresp] now ask [rt_ok] of the run's own writes. *)
Definition hp_sget : nat -> option field := fun i => nth_error NgxH2.w_path_high i.

Lemma h3_hrt_global_false hostv buffering part :
  exists c0 s x w, ngx_h3_fwd (fun _ => false) hostv buffering part c0 s x w /\ rt_target w = false.
Proof.
  destruct (QpackH3.qc_step Qpack.q_impatient hp_sget 1 (QpackH3.qc0 QpackH3.ex_t0) (QpackH3.CSection 0 0 ex_qsec))
    as [c|] eqn:S; [|vm_compute in S; discriminate S].
  destruct (H3Wire.h3_front (fun _ => false) true ex_h3_bytes) as [m| | | |] eqn:Ef; vm_compute in Ef; try discriminate Ef.
  assert (Ed : QpackH3.dq_conn 0 c 0 (H3Wire.n_header m) = H3Msg.QdOk NgxH2.w_path_high)
    by (injection Ef as <-; vm_compute in S; injection S as <-; vm_compute; reflexivity).
  destruct (NgxH3.ngx3_section NgxH2.w_path_high) as [[ps kept]|] eqn:Es; [|vm_compute in Es; discriminate Es].
  destruct (H2Msg.ps_method ps) as [mm|] eqn:Em; [|vm_compute in Es; injection Es as <- <-; vm_compute in Em; discriminate Em].
  destruct (H2Msg.ps_path ps) as [t|] eqn:Et; [|vm_compute in Es; injection Es as <- <-; vm_compute in Et; discriminate Et].
  exists c, 0, ex_h3_bytes, (ngx_fwd hostv buffering part mm t kept false (concat (H3Wire.n_data m))). split.
  - exists m, NgxH2.w_path_high, false. split; [exact Ef|]. split; [exact Ed|].
    unfold ngx_v2_fwd. rewrite Es, Em, Et. reflexivity.
  - vm_compute in Es. injection Es as <- <-. vm_compute in Et. injection Et as <-.
    unfold rt_target, ngx_fwd. destruct buffering; vm_compute; reflexivity.
Qed.

Corollary h3_hrt_global_unsat hostv buffering part :
  ~ (forall c0 s x w, ngx_h3_fwd (fun _ => false) hostv buffering part c0 s x w -> rt_target w = true).
Proof.
  intros H. destruct (h3_hrt_global_false hostv buffering part) as (c0 & s & x & w & F & E).
  rewrite (H _ _ _ _ F) in E. discriminate E.
Qed.
