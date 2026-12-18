(** * SD112-SD119 (file SDTransH23): nginx HTTP/2 and HTTP/3 to HTTP/1.1, on one run

    For a reachable run [h] of the joint chain ([H2Chain.HStep] for
    HTTP/2; the tag-carrying step [SDObsH23.J3TS] for HTTP/3) and a
    record [t] of its back end ([SDMsg.Exec]), every object of
    [SDTrans] is a function of that run:
    - hop A: the front end's writer and reader projections
      ([SDGenericH2.h2_w]/[h2_r] on the commits with their actual input
      positions, [SDObsJoint.ghost]; [SDGenericH3.h3_w]/[h3_r] on the
      tags of the run);
    - hop B: the HTTP/1.1 back-end connection ([SDTransChain.h1hop]),
      which does not depend on [t] ([h2B_indep], [h3B_indep]);
    - [src]: write [j] carries commit [j] ([srcw]); SD113:
      [h2_h1_translation]/[h3_h1_translation] show the log entry,
      stream and write it names and that the write is nginx's
      translation of that entry;
    - lifecycle: [SDTransChain.ctrace] of the same run.

    [h2_h1_translation], [h3_h1_translation] (SD119) put together:
    integrity of both hops, [TransSource], [TransInj], [E2EOrigin], the
    back end's [Exclusive], [E2EExclusive] (SD116), source adequacy
    (SD113), [SemFull] with the input entry as content and nginx's
    [NgxPolicy] as relation, and the back end's requests related to it
    ([R_h2]) (SD117), [LifeSafe] of the run's trace, whose events name
    the commits and writes of hop A, hop B and [src] (SD118).
    Premises: the chain's own ([Hhost], [Hpart]), the back end's
    ([faithful_tr], [accept_stable], [MsgFaithful], no empty write) and
    [rt_ok] of the writes, as in [H2Chain.h2_chain_corresp]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompRefine CompTrace InstIdent InstH1
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain DownOrder SDExecution SDCorrespondence SDCarrier SDH1 SDMsg SDContract
  SDSyntax SDGeneric SDGenericH1 SDGenericWF SDGenericH2 SDGenericH2T SDGenericH3 SDObsPos SDObsJoint SDObsInst SDObsH23
  SDTrans SDTransChain.
From FvHttp Require H2Msg H2Wire H2State Hpack H3Wire H3Msg QpackH3 Qpack H1Ser Abnf.
Import ListNotations.

(** A list that every step extends: each state of the run has a prefix of it. *)
Lemma hist_prefix {S Ent} (init : S) (step : S -> S -> Prop) (lg : S -> list Ent) :
  (forall X X', step X X' -> exists d, lg X' = lg X ++ d) ->
  forall X h, ReachH S init step X h -> forall Z, In Z (h ++ [X]) -> Reach0 S init step Z /\ exists d, lg X = lg Z ++ d.
Proof.
  intros Ap. induction 1 as [|X X' h H IH St]; intros Z Hz.
  - destruct Hz as [<-|[]]. split; [constructor|exists []; rewrite app_nil_r; reflexivity].
  - rewrite <- app_assoc in Hz. apply in_app_or in Hz as [Hz|[<-|[<-|[]]]].
    + destruct (IH Z (in_or_app _ _ _ (or_introl Hz))) as (R & d & E). destruct (Ap X X' St) as (d' & E').
      split; [exact R|]. exists (d ++ d'). rewrite E', E, app_assoc. reflexivity.
    + destruct (IH X ltac:(apply in_or_app; right; left; reflexivity)) as (R & _). destruct (Ap X X' St) as (d' & E').
      split; [exact R|exact (ex_intro _ d' E')].
    + split; [apply reachh_iff; exists (h ++ [X]); eapply RHS; eassumption|exists []; rewrite app_nil_r; reflexivity].
Qed.

Lemma f2_nth {A B} (P : A -> B -> Prop) l1 l2 i b :
  Forall2 P l1 l2 -> nth_error l2 i = Some b -> exists a, nth_error l1 i = Some a /\ P a b.
Proof.
  intros F. revert i. induction F as [|a0 b0 l1 l2 Hp F IH]; intros [|i] E; cbn in E; try discriminate.
  - injection E as <-. exists a0. split; [reflexivity|exact Hp].
  - exact (IH i E).
Qed.

Lemma step_got_mono wb P mr s e s' : Step byte qwrite request wb P mr s e s' ->
  length (s_got _ _ _ s) <= length (s_got _ _ _ s').
Proof. destruct 1; cbn; rewrite ?length_app; lia. Qed.

Definition srcw (ws : list qwrite) (j : nat) : option nat := if Nat.ltb j (length ws) then Some j else None.

Lemma in_h1_w cs w : In w (h1_w cs) -> exists j, j < length cs /\ w = WM j (prev cs j) (iv (prev cs j) (nth j cs 0)).
Proof. unfold h1_w. intros H. apply in_map_iff in H as (j & <- & Ij). apply in_seq in Ij. exists j. split; [lia|reflexivity]. Qed.

Lemma length_h1_w cs : length (h1_w cs) = length cs.
Proof. unfold h1_w. rewrite length_map, length_seq. reflexivity. Qed.

Lemma length_h1_r ce me : length (h1_r ce me) = length me.
Proof. unfold h1_r. rewrite length_map, length_seq. reflexivity. Qed.

Lemma length_ends_q (wb : qwrite -> list byte) ws : length (ends byte qwrite wb ws) = length ws.
Proof. unfold ends. rewrite length_map, length_seq. reflexivity. Qed.

(** ** HTTP/2 *)
Section H2T.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].

  Abbreviation Stp := (HStep p r limit early hostv buffering part hp ch wb mr2).

  Definition h2A (S : hj) (ks : list nat) : hop hu :=
    Hop (h2_w (h_fr S)) (h2_r (in0 hp) (ngx_step hp) snd (h_fr S) (combine (h_cm S) ks)).
  Definition h2B (S : hj) (t : list (CompTrace.st byte qwrite request)) : hop nat := h1hop byte qwrite request wb me (h_s2 S :: t) (h_s2 S).
  Definition ca2 (S : hj) (i : nat) : option (nat * sin) := nth_error (h_log S) i.
  Definition cb2 (S : hj) (j : nat) : option request := option_map qw_full (nth_error (h_ws S) j).
  Definition Rel2 (e : nat * sin) (out : request) : Prop := exists rin, h2_req (snd e) = Some rin /\ NgxPolicy hostv rin out.
  Definition ncm2 (S : hj) : nat := length (h_cm S).
  Definition ngot2 (S : hj) : nat := length (s_got _ _ _ (h_s2 S)).

  Theorem h2B_indep S t t' : Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t) ->
    Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t') -> h2B S t = h2B S t'.
  Proof. intros X X'. exact (exec_hop_indep _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf _ t t' X X'). Qed.

  Lemma h2_reach0 Z : Reach0 _ (hinit hp) Stp Z -> HReach p r limit early hostv buffering part hp ch wb mr2 Z.
  Proof. induction 1; [constructor|eapply HRS; eassumption]. Qed.

  Theorem h2_h1_translation S h t :
    ReachH _ (hinit hp) Stp S h -> rt_ok (h_ws S) -> Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t) ->
    let ks := ghost _ (hinit hp) hl _ hk h S in
    let A := h2A S ks in let B := h2B S t in let src := srcw (h_ws S) in
    HopSI A /\ HopSI B /\ TransSource A B src /\ TransInj B src /\ E2EOrigin A B src /\
    Exclusive (hr B) /\ E2EExclusive B src /\
    (forall w i, In w (hw B) -> src (w_id _ w) = Some i ->
       exists s x q, i = w_id _ w /\ nth_error (h_log S) i = Some (s, x) /\ nth_error (h_cm S) i = Some s /\
         nth_error (h_ws S) i = Some q /\ h2tr hostv buffering part ch x s q) /\
    SemFull _ _ _ B src (ca2 S) (cb2 S) Rel2 /\
    (forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
       exists e rin, ca2 S i = Some e /\ h2_req (snd e) = Some rin /\ R_h2 hostv rin a) /\
    LifeSafe (ctrace _ ncm2 ngot2 h S) /\
    (forall q j i, At (ctrace _ ncm2 ngot2 h S) q (BStart j i) -> src j = Some i /\ i < length (hr A) /\ j < length (hw B)) /\
    (forall q j, At (ctrace _ ncm2 ngot2 h S) q (BCommit j) -> j < length (hr B)).
  Proof.
    intros H Rt X ks A B src.
    assert (HR : HReach p r limit early hostv buffering part hp ch wb mr2 S) by (apply h2_joint_iff; eauto).
    destruct (h2_joint p r limit early hostv buffering part hp ch wb mr2 S h H) as (K & _).
    fold ks in K.
    destruct (hreach_h2f _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Ef & _).
    destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Em & Fl & _).
    destruct (hreach_timed _ _ _ _ _ _ _ _ _ _ _ S ks K) as (Lk & _).
    destruct (exec_facts _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf _ t X) as (Lm & _ & _).
    assert (Lw : length (h_ws S) = length (h_log S)) by (symmetry; exact (Forall2_length Fl)).
    assert (Lc : length (h_cm S) = length (h_log S)) by (rewrite <- Em, length_map; reflexivity).
    assert (LA : length (hr A) = length (h_log S)) by (cbn; unfold h2_r; rewrite length_map, length_combine; lia).
    assert (LB : length (hw B) = length (h_ws S)).
    { cbn. unfold h2B, h1hop. cbn [hw]. rewrite length_h1_w, length_ends_q, Ef. reflexivity. }
    assert (LBr : length (hr B) = length (s_got _ _ _ (h_s2 S))).
    { unfold B, h2B, h1hop. cbn [hr]. rewrite length_h1_r. exact Lm. }
    assert (InB : forall w, In w (hw B) -> w_id _ w < length (h_ws S) /\ forall w', In w' (hw B) -> w_id _ w' = w_id _ w -> w' = w).
    { intros w Iw. unfold B, h2B, h1hop in Iw. cbn [hw] in Iw. destruct (in_h1_w _ _ Iw) as (j & Lj & ->).
      rewrite length_ends_q, Ef in Lj. split; [exact Lj|]. intros w' Iw' E.
      unfold B, h2B, h1hop in Iw'. cbn [hw] in Iw'. destruct (in_h1_w _ _ Iw') as (j' & _ & ->). cbn in E. subst j'. reflexivity. }
    assert (Src : forall j i, srcw (h_ws S) j = Some i -> i = j /\ j < length (h_ws S)).
    { intros j i E. unfold srcw in E. destruct (Nat.ltb_spec j (length (h_ws S))); [injection E as <-; auto|discriminate]. }
    assert (SA : HopSI A) by exact (h2_chain_si_timed _ _ _ _ _ _ _ _ _ _ _ S ks K).
    assert (SB : HopSI B) by exact (exec_hop_si _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf _ t X).
    assert (TS : TransSource A B src).
    { intros w Iw. destruct (InB w Iw) as (L & _). exists (w_id _ w). unfold src, srcw.
      destruct (Nat.ltb_spec (w_id _ w) (length (h_ws S))); [|lia]. split; [reflexivity|lia]. }
    assert (TI : TransInj B src).
    { intros w w' i Iw Iw' E E'. unfold src in E, E'. apply Src in E as (Ei & _). apply Src in E' as (Ei' & _).
      symmetry. apply (proj2 (InB w Iw) w' Iw'). congruence. }
    assert (Ex : Exclusive (hr B)) by exact (exec_hop_excl _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf _ t Hne X).
    assert (Adq : forall w i, In w (hw B) -> src (w_id _ w) = Some i ->
       exists s x q, i = w_id _ w /\ nth_error (h_log S) i = Some (s, x) /\ nth_error (h_cm S) i = Some s /\
         nth_error (h_ws S) i = Some q /\ h2tr hostv buffering part ch x s q).
    { intros w i Iw E. unfold src in E. apply Src in E as (-> & L).
      destruct (nth_error (h_ws S) (w_id _ w)) as [q|] eqn:Eq; [|apply nth_error_None in Eq; lia].
      destruct (f2_nth _ _ _ _ _ Fl Eq) as ([s x] & El & Ht).
      exists s, x, q. split; [reflexivity|]. split; [exact El|]. split; [rewrite <- Em, nth_error_map, El; reflexivity|].
      split; [reflexivity|exact Ht]. }
    split; [exact SA|]. split; [exact SB|]. split; [exact TS|]. split; [exact TI|].
    split; [exact (e2e_origin _ _ _ _ _ SA SB TS)|]. split; [exact Ex|]. split; [exact (e2e_exclusive _ _ _ TI Ex)|].
    split; [exact Adq|].
    split.
    { split; [|split].
      - intros w i Iw E. destruct (Adq w i Iw E) as (s & x & _ & _ & El & _). exists (s, x). exact El.
      - intros w Iw. destruct (InB w Iw) as (L & _). unfold cb2.
        destruct (nth_error (h_ws S) (w_id _ w)) as [q|] eqn:Eq; [|apply nth_error_None in Eq; lia]. eexists; reflexivity.
      - intros w i b Iw E Eb. destruct (Adq w i Iw E) as (s & x & q & -> & El & _ & Eq & Ht).
        unfold cb2 in Eb. rewrite Eq in Eb. injection Eb as <-. exists (s, x). split; [exact El|].
        destruct (h2tr_policy _ _ _ _ _ _ _ Ht) as (rin & Er & Pol). exists rin. auto. }
    split.
    { intros i a Ea. destruct (h2_chain_corresp _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 S HR Rt) as (C & _).
      destruct (C i a Ea) as (s & w & x & rin & _ & _ & El & _ & _ & Er & Rr). exists (s, x), rin. auto. }
    (* lifecycle *)
    assert (Bd : forall Z, In Z (h ++ [S]) -> ngot2 Z <= ncm2 Z).
    { intros Z Hz.
      destruct (hist_prefix _ Stp h_ws ltac:(intros Y Y' St; destruct St; cbn; eexists; [reflexivity|rewrite app_nil_r; reflexivity])
                  S h H Z Hz) as (RZ & d & Ed).
      apply h2_reach0 in RZ. assert (RtZ : rt_ok (h_ws Z)) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
      destruct (h2_chain_safe _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 Z RZ RtZ) as (_ & P & L).
      pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg. unfold ngot2, ncm2. lia. }
    assert (StepK : forall Y Z, Stp Y Z -> (ngot2 Z = ngot2 Y /\ ncm2 Y <= ncm2 Z) \/ (ncm2 Z = ncm2 Y /\ ngot2 Y <= ngot2 Z)).
    { intros Y Z St. unfold ngot2, ncm2. destruct St as [Y f res c' hst' I' nw _ _ _ _ _|Y e s2' _ S2]; cbn.
      - left. rewrite length_app. split; [reflexivity|lia].
      - right. split; [reflexivity|exact (step_got_mono _ _ _ _ _ _ S2)]. }
    destruct (chain_life _ (hinit hp) Stp ncm2 ngot2 (conj eq_refl eq_refl) StepK S h H Bd) as (LS & _ & _ & _ & _ & _ & Bs & Bc & _).
    split; [exact LS|]. split.
    - intros q j i E. destruct (Bs q j i E) as (-> & L). unfold ncm2 in L.
      split; [unfold src, srcw; destruct (Nat.ltb_spec j (length (h_ws S))); [reflexivity|lia]|]. lia.
    - intros q j E. pose proof (Bc q j E) as L. unfold ngot2 in L. lia.
  Qed.
  (** SD116 (SD-R45): from the input commit to the original writer message. *)
  Theorem h2_writer_exclusive S h t :
    ReachH _ (hinit hp) Stp S h -> rt_ok (h_ws S) -> Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t) ->
    Exclusive (hr (h2A S (ghost _ (hinit hp) hl _ hk h S))) /\
    E2EWriterExclusive (h2A S (ghost _ (hinit hp) hl _ hk h S)) (h2B S t) (srcw (h_ws S)).
  Proof.
    intros H Rt X.
    assert (HR : HReach p r limit early hostv buffering part hp ch wb mr2 S) by (apply h2_joint_iff; eauto).
    destruct (h2_joint p r limit early hostv buffering part hp ch wb mr2 S h H) as (K & _).
    destruct (hreach_timed _ _ _ _ _ _ _ _ _ _ _ S _ K) as (Lk & _).
    destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Em & _).
    assert (XA : Exclusive (hr (h2A S (ghost _ (hinit hp) hl _ hk h S)))).
    { cbn [h2A hr]. unfold h2_r. apply (excl_map HStream (fun c => RFoot (in0 hp) (ngx_step hp) snd (h_fr S) (snd c) (fst c)));
        [intros a b E; injection E; auto|].
      rewrite map_fst_combine' by (rewrite Lk, <- Em, length_map; reflexivity).
      exact (h2_front_commits_nodup _ _ _ _ _ _ _ _ _ _ _ S HR). }
    split; [exact XA|]. apply e2e_writer_exclusive; [exact XA|].
    exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (h2_h1_translation S h t H Rt X)))))))).
  Qed.
End H2T.

(** ** HTTP/3 *)
Section H3T.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].

  Abbreviation Stp3 := (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2).
  Abbreviation F3 := (ngx_h3_fwd reject hostv buffering part).

  Definition gw (X : g3) : list qwrite := t_ws (j_h3 (g_s X)).
  Definition gs2 (X : g3) := j_s2 (g_s X).
  Definition h3A (X : g3) : hop qu := Hop (h3_w (g_evs X)) (h3_r (combine (t_cm (j_h3 (g_s X))) (g_lt X))).
  Definition h3B (X : g3) (t : list (CompTrace.st byte qwrite request)) : hop nat := h1hop byte qwrite request wb me (gs2 X :: t) (gs2 X).
  Definition ca3 (X : g3) (i : nat) : option (nat * QpackH3.qconn * bytes) := nth_error (glog X) i.
  Definition cb3 (X : g3) (j : nat) : option request := option_map qw_full (nth_error (gw X) j).
  Definition Rel3 (e : nat * QpackH3.qconn * bytes) (out : request) : Prop :=
    exists rin, H3Req reject (snd (fst e)) (fst (fst e)) (snd e) rin /\ NgxPolicy hostv rin out.
  Definition ncm3 (X : g3) : nat := length (t_cm (j_h3 (g_s X))).
  Definition ngot3 (X : g3) : nat := length (s_got _ _ _ (gs2 X)).

  Theorem h3B_indep X t t' : Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t) ->
    Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t') -> h3B X t = h3B X t'.
  Proof. intros E E'. exact (exec_hop_indep _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf _ t t' E E'). Qed.

  Lemma g3_reach Z : Reach0 _ (g3init t0) Stp3 Z ->
    J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 (g_s Z).
  Proof. destruct Z as [S evs ks rt lt]. intros R. apply j3t_iff. exists evs, ks, rt, lt. apply j3ts_iff, R. Qed.

  Lemma g3_front_facts Z : J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 (g_s Z) ->
    s_fwd _ _ _ (gs2 Z) = gw Z /\ map ent_sid (glog Z) = t_cm (j_h3 (g_s Z)) /\ Forall2 (ent_fwd F3) (glog Z) (gw Z).
  Proof.
    intros R. destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (Hf & Ef & _). unfold H3XFs in Hf.
    destruct (h3xf_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) as [Hm Fl]. auto.
  Qed.

  Theorem h3_h1_translation X h t :
    ReachH _ (g3init t0) Stp3 X h -> rt_ok (gw X) -> Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t) ->
    let A := h3A X in let B := h3B X t in let src := srcw (gw X) in
    HopSI A /\ HopSI B /\ TransSource A B src /\ TransInj B src /\ E2EOrigin A B src /\
    Exclusive (hr B) /\ E2EExclusive B src /\
    (forall w i, In w (hw B) -> src (w_id _ w) = Some i ->
       exists e q, i = w_id _ w /\ nth_error (glog X) i = Some e /\ nth_error (t_cm (j_h3 (g_s X))) i = Some (ent_sid e) /\
         nth_error (gw X) i = Some q /\ ent_fwd F3 e q) /\
    SemFull _ _ _ B src (ca3 X) (cb3 X) Rel3 /\
    (forall i a, nth_error (s_got _ _ _ (gs2 X)) i = Some a ->
       exists e rin, ca3 X i = Some e /\ H3Req reject (snd (fst e)) (fst (fst e)) (snd e) rin /\ R_h2 hostv rin a) /\
    LifeSafe (ctrace _ ncm3 ngot3 h X) /\
    (forall q j i, At (ctrace _ ncm3 ngot3 h X) q (BStart j i) -> src j = Some i /\ i < length (hr A) /\ j < length (hw B)) /\
    (forall q j, At (ctrace _ ncm3 ngot3 h X) q (BCommit j) -> j < length (hr B)).
  Proof.
    intros H Rt Xe A B src.
    destruct (h3_joint _ _ _ _ _ _ _ _ _ _ _ _ t0 X h H) as (K & _).
    assert (HR : J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 (g_s X))
      by (apply j3t_iff; eauto).
    destruct (g3_front_facts X HR) as (Ef & Em & Fl).
    destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (_ & _ & Ll & _).
    destruct (exec_facts _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf _ t Xe) as (Lm & _ & _).
    assert (Lw : length (gw X) = length (glog X)) by (symmetry; exact (Forall2_length Fl)).
    assert (Lc : length (t_cm (j_h3 (g_s X))) = length (glog X)) by (rewrite <- Em, length_map; reflexivity).
    assert (LA : length (hr A) = length (glog X)) by (cbn; unfold h3_r; rewrite length_map, length_combine; unfold glog in *; lia).
    assert (LBr : length (hr B) = length (s_got _ _ _ (gs2 X))).
    { unfold B, h3B, h1hop. cbn [hr]. rewrite length_h1_r. exact Lm. }
    assert (InB : forall w, In w (hw B) -> w_id _ w < length (gw X) /\ forall w', In w' (hw B) -> w_id _ w' = w_id _ w -> w' = w).
    { intros w Iw. unfold B, h3B, h1hop in Iw. cbn [hw] in Iw. destruct (in_h1_w _ _ Iw) as (j & Lj & ->).
      rewrite length_ends_q, Ef in Lj. split; [exact Lj|]. intros w' Iw' E.
      unfold B, h3B, h1hop in Iw'. cbn [hw] in Iw'. destruct (in_h1_w _ _ Iw') as (j' & _ & ->). cbn in E. subst j'. reflexivity. }
    assert (Src : forall j i, srcw (gw X) j = Some i -> i = j /\ j < length (gw X)).
    { intros j i E. unfold srcw in E. destruct (Nat.ltb_spec j (length (gw X))); [injection E as <-; auto|discriminate]. }
    assert (SA : HopSI A) by exact (h3_chain_si _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K).
    assert (SB : HopSI B) by exact (exec_hop_si _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf _ t Xe).
    assert (TS : TransSource A B src).
    { intros w Iw. destruct (InB w Iw) as (L & _). exists (w_id _ w). unfold src, srcw.
      destruct (Nat.ltb_spec (w_id _ w) (length (gw X))); [|lia]. split; [reflexivity|lia]. }
    assert (TI : TransInj B src).
    { intros w w' i Iw Iw' E E'. unfold src in E, E'. apply Src in E as (Ei & _). apply Src in E' as (Ei' & _).
      symmetry. apply (proj2 (InB w Iw) w' Iw'). congruence. }
    assert (Ex : Exclusive (hr B)) by exact (exec_hop_excl _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf _ t Hne Xe).
    assert (Adq : forall w i, In w (hw B) -> src (w_id _ w) = Some i ->
       exists e q, i = w_id _ w /\ nth_error (glog X) i = Some e /\ nth_error (t_cm (j_h3 (g_s X))) i = Some (ent_sid e) /\
         nth_error (gw X) i = Some q /\ ent_fwd F3 e q).
    { intros w i Iw E. unfold src in E. apply Src in E as (-> & L).
      destruct (nth_error (gw X) (w_id _ w)) as [q|] eqn:Eq; [|apply nth_error_None in Eq; lia].
      destruct (f2_nth _ _ _ _ _ Fl Eq) as (e & El & Ht).
      exists e, q. split; [reflexivity|]. split; [exact El|]. split; [rewrite <- Em, nth_error_map, El; reflexivity|].
      split; [reflexivity|exact Ht]. }
    split; [exact SA|]. split; [exact SB|]. split; [exact TS|]. split; [exact TI|].
    split; [exact (e2e_origin _ _ _ _ _ SA SB TS)|]. split; [exact Ex|]. split; [exact (e2e_exclusive _ _ _ TI Ex)|].
    split; [exact Adq|].
    split.
    { split; [|split].
      - intros w i Iw E. destruct (Adq w i Iw E) as (e & _ & _ & El & _). exists e. exact El.
      - intros w Iw. destruct (InB w Iw) as (L & _). unfold cb3.
        destruct (nth_error (gw X) (w_id _ w)) as [q|] eqn:Eq; [|apply nth_error_None in Eq; lia]. eexists; reflexivity.
      - intros w i b Iw E Eb. destruct (Adq w i Iw E) as (e & q & -> & El & _ & Eq & Ht).
        unfold cb3 in Eb. rewrite Eq in Eb. injection Eb as <-. exists e. split; [exact El|].
        destruct e as [[s c0] x]. unfold ent_fwd in Ht. cbn in Ht.
        destruct (f_policy _ _ _ _ _ _ _ _ Ht) as (rin & Hr & Pol). exists rin. auto. }
    split.
    { intros i a Ea. destruct (h3_chain_corresp _ _ _ _ _ _ _ _ _ _ _ _ t0 Hhost Hpart Hf2 Hs2 _ HR Rt) as (C & _).
      destruct (C i a Ea) as (s & w & c0 & x & rin & _ & _ & El & _ & _ & Er & Rr). exists (s, c0, x), rin. auto. }
    assert (Bd : forall Z, In Z (h ++ [X]) -> ngot3 Z <= ncm3 Z).
    { intros Z Hz.
      assert (Ap : forall Y Y', Stp3 Y Y' -> exists d, gw Y' = gw Y ++ d).
      { intros Y Y' St. unfold gw. destruct St as [Y t' nw ev L _|Y e s2' _ _]; cbn; [|exists []; rewrite app_nil_r; reflexivity].
        destruct L as [|t1 t' nw Hs _]; cbn; [exists []; rewrite app_nil_r; reflexivity|].
        destruct Hs; cbn; first [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity]. }
      destruct (hist_prefix _ Stp3 gw Ap X h H Z Hz) as (RZ & d & Ed).
      apply g3_reach in RZ. assert (RtZ : rt_ok (gw Z)) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
      destruct (h3_chain_safe _ _ _ _ _ _ _ _ _ _ _ _ t0 Hhost Hpart Hf2 Hs2 _ RZ RtZ) as (_ & P).
      destruct (g3_front_facts Z RZ) as (_ & EmZ & FlZ).
      pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
      pose proof (Forall2_length FlZ) as L1. apply (f_equal (@length _)) in EmZ. rewrite length_map in EmZ.
      unfold ngot3, ncm3, gs2. unfold gw, glog in *. lia. }
    assert (StepK : forall Y Z, Stp3 Y Z -> (ngot3 Z = ngot3 Y /\ ncm3 Y <= ncm3 Z) \/ (ncm3 Z = ncm3 Y /\ ngot3 Y <= ngot3 Z)).
    { intros Y Z St. unfold ngot3, ncm3, gs2. destruct St as [Y t' nw ev L _|Y e s2' _ S2]; cbn.
      - left. split; [reflexivity|]. destruct L as [|t1 t' nw Hs _]; cbn; [lia|].
        destruct Hs; cbn; rewrite ?length_app; lia.
      - right. split; [reflexivity|exact (step_got_mono _ _ _ _ _ _ S2)]. }
    destruct (chain_life _ (g3init t0) Stp3 ncm3 ngot3 (conj eq_refl eq_refl) StepK X h H Bd) as (LS & _ & _ & _ & _ & _ & Bs & Bc & _).
    split; [exact LS|]. split.
    - intros q j i E. destruct (Bs q j i E) as (-> & L). unfold ncm3 in L.
      split; [unfold src, srcw; destruct (Nat.ltb_spec j (length (gw X))); [reflexivity|lia]|]. unfold B, h3B, h1hop. cbn [hw].
      rewrite length_h1_w, length_ends_q. rewrite Ef. unfold glog in *. lia.
    - intros q j E. pose proof (Bc q j E) as L. unfold ngot3 in L. lia.
  Qed.
  Theorem h3_writer_exclusive X h t :
    ReachH _ (g3init t0) Stp3 X h -> rt_ok (gw X) -> Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t) ->
    Exclusive (hr (h3A X)) /\ E2EWriterExclusive (h3A X) (h3B X t) (srcw (gw X)).
  Proof.
    intros H Rt Xe.
    destruct (h3_joint _ _ _ _ _ _ _ _ _ _ _ _ t0 X h H) as (K & _).
    assert (HR : J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 (g_s X))
      by (apply j3t_iff; eauto).
    destruct (g3_front_facts X HR) as (_ & Em & _).
    destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (_ & _ & Ll & _).
    assert (XA : Exclusive (hr (h3A X))).
    { cbn [h3A hr]. unfold h3_r.
      apply (excl_map QStream (fun c u => match u with QUnit k o => In (k, o) (snd c) | QStream _ => False end));
        [intros a b E; injection E; auto|].
      rewrite map_fst_combine' by (rewrite Ll, <- Em, length_map; reflexivity).
      exact (h3_front_commits_nodup _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR). }
    split; [exact XA|]. apply e2e_writer_exclusive; [exact XA|].
    exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (h3_h1_translation X h t H Rt Xe)))))))).
  Qed.
End H3T.
