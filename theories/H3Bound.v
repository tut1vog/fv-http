(** * Z02: HTTP/3 field sections bound to the HEADERS bytes of the run

    In [H3Chain] a QPACK event [CSection sid tag s] carries a section [s]
    that nothing ties to the bytes of stream [sid]: [QpackH3.dq_conn]
    ignores its byte argument and finds the section by (stream, ordinal).
    Here the same execution is restricted ([J3ReachB]): a section may be
    registered for [sid] only when it is what the QPACK wire format reads
    off the stream's own bytes ([QSectionBound]):

    - all of [sid]'s bytes have arrived ([In sid dr], store and forward);
    - [H3Wire.h3_front] frames them into a message [m];
    - the section's ordinal [ord] on [sid] (0 for the header section, 1
      for the trailer section) picks the field block [y] of [m];
    - [H3Live.qprefix_parse y = Some r] (the RFC 9204 §4.5 prefix and
      line encoding) and [InstQpack.qsec_of_raw tb r = Some s] against the
      decoder's table at that moment.

    The (stream, ordinal) identity of [dq_conn] is kept.  [J3ReachB]
    implies [J3Reach] ([j3reachb_reach]), so every [H3Chain], [SFChain]
    and [XSpec] theorem applies to these runs as they are.

    - [qpack_section_input_bound]: every section the connection holds is
      bound, at every later state, to its stream's final bytes;
    - [h3_commit_fields_bound]: the header fields of a commit are the
      QPACK decoding of the section parsed from the HEADERS bytes nginx
      committed;
    - [h3_chain_witness_bound] (Z05): a run with the RFC 9204 static table
      ([QpackStatic.rfc_sget]), the RFC initial dynamic table
      ([Qpack.dq0 0]: capacity 0, no entries) and the RFC 9114 frame-type
      rejection ([reject_rfc]: §7.2.8 reserved types and types not allowed
      on a request stream), in which the sections are read off the
      HEADERS bytes by the executable step and both requests reach the
      back end. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  DownOrder NgxPolicy NgxH2Pair RelayClose ChainTrace ChainRun H2Chain H3Chain H3Run SFChain XSpec
  Qpack QpackH3 InstQpack H3Live QpackStatic.
From FvHttp Require H2Msg NgxH3 H3Wire H3Msg H3Frame H1Ser Abnf ReqFwdSp.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition block_at (m : H3Wire.h3msg) (ord : nat) : option bytes :=
  match ord with 0 => Some (H3Wire.n_header m) | 1 => H3Wire.n_trailer m | _ => None end.

Definition nsec (c : qconn) (sid : nat) : nat :=
  length (filter (fun e => Nat.eqb (qp_sid (fst e)) sid) (qc_secs c)).

Lemma sec_at_grow c c' x sid ord e :
  qc_secs c' = qc_secs c ++ x -> sec_at c sid ord = Some e -> sec_at c' sid ord = Some e.
Proof.
  unfold sec_at. intros Ex E. rewrite Ex, filter_app. rewrite nth_error_app1; [exact E|].
  apply nth_error_Some. rewrite E. discriminate.
Qed.

Lemma sec_at_snoc c c' k s sid ord e :
  qc_secs c' = qc_secs c ++ [(k, s)] -> sec_at c' sid ord = Some e ->
  sec_at c sid ord = Some e \/ (e = (k, s) /\ qp_sid k = sid /\ ord = nsec c sid).
Proof.
  unfold sec_at, nsec. intros Ex E. rewrite Ex, filter_app in E.
  destruct (Nat.ltb_spec ord (length (filter (fun e => Nat.eqb (qp_sid (fst e)) sid) (qc_secs c)))) as [L|L].
  - left. rewrite nth_error_app1 in E by exact L. exact E.
  - right. rewrite nth_error_app2 in E by exact L. cbn [filter fst] in E.
    destruct (Nat.eqb_spec (qp_sid k) sid) as [Es|Ns].
    + destruct (ord - _) as [|n] eqn:En; cbn in E; [|destruct n; discriminate].
      injection E as <-. split; [reflexivity|]. split; [exact Es|lia].
    + destruct (ord - _); discriminate.
Qed.

Lemma qc_step_section qpf sget promised c sid tag s c' :
  qc_step qpf sget promised c (CSection sid tag s) = Some c' ->
  qc_secs c' = qc_secs c ++ [(qpend_of sid tag s, s)].
Proof.
  cbn [qc_step]. destruct (tag_used c tag); [discriminate|].
  destruct (qsch_step promised (qc_sch c) _); [|discriminate]. intros E. injection E as <-. reflexivity.
Qed.

Section Bound.
  Variables (lim : nat) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable wb : qwrite -> bytes.
  Variable mr2 : mreader request byte.
  Variable t0 : dqtable.

  (** The section [s], ordinal [ord] on stream [sid], is what the QPACK
      wire format reads off the stream's bytes [rb sid], against [tb]. *)
  Definition QSectionBound (rb : nat -> bytes) (dr : list nat) (tb : dqtable) (sid ord : nat) (s : qsec) : Prop :=
    In sid dr /\
    exists m y r, H3Wire.h3_front reject true (rb sid) = H3Wire.NOk m /\ block_at m ord = Some y /\
      qprefix_parse y = Some r /\ qsec_of_raw tb r = Some s.

  Abbreviation H3S' := (H3S lim false reject mp qpf sget promised hostv buffering part).

  (** One HTTP/3 step whose sections are bound: a section is registered
      only as read off the stream's bytes; any other step leaves the
      sections as they are. *)
  Inductive H3SB : h3st -> h3st -> list qwrite -> Prop :=
  | BSec t sid tag s c' :
      QSectionBound (t_rb t) (t_dr t) (qc_tbl (t_c t)) sid (nsec (t_c t) sid) s ->
      qc_step qpf sget promised (t_c t) (CSection sid tag s) = Some c' ->
      H3SB t (H3St (t_n t) (t_sk t) (t_dr t) (t_cm t) c' (t_rb t) (t_log t) (t_ws t)) []
  | BOther t t' nw : H3S' t t' nw -> qc_secs (t_c t') = qc_secs (t_c t) -> H3SB t t' nw.

  Lemma h3sb_h3s t t' nw : H3SB t t' nw -> H3S' t t' nw.
  Proof. destruct 1 as [t sid tag s c' _ E|t t' nw H _]; [eapply SQpack; exact E|exact H]. Qed.

  Abbreviation Step2 := (CompTrace.Step byte qwrite request wb qw_ok_ws_rt mr2).

  Inductive J3StepB : j3 -> j3 -> Prop :=
  | JBFront S t' nw : H3SB (j_h3 S) t' nw -> s_fclosed _ _ _ (j_s2 S) = false ->
      J3StepB S (J3 t' (write_all (j_s2 S) nw))
  | JBBack S e s2' : back_ev e -> Step2 (j_s2 S) e s2' -> J3StepB S (J3 (j_h3 S) s2').

  Inductive J3ReachB : j3 -> Prop :=
  | JB0 : J3ReachB (j3init t0)
  | JBS S S' : J3ReachB S -> J3StepB S S' -> J3ReachB S'.

  Abbreviation JR := (J3Reach lim false reject mp qpf sget promised hostv buffering part wb mr2 t0).

  Theorem j3reachb_reach S : J3ReachB S -> JR S.
  Proof.
    induction 1 as [|S S' _ IH St]; [apply J3R0|].
    destruct St as [S t' nw Hs Fc|S e s2' Be S2].
    - eapply J3RS; [exact IH|]. apply J3Front; [exact (h3sb_h3s _ _ _ Hs)|exact Fc].
    - eapply J3RS; [exact IH|]. exact (J3Back _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Be S2).
  Qed.

  (** ** The invariant *)
  Definition BInv (t : h3st) : Prop :=
    (forall s, In s (t_dr t) -> In s (t_sk t)) /\
    (forall sid ord k s, sec_at (t_c t) sid ord = Some (k, s) ->
       qp_sid k = sid /\ exists tb, QSectionBound (t_rb t) (t_dr t) tb sid ord s) /\
    (exists evs, qc_run qpf sget promised (qc0 t0) evs = Some (t_c t)) /\
    (forall s c0 x, In (s, c0, x) (t_log t) -> exists evs, qc_run qpf sget promised (qc0 t0) evs = Some c0).

  Lemma qsb_mono rb rb' dr dr' tb sid ord s :
    (forall x, In x dr -> rb' x = rb x) -> incl dr dr' ->
    QSectionBound rb dr tb sid ord s -> QSectionBound rb' dr' tb sid ord s.
  Proof.
    intros Er Id (Hi & m & y & r & Ef & Eb & Ep & Eq). split; [exact (Id _ Hi)|].
    exists m, y, r. rewrite (Er _ Hi). auto.
  Qed.

  Lemma sec_at_same c c' sid ord : qc_secs c' = qc_secs c -> sec_at c' sid ord = sec_at c sid ord.
  Proof. unfold sec_at. intros ->. reflexivity. Qed.

  Lemma sec_at_sid c sid ord k s : sec_at c sid ord = Some (k, s) -> qp_sid k = sid.
  Proof.
    unfold sec_at. intros E. apply nth_error_In, filter_In in E. destruct E as [_ E]. apply Nat.eqb_eq, E.
  Qed.

  Lemma run_snoc evs c1 ev c2 :
    qc_run qpf sget promised (qc0 t0) evs = Some c1 -> qc_step qpf sget promised c1 ev = Some c2 ->
    exists evs', qc_run qpf sget promised (qc0 t0) evs' = Some c2.
  Proof.
    intros R S. exists (evs ++ [ev]). rewrite qc_run_app, R. cbn. rewrite S. reflexivity.
  Qed.

  Lemma h3sb_inv t t' nw : BInv t -> H3SB t t' nw -> BInv t'.
  Proof.
    intros (I1 & I2 & (evs & I3) & I4) St. destruct St as [t sid tag s c' Bd Ec|t t' nw Hs Es].
    - cbn [t_dr t_sk t_c t_rb t_log]. split; [exact I1|]. split.
      + intros sid' ord k s0 E. pose proof (sec_at_sid _ _ _ _ _ E) as Hk. split; [exact Hk|].
        destruct (sec_at_snoc _ _ _ _ _ _ _ (qc_step_section _ _ _ _ _ _ _ _ Ec) E) as [E0|(Ee & Ek & Eo)].
        * exact (proj2 (I2 _ _ _ _ E0)).
        * injection Ee as -> ->. cbn in Ek. subst sid' ord. exists (qc_tbl (t_c t)). exact Bd.
      + split; [exact (run_snoc _ _ _ _ I3 Ec)|exact I4].
    - destruct Hs as [t sid d fin M L Ns|t sid Is Nd|t ev c' Sq|t sid w Io Nc Ok Fw];
        cbn [t_dr t_sk t_c t_rb t_log] in Es |- *.
      + split; [intros s I; apply in_or_app; left; exact (I1 s I)|]. split; [|split; [exists evs; exact I3|exact I4]].
        intros sid' ord k s0 E. destruct (I2 _ _ _ _ E) as (Hk & tb & B). split; [exact Hk|]. exists tb.
        refine (qsb_mono _ _ _ _ _ _ _ _ _ (incl_refl _) B).
        intros x Ix. cbn [t_rb]. unfold upd. destruct (Nat.eqb_spec x sid) as [->|Nx]; [exfalso; exact (Ns (I1 _ Ix))|]. idtac.
        reflexivity.
      + split; [intros s I; apply in_app_or in I as [I|[<-|[]]]; [exact (I1 s I)|exact Is]|].
        split; [|split; [exists evs; exact I3|exact I4]].
        intros sid' ord k s0 E. destruct (I2 _ _ _ _ E) as (Hk & tb & B). split; [exact Hk|]. exists tb.
        refine (qsb_mono _ _ _ _ _ _ _ _ (fun _ _ => eq_refl) _ B). intros x Ix. apply in_or_app. left. exact Ix.
      + split; [exact I1|]. split; [|split; [exact (run_snoc _ _ _ _ I3 Sq)|exact I4]].
        intros sid' ord k s0 E. rewrite (sec_at_same _ _ _ _ Es) in E. exact (I2 _ _ _ _ E).
      + split; [exact I1|]. split; [exact I2|]. split; [exists evs; exact I3|].
        intros s c0 x I. apply in_app_or in I as [I|[E|[]]]; [exact (I4 _ _ _ I)|]. injection E as <- <- <-.
        exists evs. exact I3.
  Qed.

  Theorem binv_reach S : J3ReachB S -> BInv (j_h3 S).
  Proof.
    induction 1 as [|S S' _ IH St].
    - split; [intros s []|]. split; [intros sid ord k s E; unfold sec_at in E; cbn in E; destruct ord; discriminate|].
      split; [exists []; reflexivity|intros s c0 x []].
    - destruct St as [S t' nw Hs Fc|S e s2' Be S2]; cbn [j_h3]; [exact (h3sb_inv _ _ _ IH Hs)|exact IH].
  Qed.

  (** Every section the connection holds is read off its stream's bytes,
      and those bytes are the stream's final ones. *)
  Theorem qpack_section_input_bound S sid ord k s :
    J3ReachB S -> sec_at (t_c (j_h3 S)) sid ord = Some (k, s) ->
    qp_sid k = sid /\ exists tb, QSectionBound (t_rb (j_h3 S)) (t_dr (j_h3 S)) tb sid ord s.
  Proof. intros H E. exact (proj1 (proj2 (binv_reach S H)) _ _ _ _ E). Qed.

  (** The header fields of a commit come from the HEADERS bytes it
      committed: the outcome nginx accepted at commit time decoded the
      field section parsed off [n_header m], where [m] frames the
      committed bytes [x]. *)
  Theorem h3_commit_fields_bound S s c0 x :
    J3ReachB S -> In (s, c0, x) (t_log (j_h3 S)) ->
    x = t_rb (j_h3 S) s /\
    exists m hs q k sec r tb t1,
      H3Wire.h3_front reject true x = H3Wire.NOk m /\
      dq_conn s c0 0 (H3Wire.n_header m) = H3Msg.QdOk hs /\
      H3Msg.h3_outcome_q reject (dq_conn s c0) mp true x = H3Msg.OAccept q /\
      sec_at c0 s 0 = Some (k, sec) /\
      qprefix_parse (H3Wire.n_header m) = Some r /\ qsec_of_raw tb r = Some sec /\
      tbl_later t1 (qc_tbl c0) /\ qdec_sec qpf sget t1 sec = H3Msg.QdOk hs.
  Proof.
    intros H Il. pose proof (j3reachb_reach S H) as Hr.
    destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S Hr) as (Hf & _). unfold H3XFs in Hf.
    pose proof (h3xf_h3x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) as Hx.
    destruct (h3x_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx) as (_ & _ & I3).
    destruct (I3 s c0 x Il) as (_ & (evs & Ev) & _ & (q & Acc) & Ex).
    split; [exact Ex|].
    destruct (binv_reach S H) as (_ & B2 & _ & B4).
    destruct (B4 _ _ _ Il) as (evs0 & R0).
    pose proof Acc as Acc'. unfold H3Msg.h3_outcome_q in Acc'.
    destruct (H3Wire.h3_front reject true x) as [m| | | |] eqn:Ef; try discriminate Acc'.
    destruct (dq_conn s c0 0 (H3Wire.n_header m)) as [hs| |] eqn:Ed; try discriminate Acc'.
    assert (Esa : exists k sec, sec_at c0 s 0 = Some (k, sec)).
    { unfold dq_conn in Ed. rewrite sec_tags_at in Ed. destruct (sec_at c0 s 0) as [[k sec]|]; [eauto|discriminate]. }
    destruct Esa as (k & sec & Esa).
    destruct (qc_run_grows_secs _ _ _ _ _ _ Ev) as [y Ey].
    destruct (B2 _ _ _ _ (sec_at_grow _ _ _ _ _ _ Ey Esa)) as (_ & tb & _ & m' & y' & r & Ef' & Eb & Ep & Eq).
    rewrite <- Ex, Ef in Ef'. injection Ef' as <-. cbn in Eb. injection Eb as <-.
    set (secof := fun (_ : bytes) (sc : qsec) => sc = sec).
    destruct (dq_conn_sound secof qpf sget promised t0 evs0 c0 s 0 (H3Wire.n_header m) _ R0
                (ex_intro _ k (ex_intro _ sec (conj Esa eq_refl))) Ed ltac:(discriminate))
      as (sec' & t1 & Es' & Lt & _ & Edec). unfold secof in Es'. subst sec'.
    exists m, hs, q, k, sec, r, tb, t1. split; [reflexivity|]. split; [exact Ed|]. split; [exact Acc|].
    split; [exact Esa|]. split; [exact Ep|]. split; [exact Eq|]. split; [exact Lt|].
    symmetry. exact Edec.
  Qed.
End Bound.

(** ** Z05: an executable bound step, and a run on the RFC tables *)

(** A bound run's events: an [H3Run] event other than a section, or a
    section read off a stream's bytes ([HBSec sid tag]: the event carries
    no section, the step computes it). *)
Inductive hbev := HBEv (e : h3ev) | HBSec (sid tag : nat).

Section BFn.
  Variables (lim : nat) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable wb : qwrite -> bytes.
  Variable mr2 : mreader request byte.
  Variable t0 : dqtable.

  Definition sec_fn (t : h3st) (sid tag : nat) : option h3st :=
    if memb sid (t_dr t) then
      match H3Wire.h3_front reject true (t_rb t sid) with
      | H3Wire.NOk m =>
          match block_at m (nsec (t_c t) sid) with
          | Some y =>
              match qprefix_parse y with
              | Some r =>
                  match qsec_of_raw (qc_tbl (t_c t)) r with
                  | Some s =>
                      match qc_step qpf sget promised (t_c t) (CSection sid tag s) with
                      | Some c' => Some (H3St (t_n t) (t_sk t) (t_dr t) (t_cm t) c' (t_rb t) (t_log t) (t_ws t))
                      | None => None
                      end
                  | None => None
                  end
              | None => None
              end
          | None => None
          end
      | _ => None
      end
    else None.

  Lemma sec_fn_sound t sid tag t' : sec_fn t sid tag = Some t' ->
    H3SB lim reject mp qpf sget promised hostv buffering part t t' [].
  Proof.
    unfold sec_fn. destruct (memb sid (t_dr t)) eqn:M; [|discriminate].
    destruct (H3Wire.h3_front reject true (t_rb t sid)) as [m| | | |] eqn:Ef; try discriminate.
    destruct (block_at m _) as [y|] eqn:Eb; [|discriminate].
    destruct (qprefix_parse y) as [r|] eqn:Ep; [|discriminate].
    destruct (qsec_of_raw (qc_tbl (t_c t)) r) as [s|] eqn:Eq; [|discriminate].
    destruct (qc_step qpf sget promised (t_c t) (CSection sid tag s)) as [c'|] eqn:Ec; [|discriminate].
    intros E. injection E as <-. eapply BSec; [|exact Ec].
    split; [exact (memb_true _ _ M)|]. exists m, y, r. auto.
  Qed.

  Lemma h3s_fn_secs t e t' nw : h3s_fn lim reject mp qpf sget promised hostv buffering part t e = Some (t', nw) ->
    (forall sid tag s, e <> E3Qpack (CSection sid tag s)) -> qc_secs (t_c t') = qc_secs (t_c t).
  Proof.
    intros H Ne. destruct e as [sid d fin|sid|ev|sid|e]; cbn [h3s_fn] in H.
    - destruct (_ && _ && _); [|discriminate]. injection H as <- <-. reflexivity.
    - destruct (_ && _); [|discriminate]. injection H as <- <-. reflexivity.
    - destruct ev as [sid tag s|f|v|n]; [exfalso; exact (Ne sid tag s eq_refl)| | |];
        destruct (qc_step qpf sget promised (t_c t) _) as [c'|] eqn:E; try discriminate; injection H as <- <-; cbn [t_c];
        cbn [qc_step] in E.
      + destruct (insert_verdict _ _); [discriminate|]. destruct (qsch_step _ _ _); [|discriminate].
        injection E as <-. reflexivity.
      + destruct (set_capacity_verdict _ _); [discriminate|]. injection E as <-. reflexivity.
      + injection E as <-. reflexivity.
    - destruct (_ && _ && _); [|discriminate]. destruct (f_fn _ _ _ _ _ _ _); [|discriminate].
      injection H as <- <-. reflexivity.
    - discriminate.
  Qed.

  Definition jb_fn (S : j3) (be : hbev) : option j3 :=
    match be with
    | HBEv (E3Qpack (CSection _ _ _)) => None
    | HBEv e => j3step_fn lim reject mp qpf sget promised hostv buffering part wb mr2 S e
    | HBSec sid tag =>
        if s_fclosed _ _ _ (j_s2 S) then None else
        match sec_fn (j_h3 S) sid tag with
        | Some t' => Some (J3 t' (write_all (j_s2 S) []))
        | None => None
        end
    end.

  Abbreviation JSB := (J3StepB lim reject mp qpf sget promised hostv buffering part wb mr2).

  Lemma jb_fn_sound S be S' : jb_fn S be = Some S' -> JSB S S'.
  Proof.
    destruct be as [e|sid tag]; cbn [jb_fn].
    - assert (G : (forall sid tag s, e <> E3Qpack (CSection sid tag s)) ->
                  j3step_fn lim reject mp qpf sget promised hostv buffering part wb mr2 S e = Some S' -> JSB S S').
      { intros Ne H. destruct e as [sid d fin|sid|qe|sid|e]; cbv beta iota delta [j3step_fn] in H;
          try (destruct (s_fclosed _ _ _ (j_s2 S)) eqn:Fc; [discriminate H|];
               match type of H with context[h3s_fn ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?t ?x] =>
                 destruct (h3s_fn a1 a2 a3 a4 a5 a6 a7 a8 a9 t x) as [[t' nw]|] eqn:E end;
               [|discriminate H]; injection H as <-;
               apply JBFront; [apply BOther; [eapply h3s_fn_sound; exact E|exact (h3s_fn_secs _ _ _ _ E Ne)]|exact Fc]).
        destruct e as [w|w k|d| |]; try discriminate H;
          destruct (step_fn _ _ _ _ _ _ _) as [s2'|] eqn:E; try discriminate H; injection H as <-;
          (refine (JBBack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (step_fn_sound _ _ _ _ qw_ok_ws_rt _ _ _ _ _ E)); exact I). }
      destruct e as [sid d fin|sid|[sid tag s|f|v|n]|sid|e]; try (discriminate); apply G; intros ? ? ? Eq; discriminate Eq.
    - destruct (s_fclosed _ _ _ (j_s2 S)) eqn:Fc; [discriminate|].
      destruct (sec_fn (j_h3 S) sid tag) as [t'|] eqn:E; [|discriminate]. intros H. injection H as <-.
      apply JBFront; [exact (sec_fn_sound _ _ _ _ E)|exact Fc].
  Qed.

  Fixpoint jbrun (S : j3) (es : list hbev) : option j3 :=
    match es with
    | [] => Some S
    | e :: es => match jb_fn S e with Some S' => jbrun S' es | None => None end
    end.

  Abbreviation JRB := (J3ReachB lim reject mp qpf sget promised hostv buffering part wb mr2 t0).

  Theorem jbrun_sound es : forall S S', JRB S -> jbrun S es = Some S' -> JRB S'.
  Proof.
    induction es as [|e es IH]; intros S S' R H; cbn in H.
    - injection H as <-. exact R.
    - destruct (jb_fn S e) as [S1|] eqn:E; [|discriminate H].
      exact (IH S1 S' (JBS _ _ _ _ _ _ _ _ _ _ _ _ _ _ R (jb_fn_sound S e S1 E)) H).
  Qed.
End BFn.

(** ** The run *)

(** RFC 9114: on a request stream, the §7.2.8 reserved types and the
    types §7.2 places elsewhere are H3_FRAME_UNEXPECTED. *)
Definition reject_rfc (ty : nat) : bool :=
  H3Frame.h2_reserved ty || negb (H3Frame.placement_ok ty H3Frame.SkRequest).

(** RFC 9204 §3.2.2-§3.2.3: the decoder's table at the start of the
    connection, with SETTINGS_QPACK_MAX_TABLE_CAPACITY 0. *)
Definition t0_rfc : dqtable := dq0 0.

(** POST /a, authority "a": 0xd4 = indexed static 20 (:method POST),
    0xd7 = static 23 (:scheme https), 0x50 0x01 'a' = literal with static
    name reference 0 (:authority), 0x51 0x02 '/' 'a' = literal with static
    name reference 1 (:path). *)
Definition post_block : bytes := [Byte.x00; Byte.x00; Byte.xd4; Byte.xd7; Byte.x50; Byte.x01; Byte.x61; Byte.x51; Byte.x02; Byte.x2f; Byte.x61].
Definition hdr_get : bytes := [Byte.x01; Byte.x08] ++ rfc_block.
Definition hdr_post : bytes := [Byte.x01; Byte.x0b] ++ post_block.
Definition data_hi : bytes := [Byte.x00; Byte.x02] ++ b2 "hi".

Abbreviation jbrun_rfc := (jbrun 100 reject_rfc H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp (spec_full_mr strict)).
Abbreviation JRB_rfc := (J3ReachB 100 reject_rfc H3Msg.p_h3 Qpack.q_impatient rfc_sget 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp (spec_full_mr strict) t0_rfc).

Definition ev_back (S : j3) : list hbev :=
  [HBEv (E3Back (EDeliver qwrite (length (concat (map ReqFwdSp.qw_bytes_sp (t_ws (j_h3 S))))))); HBEv (E3Back (ERead qwrite))].

Definition evb1 : list hbev := [HBEv (E3Frame 0 hdr_get true); HBEv (E3All 0); HBSec 0 0; HBEv (E3Commit 0)].
Definition evb2 : list hbev := [HBEv (E3Frame 4 (hdr_post ++ data_hi) true); HBEv (E3All 4); HBSec 4 1; HBEv (E3Commit 4)].

Definition rb1 : option j3 := jbrun_rfc (j3init t0_rfc) evb1.
Definition rb2 : option j3 := match rb1 with Some X => jbrun_rfc X (ev_back X ++ evb2) | None => None end.
Definition rb3 : option j3 := match rb2 with Some X => jbrun_rfc X (ev_back X) | None => None end.

Lemma rb3_some : exists S, rb3 = Some S.
Proof. vm_compute. eexists. reflexivity. Qed.

Lemma rb3_reach S : rb3 = Some S -> JRB_rfc S.
Proof.
  unfold rb3, rb2. destruct rb1 as [S1|] eqn:E1; [|discriminate].
  destruct (jbrun_rfc S1 (ev_back S1 ++ evb2)) as [S2|] eqn:E2; [|discriminate]. intros E3.
  pose proof (jbrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (JB0 _ _ _ _ _ _ _ _ _ _ _ _) E1) as R1.
  pose proof (jbrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 E2) as R2.
  exact (jbrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R2 E3).
Qed.

Theorem h3_chain_witness_bound :
  exists S, JRB_rfc S /\
    j3observe S = ([0; 4], [0; 4], [0; 4], 2, 2,
                   [(b2 "GET", b2 "/", [b2 "b"], []); (b2 "POST", b2 "/a", [b2 "b"], b2 "hi")]) /\
    rt_ok (t_ws (j_h3 S)) /\
    t_rb (j_h3 S) 0 = hdr_get /\ t_rb (j_h3 S) 4 = hdr_post ++ data_hi.
Proof.
  destruct rb3_some as [S HS]. exists S. split; [exact (rb3_reach S HS)|].
  vm_compute in HS. injection HS as <-. split; [vm_compute; reflexivity|].
  split; [repeat constructor|]. split; vm_compute; reflexivity.
Qed.

(** The theorems on the run: [h3_xsecure] applies (Z07), and stream 0's
    commit decoded the section parsed off the HEADERS bytes it carried. *)
Theorem h3_witness_bound_sat :
  exists S, JRB_rfc S /\ rt_ok (t_ws (j_h3 S)) /\
    t_cm (j_h3 S) = [0; 4] /\ length (s_got _ _ _ (j_s2 S)) = 2 /\
    XSecure (t_cm (j_h3 S)) (front_h3 reject_rfc S) (R_h2 hostv3) (s_got _ _ _ (j_s2 S)) /\
    exists c0 m hs sec r tb t1,
      In (0, c0, hdr_get) (t_log (j_h3 S)) /\
      H3Wire.h3_front reject_rfc true hdr_get = H3Wire.NOk m /\ H3Wire.n_header m = rfc_block /\
      dq_conn 0 c0 0 rfc_block = H3Msg.QdOk hs /\
      qprefix_parse rfc_block = Some r /\ qsec_of_raw tb r = Some sec /\
      tbl_later t1 (qc_tbl c0) /\ qdec_sec Qpack.q_impatient rfc_sget t1 sec = H3Msg.QdOk hs.
Proof.
  destruct h3_chain_witness_bound as (S & H & O & Rt & E0 & _).
  pose proof (j3reachb_reach _ _ _ _ _ _ _ _ _ _ _ _ S H) as Hr.
  unfold j3observe in O. injection O as _ _ Ecm _ Lg _.
  exists S. split; [exact H|]. split; [exact Rt|]. split; [exact Ecm|]. split; [exact Lg|].
  split; [exact (h3_xsecure _ _ _ _ _ _ _ _ _ part3 strict _ S hostv3_ok (fun b => app_nil_r b) Hr Rt)|].
  assert (Il : exists c0, In (0, c0, hdr_get) (t_log (j_h3 S))).
  { destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S Hr) as (Hf & _). unfold H3XFs in Hf.
    pose proof (h3xf_h3x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) as Hx.
    destruct (h3x_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx) as (_ & I2 & _).
    assert (Ic : In 0 (t_cm (j_h3 S))) by (rewrite Ecm; left; reflexivity).
    destruct (I2 0 Ic) as (c0 & x & Ix). exists c0.
    destruct (h3_commit_final _ _ _ _ _ _ _ _ _ _ _ _ _ Hr 0 c0 x Ix) as (Ex & _).
    rewrite E0 in Ex. subst x. exact Ix. }
  destruct Il as (c0 & Il).
  destruct (h3_commit_fields_bound _ _ _ _ _ _ _ _ _ _ _ _ S 0 c0 hdr_get H Il)
    as (_ & m & hs & q & k & sec & r & tb & t1 & Ef & Ed & _ & _ & Ep & Eq & Lt & Edec).
  assert (Em : H3Wire.n_header m = rfc_block).
  { vm_compute in Ef. injection Ef as <-. reflexivity. }
  rewrite Em in Ed, Ep.
  exists c0, m, hs, sec, r, tb, t1. auto 10.
Qed.
