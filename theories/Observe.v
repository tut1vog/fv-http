(** * One theory of observed outcomes across HTTP/1.1, HTTP/2, gRPC and HTTP/3

    Fifth external review, the step after 5.1-5.3: the layers each have
    their own outcome type -- [Spec.outcome] for HTTP/1.1, [Grpc.h2rs] for
    an HTTP/2 response stream, [Grpc.gout] for a gRPC call,
    [H3Msg.h3out] for an HTTP/3 request stream -- and their own theorems
    that a decision is final and that the end of the input decides.  This
    file states those properties once, for an abstract *reader*, and
    shows that each layer is an instance.

    A reader reads an input (the bytes or events of one stream so far,
    and whether the stream has ended) in an environment (the state of
    other streams it depends on: for HTTP/3, the QPACK decoder
    connection).  Every outcome is in one of three states:

    - [Decided]: accepted, or rejected with some error;
    - [WaitSelf]: waiting for more input on the stream itself;
    - [WaitOther]: waiting for another stream (the QPACK encoder stream).

    Four properties make a reader well behaved ([WellBehaved]):

    - [Stable]: a decided outcome is final -- the same observation
      however the input goes on and however the environment advances;
    - [OtherStable]: an outcome that is not waiting for another stream
      does not change as the environment advances (it may only change by
      more input);
    - [EndProgress]: once the stream has ended, the reader never waits
      for the stream itself;
    - [ViewState]: equal observations are in the same state.

    From these alone ([Generic]): a decision is never taken back
    ([decided_persists]); two decisions on prefixes of one stream are
    the same ([decided_unique]); the outcome at the end of the stream is
    any earlier decision ([end_is_earlier_decision]); at the end the
    reader is decided or waiting for another stream, and once that wait
    is over it is decided ([end_other_then_decided]).

    Instances: HTTP/1.1 requests ([h1_reader], [h1_well_behaved]), HTTP/2
    response streams ([h2r_reader]), gRPC calls ([grpc_reader]), HTTP/3
    request streams over a QPACK decoder connection ([h3q_reader]).  The
    HTTP/3 instance needed a fix in the frame layer: [H3Wire.h3_front]
    forgot an invalid frame sequence when a partial frame followed it, so
    a decided stream went back to "open" ([H3Wire.h3_front_err_app] is
    the property, [H3Wire.h3_front_remembers_sequence_error] the case).

    What each instance's [EndProgress] rests on differs and is said at
    the instance: a theorem of the layer for HTTP/2, gRPC and HTTP/3; for
    HTTP/1.1 the parser has no end-of-input flag, and the reader reports
    an incomplete message at the end (RFC 9112 §8) -- by definition. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Prefix H2Msg H3Wire H3Msg Qpack QpackH3 Grpc.
Import ListNotations.

Inductive ostate := Decided | WaitSelf | WaitOther.

Record reader := mkReader {
  r_env : Type;
  r_inp : Type;
  r_out : Type;
  r_obs : Type;
  env_le : r_env -> r_env -> Prop;
  inp_le : r_inp -> r_inp -> Prop;
  r_ended : r_inp -> bool;
  r_read : r_env -> r_inp -> r_out;
  r_state : r_out -> ostate;
  r_view : r_out -> r_obs;
}.

Section Props.
  Variable R : reader.

  Definition Orders : Prop :=
    (forall e, env_le R e e) /\ (forall e1 e2 e3, env_le R e1 e2 -> env_le R e2 e3 -> env_le R e1 e3)
    /\ (forall x, inp_le R x x) /\ (forall x1 x2 x3, inp_le R x1 x2 -> inp_le R x2 x3 -> inp_le R x1 x3).

  Definition ViewState : Prop :=
    forall o1 o2, r_view R o1 = r_view R o2 -> r_state R o1 = r_state R o2.

  Definition Stable : Prop :=
    forall e e' x x', env_le R e e' -> inp_le R x x' ->
      r_state R (r_read R e x) = Decided ->
      r_view R (r_read R e' x') = r_view R (r_read R e x).

  Definition OtherStable : Prop :=
    forall e e' x, env_le R e e' -> r_state R (r_read R e x) <> WaitOther ->
      r_view R (r_read R e' x) = r_view R (r_read R e x).

  Definition EndProgress : Prop :=
    forall e x, r_ended R x = true -> r_state R (r_read R e x) <> WaitSelf.

  Definition WellBehaved : Prop :=
    Orders /\ ViewState /\ Stable /\ OtherStable /\ EndProgress.
End Props.

(** ** Consequences for every well-behaved reader *)
Section Generic.
  Variable R : reader.
  Hypothesis W : WellBehaved R.

  Theorem decided_persists e e' x x' :
    env_le R e e' -> inp_le R x x' -> r_state R (r_read R e x) = Decided ->
    r_state R (r_read R e' x') = Decided.
  Proof.
    destruct W as (_ & V & S & _). intros L1 L2 D.
    rewrite (V _ _ (S _ _ _ _ L1 L2 D)). exact D.
  Qed.

  Theorem decided_unique e1 e2 g x1 x2 z :
    env_le R e1 g -> env_le R e2 g -> inp_le R x1 z -> inp_le R x2 z ->
    r_state R (r_read R e1 x1) = Decided -> r_state R (r_read R e2 x2) = Decided ->
    r_view R (r_read R e1 x1) = r_view R (r_read R e2 x2).
  Proof.
    destruct W as (_ & _ & S & _). intros L1 L2 I1 I2 D1 D2.
    rewrite <- (S _ _ _ _ L1 I1 D1). exact (S _ _ _ _ L2 I2 D2).
  Qed.

  Theorem end_is_earlier_decision e g x z :
    env_le R e g -> inp_le R x z -> r_ended R z = true ->
    r_state R (r_read R e x) = Decided ->
    r_view R (r_read R g z) = r_view R (r_read R e x) /\ r_state R (r_read R g z) = Decided.
  Proof.
    intros L I _ D. destruct W as (_ & _ & S & _). split; [exact (S _ _ _ _ L I D)|].
    exact (decided_persists _ _ _ _ L I D).
  Qed.

  Theorem end_decided_or_other e x :
    r_ended R x = true ->
    r_state R (r_read R e x) = Decided \/ r_state R (r_read R e x) = WaitOther.
  Proof.
    destruct W as (_ & _ & _ & _ & P). intros En.
    destruct (r_state R (r_read R e x)) eqn:E; [left; reflexivity| |right; reflexivity].
    exfalso. exact (P e x En E).
  Qed.

  Theorem end_other_then_decided e x :
    r_ended R x = true -> r_state R (r_read R e x) <> WaitOther -> r_state R (r_read R e x) = Decided.
  Proof.
    intros En N. destruct (end_decided_or_other e x En) as [D|D]; [exact D|contradiction].
  Qed.

  (** Without an environment that moves, nothing waits for another
      stream. *)
  Theorem no_other_wait :
    (forall e e', env_le R e e') ->
    (forall e x, r_state R (r_read R e x) <> WaitOther) ->
    forall e e' x, r_view R (r_read R e' x) = r_view R (r_read R e x).
  Proof. destruct W as (_ & _ & _ & O & _). intros A N e e' x. exact (O _ _ _ (A e e') (N e x)). Qed.
End Generic.

(** ** Streams of bytes with an end flag

    Before the end, a stream may grow; after the end it does not. *)
Definition bs_le (a b : bool * bytes) : Prop :=
  (fst a = false /\ exists z, snd b = snd a ++ z) \/ a = b.

Lemma bs_le_refl a : bs_le a a.
Proof. right. reflexivity. Qed.

Lemma bs_le_trans a b c : bs_le a b -> bs_le b c -> bs_le a c.
Proof.
  intros [[Fa [z Ez]]|Eab] [[Fb [w Ew]]|Ebc].
  - left. split; [exact Fa|]. exists (z ++ w). rewrite Ew, Ez, app_assoc. reflexivity.
  - subst c. left. split; [exact Fa|]. exists z. exact Ez.
  - subst b. left. split; [exact Fb|]. exists w. exact Ew.
  - right. congruence.
Qed.

(** ** HTTP/1.1 requests ([Exec.spec])

    [Exec.spec] has no end-of-input flag: on input that is not yet a
    complete request it answers [ONeedMore].  At the end of the input the
    reader turns that into "incomplete" (RFC 9112 §8: a message that is
    incomplete when the connection closes is not a complete request), so
    [EndProgress] holds by construction here; [Stable] is
    [Prefix.spec_prefix_accept] and [Prefix.spec_prefix_reject]. *)
Inductive h1obs := VAccept (r : request) (close : bool) | VReject (s : nat) | VIncomplete | VMore.

Definition h1_read (p : Profile) (_ : unit) (i : bool * bytes) : h1obs :=
  match spec p (snd i) with
  | Spec.OAccept r _ c => VAccept r c
  | Spec.OReject s => VReject s
  | Spec.ONeedMore => if fst i then VIncomplete else VMore
  end.

Definition h1_state (o : h1obs) : ostate :=
  match o with VMore => WaitSelf | _ => Decided end.

Definition h1_reader (p : Profile) : reader :=
  mkReader unit (bool * bytes) h1obs h1obs (fun _ _ => True) bs_le fst (h1_read p) h1_state (fun o => o).

Theorem h1_well_behaved p : WellBehaved (h1_reader p).
Proof.
  split; [split; [intros; exact I|split; [intros; exact I|split; [exact bs_le_refl|exact bs_le_trans]]]|].
  split; [intros o1 o2 E; cbn in E; subst; reflexivity|].
  split; [|split].
  - intros [] [] [e x] [e' x'] _ I D. cbn in *.
    destruct I as [[F [z Ez]]|E]; [|injection E as <- <-; reflexivity].
    cbn in F, Ez. subst e x'. unfold h1_read in *. cbn [fst snd] in *.
    destruct (spec p x) as [r rest c|s|] eqn:S.
    + rewrite (spec_prefix_accept _ _ _ _ _ _ S). reflexivity.
    + rewrite (spec_prefix_reject _ _ _ _ S). reflexivity.
    + discriminate D.
  - intros [] [] x _ _. reflexivity.
  - intros [] [e x] En. cbn in *. subst e. unfold h1_read. cbn [fst snd].
    destruct (spec p x); discriminate.
Qed.

(** ** HTTP/2 response streams and gRPC calls ([Grpc])

    The input is the stream's events; it has ended once an event ends it
    (END_STREAM or RST_STREAM, [Grpc.ev_ends]).  [Stable] is
    [Grpc.h2_resp_from_final] / [Grpc.grpc_final_is_final], [EndProgress]
    is [Grpc.grpc_pending_no_end]: real theorems of the layer. *)
Definition ev_le (a b : list gevent) : Prop := exists more, b = a ++ more.

Lemma ev_le_refl a : ev_le a a.
Proof. exists []. rewrite app_nil_r. reflexivity. Qed.

Lemma ev_le_trans a b c : ev_le a b -> ev_le b c -> ev_le a c.
Proof. intros [u ->] [v ->]. exists (u ++ v). symmetry. apply app_assoc. Qed.

Definition ev_ended (evs : list gevent) : bool := existsb ev_ends evs.

Definition h2r_state (o : h2rs) : ostate := match o with HrOpen => WaitSelf | _ => Decided end.

Definition h2r_reader (p : mprofile) : reader :=
  mkReader unit (list gevent) h2rs h2rs (fun _ _ => True) ev_le ev_ended
           (fun _ evs => h2_resp_stream p evs) h2r_state (fun o => o).

Lemma ev_ended_open (P : gevent -> bool) evs :
  (forall ev, In ev evs -> P ev = false) -> existsb P evs = false.
Proof.
  induction evs as [|ev evs IH]; intros H; [reflexivity|]. cbn.
  rewrite (H ev (or_introl eq_refl)). apply IH. intros e I. exact (H e (or_intror I)).
Qed.

Theorem h2r_well_behaved p : WellBehaved (h2r_reader p).
Proof.
  split; [split; [intros; exact I|split; [intros; exact I|split; [exact ev_le_refl|exact ev_le_trans]]]|].
  split; [intros o1 o2 E; cbn in E; subst; reflexivity|].
  split; [|split].
  - intros [] [] evs evs' _ [more ->] D. cbn in *. unfold h2_resp_stream in *.
    apply h2_resp_from_final. intros E. rewrite E in D. discriminate.
  - intros [] [] x _ _. reflexivity.
  - intros [] evs En O. cbn in *.
    destruct (h2_resp_stream p evs) eqn:E; try discriminate O.
    pose proof (h2_resp_from_open _ _ _ E) as N.
    unfold ev_ended in En. rewrite (ev_ended_open _ _ N) in En. discriminate.
Qed.

Definition grpc_state (o : gout) : ostate := match o with GPending => WaitSelf | _ => Decided end.

Definition grpc_reader (p : mprofile) (lim : nat -> bool) : reader :=
  mkReader unit (list gevent) gout gout (fun _ _ => True) ev_le ev_ended
           (fun _ evs => grpc_client p lim evs) grpc_state (fun o => o).

Theorem grpc_well_behaved p lim : WellBehaved (grpc_reader p lim).
Proof.
  split; [split; [intros; exact I|split; [intros; exact I|split; [exact ev_le_refl|exact ev_le_trans]]]|].
  split; [intros o1 o2 E; cbn in E; subst; reflexivity|].
  split; [|split].
  - intros [] [] evs evs' _ [more ->] D. cbn in *.
    apply grpc_final_is_final. intros E. rewrite E in D. discriminate.
  - intros [] [] x _ _. reflexivity.
  - intros [] evs En O. cbn in *.
    destruct (grpc_client p lim evs) eqn:E; try discriminate O.
    pose proof (grpc_pending_no_end _ _ _ E) as N.
    unfold ev_ended in En. rewrite (ev_ended_open _ _ N) in En. discriminate.
Qed.

(** ** HTTP/3 request streams over a QPACK decoder connection

    The environment is the decoder connection of [QpackH3]; it advances by
    any run of connection events.  [OtherStable] is
    [QpackH3.h3_qpack_final_stable] (whose premise, [dec_later], is
    [QpackH3.qc_dec_later]); [EndProgress] is [H3Msg.h3_q_progress].
    [Stable] needs, besides those, that a stream that has not ended is
    decided only by a frame-layer error, and that this error stays
    ([H3Wire.h3_front_err_app]). *)
Definition h3_state (o : h3out) : ostate :=
  match o with OWait => WaitSelf | OBlocked => WaitOther | _ => Decided end.

Section H3Q.
  Variables (reject : nat -> bool) (mp : mprofile) (qpf : qprofile)
            (sget : nat -> option field) (promised : nat) (bind : bytes -> nat).

  Definition qc_le (c c' : qconn) : Prop := exists evs, qc_run qpf sget promised c evs = Some c'.

  Definition h3q_reader : reader :=
    mkReader qconn (bool * bytes) h3out h3out qc_le bs_le fst
             (fun c i => h3_outcome_q reject (dq_conn bind c) mp (fst i) (snd i))
             h3_state (fun o => o).

  Lemma h3_assemble_open_cases fs : h3_assemble false fs = NErr \/ h3_assemble false fs = NOpen.
  Proof.
    induction fs as [|f fs IH]; cbn [h3_assemble]; [right; reflexivity|].
    destruct (Nat.eqb (h3_type f) H3_HEADERS).
    - destruct (h3_tail (h3_payload f) [] fs) as [[m|] b]; [right|left]; reflexivity.
    - destruct (Nat.eqb (h3_type f) H3_DATA); [left; reflexivity|exact IH].
  Qed.

  Lemma h3_front_open_cases x : h3_front reject false x = NErr \/ h3_front reject false x = NOpen.
  Proof.
    unfold h3_front. destruct (h3_frames reject x); [apply h3_assemble_open_cases|left; reflexivity|].
    destruct (h3_assemble false (h3_done reject x)); try (left; reflexivity); right; reflexivity.
  Qed.

  (** Before the end, the only decision is a frame-layer error, and it
      does not depend on the decoder. *)
  Lemma h3_open_decided dq x :
    h3_state (h3_outcome_q reject dq mp false x) = Decided ->
    h3_front reject false x = NErr.
  Proof.
    unfold h3_outcome_q. destruct (h3_front_open_cases x) as [E|E]; rewrite E; [reflexivity|].
    discriminate.
  Qed.

  Theorem h3q_well_behaved : WellBehaved h3q_reader.
  Proof.
    split.
    { split; [intros c; exists []; reflexivity|]. split.
      - intros c1 c2 c3 [e1 E1] [e2 E2]. exists (e1 ++ e2). rewrite qc_run_app, E1. exact E2.
      - split; [exact bs_le_refl|exact bs_le_trans]. }
    split; [intros o1 o2 E; cbn in E; subst; reflexivity|].
    split; [|split].
    - intros c c' [e x] [e' x'] [evs R] I D. cbn [r_read r_view r_state h3q_reader fst snd] in *.
      destruct I as [[F [z Ez]]|E].
      + cbn [fst snd] in F, Ez. subst e x'.
        pose proof (h3_open_decided _ _ D) as N.
        unfold h3_outcome_q. rewrite N, (h3_front_err_app _ _ _ z e' N). reflexivity.
      + injection E as <- <-.
        apply (h3_qpack_final_stable reject mp qpf sget promised bind c evs c' e x R).
        intros B. rewrite B in D. discriminate.
    - intros c c' [e x] [evs R] N. cbn in *.
      apply (h3_qpack_final_stable reject mp qpf sget promised bind c evs c' e x R).
      intros B. rewrite B in N. apply N. reflexivity.
    - intros c [e x] En W. cbn in En, W. subst e.
      destruct (h3_outcome_q reject (dq_conn bind c) mp true x) eqn:E; try discriminate W.
      exact (h3_q_progress _ _ _ _ E).
  Qed.

  (** The wait for another stream ends: [QpackH3.h3_qpack_decides] in the
      vocabulary of this file. *)
  Theorem h3q_other_resolves t evs1 c1 evs2 c2 k x :
    qc_run qpf sget promised (qc0 t) evs1 = Some c1 ->
    qc_run qpf sget promised c1 evs2 = Some c2 ->
    of_stream k (arrivals (qevs_of evs2)) = [] ->
    (forall s, In s (of_stream k (qs_pend (qc_sch c1))) -> qp_ric s <= dq_inserted (qc_tbl c2)) ->
    (forall m, h3_front reject true x = NOk m ->
       let tags := map qp_tag (of_stream k (arrivals (qevs_of evs1))) in
       bound_to bind tags (n_header m) /\ forall tr, n_trailer m = Some tr -> bound_to bind tags tr) ->
    r_state h3q_reader (r_read h3q_reader c2 (true, x)) = Decided.
  Proof.
    intros R1 R2 N A B.
    destruct (h3_qpack_decides reject mp qpf sget promised bind t evs1 c1 evs2 c2 k x R1 R2 N A B)
      as [W1 W2].
    cbn. destruct (h3_outcome_q reject (dq_conn bind c2) mp true x);
      try reflexivity; exfalso; [apply W1|apply W2]; reflexivity.
  Qed.
End H3Q.

(** Every layer, in one statement. *)
Theorem all_layers_well_behaved p mp lim reject qmp qpf sget promised bind :
  WellBehaved (h1_reader p) /\ WellBehaved (h2r_reader mp) /\ WellBehaved (grpc_reader mp lim)
  /\ WellBehaved (h3q_reader reject qmp qpf sget promised bind).
Proof.
  split; [apply h1_well_behaved|]. split; [apply h2r_well_behaved|].
  split; [apply grpc_well_behaved|apply h3q_well_behaved].
Qed.
