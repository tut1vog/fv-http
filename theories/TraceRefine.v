(** * U5: trace refinement of back-end readers

    [ProfileRefine.RefinesBy] compares two readers on a whole input, with
    the close flag forgotten ([ProfileRefine.open_mr]).  [CompTrace] runs
    a reader inside a system of events -- writes, aborts, deliveries,
    reads, closes -- where the close flag decides whether the back end
    reads on.  This file compares the two systems:

      Traces(concrete reader) ⊆ Traces(abstract reader)

    up to the observation map [S] on committed requests and a relabelling
    of the back end's own read events.

    - [RefinesClose S mr' mr]: where [mr'] accepts, [mr] accepts with the
      same remainder, the requests related by [S], and if [mr] closes,
      [mr'] closes too.  The concrete back end may close more often
      (closing is always allowed, [CompTrace.SBClose]) but never reads on
      where the abstract one stops.  Rejections and waits of [mr'] are
      unconstrained.
    - [trace_refines]: every run of the concrete system from [init] is
      matched by a run of the abstract system ending in a related state
      ([StRel]: same front-end side, same delivery, same position and
      close state, committed lists related by [S] position by position);
      the event list is the concrete one with each read relabelled
      ([TrMap]): a wait is dropped, a rejection becomes a close, a
      closing accept becomes an accept followed by a close.  Writes,
      aborts and deliveries are kept as they are.
    - [trace_safety_preservation]: the trace invariant of the abstract
      system ([CompTrace.Inv] with [R]) holds of every reachable state of
      the concrete system with [S;R]: the request prefix at every moment
      of every interleaving, the boundary invariant and the abort rule.
    - [close_matters]: [RefinesBy] alone (the close flag forgotten) does
      not give trace refinement: a concrete reader that reads on where
      the abstract one closes takes a request the abstract system never
      commits.
    - Profiles ([profile_trace_refines]): for [profile_le p q], the
      system with RFC profile [p]'s reader, close flag included
      ([Stream.spec_mr p]), refines the system with [q]'s reader that never
      closes ([ProfileRefine.open_mr q]).  So a stricter profile's traces
      are traces of the laxer profile's open reader, and any trace
      property proved for the latter holds for the former up to
      [req_sim] ([profile_trace_safe]).
    - Both close flags kept ([profile_trace_refines_close]): the parser's
      close flag is a function of the request read
      ([CloseExec.close_of]), so for [profile_le p q] the system with
      [Stream.spec_mr p] refines the system with [Stream.spec_mr q], each
      closing as its parser says ([h1_profile_trace_safe_close]). *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun Prefix ReqFwd CompSpec CompStream CompRefine CompTrace ProfileRefine CloseExec.
From FvHttp Require Stream.
Import ListNotations.

Local Arguments s_fwd {A W Q'} _.
Local Arguments s_tail {A W Q'} _.
Local Arguments s_fclosed {A W Q'} _.
Local Arguments s_dlv {A W Q'} _.
Local Arguments s_got {A W Q'} _.
Local Arguments s_pos {A W Q'} _.
Local Arguments s_bclosed {A W Q'} _.
Local Arguments EWrite {W} _.
Local Arguments EAbort {W} _ _.
Local Arguments EDeliver {W} _.
Local Arguments ERead {W}.
Local Arguments EBClose {W}.

Section TR.
  Variables (A W Q1 Q2 : Type).
  Variable wbytes : W -> list A.
  Variable P : W -> Prop.
  Variable S : Q1 -> Q2 -> Prop.
  Variables (mr1 : mreader Q1 A) (mr2 : mreader Q2 A).

  Definition RefinesClose : Prop :=
    forall x q1 r c1, mr1 x = MAcc q1 r c1 ->
      exists q2 c2, mr2 x = MAcc q2 r c2 /\ S q1 q2 /\ (c2 = true -> c1 = true).

  Definition StRel (s1 : st A W Q1) (s2 : st A W Q2) : Prop :=
    s_fwd s1 = s_fwd s2 /\ s_tail s1 = s_tail s2 /\ s_fclosed s1 = s_fclosed s2 /\
    s_dlv s1 = s_dlv s2 /\ Forall2 S (s_got s1) (s_got s2) /\ s_pos s1 = s_pos s2 /\
    s_bclosed s1 = s_bclosed s2.

  (** Runs with their event lists. *)
  Inductive Run {Q'} (mr : mreader Q' A) : st A W Q' -> list (ev W) -> st A W Q' -> Prop :=
  | RNil s : Run mr s [] s
  | RCons s e s' evs s'' : Step A W Q' wbytes P mr s e s' -> Run mr s' evs s'' -> Run mr s (e :: evs) s''.

  Lemma run_app {Q'} (mr : mreader Q' A) s evs1 s1 evs2 s2 :
    Run mr s evs1 s1 -> Run mr s1 evs2 s2 -> Run mr s (evs1 ++ evs2) s2.
  Proof. induction 1 as [|s0 e s' evs s'' St _ IH]; intros Hr; cbn; [exact Hr|]. econstructor; [exact St|exact (IH Hr)]. Qed.

  Lemma run_snoc {Q'} (mr : mreader Q' A) s evs s1 e s2 :
    Run mr s evs s1 -> Step A W Q' wbytes P mr s1 e s2 -> Run mr s (evs ++ [e]) s2.
  Proof. intros R St. apply (run_app _ _ _ _ _ _ R). econstructor; [exact St|constructor]. Qed.

  Lemma run_reach {Q'} (mr : mreader Q' A) evs s : Run mr (init A W Q') evs s -> Reach A W Q' wbytes P mr s.
  Proof.
    intros R. assert (G : forall t0 l t, Run mr t0 l t -> Reach A W Q' wbytes P mr t0 -> Reach A W Q' wbytes P mr t).
    { clear. induction 1 as [|t0 e t' l t'' St _ IH]; intros H; [exact H|]. apply IH. econstructor; eauto. }
    exact (G _ _ _ R (RInit _ _ _ _ _ _)).
  Qed.

  Lemma reach_run {Q'} (mr : mreader Q' A) s : Reach A W Q' wbytes P mr s -> exists evs, Run mr (init A W Q') evs s.
  Proof.
    induction 1 as [|s e s' _ [evs IH] St]; [exists []; constructor|].
    exists (evs ++ [e]). exact (run_snoc _ _ _ _ _ _ IH St).
  Qed.

  (** The relabelling of one concrete event into abstract events. *)
  Inductive EvMap : ev W -> list (ev W) -> Prop :=
  | MWrite w : EvMap (EWrite w) [EWrite w]
  | MAbort w k : EvMap (EAbort w k) [EAbort w k]
  | MDeliver d : EvMap (EDeliver d) [EDeliver d]
  | MBClose : EvMap EBClose [EBClose]
  | MRead : EvMap ERead [ERead]
  | MReadClose : EvMap ERead [ERead; EBClose]
  | MRejClose : EvMap ERead [EBClose]
  | MWait : EvMap ERead [].

  Inductive TrMap : list (ev W) -> list (ev W) -> Prop :=
  | TNil : TrMap [] []
  | TSnoc evs evs2 e es : TrMap evs evs2 -> EvMap e es -> TrMap (evs ++ [e]) (evs2 ++ es).

  Lemma avail_rel s1 s2 : StRel s1 s2 -> avail A W Q1 wbytes s1 = avail A W Q2 wbytes s2.
  Proof.
    intros (F & T & _ & D & _ & Po & _). unfold avail, wire. rewrite F, T, D, Po. reflexivity.
  Qed.

  Hypothesis Href : RefinesClose.

  Lemma step_sim s1 e s1' s2 :
    Step A W Q1 wbytes P mr1 s1 e s1' -> StRel s1 s2 ->
    exists es s2', EvMap e es /\ Run mr2 s2 es s2' /\ StRel s1' s2'.
  Proof.
    intros Hst Rl. pose proof (avail_rel _ _ Rl) as Av.
    destruct s1 as [f1 t1 fc1 d1 g1 p1 b1], s2 as [f2 t2 fc2 d2 g2 p2 b2].
    destruct Rl as (F & T & Fc & D & G & Po & Bc); cbn in F, T, Fc, D, G, Po, Bc. subst f2 t2 fc2 d2 p2 b2.
    set (s2 := St A W Q2 f1 t1 fc1 d1 g2 p1 b1) in *.
    inversion Hst as [s w Hp Hf| s w k Hp Hf Hk| s d H1 H2| s q r c Hb Hm| s Hb Hm| s| s Hb Hm]; subst.
    - eexists _, _. split; [constructor|]. split.
      + econstructor; [|constructor]. apply (SWrite A W Q2 wbytes P mr2 s2 w Hp Hf).
      + repeat split; cbn; auto.
    - eexists _, _. split; [constructor|]. split.
      + econstructor; [|constructor]. apply (SAbort A W Q2 wbytes P mr2 s2 w k Hp Hf Hk).
      + repeat split; cbn; auto.
    - eexists _, _. split; [constructor|]. split.
      + econstructor; [|constructor]. apply (SDeliver A W Q2 wbytes P mr2 s2 d H1 H2).
      + repeat split; cbn; auto.
    - rewrite Av in Hm. destruct (Href _ _ _ _ Hm) as (q2 & c2 & Hm2 & Hs & Hc).
      pose proof (SReadAcc A W Q2 wbytes P mr2 s2 q2 r c2 Hb Hm2) as Acc.
      destruct (Bool.bool_dec c2 c) as [<-|Ne].
      + eexists _, _. split; [apply MRead|]. split; [econstructor; [exact Acc|constructor]|].
        repeat split; cbn; auto; try solve [apply Forall2_app; [exact G|constructor; [exact Hs|constructor]]]; rewrite ?Av; reflexivity.
      + assert (c2 = false /\ c = true) as [-> ->]
          by (destruct c2, c; try (exfalso; apply Ne; reflexivity); try (specialize (Hc eq_refl); discriminate); auto).
        eexists _, _. split; [apply MReadClose|]. split.
        * econstructor; [exact Acc|]. econstructor; [apply SBClose|constructor].
        * repeat split; cbn; auto; try solve [apply Forall2_app; [exact G|constructor; [exact Hs|constructor]]]; rewrite ?Av; reflexivity.
    - eexists _, _. split; [apply MRejClose|]. split; [econstructor; [apply SBClose|constructor]|].
      repeat split; cbn; auto.
    - eexists _, _. split; [apply MBClose|]. split; [econstructor; [apply SBClose|constructor]|].
      repeat split; cbn; auto.
    - eexists _, _. split; [apply MWait|]. split; [constructor|]. repeat split; cbn; auto.
  Qed.

  (** By induction on the run itself, so that the event list is the given one. *)
  Theorem trace_refines evs1 s1 :
    Run mr1 (init A W Q1) evs1 s1 ->
    exists evs2 s2, Run mr2 (init A W Q2) evs2 s2 /\ TrMap evs1 evs2 /\ StRel s1 s2.
  Proof.
    assert (G : forall s0 evs s1, Run mr1 s0 evs s1 -> forall pre pre2 t2,
              Run mr1 (init A W Q1) pre s0 -> Run mr2 (init A W Q2) pre2 t2 -> TrMap pre pre2 -> StRel s0 t2 ->
              exists evs2 s2, Run mr2 (init A W Q2) evs2 s2 /\ TrMap (pre ++ evs) evs2 /\ StRel s1 s2).
    { induction 1 as [s|s e s' evs s'' St _ IH]; intros pre pre2 t2 R1 R2 Tm Rl.
      - exists pre2, t2. rewrite app_nil_r. auto.
      - destruct (step_sim _ _ _ _ St Rl) as (es & t2' & Em & R2' & Rl').
        replace (pre ++ e :: evs) with ((pre ++ [e]) ++ evs) by (rewrite <- app_assoc; reflexivity).
        apply (IH (pre ++ [e]) (pre2 ++ es) t2'); [exact (run_snoc _ _ _ _ _ _ R1 St)|exact (run_app _ _ _ _ _ _ R2 R2')|
                                                  constructor; assumption|exact Rl']. }
    intros R. apply (G _ _ _ R [] [] (init A W Q2)); [constructor|constructor|constructor|].
    repeat split; constructor.
  Qed.

  Corollary reach_refines s1 : Reach A W Q1 wbytes P mr1 s1 -> exists s2, Reach A W Q2 wbytes P mr2 s2 /\ StRel s1 s2.
  Proof.
    intros Re. destruct (reach_run _ _ Re) as [evs R]. destruct (trace_refines _ _ R) as (evs2 & s2 & R2 & _ & Rl).
    exists s2. split; [exact (run_reach _ _ _ R2)|exact Rl].
  Qed.

  (** Safety preservation over traces. *)
  Theorem trace_safety_preservation {Q} (view : W -> Q) (R : Q2 -> Q -> Prop) :
    faithful_tr wbytes view R P mr2 -> accept_stable mr2 ->
    forall s1, Reach A W Q1 wbytes P mr1 s1 ->
      Inv A W Q Q1 wbytes view (fun a y => exists b, S a b /\ R b y) P s1.
  Proof.
    intros Hf Hs s1 Re. destruct (reach_refines _ Re) as (s2 & Re2 & Rl).
    destruct (trace_safe A W Q Q2 wbytes view R P mr2 Hf Hs s2 Re2) as (I1 & I2 & I3 & I4).
    destruct Rl as (F & T & Fc & D & G & Po & Bc).
    split; [rewrite F; exact I1|]. split.
    - pose proof (prefix_by_trans _ _ _ _ _ (ex_intro _ (length (s_got s2)) (conj (le_n _) (eq_ind_r (fun l => Forall2 S (s_got s1) l) G (firstn_all _)))) I2) as H.
      rewrite F. exact H.
    - split.
      + intros B. rewrite Po, (Forall2_length G), F. apply I3. congruence.
      + rewrite T, Fc. exact I4.
  Qed.
End TR.

(** ** The close flag matters

    Over [nat]: the abstract reader takes one request and closes; the
    concrete one takes the same request and reads on.  With the close
    flag forgotten ([forget_close], as [ProfileRefine.open_mr] does)
    [RefinesBy eq] holds, [RefinesClose] does not,
    and the concrete system reaches a state that commits two requests
    while every reachable abstract state commits at most one. *)
Definition one_close : mreader nat nat := fun x => match x with n :: y => MAcc n y true | [] => MMore end.
Definition one_open : mreader nat nat := fun x => match x with n :: y => MAcc n y false | [] => MMore end.

Definition forget_close {Q A} (mr : mreader Q A) : mreader Q A := fun x =>
  match mr x with MAcc q r _ => MAcc q r false | o => o end.

Theorem close_matters :
  RefinesBy eq (forget_close one_open) (forget_close one_close) /\
  ~ RefinesClose nat nat nat eq one_open one_close /\
  (exists s, Reach nat nat nat (fun w => [w]) (fun _ => True) one_open s /\ length (s_got s) = 2) /\
  (forall s, Reach nat nat nat (fun w => [w]) (fun _ => True) one_close s -> length (s_got s) <= 1).
Proof.
  split; [intros [|n y] q r c E; cbn in E; [discriminate|injection E as <- <- <-]; exists n; cbn; auto|].
  split; [intros H; destruct (H [0] 0 [] false eq_refl) as (q2 & c2 & E & _ & Hc); cbn in E;
          injection E as _ <-; discriminate (Hc eq_refl)|].
  split.
  - assert (R1 : Reach nat nat nat (fun w => [w]) (fun _ => True) one_open (St nat nat nat [0] [] false 0 [] 0 false))
      by (eapply RStep; [apply RInit|]; apply (SWrite nat nat nat _ _ _ (init nat nat nat) 0 I eq_refl)).
    assert (R2 : Reach nat nat nat (fun w => [w]) (fun _ => True) one_open (St nat nat nat [0; 0] [] false 0 [] 0 false))
      by (eapply RStep; [exact R1|]; apply (SWrite nat nat nat _ _ _ (St nat nat nat [0] [] false 0 [] 0 false) 0 I eq_refl)).
    assert (R3 : Reach nat nat nat (fun w => [w]) (fun _ => True) one_open (St nat nat nat [0; 0] [] false 2 [] 0 false))
      by (eapply RStep; [exact R2|]; apply (SDeliver nat nat nat _ _ _ (St nat nat nat [0; 0] [] false 0 [] 0 false) 2); cbn; lia).
    assert (R4 : Reach nat nat nat (fun w => [w]) (fun _ => True) one_open (St nat nat nat [0; 0] [] false 2 [0] 1 false))
      by (eapply RStep; [exact R3|]; exact (SReadAcc nat nat nat _ _ _ (St nat nat nat [0; 0] [] false 2 [] 0 false) 0 [0] false eq_refl eq_refl)).
    eexists. split; [eapply RStep; [exact R4|]; exact (SReadAcc nat nat nat _ _ _ (St nat nat nat [0; 0] [] false 2 [0] 1 false) 0 [] false eq_refl eq_refl)|reflexivity].
  - intros s Re. induction Re as [|s e s' Re IH St]; [cbn; lia|].
    assert (Bc : forall s, Reach nat nat nat (fun w => [w]) (fun _ => True) one_close s ->
                 s_got s <> [] -> s_bclosed s = true).
    { intros t Rt. induction Rt as [|t e' t' Rt IHt St']; [cbn; congruence|].
      inversion St'; subst; cbn in *; auto.
      - intros _. destruct (avail nat nat nat _ t) as [|n y]; cbn in *; [discriminate|congruence]. }
    inversion St; subst; cbn in *; try lia.
    destruct (s_got s) eqn:G; [cbn; lia|].
    exfalso. rewrite (Bc s Re ltac:(rewrite G; discriminate)) in H. discriminate H.
Qed.

(** ** RFC profiles

    [Stream.spec_mr p]: the reader of profile [p] with its close flag. *)
Theorem profile_trace_refines p q : profile_le p q -> RefinesClose byte request request req_sim (Stream.spec_mr p) (open_mr q).
Proof.
  intros Hle x r0 rest c E. unfold Stream.spec_mr in E.
  destruct (spec p x) as [r1 rest1 c1| |] eqn:Ep; try discriminate E. injection E as <- <- <-.
  destruct (stricter_close p q x r1 rest1 c1 Hle Ep) as (r' & c' & Eq & Hs).
  exists r', false. unfold open_mr. rewrite Eq. split; [reflexivity|]. split; [exact Hs|discriminate].
Qed.

(** A trace property of the laxer profile's open reader holds of the
    stricter profile's reader, close flag included, up to [req_sim]. *)
Corollary profile_trace_safe {W Q} p q (wbytes : W -> bytes) (view : W -> Q) (R : request -> Q -> Prop) (P : W -> Prop) :
  profile_le p q ->
  faithful_tr wbytes view R P (open_mr q) -> accept_stable (open_mr q) ->
  forall s, Reach byte W request wbytes P (Stream.spec_mr p) s ->
    Inv byte W Q request wbytes view (fun a y => exists b, req_sim a b /\ R b y) P s.
Proof.
  intros Hle Hf Hs. apply (trace_safety_preservation byte W request request wbytes P req_sim (Stream.spec_mr p) (open_mr q)).
  - exact (profile_trace_refines p q Hle).
  - exact Hf.
  - exact Hs.
Qed.

(** The open reader of any profile is a trace reader for the forwarded
    writes [qw_ok]: it takes the written method, target and content and
    stops at the end of the write, and it is stable. *)
Definition mtb (r : request) : bytes * bytes * bytes := (req_method r, req_target r, req_body r).

Lemma open_faithful q : faithful_tr qw_bytes qw_view (fun r v => mtb r = v) qw_ok (open_mr q).
Proof.
  destruct (faithful_spec q) as [Hn Hf]. split.
  - intros v r c E. unfold open_mr in E. unfold be_spec in Hn. destruct (spec q []); discriminate.
  - intros w y v r c Hw E. specialize (Hf w y Hw). unfold open_mr in E. unfold be_spec in Hf.
    destruct (spec q (qw_bytes w ++ y)) as [rq rest c0| |]; try discriminate E.
    injection E as <- <- _. destruct Hf as (Hm & Ht & Hb & ->). unfold mtb, qw_view. rewrite Hm, Ht, Hb. auto.
Qed.

Lemma open_stable q : accept_stable (open_mr q).
Proof.
  intros x z v r c E. unfold open_mr in *.
  destruct (spec q x) as [rq rest c0| |] eqn:Sx; try discriminate E.
  rewrite (spec_prefix_accept _ _ _ _ _ _ Sx). injection E as <- <- <-. reflexivity.
Qed.

(** For forwarded writes: the back end at any profile [p] below [q]
    (close flag included) keeps, at every moment of every interleaving,
    the request prefix up to [req_sim] then method/target/content, and
    the boundary invariant. *)
Corollary h1_profile_trace_safe p q s :
  profile_le p q -> Reach byte qwrite request qw_bytes qw_ok (Stream.spec_mr p) s ->
  Inv byte qwrite (bytes * bytes * bytes) request qw_bytes qw_view
      (fun a v => exists b, req_sim a b /\ mtb b = v) qw_ok s.
Proof.
  intros Hle. exact (profile_trace_safe p q qw_bytes qw_view _ qw_ok Hle (open_faithful q) (open_stable q) s).
Qed.

(** ** Both close flags kept

    [CloseExec.stricter_refines_close]: the parser's close flag is a
    function of the request read ([CloseExec.close_of]), so for
    [profile_le p q] the readers of [p] and [q], each with its own close
    flag, give equal flags.  [RefinesBy] (flags equal) implies
    [RefinesClose]; the traces of profile [p]'s back end are traces of
    profile [q]'s back end, both closing as their parsers say. *)
Lemma refines_by_close {A Q1 Q2} (S : Q1 -> Q2 -> Prop) (mr1 : mreader Q1 A) (mr2 : mreader Q2 A) :
  RefinesBy S mr1 mr2 -> RefinesClose A Q1 Q2 S mr1 mr2.
Proof.
  intros H x q1 r c1 E. destruct (H x q1 r c1 E) as (q2 & E2 & Hs). exists q2, c1. auto.
Qed.

Theorem profile_trace_refines_close p q :
  profile_le p q -> RefinesClose byte request request req_sim (Stream.spec_mr p) (Stream.spec_mr q).
Proof. intros Hle. apply refines_by_close, stricter_refines_close, Hle. Qed.

Corollary profile_trace_safe_close {W Q} p q (wbytes : W -> bytes) (view : W -> Q) (R : request -> Q -> Prop) (P : W -> Prop) :
  profile_le p q ->
  faithful_tr wbytes view R P (Stream.spec_mr q) -> accept_stable (Stream.spec_mr q) ->
  forall s, Reach byte W request wbytes P (Stream.spec_mr p) s ->
    Inv byte W Q request wbytes view (fun a y => exists b, req_sim a b /\ R b y) P s.
Proof.
  intros Hle Hf Hs. apply (trace_safety_preservation byte W request request wbytes P req_sim (Stream.spec_mr p) (Stream.spec_mr q)).
  - exact (profile_trace_refines_close p q Hle).
  - exact Hf.
  - exact Hs.
Qed.

Lemma close_faithful q : faithful_tr qw_bytes qw_view (fun r v => mtb r = v) qw_ok (Stream.spec_mr q).
Proof.
  destruct (faithful_spec q) as [Hn Hf]. split.
  - intros v r c E. unfold Stream.spec_mr in E. unfold be_spec in Hn. destruct (spec q []); discriminate.
  - intros w y v r c Hw E. specialize (Hf w y Hw). unfold Stream.spec_mr in E. unfold be_spec in Hf.
    destruct (spec q (qw_bytes w ++ y)) as [rq rest c0| |]; try discriminate E.
    injection E as <- <- _. destruct Hf as (Hm & Ht & Hb & ->). unfold mtb, qw_view. rewrite Hm, Ht, Hb. auto.
Qed.

Lemma close_stable q : accept_stable (Stream.spec_mr q).
Proof.
  intros x z v r c E. unfold Stream.spec_mr in *.
  destruct (spec q x) as [rq rest c0| |] eqn:Sx; try discriminate E.
  rewrite (spec_prefix_accept _ _ _ _ _ _ Sx). injection E as <- <- <-. reflexivity.
Qed.

(** For forwarded writes, with both back ends closing as their parsers
    say. *)
Corollary h1_profile_trace_safe_close p q s :
  profile_le p q -> Reach byte qwrite request qw_bytes qw_ok (Stream.spec_mr p) s ->
  Inv byte qwrite (bytes * bytes * bytes) request qw_bytes qw_view
      (fun a v => exists b, req_sim a b /\ mtb b = v) qw_ok s.
Proof.
  intros Hle. exact (profile_trace_safe_close p q qw_bytes qw_view _ qw_ok Hle (close_faithful q) (close_stable q) s).
Qed.
