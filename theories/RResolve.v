(** * SD-II-R-IV: a connection-level 408 that resolves a pending request (R-III-7)

    [HFMultiEx.idle_crosses]: the server read nothing, wrote its own 408
    for the idle connection and ends; the client, with a GET in transit,
    takes the 408 as that GET's answer (RFC 9110 §15.5.9: it may repeat
    the request; RFC 9112 §9.5: the close can race a new request).
    [RHccI.HCCI] rejects it: the client files under request 0 a response
    whose source is the connection ([None]).  The review (2026-12-27)
    judged this a defect of the candidate, and fixed the exception's
    conditions:

    - (a) the server neither read nor was reading the request;
    - (b) nothing follows: the response is the last one the server wrote
      and the last one the client took;
    - (c) the client took exactly the instance the server wrote;
    - (d) the response's own meaning is connection-level termination with
      the request not complete: in this first version only a 408;
    - (e) the request is a legitimate pending position: the first one the
      server did not read, written by the client, with nothing else taken
      for it;
    - (f) the source stays connection-level: the server's record keeps
      [None]; only the client's resolution is set apart.

    So two relations are kept apart: what a response was generated for
    (the server's [ig]) and which pending request it resolves for the
    client (the last record of [ic]).  [HCCIR] is [HCCI], or [HCCI] of the
    observation without that last client record plus (a)–(f).  The
    observation does not include the transport close, so the run before
    the FIN ([idle_crosses]: [WLast], [EOpen]) and after it ([idle_shut]:
    [WShut], [EFin]) project to the same observation and get the same
    verdict. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHccI.
Import ListNotations.

Section Resolve.
  Context {V : Type} (ok : V -> V -> Prop).

  Definition strip (o : @iobs V) (c : list (nat * span)) : @iobs V := IObs (iw o) (ir o) (ip o) (ig o) c.

  (** The writer's last record resolves request [i] by the connection-level
      response [s]; [rst]: the statuses the writer parsed. *)
  Definition Resolves (o : @iobs V) (rst : list (span * nat)) (c : list (nat * span)) (i : nat) (s : span) : Prop :=
    (exists g, ig o = g ++ [(s, None)]) /\ ic o = c ++ [(i, s)] /\
    i = length (ir o) /\ ip o = None /\
    In (s, 408) rst /\
    (forall w, iw o = Some w -> i < length w) /\ recs_at c i = [].

  Definition HCCIR (o : @iobs V) (rst : list (span * nat)) : Prop :=
    HCCI ok o \/ exists c i s, Resolves o rst c i s /\ HCCI ok (strip o c).

  Definition RSafe o rst : Prop := ObsWF o /\ (exists w, iw o = Some w) /\ HCCIR o rst.
  Definition RViol o rst : Prop := ObsWF o /\ ~ HCCIR o rst.
  Definition RGap o rst : Prop := ObsWF o /\ iw o = None /\ HCCIR o rst.
  Definition RIll (o : @iobs V) : Prop := ~ ObsWF o.

  (** Without a connection-level response the exception never applies:
      every verdict of [HCCI] stands. *)
  Theorem hccir_no_conn o rst : (forall s, ~ In (s, None) (ig o)) -> HCCIR o rst <-> HCCI ok o.
  Proof.
    intros N. split; [|intros H; left; exact H].
    intros [H|(c & i & s & ((g & E) & _) & _)]; [exact H|].
    exfalso. apply (N s). rewrite E. apply in_or_app. right. left. reflexivity.
  Qed.

  Theorem rviol_of_iviol o rst : (forall s, ~ In (s, None) (ig o)) -> IViol ok o -> RViol o rst.
  Proof. intros N (W & Nh). split; [exact W|]. rewrite (hccir_no_conn o rst N). exact Nh. Qed.

  (** (d): only a 408 resolves. *)
  Theorem resolves_408 o rst c i s : Resolves o rst c i s -> (forall s' st, In (s', st) rst -> s' = s -> st <> 408) -> False.
  Proof. intros (_ & _ & _ & _ & R & _) N. exact (N s 408 R eq_refl eq_refl). Qed.

  (** (a): a request the server read is never resolved this way. *)
  Theorem resolves_unread o rst c i s : Resolves o rst c i s -> forall sp v, nth_error (ir o) i <> Some (sp, v).
  Proof. intros (_ & _ & -> & _) sp v E. assert (L : length (ir o) < length (ir o)) by (apply nth_error_Some; rewrite E; discriminate). lia. Qed.
End Resolve.

(** ** Controls (the review's six rows) *)
Section Controls.
  Definition w0 : list (span * unit) := [((0, 4), tt)].
  (** [idle_crosses] and [idle_shut]: the server read nothing; its 408
      occupies (0, 3); the client took exactly it for its GET. *)
  Definition oidle (c : list (nat * span)) : @iobs unit := IObs (Some w0) [] None [((0, 3), None)] c.
  Definition r408 : list (span * nat) := [((0, 3), 408)].
  Definition r200 : list (span * nat) := [((0, 3), 200)].

  Lemma oidle_wf c : (c = [] \/ c = [(0, (0, 3))] \/ c = [(0, (0, 2))] \/ c = [(0, (2, 3))]) -> ObsWF (oidle c).
  Proof.
    intros Hc. split; [intros w E; injection E as <-; split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]|].
    split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
    split; [split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]|].
    destruct Hc as [ -> | [ -> | [ -> | -> ]]]; (split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]).
  Qed.

  Lemma strip_hcci : HCCI (@eq unit) (strip (oidle [(0, (0, 3))]) []).
  Proof.
    exists [((0, 4), tt, [])]. split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|split].
    - split; [intros w E; injection E as <-; split; reflexivity|].
      split; [intros i N; exfalso; apply N; reflexivity|intros i k s []].
    - split; [intros j sp v N; destruct j; discriminate|].
      split; [intros sp E; discriminate E|intros [|[|j]]; reflexivity].
  Qed.

  Theorem idle_safe : RSafe eq (oidle [(0, (0, 3))]) r408 /\ ~ HCCI eq (oidle [(0, (0, 3))]).
  Proof.
    split.
    - split; [apply oidle_wf; tauto|split; [eexists; reflexivity|right]].
      exists [], 0, (0, 3). split; [|exact strip_hcci].
      split; [exists []; reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
      split; [left; reflexivity|split; [intros w E; injection E as <-; cbn; lia|reflexivity]].
    - intros (H & _ & (_ & Cw & _) & (_ & _ & Cr)).
      specialize (Cr 0). destruct (Cw 0 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  Qed.

  (** The exception needs all of (a)–(f): each row below breaks one. *)
  Lemma no_resolve_hcci (o : @iobs unit) (rst : list (span * nat)) :
    (forall c i s, ~ Resolves o rst c i s) -> ~ HCCI eq o -> ~ HCCIR eq o rst.
  Proof. intros N H [Hc|(c & i & s & R & _)]; [exact (H Hc)|exact (N c i s R)]. Qed.

  Lemma idle_not_hcci c s : c = [(0, s)] -> ~ HCCI (@eq unit) (oidle c).
  Proof.
    intros -> (H & _ & (_ & Cw & _) & (_ & _ & Cr)).
    specialize (Cr 0). destruct (Cw 0 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  Qed.

  Lemma app_single_inv {A} (l : list A) x y : [y] = l ++ [x] -> l = [] /\ x = y.
  Proof. intros E. destruct l as [|a l]; [injection E as ->; split; reflexivity|destruct l; discriminate E]. Qed.

  (** An ordinary 200 filed under a request the server never processed. *)
  Theorem v_200 : RViol eq (oidle [(0, (0, 3))]) r200.
  Proof.
    split; [apply oidle_wf; tauto|]. apply no_resolve_hcci; [|exact (idle_not_hcci _ _ eq_refl)].
    intros c i s (_ & _ & _ & _ & R & _). destruct R as [E|[]]. discriminate E.
  Qed.

  (** HS274: the client drops the 408's head and reads the rest as another
      response; and a client record whose interval is not the 408's. *)
  Theorem v_lax : RViol eq (oidle [(0, (2, 3))]) r408.
  Proof.
    split; [apply oidle_wf; tauto|]. apply no_resolve_hcci; [|exact (idle_not_hcci _ _ eq_refl)].
    intros c i s ((g & Eg) & Ec & _). cbn in Eg, Ec. apply app_single_inv in Eg as (_ & Eg). apply app_single_inv in Ec as (_ & Ec).
    injection Eg as Es. subst s. injection Ec as _ E. discriminate E.
  Qed.

  Theorem v_span : RViol eq (oidle [(0, (0, 2))]) r408.
  Proof.
    split; [apply oidle_wf; tauto|]. apply no_resolve_hcci; [|exact (idle_not_hcci _ _ eq_refl)].
    intros c i s ((g & Eg) & Ec & _). cbn in Eg, Ec. apply app_single_inv in Eg as (_ & Eg). apply app_single_inv in Ec as (_ & Ec).
    injection Eg as Es. subst s. injection Ec as _ E. discriminate E.
  Qed.

  (** (a): the server had read the GET when it wrote the connection's 408. *)
  Definition oread : @iobs unit := IObs (Some w0) w0 None [((4, 7), None)] [(0, (4, 7))].

  Theorem v_read : ~ HCCIR eq oread r408.
  Proof.
    apply no_resolve_hcci.
    - intros c i s (_ & Ec & Ei & _). cbn in Ei, Ec. subst i.
      apply app_single_inv in Ec as (_ & E). discriminate E.
    - intros (H & _ & (_ & Cw & _) & (_ & _ & Cr)).
      specialize (Cr 0). destruct (Cw 0 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  Qed.
End Controls.

(** A known cross-request mismatch has no connection-level response, so
    its violation stands ([hccir_no_conn], [rviol_of_iviol]): for
    instance [RHccIEx.v_merged]. *)
