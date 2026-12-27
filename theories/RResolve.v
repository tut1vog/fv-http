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
      response [s].  [rend]: the server decided to end the connection (in
      HF, [Halted] with [WLast] once [Idled] is logged); the FIN need not
      have arrived.  F172: every earlier request was answered and the
      writer took all of its responses, so the exception cannot hide a
      pending request of a pipeline. *)
  Definition Resolves0 (o : @iobs V) (rend : bool) (c : list (nat * span)) (i : nat) (s : span) : Prop :=
    rend = true /\ (exists g, ig o = g ++ [(s, None)]) /\ ic o = c ++ [(i, s)] /\
    i = length (ir o) /\ ip o = None /\
    (forall w, iw o = Some w -> i < length w) /\ recs_at c i = [] /\
    (forall j, j < i -> inst_at (ig o) j <> [] /\ recs_at c j = inst_at (ig o) j).

  (** The statuses the writer parsed: [StatOK] says no other status is
      recorded for [s] (an unknown status is allowed), [In (s, 408)] that
      the 408 is known. *)
  Definition StatOK (rst : list (span * nat)) (s : span) : Prop := forall st, In (s, st) rst -> st = 408.

  (** F175: every earlier request must have its final response (RFC 9112
      §9.2: a response belongs to the first request still without a final
      response).  [FinalOK]: no earlier request's last response is known
      to be interim (an unknown status is allowed); [FinalKnown]: each
      one's last response has a known status, which is then final. *)
  Definition lastr (l : list span) : option span := match rev l with s :: _ => Some s | [] => None end.
  Definition FinalOK (c : list (nat * span)) (i : nat) (rst : list (span * nat)) : Prop :=
    forall j s st, j < i -> lastr (recs_at c j) = Some s -> In (s, st) rst -> 200 <= st.
  Definition FinalKnown (c : list (nat * span)) (i : nat) (rst : list (span * nat)) : Prop :=
    FinalOK c i rst /\ forall j, j < i -> exists s st, lastr (recs_at c j) = Some s /\ In (s, st) rst.

  Definition HCCIR (o : @iobs V) (rend : bool) (rst : list (span * nat)) : Prop :=
    HCCI ok o \/ exists c i s, Resolves0 o rend c i s /\ HCCI ok (strip o c) /\ StatOK rst s /\ In (s, 408) rst /\ FinalKnown c i rst.
  Definition HCCIRw (o : @iobs V) (rend : bool) (rst : list (span * nat)) : Prop :=
    HCCI ok o \/ exists c i s, Resolves0 o rend c i s /\ HCCI ok (strip o c) /\ StatOK rst s /\ FinalOK c i rst.

  Definition WFR (o : @iobs V) (rst : list (span * nat)) : Prop :=
    ObsWF o /\ forall x s1 s2, In (x, s1) rst -> In (x, s2) rst -> s1 = s2.

  Definition RSafe o rend rst : Prop := WFR o rst /\ (exists w, iw o = Some w) /\ HCCIR o rend rst.
  Definition RViol o rend rst : Prop := WFR o rst /\ ~ HCCIRw o rend rst.
  Definition RGap o rend rst : Prop := WFR o rst /\ ~ ((exists w, iw o = Some w) /\ HCCIR o rend rst) /\ HCCIRw o rend rst.
  Definition RIll o rst : Prop := ~ WFR o rst.

  Lemma hccir_w o rend rst : HCCIR o rend rst -> HCCIRw o rend rst.
  Proof. intros [H|(c & i & s & R & H & S & _ & F & _)]; [left; exact H|right; exists c, i, s; auto]. Qed.

  Theorem rverdicts_disjoint o rend rst :
    ~ (RSafe o rend rst /\ RViol o rend rst) /\ ~ (RSafe o rend rst /\ RGap o rend rst) /\
    ~ (RViol o rend rst /\ RGap o rend rst) /\ ~ (RIll o rst /\ (RSafe o rend rst \/ RViol o rend rst \/ RGap o rend rst)).
  Proof.
    split; [intros ((_ & _ & H) & (_ & N)); exact (N (hccir_w _ _ _ H))|].
    split; [intros ((_ & K & H) & (_ & N & _)); exact (N (conj K H))|].
    split; [intros ((_ & N) & (_ & _ & H)); exact (N H)|].
    intros (I & [(W & _)|[(W & _)|(W & _)]]); exact (I W).
  Qed.

  (** Without a connection-level response the exception never applies:
      every verdict of [HCCI] stands. *)
  Theorem hccir_no_conn o rend rst : (forall s, ~ In (s, None) (ig o)) ->
    (HCCIR o rend rst <-> HCCI ok o) /\ (HCCIRw o rend rst <-> HCCI ok o).
  Proof.
    intros N. assert (X : forall c i s, ~ Resolves0 o rend c i s).
    { intros c i s (_ & (g & E) & _). apply (N s). rewrite E. apply in_or_app. right. left. reflexivity. }
    split; (split; [intros [H|(c & i & s & R & _)]; [exact H|destruct (X c i s R)]|intros H; left; exact H]).
  Qed.

  Theorem rviol_of_iviol o rend rst : (forall s, ~ In (s, None) (ig o)) -> (forall x s1 s2, In (x, s1) rst -> In (x, s2) rst -> s1 = s2) ->
    IViol ok o -> RViol o rend rst.
  Proof. intros N F (W & Nh). split; [split; [exact W|exact F]|]. rewrite (proj2 (hccir_no_conn o rend rst N)). exact Nh. Qed.

  (** (a): a request the server read is never resolved this way. *)
  Theorem resolves_unread o rend c i s : Resolves0 o rend c i s -> forall sp v, nth_error (ir o) i <> Some (sp, v).
  Proof. intros (_ & _ & _ & -> & _) sp v E. assert (L : length (ir o) < length (ir o)) by (apply nth_error_Some; rewrite E; discriminate). lia. Qed.

  (** Termination: without the server's decision to end, no exception. *)
  Theorem resolves_ended o c i s : Resolves0 o false c i s -> False.
  Proof. intros (E & _). discriminate E. Qed.
End Resolve.

(** ** Controls *)
Section Controls.
  Definition w0 : list (span * unit) := [((0, 4), tt)].
  (** [idle_crosses] and [idle_shut], abstractly: the server read nothing;
      its 408 occupies (0, 3); the client took exactly it for its GET.
      The intervals are an abstract shape: the projection of the HF run
      itself is HS-V's (see [hs-v-rulings.md]). *)
  Definition oidle (c : list (nat * span)) : @iobs unit := IObs (Some w0) [] None [((0, 3), None)] c.
  Definition r408 : list (span * nat) := [((0, 3), 408)].
  Definition r200 : list (span * nat) := [((0, 3), 200)].
  Definition rboth : list (span * nat) := [((0, 3), 408); ((0, 3), 200)].

  Lemma fun_one (r : list (span * nat)) : (r = [] \/ exists x st, r = [(x, st)]) -> forall x s1 s2, In (x, s1) r -> In (x, s2) r -> s1 = s2.
  Proof. intros [->|(y & st & ->)] x s1 s2 I J; [destruct I|]. destruct I as [I|[]], J as [J|[]]. injection I as _ <-. injection J as _ <-. reflexivity. Qed.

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

  Lemma idle_res : Resolves0 (oidle [(0, (0, 3))]) true [] 0 (0, 3).
  Proof.
    split; [reflexivity|split; [exists []; reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
    split; [intros w E; injection E as <-; cbn; lia|split; [reflexivity|intros j L; lia]].
  Qed.

  Lemma idle_not_hcci c s : c = [(0, s)] -> ~ HCCI (@eq unit) (oidle c).
  Proof.
    intros -> (H & _ & (_ & Cw & _) & (_ & _ & Cr)).
    specialize (Cr 0). destruct (Cw 0 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  Qed.

  Theorem idle_safe : RSafe eq (oidle [(0, (0, 3))]) true r408 /\ ~ HCCI eq (oidle [(0, (0, 3))]).
  Proof.
    split; [|exact (idle_not_hcci _ _ eq_refl)].
    split; [split; [apply oidle_wf; tauto|apply fun_one; right; eexists _, _; reflexivity]|split; [eexists; reflexivity|right]].
    exists [], 0, (0, 3). split; [exact idle_res|split; [exact strip_hcci|split; [|split; [left; reflexivity|split; [intros ? ? ? L; lia|intros ? L; exfalso; lia]]]]].
    intros st [E|[]]. injection E as <-. reflexivity.
  Qed.

  Lemma no_resolve (o : @iobs unit) rend rst : (forall c i s, Resolves0 o rend c i s -> HCCI eq (strip o c) -> StatOK rst s -> FinalOK c i rst -> False) ->
    ~ HCCI eq o -> ~ HCCIRw eq o rend rst.
  Proof. intros N H [Hc|(c & i & s & R & Hs & S & F)]; [exact (H Hc)|exact (N c i s R Hs S F)]. Qed.

  Lemma app_single_inv {A} (l : list A) x y : [y] = l ++ [x] -> l = [] /\ x = y.
  Proof. intros E. destruct l as [|a l]; [injection E as ->; split; reflexivity|destruct l; discriminate E]. Qed.

  (** Status: an ordinary 200 is a violation; an unknown status, a gap;
      two statuses for one response, an ill-formed record. *)
  Theorem v_200 : RViol eq (oidle [(0, (0, 3))]) true r200.
  Proof.
    split; [split; [apply oidle_wf; tauto|apply fun_one; right; eexists _, _; reflexivity]|].
    apply no_resolve; [|exact (idle_not_hcci _ _ eq_refl)].
    intros c i s (_ & (g & Eg) & _) _ S _. cbn in Eg. apply app_single_inv in Eg as (_ & Eg). injection Eg as Es. subst s.
    specialize (S 200 (or_introl eq_refl)). discriminate S.
  Qed.

  Theorem g_status : RGap eq (oidle [(0, (0, 3))]) true [].
  Proof.
    split; [split; [apply oidle_wf; tauto|apply fun_one; left; reflexivity]|split].
    - intros (_ & [H|(c & i & s & _ & _ & _ & [] & _)]). exact (idle_not_hcci _ _ eq_refl H).
    - right. exists [], 0, (0, 3). split; [exact idle_res|split; [exact strip_hcci|split; [intros st []|intros ? ? ? L; lia]]].
  Qed.

  Theorem i_status : RIll (oidle [(0, (0, 3))]) rboth.
  Proof. intros (_ & F). specialize (F (0, 3) 408 200 (or_introl eq_refl) (or_intror (or_introl eq_refl))). discriminate F. Qed.

  (** Termination: the same records without the server's decision to end. *)
  Theorem v_not_ended : RViol eq (oidle [(0, (0, 3))]) false r408.
  Proof.
    split; [split; [apply oidle_wf; tauto|apply fun_one; right; eexists _, _; reflexivity]|].
    apply no_resolve; [|exact (idle_not_hcci _ _ eq_refl)]. intros c i s R _ _ _. exact (resolves_ended _ _ _ _ R).
  Qed.

  (** HS274: the client drops the 408's head and reads the rest as another
      response; and a client record whose interval is not the 408's. *)
  Theorem v_lax : RViol eq (oidle [(0, (2, 3))]) true r408.
  Proof.
    split; [split; [apply oidle_wf; tauto|apply fun_one; right; eexists _, _; reflexivity]|].
    apply no_resolve; [|exact (idle_not_hcci _ _ eq_refl)].
    intros c i s (_ & (g & Eg) & Ec & _) _ _ _. cbn in Eg, Ec. apply app_single_inv in Eg as (_ & Eg). apply app_single_inv in Ec as (_ & Ec).
    injection Eg as Es. subst s. injection Ec as _ E. discriminate E.
  Qed.

  Theorem v_span : RViol eq (oidle [(0, (0, 2))]) true r408.
  Proof.
    split; [split; [apply oidle_wf; tauto|apply fun_one; right; eexists _, _; reflexivity]|].
    apply no_resolve; [|exact (idle_not_hcci _ _ eq_refl)].
    intros c i s (_ & (g & Eg) & Ec & _) _ _ _. cbn in Eg, Ec. apply app_single_inv in Eg as (_ & Eg). apply app_single_inv in Ec as (_ & Ec).
    injection Eg as Es. subst s. injection Ec as _ E. discriminate E.
  Qed.

  (** (a): the server had read the GET when it wrote the connection's 408. *)
  Definition oread : @iobs unit := IObs (Some w0) w0 None [((4, 7), None)] [(0, (4, 7))].

  Theorem v_read : ~ HCCIRw eq oread true r408.
  Proof.
    apply no_resolve.
    - intros c i s (_ & _ & Ec & Ei & _) _ _ _. cbn in Ei, Ec. subst i.
      apply app_single_inv in Ec as (_ & E). discriminate E.
    - intros (H & _ & (_ & Cw & _) & (_ & _ & Cr)).
      specialize (Cr 0). destruct (Cw 0 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  Qed.

  (** F172, pipelines.  Two requests; the server read the first.  If it
      answered it and the client took the answer, its 408 may resolve the
      second ([n_pipe]).  If the first is still unanswered, the 408 filed
      under the second hides it: a violation ([v_pipe]). *)
  Definition w2 : list (span * unit) := [((0, 4), tt); ((4, 8), tt)].
  Definition opipe : @iobs unit := IObs (Some w2) [((0, 4), tt)] None [((0, 2), Some 0); ((2, 5), None)] [(0, (0, 2)); (1, (2, 5))].
  Definition opend : @iobs unit := IObs (Some w2) [((0, 4), tt)] None [((0, 3), None)] [(1, (0, 3))].
  Definition rp : list (span * nat) := [((0, 2), 200); ((2, 5), 408)].

  Lemma fun_two (a b : span) (x y : nat) : a <> b -> forall z s1 s2, In (z, s1) [(a, x); (b, y)] -> In (z, s2) [(a, x); (b, y)] -> s1 = s2.
  Proof.
    intros N z s1 s2 [I|[I|[]]] [J|[J|[]]]; injection I; injection J; intros; subst; first [reflexivity|exfalso; apply N; reflexivity].
  Qed.

  Theorem n_pipe : RSafe eq opipe true rp /\ ~ HCCI eq opipe.
  Proof.
    split.
    - split; [split; [|apply (fun_two (0, 2) (2, 5) 200 408); discriminate]|split; [eexists; reflexivity|right]].
      + split; [intros w E; injection E as <-; split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]|].
        split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
        split; (split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]).
      + exists [(0, (0, 2))], 1, (2, 5). split; [|split; [|split; [intros st [E|[E|[]]]; [discriminate E|injection E as <-; reflexivity]|split; [right; left; reflexivity|]]]].
        3: { split; [intros [|j] s0 st L E I; [cbn in E; injection E as <-; destruct I as [I|[I|[]]]; [injection I as <-; lia|discriminate I]|lia]|].
             intros [|j] L; [|lia]. exists (0, 2), 200. split; [reflexivity|left; reflexivity]. }
        * split; [reflexivity|split; [exists [((0, 2), Some 0)]; reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
          split; [intros w E; injection E as <-; cbn; lia|split; [reflexivity|]].
          intros [|j] L; [|lia]. split; [discriminate|reflexivity].
        * exists [((0, 4), tt, [(0, 2)]); ((4, 8), tt, [])]. split; [split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]|split].
          -- split; [intros w E; injection E as <-; split; reflexivity|].
             split; [intros [|[|i]] N; cbn in N |- *; [split; [lia|reflexivity]|exfalso; apply N; reflexivity|exfalso; apply N; reflexivity]|].
             intros i k s [E|[]] L. injection E as <- _. lia.
          -- split; [intros [|j] sp v N; cbn in N; [injection N as <- <-; eexists _, _; split; reflexivity|destruct j; discriminate]|].
             split; [intros sp E; discriminate E|intros [|[|[|j]]]; reflexivity].
    - intros (H & _ & (_ & Cw & _) & (_ & _ & Cr)).
      specialize (Cr 1). destruct (Cw 1 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  Qed.

  Theorem v_pipe : ~ HCCIRw eq opend true [((0, 3), 408)].
  Proof.
    apply no_resolve.
    - intros c i s (_ & _ & _ & Ei & _ & _ & _ & P) _ _ _. cbn in Ei. subst i.
      destruct (P 0 ltac:(lia)) as (N & _). apply N. reflexivity.
    - intros (H & _ & (_ & Cw & _) & (_ & _ & Cr)).
      specialize (Cr 1). destruct (Cw 1 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  Qed.

  (** F175: the earlier request must have its final response.  Request 0
      answered by 200 ([n_pipe]) or by 100 then 200 ([n_pipe_100]): the
      408 may resolve request 1.  Only the 100 ([v_pipe_100]): request 0
      still waits for its final response, the exception does not apply.
      The earlier response's status unknown ([g_pipe_final]): a gap. *)
  Definition opipe2 : @iobs unit :=
    IObs (Some w2) [((0, 4), tt)] None [((0, 2), Some 0); ((2, 5), Some 0); ((5, 8), None)] [(0, (0, 2)); (0, (2, 5)); (1, (5, 8))].
  Definition rp2 : list (span * nat) := [((0, 2), 100); ((2, 5), 200); ((5, 8), 408)].

  Lemma fun_three (a b d : span) (x y z : nat) : a <> b -> a <> d -> b <> d ->
    forall q s1 s2, In (q, s1) [(a, x); (b, y); (d, z)] -> In (q, s2) [(a, x); (b, y); (d, z)] -> s1 = s2.
  Proof.
    intros N1 N2 N3 q s1 s2 [I|[I|[I|[]]]] [J|[J|[J|[]]]]; injection I; injection J; intros; congruence.
  Qed.

  Theorem n_pipe_100 : RSafe eq opipe2 true rp2 /\ ~ HCCI eq opipe2.
  Proof.
    split.
    - split; [split; [|apply (fun_three (0, 2) (2, 5) (5, 8) 100 200 408); discriminate]|split; [eexists; reflexivity|right]].
      + split; [intros w E; injection E as <-; split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]|].
        split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
        split; (split; [intros [|[|[|j]]] [|[|[|k]]]; cbn; lia|intros [|[|[|k]]]; cbn; lia]).
      + exists [(0, (0, 2)); (0, (2, 5))], 1, (5, 8). split; [|split; [|split; [|split; [right; right; left; reflexivity|]]]].
        * split; [reflexivity|split; [exists [((0, 2), Some 0); ((2, 5), Some 0)]; reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
          split; [intros w E; injection E as <-; cbn; lia|split; [reflexivity|]].
          intros [|j] L; [|lia]. split; [discriminate|reflexivity].
        * exists [((0, 4), tt, [(0, 2); (2, 5)]); ((4, 8), tt, [])]. split; [split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]|split].
          -- split; [intros w E; injection E as <-; split; reflexivity|].
             split; [intros [|[|i]] N; cbn in N |- *; [split; [lia|reflexivity]|exfalso; apply N; reflexivity|exfalso; apply N; reflexivity]|].
             intros i k s [E|[E|[]]] L; injection E as <- _; lia.
          -- split; [intros [|j] sp v N; cbn in N; [injection N as <- <-; eexists _, _; split; reflexivity|destruct j; discriminate]|].
             split; [intros sp E; discriminate E|intros [|[|[|j]]]; reflexivity].
        * intros st [E|[E|[E|[]]]]; [discriminate E|discriminate E|injection E as <-; reflexivity].
        * split; [intros [|j] s0 st L E I; [cbn in E; injection E as <-; destruct I as [I|[I|[I|[]]]]; [discriminate I|injection I as <-; lia|discriminate I]|lia]|].
          intros [|j] L; [|lia]. exists (2, 5), 200. split; [reflexivity|right; left; reflexivity].
    - intros (H & _ & (_ & Cw & _) & (_ & _ & Cr)).
      specialize (Cr 1). destruct (Cw 1 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  Qed.

  Definition o100 : @iobs unit := IObs (Some w2) [((0, 4), tt)] None [((0, 2), Some 0); ((2, 5), None)] [(0, (0, 2)); (1, (2, 5))].

  Theorem v_pipe_100 : ~ HCCIRw eq o100 true [((0, 2), 100); ((2, 5), 408)].
  Proof.
    apply no_resolve.
    - intros c i s (_ & _ & Ec & Ei & _) _ _ F. cbn in Ei, Ec. subst i.
      assert (Ec' : c = [(0, (0, 2))]) by (destruct c as [|x [|y c]]; cbn in Ec; try discriminate; [injection Ec as <- _; reflexivity|destruct c; discriminate]).
      subst c. specialize (F 0 (0, 2) 100 ltac:(lia) eq_refl (or_introl eq_refl)). lia.
    - intros (H & _ & (_ & Cw & _) & (_ & _ & Cr)).
      specialize (Cr 1). destruct (Cw 1 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  Qed.

  Theorem g_pipe_final : RGap eq opipe true [((2, 5), 408)].
  Proof.
    split; [split; [|apply fun_one; right; eexists _, _; reflexivity]|split].
    - split; [intros w E; injection E as <-; split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]|].
      split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
      split; (split; [intros [|[|j]] [|[|k]]; cbn; lia|intros [|[|k]]; cbn; lia]).
    - intros (_ & [H|(c & i & s & (_ & _ & Ec & Ei & _) & _ & _ & _ & _ & K)]); [exact (proj2 n_pipe H)|].
      cbn in Ei, Ec. subst i.
      assert (Ec' : c = [(0, (0, 2))]) by (destruct c as [|x [|y c]]; cbn in Ec; try discriminate; [injection Ec as <- _; reflexivity|destruct c; discriminate]).
      subst c. destruct (K 0 ltac:(lia)) as (s0 & st & E & I). cbn in E. injection E as <-. destruct I as [I|[]]. discriminate I.
    - right. destruct (proj1 n_pipe) as (_ & _ & [H|(c & i & s & R & Hs & S & _)]); [exact (False_ind _ (proj2 n_pipe H))|].
      exists c, i, s. split; [exact R|split; [exact Hs|split]].
      + intros st I. apply S. right. exact I.
      + intros j s0 st L E [I|[]]. injection I as Es Est. subst s0 st. destruct R as (_ & _ & Ec & Ei & _). cbn in Ei, Ec. subst i.
        assert (Ec' : c = [(0, (0, 2))]) by (destruct c as [|x [|y c]]; cbn in Ec; try discriminate; [injection Ec as <- _; reflexivity|destruct c; discriminate]).
        subst c. destruct j; [cbn in E; discriminate E|lia].
  Qed.
End Controls.

(** A known cross-request mismatch has no connection-level response, so
    its violation stands ([hccir_no_conn], [rviol_of_iviol]): for
    instance [RHccIEx.v_merged]. *)
