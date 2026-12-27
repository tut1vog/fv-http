(** * SD-II-S, first round: historical facts on the frozen HCC v1

    Each historical unit is read as a predicate on one hop of an
    [HCCv1.Observation]; the theorems derive [HCCv1.Viol] from it on any
    well-formed observation.  HCC v1 is not changed: every statement uses
    the frozen entry ([HCCv1.WF], [HCCv1.Viol], ...).

    - PH-24 (F-034, F-035): both sides take one request, they disagree
      where its content starts: [RoleSplit], [ph24].
    - PH-13 (F-214, F-215): the proxy takes the first Host, the origin
      the second: [TargetSplit], [ph13].
    - PH-39 (F-033): the front-end over-reads the back-end's HEAD response
      into the next one: [OverRead], [ph39].
    - PH-40 (F-119): the front-end takes the back-end's 100 for a response
      read to the close: [InterimToClose], [ph40].
    - PH-23, F-026: the proxy relays to one user the response of another
      user's forwarded request: [Misrelay], [f026] (conditional on the
      proxy's complete forwarding record, [fqc]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec RHccI RHop4 RResolve RHop5 RResp5 RCore5 RField5 HCCv1.
From FvHttp Require H1Joint SMCore.
Import ListNotations.

Section Gen.
  Context {V : Type} (ok : V -> V -> Prop).

  (** The writer's and the reader's [j]-th request: one request on both
      sides, two interpretations. *)
  Lemma role_not_hcci (o : @iobs V) w j sp v sp' v' : iw o = Some w -> nth_error w j = Some (sp, v) ->
    nth_error (ir o) j = Some (sp', v') -> ~ ok v v' -> ~ HCCI ok o.
  Proof.
    intros Ew Nw Nr N (H & _ & (W & _) & (R & _)). destruct (W _ Ew) as (_ & Vl).
    destruct (R j sp' v' Nr) as (v0 & g & Nh & O).
    assert (E : nth_error (map snd w) j = nth_error (map ival H) j) by (rewrite Vl; reflexivity).
    rewrite !nth_error_map, Nw, Nh in E. cbn in E. unfold ival in E. cbn in E. injection E as E. subst v0. exact (N O).
  Qed.

  Lemma role_not_hccixr (o : @iobs V) xs rend rst w j sp v sp' v' : iw o = Some w -> nth_error w j = Some (sp, v) ->
    nth_error (ir o) j = Some (sp', v') -> ~ ok v v' -> ~ HCCIxR ok o xs rend rst.
  Proof.
    intros Ew Nw Nr N [X|(c & i & s & _ & X & _)].
    - exact (role_not_hcci o w j sp v sp' v' Ew Nw Nr N (RHist5.hccix_hcci' ok o xs X)).
    - exact (role_not_hcci (strip o c) w j sp v sp' v' Ew Nw Nr N (RHist5.hccix_hcci' ok _ xs X)).
  Qed.

  (** The writer's records for request [i] agree with the reader's
      responses for [i] up to [pre]; its next record starts where the
      reader's next response starts and ends elsewhere. *)
  Lemma over_not_hcci (o : @iobs V) i pre post a b b' r : recs_at (ic o) i = pre ++ (a, b') :: post ->
    inst_at (ig o) i = pre ++ (a, b) :: r -> b <> b' -> ~ HCCI ok o.
  Proof.
    intros Rc Ig N. apply (mismatch_not_hcci ok o i); [rewrite Rc; destruct pre; discriminate|].
    rewrite Rc, Ig. unfold Prefix. rewrite !length_app. cbn.
    rewrite firstn_app, firstn_all2 by lia. replace (length pre + S (length post) - length pre) with (S (length post)) by lia.
    cbn. intros E. apply app_inv_head in E. injection E as E _. exact (N E).
  Qed.

  Lemma snoc_split {A} (l pre post : list A) s x : l ++ [s] = pre ++ x :: post ->
    (post = [] /\ l = pre /\ s = x) \/ exists post', post = post' ++ [s] /\ l = pre ++ x :: post'.
  Proof.
    intros E. destruct post as [|z post0] using rev_ind; [|clear IHpost0; rename post0 into p', z into y].
    - left. apply app_inj_tail in E as (-> & ->). split; [reflexivity|split; reflexivity].
    - right. exists p'. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as (-> & ->). split; reflexivity.
  Qed.

  Lemma recs_at_app (c d : list (nat * span)) i : recs_at (c ++ d) i = recs_at c i ++ recs_at d i.
  Proof. unfold recs_at. rewrite filter_app, map_app. reflexivity. Qed.

  Lemma inst_in g i s : In s (inst_at g i) -> In (s, Some i) g.
  Proof.
    unfold inst_at. intros I. apply in_map_iff in I as ([s' k] & E & I). cbn in E. subst s'.
    apply filter_In in I as (I & F). cbn in F. destruct k as [k|]; [|discriminate F]. apply Nat.eqb_eq in F. subst k. exact I.
  Qed.

  (** The 408 exception cannot absorb such a record: the connection-level
      response would overlap the reader's response [(a, b)]. *)
  Lemma over_not_hccixr (o : @iobs V) xs rend rst i pre post a b b' r : ObsWF o ->
    recs_at (ic o) i = pre ++ (a, b') :: post -> inst_at (ig o) i = pre ++ (a, b) :: r -> b <> b' -> ~ HCCIxR ok o xs rend rst.
  Proof.
    intros Wf Rc Ig N [X|(c & i0 & s & (_ & (g & Eg) & Ec & _) & X & _)].
    - exact (over_not_hcci o i pre post a b b' r Rc Ig N (RHist5.hccix_hcci' ok o xs X)).
    - rewrite Ec, recs_at_app in Rc. cbn in Rc. destruct (Nat.eqb i0 i) eqn:Ei; cbn in Rc.
      + apply snoc_split in Rc as [(_ & _ & ->)|(post' & _ & Rc)];
          [|exact (over_not_hcci (strip o c) i pre post' a b b' r Rc Ig N (RHist5.hccix_hcci' ok _ xs X))].
        assert (Ia : In ((a, b), Some i) (ig o)) by (apply inst_in; rewrite Ig; apply in_or_app; right; left; reflexivity).
        rewrite Eg in Ia. apply in_app_or in Ia as [Ia|[Ia|[]]]; [|discriminate Ia].
        apply in_split in Ia as (g1 & g2 & ->). destruct Wf as (_ & _ & (Ex & Ne) & _). rewrite Eg in Ex, Ne.
        set (l := map fst g1 ++ (a, b) :: map fst g2).
        assert (El : map fst ((g1 ++ ((a, b), Some i) :: g2) ++ [((a, b'), None)]) = l ++ [(a, b')]) by (unfold l; rewrite !map_app; cbn; rewrite <- app_assoc; reflexivity).
        rewrite El in Ex, Ne. assert (Ll : length (map fst g1) < length l) by (unfold l; rewrite length_app; cbn; lia).
        assert (N1 : nth (length (map fst g1)) (l ++ [(a, b')]) (0, 0) = (a, b)).
        { rewrite app_nth1 by exact Ll. unfold l. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. }
        assert (N2 : nth (length l) (l ++ [(a, b')]) (0, 0) = (a, b')) by (rewrite app_nth2, Nat.sub_diag by lia; reflexivity).
        specialize (Ex _ _ Ll ltac:(rewrite length_app; cbn; lia)). rewrite N1, N2 in Ex. cbn in Ex.
        specialize (Ne (length (map fst g1)) ltac:(rewrite length_app; cbn; lia)). rewrite N1 in Ne. cbn in Ne. lia.
      + rewrite app_nil_r in Rc. exact (over_not_hcci (strip o c) i pre post a b b' r Rc Ig N (RHist5.hccix_hcci' ok _ xs X)).
  Qed.
End Gen.

(** ** The facts, on the upstream hop of an [HCCv1.Observation] *)
Definition up_of (e : Observation) : @iobs qview := up (hx e).

(** PH-24: the front-end's [j]-th written request and the back-end's
    [j]-th read are one request (F-035: "both think I've sent one
    request"); their content starts differ ("confused about where the
    body starts"). *)
Definition RoleSplit (e : Observation) : Prop :=
  exists w j sp v sp' v' n n', iw (up_of e) = Some w /\ nth_error w j = Some (sp, v) /\ nth_error (ir (up_of e)) j = Some (sp', v') /\
    qs v = Some n /\ qs v' = Some n' /\ n <> n'.

(** PH-13: one request; the proxy's target is the first Host (F-214), the
    origin's the second (F-215), two different identities. *)
Definition TargetSplit (e : Observation) : Prop :=
  exists w j sp v sp' v' t t' x x', iw (up_of e) = Some w /\ nth_error w j = Some (sp, v) /\ nth_error (ir (up_of e)) j = Some (sp', v') /\
    qt v = Some t /\ qt v' = Some t' /\ tid t = Some x /\ tid t' = Some x' /\ x <> x'.

(** PH-39: the back-end's response to the HEAD request [i] is [(a, b)],
    headers only; the front-end's records for [i] agree with the
    back-end's responses up to [pre] (any earlier responses), then it took
    a response [(a, b')] that starts at [a] and reads past [b] (F-033:
    "over-read").  F183: no unique-record requirement. *)
Definition OverRead (e : Observation) : Prop :=
  exists i pre post a b b' r, recs_at (ic (up_of e)) i = pre ++ (a, b') :: post /\
    inst_at (ig (up_of e)) i = pre ++ (a, b) :: r /\ b < b'.

(** PH-40, the cross-group variant (F184): the back-end's response
    [(a, b)] is a 100; the front-end took a response that starts at [a]
    and reads past [b]. *)
Definition InterimOver (e : Observation) : Prop :=
  exists i pre post a b b' r ra, recs_at (ic (up_of e)) i = pre ++ (a, b') :: post /\
    inst_at (ig (up_of e)) i = pre ++ (a, b) :: r /\ b < b' /\ In ((a, b), ra) (fst (uvw e)) /\ rs ra = Some 100.

(** PH-40: the back-end wrote a 100 without content; the front-end took
    the same response as one read until the close (F-119). *)
Definition InterimToClose (e : Observation) : Prop :=
  exists s ra rb, In (s, ra) (fst (uvw e)) /\ In (s, rb) (snd (uvw e)) /\
    rs ra = Some 100 /\ rbnd ra = Some NoBody /\ rbnd rb = Some ToClose.

(** PH-23, F-026: the proxy relays to the user of request [a] a response
    of the upstream request [k], which its own complete forwarding record
    does not give to [a]. *)
Definition Misrelay (e : Observation) : Prop :=
  exists a m k n, fqc (hx e) = true /\ In (a, m, (k, n)) (fr (hx e)) /\ ~ In (a, k) (fq (hx e)).

Lemma up_hccixr (e : Observation) : Consistent e -> HCCIxR qok (up_of e) (ux (hx e)) (fst (urs (h5 e))) (snd (urs (h5 e))).
Proof. intros (((_ & U & _) & _) & _). exact U. Qed.

Theorem ph24 e : WF e -> RoleSplit e -> Viol e.
Proof.
  intros W (w & j & sp & v & sp' & v' & n & n' & Ew & Nw & Nr & Qv & Qv' & Nn). split; [exact W|intros C].
  refine (role_not_hccixr qok _ (ux (hx e)) (fst (urs (h5 e))) (snd (urs (h5 e))) w j sp v sp' v' Ew Nw Nr _ (up_hccixr e C)).
  intros (_ & _ & _ & _ & _ & S). exact (Nn (S _ _ Qv Qv')).
Qed.

Theorem ph13 e : WF e -> TargetSplit e -> Viol e.
Proof.
  intros W (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & Tv & Tv' & Ix & Ix' & Nx). split; [exact W|intros C].
  refine (role_not_hccixr qok _ (ux (hx e)) (fst (urs (h5 e))) (snd (urs (h5 e))) w j sp v sp' v' Ew Nw Nr _ (up_hccixr e C)).
  intros (_ & T & _). specialize (T _ _ Tv Tv'). subst t'. rewrite Ix in Ix'. injection Ix' as E. exact (Nx E).
Qed.

Theorem ph39 e : WF e -> OverRead e -> Viol e.
Proof.
  intros W (i & pre & post & a & b & b' & r & Rc & Ig & L). split; [exact W|intros C].
  destruct W as ((((_ & (Xu & _) & _) & _) & _) & _).
  exact (over_not_hccixr qok _ (ux (hx e)) (fst (urs (h5 e))) (snd (urs (h5 e))) i pre post a b b' r Xu Rc Ig ltac:(lia) (up_hccixr e C)).
Qed.

(** F186: the over-read facts do not hold where the front-end's records
    are the back-end's responses. *)
Lemma no_over (e : Observation) : (forall i, recs_at (ic (up_of e)) i = inst_at (ig (up_of e)) i) -> ~ OverRead e.
Proof.
  intros Q (i & pre & post & a & b & b' & r & Rc & Ig & L). rewrite Q, Ig in Rc. apply app_inv_head in Rc.
  injection Rc as E _. lia.
Qed.

Theorem ph40 e : WF e -> InterimToClose e -> Viol e.
Proof.
  intros W (s & ra & rb & Ia & Ib & _ & Ba & Bb). split; [exact W|intros ((_ & _ & A & _) & _)].
  destruct (A s ra rb Ia Ib) as (_ & _ & _ & B & _). specialize (B _ _ Ba Bb). discriminate B.
Qed.

Theorem f026 e : WF e -> Misrelay e -> Viol e.
Proof.
  intros W (a & m & k & n & Fc & I & N). split; [exact W|intros (((_ & _ & _ & Q & _) & _) & _)]. exact (N (Q Fc a m k n I)).
Qed.

Theorem ph40_over e : WF e -> InterimOver e -> Viol e.
Proof. intros W (i & pre & post & a & b & b' & r & _ & Rc & Ig & L & _). apply (ph39 e W). exists i, pre, post, a, b, b', r. auto. Qed.

(** PH-40 as one derivation (F184): the two components see the 100 on
    the same interval with different boundaries, or the front-end reads
    past it. *)
Definition InterimConflict (e : Observation) : Prop := InterimToClose e \/ InterimOver e.

Theorem ph40_conflict e : WF e -> InterimConflict e -> Viol e.
Proof. intros W [F|F]; [exact (ph40 e W F)|exact (ph40_over e W F)]. Qed.

(** Controls: a safe observation satisfies none of the facts. *)
Theorem controls e : Safe e -> ~ RoleSplit e /\ ~ TargetSplit e /\ ~ OverRead e /\ ~ InterimConflict e /\ ~ Misrelay e.
Proof.
  intros S. pose proof (proj1 (verdicts_disjoint e)) as D. destruct S as (W & K & C).
  repeat split; intros F; apply D; split; try (split; [exact W|split; [exact K|exact C]]);
    first [exact (ph24 e W F)|exact (ph13 e W F)|exact (ph39 e W F)|exact (ph40_conflict e W F)|exact (f026 e W F)].
Qed.
