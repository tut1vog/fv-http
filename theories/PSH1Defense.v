(** * PS-III-C2 (PS71–PS79): defensive policy evaluation

    Protocol Security branch, phase PS-III-C2 ([docs/ps-v8.md]).
    PS-III-C1 ([PSH1Field]) said when a field policy is kept along a
    relay chain.  Here the question is where a back-end guarantee comes
    from: is it inherited from the front-end check (validation), or does
    a step establish it on its own (a configured rewrite), and on which
    input domain.  K17 (front-end validation and normalization) is split
    into validation, normalization and configured rewrite (PS71).

    Everything is stated for a relation [T y x] ("[y] may be what is seen
    after the step when [x] was written before it") on an explicit input
    domain [D].  What a relation allows is kept apart from what a
    concrete component does: the relation-level results are about every
    component that satisfies the contract; the component-level results
    ([fwd_depends], [mixed_chain_nonempty]) run the function models.

    - PS72/PS73 [Preserve] (= [PSCompose.KeepsOn], [preserve_keepson]),
      [Establish] ([establish_preserve], [establish_iff_preserve_true]),
      the non-emptiness condition [NonVac] and the guarantee sources
      [Established], [Inherits] ([inherits_not_established]); a
      vacuous [Preserve] on an empty domain ([preserve_vacuous]).
    - PS74 [exact_*], [norm_*]: what [FExact] and [FNorm N] carry, and
      when the guarantee is inherited ([exact_inherits]).
    - PS75 [rewrite_*], [const_*]: a fixed rewrite establishes a back-end
      policy iff the policy holds of the configured value (domain non
      empty), and then the guarantee does not depend on the front-end
      check ([const_not_inherits]).  [free_*]: reasoning with the
      [FFree] contract alone ([free_refine] for PS-F16).
    - PS76 [field_preserve], [field_establish]: the message-level
      versions along a certified field chain; the second needs no
      front-end policy.
    - PS77 [hk_relay]: one nginx-function-model writer for the three Host
      models (forwarded, normalized, configured), contract
      [FRewrite (map g)] ([hk_ok]).
    - PS78 [host_ngx_preserve], [host_ngx_establish]: a chain of such
      relays read by the nginx function model.
    - PS79 [mixed_*]: a certified mixed chain; the last configured Host
      establishes the policy; a non-empty instance. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec H1Ser FwdSer ReqFwd ReqFwdDev Pair NgxHeaders Deviation.
From FvHttp Require PSCompose PSH1Field TwoHop NgxReq IPCompose.
Import ListNotations.
Local Open Scope list_scope.

Import PSH1Field.

(** ** PS72, PS73: preservation, establishment, guarantee sources *)

Section Gen.
Context {A B : Type}.

(** [T y x]: [y] after the step, [x] before it.  [D]: the input domain. *)
Definition Preserve (D : A -> Prop) (T : B -> A -> Prop) (P : A -> Prop) (Q : B -> Prop) : Prop :=
  forall x y, D x -> T y x -> P x -> Q y.

Definition Establish (D : A -> Prop) (T : B -> A -> Prop) (Q : B -> Prop) : Prop :=
  forall x y, D x -> T y x -> Q y.

(** Non-emptiness: some input in the domain passes the front-end policy
    and has a successor. *)
Definition NonVac (D : A -> Prop) (T : B -> A -> Prop) (P : A -> Prop) : Prop :=
  exists x y, D x /\ P x /\ T y x.

(** Validation dependence on the relation: some input in the domain has
    an allowed successor that violates [Q]. *)
Definition Dependent (D : A -> Prop) (T : B -> A -> Prop) (Q : B -> Prop) : Prop :=
  exists x y, D x /\ T y x /\ ~ Q y.

(** Guarantee sources.  Both are non-vacuous. *)
Definition Established (D : A -> Prop) (T : B -> A -> Prop) (Q : B -> Prop) : Prop :=
  Establish D T Q /\ NonVac D T (fun _ => True).

Definition Inherits (D : A -> Prop) (T : B -> A -> Prop) (P : A -> Prop) (Q : B -> Prop) : Prop :=
  Preserve D T P Q /\ NonVac D T P /\ Dependent D T Q.

Theorem preserve_keepson D T P Q : Preserve D T P Q <-> PSCompose.KeepsOn D P Q T.
Proof. split; intros H; [intros y x Hd Ht Hp|intros x y Hd Ht Hp]; eauto. Qed.

Theorem establish_preserve D T P Q : Establish D T Q -> Preserve D T P Q.
Proof. intros E x y Hd Ht _. exact (E x y Hd Ht). Qed.

(** Independence of the front-end check: [Establish] is preservation
    from the policy that every input passes. *)
Theorem establish_iff_preserve_true D T Q : Establish D T Q <-> Preserve D T (fun _ => True) Q.
Proof. split; [apply establish_preserve|intros H x y Hd Ht; exact (H x y Hd Ht I)]. Qed.

(** The front-end policy can be read as a narrower domain. *)
Theorem preserve_as_domain D T P Q : Preserve D T P Q <-> Establish (fun x => D x /\ P x) T Q.
Proof. split; [intros H x y [Hd Hp] Ht; eauto|intros H x y Hd Ht Hp; exact (H x y (conj Hd Hp) Ht)]. Qed.

Theorem preserve_dom_mono (D D' : A -> Prop) T P Q :
  (forall x, D' x -> D x) -> Preserve D T P Q -> Preserve D' T P Q.
Proof. intros S H x y Hd. apply H, S, Hd. Qed.

(** A relation that allows fewer successors keeps more. *)
Theorem preserve_rel_mono D (T T' : B -> A -> Prop) P Q :
  (forall y x, T y x -> T' y x) -> Preserve D T' P Q -> Preserve D T P Q.
Proof. intros S H x y Hd Ht. apply (H x y Hd (S y x Ht)). Qed.

Theorem dependent_not_establish D T Q : Dependent D T Q -> ~ Establish D T Q.
Proof. intros (x & y & Hd & Ht & Hn) E. exact (Hn (E x y Hd Ht)). Qed.

Theorem inherits_not_established D T P Q : Inherits D T P Q -> ~ Established D T Q.
Proof. intros (_ & _ & Dp) [E _]. exact (dependent_not_establish D T Q Dp E). Qed.

(** Non-emptiness is needed: on an empty domain everything is preserved
    and established. *)
Theorem preserve_vacuous T P Q : Preserve (fun _ : A => False) T P Q /\ Establish (fun _ : A => False) T Q.
Proof. split; intros x y []. Qed.

End Gen.

Abbreviation vrel := (list bytes -> list bytes -> Prop).

(** ** PS74: exact forwarding and normalization *)

Theorem exact_preserve D P : Preserve D (fk_rel FExact) P P.
Proof. intros x y _ E Hp. cbn in E. subst. exact Hp. Qed.

Theorem exact_establish_iff D Q : Establish D (fk_rel FExact) Q <-> (forall x, D x -> Q x).
Proof.
  split; [intros E x Hd; exact (E x x Hd eq_refl)|intros H x y Hd E; cbn in E; subst; exact (H x Hd)].
Qed.

(** Exact forwarding inherits [P] iff the domain has a value passing and
    a value failing it: the guarantee is the front-end check's. *)
Theorem exact_inherits D P x0 x1 : D x0 -> P x0 -> D x1 -> ~ P x1 -> Inherits D (fk_rel FExact) P P.
Proof.
  intros H0 P0 H1 P1. split; [apply exact_preserve|]. split.
  - exists x0, x0. repeat split; assumption.
  - exists x1, x1. repeat split; assumption.
Qed.

Theorem norm_preserve D N Q : Preserve D (fk_rel (FNorm N)) (fun x => Q (map N x)) (fun y => Q (map N y)).
Proof. intros x y _ E Hp. cbn in E. rewrite E. exact Hp. Qed.

Theorem norm_establish_iff D N Q :
  Establish D (fk_rel (FNorm N)) (fun y => Q (map N y)) <-> (forall x, D x -> Q (map N x)).
Proof.
  split; [intros E x Hd; exact (E x x Hd eq_refl)|intros H x y Hd E; cbn in E; rewrite E; exact (H x Hd)].
Qed.

(** The [FNorm] contract does not say the value seen is in normal form;
    a normalizing step ([FRewrite (map N)], [N] idempotent) does, and it
    is an [FNorm N] step. *)
Theorem rewrite_norm N : (forall h, N (N h) = N h) ->
  forall y x, fk_rel (FRewrite (map N)) y x -> fk_rel (FNorm N) y x.
Proof. intros I y x E. cbn in *. subst. rewrite map_map. apply map_ext. exact I. Qed.

Theorem normalize_establish D N : (forall h, N (N h) = N h) ->
  Establish D (fk_rel (FRewrite (map N))) (fun y => map N y = y).
Proof. intros I x y _ E. cbn in E. subst. rewrite map_map. apply map_ext. exact I. Qed.

(** ** PS75: rewrites; fixed rewrites establish *)

Theorem rewrite_preserve_iff D f P Q :
  Preserve D (fk_rel (FRewrite f)) P Q <-> (forall x, D x -> P x -> Q (f x)).
Proof.
  split; [intros H x Hd Hp; exact (H x (f x) Hd eq_refl Hp)|intros H x y Hd E Hp; cbn in E; subst; exact (H x Hd Hp)].
Qed.

Theorem rewrite_establish_iff D f Q : Establish D (fk_rel (FRewrite f)) Q <-> (forall x, D x -> Q (f x)).
Proof.
  split; [intros H x Hd; exact (H x (f x) Hd eq_refl)|intros H x y Hd E; cbn in E; subst; exact (H x Hd)].
Qed.

Theorem const_establish_iff D c Q : (exists x, D x) ->
  (Establish D (fk_rel (FRewrite (fun _ => c))) Q <-> Q c).
Proof.
  intros [x0 H0]. rewrite rewrite_establish_iff. split; [intros H; exact (H x0 H0)|intros H _ _; exact H].
Qed.

Theorem const_preserve_iff D c P Q : (exists x, D x /\ P x) ->
  (Preserve D (fk_rel (FRewrite (fun _ => c))) P Q <-> Q c).
Proof.
  intros (x0 & H0 & P0). rewrite rewrite_preserve_iff.
  split; [intros H; exact (H x0 H0 P0)|intros H _ _ _; exact H].
Qed.

(** A non-vacuous guarantee through a fixed rewrite never depends on the
    front-end check. *)
Theorem const_independent D c P Q : (exists x, D x /\ P x) ->
  Preserve D (fk_rel (FRewrite (fun _ => c))) P Q -> Established D (fk_rel (FRewrite (fun _ => c))) Q.
Proof.
  intros N H. destruct N as (x0 & H0 & P0). apply (const_preserve_iff D c P Q) in H; [|eauto].
  split; [apply (const_establish_iff D c Q); eauto|exists x0, c; repeat split; assumption].
Qed.

Theorem const_not_inherits D c P Q : ~ Inherits D (fk_rel (FRewrite (fun _ => c))) P Q.
Proof.
  intros I. destruct I as (H & (x0 & _ & H0 & P0 & _) & Dp).
  apply (dependent_not_establish D _ Q Dp).
  exact (proj1 (const_independent D c P Q (ex_intro _ x0 (conj H0 P0)) H)).
Qed.

(** Reasoning with [FFree] alone.  These are statements about the
    contract, not about a writer: a writer that satisfies [FFree] may
    also satisfy a stronger contract (PS-F16). *)
Theorem free_establish_iff D Q : (exists x, D x) -> (Establish D (fk_rel FFree) Q <-> forall y, Q y).
Proof. intros [x0 H0]. split; [intros H y; exact (H x0 y H0 I)|intros H x y _ _; exact (H y)]. Qed.

Theorem free_preserve_iff D P Q : (exists x, D x /\ P x) -> (Preserve D (fk_rel FFree) P Q <-> forall y, Q y).
Proof. intros (x0 & H0 & P0). split; [intros H y; exact (H x0 y H0 I P0)|intros H x y _ _ _; exact (H y)]. Qed.

Theorem free_not_inherits D P Q : ~ Inherits D (fk_rel FFree) P Q.
Proof.
  intros (H & (x0 & _ & H0 & P0 & _) & (x1 & y1 & _ & _ & Hn)).
  exact (Hn (proj1 (free_preserve_iff D P Q (ex_intro _ x0 (conj H0 P0))) H y1)).
Qed.

(** A writer whose relation is inside [FFree] can carry a policy [FFree]
    does not: here exact forwarding and a non-trivial policy. *)
Theorem free_refine :
  (forall y x, fk_rel FExact y x -> fk_rel FFree y x) /\
  Preserve (fun _ => True) (fk_rel FExact) (fun x => x = [h_a]) (fun y => y = [h_a]) /\
  ~ Preserve (fun _ => True) (fk_rel FFree) (fun x => x = [h_a]) (fun y => y = [h_a]).
Proof.
  split; [intros; exact I|split; [apply exact_preserve|]].
  intros H. assert (E := H [h_a] [] I I eq_refl). discriminate.
Qed.

(** ** PS76: message-level preservation and establishment *)

Definition Dn (W : qwrite -> Prop) (n : bytes) (x : list bytes) : Prop := exists w, W w /\ fval n w = x.

Section Chain.
Variable W : qwrite -> Prop.

Theorem field_preserve n rs be R (Tr : vrel) fuel (P Q : list bytes -> Prop) :
  FChainOK W n rs -> TwoHop.ffaithful_on W R be -> RContract n Tr R ->
  Preserve (Dn W n) (IPCompose.comp Tr (tcomp (map snd rs))) P Q ->
  PSCompose.PolicyPres W (fun w => P (fval n w)) (fun o => Q (svals n o))
    (fun ws => fwire be fuel (PSCompose.run (map fhop (map fst rs)) ws)).
Proof.
  intros C F RC K. apply (PSCompose.integ_policy_on _ _ W (E2E n Tr (tcomp (map snd rs)))).
  - exact (http_field_chain W n rs be R Tr fuel C F RC).
  - intros o w Hw [_ T] Hp. exact (K (fval n w) (svals n o) (ex_intro _ w (conj Hw eq_refl)) T Hp).
Qed.

(** Established: no front-end policy is needed; any stream in [W]. *)
Theorem field_establish n rs be R (Tr : vrel) fuel (Q : list bytes -> Prop) :
  FChainOK W n rs -> TwoHop.ffaithful_on W R be -> RContract n Tr R ->
  Establish (Dn W n) (IPCompose.comp Tr (tcomp (map snd rs))) Q ->
  forall ws, Forall W ws ->
    Forall (fun o => Q (svals n o)) (fwire be fuel (PSCompose.run (map fhop (map fst rs)) ws)).
Proof.
  intros C F RC E ws Hw. apply (field_preserve n rs be R Tr fuel (fun _ => True) Q C F RC); [|exact Hw|].
  - apply establish_preserve, E.
  - clear. induction ws; constructor; auto.
Qed.

End Chain.

(** ** PS77: three Host models in one writer *)

(** nginx function-model writer whose Host is [g] of the Host it read:
    [g = id] forwards ([rw_hfwd]), [g = fun _ => hv] configures
    ([rw_hset hv]), any other [g] normalizes. *)
Definition rw_hk (g : bytes -> bytes) (v : fview) : qwrite :=
  match v with (m, t, _, b) => ngx_fwd (g (rhost v)) true (fun b => [b]) m t [] false b end.

Lemma rw_hk_fwd v : rw_hk (fun h => h) v = rw_hfwd v.
Proof. destruct v as [[[m t] fs] b]. reflexivity. Qed.

Lemma rw_hk_set hv v : rw_hk (fun _ => hv) v = rw_hset hv v.
Proof. destruct v as [[[m t] fs] b]. reflexivity. Qed.

Definition hk_relay (be : TwoHop.fbackend) (R : list field -> list field -> Prop) (fuel : nat) (g : bytes -> bytes) : frelay :=
  mkFRelay be R fuel (rw_hk g).

(** [g] keeps a writable Host writable. *)
Definition GOk (g : bytes -> bytes) : Prop :=
  forall h, field_ok (host_hdr h) = true -> matchb host_value h = true ->
    field_ok (host_hdr (g h)) = true /\ matchb host_value (g h) = true.

Lemma gok_id : GOk (fun h => h).
Proof. intros h H1 H2. auto. Qed.

Lemma gok_const hv : field_ok (host_hdr hv) = true -> matchb host_value hv = true -> GOk (fun _ => hv).
Proof. intros H1 H2 h _ _. auto. Qed.

(** The normalization instance: [sq] (SP-run squash); idempotent, and the
    identity on Host values, so on [WH] it changes nothing. *)
Lemma sq_host h : matchb host_value h = true -> sq h = h.
Proof. intros H. apply matchb_spec in H. apply TwoHop.sq_nosp. exact (alpha_ok_sound _ _ _ TwoHop.host_value_nosp H). Qed.

Lemma gok_sq : GOk sq.
Proof. intros h H1 H2. rewrite (sq_host h H2). auto. Qed.

Theorem hk_ok be R fuel g :
  TwoHop.ffaithful_on qw_ok_ctl R be -> HostSeen R -> GOk g ->
  FCertified WH (hk_relay be R fuel g) /\ FIfaceOK WH (hk_relay be R fuel g) /\
  FContract WH s_host (fk_rel (FRewrite (map g))) (hk_relay be R fuel g).
Proof.
  intros Hf Hs G.
  split; [split; [exact (ffaithful_wh be R Hf)|]|split]; intros v w H S; cbn [fr_rw hk_relay fr_R] in *;
    destruct (wh_parts R Hs v w H S) as (m & t & fs & b & -> & _ & _ & _ & Hfo & Hv & H1 & H2 & H3 & H4 & Ew);
    destruct (G _ Hfo Hv) as [Gf Gv];
    destruct (ngx_fwd_wh _ m t b Gf Gv H1 H2 H3 H4) as [Wo Vo]; unfold rw_hk.
  - exact Vo.
  - exact Wo.
  - cbn [fk_rel]. rewrite ngx_fwd_host, Ew. reflexivity.
Qed.

(** ** PS78: a chain of Host relays read by the nginx function model *)

Definition hop4 : Type := (TwoHop.fbackend * (list field -> list field -> Prop) * nat * (bytes -> bytes))%type.

Definition hk_of (x : hop4) : frelay :=
  match x with (be, R, fuel, g) => hk_relay be R fuel g end.
Definition hk_g (x : hop4) : bytes -> bytes := match x with (_, _, _, g) => g end.

Definition hk_rs (hops : list hop4) : list (frelay * vrel) :=
  map (fun x => (hk_of x, fk_rel (FRewrite (map (hk_g x))))) hops.

Definition HopsOk (hops : list hop4) : Prop :=
  Forall (fun x => match x with (be, R, _, g) =>
    TwoHop.ffaithful_on qw_ok_ctl R be /\ HostSeen R /\ GOk g end) hops.

(** The Host function of the chain, first hop first. *)
Fixpoint gcomp (gs : list (bytes -> bytes)) (h : bytes) : bytes :=
  match gs with [] => h | g :: gs' => gcomp gs' (g h) end.

Lemma hk_chain_ok hops : HopsOk hops -> FChainOK WH s_host (hk_rs hops).
Proof.
  induction 1 as [|[[[be R] fuel] g] hs (F & S & G) _ IH]; constructor; [|exact IH].
  exact (hk_ok be R fuel g F S G).
Qed.

Lemma tcomp_rewrites hops a c :
  tcomp (map snd (hk_rs hops)) a c <-> a = map (gcomp (map hk_g hops)) c.
Proof.
  revert a c. induction hops as [|x hs IH]; intros a c; cbn [hk_rs map snd tcomp gcomp].
  - rewrite map_id. reflexivity.
  - split.
    + intros (b & H1 & H2). cbn in H2. subst b. apply IH in H1. rewrite H1, map_map. reflexivity.
    + intros ->. exists (map (hk_g x) c). split; [|reflexivity]. apply IH. rewrite map_map. reflexivity.
Qed.

Lemma alnum_host : forallb alnum_dash s_host = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ngx_e2e hops a c :
  IPCompose.comp (fk_rel FExact) (tcomp (map snd (hk_rs hops))) a c -> a = map (gcomp (map hk_g hops)) c.
Proof. intros H. apply (proj1 (fk_comp_exact_l _ a c)) in H. apply tcomp_rewrites, H. Qed.

Theorem host_ngx_preserve hops lim fuel (P Q : list bytes -> Prop) :
  HopsOk hops ->
  Preserve (Dn WH s_host) (fk_rel (FRewrite (map (gcomp (map hk_g hops))))) P Q ->
  PSCompose.PolicyPres WH (fun w => P (fval s_host w)) (fun o => Q (svals s_host o))
    (fun ws => fwire (TwoHop.fbe_ngx lim) fuel (PSCompose.run (map fhop (map fst (hk_rs hops))) ws)).
Proof.
  intros H K. apply (field_preserve WH s_host (hk_rs hops) _ TwoHop.nview_rel (fk_rel FExact)); [exact (hk_chain_ok _ H)| |apply ngx_reader_exact, alnum_host|].
  - destruct (TwoHop.ffaithful_ngx lim) as [N F]. split; [exact N|]. intros w y [Hw _]. exact (F w y Hw).
  - intros x y Hd Ht Hp. apply (K x y Hd); [|exact Hp]. exact (ngx_e2e hops y x Ht).
Qed.

Theorem host_ngx_establish hops lim fuel (Q : list bytes -> Prop) :
  HopsOk hops ->
  Establish (Dn WH s_host) (fk_rel (FRewrite (map (gcomp (map hk_g hops))))) Q ->
  forall ws, Forall WH ws ->
    Forall (fun o => Q (svals s_host o))
      (fwire (TwoHop.fbe_ngx lim) fuel (PSCompose.run (map fhop (map fst (hk_rs hops))) ws)).
Proof.
  intros H E ws Hw. apply (host_ngx_preserve hops lim fuel (fun _ => True) Q H); [apply establish_preserve, E|exact Hw|].
  clear. induction ws; constructor; auto.
Qed.

(** On [WH] the Host field has exactly one value. *)
Lemma dn_wh x : Dn WH s_host x -> exists h, x = [h].
Proof.
  intros (w & [(_ & Hq & _) _] & <-). destruct (qser_ok_ctl_parts _ _ _ Hq) as (_ & _ & _ & _ & H5).
  destruct (host_ok_one _ H5) as [E _]. eexists. exact E.
Qed.

(** The three Host models, one hop each, read by nginx. *)
Theorem host_forward_preserve be R fuel lim (P : list bytes -> Prop) :
  TwoHop.ffaithful_on qw_ok_ctl R be -> HostSeen R ->
  PSCompose.PolicyPres WH (fun w => P (fval s_host w)) (fun o => P (svals s_host o))
    (fun ws => fwire (TwoHop.fbe_ngx lim) fuel (PSCompose.run (map fhop (map fst (hk_rs [(be, R, fuel, fun h => h)]))) ws)).
Proof.
  intros F S. apply (host_ngx_preserve [(be, R, fuel, fun h => h)] lim fuel P P); [constructor; [split; [exact F|split; [exact S|apply gok_id]]|constructor]|].
  intros x y _ E Hp. cbn in E. rewrite map_id in E. subst. exact Hp.
Qed.

Theorem host_normalize_establish be R fuel lim N :
  TwoHop.ffaithful_on qw_ok_ctl R be -> HostSeen R -> GOk N -> (forall h, N (N h) = N h) ->
  forall ws, Forall WH ws ->
    Forall (fun o => map N (svals s_host o) = svals s_host o)
      (fwire (TwoHop.fbe_ngx lim) fuel (PSCompose.run (map fhop (map fst (hk_rs [(be, R, fuel, N)]))) ws)).
Proof.
  intros F S G I. apply (host_ngx_establish [(be, R, fuel, N)] lim fuel (fun y => map N y = y)); [constructor; [split; [exact F|split; [exact S|exact G]]|constructor]|].
  intros x y _ E. cbn in E. subst. rewrite map_map. apply map_ext. exact I.
Qed.

Theorem host_normalize_preserve be R fuel lim N (Q : list bytes -> Prop) :
  TwoHop.ffaithful_on qw_ok_ctl R be -> HostSeen R -> GOk N ->
  PSCompose.PolicyPres WH (fun w => Q (map N (fval s_host w))) (fun o => Q (svals s_host o))
    (fun ws => fwire (TwoHop.fbe_ngx lim) fuel (PSCompose.run (map fhop (map fst (hk_rs [(be, R, fuel, N)]))) ws)).
Proof.
  intros F S G. apply (host_ngx_preserve [(be, R, fuel, N)] lim fuel (fun x => Q (map N x)) Q); [constructor; [split; [exact F|split; [exact S|exact G]]|constructor]|].
  intros x y _ E Hp. cbn in E. subst. exact Hp.
Qed.

Theorem host_config_establish be R fuel lim hv (Q : list bytes -> Prop) :
  TwoHop.ffaithful_on qw_ok_ctl R be -> HostSeen R ->
  field_ok (host_hdr hv) = true -> matchb host_value hv = true -> Q [hv] ->
  forall ws, Forall WH ws ->
    Forall (fun o => Q (svals s_host o))
      (fwire (TwoHop.fbe_ngx lim) fuel (PSCompose.run (map fhop (map fst (hk_rs [(be, R, fuel, fun _ => hv)]))) ws)).
Proof.
  intros F S H1 H2 Hq. apply (host_ngx_establish [(be, R, fuel, fun _ => hv)] lim fuel Q); [constructor; [split; [exact F|split; [exact S|apply gok_const; assumption]]|constructor]|].
  intros x y Hd E. cbn in E. destruct (dn_wh x Hd) as [h ->]. subst. exact Hq.
Qed.

(** Component-level dependence for forwarding: the nginx relay forwards
    a request with Host [b] that the front end did not check, and the
    back end reads [b].  The policy "Host is [a]" holds only because the
    front end checked it. *)
Lemma wh_wq_b : WH (wq h_b).
Proof. split; [apply qw_ok_ctl_wider, wq_ok_b|vm_compute; reflexivity]. Qed.

Definition fwd_hops : list hop4 := [(TwoHop.fbe_ngx 4096, TwoHop.nview_rel, 2, fun h => h)].

Theorem fwd_depends :
  HopsOk fwd_hops /\
  PSCompose.PolicyPres WH (fun w => fval s_host w = [h_a]) (fun o => svals s_host o = [h_a])
    (fun ws => fwire (TwoHop.fbe_ngx 4096) 2 (PSCompose.run (map fhop (map fst (hk_rs fwd_hops))) ws)) /\
  ~ PSCompose.PolicyPres WH (fun _ => True) (fun o => svals s_host o = [h_a])
    (fun ws => fwire (TwoHop.fbe_ngx 4096) 2 (PSCompose.run (map fhop (map fst (hk_rs fwd_hops))) ws)).
Proof.
  assert (H : HopsOk fwd_hops).
  { constructor; [|constructor]. split; [exact (TwoHop.ffaithful_ngx 4096)|split; [exact host_seen_ngx|exact gok_id]]. }
  split; [exact H|split].
  - exact (host_forward_preserve _ _ 2 4096 (fun x => x = [h_a]) (TwoHop.ffaithful_ngx 4096) host_seen_ngx).
  - intros K. assert (O := K [wq h_b] (Forall_cons _ wh_wq_b (Forall_nil _)) (Forall_cons _ I (Forall_nil _))).
    vm_compute in O. inversion O as [|x l Hx _]. discriminate Hx.
Qed.

(** ** PS79: mixed chains *)

Lemma gcomp_app gs gs' h : gcomp (gs ++ gs') h = gcomp gs' (gcomp gs h).
Proof. revert h. induction gs; intros h; cbn; auto. Qed.

(** A chain whose last relay configures the Host establishes every
    policy true of the configured value, whatever ran before it. *)
Theorem mixed_last_config hops be R fuel lim hv (Q : list bytes -> Prop) :
  HopsOk hops -> TwoHop.ffaithful_on qw_ok_ctl R be -> HostSeen R ->
  field_ok (host_hdr hv) = true -> matchb host_value hv = true -> Q [hv] ->
  forall ws, Forall WH ws ->
    Forall (fun o => Q (svals s_host o))
      (fwire (TwoHop.fbe_ngx lim) fuel (PSCompose.run (map fhop (map fst (hk_rs (hops ++ [(be, R, fuel, fun _ => hv)])))) ws)).
Proof.
  intros H F S H1 H2 Hq. apply (host_ngx_establish (hops ++ [(be, R, fuel, fun _ => hv)]) lim fuel Q).
  - apply Forall_app. split; [exact H|constructor; [split; [exact F|split; [exact S|apply gok_const; assumption]]|constructor]].
  - intros x y Hd E. cbn in E. destruct (dn_wh x Hd) as [h ->]. subst.
    rewrite map_app. cbn. rewrite gcomp_app. exact Hq.
Qed.

(** A chain without a configured Host: the RFC relay forwards, the nginx
    relay normalizes with [sq]; on [WH] the composed Host function is
    the identity, so every Host policy is inherited. *)
Theorem mixed_fwd_norm_preserve lim fuel (P : list bytes -> Prop) :
  PSCompose.PolicyPres WH (fun w => P (fval s_host w)) (fun o => P (svals s_host o))
    (fun ws => fwire (TwoHop.fbe_ngx lim) fuel
       (PSCompose.run (map fhop (map fst (hk_rs [(TwoHop.fbe_spec strict, fs_sim, 2, fun h => h);
                                                  (TwoHop.fbe_ngx 4096, TwoHop.nview_rel, 2, sq)]))) ws)).
Proof.
  apply (host_ngx_preserve _ lim fuel P P).
  - constructor; [split; [exact (TwoHop.ffaithful_spec strict)|split; [exact host_seen_spec|exact gok_id]]|].
    constructor; [split; [exact (TwoHop.ffaithful_ngx 4096)|split; [exact host_seen_ngx|exact gok_sq]]|constructor].
  - intros x y Hd E Hp. cbn in E. destruct Hd as (w & [(_ & Hq & _) _] & Ex).
    destruct (qser_ok_ctl_parts _ _ _ Hq) as (_ & _ & _ & _ & H5).
    destruct (host_ok_one _ H5) as [E1 Hv]. unfold fval in Ex. rewrite E1 in Ex. subst x y.
    cbn. rewrite (sq_host _ Hv). exact Hp.
Qed.

Definition mixed_hops : list hop4 :=
  [(TwoHop.fbe_spec strict, fs_sim, 2, fun h => h); (TwoHop.fbe_ngx 4096, TwoHop.nview_rel, 2, fun _ => h_a)].

(** Non-empty instance: the premises hold, a request with Host [b] that
    no front end checked arrives with the configured Host [a]. *)
Theorem mixed_chain_nonempty :
  HopsOk mixed_hops /\ WH (wq h_b) /\
  map (svals s_host) (fwire (TwoHop.fbe_ngx 4096) 2 (PSCompose.run (map fhop (map fst (hk_rs mixed_hops))) [wq h_b])) = [[h_a]] /\
  map fproj (fwire (TwoHop.fbe_ngx 4096) 2 (PSCompose.run (map fhop (map fst (hk_rs mixed_hops))) [wq h_b])) = [qw_view (wq h_b)].
Proof.
  split; [|split; [exact wh_wq_b|split; vm_compute; reflexivity]].
  constructor; [split; [exact (TwoHop.ffaithful_spec strict)|split; [exact host_seen_spec|exact gok_id]]|].
  constructor; [|constructor]. split; [exact (TwoHop.ffaithful_ngx 4096)|split; [exact host_seen_ngx|]].
  apply gok_const; vm_compute; reflexivity.
Qed.

Theorem mixed_establish ws : Forall WH ws ->
  Forall (fun o => svals s_host o = [h_a])
    (fwire (TwoHop.fbe_ngx 4096) 2 (PSCompose.run (map fhop (map fst (hk_rs mixed_hops))) ws)).
Proof.
  apply (mixed_last_config [(TwoHop.fbe_spec strict, fs_sim, 2, fun h => h)] _ _ 2 4096 h_a (fun y => y = [h_a])).
  - constructor; [split; [exact (TwoHop.ffaithful_spec strict)|split; [exact host_seen_spec|exact gok_id]]|constructor].
  - exact (TwoHop.ffaithful_ngx 4096).
  - exact host_seen_ngx.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - reflexivity.
Qed.
