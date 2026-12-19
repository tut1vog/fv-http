(** * Interoperability languages (IL01–IL06, IL08–IL10)

    Given a family [B] of HTTP receivers (back ends, [ReqFwd.backend]),
    which forwarded requests does every member read the same way?  This
    file defines three languages of writes, one per guarantee, and proves
    the basic facts about them.

    - Observation (IL01).  A receiver is observed exactly as in
      [Refine]: per request, the method, the request-target and the
      content ([ReqFwd.qw_view], [Refine.obs]).  Host and the other field
      values are not observed.
    - Receiver family (IL02).  [family]: any index type [ix B] and a
      receiver [rcv B i] per index.  The index type may be empty, finite
      or infinite ([fam_spec] is indexed by every [Spec.Profile]).
    - Three languages, one per row of the layering (IL03–IL05).  For a
      write [w] and every suffix [y] that may follow it on the
      connection, each member of the family, on [qw_bytes w ++ y],
      * [ILw]: either refuses, or reads [qw_view w] and stops at the
        boundary ([r = y]) or closes ([r = []]);
      * [ILs]: accepts, reads [qw_view w], and stops at the boundary or
        closes;
      * [ILp]: accepts, reads [qw_view w], and leaves exactly [y].
      The suffix is quantified, as in [Expect.faithful_close_on]: a
      write that is read correctly when it is alone on the connection is
      not thereby in [ILw] ([ILWitness.single_not_weak]).
    - Compatibility.  [CompatW L B] is the property [Refine.compose]
      consumes: every member is in [Refine.gamma L].  [CompatS] adds
      acceptance; [CompatP] asks for acceptance with the suffix kept.
      Each includes [WF B]: no member reads a request from no input.
    - Inclusions (IL06): [ILp ⊆ ILs ⊆ ILw], [CompatP → CompatS → CompatW].
    - Greatest languages (IL08): [CompatX L B <-> WF B /\ L ⊆ ILX B]; so
      under [WF B] each [ILX B] is the greatest compatible language, hence
      maximal and unique up to extensional equality; compatibility is
      closed under arbitrary unions, which is why maximal and greatest
      coincide here (they do not in general: [ILWitness.maximal_not_greatest]).
      Without [WF B] no language is compatible, not even the empty one.
      These are basic properties: they follow by unfolding.
    - Family antitonicity (IL09): a larger family has smaller languages;
      the language of a disjoint sum of families is the intersection;
      the empty family's languages are every write.  [ILw] and [gamma]
      form an antitone Galois connection between languages and families.
    - Composition (IL10): [il_compose] instantiates [Refine.compose] for
      every member of the family; [ils_progress] and [ilp_exact] are what
      the two stronger layers add on a connection (the first forwarded
      request is read; every forwarded request is read).  Instances:
      [ctl_weak_spec], [ok_pers_spec], [dev_weak_ngx_hap].

    Witnesses for strictness and the vacuity cases are in [ILWitness]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd ReqFwdDev Expect Refine.
Import ListNotations.

(** ** Languages *)

Definition lang := qwrite -> Prop.

Definition sub (L L' : lang) : Prop := forall w, L w -> L' w.
Definition lequiv (L L' : lang) : Prop := sub L L' /\ sub L' L.

Definition lempty : lang := fun _ => False.
Definition lall : lang := fun _ => True.
Definition linter (L L' : lang) : lang := fun w => L w /\ L' w.

(** ** IL02: receiver families *)

Record family := mkFam { ix : Type; rcv : ix -> backend }.

(** No member reads a request from no input. *)
Definition WF (B : family) : Prop := forall i, rcv B i [] = None.

(** [B] is a subfamily of [B']: every member of [B] is, as a function,
    a member of [B'].  Pointwise equality avoids functional
    extensionality. *)
Definition fsub (B B' : family) : Prop :=
  forall i, exists j, forall x, rcv B' j x = rcv B i x.

Definition fempty : family := mkFam Empty_set (fun e => match e with end).
Definition fone (be : backend) : family := mkFam unit (fun _ => be).
Definition fplus (B B' : family) : family :=
  mkFam (ix B + ix B')%type (fun s => match s with inl i => rcv B i | inr j => rcv B' j end).

(** ** IL03–IL05: one receiver, one write *)

(** Weak: refuse, or read [w] and stop at the boundary or close.  The
    body is the one of [Expect.faithful_close_on], for one write. *)
Definition weak_at (be : backend) (w : qwrite) : Prop :=
  forall y,
    match be (qw_bytes w ++ y) with
    | Some (m, t, b, r) => m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ (r = y \/ r = [])
    | None => True
    end.

(** Strong: in addition, never refuse. *)
Definition strong_at (be : backend) (w : qwrite) : Prop :=
  weak_at be w /\ forall y, be (qw_bytes w ++ y) <> None.

(** Persistent: accept, read [w], leave exactly what followed. *)
Definition pers_at (be : backend) (w : qwrite) : Prop :=
  forall y, be (qw_bytes w ++ y) = Some (qw_m w, qw_t w, qw_body w, y).

Definition ILw (B : family) : lang := fun w => forall i, weak_at (rcv B i) w.
Definition ILs (B : family) : lang := fun w => forall i, strong_at (rcv B i) w.
Definition ILp (B : family) : lang := fun w => forall i, pers_at (rcv B i) w.

(** ** Compatibility of a language with a family *)

Definition CompatW (L : lang) (B : family) : Prop := forall i, gamma L (rcv B i).

Definition CompatS (L : lang) (B : family) : Prop :=
  CompatW L B /\ forall i w y, L w -> rcv B i (qw_bytes w ++ y) <> None.

Definition CompatP (L : lang) (B : family) : Prop :=
  WF B /\ forall i w y, L w -> rcv B i (qw_bytes w ++ y) = Some (qw_m w, qw_t w, qw_body w, y).

(** ** IL01: the layers in terms of the existing definitions *)

(** [gamma] is [ILw] of a one-member family, plus [WF]. *)
Theorem weak_iff_gamma W be :
  gamma W be <-> be [] = None /\ sub W (weak_at be).
Proof.
  unfold gamma, faithful_close_on, sub, weak_at. split.
  - intros [Hn Hf]. split; [exact Hn|]. intros w Hw y. exact (Hf w y Hw).
  - intros [Hn Hf]. split; [exact Hn|]. intros w y Hw. exact (Hf w Hw y).
Qed.

(** [ReqFwdDev.faithful_on] is the no-close variant; with acceptance it
    is the persistent layer. *)
Theorem pers_iff_faithful_accept L be :
  (be [] = None /\ sub L (pers_at be)) <->
  (faithful_on L be /\ forall w y, L w -> be (qw_bytes w ++ y) <> None).
Proof.
  unfold faithful_on, sub, pers_at. split.
  - intros [Hn Hp]. split; [split; [exact Hn|]|].
    + intros w y Hw. rewrite (Hp w Hw y). auto.
    + intros w y Hw. rewrite (Hp w Hw y). discriminate.
  - intros [[Hn Hf] Ha]. split; [exact Hn|]. intros w Hw y.
    specialize (Hf w y Hw). specialize (Ha w y Hw).
    destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|]; [|congruence].
    destruct Hf as (-> & -> & -> & ->). reflexivity.
Qed.

(** ** IL06: inclusions *)

Lemma pers_strong be w : pers_at be w -> strong_at be w.
Proof.
  intros H. split.
  - intros y. rewrite (H y). auto.
  - intros y. rewrite (H y). discriminate.
Qed.

Lemma strong_weak be w : strong_at be w -> weak_at be w.
Proof. intros [H _]. exact H. Qed.

Theorem ILp_ILs B : sub (ILp B) (ILs B).
Proof. intros w H i. apply pers_strong, H. Qed.

Theorem ILs_ILw B : sub (ILs B) (ILw B).
Proof. intros w H i. apply strong_weak, H. Qed.

Theorem ILp_ILw B : sub (ILp B) (ILw B).
Proof. intros w H. apply ILs_ILw, ILp_ILs, H. Qed.

(** ** IL08: compatibility is inclusion in the language *)

Theorem compatW_iff L B : CompatW L B <-> WF B /\ sub L (ILw B).
Proof.
  split.
  - intros H. split; [intros i; exact (proj1 (H i))|].
    intros w Hw i. apply (proj1 (weak_iff_gamma L (rcv B i)) (H i)), Hw.
  - intros [Hn Hs] i. apply weak_iff_gamma. split; [apply Hn|].
    intros w Hw. apply Hs, Hw.
Qed.

Theorem compatS_iff L B : CompatS L B <-> WF B /\ sub L (ILs B).
Proof.
  split.
  - intros [Hw Ha]. apply compatW_iff in Hw as [Hn Hs]. split; [exact Hn|].
    intros w Hl i. split; [apply Hs, Hl|]. intros y. apply Ha, Hl.
  - intros [Hn Hs]. split.
    + apply compatW_iff. split; [exact Hn|]. intros w Hl. apply ILs_ILw, Hs, Hl.
    + intros i w y Hl. apply (Hs w Hl i).
Qed.

Theorem compatP_iff L B : CompatP L B <-> WF B /\ sub L (ILp B).
Proof.
  split.
  - intros [Hn Hp]. split; [exact Hn|]. intros w Hl i y. apply Hp, Hl.
  - intros [Hn Hs]. split; [exact Hn|]. intros i w y Hl. apply (Hs w Hl i).
Qed.

Corollary compatP_S L B : CompatP L B -> CompatS L B.
Proof.
  intros H. apply compatP_iff in H as [Hn Hs]. apply compatS_iff.
  split; [exact Hn|]. intros w Hl. apply ILp_ILs, Hs, Hl.
Qed.

Corollary compatS_W L B : CompatS L B -> CompatW L B.
Proof. intros [H _]. exact H. Qed.

Corollary compatP_faithful L B : CompatP L B -> forall i, faithful_on L (rcv B i).
Proof.
  intros H i. apply compatP_iff in H as [Hn Hs].
  apply (proj1 (pers_iff_faithful_accept L (rcv B i))). split; [apply Hn|].
  intros w Hl. apply (Hs w Hl i).
Qed.

(** *** Greatest and maximal, in general *)

Section Order.
  Variable U : Type.
  Variable C : (U -> Prop) -> Prop.

  Definition usub (L L' : U -> Prop) : Prop := forall u, L u -> L' u.

  (** Greatest: compatible, and contains every compatible language. *)
  Definition greatest (L : U -> Prop) : Prop := C L /\ forall L', C L' -> usub L' L.

  (** Maximal: compatible, and no compatible language strictly above. *)
  Definition maximal (L : U -> Prop) : Prop :=
    C L /\ forall L', C L' -> usub L L' -> usub L' L.

  Definition union_closed : Prop :=
    forall (J : Type) (Ls : J -> U -> Prop), (forall j, C (Ls j)) -> C (fun u => exists j, Ls j u).

  Lemma greatest_maximal L : greatest L -> maximal L.
  Proof. intros [Hc Hg]. split; [exact Hc|]. intros L' H' _. apply Hg, H'. Qed.

  Lemma greatest_unique L L' : greatest L -> greatest L' -> usub L L' /\ usub L' L.
  Proof. intros [H1 G1] [H2 G2]. split; [apply G2, H1|apply G1, H2]. Qed.

  (** Under union closure a maximal language is the greatest one. *)
  Lemma maximal_greatest L : union_closed -> maximal L -> greatest L.
  Proof.
    intros Hu [Hc Hm]. split; [exact Hc|]. intros L' H'.
    set (Lu := fun u => exists b : bool, (if b then L else L') u).
    assert (Cu : C Lu) by (apply (Hu bool (fun b => if b then L else L')); intros []; assumption).
    assert (Sub : usub L Lu) by (intros u Hl; exists true; exact Hl).
    intros u Hl'. apply (Hm Lu Cu Sub). exists false. exact Hl'.
  Qed.
End Order.

Arguments usub {U}.
Arguments greatest {U}.
Arguments maximal {U}.
Arguments union_closed {U}.

(** *** IL08 for the three layers *)

(** The empty-union case needs [WF B] separately: [CompatW L B] contains
    [WF B], and an empty union gives no [L] to read it from. *)
Lemma compatW_union B : WF B -> union_closed (fun L => CompatW L B).
Proof.
  intros Hn J Ls H. apply compatW_iff. split; [exact Hn|].
  intros w (j & Hj). apply (proj2 (proj1 (compatW_iff _ B) (H j))), Hj.
Qed.

Lemma compatS_union B : WF B -> union_closed (fun L => CompatS L B).
Proof.
  intros Hn J Ls H. apply compatS_iff. split; [exact Hn|].
  intros w (j & Hj). apply (proj2 (proj1 (compatS_iff _ B) (H j))), Hj.
Qed.

Lemma compatP_union B : WF B -> union_closed (fun L => CompatP L B).
Proof.
  intros Hn J Ls H. apply compatP_iff. split; [exact Hn|].
  intros w (j & Hj). apply (proj2 (proj1 (compatP_iff _ B) (H j))), Hj.
Qed.

Theorem ILw_compat B : WF B -> CompatW (ILw B) B.
Proof. intros Hn. apply compatW_iff. split; [exact Hn|]. intros w H; exact H. Qed.

Theorem ILs_compat B : WF B -> CompatS (ILs B) B.
Proof. intros Hn. apply compatS_iff. split; [exact Hn|]. intros w H; exact H. Qed.

Theorem ILp_compat B : WF B -> CompatP (ILp B) B.
Proof. intros Hn. apply compatP_iff. split; [exact Hn|]. intros w H; exact H. Qed.

Theorem ILw_greatest B L : CompatW L B -> sub L (ILw B).
Proof. intros H. exact (proj2 (proj1 (compatW_iff L B) H)). Qed.

Theorem ILs_greatest B L : CompatS L B -> sub L (ILs B).
Proof. intros H. exact (proj2 (proj1 (compatS_iff L B) H)). Qed.

Theorem ILp_greatest B L : CompatP L B -> sub L (ILp B).
Proof. intros H. exact (proj2 (proj1 (compatP_iff L B) H)). Qed.

Theorem ILw_is_greatest B : WF B -> greatest (fun L => CompatW L B) (ILw B).
Proof. intros Hn. split; [apply ILw_compat, Hn|]. intros L H. apply ILw_greatest, H. Qed.

Theorem ILs_is_greatest B : WF B -> greatest (fun L => CompatS L B) (ILs B).
Proof. intros Hn. split; [apply ILs_compat, Hn|]. intros L H. apply ILs_greatest, H. Qed.

Theorem ILp_is_greatest B : WF B -> greatest (fun L => CompatP L B) (ILp B).
Proof. intros Hn. split; [apply ILp_compat, Hn|]. intros L H. apply ILp_greatest, H. Qed.

(** Uniqueness: any greatest compatible language, and any maximal one,
    is [ILX B] up to extensional equality. *)
Theorem ILw_unique B L : WF B -> maximal (fun L => CompatW L B) L -> lequiv L (ILw B).
Proof.
  intros Hn Hm. apply (maximal_greatest _ _ L (compatW_union B Hn)) in Hm.
  exact (greatest_unique _ _ _ _ Hm (ILw_is_greatest B Hn)).
Qed.

Theorem ILs_unique B L : WF B -> maximal (fun L => CompatS L B) L -> lequiv L (ILs B).
Proof.
  intros Hn Hm. apply (maximal_greatest _ _ L (compatS_union B Hn)) in Hm.
  exact (greatest_unique _ _ _ _ Hm (ILs_is_greatest B Hn)).
Qed.

Theorem ILp_unique B L : WF B -> maximal (fun L => CompatP L B) L -> lequiv L (ILp B).
Proof.
  intros Hn Hm. apply (maximal_greatest _ _ L (compatP_union B Hn)) in Hm.
  exact (greatest_unique _ _ _ _ Hm (ILp_is_greatest B Hn)).
Qed.

(** *** Vacuity: empty input, empty language, empty family *)

(** A member that reads a request from no input rules out every
    language, the empty one included: there is then no greatest
    compatible language at all. *)
Theorem not_WF_no_compat B i L : rcv B i [] <> None -> ~ CompatW L B.
Proof. intros Hi H. apply Hi, (proj1 (H i)). Qed.

(** The empty language is compatible exactly when [WF B], at every
    layer.  So compatibility of a language says nothing about what is
    accepted. *)
Theorem empty_compat B :
  (CompatW lempty B <-> WF B) /\ (CompatS lempty B <-> WF B) /\ (CompatP lempty B <-> WF B).
Proof.
  split; [|split].
  - rewrite compatW_iff. split; [intros []; auto|intros H; split; [exact H|intros _ []]].
  - rewrite compatS_iff. split; [intros []; auto|intros H; split; [exact H|intros _ []]].
  - rewrite compatP_iff. split; [intros []; auto|intros H; split; [exact H|intros _ []]].
Qed.

(** The empty family: every write is in every layer, and every language
    is compatible.  None of this is a guarantee about a receiver. *)
Theorem fempty_all : WF fempty /\ lequiv (ILw fempty) lall /\ lequiv (ILs fempty) lall /\
  lequiv (ILp fempty) lall.
Proof.
  split; [intros []|]. split; [|split]; split; intros w _; (exact I || intros []).
Qed.

(** ** IL09: family antitonicity *)

Lemma weak_at_ext be be' w : (forall x, be x = be' x) -> weak_at be w -> weak_at be' w.
Proof. intros E H y. rewrite <- E. apply H. Qed.

Lemma strong_at_ext be be' w : (forall x, be x = be' x) -> strong_at be w -> strong_at be' w.
Proof.
  intros E [H1 H2]. split; [apply (weak_at_ext be be' w E H1)|]. intros y. rewrite <- E. apply H2.
Qed.

Lemma pers_at_ext be be' w : (forall x, be x = be' x) -> pers_at be w -> pers_at be' w.
Proof. intros E H y. rewrite <- E. apply H. Qed.

Theorem ILw_antitone B B' : fsub B B' -> sub (ILw B') (ILw B).
Proof. intros Hs w H i. destruct (Hs i) as (j & E). apply (weak_at_ext _ _ w E), H. Qed.

Theorem ILs_antitone B B' : fsub B B' -> sub (ILs B') (ILs B).
Proof. intros Hs w H i. destruct (Hs i) as (j & E). apply (strong_at_ext _ _ w E), H. Qed.

Theorem ILp_antitone B B' : fsub B B' -> sub (ILp B') (ILp B).
Proof. intros Hs w H i. destruct (Hs i) as (j & E). apply (pers_at_ext _ _ w E), H. Qed.

Theorem WF_antitone B B' : fsub B B' -> WF B' -> WF B.
Proof. intros Hs Hn i. destruct (Hs i) as (j & E). rewrite <- E. apply Hn. Qed.

(** Compatibility with a larger family implies compatibility with a
    smaller one. *)
Theorem compatW_antitone B B' L : fsub B B' -> CompatW L B' -> CompatW L B.
Proof.
  intros Hs H. apply compatW_iff in H as [Hn Hl]. apply compatW_iff.
  split; [apply (WF_antitone B B' Hs Hn)|]. intros w Hw. apply (ILw_antitone B B' Hs), Hl, Hw.
Qed.

Lemma fsub_plus_l B B' : fsub B (fplus B B').
Proof. intros i. exists (inl i). reflexivity. Qed.

Lemma fsub_plus_r B B' : fsub B' (fplus B B').
Proof. intros j. exists (inr j). reflexivity. Qed.

(** Joining two families intersects their languages. *)
Theorem ILw_plus B B' : lequiv (ILw (fplus B B')) (linter (ILw B) (ILw B')).
Proof.
  split.
  - intros w H. split; [apply (ILw_antitone _ _ (fsub_plus_l B B'))|apply (ILw_antitone _ _ (fsub_plus_r B B'))]; exact H.
  - intros w [H1 H2] [i|j]; [apply H1|apply H2].
Qed.

Theorem ILs_plus B B' : lequiv (ILs (fplus B B')) (linter (ILs B) (ILs B')).
Proof.
  split.
  - intros w H. split; [apply (ILs_antitone _ _ (fsub_plus_l B B'))|apply (ILs_antitone _ _ (fsub_plus_r B B'))]; exact H.
  - intros w [H1 H2] [i|j]; [apply H1|apply H2].
Qed.

Theorem ILp_plus B B' : lequiv (ILp (fplus B B')) (linter (ILp B) (ILp B')).
Proof.
  split.
  - intros w H. split; [apply (ILp_antitone _ _ (fsub_plus_l B B'))|apply (ILp_antitone _ _ (fsub_plus_r B B'))]; exact H.
  - intros w [H1 H2] [i|j]; [apply H1|apply H2].
Qed.

(** *** The Galois connection between languages and families *)

(** Every receiver in [gamma L], as a family indexed by those receivers. *)
Definition gfam (L : lang) : family := mkFam {be : backend | gamma L be} (fun s => proj1_sig s).

Lemma gamma_ext L be be' : (forall x, be x = be' x) -> gamma L be -> gamma L be'.
Proof.
  intros E H. apply weak_iff_gamma in H as [Hn Hs]. apply weak_iff_gamma.
  split; [rewrite <- E; exact Hn|]. intros w Hw. apply (weak_at_ext be be' w E), Hs, Hw.
Qed.

(** [L ⊆ ILw B] (with [WF B]) iff [B] is a subfamily of [gamma L]:
    [ILw] and [gamma] are the two polars of the relation [weak_at]
    restricted to well-formed receivers. *)
Theorem il_galois L B : (WF B /\ sub L (ILw B)) <-> fsub B (gfam L).
Proof.
  rewrite <- compatW_iff. split.
  - intros H i. exists (exist _ (rcv B i) (H i)). reflexivity.
  - intros H i. destruct (H i) as ([be Hbe] & E). cbn in E. exact (gamma_ext L be _ E Hbe).
Qed.

(** The two closure properties of the connection. *)
Corollary il_gamma_unit L : sub L (ILw (gfam L)).
Proof. intros w Hw [be Hbe]. cbn. apply (proj1 (weak_iff_gamma L be) Hbe), Hw. Qed.

Corollary il_gamma_counit B : WF B -> fsub B (gfam (ILw B)).
Proof. intros Hn. apply il_galois. split; [exact Hn|]. intros w H; exact H. Qed.

(** [ILw ∘ gamma ∘ ILw = ILw] on well-formed families. *)
Corollary il_gamma_il B : WF B -> lequiv (ILw (gfam (ILw B))) (ILw B).
Proof.
  intros Hn. split; [apply ILw_antitone, il_gamma_counit, Hn|apply il_gamma_unit].
Qed.

(** ** IL10: composition *)

(** A front end writing inside the weak language of a well-formed family
    is safe behind every member: [Refine.compose] once per member. *)
Theorem il_compose (F : lang) B :
  WF B -> sub F (ILw B) -> forall i, NoSmuggle F (rcv B i).
Proof.
  intros Hn Hs i. apply (compose F (ILw B)); [exact Hs|]. apply (ILw_compat B Hn).
Qed.

(** The same through any compatible [W]: [CompatW] is what [compose]
    needs, for every member at once. *)
Theorem compat_compose (F W : lang) B :
  sub F W -> CompatW W B -> forall i, NoSmuggle F (rcv B i).
Proof. intros Hs H i. apply (compose F W); [exact Hs|apply H]. Qed.

(** Strong: on a connection whose first request is in [ILs B], every
    member reads that request.  [NoSmuggle] alone allows reading nothing
    ([ILWitness.weak_no_progress]). *)
Theorem ils_progress B i fuel w ws :
  ILs B w -> exists rest, observed (rcv B i) (S fuel) (w :: ws) = qw_view w :: rest.
Proof.
  intros H. destruct (H i) as [Hw Ha]. specialize (Hw (qstream ws)). specialize (Ha (qstream ws)).
  unfold observed. change (qstream (w :: ws)) with (qw_bytes w ++ qstream ws). cbn [be_stream].
  destruct (rcv B i (qw_bytes w ++ qstream ws)) as [[[[m t] b] r]|] eqn:E; [|exfalso; exact (Ha eq_refl)].
  destruct Hw as (-> & -> & -> & _). eexists. reflexivity.
Qed.

(** Hence, with [compose], the observed prefix is non-empty. *)
Theorem ils_compose_progress B i fuel w ws :
  WF B -> Forall (ILs B) (w :: ws) ->
  exists k, 1 <= k <= length (w :: ws) /\ observed (rcv B i) (S fuel) (w :: ws) = forwarded (firstn k (w :: ws)).
Proof.
  intros Hn Hf. assert (Hw : ILs B w) by (inversion Hf; assumption).
  destruct (il_compose (ILs B) B Hn (ILs_ILw B) i (S fuel) (w :: ws) Hf) as (k & Hk & E).
  destruct (ils_progress B i fuel w ws Hw) as (rest & E').
  destruct k as [|k]; [rewrite E' in E; cbn in E; discriminate E|].
  exists (S k). unfold forwarded in Hk. rewrite length_map in Hk. split; [lia|]. unfold forwarded in *. rewrite firstn_map in E. exact E.
Qed.

(** Persistent: every forwarded request is read, in order, up to the
    fuel; nothing else is read. *)
Theorem ilp_stream be fuel : forall ws,
  be [] = None -> Forall (pers_at be) ws ->
  be_stream be fuel (qstream ws) = map qw_view (firstn fuel ws).
Proof.
  induction fuel as [|f IH]; intros ws Hn Hf; [reflexivity|].
  destruct ws as [|w ws]; [cbn; rewrite Hn; reflexivity|].
  inversion Hf as [|? ? Hw Hws]; subst.
  change (qstream (w :: ws)) with (qw_bytes w ++ qstream ws). cbn [be_stream]. rewrite (Hw (qstream ws)).
  cbn. f_equal. apply IH; assumption.
Qed.

Theorem ilp_exact B i fuel ws :
  WF B -> Forall (ILp B) ws -> length ws <= fuel ->
  observed (rcv B i) fuel ws = forwarded ws.
Proof.
  intros Hn Hf Hl. unfold observed, forwarded. rewrite (ilp_stream (rcv B i) fuel ws (Hn i)).
  - rewrite firstn_all2; [reflexivity|exact Hl].
  - eapply Forall_impl; [|exact Hf]. intros w H. apply H.
Qed.

(** *** Instances *)

(** Every RFC profile, as a family indexed by [Profile]. *)
Definition fam_spec : family := mkFam Profile be_spec.

Lemma WF_spec : WF fam_spec.
Proof. intros q. exact (proj1 (faithful_spec q)). Qed.

(** The CTL-widened writes are in the weak language of all profiles
    (some profiles reject CTL, so not in the strong one). *)
Theorem ctl_weak_spec : sub qw_ok_ctl (ILw fam_spec).
Proof.
  apply ILw_greatest. intros q. apply faithful_close_wider, faithful_ctl_spec.
Qed.

(** The writer's own writes are in the persistent language of all
    profiles: every profile accepts them and stops at the boundary. *)
Theorem ok_pers_spec : sub qw_ok (ILp fam_spec).
Proof.
  intros [hx m t fs fr body] (Hx & Hok & Hfr) q y.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in Hx, Hok, Hfr.
  change (rcv fam_spec q) with (be_spec q). unfold be_spec, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  destruct (qser_all_profiles q hx m t fs fr body y Hx Hok Hfr) as (r' & c' & E & Hm & Ht & Hb).
  rewrite E, Hm, Ht, Hb. reflexivity.
Qed.

(** The nginx models (every buffer limit) and the HAProxy model: the
    widened deviation writes are in their weak language. *)
Definition fam_ngx_hap : family :=
  mkFam (option nat) (fun o => match o with Some lim => be_ngx lim | None => be_hap end).

Lemma WF_ngx_hap : WF fam_ngx_hap.
Proof. intros [lim|]; reflexivity. Qed.

Theorem dev_weak_ngx_hap : sub qw_ok_dev (ILw fam_ngx_hap).
Proof.
  apply ILw_greatest. intros [lim|]; apply faithful_close_wider; [apply faithful_dev_ngx|apply faithful_dev_hap].
Qed.
