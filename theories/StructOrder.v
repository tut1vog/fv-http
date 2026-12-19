(** * Profile v2: structured order and optimal approximation (BV01–BV10)

    BS has a least extended acceptance language; BU proves lifecycle
    safety against a structured reference parser.  BV studies the order on
    structured references and what is lost when the acceptance language
    is replaced by a parser that also fixes the request, the rest and the
    close decision.

    - BV01 [ResidualExact]; [ext_model_sub]: the extended reference never
      accepts more than [A(P) ∪ gamma(S)]; [ext_model_lang_iff]: under
      [ResLegal] it accepts exactly that iff the residual reader is
      exact; [ext_model_lang_strict]: a legal reader that is not exact.
    - BV02 [ext_contract_iff]: [ExtContract] is exactly [SRefinesSim]
      towards the extended reference; the per-input choice only splits
      the implementation's proof.
      [compatible_not_necessary]: [Compatible] is sufficient for
      [comp_wfp], not necessary.
    - BV03 [SLe] (the structured preorder: [SRefinesSim] to [rel_of M]),
      [sle_refl], [sle_trans], [SEq].
    - BV04 [sle_lang]: it implies inclusion of the acceptance languages.
    - BV05 [SLeast], [SMinimal] relative to a class [H] of allowed
      references; [self_least]: if [H] contains [I] itself, [I] is a
      least reference, so [H] must be fixed in advance; [ExtClass]: the
      extended references over a fixed domain and reader set.
    - BV06 [no_common_upper]: two well-formed parsers with the same
      language and the same boundaries but different requests have no
      common upper bound in [SLe], although their languages have one.
    - BV07 [RLe], [runion], [rinter]: on relations the union is an upper
      bound and keeps stability and consumed-prefix sufficiency, but not
      functionality ([runion_not_functional]); the intersection is a
      lower bound and keeps functionality.
    - BV08 [sleast_unique] (up to [SEq]), [sleast_minimal],
      [minimal_not_least]: two minimal references and no least one.
    - BV09 [LangLeast]; [lang_below_struct]: the least language is
      contained in the language of the least structured reference;
      [struct_price]: the inclusion can be strict.
    - BV10 [zq]: [zp] that closes after every request; it differs from
      its reference, has a non-empty residual, and [zq_ext_contract] feeds
      BU's [ext_life_secure] (bridge/theories/ExtInstance.v).

    Not claimed: computability of least references, a weaker necessary
    condition for [comp_wfp].  Profile v1 is unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun CloseExec H1Infer Coverage Mono BehaviourOrder Approximation
  ImplContract Expressiveness CoreResidual ResidualDomain ParserSpace PrefixSufficient StreamRealize ExtContract.
Import ListNotations.

(** ** BV01: exact residual readers *)

Definition ResidualExact (G : bytes -> bool) (Mr : parser) : Prop := forall x, acc (Mr x) = G x.

Theorem ext_model_sub b G Mr : (forall x, acc (Mr x) = true -> G x = true) ->
  forall x, acc (ext_model b G Mr x) = true -> facc b x || G x = true.
Proof.
  intros A x H. unfold ext_model, compose in H. destruct (G x) eqn:Gx; [apply orb_true_r|].
  rewrite orb_false_r. exact H.
Qed.

Theorem ext_model_exact b G Mr : ResidualExact G Mr -> forall x, acc (ext_model b G Mr x) = facc b x || G x.
Proof.
  intros E x. unfold ext_model, compose. destruct (G x) eqn:Gx.
  - rewrite E, Gx, orb_true_r. reflexivity.
  - rewrite orb_false_r. reflexivity.
Qed.

Theorem ext_model_lang_iff D S b Mr : ResLegal (gamma D S) Mr ->
  ((forall x, acc (ext_model b (gamma D S) Mr x) = eacc D (b, S) x) <-> ResidualExact (gamma D S) Mr).
Proof.
  intros [_ A]. split.
  - intros E x. specialize (E x). unfold ext_model, compose, eacc in E. cbn [fst snd] in E.
    destruct (gamma D S x) eqn:Gx.
    + rewrite orb_true_r in E. exact E.
    + destruct (acc (Mr x)) eqn:M; [rewrite (A x M) in Gx; discriminate|reflexivity].
  - intros E x. exact (ext_model_exact b _ Mr E x).
Qed.

(** A legal reader that reads nothing: the reference accepts strictly
    less than [A(P) ∪ gamma(S)]. *)
Theorem ext_model_lang_strict :
  ResLegal (gamma rd_nul s0) wait_all /\
  acc (ext_model lenient (gamma rd_nul s0) wait_all [x00]) = false /\ eacc rd_nul (lenient, s0) [x00] = true.
Proof.
  split; [split; [exact wait_all_wfp|intros x H; discriminate]|].
  split; [unfold ext_model, compose; rewrite gamma_nul_cons; reflexivity|].
  unfold eacc. cbn [fst snd]. rewrite gamma_nul_cons, orb_true_r. reflexivity.
Qed.

Lemma wfp_ext P Q : (forall x, P x = Q x) -> WellFormedPlus P -> WellFormedPlus Q.
Proof.
  intros E [[Su [Pr [SA SR]]] Cp]. split; [split; [|split; [|split]]|].
  - intros x r rest c H. rewrite <- E in H. exact (Su _ _ _ _ H).
  - intros x r rest c H. rewrite <- E in H. exact (Pr _ _ _ _ H).
  - intros x y r rest c H. rewrite <- E in H. rewrite <- E. exact (SA _ _ _ _ _ H).
  - intros x y s H. rewrite <- E in H. rewrite <- E. exact (SR _ _ _ H).
  - intros x r rest c u H Hx. rewrite <- E in H. rewrite <- E. exact (Cp _ _ _ _ _ H Hx).
Qed.

(** ** BV02 *)

Theorem ext_contract_iff D S Mr I b : ExtContract D S Mr I b <-> SRefinesSim I (rel_of (ext_model b (gamma D S) Mr)).
Proof.
  split; [exact (ext_contract_sim D S Mr I b)|]. intros H. exists (fun _ => b). split; [intros x _ i _ F; exact F|].
  intros x r rest c E. destruct (H _ _ _ _ E) as (r' & c' & M & Sm & Cc). unfold rel_of, ext_model, compose in M.
  destruct (gamma D S x) eqn:Gx.
  - right. split; [reflexivity|]. exists r', c'. auto.
  - left. exists r', c'. auto.
Qed.

(** [Compatible] is not necessary: the same parser on both sides. *)
Theorem compatible_not_necessary :
  WellFormedPlus (compose short (take_one req_a false) (take_one req_a false)) /\
  ~ Compatible short (take_one req_a false) (take_one req_a false).
Proof.
  split.
  - assert (E : forall x, compose short (take_one req_a false) (take_one req_a false) x = take_one req_a false x)
      by (intros x; unfold compose; destruct (short x); reflexivity).
    apply (wfp_ext (take_one req_a false)); [intros x; symmetry; apply E|apply take_one_wfp].
  - intros [K _]. specialize (K [x41] [x41] eq_refl eq_refl). discriminate.
Qed.

(** ** BV03, BV04: the structured preorder *)

Definition SLe (I M : parser) : Prop := SRefinesSim I (rel_of M).
Definition SEq (I M : parser) : Prop := SLe I M /\ SLe M I.

Theorem sle_refl I : SLe I I.
Proof. intros x r rest c E. exists r, c. split; [exact E|split; [apply req_sim_refl|auto]]. Qed.

Theorem sle_trans I J K : SLe I J -> SLe J K -> SLe I K.
Proof.
  intros H1 H2 x r rest c E. destruct (H1 _ _ _ _ E) as (r1 & c1 & E1 & S1 & C1).
  destruct (H2 _ _ _ _ E1) as (r2 & c2 & E2 & S2 & C2). exists r2, c2.
  split; [exact E2|split; [exact (req_sim_trans _ _ _ S1 S2)|auto]].
Qed.

Theorem sle_lang I M : SLe I M -> forall x, acc (I x) = true -> acc (M x) = true.
Proof.
  intros H x A. apply acc_true in A as (r & rest & c & E). destruct (H _ _ _ _ E) as (r' & c' & M' & _).
  unfold rel_of in M'. rewrite M'. reflexivity.
Qed.

(** ** BV05: classes of references *)

Definition SLeast (H : parser -> Prop) (I M : parser) : Prop :=
  H M /\ SLe I M /\ forall M', H M' -> SLe I M' -> SLe M M'.

Definition SMinimal (H : parser -> Prop) (I M : parser) : Prop :=
  H M /\ SLe I M /\ forall M', H M' -> SLe I M' -> SLe M' M -> SLe M M'.

(** If the class contains the implementation, the implementation itself
    is a least reference: the question is only meaningful for a class
    fixed in advance. *)
Theorem self_least (H : parser -> Prop) I : H I -> SLeast H I I.
Proof. intros HI. split; [exact HI|split; [apply sle_refl|intros M' _ L; exact L]]. Qed.

(** The extended references over a domain [D] with residual readers from
    a fixed set [Rs]. *)
Definition ExtClass (D : RDom) (Rs : parser -> Prop) (M : parser) : Prop :=
  exists b S Mr, Rs Mr /\ WellFormedPlus Mr /\ Compatible (gamma D S) (spec b) Mr /\
    forall x, M x = ext_model b (gamma D S) Mr x.

Theorem extclass_wfp D Rs M : ExtClass D Rs M -> WellFormedPlus M.
Proof.
  intros (b & S & Mr & _ & W & C & E). apply (wfp_ext (ext_model b (gamma D S) Mr)); [intros x; symmetry; apply E|].
  exact (ext_model_wfp b _ Mr W C).
Qed.

Theorem extclass_contract D Rs I M : ExtClass D Rs M -> SLe I M ->
  exists b S Mr, ExtContract D S Mr I b.
Proof.
  intros (b & S & Mr & _ & _ & _ & E) L. exists b, S, Mr. apply ext_contract_iff.
  intros x r rest c Ix. destruct (L _ _ _ _ Ix) as (r' & c' & M' & Sm & Cc). exists r', c'.
  unfold rel_of in *. rewrite <- E. auto.
Qed.

(** ** BV06: no common deterministic upper bound *)

Theorem no_common_upper :
  WellFormedPlus (take_one req_a false) /\ WellFormedPlus (take_one req_b false) /\
  (forall x, acc (take_one req_a false x) = acc (take_one req_b false x)) /\
  ~ exists M, SLe (take_one req_a false) M /\ SLe (take_one req_b false) M.
Proof.
  split; [apply take_one_wfp|]. split; [apply take_one_wfp|]. split; [intros [|a x]; reflexivity|].
  intros (M & L1 & L2). destruct (L1 [x41] req_a [] false eq_refl) as (r1 & c1 & E1 & S1 & _).
  destruct (L2 [x41] req_b [] false eq_refl) as (r2 & c2 & E2 & S2 & _). unfold rel_of in E1, E2.
  rewrite E1 in E2. injection E2 as <- _. apply req_a_b. exact (req_sim_trans _ _ _ S1 (req_sim_sym _ _ S2)).
Qed.

(** ** BV07: relations *)

Definition RLe (R1 R2 : SRel) : Prop :=
  forall x r rest c, R1 x r rest c -> exists r' c', R2 x r' rest c' /\ req_sim r r' /\ (c' = true -> c = true).

Definition runion (R1 R2 : SRel) : SRel := fun x r rest c => R1 x r rest c \/ R2 x r rest c.
Definition rinter (R1 R2 : SRel) : SRel := fun x r rest c => R1 x r rest c /\ R2 x r rest c.

Definition RStable (R : SRel) : Prop := forall x y r rest c, R x r rest c -> R (x ++ y) r (rest ++ y) c.
Definition RCps (R : SRel) : Prop := forall x r rest c u, R x r rest c -> x = u ++ rest -> R u r [] c.
Definition RFunctional (R : SRel) : Prop :=
  forall x r rest c r' rest' c', R x r rest c -> R x r' rest' c' -> r = r' /\ rest = rest' /\ c = c'.

Lemma rle_self R : RLe R R.
Proof. intros x r rest c H. exists r, c. split; [exact H|split; [apply req_sim_refl|auto]]. Qed.

Theorem runion_upper R1 R2 : RLe R1 (runion R1 R2) /\ RLe R2 (runion R1 R2).
Proof.
  split; intros x r rest c H; exists r, c; (split; [|split; [apply req_sim_refl|auto]]); [left|right]; exact H.
Qed.

Theorem runion_least R1 R2 R : RLe R1 R -> RLe R2 R -> RLe (runion R1 R2) R.
Proof. intros H1 H2 x r rest c [H|H]; [exact (H1 _ _ _ _ H)|exact (H2 _ _ _ _ H)]. Qed.

Theorem runion_stable R1 R2 : RStable R1 -> RStable R2 -> RStable (runion R1 R2) /\
  (RCps R1 -> RCps R2 -> RCps (runion R1 R2)).
Proof.
  intros S1 S2. split.
  - intros x y r rest c [H|H]; [left; exact (S1 _ _ _ _ _ H)|right; exact (S2 _ _ _ _ _ H)].
  - intros C1 C2 x r rest c u [H|H] Hx; [left; exact (C1 _ _ _ _ _ H Hx)|right; exact (C2 _ _ _ _ _ H Hx)].
Qed.

Theorem runion_not_functional :
  RFunctional (rel_of (take_one req_a false)) /\ RFunctional (rel_of (take_one req_b false)) /\
  ~ RFunctional (runion (rel_of (take_one req_a false)) (rel_of (take_one req_b false))).
Proof.
  assert (F : forall P, RFunctional (rel_of P)).
  { intros P x r rest c r' rest' c' H1 H2. unfold rel_of in *. rewrite H1 in H2. injection H2 as <- <- <-. auto. }
  split; [apply F|split; [apply F|]]. intros H.
  destruct (H [x41] req_a [] false req_b [] false (or_introl eq_refl) (or_intror eq_refl)) as [E _].
  apply req_a_b. rewrite <- E. apply req_sim_refl.
Qed.

Theorem rinter_lower R1 R2 : RLe (rinter R1 R2) R1 /\ RLe (rinter R1 R2) R2.
Proof. split; intros x r rest c [H1 H2]; exists r, c; (split; [assumption|split; [apply req_sim_refl|auto]]). Qed.

Theorem rinter_closed R1 R2 : (RFunctional R1 -> RFunctional (rinter R1 R2)) /\
  (RStable R1 -> RStable R2 -> RStable (rinter R1 R2)) /\ (RCps R1 -> RCps R2 -> RCps (rinter R1 R2)).
Proof.
  split; [|split].
  - intros F x r rest c r' rest' c' [H1 _] [H2 _]. exact (F _ _ _ _ _ _ _ H1 H2).
  - intros S1 S2 x y r rest c [H1 H2]. split; [exact (S1 _ _ _ _ _ H1)|exact (S2 _ _ _ _ _ H2)].
  - intros C1 C2 x r rest c u [H1 H2] Hx. split; [exact (C1 _ _ _ _ _ H1 Hx)|exact (C2 _ _ _ _ _ H2 Hx)].
Qed.

Theorem rel_of_properties P : WellFormedPlus P -> RFunctional (rel_of P) /\ RStable (rel_of P) /\ RCps (rel_of P).
Proof.
  intros [[_ [_ [SA _]]] Cp]. split; [|split].
  - intros x r rest c r' rest' c' H1 H2. unfold rel_of in *. rewrite H1 in H2. injection H2 as <- <- <-. auto.
  - intros x y r rest c H. exact (SA _ _ _ _ _ H).
  - intros x r rest c u H Hx. exact (Cp _ _ _ _ _ H Hx).
Qed.

(** ** BV08: least and minimal references *)

Theorem sleast_unique H I M1 M2 : SLeast H I M1 -> SLeast H I M2 -> SEq M1 M2.
Proof. intros (H1 & L1 & B1) (H2 & L2 & B2). split; [exact (B1 _ H2 L2)|exact (B2 _ H1 L1)]. Qed.

Theorem sleast_minimal H I M : SLeast H I M -> SMinimal H I M.
Proof. intros (HM & L & B). split; [exact HM|split; [exact L|intros M' HM' L' _; exact (B _ HM' L')]]. Qed.

(** Two incomparable minimal references above an implementation that
    accepts nothing; no least one. *)
Definition two (M : parser) : Prop := M = take_one req_a false \/ M = take_one req_b false.

Lemma sle_wait M : SLe wait_all M.
Proof. intros x r rest c E. discriminate. Qed.

Lemma not_sle_ab : ~ SLe (take_one req_a false) (take_one req_b false).
Proof.
  intros L. destruct (L [x41] req_a [] false eq_refl) as (r' & c' & E & Sm & _). unfold rel_of in E.
  injection E as <- _. exact (req_a_b Sm).
Qed.

Lemma not_sle_ba : ~ SLe (take_one req_b false) (take_one req_a false).
Proof.
  intros L. destruct (L [x41] req_b [] false eq_refl) as (r' & c' & E & Sm & _). unfold rel_of in E.
  injection E as <- _. exact (req_a_b (req_sim_sym _ _ Sm)).
Qed.

Theorem minimal_not_least :
  SMinimal two wait_all (take_one req_a false) /\ SMinimal two wait_all (take_one req_b false) /\
  ~ exists M, SLeast two wait_all M.
Proof.
  split; [|split].
  - split; [left; reflexivity|split; [apply sle_wait|]]. intros M' [->| ->] _ L; [apply sle_refl|exfalso; exact (not_sle_ba L)].
  - split; [right; reflexivity|split; [apply sle_wait|]]. intros M' [->| ->] _ L; [exfalso; exact (not_sle_ab L)|apply sle_refl].
  - intros (M & [->| ->] & _ & B).
    + exact (not_sle_ab (B _ (or_intror eq_refl) (sle_wait _))).
    + exact (not_sle_ba (B _ (or_introl eq_refl) (sle_wait _))).
Qed.

(** ** BV09: the price of structure *)

Definition LangLeast (H : parser -> Prop) (I M : parser) : Prop :=
  H M /\ (forall x, acc (I x) = true -> acc (M x) = true) /\
  forall M', H M' -> (forall x, acc (I x) = true -> acc (M' x) = true) -> forall x, acc (M x) = true -> acc (M' x) = true.

Theorem lang_below_struct H I Ml Ms : LangLeast H I Ml -> SLeast H I Ms ->
  forall x, acc (Ml x) = true -> acc (Ms x) = true.
Proof. intros (_ & _ & B) (HMs & L & _). exact (B Ms HMs (sle_lang I Ms L)). Qed.

(** Read one byte when the input starts with [a]; refuse otherwise. *)
Definition headp (a : byte) (r0 : request) : parser := fun x =>
  match x with b :: rest => if byte_eqb b a then OAccept r0 rest false else OReject 400 | [] => ONeedMore end.

Lemma headp_wfp a r0 : WellFormedPlus (headp a r0).
Proof.
  unfold headp. split; [split; [|split; [|split]]|].
  - intros [|b x] r rest c E; [discriminate|]. destruct (byte_eqb b a); [|discriminate].
    injection E as _ <- _. exists [b]. reflexivity.
  - intros [|b x] r rest c E; [discriminate|]. destruct (byte_eqb b a); [|discriminate].
    injection E as _ <- _. cbn. lia.
  - intros [|b x] y r rest c E; [discriminate|]. cbn. destruct (byte_eqb b a); [|discriminate].
    injection E as <- <- <-. reflexivity.
  - intros [|b x] y s E; [discriminate|]. cbn. destruct (byte_eqb b a); [discriminate|exact E].
  - intros [|b x] r rest c u E Hx; [discriminate|]. destruct (byte_eqb b a) eqn:B; [|discriminate].
    injection E as <- <- <-. destruct u as [|d u]; [cbn in Hx; apply (f_equal (@length byte)) in Hx; cbn in Hx; lia|].
    injection Hx as <- Hx. destruct u; [|apply (f_equal (@length byte)) in Hx; cbn in Hx; rewrite length_app in Hx; lia].
    rewrite B. reflexivity.
Qed.

Definition pair_class (M : parser) : Prop := M = headp x41 req_b \/ M = take_one req_a false.

(** The implementation reads [A] as [req_a].  The least language among
    the two references is its own (from [headp x41 req_b]), which reads a
    different request; the only structured upper bound accepts every
    non-empty input. *)
Theorem struct_price :
  LangLeast pair_class (headp x41 req_a) (headp x41 req_b) /\
  SLeast pair_class (headp x41 req_a) (take_one req_a false) /\
  acc (take_one req_a false [x42]) = true /\ acc (headp x41 req_b [x42]) = false.
Proof.
  assert (La : forall x, acc (headp x41 req_a x) = acc (headp x41 req_b x)).
  { intros [|b x]; [reflexivity|]. cbn. destruct (byte_eqb b x41); reflexivity. }
  assert (Up : SLe (headp x41 req_a) (take_one req_a false)).
  { intros [|b x] r rest c E; [discriminate|]. cbn in E. destruct (byte_eqb b x41); [|discriminate].
    injection E as <- <- <-. exists req_a, false. split; [reflexivity|split; [apply req_sim_refl|auto]]. }
  assert (NotB : ~ SLe (headp x41 req_a) (headp x41 req_b)).
  { intros L. destruct (L [x41] req_a [] false eq_refl) as (r' & c' & E & Sm & _). unfold rel_of in E. cbn in E.
    injection E as <- _. exact (req_a_b Sm). }
  split; [|split; [|split; reflexivity]].
  - split; [left; reflexivity|split; [intros x A; rewrite <- La; exact A|]].
    intros M' [->| ->] Inc x A; [exact A|]. destruct x as [|b x]; [discriminate|reflexivity].
  - split; [right; reflexivity|split; [exact Up|]]. intros M' [->| ->] L; [exfalso; exact (NotB L)|apply sle_refl].
Qed.

(** ** BV10: an implementation that differs from its reference *)

(** [zp], closing after every request. *)
Definition zq : parser := fun x => match zp x with OAccept r rest _ => OAccept r rest true | o => o end.

Theorem zq_sle_ext : SLe zq (ext_model lenient (gamma rd_nul s0) nul_par).
Proof.
  intros x r rest c E. unfold zq in E. destruct (zp x) as [r0 rest0 c0| |] eqn:Z; try discriminate.
  injection E as <- <- <-. exists r0, c0. unfold rel_of. rewrite zp_ext_model, Z.
  split; [reflexivity|split; [apply req_sim_refl|auto]].
Qed.

Theorem zq_ext_contract : ExtContract rd_nul s0 nul_par zq lenient.
Proof. apply ext_contract_iff. exact zq_sle_ext. Qed.

Theorem zq_differs : zq (probe_at 0) <> ext_model lenient (gamma rd_nul s0) nul_par (probe_at 0).
Proof. rewrite zp_ext_model. vm_compute. discriminate. Qed.

Theorem zq_residual : residual zq [x00] = true.
Proof. unfold residual. rewrite facc_nul. reflexivity. Qed.

Theorem struct_order_matrix :
  (* BV01, BV02 *)
  (forall D S b Mr, ResLegal (gamma D S) Mr ->
     ((forall x, acc (ext_model b (gamma D S) Mr x) = eacc D (b, S) x) <-> ResidualExact (gamma D S) Mr)) /\
  (forall D S Mr I b, ExtContract D S Mr I b <-> SRefinesSim I (rel_of (ext_model b (gamma D S) Mr))) /\
  (* BV06, BV08, BV09 *)
  (~ exists M, SLe (take_one req_a false) M /\ SLe (take_one req_b false) M) /\
  (~ exists M, SLeast two wait_all M) /\
  (acc (take_one req_a false [x42]) = true /\ acc (headp x41 req_b [x42]) = false) /\
  (* BV10 *)
  (ExtContract rd_nul s0 nul_par zq lenient /\ zq (probe_at 0) <> ext_model lenient (gamma rd_nul s0) nul_par (probe_at 0) /\
   residual zq [x00] = true).
Proof.
  split; [exact ext_model_lang_iff|]. split; [exact ext_contract_iff|].
  split; [exact (proj2 (proj2 (proj2 no_common_upper)))|].
  split; [exact (proj2 (proj2 minimal_not_least))|].
  split; [exact (proj2 (proj2 struct_price))|].
  split; [exact zq_ext_contract|split; [exact zq_differs|exact zq_residual]].
Qed.
