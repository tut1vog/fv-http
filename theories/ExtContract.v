(** * Profile v2: extended contracts (BU01–BU06, BU10)

    BT added a structured layer to the extended acceptance languages.
    This file prepares the transfer of the v1 safety results: it states an
    extended contract with the same comparison as [ImplContract.ReadsAs]
    (requests up to [req_sim], same rest, one-way close), a residual
    reader with explicit obligations, and the conditions under which the
    v1 reference and the residual reader compose into a well-formed
    reference parser.  The lifecycle transfer itself is
    bridge/theories/ExtLifecycle.v.

    - BU01 [gammaup_iff]: the extended language of [(p, S)] is realizable
      iff [GammaUp D p S] and the classes do not contain the empty input.
    - BU02 [SRefinesSim] (requests up to [req_sim]); [exact_sim]: BT's
      [SRefines] implies it; [readsas_sim]: for a fixed profile it is
      [ReadsAs]; [contract_sim]: a v1 contract gives it towards
      [spec b].
    - BU03 [ResLegal G Mr]: the residual reader is a [WellFormedPlus]
      parser that accepts only inside [G] (so it is functional and has
      every streaming obligation); [rr_top_vacuous]: without such a
      reader, the residual relation [True] constrains nothing.
    - BU04 [compose], [Compatible], [comp_wfp]: two well-formed
      parsers composed by a class predicate are well formed when the
      class is settled by what each parser has seen;
      [comp_not_wfp]: without that, it fails.
    - BU05 [ext_model], [ExtContract], [ext_contract_sim],
      [ext_contract_extup], [ext_model_wfp].
    - BU06 [ext_model_empty], [ext_contract_v1]: with no class the
      extended contract is the v1 contract.
    - BU10 [nul_par], [zp_ext_model], [zp_ext_contract]: the parser [zp]
      of StreamRealize.v has an extended contract over [rd_nul] with a
      legal, compatible residual reader; [fam_ext_contract]: the
      independent family has one with no class.

    Profile v1 and all its theorems are unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun CloseExec H1Infer Coverage Mono BehaviourOrder Approximation
  ImplContract Expressiveness CoreResidual ResidualDomain ParserSpace PrefixSufficient StreamRealize.
From FvHttp Require IndepFamily.
Import ListNotations.

(** ** BU01 *)

Theorem gammaup_iff D p S : Realizable (eacc D (p, S)) <-> GammaUp D p S /\ gamma D S [] = false.
Proof.
  split; [|intros [G G0]; exact (ext_realizable_suff D p S G G0)].
  intros R. apply realizable_necessary in R as [U N]. split.
  - intros x y G. assert (E : eacc D (p, S) x = true).
    { change (facc p x || gamma D S x = true). rewrite G. apply orb_true_r. }
    specialize (U x y E). change (facc p (x ++ y) || gamma D S (x ++ y) = true) in U.
    apply orb_true_iff in U as [U|U]; [right|left]; exact U.
  - change (facc p [] || gamma D S [] = false) in N. apply orb_false_iff in N as [_ N]. exact N.
Qed.

(** ** BU02 *)

Definition SRefinesSim (I : parser) (R : SRel) : Prop :=
  forall x r rest c, I x = OAccept r rest c -> exists r' c', R x r' rest c' /\ req_sim r r' /\ (c' = true -> c = true).

Theorem exact_sim I R : SRefines I R -> SRefinesSim I R.
Proof.
  intros H x r rest c E. destruct (H _ _ _ _ E) as (c' & Hr & Hc). exists r, c'.
  split; [exact Hr|split; [apply req_sim_refl|exact Hc]].
Qed.

Theorem readsas_sim I p : ReadsAs all_inputs I (fun _ => p) <-> SRefinesSim I (rel_of (spec p)).
Proof.
  unfold ReadsAs, SRefinesSim, rel_of. split.
  - intros H x r rest c E. exact (H x r rest c eq_refl E).
  - intros H x r rest c _ E. exact (H x r rest c E).
Qed.

Theorem contract_sim I b : Contract all_inputs I b -> SRefinesSim I (rel_of (spec b)).
Proof.
  intros (f & R & B) x r rest c E. destruct (R x r rest c eq_refl E) as (r1 & c1 & E1 & S1 & C1).
  destruct (stricter_close_eq (f x) b x r1 rest c1 (le_of_fld _ _ (B x eq_refl)) E1) as (r2 & E2 & S2).
  exists r2, c1. split; [exact E2|split; [exact (req_sim_trans _ _ _ S1 S2)|exact C1]].
Qed.

(** ** BU03: the residual reader *)

Definition ResLegal (G : bytes -> bool) (Mr : parser) : Prop :=
  WellFormedPlus Mr /\ forall x, acc (Mr x) = true -> G x = true.

Theorem reslegal_obligations G Mr : ResLegal G Mr ->
  SWellFormedPlus (sem_of Mr) /\ SFunctional (sem_of Mr) /\ forall x, forget (rel_of Mr) x -> G x = true.
Proof.
  intros [W A]. split; [exact (proj1 (sem_of_wfp Mr) W)|split; [exact (sem_of_functional Mr)|]].
  intros x F. apply A. exact (proj1 (forget_rel_of Mr x) F).
Qed.

(** An unconstrained residual relation: every reading inside [G] is
    allowed, so the structured layer says nothing there. *)
Theorem rr_top_vacuous p G I : (forall x, acc (I x) = true -> G x = true) ->
  SRefines I (ext_srel p G (fun _ _ _ _ => True)).
Proof.
  intros A x r rest c E. exists c. split; [|intros H; exact H]. right. split; [|exact Logic.I].
  apply A. rewrite E. reflexivity.
Qed.

(** ** BU04: composition *)

Definition compose (G : bytes -> bool) (Mc Mr : parser) : parser := fun x => if G x then Mr x else Mc x.

Definition decisive (o : outcome) : bool := match o with ONeedMore => false | _ => true end.

(** The class of an input is settled by what the parser in charge has
    seen: once it answers, appending bytes keeps the class, and the prefix
    it consumed has the same class. *)
Definition Compatible (G : bytes -> bool) (Mc Mr : parser) : Prop :=
  (forall x y, G x = true -> decisive (Mr x) = true -> G (x ++ y) = true) /\
  (forall x y, G x = false -> decisive (Mc x) = true -> G (x ++ y) = false) /\
  (forall x r rest c u, G x = true -> Mr x = OAccept r rest c -> x = u ++ rest -> G u = true) /\
  (forall x r rest c u, G x = false -> Mc x = OAccept r rest c -> x = u ++ rest -> G u = false).

Theorem comp_wfp G Mc Mr : WellFormedPlus Mc -> WellFormedPlus Mr -> Compatible G Mc Mr ->
  WellFormedPlus (compose G Mc Mr).
Proof.
  intros [[Suc [Prc [SAc SRc]]] Cpc] [[Sur [Prr [SAr SRr]]] Cpr] (K1 & K2 & K3 & K4).
  unfold compose. split; [split; [|split; [|split]]|].
  - intros x r rest c E. destruct (G x); [exact (Sur _ _ _ _ E)|exact (Suc _ _ _ _ E)].
  - intros x r rest c E. destruct (G x); [exact (Prr _ _ _ _ E)|exact (Prc _ _ _ _ E)].
  - intros x y r rest c E. destruct (G x) eqn:Gx.
    + rewrite (K1 x y Gx (ltac:(rewrite E; reflexivity))). exact (SAr _ _ _ _ _ E).
    + rewrite (K2 x y Gx (ltac:(rewrite E; reflexivity))). exact (SAc _ _ _ _ _ E).
  - intros x y s E. destruct (G x) eqn:Gx.
    + rewrite (K1 x y Gx (ltac:(rewrite E; reflexivity))). exact (SRr _ _ _ E).
    + rewrite (K2 x y Gx (ltac:(rewrite E; reflexivity))). exact (SRc _ _ _ E).
  - intros x r rest c u E Hx. destruct (G x) eqn:Gx.
    + rewrite (K3 _ _ _ _ _ Gx E Hx). exact (Cpr _ _ _ _ _ E Hx).
    + rewrite (K4 _ _ _ _ _ Gx E Hx). exact (Cpc _ _ _ _ _ E Hx).
Qed.

(** Two well-formed parsers whose composition is not: the class changes
    after the residual reader has answered. *)
Definition wait_all : parser := fun _ => ONeedMore.
Definition short (x : bytes) : bool := length x <=? 1.

Lemma wait_all_wfp : WellFormedPlus wait_all.
Proof. split; [split; [|split; [|split]]|]; unfold wait_all; intros; discriminate. Qed.

Theorem comp_not_wfp :
  WellFormedPlus wait_all /\ WellFormedPlus (take_one req_a false) /\
  ~ WellFormedPlus (compose short wait_all (take_one req_a false)).
Proof.
  split; [exact wait_all_wfp|]. split; [exact (take_one_wfp _ _)|].
  intros [[_ [_ [SA _]]] _]. specialize (SA [x41] [x41] req_a [] false eq_refl). discriminate.
Qed.

(** ** BU05: the extended reference and the extended contract *)

Definition ext_model (b : Profile) (G : bytes -> bool) (Mr : parser) : parser := compose G (spec b) Mr.

Theorem ext_model_wfp b G Mr : WellFormedPlus Mr -> Compatible G (spec b) Mr -> WellFormedPlus (ext_model b G Mr).
Proof. intros W C. exact (comp_wfp G (spec b) Mr (spec_wellformed_plus b) W C). Qed.

(** On each accepted input, the implementation reads as the choice
    profile reads it (as in [ReadsAs]), or the input is in a chosen class
    and it reads as the residual reader does; requests up to [req_sim],
    the same rest, and it closes at least when the reference does. *)
Definition ExtContract (D : RDom) (S : nat -> bool) (Mr : parser) (I : parser) (b : Profile) : Prop :=
  exists choice, Bounded all_inputs choice b /\
    forall x r rest c, I x = OAccept r rest c ->
      (exists r' c', spec (choice x) x = OAccept r' rest c' /\ req_sim r r' /\ (c' = true -> c = true)) \/
      (gamma D S x = true /\ exists r' c', Mr x = OAccept r' rest c' /\ req_sim r r' /\ (c' = true -> c = true)).

Lemma gamma_false_of_spec D S p x r rest c : spec p x = OAccept r rest c -> gamma D S x = false.
Proof.
  intros E. unfold gamma. assert (F : facc p x = true) by (unfold facc; rewrite E; reflexivity).
  rewrite (facc_mono p lenient x (profile_le_lenient p) F). reflexivity.
Qed.

Theorem ext_contract_sim D S Mr I b : ExtContract D S Mr I b -> SRefinesSim I (rel_of (ext_model b (gamma D S) Mr)).
Proof.
  intros (f & B & H) x r rest c E. unfold rel_of, ext_model, compose.
  destruct (H _ _ _ _ E) as [(r1 & c1 & E1 & S1 & C1)|(G & r1 & c1 & E1 & S1 & C1)].
  - rewrite (gamma_false_of_spec D S _ _ _ _ _ E1).
    destruct (stricter_close_eq (f x) b x r1 rest c1 (le_of_fld _ _ (B x eq_refl)) E1) as (r2 & E2 & S2).
    exists r2, c1. split; [exact E2|split; [exact (req_sim_trans _ _ _ S1 S2)|exact C1]].
  - rewrite G. exists r1, c1. auto.
Qed.

Theorem ext_contract_extup D S Mr I b : ExtContract D S Mr I b -> ExtUp D I (b, S).
Proof.
  intros (f & B & H) x A. apply acc_true in A as (r & rest & c & E).
  destruct (H _ _ _ _ E) as [(r1 & c1 & E1 & _)|(G & _)].
  - left. cbn. apply (facc_mono (f x) b x (le_of_fld _ _ (B x eq_refl))). unfold facc. rewrite E1. reflexivity.
  - right. exact G.
Qed.

(** ** BU06: conservative extension *)

Theorem ext_model_empty b D Mr x : ext_model b (gamma D empty) Mr x = spec b x.
Proof. unfold ext_model, compose, gamma, empty. rewrite andb_false_r. reflexivity. Qed.

Theorem ext_contract_v1 D Mr I b : ExtContract D empty Mr I b <-> Contract all_inputs I b.
Proof.
  split.
  - intros (f & B & H). exists f. split; [|exact B]. intros x r rest c _ E.
    destruct (H _ _ _ _ E) as [K|(G & _)]; [exact K|]. unfold gamma, empty in G. rewrite andb_false_r in G. discriminate.
  - intros (f & R & B). exists f. split; [exact B|]. intros x r rest c E. left. exact (R x r rest c eq_refl E).
Qed.

(** ** BU10: instances *)

(** The residual reader of [zp]: an input that starts with NUL is read one
    byte long and the connection is closed. *)
Definition nul_par : parser := fun x =>
  match x with b :: rest => if byte_eqb b x00 then OAccept req_b rest true else ONeedMore | [] => ONeedMore end.

Lemma nul_par_wfp : WellFormedPlus nul_par.
Proof.
  unfold nul_par. split; [split; [|split; [|split]]|].
  - intros [|b x] r rest c E; [discriminate|]. destruct (byte_eqb b x00); [|discriminate].
    injection E as _ <- _. exists [b]. reflexivity.
  - intros [|b x] r rest c E; [discriminate|]. destruct (byte_eqb b x00); [|discriminate].
    injection E as _ <- _. cbn. lia.
  - intros [|b x] y r rest c E; [discriminate|]. cbn. destruct (byte_eqb b x00); [|discriminate].
    injection E as <- <- <-. reflexivity.
  - intros [|b x] y s E; [discriminate|]. destruct (byte_eqb b x00); discriminate.
  - intros [|b x] r rest c u E Hx; [discriminate|]. destruct (byte_eqb b x00) eqn:B; [|discriminate].
    injection E as <- <- <-. destruct u as [|a u]; [cbn in Hx; apply (f_equal (@length byte)) in Hx; cbn in Hx; lia|].
    injection Hx as <- Hx. destruct u; [|apply (f_equal (@length byte)) in Hx; cbn in Hx; rewrite length_app in Hx; lia].
    rewrite B. reflexivity.
Qed.

Lemma gamma_nul_cons b x : gamma rd_nul s0 (b :: x) = byte_eqb b x00.
Proof.
  unfold gamma, s0. change (rc rd_nul (b :: x)) with (if byte_eqb b x00 then 0 else 1).
  destruct (byte_eqb b x00) eqn:B.
  - apply byte_eqb_eq in B. subst b. rewrite facc_nul. reflexivity.
  - rewrite andb_false_r. reflexivity.
Qed.

Lemma gamma_nul_nil : gamma rd_nul s0 [] = false. Proof. vm_compute. reflexivity. Qed.

Theorem nul_reslegal : ResLegal (gamma rd_nul s0) nul_par.
Proof.
  split; [exact nul_par_wfp|]. intros [|b x] A; [discriminate|]. rewrite gamma_nul_cons.
  cbn in A. destruct (byte_eqb b x00); [reflexivity|discriminate].
Qed.

Theorem nul_compatible : Compatible (gamma rd_nul s0) (spec lenient) nul_par.
Proof.
  destruct (spec_wellformed_plus lenient) as [[_ [Pr _]] _].
  split; [|split; [|split]].
  - intros [|b x] y G _; [rewrite gamma_nul_nil in G; discriminate|]. cbn. rewrite gamma_nul_cons in *. exact G.
  - intros [|b x] y G D.
    + rewrite spec_nil in D. discriminate.
    + cbn. rewrite gamma_nul_cons in *. exact G.
  - intros [|b x] r rest c u G E Hx; [discriminate|]. rewrite gamma_nul_cons in G. cbn in E. rewrite G in E.
    injection E as _ <- _. destruct u as [|a u]; [cbn in Hx; apply (f_equal (@length byte)) in Hx; cbn in Hx; lia|].
    injection Hx as <- _. rewrite gamma_nul_cons. exact G.
  - intros [|b x] r rest c u G E Hx; [rewrite spec_nil in E; discriminate|]. rewrite gamma_nul_cons in G.
    destruct u as [|a u]; [cbn in Hx; subst rest; pose proof (Pr _ _ _ _ E); lia|].
    injection Hx as <- _. rewrite gamma_nul_cons. exact G.
Qed.

Theorem zp_ext_model x : ext_model lenient (gamma rd_nul s0) nul_par x = zp x.
Proof.
  unfold ext_model, compose. destruct x as [|b x]; [rewrite gamma_nul_nil; reflexivity|].
  rewrite gamma_nul_cons. change (zp (b :: x)) with (if byte_eqb b x00 then OAccept req_b x true else spec lenient (b :: x)).
  cbn. destruct (byte_eqb b x00); reflexivity.
Qed.

Theorem zp_ext_contract : ExtContract rd_nul s0 nul_par zp lenient.
Proof.
  exists (fun _ => lenient). split; [intros x _ i _ H; exact H|]. intros [|b x] r rest c E; [vm_compute in E; discriminate|].
  change ((if byte_eqb b x00 then OAccept req_b x true else spec lenient (b :: x)) = OAccept r rest c) in E.
  destruct (byte_eqb b x00) eqn:B.
  - right. split; [rewrite gamma_nul_cons; exact B|]. exists r, c. cbn. rewrite B. rewrite E.
    split; [reflexivity|split; [apply req_sim_refl|auto]].
  - left. exists r, c. split; [exact E|split; [apply req_sim_refl|auto]].
Qed.

Theorem fam_ext_contract D Mr theta : ExtContract D empty Mr (IndepFamily.fam theta) (IndepFamily.ptheta theta).
Proof. apply ext_contract_v1. apply IndepFamily.fam_contract. auto. Qed.

Theorem ext_contract_matrix :
  (ExtContract rd_nul s0 nul_par zp lenient /\ ResLegal (gamma rd_nul s0) nul_par /\
   Compatible (gamma rd_nul s0) (spec lenient) nul_par /\
   WellFormedPlus (ext_model lenient (gamma rd_nul s0) nul_par) /\ ExtUp rd_nul zp (lenient, s0) /\
   ~ Contract all_inputs zp lenient) /\
  (forall D Mr theta, Contract all_inputs (IndepFamily.fam theta) (IndepFamily.ptheta theta) /\
     ExtContract D empty Mr (IndepFamily.fam theta) (IndepFamily.ptheta theta)) /\
  ~ WellFormedPlus (compose short wait_all (take_one req_a false)).
Proof.
  split; [split; [exact zp_ext_contract|split; [exact nul_reslegal|split; [exact nul_compatible|split]]]|].
  - exact (ext_model_wfp _ _ _ nul_par_wfp nul_compatible).
  - split; [exact (ext_contract_extup _ _ _ _ _ zp_ext_contract)|].
    intros K. pose proof (contract_accept all_inputs zp lenient [x00] K eq_refl eq_refl) as F.
    rewrite facc_nul in F. discriminate.
  - split; [intros D Mr theta; split; [apply IndepFamily.fam_contract; auto|exact (fam_ext_contract D Mr theta)]|].
    exact (proj2 (proj2 comp_not_wfp)).
Qed.
