(** * TD-Σ v0.2: the candidate takes questions (TDS43, TDS44, TDS48)

    TD-Σ-II-C.  TD-Σ v0.1 ([TSCand]) has members, profile and system
    types and safety predicates.  This module gives the candidate an
    entry: an object of evaluation carrying declared facts, a decidable
    applicability computed from which facts are present, what each
    applicable member says, and the four outcomes of [TSFamily]
    (not applicable, no answer, an answer, a conflict).

    Two evaluation families, one per family of common questions:

    - [D1] on executions of D1, questions Q-CROSS and Q-END (ET-VERDICT,
      [CQ-CROSS], [CQ-END] of the v0.1 register).  An object is the run
      that happened, together with two optional facts: its record (a
      legal execution equal to the run), and the system it came from with
      TD-α v1.0 evidence for it.  Members: MT1, MTDB, MSD (from the
      record) and MTDA (from the system).
    - [Pair] on two-hop systems, the question whether the back end can read
      something other than a prefix of what was forwarded ([CQ-PREFIX]).
      Facts: an RFC back end below an RFC-conforming write class, or the
      CL.0 deviation below a front that writes at least the nginx writes.
      Members: MPAIR, MDEV.

    A fact is a value with its proof: an object cannot declare a record
    that is not its run.  Which members apply depends only on which facts
    are present ([d1_blind], [prefix_blind]), never on the answer, on a
    historical class or on a case.  Several members may apply; a member
    that applies may say nothing.  [d1_answer], [prefix_answer]: whatever
    the family answers is true; [d1_no_conflict], [prefix_no_conflict].

    The instances (TDS48) show each outcome on objects built from the
    executions of [JDDomain] and the existing witnesses:
    - [skip2_out]: a record with Q-CROSS; MT1 answers both questions,
      MTDB is silent.
    - [close4_out]: a record with Q-END only; [close4_sd_undecided]: MSD
      alone applies and says nothing on Q-END ([JDCarrier.sd_verdict_not_end]
      is why it cannot).
    - [bare_out]: no fact, no member applies.
    - [system_out]: no record, a TD-α v1.0 Guaranteed verdict on the system;
      MT1 does not apply, MTDA answers that neither target occurs.
      [system_undecided]: with any other verdict, no answer.
    - [rfc_pair_out], [cl0_pair_out]: the prefix question answered both
      ways.

    "true" always means that the bad event can happen (the target holds,
    or the back end reads beyond the forwarded prefix).  No axiom. *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec TSFamily.
From FvHttp Require ReqFwd Refine BodyDev Pair JDDomain JDCarrier JCLocal TDBeta TDAlpha TDAlphaDef
  TDAlphaReach TDAlphaEntry MTSDCarrier TSProto TSCand.
Import ListNotations.

(** ** The family on D1 *)
Module D1.

  Definition SysFact (run : JDDomain.exec) : Type :=
    { p : TSCand.ProfTDA & (TDAlphaEntry.AlphaEvidence (fst p) (snd p) * TDAlphaDef.Sys (fst p) (snd p) run)%type }.

  Record obj := Obj {
    run : JDDomain.exec;
    record : option { e : TSProto.lexec | TSProto.ex e = run };
    system : option (SysFact run) }.

  Inductive question := CQC | CQE.

  Definition truth (q : question) (x : obj) : Prop :=
    match q with CQC => JDDomain.QCross (run x) | CQE => JDDomain.QEnd (run x) end.

  Inductive emem := E_T1 | E_TDB | E_SD | E_TDA.

  (** The member of TD-Σ v0.1 each one is. *)
  Definition tag (i : emem) : TSCand.mem :=
    match i with E_T1 => TSCand.MT1 | E_TDB => TSCand.MTDB | E_SD => TSCand.MSD | E_TDA => TSCand.MTDA end.

  Definition rec_of (x : obj) : option TSProto.lexec := option_map (@proj1_sig _ _) (record x).

  Definition SysEv : Type := { p : TSCand.ProfTDA & TDAlphaEntry.AlphaEvidence (fst p) (snd p) }.
  Definition sys_of (x : obj) : option SysEv :=
    option_map (fun s => existT _ (projT1 s) (fst (projT2 s))) (system x).

  (** Alignment of TD-β, decided. *)
  Definition peq (a b : nat * nat) : bool := (fst a =? fst b) && (snd a =? snd b).
  Lemma peq_spec a b : peq a b = true <-> a = b.
  Proof.
    destruct a as [a1 a2], b as [b1 b2]. unfold peq. cbn. rewrite andb_true_iff, !Nat.eqb_eq.
    split; [intros (-> & ->); reflexivity|intros E; injection E as -> ->; split; reflexivity].
  Qed.
  Definition alignedb (w r : list (nat * nat)) : bool := forallb (fun y => existsb (peq y) w) r.
  Lemma alignedb_spec w r : alignedb w r = true <-> TDBeta.Aligned w r.
  Proof.
    unfold alignedb, TDBeta.Aligned. rewrite forallb_forall. split; intros H y I; specialize (H y I).
    - apply existsb_exists in H as (z & Iz & E). apply peq_spec in E. subst z. exact Iz.
    - apply existsb_exists. exists y. split; [exact H|apply peq_spec; reflexivity].
  Qed.

  Definition decide (q : question) : JDDomain.exec -> bool :=
    match q with CQC => JDDomain.qcrossb | CQE => JDDomain.qendb end.

  (** TDS-F16: MT1 answers through its own observation, [t1_obs], and
      its own verdicts, [t1_cross] and [t1_end]; [t1_exact] ties them to
      the targets.  [decide] is kept only as a reference to check against
      ([t1_reference]). *)
  Definition t1_judge (q : question) : list (nat * nat) * list (nat * nat) -> bool :=
    match q with CQC => JCLocal.t1_cross | CQE => JCLocal.t1_end end.
  Definition t1_obs_of (x : obj) : option (list (nat * nat) * list (nat * nat)) :=
    option_map (fun e => JCLocal.t1_obs (TSProto.ex e)) (rec_of x).
  Definition t1_says (q : question) (o : option (list (nat * nat) * list (nat * nat))) (b : bool) : Prop :=
    match o with Some t => b = t1_judge q t | None => False end.

  Theorem t1_reference q e : t1_judge q (JCLocal.t1_obs e) = decide q e.
  Proof.
    destruct (JCLocal.t1_exact e) as (C & E). apply Bool.eq_true_iff_eq. destruct q; cbn.
    - rewrite C, JDDomain.qcrossb_spec. reflexivity.
    - rewrite E, JDDomain.qendb_spec. reflexivity.
  Qed.
  Definition tdb_says (q : question) (o : option TSProto.lexec) (b : bool) : Prop :=
    match o with
    | Some e => b = false /\ alignedb (JDDomain.wr (TSProto.ex e)) (JCLocal.marks (JDDomain.rd (TSProto.ex e))) = true
    | None => False end.
  Definition sd_says (q : question) (o : option TSProto.lexec) (b : bool) : Prop :=
    match q, o with
    | CQC, Some e => b = false <-> MTSDCarrier.SDsafe (JDCarrier.sd_hop (TSProto.ex e))
    | _, _ => False end.
  Definition tda_says (q : question) (o : option SysEv) (b : bool) : Prop :=
    match o with
    | Some s => b = false /\ TDAlphaEntry.decideAlpha _ _ (projT2 s) = TDAlpha.Guaranteed
    | None => False end.

  Definition fam (i : emem) : theory obj question :=
    match i with
    | E_T1 => Th (fun _ => True) _ t1_obs_of t1_says
    | E_TDB => Th (fun _ => True) _ rec_of tdb_says
    | E_SD => Th (fun _ => True) _ rec_of sd_says
    | E_TDA => Th (fun _ => True) _ sys_of tda_says
    end.

  Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

  (** TDS43: applicability, from which facts are present. *)
  Definition facts (x : obj) : bool * bool := (is_some (record x), is_some (system x)).
  Definition app (i : emem) (x : obj) : bool :=
    match i with E_TDA => snd (facts x) | _ => fst (facts x) end.

  Definition all : list emem := [E_T1; E_TDB; E_SD; E_TDA].

  Theorem d1_blind : Blind obj emem app facts.
  Proof. exists (fun i f => match i with E_TDA => snd f | _ => fst f end). intros [| | |] x; reflexivity. Qed.

  Theorem app_dom : AppDom obj question emem fam app.
  Proof. intros [| | |] x _; exact I. Qed.

  Lemma rec_run x e : rec_of x = Some e -> TSProto.ex e = run x.
  Proof. unfold rec_of. destruct (record x) as [[e' E]|]; cbn; [intros H; injection H as <-; exact E|discriminate]. Qed.

  Theorem d1_sound i q : Sound obj question truth (fam i) q.
  Proof.
    intros x _. unfold truth. destruct i; cbn [fam Says1 says alpha].
    - unfold t1_obs_of. destruct (rec_of x) as [e|] eqn:R; cbn [option_map]; [|split; intros []]. rewrite <- (rec_run x e R).
      destruct (JCLocal.t1_exact (TSProto.ex e)) as (C & E).
      destruct q; cbn [t1_says t1_judge]; split; intros H.
      + apply C. rewrite H. reflexivity.
      + intros Q. apply C in Q. rewrite Q in H. discriminate H.
      + apply E. rewrite H. reflexivity.
      + intros Q. apply E in Q. rewrite Q in H. discriminate H.
    - destruct (rec_of x) as [e|] eqn:R; [|split; intros []]. cbn. rewrite <- (rec_run x e R).
      split; [intros (D & _); discriminate D|intros (_ & A)]. apply alignedb_spec in A.
      apply (TDBeta.aligned_safe _ (proj2_sig e)) in A. destruct q; cbn; tauto.
    - destruct q; [|split; intros []]. destruct (rec_of x) as [e|] eqn:R; [|split; intros []]. cbn.
      rewrite <- (rec_run x e R). pose proof (JDCarrier.cross_sd _ (proj2_sig e)) as C.
      split; intros H.
      + apply JDDomain.qcrossb_spec. destruct (JDDomain.qcrossb (TSProto.ex e)) eqn:B; [reflexivity|].
        exfalso. assert (N : ~ JDDomain.QCross (TSProto.ex e)) by (rewrite <- JDDomain.qcrossb_spec, B; discriminate).
        discriminate (proj2 H (proj2 C N)).
      + exact (proj1 C (proj1 H eq_refl)).
    - unfold sys_of. destruct (system x) as [[p (a & Y)]|]; cbn; [|split; intros []].
      split; [intros (D & _); discriminate D|intros (_ & G)].
      destruct (TDAlphaEntry.decideAlpha_sound _ _ a G (run x) Y) as (Nc & Ne). destruct q; assumption.
  Qed.

  Theorem all_sound q : AllSound obj question truth emem fam all q.
  Proof. intros i _. exact (d1_sound i q). Qed.

  (** TDS44: the output is one of four outcomes; an answer is true and
      there is no conflict. *)
  Theorem d1_answer x q b : Says obj question emem fam app all x q b -> (truth q x <-> b = true).
  Proof. exact (sound_answer _ _ truth _ fam app all x q b app_dom (all_sound q)). Qed.

  Theorem d1_no_conflict x q : ~ Conflict obj question emem fam app all x q.
  Proof. exact (sound_no_conflict _ _ truth _ fam app all x q app_dom (all_sound q)). Qed.

  Lemma answer_by i x q b : In i all -> app i x = true -> Says1 obj question (fam i) q x b ->
    Answer obj question emem fam app all x q b.
  Proof.
    intros I A H. apply (sound_answer_says _ _ truth _ fam app _ _ _ _ app_dom (all_sound q)).
    exists i. split; [exact I|split; [exact A|exact H]].
  Qed.

  (** ** TDS48: instances *)
  Definition lx (e : JDDomain.exec) (L : JDDomain.Legal e) : { e' : TSProto.lexec | TSProto.ex e' = e } :=
    exist _ (exist _ e L) eq_refl.

  Definition L_skip2 := proj2 (proj2 (proj2 JDDomain.ex_legal)).
  Definition L_close4 := proj1 (proj2 JDDomain.ex_legal).

  Definition o_skip2 : obj := Obj JDDomain.skip2 (Some (lx _ L_skip2)) None.
  Definition o_close4 : obj := Obj JDDomain.close4 (Some (lx _ L_close4)) None.
  Definition o_bare (e : JDDomain.exec) : obj := Obj e None None.

  Theorem skip2_out :
    Answer obj question emem fam app all o_skip2 CQC true /\ Answer obj question emem fam app all o_skip2 CQE false /\
    (forall b, ~ Says1 obj question (fam E_TDB) CQC o_skip2 b) /\ app E_TDA o_skip2 = false.
  Proof.
    split; [apply (answer_by E_T1); [cbn; tauto|reflexivity|vm_compute; reflexivity]|].
    split; [apply (answer_by E_T1); [cbn; tauto|reflexivity|vm_compute; reflexivity]|].
    split; [|reflexivity]. intros b (_ & A). vm_compute in A. discriminate A.
  Qed.

  Theorem close4_out :
    Answer obj question emem fam app all o_close4 CQC false /\ Answer obj question emem fam app all o_close4 CQE true /\
    Says1 obj question (fam E_SD) CQC o_close4 false.
  Proof.
    assert (S : Says1 obj question (fam E_SD) CQC o_close4 false).
    { cbn. split; [intros _|reflexivity]. exact (proj2 (JDCarrier.cross_sd _ L_close4) (proj1 JDDomain.early_close)). }
    split; [apply (answer_by E_SD); [cbn; tauto|reflexivity|exact S]|].
    split; [apply (answer_by E_T1); [cbn; tauto|reflexivity|vm_compute; reflexivity]|exact S].
  Qed.

  (** With MSD alone, Q-END is undecided: it applies and says nothing. *)
  Theorem close4_sd_undecided : NoAnswer obj question emem fam app [E_SD] o_close4 CQE.
  Proof.
    split; [intros N; discriminate (N E_SD (or_introl eq_refl))|].
    split; intros (i & [<-|[]] & _ & H); exact H.
  Qed.

  Theorem bare_out e q : NotApplicable obj emem app all (o_bare e) /\
    forall b, ~ Says obj question emem fam app all (o_bare e) q b.
  Proof.
    split; [intros [| | |] _; reflexivity|]. intros b (i & _ & A & _). destruct i; discriminate A.
  Qed.

  (** A system fact alone, with a Guaranteed verdict of TD-α v1.0: the
      record is absent, MT1 does not apply, and MTDA answers. *)
  Theorem system_out e (s : SysFact e) q :
    TDAlphaEntry.decideAlpha _ _ (fst (projT2 s)) = TDAlpha.Guaranteed ->
    app E_T1 (Obj e None (Some s)) = false /\ Answer obj question emem fam app all (Obj e None (Some s)) q false.
  Proof.
    intros G. split; [reflexivity|]. apply (answer_by E_TDA); [cbn; tauto|reflexivity|].
    cbn. split; [reflexivity|exact G].
  Qed.

  Theorem system_undecided e (s : SysFact e) q :
    TDAlphaEntry.decideAlpha _ _ (fst (projT2 s)) <> TDAlpha.Guaranteed ->
    NoAnswer obj question emem fam app all (Obj e None (Some s)) q.
  Proof.
    intros G. split; [intros N; discriminate (N E_TDA ltac:(cbn; tauto))|].
    split; intros (i & _ & A & H); destruct i; try discriminate A; cbn in H; destruct H as (_ & H'); exact (G H').
  Qed.

  (** TDS-F17: on D1 the facts do not decide the answer: two objects
      with the same facts (a record, no system) get opposite answers. *)
  Theorem d1_facts_not_decide :
    exists x y, facts x = facts y /\
      Answer obj question emem fam app all x CQC true /\ Answer obj question emem fam app all y CQC false.
  Proof.
    exists o_skip2, o_close4. split; [reflexivity|]. split; [exact (proj1 skip2_out)|exact (proj1 close4_out)].
  Qed.

End D1.

(** ** The family on two-hop systems *)
Module Pair.

  Record obj := Obj {
    front : ReqFwd.qwrite -> Prop;
    back : ReqFwd.backend;
    rfc : option { q : Profile & ((back = ReqFwd.be_spec q) * (forall w, front w -> ReqFwd.qw_ok w))%type };
    cl0 : option ((back = BodyDev.be_xspec BodyDev.cl0_all strict) * (forall w, Pair.ngx_front w -> front w))%type }.

  (** The question: can the back end read beyond a prefix of what was
      forwarded? *)
  Definition truth (_ : unit) (x : obj) : Prop := ~ Refine.NoSmuggle (front x) (back x).

  Inductive pmem := P_PAIR | P_DEV.
  Definition tag (i : pmem) : TSCand.mem := match i with P_PAIR => TSCand.MPAIR | P_DEV => TSCand.MDEV end.

  Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

  Definition fam (i : pmem) : theory obj unit :=
    match i with
    | P_PAIR => Th (fun _ => True) bool (fun x => is_some (rfc x)) (fun _ o b => o = true /\ b = false)
    | P_DEV => Th (fun _ => True) bool (fun x => is_some (cl0 x)) (fun _ o b => o = true /\ b = true)
    end.

  Definition facts (x : obj) : bool * bool := (is_some (rfc x), is_some (cl0 x)).
  Definition app (i : pmem) (x : obj) : bool := match i with P_PAIR => fst (facts x) | P_DEV => snd (facts x) end.
  Definition all : list pmem := [P_PAIR; P_DEV].

  Theorem prefix_blind : Blind obj pmem app facts.
  Proof. exists (fun i f => match i with P_PAIR => fst f | P_DEV => snd f end). intros [|] x; reflexivity. Qed.

  Theorem app_dom : AppDom obj unit pmem fam app.
  Proof. intros [|] x _; exact I. Qed.

  Theorem prefix_sound i q : Sound obj unit truth (fam i) q.
  Proof.
    intros x _. destruct i; cbn [fam Says1 says alpha].
    - split; [intros (_ & D); discriminate D|intros (R & _) N]. destruct (rfc x) as [[q' (E & F)]|]; [|discriminate R].
      apply N. intros fuel ws Hw. rewrite E. apply (TSCand.rfc_backend_safe q'). exact (Forall_impl _ F Hw).
    - split; [intros (R & _)|intros (_ & D); discriminate D]. destruct (cl0 x) as [(E & F)|]; [|discriminate R].
      intros H. apply TSCand.dev_refuted. intros fuel ws Hw. cbn. rewrite <- E. apply H. exact (Forall_impl _ F Hw).
  Qed.

  Theorem prefix_answer x b : Says obj unit pmem fam app all x tt b -> (truth tt x <-> b = true).
  Proof. exact (sound_answer _ _ truth _ fam app all x tt b app_dom (fun i _ => prefix_sound i tt)). Qed.

  Theorem prefix_no_conflict x : ~ Conflict obj unit pmem fam app all x tt.
  Proof. exact (sound_no_conflict _ _ truth _ fam app all x tt app_dom (fun i _ => prefix_sound i tt)). Qed.

  (** TDS-F17: on two-hop systems the applicable member's tag decides
      the answer: whatever is answered is true exactly when MDEV applies.
      The facts carry the proof of the answer; [prefix_blind] does not show
      that they were obtained independently of it. *)
  Theorem prefix_label_decides x b :
    Answer obj unit pmem fam app all x tt b -> (b = true <-> app P_DEV x = true).
  Proof.
    intros ((i & I & A & H) & N). destruct i; cbn in H; destruct H as (O & ->).
    - split; [discriminate|]. intros D. exfalso. apply N. exists P_DEV.
      split; [right; left; reflexivity|]. split; [exact D|]. cbn in D |- *. split; [exact D|reflexivity].
    - split; [intros _; exact A|reflexivity].
  Qed.

  Definition o_rfc (q : Profile) : obj := Obj ReqFwd.qw_ok (ReqFwd.be_spec q) (Some (existT _ q (eq_refl, fun w H => H))) None.
  Definition o_cl0 : obj := Obj Pair.ngx_front (BodyDev.be_xspec BodyDev.cl0_all strict) None (Some (eq_refl, fun w H => H)).

  Theorem rfc_pair_out q : Answer obj unit pmem fam app all (o_rfc q) tt false.
  Proof.
    apply (sound_answer_says _ _ truth _ fam app _ _ _ _ app_dom (fun i _ => prefix_sound i tt)).
    exists P_PAIR. split; [left; reflexivity|split; [reflexivity|split; reflexivity]].
  Qed.

  Theorem cl0_pair_out : Answer obj unit pmem fam app all o_cl0 tt true.
  Proof.
    apply (sound_answer_says _ _ truth _ fam app _ _ _ _ app_dom (fun i _ => prefix_sound i tt)).
    exists P_DEV. split; [right; left; reflexivity|split; [reflexivity|split; reflexivity]].
  Qed.

End Pair.
