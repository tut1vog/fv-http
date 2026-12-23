(** * TDS15–TDS18 (file TSProto): the first prototype of a heterogeneous family, on D1

    TD-Σ-II-A, docs/td-sigma-ii-a-v1.md.  Four assets of the TD-Σ-I
    registry: SM-D1 is the common carrier (the legal executions of D1,
    [lexec]); TS-SD, TS-T1 and TS-TDB are three local theories of
    [TSFamily] on it, with three kinds of questions: Q-CROSS, Q-END, and
    the origin question "does reader message k take bytes of written
    message j" ([origin], TDBeta).

    - TDS15 [sdT], [t1T], [tbT], [fam].  The SD theory observes the SD v1.0
      carrier [sd_hop] and says only what its verdict [SDsafe] says, which
      is a proposition on the carrier.  T1 observes [t1_obs]; TD-beta its
      table.  Each applies to every legal execution.
    - TDS16 [fam_sound], [fam_no_conflict], [fam_agree]: all three are
      sound on every question, so they never conflict and agree whenever
      two of them answer.
    - TDS17, observation against observation.  [sd_factor], [tb_factor]:
      on D1 the SD carrier and the table are functions of T1's
      observation, so [product_t1]: the joint observation of all three on
      one execution (the product) tells apart exactly what T1 does.  With
      [TDBeta.table_below_t1] (strict) the product adds no information to
      T1.  The union adds no answer either: [t1_complete], [tb_complete];
      [sd_qc_complete] and [sd_silent]: SD answers Q-CROSS and nothing
      else; [union_is_t1] (proposition Σ-C, positive here): the outcome of
      the family on every legal execution and question is T1's answer.
      The three keep different information: the table keeps strictly
      less than T1 ([TDBeta.table_below_t1]); what holds is that their
      product adds nothing to T1, and that on these tasks T1 and the table
      answer alike.  [tb_coarser]: the table is a strictly coarser
      observation than T1 that is still sound and complete on all three
      questions, an instance of a common abstraction for these tasks (no
      minimality is claimed).  The SD verdict differs from its carrier:
      [sd_silent] against [JDCarrier.end_hop] (the carrier expresses
      Q-END, the verdict does not); and [TDBeta.tab_order]: the table
      depends on the order of positions alone.
    - TDS18, the TD-alpha v1.0 guarantee on executions.  [alpha_legal]:
      every execution of a guaranteed system is legal, so the hypothesis
      [Legal e] of the bridge is derived, not assumed.  [alpha_sd]: the
      guarantee gives the SD verdict and the absence of Q-END on every
      execution of the system; [entry_sd] from [decideAlpha];
      [alpha_t1]: in T1's terms.  [JDCarrier.sd_verdict_not_end] shows only
      that the SD verdict alone does not give the absence of Q-END.  Whether
      the full execution properties on every execution of a system give
      the language contract of TD-alpha is not settled here.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes JDDomain JDCarrier JCLocal JCComp TDContract TDAlphaDef TDAlphaMulti TDAlphaReach TDAlphaEntry TDBeta PSRealize TSFamily.
From FvHttp Require SDGeneric SDTrans MTSDCarrier TDAlpha.
Import ListNotations.

(** ** TDS15: the prototype *)
Definition lexec : Type := { e : exec | Legal e }.
Definition ex (x : lexec) : exec := proj1_sig x.

Inductive question := QC | QE | QO (k j : nat).

Definition at2 (t : list (list bool)) (k j : nat) : bool := nth j (nth k t []) false.

Definition truth (q : question) (x : lexec) : Prop :=
  match q with
  | QC => QCross (ex x)
  | QE => QEnd (ex x)
  | QO k j => at2 (origin (ex x)) k j = true
  end.

Definition sd_says (q : question) (o : SDTrans.hop nat) (b : bool) : Prop :=
  match q with QC => (b = false /\ MTSDCarrier.SDsafe o) \/ (b = true /\ ~ MTSDCarrier.SDsafe o) | _ => False end.

Definition t1_says (q : question) (o : list (nat * nat) * list (nat * nat)) (b : bool) : Prop :=
  match q with
  | QC => t1_cross o = b
  | QE => t1_end o = b
  | QO k j => at2 (map (map meets) (tab (fst o) (snd o))) k j = b
  end.

Definition tb_says (q : question) (o : list (list place)) (b : bool) : Prop :=
  match q with
  | QC => existsb (fun row => negb (existsb begins row)) o = b
  | QE => existsb (existsb misends) o = b
  | QO k j => at2 (map (map meets) o) k j = b
  end.

Definition sdT : theory lexec question := Th (fun _ => True) _ (fun x => sd_hop (ex x)) sd_says.
Definition t1T : theory lexec question := Th (fun _ => True) _ (fun x => t1_obs (ex x)) t1_says.
Definition tbT : theory lexec question := Th (fun _ => True) _ (fun x => table (ex x)) tb_says.

Inductive tid := tSD | tT1 | tTB.
Definition fam (i : tid) : theory lexec question := match i with tSD => sdT | tT1 => t1T | tTB => tbT end.
Definition app (_ : tid) (_ : lexec) : bool := true.
Definition all : list tid := [tSD; tT1; tTB].

Lemma app_dom : AppDom lexec question tid fam app.
Proof. intros [| |] x _; exact I. Qed.

Lemma origin_t1 e k j : at2 (origin e) k j = at2 (map (map meets) (tab (fst (t1_obs e)) (snd (t1_obs e)))) k j.
Proof. rewrite table_origin. reflexivity. Qed.

Lemma bool_iff (P : Prop) (c b : bool) : (c = true <-> P) -> c = b -> (P <-> b = true).
Proof. intros H <-. symmetry. exact H. Qed.

(** ** TDS16: soundness and agreement *)
Theorem t1_sound q : Sound lexec question truth t1T q.
Proof.
  intros x _. destruct (t1_exact (ex x)) as (C & E).
  assert (K : forall b, Says1 lexec question t1T q x b -> (truth q x <-> b = true)).
  { intros b H. destruct q as [| |k j].
    - cbn in H |- *. exact (bool_iff _ _ _ C H).
    - cbn in H |- *. exact (bool_iff _ _ _ E H).
    - unfold Says1 in H. cbn [says t1T alpha t1_says truth] in H |- *. rewrite origin_t1, H. tauto. }
  split; [intros H; exact (proj2 (K _ H) eq_refl)|intros H T; discriminate (proj1 (K _ H) T)].
Qed.

Theorem tb_sound q : Sound lexec question truth tbT q.
Proof.
  intros x _.
  assert (K : forall b, Says1 lexec question tbT q x b -> (truth q x <-> b = true)).
  { intros b H. destruct q as [| |k j].
    - cbn in H |- *. exact (bool_iff _ _ _ (table_cross (ex x)) H).
    - cbn in H |- *. exact (bool_iff _ _ _ (table_end (ex x)) H).
    - unfold Says1 in H. cbn [says tbT alpha tb_says truth] in H |- *. rewrite table_origin, H. tauto. }
  split; [intros H; exact (proj2 (K _ H) eq_refl)|intros H T; discriminate (proj1 (K _ H) T)].
Qed.

Theorem sd_sound q : Sound lexec question truth sdT q.
Proof.
  intros [e L] _. unfold Says1. destruct q as [| |k j]; cbn; [|split; intros []..].
  pose proof (cross_sd e L) as S. split.
  - intros [(D & _)|(_ & N)]; [discriminate|]. rewrite <- qcrossb_spec. destruct (qcrossb e) eqn:Q; [reflexivity|].
    exfalso. apply N, S. rewrite <- qcrossb_spec, Q. discriminate.
  - intros [(_ & Y)|(D & _)]; [exact (proj1 S Y)|discriminate].
Qed.

Theorem fam_sound i q : Sound lexec question truth (fam i) q.
Proof. destruct i; [apply sd_sound|apply t1_sound|apply tb_sound]. Qed.

Theorem fam_no_conflict l x q : ~ Conflict lexec question tid fam app l x q.
Proof. apply (sound_no_conflict _ _ truth _ _ _ _ _ _ app_dom). intros i _. apply fam_sound. Qed.

Lemma fam_dom i x : dom lexec question (fam i) x.
Proof. destruct i; exact I. Qed.

Theorem fam_agree i j x q b c : Says1 lexec question (fam i) q x b -> Says1 lexec question (fam j) q x c -> b = c.
Proof.
  intros H H'. pose proof (sound_says _ _ _ _ _ _ _ (fam_sound i q) (fam_dom i x) H) as A.
  pose proof (sound_says _ _ _ _ _ _ _ (fam_sound j q) (fam_dom j x) H') as B. destruct b, c; try reflexivity.
  - discriminate (proj1 B (proj2 A eq_refl)).
  - discriminate (proj1 A (proj2 B eq_refl)).
Qed.

(** ** TDS17: what each answers, and observation against observation *)
Theorem t1_complete q : Complete lexec question t1T q.
Proof. intros x _. destruct q as [| |k j]; eexists; reflexivity. Qed.

Theorem tb_complete q : Complete lexec question tbT q.
Proof. intros x _. destruct q as [| |k j]; eexists; reflexivity. Qed.

Theorem sd_qc_complete : Complete lexec question sdT QC.
Proof.
  intros [e L] _. unfold Answers, Says1. cbn. pose proof (cross_sd e L) as S.
  destruct (qcrossb e) eqn:Q.
  - exists true. right. split; [reflexivity|]. intros Y. apply (proj1 S Y). apply qcrossb_spec, Q.
  - exists false. left. split; [reflexivity|]. apply S. rewrite <- qcrossb_spec, Q. discriminate.
Qed.

Theorem sd_silent q x b : q <> QC -> ~ Says1 lexec question sdT q x b.
Proof. intros N. destruct q; [congruence|intros []..]. Qed.

Theorem tb_coarser : Finer Legal t1_obs table /\ ~ Finer Legal table t1_obs /\
  forall q, Sound lexec question truth tbT q /\ Complete lexec question tbT q.
Proof. destruct table_below_t1 as (F & N). split; [exact F|split; [exact N|]]. intros q. split; [apply tb_sound|apply tb_complete]. Qed.

Definition sd_of (o : list (nat * nat) * list (nat * nat)) : SDTrans.hop nat :=
  SDTrans.Hop (map (fun x => SDGeneric.WM (fst x) (fst x) (SDGeneric.iv (fst x) (snd x))) (fst o))
                (map (fun x => SDGeneric.RM (fst x) (SDGeneric.iv (fst x) (snd x))) (snd o)).

Theorem sd_factor e : sd_hop e = sd_of (t1_obs e).
Proof. unfold sd_hop, sd_of, t1_obs, marks. cbn [fst snd]. rewrite map_map. reflexivity. Qed.

Theorem tb_factor e : table e = tab (fst (t1_obs e)) (snd (t1_obs e)).
Proof. reflexivity. Qed.

Theorem product_t1 e e' : t1_obs e = t1_obs e' <-> (sd_hop e, t1_obs e, table e) = (sd_hop e', t1_obs e', table e').
Proof.
  split; [intros E; rewrite !sd_factor, !tb_factor, E; reflexivity|].
  intros E. exact (f_equal (fun t => snd (fst t)) E).
Qed.

Theorem union_is_t1 x q b : Answer lexec question tid fam app all x q b <-> Says1 lexec question t1T q x b.
Proof.
  split.
  - intros ((i & _ & _ & H) & _). destruct (t1_complete q x I) as (c & H'). rewrite (fam_agree i tT1 x q b c H H'). exact H'.
  - intros H. apply (sound_answer_says _ _ truth _ _ _ _ _ _ _ app_dom); [intros i _; apply fam_sound|].
    exists tT1. split; [right; left; reflexivity|split; [reflexivity|exact H]].
Qed.

(** ** TDS18: the TD-alpha v1.0 guarantee on executions *)
Theorem alpha_legal F W R e : GuarR F W R -> Sys W R e -> Legal e.
Proof.
  intros (S & M & _ & L & WA & _) (w & hr & Ww & Rh & ->). unfold hsys. apply sys_legal.
  - exact (writes_ok M w L (WA w Ww)).
  - intros s m c k H. unfold fix_input in H. exact (proj1 (S hr Rh _) s m c k H).
Qed.

Theorem alpha_sd F W R e : GuarR F W R -> Sys W R e -> MTSDCarrier.SDsafe (sd_hop e) /\ ~ QEnd e.
Proof.
  intros G Y. destruct (guarR_sound F W R G e Y) as (C & E). split; [|exact E].
  exact (proj2 (cross_sd e (alpha_legal F W R e G Y)) C).
Qed.

Corollary entry_sd W R a e : decideAlpha W R a = TDAlpha.Guaranteed -> Sys W R e -> MTSDCarrier.SDsafe (sd_hop e) /\ ~ QEnd e.
Proof. intros D. exact (alpha_sd _ W R e (decideAlpha_guar W R a D)). Qed.

Corollary alpha_t1 F W R e : GuarR F W R -> Sys W R e -> t1_cross (t1_obs e) = false /\ t1_end (t1_obs e) = false.
Proof.
  intros G Y. destruct (guarR_sound F W R G e Y) as (C & E). destruct (t1_exact e) as (Ct & Et).
  split; [destruct (t1_cross (t1_obs e)); [exfalso; exact (C (proj1 Ct eq_refl))|reflexivity]|].
  destruct (t1_end (t1_obs e)); [exfalso; exact (E (proj1 Et eq_refl))|reflexivity].
Qed.
