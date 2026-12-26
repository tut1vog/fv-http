(** * SD-II-O, round 4 (file SOFour): where a violation of the main candidate comes from

    [SONs.KTRun] writes [HSIdle.Keeps] into every step, so the contrapositive
    of [SONs.local_obligations_rv] only says that a record list with
    [~ InstAttribRV] is not a [KTRun] (F121).  Here the labelling does not
    assume [Keeps]: [JTr] labels every step of an HF run ([HFConn.JStep]) and
    keeps the steps it took.  On it, a violation of [InstAttribRV] under
    [BodyAgrees] and [reads] means that not every client step kept
    (O-O3-2). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response Server HFContext HFServerConn HFClientConn HFConn HFMulti HSIdle SORead SOResp SONs.
Import ListNotations.

Definition step : Type := ((cconn * sconn) * (cconn * sconn))%type.

(** A labelled HF run that keeps its steps; no condition on them. *)
Inductive JTr (c : ccfg) (d : scfg) : list jev -> list step -> cconn * sconn -> Prop :=
| JT_here : JTr c d [] [] jfresh
| JT_step l t b b' : JTr c d l t b -> JStep c d b b' -> JTr c d (l ++ [jlab b b']) (t ++ [(b, b')]) b'.

Definition StepKeeps (x : step) : Prop := Keeps (fst (fst x)) (fst (snd x)).

Lemma jtr_jrun c d l t b : JTr c d l t b -> JRun c d jfresh b.
Proof. induction 1 as [|l t b b' _ IH H]; [apply JR_here|exact (JR_step _ _ _ _ _ IH H)]. Qed.

(** Every steady labelled run, and every [KTRun], is one. *)
Lemma kt_jtr c d l b : KTRun c d l b -> exists t, JTr c d l t b /\ Forall StepKeeps t.
Proof.
  induction 1 as [|l b b' _ (t & IH & F) H K]; [exists []; split; [apply JT_here|constructor]|].
  exists (t ++ [(b, b')]). split; [exact (JT_step _ _ _ _ _ _ IH H)|]. apply Forall_app. split; [exact F|]. constructor; [exact K|constructor].
Qed.

Lemma strun_jtr c d l b : STRun c d l b -> exists t, JTr c d l t b.
Proof.
  induction 1 as [|l b b' _ (t & IH) H _]; [exists []; apply JT_here|].
  exists (t ++ [(b, b')]). exact (JT_step _ _ _ _ _ _ IH H).
Qed.

(** A labelled run whose steps all keep is a [KTRun] with the same records. *)
Lemma jtr_kt c d l t b : JTr c d l t b -> Forall StepKeeps t -> KTRun c d l b.
Proof.
  induction 1 as [|l t b b' _ IH H]; intros F; [apply KT_here|].
  apply Forall_app in F as [F1 F2]. inversion F2 as [|x xs K _]; subst.
  exact (KT_step _ _ _ _ _ (IH F1) H K).
Qed.

(** O-O3-2: on any labelled HF run, the guarantee holds once every client
    step keeps; so a violation of [InstAttribRV] under the server's
    obligation and a client still reading is a run in which not every step
    kept. *)
Theorem jtr_rv c d l t k s : JTr c d l t (k, s) -> Forall StepKeeps t -> BodyAgrees k s -> reads k -> InstAttribRV k s l.
Proof. intros T F B Rk. exact (local_obligations_rv _ _ _ _ _ (jtr_kt _ _ _ _ _ T F) B Rk). Qed.

Corollary rv_violation_keeps c d l t k s : JTr c d l t (k, s) -> BodyAgrees k s -> reads k -> ~ InstAttribRV k s l ->
  ~ Forall StepKeeps t.
Proof. intros T B Rk N F. exact (N (jtr_rv _ _ _ _ _ _ T F B Rk)). Qed.

(** The steps of a labelled run are HF steps, in order, from the start. *)
Lemma jtr_steps c d l t b : JTr c d l t b -> forall x, In x t -> JStep c d (fst x) (snd x) /\ JRun c d jfresh (fst x).
Proof.
  induction 1 as [|l t b b' T IH H]; intros x I; [destruct I|].
  apply in_app_or in I as [I|[<-|[]]]; [exact (IH _ I)|]. split; [exact H|exact (jtr_jrun _ _ _ _ _ T)].
Qed.

(** [Keeps] is a negation, so it is stable, and the step that fails it can
    be named up to double negation, with no classical axiom. *)
Lemma not_forall_stable {A : Type} (P : A -> Prop) l : (forall x, ~ ~ P x -> P x) -> ~ Forall P l -> ~ ~ exists x, In x l /\ ~ P x.
Proof.
  intros St N E. apply N. induction l as [|x l IH]; [constructor|]. constructor.
  - apply St. intros Nx. exact (E (ex_intro _ x (conj (or_introl eq_refl) Nx))).
  - apply IH; [intros F; apply N; constructor; [apply St; intros Nx; exact (E (ex_intro _ x (conj (or_introl eq_refl) Nx)))|exact F]|].
    intros (y & I & Py). exact (E (ex_intro _ y (conj (or_intror I) Py))).
Qed.

Lemma stepkeeps_stable x : ~ ~ StepKeeps x -> StepKeeps x.
Proof. unfold StepKeeps, Keeps. tauto. Qed.

(** The step that fails is a client step that drifts ([HSIdle.Drifts]):
    a server step leaves the client as it was, and on a client step
    [Keeps] is not drifting ([HSIdle.keeps_step]). *)
Theorem rv_violation_drift c d l t k s : JTr c d l t (k, s) -> BodyAgrees k s -> reads k -> ~ InstAttribRV k s l ->
  ~ ~ exists x, In x t /\ KStep c (fst (fst x)) (fst (snd x)) /\ Drifts (fst (fst x)) (fst (snd x)).
Proof.
  intros T B Rk N E. apply (not_forall_stable _ _ stepkeeps_stable (rv_violation_keeps _ _ _ _ _ _ T B Rk N)).
  intros ((b, b') & I & Nk). destruct (jtr_steps _ _ _ _ _ T _ I) as (H & _). cbn [fst snd] in H, Nk. unfold StepKeeps in Nk. cbn [fst snd] in Nk.
  destruct H as [k0 k1 s0 Hk _ _|k0 s0 s1 _ _ _]; cbn [fst] in Nk |- *; [|exact (Nk (keeps_refl _))].
  apply Nk. apply (proj2 (keeps_step _ _ _ Hk)). intros D.
  apply E. exists ((k0, s0), (k1, s0)). cbn [fst snd]. split; [exact I|]. split; [exact Hk|exact D].
Qed.
