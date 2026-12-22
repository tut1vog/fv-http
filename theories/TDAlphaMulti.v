(** * TD51-TD59 (file TDAlphaMulti): TD-alpha over a fixed family of languages

    TD-IV-B, docs/td-iv-b-v1.md.  The family is fixed before any evaluation:
    [L_alpha] = [GenMsg; RfcMsg].

    - TD51, TD52.  [GuarF F W R]: the readers are in scope and some language
      of [F] carries both contracts.  [guarF_sound].
    - TD53.  Evidence moves along [GenMsg] in [RfcMsg]: an established writer
      contract upwards, an established reader contract downwards, a
      refutation the other way ([conv_w_up], [conv_r_down], ...).
    - TD54.  [decideF]: guaranteed when the readers are established in scope
      and one entry has both contracts established.  [decideF_one]: the same
      as guaranteed by one language; [report_joint]: the per-language
      verdicts are reported with the joint one; [decideF_guar],
      [decideF_sound].  [alpha_evidence]: which pairs of established
      evidence reduce to a common language; [alpha_evidence_cross]: the
      fourth does not.  [lang_not_code]: [Lang] does not make a code.
    - TD55.  [decideF_stable] under completion of every entry;
      [decideF_final].
    - TD56.  [guarF_rect]: the guaranteed pairs are a union of one rectangle
      per language.  Proposition A, [guarF_mono]; proposition B,
      [guarF_redundant]; [alpha_irredundant]: neither language of
      [L_alpha] is redundant.  [alpha_not_rect]: the union is not itself a
      rectangle.  [finite_langs_incomplete]: no finite family covers every
      safe pair of the synthetic readers ([TDAudit.no_finite_contracts]);
      [alpha_incomplete]: an example outside [L_alpha].
    - Proposition C.  [guarF_evidence]: evidence gives the fact, not
      conversely.  [guarF_dec_wlem]: deciding the fact for every writer set
      is the weak excluded middle, although [decideF] is a function.
    - TD57.  [sys_inhabited]; [refuser_degenerate]; [nondeg_example].
    - TD59.  [tri], [from_contract], [from_record]: where Q-END, Q-CROSS and
      UNKNOWN come from; [iface_consistent].  [same_record]: a record does
      not tell a refusal from a close; [parted_record]: it tells a parting.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Prefix.
From FvHttp Require Import MTSufficiency JDDomain JDSystem JCLocal JCComp TDContext TDJoint TDLayer TDContract TDAudit TDAlpha TDAlphaDef.
Import ListNotations.

(** ** TD51, TD52 *)
Definition L_alpha : list (bytes -> Prop) := [GenMsg; RfcMsg].

Definition GuarF (F : list (bytes -> Prop)) W R : Prop :=
  InScope R /\ exists M, In M F /\ Lang M /\ WritesAll M W /\ ReadsAll M R.

Theorem guarF_sound F W R : GuarF F W R -> SysSafe W R.
Proof. intros (S & M & _ & L & Hw & Hr). exact (lift M W R L S Hw Hr). Qed.

Lemma gen_lang : Lang GenMsg.
Proof. intros x Gx. exact (rfc_lang' x (gen_rfc x Gx)). Qed.
Lemma alpha_lang M : In M L_alpha -> Lang M.
Proof. intros [<-|[<-|[]]]; [exact gen_lang|exact rfc_lang']. Qed.

(** ** TD53: moving evidence along an inclusion *)
Section Conv.
  Variables (M M' : bytes -> Prop) (I : forall x, M x -> M' x) (W : list bytes -> Prop) (R : hdesc -> Prop).

  Definition conv_w_up (e : evid (WritesAll M W)) : evid (WritesAll M' W) :=
    match e with Est p => Est (proj1 (guar_mono M M' W R I) p) | Out => Out | Unrep => Unrep | _ => Unk end.
  Definition conv_w_down (e : evid (WritesAll M' W)) : evid (WritesAll M W) :=
    match e with Ref n => Ref (fun p => n (proj1 (guar_mono M M' W R I) p)) | Out => Out | Unrep => Unrep | _ => Unk end.
  Definition conv_r_down (e : evid (ReadsAll M' R)) : evid (ReadsAll M R) :=
    match e with Est p => Est (proj2 (guar_mono M M' W R I) p) | Out => Out | Unrep => Unrep | _ => Unk end.
  Definition conv_r_up (e : evid (ReadsAll M R)) : evid (ReadsAll M' R) :=
    match e with Ref n => Ref (fun p => n (proj2 (guar_mono M M' W R I) p)) | Out => Out | Unrep => Unrep | _ => Unk end.

  (** Nothing is established or refuted that was not. *)
  Theorem conv_states (a : evid (WritesAll M W)) (b : evid (WritesAll M' W)) (c : evid (ReadsAll M' R)) (d : evid (ReadsAll M R)) :
    (state (conv_w_up a) = ESTABLISHED <-> state a = ESTABLISHED) /\ state (conv_w_up a) <> REFUTED /\
    (state (conv_w_down b) = REFUTED <-> state b = REFUTED) /\ state (conv_w_down b) <> ESTABLISHED /\
    (state (conv_r_down c) = ESTABLISHED <-> state c = ESTABLISHED) /\ state (conv_r_down c) <> REFUTED /\
    (state (conv_r_up d) = REFUTED <-> state d = REFUTED) /\ state (conv_r_up d) <> ESTABLISHED.
  Proof. destruct a, b, c, d; cbn; repeat split; congruence. Qed.
End Conv.

(** ** TD54: one entry per language *)
Section Decide.
  Variables (W : list bytes -> Prop) (R : hdesc -> Prop).

  Definition entry : Type := { M : bytes -> Prop & (Lang M * evid (WritesAll M W) * evid (ReadsAll M R))%type }.
  Definition ew (e : entry) : evid (WritesAll (projT1 e) W) := snd (fst (projT2 e)).
  Definition er (e : entry) : evid (ReadsAll (projT1 e) R) := snd (projT2 e).
  Definition both (e : entry) : bool := match ew e, er e with Est _, Est _ => true | _, _ => false end.
  Definition decideF (es : list entry) (sc : evid (InScope R)) : averdict :=
    match sc with Est _ => if existsb both es then Guaranteed else Undecided | _ => Undecided end.

  Theorem decideF_one es sc : decideF es sc = Guaranteed <-> exists e, In e es /\ decide (ew e) (er e) sc = Guaranteed.
  Proof.
    unfold decideF. split.
    - destruct sc; try discriminate. destruct (existsb both es) eqn:X; [|discriminate]. intros _.
      apply existsb_exists in X as (e & I & B). exists e. split; [exact I|]. unfold both in B. unfold decide.
      destruct (ew e), (er e); try discriminate; reflexivity.
    - intros (e & I & D). unfold decide in D. destruct (ew e) eqn:A; try discriminate; destruct (er e) eqn:B; try discriminate;
        destruct sc; try discriminate.
      replace (existsb both es) with true; [reflexivity|]. symmetry. apply existsb_exists. exists e. split; [exact I|]. unfold both. rewrite A, B. reflexivity.
  Qed.

  Theorem decideF_guar es sc : decideF es sc = Guaranteed -> GuarF (map (@projT1 _ _) es) W R.
  Proof.
    intros D. apply decideF_one in D as (e & I & D). unfold decide in D.
    destruct (ew e) as [p| | | |] eqn:A; try discriminate; destruct (er e) as [q| | | |] eqn:B; try discriminate; destruct sc as [s| | | |]; try discriminate.
    split; [exact s|]. exists (projT1 e). split; [apply in_map, I|]. split; [exact (fst (fst (projT2 e)))|]. split; [exact p|exact q].
  Qed.

  Corollary decideF_sound es sc : decideF es sc = Guaranteed -> SysSafe W R.
  Proof. intros D. exact (guarF_sound _ W R (decideF_guar es sc D)). Qed.

  (** The per-language verdicts are reported together with the joint one. *)
  Definition report (es : list entry) (sc : evid (InScope R)) : list averdict * averdict :=
    (map (fun e => decide (ew e) (er e) sc) es, decideF es sc).

  Theorem report_joint es sc : snd (report es sc) = Guaranteed <-> In Guaranteed (fst (report es sc)).
  Proof.
    cbn. rewrite decideF_one. rewrite in_map_iff. split; intros (e & A & B); exists e; split; assumption.
  Qed.

  (** ** TD55 *)
  Definition ECompletes (e e' : entry) : Prop := projT1 e = projT1 e' /\
    (state (ew e) = ESTABLISHED -> state (ew e') = ESTABLISHED) /\ (state (er e) = ESTABLISHED -> state (er e') = ESTABLISHED).

  Lemma both_state e : both e = true <-> state (ew e) = ESTABLISHED /\ state (er e) = ESTABLISHED.
  Proof. unfold both. destruct (ew e), (er e); cbn; split; try discriminate; try (intros (X & Y); discriminate); auto. Qed.

  Lemma f2_left es es' : Forall2 ECompletes es es' -> forall e, In e es -> exists e', In e' es' /\ ECompletes e e'.
  Proof.
    intros F. induction F as [|a b l l' H F IH]; intros e I; [destruct I|]. destruct I as [<-|I].
    - exists b. split; [left; reflexivity|exact H].
    - destruct (IH e I) as (e' & I' & C). exists e'. split; [right; exact I'|exact C].
  Qed.

  Theorem decideF_stable es es' sc sc' : Forall2 ECompletes es es' -> Completes sc sc' ->
    decideF es sc = Guaranteed -> decideF es' sc' = Guaranteed.
  Proof.
    intros F C D. apply decideF_one in D as (e & I & D). destruct (f2_left _ _ F e I) as (e' & I' & (_ & Hw & Hr)). apply decideF_one.
    exists e'. split; [exact I'|]. unfold decide in D |- *.
    destruct (ew e) eqn:A; try discriminate; destruct (er e) eqn:B; try discriminate; destruct sc; try discriminate.
    try rewrite A in Hw; try rewrite B in Hr; cbn [state] in Hw, Hr. specialize (Hw eq_refl). specialize (Hr eq_refl).
    destruct (ew e'); try discriminate; destruct (er e'); try discriminate. destruct sc'; try contradiction; reflexivity.
  Qed.

  Theorem decideF_final (es' : list entry) (sc sc' : evid (InScope R)) : Final sc -> Completes sc sc' -> decideF es' sc' = Undecided.
  Proof. intros Fi C. unfold decideF. destruct sc; try contradiction; destruct sc'; try contradiction; reflexivity. Qed.
End Decide.

(** ** TD53, TD54: which pairs of established evidence give a common language *)
Theorem alpha_evidence W R : InScope R ->
  (WritesAll GenMsg W /\ ReadsAll GenMsg R) \/ (WritesAll GenMsg W /\ ReadsAll RfcMsg R) \/ (WritesAll RfcMsg W /\ ReadsAll RfcMsg R) ->
  GuarF L_alpha W R.
Proof.
  intros S H. split; [exact S|]. destruct H as [(A & B)|[(A & B)|(A & B)]].
  - exists GenMsg. split; [left; reflexivity|]. split; [exact gen_lang|split; assumption].
  - exists GenMsg. split; [left; reflexivity|]. split; [exact gen_lang|]. split; [exact A|].
    exact (proj2 (guar_mono GenMsg RfcMsg W R gen_rfc) B).
  - exists RfcMsg. split; [right; left; reflexivity|]. split; [exact rfc_lang'|split; assumption].
Qed.

(** The fourth combination does not suffice: a writer of RfcMsg and a reader of GenMsg can be unsafe. *)
Theorem alpha_evidence_cross : exists W R, InScope R /\ WritesAll RfcMsg W /\ ReadsAll GenMsg R /\ ~ SysSafe W R.
Proof.
  destruct lang_tradeoff as ((A & _) & _ & (_ & C) & _). destruct cross_lang_unsafe as (Sp & Q).
  exists (eq [msg_lf]), (eq (stateless picky)). split; [exact Sp|]. split; [exact A|]. split; [exact C|].
  intros H. exact (proj2 (H _ (ex_intro _ [msg_lf] (ex_intro _ (stateless picky) (conj eq_refl (conj eq_refl eq_refl))))) Q).
Qed.

(** [Lang] asks only that messages be non-empty; it does not make a language a code. *)
Theorem lang_not_code : let M := fun x : bytes => x = [one] \/ x = [one; one] in
  Lang M /\ Forall M [[one]; [one]] /\ Forall M [[one; one]] /\ concat [[one]; [one]] = concat [[one; one]].
Proof. cbn. split; [intros x [->| ->]; discriminate|]. split; [repeat constructor; left; reflexivity|]. split; [repeat constructor; right; reflexivity|reflexivity]. Qed.

(** ** TD56: rectangles *)
Definition Rect (M : bytes -> Prop) W R : Prop := Lang M /\ WritesAll M W /\ ReadsAll M R.

Theorem guarF_rect F W R : GuarF F W R <-> InScope R /\ exists M, In M F /\ Rect M W R.
Proof. reflexivity. Qed.

Theorem guarF_mono F1 F2 W R : incl F1 F2 -> GuarF F1 W R -> GuarF F2 W R.
Proof. intros I (S & M & In1 & H). split; [exact S|]. exists M. split; [apply I, In1|exact H]. Qed.

Theorem guarF_redundant M F : (forall W R, Rect M W R -> exists M', In M' F /\ Rect M' W R) -> forall W R, GuarF (M :: F) W R <-> GuarF F W R.
Proof.
  intros H W R. split; [|apply guarF_mono; intros x I; right; exact I].
  intros (S & M0 & I & X). split; [exact S|]. destruct I as [E|I]; [subst; exact (H W R X)|exists M0; split; assumption].
Qed.

Theorem alpha_irredundant :
  (exists W R, Rect RfcMsg W R /\ ~ Rect GenMsg W R) /\ (exists W R, Rect GenMsg W R /\ ~ Rect RfcMsg W R).
Proof.
  destruct lang_tradeoff as (A & B & C & D). split.
  - exists (eq [msg_lf]), (eq (stateless (rfc_read lenient_req))). split; [split; [exact rfc_lang'|exact A]|intros (_ & X); exact (B X)].
  - exists (eq [msg_chunked]), (eq (stateless picky)). split; [split; [exact gen_lang|exact C]|intros (_ & X); exact (D X)].
Qed.

(** The union is not a rectangle: its corners do not combine. *)
Theorem alpha_not_rect :
  GuarF L_alpha (eq [msg_lf]) (eq (stateless (rfc_read lenient_req))) /\ GuarF L_alpha (eq [msg_chunked]) (eq (stateless picky)) /\
  ~ SysSafe (eq [msg_lf]) (eq (stateless picky)).
Proof.
  destruct lang_tradeoff as (A & _ & C & _). destruct cross_lang_unsafe as (Sp & Q). split; [|split].
  - split; [intros hr <- h; exact (rfc_valid lenient_req)|]. exists RfcMsg. split; [right; left; reflexivity|]. split; [exact rfc_lang'|exact A].
  - split; [exact Sp|]. exists GenMsg. split; [left; reflexivity|]. split; [exact gen_lang|exact C].
  - intros H. exact (proj2 (H _ (ex_intro _ [msg_lf] (ex_intro _ (stateless picky) (conj eq_refl (conj eq_refl eq_refl))))) Q).
Qed.

Theorem finite_langs_incomplete D (F : list (bytes -> Prop)) : (forall M, In M F -> Lang M) ->
  ~ (forall w r, WOk w -> InDSL D r -> ~ QCross (sys w r) /\ ~ QEnd (sys w r) -> exists M, In M F /\ Writes M w /\ Reads M r).
Proof.
  intros L H. apply (no_finite_contracts (InDSL D) QEnd (map (fun M => (Writes M, Reads M)) F) (cuts_dsl D) (or_intror eq_refl)).
  - intros c Ic w r O Dr (Hw & Hr). apply in_map_iff in Ic as (M & <- & IM). cbn in Hw, Hr.
    destruct Dr as (sp & _ & ->). exact (proj2 (contract_sound M w _ (L M IM) (dsl_valid sp) (dsl_tight sp) Hw Hr)).
  - intros w r O Dr N. assert (Nc : ~ QCross (sys w r)).
    { destruct Dr as (sp & _ & ->). intros C. exact (N (tight_cross w _ O (dsl_valid sp) (dsl_tight sp) C)). }
    destruct (H w r O Dr (conj Nc N)) as (M & IM & Hw & Hr). exists (Writes M, Reads M). split; [apply in_map_iff; exists M; auto|split; assumption].
Qed.

Lemma not_rfc3 : ~ RfcMsg [one; ax; dx].
Proof. rewrite <- rfc_dec. vm_compute. discriminate. Qed.

Theorem alpha_incomplete : SysSafe w3 r3 /\ InScope r3 /\ ~ GuarF L_alpha w3 r3.
Proof.
  destruct refuted_safe_w as (_ & _ & S & Sf). split; [exact Sf|]. split; [exact S|].
  intros (_ & M & I & _ & Hw & _). specialize (Hw _ eq_refl). inversion Hw as [|? ? X _]; subst.
  destruct I as [<-|[<-|[]]]; [exact (not_rfc3 (gen_rfc _ X))|exact (not_rfc3 X)].
Qed.

(** ** Proposition C *)
Theorem guarF_evidence W R (e : entry W R) sc : decideF W R [e] sc = Guaranteed -> GuarF [projT1 e] W R.
Proof. intros D. exact (decideF_guar W R [e] sc D). Qed.

Theorem guarF_unk W R (L : Lang GenMsg) : decideF W R [existT _ GenMsg (L, Unk, Unk)] Unk = Undecided.
Proof. reflexivity. Qed.

Theorem guarF_dec_wlem : (forall W, GuarF L_alpha W (eq refuser) \/ ~ GuarF L_alpha W (eq refuser)) -> forall P : Prop, ~ P \/ ~ ~ P.
Proof.
  intros D P. set (W := fun w : list bytes => P /\ w = [[one; ax; dx]]).
  assert (S : InScope (eq refuser)) by (intros hr <- h; split; intros s m c k E; discriminate).
  destruct (D W) as [(_ & M & I & _ & Hw & _)|N].
  - left. intros p. specialize (Hw _ (conj p eq_refl)). inversion Hw as [|? ? X _]; subst.
    destruct I as [<-|[<-|[]]]; [exact (not_rfc3 (gen_rfc _ X))|exact (not_rfc3 X)].
  - right. intros np. apply N. split; [exact S|]. exists GenMsg. split; [left; reflexivity|]. split; [exact gen_lang|].
    split; [intros w (p & _); contradiction|intros hr <- hs x ts _ _ _; exact I].
Qed.

(** ** TD57: inhabited, runs, reads to the end *)
Theorem sys_inhabited W R : (exists e, Sys W R e) <-> (exists w, W w) /\ (exists hr, R hr).
Proof. split; [intros (e & w & hr & Ww & Rh & _); eauto|intros ((w & Ww) & (hr & Rh)); exists (hsys w hr), w, hr; auto]. Qed.

Definition NonDeg (W : list bytes -> Prop) (R : hdesc -> Prop) : Prop :=
  exists w hr, W w /\ R hr /\ w <> [] /\ explain 0 (fix_input hr (concat w)) w = Finished.

Theorem refuser_degenerate : GuarF L_alpha (eq [msg_chunked]) (eq refuser) /\ (exists e, Sys (eq [msg_chunked]) (eq refuser) e) /\
  ~ NonDeg (eq [msg_chunked]) (eq refuser).
Proof.
  split; [|split].
  - split; [intros hr <- h; split; intros s m c k E; discriminate|]. exists GenMsg. split; [left; reflexivity|]. split; [exact gen_lang|].
    split; [intros w <-; repeat constructor; exact gen_chunked|intros hr <- hs x ts _ _ _; exact I].
  - apply sys_inhabited. split; eexists; reflexivity.
  - intros (w & hr & <- & <- & _ & E). discriminate E.
Qed.

Theorem nondeg_example : NonDeg (eq [msg_chunked]) (eq (stateless (rfc_read lenient_req))) /\
  GuarF L_alpha (eq [msg_chunked]) (eq (stateless (rfc_read lenient_req))).
Proof.
  split.
  - exists [msg_chunked], (stateless (rfc_read lenient_req)). split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. vm_compute. reflexivity.
  - split; [intros hr <- h; exact (rfc_valid lenient_req)|]. exists GenMsg. split; [left; reflexivity|]. split; [exact gen_lang|].
    split; [intros w <-; repeat constructor; exact gen_chunked|intros hr <-; apply hreads_stateless].
    intros x ts Mx Mt. exact (rfc_reads lenient_req x ts (gen_rfc x Mx) (Forall_impl _ gen_rfc Mt)).
Qed.

(** ** TD59: where each answer comes from *)
Inductive tri := TNo | TYes | TUnknown.
(** From the contract layer: no, or unknown; never yes. *)
Definition from_contract (v : averdict) : tri := match v with Guaranteed => TNo | Undecided => TUnknown end.
(** From an execution record: yes or no for that execution; unknown without one. *)
Definition from_record (q : exec -> bool) (e : option exec) : tri :=
  match e with Some e => if q e then TYes else TNo | None => TUnknown end.

Theorem iface_consistent W R (es : list (entry W R)) sc e : Sys W R e -> decideF W R es sc = Guaranteed ->
  from_contract (decideF W R es sc) = TNo /\ from_record qcrossb (Some e) = TNo /\ from_record qendb (Some e) = TNo.
Proof.
  intros Se D. rewrite D. destruct (decideF_sound W R es sc D e Se) as (Nc & Ne). split; [reflexivity|]. cbn.
  destruct (qcrossb e) eqn:X; [apply qcrossb_spec in X; contradiction|]. destruct (qendb e) eqn:Y; [apply qendb_spec in Y; contradiction|]. split; reflexivity.
Qed.

Definition w22 : list bytes := [[one; ax]; [one; ax]].
Definition closer : rdesc := fun s => if length s =? 4 then Some (2, 2, true) else None.
Definition stopper : rdesc := fun s => if length s =? 4 then Some (2, 2, false) else None.

Theorem same_record : Valid closer /\ Tight closer /\ Valid stopper /\ Tight stopper /\
  sys w22 closer = sys w22 stopper /\ explain 0 closer w22 = Closed 1 /\ explain 0 stopper w22 = Refused 1.
Proof.
  split; [intros s m c k E; unfold closer in E; destruct (length s =? 4) eqn:X; [apply Nat.eqb_eq in X; injection E as <- <- _; lia|discriminate]|].
  split; [intros s m c k E; unfold closer in E; destruct (length s =? 4); [injection E as _ _ <-; discriminate|discriminate]|].
  split; [intros s m c k E; unfold stopper in E; destruct (length s =? 4) eqn:X; [apply Nat.eqb_eq in X; injection E as <- <- _; lia|discriminate]|].
  split; [intros s m c k E _; unfold stopper in E; destruct (length s =? 4); [injection E as <- <- _; reflexivity|discriminate]|].
  repeat split; reflexivity.
Qed.

Theorem parted_record w r : WOk w -> Valid r -> Tight r -> ((exists j n m, explain 0 r w = Parted j n m) <-> QEnd (sys w r)).
Proof.
  intros O V T. rewrite (diverge_end w r O V T). split.
  - intros (j & n & m & E). apply explain_diverge in E. rewrite E. discriminate.
  - destruct (diverge 0 r w) as [((j, n), m)|] eqn:E; [|congruence]. intros _. exists j, n, m. apply explain_diverge, E.
Qed.
