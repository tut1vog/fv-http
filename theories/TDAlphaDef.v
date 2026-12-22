(** * TD41-TD49 (file TDAlphaDef): TD-alpha as a definition over systems

    TD-IV-A, docs/td-iv-a-v1.md.  [TDAlpha] proved the contract for one
    sequence of messages and one reader.  Here the objects are a writer's
    set of possible outputs and a family of readers with state.

    - TD41, TD42.  A reader with state, [hdesc]: its next step depends on
      what it has consumed and what is left.  [fix_input] is the reader on
      one input; [fix_hist]: the state passed is the consumed prefix.  A
      writer is a set [W] of sequences, a reader component a set [R] of
      such readers (configurations, choices).  [Sys W R]: every execution
      of a writer of [W] with a reader of [R], on one connection.
    - TD43.  [WritesAll], [HReads], [ReadsAll], [InScope].  [lift]: the
      contract on both sets gives safety of every execution of the system;
      [lift_can]: in the existential form of [JDSystem.Can].
      [hreads_not_needed]: for readers with state the demand is more than
      needed: it asks about states the reader never reaches.
    - TD45, TD46.  Evidence apart from facts: [evid P] is a proof of [P], a
      proof of its negation, or one of three ways of having none.
      [decide]: guaranteed only when the three facts are established.
      [decide_sound]; [decide_stable] under completion of evidence;
      [decide_final]: refuted or out of scope stays undecided.
      [refuted_safe_w], [refuted_safe_r]: a refuted contract is no
      evidence of a fault.  [reasons_nil]: undecided always says why.
    - TD47.  [guar_mono], [guar_rect]: under one language the guaranteed
      pairs are all pairs of a class of writers and a class of readers.
      [lang_tradeoff]: neither fixed language guarantees all that the other
      does.  [cross_lang_unsafe]: across the two languages the pairs do not
      combine.
    - TD48, TD49, TD-F17, TD-F20.  [explain] tells how the reader went
      along the writer's messages: all read, refused, closed early, or
      parted.  [explain_diverge].  [guaranteed_no_part].  [refuse_all]:
      guaranteed is not served.  [diverge_not_cross]: the place of
      parting gives Q-END and safety, not Q-CROSS.
    - TD44.  [gen_dec]; [gen_strict]; [rfc_empty_line]: a request after an
      empty line is a message of [RfcMsg], not of [GenMsg].

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Mono Sound SpRun Complete Prefix Main Catalogue Ambiguity Stream.
From FvHttp Require Import MTSufficiency JDDomain JDSystem JCLocal JCComp TDContext TDJoint TDLayer TDContract TDAlpha.
Import ListNotations.

(** ** TD41, TD42: components and systems *)
Definition hdesc : Type := bytes -> bytes -> option (nat * nat * bool).
Definition fix_input (hr : hdesc) (s : bytes) : rdesc := fun rest => hr (firstn (length s - length rest) s) rest.
Definition hsys (w : list bytes) (hr : hdesc) : exec := sys w (fix_input hr (concat w)).
Definition stateless (r : rdesc) : hdesc := fun _ => r.

Theorem fix_hist hr s p : p <= length s -> fix_input hr s (skipn p s) = hr (firstn p s) (skipn p s).
Proof. intros L. unfold fix_input. rewrite length_skipn. replace (length s - (length s - p)) with p by lia. reflexivity. Qed.

Lemma hsys_stateless w r : hsys w (stateless r) = sys w r.
Proof. reflexivity. Qed.

Definition Sys (W : list bytes -> Prop) (R : hdesc -> Prop) (e : exec) : Prop := exists w hr, W w /\ R hr /\ e = hsys w hr.
Definition SysSafe W R : Prop := forall e, Sys W R e -> ~ QCross e /\ ~ QEnd e.

(** ** TD43: the contract on sets, and the lift *)
Definition WritesAll (M : bytes -> Prop) (W : list bytes -> Prop) : Prop := forall w, W w -> Writes M w.
Definition HReads (M : bytes -> Prop) (hr : hdesc) : Prop := forall hs x ts, Forall M hs -> M x -> Forall M ts ->
  match hr (concat hs) (concat (x :: ts)) with Some (m, _, _) => m = length x | None => True end.
Definition ReadsAll M (R : hdesc -> Prop) : Prop := forall hr, R hr -> HReads M hr.
Definition InScope (R : hdesc -> Prop) : Prop := forall hr, R hr -> forall h, Valid (hr h) /\ Tight (hr h).

Lemma hreads_stateless M r : Reads M r -> HReads M (stateless r).
Proof. intros H hs x ts _ Mx Mt. exact (H x ts Mx Mt). Qed.
Lemma hreads_stateless_iff M r : HReads M (stateless r) <-> Reads M r.
Proof. split; [intros H x ts Mx Mt; exact (H [] x ts (Forall_nil _) Mx Mt)|apply hreads_stateless]. Qed.

Lemma fix_scope hr s : (forall h, Valid (hr h) /\ Tight (hr h)) -> Valid (fix_input hr s) /\ Tight (fix_input hr s).
Proof. intros H. split; intros rest m c k E; unfold fix_input in E; [exact (proj1 (H _) _ _ _ _ E)|exact (proj2 (H _) _ _ _ _ E)]. Qed.

Lemma firstn_concat (hs : list bytes) y : firstn (length (concat hs ++ y) - length y) (concat hs ++ y) = concat hs.
Proof.
  rewrite length_app, Nat.add_sub. rewrite <- (Nat.add_0_r (length (concat hs))), firstn_app_2. cbn [firstn]. apply app_nil_r.
Qed.

Lemma walk_hist M hr : HReads M hr -> forall w hs, Forall M hs -> Writes M w ->
  walk (fix_input hr (concat hs ++ concat w)) w = false.
Proof.
  intros H w. induction w as [|x t IH]; intros hs Hs W; [reflexivity|]. inversion W as [|? ? Mx Mt]; subst.
  cbn [walk]. unfold fix_input at 1. rewrite firstn_concat. pose proof (H hs x t Hs Mx Mt) as K.
  destruct (hr (concat hs) (concat (x :: t))) as [((m, c), k)|]; [|reflexivity].
  subst m. rewrite Nat.eqb_refl. cbn [negb orb]. destruct k; [reflexivity|]. cbn [negb andb].
  assert (Hs' : Forall M (hs ++ [x])) by (apply Forall_app; split; [exact Hs|constructor; [exact Mx|constructor]]).
  specialize (IH (hs ++ [x]) Hs' Mt).
  rewrite concat_app in IH. cbn [concat] in IH. rewrite app_nil_r, <- app_assoc in IH. exact IH.
Qed.

Theorem hsafe M w hr : Lang M -> (forall h, Valid (hr h) /\ Tight (hr h)) -> Writes M w -> HReads M hr ->
  ~ QCross (hsys w hr) /\ ~ QEnd (hsys w hr).
Proof.
  intros L S W H. destruct (fix_scope hr (concat w) S) as (V & T).
  apply (walk_safe w _ (writes_ok M w L W) V T). exact (walk_hist M hr H w [] (Forall_nil _) W).
Qed.

Theorem lift M W R : Lang M -> InScope R -> WritesAll M W -> ReadsAll M R -> SysSafe W R.
Proof. intros L S Hw Hr e (w & hr & Ww & Rh & ->). exact (hsafe M w hr L (S hr Rh) (Hw w Ww) (Hr hr Rh)). Qed.

Corollary lift_can M W R : Lang M -> InScope R -> WritesAll M W -> ReadsAll M R -> ~ Can QCross (Sys W R) /\ ~ Can QEnd (Sys W R).
Proof. intros L S Hw Hr. split; intros (e & Se & Q); [apply (proj1 (lift M W R L S Hw Hr e Se))|apply (proj2 (lift M W R L S Hw Hr e Se))]; exact Q. Qed.

(** A reader that reads one message and closes: safe with every writer of
    the language, yet it breaks the demand in a state it never reaches. *)
Definition once : hdesc := fun h rest =>
  match h with
  | [] => match lenb rest with Some (m, c, _) => Some (m, c, true) | None => None end
  | _ => match rest with [] => None | _ => Some (1, 1, true) end
  end.
Theorem hreads_not_needed : (forall h, Valid (once h) /\ Tight (once h)) /\ (forall w, Writes Counted w -> ~ QCross (hsys w once) /\ ~ QEnd (hsys w once)) /\ ~ HReads Counted once.
Proof.
  assert (S : forall h, Valid (once h) /\ Tight (once h)).
  { intros h. split; intros s m c k E; unfold once in E; destruct h as [|a h].
    - destruct (lenb s) as [((m0, c0), k0)|] eqn:X; [|discriminate]. injection E as <- <- <-. exact (lenb_valid _ _ _ _ X).
    - destruct s; [discriminate|]. injection E as <- <- <-. cbn. lia.
    - destruct (lenb s) as [((m0, c0), k0)|]; [|discriminate]. injection E as _ _ <-. discriminate.
    - destruct s; [discriminate|]. injection E as _ _ <-. discriminate. }
  split; [exact S|]. split.
  - intros w W. destruct (fix_scope once (concat w) S) as (V & T). assert (L : Lang Counted) by (intros x (n & y & -> & _); discriminate).
    apply (walk_safe w _ (writes_ok _ w L W) V T). destruct w as [|x t]; [reflexivity|]. inversion W as [|? ? Mx Mt]; subst.
    cbn [walk]. unfold fix_input at 1. replace (length (concat (x :: t)) - length (concat (x :: t))) with 0 by lia. cbn [firstn once].
    pose proof (proj2 counted_reads x t Mx Mt) as K. destruct (lenb (concat (x :: t))) as [((m, c), k)|]; [|reflexivity].
    subst m. rewrite Nat.eqb_refl. reflexivity.
  - intros H. assert (A : Counted [one; ax]) by (exists one, [ax]; split; reflexivity).
    specialize (H [[one; ax]] [one; ax] [] (Forall_cons _ A (Forall_nil _)) A (Forall_nil _)). vm_compute in H. discriminate H.
Qed.

(** ** TD45, TD46: facts, evidence, verdict *)
(** The fact is the proposition.  Evidence is a proof of it, a proof of its
    negation, or none, for one of three reasons. *)
Inductive evid (P : Prop) : Type :=
| Est (p : P)          (** ESTABLISHED *)
| Ref (n : ~ P)        (** REFUTED: the contract fails, not the system *)
| Unk                  (** UNKNOWN: not checked, or not enough evidence *)
| Out                  (** OUT_OF_SCOPE: outside the domain of this version *)
| Unrep.               (** UNREPRESENTED: no description of the component yet *)
Arguments Est {P}. Arguments Ref {P}. Arguments Unk {P}. Arguments Out {P}. Arguments Unrep {P}.

Inductive estate := ESTABLISHED | REFUTED | UNKNOWN | OUT_OF_SCOPE | UNREPRESENTED.
Definition state {P} (e : evid P) : estate :=
  match e with Est _ => ESTABLISHED | Ref _ => REFUTED | Unk => UNKNOWN | Out => OUT_OF_SCOPE | Unrep => UNREPRESENTED end.

Definition decide {P Q S : Prop} (a : evid P) (b : evid Q) (c : evid S) : averdict :=
  match a, b, c with Est _, Est _, Est _ => Guaranteed | _, _, _ => Undecided end.

Theorem decide_sound M W R (a : evid (WritesAll M W)) (b : evid (ReadsAll M R)) (c : evid (InScope R)) :
  Lang M -> decide a b c = Guaranteed -> SysSafe W R.
Proof. intros L. destruct a as [p| | | |]; destruct b as [q| | | |]; destruct c as [s| | | |]; try discriminate. intros _. exact (lift M W R L s p q). Qed.

(** Completion fills what is missing.  Evidence that exists does not
    change; out of scope changes only with a new version of the theory. *)
Definition Completes {P} (e e' : evid P) : Prop :=
  match e, e' with
  | Unk, _ | Unrep, _ => True
  | Est _, Est _ | Ref _, Ref _ | Out, Out => True
  | _, _ => False
  end.

Theorem decide_stable {P Q S : Prop} (a a' : evid P) (b b' : evid Q) (c c' : evid S) :
  decide a b c = Guaranteed -> Completes a a' -> Completes b b' -> Completes c c' -> decide a' b' c' = Guaranteed.
Proof. destruct a, b, c; try discriminate; destruct a', b', c'; cbn; tauto. Qed.

Definition Final {P} (e : evid P) : Prop := match e with Ref _ | Out => True | _ => False end.
Theorem decide_final {P Q S : Prop} (a a' : evid P) (b b' : evid Q) (c c' : evid S) :
  (Final a \/ Final b \/ Final c) -> Completes a a' -> Completes b b' -> Completes c c' -> decide a' b' c' = Undecided.
Proof. destruct a, b, c; cbn; try tauto; destruct a', b', c'; cbn; tauto. Qed.

Theorem evid_consistent {P} (p : P) (n : ~ P) : False.
Proof. exact (n p). Qed.

Inductive side := SWriter | SReader | SScope.
Definition reasons {P Q S : Prop} (a : evid P) (b : evid Q) (c : evid S) : list (side * estate) :=
  filter (fun x => match snd x with ESTABLISHED => false | _ => true end) [(SWriter, state a); (SReader, state b); (SScope, state c)].
Theorem reasons_nil {P Q S : Prop} (a : evid P) (b : evid Q) (c : evid S) : decide a b c = Guaranteed <-> reasons a b c = [].
Proof. destruct a, b, c; cbn; split; congruence. Qed.

(** The example of [TDAlpha.open_safe], as a system. *)
Definition w3 : list bytes -> Prop := eq [[one; ax; dx]].
Definition r3 : hdesc -> Prop := eq (stateless (interp (Fixed 3))).
Theorem refuted_safe_w : ~ WritesAll Counted w3 /\ ~ ReadsAll Counted r3 /\ InScope r3 /\ SysSafe w3 r3.
Proof.
  destruct open_safe as (Nw & Nr & Sf). split; [intros H; exact (Nw (H _ eq_refl))|]. split.
  { intros H. apply Nr, hreads_stateless_iff, H. reflexivity. }
  split; [intros hr <- h; split; [apply dsl_valid|apply dsl_tight]|].
  intros e (w & hr & <- & <- & ->). exact Sf.
Qed.
Corollary refuted_safe_r : exists M W R, Lang M /\ InScope R /\ WritesAll M W /\ ~ ReadsAll M R /\ SysSafe W R.
Proof.
  exists Counted, (eq [[one; ax]]), r3. split; [intros x (n & y & -> & _); discriminate|]. split; [exact (proj1 (proj2 (proj2 refuted_safe_w)))|].
  split; [intros w <-; repeat constructor; exists one, [ax]; split; reflexivity|]. split; [exact (proj1 (proj2 refuted_safe_w))|].
  intros e (w & hr & <- & <- & ->). split; byb.
Qed.

(** ** TD48, TD49: what one execution adds *)
Inductive dstop := Finished | Refused (i : nat) | Closed (i : nat) | Parted (i n m : nat).
Fixpoint explain (i : nat) (r : rdesc) (w : list bytes) : dstop :=
  match w with
  | [] => Finished
  | x :: t => match r (concat w) with
              | None => Refused i
              | Some (m, _, k) => if m =? length x then (if k then (match t with [] => Finished | _ => Closed (S i) end) else explain (S i) r t)
                                  else Parted i (length x) m
              end
  end.

Theorem explain_diverge r w : forall i j n m, explain i r w = Parted j n m <-> diverge i r w = Some (j, n, m).
Proof.
  induction w as [|x t IH]; intros i j n m; cbn [explain diverge]; [split; discriminate|].
  destruct (r (concat (x :: t))) as [((m0, c), k)|]; [|split; discriminate].
  destruct (m0 =? length x); [|split; intros E; injection E as <- <- <-; reflexivity].
  destruct k; [|apply IH]. destruct t; split; discriminate.
Qed.

Theorem guaranteed_no_part M w hr : Lang M -> (forall h, Valid (hr h) /\ Tight (hr h)) -> Writes M w -> HReads M hr ->
  forall j n m, explain 0 (fix_input hr (concat w)) w <> Parted j n m.
Proof.
  intros L S W H j n m E. apply explain_diverge in E. pose proof (walk_hist M hr H w [] (Forall_nil _) W) as K. cbn [concat app] in K.
  assert (T : walk (fix_input hr (concat w)) w = true) by (apply (diverge_walk _ w 0); rewrite E; discriminate). congruence.
Qed.

(** Guaranteed is not served: refusing everything meets every contract. *)
Definition refuser : hdesc := fun _ _ => None.
Theorem refuse_all (M : bytes -> Prop) : HReads M refuser /\ InScope (eq refuser) /\ (forall w, w <> [] -> explain 0 (fix_input refuser (concat w)) w = Refused 0).
Proof.
  split; [intros hs x ts _ _ _; exact I|]. split; [intros hr <- h; split; intros s m c k E; discriminate|].
  intros [|x w] N; [contradiction|reflexivity].
Qed.

(** TD-F17: the place of parting gives Q-END, and safety, but not Q-CROSS. *)
Theorem diverge_end w r : WOk w -> Valid r -> Tight r -> (QEnd (sys w r) <-> diverge 0 r w <> None).
Proof. intros O V T. rewrite <- (walk_end w r O V T). apply diverge_walk. Qed.

Theorem diverge_not_cross : let w := [[one; ax]] in
  diverge 0 (interp (Cut 1)) w = diverge 0 (interp (Fixed 1)) w /\ ~ QCross (sys w (interp (Cut 1))) /\ QCross (sys w (interp (Fixed 1))).
Proof. cbn zeta. split; [reflexivity|]. split; byb. Qed.

(** ** TD47: languages, strength, scope *)
Definition Guar M W R : Prop := WritesAll M W /\ ReadsAll M R.

Theorem guar_mono (M M' : bytes -> Prop) W R : (forall x, M x -> M' x) -> (WritesAll M W -> WritesAll M' W) /\ (ReadsAll M' R -> ReadsAll M R).
Proof.
  intros I. split; [intros H w Ww; eapply Forall_impl; [exact I|exact (H w Ww)]|].
  intros H hr Rh hs x ts Hs Mx Mt. apply (H hr Rh); [eapply Forall_impl; [exact I|exact Hs]|exact (I x Mx)|eapply Forall_impl; [exact I|exact Mt]].
Qed.

Theorem guar_rect M W1 R1 W2 R2 : Guar M W1 R1 -> Guar M W2 R2 -> Guar M W1 R2 /\ Guar M W2 R1.
Proof. intros (A & B) (C & D). split; split; assumption. Qed.

Definition genb (x : bytes) : bool := match spec strict x with OAccept _ [] _ => true | _ => false end.
Theorem gen_dec x : genb x = true <-> GenMsg x.
Proof.
  unfold genb. split.
  - destruct (spec strict x) as [r [|b rest] k| |] eqn:E; try discriminate. intros _. exists r, k. exact (spec_accept strict x r [] k E).
  - intros (r & k & H). destruct (spec_complete strict _ _ _ _ H) as (r' & k' & -> & _). reflexivity.
Qed.

Theorem gen_strict : (forall x, GenMsg x -> RfcMsg x) /\ RfcMsg msg_lf /\ ~ GenMsg msg_lf.
Proof.
  split; [exact gen_rfc|]. split; [exact (proj1 (proj2 rfc_inhabited))|]. rewrite <- gen_dec. vm_compute. discriminate.
Qed.

Lemma gen_chunked : GenMsg msg_chunked.
Proof. apply gen_dec. vm_compute. reflexivity. Qed.

Lemma rfc_lang' : Lang RfcMsg.
Proof. intros x (p & r & k & _ & H) ->. destruct (spec_complete p _ _ _ _ H) as (r' & k' & E & _). apply spec_consumes in E. cbn in E. lia. Qed.

Theorem lang_tradeoff :
  Guar RfcMsg (eq [msg_lf]) (eq (stateless (rfc_read lenient_req))) /\ ~ Guar GenMsg (eq [msg_lf]) (eq (stateless (rfc_read lenient_req))) /\
  Guar GenMsg (eq [msg_chunked]) (eq (stateless picky)) /\ ~ Guar RfcMsg (eq [msg_chunked]) (eq (stateless picky)).
Proof.
  destruct rfc_inhabited as (Mc & Ml & _). destruct gen_weaker as (_ & Pg & Np). split; [|split; [|split]].
  - split; [intros w <-; repeat constructor; exact Ml|intros hr <-; apply hreads_stateless, rfc_reads].
  - intros (H & _). specialize (H _ eq_refl). inversion H as [|? ? G _]. exact (proj2 (proj2 gen_strict) G).
  - split; [intros w <-; repeat constructor; exact gen_chunked|intros hr <-; apply hreads_stateless, Pg].
  - intros (_ & H). apply Np, hreads_stateless_iff, H. reflexivity.
Qed.

Lemma picky_scope : Valid picky /\ Tight picky.
Proof.
  destruct (rfc_valid strict) as (V & T). split; intros s m c k E; unfold picky in E; destruct (rfc_read strict s) as [a|] eqn:X.
  - injection E as ->. exact (V _ _ _ _ X).
  - destruct s; [discriminate|]. injection E as <- <- <-. cbn. lia.
  - injection E as ->. exact (T _ _ _ _ X).
  - destruct s; [discriminate|]. injection E as _ _ <-. discriminate.
Qed.

Theorem cross_lang_unsafe : InScope (eq (stateless picky)) /\ QEnd (hsys [msg_lf] (stateless picky)).
Proof. split; [intros hr <- h; exact picky_scope|byb]. Qed.

(** ** TD44: the two languages and the transcription *)
Theorem rfc_empty_line : RfcMsg ([CR; LF] ++ msg_chunked) /\ ~ GenMsg ([CR; LF] ++ msg_chunked).
Proof. split; [apply rfc_dec|rewrite <- gen_dec]; vm_compute; [reflexivity|discriminate]. Qed.
