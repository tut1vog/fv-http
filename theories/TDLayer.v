(** * TD21-TD26, TD28 (file TDLayer): descriptions of components and the joint observation

    docs/td-ii-b-v1.md.  Four layers: descriptions of a writer and of a
    reader, their composition [JCComp.sys], the observation of the execution
    [TDJoint.joint], the two targets.  No candidate is defined.

    - TD25, [Derives]: descriptions of the two sides from which the joint
      observation of the execution follows.  [derives_answers]: they suffice
      for both targets, so every lower bound on descriptions still holds
      ([derives_valid]).  [derives_bounds]: once the class has a reader that
      reads nothing they keep all boundaries, which the two answers do not
      ask for ([derives_strict]).  [derives_keyed]: a sufficient condition.
    - TD-F10, [Computes]: a function that computes the joint observation from
      the descriptions; [dsl_computes]: one for the synthetic language.
      TD-F19: [computes_vacuous] without [Covers]; [computes_consistent];
      [dsl_covers].
    - TD-F05, TD24, [key_not_needed]: in the synthetic language the
      positions of the delimiters are not needed in full.
    - TD23, TD26.  [Tight]: a reader that goes on starts where its message
      ended.  [walk]: the first message that is not taken as written.
      [walk_end], [walk_safe]: it decides Q-END, and safety from both
      targets.  [agree_end]: so these depend only on what a reader does at
      the starts of written messages.  [replace_not_all]: Q-CROSS and the
      joint observation depend on more.  [tight_needed].
      [HeadRead]: the decision does not depend on what the body is.
      [head_forgets]: then bodies can be forgotten for Q-END and for safety
      from both; [head_not_cross]: not for Q-CROSS.  [head_no_probes].
    - TD-F06, [rend_not_forced]: an observation that can be continued need
      not determine the end of consumption.
    - TD28.  [rest_not_enough]: the flags are needed.  [joint_not_least]:
      part of the rest is not, also when messages are written
      ([red_updates]).  [padding_passes]: conditions TJ-1 to TJ-3
      do not bound what is added.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes PSRealize MTSufficiency JDDomain JDProfile JCOrder JCLocal JCComp TDContext TDJoint.
Import ListNotations.

(** ** TD21, TD22, TD25: the layers *)
Definition Derives {A B} (C : rdesc -> Prop) (aw : list bytes -> A) (ar : rdesc -> B) : Prop :=
  forall w w' r r', WOk w -> WOk w' -> C r -> C r' -> aw w = aw w' -> ar r = ar r' -> joint (sys w r) = joint (sys w' r').

Theorem derives_answers {A B} C (aw : list bytes -> A) (ar : rdesc -> B) : (forall r, C r -> Valid r) -> Derives C aw ar ->
  CompSuffIn C aw ar QCross /\ CompSuffIn C aw ar QEnd.
Proof.
  intros V D. split; intros w w' r r' O O' Cr Cr' Ew Er; pose proof (D w w' r r' O O' Cr Cr' Ew Er) as E;
    rewrite (joint_spec _ (sys_legal w r O (V r Cr))), (joint_spec _ (sys_legal w' r' O' (V r' Cr'))) in E; injection E as Ec Ee _.
  - rewrite <- !qcrossb_spec, Ec. reflexivity.
  - rewrite <- !qendb_spec, Ee. reflexivity.
Qed.

(** The lower bound on descriptions of a writer does not depend on the
    observation of the execution. *)
Corollary derives_valid {A B} (aw : list bytes -> A) (ar : rdesc -> B) : Derives Valid aw ar ->
  forall w w', WOk w -> WOk w' -> 2 <= length w -> aw w = aw w' -> w = w'.
Proof.
  intros D. apply (comp_writer_bound aw ar). destruct (derives_answers Valid aw ar (fun r H => H) D) as (S & _). exact S.
Qed.

Definition silent : rdesc := fun _ => None.

Lemma lens_wmsgs w : forall w' p, lens (wmsgs p w) = lens (wmsgs p w') -> wmsgs p w = wmsgs p w'.
Proof.
  induction w as [|x w IH]; intros [|x' w'] p E; try discriminate E; [reflexivity|]. cbn [wmsgs lens map fst snd] in *. injection E as El E.
  replace (length x') with (length x) in * by lia. f_equal. apply IH. exact E.
Qed.

(** A reader that reads nothing leaves everything: the joint observation of
    a component system then keeps all boundaries. *)
Theorem derives_bounds {A B} (C : rdesc -> Prop) (aw : list bytes -> A) (ar : rdesc -> B) r0 : C r0 -> (forall s, r0 s = None) -> Derives C aw ar ->
  forall w w', WOk w -> WOk w' -> aw w = aw w' -> wmsgs 0 w = wmsgs 0 w'.
Proof.
  intros C0 N D w w' O O' E. pose proof (D w w' r0 r0 O O' C0 C0 E eq_refl) as J. unfold joint, sys in J.
  rewrite !run_none in J by apply N. cbn in J. injection J as J. apply lens_wmsgs. exact J.
Qed.

(** So on the synthetic language the joint observation asks more of a
    description of the writer than the two answers do. *)
Theorem derives_strict D :
  (forall A B (aw : list bytes -> A) (ar : rdesc -> B), Derives (InDSL D) aw ar -> aw u3 <> aw v3) /\ CtxW (InDSL D) u3 v3.
Proof.
  split; [|apply dsl_merges]. intros A B aw ar H E. destruct uv_facts as (O & O' & _ & N & _). apply N.
  apply (derives_bounds (InDSL D) aw ar (interp (Fixed 0))); auto. exists (Fixed 0). split; [exact I|reflexivity].
Qed.

Theorem derives_keyed {K} C (k : bytes -> K) : KeyedBy C k -> Derives C (fun w => (k (concat w), wmsgs 0 w)) run.
Proof.
  intros H w w' r r' _ _ Cr _ E Er. injection E as Ek Ew. unfold sys. rewrite Ew, (H r _ _ Cr Ek), Er. reflexivity.
Qed.

(** ** TD-F10: from information to a computation *)
(** [Derives] says that the descriptions fix the observation.  Here a
    function computes it from them.  It is a Rocq function without axioms, so
    it runs and stops on every input; its cost is not studied. *)
Definition Computes {A B} (C : rdesc -> Prop) (aw : list bytes -> A) (ar : rdesc -> B -> Prop) (f : A -> B -> jst) : Prop :=
  forall w r b, WOk w -> C r -> ar r b -> joint (sys w r) = f (aw w) b.

Theorem computes_derives {A B} C (aw : list bytes -> A) (ar : rdesc -> B) f : Computes C aw (fun r b => ar r = b) f -> Derives C aw ar.
Proof. intros H w w' r r' O O' Cr Cr' Ew Er. rewrite (H w r _ O Cr eq_refl), (H w' r' _ O' Cr' eq_refl), Ew, Er. reflexivity. Qed.

(** TD-F19.  [Computes] holds of nothing when no reader has a description:
    the class must be covered.  Two descriptions of one reader then give
    the same value. *)
Definition Covers {B} (C : rdesc -> Prop) (ar : rdesc -> B -> Prop) : Prop := forall r, C r -> exists b, ar r b.

Theorem computes_vacuous {A B} C (aw : list bytes -> A) (f : A -> B -> jst) : Computes C aw (fun _ _ => False) f.
Proof. intros w r b _ _ []. Qed.

Theorem computes_consistent {A B} C (aw : list bytes -> A) (ar : rdesc -> B -> Prop) f w r b b' :
  Computes C aw ar f -> WOk w -> C r -> ar r b -> ar r b' -> f (aw w) b = f (aw w) b'.
Proof. intros H O Cr X Y. rewrite <- (H w r b O Cr X), <- (H w r b' O Cr Y). reflexivity. Qed.

Theorem dsl_covers D : Covers (InDSL D) (fun r sp => SpecIn D sp /\ r = interp sp).
Proof. intros r H. exact H. Qed.

(** Some string with a given key: [z] stands for the bytes outside [D]. *)
Definition fill (z : byte) (k : list (option byte)) : bytes := map (fun o => match o with Some x => x | None => z end) k.
Lemma key_fill D z s : ~ In z D -> key D (fill z (key D s)) = key D s.
Proof.
  intros N. assert (Z : mask D z = None).
  { unfold mask. destruct (existsb (Byte.eqb z) D) eqn:E; [|reflexivity]. apply existsb_exists in E as (y & I & E). apply eqb_iff in E. subst y. contradiction. }
  unfold key, fill. rewrite !map_map. apply map_ext. intros x. unfold mask at 2. destruct (existsb (Byte.eqb x) D) eqn:E; [reflexivity|]. rewrite Z. unfold mask. rewrite E. reflexivity.
Qed.

(** In the synthetic language: the key, the boundaries and the finite
    specification of the reader, not its runs. *)
Definition dsl_joint (z : byte) (a : list (option byte) * list (nat * nat)) (sp : rspec) : jst :=
  joint (Ex (snd a) (run (interp sp) (fill z (fst a)))).
Theorem dsl_computes D z : ~ In z D ->
  Computes (InDSL D) (fun w => (key D (concat w), wmsgs 0 w)) (fun r sp => SpecIn D sp /\ r = interp sp) (dsl_joint z).
Proof.
  intros N w r sp _ _ (I & ->). unfold dsl_joint, sys. cbn [fst snd].
  rewrite (dsl_keyed D (interp sp) (concat w) (fill z (key D (concat w))) (ex_intro _ sp (conj I eq_refl)) (eq_sym (key_fill D z (concat w) N))). reflexivity.
Qed.

(** ** TD-F05, TD24: the key *)
Definition Mixed (a b : byte) : list bytes := [[a; b; a; b]; [a]].
Definition Paired (a b : byte) : list bytes := [[a; a; b; b]; [a]].

Lemma beq_refl x : Byte.eqb x x = true. Proof. apply eqb_iff. reflexivity. Qed.
Lemma beq_ne x y : x <> y -> Byte.eqb x y = false.
Proof. intros N. destruct (Byte.eqb x y) eqn:E; [apply eqb_iff in E; contradiction|reflexivity]. Qed.

(** Same boundaries, other positions of the delimiter, and no reader of the
    language tells the two apart. *)
Theorem key_not_needed D a b : a <> b -> In b D ->
  WOk (Mixed a b) /\ WOk (Paired a b) /\ wmsgs 0 (Mixed a b) = wmsgs 0 (Paired a b) /\
  key D (concat (Mixed a b)) <> key D (concat (Paired a b)) /\ CtxW (InDSL D) (Mixed a b) (Paired a b).
Proof.
  intros N I. split; [repeat constructor; discriminate|]. split; [repeat constructor; discriminate|]. split; [reflexivity|]. split.
  - intros E. cbn in E. injection E as E _. pose proof (mask_b D b b a I E) as X. rewrite beq_refl, (beq_ne a b N) in X. discriminate X.
  - apply ctx_bool. intros r (sp & _ & ->). destruct sp as [n|d| |n].
    + do 6 (destruct n as [|n]; [split; reflexivity|]). split; reflexivity.
    + destruct (Byte.eqb a d) eqn:Ea, (Byte.eqb b d) eqn:Eb.
      * apply eqb_iff in Ea, Eb. congruence.
      * unfold sys, run, interp, Mixed, Paired. cbn. rewrite ?Ea, ?Eb. cbn. rewrite ?Ea, ?Eb. cbn. rewrite ?Ea, ?Eb. cbn. rewrite ?Ea, ?Eb. split; reflexivity.
      * unfold sys, run, interp, Mixed, Paired. cbn. rewrite ?Ea, ?Eb. cbn. rewrite ?Ea, ?Eb. cbn. rewrite ?Ea, ?Eb. cbn. rewrite ?Ea, ?Eb. split; reflexivity.
      * unfold sys, run, interp, Mixed, Paired. cbn. rewrite ?Ea, ?Eb. split; reflexivity.
    + split; reflexivity.
    + do 6 (destruct n as [|n]; [split; reflexivity|]). split; reflexivity.
Qed.

(** ** The walk along the written messages *)
(** A reader that goes on starts where its message ended. *)
Definition Tight (r : rdesc) : Prop := forall s m c k, r s = Some (m, c, k) -> k = false -> c = m.

(** Does the reader, while it is at the start of a written message, ever
    take a message of another length? *)
Fixpoint walk (r : rdesc) (w : list bytes) : bool :=
  match w with
  | [] => false
  | x :: t => match r (concat w) with
              | None => false
              | Some (m, _, k) => negb (m =? length x) || (negb k && walk r t)
              end
  end.

Lemma valid_nil r : Valid r -> r [] = None.
Proof. intros V. destruct (r []) as [((m, c), k)|] eqn:E; [|reflexivity]. destruct (V _ _ _ _ E) as (? & ? & L). cbn in L. lia. Qed.

Lemma go_nil r f p : Valid r -> go f r p [] = [].
Proof. intros V. destruct f; [reflexivity|]. cbn. rewrite (valid_nil r V). reflexivity. Qed.

Lemma walk_go r : Valid r -> Tight r -> forall w f p, WOk w -> length (concat w) <= f ->
  (walk r w = true <-> Off (wmsgs p w) (go f r p (concat w))) /\
  (walk r w = false -> forall s m c, In (s, m, c) (go f r p (concat w)) -> exists b, In (s, b) (wmsgs p w) /\ m <= b).
Proof.
  intros V T. induction w as [|x w IH]; intros f p O L.
  - cbn [concat walk]. rewrite (go_nil r f p V). split; [split; [discriminate|intros (? & ? & ? & ? & [] & _)]|intros _ s m c []].
  - inversion O as [|? ? Nx O']; subst. assert (Px : 0 < length x) by (destruct x; [congruence|cbn; lia]).
    assert (Lc : length (concat (x :: w)) = length x + length (concat w)) by (cbn; apply length_app).
    destruct f as [|f]; [lia|]. cbn [walk go]. destruct (r (concat (x :: w))) as [((m, c), k)|] eqn:E;
      [|split; [split; [discriminate|intros (? & ? & ? & ? & [] & _)]|intros _ s m c []]].
    destruct (V _ _ _ _ E) as (Lm & Lmc & _). destruct (Nat.eqb_spec m (length x)) as [->|Ne]; cbn [negb orb].
    2:{ split; [|discriminate]. split; [intros _|reflexivity]. exists p, (p + m), (p + c), (p + length x). split; [left; reflexivity|]. split; [left; reflexivity|lia]. }
    assert (First : forall s b, In (s, b) (wmsgs (p + length x) w) -> p + length x <= s) by (intros s b I; exact (proj1 (wchain_low _ _ _ _ (wmsgs_chain _ w O') I))).
    destruct k; cbn [negb andb].
    + split; [split; [discriminate|]|].
      * intros (s & m' & c' & b & [X|[]] & I & N). injection X as <- <- <-. cbn [wmsgs] in I. destruct I as [X|I]; [injection X as <-; lia|]. specialize (First _ _ I). lia.
      * intros _ s m' c' [X|[]]. injection X as <- <- <-. exists (p + length x). split; [left; reflexivity|lia].
    + pose proof (T _ _ _ _ E eq_refl) as ->. replace (skipn (length x) (concat (x :: w))) with (concat w)
        by (cbn; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
      destruct (IH f (p + length x) O' ltac:(lia)) as (A & B).
      assert (Lo : forall s m' c', In (s, m', c') (go f r (p + length x) (concat w)) -> p + length x <= s).
      { intros s m' c' I. destruct (go_chain r V f (p + length x) (concat w)) as (C & _). exact (proj1 (rchain_low _ _ _ _ _ C I)). }
      split.
      * rewrite A. split.
        -- intros (s & m' & c' & b & I & J & N). exists s, m', c', b. split; [right; exact I|]. split; [right; exact J|exact N].
        -- intros (s & m' & c' & b & [X|I] & [Y|J] & N).
           ++ injection X as <- <- <-. injection Y as <-. lia.
           ++ injection X as <- <- <-. specialize (First _ _ J). lia.
           ++ injection Y as <- <-. specialize (Lo _ _ _ I). lia.
           ++ exists s, m', c', b. auto.
      * intros W s m' c' [X|I].
        -- injection X as <- <- <-. exists (p + length x). split; [left; reflexivity|lia].
        -- destruct (B W s m' c' I) as (b & J & Lb). exists b. split; [right; exact J|exact Lb].
Qed.

Theorem walk_end w r : WOk w -> Valid r -> Tight r -> (walk r w = true <-> QEnd (sys w r)).
Proof. intros O V T. exact (proj1 (walk_go r V T w (length (concat w)) 0 O (le_n _))). Qed.

Theorem walk_safe w r : WOk w -> Valid r -> Tight r -> (walk r w = false <-> ~ QCross (sys w r) /\ ~ QEnd (sys w r)).
Proof.
  intros O V T. pose proof (walk_go r V T w (length (concat w)) 0 O (le_n _)) as (A & B). split.
  - intros W. split.
    + intros (s & m & c & I & H). destruct (B W s m c I) as (b & J & Lb). exact (H s b J (conj eq_refl Lb)).
    + intros E. apply (walk_end w r O V T) in E. congruence.
  - intros (_ & N). destruct (walk r w) eqn:W; [|reflexivity]. destruct N. apply (walk_end w r O V T), W.
Qed.

(** For such readers a crossing comes with a wrong end
    ([JDDomain.cross_end] on executions). *)
Corollary tight_cross w r : WOk w -> Valid r -> Tight r -> QCross (sys w r) -> QEnd (sys w r).
Proof.
  intros O V T Q. apply (walk_end w r O V T). destruct (walk r w) eqn:W; [reflexivity|]. apply (walk_safe w r O V T) in W. tauto.
Qed.

(** Without it the crossing can be the only fault. *)
Definition skips : rdesc := fun s => match s with [] => None | [_] => Some (1, 1, false) | _ :: _ :: _ => Some (1, 2, false) end.
Theorem tight_needed : Valid skips /\ QCross (sys [[ax]; [ax; ax]] skips) /\ ~ QEnd (sys [[ax]; [ax; ax]] skips).
Proof.
  split.
  - intros [|x [|y s]] m c k E; try discriminate E; injection E as <- <- _; cbn; lia.
  - split; byb.
Qed.

Lemma dsl_tight sp : Tight (interp sp).
Proof.
  intros s m c k E K. destruct sp as [n|b| |n]; cbn in E.
  - destruct (_ && _); [|discriminate]. injection E as <- <- _. reflexivity.
  - destruct (idx b s); [|discriminate]. injection E as <- <- _. reflexivity.
  - destruct s; [discriminate|]. injection E as _ _ <-. discriminate K.
  - destruct (_ && _); [|discriminate]. injection E as _ _ <-. discriminate K.
Qed.
Lemma lenb_tight : Tight lenb.
Proof. intros s m c k E _. unfold lenb in E. destruct s as [|x s]; [discriminate|]. destruct (_ <=? _); [|discriminate]. injection E as <- <- _. reflexivity. Qed.
Lemma stream_tight r : Stream r -> Tight r.
Proof. intros (_ & H) s m c k E K. exact (proj1 (H _ _ _ _ E) K). Qed.

(** ** TD26: what must agree *)
(** Two systems whose writers have messages of the same lengths, and whose
    readers take the same message, and stop alike, at every start of a
    written message.  Nothing is asked elsewhere. *)
Definition cut (o : option (nat * nat * bool)) : option (nat * bool) := option_map (fun x => (fst (fst x), snd x)) o.
Fixpoint Agree (r r' : rdesc) (w w' : list bytes) : Prop :=
  match w, w' with
  | [], [] => True
  | x :: t, x' :: t' => length x = length x' /\ cut (r (concat w)) = cut (r' (concat w')) /\ Agree r r' t t'
  | _, _ => False
  end.

Lemma agree_walk r r' w : forall w', Agree r r' w w' -> walk r w = walk r' w'.
Proof.
  induction w as [|x w IH]; intros [|x' w'] A; try (exact (False_ind _ A)); [reflexivity|]. destruct A as (H & E & A). cbn [walk]. unfold cut in E.
  destruct (r (concat (x :: w))) as [((m, c), k)|], (r' (concat (x' :: w'))) as [((m', c'), k')|]; try discriminate E; [|reflexivity].
  cbn in E. injection E as -> ->. rewrite H, (IH w' A). reflexivity.
Qed.

Theorem agree_end r r' w w' : WOk w -> WOk w' -> Valid r -> Tight r -> Valid r' -> Tight r' -> Agree r r' w w' ->
  (QEnd (sys w r) <-> QEnd (sys w' r')) /\
  (~ QCross (sys w r) /\ ~ QEnd (sys w r) <-> ~ QCross (sys w' r') /\ ~ QEnd (sys w' r')).
Proof.
  intros O O' V T V' T' A. pose proof (agree_walk r r' w w' A) as E.
  pose proof (walk_end w r O V T) as X. pose proof (walk_end w' r' O' V' T') as X'.
  pose proof (walk_safe w r O V T) as Y. pose proof (walk_safe w' r' O' V' T') as Y'. rewrite E in X, Y. split; [rewrite <- X, <- X'; reflexivity|rewrite <- Y, <- Y'; reflexivity].
Qed.

(** ** TD23: framing that does not look at bodies *)
(** The head ends at the first [b].  The decision depends on the head and on
    how many bytes follow it, not on what they are. *)
Definition HeadRead (b : byte) (r : rdesc) : Prop := Valid r /\ Tight r /\
  forall h y y', ~ In b h -> length y = length y' -> r (h ++ b :: y) = r (h ++ b :: y').
Definition SameHead (b : byte) (x x' : bytes) : Prop :=
  exists h y y', ~ In b h /\ x = h ++ b :: y /\ x' = h ++ b :: y' /\ length y = length y'.

Lemma concat_len (R : bytes -> bytes -> Prop) : (forall x x', R x x' -> length x = length x') -> forall w w', Forall2 R w w' -> length (concat w) = length (concat w').
Proof. intros H w w' F. induction F as [|x x' w w' E F IH]; [reflexivity|]. cbn. rewrite !length_app, (H x x' E), IH. reflexivity. Qed.

Lemma samehead_len b x x' : SameHead b x x' -> length x = length x'.
Proof. intros (h & y & y' & _ & -> & -> & L). rewrite !length_app. cbn. lia. Qed.

Lemma head_agree b r : HeadRead b r -> forall w w', Forall2 (SameHead b) w w' -> Agree r r w w'.
Proof.
  intros (_ & _ & H) w w' F. induction F as [|x x' w w' E F IH]; [exact I|]. split; [exact (samehead_len b x x' E)|]. split; [|exact IH].
  destruct E as (h & y & y' & N & -> & -> & L). cbn [concat]. rewrite <- !app_assoc. cbn [app]. rewrite (H h (y ++ concat w) (y' ++ concat w') N); [reflexivity|].
  rewrite !length_app, L, (concat_len _ (samehead_len b) w w' F). reflexivity.
Qed.

(** Bodies can be forgotten: for Q-END, and for safety from both. *)
Theorem head_forgets b w w' : WOk w -> WOk w' -> Forall2 (SameHead b) w w' ->
  forall r, HeadRead b r ->
  (QEnd (sys w r) <-> QEnd (sys w' r)) /\ (~ QCross (sys w r) /\ ~ QEnd (sys w r) <-> ~ QCross (sys w' r) /\ ~ QEnd (sys w' r)).
Proof.
  intros O O' F r H. pose proof (head_agree b r H w w' F) as A. destruct H as (V & T & _). exact (agree_end r r w w' O O' V T V T A).
Qed.

(** A one-byte length, the end of the head, then the body. *)
Definition hlen (b : byte) : rdesc := fun s =>
  match s with
  | x :: y :: t => if Byte.eqb x b then None else if Byte.eqb y b then
      let n := S (S (N.to_nat (Byte.to_N x))) in if n <=? length s then Some (n, n, false) else None else None
  | _ => None
  end.
Theorem hlen_head b : HeadRead b (hlen b).
Proof.
  split; [|split].
  - intros s m c k E. unfold hlen in E. destruct s as [|x [|y t]]; try discriminate. destruct (Byte.eqb x b); [discriminate|]. destruct (Byte.eqb y b); [|discriminate].
    destruct (_ <=? _) eqn:L; [|discriminate]. apply Nat.leb_le in L. injection E as <- <- _. lia.
  - intros s m c k E _. unfold hlen in E. destruct s as [|x [|y t]]; try discriminate. destruct (Byte.eqb x b); [discriminate|]. destruct (Byte.eqb y b); [|discriminate].
    destruct (_ <=? _); [|discriminate]. injection E as <- <- _. reflexivity.
  - intros h y y' N L. destruct h as [|x [|z h]]; cbn [app hlen].
    + rewrite beq_refl. destruct y, y'; try discriminate L; reflexivity.
    + cbn [length]. rewrite L. reflexivity.
    + rewrite (beq_ne z b); [destruct (Byte.eqb x b); reflexivity|]. intros ->. apply N. right. left. reflexivity.
Qed.

(** The class has no probe that looks into a body. *)
Theorem head_no_probes b : ~ Probes (HeadRead b).
Proof.
  intros P. destruct (P [b; ax]) as (_ & _ & H). specialize (H [] [ax] [bx] (fun X => X) eq_refl). unfold probe in H. cbn [app length firstn] in H.
  destruct (list_eq_dec _ [b; ax] [b; ax]) as [_|N]; [|congruence]. destruct (list_eq_dec _ [b; bx] [b; ax]) as [E|_]; [injection E; discriminate|discriminate H].
Qed.

(** For Q-CROSS alone the body counts: after a message that is too short the
    reader goes on inside it. *)
Definition wreq : list bytes := [[one; dx; ax; one; dx; ax]; [one; dx; ax]].
Definition wtxt : list bytes := [[one; dx; ax; ax; ax; ax]; [one; dx; ax]].
Theorem head_not_cross : HeadRead dx (hlen dx) /\ WOk wreq /\ WOk wtxt /\ Forall2 (SameHead dx) wreq wtxt /\
  QCross (sys wreq (hlen dx)) /\ ~ QCross (sys wtxt (hlen dx)) /\ QEnd (sys wreq (hlen dx)) /\ QEnd (sys wtxt (hlen dx)).
Proof.
  split; [apply hlen_head|]. split; [repeat constructor; discriminate|]. split; [repeat constructor; discriminate|]. split.
  - constructor; [exists [one], [ax; one; dx; ax], [ax; ax; ax; ax]|constructor; [exists [one], [ax], [ax]|constructor]];
      (split; [intros [X|[]]; discriminate X|repeat split]).
  - repeat split; byb.
Qed.

(** Replacing a reader: agreement at the starts of the messages keeps Q-END
    and safety, not Q-CROSS nor the joint observation. *)
Definition once (r : rdesc) (L : nat) : rdesc := fun s => if length s =? L then r s else None.
Theorem replace_not_all : let r := interp (Fixed 1) in let r' := once r 2 in
  Valid r' /\ Tight r' /\ Agree r r' [[ax; ax]] [[ax; ax]] /\
  QCross (sys [[ax; ax]] r) /\ ~ QCross (sys [[ax; ax]] r') /\ joint (sys [[ax; ax]] r) <> joint (sys [[ax; ax]] r').
Proof.
  cbn zeta. split; [intros s m c k E; unfold once in E; destruct (_ =? _); [exact (dsl_valid _ s m c k E)|discriminate]|].
  split; [intros s m c k E; unfold once in E; destruct (_ =? _); [exact (dsl_tight _ s m c k E)|discriminate]|].
  split; [repeat split|]. split; [byb|]. split; [byb|]. intros E. vm_compute in E. discriminate E.
Qed.

(** ** TD-F06, TD28: what the joint observation holds *)
(** The end of consumption is not among what continuation forces. *)
Theorem rend_not_forced : ExtSuff joint QCross /\ ExtSuff joint QEnd /\ ~ Finer Legal joint (fun e => rend (rd e)).
Proof.
  destruct joint_extsuff as (A & B). split; [exact A|]. split; [exact B|]. intros F.
  assert (L : Legal (Ex [(0, 2)] [(0, 2, 2)])) by legal. assert (L' : Legal (Ex [(0, 4)] [(0, 4, 4)])) by legal.
  discriminate (F _ _ L L' eq_refl).
Qed.

(** What is left, without the flags, does not suffice. *)
Theorem rest_not_enough : ~ ObsSufficient exec rest Legal (fun e => snd (joint e)) QCross /\ ~ ObsSufficient exec rest Legal (fun e => snd (joint e)) QEnd.
Proof.
  assert (L : Legal (Ex [(0, 2); (2, 4)] [(0, 4, 4)])) by legal. assert (L' : Legal (Ex [(0, 4)] [(0, 4, 4)])) by legal.
  split; intros S; apply obs_sufficient_iff in S; pose proof (proj1 (S _ _ L L' eq_refl)) as K.
  - rewrite <- !qcrossb_spec in K. discriminate (K eq_refl).
  - rewrite <- !qendb_spec in K. discriminate (K eq_refl).
Qed.

(** Part of the rest is of no use: when both flags are set, all of it; when
    an end was wrong and the reader stands inside a message, the lengths. *)
Definition red (s : jst) : jst :=
  match s with
  | ((true, true), _) => ((true, true), [])
  | ((false, true), (false, _) :: _) => ((false, true), [(false, 0)])
  | _ => s
  end.
Lemma red_step s x : red (step s x) = red (step (red s) x).
Proof. destruct s as (([|], [|]), l), x as (m, c); try reflexivity. destruct l as [|([|], n) l]; reflexivity. Qed.
Lemma red_flags s : fst (red s) = fst s.
Proof. destruct s as (([|], [|]), l); try reflexivity. destruct l as [|([|], n) l]; reflexivity. Qed.
Lemma red_fold xs : forall s, red (fold_left step xs s) = red (fold_left step xs (red s)).
Proof.
  induction xs as [|x xs IH]; intros s; cbn [fold_left].
  - destruct s as (([|], [|]), l); try reflexivity. destruct l as [|([|], n) l]; reflexivity.
  - rewrite IH, red_step, <- IH. reflexivity.
Qed.
Theorem joint_not_least : ExtSuff (fun e => red (joint e)) QCross /\ ExtSuff (fun e => red (joint e)) QEnd /\
  Finer Legal joint (fun e => red (joint e)) /\ ~ Finer Legal (fun e => red (joint e)) joint.
Proof.
  assert (S : forall e e' xs, Legal (exts e xs) -> Legal (exts e' xs) -> red (joint e) = red (joint e') ->
    (qcrossb (exts e xs), qendb (exts e xs)) = (qcrossb (exts e' xs), qendb (exts e' xs))).
  { intros e e' xs M M' E. pose proof (red_fold xs (joint e)) as A. pose proof (red_fold xs (joint e')) as B. rewrite E, <- B in A.
    apply (f_equal fst) in A. rewrite !red_flags, <- !joint_exts, (joint_spec _ M), (joint_spec _ M') in A. exact A. }
  split; [|split; [|split]].
  - intros e e' xs _ _ M M' E. specialize (S e e' xs M M' E). injection S as S _. rewrite <- !qcrossb_spec, S. reflexivity.
  - intros e e' xs _ _ M M' E. specialize (S e e' xs M M' E). injection S as _ S. rewrite <- !qendb_spec, S. reflexivity.
  - intros e e' _ _ E. cbv beta. rewrite E. reflexivity.
  - intros F. assert (L : Legal (Ex [(0, 1); (1, 2); (2, 4)] [(0, 2, 2)])) by legal. assert (L' : Legal (Ex [(0, 1); (1, 2); (2, 5)] [(0, 2, 2)])) by legal.
    discriminate (F _ _ L L' eq_refl).
Qed.

(** The same part is of no use when messages are also written: reads and
    writes in any order ([TDJoint.joint_ext], [TDJoint.joint_write] are the
    two updates). *)
Definition upd (s : jst) (o : (nat * nat) + nat) : jst := match o with inl x => step s x | inr n => (fst s, snd s ++ [(true, n)]) end.
Theorem red_updates os : forall s, red (fold_left upd os s) = red (fold_left upd os (red s)) /\ fst (fold_left upd os s) = fst (fold_left upd os (red s)).
Proof.
  assert (H : forall os s, red (fold_left upd os s) = red (fold_left upd os (red s))).
  { induction os0 as [|o os0 IH]; intros s; cbn [fold_left].
    - exact (red_fold [] s).
    - rewrite IH, (IH (upd (red s) o)). f_equal. f_equal. destruct o as [x|n]; [apply red_step|].
      destruct s as (([|], [|]), l); try reflexivity. destruct l as [|([|], m) l]; reflexivity. }
  intros s. split; [apply H|]. rewrite <- red_flags, H, red_flags. reflexivity.
Qed.

(** Continuation and the closure of a definition do not bound what is added:
    a counter of the messages read passes both. *)
Theorem padding_passes : let o := fun e => (joint e, length (rd e)) in
  ExtSuff o QCross /\ ExtSuff o QEnd /\ (forall e x, o (ext e x) = (step (fst (o e)) x, S (snd (o e)))) /\ ~ Finer Legal joint o.
Proof.
  cbn zeta. destruct joint_extsuff as (A & B). split; [intros e e' xs L L' M M' E; injection E as E _; exact (A e e' xs L L' M M' E)|].
  split; [intros e e' xs L L' M M' E; injection E as E _; exact (B e e' xs L L' M M' E)|]. split.
  - intros e x. rewrite joint_ext. cbn [fst snd]. f_equal. unfold ext. cbn [rd]. rewrite length_app. cbn. lia.
  - intros F. destruct gapless_ends as ((Lg & _) & (Lh & _)). discriminate (F _ _ Lg Lh eq_refl).
Qed.
