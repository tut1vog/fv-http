(** * SD-TR: whether what is told is right, and by whose leave

    The content layer.  Whether the two ends agree on what the messages
    are and whose is not asked here; that is [TRSync].  Here it is asked
    of each conversion whether the answer describes what was done, and
    whether what was made may be made of what was read.  A failure of
    this alone is an error of content, representation or permission; it is
    not a desynchronization.

    [TRJoint.Good] does not ask of what a representation was made, and so
    accepts content of any origin ([TRMakeEx.stray_passes]); and it
    refuses a gateway that sends content on with its length where there
    was none, if that is called relaying, and accepts it if it is called
    making ([TRMakeRev.length_added]).  The condition on one conversion
    here ([Fit]) mends both.  [TRJoint.Good] stays as it is.

    - [sources]: which representation may be made of which is a relation
      of its own, given from outside, that does not see the answer.
      [recoding] is one case of it, in which both decode to the same data;
      it is not the measure of every conversion.
    - [Fit], [Wrong], [Open_]: authorized; told wrongly or known not to be
      authorized; not known.  More evidence settles more and unsettles
      nothing ([allfit_more], [nonewrong_more]).
    - [head_open]: the response to a HEAD request does not carry what it
      describes, and what is made for one stays open unless there is
      evidence of the representation from elsewhere.
    - [Describes']: content sent on may be given its length, and whether
      content sent on unchanged is called relayed or made does not matter
      ([one_name]).
    - [AllFit]: every conversion is [Fit], and boundaries, attribution and
      ends are right, of one history.  [fit_machine], [fit_error_stays],
      [fit_wrong_stays]: the machine that looks at one step at a time
      accepts exactly these, and a history that is not one has no
      continuation that is.
    - [allfit_kinds]: what it takes, beside this, to be in step. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync.
From FvHttp Require H1Ser SNField HFField.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Any condition on conversions *)
Section By.
Variable Ok : conv -> Prop.
Definition Converts (h : hist) : Prop := forall v, In v (convs h) -> Ok v.
Definition GoodBy (h : hist) : Prop := Boundary h /\ Attribution h /\ Converts h /\ EndGrounded h.
Theorem goodby_prefix h h' : Real (h ++ h') -> GoodBy (h ++ h') -> GoodBy h.
Proof.
  intros (s & A) (B & J & T & G). split; [exact (boundary_prefix _ _ _ A B)|]. split; [exact (attribution_prefix _ _ _ A J)|]. split; [|exact (grounded_prefix _ _ G)].
  intros v I. apply T. rewrite convs_app. apply in_or_app. now left.
Qed.
Record NoNewBy (h : hist) (s : state) (x : turn) (s' : state) : Prop := {
  nb_bound : forall k, In k (claims s (tn_acts x)) -> So (deeds (h ++ [x])) k;
  nb_judge : Judge s';
  nb_conv : forall v, In v (tn_convs x) -> Ok v;
  nb_end : forall c t1 e t2 i a z fin, on_wire c (tn_wire x) = t1 ++ e :: t2 -> Declares e i a z fin -> ~ ~ EndAt (wire c h ++ t1) i a z fin }.
Inductive AcceptsBy : hist -> state -> Prop :=
| By_none : AcceptsBy [] start
| By_more h s x s' : AcceptsBy h s -> play true s (tn_acts x) = Some s' -> Tied (st_log s') (h ++ [x]) -> (forall v, In v (tn_convs x) -> Source (st_log s') (h ++ [x]) v) -> NoNewBy h s x s' -> AcceptsBy (h ++ [x]) s'.
Theorem machine_by h s : AcceptsBy h s <-> Actual h s /\ GoodBy h.
Proof.
  split.
  - induction 1 as [|h s x s' _ [A G] P T C [N1 N2 N3 N4]].
    { destruct start_good as (B & J & _ & E). split; [constructor|]. split; [exact B|]. split; [exact J|]. split; [intros v []|exact E]. }
    assert (A' : Actual (h ++ [x]) s') by exact (Ac_more _ _ _ _ A P T C). split; [exact A'|].
    pose proof (actual_account _ _ A) as Q. pose proof (actual_account _ _ A') as Q'. destruct G as ((s0 & E0 & B) & _ & Tr & Eg). rewrite Q in E0. injection E0 as <-. split; [|split; [|split]].
    + exists s'. split; [exact Q'|]. apply (bound_exactly _ _ (play_free _ _ _ _ Q')). intros (k & I & N). apply N. rewrite deeds_app, deeds_one, (claims_app _ _ _ _ (play_free _ _ _ _ Q)) in I. apply in_app_or in I as [I|I]; [|exact (N1 _ I)].
      rewrite deeds_app. apply so_stays. destruct (sob (deeds h) k) eqn:Sb; [now apply sob_ok|exfalso]. apply (proj1 (bound_exactly _ _ (play_free _ _ _ _ Q)) B). exists k. split; [exact I|]. intros So. apply sob_ok in So. congruence.
    + exists s'. auto.
    + intros v I. rewrite convs_app in I. apply in_app_or in I as [I|I]; [exact (Tr _ I)|]. apply N3. unfold convs in I. cbn in I. now rewrite app_nil_r in I.
    + intros c. rewrite wire_app, wire_one. apply no_bad_app; [exact (Eg c)|]. intros. eapply N4; eassumption.
  - intros [A G]. revert G. induction A as [|h s x s' A IH P T C]; intros G; [constructor|]. pose proof (Ac_more _ _ _ _ A P T C) as A'. constructor 2 with (s := s); auto; [exact (IH (goodby_prefix _ _ (ex_intro _ _ A') G))|].
    pose proof (actual_account _ _ A) as Q. pose proof (actual_account _ _ A') as Q'. destruct G as ((s0 & E0 & B) & (s1 & E1 & J) & Tr & Eg). rewrite Q' in E0, E1. injection E0 as <-. injection E1 as <-. constructor.
    + intros k I. destruct (sob (deeds (h ++ [x])) k) eqn:Sb; [now apply sob_ok|exfalso]. apply (proj1 (bound_exactly _ _ (play_free _ _ _ _ Q')) B). exists k. split; [|intros So; apply sob_ok in So; congruence].
      rewrite deeds_app, deeds_one, (claims_app _ _ _ _ (play_free _ _ _ _ Q)). apply in_or_app. now right.
    + exact J.
    + intros v I. apply Tr. rewrite convs_app. apply in_or_app. right. unfold convs. cbn. now rewrite app_nil_r.
    + intros c t1 e t2 i a z fin E D N. apply (Eg c). rewrite wire_app, wire_one, E, app_assoc. exact (bad_when _ _ _ _ _ _ _ D N).
Qed.
End By.
(** [TRJoint.Good] is one of these. *)
Theorem before_is h : GoodBy Faithful h <-> Good h.
Proof. reflexivity. Qed.
Theorem goodby_mono (P Q : conv -> Prop) h : (forall v, In v (convs h) -> P v -> Q v) -> GoodBy P h -> GoodBy Q h.
Proof. intros H (B & J & T & G). split; [exact B|]. split; [exact J|]. split; [|exact G]. intros v I. exact (H _ I (T _ I)). Qed.

(** ** The condition on one conversion *)
(** What may be made of what is asked of the two representations, and not
    of the answer that is written ([source_blind]).  [src_may] and
    [src_not]: what is known to be authorized and what is known not to be;
    both see the response that was read, so that an origin's own word on
    it can count.  [src_head]: the representation that the response to a
    HEAD request described, by the number of the response, where there is
    evidence of it; the response itself does not carry it. *)
Record sources := Sources {
  src_may : view1 -> rep -> rep -> Prop;
  src_not : view1 -> rep -> rep -> Prop;
  src_head : nat * nat -> option rep }.
Definition Apart_ (s : sources) : Prop := forall a b r, src_may s a b r -> src_not s a b r -> False.
(** The case of recoding: both decode, to the same data; it is refuted
    when both decode and to other data.  Other kinds of conversion have
    other relations. *)
Section Recode.
Variable plain : list bytes -> bytes -> option bytes.
Definition decodes (r : rep) := plain (r_coding r) (r_data r).
Definition same_data (_ : view1) (b r : rep) : Prop := exists d, decodes b = Some d /\ decodes r = Some d.
Definition other_data (_ : view1) (b r : rep) : Prop := exists d d', decodes b = Some d /\ decodes r = Some d' /\ d <> d'.
Definition recoding (hd : nat * nat -> option rep) := Sources same_data other_data hd.
Theorem recoding_apart hd : Apart_ (recoding hd).
Proof. intros a b r (d & X & Y) (e & e' & X' & Y' & N). congruence. Qed.
Theorem recoding_cases a b r : same_data a b r \/ other_data a b r \/ decodes b = None \/ decodes r = None.
Proof.
  unfold same_data, other_data. destruct (decodes b) as [d|]; [|auto]. destruct (decodes r) as [d'|]; [|auto]. destruct (list_eq_dec Byte.byte_eq_dec d d') as [->|N]; [left; eauto|right; left; eauto 6].
Qed.
End Recode.

Section Src.
Variable src : sources.
(** What was read, where the response carries its content. *)
Definition Heard (v : conv) (f : list field) (c : bytes) : Prop := cv_head v = false /\ vf (cv_in v) = Some f /\ vc (cv_in v) = Some c.
Definition basis (v : conv) : option rep :=
  if cv_head v then src_head src (cv_key v) else match vf (cv_in v), vc (cv_in v) with Some f, Some c => Some (Rep (coding f) c) | _, _ => None end.
Definition Derived (v : conv) : Prop := match cv_op v with Relay_ => True | Made r => exists b, basis v = Some b /\ (b = r \/ src_may src (cv_in v) b r) end.
Definition Barred (v : conv) : Prop := match cv_op v with Relay_ => False | Made r => exists b, basis v = Some b /\ b <> r /\ src_not src (cv_in v) b r end.
Definition Describes' (v : conv) (f g : list field) : Prop :=
  Describes f (cv_op v) g \/ (cv_op v = Relay_ /\ coding g = coding f /\ exists c, Heard v f c /\ lens g = [H1Ser.dec (len c)]).
(** What the answer says is what was done. *)
Record Told (v : conv) : Prop := {
  tl_told : forall q x y, his (cv_in v) q -> reply (cv_in v) q = Some x -> reply (cv_out v) q = Some y -> x <> y -> excused (cv_out v) q \/ replaced (cv_op v) q;
  tl_rep : forall f g, vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> Describes' v f g;
  tl_content : content_of v }.
(** [Fit]: told rightly, and authorized.  [Wrong]: told wrongly, or known
    not to be authorized.  [Open_]: told rightly, and where it came from
    is not known. *)
Definition Fit (v : conv) : Prop := Told v /\ Derived v.
Definition Wrong (v : conv) : Prop := ~ Told v \/ Barred v.
Definition Open_ (v : conv) : Prop := Told v /\ ~ Derived v /\ ~ Barred v.
Definition AllFit := GoodBy Fit.
(** Nothing is known to be wrong. *)
Definition NoneWrong := GoodBy (fun v => ~ Wrong v).
Theorem fit_error_stays h h' : Real (h ++ h') -> ~ AllFit h -> ~ AllFit (h ++ h').
Proof. intros R N G. exact (N (goodby_prefix _ _ _ R G)). Qed.
Theorem fit_wrong_stays h h' : Real (h ++ h') -> ~ NoneWrong h -> ~ NoneWrong (h ++ h').
Proof. intros R N G. exact (N (goodby_prefix _ _ _ R G)). Qed.
Theorem fit_machine h s : AcceptsBy Fit h s <-> Actual h s /\ AllFit h.
Proof. apply machine_by. Qed.
Theorem source_blind v o : (Derived v <-> Derived (Conv (cv_to v) (cv_key v) (cv_head v) (cv_op v) (cv_in v) o)) /\ (Barred v <-> Barred (Conv (cv_to v) (cv_key v) (cv_head v) (cv_op v) (cv_in v) o)).
Proof. split; reflexivity. Qed.
Hypothesis Sep : Apart_ src.
Theorem derived_not_barred v : Derived v -> ~ Barred v.
Proof.
  unfold Derived, Barred. destruct (cv_op v) as [|r]; [now intros _|]. intros (b & E & D) (b' & E' & N & X). assert (b' = b) by congruence. subst. destruct D as [D|D]; [exact (N D)|exact (Sep _ _ _ D X)].
Qed.
Theorem fit_not_wrong v : Fit v -> ~ Wrong v.
Proof. intros [T D] [X|X]; [exact (X T)|exact (derived_not_barred _ D X)]. Qed.
Theorem open_neither v : Open_ v <-> Told v /\ ~ Fit v /\ ~ Wrong v.
Proof. unfold Open_, Fit, Wrong. tauto. Qed.
Theorem good_sound h : AllFit h -> NoneWrong h.
Proof. apply goodby_mono. intros v _. apply fit_not_wrong. Qed.
(** A history that is neither good nor wrong has an open conversion. *)
Theorem sound_good h : NoneWrong h -> (forall v, In v (convs h) -> ~ Wrong v -> Fit v) -> AllFit h.
Proof. intros S H. exact (goodby_mono _ _ _ H S). Qed.

(** *** Against [TRJoint.Good] *)
Theorem told_describes v : Faithful v -> Told v.
Proof. intros [H1 H2 H3]. constructor; [exact H1| |exact H3]. intros f g Ef Eg. left. exact (H2 _ _ Ef Eg). Qed.
Theorem told_made v r : cv_op v = Made r -> (Told v <-> Faithful v).
Proof.
  intros O. split; [|apply told_describes]. intros [H1 H2 H3]. constructor; [exact H1| |exact H3]. intros f g Ef Eg. destruct (H2 _ _ Ef Eg) as [D|(X & _)]; [exact D|congruence].
Qed.
Theorem fit_made v r : cv_op v = Made r -> (Fit v <-> Faithful v /\ Derived v).
Proof. intros O. unfold Fit. now rewrite (told_made _ _ O). Qed.
Theorem fit_relay v : cv_op v = Relay_ -> Faithful v -> Fit v.
Proof. intros O F. split; [exact (told_describes _ F)|]. unfold Derived. now rewrite O. Qed.
(** All that is newly told rightly is a length given to content sent on. *)
Theorem told_new v : Told v -> Faithful v \/ (cv_op v = Relay_ /\ exists f g c, Heard v f c /\ vf (cv_out v) = Some g /\ lens g = [H1Ser.dec (len c)] /\ lens f <> lens g).
Proof.
  intros [H1 H2 H3]. destruct (vf (cv_in v)) as [f|] eqn:Ef; [|left; constructor; [exact H1|intros f g X; congruence|exact H3]]. destruct (vf (cv_out v)) as [g|] eqn:Eg; [|left; constructor; [exact H1|intros f' g _ X; congruence|exact H3]].
  destruct (H2 _ _ eq_refl eq_refl) as [D|(O & Cd & c & Hc & L)]; [left; constructor; [exact H1|intros f' g' X Y; congruence|exact H3]|]. destruct (list_eq_dec (list_eq_dec Byte.byte_eq_dec) (lens f) (lens g)) as [E|N].
  - left. constructor; [exact H1| |exact H3]. intros f' g' X Y. assert (f' = f) by congruence. assert (g' = g) by congruence. subst. rewrite O. split; [exact Cd|]. left. now symmetry.
  - right. split; [exact O|]. exists f, g, c. auto.
Qed.
Theorem told_head v : cv_head v = true -> (Told v <-> Faithful v).
Proof. intros Hd. split; [|apply told_describes]. intros F. destruct (told_new _ F) as [X|(_ & f & g & c & (X & _) & _)]; [exact X|congruence]. Qed.
(** What is made for a HEAD request is not judged without evidence of the
    representation: it is open if told rightly. *)
Theorem head_open v r : cv_head v = true -> cv_op v = Made r -> src_head src (cv_key v) = None -> ~ Fit v /\ (Open_ v <-> Faithful v).
Proof.
  intros Hd O E. assert (B : basis v = None) by (unfold basis; now rewrite Hd). split.
  - intros [_ D]. unfold Derived in D. rewrite O, B in D. destruct D as (b & X & _). discriminate X.
  - unfold Open_, Derived, Barred. rewrite O, B, (told_made _ _ O). split; [tauto|]. intros F. split; [exact F|]. split; intros (b & X & _); discriminate X.
Qed.

(** *** One conversion, one verdict, by either name *)
Lemma hears_ce f g : coding f = coding g -> hears ce_name f = hears ce_name g.
Proof.
  intros E. unfold hears. replace (SNField.memb ce_name HFField.std_lists) with true by (vm_compute; reflexivity). replace (SNField.memb ce_name SNField.presence_lists) with false by (vm_compute; reflexivity). unfold coding in E. now rewrite E.
Qed.
Definition named (v : conv) (o : op) : conv := Conv (cv_to v) (cv_key v) (cv_head v) o (cv_in v) (cv_out v).
(** The response that was read has the length of its content or none. *)
Theorem one_told v f g c b : Heard v f c -> vf (cv_out v) = Some g -> vc (cv_out v) = Some b -> lens f = [] \/ lens f = [H1Ser.dec (len c)] ->
  (Told (named v Relay_) <-> Told (named v (Made (Rep (coding f) c)))).
Proof.
  intros Hd Eg Eb Lf. pose proof Hd as (Hh & Ef & Ec). split; intros [H1 H2 H3]; constructor; cbn [named cv_op cv_in cv_out cv_head cv_to cv_key] in *.
  - intros q x y Hq Ex Ey D. destruct (H1 _ _ _ Hq Ex Ey D) as [X|[]]. now left.
  - intros f' g' X Y. assert (f' = f) by congruence. assert (g' = g) by congruence. subst. left. cbn [named cv_op Describes r_coding r_data]. destruct (H2 _ _ X Y) as [[Cd L]|(_ & Cd & c' & (_ & _ & Z) & L)]; (split; [exact Cd|]).
    + destruct L as [L|L]; [rewrite L; tauto|now right].
    + cbn [named cv_in] in Z. left. congruence.
  - unfold content_of. cbn [named cv_op cv_out cv_head r_data]. rewrite Hh, Eb. f_equal. destruct (list_eq_dec Byte.byte_eq_dec c b) as [->|N]; [reflexivity|]. exfalso.
    destruct (H1 Content (Says c) (Says b)) as [X|[]]; cbn [his reply]; try exact I; try (now rewrite Ec); try (now rewrite Eb); try (intros [= K]; exact (N K)). exact X.
  - intros q x y Hq Ex Ey D. destruct (H1 _ _ _ Hq Ex Ey D) as [X|X]; [now left|exfalso]. destruct q as [| | |n|n]; cbn [replaced] in X; try contradiction X.
    + unfold content_of in H3. cbn [named cv_op cv_out cv_head r_data] in H3. rewrite Hh in H3. cbn [reply] in Ex, Ey. rewrite Ec in Ex. rewrite H3 in Ey. cbn in Ex, Ey. congruence.
    + subst n. destruct (H2 _ _ Ef Eg) as [[Cd _]|(Z & _)]; [|discriminate Z]. cbn [r_coding] in Cd. cbn [reply] in Ex, Ey. rewrite Ef in Ex. rewrite Eg in Ey. cbn [option_map] in Ex, Ey. pose proof (hears_ce _ _ Cd). congruence.
  - intros f' g' X Y. assert (f' = f) by congruence. assert (g' = g) by congruence. subst. destruct (H2 _ _ X Y) as [[Cd L]|(Z & _)]; [|discriminate Z]. cbn [r_coding r_data] in Cd, L. destruct L as [L|L].
    + right. split; [reflexivity|]. split; [exact Cd|]. exists c. split; [exact Hd|exact L].
    + left. split; [exact Cd|now right].
  - exact I.
Qed.
Theorem one_name v f g c b : Heard v f c -> vf (cv_out v) = Some g -> vc (cv_out v) = Some b -> lens f = [] \/ lens f = [H1Ser.dec (len c)] ->
  (Fit (named v Relay_) <-> Fit (named v (Made (Rep (coding f) c)))) /\ (Wrong (named v Relay_) <-> Wrong (named v (Made (Rep (coding f) c)))).
Proof.
  intros Hd Eg Eb Lf. pose proof (one_told _ _ _ _ _ Hd Eg Eb Lf) as T. pose proof Hd as (Hh & Ef & Ec). unfold Fit, Wrong. rewrite T.
  assert (Bs : basis (named v (Made (Rep (coding f) c))) = Some (Rep (coding f) c)) by (unfold basis; cbn [named cv_head cv_in]; now rewrite Hh, Ef, Ec).
  assert (D : Derived (named v (Made (Rep (coding f) c)))) by (exists (Rep (coding f) c); auto). assert (D' : Derived (named v Relay_)) by exact I. assert (N : ~ Barred (named v (Made (Rep (coding f) c)))) by (intros (x & X & Y & _); congruence). assert (N' : ~ Barred (named v Relay_)) by exact (fun x => x). tauto.
Qed.

End Src.
(** To know more is to settle more, and to unsettle nothing. *)
Record Knows (s s' : sources) : Prop := {
  kn_may : forall a b r, src_may s a b r -> src_may s' a b r;
  kn_not : forall a b r, src_not s a b r -> src_not s' a b r;
  kn_head : forall k b, src_head s k = Some b -> src_head s' k = Some b }.
Lemma basis_more s s' v b : Knows s s' -> basis s v = Some b -> basis s' v = Some b.
Proof. intros K. unfold basis. destruct (cv_head v); [apply (kn_head _ _ K)|auto]. Qed.
Theorem fit_more s s' v : Knows s s' -> Fit s v -> Fit s' v.
Proof. intros K [T D]. split; [exact T|]. unfold Derived in *. destruct (cv_op v); [exact I|]. destruct D as (b & E & D). exists b. split; [exact (basis_more _ _ _ _ K E)|]. destruct D as [D|D]; [now left|right; exact (kn_may _ _ K _ _ _ D)]. Qed.
Theorem wrong_more s s' v : Knows s s' -> Wrong s v -> Wrong s' v.
Proof. intros K [X|X]; [now left|right]. unfold Barred in *. destruct (cv_op v); [exact X|]. destruct X as (b & E & N & D). exists b. split; [exact (basis_more _ _ _ _ K E)|]. split; [exact N|exact (kn_not _ _ K _ _ _ D)]. Qed.
Theorem allfit_more s s' h : Knows s s' -> AllFit s h -> AllFit s' h.
Proof. intros K. apply goodby_mono. intros v _. now apply fit_more. Qed.
Theorem nonewrong_more s s' h : Knows s s' -> ~ NoneWrong s h -> ~ NoneWrong s' h.
Proof. intros K N G. apply N. revert G. apply goodby_mono. intros v _ X Y. exact (X (wrong_more _ _ _ K Y)). Qed.
(** Where all is sent on, a history good before is good. *)
Theorem fit_relays s h : (forall v, In v (convs h) -> cv_op v = Relay_) -> Good h -> AllFit s h.
Proof. intros H. apply goodby_mono. intros v I F. exact (fit_relay s _ (H _ I) F). Qed.
(** ** Beside the core *)
(** The kinds are kept by every [Fit] conversion, and so [AllFit] needs
    only the link and the rest of the state to be in step. *)
Theorem fit_kind s v : Fit s v -> SameKind v.
Proof.
  intros [[T _ _] _]. unfold SameKind. assert (K : {vrole (cv_in v) = vrole (cv_out v)} + {vrole (cv_in v) <> vrole (cv_out v)}) by decide equality. destruct K as [K|K]; [exact K|].
  destruct (T Kind (Is (vrole (cv_in v))) (Is (vrole (cv_out v)))) as [X|X]; try exact I; try reflexivity; [congruence|destruct X|]. destruct (cv_op v); destruct X.
Qed.
Theorem allfit_kinds s h : AllFit s h -> Closes h -> (forall c, ~ BadSwitch (wire c h)) -> TransactionLink h -> Sync h.
Proof. intros (B & J & T & E) C S L. split; try assumption. split; [|exact C|exact S]. intros v I. exact (fit_kind _ _ (T _ I)). Qed.
Theorem integrity_fit s h : Sync h -> Integrity (Derived s) h -> AllFit s h.
Proof.
  intros [B J [P _ _] _ E] [R F M]. split; [exact B|]. split; [exact J|]. split; [|exact E]. intros v I. split; [|exact (M _ I)]. apply told_describes, faithful_split. split; [exact (P _ I)|]. split; [exact (F _ I)|exact (R _ I)].
Qed.
