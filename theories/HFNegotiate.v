(** * HF-II-E, content negotiation (HF81, HF89, HF90; RFC 9110 §12.1 to §12.4)

    - [wishes]: what a request says it prefers, read from its fields;
    - [MayFit], [MustFit], [MustFail]: what they say of a representation, one
      dimension at a time.  A representation is described as in HF-II-C, by
      [HFValidator.about];
    - [Negotiates]: which selections are allowed for some wishes and some
      available representations.  It is a relation: the RFC has no
      algorithm, and lets a server ignore a field or all of them;
    - [choose]: one algorithm, and the proof that it is allowed.

    The server that uses it, its responses and the whole round trip are
    [HFNegotiated]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq SenderRules
  HFContext HFStatus HFMethod HFUri HFVia HFSyntax HFField HFMultipart HFMedia HFRepr HFValidator HFAuth HFRequestFields HFAccept HFVary.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** What the client wishes (§12.4.1)

    None: the field is not there, and the client has no preference in
    that dimension.  That is not the same as a field without members. *)
Record wishes := mkWishes { ws_type : option (list (media * nat)); ws_charset : option prefs; ws_coding : option prefs; ws_language : option prefs }.
Inductive dim := DType | DCharset | DCoding | DLanguage.
Definition dim_field (d : dim) : bytes :=
  match d with DType => B "accept" | DCharset => B "accept-charset" | DCoding => B "accept-encoding" | DLanguage => B "accept-language" end.
Definition if_there {X} (rd : list bytes -> X) (vs : list bytes) : option X := match vs with [] => None | _ => Some (rd vs) end.
Definition wishes_of (fs : list field) : wishes :=
  mkWishes (if_there read_accept (field_values (dim_field DType) fs)) (if_there read_prefs (field_values (dim_field DCharset) fs))
    (if_there read_prefs (field_values (dim_field DCoding) fs)) (if_there read_prefs (field_values (dim_field DLanguage) fs)).
Definition no_wishes : wishes := mkWishes None None None None.
Definition eq_dim (a b : dim) : {a = b} + {a <> b}. Proof. decide equality. Defined.

(** ** What they say of a representation *)
Record variant := mkVariant { vr_about : about; vr_body : bytes }.
Definition charset_of (a : about) : option bytes :=
  match ab_type a with Some m => match pvals s_charset (m_params m) with [c] => Some c | _ => None end | None => None end.
Section Judge.
Variable R : scheme_of_ranges.   (* how the server matches languages *)
(** None: nothing is said against it, and no number is given. *)
Definition Weighs (p : wishes) (d : dim) (a : about) (o : option nat) : Prop :=
  match d with
  | DType => match ws_type p, ab_type a with Some l, Some m => exists w, o = Some w /\ TypeWeight (ab_ci a) l m w | _, _ => o = None end
  | DCharset => match ws_charset p, charset_of a with Some l, Some c => exists w, o = Some w /\ CharsetWeight l c w | _, _ => o = None end
  | DCoding => match ws_coding p with Some l => CodingsWeight l (ab_codings a) o | None => o = None end
  | DLanguage => match ws_language p with Some l => LanguagesWeight R l (ab_langs a) o | None => o = None end
  end.
Definition weigh (p : wishes) (d : dim) (a : about) : option nat :=
  match d with
  | DType => match ws_type p, ab_type a with Some l, Some m => Some (type_weight (ab_ci a) l m) | _, _ => None end
  | DCharset => match ws_charset p, charset_of a with Some l, Some c => Some (name_weight lower l c) | _, _ => None end
  | DCoding => match ws_coding p with Some l => codings_weight l (ab_codings a) | None => None end
  | DLanguage => match ws_language p with Some l => languages_weight R l (ab_langs a) | None => None end
  end.
Hypothesis RO : RangesOk R.
Theorem weigh_ok p d a : Weighs p d a (weigh p d a).
Proof.
  destruct d; cbn.
  - destruct (ws_type p), (ab_type a); try reflexivity. eexists. split; [reflexivity|apply type_weight_ok].
  - destruct (ws_charset p), (charset_of a); try reflexivity. eexists. split; [reflexivity|apply name_weight_ok].
  - destruct (ws_coding p); [apply codings_weight_ok|reflexivity].
  - destruct (ws_language p); [apply languages_weight_ok; exact RO|reflexivity].
Qed.
(** The verdicts.  Where a field may be read in two ways
    ([HFAccept.precedence_open]) a representation has several weights, 0
    may be one of them, and then it both may fit and may fail
    ([two_verdicts]).  "Must" is for all the weights there are. *)
Definition MayFit (p : wishes) (d : dim) (a : about) : Prop := exists o, Weighs p d a o /\ o <> Some 0.
Definition MayFail (p : wishes) (d : dim) (a : about) : Prop := Weighs p d a (Some 0).
Definition MustFit (p : wishes) (d : dim) (a : about) : Prop := forall o, Weighs p d a o -> o <> Some 0.
Definition MustFail (p : wishes) (d : dim) (a : about) : Prop := forall o, Weighs p d a o -> o = Some 0.
Definition fitb (p : wishes) (d : dim) (a : about) : bool := match weigh p d a with Some 0 => false | _ => true end.
Lemma fitb_weigh p d a : fitb p d a = true <-> weigh p d a <> Some 0.
Proof. unfold fitb. destruct (weigh p d a) as [[|n]|]; split; intros H; first [discriminate H|discriminate|reflexivity|destruct (H eq_refl)]. Qed.
Lemma fitb_true p d a : fitb p d a = true -> MayFit p d a.
Proof. intros H. exists (weigh p d a). split; [apply weigh_ok|]. apply fitb_weigh. exact H. Qed.
Lemma fitb_zero p d a : fitb p d a = false -> weigh p d a = Some 0.
Proof. unfold fitb. destruct (weigh p d a) as [[|n]|]; intros H; try discriminate H. reflexivity. Qed.
Theorem must_iff p d a : (MustFit p d a <-> ~ MayFail p d a) /\ (MustFail p d a <-> ~ MayFit p d a).
Proof.
  split; split.
  - intros H W. exact (H _ W eq_refl).
  - intros H o W ->. exact (H W).
  - intros H (o & W & N). exact (N (H o W)).
  - intros H o W. destruct o as [[|n]|]; [reflexivity|exfalso; apply H; exists (Some (S n)); split; [exact W|discriminate]|exfalso; apply H; exists None; split; [exact W|discriminate]].
Qed.
Theorem fits_or_not p d a : MayFit p d a \/ MayFail p d a.
Proof. destruct (fitb p d a) eqn:E; [left; apply fitb_true; exact E|right; unfold MayFail; rewrite <- (fitb_zero _ _ _ E); apply weigh_ok]. Qed.
Theorem must_fit_may p d a : MustFit p d a -> MayFit p d a.
Proof. intros H. exists (weigh p d a). split; [apply weigh_ok|exact (H _ (weigh_ok p d a))]. Qed.
(** No field, no preference (§12.4.1). *)
Theorem absent_fits d a : MustFit no_wishes d a.
Proof. intros o W ->. destruct d; discriminate W. Qed.

(** *** One verdict for one negotiation

    The RFC leaves open which weight counts; a server that negotiates
    settles it, once: [judge].  What it says of a representation in one
    dimension is one of the weights there are, and depends only on what
    the representation is in that dimension. *)
Definition judge := dim -> about -> option nat.
Definition same_in (d : dim) (a b : about) : Prop :=
  match d with
  | DType => ab_ci a = ab_ci b /\ ab_type a = ab_type b
  | DCharset => charset_of a = charset_of b
  | DCoding => ab_codings a = ab_codings b
  | DLanguage => ab_langs a = ab_langs b
  end.
Definition JudgeOk (p : wishes) (J : judge) : Prop := (forall d a, Weighs p d a (J d a)) /\ forall d a b, same_in d a b -> J d a = J d b.
Theorem weigh_judges p : JudgeOk p (weigh p).
Proof.
  split; [intros d a; apply weigh_ok|]. intros d a b E. destruct d; cbn in *; [destruct E as [E1 E2]; rewrite E2; destruct (ws_type p), (ab_type b); rewrite ?E1; reflexivity|rewrite E; reflexivity|rewrite E; reflexivity|rewrite E; reflexivity].
Qed.

(** ** Which selections are allowed (HF81)

    [Chosen v]: a representation is sent; [NoneFits]: 406; [Listed]: the
    choice is left to the client (§12.2), which a server may always do. *)
Inductive selection := Chosen (v : variant) | NoneFits | Listed.
Definition MaySuit (p : wishes) (ds : list dim) (a : about) : Prop := Forall (fun d => MayFit p d a) ds.
Definition MustSuit (p : wishes) (ds : list dim) (a : about) : Prop := Forall (fun d => MustFit p d a) ds.
(** By one judge. *)
Definition SuitsBy (J : judge) (ds : list dim) (a : about) : Prop := Forall (fun d => J d a <> Some 0) ds.
Definition FailsBy (J : judge) (ds : list dim) (a : about) : Prop := Exists (fun d => J d a = Some 0) ds.
Lemma suits_or_fails J ds a : SuitsBy J ds a \/ FailsBy J ds a.
Proof. unfold SuitsBy, FailsBy. induction ds as [|d ds [IH|IH]]; [left; constructor| |right; right; exact IH]. destruct (J d a) as [[|n]|] eqn:E; [right; left; exact E|left; constructor; [rewrite E; discriminate|exact IH]|left; constructor; [rewrite E; discriminate|exact IH]]. Qed.
Lemma suits_not_fails J ds a : SuitsBy J ds a -> ~ FailsBy J ds a.
Proof. intros H F. apply Exists_exists in F as (d & I & E). exact (proj1 (Forall_forall _ _) H d I E). Qed.
Lemma suits_by p J ds a : JudgeOk p J -> (MustSuit p ds a -> SuitsBy J ds a) /\ (SuitsBy J ds a -> MaySuit p ds a).
Proof. intros [W _]. split; intros H; eapply Forall_impl; try exact H; intros d X; cbn beta in *; [exact (X _ (W d a))|exists (J d a); split; [apply W|exact X]]. Qed.
(** Without its content codings a representation can be sent as well; it
    is another one, and has no tag of the first. *)
Definition plain_about (a : about) : about := mkAbout (ab_ci a) (ab_type a) [] (ab_data a) (ab_langs a) None (ab_changed a) (ab_assigned a).
Definition plain (v : variant) : variant := mkVariant (plain_about (vr_about v)) (ab_data (vr_about v)).
Definition Offers (av : list variant) (v : variant) : Prop := In v av \/ exists u, In u av /\ v = plain u.
(** §12.5.3 SHOULD: Accept-Encoding has members, no available
    representation has an acceptable coding, and no coding at all is
    acceptable. *)
Definition PlainDue (J : judge) (p : wishes) (av : list variant) : Prop :=
  av <> [] /\ (exists x l, ws_coding p = Some (x :: l)) /\ forall u, In u av -> J DCoding (plain_about (vr_about u)) <> Some 0 /\ J DCoding (vr_about u) = Some 0.
(** [heeds]: the fields the server looks at.  None: it does not negotiate
    for this resource, and any representation will do.  If a field, with
    those that are kept, leaves nothing to send, the server may disregard
    that field, or answer 406 (§12.4.1).  How it chooses among those that
    suit, by the weights, its own ranking or the client's address, is its
    own affair. *)
Definition NegotiatesBy (J : judge) (lv : level) (heeds : list dim) (p : wishes) (av : list variant) (sel : selection) : Prop :=
  match sel with
  | Chosen v => Offers av v /\ (exists kept, incl kept heeds /\ SuitsBy J kept (vr_about v) /\ forall d, In d heeds -> ~ In d kept -> forall u, In u av -> FailsBy J (d :: kept) (vr_about u)) /\
      (lv = Should -> PlainDue J p av -> ab_codings (vr_about v) = [])
  | NoneFits => forall u, In u av -> FailsBy J heeds (vr_about u)
  | Listed => av <> []
  end.
(** The judge is the server's; it is the same for all representations and
    for all that is said of them in one negotiation. *)
Definition Negotiates (lv : level) (heeds : list dim) (p : wishes) (av : list variant) (sel : selection) : Prop :=
  exists J, JudgeOk p J /\ NegotiatesBy J lv heeds p av sel.
Theorem negotiates_obeys a b h p av sel : obeys a b -> Negotiates a h p av sel -> Negotiates b h p av sel.
Proof. intros O (J & K & H). exists J. split; [exact K|]. destruct (obeys_facts a b O) as (_ & _ & F). destruct sel; cbn in *; tauto. Qed.
Theorem chosen_offered lv h p av v : Negotiates lv h p av (Chosen v) -> Offers av v.
Proof. intros (J & _ & H & _). exact H. Qed.
(** A server that does not negotiate is allowed; and one that chooses by
    whatever it likes, as long as it takes what suits. *)
Theorem ignores p av v : In v av -> Negotiates Must [] p av (Chosen v).
Proof. intros I. exists (weigh p). split; [apply weigh_judges|]. split; [left; exact I|]. split; [|discriminate]. exists []. split; [intros x []|]. split; [constructor|intros d []]. Qed.
Theorem any_that_suits J lv h p av v : JudgeOk p J -> In v av -> SuitsBy J h (vr_about v) -> ~ PlainDue J p av -> Negotiates lv h p av (Chosen v).
Proof. intros K I H N. exists J. split; [exact K|]. split; [left; exact I|]. split; [|intros _ X; destruct (N X)]. exists h. split; [apply incl_refl|]. split; [exact H|]. intros d D X. destruct (X D). Qed.
(** By its own judge the server is consistent.  406 is for "nothing
    suits", exactly; and if something suits, what it sends does. *)
Theorem by_406 J lv h p av : NegotiatesBy J lv h p av NoneFits <-> ~ exists u, In u av /\ SuitsBy J h (vr_about u).
Proof.
  split; [intros H (u & I & S0); exact (suits_not_fails _ _ _ S0 (H u I))|]. intros H u I. destruct (suits_or_fails J h (vr_about u)) as [X|X]; [destruct H; exists u; split; assumption|exact X].
Qed.
Theorem by_suits J lv h p av v u : NegotiatesBy J lv h p av (Chosen v) -> In u av -> SuitsBy J h (vr_about u) -> SuitsBy J h (vr_about v).
Proof.
  intros (_ & (kept & I & S0 & D) & _) U N. apply Forall_forall. intros d X. destruct (in_dec eq_dim d kept) as [Y|Y]; [exact (proj1 (Forall_forall _ _) S0 d Y)|]. exfalso. apply (suits_not_fails _ _ _ N).
  specialize (D d X Y u U). unfold FailsBy in *. apply Exists_exists in D as (e & E & Z). apply Exists_exists. exists e. split; [|exact Z]. destruct E as [<-|E]; [exact X|exact (I e E)].
Qed.
(** Whatever the judge: if something suits by every reading, the answer
    is no 406, and what is sent suits by one reading at least.  For what
    only may suit the first is not so ([conflict_open]). *)
Theorem suits_if_possible lv h p av v u : Negotiates lv h p av (Chosen v) -> In u av -> MustSuit p h (vr_about u) -> MaySuit p h (vr_about v).
Proof. intros (J & K & H) I M. apply (suits_by p J h _ K). exact (by_suits J lv h p av v u H I (proj1 (suits_by p J h _ K) M)). Qed.
Theorem not_406 lv h p av u : In u av -> MustSuit p h (vr_about u) -> ~ Negotiates lv h p av NoneFits.
Proof. intros I M (J & K & H). apply (proj1 (by_406 J lv h p av) H). exists u. split; [exact I|exact (proj1 (suits_by p J h _ K) M)]. Qed.

(** ** One algorithm

    Fields are looked at in the order of [ds]; one that would leave
    nothing is disregarded, or, if the server is [strict], leads to 406.
    Among what is left the greatest [rank] wins, the first of equals. *)
Fixpoint sift (p : wishes) (ds : list dim) (c : list variant) : list variant * list dim :=
  match ds with
  | [] => (c, [])
  | d :: r => match filter (fun v => fitb p d (vr_about v)) c with
              | [] => sift p r c
              | c' => let (e, k) := sift p r c' in (e, d :: k)
              end
  end.
Definition plain_due (p : wishes) (av : list variant) : bool :=
  match ws_coding p with Some (x :: l) => fitb p DCoding (plain_about (mkAbout (fun _ => false) None [] [] [] None None false)) && forallb (fun u => negb (fitb p DCoding (vr_about u))) av | _ => false end.
Definition pool (p : wishes) (av : list variant) : list variant := if plain_due p av then map plain av else av.
Fixpoint top {X} (rank : X -> nat) (x : X) (l : list X) : X := match l with [] => x | y :: r => if rank x <? rank y then top rank y r else top rank x r end.
Definition choose (strict : bool) (rank : wishes -> variant -> nat) (ds : list dim) (p : wishes) (av : list variant) : selection :=
  let (c, kept) := sift p ds (pool p av) in
  if strict && negb (forallb (fun d => if in_dec eq_dim d kept then true else false) ds) then NoneFits else match c with [] => NoneFits | x :: r => Chosen (top (rank p) x r) end.
(** The sum of the weights, for a start. *)
Definition by_weight (ds : list dim) (p : wishes) (v : variant) : nat :=
  fold_right (fun d n => match weigh p d (vr_about v) with Some w => w | None => full end + n) 0 ds.

Lemma top_in {X} (rank : X -> nat) l : forall x, In (top rank x l) (x :: l).
Proof. induction l as [|y l IH]; intros x; [left; reflexivity|]. cbn [top]. destruct (_ <? _); [right; apply IH|]. destruct (IH x) as [E|I]; [left; exact E|right; right; exact I]. Qed.
Lemma top_most {X} (rank : X -> nat) l : forall x y, In y (x :: l) -> rank y <= rank (top rank x l).
Proof.
  induction l as [|z l IH]; intros x y I; [destruct I as [->|[]]; apply Nat.le_refl|]. cbn [top]. destruct (Nat.ltb_spec (rank x) (rank z)) as [L|L].
  - destruct I as [->|I]; [|exact (IH z y I)]. specialize (IH z z (or_introl eq_refl)). lia.
  - destruct I as [->|[->|I]]; [exact (IH y y (or_introl eq_refl))| |exact (IH x y (or_intror I))]. specialize (IH x x (or_introl eq_refl)). lia.
Qed.
Lemma sift_spec p ds : forall c, let (e, k) := sift p ds c in
  incl e c /\ (c <> [] -> e <> []) /\ incl k ds /\
  (forall v d, In v e -> In d k -> fitb p d (vr_about v) = true) /\
  (forall v, In v c -> (forall d, In d k -> fitb p d (vr_about v) = true) -> In v e) /\
  (forall d, In d ds -> ~ In d k -> forall v, In v c -> exists x, In x (d :: k) /\ fitb p x (vr_about v) = false).
Proof.
  induction ds as [|d ds IH]; intros c; cbn [sift].
  - split; [apply incl_refl|]. split; [auto|]. split; [apply incl_refl|]. split; [intros v d _ []|]. split; [auto|intros d []].
  - destruct (filter _ c) as [|x r] eqn:F.
    + specialize (IH c). destruct (sift p ds c) as [e k]. destruct IH as (A & A' & B0 & C & C' & D). assert (Z : forall v, In v c -> fitb p d (vr_about v) = false).
      { intros v I. apply not_true_iff_false. intros X. assert (Y : In v (filter (fun v => fitb p d (vr_about v)) c)) by (apply filter_In; auto). rewrite F in Y. exact Y. }
      split; [exact A|]. split; [exact A'|]. split; [intros y I; right; exact (B0 y I)|]. split; [exact C|]. split; [exact C'|].
      intros y [<-|I] N v V; [exists d; split; [left; reflexivity|exact (Z v V)]|exact (D y I N v V)].
    + specialize (IH (x :: r)). destruct (sift p ds (x :: r)) as [e k]. destruct IH as (A & A' & B0 & C & C' & D). rewrite <- F in A, C', D.
      split; [intros y I; specialize (A y I); apply filter_In in A; tauto|]. split; [intros _; apply A'; discriminate|]. split; [intros y [<-|I]; [left; reflexivity|right; exact (B0 y I)]|].
      split; [intros v y V [<-|I]; [specialize (A v V); apply filter_In in A; tauto|exact (C v y V I)]|]. split.
      * intros v V H. apply C'; [apply filter_In; split; [exact V|apply H; left; reflexivity]|]. intros y I. apply H. right. exact I.
      * intros y [<-|I] N v V; [destruct (N (or_introl eq_refl))|]. destruct (fitb p d (vr_about v)) eqn:E; [|exists d; split; [right; left; reflexivity|exact E]].
        destruct (D y I (fun Z => N (or_intror Z)) v) as (z & Z & Q); [apply filter_In; auto|]. exists z. split; [|exact Q]. destruct Z as [<-|Z]; [left; reflexivity|right; right; exact Z].
Qed.
Lemma weigh_plain p d a : d <> DCoding -> weigh p d (plain_about a) = weigh p d a.
Proof. destruct d; intros N; [reflexivity|reflexivity|destruct (N eq_refl)|reflexivity]. Qed.
Lemma plain_coding p a b : fitb p DCoding (plain_about a) = fitb p DCoding (plain_about b).
Proof. reflexivity. Qed.
(** What the algorithm does is allowed, with the SHOULD of §12.5.3. *)
Theorem choose_ok strict rank ds p av : Negotiates Should ds p av (choose strict rank ds p av).
Proof.
  exists (weigh p). split; [apply weigh_judges|]. unfold choose. pose proof (sift_spec p ds (pool p av)) as H. destruct (sift p ds (pool p av)) as [c k]. destruct H as (A & A' & B0 & C & _ & D).
  assert (DR : forall d, In d ds -> ~ In d k -> forall u, In u av -> FailsBy (weigh p) (d :: k) (vr_about u)).
  { intros d I N u U. unfold pool in D. destruct (plain_due p av) eqn:P.
    - destruct (D d I N (plain u) (in_map plain av u U)) as (x & X & F). cbn [plain vr_about] in F. apply Exists_exists. exists x. split; [exact X|]. apply fitb_zero. destruct (eq_dim x DCoding) as [->|NX].
      + exfalso. unfold plain_due in P. destruct (ws_coding p) as [[|y l]|]; try discriminate P. apply andb_true_iff in P as [P _]. rewrite (plain_coding p _ (vr_about u)) in P. congruence.
      + unfold fitb in *. rewrite (weigh_plain p x _ NX) in F. exact F.
    - destruct (D d I N u U) as (x & X & F). apply Exists_exists. exists x. split; [exact X|]. apply fitb_zero. exact F. }
  destruct (strict && negb (forallb (fun d => if in_dec eq_dim d k then true else false) ds)) eqn:ST.
  - apply andb_true_iff in ST as [_ ST]. apply negb_true_iff in ST. assert (E : exists d, In d ds /\ ~ In d k).
    { destruct (Forall_Exists_dec (fun d => In d k) (fun d => in_dec eq_dim d k) ds) as [F|F]; [|apply Exists_exists in F as (d & I & N); exists d; auto]. exfalso.
      apply not_true_iff_false in ST. apply ST. apply forallb_forall. intros d I. rewrite Forall_forall in F. destruct (in_dec eq_dim d k) as [_|N]; [reflexivity|destruct (N (F d I))]. }
    destruct E as (d & I & N). intros u U. specialize (DR d I N u U). unfold FailsBy in *. apply Exists_exists in DR as (x & X & F). apply Exists_exists. exists x. split; [destruct X as [<-|X]; [exact I|exact (B0 x X)]|exact F].
  - destruct c as [|x r]. 1: { intros u U. exfalso. apply A'; [|reflexivity]. unfold pool. destruct (plain_due p av); destruct av; [destruct U|discriminate|destruct U|discriminate]. }
    pose proof (top_in (rank p) r x) as T. set (v := top (rank p) x r) in *. pose proof (A v T) as V. split; [|split].
    + unfold pool in V. destruct (plain_due p av); [apply in_map_iff in V as (u & <- & U); right; exists u; auto|left; exact V].
    + exists k. split; [exact B0|]. split; [|exact DR]. apply Forall_forall. intros d I. apply fitb_weigh. exact (C v d T I).
    + intros _ (NE & (y & l & W) & N). unfold pool in V. replace (plain_due p av) with true in V; [apply in_map_iff in V as (u & <- & U); reflexivity|]. symmetry. unfold plain_due. rewrite W. apply andb_true_iff. split.
      * destruct av as [|u0 av']; [destruct (NE eq_refl)|]. rewrite (plain_coding p _ (vr_about u0)). apply fitb_weigh. exact (proj1 (N u0 (or_introl eq_refl))).
      * apply forallb_forall. intros u U. apply negb_true_iff. unfold fitb. rewrite (proj2 (N u U)). reflexivity.
Qed.
(** It takes the best: nothing available that suits in every field has a
    greater rank than what is sent, if anything suits so. *)
Theorem choose_best strict rank ds p av v u : choose strict rank ds p av = Chosen v -> In u av -> (forall d, In d ds -> fitb p d (vr_about u) = true) ->
  plain_due p av = false -> rank p u <= rank p v /\ In v av /\ forall d, In d ds -> fitb p d (vr_about v) = true.
Proof.
  unfold choose, pool. intros H I F P. rewrite P in H. pose proof (sift_spec p ds av) as Q. destruct (sift p ds av) as [c k]. destruct Q as (A & _ & B0 & C & C' & D).
  assert (K : forall d, In d ds -> In d k). { intros d J. destruct (in_dec eq_dim d k) as [Y|N]; [exact Y|]. destruct (D d J N u I) as (x & X & E). rewrite F in E; [discriminate E|]. destruct X as [<-|X]; [exact J|exact (B0 x X)]. }
  destruct (strict && _); [discriminate H|]. destruct c as [|x r]; [discriminate H|]. injection H as <-. pose proof (top_in (rank p) r x) as T. split; [|split; [exact (A _ T)|]].
  - apply top_most. apply C'; [exact I|]. intros d J. exact (F d (B0 d J)).
  - intros d J. exact (C _ d T (K d J)).
Qed.
(** There is always something to send, unless the server is strict. *)
Theorem choose_sends rank ds p av : av <> [] -> exists v, choose false rank ds p av = Chosen v.
Proof.
  intros N. unfold choose. pose proof (sift_spec p ds (pool p av)) as Q. destruct (sift p ds (pool p av)) as [c k]. destruct Q as (_ & A' & _). cbn [andb]. destruct c as [|x r]; [|eexists; reflexivity].
  exfalso. apply A'; [|reflexivity]. unfold pool. destruct (plain_due p av); destruct av; try contradiction; discriminate.
Qed.

(** ** What the choice depends on (HF88)

    The fields of [ds], and nothing else in the request: this is the
    [HFVary.Basis] of the algorithm.  §12.5.5 asks that a Vary name the
    fields that might have had a part, so also those that were absent.
    Accept-Encoding has a part even in a server that does not list it in
    [ds], for the SHOULD about plain content. *)
Lemma sift_eq p p' ds : (forall d a, In d ds -> weigh p d a = weigh p' d a) -> forall c, sift p ds c = sift p' ds c.
Proof.
  induction ds as [|d ds IH]; intros H c; [reflexivity|]. cbn [sift]. assert (E : filter (fun v => fitb p d (vr_about v)) c = filter (fun v => fitb p' d (vr_about v)) c).
  { apply filter_ext. intros v. unfold fitb. rewrite (H d _ (or_introl eq_refl)). reflexivity. }
  assert (IH' : forall c', sift p ds c' = sift p' ds c') by (apply IH; intros x a I; apply H; right; exact I). rewrite E. destruct (filter (fun v => fitb p' d (vr_about v)) c); [exact (IH' c)|rewrite IH'; reflexivity].
Qed.
Definition SameWish (d : dim) (p p' : wishes) : Prop :=
  match d with DType => ws_type p = ws_type p' | DCharset => ws_charset p = ws_charset p' | DCoding => ws_coding p = ws_coding p' | DLanguage => ws_language p = ws_language p' end.
Lemma weigh_same d p p' a : SameWish d p p' -> weigh p d a = weigh p' d a.
Proof. destruct d; cbn; intros E; rewrite E; reflexivity. Qed.
(** Two requests that wish the same are answered alike, even if their
    fields are written differently: so much a cache may normalize
    (RFC 9111 §4.1). *)
Theorem choice_of_wishes strict rank ds p p' av : (forall d, In d (DCoding :: ds) -> SameWish d p p') -> (forall v, rank p v = rank p' v) -> choose strict rank ds p av = choose strict rank ds p' av.
Proof.
  intros H K. unfold choose, pool. assert (P : plain_due p av = plain_due p' av).
  { pose proof (H DCoding (or_introl eq_refl)) as E0. pose proof E0 as E. unfold plain_due. cbn in E. rewrite E. destruct (ws_coding p') as [[|x l]|]; try reflexivity. unfold fitb. rewrite (weigh_same DCoding p p' _ E0). f_equal.
    clear - E0. induction av as [|u av IH]; [reflexivity|]. cbn [forallb]. rewrite (weigh_same DCoding p p' _ E0), IH. reflexivity. }
  rewrite P, (sift_eq p p' ds) by (intros d a I; apply weigh_same, H; right; exact I). destruct (sift p' ds _) as [c k]. destruct (strict && _); [reflexivity|]. destruct c as [|x r]; [reflexivity|]. f_equal.
  revert x. induction r as [|y r IH]; intros x; [reflexivity|]. cbn [top]. rewrite !K. destruct (_ <? _); apply IH.
Qed.
Lemma by_weight_same ds p p' v : (forall d, In d ds -> SameWish d p p') -> by_weight ds p v = by_weight ds p' v.
Proof. induction ds as [|d ds IH]; intros H; [reflexivity|]. cbn. rewrite (weigh_same d p p' _ (H d (or_introl eq_refl))). f_equal. apply IH. intros x I. apply H. right. exact I. Qed.
Lemma trim_twice u : trim (trim u) = trim u.
Proof.
  assert (S1 : forall x b, is_sp_htab b = false -> ltrim (x ++ [b]) = ltrim x ++ [b]).
  { intros x b H. induction x as [|c x IH]; cbn [List.app ltrim]; [rewrite H; reflexivity|]. destruct (is_sp_htab c); [exact IH|reflexivity]. }
  assert (I : forall x, ltrim (ltrim x) = ltrim x). { induction x as [|b x IH]; [reflexivity|]. cbn [ltrim]. destruct (is_sp_htab b) eqn:E; [exact IH|]. cbn [ltrim]. rewrite E. reflexivity. }
  assert (H : ltrim u = [] \/ exists b w, ltrim u = b :: w /\ is_sp_htab b = false). { induction u as [|b u IH]; [left; reflexivity|]. cbn [ltrim]. destruct (is_sp_htab b) eqn:E; [exact IH|right; eauto]. }
  unfold trim. destruct H as [->|(b & w & -> & E)]; [reflexivity|]. assert (C : forall v, rtrim (b :: v) = b :: rtrim v) by (intros v; unfold rtrim; cbn [rev]; rewrite (S1 _ _ E), rev_app_distr; reflexivity).
  rewrite (C w). cbn [ltrim]. rewrite E, <- (C w). unfold rtrim. rewrite rev_involutive, I. reflexivity.
Qed.
Lemma trim_more l o : Blank o -> trim (l ++ o) = trim l.
Proof.
  intros B0. destruct (trim_parts l) as (o1 & o2 & B1 & B2 & E). rewrite E at 1. rewrite <- !app_assoc. apply trim_around; [exact (trim_twice l)|exact B1|]. apply Forall_app. split; assumption.
Qed.
Lemma qsplit_end sep o : Blank o -> is_sp_htab sep = false -> forall u q e, exists pre l, qsplit sep q e u = pre ++ [l] /\ qsplit sep q e (u ++ o) = pre ++ [l ++ o].
Proof.
  intros B0 SP0. induction u as [|b u IH]; intros q e.
  - exists [], []. split; [reflexivity|]. cbn [List.app]. revert q e. induction B0 as [|x o H _ IHo]; intros q e; [reflexivity|]. cbn [qsplit].
    assert (N1 : byte_eqb x sep = false) by (apply not_true_iff_false; intros X; apply byte_eqb_eq in X; congruence). assert (N2 : byte_eqb x BSL = false /\ byte_eqb x DQ = false) by (destruct x; try discriminate H; split; reflexivity).
    destruct N2 as [N2 N3]. rewrite N1, N2, N3. destruct q, e; rewrite IHo; reflexivity.
  - assert (C : forall q' e', exists pre l, cons_hd b (qsplit sep q' e' u) = pre ++ [l] /\ cons_hd b (qsplit sep q' e' (u ++ o)) = pre ++ [l ++ o]).
    { intros q' e'. destruct (IH q' e') as (pre & l & -> & ->). destruct pre as [|h pre]; [exists [], (b :: l); split; reflexivity|exists ((b :: h) :: pre), l; split; reflexivity]. }
    cbn [List.app qsplit]. destruct q; [destruct e; [apply C|]; destruct (byte_eqb b BSL); [apply C|]; destruct (byte_eqb b DQ); apply C|]. destruct (byte_eqb b sep); [|apply C].
    destruct (IH false false) as (pre & l & -> & ->). exists ([] :: pre), l. split; reflexivity.
Qed.
(** White space around a line is none of its members'. *)
Lemma elems_line w : list_elems [w] = list_elems [trim w].
Proof.
  unfold list_elems. cbn [flat_map]. rewrite !app_nil_r, !qsplit_comma. destruct (trim_parts w) as (o1 & o2 & B1 & B2 & E). set (u := trim w) in *. rewrite E.
  destruct (qsplit_end COMMA o2 B2 eq_refl u false false) as (pre & l & E1 & E2). rewrite (blank_whole COMMA eq_refl eq_refl o1 B1), E2, E1. f_equal.
  destruct pre as [|h pre]; cbn [List.app]; rewrite onto_cons; cbn [map].
  - f_equal. rewrite app_assoc, trim_more by exact B2. unfold trim. rewrite (Complete.ltrim_app_ws o1 l) by (apply forallb_forall; exact (proj1 (Forall_forall _ _) B1)). reflexivity.
  - rewrite !map_app. cbn [map]. rewrite (trim_more l o2 B2). f_equal. unfold trim. rewrite (Complete.ltrim_app_ws o1 h) by (apply forallb_forall; exact (proj1 (Forall_forall _ _) B1)). reflexivity.
Qed.
Lemma elems_trim vs vs' : map trim vs = map trim vs' -> list_elems vs = list_elems vs'.
Proof.
  assert (H : forall l, list_elems l = list_elems (map trim l)).
  { induction l as [|w l IH]; [reflexivity|]. cbn [map]. change (w :: l) with ([w] ++ l). change (trim w :: map trim l) with ([trim w] ++ map trim l). rewrite !elems_app, <- IH, <- elems_line. reflexivity. }
  intros E. rewrite (H vs), (H vs'), E. reflexivity.
Qed.
(** Two ways to write one wish: a weight, the case of a name.  This much
    a cache may know of the four fields. *)
Definition same_lines (d : dim) (v w : list bytes) : Prop := match d with DType => if_there read_accept v = if_there read_accept w | _ => if_there read_prefs v = if_there read_prefs w end.
Definition wish_eq : field_eq := fun n v w => exists d, n = dim_field d /\ same_lines d v w.
(** The equality of RFC 9111 for the fields defined here. *)
Definition choice_eq : field_eq := rfc_eq (std false) wish_eq.
Lemma agree_wishes ns fs fs' d : Agree choice_eq ns fs fs' -> In (dim_field d) ns -> SameWish d (wishes_of fs) (wishes_of fs').
Proof.
  intros A I. specialize (A _ I). assert (W : same_lines d (field_values (dim_field d) fs) (field_values (dim_field d) fs')).
  { revert A. generalize (field_values (dim_field d) fs) (field_values (dim_field d) fs'). intros v w A.
    assert (G : list_elems v = list_elems w -> (v = [] <-> w = []) -> same_lines d v w).
    { intros E N. assert (K : forall X (rd : bytes -> X), if_there (fun vs => map rd (list_elems vs)) v = if_there (fun vs => map rd (list_elems vs)) w).
      { intros X rd. destruct v, w; cbn [if_there]; [reflexivity|destruct N as [N _]; discriminate (N eq_refl)|destruct N as [_ N]; discriminate (N eq_refl)|rewrite E; reflexivity]. }
      destruct d; [exact (K _ accept_reads)|exact (K _ read_pref)|exact (K _ read_pref)|exact (K _ read_pref)]. }
    destruct A as [A|[(_ & N1 & N2 & E)|(e & E & S0)]].
    - apply G; [exact (elems_trim _ _ A)|]. unfold exact_eq in A. destruct v, w; try discriminate A; split; intros X; try discriminate X; reflexivity.
    - apply G; [exact E|]. tauto.
    - destruct d, e; try (vm_compute in E; discriminate E); exact S0. }
  destruct d; exact W.
Qed.
Definition fields_of_choice (ds : list dim) : list bytes := map dim_field (nodup eq_dim (DCoding :: ds)).
Theorem choice_basis same strict ds av : Basis same (fun q => choose strict (by_weight ds) ds (wishes_of (req_fields q)) av) choice_eq (fields_of_choice ds).
Proof.
  intros q q' _ A. assert (H : forall d, In d (DCoding :: ds) -> SameWish d (wishes_of (req_fields q)) (wishes_of (req_fields q'))).
  { intros d I. apply (agree_wishes _ _ _ d A). apply in_map, nodup_In. exact I. }
  apply choice_of_wishes; [exact H|]. intros v. apply by_weight_same. intros d I. apply H. right. exact I.
Qed.
End Judge.
(** *** A weight of 0 and one of 1 for the same type

    The two ranges are not ordered, so the type has both weights.  The
    server may send the representation or answer 406; each by a judge of
    its own, and no judge allows both. *)
Definition conflict_type : media := mkMedia (B "text") (B "html") [(B "a", B "1"); (B "b", B "2")].
Definition conflict_v : variant := mkVariant (mkAbout std_ci (Some conflict_type) [] (B "x") [] None None false) (B "x").
Definition conflict_p (l : bool) : wishes :=
  let a := (mkMedia (B "text") (B "html") [(B "a", B "1")], 0) in let b := (mkMedia (B "text") (B "html") [(B "b", B "2")], 1000) in mkWishes (Some (if l then [a; b] else [b; a])) None None None.
Example conflict_read : ws_type (wishes_of [(B "Accept", B "text/html;a=1;q=0, text/html;b=2;q=1")]) = ws_type (conflict_p true).
Proof. vm_compute. reflexivity. Qed.
Theorem two_verdicts R : MayFit R (conflict_p true) DType (vr_about conflict_v) /\ MayFail R (conflict_p true) DType (vr_about conflict_v).
Proof.
  assert (H : forall w, w = 0 \/ w = 1000 -> TypeWeight std_ci [(mkMedia (B "text") (B "html") [(B "a", B "1")], 0); (mkMedia (B "text") (B "html") [(B "b", B "2")], 1000)] conflict_type w).
  { intros w I. unfold TypeWeight. rewrite rated_iff. replace (ratings _ _ _) with [0; 1000] by (vm_compute; reflexivity). cbn. intuition. }
  split; [exists (Some 1000); split; [|discriminate]|]; cbn; eexists; (split; [reflexivity|]); apply H; auto.
Qed.
Theorem conflict_open R lv : RangesOk R -> Negotiates R lv [DType] (conflict_p true) [conflict_v] (Chosen conflict_v) /\ Negotiates R lv [DType] (conflict_p true) [conflict_v] NoneFits /\
  forall J, ~ (NegotiatesBy J lv [DType] (conflict_p true) [conflict_v] (Chosen conflict_v) /\ J DType (vr_about conflict_v) <> Some 0 /\ NegotiatesBy J lv [DType] (conflict_p true) [conflict_v] NoneFits).
Proof.
  intros K. split; [|split].
  - apply (any_that_suits R (weigh R (conflict_p false))); [|left; reflexivity|constructor; [vm_compute; discriminate|constructor]|intros (_ & (x & l & E) & _); discriminate E].
    destruct (weigh_judges R K (conflict_p false)) as [W X]. split; [|exact X]. intros d a. specialize (W d a). destruct d; try exact W. cbn in *. destruct (ab_type a) as [m|]; [|exact W]. destruct W as (w & E & W). exists w. split; [exact E|].
    revert W. unfold TypeWeight. apply rated_order. intros x. cbn. tauto.
  - exists (weigh R (conflict_p true)). split; [exact (weigh_judges R K _)|]. intros u [<-|[]]. left. vm_compute. reflexivity.
  - intros J (_ & N & F). specialize (F _ (or_introl eq_refl)). apply Exists_exists in F as (d & [<-|[]] & E). exact (N E).
Qed.
(** Lines may be combined on the way (§5.3): the wishes are the same. *)
Theorem wishes_combined d fs fs' : Combines d fs fs' -> (forall k, field_values (dim_field k) fs = [] <-> field_values (dim_field k) fs' = []) /\ wishes_of fs' = wishes_of fs.
Proof.
  intros C. assert (N : forall k, field_values k fs = [] <-> field_values k fs' = []).
  { induction C as [fs|n m a b l1 l2 l3 fs' N A E _ _ IH]; [reflexivity|]. intros k. rewrite <- IH, !fv_app, !fv_cons, !fv_app, fv_cons. unfold SameName in N. rewrite <- N. destruct (bytes_eqb (lower n) k); [|reflexivity].
    split; intros X; apply app_eq_nil in X as [_ X]; discriminate X. }
  split; [intros k; apply N|]. assert (G : forall X (rd : bytes -> X) k, if_there (fun vs => map rd (list_elems vs)) (field_values k fs') = if_there (fun vs => map rd (list_elems vs)) (field_values k fs)).
  { intros X rd k. pose proof (proj1 (combine_elems d fs fs' C k)) as E. specialize (N k). destruct (field_values k fs') as [|v l]; [rewrite (proj2 N eq_refl); reflexivity|]. destruct (field_values k fs) as [|v' l']; [discriminate (proj1 N eq_refl)|]. cbn [if_there]. rewrite E. reflexivity. }
  unfold wishes_of. f_equal; [exact (G _ accept_reads _)|exact (G _ read_pref _)|exact (G _ read_pref _)|exact (G _ read_pref _)].
Qed.
