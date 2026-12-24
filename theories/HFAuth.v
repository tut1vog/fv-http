(** * HF-II-D, the texts of authentication (HF76, HF79; RFC 9110 §11.1 to §11.6)

      challenge = credentials = auth-scheme [ 1*SP ( token68 / #auth-param ) ]

    A list of challenges has commas on two levels, and §11.6.1 says that
    this does no harm.  Here that is shown: a text has one reading.

    - [Group snd l es]: the list elements [es] are the challenges [l];
      [read_group] finds them ([group_reads], [group_one]);
    - [Challenges], [Credentials], [AuthInfo]: the values of
      WWW-Authenticate and Proxy-Authenticate, of Authorization and
      Proxy-Authorization, of the two Authentication-Info fields;
    - [chal_ok], [challenges_written]: what can be written, and one way;
    - [same_chal]: when two say the same.

    What a scheme and its parameters mean is defined by the scheme. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules HFContext HFUri HFResource HFVia HFSyntax HFField HFMedia.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** One element *)

(** token68 = 1*( ALPHA / DIGIT / "-" / "." / "_" / "~" / "+" / "/" ) *"=" *)
Definition char68 : rule := RAlts [ALPHA; DIGIT; RChar x2d; RChar x2e; RChar x5f; RChar x7e; RChar x2b; RChar x2f].
Definition token68 : rule := RSeq (RPlus char68) (RStar (RChar x3d)).
Inductive info := I68 (t : bytes) | IParams (l : list (bytes * bytes)).
Record chal := mkChal { ch_scheme : bytes; ch_info : info }.
Definition Spaces (s : bytes) : Prop := s <> [] /\ Forall (fun b => b = SP) s.
Definition s_realm : bytes := B "realm".
(** auth-param = token BWS "=" BWS ( token / quoted-string ).  A sender
    writes no bad white space, and a realm only as a quoted-string
    (§11.5). *)
Definition AuthParam (snd : bool) (nv : bytes * bytes) (w : bytes) : Prop :=
  BadParam (fst nv) (Datatypes.snd nv) w /\
  (snd = true -> Param (fst nv) (Datatypes.snd nv) w /\ (lower (fst nv) = s_realm -> exists x, Quoted (Datatypes.snd nv) x /\ w = fst nv ++ EQ :: x)).

(** The elements of a list of challenges.  A scheme alone may be followed
    by parameters when it is received, since the list of its parameters
    may begin with empty elements. *)
Inductive Group (snd : bool) : list chal -> list bytes -> Prop :=
| G_nil : Group snd [] []
| G_68 s sp t l es : matches token s -> Spaces sp -> matches token68 t -> Group snd l es -> Group snd (mkChal s (I68 t) :: l) ((s ++ sp ++ t) :: es)
| G_bare s ps qs l es : matches token s -> Forall2 (AuthParam snd) ps qs -> (snd = true -> ps = []) -> Group snd l es ->
    Group snd (mkChal s (IParams ps) :: l) (s :: qs ++ es)
| G_params s sp p q ps qs l es : matches token s -> Spaces sp -> AuthParam snd p q -> Forall2 (AuthParam snd) ps qs -> Group snd l es ->
    Group snd (mkChal s (IParams (p :: ps)) :: l) ((s ++ sp ++ q) :: qs ++ es).

(** *** Reading an element: by its first token and what stands after it *)
Definition is_tchar (b : byte) : bool := matchb tchar [b].
Inductive elem := EBare (s : bytes) | E68 (s t : bytes) | EFirst (s : bytes) (p : bytes * bytes) | EParam (p : bytes * bytes).
Definition read_elem (e : bytes) : elem :=
  let (s, r) := span is_tchar e in
  match ltrim r with
  | [] => EBare s
  | b :: _ => if byte_eqb b EQ then EParam (read_bad_param e)
              else if matchb token68 (ltrim r) then E68 s (ltrim r) else EFirst s (read_bad_param (ltrim r))
  end.
Fixpoint read_group (es : list bytes) : list (bytes * bytes) * list chal :=   (* parameters before the first scheme; the challenges *)
  match es with
  | [] => ([], [])
  | e :: es => let (ps, l) := read_group es in
      match read_elem e with
      | EBare s => ([], mkChal s (IParams ps) :: l)
      | E68 s t => ([], mkChal s (I68 t) :: l)
      | EFirst s p => ([], mkChal s (IParams (p :: ps)) :: l)
      | EParam p => (p :: ps, l)
      end
  end.

Lemma token_chars s : matches token s -> s <> [] /\ Forall (fun b => is_tchar b = true) s.
Proof. exact (plus_charclass tchar s eq_refl). Qed.
Lemma span_token s r : matches token s -> match r with [] => True | b :: _ => is_tchar b = false end -> span is_tchar (s ++ r) = (s, r).
Proof.
  intros M O. destruct (token_chars s M) as [_ F]. clear M. induction F as [|b s H _ IH].
  - cbn [List.app]. destruct r as [|b r]; [reflexivity|]. cbn [span]. rewrite O. reflexivity.
  - cbn [List.app span]. rewrite H, IH. reflexivity.
Qed.
Lemma spaces_blank sp : Spaces sp -> Blank sp /\ exists r, sp = SP :: r.
Proof. intros [N F]. split; [eapply Forall_impl; [|exact F]; intros b ->; reflexivity|]. destruct F as [|b r ->]; [congruence|eauto]. Qed.
Lemma elem_after s sp b x : matches token s -> Spaces sp -> is_sp_htab b = false -> span is_tchar (s ++ sp ++ b :: x) = (s, sp ++ b :: x) /\ ltrim (sp ++ b :: x) = b :: x.
Proof.
  intros M P N. destruct (spaces_blank sp P) as [BL (r & ->)]. split; [apply span_token; [exact M|reflexivity]|]. apply ltrim_blank; [exact BL|]. cbn [Starts]. unfold ink. rewrite N. reflexivity.
Qed.
(** token68 has "=" only at its end. *)
Lemma t68_shape t : matches token68 t -> t <> [] /\ (exists b r, t = b :: r /\ is_sp_htab b = false /\ byte_eqb b EQ = false) /\ exists a k, t = a ++ repeat EQ k /\ ~ In EQ a /\ Forall (fun b => byte_eqb b COMMA = false /\ byte_eqb b DQ = false /\ is_sp_htab b = false) t.
Proof.
  intros M. apply seq_inv in M as (a & z & -> & M & Z). destruct (plus_charclass char68 a eq_refl M) as [N F].
  assert (K : exists k, z = repeat EQ k).
  { clear -Z. remember (RStar (RChar x3d)) as r eqn:R. induction Z; try discriminate R; [exists 0; reflexivity|]. injection R as ->. destruct (IHZ2 eq_refl) as (k & ->). apply char_is in Z1. subst. exists (S k). reflexivity. }
  destruct K as (k & ->). assert (G : Forall (fun b => byte_eqb b EQ = false /\ byte_eqb b COMMA = false /\ byte_eqb b DQ = false /\ is_sp_htab b = false) a).
  { eapply Forall_impl; [|exact F]. intros b H. cbv beta in H. destruct b; vm_compute in H; first [discriminate H|repeat split]. }
  split; [destruct a; [congruence|discriminate]|]. split.
  - destruct a as [|b r]; [congruence|]. exists b, (r ++ repeat EQ k). split; [reflexivity|]. inversion G as [|? ? (G1 & _ & _ & G4) _]; auto.
  - exists a, k. split; [reflexivity|]. split.
    + intros I. rewrite Forall_forall in G. destruct (G _ I) as [X _]. discriminate X.
    + apply Forall_app. split; [eapply Forall_impl; [|exact G]; intros b (_ & H); exact H|]. clear. induction k as [|k IH]; [constructor|]. cbn [repeat]. constructor; [repeat split|exact IH].
Qed.
Lemma pvalue_solid sep v x : byte_eqb DQ sep = false -> (forall t, matches token t -> Solid sep t) -> PValue v x -> Solid sep x.
Proof. intros N T [[M _]|Q]; [exact (T x M)|exact (solid_quoted sep v x N Q)]. Qed.
Lemma pvalue_ends v x : PValue v x -> exists u y, x = u ++ [y] /\ y <> EQ.
Proof.
  intros [[M _]|(t & _ & ->)]; [|exists (DQ :: t), DQ; split; [reflexivity|discriminate]].
  destruct (token_chars x M) as [N F]. destruct (exists_last N) as (u & y & ->). exists u, y. split; [reflexivity|]. intros ->. apply Forall_app in F as [_ F]. inversion F as [|? ? H _]. vm_compute in H. discriminate H.
Qed.
(** So no auth-param is a token68. *)
Lemma param_not68 n v w : BadParam n v w -> matchb token68 w = false.
Proof.
  intros (_ & o1 & o2 & x & _ & _ & V & E). apply not_true_iff_false. intros M. apply matchb_spec in M. destruct (t68_shape w M) as (_ & _ & a & k & W & N & _).
  destruct (pvalue_ends v x V) as (u & y & -> & Y). destruct k as [|k].
  - cbn [repeat] in W. rewrite app_nil_r in W. subst a. apply N. rewrite E. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
  - rewrite W in E. replace (repeat EQ (S k)) with (repeat EQ k ++ [EQ]) in E by (clear; induction k as [|k IH]; [reflexivity|cbn [repeat List.app] in *; rewrite IH; reflexivity]).
    rewrite app_assoc in E. replace (n ++ o1 ++ EQ :: o2 ++ u ++ [y]) with ((n ++ o1 ++ EQ :: o2 ++ u) ++ [y]) in E by (rewrite <- !app_assoc; cbn [List.app]; rewrite <- !app_assoc; reflexivity).
    apply app_inj_tail in E as [_ E]. exact (Y (eq_sym E)).
Qed.
Lemma param_starts n v w : BadParam n v w -> exists b r, w = b :: r /\ is_sp_htab b = false /\ byte_eqb b EQ = false.
Proof.
  intros (N & o1 & o2 & x & _ & _ & _ & ->). destruct (token_chars n N) as [NE F]. destruct n as [|b n]; [congruence|]. exists b, (n ++ o1 ++ EQ :: o2 ++ x). split; [reflexivity|].
  inversion F as [|? ? H _]. destruct b; vm_compute in H; first [discriminate H|split; reflexivity].
Qed.
Lemma read_param_elem n v w : BadParam n v w -> read_elem w = EParam (n, v).
Proof.
  intros H. pose proof (proj1 (bad_white_space n v w H)) as R. destruct H as (N & o1 & o2 & x & B1 & _ & _ & ->). unfold read_elem.
  rewrite span_token; [|exact N|destruct B1 as [|b o1 Z _]; [reflexivity|destruct b; vm_compute in Z; first [discriminate Z|reflexivity]]].
  rewrite ltrim_blank by (exact B1 || reflexivity). change (byte_eqb EQ EQ) with true. cbv iota. rewrite R. reflexivity.
Qed.
Lemma read_bare s : matches token s -> read_elem s = EBare s.
Proof. intros M. unfold read_elem. rewrite <- (app_nil_r s) at 1. rewrite (span_token s [] M I). reflexivity. Qed.
Lemma read_68 s sp t : matches token s -> Spaces sp -> matches token68 t -> read_elem (s ++ sp ++ t) = E68 s t.
Proof.
  intros M P T. destruct (t68_shape t T) as (_ & (b & r & -> & B1 & B2) & _). unfold read_elem. destruct (elem_after s sp b r M P B1) as [-> ->]. rewrite B2. apply matchb_spec in T. rewrite T. reflexivity.
Qed.
Lemma read_first s sp n v w : matches token s -> Spaces sp -> BadParam n v w -> read_elem (s ++ sp ++ w) = EFirst s (n, v).
Proof.
  intros M P H. pose proof (param_not68 n v w H) as N. pose proof (proj1 (bad_white_space n v w H)) as R. destruct (param_starts n v w H) as (b & r & -> & B1 & B2).
  unfold read_elem. destruct (elem_after s sp b r M P B1) as [-> ->]. rewrite B2, N, R. reflexivity.
Qed.
Lemma read_params_group snd ps qs es : Forall2 (AuthParam snd) ps qs -> read_group (qs ++ es) = let (ps', l) := read_group es in (ps ++ ps', l).
Proof.
  induction 1 as [|[n v] q ps qs [H _] _ IH]; [cbn [List.app]; destruct (read_group es); reflexivity|]. cbn [List.app read_group]. rewrite IH. destruct (read_group es). rewrite (read_param_elem n v q H). reflexivity.
Qed.
(** The reader finds what was meant; so there is one meaning. *)
Theorem group_reads snd l es : Group snd l es -> read_group es = ([], l).
Proof.
  induction 1 as [|s sp t l es M P T _ IH|s ps qs l es M F _ _ IH|s sp [n v] q ps qs l es M P [H _] F _ IH]; [reflexivity|cbn [read_group]..].
  - rewrite IH, (read_68 s sp t M P T). reflexivity.
  - rewrite (read_params_group snd ps qs es F), IH, (read_bare s M), app_nil_r. reflexivity.
  - rewrite (read_params_group snd ps qs es F), IH, (read_first s sp n v q M P H), app_nil_r. reflexivity.
Qed.
Corollary group_one snd snd' l l' es : Group snd l es -> Group snd' l' es -> l = l'.
Proof. intros H H'. apply group_reads in H, H'. congruence. Qed.
Theorem group_app snd l l' es es' : Group snd l es -> Group snd l' es' -> Group snd (l ++ l') (es ++ es').
Proof. intros H H'. induction H; cbn [List.app]; rewrite <- ?app_assoc; [exact H'|constructor; assumption..]. Qed.
Lemma auth_received p w : AuthParam true p w -> AuthParam false p w.
Proof. intros [H _]. split; [exact H|discriminate]. Qed.
Theorem group_received l es : Group true l es -> Group false l es.
Proof.
  assert (G : forall ps qs, Forall2 (AuthParam true) ps qs -> Forall2 (AuthParam false) ps qs) by (induction 1; constructor; auto using auth_received).
  induction 1 as [| | |]; constructor; auto using auth_received; discriminate.
Qed.

(** ** The fields

    Each line is a list; the lines together are one (§5.3), as the
    general reader [Spec.list_elems] has them. *)
Definition Element (e : bytes) : Prop :=
  matches token e \/ (exists s sp t, matches token s /\ Spaces sp /\ matches token68 t /\ e = s ++ sp ++ t) \/
  (exists n v, BadParam n v e) \/ (exists s sp n v q, matches token s /\ Spaces sp /\ BadParam n v q /\ e = s ++ sp ++ q).
Lemma solid_bad n v w : BadParam n v w -> Solid COMMA w.
Proof.
  intros (N & o1 & o2 & x & B1 & B2 & V & ->). destruct (solid_token n N) as [[(b & u & En & E1) _ WN] _]. destruct (pvalue_solid COMMA v x eq_refl (fun t T => proj1 (solid_token t T)) V) as [_ (k & y & Ex & Y) WX]. split.
  - exists b, (u ++ o1 ++ EQ :: o2 ++ x). rewrite En. auto.
  - exists (n ++ o1 ++ EQ :: o2 ++ k), y. rewrite Ex, <- !app_assoc. cbn [List.app]. rewrite <- !app_assoc. auto.
  - apply whole_app; [exact WN|]. apply whole_app; [exact (blank_whole COMMA eq_refl eq_refl o1 B1)|]. change (EQ :: o2 ++ x) with ([EQ] ++ o2 ++ x). apply whole_app; [apply whole_plain; [reflexivity|repeat constructor]|].
    apply whole_app; [exact (blank_whole COMMA eq_refl eq_refl o2 B2)|exact WX].
Qed.
Lemma solid_after s sp q : matches token s -> Spaces sp -> Solid COMMA q -> Solid COMMA (s ++ sp ++ q).
Proof.
  intros M P [_ (k & y & Eq & Y) WQ]. destruct (solid_token s M) as [[(b & u & -> & E1) _ WS] _]. destruct (spaces_blank sp P) as [BL _]. split.
  - exists b, (u ++ sp ++ q). auto.
  - exists ((b :: u) ++ sp ++ k), y. rewrite Eq, <- !app_assoc. auto.
  - apply whole_app; [exact WS|]. apply whole_app; [exact (blank_whole COMMA eq_refl eq_refl sp BL)|exact WQ].
Qed.
Lemma solid_68 t : matches token68 t -> Solid COMMA t.
Proof.
  intros T. destruct (t68_shape t T) as (N & _ & a & k & _ & _ & F). destruct (ends_plain t N) as [A Z]; [eapply Forall_impl; [|exact F]; intros b H; apply H|].
  split; [exact A|exact Z|]. apply whole_plain; [reflexivity|]. eapply Forall_impl; [|exact F]. intros b H. split; apply H.
Qed.
Lemma solid_element e : Element e -> Solid COMMA e.
Proof.
  intros [M|[(s & sp & t & M & P & T & ->)|[(n & v & H)|(s & sp & n & v & q & M & P & H & ->)]]]; [exact (proj1 (solid_token e M))|exact (solid_after s sp t M P (solid_68 t T))|exact (solid_bad n v e H)|exact (solid_after s sp q M P (solid_bad n v q H))].
Qed.
Lemma params_elements snd ps qs : Forall2 (AuthParam snd) ps qs -> Forall Element qs.
Proof. induction 1 as [|[n v] q ps qs [H _] _ IH]; constructor; [right; right; left; eauto|exact IH]. Qed.
Lemma group_elements snd l es : Group snd l es -> Forall Element es.
Proof.
  induction 1 as [|s sp t l es M P T _ IH|s ps qs l es M F _ _ IH|s sp [n v] q ps qs l es M P [H _] F _ IH]; [constructor|..].
  - constructor; [right; left; exists s, sp, t; auto|exact IH].
  - constructor; [left; exact M|]. apply Forall_app. split; [exact (params_elements snd ps qs F)|exact IH].
  - constructor; [right; right; right; exists s, sp, n, v, q; auto|]. apply Forall_app. split; [exact (params_elements snd ps qs F)|exact IH].
Qed.
(** *** One line, and the field

    [LineOf]: a line that is a list of challenges by itself.  The value of
    a field is its lines together (§5.2), and only this value has to be a
    list of challenges: the parameters of a challenge may go on in the
    next line.  So a line of a field, [Members], is some elements, and
    [Challenges] looks at all of them. *)
Definition Members (snd : bool) (es : list bytes) (w : bytes) : Prop := if snd then Send COMMA Element es w else Recv COMMA Element es w.
Definition LineOf (snd : bool) (l : list chal) (w : bytes) : Prop := exists es, Group snd l es /\ Members snd es w.
(** §11.2: a sender gives each parameter name only once per challenge,
    without regard to case.  The rule speaks of challenges, not of
    credentials (HF-Q44). *)
Definition OnceEach (l : list (bytes * bytes)) : Prop := NoDup (map (fun nv => lower (fst nv)) l).
Definition Distinct (c : chal) : Prop := match ch_info c with I68 _ => True | IParams l => OnceEach l end.
(** Two lines, one of them blank, would make an empty member. *)
Definition NoGaps (vs : list bytes) : Prop := (exists v, vs = [v]) \/ Forall (fun v => v <> []) vs.
Definition Challenges (snd : bool) (l : list chal) (vs : list bytes) : Prop :=
  exists ess, Group snd l (concat ess) /\ Forall2 (Members snd) ess vs /\ (snd = true -> Forall Distinct l /\ NoGaps vs).
Definition read_challenges (vs : list bytes) : list chal := Datatypes.snd (read_group (list_elems vs)).
Lemma members_received snd es w : Members snd es w -> Members false es w.
Proof. destruct snd; [apply send_recv|auto]. Qed.
Lemma line_elems snd l w : LineOf snd l w -> exists es, Group snd l es /\ list_elems [w] = es.
Proof. intros (es & G & M). exists es. split; [exact G|]. apply (respaced Element es w solid_element (members_received snd es w M)). Qed.
Lemma members_elems snd ess vs : Forall2 (Members snd) ess vs -> list_elems vs = concat ess.
Proof.
  induction 1 as [|es w ess vs M _ IH]; [reflexivity|]. change (w :: vs) with ([w] ++ vs). rewrite HFField.elems_app, IH. cbn [concat]. f_equal.
  apply (respaced Element es w solid_element (members_received snd es w M)).
Qed.
Theorem challenges_read snd l vs : Challenges snd l vs -> read_challenges vs = l.
Proof. intros (ess & G & M & _). unfold read_challenges. rewrite (members_elems snd ess vs M), (group_reads snd l _ G). reflexivity. Qed.
Corollary challenges_one snd snd' l l' vs : Challenges snd l vs -> Challenges snd' l' vs -> l = l'.
Proof. intros H H'. apply challenges_read in H, H'. congruence. Qed.
Theorem challenges_received l vs : Challenges true l vs -> Challenges false l vs.
Proof.
  intros (ess & G & M & _). exists ess. split; [exact (group_received l _ G)|]. split; [|discriminate]. clear G. induction M as [|es w ess vs H _ IH]; constructor; [exact (members_received true es w H)|exact IH].
Qed.
Lemma no_challenges snd : Challenges snd [] [].
Proof. exists []. split; [constructor|]. split; [constructor|]. intros _. split; [constructor|right; constructor]. Qed.
(** Lines that are lists by themselves are the usual case. *)
Theorem challenges_lines snd ls vs : Forall2 (LineOf snd) ls vs -> (snd = true -> Forall Distinct (concat ls) /\ NoGaps vs) -> Challenges snd (concat ls) vs.
Proof.
  intros F D. assert (H : exists ess, Group snd (concat ls) (concat ess) /\ Forall2 (Members snd) ess vs).
  { clear D. induction F as [|l w ls vs (es & G & M) _ (ess & G' & M')]; [exists []; split; constructor|]. exists (es :: ess). split; [exact (group_app snd l _ es _ G G')|constructor; assumption]. }
  destruct H as (ess & G & M). exists ess. auto.
Qed.
(** What a recipient accepts depends on the members alone, not on where
    the lines end. *)
Theorem challenges_iff l vs : Forall (fun v => trim v = v) vs -> (Challenges false l vs <-> Group false l (list_elems vs)).
Proof.
  intros T. split; [intros (ess & G & M & _); rewrite (members_elems false ess vs M); exact G|]. intros G.
  assert (H : Forall Element (list_elems vs) -> exists ess, concat ess = list_elems vs /\ Forall2 (Members false) ess vs).
  { clear G. induction T as [|v vs Tv _ IH]; [exists []; split; constructor|]. change (v :: vs) with ([v] ++ vs). rewrite HFField.elems_app. intros F. apply Forall_app in F as [F1 F2]. destruct (IH F2) as (ess & E & M).
    exists (list_elems [v] :: ess). split; [cbn [concat]; rewrite E; reflexivity|]. constructor; [|exact M]. apply (recv_iff COMMA Element solid_element eq_refl eq_refl _ v Tv). split; [|exact F1].
    unfold list_elems. cbn [flat_map]. rewrite app_nil_r, qsplit_comma. reflexivity. }
  destruct (H (group_elements false l _ G)) as (ess & E & M). exists ess. rewrite E. split; [exact G|split; [exact M|discriminate]].
Qed.
(** So combining lines, or taking them apart at a comma, keeps a legal
    field legal, with the same meaning. *)
Theorem challenges_combined l l1 a b l2 : HFField.Closed a -> trim (a ++ [COMMA; SP] ++ b) = a ++ [COMMA; SP] ++ b -> Forall (fun v => trim v = v) (l1 ++ a :: b :: l2) ->
  (Challenges false l (l1 ++ (a ++ [COMMA; SP] ++ b) :: l2) <-> Challenges false l (l1 ++ a :: b :: l2)).
Proof.
  intros C T F. rewrite (challenges_iff l _ F). apply Forall_app in F as [F1 F2]. inversion F2 as [|? ? _ F3]; subst. inversion F3 as [|? ? _ F4]; subst.
  rewrite challenges_iff by (apply Forall_app; split; [exact F1|constructor; [exact T|exact F4]]). change ((a ++ [COMMA; SP] ++ b) :: l2) with ([a ++ [COMMA; SP] ++ b] ++ l2). change (a :: b :: l2) with ([a; b] ++ l2).
  rewrite !HFField.elems_app, (HFField.elems_join a b C). reflexivity.
Qed.

(** *** The grammar as it is written

    [ChalText]: the rule at the head of this file, with a list inside; in
    a list of challenges the two kinds of comma mix, and §11.6.1 calls
    the ambiguity harmless.  Every such text is a [LineOf], so it has a
    reading, and that is the only one ([nested_read]), and a field whose
    lines together are such a text is accepted ([field_received]).

    [LineOf false] and [Challenges false] accept more: "a, x=1", where the
    rule wants a space after the scheme.  That is a policy of recipients,
    not the grammar of the RFC ([strict_less], HF-Q42). *)
Inductive ChalText : chal -> bytes -> Prop :=
| CT_bare s : matches token s -> ChalText (mkChal s (IParams [])) s
| CT_68 s sp t : matches token s -> Spaces sp -> matches token68 t -> ChalText (mkChal s (I68 t)) (s ++ sp ++ t)
| CT_params s sp ps qs w : matches token s -> Spaces sp -> Forall2 (AuthParam false) ps qs -> Recv COMMA (fun q => exists p, AuthParam false p q) qs w -> ChalText (mkChal s (IParams ps)) (s ++ sp ++ w).
Definition Nested (l : list chal) (w : bytes) : Prop := exists xs, Forall2 ChalText l xs /\ Recv COMMA (fun x => exists c, ChalText c x) xs w.
Local Abbreviation cut_c := (qsplit COMMA false false).
(** [x] brings the elements [es], whatever comes after the next comma. *)
Definition Brings (es : list bytes) (x : bytes) : Prop :=
  forall u h t, cut_c u = h :: t -> Blank h -> exists h' t', cut_c (x ++ u) = h' :: t' /\ forall o, Blank o -> pieces ((o ++ h') :: t') = es ++ pieces t.
Lemma tail_brings (E : bytes -> Prop) (f : bytes -> list bytes) l w : (forall e, E e -> Brings (f e) e) -> Tail COMMA E l w ->
  forall u h t, cut_c u = h :: t -> Blank h -> exists h' t', cut_c (w ++ u) = h' :: t' /\ Blank h' /\ pieces t' = flat_map f l ++ pieces t.
Proof.
  intros H T. induction T as [|o1 o2 l w B1 B2 _ IH|o1 o2 e l w B1 B2 X _ IH]; intros u h t C B.
  - exists h, t. auto.
  - destruct (IH u h t C B) as (h' & t' & C' & B' & P). exists o1, ((o2 ++ h') :: t'). split; [|split; [exact B1|]].
    + rewrite <- app_assoc. cbn [List.app]. rewrite <- app_assoc. rewrite (blank_whole COMMA eq_refl eq_refl o1 B1), sep_split, (blank_whole COMMA eq_refl eq_refl o2 B2), C', !onto_cons, app_nil_r. reflexivity.
    + rewrite pieces_blank by (apply Forall_app; auto). exact P.
  - destruct (IH u h t C B) as (h' & t' & C' & B' & P). destruct (H e X (w ++ u) h' t' C' B') as (h2 & t2 & C2 & P2). exists o1, ((o2 ++ h2) :: t2). split; [|split; [exact B1|]].
    + rewrite <- app_assoc. cbn [List.app]. rewrite <- !app_assoc. rewrite (blank_whole COMMA eq_refl eq_refl o1 B1), sep_split, (blank_whole COMMA eq_refl eq_refl o2 B2), C2, !onto_cons, app_nil_r. reflexivity.
    + rewrite (P2 o2 B2), P. cbn [flat_map]. apply app_assoc.
Qed.
Lemma solid_piece e o h t : Solid COMMA e -> Blank o -> Blank h -> pieces ((o ++ e ++ h) :: t) = e :: pieces t.
Proof. intros S1 B1 B2. unfold pieces. cbn [map filter]. rewrite (trim_solid COMMA e o h S1 B1 B2), (solid_ne COMMA e S1). reflexivity. Qed.
Lemma solid_brings e : Solid COMMA e -> Brings [e] e.
Proof. intros S1 u h t C B. exists (e ++ h), t. split; [rewrite (so_whole _ _ S1), C, onto_cons; reflexivity|]. intros o O. exact (solid_piece e o h t S1 O B). Qed.
Lemma chal_brings c x : ChalText c x -> exists es, Group false [c] es /\ Brings es x.
Proof.
  intros [s M|s sp t M P T|s sp ps qs w M P F R].
  - exists [s]. split; [exact (G_bare false s [] [] [] [] M (Forall2_nil _) (fun _ => eq_refl) (G_nil _))|]. apply solid_brings. exact (proj1 (solid_token s M)).
  - exists [s ++ sp ++ t]. split; [exact (G_68 false s sp t [] [] M P T (G_nil _))|]. apply solid_brings. exact (solid_after s sp t M P (solid_68 t T)).
  - destruct (spaces_blank sp P) as [BL _]. pose proof (proj1 (solid_token s M)) as SS.
    assert (EB : forall e, (exists p, AuthParam false p e) -> Brings [e] e) by (intros e ([n v] & H & _); exact (solid_brings e (solid_bad n v e H))).
    assert (ID : forall l : list bytes, flat_map (fun e => [e]) l = l) by (induction l as [|a l IH]; [reflexivity|cbn; rewrite IH; reflexivity]).
    destruct R as [qs w T|q qs w Q T].
    + exists (s :: qs). split; [pose proof (G_bare false s ps qs [] [] M F ltac:(discriminate) (G_nil _)) as G; rewrite app_nil_r in G; exact G|].
      intros u h t C B. destruct (tail_brings _ (fun e => [e]) qs w EB T u h t C B) as (h' & t' & C' & B' & PT). exists (s ++ sp ++ h'), t'. split.
      * rewrite <- !app_assoc. rewrite (so_whole _ _ SS), (blank_whole COMMA eq_refl eq_refl sp BL), C', !onto_cons. reflexivity.
      * intros o O. rewrite (solid_piece s o (sp ++ h') t' SS O) by (apply Forall_app; auto). rewrite PT, ID. reflexivity.
    + inversion F as [|p ? ps' ? Hp F']; subst. exists ((s ++ sp ++ q) :: qs). split; [pose proof (G_params false s sp p q ps' qs [] [] M P Hp F' (G_nil _)) as G; rewrite app_nil_r in G; exact G|].
      destruct p as [n v]. pose proof (solid_after s sp q M P (solid_bad n v q (proj1 Hp))) as SQ.
      intros u h t C B. destruct (tail_brings _ (fun e => [e]) qs w EB T u h t C B) as (h' & t' & C' & B' & PT). exists ((s ++ sp ++ q) ++ h'), t'. split.
      * replace ((s ++ sp ++ q ++ w) ++ u) with ((s ++ sp ++ q) ++ w ++ u) by (rewrite <- !app_assoc; reflexivity). rewrite (so_whole _ _ SQ), C', onto_cons. reflexivity.
      * intros o O. rewrite (solid_piece _ o h' t' SQ O B'), PT, ID. reflexivity.
Qed.
Theorem nested_line l w : Nested l w -> trim w = w -> LineOf false l w.
Proof.
  intros (xs & F & R) T.
  assert (K : forall l xs w, Forall2 ChalText l xs -> Tail COMMA (fun x => exists c, ChalText c x) xs w -> exists h t es, cut_c w = h :: t /\ Blank h /\ pieces t = es /\ Group false l es).
  { clear. intros l xs w F T. revert l F. induction T as [|o1 o2 xs w B1 B2 _ IH|o1 o2 x xs w B1 B2 _ _ IH]; intros l F.
    - inversion F; subst. exists [], [], []. repeat split; constructor.
    - destruct (IH l F) as (h & t & es & C & B & P & G). exists o1, ((o2 ++ h) :: t), es. split; [rewrite (blank_whole COMMA eq_refl eq_refl o1 B1), sep_split, (blank_whole COMMA eq_refl eq_refl o2 B2), C, !onto_cons, app_nil_r; reflexivity|].
      split; [exact B1|]. split; [rewrite pieces_blank by (apply Forall_app; auto); exact P|exact G].
    - inversion F as [|c ? l' ? X F']; subst. destruct (IH l' F') as (h & t & es & C & B & P & G). destruct (chal_brings c x X) as (e1 & G1 & BR). destruct (BR w h t C B) as (h2 & t2 & C2 & P2).
      exists o1, ((o2 ++ h2) :: t2), (e1 ++ es). split; [rewrite (blank_whole COMMA eq_refl eq_refl o1 B1), sep_split, (blank_whole COMMA eq_refl eq_refl o2 B2), C2, !onto_cons, app_nil_r; reflexivity|].
      split; [exact B1|]. split; [rewrite (P2 o2 B2), P; reflexivity|exact (group_app false [c] l' e1 es G1 G)]. }
  assert (E : exists es, pieces (cut_c w) = es /\ Group false l es).
  { destruct R as [xs w TL|x xs w _ TL].
    - destruct (K l xs w F TL) as (h & t & es & C & B & P & G). exists es. split; [rewrite C, pieces_blank by exact B; exact P|exact G].
    - inversion F as [|c ? l' ? X F']; subst. destruct (K l' xs w F' TL) as (h & t & es & C & B & P & G). destruct (chal_brings c x X) as (e1 & G1 & BR). destruct (BR w h t C B) as (h2 & t2 & C2 & P2).
      exists (e1 ++ es). split; [rewrite C2; rewrite <- P; exact (P2 [] (Forall_nil _))|exact (group_app false [c] l' e1 es G1 G)]. }
  destruct E as (es & P & G). exists es. split; [exact G|]. apply (recv_iff COMMA Element solid_element eq_refl eq_refl es w T). split; [exact P|exact (group_elements false l es G)].
Qed.
Lemma line_field l w : LineOf false l w -> Challenges false l [w].
Proof. intros L. rewrite <- (app_nil_r l). apply (challenges_lines false [l] [w]); [constructor; [exact L|constructor]|discriminate]. Qed.
Corollary nested_read l w : Nested l w -> trim w = w -> read_challenges [w] = l.
Proof. intros N T. exact (challenges_read false l [w] (line_field l w (nested_line l w N T))). Qed.
Lemma join_elems vs : Forall HFField.Closed vs -> list_elems [join_list vs] = list_elems vs.
Proof.
  induction 1 as [|a l A _ IH]; [reflexivity|]. destruct l as [|b l]; [reflexivity|]. change (join_list (a :: b :: l)) with (a ++ [COMMA; SP] ++ join_list (b :: l)).
  rewrite (HFField.elems_join _ _ A). change (a :: b :: l) with ([a] ++ (b :: l)). change [a; join_list (b :: l)] with ([a] ++ [join_list (b :: l)]). rewrite !HFField.elems_app, IH. reflexivity.
Qed.
(** The rule applied to the field value, the lines together. *)
Definition StrictField (l : list chal) (vs : list bytes) : Prop := Nested l (join_list vs).
Theorem field_received l vs : StrictField l vs -> trim (join_list vs) = join_list vs -> Forall HFField.Closed vs -> Forall (fun v => trim v = v) vs ->
  Challenges false l vs /\ read_challenges vs = l.
Proof.
  intros N T C F. assert (H : Challenges false l vs).
  { apply (challenges_iff l vs F). rewrite <- (join_elems vs C). apply (challenges_iff l [join_list vs]); [constructor; [exact T|constructor]|exact (line_field l _ (nested_line l _ N T))]. }
  split; [exact H|exact (challenges_read false l vs H)].
Qed.
(** Credentials: one value, one scheme (§11.4). *)
Definition Creds (snd : bool) (c : chal) (w : bytes) : Prop := LineOf snd [c] w.
Definition read_creds (vs : list bytes) : option chal :=
  match vs with [w] => match read_group (list_elems [w]) with ([], [c]) => Some c | _ => None end | _ => None end.
Theorem creds_read snd c w : Creds snd c w -> read_creds [w] = Some c.
Proof. intros H. destruct (line_elems snd [c] w H) as (es & G & E). unfold read_creds. rewrite E, (group_reads snd _ _ G). reflexivity. Qed.
Corollary creds_one snd snd' c c' w : Creds snd c w -> Creds snd' c' w -> c = c'.
Proof. intros H H'. apply creds_read in H, H'. congruence. Qed.

(** Authentication-Info and Proxy-Authentication-Info: #auth-param
    (§11.6.3, §11.7.3). *)
Definition AuthInfo (snd : bool) (l : list (bytes * bytes)) (w : bytes) : Prop :=
  exists qs, Forall2 (AuthParam snd) l qs /\ (if snd then Send COMMA Element qs w else Recv COMMA Element qs w).
Definition read_info (vs : list bytes) : list (bytes * bytes) := map read_bad_param (list_elems vs).
Lemma info_elems snd l w : AuthInfo snd l w -> exists qs, Forall2 (AuthParam snd) l qs /\ list_elems [w] = qs.
Proof.
  intros (qs & F & R). exists qs. split; [exact F|]. assert (R' : Recv COMMA Element qs w) by (destruct snd; [apply send_recv; exact R|exact R]). apply (respaced Element qs w solid_element R').
Qed.
(** The lines of one section are one list (§5.2). *)
Definition InfoLines (snd : bool) (l : list (bytes * bytes)) (vs : list bytes) : Prop :=
  exists ls, concat ls = l /\ Forall2 (AuthInfo snd) ls vs /\ (snd = true -> NoGaps vs).
Theorem info_lines_read snd l vs : InfoLines snd l vs -> read_info vs = l.
Proof.
  intros (ls & <- & F & _). unfold read_info. induction F as [|l w ls vs I _ IH]; [reflexivity|]. change (w :: vs) with ([w] ++ vs). rewrite HFField.elems_app, map_app, IH. cbn [concat]. f_equal.
  destruct (info_elems snd l w I) as (qs & G & E). rewrite E. clear -G. induction G as [|[n v] q l qs [H _] _ IG]; [reflexivity|]. cbn [map]. rewrite (proj1 (bad_white_space _ _ _ H)), IG. reflexivity.
Qed.
Corollary info_read snd l w : AuthInfo snd l w -> read_info [w] = l.
Proof. intros I. apply (info_lines_read snd). exists [l]. split; [cbn; apply app_nil_r|]. split; [constructor; [exact I|constructor]|intros _; left; eexists; reflexivity]. Qed.
(** Read in one line or in several, it is the same. *)
Theorem info_combined vs : Forall HFField.Closed vs -> read_info [join_list vs] = read_info vs.
Proof. intros C. unfold read_info. rewrite (join_elems vs C). reflexivity. Qed.

(** ** Writing *)
Definition param_ok (nv : bytes * bytes) : Prop := matches token (fst nv) /\ Quotable (snd nv).
Definition info_ok (i : info) : Prop := match i with I68 t => matches token68 t | IParams l => Forall param_ok l /\ OnceEach l end.
Definition chal_ok (c : chal) : Prop := matches token (ch_scheme c) /\ info_ok (ch_info c).
Definition param_text (nv : bytes * bytes) : bytes := fst nv ++ EQ :: (if bytes_eqb (lower (fst nv)) s_realm then quote_string (snd nv) else value_text (snd nv)).
Definition chal_elems (c : chal) : list bytes :=
  match ch_info c with
  | I68 t => [ch_scheme c ++ [SP] ++ t]
  | IParams [] => [ch_scheme c]
  | IParams (p :: ps) => (ch_scheme c ++ [SP] ++ param_text p) :: map param_text ps
  end.
Definition chal_text (l : list chal) : bytes := join_list (flat_map chal_elems l).
Lemma param_bad n v w : Param n v w -> BadParam n v w.
Proof. intros (N & x & V & ->). split; [exact N|]. exists [], [], x. repeat split; [constructor|constructor|exact V]. Qed.
Lemma param_written nv : param_ok nv -> AuthParam true nv (param_text nv).
Proof.
  destruct nv as [n v]. intros [N Q]. cbn [fst snd] in *. pose proof (quote_string_ok v Q) as K.
  assert (P : Param n v (param_text (n, v))).
  { split; [exact N|]. unfold param_text. cbn [fst snd]. destruct (bytes_eqb _ _); [exists (quote_string v); split; [right; exact K|reflexivity]|]. exists (value_text v). split; [|reflexivity]. unfold value_text. destruct (matchb token v) eqn:M; [left; split; [apply matchb_spec; exact M|reflexivity]|right; exact K]. }
  split; [exact (param_bad _ _ _ P)|]. intros _. split; [exact P|]. cbn [fst snd]. intros R. exists (quote_string v). split; [exact K|]. unfold param_text. cbn [fst snd]. rewrite R, (proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity.
Qed.
Lemma params_written l : Forall param_ok l -> Forall2 (AuthParam true) l (map param_text l).
Proof. induction 1; constructor; auto using param_written. Qed.
Lemma one_space : Spaces [SP].
Proof. split; [discriminate|repeat constructor]. Qed.
Lemma chals_written l : Forall chal_ok l -> Group true l (flat_map chal_elems l).
Proof.
  induction 1 as [|[s [t|[|p ps]]] l [M K] _ IH]; [constructor|..]; cbn [flat_map chal_elems ch_scheme ch_info List.app] in *.
  - exact (G_68 true s [SP] t l _ M one_space K IH).
  - exact (G_bare true s [] [] l _ M (Forall2_nil _) (fun _ => eq_refl) IH).
  - destruct K as [K _]. inversion K as [|? ? P PS]; subst. exact (G_params true s [SP] p _ ps _ l _ M one_space (param_written p P) (params_written ps PS) IH).
Qed.
Theorem challenges_written l : Forall chal_ok l -> LineOf true l (chal_text l) /\ Challenges true l [chal_text l] /\ read_challenges [chal_text l] = l.
Proof.
  intros F. pose proof (chals_written l F) as G. assert (L : LineOf true l (chal_text l)) by (exists (flat_map chal_elems l); split; [exact G|apply join_sends; exact (group_elements true l _ G)]).
  assert (C : Challenges true l [chal_text l]).
  { rewrite <- (app_nil_r l) at 1. apply (challenges_lines true [l] [chal_text l]); [constructor; [exact L|constructor]|]. intros _. split; [|left; eexists; reflexivity]. cbn [concat]. rewrite app_nil_r. clear G L. induction F as [|[s i] l [_ H] _ IH]; constructor; [|exact IH]. destruct i as [t|ps]; [exact I|exact (proj2 H)]. }
  split; [exact L|]. split; [exact C|exact (challenges_read true l _ C)].
Qed.
(** The parameters of the first challenge go on in the second line, which
    is no list of challenges by itself. *)
Definition over_lines : list bytes := [B "Example realm=""docs"""; B "version=1"].
Definition over_chal : list chal := [mkChal (B "Example") (IParams [(B "realm", B "docs"); (B "version", B "1")])].
Theorem parameters_go_on : StrictField over_chal over_lines /\ Challenges true over_chal over_lines /\ Challenges false over_chal over_lines /\
  read_challenges over_lines = over_chal /\ read_challenges [join_list over_lines] = over_chal /\ forall snd l, ~ LineOf snd l (B "version=1").
Proof.
  assert (N : matches token (B "Example")) by (apply matchb_spec; vm_compute; reflexivity).
  assert (QT : forall v, forallb (fun b => matchb pair_char [b]) v = true -> Quotable v) by (intros v H; apply Forall_forall; intros b I; rewrite forallb_forall in H; apply matchb_spec; exact (H b I)).
  assert (P1 : AuthParam true (B "realm", B "docs") (B "realm=""docs""")) by (apply (param_written (B "realm", B "docs")); split; [apply matchb_spec; vm_compute; reflexivity|apply QT; vm_compute; reflexivity]).
  assert (P2 : AuthParam true (B "version", B "1") (B "version=1")) by (apply (param_written (B "version", B "1")); split; [apply matchb_spec; vm_compute; reflexivity|apply QT; vm_compute; reflexivity]).
  assert (S1 : Spaces [SP]) by (split; [discriminate|repeat constructor]).
  assert (G : Group true over_chal ((B "Example" ++ [SP] ++ B "realm=""docs""") :: [B "version=1"] ++ [])) by (apply G_params; [exact N|exact S1|exact P1|constructor; [exact P2|constructor]|constructor]).
  assert (C : Challenges true over_chal over_lines).
  { exists [[B "Example realm=""docs"""]; [B "version=1"]]. split; [exact G|]. pose proof (group_elements true _ _ G) as F. inversion F as [|? ? F1 F2]; subst. inversion F2 as [|? ? F3 _]; subst. split.
    - constructor; [pose proof (S_some COMMA Element _ [] [] F1 (M_nil _ _)) as R; rewrite app_nil_r in R; exact R|]. constructor; [pose proof (S_some COMMA Element _ [] [] F3 (M_nil _ _)) as R; rewrite app_nil_r in R; exact R|constructor].
    - intros _. split; [|right; repeat constructor; discriminate]. constructor; [|constructor]. cbn. constructor; [intros [H|[]]; discriminate H|]. constructor; [intros []|constructor]. }
  split.
  { exists [B "Example realm=""docs"", version=1"]. split; [constructor; [|constructor]|].
    - refine (CT_params (B "Example") [SP] _ [B "realm=""docs"""; B "version=1"] (B "realm=""docs"", version=1") N S1 _ _); [constructor; [exact (auth_received _ _ P1)|constructor; [exact (auth_received _ _ P2)|constructor]]|].
      apply (R_first COMMA _ (B "realm=""docs""") [B "version=1"] (B ", version=1")); [exists (B "realm", B "docs"); exact (auth_received _ _ P1)|].
      apply (T_elem COMMA _ [] [SP] (B "version=1") [] []); [constructor|repeat constructor|exists (B "version", B "1"); exact (auth_received _ _ P2)|constructor].
    - pose proof (R_first COMMA (fun x => exists c, ChalText c x) (B "Example realm=""docs"", version=1") [] []) as R. rewrite app_nil_r in R. apply R; [|constructor]. eexists.
      refine (CT_params (B "Example") [SP] _ [B "realm=""docs"""; B "version=1"] (B "realm=""docs"", version=1") N S1 (Forall2_cons _ _ (auth_received _ _ P1) (Forall2_cons _ _ (auth_received _ _ P2) (Forall2_nil _))) _).
      apply (R_first COMMA _ (B "realm=""docs""") [B "version=1"] (B ", version=1")); [exists (B "realm", B "docs"); exact (auth_received _ _ P1)|].
      apply (T_elem COMMA _ [] [SP] (B "version=1") [] []); [constructor|repeat constructor|exists (B "version", B "1"); exact (auth_received _ _ P2)|constructor]. }
  split; [exact C|]. split; [exact (challenges_received _ _ C)|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros snd l (es & H & M). assert (E : list_elems [B "version=1"] = es) by (apply (respaced Element es _ solid_element (members_received snd es _ M))).
  assert (E' : es = [B "version=1"]) by (rewrite <- E; vm_compute; reflexivity). subst es. apply group_reads in H. vm_compute in H. discriminate H.
Qed.
Lemma tail_head (E : bytes -> Prop) l w : Tail COMMA E l w -> w = [] \/ exists b r, w = b :: r /\ (is_sp_htab b = true \/ b = COMMA).
Proof.
  assert (H : forall o u, Blank o -> exists b r, o ++ COMMA :: u = b :: r /\ (is_sp_htab b = true \/ b = COMMA)) by (intros o u [|b r Y _]; [exists COMMA, u; auto|exists b, (r ++ COMMA :: u); auto]).
  intros [|o1 o2 k v B1 _ _|o1 o2 e k v B1 _ _ _]; [left; reflexivity|right; apply H; exact B1|right; apply H; exact B1].
Qed.
(** The two grammars differ: here is a line that recipients of this
    development accept, and the RFC's rule does not give. *)
Definition loose_line : bytes := B "Basic, realm=""x""".
Theorem strict_less : LineOf false [mkChal (B "Basic") (IParams [(s_realm, B "x")])] loose_line /\ forall l, ~ Nested l loose_line.
Proof.
  split.
  - assert (N : matches token (B "Basic")) by (apply matchb_spec; vm_compute; reflexivity).
    assert (P : AuthParam false (s_realm, B "x") (B "realm=""x""")).
    { apply auth_received, (param_written (s_realm, B "x")). split; [apply matchb_spec; vm_compute; reflexivity|constructor; [apply matchb_spec; vm_compute; reflexivity|constructor]]. }
    pose proof (G_bare false (B "Basic") [(s_realm, B "x")] [B "realm=""x"""] [] [] N (Forall2_cons _ _ P (Forall2_nil _)) ltac:(discriminate) (G_nil _)) as G. eexists. split; [exact G|].
    pose proof (group_elements false _ _ G) as F. inversion F as [|? ? F1 F2]; subst. inversion F2 as [|? ? F3 _]; subst.
    apply (R_first COMMA Element (B "Basic") _ (B ", realm=""x""") F1). apply (T_elem COMMA Element [] [SP] (B "realm=""x""") [] []); [constructor|repeat constructor|exact F3|constructor].
  - intros l N. pose proof (nested_read l loose_line N ltac:(vm_compute; reflexivity)) as R. assert (R' : l = [mkChal (B "Basic") (IParams [(s_realm, B "x")])]) by (rewrite <- R; vm_compute; reflexivity). clear R. subst l.
    destruct N as (xs & F & R). inversion F as [|c x ? ? X F']; subst. inversion F'; subst. inversion X as [|s sp t|s sp ps qs w M P FP RP]; subst.
    remember loose_line as z eqn:Z. inversion R as [k w0 T|e k w0 H T]; subst.
    + destruct (tail_head _ _ _ T) as [Y|(b & r & Y & Z)]; [discriminate Y|]. injection Y as <- _. destruct Z as [Z|Z]; discriminate Z.
    + destruct (spaces_blank sp P) as [_ (r & ->)]. discriminate.
Qed.

(** A name given twice is read, but no server may send it. *)
Theorem twice_not_sent s l vs : read_challenges vs = [mkChal s (IParams l)] -> ~ OnceEach l -> forall k, ~ Challenges true k vs.
Proof. intros R N k C. pose proof (challenges_read true k vs C) as E. rewrite R in E. subst k. destruct C as (_ & _ & _ & D). destruct (D eq_refl) as [D' _]. clear D. rename D' into D. inversion D; subst. exact (N H1). Qed.
Corollary creds_written c : chal_ok c -> Creds true c (chal_text [c]) /\ read_creds [chal_text [c]] = Some c.
Proof. intros K. destruct (challenges_written [c] (Forall_cons _ K (Forall_nil _))) as [L _]. split; [exact L|exact (creds_read true c _ L)]. Qed.

(** ** What it says

    Schemes and parameter names have no case. *)
Definition param_of (n : bytes) (l : list (bytes * bytes)) : option bytes :=
  match filter (fun nv => bytes_eqb (lower (fst nv)) n) l with nv :: _ => Some (snd nv) | [] => None end.
Definition realm (c : chal) : option bytes := match ch_info c with IParams l => param_of s_realm l | I68 _ => None end.
Definition scheme (c : chal) : bytes := lower (ch_scheme c).
Definition SameChal (a b : chal) : Prop :=
  scheme a = scheme b /\
  match ch_info a, ch_info b with
  | I68 t, I68 u => t = u
  | IParams l, IParams k => forall n, param_of n l = param_of n k
  | _, _ => False
  end.
Theorem same_chal_equiv : (forall a, SameChal a a) /\ (forall a b, SameChal a b -> SameChal b a) /\ (forall a b c, SameChal a b -> SameChal b c -> SameChal a c).
Proof.
  split; [|split].
  - intros [s [t|l]]; (split; [reflexivity|]); cbn [ch_info]; auto.
  - intros [s [t|l]] [s' [t'|l']] [H K]; (split; [symmetry; exact H|]); cbn [ch_info] in *; try contradiction; [symmetry; exact K|intros n; symmetry; apply K].
  - intros [s [t|l]] [s' [t'|l']] [s2 [t2|l2]] [H K] [H' K']; (split; [congruence|]); cbn [ch_info] in *; try contradiction; [congruence|]. intros n. rewrite K. apply K'.
Qed.
Theorem same_realm a b : SameChal a b -> realm a = realm b.
Proof. destruct a as [s [t|l]], b as [s' [t'|l']]; intros [_ K]; cbn in *; try contradiction; [reflexivity|apply K]. Qed.
(** The order of the parameters says nothing, where each is there once. *)
Lemma param_in n l v : OnceEach l -> (param_of n l = Some v <-> exists m, In (m, v) l /\ lower m = n).
Proof.
  unfold OnceEach, param_of. induction l as [|[m w] l IH]; intros D; [split; [discriminate|intros (m & [] & _)]|]. cbn [map fst] in D. inversion D as [|? ? N D']; subst. specialize (IH D'). cbn [filter fst]. destruct (bytes_eqb (lower m) n) eqn:E.
  - apply bytes_eqb_eq in E. split; [intros H; injection H as <-; exists m; split; [left; reflexivity|exact E]|]. intros (m' & [I|I] & L); [injection I as -> ->; reflexivity|]. exfalso. apply N. rewrite E, <- L. apply in_map_iff. exists (m', v). auto.
  - rewrite IH. split; intros (m' & I & L); exists m'; (split; [|exact L]); [right; exact I|]. destruct I as [I|I]; [injection I as -> ->; rewrite L, (proj2 (bytes_eqb_eq n n) eq_refl) in E; discriminate E|exact I].
Qed.
Theorem params_order s l k : OnceEach l -> OnceEach k -> (forall nv, In nv l <-> In nv k) -> SameChal (mkChal s (IParams l)) (mkChal s (IParams k)).
Proof.
  intros D D' H. split; [reflexivity|]. cbn [ch_info]. intros n. destruct (param_of n l) as [v|] eqn:E.
  - apply (param_in n l v D) in E as (m & I & L). symmetry. apply (param_in n k v D'). exists m. split; [apply H; exact I|exact L].
  - destruct (param_of n k) as [v|] eqn:E'; [|reflexivity]. apply (param_in n k v D') in E' as (m & I & L). assert (X : param_of n l = Some v) by (apply (param_in n l v D); exists m; split; [apply H; exact I|exact L]). congruence.
Qed.

(** The example of §11.6.1; and what a comma can do between the levels. *)
Example two_challenges : read_challenges [B "Basic realm=""simple"", Newauth realm=""apps"", type=1, title=""Login to \""apps\"""""] =
  [mkChal (B "Basic") (IParams [(B "realm", B "simple")]); mkChal (B "Newauth") (IParams [(B "realm", B "apps"); (B "type", B "1"); (B "title", B "Login to ""apps""")])].
Proof. vm_compute. reflexivity. Qed.
Example commas_harmless : let l := [mkChal (B "a") (IParams [(B "x", B "1")]); mkChal (B "b") (I68 (B "abc=="))] in
  read_challenges [B "a x=1, b abc=="] = l /\ read_challenges [B "a ,, x = 1 ,, , b  abc==,"] = l /\ read_challenges [B "a x=1"; B "b abc=="] = l /\ read_creds [B "a x=1, b abc=="] = None.
Proof. repeat split; vm_compute; reflexivity. Qed.
(** The two forms of a realm are read alike; only one is sent. *)
Example realm_forms : read_creds [B "x realm=a"] = read_creds [B "x realm=""a"""] /\ ~ AuthParam true (s_realm, B "a") (B "realm=a").
Proof.
  split; [vm_compute; reflexivity|]. intros [_ H]. destruct (H eq_refl) as [_ K]. destruct (K eq_refl) as (x & (t & _ & ->) & E). vm_compute in E. discriminate E.
Qed.
