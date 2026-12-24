(** * HF-II-C, media types (HF62, HF63, HF64; RFC 9110 §8.3)

    A media type is a type, a subtype and parameters.  [MediaText] ties it
    to its text, with quotes and optional white space; [read_media] finds
    it in whatever the grammar allows ([media_read], [media_iff]).

    - [SameMedia]: when two of them say the same.  Type, subtype and
      parameter names are compared without case, a value as the parameter
      is defined ([ci]), the order of parameters is nothing;
    - [CharsetIs]: the charset parameter;
    - [CtypeSent]: when a sender gives the type of its content;
      [TypeTaken]: what a recipient may take the type to be. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules Cache HFContext HFUri HFResource HFVia HFSyntax.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** The text (§8.3.1)

      media-type = type "/" subtype parameters *)
Record media := mkMedia { m_type : bytes; m_sub : bytes; m_params : list (bytes * bytes) }.
Definition MediaText (m : media) (w : bytes) : Prop :=
  matches token (m_type m) /\ matches token (m_sub m) /\ exists u, Params (m_params m) u /\ w = m_type m ++ SLASH :: m_sub m ++ u.
Fixpoint token_span (u : bytes) : bytes * bytes :=
  match u with [] => ([], []) | b :: r => if matchb tchar [b] then let (a, c) := token_span r in (b :: a, c) else ([], u) end.
Definition read_media (w : bytes) : option media :=
  match split_first SLASH w with
  | None => None
  | Some (t, r) => let (s, u) := token_span r in Some (mkMedia t s (read_params u))
  end.

Lemma token_all s : matches token s -> Forall (fun b => matchb tchar [b] = true) s.
Proof. apply (alpha_ok_sound (fun b => matchb tchar [b])). vm_compute. reflexivity. Qed.
Lemma token_of_all s : s <> [] -> Forall (fun b => matchb tchar [b] = true) s -> matches token s.
Proof. apply plus_of. Qed.
Lemma token_span_app s u : Forall (fun b => matchb tchar [b] = true) s -> match u with [] => True | b :: _ => matchb tchar [b] = false end -> token_span (s ++ u) = (s, u).
Proof.
  intros F N. induction F as [|b s H _ IH].
  - destruct u as [|b u]; [reflexivity|]. cbn [List.app token_span]. rewrite N. reflexivity.
  - cbn [List.app token_span]. rewrite H, IH. reflexivity.
Qed.
(** Parameters begin with white space or a semicolon. *)
Lemma params_first l u : Params l u -> match u with [] => True | b :: _ => matchb tchar [b] = false end.
Proof.
  intros (ps & _ & T). assert (G : forall o r, Blank o -> match o ++ SEMI :: r with [] => True | b :: _ => matchb tchar [b] = false end).
  { intros o r [|b o' H _]; [reflexivity|]. cbn [List.app]. destruct b; vm_compute in H; try discriminate H; reflexivity. }
  destruct T; [exact I|apply G; assumption|apply G; assumption].
Qed.
Theorem media_read m w : MediaText m w -> read_media w = Some m.
Proof.
  intros (T & Sb & u & P & ->). unfold read_media. rewrite split_first_app by (apply (no_char SLASH token); [vm_compute; reflexivity|exact T]).
  rewrite (token_span_app _ _ (token_all _ Sb) (params_first _ _ P)), (params_read _ _ P). destruct m; reflexivity.
Qed.
(** So a text has one meaning. *)
Corollary media_one m m' w : MediaText m w -> MediaText m' w -> m = m'.
Proof. intros A C. apply media_read in A, C. congruence. Qed.

(** [HFClient.media_type], the rule of the grammar, says the same of the
    text alone. *)
Definition params_rule : rule := RStar (RSeq OWS (RSeq (RChar SEMI) (RSeq OWS (ROpt (RSeq token (RSeq (RChar EQ) (RAlt token quoted_string))))))).
Lemma ows_blank o : matches OWS o <-> Blank o.
Proof.
  split.
  - intros M. exact (alpha_ok_sound is_sp_htab OWS o ltac:(vm_compute; reflexivity) M).
  - induction 1 as [|b o H _ IH]; [constructor|]. change (b :: o) with ([b] ++ o). apply MStarCons; [|exact IH]. apply matchb_spec. destruct b; vm_compute in H; try discriminate H; reflexivity.
Qed.
Lemma char_is b w : matches (RChar b) w <-> w = [b].
Proof.
  split; [intros M|intros ->; apply matchb_spec; destruct b; reflexivity]. destruct (charclass_single (RChar b) w eq_refl M) as (c & ->).
  apply matchb_spec in M. destruct b, c; try reflexivity; vm_compute in M; discriminate M.
Qed.
Lemma seq_inv a b w : matches (RSeq a b) w -> exists u v, w = u ++ v /\ matches a u /\ matches b v.
Proof. intros M. inversion M; subst; eauto. Qed.
Lemma alt_inv a b w : matches (RAlt a b) w -> matches a w \/ matches b w.
Proof. intros M. inversion M; subst; auto. Qed.
Lemma pvalue_matches x : matches (RAlt token quoted_string) x <-> exists v, PValue v x.
Proof.
  split.
  - intros M. apply alt_inv in M as [M|M]; [exists x; left; auto|]. apply quoted_iff in M as (s & Q). exists s. right. exact Q.
  - intros (v & [[M ->]|Q]); [apply MAltL; exact M|apply MAltR; apply quoted_iff; exists v; exact Q].
Qed.
Lemma params_matches u : matches params_rule u <-> exists l, Params l u.
Proof.
  split.
  - intros M. apply star_ne_of in M. induction M as [|a r _ M _ IH]; [exists []; exists []; split; constructor|]. destruct IH as (l & ps & F & T).
    apply seq_inv in M as (o & r1 & -> & O & M). apply seq_inv in M as (k & r2 & -> & K & M). apply seq_inv in M as (o2 & r3 & -> & O2 & M).
    apply ows_blank in O, O2. apply char_is in K. subst k. apply alt_inv in M as [M|M].
    + apply seq_inv in M as (n & r4 & -> & N & M). apply seq_inv in M as (k & x & -> & K & X). apply char_is in K. subst k. apply pvalue_matches in X as (v & V).
      exists ((n, v) :: l), ((n ++ [EQ] ++ x) :: ps). assert (P : Param n v (n ++ [EQ] ++ x)) by (split; [exact N|exists x; auto]). split; [constructor; [exact P|exact F]|].
      replace ((o ++ [SEMI] ++ o2 ++ n ++ [EQ] ++ x) ++ r) with (o ++ SEMI :: o2 ++ (n ++ [EQ] ++ x) ++ r) by (repeat (rewrite <- !app_assoc || cbn [List.app]); reflexivity). apply T_elem; eauto.
    + inversion M; subst. exists l, ps. split; [exact F|]. rewrite app_nil_r. replace ((o ++ [SEMI] ++ o2) ++ r) with (o ++ SEMI :: o2 ++ r) by (rewrite <- !app_assoc; reflexivity). apply T_empty; assumption.
  - intros (l & ps & _ & T). induction T as [|o1 o2 l' w B1 B2 _ IH|o1 o2 e l' w B1 B2 (n & v & N & x & V & ->) _ IH]; [constructor| |].
    + change (o1 ++ SEMI :: o2 ++ w) with (o1 ++ [SEMI] ++ o2 ++ w). rewrite !app_assoc. apply MStarCons; [|exact IH]. rewrite <- app_assoc.
      apply MSeq; [apply ows_blank; exact B1|]. apply MSeq; [apply char_is; reflexivity|]. rewrite <- (app_nil_r o2). apply MSeq; [apply ows_blank; exact B2|]. apply MAltR. constructor.
    + replace (o1 ++ SEMI :: o2 ++ (n ++ EQ :: x) ++ w) with ((o1 ++ [SEMI] ++ o2 ++ n ++ [EQ] ++ x) ++ w) by (repeat (rewrite <- !app_assoc || cbn [List.app]); reflexivity). apply MStarCons; [|exact IH].
      apply MSeq; [apply ows_blank; exact B1|]. apply MSeq; [apply char_is; reflexivity|]. apply MSeq; [apply ows_blank; exact B2|]. apply MAltL. apply MSeq; [exact N|]. apply MSeq; [apply char_is; reflexivity|].
      apply pvalue_matches. exists v. exact V.
Qed.
Theorem media_iff w : matches (RSeq token (RSeq (RChar SLASH) (RSeq token params_rule))) w <-> exists m, MediaText m w.
Proof.
  split.
  - intros M. apply seq_inv in M as (t & r & -> & T & M). apply seq_inv in M as (k & r1 & -> & K & M). apply seq_inv in M as (s & u & -> & Sb & M). apply char_is in K. subst k.
    apply params_matches in M as (l & P). exists (mkMedia t s l). split; [exact T|]. split; [exact Sb|]. exists u. split; [exact P|reflexivity].
  - intros ([t s l] & T & Sb & u & P & ->). cbn [m_type m_sub m_params] in *. apply MSeq; [exact T|]. change (SLASH :: s ++ u) with ([SLASH] ++ s ++ u). apply MSeq; [apply char_is; reflexivity|]. apply MSeq; [exact Sb|]. apply params_matches. exists l. exact P.
Qed.

(** What a sender writes: the preferred form of §8.3.1, quotes only where
    a token will not do. *)
Definition value_text (v : bytes) : bytes := if matchb token v then v else quote_string v.
Definition media_text (m : media) : bytes := m_type m ++ SLASH :: m_sub m ++ flat_map (fun nv => SEMI :: fst nv ++ EQ :: value_text (snd nv)) (m_params m).
Definition media_ok (m : media) : Prop := matches token (m_type m) /\ matches token (m_sub m) /\ Forall (fun nv => matches token (fst nv) /\ Quotable (snd nv)) (m_params m).
Theorem media_written m : media_ok m -> MediaText m (media_text m).
Proof.
  intros (T & Sb & F). split; [exact T|]. split; [exact Sb|]. eexists. split; [|reflexivity]. clear T Sb. induction F as [|[n v] l [N Q] _ (ps & G & IH)]; [exists []; split; constructor|].
  cbn [flat_map fst snd] in *. assert (P : Param n v (n ++ EQ :: value_text v)).
  { split; [exact N|]. exists (value_text v). split; [|reflexivity]. unfold value_text. destruct (matchb token v) eqn:M; [left; split; [apply matchb_spec; exact M|reflexivity]|right; exact (quote_string_ok v Q)]. }
  exists ((n ++ EQ :: value_text v) :: ps). split; [constructor; [exact P|exact G]|]. cbn [List.app].
  apply (T_elem SEMI _ [] [] (n ++ EQ :: value_text v) ps); [constructor|constructor|eauto|exact IH].
Qed.

(** ** When two say the same (§8.3.1, §8.3.2)

    [ci n]: the values of the parameter [n] are compared without case;
    whether they are is up to the definition of the parameter. *)
Definition pvals (n : bytes) (l : list (bytes * bytes)) : list bytes := map snd (filter (fun nv => bytes_eqb (lower (fst nv)) n) l).
Definition pnorm_by (ci : bytes -> bool) (n v : bytes) : bytes := if ci n then lower v else v.
Definition SameMedia (ci : bytes -> bool) (a b : media) : Prop :=
  lower (m_type a) = lower (m_type b) /\ lower (m_sub a) = lower (m_sub b) /\
  forall n, map (pnorm_by ci n) (pvals n (m_params a)) = map (pnorm_by ci n) (pvals n (m_params b)).
Theorem same_media_refl ci a : SameMedia ci a a.
Proof. repeat split. Qed.
Theorem same_media_sym ci a b : SameMedia ci a b -> SameMedia ci b a.
Proof. intros (A & B & C). repeat split; auto. Qed.
Theorem same_media_trans ci a b c : SameMedia ci a b -> SameMedia ci b c -> SameMedia ci a c.
Proof. intros (A & B & C) (D & E & F). split; [congruence|]. split; [congruence|]. intros n. rewrite C. apply F. Qed.
Definition same_media (ci : bytes -> bool) (a b : media) : bool :=
  bytes_eqb (lower (m_type a)) (lower (m_type b)) && bytes_eqb (lower (m_sub a)) (lower (m_sub b)) &&
  forallb (fun n => if list_eq_dec (list_eq_dec Byte.byte_eq_dec) (map (pnorm_by ci n) (pvals n (m_params a))) (map (pnorm_by ci n) (pvals n (m_params b))) then true else false)
    (map (fun nv => lower (fst nv)) (m_params a ++ m_params b)).
Theorem same_media_iff ci a b : same_media ci a b = true <-> SameMedia ci a b.
Proof.
  unfold same_media, SameMedia. rewrite !andb_true_iff, !bytes_eqb_eq, forallb_forall. split.
  - intros [[A B] C]. split; [exact A|]. split; [exact B|]. intros n. destruct (in_dec (list_eq_dec Byte.byte_eq_dec) n (map (fun nv => lower (fst nv)) (m_params a ++ m_params b))) as [I|N].
    + specialize (C n I). destruct (list_eq_dec _ _ _) as [E|]; [exact E|discriminate C].
    + assert (Z : forall l, (forall nv, In nv l -> In nv (m_params a ++ m_params b)) -> pvals n l = []).
      { induction l as [|nv l IH]; intros H; [reflexivity|]. unfold pvals in *. cbn [filter]. destruct (bytes_eqb (lower (fst nv)) n) eqn:E; [|apply IH; intros x I; apply H; right; exact I].
        exfalso. apply N. apply bytes_eqb_eq in E. rewrite <- E. apply in_map_iff. exists nv. split; [reflexivity|apply H; left; reflexivity]. }
      rewrite (Z (m_params a)), (Z (m_params b)); [reflexivity| |]; intros x I; apply in_or_app; auto.
  - intros (A & B & C). split; [auto|]. intros n _. destruct (list_eq_dec _ _ _) as [|N]; [reflexivity|destruct (N (C n))].
Qed.
(** Parameters of different names may change places. *)
Theorem params_swap ci t s l1 l2 (a b : bytes * bytes) : lower (fst a) <> lower (fst b) -> SameMedia ci (mkMedia t s (l1 ++ a :: b :: l2)) (mkMedia t s (l1 ++ b :: a :: l2)).
Proof.
  intros N. split; [reflexivity|]. split; [reflexivity|]. intros n. cbn [m_params]. f_equal. unfold pvals. rewrite !filter_app. cbn [filter].
  destruct (bytes_eqb (lower (fst a)) n) eqn:A, (bytes_eqb (lower (fst b)) n) eqn:C; try reflexivity. apply bytes_eqb_eq in A, C. congruence.
Qed.

(** *** Charset (§8.3.2): names are matched without case. *)
Definition s_charset : bytes := B "charset".
Definition std_ci (n : bytes) : bool := bytes_eqb n s_charset.
Definition CharsetIs (m : media) (c : bytes) : Prop := exists v, pvals s_charset (m_params m) = [v] /\ lower v = lower c.
Theorem charset_same a b c : SameMedia std_ci a b -> CharsetIs a c -> CharsetIs b c.
Proof.
  intros (_ & _ & H) (v & E & L). specialize (H s_charset). rewrite E in H. unfold pnorm_by in H. change (std_ci s_charset) with true in H. cbn [map] in H.
  destruct (pvals s_charset (m_params b)) as [|w [|]] eqn:F; try discriminate H. injection H as H. exists w. split; [exact F|congruence].
Qed.
(** The four texts of §8.3.1; and a boundary, whose case counts. *)
Definition media_is (ci : bytes -> bool) (w : bytes) (m : media) : bool := match read_media w with Some m' => same_media ci m' m | None => false end.
Example four_same : forallb (fun w => media_is std_ci w (mkMedia (B "text") (B "html") [(s_charset, B "utf-8")]))
    [B "text/html;charset=utf-8"; B "Text/HTML;Charset=""utf-8"""; B "text/html; charset=""utf-8"""; B "text/html;charset=UTF-8"] = true /\
  media_is std_ci (B "text/html") (mkMedia (B "text") (B "html") [(s_charset, B "utf-8")]) = false /\
  media_is std_ci (B "a/b;boundary=X") (mkMedia (B "a") (B "b") [(B "boundary", B "x")]) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Two values of Content-Type, of two messages, that say the same. *)
Definition SameType (ci : bytes -> bool) (a b : list bytes) : Prop :=
  a = b \/ exists v w m k, a = [v] /\ b = [w] /\ MediaText m v /\ MediaText k w /\ SameMedia ci m k.

(** ** Content-Type (§8.3)

    [known]: the type of what is enclosed, if the sender knows it; it may
    write it in any of the ways that say the same.  [has]: the message has
    content.  Content of length 0 is content (§6.4): the SHOULD holds for
    it as well. *)
Definition s_ctype : bytes := B "content-type".
Definition CtypeSent (lv : level) (ci : bytes -> bool) (known : option media) (has : Prop) (fs : list field) : Prop :=
  match field_values s_ctype fs with
  | [] => lv = Should -> has -> known = None
  | [v] => exists m, MediaText m v /\ forall k, known = Some k -> SameMedia ci m k   (* and what it says is so *)
  | _ => False                                                           (* one value only, [std_single] *)
  end.
Definition ctype_field (known : option media) : list field := match known with Some m => [(B "Content-Type", media_text m)] | None => [] end.
Theorem ctype_sent ci known has fs : field_values s_ctype fs = [] -> (forall m, known = Some m -> media_ok m) ->
  CtypeSent Should ci known has (ctype_field known ++ fs).
Proof.
  intros N K. unfold CtypeSent. destruct known as [m|]; [|cbn [ctype_field List.app]; rewrite N; auto].
  change (field_values s_ctype (ctype_field (Some m) ++ fs)) with (media_text m :: field_values s_ctype fs). rewrite N.
  exists m. split; [exact (media_written m (K m eq_refl))|]. intros k E. injection E as <-. apply same_media_refl.
Qed.
(** No content and content of length 0 are not the same: only without
    content may a sender that knows the type leave it out. *)
Theorem empty_is_content ci m fs : field_values s_ctype fs = [] -> ~ CtypeSent Should ci (Some m) True fs /\ CtypeSent Should ci (Some m) False fs.
Proof. intros N. unfold CtypeSent. rewrite N. split; [intros H; discriminate (H eq_refl I)|intros _ []]. Qed.
(** The recipient has it from the field; without one it MAY assume octets
    or look at the data ([Looks]).  A field that is there twice, or no
    media type, tells it nothing the RFC defines (HF-Q37).  This is the
    recipient that takes the field at its word; §8.3 knows others, that
    override it, and does not forbid them (HF-Q38). *)
Definition octet_stream : media := mkMedia (B "application") (B "octet-stream") [].
Inductive TypeTaken (Looks : bytes -> media -> Prop) (fs : list field) (data : bytes) : media -> Prop :=
| TT_field v m : field_values s_ctype fs = [v] -> MediaText m v -> TypeTaken Looks fs data m
| TT_default : field_values s_ctype fs = [] -> TypeTaken Looks fs data octet_stream
| TT_looks m : field_values s_ctype fs = [] -> Looks data m -> TypeTaken Looks fs data m.
(** What the sender said is what the recipient takes, whatever it would
    have guessed; to the letter, if the sender wrote [media_text]. *)
Theorem type_agreed Looks lv ci m has fs data k : CtypeSent lv ci (Some m) has fs -> field_values s_ctype fs <> [] -> TypeTaken Looks fs data k -> SameMedia ci k m.
Proof.
  unfold CtypeSent. intros C N T. destruct (field_values s_ctype fs) as [|v [|]] eqn:E; [congruence| |destruct C]. destruct C as (m' & M & H). specialize (H m eq_refl).
  inversion T as [w k' F M'|F|k' F]; rewrite E in F; try discriminate F. injection F as <-. rewrite (media_one _ _ _ M' M). exact H.
Qed.
Theorem type_exact Looks m fs data k : media_ok m -> field_values s_ctype fs = [media_text m] -> TypeTaken Looks fs data k -> k = m.
Proof.
  intros O E T. inversion T as [w k' F M'|F|k' F]; rewrite E in F; try discriminate F. injection F as <-. exact (media_one _ _ _ M' (media_written m O)).
Qed.
