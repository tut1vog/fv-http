(** * Codes and decoders: the structure of persistent interoperability (IL11–IL20, abstract part)

    Nothing in this file is about HTTP.  A language is a predicate on
    abstract writes [W]; each write has an encoding [enc w : list A] and
    an observation [view w : V].  A decoder reads a list of symbols and
    returns an observation and what is left.  [ILByte] instantiates
    everything with [qw_bytes] and [qw_view].

    Three notions of uniqueness are kept apart throughout: equal writes,
    equal encodings, equal observations.  Nothing here concludes [w1 = w2].

    - Code properties of a language [L]: [Coherent] (equal encodings,
      equal observations), [NonEmpty] (no empty codeword), [PrefixFree]
      (no codeword is a proper prefix of another, [BPrefixFree] on the
      byte language [blang]), [UD] (equal concatenations, equal sequences
      of observations).
    - Decoder semantics per write: [dpers] (accept, read [view w], leave
      exactly what followed), [dstrong] (accept, may close), [dweak]
      (may refuse).  [Realizes D L]: [D [] = None] and every write of [L]
      is [dpers D].
    - Necessity (IL12–IL14): a decoder realizing [L], indeed any
      functional relation that does ([RRealizes]), forces [Coherent],
      [NonEmpty] and [PrefixFree] ([rreal_coherent], [rreal_nonempty],
      [rreal_prefix_free]).
    - Unique decodability (IL15–IL16), two independent proofs:
      [code_ud] from the three code properties alone, by the classical
      prefix-code argument; [decoder_ud] from a realizing decoder alone,
      by running it ([dstream_pers]).
    - Layers (IL17): [dstrong] still gives [Coherent] and [NonEmpty]
      ([strong_coherent], [strong_nonempty]) but not [PrefixFree] or
      [UD]; [dweak] gives none of them ([layer_witnesses]).  [UD] does
      not give [PrefixFree] ([ud_not_prefix_free]): persistent
      interoperability needs strictly more than unique decodability.
      Each premise of [code_ud] is needed ([code_ud_premises]).
    - Realizability (IL18–IL20), at three levels:
      * a functional relation ([Rcan]) realizes [L] iff [L] is a
        non-empty coherent prefix code ([rel_char]); it is total iff
        "starts with a codeword" is decided for every input in the sense
        of excluded middle ([rcan_total_iff]);
      * a Rocq function, for a finite language given as a list, iff the
        same three properties, with only decidable equality on symbols
        ([finite_char], decoder [fdec]);
      * a Rocq function, for any language, given a computable exact
        table from codewords to observations ([table_realizes], decoder
        [tdec]).  Whether such a table is necessary is left open.
      Streaming with bounded resources is not studied here. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Section Code.
  Variables (A V W : Type) (enc : W -> list A) (view : W -> V).

  (** ** IL11: byte language and code properties *)

  Definition blang (L : W -> Prop) (x : list A) : Prop := exists w, L w /\ enc w = x.

  Definition encs (ws : list W) : list A := flat_map enc ws.

  Definition Coherent (L : W -> Prop) : Prop :=
    forall w1 w2, L w1 -> L w2 -> enc w1 = enc w2 -> view w1 = view w2.

  Definition NonEmpty (L : W -> Prop) : Prop := forall w, L w -> enc w <> [].

  Definition PrefixFree (L : W -> Prop) : Prop :=
    forall w1 w2 s, L w1 -> L w2 -> enc w1 ++ s = enc w2 -> s = [].

  Definition BPrefixFree (P : list A -> Prop) : Prop :=
    forall x1 x2 s, P x1 -> P x2 -> x1 ++ s = x2 -> s = [].

  Definition UD (L : W -> Prop) : Prop :=
    forall ws1 ws2, Forall L ws1 -> Forall L ws2 -> encs ws1 = encs ws2 -> map view ws1 = map view ws2.

  Lemma prefix_free_blang L : PrefixFree L <-> BPrefixFree (blang L).
  Proof.
    split.
    - intros H x1 x2 s (w1 & H1 & <-) (w2 & H2 & <-). apply H; assumption.
    - intros H w1 w2 s H1 H2 E. apply (H (enc w1) (enc w2)); [exists w1|exists w2|]; auto.
  Qed.

  (** ** IL18: decoders and what they guarantee per write *)

  Definition dec := list A -> option (V * list A).

  Definition dpers (D : dec) (w : W) : Prop := forall y, D (enc w ++ y) = Some (view w, y).

  Definition dstrong (D : dec) (w : W) : Prop :=
    forall y, exists r, D (enc w ++ y) = Some (view w, r) /\ (r = y \/ r = []).

  Definition dweak (D : dec) (w : W) : Prop :=
    forall y, match D (enc w ++ y) with Some (v, r) => v = view w /\ (r = y \/ r = []) | None => True end.

  Lemma dpers_strong D w : dpers D w -> dstrong D w.
  Proof. intros H y. exists y. auto. Qed.

  Lemma dstrong_weak D w : dstrong D w -> dweak D w.
  Proof. intros H y. destruct (H y) as (r & -> & Hr). auto. Qed.

  (** A decoder realizes [L]: nothing from no input, and every write of
      [L] is read and the rest kept. *)
  Definition Realizes (D : dec) (L : W -> Prop) : Prop := D [] = None /\ forall w, L w -> dpers D w.

  (** The languages a decoder realizes are the sublanguages of [dpers D]:
      [dpers D] is the greatest. *)
  Lemma realizes_iff D L : Realizes D L <-> D [] = None /\ forall w, L w -> dpers D w.
  Proof. reflexivity. Qed.

  (** Mathematical decoders: functional relations. *)
  Definition Rel := list A -> option (V * list A) -> Prop.
  Definition Functional (R : Rel) : Prop := forall x o1 o2, R x o1 -> R x o2 -> o1 = o2.
  Definition RRealizes (R : Rel) (L : W -> Prop) : Prop :=
    Functional R /\ R [] None /\ forall w y, L w -> R (enc w ++ y) (Some (view w, y)).

  Definition rel_of (D : dec) : Rel := fun x o => D x = o.

  Lemma realizes_rel D L : Realizes D L -> RRealizes (rel_of D) L.
  Proof.
    intros [Hn Hp]. split; [|split].
    - intros x o1 o2 E1 E2. unfold rel_of in *. congruence.
    - exact Hn.
    - intros w y Hw. apply Hp, Hw.
  Qed.

  (** ** IL12–IL14: what realizability forces *)

  Theorem rreal_coherent R L : RRealizes R L -> Coherent L.
  Proof.
    intros (Hf & _ & Hp) w1 w2 H1 H2 E.
    pose proof (Hp w1 [] H1) as R1. pose proof (Hp w2 [] H2) as R2. rewrite E in R1.
    specialize (Hf _ _ _ R1 R2). congruence.
  Qed.

  Theorem rreal_nonempty R L : RRealizes R L -> NonEmpty L.
  Proof.
    intros (Hf & Hn & Hp) w Hw E. pose proof (Hp w [] Hw) as R1. rewrite E in R1.
    specialize (Hf _ _ _ R1 Hn). discriminate.
  Qed.

  Theorem rreal_prefix_free R L : RRealizes R L -> PrefixFree L.
  Proof.
    intros (Hf & _ & Hp) w1 w2 s H1 H2 E.
    pose proof (Hp w1 s H1) as R1. pose proof (Hp w2 [] H2) as R2.
    rewrite <- E, app_nil_r in R2. specialize (Hf _ _ _ R1 R2). congruence.
  Qed.

  Corollary realizes_code D L : Realizes D L -> NonEmpty L /\ PrefixFree L /\ Coherent L.
  Proof.
    intros H. apply realizes_rel in H.
    split; [|split]; [apply (rreal_nonempty _ _ H)|apply (rreal_prefix_free _ _ H)|apply (rreal_coherent _ _ H)].
  Qed.

  (** ** IL15–IL16: unique decodability, two proofs *)

  (** From the code properties alone. *)
  Theorem code_ud L : NonEmpty L -> PrefixFree L -> Coherent L -> UD L.
  Proof.
    intros Hne Hpf Hco ws1. induction ws1 as [|a ws1 IH]; intros ws2 F1 F2 E.
    - destruct ws2 as [|c ws2]; [reflexivity|]. exfalso. inversion F2; subst.
      cbn in E. symmetry in E. apply app_eq_nil in E as [E _]. exact (Hne c ltac:(assumption) E).
    - inversion F1 as [|? ? Ha Hws1]; subst.
      destruct ws2 as [|c ws2].
      + exfalso. cbn in E. apply app_eq_nil in E as [E _]. exact (Hne a Ha E).
      + inversion F2 as [|? ? Hc Hws2]; subst. cbn in E.
        destruct (app_eq_app _ _ _ _ E) as (l & [[E1 E2]|[E1 E2]]).
        * assert (l = []) by (apply (Hpf c a l Hc Ha), eq_sym, E1). subst l.
          rewrite app_nil_r in E1. cbn. f_equal; [apply Hco; auto|].
          apply IH; [exact Hws1|exact Hws2|]. symmetry. exact E2.
        * assert (l = []) by (apply (Hpf a c l Ha Hc), eq_sym, E1). subst l.
          rewrite app_nil_r in E1. cbn. f_equal; [apply Hco; auto|].
          apply IH; [exact Hws1|exact Hws2|]. exact E2.
  Qed.

  (** From a realizing decoder alone: run it. *)
  Fixpoint dstream (D : dec) (fuel : nat) (x : list A) : list V :=
    match fuel with
    | 0 => []
    | S f => match D x with Some (v, r) => v :: dstream D f r | None => [] end
    end.

  Theorem dstream_pers D fuel : forall ws,
    D [] = None -> Forall (dpers D) ws -> dstream D fuel (encs ws) = map view (firstn fuel ws).
  Proof.
    induction fuel as [|f IH]; intros ws Hn Hf; [reflexivity|].
    destruct ws as [|w ws]; [cbn; rewrite Hn; reflexivity|].
    inversion Hf as [|? ? Hw Hws]; subst.
    change (encs (w :: ws)) with (enc w ++ encs ws). cbn [dstream]. rewrite (Hw (encs ws)).
    cbn. f_equal. apply IH; assumption.
  Qed.

  Theorem decoder_ud D L : Realizes D L -> UD L.
  Proof.
    intros [Hn Hp] ws1 ws2 F1 F2 E.
    set (n := length ws1 + length ws2).
    assert (G : forall ws, Forall L ws -> length ws <= n -> dstream D n (encs ws) = map view ws).
    { intros ws F Hl. rewrite (dstream_pers D n ws Hn (Forall_impl _ Hp F)). rewrite firstn_all2; auto. }
    rewrite <- (G ws1 F1 ltac:(unfold n; lia)), <- (G ws2 F2 ltac:(unfold n; lia)), E. reflexivity.
  Qed.

  (** ** IL17: weaker layers *)

  Theorem strong_coherent D (L : W -> Prop) :
    (forall w, L w -> dstrong D w) -> Coherent L.
  Proof.
    intros H w1 w2 H1 H2 E.
    destruct (H w1 H1 []) as (r1 & E1 & _). destruct (H w2 H2 []) as (r2 & E2 & _).
    rewrite E in E1. congruence.
  Qed.

  Theorem strong_nonempty D (L : W -> Prop) :
    D [] = None -> (forall w, L w -> dstrong D w) -> NonEmpty L.
  Proof.
    intros Hn H w Hw E. destruct (H w Hw []) as (r & E1 & _). rewrite E in E1. cbn in E1. congruence.
  Qed.

  (** ** IL19: realizability *)

  (** *** Mathematical level: the canonical relation *)

  Definition Starts (L : W -> Prop) (x : list A) : Prop := exists w y, L w /\ x = enc w ++ y.

  Definition Rcan (L : W -> Prop) : Rel := fun x o =>
    (exists w y, L w /\ x = enc w ++ y /\ o = Some (view w, y)) \/ (~ Starts L x /\ o = None).

  Lemma rcan_functional L : PrefixFree L -> Coherent L -> Functional (Rcan L).
  Proof.
    intros Hpf Hco x o1 o2 [(w1 & y1 & H1 & -> & ->)|(N1 & ->)] [(w2 & y2 & H2 & E & ->)|(N2 & ->)].
    - destruct (app_eq_app _ _ _ _ E) as (l & [[E1 E2]|[E1 E2]]).
      + assert (l = []) by (apply (Hpf w2 w1 l H2 H1), eq_sym, E1). subst l.
        rewrite app_nil_r in E1. cbn in E2. subst y2. rewrite (Hco w1 w2 H1 H2 E1). reflexivity.
      + assert (l = []) by (apply (Hpf w1 w2 l H1 H2), eq_sym, E1). subst l.
        rewrite app_nil_r in E1. cbn in E2. subst y1. rewrite (Hco w1 w2 H1 H2 (eq_sym E1)). reflexivity.
    - exfalso. apply N2. exists w1, y1. auto.
    - exfalso. apply N1. exists w2, y2. auto.
    - reflexivity.
  Qed.

  Theorem rcan_realizes L : NonEmpty L -> PrefixFree L -> Coherent L -> RRealizes (Rcan L) L.
  Proof.
    intros Hne Hpf Hco. split; [apply rcan_functional; assumption|split].
    - right. split; [|reflexivity]. intros (w & y & Hw & E). symmetry in E.
      apply app_eq_nil in E as [E _]. exact (Hne w Hw E).
    - intros w y Hw. left. exists w, y. auto.
  Qed.

  (** IL20, mathematical level: a decoder exists as a functional relation
      exactly for non-empty coherent prefix codes. *)
  Theorem rel_char L : (exists R, RRealizes R L) <-> NonEmpty L /\ PrefixFree L /\ Coherent L.
  Proof.
    split.
    - intros (R & H). split; [|split]; [apply (rreal_nonempty R)|apply (rreal_prefix_free R)|apply (rreal_coherent R)]; exact H.
    - intros (H1 & H2 & H3). exists (Rcan L). apply rcan_realizes; assumption.
  Qed.

  (** Totality of that relation is excluded middle for [Starts L], and
      nothing less. *)
  Theorem rcan_total_iff L : (forall x, exists o, Rcan L x o) <-> (forall x, Starts L x \/ ~ Starts L x).
  Proof.
    split.
    - intros H x. destruct (H x) as (o & [(w & y & Hw & E & _)|(N & _)]); [left; exists w, y; auto|right; exact N].
    - intros H x. destruct (H x) as [(w & y & Hw & E)|N].
      + exists (Some (view w, y)). left. exists w, y. auto.
      + exists None. right. auto.
  Qed.

  (** *** Computable level, finite languages *)

  Variable eqA : forall a b : A, {a = b} + {a <> b}.

  Fixpoint cstrip (p x : list A) : option (list A) :=
    match p, x with
    | [], _ => Some x
    | a :: p', b :: x' => if eqA a b then cstrip p' x' else None
    | _ :: _, [] => None
    end.

  Lemma cstrip_app p y : cstrip p (p ++ y) = Some y.
  Proof. induction p as [|a p IH]; [reflexivity|]. cbn. destruct (eqA a a); [exact IH|congruence]. Qed.

  Lemma cstrip_some p : forall x r, cstrip p x = Some r -> x = p ++ r.
  Proof.
    induction p as [|a p IH]; intros x r E; [cbn in E; injection E as ->; reflexivity|].
    destruct x as [|b x]; [discriminate|]. cbn in E. destruct (eqA a b) as [<-|]; [|discriminate].
    rewrite (IH x r E). reflexivity.
  Qed.

  Lemma cstrip_nil p : p <> [] -> cstrip p [] = None.
  Proof. destruct p; [congruence|reflexivity]. Qed.

  (** Try the codewords in order. *)
  Fixpoint fdec (ws : list W) (x : list A) : option (V * list A) :=
    match ws with
    | [] => None
    | w :: ws' => match cstrip (enc w) x with Some r => Some (view w, r) | None => fdec ws' x end
    end.

  (** Two codewords, one decomposition: they coincide. *)
  Lemma split_unique (L : W -> Prop) w w' y r :
    PrefixFree L -> Coherent L -> L w -> L w' -> enc w' ++ r = enc w ++ y -> view w' = view w /\ r = y.
  Proof.
    intros Hpf Hco Hw Hw' E. destruct (app_eq_app _ _ _ _ E) as (l & [[E1 E2]|[E1 E2]]).
    - assert (l = []) by (apply (Hpf w w' l Hw Hw'), eq_sym, E1). subst l.
      rewrite app_nil_r in E1. cbn in E2. split; [apply Hco; auto|auto].
    - assert (l = []) by (apply (Hpf w' w l Hw' Hw), eq_sym, E1). subst l.
      rewrite app_nil_r in E1. cbn in E2. split; [apply Hco; auto|auto].
  Qed.

  Lemma fdec_nil ws : (forall w, In w ws -> enc w <> []) -> fdec ws [] = None.
  Proof.
    induction ws as [|w ws IH]; intros H; [reflexivity|]. cbn.
    rewrite (cstrip_nil _ (H w (or_introl eq_refl))). apply IH. intros w' I. apply H. right. exact I.
  Qed.

  Lemma fdec_pers (L : W -> Prop) ws :
    PrefixFree L -> Coherent L -> (forall w, In w ws -> L w) ->
    forall w y, In w ws -> fdec ws (enc w ++ y) = Some (view w, y).
  Proof.
    intros Hpf Hco. induction ws as [|w' ws IH]; intros HL w y I; [destruct I|]. cbn.
    destruct (cstrip (enc w') (enc w ++ y)) as [r|] eqn:E.
    - apply cstrip_some in E.
      destruct (split_unique L w w' y r Hpf Hco (HL w I) (HL w' (or_introl eq_refl)) (eq_sym E)) as (-> & ->).
      reflexivity.
    - destruct I as [<-|I]; [rewrite cstrip_app in E; discriminate|].
      apply IH; [intros w0 I0; apply HL; right; exact I0|exact I].
  Qed.

  Theorem fdec_realizes ws :
    let L := fun w => In w ws in
    NonEmpty L -> PrefixFree L -> Coherent L -> Realizes (fdec ws) L.
  Proof.
    intros L Hne Hpf Hco. split.
    - apply fdec_nil. exact Hne.
    - intros w Hw y. apply (fdec_pers L ws Hpf Hco (fun w I => I) w y Hw).
  Qed.

  (** IL20, computable level, finite languages: a Rocq decoder exists
      exactly for non-empty coherent prefix codes, and [fdec] is one. *)
  Theorem finite_char ws :
    let L := fun w => In w ws in
    (exists D, Realizes D L) <-> NonEmpty L /\ PrefixFree L /\ Coherent L.
  Proof.
    intros L. split.
    - intros (D & H). apply (realizes_code D L H).
    - intros (H1 & H2 & H3). exists (fdec ws). apply fdec_realizes; assumption.
  Qed.

  (** *** Computable level, any language, given a table *)

  (** An exact table: [tbl x = Some v] iff [x] is the encoding of a write
      of [L] observed as [v]. *)
  Definition ExactTable (L : W -> Prop) (tbl : list A -> option V) : Prop :=
    forall x v, tbl x = Some v <-> exists w, L w /\ enc w = x /\ view w = v.

  (** Look for the shortest prefix the table knows. *)
  Fixpoint psearch (tbl : list A -> option V) (pre rest : list A) : option (V * list A) :=
    match tbl pre with
    | Some v => Some (v, rest)
    | None => match rest with [] => None | a :: rest' => psearch tbl (pre ++ [a]) rest' end
    end.

  Definition tdec (tbl : list A -> option V) : dec := fun x => psearch tbl [] x.

  Lemma psearch_eq tbl pre rest : psearch tbl pre rest =
    match tbl pre with
    | Some v => Some (v, rest)
    | None => match rest with [] => None | a :: rest' => psearch tbl (pre ++ [a]) rest' end
    end.
  Proof. destruct rest; reflexivity. Qed.

  Lemma psearch_pers L tbl w y :
    PrefixFree L -> Coherent L -> ExactTable L tbl -> L w ->
    forall m pre, enc w = pre ++ m -> psearch tbl pre (m ++ y) = Some (view w, y).
  Proof.
    intros Hpf Hco Ht Hw. induction m as [|a m IH]; intros pre E.
    - rewrite app_nil_r in E. cbn [app]. rewrite psearch_eq. destruct (tbl pre) as [v|] eqn:T.
      + apply Ht in T as (w' & Hw' & E' & Ev). subst v. rewrite (Hco w' w Hw' Hw ltac:(congruence)). reflexivity.
      + exfalso. assert (T' : tbl pre = Some (view w)) by (apply Ht; exists w; auto). congruence.
    - cbn. destruct (tbl pre) as [v|] eqn:T.
      + exfalso. apply Ht in T as (w' & Hw' & E' & _).
        assert (a :: m = []) by (apply (Hpf w' w); [exact Hw'|exact Hw|rewrite E', E; reflexivity]).
        discriminate.
      + apply IH. rewrite E, <- app_assoc. reflexivity.
  Qed.

  Theorem table_realizes L tbl :
    NonEmpty L -> PrefixFree L -> Coherent L -> ExactTable L tbl -> Realizes (tdec tbl) L.
  Proof.
    intros Hne Hpf Hco Ht. split.
    - unfold tdec. rewrite psearch_eq. destruct (tbl []) as [v|] eqn:T; [|reflexivity].
      exfalso. apply Ht in T as (w & Hw & E & _). exact (Hne w Hw E).
    - intros w Hw y. unfold tdec. apply (psearch_pers L tbl w y Hpf Hco Ht Hw (enc w) []). reflexivity.
  Qed.

  (** IL20, computable level, any language: the necessary conditions are
      the three code properties; with a computable exact table they are
      sufficient. *)
  Theorem table_char L :
    ((exists D, Realizes D L) -> NonEmpty L /\ PrefixFree L /\ Coherent L) /\
    (forall tbl, NonEmpty L -> PrefixFree L -> Coherent L -> ExactTable L tbl -> exists D, Realizes D L).
  Proof.
    split.
    - intros (D & H). apply (realizes_code D L H).
    - intros tbl H1 H2 H3 H4. exists (tdec tbl). apply table_realizes; assumption.
  Qed.
End Code.

Arguments blang {A W}.
Arguments encs {A W}.
Arguments Coherent {A V W}.
Arguments NonEmpty {A W}.
Arguments PrefixFree {A W}.
Arguments BPrefixFree {A}.
Arguments UD {A V W}.
Arguments dpers {A V W}.
Arguments dstrong {A V W}.
Arguments dweak {A V W}.
Arguments Realizes {A V W}.

(** ** IL17 witnesses: the layers and the premises of [code_ud]

    Symbols are booleans; a write is a pair (codeword, observation). *)

Definition bw := (list bool * nat)%type.
Definition benc : bw -> list bool := fst.
Definition bview : bw -> nat := snd.

(** Reads any non-empty input as observation 0 and closes. *)
Definition d_any : dec bool nat := fun x => match x with [] => None | _ => Some (0, []) end.
(** Refuses everything. *)
Definition d_rej : dec bool nat := fun _ => None.

Definition l_strong (w : bw) : Prop := w = ([true], 0) \/ w = ([true; false], 0) \/ w = ([false], 0).
Definition l_weak (w : bw) : Prop := w = ([], 0) \/ w = ([], 1).

Ltac pick := solve [reflexivity | left; reflexivity | right; reflexivity |
  right; left; reflexivity | right; right; reflexivity].
Ltac fa := apply Forall_forall; intros ? I; cbn in I;
  repeat (destruct I as [<-|I]; [hnf; pick|]);
  destruct I.

Theorem layer_witnesses :
  (* Strong does not give a prefix code or unique decodability. *)
  (d_any [] = None /\ (forall w, l_strong w -> dstrong benc bview d_any w) /\
   ~ PrefixFree benc l_strong /\ ~ UD benc bview l_strong) /\
  (* Weak does not even give coherence or non-empty codewords. *)
  (d_rej [] = None /\ (forall w, l_weak w -> dweak benc bview d_rej w) /\
   ~ Coherent benc bview l_weak /\ ~ NonEmpty benc l_weak /\ ~ UD benc bview l_weak).
Proof.
  split; split; [reflexivity| |reflexivity|]; split.
  - intros w [ -> | [ -> | -> ] ] y; exists []; cbn; auto.
  - split.
    + intros H. assert (E : [false] = @nil bool).
      { apply (H ([true], 0) ([true; false], 0)); [left|right; left|]; reflexivity. }
      discriminate.
    + intros H. specialize (H [([true; false], 0)] [([true], 0); ([false], 0)]).
      assert (E : map bview [([true; false], 0)] = map bview [([true], 0); ([false], 0)]).
      { apply H; [fa|fa|reflexivity]. }
      discriminate.
  - intros w _ y. exact I.
  - split; [|split].
    + intros H. assert (E : 0 = 1) by (apply (H ([], 0) ([], 1)); [left|right|]; reflexivity). discriminate.
    + intros H. apply (H ([], 0)); [left|]; reflexivity.
    + intros H. assert (E : map bview [] = map bview [([], 0)]).
      { apply H; [fa|fa|reflexivity]. }
      discriminate.
Qed.

(** Each premise of [code_ud] is needed. *)
Definition l_noempty (w : bw) : Prop := w = ([], 0).
Definition l_noprefix (w : bw) : Prop := w = ([true], 0) \/ w = ([false], 0) \/ w = ([true; false], 1).
Definition l_nocoh (w : bw) : Prop := w = ([true], 0) \/ w = ([true], 1).

Theorem code_ud_premises :
  (PrefixFree benc l_noempty /\ Coherent benc bview l_noempty /\ ~ NonEmpty benc l_noempty /\ ~ UD benc bview l_noempty) /\
  (NonEmpty benc l_noprefix /\ Coherent benc bview l_noprefix /\ ~ PrefixFree benc l_noprefix /\ ~ UD benc bview l_noprefix) /\
  (NonEmpty benc l_nocoh /\ PrefixFree benc l_nocoh /\ ~ Coherent benc bview l_nocoh /\ ~ UD benc bview l_nocoh).
Proof.
  split; [|split].
  - split; [|split; [|split]].
    + intros w1 w2 s -> -> E. exact E.
    + intros w1 w2 -> -> _. reflexivity.
    + intros H. apply (H ([], 0) eq_refl). reflexivity.
    + intros H. assert (E : map bview [] = map bview [([], 0)]).
      { apply H; [fa|fa|reflexivity]. }
      discriminate.
  - split; [|split; [|split]].
    + intros w [ -> | [ -> | -> ] ]; discriminate.
    + intros w1 w2 [ -> | [ -> | -> ] ] [ -> | [ -> | -> ] ] E; cbn in E; try discriminate; reflexivity.
    + intros H. assert (E : [false] = @nil bool).
      { apply (H ([true], 0) ([true; false], 1)); [left|right; right|]; reflexivity. }
      discriminate.
    + intros H. assert (E : map bview [([true; false], 1)] = map bview [([true], 0); ([false], 0)]).
      { apply H; [fa|fa|reflexivity]. }
      discriminate.
  - split; [|split; [|split]].
    + intros w [ -> | -> ]; discriminate.
    + intros w1 w2 s [ -> | -> ] [ -> | -> ] E; cbn in E; injection E as E; exact E.
    + intros H. assert (E : 0 = 1) by (apply (H ([true], 0) ([true], 1)); [left|right|]; reflexivity). discriminate.
    + intros H. assert (E : map bview [([true], 0)] = map bview [([true], 1)]).
      { apply H; [fa|fa|reflexivity]. }
      discriminate.
Qed.

(** Unique decodability does not give a prefix code: [{1, 10}] is
    uniquely decodable (every codeword starts with [true], so the next
    symbol decides), but [1] is a prefix of [10].  No decoder realizes it
    ([realizes_code]), so persistent interoperability needs strictly more
    than unique decodability. *)
Definition l_ud (w : bw) : Prop := w = ([true], 0) \/ w = ([true; false], 1).

Lemma l_ud_head ws : Forall l_ud ws -> encs benc ws = [] \/ exists t, encs benc ws = true :: t.
Proof.
  intros F. destruct F as [|w ws Hw _]; [left; reflexivity|right].
  destruct Hw as [ -> | -> ]; eexists; reflexivity.
Qed.

Theorem ud_not_prefix_free :
  UD benc bview l_ud /\ ~ PrefixFree benc l_ud /\ ~ exists D, Realizes benc bview D l_ud.
Proof.
  assert (Hud : UD benc bview l_ud).
  { intros ws1. induction ws1 as [|a ws1 IH]; intros ws2 F1 F2 E.
    - destruct ws2 as [|c ws2]; [reflexivity|]. inversion F2 as [|? ? Hc _]; subst.
      destruct Hc as [ -> | -> ]; discriminate.
    - inversion F1 as [|? ? Ha H1]; subst. destruct ws2 as [|c ws2]; [destruct Ha as [ -> | -> ]; discriminate|].
      inversion F2 as [|? ? Hc H2]; subst.
      destruct Ha as [ -> | -> ], Hc as [ -> | -> ]; cbn in E.
      + injection E as E. cbn. f_equal. apply IH; assumption.
      + injection E as E. exfalso. destruct (l_ud_head ws1 H1) as [E'|(t & E')]; unfold encs in E'; rewrite E' in E; discriminate.
      + injection E as E. exfalso. destruct (l_ud_head ws2 H2) as [E'|(t & E')]; unfold encs in E'; rewrite E' in E; discriminate.
      + injection E as E. cbn. f_equal. apply IH; assumption. }
  assert (Hpf : ~ PrefixFree benc l_ud).
  { intros H. assert (E : [false] = @nil bool).
    { apply (H ([true], 0) ([true; false], 1)); [left|right|]; reflexivity. }
    discriminate. }
  split; [exact Hud|split; [exact Hpf|]].
  intros (D & HD). apply Hpf, (realizes_code _ _ _ benc bview D l_ud HD).
Qed.
