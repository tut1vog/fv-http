(** * HF-II-B, common syntax of field values (HF54, RFC 9110 §5.6)

    Lists as a sender writes them and as a recipient has to take them,
    quoted strings and what they stand for, parameters.  Each is a
    relation between the meaning and the text; the readers are shown to
    find the meaning in whatever the grammar allows ([recv_iff],
    [quoted_reads], [params_read]).  Comments are in [HFVia], timestamps
    in [Conditional.http_date] and [Origin.imf_render]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules HFContext HFUri HFResource HFVia.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition DQ : byte := x22.
Definition SEMI : byte := x3b.
Definition EQ : byte := x3d.

(** ** Quoted strings (§5.6.4) *)

(** [QText s w]: between the quotes [w] stands for [s]. *)
Inductive QText : bytes -> bytes -> Prop :=
| Q_nil : QText [] []
| Q_char b s w : matches qdtext [b] -> QText s w -> QText (b :: s) (b :: w)
| Q_pair b s w : matches pair_char [b] -> QText s w -> QText (b :: s) (BSL :: b :: w).
Definition Quoted (s w : bytes) : Prop := exists t, QText s t /\ w = DQ :: t ++ [DQ].
Definition read_quoted (w : bytes) : bytes := unescape (removelast (tl w)).

Lemma one_byte r w : alpha_ok (fun _ => true) r = true -> (forall u, matches r u -> length u = 1) -> matches r w -> exists b, w = [b] /\ matches r [b].
Proof. intros _ L M. pose proof (L _ M) as E. destruct w as [|b [|c w]]; try discriminate E. eauto. Qed.
Lemma range_len lo hi u : matches (RRange lo hi) u -> length u = 1.
Proof. intros M. inversion M. reflexivity. Qed.
Lemma alts_len rs u : Forall (fun r => forall v, matches r v -> length v = 1) rs -> matches (RAlts rs) u -> rs <> [] -> length u = 1.
Proof.
  induction 1 as [|r rs H F IH]; intros M N; [congruence|]. destruct rs as [|r2 rs]; [exact (H _ M)|]. change (RAlts (r :: r2 :: rs)) with (RAlt r (RAlts (r2 :: rs))) in M.
  inversion M; subst; [exact (H _ ltac:(eassumption))|apply IH; [assumption|discriminate]].
Qed.
Ltac one := intros ? ?; eapply alts_len; [|eassumption|discriminate]; repeat constructor; intros ?; apply range_len.
Lemma qdtext_len u : matches qdtext u -> length u = 1.
Proof. revert u. unfold qdtext. one. Qed.
Lemma escaped_len u : matches pair_char u -> length u = 1.
Proof. revert u. unfold pair_char. one. Qed.

Theorem quoted_iff w : matches quoted_string w <-> exists s, Quoted s w.
Proof.
  split.
  - intros M. unfold quoted_string in M. apply seq_matches in M as (a & r & -> & A & M). apply seq_matches in M as (t & c & -> & T & C). apply char_matches in A, C. subst a c.
    assert (H : exists s, QText s t).
    { remember (RStar (RAlt qdtext quoted_pair)) as R eqn:ER. induction T as [| | | | | |r u v U _ V IH]; try discriminate ER; [exists []; constructor|].
      injection ER as ->. destruct (IH eq_refl) as (s & S). inversion U; subst.
      - destruct (one_byte qdtext u eq_refl qdtext_len ltac:(assumption)) as (b & -> & B). exists (b :: s). apply Q_char; assumption.
      - match goal with QP : matches quoted_pair _ |- _ => apply seq_matches in QP; destruct QP as (x & y & -> & QX & Y) end. apply char_matches in QX. subst x.
        destruct (one_byte pair_char y eq_refl escaped_len Y) as (b & -> & B). exists (b :: s). apply Q_pair; assumption. }
    destruct H as (s & S). exists s, t. auto.
  - intros (s & t & Q & ->). change (DQ :: t ++ [DQ]) with ([DQ] ++ t ++ [DQ]). apply MSeq; [apply char_matches; reflexivity|]. apply MSeq; [|apply char_matches; reflexivity].
    induction Q as [|b s w B _ IH|b s w B _ IH]; [apply MStarNil| |].
    + change (b :: w) with ([b] ++ w). apply MStarCons; [apply MAltL; exact B|exact IH].
    + change (BSL :: b :: w) with (([BSL] ++ [b]) ++ w). apply MStarCons; [|exact IH]. apply MAltR. apply MSeq; [apply char_matches; reflexivity|exact B].
Qed.
Lemma qd_plain b : matches qdtext [b] -> byte_eqb b x5c = false /\ byte_eqb b x22 = false.
Proof. intros M. apply matchb_spec in M. destruct b; vm_compute in M; try discriminate M; auto. Qed.
Lemma qtext_unescape s w : QText s w -> unescape w = s.
Proof.
  induction 1 as [|b s w B _ IH|b s w B _ IH]; [reflexivity| |].
  - cbn [unescape]. rewrite (proj1 (qd_plain b B)), IH. reflexivity.
  - cbn [unescape]. change (byte_eqb BSL x5c) with true. cbv iota. rewrite IH. reflexivity.
Qed.
(** A quoted pair is taken for the octet after the backslash. *)
Theorem quoted_reads s w : Quoted s w -> read_quoted w = s.
Proof. intros (t & Q & ->). unfold read_quoted. cbn [tl]. rewrite removelast_last. exact (qtext_unescape s t Q). Qed.
Corollary quoted_unique s s' w : Quoted s w -> Quoted s' w -> s = s'.
Proof. intros A B. rewrite <- (quoted_reads _ _ A). exact (quoted_reads _ _ B). Qed.
(** What can be quoted, and the way to do it with no needless backslash
    ([SenderRules.quote_string_minimal]). *)
Definition Quotable (s : bytes) : Prop := Forall (fun b => matches pair_char [b]) s.
Theorem quote_string_ok s : Quotable s -> Quoted s (quote_string s).
Proof.
  intros Q. unfold Quoted, quote_string. exists (escape_with qs_special s). split; [|reflexivity]. induction Q as [|b s B _ IH]; [constructor|]. unfold escape_with. cbn [flat_map]. destruct (qs_special b) eqn:S.
  - exact (Q_pair b s _ B IH).
  - apply (Q_char b s _); [|exact IH]. apply matchb_spec. apply matchb_spec in B. destruct b; vm_compute in B, S |- *; first [reflexivity|discriminate].
Qed.

(** ** Splitting outside quotes *)
Fixpoint qsplit (sep : byte) (q e : bool) (u : bytes) : list bytes :=
  match u with
  | [] => [[]]
  | b :: r =>
      if q then cons_hd b (if e then qsplit sep true false r else if byte_eqb b BSL then qsplit sep true true r else if byte_eqb b DQ then qsplit sep false false r else qsplit sep true false r)
      else if byte_eqb b sep then [] :: qsplit sep false false r
      else cons_hd b (qsplit sep (byte_eqb b DQ) false r)
  end.
Lemma qsplit_comma u : split_list u = qsplit COMMA false false u.
Proof.
  unfold split_list. generalize false at 2 4. generalize false. induction u as [|b u IH]; intros q e; [reflexivity|]. cbn [split_list_aux qsplit]. unfold BSL, DQ. destruct q; [destruct e; [rewrite IH; reflexivity|destruct (byte_eqb b x5c); [|destruct (byte_eqb b x22)]; rewrite IH; reflexivity]|].
  destruct (byte_eqb b COMMA); [rewrite IH; reflexivity|]. destruct (byte_eqb b x22); rewrite IH; reflexivity.
Qed.
Lemma qsplit_ne sep q e u : qsplit sep q e u <> [].
Proof. destruct u as [|b u]; [discriminate|]. cbn [qsplit]. assert (C : forall l, cons_hd b l <> []) by (intros [|? ?]; discriminate). destruct q; [apply C|]. destruct (byte_eqb b sep); [discriminate|apply C]. Qed.

(** An element of a list: some text without white space around it, whose
    separators, if any, are inside quotes. *)
Definition Whole (sep : byte) (e : bytes) : Prop := forall u, qsplit sep false false (e ++ u) = onto e (qsplit sep false false u).
Record Solid (sep : byte) (e : bytes) : Prop := mkSolid {
  so_first : exists x u, e = x :: u /\ is_sp_htab x = false;
  so_last : exists v y, e = v ++ [y] /\ is_sp_htab y = false;
  so_whole : Whole sep e
}.
Lemma whole_app sep a b : Whole sep a -> Whole sep b -> Whole sep (a ++ b).
Proof. intros A B u. rewrite <- app_assoc, A, B, onto_app. reflexivity. Qed.
Lemma whole_plain sep p : byte_eqb DQ sep = false -> Forall (fun b => byte_eqb b sep = false /\ byte_eqb b DQ = false) p -> Whole sep p.
Proof. intros _ F u. induction F as [|b p [A B] _ IH]; [reflexivity|]. cbn [List.app qsplit]. rewrite A, B, IH. reflexivity. Qed.
Lemma whole_quoted sep s w : byte_eqb DQ sep = false -> Quoted s w -> Whole sep w.
Proof.
  intros N (t & Q & ->) u. cbn [List.app qsplit]. rewrite N. change (byte_eqb DQ DQ) with true.
  assert (H : qsplit sep true false ((t ++ [DQ]) ++ u) = onto (t ++ [DQ]) (qsplit sep false false u)).
  { induction Q as [|b s w B _ IH|b s w B _ IH].
    - cbn [List.app qsplit]. change (byte_eqb DQ BSL) with false. change (byte_eqb DQ DQ) with true. reflexivity.
    - destruct (qd_plain b B) as [X Y]. cbn [List.app qsplit]. unfold BSL, DQ. rewrite X, Y. fold DQ. rewrite IH. reflexivity.
    - cbn [List.app qsplit]. change (byte_eqb BSL BSL) with true. cbv iota. rewrite IH. reflexivity. }
  rewrite H. reflexivity.
Qed.
Lemma ends_plain e : e <> [] -> Forall (fun b => is_sp_htab b = false) e -> (exists x u, e = x :: u /\ is_sp_htab x = false) /\ exists v y, e = v ++ [y] /\ is_sp_htab y = false.
Proof.
  intros N F. split; [destruct F as [|x u H F]; [congruence|eauto]|]. destruct (exists_last N) as (v & y & ->). apply Forall_app in F as [_ F]. inversion F; subst. eauto.
Qed.
Lemma solid_token e : matches token e -> Solid COMMA e /\ Solid SEMI e.
Proof.
  intros M. assert (N : e <> []) by (intros ->; apply matchb_spec in M; discriminate M).
  assert (F : Forall (fun b => is_sp_htab b = false) e).
  { pose proof (alpha_ok_sound (fun b => negb (is_sp_htab b)) token e ltac:(vm_compute; reflexivity) M) as F. eapply Forall_impl; [|exact F]. intros b H. apply negb_true_iff. exact H. }
  destruct (ends_plain e N F) as [A B].
  pose proof (alpha_ok_sound (fun b => negb (byte_eqb b COMMA) && negb (byte_eqb b SEMI) && negb (byte_eqb b DQ)) token e ltac:(vm_compute; reflexivity) M) as G.
  split; (split; [exact A|exact B|apply whole_plain; [reflexivity|]; eapply Forall_impl; [|exact G]; intros b H; rewrite !andb_true_iff, !negb_true_iff in H; tauto]).
Qed.
Lemma solid_quoted sep s w : byte_eqb DQ sep = false -> Quoted s w -> Solid sep w.
Proof.
  intros N Q. pose proof (whole_quoted sep s w N Q) as W. destruct Q as (t & _ & ->). split; [exists DQ, (t ++ [DQ]); split; reflexivity|exists (DQ :: t), DQ; split; reflexivity|exact W].
Qed.

(** ** Lists (§5.6.1)

    [Tail sep E l w]: [w] is *( OWS sep OWS [ element ] ), with the
    elements [l]. *)
Section Lists.
Variable (sep : byte) (E : bytes -> Prop).
Inductive Tail : list bytes -> bytes -> Prop :=
| T_nil : Tail [] []
| T_empty o1 o2 l w : Blank o1 -> Blank o2 -> Tail l w -> Tail l (o1 ++ sep :: o2 ++ w)
| T_elem o1 o2 e l w : Blank o1 -> Blank o2 -> E e -> Tail l w -> Tail (e :: l) (o1 ++ sep :: o2 ++ e ++ w).
(** What a recipient MUST accept: [ element ] *( OWS "," OWS [ element ] ). *)
Inductive Recv : list bytes -> bytes -> Prop :=
| R_none l w : Tail l w -> Recv l w
| R_first e l w : E e -> Tail l w -> Recv (e :: l) (e ++ w).
(** What a sender may write: element *( OWS "," OWS element ). *)
Inductive More : list bytes -> bytes -> Prop :=
| M_nil : More [] []
| M_elem o1 o2 e l w : Blank o1 -> Blank o2 -> E e -> More l w -> More (e :: l) (o1 ++ sep :: o2 ++ e ++ w).
Inductive Send : list bytes -> bytes -> Prop :=
| S_empty : Send [] []            (* #element only; 1#element has at least one *)
| S_some e l w : E e -> More l w -> Send (e :: l) (e ++ w).
Theorem send_recv l w : Send l w -> Recv l w.
Proof.
  assert (H : forall l w, More l w -> Tail l w) by (induction 1; constructor; assumption).
  intros [|e k v X M]; [apply R_none; constructor|apply R_first; auto].
Qed.

Definition pieces (l : list bytes) : list bytes := filter (fun u => negb (is_nil u)) (map trim l).
Hypothesis solid : forall e, E e -> Solid sep e.
Hypothesis sep_ink : is_sp_htab sep = false.
Hypothesis sep_dq : byte_eqb DQ sep = false.
Lemma blank_whole o : Blank o -> Whole sep o.
Proof.
  intros B. apply whole_plain; [exact sep_dq|]. eapply Forall_impl; [|exact B]. intros b H. cbv beta in H. split; apply not_true_iff_false; intros X; apply byte_eqb_eq in X; subst b; [congruence|discriminate H].
Qed.
Lemma trim_blank o : Blank o -> trim o = [].
Proof. intros B. unfold trim. rewrite <- (app_nil_r o), ltrim_blank by (exact B || exact I). reflexivity. Qed.
Lemma trim_solid e o1 o2 : Solid sep e -> Blank o1 -> Blank o2 -> trim (o1 ++ e ++ o2) = e.
Proof. intros [(x & u & E1 & X) (v & y & E2 & Y) _] A B. exact (trim_member e o1 o2 x u y v E1 X E2 Y A B). Qed.
Lemma sep_split u : qsplit sep false false (sep :: u) = [] :: qsplit sep false false u.
Proof. cbn [qsplit]. rewrite (proj2 (byte_eqb_eq sep sep) eq_refl). reflexivity. Qed.
Lemma pieces_blank o t : Blank o -> pieces (o :: t) = pieces t.
Proof. intros B. unfold pieces. cbn [map filter]. rewrite (trim_blank o B). reflexivity. Qed.
Lemma solid_ne e : Solid sep e -> negb (is_nil e) = true.
Proof. intros [(x & u & -> & _) _ _]. reflexivity. Qed.

Lemma tail_split l w : Tail l w -> exists h t, qsplit sep false false w = h :: t /\ Blank h /\ pieces t = l.
Proof.
  induction 1 as [|o1 o2 l w B1 B2 _ (h & t & S & B & P)|o1 o2 e l w B1 B2 X _ (h & t & S & B & P)].
  - exists [], []. repeat split. constructor.
  - rewrite (blank_whole o1 B1), sep_split, (blank_whole o2 B2), S, !onto_cons, app_nil_r. exists o1, ((o2 ++ h) :: t). split; [reflexivity|]. split; [exact B1|].
    rewrite pieces_blank by (apply Forall_app; auto). exact P.
  - pose proof (solid e X) as SE. rewrite (blank_whole o1 B1), sep_split, (blank_whole o2 B2), (so_whole _ _ SE), S, !onto_cons, app_nil_r. exists o1, ((o2 ++ e ++ h) :: t). split; [reflexivity|]. split; [exact B1|].
    unfold pieces. cbn [map filter]. rewrite (trim_solid e o2 h SE B2 B), (solid_ne e SE). fold (pieces t). rewrite P. reflexivity.
Qed.
(** The reader finds the elements, whatever white space and however many
    empty elements there are. *)
Theorem recv_reads l w : Recv l w -> pieces (qsplit sep false false w) = l.
Proof.
  intros [k v T|e k v X T]; destruct (tail_split k v T) as (h & t & S & B & P).
  - rewrite S, pieces_blank by exact B. exact P.
  - pose proof (solid e X) as SE. rewrite (so_whole _ _ SE), S, onto_cons. unfold pieces. cbn [map filter]. pose proof (trim_solid e [] h SE (Forall_nil _) B) as TE. cbn [List.app] in TE.
    rewrite TE, (solid_ne e SE). fold (pieces t). rewrite P. reflexivity.
Qed.

(** And back: a value without white space around it whose elements are
    all legal is such a list. *)
Lemma qsplit_join q e u : exists h t, qsplit sep q e u = h :: t /\ u = h ++ flat_map (cons sep) t.
Proof.
  revert q e. induction u as [|b u IH]; intros q e; [exists [], []; auto|]. cbn [qsplit]. destruct q.
  - assert (H : exists q' e', (if e then qsplit sep true false u else if byte_eqb b BSL then qsplit sep true true u else if byte_eqb b DQ then qsplit sep false false u else qsplit sep true false u) = qsplit sep q' e' u)
      by (destruct e; [eauto|destruct (byte_eqb b BSL); [eauto|destruct (byte_eqb b DQ); eauto]]).
    destruct H as (q' & e' & ->). destruct (IH q' e') as (h & t & -> & U). exists (b :: h), t. split; [reflexivity|]. cbn [List.app]. rewrite <- U. reflexivity.
  - destruct (byte_eqb b sep) eqn:B.
    + apply byte_eqb_eq in B. subst b. destruct (IH false false) as (h & t & -> & U). exists [], (h :: t). split; [reflexivity|]. cbn [List.app flat_map]. rewrite <- U. reflexivity.
    + destruct (IH (byte_eqb b DQ) false) as (h & t & -> & U). exists (b :: h), t. split; [reflexivity|]. cbn [List.app]. rewrite <- U. reflexivity.
Qed.
Lemma ltrim_parts u : exists o, Blank o /\ u = o ++ ltrim u.
Proof. induction u as [|b u (o & B & E1)]; [exists []; split; [constructor|reflexivity]|]. cbn [ltrim]. destruct (is_sp_htab b) eqn:X; [exists (b :: o); split; [constructor; assumption|cbn; congruence]|exists []; split; [constructor|reflexivity]]. Qed.
Lemma trim_parts u : exists o1 o2, Blank o1 /\ Blank o2 /\ u = o1 ++ trim u ++ o2.
Proof.
  destruct (ltrim_parts u) as (o1 & B1 & E1). destruct (ltrim_parts (rev (ltrim u))) as (o2 & B2 & E2). exists o1, (rev o2). split; [exact B1|]. split; [apply Forall_rev; exact B2|].
  unfold trim, rtrim. rewrite <- rev_app_distr, <- E2, rev_involutive. exact E1.
Qed.
Lemma tail_build t : Forall E (pieces t) -> forall o, Blank o -> exists w b, o ++ flat_map (cons sep) t = w ++ b /\ Blank b /\ Tail (pieces t) w.
Proof.
  induction t as [|p t IH]; intros F o B; [exists [], o; rewrite app_nil_r; split; [reflexivity|split; [exact B|constructor]]|]. destruct (trim_parts p) as (o1 & o2 & B1 & B2 & P). unfold pieces in F |- *. cbn [map filter] in F |- *.
  destruct (trim p) as [|x q] eqn:T; cbn [is_nil negb] in F |- *.
  - destruct (IH F (o1 ++ o2)) as (w & b & W & Bb & Tl); [apply Forall_app; auto|]. exists (o ++ sep :: [] ++ w), b. split; [|split; [exact Bb|apply T_empty; [exact B|constructor|exact Tl]]].
    cbn [flat_map List.app]. rewrite <- app_assoc. cbn [List.app]. rewrite <- W, P at 1. rewrite <- !app_assoc. reflexivity.
  - pose proof (Forall_inv F) as X; pose proof (Forall_inv_tail F) as F'. destruct (IH F' o2 B2) as (w & b & W & Bb & Tl). exists (o ++ sep :: o1 ++ (x :: q) ++ w), b. split; [|split; [exact Bb|apply T_elem; assumption]].
    cbn [flat_map]. rewrite P at 1. repeat (rewrite <- !app_assoc; cbn [List.app]). rewrite <- W. reflexivity.
Qed.
Lemma trimmed_end w b : trim (w ++ b) = w ++ b -> Blank b -> b = [].
Proof.
  intros T B. destruct b as [|x b] using rev_ind; [reflexivity|exfalso]. clear IHb. apply Forall_app in B as [_ B]. inversion B as [|? ? X _]; subst.
  rewrite app_assoc in T. revert T. generalize (w ++ b) as u. intros u T. destruct (trim_parts (u ++ [x])) as (o1 & o2 & _ & _ & _).
  assert (L : length (trim (u ++ [x])) < length (u ++ [x])); [|rewrite T in L; lia]. unfold trim, rtrim.
  assert (LL : forall k, length (ltrim k) <= length k) by (induction k as [|c k IH]; cbn [ltrim]; [lia|destruct (is_sp_htab c); cbn; lia]).
  rewrite length_rev. assert (A : exists k, ltrim (u ++ [x]) = k ++ [x] \/ ltrim (u ++ [x]) = []).
  { clear -X. induction u as [|c u (k & [IH|IH])]; cbn [List.app ltrim]; [rewrite X; exists []; auto| |]; (destruct (is_sp_htab c); [exists k; auto|exists (c :: u); left; reflexivity]). }
  destruct A as (k & [A|A]).
  - pose proof (LL (u ++ [x])) as Z. rewrite A in Z |- *. rewrite rev_app_distr. cbn [rev List.app ltrim]. rewrite X. pose proof (LL (rev k)) as Y. rewrite length_rev in Y. rewrite length_app in Z. cbn in Z. lia.
  - rewrite A. cbn. rewrite length_app. cbn. lia.
Qed.
Theorem recv_iff l w : trim w = w -> (Recv l w <-> pieces (qsplit sep false false w) = l /\ Forall E l).
Proof.
  intros T. split.
  - intros R. split; [exact (recv_reads l w R)|]. assert (H : forall k v, Tail k v -> Forall E k) by (induction 1; auto). destruct R; [eauto|constructor; eauto].
  - intros [P F]. destruct (qsplit_join false false w) as (h & t & S & W). rewrite S in P. destruct (trim_parts h) as (o1 & o2 & B1 & B2 & H). unfold pieces in P. cbn [map filter] in P.
    destruct (trim h) as [|x q] eqn:TH; cbn [is_nil negb] in P; fold (pieces t) in P; subst l.
    + destruct (tail_build t F h) as (v & b & V & Bb & Tl); [rewrite H; apply Forall_app; auto|]. rewrite <- W in V. rewrite V in T. pose proof (trimmed_end v b T Bb) as ->. rewrite V, app_nil_r. apply R_none. exact Tl.
    + pose proof (Forall_inv F) as X; pose proof (Forall_inv_tail F) as F'. destruct (tail_build t F' o2 B2) as (v & b & V & Bb & Tl). assert (O : o1 = []).
      { destruct o1 as [|c o1]; [reflexivity|exfalso]. pose proof (Forall_inv B1) as Y. cbv beta in Y. rewrite W, H in T. cbn [List.app] in T. apply (f_equal (@length byte)) in T.
        unfold trim, rtrim in T. rewrite length_rev in T. cbn [ltrim] in T. rewrite Y in T.
        assert (LL : forall k, length (ltrim k) <= length k) by (clear; induction k as [|c k IH]; cbn [ltrim]; [lia|destruct (is_sp_htab c); cbn; lia]).
        match type of T with length (ltrim (rev (ltrim ?a))) = _ => pose proof (LL (rev (ltrim a))) as Z1; pose proof (LL a) as Z2 end. rewrite length_rev in Z1. cbn [length] in T. lia. }
      subst o1. change (h = (x :: q) ++ o2) in H. assert (V' : w = ((x :: q) ++ v) ++ b) by (rewrite W, H, <- !app_assoc; exact (f_equal (app (x :: q)) V)).
      rewrite V' in T. pose proof (trimmed_end _ b T Bb) as ->. rewrite V', app_nil_r. apply R_first; assumption.
Qed.

(** Joined with a comma and one space, as [SenderRules.join_list] does. *)
End Lists.
Theorem join_sends (E : bytes -> Prop) l : Forall E l -> Send COMMA E l (join_list l).
Proof.
  destruct 1 as [|e l' X F]; [constructor|]. assert (H : forall e, exists w, join_list (e :: l') = e ++ w /\ More COMMA E l' w).
  { clear e X. induction F as [|e2 l X _ IH]; intros e; [exists []; split; [symmetry; apply app_nil_r|constructor]|]. destruct (IH e2) as (w & J & M).
    exists ([] ++ COMMA :: [SP] ++ e2 ++ w). split; [change (join_list (e :: e2 :: l)) with (e ++ [COMMA; SP] ++ join_list (e2 :: l)); rewrite J; reflexivity|].
    apply M_elem; [constructor|repeat constructor|exact X|exact M]. }
  destruct (H e) as (w & -> & M). apply S_some; assumption.
Qed.
(** For the general reader of this development. *)
Corollary recv_elems (E : bytes -> Prop) l w : (forall e, E e -> Solid COMMA e) -> trim w = w -> (Recv COMMA E l w <-> list_elems [w] = l /\ Forall E l).
Proof.
  intros S T. rewrite (recv_iff COMMA E S eq_refl eq_refl l w T). unfold list_elems, pieces. cbn [flat_map]. rewrite app_nil_r, qsplit_comma. tauto.
Qed.

(** *** White space (§5.6.3)

    A sender SHOULD write optional white space as one space or leave it
    out, and required white space as one space. *)
Inductive Tight : list bytes -> bytes -> Prop :=
| TG_nil : Tight [] []
| TG_elem o e l w : o = [] \/ o = [SP] -> Tight l w -> Tight (e :: l) (COMMA :: o ++ e ++ w).
Definition Tidy (l : list bytes) (w : bytes) : Prop := match l with [] => w = [] | e :: r => exists u, w = e ++ u /\ Tight r u end.
Definition SendList (lv : level) (E : bytes -> Prop) (l : list bytes) (w : bytes) : Prop := Send COMMA E l w /\ (lv = Should -> Tidy l w).
Theorem join_tidy (E : bytes -> Prop) l : Forall E l -> SendList Should E l (join_list l).
Proof.
  intros F. split; [apply join_sends; exact F|]. intros _. destruct l as [|e l]; [reflexivity|]. clear F. revert e. induction l as [|a l IH]; intros e.
  - exists []. split; [symmetry; apply app_nil_r|constructor].
  - destruct (IH a) as (u & W & T). exists (COMMA :: [SP] ++ a ++ u). split; [change (join_list (e :: a :: l)) with (e ++ COMMA :: SP :: join_list (a :: l)); rewrite W; reflexivity|constructor; auto].
Qed.
Lemma tail_all E l w : Tail COMMA E l w -> Forall E l.
Proof. induction 1; auto. Qed.
(** And a recipient may write any list that way before it uses it or passes
    it on: the members are the same. *)
Theorem respaced (E : bytes -> Prop) l w : (forall e, E e -> Solid COMMA e) -> Recv COMMA E l w -> SendList Should E l (join_list l) /\ list_elems [join_list l] = l /\ list_elems [w] = l.
Proof.
  intros SO R. assert (F : Forall E l) by (destruct R as [l w T|e l w H T]; [|constructor; [exact H|]]; exact (tail_all _ _ _ T)).
  assert (G : forall w', Recv COMMA E l w' -> list_elems [w'] = l).
  { intros w' R'. pose proof (recv_reads COMMA E SO eq_refl eq_refl l w' R') as P. unfold list_elems. cbn [flat_map]. rewrite app_nil_r, qsplit_comma. exact P. }
  split; [exact (join_tidy E l F)|]. split; [apply G, send_recv, join_sends, F|exact (G w R)].
Qed.

(** ** Parameters (§5.6.6)

      parameters = *( OWS ";" OWS [ parameter ] )
      parameter  = token "=" ( token / quoted-string ) *)
Definition PValue (v w : bytes) : Prop := (matches token w /\ v = w) \/ Quoted v w.
Definition Param (n v w : bytes) : Prop := matches token n /\ exists x, PValue v x /\ w = n ++ EQ :: x.
Definition Params (l : list (bytes * bytes)) (w : bytes) : Prop :=
  exists ps, Forall2 (fun nv p => Param (fst nv) (snd nv) p) l ps /\ Tail SEMI (fun p => exists n v, Param n v p) ps w.
Definition read_value (x : bytes) : bytes := match x with b :: _ => if byte_eqb b DQ then read_quoted x else x | [] => [] end.
Definition read_param (p : bytes) : bytes * bytes := match split_first EQ p with Some (n, x) => (n, read_value x) | None => (p, []) end.
Definition read_params (w : bytes) : list (bytes * bytes) := map read_param (pieces (qsplit SEMI false false w)).

Lemma pvalue_reads v x : PValue v x -> read_value x = v.
Proof.
  intros [[M ->]|Q].
  - pose proof (alpha_ok_sound (fun b => negb (byte_eqb b DQ)) token x ltac:(vm_compute; reflexivity) M) as F. destruct F as [|b x H _]; [reflexivity|]. cbn [read_value]. apply negb_true_iff in H. rewrite H. reflexivity.
  - pose proof (quoted_reads v x Q) as R. destruct Q as (t & _ & ->). exact R.
Qed.
(** The value is the same in either form. *)
Theorem token_or_quoted v : matches token v -> exists w w', PValue v w /\ PValue v w' /\ w <> w' /\ read_value w = read_value w'.
Proof.
  intros M. assert (Q : Quotable v).
  { pose proof (alpha_ok_sound (fun b => matchb pair_char [b]) token v ltac:(vm_compute; reflexivity) M) as F. eapply Forall_impl; [|exact F]. intros b H. apply matchb_spec. exact H. }
  exists v, (quote_string v). assert (P1 : PValue v v) by (left; auto). assert (P2 : PValue v (quote_string v)) by (right; exact (quote_string_ok v Q)).
  split; [exact P1|]. split; [exact P2|]. split; [|rewrite (pvalue_reads _ _ P1), (pvalue_reads _ _ P2); reflexivity].
  intros X. rewrite X in M. pose proof (alpha_ok_sound (fun b => negb (byte_eqb b DQ)) token _ ltac:(vm_compute; reflexivity) M) as F. inversion F as [|? ? H _]. discriminate H.
Qed.
Lemma param_reads n v p : Param n v p -> read_param p = (n, v).
Proof.
  intros (N & x & V & ->). unfold read_param. rewrite split_first_app; [rewrite (pvalue_reads _ _ V); reflexivity|]. apply (no_char EQ token); [vm_compute; reflexivity|exact N].
Qed.
Lemma solid_param n v p : Param n v p -> Solid SEMI p.
Proof.
  intros (N & x & V & ->). destruct (solid_token n N) as [_ [(b & u & En & B) _ WN]].
  assert (SX : Solid SEMI x) by (destruct V as [[M _]|Q]; [apply solid_token; exact M|exact (solid_quoted SEMI v x eq_refl Q)]).
  destruct SX as [_ (k & y & Ex & Y) WX]. split.
  - exists b, (u ++ EQ :: x). rewrite En. auto.
  - exists (n ++ EQ :: k), y. rewrite Ex, <- app_assoc. auto.
  - change (EQ :: x) with ([EQ] ++ x). apply whole_app; [exact WN|]. apply whole_app; [|exact WX]. apply whole_plain; [reflexivity|]. repeat constructor.
Qed.
Theorem params_read l w : Params l w -> read_params w = l.
Proof.
  intros (ps & F & T). unfold read_params. rewrite (recv_reads SEMI _ (fun p H => match H with ex_intro _ n (ex_intro _ v P) => solid_param n v p P end) eq_refl eq_refl ps w (R_none _ _ _ _ T)).
  clear T. induction F as [|[n v] p l ps P _ IH]; [reflexivity|]. cbn [map]. rewrite (param_reads _ _ _ P), IH. reflexivity.
Qed.

(** *** Bad white space (§5.6.3)

    Where a grammar has BWS around the "=" (auth-param, §11.2, and
    transfer-parameter, RFC 9112 §7) a recipient takes it out; what a
    sender writes is a [Param], with none. *)
Definition BadParam (n v w : bytes) : Prop := matches token n /\ exists o1 o2 x, Blank o1 /\ Blank o2 /\ PValue v x /\ w = n ++ o1 ++ EQ :: o2 ++ x.
Definition read_bad_param (p : bytes) : bytes * bytes := match split_first EQ p with Some (n, x) => (trim n, read_value (trim x)) | None => (trim p, []) end.
Lemma trim_between e o1 o2 : Solid SEMI e -> Blank o1 -> Blank o2 -> trim (o1 ++ e ++ o2) = e.
Proof. apply trim_solid. Qed.
Theorem bad_white_space n v w : BadParam n v w -> read_bad_param w = (n, v) /\ exists w', Param n v w' /\ read_bad_param w' = (n, v).
Proof.
  assert (R : forall w, BadParam n v w -> read_bad_param w = (n, v)).
  { intros u (N & o1 & o2 & x & B1 & B2 & V & ->). unfold read_bad_param. rewrite app_assoc, split_first_app.
    - assert (SX : Solid SEMI x) by (destruct V as [[M _]|Q]; [apply solid_token; exact M|exact (solid_quoted SEMI v x eq_refl Q)]).
      pose proof (trim_between n [] o1 (proj2 (solid_token n N)) (Forall_nil _) B1) as T1. pose proof (trim_between x o2 [] SX B2 (Forall_nil _)) as T2.
      cbn [List.app] in T1. rewrite app_nil_r in T2. rewrite T1, T2, (pvalue_reads _ _ V). reflexivity.
    - intros I. apply in_app_iff in I as [I|I]; [exact (no_char EQ token n ltac:(vm_compute; reflexivity) N I)|]. unfold Blank in B1. rewrite Forall_forall in B1. discriminate (B1 _ I). }
  intros H. split; [exact (R w H)|]. destruct H as (N & o1 & o2 & x & _ & _ & V & _). exists (n ++ EQ :: x). split; [split; [exact N|exists x; auto]|].
  apply R. split; [exact N|]. exists [], [], x. repeat split; [constructor|constructor|exact V].
Qed.

(** ** The examples of the RFC *)
Definition Token (e : bytes) : Prop := matches token e.
Example list_values : list_elems [B "foo,bar"] = [B "foo"; B "bar"] /\ list_elems [B "foo ,bar,"] = [B "foo"; B "bar"] /\ list_elems [B "foo , ,bar,charlie"] = [B "foo"; B "bar"; B "charlie"] /\
  list_elems [B ""] = [] /\ list_elems [B ","] = [] /\ list_elems [B ",   ,"] = [].
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma last_tail (a u : bytes) d : u <> [] -> last (a ++ u) d = last u d.
Proof. intros N. destruct (exists_last N) as (v & y & ->). rewrite app_assoc, !last_last. reflexivity. Qed.
Example list_ok : Recv COMMA Token [B "foo"; B "bar"] (B "foo ,bar,") /\ ~ Send COMMA Token [B "foo"; B "bar"] (B "foo ,bar,").
Proof.
  split; [apply recv_elems; [intros e M; apply solid_token; exact M|reflexivity|split; [vm_compute; reflexivity|repeat constructor; apply matchb_spec; vm_compute; reflexivity]]|].
  intros S. assert (G : forall l w, Send COMMA Token l w -> last w x61 <> COMMA); [|exact (G _ _ S eq_refl)]. clear S.
  assert (LT : forall e u, Token e -> last u x61 <> COMMA -> last (e ++ u) x61 <> COMMA).
  { intros e u M L. destruct u as [|b u]; [|rewrite last_tail by discriminate; exact L]. rewrite app_nil_r. destruct (solid_token e M) as [[_ (v & y & -> & _) _] _]. rewrite last_last. intros ->.
    apply (no_char COMMA token) in M; [|vm_compute; reflexivity]. apply M. apply in_or_app. right. left. reflexivity. }
  intros l w [|e k v X M]; [discriminate|]. apply LT; [exact X|]. induction M as [|o1 o2 e2 k v _ _ X2 _ IH]; [discriminate|]. rewrite app_comm_cons, app_assoc, last_tail; [exact (LT e2 v X2 IH)|].
  destruct (solid_token e2 X2) as [[(x & u & -> & _) _ _] _]. discriminate.
Qed.
Example params_example : read_params (B " ; charset=utf-8;;title=""a;\""b""") = [(B "charset", B "utf-8"); (B "title", B "a;""b")].
Proof. vm_compute. reflexivity. Qed.
