(** * HF-II-A, normalization, equivalence and origin (HF44, HF45, RFC 9110 §4.2.3, §4.3.1)

    [ident]: what an http or https URI identifies, once normalized: an
    origin, and a path and a query in its namespace.  [Equivalent] URIs
    have the same; [equivalent_iff] says what that allows to differ. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFResource SpRun Range H1Ser HFPercent.
Import ListNotations.

(** ** Dot segments of a normalized path *)

(** Any property that holds piece by piece survives §5.2.4. *)
Section Dots.
Variable P : bytes -> Prop.
Hypothesis P_nil : P [].
Hypothesis P_split : forall a b, P (a ++ SLASH :: b) -> P a /\ P b.
Hypothesis P_join : forall a b, P a -> P b -> P (a ++ b).
Hypothesis P_slash : P [SLASH].
Lemma P_cons b : P b -> P (SLASH :: b).
Proof. intros H. exact (P_join [SLASH] b P_slash H). Qed.
Lemma rds_keeps n : forall i out, P i -> Forall P out -> Forall P (rds n i out).
Proof.
  induction n as [|n IH]; intros i out I O; [exact O|]. cbn [rds]. destruct i as [|c r]; [exact O|].
  destruct (strip (B "../") (c :: r)) as [t|] eqn:A1. { apply strip_app in A1. rewrite A1 in I. apply IH; [exact (proj2 (P_split [x2e; x2e] t I))|exact O]. }
  destruct (strip (B "./") (c :: r)) as [t|] eqn:A2. { apply strip_app in A2. rewrite A2 in I. apply IH; [exact (proj2 (P_split [x2e] t I))|exact O]. }
  destruct (strip (B "/./") (c :: r)) as [t|] eqn:B1.
  { apply strip_app in B1. rewrite B1 in I. apply IH; [exact (P_cons t (proj2 (P_split [x2f; x2e] t I)))|exact O]. }
  destruct (strip (B "/../") (c :: r)) as [t|] eqn:C1.
  { apply strip_app in C1. rewrite C1 in I. apply IH; [exact (P_cons t (proj2 (P_split [x2f; x2e; x2e] t I)))|apply tl_forall; exact O]. }
  destruct (bytes_eqb (c :: r) (B "/.")); [apply IH; assumption|]. destruct (bytes_eqb (c :: r) (B "/..")); [apply IH; [exact P_slash|apply tl_forall; exact O]|].
  destruct (_ || _); [exact O|]. destruct (to_slash r) as [s z] eqn:T. apply to_slash_join in T as (-> & _ & Z).
  destruct Z as [->|(t & ->)].
  - rewrite app_nil_r in I. apply IH; [exact P_nil|constructor; assumption].
  - destruct (P_split (c :: s) t I) as [X Y]. apply IH; [exact (P_cons t Y)|constructor; assumption].
Qed.
Lemma remove_dots_keeps p : P p -> P (remove_dots p).
Proof.
  intros I. unfold remove_dots. assert (F : Forall P (rev (rds (S (length p)) p []))) by (apply Forall_rev, rds_keeps; [exact I|constructor]).
  induction F as [|x l X _ IH]; [exact P_nil|]. cbn [concat]. apply P_join; assumption.
Qed.
End Dots.

(** In normal form already: every item is what [norm_item] makes of it, and
    escapes are written in capitals. *)
Definition Normal (f : byte -> byte) (u : bytes) : Prop :=
  PctOk u /\ Forall (fun i => norm_item f i = i) (items u) /\ flat_map show (items u) = u.
Lemma normal_fix f u : Normal f u -> pnorm f u = u.
Proof.
  intros (_ & F & S). unfold pnorm. replace (map (norm_item f) (items u)) with (items u); [exact S|].
  clear S. induction F as [|i l E _ IH]; [reflexivity|]. cbn [map]. rewrite E, <- IH. reflexivity.
Qed.
Lemma pnorm_normal f u : Fold f -> PctOk u -> Normal f (pnorm f u).
Proof.
  intros F N. split; [apply pnorm_pct; assumption|]. rewrite items_pnorm by assumption. split; [|reflexivity].
  apply Forall_forall. intros i I. apply in_map_iff in I as (j & <- & _). apply norm_item_idem. exact F.
Qed.
Lemma show_len l u : l = items u -> length (flat_map show l) = length u.
Proof.
  intros ->. pattern u; apply items_ind; clear u; [reflexivity|intros c r E IH|intros h1 h2 v r X IH].
  - rewrite E. cbn [flat_map show List.app length]. rewrite IH. reflexivity.
  - rewrite (items_esc _ _ v _ X). cbn [flat_map show List.app length]. rewrite IH. reflexivity.
Qed.
Lemma app_same_len {A} (a b c d : list A) : a ++ b = c ++ d -> length a = length c -> a = c /\ b = d.
Proof.
  revert c. induction a as [|x a IH]; intros [|y c] E L; try discriminate L; [auto|]. cbn in *. injection E as -> E. destruct (IH c E ltac:(lia)) as [-> ->]. auto.
Qed.
Lemma normal_split f a b : Normal f (a ++ SLASH :: b) -> Normal f a /\ Normal f b.
Proof.
  intros (N & F & S). unfold PctOk in N. rewrite items_app_nohex in * by (reflexivity || discriminate). rewrite flat_map_app in S.
  destruct (app_same_len _ _ _ _ S (show_len _ a eq_refl)) as [S1 S2]. injection S2 as S2. apply Forall_app in F as [F1 F2]. inversion F2; subst.
  split; (split; [intros I; apply N; apply in_or_app; cbn; tauto|auto]).
Qed.
Lemma normal_join f a b : Normal f a -> Normal f b -> Normal f (a ++ b).
Proof.
  intros (N1 & F1 & S1) (N2 & F2 & S2). split; [apply pct_app; assumption|]. rewrite items_app by exact N1.
  split; [apply Forall_app; auto|]. rewrite flat_map_app, S1, S2. reflexivity.
Qed.

(** §4.2.3: no dot segments, and "/" for the empty path. *)
Definition path_norm (p : bytes) : bytes := match remove_dots (pnorm same_byte p) with [] => [SLASH] | r => r end.

Lemma slash_normal : Normal same_byte [SLASH].
Proof. split; [intros [E|[]]; discriminate E|]. split; [repeat constructor|reflexivity]. Qed.
Lemma path_norm_normal p : PctOk p -> Normal same_byte (path_norm p).
Proof.
  intros N. assert (H : Normal same_byte (remove_dots (pnorm same_byte p))).
  { apply remove_dots_keeps; [split; [intros []|split; [constructor|reflexivity]]|apply normal_split|apply normal_join|exact slash_normal|].
    apply pnorm_normal; [exact fold_same|exact N]. }
  unfold path_norm. destruct (remove_dots _); [exact slash_normal|exact H].
Qed.
Lemma pnorm_rooted p : Rooted p -> Rooted (pnorm same_byte p).
Proof. intros [->|(r & ->)]; [left; reflexivity|right]. unfold pnorm. rewrite items_lit by discriminate. eexists. reflexivity. Qed.
Theorem path_norm_idem p : Rooted p -> PctOk p -> path_norm (path_norm p) = path_norm p.
Proof.
  intros R N. unfold path_norm at 1. rewrite (normal_fix _ _ (path_norm_normal p N)). unfold path_norm.
  pose proof (remove_dots_idem _ (pnorm_rooted p R)) as I. destruct (remove_dots (pnorm same_byte p)) as [|c r] eqn:E; [reflexivity|]. rewrite I. reflexivity.
Qed.

(** ** Origin (HF45, §4.3.1) *)
Record origin := mkOrigin { o_scheme : scheme; o_host : bytes; o_port : nat }.
Definition host_norm (h : bytes) : bytes := pnorm lower_byte h.
(** The number: leading zeros do not count, and none, or an empty one, is
    the scheme's default. *)
Definition port_num (sc : scheme) (p : option bytes) : nat :=
  match p with None | Some [] => port_of_scheme sc | Some d => decimal_value d end.
Definition origin_of (u : uref) : option origin :=
  match u_sch u, u_auth u with
  | Some s, Some a => match scheme_of s with
                      | Some sc => let x := parse_auth a in Some (mkOrigin sc (host_norm (a_host x)) (port_num sc (a_port x)))
                      | None => None end
  | _, _ => None
  end.
Definition SameOrigin (u v : uref) : Prop := exists o, origin_of u = Some o /\ origin_of v = Some o.

Definition origin_eq_dec (a b : origin) : {a = b} + {a <> b}.
Proof. decide equality; [apply Nat.eq_dec|apply (list_eq_dec Byte.byte_eq_dec)|decide equality]. Defined.
Theorem same_origin_dec u v : {SameOrigin u v} + {~ SameOrigin u v}.
Proof.
  destruct (origin_of u) as [o|] eqn:U; [|right; intros (o & E & _); congruence]. destruct (origin_of v) as [o'|] eqn:V; [|right; intros (o' & _ & E); congruence].
  destruct (origin_eq_dec o o') as [->|N]; [left; exists o'; auto|right; intros (o2 & E1 & E2); congruence].
Qed.
(** Distinct if scheme, host or port differ; so http and https never share
    one (§4.2.2). *)
Theorem scheme_separates u v : SameOrigin u v -> forall s t, u_sch u = Some s -> u_sch v = Some t -> scheme_of s = scheme_of t.
Proof.
  intros (o & U & V) s t S T. unfold origin_of in *. rewrite S in U. rewrite T in V. destruct (u_auth u), (u_auth v); try discriminate.
  destruct (scheme_of s), (scheme_of t); try discriminate. congruence.
Qed.

(** ** What a URI identifies (HF44, §4.2.3) *)
Record ident := mkIdent { i_origin : origin; i_path : bytes; i_query : option bytes }.
Definition query_norm (q : option bytes) : option bytes := match q with Some q => Some (pnorm same_byte q) | None => None end.
Definition ident_of (u : uref) : option ident :=
  match origin_of u with Some o => Some (mkIdent o (path_norm (u_path u)) (query_norm (u_qry u))) | None => None end.
(** Equivalent after normalization.  The fragment is not part of the target
    (§7.1), nor is the userinfo of an http URI. *)
Definition Equivalent (u v : uref) : Prop := exists i, ident_of u = Some i /\ ident_of v = Some i.

(** The normal form as a URI: names in lower case, the port only if it is
    not the default. *)
Definition port_text (o : origin) : option bytes := if o_port o =? port_of_scheme (o_scheme o) then None else Some (dec (o_port o)).
Definition canonical (i : ident) : uref :=
  let o := i_origin i in mkRef (Some (scheme_name (o_scheme o))) (Some (print_hp (o_host o) (port_text o))) (i_path i) (i_query i) None.

Lemma http_ident ui u : HttpUri ui u -> exists i, ident_of u = Some i.
Proof. intros [(s & sc & S & SC) (a & A & _) _ _]. unfold ident_of, origin_of. rewrite S, A, SC. eauto. Qed.

(** Characters with a meaning of their own do not appear. *)
Lemma in_pnorm f u c : Fold f -> is_unres c = false -> is_hexdig c = false -> c <> PCT -> In c (pnorm f u) -> In c u.
Proof.
  intros F U H N. unfold pnorm. pattern u; apply items_ind; clear u; [intros []|intros x r E IH|intros h1 h2 v r X IH].
  - rewrite E. cbn [map norm_item flat_map show List.app]. intros [I|I]; [left|right; auto]. subst c. symmetry. apply (fo_other f F). exact U.
  - rewrite (items_esc _ _ v _ X). cbn [map norm_item flat_map]. intros I. apply in_app_or in I as [I|I]; [exfalso|right; right; right; auto].
    destruct (is_unres v) eqn:V; cbn [show] in I.
    + destruct I as [I|[]]. apply (fo_unres f F) in V. congruence.
    + assert (HC : forall n, is_hexdig (hex_char n) = true) by (intros n; do 16 (destruct n as [|n]; [reflexivity|]); destruct n; reflexivity).
      destruct I as [I|[I|[I|[]]]]; [congruence|..]; rewrite <- I, HC in H; discriminate H.
Qed.
Lemma host_norm_text h : HostText h -> HostText (host_norm h).
Proof.
  intros [H|(w & ->)].
  - left. intros I. apply H. apply (in_pnorm lower_byte); [exact fold_lower|reflexivity|reflexivity|discriminate|exact I].
  - right. unfold host_norm, pnorm. rewrite items_app_nohex by (reflexivity || discriminate). rewrite map_app, flat_map_app. cbn [items map norm_item flat_map show List.app].
    eexists. reflexivity.
Qed.
Lemma parse_hp h p : ~ In x40 h -> HostText h -> match p with Some d => Digits d | None => True end -> parse_auth (print_hp h p) = mkAuth None h p.
Proof.
  intros N H D. unfold parse_auth. destruct (split_first x40 (print_hp h p)) as [[l r]|] eqn:E; [|rewrite split_print_hp by assumption; reflexivity].
  exfalso. apply split_first_spec in E. assert (I : In x40 (print_hp h p)) by (rewrite E; apply in_or_app; right; left; reflexivity).
  unfold print_hp in I. apply in_app_or in I as [I|I]; [exact (N I)|]. destruct p as [d|]; [|destruct I]. cbn in I. destruct I as [I|I]; [discriminate I|].
  unfold Digits in D. rewrite Forall_forall in D. specialize (D _ I). discriminate D.
Qed.
(** *** The triple of §4.3.1, and this one (HF-F29, HF-Q23)

    §4.3.1 itself only lowers the case of the host and takes the zeros off
    the port: [origin_lit].  [origin_of] takes an escaped unreserved
    character in the host for the character as well, as normalization may
    (§4.2.3).  That is a choice of this model: it is [origin_lit] after
    one preprocessing step, [unescaped] ([origin_layers]).  A component
    that skips the step finds fewer origins equal, never more
    ([origin_lit_same]). *)
Definition origin_lit (u : uref) : option origin :=
  match u_sch u, u_auth u with
  | Some s, Some a => match scheme_of s with
                      | Some sc => let x := parse_auth a in Some (mkOrigin sc (lower (a_host x)) (port_num sc (a_port x)))
                      | None => None end
  | _, _ => None
  end.
Definition SameOriginLit (u v : uref) : Prop := exists o, origin_lit u = Some o /\ origin_lit v = Some o.
Definition unescaped (u : uref) : uref :=
  mkRef (u_sch u) (match u_auth u with Some a => let x := parse_auth a in Some (print_hp (pnorm same_byte (a_host x)) (a_port x)) | None => None end) (u_path u) (u_qry u) (u_frag u).

Definition low_item (i : item) : item := match i with Lit c => Lit (lower_byte c) | Esc v => Esc v end.
Lemma hex_octet_lower a b : hex_octet (lower_byte a) (lower_byte b) = hex_octet a b.
Proof.
  assert (H : forall c, is_hexdig (lower_byte c) = is_hexdig c /\ (is_hexdig c = true -> hex_digit_value (lower_byte c) = hex_digit_value c)) by (intros c; destruct c; vm_compute; (split; [reflexivity|intros H; first [reflexivity|discriminate H]])).
  unfold hex_octet. rewrite (proj1 (H a)), (proj1 (H b)). destruct (is_hexdig a) eqn:A; [|reflexivity]. destruct (is_hexdig b) eqn:B; [|reflexivity]. cbn [andb].
  rewrite (proj2 (H a) A), (proj2 (H b) B). reflexivity.
Qed.
Lemma lower_pct c : byte_eqb (lower_byte c) PCT = byte_eqb c PCT.
Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma items_lower u : items (lower u) = map low_item (items u).
Proof.
  remember (length u) as n eqn:L. assert (H : length u <= n) by lia. clear L. revert u H. induction n as [|n IH]; intros u H; [destruct u; [reflexivity|cbn in H; lia]|].
  destruct u as [|c [|h1 [|h2 r]]]; [reflexivity|reflexivity|cbn; reflexivity|]. cbn [length] in H.
  change (lower (c :: h1 :: h2 :: r)) with (lower_byte c :: lower_byte h1 :: lower_byte h2 :: lower r).
  change (items (c :: h1 :: h2 :: r)) with (if byte_eqb c PCT then match hex_octet h1 h2 with Some v => Esc v :: items r | None => Lit c :: items (h1 :: h2 :: r) end else Lit c :: items (h1 :: h2 :: r)).
  change (items (lower_byte c :: lower_byte h1 :: lower_byte h2 :: lower r)) with
    (if byte_eqb (lower_byte c) PCT then match hex_octet (lower_byte h1) (lower_byte h2) with Some v => Esc v :: items (lower r) | None => Lit (lower_byte c) :: items (lower (h1 :: h2 :: r)) end
     else Lit (lower_byte c) :: items (lower (h1 :: h2 :: r))).
  rewrite lower_pct, hex_octet_lower, (IH r), (IH (h1 :: h2 :: r)) by (cbn [length]; lia). destruct (byte_eqb c PCT); [destruct (hex_octet h1 h2)|]; reflexivity.
Qed.
Lemma lower_twice c : lower_byte (lower_byte c) = lower_byte c.
Proof. destruct c; vm_compute; reflexivity. Qed.
(** Lowering first changes nothing. *)
Lemma host_norm_lower h : host_norm (lower h) = host_norm h.
Proof.
  unfold host_norm, pnorm. rewrite items_lower, map_map. f_equal. apply map_ext. intros [c|v]; cbn; [rewrite lower_twice|]; reflexivity.
Qed.
Lemma host_norm_unescaped h : PctOk h -> host_norm (pnorm same_byte h) = host_norm h.
Proof.
  intros P. unfold host_norm, pnorm at 1. rewrite (items_pnorm same_byte h fold_same P), map_map. unfold pnorm. f_equal. apply map_ext.
  intros [c|v]; cbn [norm_item]; [reflexivity|]. destruct (is_unres v) eqn:U; cbn [norm_item]; [reflexivity|rewrite U; reflexivity].
Qed.
Lemma lower_unescaped h : lower (pnorm same_byte h) = lower (host_norm h).
Proof.
  unfold host_norm, pnorm, lower. induction (items h) as [|i l IH]; [reflexivity|]. cbn [map flat_map]. rewrite !map_app, IH. f_equal.
  destruct i as [c|v]; cbn [norm_item show map]; [rewrite lower_twice; reflexivity|]. destruct (is_unres v); cbn [show map]; [rewrite lower_twice; reflexivity|reflexivity].
Qed.

Lemma origin_parts ui u : HttpUri ui u -> exists sc h p, matches uri_host h /\ match p with Some d => matches port d | None => True end /\
  origin_of u = Some (mkOrigin sc (host_norm h) (port_num sc p)) /\ origin_lit u = Some (mkOrigin sc (lower h) (port_num sc p)) /\
  origin_lit (unescaped u) = Some (mkOrigin sc (lower (pnorm same_byte h)) (port_num sc p)).
Proof.
  intros [(s & sc & S & SC) (a & A & [_ H P] & _) _ _]. exists sc, (a_host (parse_auth a)), (a_port (parse_auth a)). split; [exact H|]. split; [exact P|].
  unfold origin_of, origin_lit, unescaped. cbn [u_sch u_auth]. rewrite S, A, SC. split; [reflexivity|]. split; [reflexivity|].
  rewrite parse_hp; [reflexivity| | |destruct (a_port (parse_auth a)); [apply digits_port; exact P|exact I]].
  - intros I. apply (in_pnorm same_byte) in I; [|exact fold_same|reflexivity|reflexivity|discriminate]. revert I. apply (no_char x40 uri_host); [reflexivity|exact H].
  - pose proof (host_text _ H) as [N|(w & ->)]; [left; intros I; apply N; apply (in_pnorm same_byte) in I; [exact I|exact fold_same|reflexivity|reflexivity|discriminate]|].
    right. unfold pnorm. rewrite items_app_nohex by (reflexivity || discriminate). rewrite map_app, flat_map_app. cbn [items map norm_item flat_map show List.app]. eexists. reflexivity.
Qed.
Lemma host_pct h : matches uri_host h -> PctOk h.
Proof. apply pct_rule_ok. vm_compute. reflexivity. Qed.

Theorem origin_layers ui ui' u v : HttpUri ui u -> HttpUri ui' v -> (SameOrigin u v <-> SameOriginLit (unescaped u) (unescaped v)).
Proof.
  intros U V. destruct (origin_parts ui u U) as (s1 & h1 & p1 & M1 & _ & O1 & _ & L1). destruct (origin_parts ui' v V) as (s2 & h2 & p2 & M2 & _ & O2 & _ & L2).
  unfold SameOrigin, SameOriginLit. rewrite O1, O2, L1, L2. split; intros (o & A & B); injection A as <-; injection B as E1 E2 E3; eexists; (split; [reflexivity|]); subst; do 2 f_equal; auto.
  - rewrite !lower_unescaped, E2. reflexivity.
  - rewrite <- (host_norm_unescaped h1 (host_pct _ M1)), <- (host_norm_unescaped h2 (host_pct _ M2)), <- (host_norm_lower (pnorm same_byte h1)), <- (host_norm_lower (pnorm same_byte h2)), E2. reflexivity.
Qed.
Theorem origin_lit_same ui ui' u v : HttpUri ui u -> HttpUri ui' v -> SameOriginLit u v -> SameOrigin u v.
Proof.
  intros U V. destruct (origin_parts ui u U) as (s1 & h1 & p1 & _ & _ & O1 & L1 & _). destruct (origin_parts ui' v V) as (s2 & h2 & p2 & _ & _ & O2 & L2 & _).
  unfold SameOrigin, SameOriginLit. rewrite O1, O2, L1, L2. intros (o & A & B); injection A as <-; injection B as E1 E2 E3; eexists; (split; [reflexivity|]); subst; do 2 f_equal; auto.
  rewrite <- (host_norm_lower h1), <- (host_norm_lower h2), E2. reflexivity.
Qed.

Lemma dec_port n : Digits (dec n) /\ port_num Http (Some (dec n)) = n /\ port_num Https (Some (dec n)) = n.
Proof.
  destruct (dec_digits n) as (F & N & V). split.
  - apply digits_port. clear -F. induction F as [|c l C _ IH]; [apply MStarNil|]. change (c :: l) with ([c] ++ l). apply MStarCons; assumption.
  - unfold port_num. destruct (dec n); [congruence|]. auto.
Qed.
Lemma port_text_num o : port_num (o_scheme o) (port_text o) = o_port o.
Proof.
  unfold port_text. destruct (Nat.eqb_spec (o_port o) (port_of_scheme (o_scheme o))) as [E|_]; [symmetry; exact E|].
  destruct (dec_port (o_port o)) as (_ & P1 & P2). destruct (o_scheme o); assumption.
Qed.

(** Normalizing changes nothing about what is identified, and doing it
    twice is doing it once. *)
Theorem canonical_ident ui u i : HttpUri ui u -> ident_of u = Some i -> ident_of (canonical i) = Some i.
Proof.
  intros [(s & sc & S & SC) (a & A & [AU AH AP] & _) P Q] E. unfold ident_of, origin_of in E. rewrite S, A, SC in E. injection E as <-.
  set (h := a_host (parse_auth a)) in *. unfold ident_of, canonical, origin_of. cbn [i_origin i_path i_query u_sch u_auth u_path u_qry o_scheme o_host o_port].
  rewrite scheme_name_of. set (o := mkOrigin sc (host_norm h) (port_num sc (a_port (parse_auth a)))).
  assert (PH : PctOk h) by (apply (pct_rule_ok uri_host); [reflexivity|exact AH]).
  assert (HP : parse_auth (print_hp (host_norm h) (port_text o)) = mkAuth None (host_norm h) (port_text o)).
  { apply parse_hp; [|apply host_norm_text, host_text; exact AH|unfold port_text; destruct (_ =? _); [exact I|apply dec_port]].
    intros I. apply (no_char x40 uri_host h); [reflexivity|exact AH|]. apply (in_pnorm lower_byte); [exact fold_lower|reflexivity|reflexivity|discriminate|exact I]. }
  rewrite HP. cbn [a_host a_port]. change (port_num sc (port_text o)) with (port_num (o_scheme o) (port_text o)). rewrite port_text_num.
  assert (HH : host_norm (host_norm h) = host_norm h) by exact (pnorm_idem lower_byte h fold_lower PH). rewrite HH. change (o_port o) with (port_num sc (a_port (parse_auth a))).
  rewrite path_norm_idem; [|apply path_rooted; exact P|apply (pct_rule_ok path_abempty); [reflexivity|exact P]].
  destruct (u_qry u) as [q|]; cbn [query_norm]; [|reflexivity]. rewrite pnorm_idem; [reflexivity|exact fold_same|apply (pct_rule_ok query); [reflexivity|exact Q]].
Qed.
Theorem canonical_text ui u i : HttpUri ui u -> ident_of u = Some i -> parse_ref (print_ref (canonical i)) = canonical i.
Proof.
  intros [(s & sc & S & SC) (a & A & [AU AH AP] & _) P Q] E. unfold ident_of, origin_of in E. rewrite S, A, SC in E. injection E as <-.
  apply parse_print. unfold canonical. cbn [i_origin i_path i_query o_scheme o_host o_port]. set (o := mkOrigin _ _ _).
  assert (NH : forall c, is_unres c = false -> is_hexdig c = false -> c <> PCT -> alpha_ok (fun b => negb (byte_eqb b c)) uri_host = true -> byte_eqb c x3a = false ->
    ~ In c (print_hp (host_norm (a_host (parse_auth a))) (port_text o))).
  { intros c C1 C2 C3 C4 C5 I. unfold print_hp in I. apply in_app_or in I as [I|I].
    - apply (no_char c uri_host _ C4 AH). apply (in_pnorm lower_byte); [exact fold_lower|assumption..].
    - unfold port_text in I. destruct (_ =? _); [destruct I|]. cbn in I. destruct I as [I|I]; [subst c; discriminate C5|].
      destruct (dec_port (o_port o)) as (D & _). unfold Digits in D. rewrite Forall_forall in D. specialize (D c I).
      assert (is_hexdig c = true) by (revert D; clear; destruct c; vm_compute; auto). congruence. }
  assert (PN : forall c, is_unres c = false -> is_hexdig c = false -> c <> PCT -> c <> SLASH -> ~ In c (u_path u) -> ~ In c (path_norm (u_path u))).
  { intros c C1 C2 C3 C4 N I. unfold path_norm in I. destruct (remove_dots _) as [|x r] eqn:E; [destruct I as [I|[]]; congruence|]. rewrite <- E in I.
    apply remove_dots_in in I as [I|I]; [congruence|]. apply N. apply (in_pnorm same_byte); [exact fold_same|assumption..]. }
  assert (R : Rooted (path_norm (u_path u))).
  { unfold path_norm. pose proof (remove_dots_rooted _ (pnorm_rooted _ (path_rooted _ P))) as R. destruct (remove_dots _); [right; exists []; reflexivity|exact R]. }
  unfold UWf. cbn [u_sch u_auth u_path u_qry u_frag].
  split; [destruct sc; repeat split; try discriminate; intros I; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I|].
  split; [split; [|split; [|split; [|exact R]]]; apply NH; (reflexivity || discriminate)|]. split; [discriminate|].
  split; [apply PN; try reflexivity; try discriminate; apply (no_char _ path_abempty); [reflexivity|exact P]|].
  split; [apply PN; try reflexivity; try discriminate; apply (no_char _ path_abempty); [reflexivity|exact P]|].
  destruct (u_qry u) as [q|]; cbn [query_norm]; [|exact I]. intros I0. apply (no_char x23 query q); [reflexivity|exact Q|].
  apply (in_pnorm same_byte); [exact fold_same|reflexivity|reflexivity|discriminate|exact I0].
Qed.

(** Equivalence spelled out: the scheme and the host up to case and
    escapes, the port as a number with its default, path and query up to
    escapes, the path without dot segments. *)
Theorem equivalent_iff ui ui' u v s t a b : HttpUri ui u -> HttpUri ui' v ->
  u_sch u = Some s -> u_sch v = Some t -> u_auth u = Some a -> u_auth v = Some b ->
  (Equivalent u v <->
   (exists sc, scheme_of s = Some sc /\ scheme_of t = Some sc /\ port_num sc (a_port (parse_auth a)) = port_num sc (a_port (parse_auth b))) /\
   SameText lower_byte (a_host (parse_auth a)) (a_host (parse_auth b)) /\ path_norm (u_path u) = path_norm (u_path v) /\
   match u_qry u, u_qry v with Some q, Some q' => SameText same_byte q q' | None, None => True | _, _ => False end).
Proof.
  intros [_ (a' & A' & [_ AH _] & _) _ Q] [_ (b' & B' & [_ BH _] & _) _ Q'] S T A B. assert (a' = a) as -> by congruence. assert (b' = b) as -> by congruence.
  assert (HA : PctOk (a_host (parse_auth a))) by (apply (pct_rule_ok uri_host); [reflexivity|exact AH]).
  assert (HB : PctOk (a_host (parse_auth b))) by (apply (pct_rule_ok uri_host); [reflexivity|exact BH]).
  pose proof (pnorm_eq lower_byte _ _ fold_lower HA HB) as HE. fold (host_norm (a_host (parse_auth a))) in HE. fold (host_norm (a_host (parse_auth b))) in HE.
  assert (QE : query_norm (u_qry u) = query_norm (u_qry v) <-> match u_qry u, u_qry v with Some q, Some q' => SameText same_byte q q' | None, None => True | _, _ => False end).
  { destruct (u_qry u) as [q|], (u_qry v) as [q'|]; cbn [query_norm]; [|split; [discriminate|tauto]|split; [discriminate|tauto]|tauto].
    rewrite <- pnorm_eq by (exact fold_same || (apply (pct_rule_ok query); [reflexivity|assumption])). split; [intros E; injection E as E; exact E|congruence]. }
  rewrite <- HE, <- QE. unfold Equivalent, ident_of, origin_of. rewrite S, T, A, B. destruct (scheme_of s) as [sc|], (scheme_of t) as [sc'|].
  - split.
    + intros (i & E1 & E2). injection E1 as <-. injection E2 as E3 E4 E5 E6 E7. subst sc'. split; [exists sc; auto|]. auto.
    + intros ((sc2 & E1 & E2 & PE) & H1 & H2 & H3). injection E1 as ->. injection E2 as ->. rewrite PE, H1, H2, H3. eauto.
  - split; [intros (i & _ & E); discriminate E|intros ((? & _ & E & _) & _); discriminate E].
  - split; [intros (i & E & _); discriminate E|intros ((? & E & _) & _); discriminate E].
  - split; [intros (i & E & _); discriminate E|intros ((? & E & _) & _); discriminate E].
Qed.
Corollary equivalent_same_origin u v : Equivalent u v -> SameOrigin u v.
Proof.
  intros (i & U & V). unfold ident_of in *. destruct (origin_of u) as [o|] eqn:E1; [|discriminate U]. destruct (origin_of v) as [o'|] eqn:E2; [|discriminate V].
  exists o. split; [exact E1|]. congruence.
Qed.

(** ** The examples of the RFC *)
Example rfc9110_equivalent :
  let i := ident_of (parse_ref (B "http://example.com:80/~smith/home.html")) in
  ident_of (parse_ref (B "http://EXAMPLE.com/%7Esmith/home.html")) = i /\ ident_of (parse_ref (B "http://EXAMPLE.com:/%7esmith/home.html")) = i /\ i <> None.
Proof. vm_compute. repeat split. discriminate. Qed.
Example rfc9110_origin : origin_of (parse_ref (B "https://Example.Com/happy.js")) = Some (mkOrigin Https (B "example.com") 443).
Proof. vm_compute. reflexivity. Qed.
(** An escaped slash is not a slash, and a path is compared with its case. *)
Example not_equivalent :
  ~ Equivalent (parse_ref (B "http://a/b%2Fc")) (parse_ref (B "http://a/b/c")) /\ ~ Equivalent (parse_ref (B "http://a/B")) (parse_ref (B "http://a/b")) /\
  ~ Equivalent (parse_ref (B "http://a/")) (parse_ref (B "https://a/")) /\ ~ Equivalent (parse_ref (B "http://a/?")) (parse_ref (B "http://a/")).
Proof. repeat split; intros (i & U & V); vm_compute in U, V; congruence. Qed.
Example host_kinds : kind_of (B "[::1]") = KLiteral /\ kind_of (B "127.0.0.1") = KIPv4 /\ kind_of (B "127.0.0.256") = KName.
Proof. vm_compute. auto. Qed.

(** ** Four relations that are not one another (HF-F29)

    The same text, equivalent URIs, the same origin, the same resource.
    The first gives the second and the second the third; for the fourth
    see [HFRouted.Names], which is up to the application. *)
Theorem same_text ui u : HttpUri ui u -> Equivalent u u.
Proof. intros H. destruct (http_ident ui u H) as (i & I). exists i. auto. Qed.
Example relations_differ :
  (* equivalent, not the same text, and not the same triple of §4.3.1 *)
  (Equivalent (parse_ref (B "http://%61/")) (parse_ref (B "http://a/")) /\ ~ SameOriginLit (parse_ref (B "http://%61/")) (parse_ref (B "http://a/"))) /\
  (* the same origin, not equivalent *)
  (SameOriginLit (parse_ref (B "http://a/x")) (parse_ref (B "http://a/y")) /\ ~ Equivalent (parse_ref (B "http://a/x")) (parse_ref (B "http://a/y"))).
Proof.
  split; split.
  - eexists. split; vm_compute; reflexivity.
  - intros (o & X & Y). vm_compute in X, Y. congruence.
  - eexists. split; vm_compute; reflexivity.
  - intros (o & X & Y). vm_compute in X, Y. congruence.
Qed.
