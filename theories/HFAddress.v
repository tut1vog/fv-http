(** * HF-II-A, IP addresses as octets (HF-F28, RFC 9110 §4.3.5, RFC 3986 §3.2.2)

    [dec4], [dec6]: the 4 and 16 octets that an IPv4address and an
    IPv6address stand for.  [Writes6 a u]: [u] is one way to write the
    address [a]; [dec6] finds [a] from any of them ([writes_dec6]), and
    what the grammar allows is always one ([ipv6_writes]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFResource HFPercent.
Import ListNotations.

(** ** Splitting at a separator *)
Fixpoint splitc (c : byte) (u : bytes) : list bytes :=
  match u with
  | [] => [[]]
  | b :: r => if byte_eqb b c then [] :: splitc c r else match splitc c r with t :: l => (b :: t) :: l | [] => [[b]] end
  end.
Fixpoint joinc (c : byte) (l : list bytes) : bytes := match l with [] => [] | [t] => t | t :: r => t ++ c :: joinc c r end.
Lemma splitc_ne c u : splitc c u <> [].
Proof. destruct u as [|b u]; cbn; [discriminate|]. destruct (byte_eqb b c); [discriminate|]. destruct (splitc c u); discriminate. Qed.
Lemma splitc_app c a b : splitc c (a ++ c :: b) = splitc c a ++ splitc c b.
Proof.
  induction a as [|x a IH]; cbn [List.app splitc]; [replace (byte_eqb c c) with true by (symmetry; apply byte_eqb_eq; reflexivity); reflexivity|].
  destruct (byte_eqb x c); [rewrite IH; reflexivity|]. rewrite IH. pose proof (splitc_ne c a). destruct (splitc c a); [congruence|reflexivity].
Qed.
Lemma splitc_none c t : ~ In c t -> splitc c t = [t].
Proof.
  induction t as [|b t IH]; intros N; [reflexivity|]. cbn [splitc]. replace (byte_eqb b c) with false.
  - rewrite IH; [reflexivity|]. intros I. apply N. right. exact I.
  - symmetry. apply not_true_iff_false. intros E. apply byte_eqb_eq in E. apply N. left. exact E.
Qed.
Lemma joinc_app c l t : t <> [] -> joinc c (l ++ t) = concat (map (fun g => g ++ [c]) l) ++ joinc c t.
Proof.
  intros N. induction l as [|g l IH]; [reflexivity|]. cbn [List.app map concat]. rewrite <- !app_assoc, <- IH. cbn [List.app joinc].
  destruct (l ++ t) eqn:E; [apply app_eq_nil in E as [_ E]; congruence|reflexivity].
Qed.
Lemma splitc_joinc c l : l <> [] -> Forall (fun t => ~ In c t) l -> splitc c (joinc c l) = l.
Proof.
  intros N F. induction F as [|t l H F IH]; [congruence|]. destruct l as [|t2 l]; [exact (splitc_none c t H)|].
  change (joinc c (t :: t2 :: l)) with (t ++ c :: joinc c (t2 :: l)). rewrite splitc_app, (splitc_none c t H), IH by discriminate. reflexivity.
Qed.

(** ** Octets *)
Definition byte_of (n : nat) : byte := match Byte.of_nat n with Some b => b | None => x00 end.
Lemma byte_of_ok n : n < 256 -> bnat (byte_of n) = n.
Proof. intros H. unfold byte_of, bnat. destruct (Byte.of_nat n) eqn:E; [apply Byte.to_of_nat; exact E|]. apply Byte.of_nat_None_iff in E. lia. Qed.

(** *** IPv4: four decimal numbers *)
Definition dec4 (t : bytes) : bytes := map (fun d => byte_of (decimal_value d)) (splitc x2e t).

(** *** A group of IPv6: up to four hexadecimal digits, two octets *)
Definition hexv (a b : byte) : byte := byte_of (hex_digit_value a * 16 + hex_digit_value b).
Definition pad4 (t : bytes) : bytes := repeat x30 (4 - length t) ++ t.
Definition group (t : bytes) : bytes := match pad4 t with [a; b; c; d] => [hexv a b; hexv c d] | _ => [] end.
Definition piece (t : bytes) : bytes := if matchb IPv4address t then dec4 t else group t.

Fixpoint take_ne (l : list bytes) : list bytes := match l with [] :: _ | [] => [] | t :: r => t :: take_ne r end.
Fixpoint drop_ne (l : list bytes) : list bytes := match l with [] :: _ | [] => l | _ :: r => drop_ne r end.
Fixpoint drop_e (l : list bytes) : list bytes := match l with [] :: r => drop_e r | _ => l end.

Definition ZERO : byte := x00.
Definition dec6 (u : bytes) : option bytes :=
  let fs := splitc COLON u in
  let a := flat_map piece (take_ne fs) in
  match drop_ne fs with
  | [] => if length a =? 16 then Some a else None
  | r => let b := flat_map piece (drop_e r) in
         if length a + length b <=? 14 then Some (a ++ repeat ZERO (16 - (length a + length b)) ++ b) else None
  end.

(** ** The ways to write an address *)

(** Groups, and an IPv4 address in place of the last two. *)
Definition Groups (gs : list bytes) (v : option bytes) : Prop :=
  Forall (matches h16) gs /\ match v with Some d => matches IPv4address d | None => True end.
Definition texts (gs : list bytes) (v : option bytes) : list bytes := gs ++ match v with Some d => [d] | None => [] end.
Definition octets (gs : list bytes) (v : option bytes) : bytes := flat_map group gs ++ match v with Some d => dec4 d | None => [] end.

(** In full, or with "::" for one or more groups of zeros. *)
Inductive Writes6 : bytes -> bytes -> Prop :=
| W_full gs v : Groups gs v -> length (octets gs v) = 16 -> Writes6 (octets gs v) (joinc COLON (texts gs v))
| W_short l r v n : Groups l None -> Groups r v -> 2 <= n -> length (octets l None) + n + length (octets r v) = 16 ->
    Writes6 (octets l None ++ repeat ZERO n ++ octets r v) (joinc COLON l ++ [COLON; COLON] ++ joinc COLON (texts r v)).

Theorem writes_length a u : Writes6 a u -> length a = 16.
Proof. intros H. destruct H; [assumption|]. rewrite !length_app, repeat_length. lia. Qed.

(** *** Pieces of the grammar *)
Lemma h16_text t : matches h16 t -> t <> [] /\ ~ In COLON t /\ ~ In x2e t.
Proof.
  intros M. split; [intros ->; apply matchb_spec in M; vm_compute in M; discriminate M|].
  split; apply (no_char _ h16); try exact M; vm_compute; reflexivity.
Qed.
Lemma ipv4_text t : matches IPv4address t -> t <> [] /\ ~ In COLON t.
Proof.
  intros M. split; [intros ->; apply matchb_spec in M; vm_compute in M; discriminate M|]. apply (no_char _ IPv4address); [vm_compute; reflexivity|exact M].
Qed.
Lemma ipv4_dot t : matches IPv4address t -> In x2e t.
Proof.
  intros M. apply seq_matches in M as (a & b & -> & _ & M). apply seq_matches in M as (c & d & -> & M & _). apply seq_matches in M as (e & f & -> & M & _).
  apply char_matches in M as ->. apply in_or_app. right. left. reflexivity.
Qed.
Lemma piece_group t : matches h16 t -> piece t = group t.
Proof.
  intros M. unfold piece. destruct (matchb IPv4address t) eqn:E; [|reflexivity]. apply matchb_spec, ipv4_dot in E. destruct (proj2 (proj2 (h16_text t M)) E).
Qed.
Lemma piece_v4 t : matches IPv4address t -> piece t = dec4 t.
Proof. intros M. unfold piece. apply matchb_spec in M. rewrite M. reflexivity. Qed.
Lemma pieces gs v : Groups gs v -> flat_map piece (texts gs v) = octets gs v.
Proof.
  intros [F V]. unfold texts, octets. rewrite flat_map_app. f_equal; [|destruct v; cbn; [rewrite app_nil_r; apply piece_v4; exact V|reflexivity]].
  induction F as [|t gs M _ IH]; [reflexivity|]. cbn [flat_map]. rewrite (piece_group t M), IH. reflexivity.
Qed.
Lemma texts_ok gs v : Groups gs v -> Forall (fun t => t <> [] /\ ~ In COLON t) (texts gs v).
Proof.
  intros [F V]. unfold texts. apply Forall_app. split; [eapply Forall_impl; [|exact F]; intros t M; split; apply (h16_text t M)|].
  destruct v; constructor; [apply ipv4_text; exact V|constructor].
Qed.
Lemma take_all l r : Forall (fun t : bytes => t <> [] /\ ~ In COLON t) l -> take_ne (l ++ [] :: r) = l /\ drop_ne (l ++ [] :: r) = [] :: r /\ take_ne l = l /\ drop_ne l = [].
Proof.
  induction 1 as [|t l [N _] _ (A & B & C & D)]; [auto|]. destruct t as [|b t]; [congruence|]. cbn [List.app take_ne drop_ne]. rewrite A, B, C, D. auto.
Qed.
Lemma drop_all l : Forall (fun t : bytes => t <> [] /\ ~ In COLON t) l -> drop_e l = l.
Proof. destruct 1 as [|t l [N _] _]; [reflexivity|]. destruct t; [congruence|reflexivity]. Qed.
Lemma split_texts l : Forall (fun t : bytes => t <> [] /\ ~ In COLON t) l -> splitc COLON (joinc COLON l) = match l with [] => [[]] | _ => l end.
Proof. intros F. destruct l as [|t l]; [reflexivity|]. apply splitc_joinc; [discriminate|]. eapply Forall_impl; [|exact F]. intros ? [_ H]. exact H. Qed.

(** However it is written, the address is the same. *)
Theorem writes_dec6 a u : Writes6 a u -> dec6 u = Some a.
Proof.
  intros [gs v G L|l r v n G1 G2 N L]; unfold dec6.
  - pose proof (texts_ok gs v G) as T. rewrite (split_texts _ T). destruct (texts gs v) as [|t ts] eqn:E.
    + rewrite <- (pieces gs v G), E in L. discriminate L.
    + destruct (take_all _ [] T) as (_ & _ & -> & ->). rewrite <- E, (pieces gs v G), L. reflexivity.
  - pose proof (texts_ok l None G1) as T1. pose proof (texts_ok r v G2) as T2. pose proof (pieces l None G1) as P1. pose proof (pieces r v G2) as P2.
    unfold texts at 1 in T1. unfold texts at 1 in P1. rewrite app_nil_r in T1, P1.
    change (joinc COLON l ++ [COLON; COLON] ++ joinc COLON (texts r v)) with (joinc COLON l ++ COLON :: ([] ++ COLON :: joinc COLON (texts r v))).
    rewrite !splitc_app, (split_texts _ T1), (split_texts _ T2). change (splitc COLON []) with [@nil byte].
    assert (E : exists r', (match l with [] => [[]] | _ => l end) ++ [[]] ++ (match texts r v with [] => [[]] | _ => texts r v end) = l ++ [] :: r' /\ drop_e ([] :: r') = texts r v).
    { pose proof (drop_all _ T2) as D. destruct l; destruct (texts r v) as [|t ts]; cbn [List.app]; eexists; (split; [reflexivity|]); cbn [drop_e]; try reflexivity; exact D. }
    destruct E as (r' & E & D). match type of E with ?L = _ => match goal with |- context [drop_ne ?M] => change M with L end end. rewrite E. destruct (take_all l r' T1) as (-> & -> & _). cbv iota beta zeta.
    match goal with |- context [drop_e ?M] => replace (drop_e M) with (texts r v) by (symmetry; exact D) end. rewrite P1, P2.
    replace (length (octets l None) + length (octets r v) <=? 14) with true by (symmetry; apply Nat.leb_le; lia). do 3 f_equal. f_equal. lia.
Qed.
Corollary same_address a u v : Writes6 a u -> Writes6 a v -> dec6 u = dec6 v.
Proof. intros U V. rewrite (writes_dec6 a u U), (writes_dec6 a v V). reflexivity. Qed.
Corollary writes_unique a b u : Writes6 a u -> Writes6 b u -> a = b.
Proof. intros U V. apply writes_dec6 in U, V. congruence. Qed.

(** ** What the grammar allows is one of them *)
Lemma repn_split n a w : matches (RRepN n a) w -> exists l, length l = n /\ Forall (matches a) l /\ w = concat l.
Proof.
  revert w. induction n as [|n IH]; intros w M; [inversion M; exists []; auto|]. apply seq_matches in M as (u & v & -> & U & V).
  destruct (IH v V) as (l & L & F & ->). exists (u :: l). cbn. auto.
Qed.
Lemma repmax_split n a w : matches (RRepMax n a) w -> exists l, length l <= n /\ Forall (matches a) l /\ w = concat l.
Proof.
  revert w. induction n as [|n IH]; intros w M; [inversion M; exists []; auto|]. apply opt_matches in M as [->|M]; [exists []; cbn; repeat split; [lia|constructor]|].
  apply seq_matches in M as (u & v & -> & U & V). destruct (IH v V) as (l & L & F & ->). exists (u :: l). cbn. repeat split; [lia|auto].
Qed.
Lemma h16_len t : matches h16 t -> 1 <= length t <= 4.
Proof.
  intros M. apply seq_matches in M as (u & v & -> & U & V). apply repmax_split in V as (l & L & F & ->).
  assert (H1 : forall x, matches HEXDIG x -> length x = 1).
  { intros x X. unfold HEXDIG, DIGIT in X. repeat match goal with H : matches (RAlts _) _ |- _ => cbn [RAlts] in H | H : matches (RAlt _ _) _ |- _ => inversion H; subst; clear H
      | H : matches (RRange _ _) _ |- _ => inversion H; subst; clear H | H : matches (RChar _) _ |- _ => apply char_matches in H as -> end; reflexivity. }
  rewrite length_app, (H1 u U). assert (E : length (concat l) = length l); [|lia]. clear L. induction F as [|x l X _ IH]; [reflexivity|]. cbn. rewrite length_app, (H1 x X), IH. reflexivity.
Qed.
Lemma group_len t : matches h16 t -> length (group t) = 2.
Proof.
  intros M. pose proof (h16_len t M) as L. destruct t as [|a [|b [|c [|d [|e t]]]]]; cbn [length] in L; try lia; reflexivity.
Qed.
Lemma groups_len gs : Forall (matches h16) gs -> length (flat_map group gs) = 2 * length gs.
Proof. induction 1 as [|t gs M _ IH]; [reflexivity|]. cbn [flat_map length]. rewrite length_app, (group_len t M), IH. lia. Qed.
Lemma dec4_len t : matches IPv4address t -> length (dec4 t) = 4.
Proof.
  intros M. unfold dec4. rewrite length_map. apply seq_matches in M as (a & b & -> & A & M). apply repn_split in M as (l & L & F & ->).
  assert (D : forall x, matches dec_octet x -> ~ In x2e x) by (intros x X; apply (no_char _ dec_octet); [vm_compute; reflexivity|exact X]).
  assert (E : forall l x, matches dec_octet x -> Forall (matches (RSeq (RChar x2e) dec_octet)) l -> length (splitc x2e (x ++ concat l)) = S (length l)).
  { clear - D. induction l as [|y l IH]; intros x X F; [cbn; rewrite app_nil_r, (splitc_none _ _ (D x X)); reflexivity|]. inversion F as [|? ? Y F']; subst.
    apply seq_matches in Y as (p & z & -> & P & Z). apply char_matches in P as ->. cbn [concat List.app]. rewrite splitc_app, length_app, (splitc_none _ _ (D x X)), (IH z Z F'). reflexivity. }
  rewrite (E l a A F), L. reflexivity.
Qed.
Lemma h16c_split l : Forall (matches h16c) l -> exists gs, length gs = length l /\ Forall (matches h16) gs /\ concat l = concat (map (fun g => g ++ [COLON]) gs).
Proof.
  induction 1 as [|x l X _ (gs & L & F & E)]; [exists []; auto|]. apply seq_matches in X as (g & c & -> & G & C). apply char_matches in C as ->.
  exists (g :: gs). cbn. rewrite L, E. auto.
Qed.
Lemma ls32_split w : matches ls32 w -> exists gs v, Groups gs v /\ texts gs v <> [] /\ w = joinc COLON (texts gs v) /\ length (octets gs v) = 4.
Proof.
  intros M. inversion M as [| | |? ? ? L|? ? ? R| |]; subst.
  - apply seq_matches in L as (a & b & -> & A & L). apply seq_matches in L as (c & d & -> & C & D). apply char_matches in C as ->.
    exists [a; d], None. split; [split; [auto|exact I]|]. split; [discriminate|]. split; [reflexivity|]. unfold octets. rewrite app_nil_r, groups_len by auto. reflexivity.
  - exists [], (Some w). split; [split; [constructor|exact R]|]. split; [discriminate|]. split; [reflexivity|]. exact (dec4_len w R).
Qed.
(** [n] groups and the last 32 bits. *)
Lemma tail_split n w : matches (RSeq (RRepN n h16c) ls32) w -> exists gs v, Groups gs v /\ w = joinc COLON (texts gs v) /\ length (octets gs v) = 2 * n + 4.
Proof.
  intros M. apply seq_matches in M as (p & s & -> & P & S). apply repn_split in P as (l & L & F & ->). apply h16c_split in F as (gs & G & F & ->).
  destruct (ls32_split s S) as (g2 & v & [F2 V] & N & -> & O). exists (gs ++ g2), v. split; [split; [apply Forall_app; auto|exact V]|].
  unfold texts, octets in *. rewrite <- app_assoc. split; [symmetry; apply joinc_app; exact N|]. rewrite flat_map_app, <- app_assoc, length_app, O, groups_len by exact F. lia.
Qed.
Lemma prefix_split k w : matches (h16_prefix k) w -> exists gs, Forall (matches h16) gs /\ w = joinc COLON gs /\ length gs <= S k.
Proof.
  intros M. apply opt_matches in M as [->|M]; [exists []; cbn; repeat split; [constructor|lia]|]. apply seq_matches in M as (p & s & -> & P & S).
  apply repmax_split in P as (l & L & F & ->). apply h16c_split in F as (gs & G & F & ->). exists (gs ++ [s]). split; [apply Forall_app; auto|].
  split; [symmetry; apply (joinc_app COLON gs [s]); discriminate|]. rewrite length_app. cbn. lia.
Qed.
Lemma short_writes l r v : Forall (matches h16) l -> Groups r v -> 2 * length l + length (octets r v) <= 14 ->
  exists a, Writes6 a (joinc COLON l ++ [COLON; COLON] ++ joinc COLON (texts r v)).
Proof.
  intros L R N. eexists. apply (W_short l r v (16 - (2 * length l + length (octets r v)))); [split; [exact L|exact I]|exact R|lia|].
  unfold octets at 1. rewrite app_nil_r, (groups_len l L). lia.
Qed.
Lemma dcolon_text w : matches dcolon w -> w = [COLON; COLON].
Proof. intros M. apply matchb_spec in M. unfold dcolon in M. apply matchb_spec in M. inversion M; subst. repeat match goal with H : matches _ _ |- _ => inversion H; subst; clear H end.
  repeat match goal with H : bnat _ <= bnat ?b <= bnat _ |- _ => destruct b; vm_compute in H; try (exfalso; lia); clear H end. reflexivity. Qed.

Theorem ipv6_writes u : matches IPv6address u -> exists a, Writes6 a u.
Proof.
  assert (SH : forall k n w, k + n <= 4 -> matches (RSeq (h16_prefix k) (RSeq dcolon (RSeq (RRepN n h16c) ls32))) w -> exists a, Writes6 a w).
  { intros k n w K M. apply seq_matches in M as (p & s & -> & P & S). apply seq_matches in S as (d & t & -> & D & T). apply dcolon_text in D as ->.
    destruct (prefix_split k p P) as (l & L & -> & N). destruct (tail_split n t T) as (gs & v & G & -> & O). apply short_writes; [exact L|exact G|]. rewrite O. lia. }
  intros M. unfold IPv6address in M. cbn [RAlts] in M. inversion M as [| | |? ? ? M1|? ? ? M1| |]; subst; clear M; rename M1 into M.
  { destruct (tail_split 6 u M) as (gs & v & G & -> & O). eexists. apply W_full; [exact G|rewrite O; reflexivity]. }
  inversion M as [| | |? ? ? M1|? ? ? M1| |]; subst; clear M; rename M1 into M.
  { apply seq_matches in M as (d & t & -> & D & T). apply dcolon_text in D as ->. destruct (tail_split 5 t T) as (gs & v & G & -> & O).
    apply (short_writes [] gs v); [constructor|exact G|rewrite O; cbn; lia]. }
  inversion M as [| | |? ? ? M1|? ? ? M1| |]; subst; clear M; rename M1 into M.
  { apply seq_matches in M as (p & s & -> & P & S). apply seq_matches in S as (d & t & -> & D & T). apply dcolon_text in D as ->. destruct (tail_split 4 t T) as (gs & v & G & -> & O).
    apply opt_matches in P as [->|P]; [apply (short_writes [] gs v); [constructor|exact G|rewrite O; cbn; lia]|]. apply (short_writes [p] gs v); [auto|exact G|rewrite O; cbn; lia]. }
  inversion M as [| | |? ? ? M1|? ? ? M1| |]; subst; clear M; rename M1 into M; [exact (SH 1 3 u ltac:(lia) M)|].
  inversion M as [| | |? ? ? M1|? ? ? M1| |]; subst; clear M; rename M1 into M; [exact (SH 2 2 u ltac:(lia) M)|].
  inversion M as [| | |? ? ? M1|? ? ? M1| |]; subst; clear M; rename M1 into M.
  { apply (SH 3 1 u ltac:(lia)). apply seq_matches in M as (p & s & -> & P & S). apply seq_matches in S as (d & t & -> & D & T). apply seq_matches in T as (x & y & -> & X & Y).
    apply MSeq; [exact P|]. apply MSeq; [exact D|]. apply MSeq; [|exact Y]. cbn [RRepN]. rewrite <- (app_nil_r x). apply MSeq; [exact X|constructor]. }
  inversion M as [| | |? ? ? M1|? ? ? M1| |]; subst; clear M; rename M1 into M.
  { apply (SH 4 0 u ltac:(lia)). apply seq_matches in M as (p & s & -> & P & S). apply seq_matches in S as (d & t & -> & D & T).
    apply MSeq; [exact P|]. apply MSeq; [exact D|]. change t with ([] ++ t). apply MSeq; [constructor|exact T]. }
  inversion M as [| | |? ? ? M1|? ? ? M1| |]; subst; clear M; rename M1 into M.
  { apply seq_matches in M as (p & s & -> & P & S). apply seq_matches in S as (d & t & -> & D & T). apply dcolon_text in D as ->. destruct (prefix_split 5 p P) as (l & L & -> & N).
    apply (short_writes l [t] None); [exact L|split; [auto|exact I]|]. unfold octets. rewrite app_nil_r, groups_len by auto. cbn. lia. }
  apply seq_matches in M as (p & s & -> & P & D). apply dcolon_text in D as ->. destruct (prefix_split 6 p P) as (l & L & -> & N).
  apply (short_writes l [] None); [exact L|split; [constructor|exact I]|cbn; lia].
Qed.
(** 16 octets, and the ones the text stands for. *)
Theorem dec6_ok u : matches IPv6address u -> exists a, dec6 u = Some a /\ length a = 16 /\ Writes6 a u.
Proof. intros M. destruct (ipv6_writes u M) as (a & W). exists a. split; [exact (writes_dec6 a u W)|]. split; [exact (writes_length a u W)|exact W]. Qed.

(** ** The octets are the numbers written *)
Lemma dec_octet_value t : matches dec_octet t -> bnat (byte_of (decimal_value t)) = decimal_value t.
Proof.
  intros M. apply byte_of_ok. unfold dec_octet, DIGIT in M. cbn [RAlts RRepN] in M.
  repeat match goal with H : matches (RAlt _ _) _ |- _ => inversion H; subst; clear H | H : matches (RSeq _ _) _ |- _ => apply seq_matches in H as (? & ? & -> & ? & ?)
    | H : matches (RRange _ _) _ |- _ => inversion H; subst; clear H | H : matches (RChar _) _ |- _ => apply char_matches in H as -> | H : matches REps _ |- _ => inversion H; subst; clear H end;
  repeat match goal with H : bnat _ <= bnat ?c <= bnat _ |- _ => destruct c; vm_compute in H; try (exfalso; lia); clear H end; vm_compute; lia.
Qed.

(** ** Case does not matter *)
Definition LC (r : rule) : Prop := forall w, matches r w -> matches r (lower w).
Lemma lc_seq a b : LC a -> LC b -> LC (RSeq a b).
Proof. intros A B w M. apply seq_matches in M as (u & v & -> & U & V). unfold lower. rewrite map_app. apply MSeq; auto. Qed.
Lemma lc_alt a b : LC a -> LC b -> LC (RAlt a b).
Proof. intros A B w M. inversion M; subst; [apply MAltL|apply MAltR]; auto. Qed.
Lemma lc_eps : LC REps.
Proof. intros w M. inversion M. constructor. Qed.
Lemma lc_range lo hi : bnat hi < 65 -> LC (RRange lo hi).
Proof.
  intros H w M. inversion M as [|? ? c B| | | | |]; subst. unfold lower. cbn [map]. replace (lower_byte c) with c; [exact M|].
  symmetry. assert (K : bnat c < 65) by lia. clear - K. destruct c; vm_compute in K |- *; first [reflexivity|exfalso; lia].
Qed.
Lemma lc_hex : LC HEXDIG.
Proof.
  intros w M. apply matchb_spec. apply matchb_spec in M. destruct w as [|c [|d w]]; [exact M| |exfalso].
  - destruct c; vm_compute in M |- *; first [reflexivity|discriminate M].
  - apply matchb_spec in M. unfold HEXDIG, DIGIT in M. repeat match goal with H : matches _ _ |- _ => inversion H; subst; clear H end.
Qed.
Ltac lc := repeat first [apply lc_hex | apply lc_seq | apply lc_alt | apply lc_eps | apply lc_range; vm_compute; lia].
Lemma lc_h16 : LC h16.
Proof. unfold h16. cbn [RRepMax]. unfold ROpt. lc. Qed.
Theorem lc_ipv6 : LC IPv6address.
Proof.
  unfold IPv6address, h16_prefix, ls32, h16c, h16, IPv4address, dec_octet, dcolon, DIGIT. cbn [RAlts RRepN RRepMax RStr]. unfold ROpt, RChar. lc.
Qed.
Lemma lower_same r t : alpha_ok (fun b => byte_eqb (lower_byte b) b) r = true -> matches r t -> lower t = t.
Proof.
  intros A M. pose proof (alpha_ok_sound _ _ _ A M) as F. clear A M. unfold lower. induction F as [|b t H _ IH]; [reflexivity|]. cbn [map]. apply byte_eqb_eq in H. rewrite H, IH. reflexivity.
Qed.
Lemma group_lower t : matches h16 t -> group (lower t) = group t.
Proof.
  intros M. assert (F : Forall (fun b => hex_digit_value (lower_byte b) = hex_digit_value b) t).
  { pose proof (alpha_ok_sound is_hexdig h16 t ltac:(vm_compute; reflexivity) M) as F. eapply Forall_impl; [|exact F]. intros b H. destruct b; vm_compute in H |- *; first [reflexivity|discriminate H]. }
  pose proof (h16_len t M) as L. destruct t as [|a [|b [|c [|d [|e t]]]]]; cbn [length] in L; try lia; repeat match goal with H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H end;
    unfold group, pad4, lower, hexv; cbn [length map repeat List.app Nat.sub]; repeat match goal with H : hex_digit_value (lower_byte _) = _ |- _ => rewrite H; clear H end; reflexivity.
Qed.
Lemma joinc_lower l : lower (joinc COLON l) = joinc COLON (map lower l).
Proof. induction l as [|t [|t2 l] IH]; [reflexivity|reflexivity|]. change (joinc COLON (t :: t2 :: l)) with (t ++ COLON :: joinc COLON (t2 :: l)). unfold lower at 1. rewrite map_app. cbn [map].
  change (map lower_byte (joinc COLON (t2 :: l))) with (lower (joinc COLON (t2 :: l))). rewrite IH. reflexivity. Qed.
Lemma groups_lower gs v : Groups gs v -> Groups (map lower gs) v /\ octets (map lower gs) v = octets gs v /\ map lower (texts gs v) = texts (map lower gs) v.
Proof.
  intros [F V]. split; [split; [apply Forall_map; eapply Forall_impl; [|exact F]; exact lc_h16|exact V]|]. split.
  - unfold octets. f_equal. induction F as [|t gs M _ IH]; [reflexivity|]. cbn [map flat_map]. rewrite (group_lower t M), IH. reflexivity.
  - unfold texts. rewrite map_app. f_equal. destruct v as [d|]; [|reflexivity]. cbn [map]. rewrite (lower_same IPv4address d ltac:(vm_compute; reflexivity) V). reflexivity.
Qed.
Theorem writes_lower a u : Writes6 a u -> Writes6 a (lower u).
Proof.
  intros [gs v G L|l r v n G1 G2 N L].
  - destruct (groups_lower gs v G) as (G' & O & T). rewrite joinc_lower, T, <- O. apply W_full; [exact G'|congruence].
  - destruct (groups_lower l None G1) as (G1' & O1 & _). destruct (groups_lower r v G2) as (G2' & O2 & T2).
    replace (lower (joinc COLON l ++ [COLON; COLON] ++ joinc COLON (texts r v))) with (joinc COLON (map lower l) ++ [COLON; COLON] ++ joinc COLON (texts (map lower r) v)).
    + rewrite <- O1, <- O2. apply W_short; [exact G1'|exact G2'|exact N|congruence].
    + rewrite <- T2, <- !joinc_lower. unfold lower. rewrite !map_app. reflexivity.
Qed.

(** ** Examples (RFC 5952 §1) *)
From Stdlib Require String.
Import String.StringSyntax.
Example ipv6_spellings : let a := dec6 (B "2001:db8:0:0:1:0:0:1") in
  Forall (fun t => dec6 t = a) [B "2001:0db8:0:0:1:0:0:1"; B "2001:db8::1:0:0:1"; B "2001:db8:0:0:1::1"; B "2001:DB8:0:0:1::1"] /\
  a = Some [x20; x01; x0d; xb8; x00; x00; x00; x00; x00; x01; x00; x00; x00; x00; x00; x01] /\ dec6 (B "::ffff:192.0.2.1") = dec6 (B "::FFFF:c000:201") /\ dec4 (B "192.0.2.1") = [xc0; x00; x02; x01].
Proof. cbv zeta. split; [repeat constructor|]; vm_compute; auto. Qed.
