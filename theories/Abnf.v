(** * L0: a deep embedding of ABNF (RFC 5234).

    A [rule] is an ABNF expression over octets; [matches r w] is its
    denotation (the octet strings the rule generates).  [matchb] is a
    decision procedure, proved to reflect [matches]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
Import ListNotations.

Inductive rule : Type :=
| REps                          (** the empty string *)
| RRange (lo hi : byte)         (** %xLO-HI *)
| RSeq (a b : rule)             (** concatenation *)
| RAlt (a b : rule)             (** alternation "/" *)
| RStar (a : rule).             (** repetition "*" *)

Inductive matches : rule -> bytes -> Prop :=
| MEps : matches REps []
| MRange lo hi c :
    bnat lo <= bnat c <= bnat hi -> matches (RRange lo hi) [c]
| MSeq a b u v : matches a u -> matches b v -> matches (RSeq a b) (u ++ v)
| MAltL a b u : matches a u -> matches (RAlt a b) u
| MAltR a b u : matches b u -> matches (RAlt a b) u
| MStarNil a : matches (RStar a) []
| MStarCons a u v : matches a u -> matches (RStar a) v -> matches (RStar a) (u ++ v).

(** Derived forms. *)
Definition RChar (c : byte) : rule := RRange c c.
Definition ROpt (a : rule) : rule := RAlt a REps.          (** [ a ] *)
Definition RPlus (a : rule) : rule := RSeq a (RStar a).    (** 1*a *)
Fixpoint RStr (s : bytes) : rule :=                          (** case-sensitive %s"..." *)
  match s with [] => REps | c :: s' => RSeq (RChar c) (RStr s') end.
Fixpoint RAlts (l : list rule) : rule :=
  match l with [] => RRange xff x00 (* empty language *) | [a] => a | a :: l' => RAlt a (RAlts l') end.

(** ** Decision procedure *)

Fixpoint dedup (l : list bytes) : list bytes :=
  match l with
  | [] => []
  | u :: l' => if existsb (bytes_eqb u) l' then dedup l' else u :: dedup l'
  end.

Lemma dedup_In u l : In u (dedup l) <-> In u l.
Proof.
  induction l as [|v l IH]; simpl; [tauto|].
  destruct (existsb (bytes_eqb v) l) eqn:E; simpl; rewrite IH; [|tauto].
  split; [tauto|]. intros [<-|H]; auto.
  apply existsb_exists in E as [w [Hw Hq]]. apply bytes_eqb_eq in Hq; subst; auto.
Qed.

Fixpoint star_iter (f : bytes -> list bytes) (n : nat) (acc : list bytes) : list bytes :=
  match n with
  | 0 => acc
  | S n' => star_iter f n' (dedup (acc ++ flat_map f acc))
  end.

Definition in_range (lo hi c : byte) : bool := (bnat lo <=? bnat c) && (bnat c <=? bnat hi).

(** [ends r w]: every [v] such that [w = u ++ v] with [matches r u]. *)
Fixpoint ends (r : rule) (w : bytes) : list bytes :=
  match r with
  | REps => [w]
  | RRange lo hi => match w with c :: w' => if in_range lo hi c then [w'] else [] | [] => [] end
  | RSeq a b => dedup (flat_map (ends b) (ends a w))
  | RAlt a b => dedup (ends a w ++ ends b w)
  | RStar a => star_iter (ends a) (length w) [w]
  end.

Definition is_nil (u : bytes) : bool := match u with [] => true | _ => false end.

Definition matchb (r : rule) (w : bytes) : bool := existsb is_nil (ends r w).

(** Soundness of [ends]. *)
Lemma star_iter_sound a f n acc w :
  (forall x v, In v (f x) -> exists u, x = u ++ v /\ matches a u) ->
  (forall v, In v acc -> exists u, w = u ++ v /\ matches (RStar a) u) ->
  forall v, In v (star_iter f n acc) -> exists u, w = u ++ v /\ matches (RStar a) u.
Proof.
  intros Hf. revert acc. induction n as [|n IH]; intros acc Hacc v Hv; simpl in Hv; [auto|].
  apply (IH (dedup (acc ++ flat_map f acc))); [|exact Hv]. intros v' Hv'. apply dedup_In, in_app_or in Hv' as [H|H]; [auto|].
  apply in_flat_map in H as [x [Hx Hvx]].
  destruct (Hacc x Hx) as [u1 [-> Hu1]]. destruct (Hf x v' Hvx) as [u2 [-> Hu2]].
  exists (u1 ++ u2). split; [rewrite app_assoc; reflexivity|].
  clear -Hu1 Hu2. remember (RStar a) as s eqn:Es. revert u2 Hu2.
  induction Hu1; inversion Es; subst; intros u2 Hu2.
  - simpl. rewrite <- (app_nil_r u2). constructor; [assumption|constructor].
  - rewrite <- app_assoc. constructor; [assumption|]. apply IHHu1_2; auto.
Qed.

Lemma ends_sound r : forall w v, In v (ends r w) -> exists u, w = u ++ v /\ matches r u.
Proof.
  induction r as [|lo hi|a IHa b IHb|a IHa b IHb|a IHa]; intros w v H; simpl in H.
  - destruct H as [<-|[]]. exists []. split; [reflexivity|constructor].
  - destruct w as [|c w]; [destruct H|]. destruct (in_range lo hi c) eqn:E; [|destruct H].
    destruct H as [<-|[]]. exists [c]. split; [reflexivity|].
    unfold in_range in E. apply andb_true_iff in E as [E1 E2]. apply Nat.leb_le in E1, E2.
    constructor; auto.
  - apply dedup_In, in_flat_map in H as [x [Hx Hv]].
    destruct (IHa _ _ Hx) as [u1 [-> Hu1]]. destruct (IHb _ _ Hv) as [u2 [-> Hu2]].
    exists (u1 ++ u2). split; [apply app_assoc|constructor; auto].
  - apply dedup_In, in_app_or in H as [H|H].
    + destruct (IHa _ _ H) as [u [-> Hu]]. exists u. split; [reflexivity|]. apply MAltL; auto.
    + destruct (IHb _ _ H) as [u [-> Hu]]. exists u. split; [reflexivity|]. apply MAltR; auto.
  - eapply star_iter_sound; [exact IHa| |exact H].
    intros v' [<-|[]]. exists []. split; [reflexivity|constructor].
Qed.

(** Completeness of [ends].  Star iterations that consume nothing can be dropped. *)
Inductive star_ne (a : rule) : bytes -> Prop :=
| SNNil : star_ne a []
| SNCons u v : u <> [] -> matches a u -> star_ne a v -> star_ne a (u ++ v).

Lemma star_ne_of a w : matches (RStar a) w -> star_ne a w.
Proof.
  intros H. remember (RStar a) as s eqn:Es. induction H; inversion Es; subst.
  - constructor.
  - destruct u as [|c u].
    + simpl. auto.
    + constructor; auto. discriminate.
Qed.

Fixpoint reach (f : bytes -> list bytes) (k : nat) (acc : list bytes) (z : bytes) : Prop :=
  match k with
  | 0 => In z acc
  | S k' => exists x, reach f k' acc x /\ In z (f x)
  end.

Lemma reach_shift f k acc z :
  reach f (S k) acc z -> reach f k (dedup (acc ++ flat_map f acc)) z.
Proof.
  revert z; induction k as [|k IH]; intros z [x [Hx Hz]].
  - simpl in *. apply dedup_In, in_or_app. right. apply in_flat_map. eauto.
  - exists x. split; auto.
Qed.

Lemma star_iter_reach f n : forall acc k z, k <= n -> reach f k acc z -> In z (star_iter f n acc).
Proof.
  induction n as [|n IH]; intros acc k z Hk Hr.
  - assert (k = 0) by lia. subst. exact Hr.
  - simpl. destruct k as [|k].
    + apply (IH _ 0); [lia|]. simpl. apply dedup_In, in_or_app. auto.
    + apply (IH _ k); [lia|]. apply reach_shift. exact Hr.
Qed.

Lemma reach_prepend f k x y z : In y (f x) -> reach f k [y] z -> reach f (S k) [x] z.
Proof.
  revert z; induction k as [|k IH]; intros z Hy Hr.
  - simpl in Hr. destruct Hr as [<-|[]]. exists x. simpl. auto.
  - destruct Hr as [w [Hw Hz]]. exists w. split; auto.
Qed.

Lemma ends_complete r : forall u v, matches r u -> In v (ends r (u ++ v)).
Proof.
  induction r as [|lo hi|a IHa b IHb|a IHa b IHb|a IHa]; intros u v H; simpl.
  - inversion H; subst. simpl. auto.
  - inversion H; subst. simpl. unfold in_range.
    match goal with Hr : _ <= _ <= _ |- _ => destruct Hr as [H1 H2] end.
    apply Nat.leb_le in H1, H2. rewrite H1, H2. simpl. auto.
  - inversion H; subst. apply dedup_In, in_flat_map. exists (v0 ++ v).
    rewrite <- app_assoc. split; [apply IHa; auto | apply IHb; auto].
  - apply dedup_In, in_or_app. inversion H; subst; [left; apply IHa | right; apply IHb]; auto.
  - apply star_ne_of in H.
    assert (Hk : exists k, k <= length u /\ reach (ends a) k [u ++ v] v).
    { clear -H IHa. induction H as [|u1 u2 Hne Hm Hs IH].
      - exists 0. simpl. auto.
      - destruct IH as [k [Hk Hr]]. exists (S k). split.
        + rewrite length_app. destruct u1; [congruence|simpl; lia].
        + rewrite <- app_assoc. eapply reach_prepend; [|exact Hr]. apply IHa. exact Hm. }
    destruct Hk as [k [Hk Hr]]. eapply star_iter_reach; [|exact Hr]. rewrite length_app. lia.
Qed.

Theorem matchb_spec r w : matchb r w = true <-> matches r w.
Proof.
  unfold matchb. split.
  - intros H. apply existsb_exists in H as [v [Hv Hn]]. destruct v; [|discriminate].
    destruct (ends_sound _ _ _ Hv) as [u [-> Hu]]. rewrite app_nil_r. exact Hu.
  - intros H. apply existsb_exists. exists []. split; [|reflexivity].
    rewrite <- (app_nil_r w). apply ends_complete. exact H.
Qed.

(** ** Useful inversion facts *)

(** Character classes: rules all of whose words are single octets. *)
Fixpoint charclass (r : rule) : bool :=
  match r with
  | RRange _ _ => true
  | RAlt a b => charclass a && charclass b
  | _ => false
  end.

Lemma charclass_single r w : charclass r = true -> matches r w -> exists b, w = [b].
Proof.
  revert w; induction r; intros w Hc Hm; simpl in Hc; try discriminate.
  - inversion Hm; subst. eauto.
  - apply andb_true_iff in Hc as [H1 H2]. inversion Hm; subst; eauto.
Qed.

Lemma star_charclass r w :
  charclass r = true -> matches (RStar r) w -> Forall (fun b => matchb r [b] = true) w.
Proof.
  intros Hc H. remember (RStar r) as s eqn:Es. induction H; inversion Es; subst; auto.
  destruct (charclass_single _ _ Hc H) as [b ->]. simpl. constructor; auto.
  apply matchb_spec. exact H.
Qed.

Lemma plus_charclass r w :
  charclass r = true -> matches (RPlus r) w -> w <> [] /\ Forall (fun b => matchb r [b] = true) w.
Proof.
  intros Hc H. inversion H as [| | a b u v Hu Hv | | | |]; subst. destruct (charclass_single _ _ Hc Hu) as [b ->].
  split; [discriminate|]. constructor; [apply matchb_spec; auto|]. apply star_charclass; auto.
Qed.

Lemma charclass_star_of r w :
  Forall (fun b => matchb r [b] = true) w -> matches (RStar r) w.
Proof.
  induction 1 as [|b w Hb _ IH]; [constructor|].
  change (b :: w) with ([b] ++ w). constructor; auto. apply matchb_spec. exact Hb.
Qed.

Lemma matches_star_app a u v : matches (RStar a) u -> matches (RStar a) v -> matches (RStar a) (u ++ v).
Proof.
  intros H. remember (RStar a) as s eqn:Es. revert v. induction H; inversion Es; subst; intros w Hw; auto.
  rewrite <- app_assoc. constructor; auto.
Qed.

Lemma matches_str s w : matches (RStr s) w <-> w = s.
Proof.
  revert w; induction s as [|c s IH]; intros w; simpl.
  - split; [intros H; inversion H; auto|intros ->; constructor].
  - split.
    + intros H. inversion H as [| | a b u v Hc Hs | | | |]; subst.
      inversion Hc as [|lo hi c' Hr| | | | |]; subst. apply IH in Hs. subst.
      destruct Hr as [H1 H2]. simpl. f_equal. apply bnat_inj. lia.
    + intros ->. change (c :: s) with ([c] ++ s). constructor; [constructor; lia|apply IH; auto].
Qed.

(** ** Alphabet and first-octet facts, decided by computation *)

Definition range_bytes (lo hi : byte) : list byte :=
  flat_map (fun n => match Byte.of_nat n with Some b => [b] | None => [] end)
           (seq (bnat lo) (S (bnat hi) - bnat lo)).

Lemma range_bytes_In lo hi c : bnat lo <= bnat c <= bnat hi -> In c (range_bytes lo hi).
Proof.
  intros [H1 H2]. unfold range_bytes. apply in_flat_map. exists (bnat c). split.
  - apply in_seq. lia.
  - unfold bnat. rewrite Byte.of_to_nat. simpl. auto.
Qed.

(** [alpha_ok P r]: every octet of every word of [r] satisfies [P]. *)
Fixpoint alpha_ok (P : byte -> bool) (r : rule) : bool :=
  match r with
  | REps => true
  | RRange lo hi => forallb P (range_bytes lo hi)
  | RSeq a b | RAlt a b => alpha_ok P a && alpha_ok P b
  | RStar a => alpha_ok P a
  end.

Lemma alpha_ok_sound P r w : alpha_ok P r = true -> matches r w -> Forall (fun b => P b = true) w.
Proof.
  intros Ha H. induction H; simpl in Ha; try apply andb_true_iff in Ha as [Ha1 Ha2].
  - constructor.
  - constructor; [|constructor]. eapply forallb_forall; [exact Ha|]. apply range_bytes_In. auto.
  - apply Forall_app. auto.
  - auto.
  - auto.
  - constructor.
  - apply Forall_app. auto.
Qed.

Fixpoint nullable (r : rule) : bool :=
  match r with
  | REps | RStar _ => true
  | RRange _ _ => false
  | RSeq a b => nullable a && nullable b
  | RAlt a b => nullable a || nullable b
  end.

Lemma nullable_complete r : matches r [] -> nullable r = true.
Proof.
  intros H. remember [] as w eqn:Ew. induction H; simpl; auto; try discriminate.
  - apply app_eq_nil in Ew as [-> ->]. rewrite IHmatches1, IHmatches2; auto.
  - rewrite IHmatches; auto.
  - rewrite IHmatches; auto. apply orb_true_r.
Qed.

(** [first_ok P r]: the first octet of every non-empty word of [r] satisfies [P]. *)
Fixpoint first_ok (P : byte -> bool) (r : rule) : bool :=
  match r with
  | REps => true
  | RRange lo hi => forallb P (range_bytes lo hi)
  | RSeq a b => first_ok P a && (if nullable a then first_ok P b else true)
  | RAlt a b => first_ok P a && first_ok P b
  | RStar a => first_ok P a
  end.

Lemma first_ok_sound P r b w : first_ok P r = true -> matches r (b :: w) -> P b = true.
Proof.
  intros Ha H. remember (b :: w) as bw eqn:E. revert b w E.
  induction H; intros b0 w0 E; simpl in Ha; try discriminate.
  - inversion E; subst. eapply forallb_forall; [exact Ha|]. apply range_bytes_In; auto.
  - apply andb_true_iff in Ha as [Ha1 Ha2]. destruct u as [|c u].
    + simpl in E. apply nullable_complete in H. rewrite H in Ha2. eauto.
    + inversion E; subst. eauto.
  - apply andb_true_iff in Ha as [Ha1 _]. eauto.
  - apply andb_true_iff in Ha as [_ Ha2]. eauto.
  - destruct u as [|c u]; simpl in E; [eauto|]. inversion E; subst. eauto.
Qed.

Lemma plus_of r w : w <> [] -> Forall (fun b => matchb r [b] = true) w -> matches (RPlus r) w.
Proof.
  intros Hne H. destruct H as [|b w Hb H]; [congruence|].
  change (b :: w) with ([b] ++ w). constructor; [apply matchb_spec; auto|apply charclass_star_of; auto].
Qed.
