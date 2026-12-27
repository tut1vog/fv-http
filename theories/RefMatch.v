(** A matcher for the ABNF rules that takes time linear in the word.

    [Abnf.matchb] computes the set of all suffixes, which takes minutes on
    a field value of a few hundred octets. [quick] follows the partial
    derivatives of the rule (Antimirov), of which there are only as many as
    the rule has places. It is the same function, by [quick_ok]; the
    extraction puts it in the place of [matchb] (ref/ExtractRef.v). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf.
Import ListNotations.

Fixpoint empty_ok (r : rule) : bool :=
  match r with
  | REps => true | RRange _ _ => false
  | RSeq a b => empty_ok a && empty_ok b
  | RAlt a b => empty_ok a || empty_ok b
  | RStar _ => true end.
Definition then_ (b a : rule) := match a with REps => b | _ => RSeq a b end.
(** What may remain of the rule after the octet [c]. *)
Fixpoint after (c : byte) (r : rule) : list rule :=
  match r with
  | REps => []
  | RRange lo hi => if in_range lo hi c then [REps] else []
  | RSeq a b => map (then_ b) (after c a) ++ (if empty_ok a then after c b else [])
  | RAlt a b => after c a ++ after c b
  | RStar a => map (then_ (RStar a)) (after c a) end.

Fixpoint same (r s : rule) : bool :=
  match r, s with
  | REps, REps => true
  | RRange a b, RRange c d => bytes_eqb [a;b] [c;d]
  | RSeq a b, RSeq c d | RAlt a b, RAlt c d => same a c && same b d
  | RStar a, RStar b => same a b
  | _, _ => false end.
Fixpoint each_once (l : list rule) : list rule :=
  match l with [] => [] | r :: l => if existsb (same r) l then each_once l else r :: each_once l end.
Fixpoint walk (rs : list rule) (w : bytes) : bool :=
  match rs, w with
  | [], _ => false
  | _, [] => existsb empty_ok rs
  | _, c :: w => walk (each_once (flat_map (after c) rs)) w end.
Definition quick (r : rule) (w : bytes) : bool := walk [r] w.

Lemma seq_parts a b w : matches (RSeq a b) w -> exists u v, w = u ++ v /\ matches a u /\ matches b v.
Proof. inversion 1; subst. eauto. Qed.
Lemma empty_right r : empty_ok r = true <-> matches r [].
Proof.
  induction r as [|lo hi|a IHa b IHb|a IHa b IHb|a IHa]; cbn.
  - split; [constructor|reflexivity].
  - split; [discriminate|inversion 1].
  - rewrite andb_true_iff, IHa, IHb. split; [intros [A B]; exact (MSeq _ _ [] [] A B)|].
    intros M. apply seq_parts in M as (u & v & E & A & B). symmetry in E. apply app_eq_nil in E as [-> ->]. auto.
  - rewrite orb_true_iff, IHa, IHb. split; [intros [A|A]; [now apply MAltL|now apply MAltR]|inversion 1; auto].
  - split; [constructor|reflexivity].
Qed.
Lemma then_right a b w : matches (then_ b a) w <-> matches (RSeq a b) w.
Proof.
  destruct a; try reflexivity. cbn. split; [intros M; exact (MSeq _ _ [] w (MEps) M)|].
  intros M. apply seq_parts in M as (u & v & -> & A & B). inversion A; subst. exact B.
Qed.
Lemma after_right c r : forall w, matches r (c :: w) <-> exists s, In s (after c r) /\ matches s w.
Proof.
  induction r as [|lo hi|a IHa b IHb|a IHa b IHb|a IHa]; intros w; cbn [after].
  - split; [inversion 1|intros (s & [] & _)].
  - destruct (in_range lo hi c) eqn:E.
    + unfold in_range in E. apply andb_true_iff in E as [E1 E2]. apply Nat.leb_le in E1, E2. split.
      * inversion 1; subst. exists REps. split; [now left|constructor].
      * intros (s & [<-|[]] & M). inversion M; subst. now constructor.
    + split; [|intros (s & [] & _)]. inversion 1; subst. match goal with X : _ <= _ <= _ |- _ => destruct X as [L U] end. unfold in_range in E.
      apply Nat.leb_le in L, U. rewrite L, U in E. discriminate.
  - split.
    + intros M. apply seq_parts in M as (u & v & E & A & B). destruct u as [|d u]; cbn in E.
      * subst v. apply empty_right in A. rewrite A. apply IHb in B as (s & I & M). exists s. split; [apply in_or_app; now right|exact M].
      * injection E as <- ->. apply IHa in A as (s & I & M). exists (then_ b s). split; [apply in_or_app; left; now apply in_map|]. apply then_right. now constructor.
    + intros (s & I & M). apply in_app_or in I as [I|I].
      * apply in_map_iff in I as (t & <- & I). apply then_right in M. apply seq_parts in M as (u & v & -> & A & B).
        rewrite app_comm_cons. constructor; [apply IHa; eauto|exact B].
      * destruct (empty_ok a) eqn:N; [|destruct I]. apply empty_right in N. apply (MSeq _ _ [] _ N). apply IHb. eauto.
  - split.
    + inversion 1; subst; [match goal with X : matches a _ |- _ => apply IHa in X as (s & I & M) end|match goal with X : matches b _ |- _ => apply IHb in X as (s & I & M) end];
        exists s; (split; [apply in_or_app; auto|exact M]).
    + intros (s & I & M). apply in_app_or in I as [I|I]; [apply MAltL, IHa|apply MAltR, IHb]; eauto.
  - split.
    + intros M. apply star_ne_of in M. inversion M as [|u v N A B E]; subst. destruct u as [|d u]; [contradiction|]. injection E as -> <-.
      apply IHa in A as (s & I & A). exists (then_ (RStar a) s). split; [now apply in_map|]. apply then_right. constructor; [exact A|].
      clear -B. induction B; [constructor|now constructor].
    + intros (s & I & M). apply in_map_iff in I as (t & <- & I). apply then_right in M. apply seq_parts in M as (u & v & -> & A & B).
      rewrite app_comm_cons. constructor; [apply IHa; eauto|exact B].
Qed.
Lemma same_eq r : forall s, same r s = true -> r = s.
Proof.
  induction r; intros [] E; try discriminate; cbn [same] in E; try reflexivity.
  - apply bytes_eqb_eq in E. now injection E as -> ->.
  - apply andb_true_iff in E as [A B]. f_equal; auto.
  - apply andb_true_iff in E as [A B]. f_equal; auto.
  - f_equal; auto.
Qed.
Lemma each_once_in r l : In r (each_once l) <-> In r l.
Proof.
  induction l as [|s l IH]; [reflexivity|]. cbn [each_once]. destruct (existsb (same s) l) eqn:E; cbn [In]; rewrite IH; [|reflexivity].
  split; [now right|]. intros [<-|I]; [|exact I]. apply existsb_exists in E as (t & I & E). apply same_eq in E. now subst.
Qed.
Lemma walk_right w : forall rs, walk rs w = true <-> exists r, In r rs /\ matches r w.
Proof.
  induction w as [|c w IH]; intros rs.
  - destruct rs as [|r rs]; [split; [discriminate|intros (? & [] & _)]|]. cbn [walk]. rewrite existsb_exists. split; intros (s & I & M); exists s; (split; [exact I|now apply empty_right]).
  - destruct rs as [|r rs]; [split; [discriminate|intros (? & [] & _)]|]. cbn [walk]. rewrite IH. split.
    + intros (s & I & M). apply (proj1 (each_once_in _ _)) in I. apply in_flat_map in I as (t & I & J). exists t. split; [exact I|]. apply after_right. eauto.
    + intros (t & I & M). apply after_right in M as (s & J & M). exists s. split; [|exact M]. apply (proj2 (each_once_in _ _)). apply in_flat_map. eauto.
Qed.

Theorem quick_ok r w : quick r w = matchb r w.
Proof.
  apply eq_true_iff_eq. unfold quick. rewrite walk_right, matchb_spec. split; [now intros (s & [<-|[]] & M)|intros M; exists r; split; [now left|exact M]].
Qed.
