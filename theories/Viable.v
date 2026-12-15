(** * Viable prefixes of an ABNF rule

    [viable r u] decides whether some extension of [u] is in the language
    of [r] ([viable_spec]).  The executable layer uses it to reject a
    partial line as soon as no completion can pass the line's own check
    (validation V6): a request-line, a field name before its colon, or a
    chunk-size line.  It reuses [ends] (every split after a full match of
    a sub-rule), so it is as costly as [matchb]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf.
Import ListNotations.

(** [nonempty r]: the language of [r] is not empty. *)
Fixpoint nonempty (r : rule) : bool :=
  match r with
  | REps | RStar _ => true
  | RRange lo hi => bnat lo <=? bnat hi
  | RSeq a b => nonempty a && nonempty b
  | RAlt a b => nonempty a || nonempty b
  end.

Lemma nonempty_sound r : nonempty r = true -> exists w, matches r w.
Proof.
  induction r as [|lo hi|a IHa b IHb|a IHa b IHb|a IHa]; cbn [nonempty]; intros H.
  - exists []. constructor.
  - apply Nat.leb_le in H. exists [lo]. constructor. lia.
  - apply andb_true_iff in H as [Ha Hb]. destruct (IHa Ha) as [u Hu]. destruct (IHb Hb) as [v Hv].
    exists (u ++ v). constructor; assumption.
  - apply orb_true_iff in H as [H|H]; [destruct (IHa H) as [u Hu]|destruct (IHb H) as [u Hu]];
      exists u; [apply MAltL|apply MAltR]; exact Hu.
  - exists []. constructor.
Qed.

Lemma nonempty_complete r w : matches r w -> nonempty r = true.
Proof.
  induction 1; cbn [nonempty]; auto.
  - apply Nat.leb_le. lia.
  - rewrite IHmatches1, IHmatches2. reflexivity.
  - rewrite IHmatches. reflexivity.
  - rewrite IHmatches. apply orb_true_r.
Qed.

(** [viable r u]: some [z] makes [u ++ z] a word of [r]. *)
Fixpoint viable (r : rule) (u : bytes) : bool :=
  match r with
  | REps => is_nil u
  | RRange lo hi =>
      match u with
      | [] => bnat lo <=? bnat hi
      | [c] => in_range lo hi c
      | _ => false
      end
  | RSeq a b => (viable a u && nonempty b) || existsb (viable b) (ends a u)
  | RAlt a b => viable a u || viable b u
  | RStar a => existsb (fun v => is_nil v || viable a v) (ends (RStar a) u)
  end.

Lemma viable_sound r : forall u, viable r u = true -> exists z, matches r (u ++ z).
Proof.
  induction r as [|lo hi|a IHa b IHb|a IHa b IHb|a IHa]; intros u H; cbn [viable] in H.
  - destruct u; [|discriminate]. exists []. constructor.
  - destruct u as [|c [|c' u]]; try discriminate.
    + apply Nat.leb_le in H. exists [lo]. constructor. lia.
    + exists []. unfold in_range in H. apply andb_true_iff in H as [H1 H2].
      apply Nat.leb_le in H1, H2. constructor. lia.
  - apply orb_true_iff in H as [H|H].
    + apply andb_true_iff in H as [H1 H2]. destruct (IHa _ H1) as [z1 Hz1].
      destruct (nonempty_sound _ H2) as [z2 Hz2]. exists (z1 ++ z2). rewrite app_assoc.
      constructor; assumption.
    + apply existsb_exists in H as [v [Hv Hb]]. destruct (ends_sound _ _ _ Hv) as [w [-> Hw]].
      destruct (IHb _ Hb) as [z Hz]. exists z. rewrite <- app_assoc. constructor; assumption.
  - apply orb_true_iff in H as [H|H]; [destruct (IHa _ H) as [z Hz]|destruct (IHb _ H) as [z Hz]];
      exists z; [apply MAltL|apply MAltR]; exact Hz.
  - apply existsb_exists in H as [v [Hv Hb]]. destruct (ends_sound _ _ _ Hv) as [w [-> Hw]].
    apply orb_true_iff in Hb as [Hb|Hb].
    + destruct v; [|discriminate]. exists []. rewrite !app_nil_r. exact Hw.
    + destruct (IHa _ Hb) as [z Hz]. exists z. rewrite <- app_assoc.
      apply matches_star_app; [exact Hw|]. rewrite <- (app_nil_r (v ++ z)). constructor; [exact Hz|constructor].
Qed.

Lemma ends_star_mono a u v w : In w (ends (RStar a) v) -> matches (RStar a) u -> In w (ends (RStar a) (u ++ v)).
Proof.
  intros Hw Hu. destruct (ends_sound _ _ _ Hw) as [u' [-> Hu']].
  rewrite app_assoc. apply ends_complete. apply matches_star_app; assumption.
Qed.

Lemma viable_star a (IHa : forall u z, matches a (u ++ z) -> viable a u = true) :
  forall x, star_ne a x -> forall u z, x = u ++ z ->
  existsb (fun v => is_nil v || viable a v) (ends (RStar a) u) = true.
Proof.
  induction 1 as [|u1 v1 Hne Hm Hs IH]; intros u z E.
  - symmetry in E. apply app_eq_nil in E as [-> _]. apply existsb_exists. exists [].
    split; [|reflexivity]. apply (ends_complete _ [] []). constructor.
  - apply app_eq_app in E as [l [[E1 E2]|[E1 E2]]].
    + (* u1 = u ++ l: u is inside the first iteration *)
      subst u1. apply existsb_exists. exists u. split.
      * apply (ends_complete _ [] u). constructor.
      * rewrite (IHa u l Hm). apply orb_true_r.
    + (* u = u1 ++ l: one full iteration, then recurse *)
      subst u v1. specialize (IH l z eq_refl). apply existsb_exists in IH as [v [Hv Hb]].
      apply existsb_exists. exists v. split; [|exact Hb].
      apply ends_star_mono; [exact Hv|]. rewrite <- (app_nil_r u1). constructor; [exact Hm|constructor].
Qed.

Lemma range_inv lo hi w : matches (RRange lo hi) w -> exists c, w = [c] /\ bnat lo <= bnat c <= bnat hi.
Proof. intros H. inversion H. eauto. Qed.

Lemma seq_inv a b w : matches (RSeq a b) w -> exists u v, u ++ v = w /\ matches a u /\ matches b v.
Proof. intros H. inversion H. eauto. Qed.

Lemma viable_complete r : forall u z, matches r (u ++ z) -> viable r u = true.
Proof.
  induction r as [|lo hi|a IHa b IHb|a IHa b IHb|a IHa]; intros u z H; cbn [viable].
  - inversion H as [E| | | | | |]. destruct u; [reflexivity|discriminate].
  - destruct (range_inv _ _ _ H) as [c [E Hr]].
    destruct u as [|c' [|c'' u]].
    + apply Nat.leb_le. lia.
    + cbn in E. injection E as E _. subst c'. unfold in_range. apply andb_true_iff.
      split; apply Nat.leb_le; lia.
    + cbn in E. discriminate.
  - destruct (seq_inv _ _ _ H) as (u1 & u2 & E & H1 & H2).
    apply app_eq_app in E as [l [[E1 E2]|[E1 E2]]].
    + subst u1. rewrite (IHa u l H1), (nonempty_complete _ _ H2). reflexivity.
    + subst u u2. apply orb_true_iff. right. apply existsb_exists. exists l. split.
      * apply ends_complete. exact H1.
      * exact (IHb l z H2).
  - inversion H; subst; [rewrite (IHa u z); auto|rewrite (IHb u z); auto; apply orb_true_r].
  - apply star_ne_of in H. exact (viable_star a IHa _ H u z eq_refl).
Qed.

Theorem viable_spec r u : viable r u = true <-> exists z, matches r (u ++ z).
Proof.
  split; [apply viable_sound|]. intros [z Hz]. exact (viable_complete _ _ _ Hz).
Qed.

Lemma viable_prefix r u z : viable r (u ++ z) = true -> viable r u = true.
Proof.
  intros H. apply viable_spec in H as [z' Hz]. rewrite <- app_assoc in Hz. exact (viable_complete _ _ _ Hz).
Qed.

(** ** Bare CR read as SP *)

(** [cr_sp_ok r]: wherever [r] admits a CR it also admits SP (within one
    range, or within one character-class alternation), so the replacement
    of bare CRs by SP (RFC 9112 §2.2) keeps a word in [r]. *)
Fixpoint cr_sp_ok (r : rule) : bool :=
  match r with
  | REps => true
  | RRange lo hi => implb (in_range lo hi CR) (in_range lo hi SP)
  | RSeq a b => cr_sp_ok a && cr_sp_ok b
  | RAlt a b =>
      if charclass r then implb (matchb r [CR]) (matchb r [SP]) else cr_sp_ok a && cr_sp_ok b
  | RStar a => cr_sp_ok a
  end.

Lemma sub_byte_id b : b <> CR -> sub_byte CR SP b = b.
Proof.
  intros H. unfold sub_byte. destruct (byte_eqb b CR) eqn:E; [|reflexivity].
  apply byte_eqb_eq in E. contradiction.
Qed.

Lemma cr_sp_map r : forall w, cr_sp_ok r = true -> matches r w -> matches r (map (sub_byte CR SP) w).
Proof.
  induction r as [|lo hi|a IHa b IHb|a IHa b IHb|a IHa]; intros w Hc H; cbn [cr_sp_ok] in Hc.
  - inversion H. constructor.
  - destruct (range_inv _ _ _ H) as [c [-> Hr]]. cbn [map].
    destruct (byte_eqb c CR) eqn:E.
    + apply byte_eqb_eq in E. subst c. replace (sub_byte CR SP CR) with SP by reflexivity.
      assert (Hi : in_range lo hi CR = true).
      { unfold in_range. apply andb_true_iff. split; apply Nat.leb_le; lia. }
      rewrite Hi in Hc. cbn in Hc. unfold in_range in Hc. apply andb_true_iff in Hc as [H1 H2].
      apply Nat.leb_le in H1, H2. constructor. lia.
    + unfold sub_byte. rewrite E. exact H.
  - apply andb_true_iff in Hc as [H1 H2]. destruct (seq_inv _ _ _ H) as (u & v & <- & Hu & Hv).
    rewrite map_app. constructor; auto.
  - destruct (charclass (RAlt a b)) eqn:C.
    + destruct (charclass_single _ _ C H) as [c ->]. cbn [map].
      destruct (byte_eqb c CR) eqn:E.
      * apply byte_eqb_eq in E. subst c. replace (sub_byte CR SP CR) with SP by reflexivity.
        apply matchb_spec. apply matchb_spec in H. rewrite H in Hc. exact Hc.
      * unfold sub_byte. rewrite E. exact H.
    + apply andb_true_iff in Hc as [H1 H2]. inversion H; subst; [apply MAltL|apply MAltR]; auto.
  - remember (RStar a) as s eqn:Es. induction H; inversion Es; subst.
    + constructor.
    + rewrite map_app. constructor; auto.
Qed.
