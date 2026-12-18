(** * Structural facts about the RFC profiles' parser (BC01, BC04).

    - BC01: [spec_suffix]: the remainder of an accept is a suffix of the
      input.  With [ParserSpace.spec_progress] and [spec_stable]:
      [spec_wellformed], every profile is in [ParserSpace.WellFormed].
    - BC04: [spec_cps]: the consumed prefix alone is accepted, with the
      same request and close flag and nothing left: the result of [spec]
      (its extension) does not depend on the bytes after the message.  This
      says nothing about which bytes a program reads at run time; that
      needs a proof about the implementation.  The core is [Req_frame]: a derivation of
      [Req p] on [u ++ y] that leaves [v ++ y] is a derivation on [u] that
      leaves [v]; every line read stops at an LF inside the consumed
      part ([next_line_cut]), and Content-Length content is counted, not
      delimited. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Main Prefix Stream.
Import ListNotations.

Definition sfx (y x : bytes) : Prop := exists pre, x = pre ++ y.

Lemma sfx_refl x : sfx x x.
Proof. exists []. reflexivity. Qed.

Lemma sfx_trans z y x : sfx z y -> sfx y x -> sfx z x.
Proof. intros [a ->] [b ->]. exists (b ++ a). rewrite app_assoc. reflexivity. Qed.

(** ** BC01: the remainder is a suffix *)

Lemma next_line_sfx b x c x1 : next_line b x = LOk c x1 -> sfx x1 x.
Proof.
  unfold next_line. destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  apply split_lf_spec in E as [-> _]. intros H.
  assert (z = x1) as -> by (destruct (strip_cr raw); [|destruct b]; congruence).
  exists (raw ++ [LF]). rewrite <- app_assoc. reflexivity.
Qed.

Lemma line_sfx blf bcr x c x1 : line blf bcr x = LOk c x1 -> sfx x1 x.
Proof.
  unfold line. destruct (next_line blf x) as [c0 x0| |] eqn:E; try discriminate.
  intros H. injection H as _ <-. exact (next_line_sfx _ _ _ _ E).
Qed.

Ltac lsfx E :=
  first [ pose proof (line_sfx _ _ _ _ _ E) | pose proof (line_sfx _ _ _ _ _ (E : line _ _ _ = _)) ].

Lemma Fields_sfx p pos cur first x fs x' : Fields p pos cur first x fs x' -> sfx x' x.
Proof.
  induction 1;
    match goal with E : pline _ _ _ = LOk _ _ |- _ => lsfx E end;
    eauto using sfx_trans.
Qed.

Lemma Head_sfx p x rl fs x' : Head p x rl fs x' -> sfx x' x.
Proof.
  induction 1 as [x x1 rl fs x' _ E _ IH|x c x1 rl fs x' E _ HF].
  - lsfx E. eauto using sfx_trans.
  - lsfx E. pose proof (Fields_sfx _ _ _ _ _ _ _ HF). eauto using sfx_trans.
Qed.

Lemma Chunked_sfx p x body tr x' : Chunked p x body tr x' -> sfx x' x.
Proof.
  induction 1 as [x x1 zs ext tr x' E _ _ HF|x x1 hs ext d x2 data tr x' E _ _ _ _ Hx1 _ IH].
  - apply line_sfx in E. pose proof (Fields_sfx _ _ _ _ _ _ _ HF). eauto using sfx_trans.
  - apply line_sfx in E. apply (sfx_trans _ _ _ IH). apply (sfx_trans _ x1); [|exact E].
    exists (d ++ [CR; LF]). rewrite Hx1, <- app_assoc. reflexivity.
Qed.

Lemma Body_sfx p minor fs x body tr x' f : Body p minor fs x body tr x' f -> sfx x' x.
Proof.
  intros H. destruct H.
  - eapply Chunked_sfx; eassumption.
  - subst. exists body. reflexivity.
  - apply sfx_refl.
Qed.

Lemma ReqBody_sfx p m minor fs x body tr x' f : ReqBody p m minor fs x body tr x' f -> sfx x' x.
Proof.
  unfold ReqBody. destruct (bytes_eqb m s_CONNECT); [intros (_ & _ & -> & _); apply sfx_refl|apply Body_sfx].
Qed.

Lemma Req_sfx p x r rest c : Req p x r rest c -> sfx rest x.
Proof.
  intros H. destruct H as [x m t maj minor fs x1 body tr x' forced close Hh _ _ _ _ Hb _].
  exact (sfx_trans _ _ _ (ReqBody_sfx _ _ _ _ _ _ _ _ _ Hb) (Head_sfx _ _ _ _ _ Hh)).
Qed.

Theorem spec_suffix p x r rest c : spec p x = OAccept r rest c -> exists pre, x = pre ++ rest.
Proof. intros E. exact (Req_sfx _ _ _ _ _ (spec_accept _ _ _ _ _ E)). Qed.

(** ** BC04: the consumed prefix is enough *)

Lemma split_lf_cut r w : ~ In LF r -> split_lf (r ++ LF :: w) = Some (r, w).
Proof.
  induction r as [|b r IH]; intros Hn; cbn.
  - reflexivity.
  - destruct (byte_eqb b LF) eqn:E.
    + exfalso. apply Hn. left. symmetry. apply byte_eqb_eq, E.
    + rewrite IH; [reflexivity|]. intros H. apply Hn. right. exact H.
Qed.

Lemma next_line_cut b u y c w : next_line b (u ++ y) = LOk c (w ++ y) -> next_line b u = LOk c w.
Proof.
  unfold next_line. intros H. destruct (split_lf (u ++ y)) as [[raw z]|] eqn:E; [|discriminate].
  apply split_lf_spec in E as [Ex Hn].
  assert (Hz : z = w ++ y) by (destruct (strip_cr raw); [|destruct b]; congruence). subst z.
  assert (Hu : u = raw ++ LF :: w)
    by (apply (app_inv_tail y); rewrite Ex, <- app_assoc; reflexivity).
  subst u. rewrite (split_lf_cut _ _ Hn). destruct (strip_cr raw); [|destruct b]; congruence.
Qed.

Lemma line_cut blf bcr u y c w : line blf bcr (u ++ y) = LOk c (w ++ y) -> line blf bcr u = LOk c w.
Proof.
  unfold line. destruct (next_line blf (u ++ y)) as [c0 x0| |] eqn:E; try discriminate.
  intros H. injection H as Hc Hx. subst. rewrite (next_line_cut _ _ _ _ _ E). reflexivity.
Qed.

Lemma pline_cut p pos u y c w : pline p pos (u ++ y) = LOk c (w ++ y) -> pline p pos u = LOk c w.
Proof. apply line_cut. Qed.

(** Where the next step stops: a suffix of the input that ends in [y]. *)
Lemma sfx_tail x1 v y : sfx (v ++ y) x1 -> exists w, x1 = w ++ y.
Proof. intros [pre ->]. exists (pre ++ v). rewrite app_assoc. reflexivity. Qed.

Lemma Fields_frame p pos cur first x fs x' :
  Fields p pos cur first x fs x' ->
  forall u y v, x = u ++ y -> x' = v ++ y -> Fields p pos cur first u fs v.
Proof.
  induction 1 as [cur first x x' o E Hf
                 |cur first x x1 n r o fs x' E Hn Hf HF IH
                 |cur first x x1 n w r o fs x' Hw E Hn Hne Hsp Hf HF IH
                 |x x1 b c fs x' Hc E Hb HF IH
                 |first x x1 n r b c k fs x' Hu E Hb HF IH];
    intros u y v -> ->.
  - apply F_end; [apply (pline_cut _ _ _ _ _ _ E)|exact Hf].
  - destruct (sfx_tail _ _ _ (Fields_sfx _ _ _ _ _ _ _ HF)) as [w1 ->].
    eapply F_field; [apply (pline_cut _ _ _ _ _ _ E)|exact Hn|exact Hf|apply (IH _ _ _ eq_refl eq_refl)].
  - destruct (sfx_tail _ _ _ (Fields_sfx _ _ _ _ _ _ _ HF)) as [w1 ->].
    eapply F_field_ws; [exact Hw|apply (pline_cut _ _ _ _ _ _ E)|exact Hn|exact Hne|exact Hsp|exact Hf|
                        apply (IH _ _ _ eq_refl eq_refl)].
  - destruct (sfx_tail _ _ _ (Fields_sfx _ _ _ _ _ _ _ HF)) as [w1 ->].
    eapply F_ws_line; [exact Hc|apply (pline_cut _ _ _ _ _ _ E)|exact Hb|apply (IH _ _ _ eq_refl eq_refl)].
  - destruct (sfx_tail _ _ _ (Fields_sfx _ _ _ _ _ _ _ HF)) as [w1 ->].
    eapply F_obs_fold; [exact Hu|apply (pline_cut _ _ _ _ _ _ E)|exact Hb|apply (IH _ _ _ eq_refl eq_refl)].
Qed.

Lemma Head_frame p x rl fs x' :
  Head p x rl fs x' -> forall u y v, x = u ++ y -> x' = v ++ y -> Head p u rl fs v.
Proof.
  induction 1 as [x x1 rl fs x' Hs E HH IH|x c x1 rl fs x' E Hr HF]; intros u y v -> ->.
  - destruct (sfx_tail _ _ _ (Head_sfx _ _ _ _ _ HH)) as [w1 ->].
    eapply H_skip_empty; [exact Hs|apply (pline_cut _ _ _ _ _ _ E)|apply (IH _ _ _ eq_refl eq_refl)].
  - destruct (sfx_tail _ _ _ (Fields_sfx _ _ _ _ _ _ _ HF)) as [w1 ->].
    eapply H_start; [apply (pline_cut _ _ _ _ _ _ E)|exact Hr|apply (Fields_frame _ _ _ _ _ _ _ HF _ _ _ eq_refl eq_refl)].
Qed.

Lemma Chunked_frame p x body tr x' :
  Chunked p x body tr x' -> forall u y v, x = u ++ y -> x' = v ++ y -> Chunked p u body tr v.
Proof.
  induction 1 as [x x1 zs ext tr x' E Hz He HF|x x1 hs ext d x2 data tr x' E Hh He Hp Hl Hx1 HC IH];
    intros u y v -> ->.
  - destruct (sfx_tail _ _ _ (Fields_sfx _ _ _ _ _ _ _ HF)) as [w1 ->].
    eapply C_last; [apply (line_cut _ _ _ _ _ _ E)|exact Hz|exact He|apply (Fields_frame _ _ _ _ _ _ _ HF _ _ _ eq_refl eq_refl)].
  - destruct (sfx_tail _ _ _ (Chunked_sfx _ _ _ _ _ HC)) as [w2 ->].
    subst x1. eapply (C_chunk p u (d ++ CR :: LF :: w2) hs ext d w2);
      [apply (line_cut false (bare_cr_chunk p) u y (hs ++ ext) (d ++ CR :: LF :: w2)); replace ((d ++ CR :: LF :: w2) ++ y) with (d ++ CR :: LF :: w2 ++ y)
         by (rewrite <- app_assoc; reflexivity); exact E|exact Hh|exact He|exact Hp|exact Hl|reflexivity|
       apply (IH _ _ _ eq_refl eq_refl)].
Qed.

Lemma Body_frame p minor fs x body tr x' f :
  Body p minor fs x body tr x' f -> forall u y v, x = u ++ y -> x' = v ++ y -> Body p minor fs u body tr v f.
Proof.
  intros H u y v Hx Hx'. destruct H.
  - apply B_chunked; try assumption. eapply Chunked_frame; eassumption.
  - subst. assert (u = body ++ v) as -> by (apply (app_inv_tail y); rewrite <- app_assoc; congruence).
    eapply B_length; eauto.
  - subst. assert (u = v) as -> by (apply (app_inv_tail y); congruence). apply B_none; assumption.
Qed.

Lemma ReqBody_frame p m minor fs x body tr x' f :
  ReqBody p m minor fs x body tr x' f ->
  forall u y v, x = u ++ y -> x' = v ++ y -> ReqBody p m minor fs u body tr v f.
Proof.
  unfold ReqBody. destruct (bytes_eqb m s_CONNECT).
  - intros (Hb & Ht & Hx & Hf) u y v -> ->. repeat split; try assumption.
    apply (app_inv_tail y). exact Hx.
  - intros H u y v Hx Hx'. exact (Body_frame _ _ _ _ _ _ _ _ H u y v Hx Hx').
Qed.

Theorem Req_frame p x r x' c :
  Req p x r x' c -> forall u y v, x = u ++ y -> x' = v ++ y -> Req p u r v c.
Proof.
  intros H. destruct H as [x m t maj minor fs x1 body tr x' forced close Hh Hm Ht Hho Hc Hb Hcl].
  intros u y v -> ->.
  destruct (sfx_tail _ _ _ (ReqBody_sfx _ _ _ _ _ _ _ _ _ Hb)) as [w1 ->].
  econstructor; [apply (Head_frame _ _ _ _ _ Hh _ _ _ eq_refl eq_refl)|exact Hm|exact Ht|exact Hho|exact Hc|
                 apply (ReqBody_frame _ _ _ _ _ _ _ _ _ Hb _ _ _ eq_refl eq_refl)|exact Hcl].
Qed.

Theorem spec_cps p x r rest c u :
  spec p x = OAccept r rest c -> x = u ++ rest -> spec p u = OAccept r [] c.
Proof.
  intros E Hx. pose proof (Req_frame _ _ _ _ _ (spec_accept _ _ _ _ _ E) u rest [] Hx eq_refl) as H.
  destruct (spec_complete _ _ _ _ _ H) as (r' & c' & E' & _).
  pose proof (spec_prefix_accept _ _ rest _ _ _ E') as E2. rewrite <- Hx, E in E2. cbn in E2.
  injection E2 as -> ->. exact E'.
Qed.
