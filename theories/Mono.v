(** * Monotonicity of the spec in the profile: more permissions, more
    accepted inputs. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec.
Import ListNotations.

Lemma profile_le_lenient p : profile_le p lenient.
Proof. repeat split; auto. Qed.

Lemma profile_le_strict p : profile_le strict p.
Proof. repeat split; simpl; discriminate. Qed.

Lemma next_line_mono b1 b2 x c x' :
  (b1 = true -> b2 = true) -> next_line b1 x = LOk c x' -> next_line b2 x = LOk c x'.
Proof.
  unfold next_line. intros Hb H. destruct (split_lf x) as [[raw z]|]; [|discriminate].
  destruct (strip_cr raw); [exact H|]. destruct b1; [rewrite Hb; auto|discriminate].
Qed.

Section Mono.
  Variables p q : Profile.
  Hypothesis Hle : profile_le p q.

  Lemma Fields_mono cur first x fs x' : Fields p cur first x fs x' -> Fields q cur first x fs x'.
  Proof.
    destruct Hle as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
    induction 1.
    - eapply F_end; eauto. eapply next_line_mono; eauto.
    - eapply F_field; eauto. eapply next_line_mono; eauto.
    - eapply F_ws_line; eauto. eapply next_line_mono; eauto.
    - eapply F_obs_fold; eauto. eapply next_line_mono; eauto.
  Qed.

  Lemma ReqLine_mono c rl : ReqLine p c rl -> ReqLine q c rl.
  Proof.
    destruct Hle as (H1 & H2 & H3 & _). intros H; inversion H; subst.
    - apply RL_strict; auto.
    - apply RL_lenient; auto.
  Qed.

  Lemma Head_mono x rl fs x' : Head p x rl fs x' -> Head q x rl fs x'.
  Proof.
    destruct Hle as (H1 & H2 & _). induction 1.
    - eapply H_skip_empty; eauto. eapply next_line_mono; eauto.
    - eapply H_start; eauto using ReqLine_mono, Fields_mono. eapply next_line_mono; eauto.
  Qed.

  Lemma Chunked_mono x d tr x' : Chunked p x d tr x' -> Chunked q x d tr x'.
  Proof.
    induction 1.
    - eapply C_last; eauto using Fields_mono.
    - eapply C_chunk; eauto.
  Qed.

  Lemma Body_mono minor fs x b tr x' f : Body p minor fs x b tr x' f -> Body q minor fs x b tr x' f.
  Proof.
    destruct Hle as (_ & _ & _ & _ & _ & H6 & H7 & H8 & H9). intros H; inversion H; subst.
    - apply B_chunked; auto using Chunked_mono.
    - eapply B_length; eauto.
    - apply B_none; auto.
  Qed.

  Lemma Req_mono x r x' c : Req p x r x' c -> Req q x r x' c.
  Proof.
    intros H; inversion H; subst. econstructor; eauto using Head_mono, Body_mono.
  Qed.
End Mono.
