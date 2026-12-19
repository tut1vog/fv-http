(** * IP10 (file IPInstance): non-vacuity of the IP definitions on a small cross-protocol model

    A toy translation between two message formats, unrelated to any
    HTTP implementation.  Source messages [M1 := nat * bool] (an
    operation code and a flag) mean themselves.  Target messages
    [M2 := list nat] are read by [rd]: [[m; 0]] means [(m, false)],
    [[m; 1]] means [(m, true)], [[m; 2]] is ambiguous (both), anything
    else means nothing.

    - [enc] writes the flag as 0 or 1: it accepts everything and
      preserves exactly ([enc_accept]); with the reverse reading it
      round-trips ([enc_roundtrip], by IP07).
    - [drop] always writes 0: exact for the observer that sees only the
      operation ([obs_ker fst]), not for the finest one ([drop_observer]).
    - [amb] writes 2 for a set flag: complete (no intent lost), not sound
      (an intent invented) ([amb_complete_not_sound]).
    - [junk] writes [[]]: sound, not complete, and not accepted-and-
      preserving on any interpretable input ([junk_sound_only]).
    - [penc] rejects set flags: preserves what it accepts, accepts and
      preserves on unset flags, not on all messages ([penc_reject]).

    [ip_nonvacuous] collects, for each core definition of IP02-IP08, an
    instance where it holds and one where it fails, none of them by an
    empty transformation or an uninterpretable message. *)
From Stdlib Require Import List Setoid.
From FvHttp Require Import IPIntent IPPreserve IPCompose IPRefine.
Import ListNotations.

Definition M1 : Type := nat * bool.
Definition M2 : Type := list nat.
Definition s1 : Sem M1 M1 := sself M1.

Definition rd : Sem M2 M1 := fun y i =>
  match y with
  | [m; 0] => i = (m, false)
  | [m; 1] => i = (m, true)
  | [m; 2] => i = (m, false) \/ i = (m, true)
  | _ => False
  end.

Definition enc (x : M1) : M2 := [fst x; if snd x then 1 else 0].
Definition drop (x : M1) : M2 := [fst x; 0].
Definition amb (x : M1) : M2 := [fst x; if snd x then 2 else 0].
Definition junk (_ : M1) : M2 := [].
Definition penc (x : M1) : option M2 := if snd x then None else Some [fst x; 0].
Definition dec (y : M2) : option M1 := match y with [m; 0] => Some (m, false) | [m; 1] => Some (m, true) | _ => None end.

Lemma rd_enc x i : rd (enc x) i <-> i = x.
Proof. destruct x as [m []]; cbn; reflexivity. Qed.

Theorem enc_accept : IPAccept s1 rd (obs_eq M1) (fun _ => True) (graph enc).
Proof.
  apply ipaccept_graph. split; [intros x _; apply fsem_interpretable|]. intros x _. apply ieq_eq. intros i.
  rewrite rd_enc. unfold s1, sself, fsem. split; intros ->; reflexivity.
Qed.

Theorem enc_roundtrip : IPExact s1 s1 (obs_eq M1) (comp (graph enc) (pgraph dec)).
Proof.
  apply (ip_exact_comp s1 rd s1).
  - apply ipf_exact_graph. intros x. destruct (proj1 (ipaccept_graph s1 rd (obs_eq M1) (fun _ => True) enc) enc_accept) as [_ H].
    exact (H x Logic.I).
  - intros y x E. apply ieq_eq. intros i. unfold s1, sself, fsem.
    destruct y as [|m [|[|[|n]] [|]]]; cbn in E |- *; try discriminate E; injection E as <-; split; intros ->; reflexivity.
Qed.

Theorem drop_observer :
  IPExactF s1 rd (obs_ker (@fst nat bool)) drop /\ ~ IPExactF s1 rd (obs_eq M1) drop.
Proof.
  split.
  - intros [m b]. apply ieq_lift. unfold s1, sself, fsem. cbn. split.
    + intros i ->. exists (m, false). split; reflexivity.
    + intros j ->. exists (m, b). split; reflexivity.
  - intros H. pose proof (proj1 (ieq_eq s1 rd (0, true) (drop (0, true))) (H (0, true)) (0, true)) as K.
    unfold s1, sself, fsem in K. cbn in K. discriminate (proj1 K eq_refl).
Qed.

Theorem amb_complete_not_sound : IPCompleteF s1 rd (obs_eq M1) amb /\ ~ IPSoundF s1 rd (obs_eq M1) amb.
Proof.
  split.
  - intros [m b] i Hi. apply (proj1 (seen_eq s1 _ _)) in Hi. apply (proj2 (seen_eq rd _ _)). unfold s1, sself, fsem in Hi. subst i.
    destruct b; cbn; auto.
  - intros H. specialize (H (0, true) (0, false) (seen_intro _ _ _ _ (or_introl eq_refl))).
    apply (proj1 (seen_eq _ _ _)) in H. unfold s1, sself, fsem in H. discriminate H.
Qed.

Theorem junk_sound_only :
  IPSoundF s1 rd (obs_eq M1) junk /\ ~ IPCompleteF s1 rd (obs_eq M1) junk /\
  forall x, ~ IPAccept s1 rd (obs_eq M1) (fun z => z = x) (graph junk).
Proof.
  assert (N : forall x, ~ Interpretable rd (junk x)) by (intros x (i & [])).
  split; [intros x; apply uninterp_isub, N|]. split.
  - intros H. exact (N (0, true) (isub_interp _ _ _ _ _ (H (0, true)) (fsem_interpretable _ _))).
  - intros x A. destruct (ipaccept_witness _ _ _ _ _ x A eq_refl) as (y & i & j & Ey & _ & Sj & _).
    unfold graph in Ey. subst y. exact (N x (ex_intro _ j Sj)).
Qed.

Theorem penc_reject :
  IPExactP s1 rd (obs_eq M1) penc /\ IPAccept s1 rd (obs_eq M1) (fun x => snd x = false) (pgraph penc) /\
  ~ IPAccept s1 rd (obs_eq M1) (fun _ => True) (pgraph penc).
Proof.
  split; [|split].
  - intros [m b] y E. unfold penc in E. destruct b; cbn in E; [discriminate E|]. injection E as <-.
    apply ieq_eq. intros i. unfold s1, sself, fsem. cbn. split; intros ->; reflexivity.
  - apply ipaccept_pgraph. intros [m b] B. cbn in B. subst b. split; [apply fsem_interpretable|].
    exists [m; 0]. split; [reflexivity|]. apply ieq_eq. intros i. unfold s1, sself, fsem. cbn. split; intros ->; reflexivity.
  - intros (_ & Ha & _). destruct (Ha (0, true) Logic.I) as (y & E). discriminate E.
Qed.

(** Each core definition holds somewhere and fails somewhere, on interpretable messages and accepted inputs. *)
Theorem ip_nonvacuous :
  (Interpretable s1 (0, true) /\ ~ Interpretable rd []) /\
  (IEq s1 rd (obs_eq M1) (0, true) [0; 1] /\ ~ IEq s1 rd (obs_eq M1) (0, true) [0; 0]) /\
  (ISub s1 rd (obs_eq M1) (0, true) [0; 2] /\ ~ ISub rd s1 (obs_eq M1) [0; 2] (0, true)) /\
  (IPExactF s1 rd (obs_eq M1) enc /\ ~ IPExactF s1 rd (obs_eq M1) drop) /\
  (IPCompleteF s1 rd (obs_eq M1) amb /\ ~ IPCompleteF s1 rd (obs_eq M1) junk) /\
  (IPSoundF s1 rd (obs_eq M1) junk /\ ~ IPSoundF s1 rd (obs_eq M1) amb) /\
  (IPAccept s1 rd (obs_eq M1) (fun _ => True) (graph enc) /\ ~ IPAccept s1 rd (obs_eq M1) (fun _ => True) (pgraph penc)) /\
  (Finer (obs_eq M1) (obs_ker (@fst nat bool)) /\ ~ Finer (obs_ker (@fst nat bool)) (obs_eq M1)).
Proof.
  pose proof enc_accept as EA. apply ipaccept_graph in EA as [_ EA].
  pose proof drop_observer as [_ DN]. pose proof amb_complete_not_sound as [AC AN].
  pose proof junk_sound_only as (JS & JN & _). pose proof penc_reject as (_ & _ & PN).
  split; [split; [apply fsem_interpretable|intros (i & [])]|].
  split; [split; [exact (EA (0, true) Logic.I)|]|].
  { intros H. pose proof (proj1 (ieq_eq s1 rd (0, true) [0; 0]) H (0, true)) as K.
    unfold s1, sself, fsem in K. cbn in K. discriminate (proj1 K eq_refl). }
  split; [split; [exact (AC (0, true))|]|].
  { intros H. specialize (H (0, false) (seen_intro _ _ _ _ (or_introl eq_refl))).
    apply (proj1 (seen_eq _ _ _)) in H. unfold s1, sself, fsem in H. discriminate H. }
  split; [split; [intros x; exact (EA x Logic.I)|exact DN]|].
  split; [split; [exact AC|exact JN]|]. split; [split; [exact JS|exact AN]|].
  split; [split; [exact enc_accept|exact PN]|].
  split; [apply finer_eq|]. intros F. specialize (F (0, true) (0, false) eq_refl). discriminate F.
Qed.
