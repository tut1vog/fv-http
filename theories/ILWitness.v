(** * Interoperability languages: strictness and vacuity witnesses (IL07)

    Abstract receivers built around one fixed write [w0]; none of them
    models a real implementation.  They show that

    - the three layers are strictly ordered: [weak_not_strong]
      (a receiver that refuses everything), [strong_not_pers] (a
      receiver that reads [w0] and closes), at the level of single
      writes and of compatible languages ([compat_strict]);
    - the arbitrary suffix matters: a write read correctly when it is
      alone on the connection need not be in [ILw] ([single_not_weak]);
    - acceptance without the same reading is not in [ILw]
      ([accept_not_weak]);
    - [ILw] is not a usability guarantee: it is every write when every
      member refuses ([all_reject]), and then nothing is ever read
      ([weak_no_progress]);
    - a write can be in [ILw B] while no language at all is compatible
      with [B], because a member reads a request from no input
      ([ilw_without_wf]);
    - adding a member strictly shrinks [ILs] ([antitone_strict]);
    - in general a maximal language need not be greatest, and then there
      can be several ([maximal_not_greatest]): [ILCore]'s uniqueness
      rests on union closure. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes ReqFwd Refine ILCore.
Import ListNotations.

(** ** A fixed write and prefix stripping *)

Definition w0 : qwrite := mkQw (fun _ => []) [x47] [x2f] [] QLen [].

Lemma w0_nonempty : qw_bytes w0 <> [].
Proof. vm_compute. discriminate. Qed.

Fixpoint strip (p x : bytes) : option bytes :=
  match p, x with
  | [], _ => Some x
  | a :: p', b :: x' => if byte_eqb a b then strip p' x' else None
  | _ :: _, [] => None
  end.

Lemma strip_app p y : strip p (p ++ y) = Some y.
Proof.
  induction p as [|a p IH]; [reflexivity|]. cbn.
  replace (byte_eqb a a) with true by (symmetry; apply byte_eqb_eq; reflexivity). exact IH.
Qed.

Lemma strip_nil p : p <> [] -> strip p [] = None.
Proof. destruct p; [congruence|reflexivity]. Qed.

(** ** Abstract receivers *)

(** Refuses everything. *)
Definition be_rej : backend := fun _ => None.

(** Reads [w0] and closes. *)
Definition be_cut : backend := fun x =>
  match strip (qw_bytes w0) x with
  | Some _ => Some (qw_m w0, qw_t w0, qw_body w0, [])
  | None => None
  end.

(** Reads [w0] and goes on at the boundary. *)
Definition be_keep : backend := fun x =>
  match strip (qw_bytes w0) x with
  | Some r => Some (qw_m w0, qw_t w0, qw_body w0, r)
  | None => None
  end.

(** Reads [w0] correctly only when nothing follows it. *)
Definition be_single : backend := fun x =>
  match strip (qw_bytes w0) x with
  | Some [] => Some (qw_m w0, qw_t w0, qw_body w0, [])
  | Some _ => Some ([], [], [], [])
  | None => None
  end.

(** Reads one empty request from anything, even from no input. *)
Definition be_any : backend := fun _ => Some ([], [], [], []).

Lemma WF_one be : be [] = None -> WF (fone be).
Proof. intros H i. exact H. Qed.

Lemma cut_nil : be_cut [] = None.
Proof. unfold be_cut. rewrite (strip_nil _ w0_nonempty). reflexivity. Qed.

Lemma keep_nil : be_keep [] = None.
Proof. unfold be_keep. rewrite (strip_nil _ w0_nonempty). reflexivity. Qed.

Lemma keep_pers : pers_at be_keep w0.
Proof. intros y. unfold be_keep. rewrite strip_app. reflexivity. Qed.

Lemma cut_strong : strong_at be_cut w0.
Proof.
  split.
  - intros y. unfold be_cut. rewrite strip_app. auto.
  - intros y. unfold be_cut. rewrite strip_app. discriminate.
Qed.

Lemma cut_not_pers : ~ pers_at be_cut w0.
Proof.
  intros H. specialize (H [x41]). unfold be_cut in H. rewrite strip_app in H. discriminate H.
Qed.

(** ** IL07: the layers are strict *)

(** Weak does not give strong: a member that refuses everything. *)
Theorem weak_not_strong :
  WF (fone be_rej) /\ ILw (fone be_rej) w0 /\ ~ ILs (fone be_rej) w0.
Proof.
  split; [apply WF_one; reflexivity|]. split.
  - intros i y. exact I.
  - intros H. destruct (H tt) as [_ Ha]. apply (Ha []). reflexivity.
Qed.

(** Strong does not give persistent: a member that reads and closes. *)
Theorem strong_not_pers :
  WF (fone be_cut) /\ ILs (fone be_cut) w0 /\ ~ ILp (fone be_cut) w0.
Proof.
  split; [apply WF_one, cut_nil|]. split.
  - intros i. apply cut_strong.
  - intros H. apply cut_not_pers, (H tt).
Qed.

(** The persistent layer is not empty for these receivers. *)
Theorem pers_inhabited : WF (fone be_keep) /\ ILp (fone be_keep) w0.
Proof. split; [apply WF_one, keep_nil|intros i; apply keep_pers]. Qed.

(** The same at the level of compatible languages. *)
Theorem compat_strict :
  (CompatW (fun w => w = w0) (fone be_rej) /\ ~ CompatS (fun w => w = w0) (fone be_rej)) /\
  (CompatS (fun w => w = w0) (fone be_cut) /\ ~ CompatP (fun w => w = w0) (fone be_cut)).
Proof.
  destruct weak_not_strong as (Hn1 & Hw1 & Hs1).
  destruct strong_not_pers as (Hn2 & Hs2 & Hp2).
  split; split.
  - apply compatW_iff. split; [exact Hn1|]. intros w ->. exact Hw1.
  - intros H. apply Hs1, (ILs_greatest _ _ H). reflexivity.
  - apply compatS_iff. split; [exact Hn2|]. intros w ->. exact Hs2.
  - intros H. apply Hp2, (ILp_greatest _ _ H). reflexivity.
Qed.

(** ** The suffix quantifier matters *)

(** Interoperability of the write alone on the connection: the [y = []]
    instance of [weak_at]. *)
Definition single_at (be : backend) (w : qwrite) : Prop :=
  match be (qw_bytes w) with
  | Some (m, t, b, r) => m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ r = []
  | None => True
  end.

Lemma weak_single be w : weak_at be w -> single_at be w.
Proof.
  intros H. specialize (H []). rewrite app_nil_r in H. unfold single_at.
  destruct (be (qw_bytes w)) as [[[[m t] b] r]|]; [|exact I].
  destruct H as (H1 & H2 & H3 & [H4|H4]); auto.
Qed.

Theorem single_not_weak : be_single [] = None /\ single_at be_single w0 /\ ~ weak_at be_single w0.
Proof.
  split; [unfold be_single; rewrite (strip_nil _ w0_nonempty); reflexivity|]. split.
  - assert (S : strip (qw_bytes w0) (qw_bytes w0) = Some []).
    { pose proof (strip_app (qw_bytes w0) []) as H. rewrite app_nil_r in H. exact H. }
    unfold single_at, be_single. rewrite S. auto.
  - intros H. specialize (H [x41]). unfold be_single in H. rewrite strip_app in H.
    destruct H as (H & _). discriminate H.
Qed.

(** ** Acceptance is not interoperability *)

(** [Refine.be_eat] accepts [w0] after anything, but reads another
    request. *)
Theorem accept_not_weak :
  WF (fone be_eat) /\ (forall y, be_eat (qw_bytes w0 ++ y) <> None) /\ ~ ILw (fone be_eat) w0.
Proof.
  split; [apply WF_one; reflexivity|]. split.
  - intros y. unfold be_eat. destruct (qw_bytes w0 ++ y) eqn:E; [|discriminate].
    apply app_eq_nil in E as [E _]. exfalso; exact (w0_nonempty E).
  - intros H. specialize (H tt []). cbn in H. unfold be_eat in H.
    destruct (qw_bytes w0 ++ []) eqn:E.
    + apply app_eq_nil in E as [E _]. exact (w0_nonempty E).
    + destruct H as (H & _). discriminate H.
Qed.

(** ** Vacuity *)

(** If every member refuses everything, every write is in [ILw], and if
    there is a member, no write is in [ILs] or [ILp]. *)
Theorem all_reject B :
  (forall i x, rcv B i x = None) ->
  WF B /\ lequiv (ILw B) lall /\
  (ix B -> lequiv (ILs B) lempty /\ lequiv (ILp B) lempty).
Proof.
  intros H. split; [intros i; apply H|]. split.
  - split; [intros w _; exact I|]. intros w _ i y. rewrite H. exact I.
  - intros i. split; split; try (intros w []).
    + intros w Hw. destruct (Hw i) as [_ Ha]. apply (Ha []), H.
    + intros w Hw. specialize (Hw i []). rewrite H in Hw. discriminate Hw.
Qed.

(** And then [NoSmuggle] holds for every front end, while the member
    reads nothing on any connection. *)
Theorem weak_no_progress :
  (forall F, NoSmuggle F be_rej) /\ (forall fuel x, be_stream be_rej fuel x = []) /\
  forall w, ILw (fone be_rej) w.
Proof.
  split; [|split].
  - intros F. assert (H : CompatW lall (fone be_rej)).
    { apply compatW_iff. split; [apply WF_one; reflexivity|]. intros w _ i y. exact I. }
    exact (compat_compose F lall (fone be_rej) (fun w _ => I) H tt).
  - intros [|f] x; reflexivity.
  - intros w i y. exact I.
Qed.

(** A write in [ILw B] although no language, not even the empty one, is
    compatible with [B]: [be_any] reads a request from no input. *)
Definition w_e : qwrite := mkQw (fun _ => []) [] [] [] QLen [].

Theorem ilw_without_wf :
  ILw (fone be_any) w_e /\ forall L, ~ CompatW L (fone be_any).
Proof.
  split.
  - intros i y. cbn. auto.
  - intros L. apply (not_WF_no_compat (fone be_any) tt). discriminate.
Qed.

(** ** Antitonicity is strict *)

Theorem antitone_strict :
  fsub (fone be_keep) (fplus (fone be_keep) (fone be_rej)) /\
  ILs (fone be_keep) w0 /\ ~ ILs (fplus (fone be_keep) (fone be_rej)) w0.
Proof.
  split; [apply fsub_plus_l|]. split.
  - intros i. apply pers_strong, keep_pers.
  - intros H. destruct (H (inr tt)) as [_ Ha]. apply (Ha []). reflexivity.
Qed.

(** ** Maximal is not greatest in general *)

(** Two incomparable maximal languages over a two-point universe, and no
    greatest one; the condition is not closed under union. *)
Definition C2 (L : bool -> Prop) : Prop := ~ (L true /\ L false).

Theorem maximal_not_greatest :
  maximal C2 (fun b => b = true) /\ maximal C2 (fun b => b = false) /\
  (forall L, ~ greatest C2 L) /\ ~ union_closed C2.
Proof.
  split; [|split; [|split]].
  - split; [intros [_ H]; discriminate H|]. intros L' H' S [|] Hu; [reflexivity|].
    exfalso. apply H'. split; [apply S; reflexivity|exact Hu].
  - split; [intros [H _]; discriminate H|]. intros L' H' S [|] Hu; [|reflexivity].
    exfalso. apply H'. split; [exact Hu|apply S; reflexivity].
  - intros L [Hc Hg]. apply Hc. split.
    + apply (Hg (fun b => b = true)); [intros [_ H]; discriminate H|reflexivity].
    + apply (Hg (fun b => b = false)); [intros [H _]; discriminate H|reflexivity].
  - intros Hu. apply (Hu bool (fun j b => b = j)).
    + intros [|] [H1 H2]; discriminate.
    + split; [exists true|exists false]; reflexivity.
Qed.
