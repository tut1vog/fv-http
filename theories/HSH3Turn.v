(** * HS675 (file HSH3Turn): where [HFXH3End.Prompted] comes from (F363) *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HFXBackH3 HXMade3 HXMade3Ex
  HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once HSH3Byte HSH3Src
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part HSH3Core HSH3Safe
  HSH3Why HSH3Early HSH3Made TRCommon TRGate TRDesync TRDesyncThree TRExact3 TRConn3 TRUnits TRUnits3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** [HFXH3End.Prompted] is a premise of every YES verdict this line has
    ([TRConn3.conn3_core] asks for it).  It is about the two declarations
    of the connection layer, not about the bytes: [HFXH3End.CEnd] says the
    transport has told the reader that the lane is over and that it has
    taken all of it, and [HFXH3End.CDone] says the reader holds the
    exchange to be done.  Of the two, only the first has a premise of its
    own: [HFXH3End.CS_end] asks that the lane be finished, unstopped and
    taken whole, while [HFXH3End.CS_done] asks only that the side be
    alive.  So the question is what [Prompted] asks beyond the run. *)

(** ** What a declaration carries, when the execution is prompted *)

(** At every declaration the lane really is over and taken whole: that is
    the protocol duty behind [Prompted], and it is the whole of it. *)
Theorem prompted_drained t s who i t1 t2 : CRun t s -> Prompted t ->
  t = t1 ++ CDone who i :: t2 -> exists s1, CRun t1 s1 /\ Drained s1 (opposite who) i.
Proof.
  intros R P E. subst t.
  destruct (crun_split (CDone who i :: t2) t1 s R) as (s1 & R1).
  exists s1. split; [exact R1|exact (end_grounds _ _ _ _ R1 (P _ _ _ _ eq_refl))].
Qed.

(** The duty on its own, with no bookkeeping in it.  [x_stop] is in it
    because a lane that was stopped is not one the reader took whole. *)
Definition Settled (t : list cev) : Prop :=
  forall who i t1 t2, t = t1 ++ CDone who i :: t2 ->
    exists s1, CRun t1 s1 /\ x_stop s1 (opposite who) i = false /\ Drained s1 (opposite who) i.

(** ** Putting the missing declaration in *)

Definition ends (e : cev) : list cev :=
  match e with CDone who i => [CEnd who i; CDone who i] | _ => [e] end.
Definition promptly (t : list cev) : list cev := flat_map ends t.

Lemma promptly_app a b : promptly (a ++ b) = promptly a ++ promptly b.
Proof. apply flat_map_app. Qed.

Lemma promptly_xs t : xs (promptly t) = xs t.
Proof.
  induction t as [|e t IH]; [reflexivity|].
  change (e :: t) with ([e] ++ t). rewrite promptly_app, !xs_app, IH.
  destruct e; reflexivity.
Qed.

Lemma promptly_cx_inv t : forall a e b, promptly t = a ++ CX e :: b ->
  exists t1 t2, t = t1 ++ CX e :: t2 /\ a = promptly t1 /\ b = promptly t2.
Proof.
  induction t as [|x t IH]; intros a e b E.
  - destruct a; discriminate E.
  - destruct x as [e0|w j|w j]; cbn [promptly flat_map ends] in E.
    + destruct a as [|a0 a]; cbn in E.
      * injection E as <- <-. exists [], t. cbn. auto.
      * injection E as <- E. destruct (IH _ _ _ E) as (t1 & t2 & -> & -> & ->).
        exists (CX e0 :: t1), t2. cbn. auto.
    + destruct a as [|a0 a]; cbn in E; [discriminate E|].
      injection E as <- E. destruct (IH _ _ _ E) as (t1 & t2 & -> & -> & ->).
      exists (CEnd w j :: t1), t2. cbn. auto.
    + destruct a as [|a0 [|a1 a]]; cbn in E.
      * discriminate E.
      * injection E as <- E. discriminate E.
      * injection E as <- <- E. destruct (IH _ _ _ E) as (t1 & t2 & -> & -> & ->).
        exists (CDone w j :: t1), t2. cbn. auto.
Qed.

Lemma promptly_done_inv t : forall a who i b, promptly t = a ++ CDone who i :: b ->
  exists t1 t2, t = t1 ++ CDone who i :: t2 /\ a = promptly t1 ++ [CEnd who i] /\ b = promptly t2.
Proof.
  induction t as [|x t IH]; intros a who i b E.
  - destruct a; discriminate E.
  - destruct x as [e0|w j|w j]; cbn [promptly flat_map ends] in E.
    + destruct a as [|a0 a]; cbn in E; [discriminate E|].
      injection E as <- E. destruct (IH _ _ _ _ E) as (t1 & t2 & -> & -> & ->).
      exists (CX e0 :: t1), t2. cbn. auto.
    + destruct a as [|a0 a]; cbn in E; [discriminate E|].
      injection E as <- E. destruct (IH _ _ _ _ E) as (t1 & t2 & -> & -> & ->).
      exists (CEnd w j :: t1), t2. cbn. auto.
    + destruct a as [|a0 [|a1 a]]; cbn in E.
      * discriminate E.
      * inversion E; subst. exists [], t. cbn. auto.
      * injection E as <- <- E. destruct (IH _ _ _ _ E) as (t1 & t2 & -> & -> & ->).
        exists (CDone w j :: t1), t2. cbn. auto.
Qed.

Theorem promptly_prompted t : Prompted (promptly t).
Proof.
  intros who i a b E. destruct (promptly_done_inv t a who i b E) as (t1 & t2 & _ & -> & _).
  apply in_or_app. right. now left.
Qed.

(** The run itself survives, because [HFXH3End.CS_end] asks for exactly
    what [Settled] gives and leaves the state as it was. *)
Theorem settled_promptly t : forall s, CRun t s -> Settled t -> CRun (promptly t) s.
Proof.
  induction t as [|e t IH] using rev_ind; intros s R S; [exact R|].
  destruct (crun_last _ _ _ R) as (s0 & R0 & St).
  assert (S0 : Settled t).
  { intros who i t1 t2 E. apply (S who i t1 (t2 ++ [e])).
    rewrite E. now rewrite <- app_assoc. }
  pose proof (IH _ R0 S0) as RP.
  rewrite promptly_app. destruct e as [e0|w j|w j]; cbn [promptly flat_map ends].
  - exact (CR_step _ _ _ _ RP St).
  - exact (CR_step _ _ _ _ RP St).
  - destruct (S w j t [] eq_refl) as (s1 & R1 & Stop & Fi & To).
    assert (E1 : s1 = s0) by exact (xrun_det _ _ _ (crun_x _ _ R1) (crun_x _ _ R0)).
    subst s1.
    assert (L : x_live s0 w = true) by (inversion St; subst; assumption).
    replace ([CEnd w j; CDone w j] ++ @nil cev) with ([CEnd w j] ++ [CDone w j])
      by reflexivity.
    rewrite app_assoc.
    exact (CR_step _ _ _ _ (CR_step _ _ _ _ RP (CS_end _ _ _ L Stop Fi To)) St).
Qed.

(** ** The extraction does not see the difference *)

Lemma full3_promptly t up i : full3 (promptly t) up i = full3 t up i.
Proof. unfold full3, wrote3. now rewrite promptly_xs. Qed.

Lemma asked_promptly i t1 : Asked_by i (promptly t1) <-> Asked_by i t1.
Proof. unfold Asked_by. now rewrite promptly_xs. Qed.

Lemma unasked_promptly t i f : Unasked_at t i f -> Unasked_at (promptly t) i f.
Proof.
  intros (t1 & (txt & u & fs & t2 & E & M & F) & NA).
  exists (promptly t1). split.
  - exists txt, u, fs, (promptly t2). split; [|split; [exact M|]].
    + rewrite E, promptly_app. reflexivity.
    + now rewrite promptly_xs.
  - now rewrite asked_promptly.
Qed.

Lemma unasked_promptly_inv t i f : Unasked_at (promptly t) i f -> Unasked_at t i f.
Proof.
  intros (a & (txt & u & fs & b & E & M & F) & NA).
  destruct (promptly_cx_inv t a _ b E) as (t1 & t2 & E1 & -> & _).
  exists t1. split.
  - exists txt, u, fs, t2. split; [exact E1|split; [exact M|]].
    now rewrite promptly_xs in F.
  - now rewrite asked_promptly in NA.
Qed.

Theorem in_turn_promptly t : In_turn t <-> In_turn (promptly t).
Proof.
  split; intros T i f Q U.
  - exact (T i f Q (unasked_promptly_inv t i f U)).
  - exact (T i f Q (unasked_promptly t i f U)).
Qed.

Lemma not_unasked_promptly t i f : ~ Unasked_at t i f -> ~ Unasked_at (promptly t) i f.
Proof. intros N U. exact (N (unasked_promptly_inv t i f U)). Qed.

Lemma promptly_cons_done who i t :
  promptly (CDone who i :: t) = [CEnd who i] ++ CDone who i :: promptly t.
Proof. reflexivity. Qed.

Lemma xs_promptly_end t1 who i : xs (promptly t1 ++ [CEnd who i]) = xs t1.
Proof. rewrite xs_app, promptly_xs. cbn [xs flat_map]. now rewrite app_nil_r. Qed.

(** Every deed of the execution is a deed of the prompted one. *)
Theorem deeds_promptly t d : deeds3 t d -> deeds3 (promptly t) d.
Proof.
  intros D. destruct D.
  - eapply T_put; [eassumption|rewrite full3_promptly; eassumption].
  - eapply T_fin; [eassumption|rewrite promptly_xs; eassumption
      |rewrite full3_promptly; eassumption].
  - eapply T_cut; [eassumption|rewrite promptly_xs; eassumption
      |rewrite promptly_xs; eassumption|rewrite full3_promptly; eassumption].
  - eapply T_then_w; [eassumption|rewrite full3_promptly; eassumption].
  - eapply T_asked; [eassumption|rewrite full3_promptly; eassumption].
  - eapply T_made; [eassumption|rewrite full3_promptly; eassumption
      |apply not_unasked_promptly; eassumption].
  - eapply T_unasked; [eassumption|rewrite full3_promptly; eassumption
      |apply unasked_promptly; eassumption].
  - eapply T_got with (t1 := promptly t1) (t2 := promptly t2).
    + eassumption.
    + subst t. apply promptly_app.
    + rewrite promptly_xs. eassumption.
    + rewrite promptly_xs. eassumption.
    + assumption.
  - eapply T_done with (t1 := promptly t1 ++ [CEnd (rdr up) i]) (t2 := promptly t2).
    + eassumption.
    + subst t. now rewrite promptly_app, promptly_cons_done, app_assoc.
    + rewrite promptly_xs. eassumption.
    + rewrite xs_promptly_end. eassumption.
    + assumption.
  - eapply T_then_r with (t1 := promptly t1) (t2 := promptly t2).
    + eassumption.
    + subst t. apply promptly_app.
    + rewrite promptly_xs. eassumption.
    + rewrite promptly_xs. eassumption.
    + assumption.
  - eapply T_used with (t1 := promptly t1) (t2 := promptly t2).
    + eassumption.
    + subst t. apply promptly_app.
    + rewrite promptly_xs. eassumption.
    + rewrite promptly_xs. eassumption.
    + assumption.
Qed.

Lemma took3_promptly c l p n : Took3 (promptly c) l p n <-> Took3 c l p n.
Proof. unfold Took3. rewrite promptly_xs. tauto. Qed.

Lemma unsent3_promptly c l p : Unsent3 (promptly c) l p <-> Unsent3 c l p.
Proof. unfold Unsent3. rewrite promptly_xs. tauto. Qed.

(** ** The verdict without the bookkeeping premise *)

(** [Prompted] can be dropped: what the YES verdict needs of the
    declarations is only that each of them is settled. *)
Theorem settled_no_desync (c : list cev) t s1 s c1 b1 d1 e1 :
  xs c = t -> CRun c s -> H3Fit t s1 c1 b1 d1 e1 -> Settled c -> In_turn c -> ~ Desync3 c.
Proof.
  intros E R F S T D.
  apply (no_desync_from_domain (promptly c) t s1 s c1 b1 d1 e1).
  - now rewrite promptly_xs.
  - exact (settled_promptly c s R S).
  - exact F.
  - exact (promptly_prompted c).
  - exact (proj1 (in_turn_promptly c) T).
  - apply desync_u_is. apply desync_u_is in D. destruct D as [D|(l & p & n & Tk & Un)].
    + left. exact (desync_more (deeds3 c) (deeds3 (promptly c)) (deeds_promptly c) D).
    + right. exists l, p, n. split.
      * now apply took3_promptly.
      * now apply unsent3_promptly.
Qed.

(** ** The executions that [Settled] does leave out

    An early declaration is one of them: at [HSH3Safe.part_early]'s
    declaration the lane is not over and taken, so the duty is not
    vacuous, and what it leaves out is a protocol violation and not a
    matter of bookkeeping. *)
Theorem part_early_not_settled : ~ Settled part_early.
Proof.
  intros S.
  destruct (S AtClient 0 (map CX par_b) (map CX (skipn 45 par_t)) ltac:(reflexivity))
    as (s1 & R1 & _ & Dr).
  destruct (xgo ist0 par_b) as [s2|] eqn:G1; [|vm_compute in G1; discriminate G1].
  assert (R2 : XRun par_b s2) by exact (xgo_ok _ _ G1).
  assert (Ex : xs (map CX par_b) = par_b) by exact (proj2 (xrun_c _ _ R2)).
  pose proof (crun_x _ _ R1) as X1. rewrite Ex in X1.
  assert (E1 : s1 = s2) by exact (xrun_det _ _ _ X1 R2).
  subst s1. vm_compute in G1. injection G1 as <-.
  vm_compute in Dr. destruct Dr as (A & B). first [discriminate A|discriminate B].
Qed.

(** ** What an answer out of turn means inside the domain *)

(** [TRConn3.In_turn] is the other premise of the YES verdicts.  Its
    content is about reading, not about arrival: [TRConn3.Asked_by] asks
    for a message unit in [HFXH3Free.heard], which only an [HFXH3Free.XRead]
    puts there, so bytes that have arrived and lie unread count for
    nothing.  Inside the compliant domain an answer begun with nothing
    heard of its request has had no delivery of that request either: the
    server cannot have decoded the fields it is answering. *)
Theorem unasked_undelivered (c : list cev) st c1 b1 d1 e1 i f t1 sec fs ff j u1 u2 :
  H3Fit (xs c) st c1 b1 d1 e1 -> Starts_at c i f t1 -> ~ Asked_by i t1 ->
  xs t1 = u1 ++ XDec AtServer (Deliver sec fs ff) j :: u2 -> stream sec <> i.
Proof.
  intros F (txt & u & fso & t2 & E & M & Off) NA Eu Es.
  assert (Ec : xs c = u1 ++ XDec AtServer (Deliver sec fs ff) j
                 :: (u2 ++ XSay AtServer i txt u fso :: xs t2)).
  { rewrite E, xs_app. cbn [xs flat_map]. rewrite Eu. now rewrite <- app_assoc. }
  destruct (delivery_source (xs c) st c1 b1 d1 e1 AtServer u1
              (u2 ++ XSay AtServer i txt u fso :: xs t2) sec fs ff j F Ec)
    as (txt2 & blk & N & _).
  apply NA. exists (txt2, UFrame (FHeaders blk)). split; [|reflexivity].
  rewrite Eu, heard_app. apply in_or_app. left.
  rewrite <- Es. exact (nth_error_In _ _ N).
Qed.
