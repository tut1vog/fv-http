(** * HF-X-IX, HFX90 (file HFXH3End): the end of a stream, for the one that
      reads it

    [HFXH3Free.XRun] has the act of ending a half of a stream ([XFin]) and
    none of its reader's.  Two are added, and they are not the same:

    - [CEnd]: the transport tells an end that the other's half of a stream is
      over.  The transport's contract is asked of it: the half was ended, and
      all its octets have been read.
    - [CDone]: an end declares the message that it is reading to be all
      there.  That is its own act as a party of HTTP.  Nothing is asked of it
      but that the end is there, so that one that declares too soon, or
      without being told at all, has executions too.  [Prompted]: no end
      declares before it has been told.

    The executions are those of [XRun] with the two acts put in.

    - [crun_x], [xrun_c]: without the two acts an execution is one of [XRun],
      and every one of those is an execution as it is;
    - [end_anywhere], [done_anywhere]: the acts can be put wherever their
      conditions hold, with nothing else changed;
    - [end_grounds]: what an end has been told stays so: the half was ended,
      and all its octets have been read, whatever comes after. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFXH3Free.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Inductive cev := CX (e : xev) | CEnd (who : side) (i : nat) | CDone (who : side) (i : nat).
Definition xs (t : list cev) : list xev := flat_map (fun e => match e with CX x => [x] | _ => [] end) t.
Inductive CStep (s : ist) : cev -> ist -> Prop :=
| CS_x e s' : XStep s e s' -> CStep s (CX e) s'
| CS_end who i : x_live s who = true -> x_stop s (opposite who) i = false -> x_fin s (opposite who) i = true -> x_took s (opposite who) i = len (x_txt s (opposite who) i) -> CStep s (CEnd who i) s
| CS_done who i : x_live s who = true -> CStep s (CDone who i) s.
Inductive CRun : list cev -> ist -> Prop :=
| CR_here : CRun [] ist0
| CR_step t s e s' : CRun t s -> CStep s e s' -> CRun (t ++ [e]) s'.
Lemma xs_app a b : xs (a ++ b) = xs a ++ xs b.
Proof. apply flat_map_app. Qed.
Theorem crun_x t s : CRun t s -> XRun (xs t) s.
Proof. induction 1 as [|t s e s' R IH S]; [constructor|]. rewrite xs_app. destruct S as [e s' S| |]; cbn; [exact (XR_step _ _ _ _ IH S)|now rewrite app_nil_r|now rewrite app_nil_r]. Qed.
Lemma crun_split t2 : forall t1 s, CRun (t1 ++ t2) s -> exists s1, CRun t1 s1.
Proof.
  induction t2 as [|e t2 IH] using rev_ind; intros t1 s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. inversion R as [E|t s0 e0 s' R0 S E]; [destruct (t1 ++ t2); discriminate E|]. apply app_inj_tail in E as [-> _]. eauto.
Qed.
Lemma crun_at t1 e t2 s : CRun (t1 ++ e :: t2) s -> exists s1 s2, CRun t1 s1 /\ CStep s1 e s2.
Proof.
  intros R. change (e :: t2) with ([e] ++ t2) in R. rewrite app_assoc in R. destruct (crun_split _ _ _ R) as (s2 & R2). inversion R2 as [E|t s0 e0 s' R0 S E]; [destruct t1; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto.
Qed.

Theorem xrun_c t s : XRun t s -> CRun (map CX t) s /\ xs (map CX t) = t.
Proof.
  induction 1 as [|t s e s' R [IH E] S]; [split; [constructor|reflexivity]|]. rewrite map_app, xs_app, E. split; [exact (CR_step _ _ _ _ IH (CS_x _ _ _ S))|reflexivity].
Qed.
Lemma put_in e t2 : forall t1 s1 s, CRun t1 s1 -> CStep s1 e s1 -> CRun (t1 ++ t2) s -> CRun (t1 ++ e :: t2) s.
Proof.
  assert (Det : forall t a b, CRun t a -> CRun t b -> a = b) by (intros t a b A B; exact (xrun_det _ _ _ (crun_x _ _ A) (crun_x _ _ B))).
  induction t2 as [|x t2 IH] using rev_ind; intros t1 s1 s R1 S R; [rewrite app_nil_r in R; rewrite (Det _ _ _ R R1); exact (CR_step _ _ _ _ R1 S)|]. rewrite app_assoc in R. inversion R as [E|t s0 e0 s' R0 S0 E]; [destruct (t1 ++ t2); discriminate E|]. apply app_inj_tail in E as [-> ->].
  change (t1 ++ e :: t2 ++ [x]) with (t1 ++ (e :: t2) ++ [x]). rewrite app_assoc. exact (CR_step _ _ _ _ (IH _ _ _ R1 S R0) S0).
Qed.
Theorem end_anywhere t1 t2 s1 s who i : CRun t1 s1 -> CRun (t1 ++ t2) s -> x_live s1 who = true -> x_stop s1 (opposite who) i = false -> x_fin s1 (opposite who) i = true -> x_took s1 (opposite who) i = len (x_txt s1 (opposite who) i) ->
  CRun (t1 ++ CEnd who i :: t2) s /\ xs (t1 ++ CEnd who i :: t2) = xs (t1 ++ t2).
Proof. intros R1 R L St Fi To. split; [exact (put_in _ _ _ _ _ R1 (CS_end _ _ _ L St Fi To) R)|]. rewrite !xs_app. reflexivity. Qed.
Theorem done_anywhere t1 t2 s1 s who i : CRun t1 s1 -> CRun (t1 ++ t2) s -> x_live s1 who = true -> CRun (t1 ++ CDone who i :: t2) s /\ xs (t1 ++ CDone who i :: t2) = xs (t1 ++ t2).
Proof. intros R1 R L. split; [exact (put_in _ _ _ _ _ R1 (CS_done _ _ _ L) R)|]. rewrite !xs_app. reflexivity. Qed.
Lemma end_inv s who i s' : CStep s (CEnd who i) s' -> x_fin s (opposite who) i = true /\ x_took s (opposite who) i = len (x_txt s (opposite who) i).
Proof. intros S. inversion S; subst. auto. Qed.

(** ** What is declared, and what for *)
Definition Prompted (t : list cev) : Prop := forall who i t1 t2, t = t1 ++ CDone who i :: t2 -> In (CEnd who i) t1.
Definition Drained (s : ist) (w : side) (i : nat) : Prop := x_fin s w i = true /\ x_took s w i = len (x_txt s w i).
Lemma drained_step t s e s' w i : XRun t s -> XStep s e s' -> Drained s w i -> Drained s' w i.
Proof.
  intros R S [Fi To]. pose proof (ca_le _ _ _ _ (carried _ _ R w i)) as Le. inversion S; subst; unfold Drained; cbn [x_fin x_took x_txt]; auto.
  - destruct (lane_cases who w sid i) as [[_ [-> ->]]|[_ N]]; [congruence|]. rewrite at_lane_there by exact N. auto.
  - destruct (lane_cases (opposite who) w sid i) as [[_ [<- ->]]|[_ N]]; [rewrite at_lane_here; split; [exact Fi|lia]|]. rewrite at_lane_there by exact N. auto.
  - split; [exact (fin_step _ _ _ _ _ S Fi)|exact To].
Qed.
Lemma crun_last t e s' : CRun (t ++ [e]) s' -> exists s, CRun t s /\ CStep s e s'.
Proof. intros R. inversion R as [E|t0 s0 e0 s1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Theorem end_grounds t s who i : CRun t s -> In (CEnd who i) t -> Drained s (opposite who) i.
Proof.
  intros R. induction R as [|t s e s' R IH S]; [intros []|]. intros I. apply in_app_or in I as [I|[->|[]]].
  - specialize (IH I). destruct S as [e s' S| |]; [exact (drained_step _ _ _ _ _ _ (crun_x _ _ R) S IH)|exact IH|exact IH].
  - pose proof (end_inv _ _ _ _ S) as G. inversion S; subst. exact G.
Qed.
