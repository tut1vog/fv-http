(** * IV529: what each scheduling rule of IV-O390 is needed for

    [HapOrigin.xstep] is a premise.  The results on what was forwarded use
    of it only [HapFwdRec.Bound], and [HapFwdRec.who_once] and the order.
    Here three of its rules can be switched off, one by one:

    - [strange]: the server connection also takes messages of others,
      without a number noted.  This is what [XBack] rules out;
    - [mixed]: a stream is made from the record of another request than the
      one whose number it carries.  This is what [XRead] rules out;
    - [again]: a stream stays after it was attached, and can be attached
      once more, as in a retry.  This is what [XTake] rules out.

    [strict_steps]: with all three off this is [xstep].

    - [loose_bound]: [Bound] holds without the third rule.  So nothing that
      [HapFwdC] says of [FwdC] rests on "no second copy";
    - [again_twice]: but then one request can have two messages;
    - [strange_uncovered]: without the first rule there is an attached
      message with no entry;
    - [mixed_wrong]: without the second there is an entry whose message is
      not the decision on the request of its number.

    Both say that [Bound], and so the tie between the record and the messages,
    fails.  They do not say that a clause of [FwdC] is false of some
    observation: that needs an observation to go with them, and the value
    [HapFwdObs.val] is itself computed from the number (IV-F133).

    The second clause of [FwdC], one source for each message, rests on none
    of them: the record notes one number for each attachment
    ([HapFwdRec.fwds_one]).  So what the first and the third clause
    say of the numbers comes from rules that are premises; what is
    proved from the C models is what the request of a number and its
    message are.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser.
From HapFV Require Import HapInc HapDemux.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHFWitness HapHFConn.
From IVLife Require Import HapBackConn HapBackWit HapMany HapSafe HapOrigin HapFwdRec HapToNgxWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Record rules := Rules { strange : bool; mixed : bool; again : bool }.

Section LOOSE.
Variables (r : rules) (K : Type) (e : exec K).
Inductive lstep : xst -> xst -> Prop :=
| LStep s s' : xstep K e s s' -> lstep s s'
| LStrange s p h b' : strange r = true -> bstep (x_back s) (EAttach p h) b' -> lstep s (Xst (x_got s) (x_str s) (x_who s) (x_gone s) b')
| LMixed s m h : mixed r = true -> x_str s = None -> Decided K e m h -> lstep s (Xst (S (x_got s)) (Some (x_got s, h)) (x_who s) (x_gone s) (x_back s))
| LAgain s n h p b' : again r = true -> x_str s = Some (n, h) -> bstep (x_back s) (EAttach p h) b' -> lstep s (Xst (x_got s) (Some (n, h)) (x_who s ++ [n]) (x_gone s) b').
Inductive lrun : xst -> Prop :=
| LR0 : lrun xs0
| LRS s s' : lrun s -> lstep s s' -> lrun s'.

Lemma run_loose s : xrun K e s -> lrun s.
Proof. induction 1 as [|s s' _ IH S]; [exact LR0|exact (LRS _ _ IH (LStep _ _ S))]. Qed.
Theorem strict_steps s s' : strange r = false -> mixed r = false -> again r = false -> (lstep s s' <-> xstep K e s s').
Proof. intros A M G. split; [destruct 1; [assumption|congruence..]|apply LStep]. Qed.

Theorem loose_bound s : strange r = false -> mixed r = false -> lrun s -> Bound K e s.
Proof.
  intros A M R. assert (I : Bound K e s /\ forall n h, x_str s = Some (n, h) -> Decided K e n h); [|exact (proj1 I)].
  induction R as [|s s' _ ((B & F) & Cu) S]; [split; [split; [exists []; constructor|constructor]|discriminate]|]. destruct B as (es & B).
  destruct S as [s s' S|s p h b' E _|s m h E _ _|s n h p b' _ E T]; try congruence.
  - destruct S as [s h N Dn|s w c N _ _ _|s n h p b' E T|s n h E|s v b' T N]; cbn [x_who x_str x_back] in *; unfold Bound; cbn [x_who x_str x_back].
    + split; [split; [exists es; exact B|exact F]|]. intros n h' E. injection E as <- <-. exact Dn.
    + split; [split; [exists es; exact B|exact F]|discriminate].
    + split; [split; [eexists; exact (BRS _ _ _ _ _ B T)|]|discriminate]. rewrite (log_step _ _ _ T). apply Forall2_app; [exact F|]. constructor; [exact (Cu _ _ E)|constructor].
    + split; [split; [exists es; exact B|exact F]|discriminate].
    + split; [split; [eexists; exact (BRS _ _ _ _ _ B T)|]|exact Cu]. rewrite (log_step _ _ _ T). destruct v; try (rewrite app_nil_r; exact F). destruct (N I).
  - unfold Bound. cbn [x_who x_str x_back]. split; [split; [eexists; exact (BRS _ _ _ _ _ B T)|]|].
    + rewrite (log_step _ _ _ T). apply Forall2_app; [exact F|]. constructor; [exact (Cu _ _ E)|constructor].
    + intros n' h' E'. injection E' as <- <-. exact (Cu _ _ E).
Qed.
End LOOSE.

(** ** Each rule is needed *)
Definition only_strange : rules := Rules true false false.
Definition only_mixed : rules := Rules false true false.
Definition only_again : rules := Rules false false true.

(** A message of another client: attached, and no entry for it. *)
Theorem strange_uncovered K (e : exec K) : exists s, lrun only_strange K e s /\ length (b_log (x_back s)) = 1 /\ forall c a, ~ In (a, 0) (fwds c s).
Proof.
  eexists. split; [exact (LRS _ _ _ _ _ (LR0 _ _ _) (LStrange only_strange K e xs0 phi0 h_get _ eq_refl (BAttach b0 phi0 h_get eq_refl eq_refl eq_refl)))|].
  split; [reflexivity|]. intros c a [].
Qed.

(** The client's first request is a POST; the message noted with its number
    is the decision on the second, a GET. *)
Theorem mixed_wrong : exists f s, Front q_get h_get f /\ lrun only_mixed unit f s /\ In ((0, 0), 0) (fwds 0 s) /\ b_log (x_back s) = [(phi0, h_get)] /\ ~ Decided unit f 0 h_get /\ Decided unit f 0 h_post.
Proof.
  destruct front_get as (f & F). exists f. eexists. split; [exact F|]. split.
  - refine (LRS _ _ _ _ _ (LRS _ _ _ _ _ (LR0 _ _ _) (LMixed only_mixed unit f xs0 1 h_get eq_refl eq_refl (fr_two _ _ _ F))) (LStep _ _ _ _ _ _)).
    eapply (XTake unit f _ 0 h_get phi0); [reflexivity|]. exact (BAttach b0 phi0 h_get eq_refl eq_refl eq_refl).
  - split; [left; reflexivity|]. split; [reflexivity|]. split; [|exact (fr_one _ _ _ F)].
    intros (w & c & E & Ec & Hd). destruct (fr_one _ _ _ F) as (w' & c' & E' & Ec' & Hd'). rewrite E in E'. injection E' as <-. rewrite Ec in Ec'. injection Ec' as <-. rewrite Hd in Hd'. vm_compute in Hd'. discriminate Hd'.
Qed.

(** One request attached twice, whole both times: every clause of [FwdC] has
    what it needs ([Bound]), and its number is there twice. *)
Theorem again_twice : exists f s, Front q_post h_post f /\ lrun only_again unit f s /\ Bound unit f s /\ In ((0, 0), 0) (fwds 0 s) /\ In ((0, 0), 1) (fwds 0 s).
Proof.
  destruct front_post as (f & F). pose (r := only_again).
  assert (Q : forall cs s b', forallb no_attach cs = true -> play (x_back s) cs = Some b' -> lrun r unit f s -> lrun r unit f (Xst (x_got s) (x_str s) (x_who s) (x_gone s) b')).
  { induction cs as [|c cs IH]; intros s b' N P R; cbn [play forallb] in *; [injection P as <-; destruct s; exact R|]. apply andb_true_iff in N as [N1 N].
    destruct (act (x_back s) c) as [[v b1]|] eqn:E; [|discriminate].
    pose proof (LRS _ _ _ _ _ R (LStep r unit f _ _ (XBack unit f s v b1 (act_step _ _ _ _ E) (act_quiet _ _ _ _ E N1)))) as R1. exact (IH (Xst (x_got s) (x_str s) (x_who s) (x_gone s) b1) b' N P R1). }
  pose proof (LRS r unit f _ _ (LR0 r unit f) (LStep r unit f _ _ (XRead unit f xs0 h_post eq_refl (fr_one _ _ _ F)))) as R1. cbn [xs0 x_got x_who x_gone x_back] in R1.
  pose proof (LRS r unit f _ _ R1 (LAgain r unit f (Xst 1 (Some (0, h_post)) [] [] b0) 0 h_post phi0 _ eq_refl eq_refl (BAttach b0 phi0 h_post eq_refl eq_refl eq_refl))) as R2. cbn [x_got x_who x_gone app] in R2.
  match type of R2 with lrun _ _ _ ?s => destruct (play (x_back s) first_out) as [b1|] eqn:E1; [|vm_compute in E1; discriminate E1]; pose proof (Q first_out s b1 eq_refl E1 R2) as R3 end. cbn [x_got x_str x_who x_gone] in R3.
  assert (I1 : b_ph b1 = CIdle /\ b_cur b1 = None /\ b_err b1 = false) by (vm_compute in E1; injection E1 as <-; auto). destruct I1 as (I1 & I2 & I3).
  pose proof (LRS r unit f _ _ R3 (LAgain r unit f (Xst 1 (Some (0, h_post)) [0] [] b1) 0 h_post phi0 _ eq_refl eq_refl (BAttach b1 phi0 h_post I1 I2 I3))) as R4. cbn [x_got x_who x_gone app] in R4.
  eexists f, _. split; [exact F|]. split; [exact R4|]. split; [exact (loose_bound r unit f _ eq_refl eq_refl R4)|]. split; [left; reflexivity|right; left; reflexivity].
Qed.
