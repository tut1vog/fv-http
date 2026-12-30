(** * DELTA52: how far a parser of nginx looked in the step that refuses

    A refusal ends the reading, and the state behind it holds what was
    received but not where the parser stood.  The state before it does: the
    call that refuses is a function of it.  Here that position is a function
    [look] of the state before, in octets of the caller's stream [got]:

    - in the two loops, [d] (where the buffer starts) and what the machine of
      the parser goes over in this call ([steps_line], [steps_head]);
    - at the Host check and at the processing of the header, the end of the
      line, or of the header section, that was just read.

    - [steps_line_done], [steps_head_done]: the machine gives its answer on
      the octets up to there, and on fewer it only asks for more;
    - [look_all]: where the parser asked for more and a limit was passed,
      that is all that was received;
    - [look_in]: at a refusal it is not before the place where the call
      began, nor behind what was received, and the step receives nothing.
    So these octets were read, and are not octets that the request was found
    to consist of: such a request has no end.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMNginx Require Import NgxSide NgxRefuse.
Import ListNotations.
Local Open Scope Z_scope.
Local Abbreviation blen := (fun l : list Z => Z.of_nat (length l)).

(** ** The two machines *)
Fixpoint steps_line (bs : list Z) (k : Z) (l : list Z) (s : RL.st) : nat :=
  match l with [] => 0 | c :: l' => match RL.step bs k s c with RL.RCont s' => S (steps_line bs (k + 1) l' s') | _ => 1 end end%nat.
Fixpoint steps_head (bs : list Z) (k : Z) (l : list Z) (m : HD.pm) : nat :=
  match l with [] => 0 | c :: l' => match HD.step false false bs k c m with HD.RCont m' => S (steps_head bs (k + 1) l' m') | _ => 1 end end%nat.
Lemma steps_line_le bs : forall l k s, (steps_line bs k l s <= length l)%nat.
Proof. induction l as [|c l IH]; intros k s; cbn; [lia|]. destruct (RL.step bs k s c) as [s'|s'|rc s']; [specialize (IH (k + 1) s')|..]; lia. Qed.
Lemma steps_head_le bs : forall l k m, (steps_head bs k l m <= length l)%nat.
Proof. induction l as [|c l IH]; intros k m; cbn; [lia|]. destruct (HD.step false false bs k c m) as [m'|m'|m'|m']; [specialize (IH (k + 1) m')|..]; lia. Qed.
Theorem steps_line_done bs : forall l k s, let n := steps_line bs k l s in
  RL.run bs k (firstn n l) s = RL.run bs k l s /\ ((exists k' s', RL.run bs k l s = RL.OAgain k' s') -> n = length l) /\ (forall i, (i < n)%nat -> exists k' s', RL.run bs k (firstn i l) s = RL.OAgain k' s').
Proof.
  induction l as [|c l IH]; intros k s; cbn [steps_line]; [split; [reflexivity|]; split; [reflexivity|]; intros i H; inversion H|].
  destruct (RL.step bs k s c) as [s'|s'|rc s'] eqn:E.
  - destruct (IH (k + 1) s') as (H1 & H2 & H3). cbn [firstn RL.run length]. rewrite E. split; [exact H1|]. split; [intros X; f_equal; exact (H2 X)|]. intros [|i] Hi; cbn [firstn RL.run]; [eauto|]. rewrite E. apply H3. lia.
  - cbn [firstn RL.run]. rewrite E. split; [reflexivity|]. split; [intros (? & ? & X); discriminate X|]. intros [|i] Hi; [cbn; eauto|lia].
  - cbn [firstn RL.run]. rewrite E. split; [reflexivity|]. split; [intros (? & ? & X); discriminate X|]. intros [|i] Hi; [cbn; eauto|lia].
Qed.
Theorem steps_head_done bs : forall l k m, let n := steps_head bs k l m in
  HD.run false false bs k (firstn n l) m = HD.run false false bs k l m /\ ((exists m', HD.run false false bs k l m = HD.OAgain m') -> n = length l) /\ (forall i, (i < n)%nat -> exists m', HD.run false false bs k (firstn i l) m = HD.OAgain m').
Proof.
  induction l as [|c l IH]; intros k m; cbn [steps_head]; [split; [reflexivity|]; split; [reflexivity|]; intros i H; inversion H|].
  destruct (HD.step false false bs k c m) as [m'|m'|m'|m'] eqn:E.
  - destruct (IH (k + 1) m') as (H1 & H2 & H3). cbn [firstn HD.run length]. rewrite E. split; [exact H1|]. split; [intros X; f_equal; exact (H2 X)|]. intros [|i] Hi; cbn [firstn HD.run]; [eauto|]. rewrite E. apply H3. lia.
  - cbn [firstn HD.run]. rewrite E. split; [reflexivity|]. split; [intros (? & X); discriminate X|]. intros [|i] Hi; [cbn; eauto|lia].
  - cbn [firstn HD.run]. rewrite E. split; [reflexivity|]. split; [intros (? & X); discriminate X|]. intros [|i] Hi; [cbn; eauto|lia].
  - cbn [firstn HD.run]. rewrite E. split; [reflexivity|]. split; [intros (? & X); discriminate X|]. intros [|i] Hi; [cbn; eauto|lia].
Qed.

Lemma err_not_again bs l k m s : RL.run bs k l m <> RL.OErr RL.NGX_AGAIN s.
Proof.
  revert k m. induction l as [|x l IH]; intros k m E; cbn [RL.run] in E; [discriminate E|]. destruct (RL.step _ _ _ _) eqn:S; [exact (IH _ _ E)|discriminate E|]. injection E as -> ->. destruct (RL.step_err_rc _ _ _ _ _ _ S) as [X|[X|X]]; vm_compute in X; discriminate X.
Qed.

(** ** The position *)
(** Where the call begins, and how far it looks. *)
Definition began (p : phase) : Z :=
  match p with
  | PLine c => CL.c_d c + CL.c_pos c | PHost c k => CL.c_d c + k
  | PHead h => HSC.h_d h + HSC.h_pos h | PPrh h k => HSC.h_d h + (k + 1)
  | p => blen (got p)
  end.
Definition look (p : phase) : Z :=
  match p with
  | PLine c => CL.c_d c + CL.c_pos c + Z.of_nat (steps_line (CL.cbuf c) (CL.c_pos c) (skipn (Z.to_nat (CL.c_pos c)) (CL.cbuf c)) (CL.c_m c))
  | PHead h => HSC.h_d h + HSC.h_pos h + Z.of_nat (steps_head (HSC.hbuf h) (HSC.h_pos h) (skipn (Z.to_nat (HSC.h_pos h)) (HSC.hbuf h)) (HSC.h_m h))
  | p => began p
  end.
Lemma look_began p : began p <= look p.
Proof. destruct p; cbn [look began]; lia. Qed.
Lemma rest_len (d p : Z) (w : list Z) : 0 <= d -> 0 <= p -> d + p <= blen w -> blen (skipn (Z.to_nat p) (skipn (Z.to_nat d) w)) = blen w - (d + p).
Proof. intros A B C. cbv beta in *. rewrite !length_skipn. lia. Qed.
(** [In_buffer]: the offsets of a caller are in what it received. *)
Definition In_buffer (p : phase) : Prop :=
  match p with
  | PLine c => 0 <= CL.c_d c /\ 0 <= CL.c_pos c | PHost c k => 0 <= CL.c_d c /\ 0 <= k
  | PHead h => 0 <= HSC.h_d h /\ 0 <= HSC.h_pos h | PPrh h k => 0 <= HSC.h_d h /\ 0 <= k
  | _ => True end /\ began p <= blen (got p).
Theorem look_in p : In_buffer p -> began p <= look p <= blen (got p).
Proof.
  intros (H & B). split; [apply look_began|]. destruct p as [c|c k|h|h k|h k|c|c|e]; cbn [look began got] in *; try exact B; destruct H as (H1 & H2); pose proof (rest_len _ _ _ H1 H2 B) as L; unfold CL.cbuf, HSC.hbuf.
  - match goal with |- context [steps_line ?b ?k ?l ?s] => pose proof (steps_line_le b l k s) end. cbv beta in *. lia.
  - match goal with |- context [steps_head ?b ?k ?l ?s] => pose proof (steps_head_le b l k s) end. cbv beta in *. lia.
Qed.
Section CODE.
Variable cd : code.
(** Rules that say that the parser asked for more. *)
Definition Asks (p : phase) : Prop :=
  match p with PLine c => RL.r_rc (line_call c) = RL.NGX_AGAIN | PHead h => exists m, head_call h = HD.OAgain m | _ => False end.
Theorem look_all p : In_buffer p -> Asks p -> look p = blen (got p).
Proof.
  intros (H & B) A. destruct p as [c|c k|h|h k|h k|c|c|e]; cbn [Asks look began got] in *; try contradiction; destruct H as (H1 & H2); pose proof (rest_len _ _ _ H1 H2 B) as L.
  - unfold line_call, RL.parse in A. destruct (steps_line_done (CL.cbuf c) (skipn (Z.to_nat (CL.c_pos c)) (CL.cbuf c)) (CL.c_pos c) (CL.c_m c)) as (_ & N & _). rewrite N; [unfold CL.cbuf in *; cbv beta in *; lia|].
    destruct (RL.run _ _ _ _) as [k s|k s|rc s] eqn:E; [eauto|exfalso; cbn in A; destruct (_ && _) in A; vm_compute in A; discriminate A|]. exfalso. cbn in A. subst rc. exact (err_not_again _ _ _ _ _ E).
  - destruct A as (m & A). unfold head_call, HD.parse in A. destruct (steps_head_done (HSC.hbuf h) (skipn (Z.to_nat (HSC.h_pos h)) (HSC.hbuf h)) (HSC.h_pos h) (HSC.h_m h)) as (_ & N & _). rewrite N; [unfold HSC.hbuf in *; cbv beta in *; lia|eauto].
Qed.
(** Which rule looked where. *)
Theorem refusal_looks s s' z hd nine : refuses cd s s' z hd nine -> In_buffer (c_ph s) ->
  got (c_ph s') = got (c_ph s) /\ began (c_ph s) <= look (c_ph s) <= blen (got (c_ph s')) /\ (Asks (c_ph s) -> look (c_ph s) = blen (got (c_ph s'))).
Proof.
  intros R I. destruct (refuses_step _ _ _ _ _ _ R) as (_ & G & _). rewrite G. split; [reflexivity|]. split; [exact (look_in _ I)|exact (look_all _ I)].
Qed.
End CODE.
