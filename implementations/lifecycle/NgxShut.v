(** * IV955: when nginx has stopped writing on a connection

    Three facts are kept apart:
    - the close is declared: a response whose text says so was generated
      ([nr_keep] is false; [NgxClose]);
    - nginx writes no more ([Closed_w]): the lingering close was begun, or
      the connection was closed.  In the source [ngx_http_set_lingering_close]
      calls shutdown(NGX_WRITE_SHUTDOWN) on the socket, and the close of the
      connection does so too;
    - the other side has seen the end of the input: not a fact of nginx, see
      [RplyPlus].

    Results:
    - [resp_out]: once the request is finished on the side of the response
      ([k_resp] is off for a request that was handed on), nothing is left to
      be written for it;
    - [closed_quiet]: from there on nginx sends nothing, and no step undoes it.

    A response that declares the close does not close by itself, and a close
    can come with no declaration (a connection error).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxLateRun NgxEarly NgxFate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section OF.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation One := (i1 C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Xstep := (xstep C V Call Disp PCall KR IR BR CR K0 Expects true).
Local Abbreviation Xrun := (xrun C V Call Disp PCall KR IR BR CR K0 Expects true).

Definition Closed_w (x : xst) : Prop := k_ling (x_k x) = true \/ j_over (x_j x) = true.
(** All that was generated for the request at hand is sent. *)
Definition All_out (j : jst) : Prop := j_out j = [] /\ exists o, j_cur j = Some o /\ o_hand o = true /\ o_sent o = true /\ o_rest o = [].
Lemma all_out_i1 i E i' E' : One i E i' E' -> All_out (i_j i) -> i_wire i' = i_wire i /\ (j_cur (i_j i') <> None -> All_out (i_j i')).
Proof.
  intros S (Eo & o & Ec & Oh & Os & Or). destruct S as [j j' t w x E S W|j w o' E Eo' _ _ Os' _]; cbn [i_j i_wire] in *; [|congruence].
  assert (X : j_wire j' = j_wire j /\ (j_cur j' <> None -> All_out j')).
  { destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn [j_cur j_out j_wire] in *; try (injection Ec as <-); cbn [o_hand o_sent o_rest] in *; try discriminate; subst;
      try (match goal with H : ?x ++ _ = [], N : ?x <> [] |- _ => apply app_eq_nil in H as (H & _); destruct (N H) end); (split; [reflexivity|]); intros N; try (destruct (N eq_refl)); (split; [reflexivity|]); cbn [j_cur]; eexists; (split; [first [reflexivity|eassumption]|]); cbn [o_hand o_sent o_rest]; auto. }
  destruct X as (Ew & X). split; [|exact X]. rewrite Ew in W. rewrite <- (app_nil_r (j_wire j)) in W at 1. apply app_inv_head in W as <-. apply app_nil_r.
Qed.
Lemma resp_kept k a b : k_resp (final k a b) = a. Proof. unfold final. destruct (_ =? _); reflexivity. Qed.
Theorem resp_out x : Xrun x -> handed (x_j x) = true -> k_resp (x_k x) = false -> All_out (x_j x).
Proof.
  induction 1 as [|x x' R IH S]; [discriminate|]. destruct (fields C V Call Disp PCall KR IR BR CR K0 Expects x R) as (_ & I).
  destruct S; unfold x_j, FInv in *; cbn [x_i x_k x_j] in *; unfold x_j in *; cbn [x_i] in *; intros Hd Rs; rewrite ?resp_kept in *;
    try (unfold with_call, ended, again_drop, again_read, gone, lingers in Rs; cbn [k_resp] in Rs); try discriminate Rs; auto; try congruence.
  - destruct (handed_is _ Hd) as (o' & Eo' & _). apply (all_out_i1 _ _ _ _ H); [auto|congruence].
  - destruct H0 as (o & o' & Eo & Eo' & _ & _ & Ho & _). apply (all_out_i1 _ _ _ _ H); [apply IH; [unfold handed; rewrite Eo; exact Ho|exact Rs]|congruence].
  - rewrite H0 in *. destruct (o_hand o) eqn:Ho; [|subst k; destruct H4 as (_ & [(h & Q)|[Q|Q]]); discriminate Q]. apply (all_out_i1 _ _ _ _ H); [apply IH; [unfold handed; rewrite H0; exact Ho|exact Rs]|congruence].
  - destruct (handed_is _ Hd) as (o' & Eo & Ho). rewrite H in Eo. injection Eo as <-. split; [assumption|]. exists o. auto.
  - unfold handed in Hd. rewrite H1 in Hd. discriminate Hd.
  - discriminate Hd.
  - pose proof (i1_shut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0) as (Ec & _). unfold handed in Hd, IH. rewrite Ec in Hd. destruct (handed_is (i_j i)) as (o & Eo & _); [unfold handed; exact Hd|]. apply (all_out_i1 _ _ _ _ H); [auto|congruence].
Qed.
Lemma ling_end x : Xrun x -> k_ling (x_k x) = true -> k_end (x_k x) = true.
Proof.
  induction 1 as [|x x' R IH S]; [discriminate|]. destruct S; cbn [x_k k_ling k_end c0 c1 with_call ended again_drop again_read gone lingers] in *; auto; try discriminate.
  - unfold final. destruct (_ =? _); cbn [k_ling k_end]; auto.
  - unfold final. destruct (_ =? _); cbn [k_ling k_end]; auto.
Qed.
Theorem closed_quiet x x' : Xrun x -> Xstep x x' -> Closed_w x -> i_wire (x_i x') = i_wire (x_i x) /\ Closed_w x'.
Proof.
  intros R S D. pose proof (ling_end x R) as Le. destruct (fields C V Call Disp PCall KR IR BR CR K0 Expects x R) as (_ & I).
  assert (Q : k_ling (x_k x) = true -> All_out (x_j x)).
  { intros L. specialize (Le L). unfold FInv in I. destruct (j_cur (x_j x)) as [o|] eqn:Eo; [destruct (o_hand o) eqn:Ho|]; try (rewrite I in Le; discriminate Le).
    apply resp_out; [exact R|unfold handed; rewrite Eo; exact Ho|]. pose proof (fi_cnt _ _ I) as Q. rewrite Le in Q. exact (proj1 Q). }
  assert (O : forall i E i' E', One i E i' E' -> x_i x = i -> k_ling (x_k x) = true /\ i_wire i' = i_wire i).
  { intros i E i' E' H Ei. pose proof (one_over _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Ov. destruct D as [D|D]; [|unfold x_j in D; rewrite Ei in D; congruence]. split; [exact D|]. specialize (Q D). unfold x_j in Q. rewrite Ei in Q. exact (proj1 (all_out_i1 _ _ _ _ H Q)). }
  unfold Closed_w, x_j in *.
  destruct S; cbn [x_i x_k x_j k_ling with_call ended again_drop again_read gone lingers i_wire] in *; try (split; [reflexivity|]; unfold final; try (destruct (_ =? _)); cbn [k_ling]; auto; fail); try (destruct (O _ _ _ _ H eq_refl) as (L & W); try discriminate L; split; [exact W|]; cbn; auto; congruence).
  - destruct (O _ _ _ _ H eq_refl) as (L & _). cbn in L. discriminate L.
  - destruct (O _ _ _ _ H eq_refl) as (L & _). cbn in L. discriminate L.
  - exfalso. destruct D as [D|D]; [congruence|discriminate D].
Qed.
End OF.
