(** * IV-F12: the steps of the connection model observe the same three fields

    [IVNgxObs] for one decision; here for the steps of
    [PCNgxConn.IStep], which keep the answer of the header processing
    while a body is read.  Kept apart because of the load of the
    connection model.

    - [step_obs]: two states related by [Same] (equal but for the
      unobserved parts of the answer they carry) have the same steps, with
      the same labels;
    - [run_obs]: the same traces, with the same projection [pi];
    - [raw_runs]: the connection model that takes the calls' own answers
      ([PrhRaw]) and the one that takes [PrhP] have the same traces.

    No axiom. *)
From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec.
From FvHttp Require NgxReq.
From FvNgxBridge Require PCNgxDecide PCNgxConn.
From FvNgxBridge Require Import IVNgxObs.
Import ListNotations.
Local Open Scope Z_scope.

Section Obs.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxDecide.RL.st -> bool -> Prop.
  Variable HandR : list field -> option FvHttp.NgxReq.nix -> Prop.
  Variables PrhR PrhR' : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> FvHttp.NgxReq.nix -> bool -> Prop.
  Hypothesis O : ObsIn PrhR PrhR'.
  Variable full : list Z -> bool.
  Variable hostv : bytes.

  (** Two phases that differ at most in the unobserved parts of the
      answer they carry. *)
  Inductive SamePh : PCNgxConn.phase -> PCNgxConn.phase -> Prop :=
  | SpEq ph : SamePh ph ph
  | SpK w1 c1 k1 ver c2 kh st o o' c3 : obs o = obs o' ->
      SamePh (PCNgxConn.PBodyK w1 c1 k1 ver c2 kh st o c3) (PCNgxConn.PBodyK w1 c1 k1 ver c2 kh st o' c3)
  | SpL w1 c1 k1 ver c2 kh st o o' c3 : obs o = obs o' ->
      SamePh (PCNgxConn.PBodyL w1 c1 k1 ver c2 kh st o c3) (PCNgxConn.PBodyL w1 c1 k1 ver c2 kh st o' c3).

  Definition Same (i j : PCNgxConn.ist) : Prop := PCNgxConn.pi i = PCNgxConn.pi j /\ SamePh (PCNgxConn.i_ph i) (PCNgxConn.i_ph j).

  Lemma same_feed ph ph' B : SamePh ph ph' -> SamePh (PCNgxConn.feed ph B) (PCNgxConn.feed ph' B).
  Proof. intros H. destruct H; cbn [PCNgxConn.feed]; constructor; assumption. Qed.

  Abbreviation Step := (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv).
  Abbreviation Step' := (PCNgxConn.IStep early HostR HandR PrhR' TgtR CloseR full hostv).

  (** A phase that carries no answer has only itself. *)
  Ltac only_eq S := inversion S; subst; clear S.
  Ltac st c := match goal with S : SamePh _ _ |- _ => inversion S; subst; clear S end;
    (eexists; split; [eapply c; eassumption|split; [reflexivity|cbn [PCNgxConn.i_ph]; first [apply SpEq|apply SpK; assumption|apply SpL; assumption]]]).

  Theorem step_obs i e j i' : Step i e j -> Same i i' -> exists j', Step' i' e j' /\ Same j j'.
  Proof.
    intros H [E S]. destruct i' as [k' n' ph']. unfold PCNgxConn.pi in E. cbn [PCNgxConn.i_k PCNgxConn.i_n PCNgxConn.i_ph] in E, S.
    destruct H as [| | | | | | | | |k n w1 c1 k1 ver c2 kh m1 st o Dn Th Po Ro Ch|k n w1 c1 k1 ver c2 kh m1 st o Dn Th Po Ro Ch Cn| | | |
      |k n w1 c1 k1 ver c2 a e kh m1 st o Cl Ho Dn Th Po Ro| | |k n w1 c1 k1 ver c2 a e t cl0 kh m1 st o Cl Ho Dn Th Po Ro Ch Cn Tg Cz| | | | |];
      cbn [PCNgxConn.i_k PCNgxConn.i_n PCNgxConn.i_ph] in E, S; injection E as <- <-.
    - st PCNgxConn.SWrite.
    - st PCNgxConn.SAbort.
    - st PCNgxConn.SNet.
    - eexists. split; [apply PCNgxConn.SRecv; assumption|]. split; [reflexivity|]. cbn [PCNgxConn.i_ph]. apply same_feed, S.
    - st PCNgxConn.SLine.
    - st PCNgxConn.SHdr.
    - st PCNgxConn.SBodyK.
    - st PCNgxConn.SBodyL.
    - st PCNgxConn.SLineDone.
    - only_eq S. destruct (O _ _ Po) as (o' & Po' & Eo). rewrite (obs_ret _ _ Eo) in Ro. rewrite (obs_ch _ _ Eo) in Ch.
      eexists. split; [exact (PCNgxConn.SHdrDoneK _ _ _ _ _ _ _ _ k n w1 c1 k1 ver c2 kh m1 st o' Dn Th Po' Ro Ch)|].
      split; [reflexivity|]. apply SpK, Eo.
    - only_eq S. destruct (O _ _ Po) as (o' & Po' & Eo). rewrite (obs_ret _ _ Eo) in Ro. rewrite (obs_ch _ _ Eo) in Ch.
      rewrite (obs_cl _ _ Eo) in Cn |- *.
      eexists. split; [exact (PCNgxConn.SHdrDoneL _ _ _ _ _ _ _ _ k n w1 c1 k1 ver c2 kh m1 st o' Dn Th Po' Ro Ch Cn)|].
      split; [reflexivity|]. apply SpL, Eo.
    - st PCNgxConn.SRejLine.
    - st PCNgxConn.SRejHost.
    - st PCNgxConn.SRejHdr.
    - st PCNgxConn.SRejHand.
    - only_eq S. destruct (O _ _ Po) as (o' & Po' & Eo). rewrite (obs_ret _ _ Eo) in Ro.
      eexists. split; [exact (PCNgxConn.SRejPrh _ _ _ _ _ _ _ _ k n w1 c1 k1 ver c2 a e kh m1 st o' Cl Ho Dn Th Po' Ro)|].
      split; [reflexivity|apply SpEq].
    - st PCNgxConn.SRejBody.
    - st PCNgxConn.SAcc09.
    - only_eq S. destruct (O _ _ Po) as (o' & Po' & Eo).
      rewrite (obs_ret _ _ Eo) in Ro. rewrite (obs_ch _ _ Eo) in Ch. rewrite (obs_cl _ _ Eo) in Cn.
      eexists. split; [exact (PCNgxConn.SAccNone _ _ _ _ _ _ _ _ k n w1 c1 k1 ver c2 a e t cl0 kh m1 st o' Cl Ho Dn Th Po' Ro Ch Cn Tg Cz)|].
      split; [reflexivity|apply SpEq].
    - st PCNgxConn.SAccK.
    - st PCNgxConn.SAccL.
    - st PCNgxConn.SLimitLine.
    - st PCNgxConn.SLimitHdr.
    - st PCNgxConn.SClose.
  Qed.

  Inductive Runs (St : PCNgxConn.ist -> PCNgxConn.iev -> PCNgxConn.ist -> Prop) : PCNgxConn.ist -> list PCNgxConn.iev -> PCNgxConn.ist -> Prop :=
  | Run0 i : Runs St i [] i
  | RunS i e j l k : St i e j -> Runs St j l k -> Runs St i (e :: l) k.

  (** The same trace, to a state with the same projection. *)
  Theorem run_obs i l j : Runs Step i l j -> forall i', Same i i' -> exists j', Runs Step' i' l j' /\ Same j j'.
  Proof.
    intros H. induction H as [i|i e j l k St R IH]; intros i' S; [exists i'; split; [constructor|exact S]|].
    destruct (step_obs _ _ _ _ St S) as (j' & St' & S'). destruct (IH _ S') as (k' & R' & S2).
    exists k'. split; [exact (RunS _ _ _ _ _ _ St' R')|exact S2].
  Qed.

  Lemma same_refl i : Same i i.
  Proof. split; [reflexivity|apply SpEq]. Qed.
End Obs.

Section Raw.
  Variable Call : P.prh_in -> P.prh_out -> Prop.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxDecide.RL.st -> bool -> Prop.
  Variable HandR : list field -> option FvHttp.NgxReq.nix -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> FvHttp.NgxReq.nix -> bool -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.

  (** From one state: the same traces, with the same projection at the
      end ([pi]: the two states of the connection). *)
  Theorem raw_runs i l p :
    (exists j, Runs (PCNgxConn.IStep early HostR HandR (PrhRaw Call) TgtR CloseR full hostv) i l j /\ PCNgxConn.pi j = p) <->
    (exists j, Runs (PCNgxConn.IStep early HostR HandR (PC.PrhP Call) TgtR CloseR full hostv) i l j /\ PCNgxConn.pi j = p).
  Proof.
    split; intros (j & R & <-).
    - destruct (run_obs early HostR HandR _ _ TgtR CloseR (raw_in Call) full hostv i l j R i (same_refl i)) as (j' & R' & [E _]). exists j'. auto.
    - destruct (run_obs early HostR HandR _ _ TgtR CloseR (in_raw Call) full hostv i l j R i (same_refl i)) as (j' & R' & [E _]). exists j'. auto.
  Qed.
End Raw.
