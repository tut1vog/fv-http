(** * DELTA40: the facts and the deeds of SD 2.0, on the older domain

    The words of [BodySD] ([Said], [Did], [Took_D], [Unsent_D]) are one set
    for both domains.  Here they are used for the histories of
    [ReuseAgree.Domain]; each statement comes from the one of [BodySD], where
    the meaning, the premises on sources and what is outside are said.  No
    axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds NgxOctets.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require RespHead PassOn.
From DMJoint Require Import NgxCorr PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ChunkPass BodyPair BodyAgree OldPair PairFacts.
From DMJoint Require BodyFacts BodySD.
Module PO := DMJoint.PassOn.
Module NE := DMNginx.NgxEnds.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XL := DMNgxProxy.NgxProxyLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Notation xid := BodySD.xid (only parsing).
Notation xid_one := BodySD.xid_one (only parsing).
Notation Of := BodySD.Of (only parsing).
Notation Stands := BodySD.Stands (only parsing).
Notation Broke := BodySD.Broke (only parsing).
Notation read_ext := BodySD.read_ext (only parsing).
Notation Said := BodySD.Said (only parsing).
Notation S_part := BodySD.S_part (only parsing).
Notation S_whole := BodySD.S_whole (only parsing).
Notation S_broken := BodySD.S_broken (only parsing).
Notation S_took := BodySD.S_took (only parsing).
Notation S_read := BodySD.S_read (only parsing).
Notation S_answer := BodySD.S_answer (only parsing).
Notation S_from := BodySD.S_from (only parsing).
Notation S_behalf := BodySD.S_behalf (only parsing).
Notation S_own := BodySD.S_own (only parsing).
Notation S_over := BodySD.S_over (only parsing).
Notation S_over_read := BodySD.S_over_read (only parsing).
Notation then_ := BodySD.then_ (only parsing).
Notation Did := BodySD.Did (only parsing).
Notation D_part := BodySD.D_part (only parsing).
Notation D_whole := BodySD.D_whole (only parsing).
Notation D_broken := BodySD.D_broken (only parsing).
Notation D_got := BodySD.D_got (only parsing).
Notation D_asked := BodySD.D_asked (only parsing).
Notation D_then := BodySD.D_then (only parsing).
Notation D_then_read := BodySD.D_then_read (only parsing).
Notation D_made := BodySD.D_made (only parsing).
Notation D_used := BodySD.D_used (only parsing).
Notation D_passed := BodySD.D_passed (only parsing).
Notation D_behalf := BodySD.D_behalf (only parsing).
Notation Took_D := BodySD.Took_D (only parsing).
Notation Unsent_D := BodySD.Unsent_D (only parsing).
Notation Goes := BodySD.Goes (only parsing).
Notation of_more := BodySD.of_more (only parsing).
Notation stands_more := BodySD.stands_more (only parsing).
Notation broke_more := BodySD.broke_more (only parsing).
Notation said_more := BodySD.said_more (only parsing).
Notation did_more := BodySD.did_more (only parsing).
Notation Told := BodySD.Told (only parsing).
Notation mkTold := BodySD.mkTold (only parsing).
Notation to_some := BodySD.to_some (only parsing).
Notation to_ask := BodySD.to_ask (only parsing).
Notation to_reply := BodySD.to_reply (only parsing).
Notation to_down := BodySD.to_down (only parsing).
Notation to_answers := BodySD.to_answers (only parsing).
Notation to_relays := BodySD.to_relays (only parsing).
Notation to_over := BodySD.to_over (only parsing).
Notation to_put := BodySD.to_put (only parsing).
Notation to_got := BodySD.to_got (only parsing).
Notation to_made := BodySD.to_made (only parsing).
Notation to_then := BodySD.to_then (only parsing).
Notation to_passed := BodySD.to_passed (only parsing).
Local Abbreviation tfact := (@TRCommon.fact nat line).
Local Abbreviation tdeed := (TRDesync.deed line).
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Definition Upto (h : nat -> Jt) (M k : nat) (f : cfact) : Prop := k <= M /\ jsays (h k) f.
Definition Facts_D (h : nat -> Jt) (M : nat) : tfact -> Prop := Said (Upto h M).
Definition Deeds_D (h : nat -> Jt) (M : nat) : tdeed -> Prop := Did (Upto h M).
Definition Units_D (h : nat -> Jt) (M : nat) : line -> nat -> nat -> Prop := Took_D (Upto h M).
Definition Loose_D (h : nat -> Jt) (M : nat) : line -> nat -> Prop := Unsent_D (Upto h M).
Lemma upto_goes h h' M N : Same h h' M -> M <= N -> Goes (Upto h M) (Upto h' N).
Proof. intros. pose proof (BodySD.upto_goes cd1 cd2 hostv Cl B (fun k0 => old_as cd1 cd2 hostv (h k0)) (fun k0 => old_as cd1 cd2 hostv (h' k0)) M N) as H_. old_by H_. Qed.
Theorem facts_d_kept h h' M N x : Same h h' M -> M <= N -> Facts_D h M x -> Facts_D h' N x.
Proof. intros. pose proof (BodySD.facts_d_kept cd1 cd2 hostv Cl B (fun k0 => old_as cd1 cd2 hostv (h k0)) (fun k0 => old_as cd1 cd2 hostv (h' k0)) M N x) as H_. old_by H_. Qed.
Theorem deeds_d_kept h h' M N x : Same h h' M -> M <= N -> Deeds_D h M x -> Deeds_D h' N x.
Proof. intros. pose proof (BodySD.deeds_d_kept cd1 cd2 hostv Cl B (fun k0 => old_as cd1 cd2 hostv (h k0)) (fun k0 => old_as cd1 cd2 hostv (h' k0)) M N x) as H_. old_by H_. Qed.
Theorem none_unsent h M w p : History h M -> Dom (h M) -> ~ Loose_D h M (Line (Up 0) w) p.
Proof. intros. pose proof (BodySD.none_unsent cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M w p) as H_. old_by H_. Qed.
Theorem exchange_told h M i m qo zo ro yo rc yc : Dom (h M) -> qo < zo -> ro < yo -> rc < yc -> jsays (h M) (Source i 0 m) -> jsays (h M) (Got asking m qo zo Complete true) -> jsays (h M) (Got answering m ro yo Complete true) ->
  jsays (h M) (Put to_client i rc yc Complete true) -> jsays (h M) (Written to_client yc) -> exists n qc, jsays (h M) (Behalf 0 m n) /\ jsays (h M) (Answer Down i n) /\ Told (Facts_D h M) (Deeds_D h M) m n qc qo zo ro yo rc yc.
Proof. intros. pose proof (BodySD.exchange_told cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M i m qo zo ro yo rc yc) as H_. old_by H_. Qed.
End PAIR.
