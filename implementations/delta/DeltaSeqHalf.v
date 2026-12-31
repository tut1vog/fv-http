(** * IV-F38, first part (file DeltaSeqHalf): where nginx stands in a request
      that it has read in part

    The place is not free: it is [b->pos] in the state of nginx's own parser
    ([NgxLife.scan]), behind where that request began ([PartRead.half]).

    - [half_reading]: if nginx is not in a chunked body, the place lies in
      the message that is there, behind its first octet and not behind its
      last one.  No bound on a Content-Length is asked for
      ([BodyCount.length_ends]).
    - In a chunked body nothing is said here (IV-O455).
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
From NginxFV Require SpecTarget SpecRequestInit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial NgxPlace.
From IVLife Require BodyCount.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads.
From DMJoint Require PartRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module PR := DMJoint.PartRead.
Local Abbreviation gt s := (got (c_ph s)).
Local Abbreviation zs := ReqLineStep.zs.
(** nginx is not in a chunked body. *)
Definition Plain (s : D.st) : Prop := forall o, D.s_cur s = Some o -> match c_ph (D.o_c o) with PChunk _ => False | _ => Logic.True end.

Section HALF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (K0 : list Z) (CR : SE.copied -> Prop).
Local Abbreviation CRun := (CallerRun Q.conf_default V Call Disp PCall KA).
Lemma in_one u q cl y s a : ReqOctets strict u q cl -> NgxHF.Short (u ++ y) -> CRun (enc (u ++ y)) s -> match c_ph s with PChunk _ => False | _ => Logic.True end -> scan s = Some a -> (0 <= a <= Z.of_nat (length u))%Z /\ (a <= PL.blen (got (c_ph s)))%Z.
Proof.
  intros U Sh Rn Np Sc. assert (Ct : NgxPartial.Counted s).
  { unfold NgxPartial.Counted. destruct (c_ph s) as [| | | | |c| |] eqn:E; try exact Logic.I; [|exact Np]. rewrite (BodyCount.length_ends on V Call Disp PCall KA CS u q cl y s c U Rn E).
    unfold NgxHF.Short in Sh. rewrite length_app in Sh. lia. }
  destruct (partial_in on V Call Disp PCall KA CS u q cl y s a U Sh Rn Ct Sc) as (A1 & A2 & _). auto.
Qed.
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KA).
Variables (os : list bytes) (qs : list request).
Hypotheses (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Sh : NgxHF.Short (concat os)).
Theorem half_reading s z sp : Lined V Call Disp PCall KA K0 (D.s_cur s) (D.s_next s) (D.s_got s) (D.s_lives s) -> enc (concat os) = D.s_got s ++ z -> Plain s -> PR.half s = Some sp ->
  let n := length (D.s_lives s) in exists u, nth_error os n = Some u /\ fst sp = length (concat (firstn n os)) /\ fst sp < snd sp /\ snd sp <= fst sp + length u /\ snd sp <= length (D.s_got s).
Proof.
  intros L Ew Np Ei n. unfold PR.half in Ei. destruct (D.s_cur s) as [o|] eqn:Eo; [|discriminate Ei]. destruct (D.o_left o) eqn:Lo; [|discriminate Ei]. destruct (Nat.eqb_spec (PR.taken o) 0) as [|T0]; [discriminate Ei|]. injection Ei as <-. cbn [fst snd].
  destruct (lined_reading _ _ _ _ _ _ _ _ _ _ L (or_introl Lo)) as (_ & P & C & (K & R & q & d & E1 & F & S1 & E2 & E3 & _)).
  destruct (chained_places on V Call Disp PCall KA CS K0 os qs Os _ _ _ C ltac:(intros m ? _; do 14 intro; right; exact (short_from os Sh m)) z Ew) as (Ln & EP & _). fold n in Ln, EP.
  destruct (entry_refines _ _ _ _ _ _ _ _ _ _ F S1) as (t & St & Rl). pose proof (srel_scan _ _ _ Rl) as Sc. pose proof (srel_got _ _ _ Rl) as Gt. rewrite E2 in Gt. apply app_inv_head in Gt.
  assert (T1 : exists a, scan t = Some a /\ PR.taken o = Z.to_nat a).
  { unfold PR.taken in *. rewrite E1, start_scan in *. destruct (scan t) as [a|]; cbn [option_map] in Sc; rewrite Sc in *; [|destruct (T0 eq_refl)]. exists a. split; [reflexivity|f_equal; lia]. }
  destruct T1 as (a & Ea & Tk).
  assert (Eb : length (D.s_got s) - (length (gt (D.o_c o)) - match scan (D.o_beg o) with Some a0 => Z.to_nat a0 | None => 0 end) = length P).
  { rewrite E1, start_scan, E2, E3, !length_app. unfold PL.blen. lia. }
  assert (Lp : length P = length (concat (firstn n os))) by (rewrite EP; apply enc_len).
  assert (Er : enc (concat (skipn n os)) = (R ++ d) ++ z).
  { rewrite <- (firstn_skipn n os), concat_app, enc_app, <- EP, E3, <- app_assoc in Ew. apply app_inv_head in Ew. exact Ew. }
  assert (Rn : CRun (enc (concat (skipn n os))) t) by (exists R, q; split; [exact F|]; split; [exact St|]; exists z; rewrite <- Gt; exact Er).
  assert (Npt : match c_ph t with PChunk _ => False | _ => Logic.True end).
  { specialize (Np o Eo). pose proof (sr_ph _ _ _ Rl) as Pr. destruct (c_ph (D.o_c o)), (c_ph t); cbn [prel] in Pr; try contradiction; exact Logic.I. }
  destruct (nth_error os n) as [u|] eqn:Eu.
  - destruct (os_at os qs Os n u Eu) as (a1 & c & _ & U). rewrite (from_cons os n u Eu) in Rn. pose proof (short_from os Sh n) as Su. rewrite (from_cons os n u Eu) in Su.
    destruct (in_one u a1 c _ t a U Su Rn Npt Ea) as (A1 & A2). exists u. split; [reflexivity|]. rewrite Eb, Tk in *. split; [exact Lp|]. split; [lia|]. split; [lia|].
    rewrite <- Gt in A2. rewrite E3, length_app. unfold PL.blen in A2. lia.
  - exfalso. apply nth_error_None in Eu. rewrite skipn_all2 in Er by exact Eu. symmetry in Er. apply app_eq_nil in Er as (E0 & _). rewrite E0 in Gt.
    pose proof (at_star Q.conf_default V Call Disp PCall KA _ _ St (at_start _ _ _ _ _ _ R q F)) as I0. destruct (is_end (c_ph t)) eqn:En.
    + unfold scan in Ea. destruct (c_ph t) as [| | | | | | |[| | | | | | |W pos out|]] eqn:Et; try discriminate Ea; try discriminate En. injection Ea as ->. cbn [got] in Gt.
      destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn Et) as (hd & bd & lat & z' & EW & _ & _ & Pp & Lp' & _). rewrite <- Gt in EW. symmetry in EW. rewrite app_assoc in EW. apply app_eq_nil in EW as (EW & _). rewrite EW in Lp'. cbn in Lp'. lia.
    + pose proof (scan_in Q.conf_default V Call Disp PCall KA t a I0 En Ea) as B. rewrite <- Gt in B. cbn in B. lia.
Qed.
End HALF.
