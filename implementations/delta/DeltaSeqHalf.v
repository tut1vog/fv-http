(** * IV-F38, first part (file DeltaSeqHalf): where nginx stands in a request
      that it has read in part

    The place is not free: it is [b->pos] in the state of nginx's own parser
    ([NgxLife.scan]), behind where that request began ([PartRead.half]).

    - [half_reading]: the place lies in the message that is there, behind its
      first octet and not behind its last one, in whatever way the body is
      framed.  No bound on a Content-Length is asked for
      ([BodyCount.length_ends]), and none on a chunk
      ([DeltaSeqPlace.chunk_place], IV-O455);
    - [half_content]: in a chunked body, before its last octet, and the
      content that nginx has taken is a front part of the content of that
      message.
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
From IVDelta Require Import DeltaSeqPlace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module PR := DMJoint.PartRead.
Local Abbreviation gt s := (got (c_ph s)).
Local Abbreviation zs := ReqLineStep.zs.

Section HALF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (K0 : list Z) (CR : SE.copied -> Prop).
Local Abbreviation CRun := (CallerRun Q.conf_default V Call Disp PCall KA).
Lemma in_counted u q cl y s a : ReqOctets strict u q cl -> NgxHF.Short (u ++ y) -> CRun (enc (u ++ y)) s -> match c_ph s with PChunk _ => False | _ => Logic.True end -> scan s = Some a -> (0 <= a <= Z.of_nat (length u))%Z /\ (a <= PL.blen (got (c_ph s)))%Z.
Proof.
  intros U Sh Rn Np Sc. assert (Ct : NgxPartial.Counted s).
  { unfold NgxPartial.Counted. destruct (c_ph s) as [| | | | |c| |] eqn:E; try exact Logic.I; [|exact Np]. rewrite (BodyCount.length_ends on V Call Disp PCall KA CS u q cl y s c U Rn E).
    unfold NgxHF.Short in Sh. rewrite length_app in Sh. lia. }
  destruct (partial_in on V Call Disp PCall KA CS u q cl y s a U Sh Rn Ct Sc) as (A1 & A2 & _). auto.
Qed.
Lemma in_one u q cl y s a : ReqOctets strict u q cl -> NgxHF.Short (u ++ y) -> CRun (enc (u ++ y)) s -> scan s = Some a -> (0 <= a <= Z.of_nat (length u))%Z /\ (a <= PL.blen (got (c_ph s)))%Z.
Proof.
  intros U Sh Rn Sc. assert (D : (exists k, c_ph s = PChunk k) \/ match c_ph s with PChunk _ => False | _ => Logic.True end) by (destruct (c_ph s); eauto).
  destruct D as [(k & Ek)|Np]; [|exact (in_counted u q cl y s a U Sh Rn Np Sc)]. destruct (chunk_place on V Call Disp PCall KA CS u q cl y s k U Rn Ek) as (A1 & A2 & _).
  unfold scan in Sc. rewrite Ek in *. injection Sc as <-. cbn [got]. split; [lia|exact A2].
Qed.
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KA).
Variables (os : list bytes) (qs : list request).
Hypotheses (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Sh : NgxHF.Short (concat os)).
(** The request at hand, on the octets from its first one on. *)
Lemma half_run s z sp : Lined V Call Disp PCall KA K0 (D.s_cur s) (D.s_next s) (D.s_got s) (D.s_lives s) -> enc (concat os) = D.s_got s ++ z -> PR.half s = Some sp ->
  let n := length (D.s_lives s) in exists o K t a d, D.s_cur s = Some o /\ srel K (D.o_c o) t /\ CRun (enc (concat (skipn n os))) t /\ scan t = Some a /\ (0 < a)%Z /\ enc (concat (skipn n os)) = d ++ z /\ gt t = d /\
    length (D.s_got s) = fst sp + length d /\ fst sp = length (concat (firstn n os)) /\ snd sp = fst sp + Z.to_nat a /\ (is_end (c_ph t) = false -> (a <= PL.blen d)%Z).
Proof.
  intros L Ew Ei n. unfold PR.half in Ei. destruct (D.s_cur s) as [o|] eqn:Eo; [|discriminate Ei]. destruct (D.o_left o) eqn:Lo; [|discriminate Ei]. destruct (Nat.eqb_spec (PR.taken o) 0) as [|T0]; [discriminate Ei|]. injection Ei as <-. cbn [fst snd].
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
  exists o, K, t, a, (R ++ d). rewrite Eb. split; [reflexivity|]. split; [exact Rl|]. split; [exact Rn|]. split; [exact Ea|]. split; [lia|]. split; [exact Er|]. split; [symmetry; exact Gt|]. split; [rewrite E3, length_app; reflexivity|]. split; [exact Lp|]. split; [lia|].
  intros En. pose proof (at_star Q.conf_default V Call Disp PCall KA _ _ St (at_start _ _ _ _ _ _ R q F)) as I0. rewrite Gt. exact (proj2 (scan_in Q.conf_default V Call Disp PCall KA t a I0 En Ea)).
Qed.
Theorem half_reading s z sp : Lined V Call Disp PCall KA K0 (D.s_cur s) (D.s_next s) (D.s_got s) (D.s_lives s) -> enc (concat os) = D.s_got s ++ z -> PR.half s = Some sp ->
  let n := length (D.s_lives s) in exists u, nth_error os n = Some u /\ fst sp = length (concat (firstn n os)) /\ fst sp < snd sp /\ snd sp <= fst sp + length u /\ snd sp <= length (D.s_got s).
Proof.
  intros L Ew Ei n. destruct (half_run s z sp L Ew Ei) as (o & K & t & a & d & _ & _ & Rn & Ea & Pa & Er & Gt & Lg & Lp & Lz & Bd). fold n in Rn, Er, Lp.
  destruct (nth_error os n) as [u|] eqn:Eu.
  - destruct (os_at os qs Os n u Eu) as (a1 & c & _ & U). rewrite (from_cons os n u Eu) in Rn. pose proof (short_from os Sh n) as Su. rewrite (from_cons os n u Eu) in Su.
    destruct (in_one u a1 c _ t a U Su Rn Ea) as (A1 & A2). exists u. split; [reflexivity|]. rewrite Gt in A2. unfold PL.blen in A2. split; [exact Lp|]. lia.
  - exfalso. apply nth_error_None in Eu. rewrite skipn_all2 in Er by exact Eu. symmetry in Er. apply app_eq_nil in Er as (E0 & _). subst d. destruct (is_end (c_ph t)) eqn:En; [|specialize (Bd eq_refl); cbn in Bd; lia].
    unfold scan in Ea. destruct (c_ph t) as [| | | | | | |[| | | | | | |W pos out|]] eqn:Et; try discriminate Ea; try discriminate En. injection Ea as ->. cbn [got] in Gt.
    destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn Et) as (hd & bd & lat & z' & EW & _ & _ & Pp & Lp' & _). rewrite Gt in EW. symmetry in EW. rewrite app_assoc in EW. apply app_eq_nil in EW as (EW & _). rewrite EW in Lp'. cbn in Lp'. lia.
Qed.
(** IV-O455: in a chunked body nginx stands before the last octet of the
    message that is there, and has taken a front part of its content. *)
Theorem half_content s z sp o k : Lined V Call Disp PCall KA K0 (D.s_cur s) (D.s_next s) (D.s_got s) (D.s_lives s) -> enc (concat os) = D.s_got s ++ z -> PR.half s = Some sp -> D.s_cur s = Some o -> c_ph (D.o_c o) = PChunk k ->
  let n := length (D.s_lives s) in exists u a, nth_error os n = Some u /\ nth_error qs n = Some a /\ snd sp < fst sp + length u /\ exists r, enc (req_body a) = BSC.k_out k ++ r.
Proof.
  intros L Ew Ei Eo Ek n. destruct (half_reading s z sp L Ew Ei) as (u & Eu & _). fold n in Eu. destruct (half_run s z sp L Ew Ei) as (o' & K & t & a & d & Eo' & Rl & Rn & Ea & Pa & _ & _ & _ & _ & Lz & _). fold n in Rn. assert (o' = o) by congruence. subst o'.
  destruct (os_at os qs Os n u Eu) as (a1 & c & Ea1 & U). rewrite (from_cons os n u Eu) in Rn. exists u, a1. split; [exact Eu|]. split; [exact Ea1|].
  pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ek in Pr. destruct (c_ph t) as [| | | | | |k'|] eqn:Et; cbn [prel] in Pr; try contradiction. destruct (chunk_place on V Call Disp PCall KA CS u a1 c _ t k' U Rn Et) as (A1 & _ & r & Ab).
  unfold scan in Ea. rewrite Et in Ea. injection Ea as Ea. split; [lia|]. exists r. destruct Pr as (j & _ & _ & _ & _ & _ & Eo1). rewrite <- Eo1. exact Ab.
Qed.
End HALF.
