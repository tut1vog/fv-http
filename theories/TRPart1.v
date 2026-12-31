(** * SD-2.1 (file TRPart1): an HTTP/1.1 response that is used before it is
      all there

    [TRMade1.RTake p n] may follow when the client has read a response, to
    its end, in which octet [p] is.  So a client that passes on what it has
    of a response, and whose connection then breaks, has used octets of which
    [TRLinks.pledge1] has no word (IV1312, IV1313 of the IV line).  Here is
    another execution and another side beside those.  Nothing of SD 2.0 or of
    SD 2.1 is changed, and nothing that was there is stated anew.

    - [PRun]: an execution of [RRun], and in it [PPart a z fin]: the client,
      which stands at [a] in its input, has the octets from [a] to [z] for
      the first part of a response, a final one or not.  They have come; no
      more is asked, not that a response begins there, nor that it will ever
      be over.  It may be said again, of as many octets, of
      more or of fewer.  An octet may be
      used that is in a response read to its end, or in such a part, and for
      any request that has begun: that the request is the right one is not
      asked;
    - [part_side]: [pledge1] with this of it: the claim that the octets are
      the first part of a message; that the client took them so, and how it
      goes on after it.  For which request is not in the claim: it is told by
      the uses, octet by octet, as for a response that is over;
    - [part_exact]: with it too, the breach of the core and the desync are
      the same thing; [part_fair], [part_lawful]: so it is a side of an
      intermediary, and a kind of connection as [TRLink] asks for one;
    - [part_none], [none_part]: where nothing was read in part, the
      executions are those of [RRun], and the side is [pledge1];
    - [TRPart1Ex.used_told], [TRPart1Ex.broken_told]: a response that
      breaks off.  The client used what it had
      of it for the request that it was made for, or for the other one: only
      the second is a desync; and no execution of [RRun] with these events on
      the connection has any use in it, so that [pledge1] finds nothing. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QABound TRHop TRCommon TROrigin TRGate TRDesync TRPledge TRShape TRBreach TRUnits TRSpots TRRelay TRSides TRPrefix TRLink TRMade1 TRLinks.
From FvHttp Require QAKeep TRStand.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Claim_ := (@Claim nat bool).

(** ** Parts beside the facts of a connection *)
Definition then_part (fin : bool) : fate := if fin then Ends_ else Goes_on.
Section Conn.
Variables (For : rinst -> nat -> Prop) (None_ : rinst -> Prop) (t : list xev) (Pr : nat -> nat -> Prop).
Variable Part_ : nat -> nat -> bool -> Prop.
Hypothesis S : Shape t.
Hypothesis Ov : forall a n, Pr a n -> 0 < n /\ exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y).
Hypothesis Pl : forall a z f, Part_ a z f -> a < z <= wrote_ t.
Local Abbreviation F0 := (From_ For None_ t Pr).
Local Abbreviation D0 := (deeds_bound For None_ t Pr).
Definition part_claim (a z : nat) (f : bool) := Claim_ None false a z Part f.
Inductive Part_facts : @fact nat bool -> Prop :=
| PF_old f : F0 f -> Part_facts f
| PF_part a z f : Part_ a z f -> Part_facts (Says (part_claim a z f))
| PF_over a z : Part_ a z true -> Part_facts (Exits (false, a) false).
Inductive Part_deeds : deed bool -> Prop :=
| PD_old d : D0 d -> Part_deeds d
| PD_got a z f : Part_ a z f -> Part_deeds (Got false a z false)
| PD_then a z f : Part_ a z f -> Part_deeds (Then_ true (false, a) (then_part f)).
Lemma some_g g l s : In (g, l, s) (gives_ t) -> ri_at g < stop g.
Proof. intros I. exact (sh_some For None_ _ S _ (gives_in _ _ _ _ I)). Qed.
Lemma lifted : Desync D0 -> Desync Part_deeds.
Proof. apply desync_more. exact PD_old. Qed.
Lemma put_g g l s : In (g, l, s) (gives_ t) -> Part_deeds (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_).
Proof. intros I. apply PD_old. exact (TRBreach.wire_in _ _ _ _ _ (H_reply_out t _ _ _ I) eq_refl). Qed.
Lemma then_g g l s : In (g, l, s) (gives_ t) -> Part_deeds (Then_ false (false, ri_at g) (fate_of l s)).
Proof. intros I. apply PD_old. exact (TRBreach.wire_in _ _ _ _ _ (H_then_s t _ _ _ I) eq_refl). Qed.
Lemma fate_part l s f : l <> f -> fate_of l s <> then_part f.
Proof. destruct l, f, s; cbn; intros N; congruence. Qed.
(** A part that shares an octet with a response is of that one, or here is
    the desync. *)
Lemma begins_or g l s a z f p : In (g, l, s) (gives_ t) -> Part_ a z f -> ri_at g <= p < stop g -> a <= p < z -> ri_at g = a \/ Desync Part_deeds.
Proof.
  intros I P L L'. destruct (Pl _ _ _ P) as [Lz Lw]. pose proof (PD_got _ _ _ P) as G. pose proof (put_g _ _ _ I) as Q. destruct (Nat.lt_trichotomy (ri_at g) a) as [X|[X|X]]; [right|now left|right]; left.
  - refine (DM_inside _ _ _ _ _ _ _ _ Q G _). lia.
  - refine (DM_across _ _ _ _ _ _ _ _ Q G _ _); lia.
Qed.
Lemma part_or g l s a z f p : In (g, l, s) (gives_ t) -> Part_ a z f -> ri_at g <= p < stop g -> a <= p < z -> (ri_at g = a /\ l = f /\ z <= stop g) \/ Desync Part_deeds.
Proof.
  intros I P L L'. destruct (begins_or _ _ _ _ _ _ _ I P L L') as [<-|D]; [|now right]. destruct (Bool.bool_dec l f) as [<-|N].
  - destruct (Nat.le_gt_cases z (stop g)) as [X|X]; [now left|]. destruct (Pl _ _ _ P) as [Lz Lw]. pose proof (some_g _ _ _ I) as Sg. destruct (sh_at For _ S (stop g) ltac:(lia)) as (g' & l' & s0 & I' & Lg).
    destruct (begins_or _ _ _ _ _ _ (stop g) I' P Lg ltac:(lia)) as [Ea|D]; [exfalso|now right]. assert (Q : (g', l', s0) = (g, l, s)) by (apply (sh_give _ S _ _ I' I); exact Ea). injection Q as -> _ _. lia.
  - right. right. right. right. exists (false, ri_at g), (fate_of l s), (then_part f). split; [exact (then_g _ _ _ I)|]. split; [exact (PD_then _ _ _ P)|now apply fate_part].
Qed.
Lemma part_at a z f : Part_ a z f -> (exists g l s, In (g, l, s) (gives_ t) /\ ri_at g = a /\ l = f /\ a < stop g /\ z <= stop g) \/ Desync Part_deeds.
Proof.
  intros P. destruct (Pl _ _ _ P) as [Lz Lw]. destruct (sh_at For _ S a ltac:(lia)) as (g & l & s & I & Lg). destruct (part_or _ _ _ _ _ _ _ I P Lg ltac:(lia)) as [(E & El & Le)|D]; [left|now right]. exists g, l, s. repeat split; auto; lia.
Qed.
(** Against what there was. *)
Lemma old_part c a z f : F0 (Says c) -> Part_ a z f -> Meet c (part_claim a z f) -> Differ c (part_claim a z f) -> Desync Part_deeds.
Proof.
  intros Pc P M D. destruct M as [Li M]. cbn in Li, M. destruct (Pl _ _ _ P) as [Lz Lw]. apply facts_say in Pc as [Pc|(? & ? & _ & ->)]; [|discriminate Li].
  inversion Pc as [| |t1 t2 g l s z0 e Et I Cm|i a' z' f' s I| | | |]; subst c; try discriminate Li; cbn [c_from c_to] in M.
  - assert (J : In (g, l, s) (gives_ t)) by (rewrite Et; unfold gives_; rewrite flat_map_app; apply in_or_app; now left). assert (Mo : wrote_ t1 <= wrote_ t) by (rewrite Et, wrote_app; lia). pose proof (some_g _ _ _ J) as Sg.
    assert (K : z0 <= stop g /\ e <> Broken /\ (e = TRCommon.Whole -> Nat.min (stop g) (wrote_ t) <= z0)). { destruct Cm as [Lt|Fr Lt|m k Mt Fr Le|m r Mt By Lt Sh]; (split; [lia|]); (split; [discriminate|]); intros X; try discriminate X; [lia|]. rewrite (h_shut _ S _ _ Et Sh). lia. }
    destruct K as (K1 & K2 & K3). destruct (part_or _ _ _ _ _ _ (Nat.max (ri_at g) a) J P ltac:(lia) ltac:(lia)) as [(E1 & E2 & E3)|X]; [exfalso|exact X].
    destruct D as [x y X _ _|X|X|W T|W B|W T|W B]; cbn in *; try discriminate; try contradiction. specialize (K3 W). lia.
  - destruct (h_file _ S _ _ _ _ _ I) as [_ Lw']. destruct (sh_at For _ S (Nat.max a' a) ltac:(lia)) as (g & l & s0 & J & Lg).
    destruct (part_or _ _ _ _ _ _ _ J P Lg ltac:(lia)) as [(E1 & E2 & E3)|X]; [|exact X]. destruct (end_or For None_ _ Pr S _ _ _ _ _ _ _ _ J I ltac:(lia)) as [(G1 & G2 & G3)|X]; [exfalso|exact (lifted X)].
    destruct D as [x y _ X _|X|X|W T|W B|W T|W B]; cbn in *; try discriminate; try congruence. lia.
Qed.
Lemma two_parts a z f a' z' f' : Part_ a z f -> Part_ a' z' f' -> Meet (part_claim a z f) (part_claim a' z' f') -> Differ (part_claim a z f) (part_claim a' z' f') -> Desync Part_deeds.
Proof.
  intros P P' [_ M] D. cbn in M. destruct (Pl _ _ _ P) as [Lz Lw]. destruct (sh_at For _ S (Nat.max a a') ltac:(lia)) as (g & l & s & J & Lg).
  destruct (part_or _ _ _ _ _ _ _ J P Lg ltac:(lia)) as [(E1 & E2 & _)|X]; [|exact X]. destruct (part_or _ _ _ _ _ _ _ J P' Lg ltac:(lia)) as [(G1 & G2 & _)|X]; [exfalso|exact X].
  destruct D as [x y X _ _|X|X|W T|W B|W T|W B]; cbn in *; try discriminate; congruence.
Qed.
Lemma out_part m b a z : F0 (Exits m b) -> Part_ a z true -> m = (false, a) -> b <> false -> Desync Part_deeds.
Proof.
  intros A P -> N. destruct b; [clear N|now destruct N]. destruct A as [A%from_exits|(? & ? & _ & A)]; [|discriminate A].
  assert (Tp : Part_deeds (Then_ true (false, a) Ends_)) by exact (PD_then _ _ _ P). destruct (part_at _ _ _ P) as [(g & l & s & J & E & -> & _)|X]; [|exact X]. pose proof (then_g _ _ _ J) as Tg. rewrite E in Tg.
  destruct s; [right; right; right; exists (false, a), Leaves, Ends_; repeat split; auto; discriminate|]. apply wire_exits in A as [(g' & I & Q)|(i & a' & z' & I & L & Q)]; injection Q as Q.
  - assert (X : (g', true, true) = (g, true, false)) by (apply (sh_give _ S _ _ I J); cbn; congruence). discriminate X.
  - subst a'. right. right. right. exists (false, a), Ends_, Leaves. split; [exact Tg|]. split; [|discriminate]. apply PD_old. exact (TRBreach.wire_in _ _ _ _ _ (H_then_c t _ _ _ _ _ I L) eq_refl).
Qed.
Lemma meet_back {E L} (c d : @claim E L) : Meet c d -> Meet d c.
Proof. intros [A B]. split; [now symmetry|lia]. Qed.
Theorem part_breach : Breach Part_facts -> Desync Part_deeds.
Proof.
  assert (Old : Breach F0 -> Desync Part_deeds) by (intros B; apply lifted; exact (breach_desync _ _ _ _ S Ov B)).
  assert (An : forall m q, Part_facts (Answers m q) -> F0 (Answers m q)) by (intros m q H; now inversion H). assert (Re_ : forall m q, Part_facts (Relays m q) -> F0 (Relays m q)) by (intros m q H; now inversion H).
  assert (Sy : forall m, Part_facts (Stray m) -> F0 (Stray m)) by (intros m H; now inversion H). assert (Ow : forall m, Part_facts (Own m) -> F0 (Own m)) by (intros m H; now inversion H).
  assert (Wh : forall c x, Part_facts (Says c) -> c_who c = Some x -> F0 (Says c)) by (intros c x H X; inversion H; subst; [assumption|discriminate X]).
  intros [c d A B M D|c d x y A Pc Pd Sc Sd X Y N|m q r A R Z|m q r q' A R A' O|m q r q' q0 A R A' R' N|c x St Pc Sc X|m b b' A B N].
  - inversion A as [f Pc|a z f P|]; inversion B as [f' Pd|a' z' f' P'|]; subst.
    + apply Old. exact (Br_line _ _ _ Pc Pd M D).
    + exact (old_part _ _ _ _ Pc P' M D).
    + exact (old_part _ _ _ _ Pd P (meet_back _ _ M) (differ_sym _ _ D)).
    + exact (two_parts _ _ _ _ _ _ P P' M D).
  - apply Old. exact (Br_answer _ _ _ _ _ (An _ _ A) (Wh _ _ Pc X) (Wh _ _ Pd Y) Sc Sd X Y N).
  - apply Old. exact (Br_rooted _ _ _ _ (An _ _ A) (Re_ _ _ R) (Sy _ Z)).
  - apply Old. exact (Br_own _ _ _ _ _ (An _ _ A) (Re_ _ _ R) (An _ _ A') (Ow _ O)).
  - apply Old. exact (Br_cross _ _ _ _ _ _ (An _ _ A) (Re_ _ _ R) (An _ _ A') (Re_ _ _ R') N).
  - apply Old. exact (Br_stray _ _ _ (Sy _ St) (Wh _ _ Pc X) Sc X).
  - inversion A as [f Pc| |a z P]; inversion B as [f' Pd| |a' z' P']; subst.
    + apply Old. exact (Br_out _ _ _ _ Pc Pd N).
    + exact (out_part _ _ _ _ Pc P' eq_refl N).
    + refine (out_part _ _ _ _ Pd P eq_refl _). congruence.
    + now destruct N.
Qed.
Lemma say_old g l s : In (g, l, s) (gives_ t) -> ri_at g < wrote_ t -> Part_facts (Says (Claim_ None false (ri_at g) (Nat.min (stop g) (wrote_ t)) Part l)).
Proof. intros I L. apply PF_old. exact (say_give For None_ _ Pr _ _ _ _ _ I (C_sent t g L)). Qed.
Lemma clash_at g l s a z f : In (g, l, s) (gives_ t) -> Part_ a z f -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g <> a -> Breach Part_facts.
Proof.
  intros I P M N. destruct (Pl _ _ _ P) as [Lz Lw]. refine (Br_line _ _ _ (say_old _ _ _ I ltac:(lia)) (PF_part _ _ _ P) _ (Df_from _ _ _)); [split; [reflexivity|cbn; lia]|exact N].
Qed.
Theorem breach_part : Desync Part_deeds -> Breach Part_facts.
Proof.
  assert (Old : Desync D0 -> Breach Part_facts) by (intros D; refine (breach_more _ _ PF_old _); exact (desync_breach _ _ _ _ S Ov D)).
  assert (Pt : forall l a z e, Part_deeds (Put l a z e) -> D0 (Put l a z e)) by (intros l a z e H; now inversion H). assert (Gt : forall l a z, Part_deeds (Got l a z true) -> D0 (Got l a z true)) by (intros l a z H; now inversion H).
  assert (Md : forall m q, Part_deeds (Made_at m q) -> D0 (Made_at m q)) by (intros m q H; now inversion H). assert (Mu : forall m, Part_deeds (Made_unasked m) -> D0 (Made_unasked m)) by (intros m H; now inversion H).
  assert (Ak : forall q n, Part_deeds (Asked q n) -> D0 (Asked q n)) by (intros q n H; now inversion H). assert (Us : forall q n, Part_deeds (Used q n) -> D0 (Used q n)) by (intros q n H; now inversion H).
  assert (Ps : forall m r q, Part_deeds (Passed m r q) -> D0 (Passed m r q)) by (intros m r q H; now inversion H). assert (Bh : forall r q, Part_deeds (Behalf r q) -> D0 (Behalf r q)) by (intros r q H; now inversion H). assert (Oa : forall q, Part_deeds (Own_ask q) -> D0 (Own_ask q)) by (intros q H; now inversion H).
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; apply Pt in P.
    + inversion G as [d G0|a0 z0 f Q|]; subst; [apply Old; left; exact (DM_inside _ _ _ _ _ _ _ _ P G0 M)|]. apply put_down in P as (g & l & s & I & <- & Le & _). destruct (Pl _ _ _ Q). refine (clash_at _ _ _ _ _ _ I Q _ _); lia.
    + inversion G as [d G0|a0 z0 f Q|]; subst; [apply Old; left; exact (DM_across _ _ _ _ _ _ _ _ P G0 M1 M2)|]. apply put_down in P as (g & l & s & I & <- & Le & _). destruct (Pl _ _ _ Q). refine (clash_at _ _ _ _ _ _ I Q _ _); lia.
    + apply Old. left. exact (DM_short _ _ _ _ _ _ P (Gt _ _ _ G) M).
    + inversion G as [d G0|a0 z0 f Q|]; subst; [apply Old; left; exact (DM_long _ _ _ _ _ _ P G0 M)|]. apply put_down in P as (g & l & s & I & <- & Le & _ & _ & W). destruct (Pl _ _ _ Q) as [Lz Lw]. assert (E : z = stop g) by (destruct (W eq_refl); lia). subst z.
      destruct (sh_at For _ S (stop g) ltac:(lia)) as (g' & l' & s0 & I' & Lg). refine (clash_at _ _ _ _ _ _ I' Q ltac:(lia) _). intros Ea. assert (X : (g', l', s0) = (g, l, s)) by (apply (sh_give _ S _ _ I' I); exact Ea). injection X as -> _ _. lia.
    + apply Old. left. exact (DM_cut _ _ _ _ _ P (Gt _ _ _ G) M).
  - apply Old. right. left. destruct D as (l & a & z & e & p & q & n & n' & P & L & M & A & U & Ne). exists l, a, z, e, p, q, n, n'. repeat split; auto; lia.
  - apply Old. right. right. left. destruct D as [m q n n' M A U Ne|l a z e p n P L M U|m r0 q q' q0 P M B Ne|m r0 q q' P M O|m r0 q P M].
    + exact (DA_other _ _ _ _ _ (Md _ _ M) (Ak _ _ A) (Us _ _ U) Ne).
    + exact (DA_none _ _ _ _ _ _ _ (Pt _ _ _ _ P) L (Mu _ M) (Us _ _ U)).
    + exact (DA_passed _ _ _ _ _ _ (Ps _ _ _ P) (Md _ _ M) (Bh _ _ B) Ne).
    + exact (DA_own _ _ _ _ _ (Ps _ _ _ P) (Md _ _ M) (Oa _ O)).
    + exact (DA_passed_none _ _ _ _ (Ps _ _ _ P) (Mu _ M)).
  - destruct D as (m & x & y & A & A' & Ne). inversion A as [d A0| |]; subst. inversion A' as [d A1| |a z f Q]; subst; [apply Old; right; right; right; exists m, x, y; auto|].
    apply then_out in A0 as (g & l & s & I & [= ->] & ->). destruct (Pl _ _ _ Q) as [Lz Lw]. pose proof (some_g _ _ _ I) as Sg. destruct (Bool.bool_dec l f) as [<-|N].
    + destruct l; [|now destruct Ne]. destruct s; [|now destruct Ne]. refine (Br_out _ (false, ri_at g) true false (PF_old _ _) (PF_over _ _ Q) ltac:(discriminate)). left. constructor; [reflexivity|]. exact (W_out_s _ _ _ I).
    + refine (Br_line _ _ _ (say_old _ _ _ I ltac:(lia)) (PF_part _ _ _ Q) _ (Df_last _ _ _)); [split; [reflexivity|cbn; lia]|exact N].
Qed.
Theorem part_exact : Breach Part_facts <-> Desync Part_deeds.
Proof. split; [exact part_breach|exact breach_part]. Qed.
(** A part that begins where a response does, reaches no further, and is as
    final, adds no desync. *)
Definition Right_parts : Prop := forall a z f, Part_ a z f -> exists g s, In (g, f, s) (gives_ t) /\ ri_at g = a /\ z <= stop g /\ (f = true -> s = false).
Theorem part_right : Right_parts -> (Desync Part_deeds <-> Desync D0).
Proof.
  intros Rp. split; [|exact lifted]. assert (Go : (exists a z f, Part_ a z f /\ ((exists a' z' e, D0 (Put false a' z' e) /\ (a' < a < z' \/ (a < a' < z /\ a' < z') \/ (e = Over /\ a' = a /\ a < z' < z))) \/ exists x, D0 (Then_ false (false, a) x) /\ x <> then_part f)) -> False).
  { intros (a & z & f & P & H). destruct (Rp _ _ _ P) as (g & s & I & E & Le & Sw). destruct (Pl _ _ _ P) as [Lz Lw]. pose proof (some_g _ _ _ I) as Sg. destruct H as [(a' & z' & e & Q & M)|(x & Q & Ne)].
    - apply put_down in Q as (g' & l' & s' & I' & E' & Le' & _ & _ & W). pose proof (some_g _ _ _ I') as Sg'.
      assert (Eg : g = g') by (apply (sh_same _ S _ _ (Nat.max a a') (gives_in _ _ _ _ I) (gives_in _ _ _ _ I')); lia). subst g'. destruct M as [M|[M|(Eo & _ & M)]]; [lia|lia|destruct (W Eo); lia].
    - apply then_out in Q as (g' & l' & s' & I' & [= E'] & ->). assert (Q : (g', l', s') = (g, f, s)) by (apply (sh_give _ S _ _ I' I); cbn; congruence). injection Q as -> -> ->. apply Ne. destruct f; [rewrite (Sw eq_refl)|]; reflexivity. }
  assert (Pt : forall l a z e, Part_deeds (Put l a z e) -> D0 (Put l a z e)) by (intros l a z e H; now inversion H). assert (Gt : forall l a z, Part_deeds (Got l a z true) -> D0 (Got l a z true)) by (intros l a z H; now inversion H).
  intros [D|[D|[D|D]]].
  - left. destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; apply Pt in P.
    + inversion G as [d G0|a0 z0 f Q|]; subst; [exact (DM_inside _ _ _ _ _ _ _ _ P G0 M)|]. destruct Go. exists a', z', f. split; [exact Q|]. left. exists a, z, e. auto.
    + inversion G as [d G0|a0 z0 f Q|]; subst; [exact (DM_across _ _ _ _ _ _ _ _ P G0 M1 M2)|]. destruct Go. exists a', z', f. split; [exact Q|]. left. exists a, z, e. auto.
    + exact (DM_short _ _ _ _ _ _ P (Gt _ _ _ G) M).
    + inversion G as [d G0|a0 z0 f Q|]; subst; [exact (DM_long _ _ _ _ _ _ P G0 M)|]. destruct Go. exists a, z', f. split; [exact Q|]. left. exists a, z, Over. auto 6.
    + exact (DM_cut _ _ _ _ _ P (Gt _ _ _ G) M).
  - right. left. destruct D as (l & a & z & e & p & q & n & n' & P & L & M & A & U & Ne). inversion M; subst. inversion A; subst. inversion U; subst. exists l, a, z, e, p, q, n, n'. auto 8.
  - right. right. left. destruct D as [m q n n' M A U Ne|l a z e p n P L M U|m r0 q q' q0 P M B Ne|m r0 q q' P M O|m r0 q P M].
    + inversion M; subst. inversion A; subst. inversion U; subst. eapply DA_other; eauto.
    + inversion M; subst. inversion U; subst. eapply DA_none; eauto.
    + inversion M; subst. inversion P; subst. inversion B; subst. eapply DA_passed; eauto.
    + inversion M; subst. inversion P; subst. inversion O; subst. eapply DA_own; eauto.
    + inversion M; subst. inversion P; subst. eapply DA_passed_none; eauto.
  - right. right. right. destruct D as (m & x & y & A & A' & Ne). inversion A as [d A0| |]; subst. inversion A' as [d A1| |a z f Q]; subst; [exists m, x, y; auto|]. destruct Go. exists a, z, f. split; [exact Q|]. right. exists x. auto.
Qed.
End Conn.

(** ** The execution *)
Inductive tev := PEv (e : rev1) | PPart (a z : nat) (fin : bool).
Definition uses (e : rev1) : bool := match e with RTake _ _ => true | _ => false end.
(** What there is but for the parts and the uses: an execution of [RRun]. *)
Definition bare1 (e : tev) : list rev1 := match e with PEv e => if uses e then [] else [e] | PPart _ _ _ => [] end.
Definition bare (t : list tev) : list rev1 := flat_map bare1 t.
Definition pconn (t : list tev) : list xev := conn (bare t).
Definition In_part (t : list tev) (a z : nat) (f : bool) : Prop := In (PPart a z f) t.
Definition Ptakes (t : list tev) (p n : nat) : Prop := In (PEv (RTake p n)) t.
Lemma bare_app a b : bare (a ++ b) = bare a ++ bare b. Proof. apply flat_map_app. Qed.
Lemma pconn_app a b : pconn (a ++ b) = pconn a ++ pconn b. Proof. unfold pconn. now rewrite bare_app, conn_app. Qed.
Section Exec.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Definition Has_it (t : list tev) (p : nat) : Prop := (exists i, Filed_as (pconn t) p i) \/ exists a z f, In_part t a z f /\ a <= p < z.
Inductive PRun : list tev -> cconn * sconn -> Prop :=
| PR_here : PRun [] jfresh
| PR_old t b e b' : PRun t b -> uses e = false -> RRun r cc sc (bare t ++ [e]) b' -> PRun (t ++ [PEv e]) b'
| PR_take t b p n : PRun t b -> Has_it t p -> Begun1 n (pconn t) -> PRun (t ++ [PEv (RTake p n)]) b
| PR_part t b a z f : PRun t b -> a = kpos (fst b) -> a < z <= len (c_all (fst b)) -> PRun (t ++ [PPart a z f]) b.
Theorem prun_bare t b : PRun t b -> RRun r cc sc (bare t) b.
Proof. induction 1 as [|t b e b' R IH U S|t b p n R IH H B|t b a z f R IH A L]; [constructor| | |]; rewrite bare_app; cbn [bare flat_map bare1 app uses]; rewrite ?U, ?app_nil_r; auto. Qed.
Lemma prun_x t b : PRun t b -> QARead.Run r cc sc (pconn t) b.
Proof. intros R. exact (rrun_x _ _ _ _ _ (prun_bare _ _ R)). Qed.
Lemma prun_front t e b : PRun (t ++ [e]) b -> exists b', PRun t b'.
Proof. intros R. inversion R as [E|t0 b0 e0 b' R0 _ _ E|t0 b0 p n R0 _ _ E|t0 b0 a z f R0 _ _ E]; [destruct t; discriminate E|..]; apply app_inj_tail in E as [-> _]; eauto. Qed.
Lemma prun_fronts t t' : forall b, PRun (t ++ t') b -> exists b', PRun t b'.
Proof. induction t' as [|e t' IH] using rev_ind; intros b R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (prun_front _ _ _ R) as (b' & R'). exact (IH _ R'). Qed.
Lemma parts_there t b : PRun t b -> forall a z f, In_part t a z f -> a < z <= len (ins ToClient (pconn t)).
Proof.
  intros R. induction R as [|t b e b' R IH U S|t b p n R IH H B|t b a0 z0 f0 R IH A L]; intros a z f I; [destruct I| | |]; rewrite pconn_app; unfold ins; rewrite flat_map_app, length_app; apply in_app_or in I as [I|[I|[]]]; try discriminate I; try (specialize (IH _ _ _ I); unfold ins in IH; lia).
  injection I as <- <- <-. pose proof (QAKeep.state_ins _ _ _ ToClient _ _ (prun_x _ _ R)) as E. cbn in E. unfold ins in E. rewrite E in L. lia.
Qed.
Lemma came_wrote t b p : PRun t b -> p < len (ins ToClient (pconn t)) -> p < wrote_ (pconn t).
Proof. intros R L. pose proof (prun_bare _ _ R) as Rb. unfold pconn in *. rewrite <- (labels_len _ _ _ _ _ Rb). exact (came1 _ _ _ _ _ _ Rb L). Qed.
Lemma parts_low t b : PRun t b -> forall a z f, In_part t a z f -> a < z <= wrote_ (pconn t).
Proof. intros R a z f I. pose proof (parts_there _ _ R _ _ _ I) as [L Le]. split; [exact L|]. pose proof (came_wrote _ _ (z - 1) R ltac:(lia)). lia. Qed.
Lemma has_more t t' p : Has_it t p -> Has_it (t ++ t') p.
Proof.
  intros [(i & a & z & f & s & I & L)|(a & z & f & I & L)]; [left; exists i, a, z, f, s; split; [|exact L]; rewrite pconn_app; unfold files_; rewrite flat_map_app; apply in_or_app; now left|right; exists a, z, f; split; [apply in_or_app; now left|exact L]].
Qed.
Lemma ptakes_ok t b p n : PRun t b -> Ptakes t p n -> Has_it t p /\ Begun1 n (pconn t).
Proof.
  intros R. induction R as [|t b e b' R IH U S|t b p' n' R IH H B|t b a z f R IH A L]; intros I; [destruct I| | |]; apply in_app_or in I as [I|[I|[]]]; try discriminate I; try (destruct (IH I) as [X Y]; split; [now apply has_more|rewrite pconn_app; now apply begun1_more]).
  - injection I as ->. discriminate U.
  - injection I as -> ->. split; [now apply has_more|rewrite pconn_app; now apply begun1_more].
Qed.

(** *** Without the uses, and with none in part *)
Definition idle (w : list rev1) : list rev1 := filter (fun e => negb (uses e)) w.
Lemma idle_app a b : idle (a ++ b) = idle a ++ idle b. Proof. apply filter_app. Qed.
Lemma idle_same w : conn (idle w) = conn w /\ labels (idle w) = labels w /\ makes (idle w) = makes w.
Proof. induction w as [|e w (A & B & C)]; [auto|]. destruct e; cbn; unfold conn, labels, makes, idle in *; cbn; rewrite ?A, ?B, ?C; auto. Qed.
Lemma idle_run t b : RRun r cc sc t b -> RRun r cc sc (idle t) b.
Proof.
  induction 1 as [|t b src R IH B|t b v ks b' R IH S L F|t b e b' R IH S W|t b p n R IH H B]; [constructor| | | |]; rewrite idle_app; cbn [idle filter uses negb]; destruct (idle_same t) as (Ec & _ & Em).
  - constructor; [exact IH|rewrite Ec; exact B].
  - apply (RR_write _ _ _ _ b); auto. rewrite Em. exact F.
  - exact (RR_of _ _ _ _ _ _ _ IH S W).
  - now rewrite app_nil_r.
Qed.
Lemma bare_idle t : idle (bare t) = bare t.
Proof. induction t as [|e t IH]; [reflexivity|]. change (bare (e :: t)) with (bare1 e ++ bare t). rewrite idle_app, IH. f_equal. destruct e as [e|]; [|reflexivity]. unfold bare1. destruct (uses e) eqn:U; [reflexivity|]. cbn. now rewrite U. Qed.
Lemma bare_old w : bare (map PEv w) = idle w.
Proof. induction w as [|e w IH]; [reflexivity|]. change (bare (map PEv (e :: w))) with (bare1 (PEv e) ++ bare (map PEv w)). rewrite IH. unfold bare1, idle. cbn. now destruct (uses e). Qed.
Lemma old_run t b : RRun r cc sc t b -> PRun (map PEv t) b.
Proof.
  intros R. induction R as [|t b src R IH B|t b v ks b' R IH S L F|t b e b' R IH S W|t b p n R IH H B]; [constructor| | | |]; rewrite map_app; cbn [map].
  1-3: apply (PR_old _ b); [exact IH|reflexivity|]; rewrite bare_old; destruct (idle_same t) as (Ec & _ & Em).
  - constructor; [now apply idle_run|rewrite Ec; exact B].
  - apply (RR_write _ _ _ _ b); auto; [now apply idle_run|]. rewrite Em. exact F.
  - exact (RR_of _ _ _ _ _ _ _ (idle_run _ _ R) S W).
  - constructor; [exact IH|left|]; unfold pconn; rewrite bare_old, (proj1 (idle_same t)); assumption.
Qed.
Lemma idle_twice w : idle (idle w) = idle w.
Proof. unfold idle. induction w as [|e w IH]; [reflexivity|]. cbn. destruct (uses e) eqn:U; cbn; [exact IH|]. rewrite U. cbn. now rewrite IH. Qed.
Lemma go_on t b w : PRun t b -> forall b', RRun r cc sc (bare t ++ idle w) b' -> PRun (t ++ map PEv (idle w)) b'.
Proof.
  intros R. induction w as [|e w IH] using rev_ind; intros b' R'; [cbn; rewrite app_nil_r in *; rewrite <- (TRStand.run_det _ _ _ _ _ _ (rrun_x _ _ _ _ _ (prun_bare _ _ R)) (rrun_x _ _ _ _ _ R')); exact R|].
  rewrite idle_app in *. unfold idle at 2 in R'. unfold idle at 2. cbn [filter] in *. destruct (uses e) eqn:U; cbn [negb] in *; [rewrite app_nil_r in *; now apply IH|].
  rewrite app_assoc in R'. destruct (rrun_front1 _ _ _ _ _ _ R') as (b1 & R1). rewrite map_app, app_assoc. apply (PR_old _ b1); [now apply IH|exact U|]. rewrite bare_app, bare_old. rewrite idle_twice. exact R'.
Qed.

(** ** The side of it *)
Hypothesis So : Solid r.
Definition part_facts (t : list tev) := Part_facts no_for no_none (pconn t) (Bound_in r cc sc (pconn t)) (In_part t).
Definition part_deeds (t : list tev) := Part_deeds no_for no_none (pconn t) (Bound_in r cc sc (pconn t)) (In_part t).
Definition part_side (t : list tev) : side bool unit := Side _ _ (part_facts t) (part_deeds t) (fun _ => Ptakes t) (Made_for (bare t)) (Made_none (bare t)) none3 none2.
Lemma prun_shape t b : PRun t b -> Shape (pconn t).
Proof. intros R. exact (run_shape _ _ _ _ _ So (prun_x _ _ R)). Qed.
Lemma part_breach_is t b : PRun t b -> (Breach (part_facts t) <-> Desync (part_deeds t)).
Proof. intros R. apply part_exact; [exact (prun_shape _ _ R)|apply (pledge_over _ _ _ So); exists b; exact (prun_x _ _ R)|exact (parts_low _ _ R)]. Qed.
Theorem part_core t b : PRun t b -> (Core (part_facts t) <-> ~ Desync (part_deeds t)).
Proof. intros R. rewrite <- (part_breach_is _ _ R). apply breach_free; [exact Nat.eq_dec|exact Bool.bool_dec]. Qed.
Lemma used_made t b p n : PRun t b -> Ptakes t p n -> exists k, Octet (bare t) p k.
Proof.
  intros R T. assert (L : p < wrote_ (pconn t)). { destruct (ptakes_ok _ _ _ _ R T) as [[(i & a & z & f & s & I & L)|(a & z & f & I & L)] _]; [destruct (h_file _ (prun_shape _ _ R) _ _ _ _ _ I)|destruct (parts_low _ _ R _ _ _ I)]; lia. }
  unfold Octet. destruct (nth_error (labels (bare t)) p) as [k|] eqn:N; [eauto|]. apply nth_error_None in N. rewrite (labels_len _ _ _ _ _ (prun_bare _ _ R)) in N. unfold pconn in L. lia.
Qed.
Lemma old_asked t q j : part_deeds t (Asked q j) <-> pledged_deeds r cc sc (pconn t) (Asked q j).
Proof. split; [intros H; now inversion H|apply PD_old]. Qed.
Lemma ruled_out t b p n n' : PRun t b -> Ptakes t p n -> Ptakes t p n' -> n <> n' -> Stray_on (part_side t).
Proof.
  intros R T T' N. destruct (used_made _ _ _ _ R T) as (k & O). destruct (octet_cause _ _ _ _ _ (prun_bare _ _ R) _ _ O) as [(j & q & F & A & _)|Z]; [|exists tt, p, n; split; [exact T|now left]].
  assert (A' : part_deeds t (Asked q j)) by (apply PD_old; left; exact A). destruct (Nat.eq_dec j n) as [->|X]; [exists tt, p, n'|exists tt, p, n]; (split; [assumption|right; exists q; eexists; repeat split; eauto]).
Qed.
Theorem part_fair t b : PRun t b -> Fair (part_side t).
Proof.
  intros R. pose proof (fair1p _ _ _ So _ _ (prun_bare _ _ R)) as F. change (pledge1 r cc sc (bare t)) with (Side _ _ (pledged_facts r cc sc (pconn t)) (pledged_deeds r cc sc (pconn t)) (fun _ => Takes (bare t)) (Made_for (bare t)) (Made_none (bare t)) none3 none2) in F.
  constructor; cbn [part_side s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f H. inversion H; subst; [exact (f_in _ F _ H0)|exact I|exact I].
  - intros d H. inversion H; subst; [exact (f_plain _ F _ H0)|exact I|exact I].
  - exact (part_core _ _ R).
  - intros x p q H. destruct (f_req _ F _ _ _ H) as (j & A & U & (d & D & Q) & W). exists j. split; [now apply old_asked|]. split; [intros n X; apply U; now apply old_asked|]. split; [exists d; split; [now apply PF_old|exact Q]|].
    intros d' n X Eq Z. inversion X as [f0 X0|a z f0 P|]; [subst f0; exact (W _ _ X0 Eq Z)|]. subst d'. discriminate Z.
  - intros ? ? ? ? [].
  - intros _ x p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right; exact (ruled_out _ _ _ _ _ R T T' N)].
  - intros _ x p n T. destruct (used_made _ _ _ _ R T) as (k & O). destruct x. destruct (octet_cause _ _ _ _ _ (prun_bare _ _ R) _ _ O) as [(j & q & X & _)|X]; eauto.
  - exact (f_for _ F).
  - exact (f_not _ F).
  - intros q q' j A A'. apply old_asked in A, A'. exact (f_place _ F _ _ _ A A').
  - intros q i j A A'. apply old_asked in A, A'. exact (f_owner _ F _ _ _ A A').
  - intros q j c A H Eq Sc. apply old_asked in A. inversion H as [f0 H0|a z f0 P|]; [subst f0; exact (f_last _ F _ _ _ A H0 Eq Sc)|]. subst c. subst q. apply asked1 in A as (y & _ & Y). discriminate Y.
Qed.

(** ** A kind of connection *)
Definition engine_part : engine := Engine tev bool unit (fun t => exists b, PRun t b) (fun _ => True) part_side (fun t _ p => p < len (ins ToClient (pconn t))) xev pconn (fun c => exists b, QARead.Run r cc sc c b).
Lemma facts_more t t' f : part_facts t f -> part_facts (t ++ t') f.
Proof. intros H. inversion H as [f0 H0|a z f0 P|a z P]; subst; [apply PF_old; rewrite pconn_app; exact (wire1_more _ _ _ _ _ _ H0)|apply PF_part; apply in_or_app; now left|eapply PF_over; apply in_or_app; left; exact P]. Qed.
Theorem part_grows t t' : Grows (part_side t) (part_side (t ++ t')).
Proof.
  pose proof (grows1 r cc sc (bare t) (bare t')) as G. rewrite <- bare_app in G. constructor; cbn [part_side s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - apply facts_more.
  - intros q j H. apply old_asked in H. apply old_asked. exact (gr_asked _ _ G _ _ H).
  - intros _ p n T. apply in_or_app. now left.
  - exact (gr_for _ _ G).
  - exact (gr_none _ _ G).
  - intros _ p n [].
  - intros _ p [].
Qed.
Theorem part_lawful : Lawful engine_part.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine_part].
  - exists jfresh. constructor.
  - intros j (q & H). apply old_asked, asked1 in H as (y & N & _). destruct j; discriminate N.
  - intros x p [(q & k & j & y & O & _)|(k & O & _)]; unfold Octet in O; destruct p; discriminate O.
  - intros t t' (b & R). exact (prun_fronts _ _ _ R).
  - auto.
  - intros t (b & R) _. exact (part_fair _ _ R).
  - intros t t' _. apply part_grows.
  - intros t j _. unfold Is_asked. destruct (nth_error (begun (pconn t)) j) as [y|] eqn:N; [left; eexists; apply old_asked, asked1; eauto|right]. intros (q & H). apply old_asked, asked1 in H as (y & N' & _). congruence.
  - intros t x p (b & R). change (Is_made (part_side t) x p) with (Is_made (pledge1 r cc sc (bare t)) x p). rewrite (made1 _ _ _ _ _ _ _ (prun_bare _ _ R)). destruct (Nat.lt_ge_cases p (len (labels (bare t)))); [now left|right; lia].
  - intros t x p (b & R) _ _ C. change (Is_made (part_side t) x p) with (Is_made (pledge1 r cc sc (bare t)) x p). apply (made1 _ _ _ _ _ _ _ (prun_bare _ _ R)). exact (came1 _ _ _ _ _ _ (prun_bare _ _ R) C).
  - intros t t' _ p _ L. rewrite pconn_app. unfold ins in *. rewrite flat_map_app, length_app. lia.
  - intros t t' (b' & R') _ D. destruct (prun_fronts _ _ _ R') as (b & R). apply (part_breach_is _ _ R'). apply (part_breach_is _ _ R) in D. exact (breach_more _ _ (facts_more t t') D).
  - intros t (b & R). exists b. exact (prun_x _ _ R).
  - reflexivity.
  - intros t e (b & R) Rb. destruct (g_follow _ (lawful1 r cc sc So) (bare t) e (ex_intro _ b (prun_bare _ _ R)) Rb) as (w & (b' & R') & E).
    cbn [g_ev g_conn engine1] in *. exists (map PEv (idle w)). apply idle_run in R'. rewrite idle_app, bare_idle in R'. split; [exists b'; exact (go_on _ _ _ R _ R')|].
    rewrite conn_app in E. apply app_inv_head in E. rewrite pconn_app. f_equal. unfold pconn. now rewrite bare_old, idle_twice, (proj1 (idle_same w)).
Qed.

(** ** Where nothing was read in part *)
Definition Unparted (t : list tev) : Prop := forall a z f, ~ In_part t a z f.
Definition olds (t : list tev) : list rev1 := flat_map (fun e => match e with PEv e => [e] | PPart _ _ _ => [] end) t.
Lemma olds_map t : Unparted t -> map PEv (olds t) = t.
Proof. induction t as [|[e|a z f] t IH]; intros N; [reflexivity| |destruct (N a z f); now left]. cbn. f_equal. apply IH. intros a z f I. exact (N a z f (or_intror I)). Qed.
Theorem part_none t b : Unparted t -> (PRun t b <-> RRun r cc sc (olds t) b) /\ map PEv (olds t) = t.
Proof.
  intros N. split; [|now apply olds_map]. split; [|intros R; rewrite <- (olds_map _ N); now apply old_run].
  intros R. induction R as [|t b e b' R IH U S|t b p n R IH H B|t b a z f R IH A L]; [constructor| | |destruct (N a z f); apply in_or_app; right; now left].
  all: assert (N' : Unparted t) by (intros a z f I; apply (N a z f); apply in_or_app; now left); specialize (IH N'); assert (Eb : bare t = idle (olds t)) by (rewrite <- bare_old; now rewrite (olds_map _ N')).
  all: unfold olds; rewrite flat_map_app; cbn [flat_map app]; fold (olds t); destruct (idle_same (olds t)) as (Ec & El & Em).
  - rewrite Eb in S. inversion S as [E|t0 b0 src R0 B E|t0 b0 v ks b1 R0 S0 L F E|t0 b0 e0 b1 R0 S0 W E|t0 b0 p n R0 H B E]; [destruct (idle (olds t)); discriminate E|..]; apply app_inj_tail in E as [-> <-]; try discriminate U;
      pose proof (rrun_x _ _ _ _ _ R0) as Q; rewrite Ec in Q; pose proof (TRStand.run_det _ _ _ _ _ _ Q (rrun_x _ _ _ _ _ IH)) as Eb0; rewrite Eb0 in *.
    + constructor; [exact IH|rewrite <- Ec; exact B].
    + apply (RR_write _ _ _ _ b); auto. rewrite <- Em. exact F.
    + exact (RR_of _ _ _ _ _ _ _ IH S0 W).
  - assert (Ep : pconn t = conn (olds t)) by (unfold pconn; now rewrite Eb). rewrite Ep in *. constructor; [exact IH| |exact B]. destruct H as [H|(a & z & f & I & _)]; [now rewrite Ep in H|destruct (N' _ _ _ I)].
Qed.
(** For [t] of [RRun]: the same facts, deeds, uses and sources. *)
Theorem none_part t : let s := part_side (map PEv t) in let s' := pledge1 r cc sc t in
  (forall f, s_facts s f <-> s_facts s' f) /\ (forall d, s_deeds s d <-> s_deeds s' d) /\ (forall x p n, s_takes s x p n <-> s_takes s' x p n) /\ (forall x p q, s_for s x p q <-> s_for s' x p q) /\ (forall x p, s_none s x p <-> s_none s' x p) /\
  (forall l p n, s_took s l p n <-> s_took s' l p n) /\ forall l p, s_unsent s l p <-> s_unsent s' l p.
Proof.
  cbn zeta. destruct (idle_same t) as (Ec & El & Em). assert (Np : forall a z f, ~ In_part (map PEv t) a z f) by (intros a z f I; apply in_map_iff in I as (e & E & _); discriminate E).
  cbn [part_side pledge1 s_facts s_deeds s_takes s_for s_none s_took s_unsent]. unfold part_facts, part_deeds, pconn, Made_for, Made_none, Octet, Right. rewrite bare_old, Ec, El, Em.
  split; [intros f; split; [intros H; inversion H; subst; [assumption|destruct (Np _ _ _ H0)..]|apply PF_old]|]. split; [intros d; split; [intros H; inversion H; subst; [assumption|destruct (Np _ _ _ H0)..]|apply PD_old]|].
  split; [|repeat split; auto]. intros _ p n. unfold Ptakes, Takes. rewrite in_map_iff. split; [intros (e & [= ->] & I); exact I|intros I; eauto].
Qed.
Corollary none_verdict t : (Desync_on (part_side (map PEv t)) <-> Desync_on (pledge1 r cc sc t)) /\ (Core (part_facts (map PEv t)) <-> Core (pledged_facts r cc sc (conn t))).
Proof.
  destruct (none_part t) as (F & D & T & Fo & N & To & U). split; [|split; apply core_less; intros f; apply F].
  assert (Go : forall s s' : side bool unit, (forall d, s_deeds s d -> s_deeds s' d) -> (forall x p n, s_takes s x p n -> s_takes s' x p n) -> (forall x p q, s_for s x p q -> s_for s' x p q) -> (forall x p, s_none s x p -> s_none s' x p) -> (forall l p n, s_took s l p n -> s_took s' l p n) -> (forall l p, s_unsent s l p -> s_unsent s' l p) -> Desync_on s -> Desync_on s').
  { intros s s' Hd Ht Hf Hn Hk Hu. unfold Desync_on, Spot_desync. rewrite !desync_u_is. intros [X|(l & p & n & A & B)]; [left|right; exists l, p, n; destruct l; cbn in *; auto]. refine (desync_more _ _ _ X). intros d H. destruct H as [e H|x p H|x p n H|x p q H|x p H]; [apply A_wire|apply A_octet; destruct H as [[q H]|H]; [left; exists q|right]|apply A_take|apply A_for|apply A_none]; auto. }
  split; apply Go; intros *; first [apply D|apply T|apply Fo|apply N|apply To|apply U].
Qed.
End Exec.
