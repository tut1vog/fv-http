(** * IV556, IV557: the same observation, for SD-II-R-III

    [RHop3] adds to [RHop2]: requests that the proxy sent of its own ([fo]),
    answers of its own ([fl]), and two claims of completeness ([fqc],
    [frc]).

    - [Lifts e2 e3]: [e3] has the observation [e2] of [HapReqC] and any of
      these;
    - [lift_values], [lift_forwarding] (IV556): in an execution of the model
      the value clause of [Cons3] holds, and the claim [fqc = true] is
      well-formed, with [fo = []];
    - [lift_iff]: what [Cons3] still asks is of the responses, and the two
      begun reads;
    - [cuts] (IV557): writers and forwarding record of one execution, cut at
      [j] and [j'].  The value clause holds at every pair of cuts: it judges
      only values that are known.  The claim [fqc = true] with [fo = []] is
      well-formed if and only if [j <= j'].  So a record that is behind the
      writes is [Ill3], and one that is ahead of them is not noticed in
      [RHop3].

    That [fqc] may be set, and [fo] left empty, rests on IV-O390: every
    message on the connection to the server is one that a stream attached.

    No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec.
From FvHttp Require Import RHccI RHop2.
From FvHttp Require RHop3.
From HapFV Require HapOct HapInc HapDemux HapDemuxSem.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From IVLife Require Import HapForward HapMany HapSafe HapOrigin HapFwdRec HapFwdObs HapFwdC ReqProj.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module R3 := RHop3.

Section LIFT.
Context {V : Type} (ok1 ok2 fwdok : V -> V -> Prop).
Record Lifts (e2 : @hop2 V) (e3 : @R3.hop3 V) : Prop := mkLifts {
  lf_clients : map fst (R3.cs e3) = cs e2;
  lf_up : R3.up e3 = up e2;
  lf_fwd : R3.fq e3 = fq e2 }.
Variables (e2 : @hop2 V) (e3 : @R3.hop3 V).
Hypothesis L : Lifts e2 e3.
Lemma lift_client c o xs : nth_error (R3.cs e3) c = Some (o, xs) -> nth_error (cs e2) c = Some o.
Proof. intros E. rewrite <- (lf_clients _ _ L), nth_error_map, E. reflexivity. Qed.
Lemma lift_pval k : R3.pval e3 k = pval e2 k.
Proof. unfold R3.pval, pval, R3.wof, wof. rewrite (lf_up _ _ L). reflexivity. Qed.

Definition Values3 (e : @R3.hop3 V) : Prop := forall c i k o xs v v', In ((c, i), k) (R3.fq e) -> nth_error (R3.cs e) c = Some (o, xs) ->
  option_map snd (nth_error (R3.wof o) i) = Some v -> R3.pval e k = Some v' -> fwdok v v'.
Definition Covers3 (e : @R3.hop3 V) : Prop := R3.fqc e = true -> forall k, k < length (R3.wof (R3.up e)) -> In k (R3.fo e) \/ exists a, In (a, k) (R3.fq e).
Theorem lift_values : Values fwdok e2 -> Values3 e3.
Proof.
  intros F c i k o xs v v' I N Ev Ek. rewrite (lf_fwd _ _ L) in I. destruct (F c i k I) as (w & w' & E1 & E2 & R). unfold cval in E1. rewrite (lift_client _ _ _ N) in E1.
  change (option_map snd (nth_error (wof o) i) = Some v) in Ev. rewrite lift_pval in Ek. rewrite E1 in Ev. injection Ev as <-. rewrite E2 in Ek. injection Ek as <-. exact R.
Qed.
Theorem lift_forwarding : Covered e2 -> Covers3 e3.
Proof. intros Cv _ k Lk. right. rewrite (lf_fwd _ _ L). apply Cv. rewrite <- (lf_up _ _ L). exact Lk. Qed.

(** [Cons3] with the forwarding given: the hops and the relayed responses. *)
Definition Relays3 (e : @R3.hop3 V) : Prop :=
  (forall a k, In (a, k) (R3.fr e) -> R3.fqc e = true -> In (a, k) (R3.fq e)) /\
  (forall c i k o xs, In ((c, i), k) (R3.fr e) -> nth_error (R3.cs e) c = Some (o, xs) -> length (inst_at (ig o) i) = length (recs_at (ic (R3.up e)) k)) /\
  (forall a k, In (a, k) (R3.fr e) -> ~ In a (R3.fl e)) /\
  (forall a k sp v, In (a, k) (R3.fr e) -> nth_error (R3.wof (R3.up e)) k = Some (sp, v) -> R3.Proc (R3.up e) k sp).
Theorem lift_iff : Values fwdok e2 -> (R3.Cons3 ok1 ok2 fwdok e3 <->
  (forall c o xs, nth_error (R3.cs e3) c = Some (o, xs) -> HCCIx ok1 o xs) /\ HCCIx ok2 (up e2) (R3.ux e3) /\ Relays3 e3).
Proof.
  intros F. pose proof (lift_values F) as Vs. unfold R3.Cons3, Relays3. rewrite (lf_up _ _ L). split; [tauto|]. intros (A & B & C1 & C2 & C3 & C4). exact (conj A (conj B (conj Vs (conj C1 (conj C2 (conj C3 C4)))))).
Qed.
(** And the requests of each hop are a part of it. *)
Theorem lift_requests : R3.Cons3 ok1 ok2 fwdok e3 -> (forall c o xs, nth_error (R3.cs e3) c = Some (o, xs) -> ReqHCCI ok1 o) /\ ReqHCCI ok2 (up e2).
Proof.
  intros (A & B & _). split; [intros c o xs N; exact (hcci_req ok1 o (R3.hccix_hcci ok1 o xs (A c o xs N)))|]. rewrite <- (lf_up _ _ L). exact (hcci_req ok2 _ (R3.hccix_hcci ok2 _ _ B)).
Qed.
End LIFT.

(** ** Writers and forwarding record, cut apart (IV557) *)
Section DOMAIN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Local Abbreviation Q := (HapDemuxSem.quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hc : (Z.of_nat cap <= 2147483647)%Z.
Variables (qs : list request) (B : HapOct.octs) (e : exec K) (us : list bytes).
Hypotheses (Pq : Forall Plain qs) (Lq : length qs = S (length (x_kept e))) (LB : length B <= cap) (St : x_start e = begin K Q false B) (G : HapDemux.d_stat K (snd (x_end e)) = HapDemux.DBlk).
Hypotheses (X : Exe K Q (HapDemuxSem.no_undo K) kf cap cap e) (W : Wrote K qs e us) (Fl : FlagsRead K qs e).
Variable s : xst.
Hypothesis R : Bound K e s.
Local Abbreviation all := (length (HapBack.b_log (x_back s))).

Theorem cuts j j' (o : @iobs request) xs w (u : @iobs request) ux fr fl frc : j <= all -> j' <= all -> iw o = Some (client_w qs ++ w) -> iw u = Some (firstn j (up_w K e s)) ->
  let e3 := R3.Hop3 [(o, xs)] u ux (firstn j' (fwds 0 s)) [] fr fl true frc in Values3 FwdCorr e3 /\ (Covers3 e3 <-> j <= j').
Proof.
  intros Lj Lj' Ew Eu e3. set (e2 := Hop2 [o] u (firstn j (fwds 0 s)) []).
  assert (Sh : Shows K qs e s 0 j e2) by (split; [exists o, w; auto|exact Eu|reflexivity]).
  pose proof (req_fwdc K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W Fl s R 0 j e2 Sh Lj) as (Vs & _ & _).
  assert (Lu : length (R3.wof u) = j) by (exact (HapFwdC.up_length K cap qs B e Lq LB s R 0 j e2 Sh Lj)).
  assert (In' : forall a k m, In (a, k) (firstn m (fwds 0 s)) <-> k < m /\ fst a = 0 /\ nth_error (x_who s) k = Some (snd a)).
  { intros [a n] k m. unfold fwds. rewrite entries_firstn, entries_in, nth_error_firstn. cbn [fst snd]. destruct (Nat.ltb_spec k m); [tauto|]. split; [intros (_ & E); discriminate E|lia]. }
  split.
  - intros c i k o' xs' v v' I N Ev Ek. cbn [e3 R3.fq] in I. apply In' in I as (_ & Ec & Wk). cbn [fst snd] in Ec, Wk. subst c. cbn in N. injection N as <- <-.
    assert (Lk : k < j) by (rewrite <- Lu; unfold R3.pval in Ek; cbn [e3 R3.up] in Ek; apply nth_error_Some; intros Z; rewrite Z in Ek; discriminate Ek).
    destruct (Vs 0 i k (proj2 (In' (0, i) k j) (conj Lk (conj eq_refl Wk)))) as (v1 & v2 & E1 & E2 & Rv).
    change (cval e2 0 i = Some v) in Ev. change (pval e2 k = Some v') in Ek. rewrite E1 in Ev. injection Ev as <-. rewrite E2 in Ek. injection Ek as <-. exact Rv.
  - split.
    + intros Cv. destruct (Nat.le_gt_cases j j') as [Q1|Q1]; [exact Q1|exfalso]. destruct (Cv eq_refl j') as [[]|(a & I)]; [change (j' < length (R3.wof u)); lia|]. apply In' in I as (I & _). lia.
    + intros Ljj _ k Lk. right. change (k < length (R3.wof u)) in Lk. destruct (nth_error (x_who s) k) as [n|] eqn:E.
      * exists (0, n). apply In'. cbn [fst snd]. split; [lia|auto].
      * exfalso. apply nth_error_None in E. pose proof (Forall2_length (proj2 R)) as E2. rewrite Lu in Lk. apply (Nat.lt_irrefl k). eapply Nat.lt_le_trans; [exact Lk|]. eapply Nat.le_trans; [exact Lj|]. rewrite <- E2. exact E.
Qed.
End DOMAIN.
