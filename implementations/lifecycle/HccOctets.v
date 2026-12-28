(** * IV843, IV845, IV847, IV849: the octets of a body between the three
      programs, at a moment of a run

    The runs are those of [HccEarly.egrun].  A place [p] is counted in octets
    of the connection from HAProxy to nginx.  Of the octet there a state says
    one of these:

    - it did not arrive at nginx: [NotCome].  It may be on its way, or
      HAProxy did not write it, or has not got it;
    - it arrived, and nginx has not read it: [Unread];
    - nginx has read it into a buffer of a request object, and has taken it for
      no request: [Held];
    - the lingering close has read and dropped it: [Lost];
    - it was taken for request [n], and processed or discarded: [Took].

    [where_is]: for each octet of the body at hand from the reader on it is
    one, and only one, of the first four, and never [Took].  [taken_was]: in
    front of the reader, and for the body of each finished request, it is
    [Took], for this request alone.

    [closed_run]: when nginx has closed the connection, nothing more is read,
    dropped or taken, and what was held stays so, whatever still arrives.  So of a body that was not
    at its end then, the octets from the reader on are neither processed nor
    discarded in any later state of the run.  They are not said to be dropped,
    and which of them came is a fact of its own.

    [lost_came] (IV845): an octet that the lingering close dropped is one that
    HAProxy had written, at that very place.

    What this rests on (IV849).  All is stated for [egrun], which has IV-O419
    and IV-O420b in it ([Xrun true]).  [where_is] and [taken_was] need both:
    by them no connection goes on with a body that is not at its end
    ([NgxFate.fields]).  The proof of [closed_run] uses neither.  That of
    [lost_came] gets the order of the octets from [HccEarly.early_order],
    whose proof uses both, but for the log of the requests only.  No proof
    uses IV-O420a: that no octet comes after a terminal [recv] is why the
    model has no such step, and not a fact about what nginx did.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace NgxOctets.
From IVLife Require Import HapFeed HapFeedOut HapFeedSrc HccFeed HccLate HccEarly.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section RUN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop) (Expects : cst -> Prop) (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Local Abbreviation Step := (egstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Local Abbreviation Xstep := (xstep Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Inductive later_on (e : est K) : est K -> Prop :=
| LO0 : later_on e e
| LOS e1 e2 : later_on e e1 -> Step e1 e2 -> later_on e e2.

(** ** The lingering close reads what came *)
Theorem reads_came e : Run e -> (read_to (h_n K e) <= Z.of_nat (length (h_r K e)))%Z /\ exists z, enc (h_r K e) = j_got (x_j (h_n K e)) ++ z.
Proof.
  induction 1 as [|e e' R (I1 & I2) S]; [split; [cbn; lia|exists []; reflexivity]|]. destruct S; cbn [h_r h_n] in *; auto.
  split; [rewrite length_app; lia|]. destruct I2 as (z & E). exists (z ++ enc x). unfold ReqLineStep.zs in *. rewrite map_app, E, <- app_assoc. reflexivity.
Qed.
Theorem lost_came e p : Run e -> Lost (x_f (h_n K e)) p -> exists b, (0 <= p)%Z /\ nth_error (h_r K e) (Z.to_nat p) = Some b /\ nth_error (sent_of K (h_s K e)) (Z.to_nat p) = Some b.
Proof.
  intros R L. destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as ([_ _ _ (y & Ey) _ _] & X). destruct (reads_came e R) as (Le & _). apply (lost_where _ _ _ _ _ _ _ _ _ _ _ _ _ p X) in L. cbn [gof g_r g_s] in Ey.
  destruct (nth_error (h_r K e) (Z.to_nat p)) as [b|] eqn:E; [|apply nth_error_None in E; lia]. exists b. split; [lia|]. split; [reflexivity|]. rewrite Ey, nth_error_app1 by (apply nth_error_Some; congruence). exact E.
Qed.

(** ** Where an octet is *)
Local Abbreviation Took := (Took K0).
Local Abbreviation base := (base K0).
Definition NotCome (e : est K) (p : Z) : Prop := (Z.of_nat (length (h_r K e)) <= p)%Z.
Definition Unread (e : est K) (p : Z) : Prop := (read_to (h_n K e) <= p < Z.of_nat (length (h_r K e)))%Z.
Definition Held (e : est K) (p : Z) : Prop := (p < Z.of_nat (length (j_got (x_j (h_n K e)))))%Z /\ forall h n, ~ Took (h_n K e) h n p.
Definition one_of4 (P1 P2 P3 P4 : Prop) : Prop := (P1 /\ ~ P2 /\ ~ P3 /\ ~ P4) \/ (~ P1 /\ P2 /\ ~ P3 /\ ~ P4) \/ (~ P1 /\ ~ P2 /\ P3 /\ ~ P4) \/ (~ P1 /\ ~ P2 /\ ~ P3 /\ P4).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Theorem where_is e o p : Run e -> j_cur (x_j (h_n K e)) = Some o -> o_hand o = true -> o_left o = true -> (base (o_tb o) (o_beg o) + stands (o_req o) <= p)%Z ->
  (forall h n, ~ Took (h_n K e) h n p) /\ one_of4 (NotCome e p) (Unread e p) (Held e p) (Lost (x_f (h_n K e)) p).
Proof.
  intros R Eo Oh Lo Le. destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (_ & X). pose proof (rest_untaken V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf _ o p X Eo Oh Lo Le) as N. split; [exact N|].
  destruct (reads_came e R) as (L1 & _). pose proof (lost_where _ _ _ _ _ _ _ _ _ _ _ _ _ p X) as W. pose proof (ltile_le _ _ _ (proj2 (lost_tiles _ _ _ _ _ _ _ _ _ _ _ _ _ X))) as L2. unfold one_of4, NotCome, Unread, Held.
  destruct (Z.lt_ge_cases p (Z.of_nat (length (j_got (x_j (h_n K e)))))) as [A|A]; [right; right; left; rewrite W; repeat split; try exact N; lia|].
  destruct (Z.lt_ge_cases p (read_to (h_n K e))) as [A2|A2]; [right; right; right; rewrite W; repeat split; lia|].
  destruct (Z.lt_ge_cases p (Z.of_nat (length (h_r K e)))) as [A3|A3]; [right; left|left]; rewrite W; repeat split; lia.
Qed.
(** The octets in front of the reader, and those of finished requests. *)
Theorem taken_was e : Run e ->
  (forall n l, nth_error (j_lives (x_j (h_n K e))) n = Some l -> exists h, forall q, (stands (l_at l) <= q < body_end (l_at l))%Z -> let p := (base (l_tb l) (l_beg l) + q)%Z in Took (h_n K e) h n p /\ ~ Lost (x_f (h_n K e)) p /\ forall h' n', Took (h_n K e) h' n' p -> n' = n /\ h' = h) /\
  (forall o, j_cur (x_j (h_n K e)) = Some o -> o_hand o = true -> o_left o = true -> exists s0, o_at o = Some s0 /\ forall q, (stands s0 <= q < stands (o_req o))%Z ->
    let p := (base (o_tb o) (o_beg o) + q)%Z in let n := length (j_lives (x_j (h_n K e))) in Took (h_n K e) (kind (x_k (h_n K e))) n p /\ ~ Lost (x_f (h_n K e)) p /\ forall h' n', Took (h_n K e) h' n' p -> n' = n /\ h' = kind (x_k (h_n K e))).
Proof.
  intros R. destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (_ & X).
  assert (G : forall h n p, Took (h_n K e) h n p -> Took (h_n K e) h n p /\ ~ Lost (x_f (h_n K e)) p /\ forall h' n', Took (h_n K e) h' n' p -> n' = n /\ h' = h).
  { intros h n p T. split; [exact T|]. split; [exact (apart V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf _ _ _ _ X T)|]. intros h' n' T'. exact (took_once V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf _ _ _ _ _ _ X T' T). }
  split.
  - intros n l El. destruct (fate_past _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ n l X El) as (h & _ & F & _). exists h. intros q Q p. apply G. exists (l_beg l), (l_tb l). split; [left; eauto|]. replace (p - base (l_tb l) (l_beg l))%Z with q by (unfold p; lia). exact (F q Q).
  - intros o Eo Oh Lo. destruct (fate_open _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ o X Eo Oh Lo) as (s0 & Ea & _ & _ & F & _). exists s0. split; [exact Ea|]. intros q Q p n. apply G. exists (o_beg o), (o_tb o). split; [right; split; [reflexivity|]; exists o; auto|].
    replace (p - base (o_tb o) (o_beg o))%Z with q by (unfold p; lia). exact (F q Q).
Qed.

(** ** After the close *)
Lemma shut_reads x x' : Xstep x x' -> j_over (x_j x) = true -> losts (x_f x') = losts (x_f x).
Proof.
  intros S O. destruct S; unfold x_j in *; cbn [x_i x_f] in *; try reflexivity; try (match goal with H : i1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => pose proof (one_over _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) end; congruence); try congruence.
  cbn [i_j j_over] in O. discriminate O.
Qed.
Theorem closed_run e e' : later_on e e' -> j_over (x_j (h_n K e)) = true -> x_j (h_n K e') = x_j (h_n K e) /\ read_to (h_n K e') = read_to (h_n K e) /\
  (forall h n p, Took (h_n K e') h n p <-> Took (h_n K e) h n p) /\ (forall p, Lost (x_f (h_n K e')) p <-> Lost (x_f (h_n K e)) p) /\ (forall p, Held e' p <-> Held e p) /\ (forall p, NotCome e' p -> NotCome e p).
Proof.
  intros L O. assert (G : x_j (h_n K e') = x_j (h_n K e) /\ losts (x_f (h_n K e')) = losts (x_f (h_n K e)) /\ (forall n, tooks n (x_f (h_n K e')) = tooks n (x_f (h_n K e))) /\ length (h_r K e) <= length (h_r K e')).
  { induction L as [|e1 e2 L (I1 & I2 & I3 & I4) S]; [auto|]. destruct S; cbn [h_n h_r] in *; auto; [rewrite length_app; repeat split; auto; lia|].
    rewrite <- I1 in O. destruct (shut_stays _ _ _ _ _ _ _ _ _ _ _ _ _ H O) as (A1 & A2). pose proof (shut_reads _ _ H O) as A3. split; [congruence|]. split; [congruence|]. split; [intros m; rewrite A2; apply I3|exact I4]. }
  destruct G as (G1 & G2 & G3 & G4).
  assert (Tk : forall h n p, Took (h_n K e') h n p <-> Took (h_n K e) h n p).
  { intros h n p. unfold NgxOctets.Took, Went. rewrite G1. split; intros (s & tb & Bn & a & b & I & Q); exists s, tb; (split; [exact Bn|]); exists a, b; (split; [|exact Q]); apply in_tooks; apply in_tooks in I; [rewrite <- G3|rewrite G3]; exact I. }
  split; [exact G1|]. split; [unfold read_to; rewrite G1, !lost_is, G2; reflexivity|]. split; [exact Tk|]. split; [|split].
  - intros p. unfold Lost. split; intros (a & b & I & Q); exists a, b; (split; [|exact Q]); apply in_losts; apply in_losts in I; congruence.
  - intros p. unfold Held. rewrite G1. split; intros (A & N); (split; [exact A|]); intros h n T; apply (N h n); apply Tk; exact T.
  - intros p. unfold NotCome. lia.
Qed.
End RUN.
