(** * SD-2.0-I: seven parts, none of them spare (SD2-02, SD2-04)

    For each part of [TRWhen.Sync2] there is an actual history in which it
    alone fails ([seven_independent]).  The other histories here tell the
    two cores apart ([own_core], [remade_apart], [unsaid_apart]), a
    response given twice from octets given twice ([twice_resubmitted],
    [stutter_apart], [turned_round_kept]), and show a response that nobody
    asked for ([unasked_kept]) and an interim answer told before the final
    one ([told_first_alone]).  They are constructed: no system is shown
    to reach them. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets HFXOctetsEx
  XOneView TREnd TREndEx TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJointEx TRSync TRSyncMake TRApart TRWhen TRFacts TRWhenEx TRCore.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation n5 := (len ta).

(** ** Seven parts, each wrong alone (SD2-04) *)
Inductive part := PBound | PAttr | POnce | PKind | PSwitch | PHop | PEnds.
Definition holds (p : part) (h : hist) : Prop := match p with
  | PBound => Boundary h | PAttr => Attribution h | POnce => OnceGiven h | PKind => KindTold h | PSwitch => forall c, ~ BadSwitch (wire c h) | PHop => HopLinked h | PEnds => EndGrounded h end.
Definition Alone (p : part) (h : hist) : Prop := Real h /\ ~ holds p h /\ forall q, q <> p -> holds q h.
Theorem sync2_parts h : Sync2 h <-> forall p, holds p h.
Proof. split; [intros [B J O K S L E] []; assumption|]. intros H. constructor; [exact (H PBound)|exact (H PAttr)|exact (H POnce)|exact (H PKind)|exact (H PSwitch)|exact (H PHop)|exact (H PEnds)]. Qed.
(** No part follows from the other six, on histories that can be. *)
Definition Independent (p : part) : Prop := exists h, Alone p h.
Theorem not_implied p : Independent p -> ~ (forall h, Real h -> (forall q, q <> p -> holds q h) -> holds p h).
Proof. intros (h & R & N & O) H. exact (N (H h R O)). Qed.
Lemma flat_ends l : flat_map tn_wire l = [] -> EndGrounded (two_asked 0 1 ++ l).
Proof. apply two_grounded. Qed.
Lemma quiet_wire l : flat_map tn_wire l = [] -> forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) (two_asked 0 1 ++ l) = true.
Proof.
  intros E. rewrite forallb_app. apply andb_true_iff. split; [reflexivity|]. induction l as [|x l IH]; [reflexivity|]. cbn [flat_map] in E. apply app_eq_nil in E as [E1 E2]. cbn [forallb]. rewrite E1, (IH E2). reflexivity.
Qed.
Lemma none_kept h : convs h = [] -> KindTold h.
Proof. intros E v C. apply committed_in in C. rewrite E in C. destruct C. Qed.
Ltac hop := apply hop_by; [reflexivity|vm_compute; reflexivity].
Ltac one_time := apply once_by; vm_compute; reflexivity.
Ltac quiet := apply two_level; [reflexivity|reflexivity].

Theorem bound_alone : Alone PBound read_on.
Proof.
  destruct boundary_alone as (R & B & J & [K C S] & L & E). split; [exact R|]. split; [exact B|]. intros [] N; cbn [holds]; try congruence; try assumption; [one_time|now apply phase_told|hop].
Qed.
(** The response to the first request is given to the second. *)
Definition misgiven : hist := two_asked 0 1 ++ [onto 1 0 ra ra].
Lemma misgiven_real : Real misgiven.
Proof.
  apply real_all. unfold misgiven, two_asked, onto. cbn [app]. fit. split; [vm_compute; reflexivity|]. exists (mkReading 0 ra 0 n5 true), qa. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros H; vm_compute in H; congruence|intros H; vm_compute in H; congruence].
Qed.
Theorem attr_alone : Alone PAttr misgiven.
Proof.
  split; [exact misgiven_real|]. split; [apply not_judged; vm_compute; reflexivity|]. intros [] N; cbn [holds]; try congruence; [parts|one_time|apply phase_told; kinds|quiet|hop|now apply flat_ends].
Qed.
Theorem once_alone : Alone POnce twice.
Proof.
  destruct parts_and_twice as (_ & _ & _ & R & [B J [K C S] L E] & N & _). split; [exact R|]. split; [exact N|]. intros [] D; cbn [holds]; try congruence; try assumption; [now apply phase_told|hop].
Qed.
Lemma interim_told : ~ KindTold told_interim.
Proof.
  intros K. assert (R : Real told_interim) by exact (proj1 state_alone). destruct R as (s & A). pose proof (actual_account _ _ A) as Q.
  assert (C : Committed told_interim (Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp go_on_r))).
  { exists told_interim, [], [], [], s. split; [symmetry; apply app_nil_r|]. split; [reflexivity|]. split; [intros w []|]. split; [exact Q|]. assert (Lg : st_log s = match log_of told_interim with Some l => l | None => [] end) by (unfold log_of; now rewrite Q). rewrite Lg. vm_compute. tauto. }
  specialize (K _ C). vm_compute in K. discriminate K.
Qed.
Theorem kind_alone : Alone PKind told_interim.
Proof.
  destruct state_alone as (R & B & J & _ & L & E). split; [exact R|]. split; [exact interim_told|]. intros [] N; cbn [holds]; try congruence; try assumption; [one_time|quiet|hop].
Qed.
Lemma tunnel_level : ~ (forall c, ~ BadSwitch (wire c tunnel_one)).
Proof.
  intros S. apply (S 0). exists (both_read ++ [got_a]), gone_b, [], 1, MSwitched. split; [reflexivity|]. split; [left; do 3 eexists; reflexivity|]. intros [L _]. destruct (L eq_refl) as (gs & I). cbn in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
Qed.
Theorem level_alone : Alone PSwitch tunnel_one.
Proof.
  destruct switch_alone as ((R & B & J & _ & L & E) & K). split; [exact R|]. split; [exact tunnel_level|]. intros [] N; cbn [holds]; try congruence; try assumption; [one_time|now apply phase_told|hop].
Qed.
Theorem hop_alone : Alone PHop undelivered.
Proof.
  destruct unseen_yet as (R & [B J [K C S] L E] & _). split; [exact R|]. split; [exact (proj1 (not_hop undelivered 0 ltac:(vm_compute; reflexivity)))|]. intros [] N; cbn [holds]; try congruence; try assumption; [one_time|now apply phase_told].
Qed.
Theorem ends_alone : Alone PEnds too_soon.
Proof.
  destruct end_alone as (R & B & J & [K C S] & L & E). split; [exact R|]. split; [exact E|]. intros [] N; cbn [holds]; try congruence; try assumption; [one_time|now apply phase_told|hop].
Qed.
Theorem seven_independent p : Independent p.
Proof. destruct p; eexists; [exact bound_alone|exact attr_alone|exact once_alone|exact kind_alone|exact level_alone|exact hop_alone|exact ends_alone]. Qed.

(** Whether every octet read answers what it is read for, computed. *)
Definition hop_ok (s : state) (h : hist) : bool := forallb (fun y => forallb (fun p => match nth_error (p_back (st_pipe s 0)) p with
  | Some (a :: A) => match nth_error (sent_ids 0 (st_log s)) (rd_owner y) with Some i => forallb (Nat.eqb i) (a :: A) | None => true end
  | Some [] => false | None => true end) (seq (rd_from y) (rd_to y - rd_from y))) (reads_in (wire 0 h)).
Lemma hop_right_by h : forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) h = true -> option_map (fun s => hop_ok s h) (account h) = Some true -> HopRight h.
Proof.
  intros W Z. destruct (account h) as [s|] eqn:Q; [|discriminate Z]. injection Z as Z. exists s. split; [exact Q|]. intros c k y p A N Lp Eb. destruct (Nat.eq_dec c 0) as [->|D]; [|rewrite (off_wire _ _ W D) in N; destruct k; discriminate N].
  unfold hop_ok in Z. rewrite forallb_forall in Z. specialize (Z _ (nth_error_In _ _ N)). cbv beta in Z. rewrite forallb_forall in Z. specialize (Z p ltac:(apply in_seq; lia)). cbv beta in Z. rewrite Eb in Z. destruct A as [|a A]; [discriminate Z|]. split; [discriminate|].
  intros q i I E. rewrite E in Z. rewrite forallb_forall in Z. symmetry. now apply Nat.eqb_eq, Z.
Qed.
Ltac hop_r := apply hop_right_by; [reflexivity|vm_compute; reflexivity].

(** ** The other core: the record against the octets (SD2-03) *)
Theorem own_core : Real own_words /\ Core own_words /\ ~ Sync2 own_words.
Proof.
  split; [exact own_real|]. split; [|intros S; exact (own_not (s2_attribution _ S))]. constructor; [parts| |exists (let s := account own_words in match s with Some s => s | None => start end); split; [vm_compute; reflexivity|intros v []]|exact own_once|now apply none_kept|exact own_level|hop_r|exact own_ends].
  pose proof own_right as Z. unfold Delivered. destruct (account own_words) as [s|]; [|discriminate Z]. injection Z as Z. exists s. split; [reflexivity|now apply rightb_ok].
Qed.
(** The same, with the conversion on record: own content that is said to
    be made of the response to another request.  The link refuses. *)
Definition remade : hist := two_asked 0 1 ++ [Turn [Pick 1 0 0; Fresh 1 n5] [] [Conv 1 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra)]].
(** What was sent is another's, and there is no conversion on record. *)
Definition unsaid : hist := two_asked 0 1 ++ [Turn [Pick 1 0 0; Copy 1 0 0 n5] [] []].
Lemma sent_right h : option_map rightb (account h) = Some true -> Delivered h.
Proof. intros Z. unfold Delivered. destruct (account h) as [s|]; [|discriminate Z]. injection Z as Z. exists s. split; [reflexivity|now apply rightb_ok]. Qed.
Lemma sent_wrong h : option_map rightb (account h) = Some false -> ~ Delivered h.
Proof. intros Z (s & E & R). rewrite E in Z. injection Z as Z. apply rightb_ok in R. congruence. Qed.
Theorem remade_apart : Real remade /\ ~ Core remade /\ ~ TransactionLink remade /\ Boundary remade /\ Delivered remade /\ OnceGiven remade /\ KindTold remade /\ (forall c, ~ BadSwitch (wire c remade)) /\ HopLinked remade /\ EndGrounded remade.
Proof.
  assert (R : Real remade).
  { apply real_all. unfold remade, two_asked. cbn [app]. fit. split; [vm_compute; reflexivity|]. exists (mkReading 0 ra 0 n5 true), qa. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros H; vm_compute in H; congruence|intros H; vm_compute in H; congruence]. }
  assert (N : ~ TransactionLink remade).
  { intros (s & Es & L). specialize (L _ (or_introl eq_refl)). unfold Linked in L. cbn [cv_key cv_to] in L. assert (Lg : st_log s = match log_of remade with Some l => l | None => [] end) by (unfold log_of; now rewrite Es). rewrite Lg in L. destruct L as (y & N & O); [vm_compute; tauto|]. vm_compute in N. injection N as <-. vm_compute in O. discriminate O. }
  split; [exact R|]. split; [intros C; exact (N (co_link _ C))|]. split; [exact N|]. split; [parts|]. split; [apply sent_right; vm_compute; reflexivity|]. split; [one_time|]. split; [apply phase_told; kinds|]. split; [intros c; revert c; quiet|]. split; [hop|now apply flat_ends].
Qed.
Theorem unsaid_apart : Real unsaid /\ ~ Core unsaid /\ ~ Delivered unsaid /\ TransactionLink unsaid /\ Boundary unsaid /\ OnceGiven unsaid /\ KindTold unsaid /\ (forall c, ~ BadSwitch (wire c unsaid)) /\ HopLinked unsaid /\ EndGrounded unsaid.
Proof.
  assert (R : Real unsaid) by (apply real_all; unfold unsaid, two_asked; cbn [app]; fit).
  assert (N : ~ Delivered unsaid) by (apply sent_wrong; vm_compute; reflexivity).
  split; [exact R|]. split; [intros C; exact (N (co_sent _ C))|]. split; [exact N|]. split; [link|]. split; [parts|]. split; [one_time|]. split; [now apply none_kept|]. split; [quiet|]. split; [hop|now apply flat_ends].
Qed.

(** ** Given again: a part, the whole, the whole in pieces (SD2-02) *)
(** The octets [a, b) of a connection's way back are all put on the
    stream of [i], by [e]. *)
Definition Covers (e : list act) (i c a b : nat) : Prop := forall p, a <= p < b -> exists x n, In (Copy i c x n) e /\ x <= p < x + n.
(** Some octets are given to one exchange, and given to it once more.
    That is no more than [Repeats]: a single octet is enough
    ([some_again]). *)
Definition SomeAgain (e : list act) : Prop := exists e1 e2 i c a b, e = e1 ++ e2 /\ a < b /\ Covers e1 i c a b /\ Covers e2 i c a b.
Lemma again_repeats e : SomeAgain e -> Repeats e.
Proof.
  intros (e1 & e2 & i & c & a & b & -> & L & C1 & C2). destruct (C1 a ltac:(lia)) as (x & n & I1 & L1). destruct (C2 a ltac:(lia)) as (x' & n' & I2 & L2). apply in_split in I1 as (u1 & u2 & ->). apply in_split in I2 as (w1 & w2 & ->).
  exists u1, (u2 ++ w1), w2, i, c, x, n, x', n'. split; [rewrite <- !app_assoc; reflexivity|lia].
Qed.
Lemma copies_some b e : forall s s', play b s e = Some s' -> forall i c x n, In (Copy i c x n) e -> 0 < n.
Proof.
  induction e as [|y e IH]; intros s s' P i c x n; [intros []|]. cbn [play] in P. destruct (_ || _); [|discriminate P]. destruct (does s y) as [s1|] eqn:D; [|discriminate P]. intros [->|I]; [|exact (IH _ _ P _ _ _ _ I)].
  destruct s as [f o l r]. cbn [does] in D. destruct (0 <? n) eqn:L; [now apply Nat.ltb_lt|discriminate D].
Qed.
Theorem some_again h : Real h -> (SomeAgain (deeds h) <-> Repeats (deeds h)).
Proof.
  intros (s & A). split; [apply again_repeats|]. intros (u1 & u2 & u3 & i & c & x & n & x' & n' & E & L). pose proof (copies_some _ _ _ _ (actual_account _ _ A)) as P. rewrite E in P.
  assert (P1 : 0 < n) by (apply (P i c x n), in_elt). assert (P2 : 0 < n') by (apply (P i c x' n'); apply in_or_app; right; right; apply in_elt).
  exists (u1 ++ [Copy i c x n]), (u2 ++ Copy i c x' n' :: u3), i, c, (Nat.max x x'), (S (Nat.max x x')). split; [rewrite E, <- !app_assoc; reflexivity|]. split; [lia|].
  split; intros p Lp; [exists x, n|exists x', n']; (split; [apply in_elt|lia]).
Qed.
(** A response that was read, from its first octet to its last, is given
    to one exchange whole, and then to the same exchange whole once
    more (SD2-F01).  It is still said of the octets that were copied, and
    not of messages on the way down, which are not on record here. *)
Definition Resubmitted (h : hist) : Prop := exists e1 e2 i c k y, deeds h = e1 ++ e2 /\ nth_error (reads_in (wire c h)) k = Some y /\ rd_from y < rd_to y /\ Covers e1 i c (rd_from y) (rd_to y) /\ Covers e2 i c (rd_from y) (rd_to y).
Theorem resubmitted_repeats h : Resubmitted h -> Repeats (deeds h).
Proof. intros (e1 & e2 & i & c & k & y & E & _ & L & C1 & C2). apply again_repeats. exists e1, e2, i, c, (rd_from y), (rd_to y). auto. Qed.
(** Three octets of a response are sent a second time within one
    response, for example by a conversion of the content. *)
Definition stutter : hist := two_asked 0 1 ++ [onto 0 0 ra ra; Turn [Copy 0 0 0 3] [] []].
(** The two halves of a response in the wrong order. *)
Definition turned_round : hist := two_asked 0 1 ++ [Turn [Pick 0 0 0; Copy 0 0 3 (n5 - 3)] [] [Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra)]; Turn [Copy 0 0 0 3] [] []].
Definition reach (l : list (nat * (nat * (nat * nat)))) (p : nat) : bool := existsb (fun q => (fst (snd (snd q)) <=? p) && (p <? fst (snd (snd q)) + snd (snd (snd q)))) l.
Lemma copies_in e i c x n : In (Copy i c x n) e -> In (i, (c, (x, n))) (copies e).
Proof. intros I. unfold copies. apply in_flat_map. exists (Copy i c x n). split; [exact I|now left]. Qed.
Lemma copies_app a b : copies (a ++ b) = copies a ++ copies b.
Proof. apply flat_map_app. Qed.
Theorem stutter_apart : Real stutter /\ ~ OnceGiven stutter /\ ~ Sync2 stutter /\ (forall q, q <> POnce -> holds q stutter) /\ ~ Resubmitted stutter.
Proof.
  assert (R : Real stutter) by (apply real_all; unfold stutter, two_asked, onto; cbn [app]; fit; apply src_a; vm_compute; reflexivity).
  assert (N : ~ OnceGiven stutter).
  { intros O. apply O. unfold stutter. rewrite deeds_app. cbn [deeds flat_map tn_acts onto app Nat.mul]. exists (deeds (two_asked 0 1) ++ [Pick 0 0 0]), [], [], 0, 0, 0, n5, 0, 3. split; [rewrite <- app_assoc; reflexivity|vm_compute; lia]. }
  split; [exact R|]. split; [exact N|]. split; [intros S; exact (N (s2_once _ S))|]. split.
  - intros [] D; cbn [holds]; try congruence; [parts|parts|apply phase_told; kinds|quiet|hop|now apply flat_ends].
  - intros (e1 & e2 & i & c & k & y & E & N1 & L & C1 & C2). assert (Z : copies (deeds stutter) = [(0, (0, (0, n5))); (0, (0, (0, 3)))]) by reflexivity. rewrite E, copies_app in Z. assert (L4 : 4 < n5) by (vm_compute; lia).
    destruct (Nat.eq_dec c 0) as [->|D]; [|rewrite (off_wire stutter c (quiet_wire [onto 0 0 ra ra; Turn [Copy 0 0 0 3] [] []] eq_refl) D) in N1; destruct k; discriminate N1].
    assert (Y : rd_from y = 0 /\ rd_to y = n5 \/ rd_from y = n5 /\ rd_to y = n5 + n5).
    { change (reads_in (wire 0 stutter)) with (reads_in [got_a; got_b]) in N1. destruct k as [|[|k]]; [left|right|destruct k; discriminate N1]; cbn in N1; injection N1 as <-; split; vm_compute; reflexivity. }
    destruct (C1 (rd_from y + 4) ltac:(lia)) as (x & n & I & Lx). destruct (C2 (rd_from y + 4) ltac:(lia)) as (x' & n' & I' & Lx'). apply copies_in in I, I'. destruct (copies e1) as [|v1 [|v2 l1]]; [destruct I| |].
    + cbn [app] in Z. injection Z as -> Z. rewrite Z in I'. destruct I' as [Q|[]]. injection Q as _ <- <-. lia.
    + cbn [app] in Z. injection Z as -> -> Z. apply app_eq_nil in Z as [_ Z]. rewrite Z in I'. destruct I'.
Qed.
(** So the repetition of a whole response is strictly less than that of
    an octet. *)
Corollary whole_is_less : (forall h, Resubmitted h -> Repeats (deeds h)) /\ exists h, Real h /\ Repeats (deeds h) /\ ~ Resubmitted h.
Proof.
  split; [exact resubmitted_repeats|]. exists stutter. destruct stutter_apart as (R & _ & _ & _ & N). split; [exact R|]. split; [|exact N].
  unfold stutter. rewrite deeds_app. cbn [deeds flat_map tn_acts onto app Nat.mul]. exists (deeds (two_asked 0 1) ++ [Pick 0 0 0]), [], [], 0, 0, 0, n5, 0, 3. split; [rewrite <- app_assoc; reflexivity|vm_compute; lia].
Qed.
Theorem turned_round_kept : Real turned_round /\ Sync2 turned_round.
Proof.
  assert (R : Real turned_round) by (apply real_all; unfold turned_round, two_asked; cbn [app]; fit; apply src_a; vm_compute; reflexivity). split; [exact R|].
  apply two_two; [exact R|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|]. apply phase_told. kinds.
Qed.
Theorem twice_resubmitted : Resubmitted twice.
Proof.
  exists (deeds (two_asked 0 1) ++ [Pick 0 0 0; Copy 0 0 0 n5]), [Copy 0 0 0 n5], 0, 0, 0, (mkReading 0 ra 0 n5 true). split; [unfold twice; rewrite deeds_app; cbn [deeds flat_map tn_acts onto app Nat.mul]; rewrite <- app_assoc; reflexivity|]. split; [reflexivity|]. cbn [rd_from rd_to]. split; [vm_compute; lia|].
  split; intros p L; exists 0, n5; (split; [|lia]); [apply in_or_app; right; right; now left|now left].
Qed.

(** ** A response that nobody asked for (SD2-07, TR-F06) *)
(** The origin writes octets that answer nothing, and the gateway reads
    them as the response to its first request. *)
Definition unasked : hist := firstn 4 (two_asked 0 1) ++ [Turn [Blurt 0 n5; Say 0 0 n5] [(0, XsAnswer 0 [ia] false); (0, XsAnswer 1 [ib] false); (0, XsWrite (ta ++ tb)); (0, XcArrive (ta ++ tb))] []; Turn [Hear 0 n5] [(0, got_a)] []].
Theorem unasked_kept : Real unasked /\ Delivered unasked /\ HopLinked unasked /\ ~ HopRight unasked /\ ~ Attribution unasked.
Proof.
  assert (R : Real unasked) by (apply real_all; unfold unasked, two_asked; cbn [firstn app]; fit).
  assert (H : ~ HopRight unasked).
  { intros (s & E & An). assert (B : nth_error (p_back (st_pipe s 0)) 0 = Some []). { destruct (account unasked) as [s'|] eqn:E'; [|discriminate E]. injection E as ->. vm_compute in E'. injection E' as <-. vm_compute. reflexivity. }
    destruct (An 0 0 (mkReading 0 ra 0 n5 true) 0 [] eq_refl ltac:(cbn; vm_compute; lia) B) as [Ne _]. now apply Ne. }
  split; [exact R|]. split; [|split; [hop|split; [exact H|]]].
  - destruct R as (s & A). exists s. split; [exact (actual_account _ _ A)|]. intros i B I. pose proof (actual_account _ _ A) as E. vm_compute in E. injection E as <-. destruct I.
  - intros J. apply H. apply hop_linked_right; [exact R|parts|exact J|hop].
Qed.

(** ** An interim answer first (SD2-07, TR-F07) *)
(** The gateway makes an interim answer of the final response, sends it,
    and then hands on the final response.  In the end the exchange is
    over on both hops; the kind of the first answer is wrong all the same. *)
Definition told_first : hist := two_asked 0 1 ++ [Turn [Pick 0 0 0; Fresh 0 3] [] [Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp go_on_r)]; Turn [Copy 0 0 0 n5] [] [Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra)]].
Theorem told_first_alone : Alone PKind told_first /\ forall i, OverUp told_first i <-> OverDown told_first i.
Proof.
  assert (R : Real told_first) by (apply real_all; unfold told_first, two_asked; cbn [app]; fit; apply src_a; vm_compute; reflexivity).
  assert (P1 : exists s, account (firstn 8 told_first) = Some s /\ In (Place 0) (st_log s)). { destruct (account (firstn 8 told_first)) as [s|] eqn:E; [|vm_compute in E; discriminate E]. exists s. split; [reflexivity|]. assert (Lg : st_log s = match log_of (firstn 8 told_first) with Some l => l | None => [] end) by (unfold log_of; now rewrite E). rewrite Lg. vm_compute. tauto. }
  assert (P2 : exists s, account told_first = Some s /\ In (Place 0) (st_log s)). { destruct (account told_first) as [s|] eqn:E; [|vm_compute in E; discriminate E]. exists s. split; [reflexivity|]. assert (Lg : st_log s = match log_of told_first with Some l => l | None => [] end) by (unfold log_of; now rewrite E). rewrite Lg. vm_compute. tauto. }
  set (v1 := Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp go_on_r)). set (v2 := Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra)).
  assert (C1 : Committed told_first v1) by (destruct P1 as (s & E & I); exists (firstn 8 told_first), (skipn 8 told_first), [], [], s; split; [symmetry; apply firstn_skipn|]; split; [reflexivity|]; split; [intros w []|auto]).
  assert (C2 : Committed told_first v2) by (destruct P2 as (s & E & I); exists told_first, [], [v1], [], s; split; [symmetry; apply app_nil_r|]; split; [reflexivity|]; split; [intros w []|auto]).
  split.
  - split; [exact R|]. split; [intros K; specialize (K _ C1); vm_compute in K; discriminate K|]. intros [] N; cbn [holds]; try congruence; [parts|parts|one_time|quiet|hop|now apply flat_ends].
  - intros i. split; intros (v & C & E & _); exists v2; (split; [exact C2|]); (split; [|reflexivity]); rewrite <- E; apply committed_in in C; destruct C as [<-|[<-|[]]]; reflexivity.
Qed.
