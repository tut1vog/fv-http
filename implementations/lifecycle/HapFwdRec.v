(** * IV502 to IV510: HAProxy's record of what it forwarded

    From one run of [HapOrigin.xrun]: a client connection, its streams and
    one connection to a server.  [fwds c s] lists the entries [((c, n), k)]:
    request [n] of the client connection [c] was attached as message [k] of
    the server connection.  It is read off [x_who] alone, which only the step
    [XTake] changes.

    - [fwds_step], [fwds_more] (IV503, IV504): an attachment adds one entry
      and no other step changes the record; an entry is there from the
      attachment on, before any octet of the message is written, sent,
      received or read, and stays;
    - [fwds_log] (IV505): as many entries as attached messages, in the order
      of attachment;
    - [fwds_decided], [fwds_from], [fwds_source] (IV506): the message of an
      entry is the decision on the client's request of that number, and
      every attached message has an entry;
    - [fwds_one], [fwds_once], [fwds_order] (IV507, IV508);
    - [fates] (IV509): each request read is in one of four states and in no
      two: attached here, still with a stream, not handed on, or handed on
      and gone another way.

    Whatever does not speak of copies or order needs only [Bound], a
    consequence of the premise.

    For any number of requests.  Nothing here names a server, what arrives
    there, or a definition of security; the premise is IV-O390 as
    [HapOrigin.xstep] states it.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relations.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser.
From HapFV Require Import HapOct HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVLife Require Import HapMany HapSafe HapBackConn HapOrigin.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** Entry [k] of a list with its number. *)
Definition entries (c : nat) (who : list nat) : list ((nat * nat) * nat) := combine (map (pair c) who) (seq 0 (length who)).

Lemma nth_combine {A B : Type} (l : list A) (l' : list B) k : nth_error (combine l l') k = match nth_error l k, nth_error l' k with Some a, Some b => Some (a, b) | _, _ => None end.
Proof. revert l' k. induction l as [|a l IH]; intros [|b l'] [|k]; cbn; try reflexivity; [destruct (nth_error l k); reflexivity|apply IH]. Qed.
Lemma nth_seq n a k : nth_error (seq a n) k = if k <? n then Some (a + k) else None.
Proof.
  revert a k. induction n as [|n IH]; intros a [|k]; cbn [seq nth_error]; try reflexivity; [cbn; rewrite Nat.add_0_r; reflexivity|].
  rewrite IH. change (S k <? S n) with (k <? n). destruct (k <? n); [f_equal; lia|reflexivity].
Qed.
Lemma entries_nth c who k : nth_error (entries c who) k = option_map (fun n => ((c, n), k)) (nth_error who k).
Proof.
  unfold entries. rewrite nth_combine, nth_error_map, nth_seq. destruct (nth_error who k) as [n|] eqn:E; [|reflexivity].
  assert (L : k < length who) by (apply nth_error_Some; congruence). apply Nat.ltb_lt in L. rewrite L. reflexivity.
Qed.
Lemma entries_in c who a n k : In ((a, n), k) (entries c who) <-> a = c /\ nth_error who k = Some n.
Proof.
  split.
  - intros I. apply In_nth_error in I as (j & E). rewrite entries_nth in E. destruct (nth_error who j) as [m|] eqn:Em; [|discriminate]. injection E as <- <- <-. auto.
  - intros (-> & E). apply (nth_error_In _ k). rewrite entries_nth, E. reflexivity.
Qed.
Lemma entries_len c who : length (entries c who) = length who.
Proof. unfold entries. rewrite length_combine, length_map, length_seq. apply Nat.min_id. Qed.
Lemma entries_snoc c who n : entries c (who ++ [n]) = entries c who ++ [((c, n), length who)].
Proof.
  apply nth_error_ext. intros k. rewrite entries_nth. destruct (Nat.lt_trichotomy k (length who)) as [L|[->|L]].
  - rewrite !nth_error_app1 by (rewrite ?entries_len; exact L). rewrite entries_nth. reflexivity.
  - rewrite !nth_error_app2 by (rewrite ?entries_len; lia). rewrite entries_len, Nat.sub_diag. reflexivity.
  - rewrite !(proj2 (nth_error_None _ _)); [reflexivity|rewrite length_app, entries_len; cbn; lia|rewrite length_app; cbn; lia].
Qed.
Lemma firstn_combine {A B : Type} (l : list A) (l' : list B) j : firstn j (combine l l') = combine (firstn j l) (firstn j l').
Proof. revert l l'. induction j as [|j IH]; intros [|a l] [|b l']; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma entries_firstn c who j : firstn j (entries c who) = entries c (firstn j who).
Proof.
  apply nth_error_ext. intros k. rewrite nth_error_firstn, !entries_nth, nth_error_firstn. destruct (k <? j); reflexivity.
Qed.

Section REC.
Variables (K : Type) (e : exec K).
Local Abbreviation Dec := (Decided K e).
Local Abbreviation Run := (xrun K e).
Local Abbreviation Step := (xstep K e).
Definition fwds (c : nat) (s : xst) : list ((nat * nat) * nat) := entries c (x_who s).

(** ** How the record is made (IV503, IV504) *)
Theorem fwds_step c s s' : Step s s' ->
  (fwds c s' = fwds c s /\ b_log (x_back s') = b_log (x_back s)) \/
  (exists n h p, x_str s = Some (n, h) /\ fwds c s' = fwds c s ++ [((c, n), length (fwds c s))] /\ b_log (x_back s') = b_log (x_back s) ++ [(p, h)] /\
     b_put (x_back s') = b_put (x_back s) /\ b_sent (x_back s') = b_sent (x_back s)).
Proof.
  destruct 1 as [s h _ _|s w r _ _ _ _|s n h p b' E T|s n h _|s v b' T N]; try (left; split; reflexivity).
  - right. exists n, h, p. split; [exact E|]. unfold fwds. cbn [x_who x_back]. rewrite entries_snoc, entries_len, (log_step _ _ _ T). split; [reflexivity|]. split; [reflexivity|].
    inversion T; subst. auto.
  - left. split; [reflexivity|]. cbn [x_back]. rewrite (log_step _ _ _ T). destruct v; try apply app_nil_r. destruct (N I).
Qed.
Theorem fwds_more c s s' : clos_refl_trans_1n _ Step s s' -> exists l, fwds c s' = fwds c s ++ l.
Proof.
  induction 1 as [s|s s1 s2 S _ (l & IH)]; [exists []; symmetry; apply app_nil_r|]. rewrite IH.
  destruct (fwds_step c _ _ S) as [(-> & _)|(n & h & p & _ & -> & _)]; [exists l; reflexivity|rewrite <- app_assoc; eexists; reflexivity].
Qed.

(** ** The messages of the entries (IV505, IV506)

    [Bound] is all that the next results, and those of [HapFwdObs] and
    [HapFwdC], take from the premise IV-O390: the server connection has a run
    of its own, and each attached message is the decision on the client's
    request whose number was noted with it. *)
Definition Bound (s : xst) : Prop := (exists es, brun b0 es (x_back s)) /\ Forall2 (fun n x => Dec n (snd x)) (x_who s) (b_log (x_back s)).
Theorem run_bound s : Run s -> Bound s.
Proof. intros R. split; [exact (run_back K _ _ R)|exact (proj1 (run_who K _ _ R))]. Qed.
Theorem fwds_log c s : Bound s -> length (fwds c s) = length (b_log (x_back s)).
Proof. intros (_ & F). unfold fwds. rewrite entries_len. exact (Forall2_length F). Qed.
Theorem fwds_decided c s a n k : Bound s -> In ((a, n), k) (fwds c s) -> a = c /\ exists x, nth_error (b_log (x_back s)) k = Some x /\ Dec n (snd x).
Proof.
  intros (_ & F) I. apply entries_in in I as (-> & E). split; [reflexivity|]. revert k E.
  induction F as [|m x l l' D _ IH]; intros [|k] E; try discriminate; [injection E as <-; exists x; auto|exact (IH _ E)].
Qed.
Theorem fwds_from c s k : Bound s -> k < length (b_log (x_back s)) -> exists n, In ((c, n), k) (fwds c s).
Proof.
  intros (_ & F) L. rewrite <- (Forall2_length F) in L. destruct (nth_error (x_who s) k) as [n|] eqn:E; [|apply nth_error_None in E; lia].
  exists n. apply entries_in. auto.
Qed.

(** ** One origin, no copy, the same order (IV507, IV508) *)
Theorem fwds_one c s a a' k : In (a, k) (fwds c s) -> In (a', k) (fwds c s) -> a = a'.
Proof. destruct a as [a n], a' as [a' n']. intros I I'. apply entries_in in I as (-> & E). apply entries_in in I' as (-> & E'). congruence. Qed.
Theorem fwds_once c s a k k' : Run s -> In (a, k) (fwds c s) -> In (a, k') (fwds c s) -> k = k'.
Proof. destruct a as [a n]. intros R I I'. apply entries_in in I as (_ & E). apply entries_in in I' as (_ & E'). exact (who_once K _ _ _ _ _ R E E'). Qed.
Theorem fwds_order c s n n' k k' : Run s -> In ((c, n), k) (fwds c s) -> In ((c, n'), k') (fwds c s) -> (k < k' <-> n < n').
Proof.
  intros R I I'. apply entries_in in I as (_ & E). apply entries_in in I' as (_ & E'). split; [intros L; exact (who_before K _ _ _ _ _ _ R L E E')|].
  intros L. destruct (Nat.lt_trichotomy k k') as [G|[->|G]]; [exact G|assert (n = n') by congruence; lia|pose proof (who_before K _ _ _ _ _ _ R G E' E); lia].
Qed.

(** ** What became of each request (IV509) *)
Definition Refused (n : nat) : Prop := exists w r, nth_error (ends K e) n = Some w /\ rec_of K w = Some r /\ forall h, D r <> DFwd h.
Lemma refused_not n h : Refused n -> ~ Dec n h.
Proof. intros (w & r & E & Er & N) (w' & r' & E' & Er' & D'). apply (N h). congruence. Qed.

Record Apart (s : xst) : Prop := mkApart {
  ap_gone : Forall (fun n => n < x_got s) (x_gone s);
  ap_cur : forall n h, x_str s = Some (n, h) -> ~ In n (x_gone s) /\ ~ In n (x_who s);
  ap_two : forall n, In n (x_who s) -> ~ In n (x_gone s);
  ap_why : forall n, In n (x_gone s) -> Refused n \/ exists h, Dec n h }.
Lemma apart s : Run s -> Apart s.
Proof.
  induction 1 as [|s s' R [Go Cu Tw Wh] S]; [split; cbn; [constructor|discriminate|intros n []|intros n []]|].
  pose proof (counts K _ _ R) as [_ Gt Cc _]. pose proof (proj2 (run_who K _ _ R)) as Dc. rewrite Forall_forall in Go, Gt.
  destruct S as [s h N Dn|s w r N E Er Nd|s n h p b' E T|s n h E|s v b' T N]; split; cbn [x_who x_got x_str x_gone]; try assumption; try discriminate; rewrite ?Forall_forall.
  - intros n I. specialize (Go n I). lia.
  - intros n h' E. injection E as <- <-. split; intros I; [specialize (Go _ I)|specialize (Gt _ I)]; lia.
  - intros n I. apply in_app_iff in I as [I|[<-|[]]]; [specialize (Go n I)|]; lia.
  - intros n I I'. apply in_app_iff in I' as [I'|[<-|[]]]; [exact (Tw n I I')|specialize (Gt _ I); lia].
  - intros n I. apply in_app_iff in I as [I|[<-|[]]]; [exact (Wh n I)|left; exists w, r; auto].
  - exact Go.
  - intros m I. apply in_app_iff in I as [I|[<-|[]]]; [exact (Tw m I)|exact (proj1 (Cu _ _ E))].
  - intros m I. apply in_app_iff in I as [I|[<-|[]]]; [exact (Go m I)|destruct (Cc _ _ E); lia].
  - intros m I I'. apply in_app_iff in I' as [I'|[<-|[]]]; [exact (Tw m I I')|exact (proj2 (Cu _ _ E) I)].
  - intros m I. apply in_app_iff in I as [I|[<-|[]]]; [exact (Wh m I)|right; exists h; exact (Dc _ _ E)].
  - exact Go.
Qed.

Definition Attached (c : nat) (s : xst) (n : nat) : Prop := exists k, In ((c, n), k) (fwds c s).
Definition Open_stream (s : xst) (n : nat) : Prop := exists h, x_str s = Some (n, h).
Definition Not_handed (s : xst) (n : nat) : Prop := In n (x_gone s) /\ Refused n.
Definition Elsewhere (s : xst) (n : nat) : Prop := In n (x_gone s) /\ exists h, Dec n h.
Lemma attached_who c s n : Attached c s n <-> In n (x_who s).
Proof. split; [intros (k & I); apply entries_in in I as (_ & E); exact (nth_error_In _ _ E)|]. intros I. apply In_nth_error in I as (k & E). exists k. apply entries_in. auto. Qed.

Theorem fates c s n : Run s -> n < x_got s ->
  (Attached c s n \/ Open_stream s n \/ Not_handed s n \/ Elsewhere s n) /\
  ~ (Attached c s n /\ Open_stream s n) /\ ~ (Attached c s n /\ Not_handed s n) /\ ~ (Attached c s n /\ Elsewhere s n) /\
  ~ (Open_stream s n /\ Not_handed s n) /\ ~ (Open_stream s n /\ Elsewhere s n) /\ ~ (Not_handed s n /\ Elsewhere s n).
Proof.
  intros R L. pose proof (apart _ R) as [_ Cu Tw Wh]. pose proof (co_all _ (counts K _ _ R) n L) as A. rewrite !attached_who. unfold Open_stream, Not_handed, Elsewhere.
  split; [destruct A as [A|[A|A]]; [left; exact A|destruct (Wh n A) as [W|W]; right; right; [left|right]; split; assumption|right; left; exact A]|].
  split; [intros (I & h & E); exact (proj2 (Cu _ _ E) I)|]. split; [intros (I & G & _); exact (Tw n I G)|]. split; [intros (I & G & _); exact (Tw n I G)|].
  split; [intros ((h & E) & G & _); exact (proj1 (Cu _ _ E) G)|]. split; [intros ((h & E) & G & _); exact (proj1 (Cu _ _ E) G)|].
  intros ((_ & F) & _ & h & H). exact (refused_not _ _ F H).
Qed.
End REC.

(** ** The client's request of an entry (IV506) *)
Section SOURCE.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hc : (Z.of_nat cap <= 2147483647)%Z.
Variables (qs : list request) (B : octs) (e : exec K) (us : list bytes).
Hypotheses (Pq : Forall Plain qs) (Lq : length qs = S (length (x_kept e))) (LB : length B <= cap) (St : x_start e = begin K Q false B) (G : d_stat K (snd (x_end e)) = DBlk).
Hypotheses (X : Exe K Q (no_undo K) kf cap cap e) (W : Wrote K qs e us) (Fl : FlagsRead K qs e).

Theorem fwds_source c s a n k : Bound K e s -> In ((a, n), k) (fwds c s) ->
  exists x q r, a = c /\ nth_error (b_log (x_back s)) k = Some x /\ nth_error qs n = Some q /\ Source K Kq C cap x q r.
Proof.
  intros R I. destruct (fwds_decided K e c s a n k R I) as (-> & [p h] & Ex & Dn).
  destruct (decided_source K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W Fl n p h Dn) as (q & r & Eq & S). exists (p, h), q, r. auto.
Qed.
End SOURCE.
