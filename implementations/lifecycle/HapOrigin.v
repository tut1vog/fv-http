(** * IV413 to IV421: from which client request each attached message comes

    One client connection of HAProxy ([HapSafe.exec]) and one connection to
    a server ([HapBack.bst]), in one run ([xrun]).  Requests are named by
    their number on the client connection, counted from 0, and never by what
    they contain: two equal requests have two numbers.

    - [ends]: what HAProxy held of each request when it was complete, all of
      them from the one execution (IV414);
    - [reads_records] (IV415, IV416): the [n]-th of these is a complete
      reading of the [n]-th request that the client wrote, and [D] is applied
      to that;
    - [xstep] (IV417, IV418): how the streams of the client connection come
      to the server connection.  This is the premise IV-O390, written as
      steps.  Each rule says one thing:
        [XRead], [XNot]: a stream is made from the record of the next request
          that is complete, if [D] hands it on, and only when the stream of
          the one before is over;
        [XTake]: a stream is attached to this connection, and is then used
          up: no retry, and no second copy;
        [XAway]: or it is over without this connection (HAProxy answers
          itself, or uses another connection);
        [XBack]: every other step of the server connection; an attachment is
          none of them, so no other client connection uses this one;
    - [run_back], [run_who], [run_sorted] (IV417, IV420): what these steps
      give: the server connection has a run of [HapBack] of its own, each
      attached message is the decision on the request of its number, and the
      numbers go up.  So no number occurs twice;
    - [first_two]: if none of the first two requests went away, the first two
      attachments are theirs;
    - [spans_apart] (IV419): two numbers are two places in the client's
      octets, one behind the other;
    - [sourced] (IV421): the premise [HapBackConn.Sourced] of the theorems on
      the server connection, with the client's requests of these numbers.

    The rules say nothing of octets on the server connection, of the client's
    requests or of the order of attachments.  That HAProxy's streams move in
    this way is not proved.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel.
From FvHttp Require Import SDGeneric.
From HapFV Require Import HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapBackConn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The records of one client connection (IV414) *)
Section ENDS.
Variable K : Type.
Definition ends (e : exec K) : list (dst K) := map i_end (x_kept e) ++ [snd (x_end e)].
(** [D] hands request number [n] on as [h]. *)
Definition Decided (e : exec K) (n : nat) (h : htx) : Prop := exists w c, nth_error (ends e) n = Some w /\ rec_of K w = Some c /\ D c = DFwd h.

(** ** Streams between the two connections (IV417, IV418)

    [x_got]: how many requests were read; [x_str]: the stream that is not
    over, with its number; [x_who]: the numbers of the attached ones, by
    attachment; [x_gone]: of those that went another way. *)
Record xst := Xst { x_got : nat; x_str : option (nat * htx); x_who : list nat; x_gone : list nat; x_back : bst }.
Definition xs0 : xst := Xst 0 None [] [] b0.
Definition attaches (v : bev) : Prop := match v with EAttach _ _ => True | _ => False end.

Inductive xstep (e : exec K) : xst -> xst -> Prop :=
| XRead s h : x_str s = None -> Decided e (x_got s) h -> xstep e s (Xst (S (x_got s)) (Some (x_got s, h)) (x_who s) (x_gone s) (x_back s))
| XNot s w c : x_str s = None -> nth_error (ends e) (x_got s) = Some w -> rec_of K w = Some c -> (forall h, D c <> DFwd h) ->
    xstep e s (Xst (S (x_got s)) None (x_who s) (x_gone s ++ [x_got s]) (x_back s))
| XTake s n h p b' : x_str s = Some (n, h) -> bstep (x_back s) (EAttach p h) b' -> xstep e s (Xst (x_got s) None (x_who s ++ [n]) (x_gone s) b')
| XAway s n h : x_str s = Some (n, h) -> xstep e s (Xst (x_got s) None (x_who s) (x_gone s ++ [n]) (x_back s))
| XBack s v b' : bstep (x_back s) v b' -> ~ attaches v -> xstep e s (Xst (x_got s) (x_str s) (x_who s) (x_gone s) b').
Inductive xrun (e : exec K) : xst -> Prop :=
| XR0 : xrun e xs0
| XRS s s' : xrun e s -> xstep e s s' -> xrun e s'.

(** ** What the steps give (IV417, IV420) *)
Theorem run_back e s : xrun e s -> exists es, brun b0 es (x_back s).
Proof.
  induction 1 as [|s s' _ (es & IH) S]; [exists []; constructor|]. destruct S; cbn [x_back]; try (exists es; exact IH); eexists; exact (BRS _ _ _ _ _ IH ltac:(eassumption)).
Qed.

Lemma log_step b v b' : bstep b v b' -> b_log b' = b_log b ++ match v with EAttach p h => [(p, h)] | _ => [] end.
Proof. destruct 1; cbn [b_log]; rewrite ?app_nil_r; reflexivity. Qed.

(** Each attached message is the decision on the request of its number. *)
Theorem run_who e s : xrun e s -> Forall2 (fun n x => Decided e n (snd x)) (x_who s) (b_log (x_back s)) /\ (forall n h, x_str s = Some (n, h) -> Decided e n h).
Proof.
  induction 1 as [|s s' _ (I1 & I2) S]; [split; [constructor|discriminate]|]. destruct S; cbn [x_who x_str x_back]; try (split; [exact I1|discriminate]).
  - split; [exact I1|]. intros n h' E. injection E as <- <-. assumption.
  - split; [|discriminate]. rewrite (log_step _ _ _ H0). apply Forall2_app; [exact I1|]. constructor; [exact (I2 _ _ H)|constructor].
  - split; [|exact I2]. rewrite (log_step _ _ _ H). destruct v; try (rewrite app_nil_r; exact I1). destruct (H0 I).
Qed.

Record Counts (s : xst) : Prop := mkCounts {
  co_up : StronglySorted lt (x_who s);
  co_got : Forall (fun n => n < x_got s) (x_who s);
  co_cur : forall n h, x_str s = Some (n, h) -> S n = x_got s /\ Forall (fun m => m < n) (x_who s);
  co_all : forall n, n < x_got s -> In n (x_who s) \/ In n (x_gone s) \/ exists h, x_str s = Some (n, h) }.

Lemma sorted_snoc l n : StronglySorted lt l -> Forall (fun m => m < n) l -> StronglySorted lt (l ++ [n]).
Proof.
  induction 1 as [|m l S IH F]; intros B; [repeat constructor|]. inversion_clear B as [|? ? Bm Bl]. cbn [app]. constructor; [exact (IH Bl)|].
  apply Forall_app. split; [exact F|repeat constructor; exact Bm].
Qed.
Lemma counts e s : xrun e s -> Counts s.
Proof.
  induction 1 as [|s s' _ [U G Cu A] S]; [split; cbn; [constructor|constructor|discriminate|lia]|].
  assert (G' : Forall (fun n => n < Datatypes.S (x_got s)) (x_who s)) by (eapply Forall_impl; [|exact G]; cbn; lia).
  destruct S as [s h N _|s w c N _ _ _|s n h p b' E _|s n h E|s v b' _ _]; split; cbn [x_who x_got x_str x_gone]; try assumption; try discriminate.
  - intros n h' E. injection E as <- <-. auto.
  - intros n L. destruct (Nat.eq_dec n (x_got s)) as [->|D]; [right; right; exists h; reflexivity|]. destruct (A n ltac:(lia)) as [I|[I|(h' & I)]]; auto. congruence.
  - intros n L. rewrite in_app_iff. destruct (Nat.eq_dec n (x_got s)) as [->|D]; [right; left; right; left; reflexivity|]. destruct (A n ltac:(lia)) as [I|[I|(h' & I)]]; auto. congruence.
  - destruct (Cu _ _ E) as (_ & B). exact (sorted_snoc _ _ U B).
  - destruct (Cu _ _ E) as (L & _). apply Forall_app. split; [exact G|repeat constructor; lia].
  - intros m L. rewrite in_app_iff. destruct (A m L) as [I|[I|(h' & I)]]; auto. rewrite E in I. injection I as -> _. left; right; left; reflexivity.
  - intros m L. rewrite in_app_iff. destruct (A m L) as [I|[I|(h' & I)]]; auto. rewrite E in I. injection I as -> _. right; left; right; left; reflexivity.
Qed.

(** Requests are attached in the order in which they were read, and none
    twice. *)
Theorem run_sorted e s : xrun e s -> StronglySorted lt (x_who s).
Proof. intros R. exact (co_up _ (counts _ _ R)). Qed.
Lemma sorted_nth l : StronglySorted lt l -> forall i j n m, i < j -> nth_error l i = Some n -> nth_error l j = Some m -> n < m.
Proof.
  induction 1 as [|a l S IH F]; intros i j n m L Ei Ej; [destruct i; discriminate|]. destruct j as [|j]; [lia|]. destruct i as [|i]; cbn [nth_error] in *.
  - injection Ei as <-. rewrite Forall_forall in F. exact (F m (nth_error_In _ _ Ej)).
  - exact (IH i j n m ltac:(lia) Ei Ej).
Qed.
Theorem who_before e s i j n m : xrun e s -> i < j -> nth_error (x_who s) i = Some n -> nth_error (x_who s) j = Some m -> n < m.
Proof. intros R. exact (sorted_nth _ (run_sorted _ _ R) i j n m). Qed.
Theorem who_once e s i j n : xrun e s -> nth_error (x_who s) i = Some n -> nth_error (x_who s) j = Some n -> i = j.
Proof.
  intros R Ei Ej. destruct (Nat.lt_trichotomy i j) as [L|[E|L]]; [|exact E|].
  - pose proof (who_before _ _ _ _ _ _ R L Ei Ej). lia.
  - pose proof (who_before _ _ _ _ _ _ R L Ej Ei). lia.
Qed.

(** If neither of the first two went away, the first two attached are they. *)
Theorem first_two e s n m : xrun e s -> nth_error (x_who s) 0 = Some n -> nth_error (x_who s) 1 = Some m -> ~ In 0 (x_gone s) -> ~ In 1 (x_gone s) -> n = 0 /\ m = 1.
Proof.
  intros R En Em N0 N1. pose proof (who_before _ _ _ _ _ _ R Nat.lt_0_1 En Em) as L. pose proof (counts _ _ R) as [U G Cu A].
  assert (Lm : m < x_got s) by (rewrite Forall_forall in G; exact (G m (nth_error_In _ _ Em))).
  assert (B : forall k, k < m -> ~ In k (x_gone s) -> exists i, nth_error (x_who s) i = Some k).
  { intros k Lk Nk. destruct (A k ltac:(lia)) as [I|[I|(h & I)]]; [exact (In_nth_error _ _ I)|contradiction|]. destruct (Cu _ _ I) as (_ & F). rewrite Forall_forall in F. pose proof (F m (nth_error_In _ _ Em)). lia. }
  assert (n = 0) as ->.
  { destruct (Nat.eq_dec n 0) as [E|Z]; [exact E|]. destruct (B 0 ltac:(lia) N0) as ([|i] & Ei); [congruence|]. pose proof (who_before _ _ 0 (S i) _ _ R ltac:(lia) En Ei). lia. }
  split; [reflexivity|]. destruct (Nat.eq_dec m 1) as [E|Z]; [exact E|]. destruct (B 1 ltac:(lia) N1) as ([|[|i]] & Ei); try congruence. pose proof (who_before _ _ 1 (S (S i)) _ _ R ltac:(lia) Em Ei). lia.
Qed.
End ENDS.

(** ** Places in a list of writes *)
Lemma cuts_nth l : forall a n u, nth_error l n = Some u -> nth_error (cuts a l) n = Some (RM (a + xlen n l) (iv (a + xlen n l) (a + xlen n l + length u))).
Proof.
  induction l as [|v l IH]; intros a [|n] u E; try discriminate; cbn [nth_error cuts] in *.
  - injection E as ->. unfold xlen. cbn. rewrite Nat.add_0_r. reflexivity.
  - rewrite (IH _ _ _ E). unfold xlen. cbn [firstn]. rewrite xs_cons, length_app, Nat.add_assoc. reflexivity.
Qed.
Lemma xlen_next l n (u : bytes) : nth_error l n = Some u -> xlen (S n) l = xlen n l + length u.
Proof.
  revert n. induction l as [|v l IH]; intros [|n] E; try discriminate; cbn [nth_error] in E.
  - injection E as ->. unfold xlen. cbn. rewrite app_nil_r. reflexivity.
  - specialize (IH _ E). unfold xlen in *. cbn [firstn] in *. rewrite !xs_cons, !length_app, IH. lia.
Qed.
Lemma xlen_le (l : list bytes) n m : n <= m -> xlen n l <= xlen m l.
Proof.
  intros L. induction L as [|m L IH]; [lia|]. destruct (nth_error l m) as [u|] eqn:E; [rewrite (xlen_next _ _ _ E); lia|].
  apply nth_error_None in E. unfold xlen in *. rewrite (firstn_all2 (n := S m)) by lia. rewrite (firstn_all2 (n := m)) in IH by lia. exact IH.
Qed.

(** ** The records and the client's requests (IV415, IV416) *)
Section READ.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hc : (Z.of_nat cap <= 2147483647)%Z.

(** [w] is what HAProxy holds when it has read [q] whole. *)
Definition ReadAs (q : request) (w : dst K) : Prop :=
  exists y r rest, Completes K Kq C cap (ser q ++ y) r rest /\ d_flags K w = r_flags r /\ rec_of K w = Some (rec_from r (d_body K w)).

(** [HapReuse.done_blocks], with the length and the record. *)
Lemma done_record b tr w : DRun K Q (no_undo K) cap b tr (LOut, w) -> d_st K w = MDone -> d_stat K w = DGo \/ d_stat K w = DBlk ->
  exists tr1 w1, DRun K Q (no_undo K) cap b tr1 (LOut, w1) /\ d_recvd K tr1 = d_recvd K tr /\ d_stat K w1 = DBlk /\ d_flags K w1 = d_flags K w /\ d_body K w1 = d_body K w /\ rec_of K w1 = rec_of K w.
Proof.
  intros R D [G|G]; [|exists tr, w; repeat split; auto].
  pose proof (DRunS _ _ _ _ _ _ _ _ _ R (XEnter K Q (no_undo K) cap w G)) as R1.
  pose proof (DRunS _ _ _ _ _ _ _ _ _ R1 (XDone K Q (no_undo K) cap w 0 D)) as R2.
  pose proof (DRunS _ _ _ _ _ _ _ _ _ R2 (XLeave K Q (no_undo K) cap (set_stat K w DBlk) 0 false (fun _ => or_intror D))) as R3.
  do 2 eexists. split; [exact R3|]. split; [unfold d_recvd; rewrite !flat_map_app; cbn; rewrite !app_nil_r; reflexivity|].
  cbn [set_stat d_st]. rewrite D. repeat split; unfold rec_of; cbn; rewrite ?D; reflexivity.
Qed.

Lemma records_log M x g tr y : Log K Q (no_undo K) kf cap M cap x g tr y -> forall e B qs v z, x = begin K Q e B -> length B <= cap -> d_stat K (snd y) = DBlk ->
  length qs = S (length g) -> Forall Plain qs -> (B ++ later_got K g tr) ++ z = xs (map ser qs) ++ v -> Forall2 ReadAs qs (map i_end g ++ [snd y]).
Proof.
  intros Lg. remember cap as cap' eqn:Ec in Lg at 2. revert Ec.
  induction Lg as [cap' x tr y S|cap' x tr w m c d e' c' w' g tr2 y S _ A N A' Lc _ IH]; intros -> e B qs v z -> LB G Lq Pq E;
    (destruct qs as [|q qs]; [discriminate Lq|]); injection Lq as Lq; inversion_clear Pq as [|? ? Pl Pq']; cbn [map] in E; rewrite xs_cons, <- (app_assoc (ser q)) in E; cbn [map app].
  - destruct qs; [|discriminate Lq]. unfold later_got in E. cbn [flat_map app] in E. destruct y as [o w]. cbn [snd] in *. constructor; [|constructor].
    destruct (cut_last K Kok Kq C OK QOK HR _ _ _ _ _ _ _ _ _ Hc Pl LB S G E) as (E1 & _).
    destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & V). destruct (record_held K Kok Kq C cap OK QOK _ _ _ _ R G) as (r & Cm & F & Rc & _).
    rewrite V, E1 in Cm. exists (left K (o, w)), r, (skipn (offs o) (d_buf K w)). auto.
  - rewrite got_kept in E. cbn [i_steps i_idle i_end i_next] in *.
    assert (E' : (B ++ d_recvd K tr) ++ ((d ++ later_got K g tr2) ++ z) = ser q ++ xs (map ser qs) ++ v) by (rewrite <- E, <- !app_assoc; reflexivity).
    destruct (cut_kept K Kok Kq C kf OK QOK IO HR _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Pl LB S A N A' E') as (E1 & E2 & Ew). constructor.
    + assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). destruct (next_start K Q kf IO' cap c w d e' c' w' A N A') as (D & G' & _).
      destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & V). destruct (done_record _ _ _ R D G') as (tr1 & w1 & R1 & V1 & G1 & F1 & L1 & Rc1).
      destruct (record_held K Kok Kq C cap OK QOK _ _ _ _ R1 G1) as (r & Cm & F & Rc & _). rewrite V1, V, E1 in Cm.
      exists (d_buf K w), r, (skipn (offs LOut) (d_buf K w1)). rewrite <- F1, <- L1, <- Rc1. auto.
    + refine (IH eq_refl e' (d_buf K w ++ d) qs v z Ew Lc G Lq Pq' _). rewrite E2, <- !app_assoc. reflexivity.
Qed.

Variables (qs : list request) (B : octs) (e : exec K) (us : list bytes).
Hypotheses (Pq : Forall Plain qs) (Lq : length qs = S (length (x_kept e))) (LB : length B <= cap) (St : x_start e = begin K Q false B) (G : d_stat K (snd (x_end e)) = DBlk).
Hypotheses (X : Exe K Q (no_undo K) kf cap cap e) (W : Wrote K qs e us).

Theorem reads_records : Forall2 ReadAs qs (ends K e).
Proof.
  destruct W as (z & Ez). rewrite xs_app in Ez. unfold arrived in Ez. rewrite St, begin_buf in Ez. unfold Exe in X. rewrite St in X.
  exact (records_log _ _ _ _ _ X false B qs (xs us) z eq_refl LB G Lq Pq (eq_sym Ez)).
Qed.

(** ** Where the client's requests lie (IV419) *)
(** The octets of request number [n], as places of the client connection. *)
Definition span (n : nat) : nat * nat := (xlen n (map ser qs), xlen (S n) (map ser qs)).
Theorem read_span_at n q : nth_error qs n = Some q -> nth_error (readers K e) n = Some (RM (fst (span n)) (iv (fst (span n)) (snd (span n)))) /\ snd (span n) = fst (span n) + length (ser q) /\ fst (span n) < snd (span n).
Proof.
  intros E. destruct (reads_at K Kok Kq C kf OK QOK IO HR cap cap qs B e Hc Hc Pq Lq LB St G us X W) as (-> & _).
  assert (E' : nth_error (map ser qs) n = Some (ser q)) by (rewrite nth_error_map, E; reflexivity). unfold span. cbn [fst snd]. rewrite (cuts_nth _ _ _ _ E'), (xlen_next _ _ _ E').
  split; [reflexivity|]. split; [reflexivity|]. rewrite Forall_forall in Pq. pose proof (ser_not_nil q (proj1 (Pq q (nth_error_In _ _ E)))) as N. destruct (ser q); [contradiction|cbn; lia].
Qed.
Theorem spans_apart n m : n < m -> snd (span n) <= fst (span m).
Proof. intros L. exact (xlen_le _ _ _ L). Qed.

(** ** The evidence for the server connection (IV421) *)

(** IV-O380: what is said of the parser's flags, for each request read. *)
Definition FlagsRead : Prop := Forall2 (fun q w => FlagsOf q (d_flags K w)) qs (ends K e).
Hypothesis Fl : FlagsRead.

Lemma forall2_at {S T : Type} (P : S -> T -> Prop) l l' : Forall2 P l l' -> forall n x, nth_error l' n = Some x -> exists u, nth_error l n = Some u /\ P u x.
Proof. induction 1 as [|a c l l' H _ IH]; intros [|n] x E; try discriminate; [injection E as <-; exists a; auto|exact (IH _ _ E)]. Qed.

(** A message made from the record of number [n] is the decision on the
    client's request of number [n]. *)
Theorem decided_source n p h : Decided K e n h -> exists q a, nth_error qs n = Some q /\ Source K Kq C cap (p, h) q a.
Proof.
  intros (w & c & Ew & Rc & HD). destruct (forall2_at _ _ _ reads_records _ _ Ew) as (q & Eq & y & r & rest & Cm & F & Rc').
  destruct (forall2_at _ _ _ Fl _ _ Ew) as (q' & Eq' & Fq). rewrite Eq in Eq'. injection Eq' as <-. rewrite Rc' in Rc. injection Rc as <-.
  exists q, (HapOutput.fwd_request p (rec_from r (d_body K w))). split; [exact Eq|]. rewrite Forall_forall in Pq. destruct (Pq q (nth_error_In _ _ Eq)) as (Ok & Nc & _).
  split; [exact Ok|exact Nc|]. exists y, r, rest, (d_body K w). split; [exact Cm|]. split; [rewrite <- F; exact Fq|]. split; [exact HD|reflexivity].
Qed.

Theorem sourced s : xrun K e s -> exists rs, Sourced K Kq C cap (b_log (x_back s)) rs /\ Forall2 (fun n r => nth_error qs n = Some (fst r)) (x_who s) rs.
Proof.
  intros R. destruct (run_who K _ _ R) as (H & _). induction H as [|n [p h] who l Dn _ (rs & S & N)]; [exists []; split; constructor|].
  destruct (decided_source n p h Dn) as (q & a & Eq & Sq). exists ((q, a) :: rs). split; constructor; assumption.
Qed.
End READ.
