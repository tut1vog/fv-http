(** * DA21-DA27 (file DAH1): the event representation and HTTP/1.1

    An HTTP/1.1 hop of SDSyntax is a configuration [(cs, ce, me)]: write
    [i] is the byte range [[prev cs i, cs_i)], message [j] the range
    [[ms ce j, me_j)] (bytes [[me_j, ce_j)] are consumed but are not part
    of it); [hs], [gs] are head ends.  Well-formedness: [UWF], [DWF],
    [InRange].

    DA21 audit.  [h1rep_seq]: every H1-representable history has the
    sequential-stream shape [SeqHist]; the converse fails three ways,
    one for each constraint [SeqHist] lacks: receives start at 0
    ([seq_missing_start]), receives are ordered and disjoint
    ([seq_missing_order]), receives stay inside the sent bytes
    ([seq_missing_range]).

    DA22 [H1Rep]: H1-representable histories, stated on the history:
    sends are the blocks of an increasing end list; every receive is a
    nonempty interval inside the sent bytes; the first starts at 0; each
    starts at or after the end of the previous one.  This is a class of
    mathematically representable histories.  Reachability by an
    execution is a separate, stronger fact: [SDSynObs.exec_refexact]
    shows that the configuration of every [CompTrace] execution (under
    its contracts) is well formed, so with [ev_h1rep] it is in [H1Rep];
    the converse (every [H1Rep] history is produced by some execution) is
    not claimed.

    DA23 [ev]: configuration to history ([ev_h1rep]: lands in [H1Rep];
    its premises are well-formedness only).  DA24 [cs_of], [ce_of],
    [me_of]: history to configuration, defined on [H1Rep] ([h1rep_of]:
    the result is well formed).  DA25 round trips: [h1rep_of] gives
    [ev (of E) = E] exactly; [ev_roundtrip] gives back [cs] and [me]
    exactly, [ce] except its last entry, and the same carrier; [hs], [gs]
    and the last [ce] are lost ([ev_loses_ce]), and the loss changes no
    safety verdict ([ev_loss_harmless]).

    DA26 [h1_alpha_heq]: the two ways to the SD carrier, directly
    ([h1_w], [h1_r]) and through the history ([alpha (ev ...)]), agree up
    to extensional footprints.

    DA27 [evsafe_k3formula]: on [UWF], [DWF], [EvSafe (ev cs ce me)] is
    exactly the K3 formula; [evsafe_k3]: with [InRange] also
    [SDSpec.SmugglingFree]; [h1_nobv_k3]: and NoBV of the H1 carrier.
    [k3_needs_inrange]: [SmugglingFree] is vacuously true for a message
    beyond the sent bytes, where [EvSafe] and K3 fail; that is why the
    link to [SmugglingFree] (and SD's [smuggling_free_iff]) needs
    [InRange].  None of the premises mentions [EvSafe], K3 or NoBV. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDCorrespondence SDSyntax SDGenericH1 SDControls SDAudit SDSpec SDConsolidate
  DADefs DALogic DAEvent DAAbs.
From Stdlib Require Import List.
Import ListNotations.

(** ** Blocks of an end list *)
Definition blocks (cs : list nat) (n : nat) : list nat :=
  concat (map (fun i => repeat i (nth i cs 0 - prev cs i)) (seq 0 n)).
Definition tags_of (cs : list nat) : list nat := blocks cs (length cs).

Lemma blocks_S cs n : blocks cs (S n) = blocks cs n ++ repeat n (nth n cs 0 - prev cs n).
Proof. unfold blocks. rewrite seq_S, map_app, concat_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma blocks_len cs n : Incr cs -> n <= length cs -> length (blocks cs n) = prev cs n.
Proof.
  intros H. induction n as [|n IH]; intros L; [reflexivity|].
  rewrite blocks_S, length_app, repeat_length, IH by lia. pose proof (H n ltac:(lia)). cbn [prev]. lia.
Qed.

Lemma rep_nth (x k q y : nat) : nth_error (repeat x k) q = Some y <-> q < k /\ y = x.
Proof.
  revert q. induction k as [|k IH]; intros q; cbn.
  - destruct q; split; [discriminate|lia|discriminate|lia].
  - destruct q as [|q]; cbn.
    + split; [intros E; injection E as <-; split; [lia|reflexivity]|intros (_ & ->); reflexivity].
    + rewrite IH. lia.
Qed.

Lemma blocks_nth cs n : Incr cs -> n <= length cs ->
  forall p i, nth_error (blocks cs n) p = Some i <-> i < n /\ prev cs i <= p < nth i cs 0.
Proof.
  intros H. induction n as [|n IH]; intros L p i.
  - cbn. destruct p; split; [discriminate|lia|discriminate|lia].
  - rewrite blocks_S. pose proof (H n ltac:(lia)) as Hn.
    destruct (Nat.lt_ge_cases p (prev cs n)) as [Lp|Lp].
    + rewrite nth_error_app1 by (rewrite blocks_len by (exact H || lia); lia). rewrite IH by lia.
      split; intros (Li & A); [split; [lia|exact A]|].
      destruct (Nat.eq_dec i n) as [->|N]; [lia|]. split; [lia|exact A].
    + rewrite nth_error_app2 by (rewrite blocks_len by (exact H || lia); lia). rewrite blocks_len by (exact H || lia). rewrite rep_nth.
      split; [intros (Q & ->); split; lia|]. intros (Li & A).
      destruct (Nat.eq_dec i n) as [->|N]; [split; [lia|reflexivity]|].
      pose proof (incr_mono cs H i n ltac:(lia) ltac:(lia)). lia.
Qed.

Definition cnt (l : list nat) (i : nat) : nat := length (filter (fun t => t <=? i) l).

Lemma cnt_repeat x k i : cnt (repeat x k) i = (if x <=? i then k else 0).
Proof. unfold cnt. induction k as [|k IH]; cbn; destruct (x <=? i); cbn; auto. Qed.

Lemma cnt_all l i : (forall t, In t l -> t <= i) -> cnt l i = length l.
Proof.
  unfold cnt. induction l as [|x l IH]; intros A; [reflexivity|]. cbn.
  assert ((x <=? i) = true) as -> by (apply Nat.leb_le, A; left; reflexivity). cbn. rewrite IH; auto.
  intros t I. apply A. right. exact I.
Qed.

Lemma cnt_blocks cs n : Incr cs -> n <= length cs -> forall i, i < n -> cnt (blocks cs n) i = nth i cs 0.
Proof.
  intros H. induction n as [|n IH]; intros L i Li; [lia|].
  rewrite blocks_S. unfold cnt. rewrite filter_app, length_app. fold (cnt (blocks cs n) i). fold (cnt (repeat n (nth n cs 0 - prev cs n)) i).
  rewrite cnt_repeat. destruct (Nat.eq_dec i n) as [->|N].
  - rewrite Nat.leb_refl, cnt_all.
    + rewrite blocks_len by (exact H || lia). pose proof (H n ltac:(lia)). lia.
    + intros t I. apply In_nth_error in I as (p & E). apply blocks_nth in E as (Lt & _); [lia|exact H|lia].
  - assert ((n <=? i) = false) as -> by (apply Nat.leb_gt; lia). rewrite IH by lia. lia.
Qed.

Lemma sent_tags cs : Incr cs -> forall i p, nth_error (tags_of cs) p = Some i <-> i < length cs /\ prev cs i <= p < nth i cs 0.
Proof. intros H i p. apply blocks_nth; [exact H|lia]. Qed.

Lemma tags_len cs : Incr cs -> 0 < length cs -> length (tags_of cs) = nth (pred (length cs)) cs 0.
Proof.
  intros H L. unfold tags_of. rewrite blocks_len by (exact H || lia).
  destruct (length cs) as [|k]; [lia|reflexivity].
Qed.

Lemma tags_len0 cs : Incr cs -> length cs = 0 -> tags_of cs = [].
Proof. intros _ L. unfold tags_of. rewrite L. reflexivity. Qed.

(** ** DA22 *)
Definition SendsOf (E : hist) (cs : list nat) : Prop := Incr cs /\ nsend E = length cs /\ tags E = tags_of cs.

Definition H1Rep (E : hist) : Prop :=
  (exists cs, SendsOf E cs) /\
  (forall j r, nth_error (recvs E) j = Some r -> exists a l, 0 < l /\ r = seq a l /\ a + l <= length (tags E)) /\
  (forall r, nth_error (recvs E) 0 = Some r -> hd 0 r = 0) /\
  (forall j r r', nth_error (recvs E) j = Some r -> nth_error (recvs E) (S j) = Some r' -> hd 0 r + length r <= hd 0 r').

(** ** DA23 *)
Definition rint (a b : nat) : list nat := seq a (b - a).
Definition ev (cs ce me : list nat) : hist :=
  Hist (tags_of cs) (length cs) (map (fun j => rint (ms ce j) (nth j me 0)) (seq 0 (length me))).

Lemma hd_seq a l : 0 < l -> hd 0 (seq a l) = a.
Proof. destruct l; [lia|reflexivity]. Qed.

Lemma ev_recv cs ce me j r : nth_error (recvs (ev cs ce me)) j = Some r -> j < length me /\ r = rint (ms ce j) (nth j me 0).
Proof. cbn. intros E. destruct (nth_seq_inv _ _ _ _ E) as (L & ->). auto. Qed.

Lemma ev_recv' cs ce me j : j < length me -> nth_error (recvs (ev cs ce me)) j = Some (rint (ms ce j) (nth j me 0)).
Proof. intros L. cbn. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (length me)); [reflexivity|lia]. Qed.

Theorem ev_h1rep cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me -> H1Rep (ev cs ce me).
Proof.
  intros (I & _) (L1 & L2 & D) R. split; [|split; [|split]].
  - exists cs. split; [exact I|split; reflexivity].
  - intros j r E. apply ev_recv in E as (Lj & ->). destruct (D j Lj) as (D1 & D2 & D3). destruct (R j Lj) as (R1 & R2).
    exists (ms ce j), (nth j me 0 - ms ce j). split; [lia|split; [reflexivity|]]. cbn [tags ev]. rewrite tags_len by assumption. lia.
  - intros r E. apply ev_recv in E as (Lj & ->). destruct (D 0 Lj) as (D1 & D2 & _). unfold rint. rewrite hd_seq by lia. reflexivity.
  - intros j r r' E E'. apply ev_recv in E as (Lj & ->), E' as (Lj' & ->).
    destruct (D j Lj) as (D1 & D2 & D3), (D (S j) Lj') as (D1' & D2' & _). unfold rint. rewrite length_seq, !hd_seq by lia.
    unfold ms in *. cbn [prev] in *. lia.
Qed.

(** ** DA24 *)
Definition cs_of (E : hist) : list nat := map (cnt (tags E)) (seq 0 (nsend E)).
Definition me_of (E : hist) : list nat := map (fun r => hd 0 r + length r) (recvs E).
Definition ce_of (E : hist) : list nat :=
  map (fun j => match nth_error (recvs E) (S j) with
                | Some r' => hd 0 r'
                | None => hd 0 (nth j (recvs E) []) + length (nth j (recvs E) []) end)
      (seq 0 (length (recvs E))).

Lemma nth_map_seq {B} (f : nat -> B) n j d : j < n -> nth j (map f (seq 0 n)) d = f j.
Proof. intros L. apply nth_error_nth. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j n); [reflexivity|lia]. Qed.

Lemma cs_of_eq E cs : SendsOf E cs -> cs_of E = cs.
Proof.
  intros (I & N & T). unfold cs_of. rewrite T, N. apply nth_error_ext. intros k.
  rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec k (length cs)) as [L|L]; cbn.
  - unfold tags_of; rewrite cnt_blocks by (exact I || lia). symmetry. apply nth_error_nth', L.
  - symmetry. apply nth_error_None. exact L.
Qed.

Lemma me_of_nth E j r : nth_error (recvs E) j = Some r -> nth j (me_of E) 0 = hd 0 r + length r.
Proof. intros Ej. apply nth_error_nth. unfold me_of. rewrite nth_error_map, Ej. reflexivity. Qed.

Lemma ce_of_nth E j r : nth_error (recvs E) j = Some r ->
  nth j (ce_of E) 0 = match nth_error (recvs E) (S j) with Some r' => hd 0 r' | None => hd 0 r + length r end.
Proof.
  intros Ej. assert (Lj : j < length (recvs E)) by (apply nth_error_Some; rewrite Ej; discriminate).
  unfold ce_of. rewrite nth_map_seq by exact Lj. rewrite (nth_error_nth (recvs E) j [] Ej). reflexivity.
Qed.

Lemma ms_of E j r : H1Rep E -> nth_error (recvs E) j = Some r -> ms (ce_of E) j = hd 0 r.
Proof.
  intros (_ & _ & Z & _) Ej. destruct j as [|j]; [symmetry; exact (Z r Ej)|].
  unfold ms. cbn [prev]. assert (Lj : j < length (recvs E)) by (assert (S j < length (recvs E)) by (apply nth_error_Some; rewrite Ej; discriminate); lia).
  destruct (nth_error (recvs E) j) as [r0|] eqn:E0; [|apply nth_error_None in E0; lia].
  rewrite (ce_of_nth E j r0 E0), Ej. reflexivity.
Qed.

Theorem h1rep_of E : H1Rep E ->
  UWF (cs_of E) (cs_of E) /\ DWF (ce_of E) (me_of E) (me_of E) /\ InRange (cs_of E) (me_of E) /\
  ev (cs_of E) (ce_of E) (me_of E) = E.
Proof.
  intros Rp. pose proof Rp as ((cs & (I & N & T)) & R & Z & O). rewrite (cs_of_eq E cs (conj I (conj N T))).
  assert (Lme : length (me_of E) = length (recvs E)) by (unfold me_of; apply length_map).
  assert (Lce : length (ce_of E) = length (recvs E)) by (unfold ce_of; rewrite length_map; apply length_seq).
  assert (G : forall j, j < length (recvs E) -> exists a l, 0 < l /\ nth_error (recvs E) j = Some (seq a l) /\ a + l <= length (tags E) /\
             ms (ce_of E) j = a /\ nth j (me_of E) 0 = a + l /\ a + l <= nth j (ce_of E) 0).
  { intros j Lj. destruct (nth_error (recvs E) j) as [r|] eqn:Ej; [|apply nth_error_None in Ej; lia].
    destruct (R j r Ej) as (a & l & Ll & -> & Al). exists a, l.
    rewrite (ms_of E j _ Rp Ej), (me_of_nth E j _ Ej), (ce_of_nth E j _ Ej), hd_seq, length_seq by exact Ll.
    split; [exact Ll|split; [reflexivity|split; [exact Al|split; [reflexivity|split; [reflexivity|]]]]].
    destruct (nth_error (recvs E) (S j)) as [r'|] eqn:Ej'; [|lia].
    pose proof (O j _ r' Ej Ej') as Oj. rewrite hd_seq, length_seq in Oj by exact Ll. exact Oj. }
  split; [|split; [|split]].
  - split; [exact I|split; [reflexivity|]]. intros i Li. pose proof (I i Li). lia.
  - split; [lia|split; [reflexivity|]]. intros j Lj. rewrite Lme in Lj.
    destruct (G j Lj) as (a & l & Ll & _ & _ & -> & -> & C). lia.
  - intros j Lj. rewrite Lme in Lj. destruct (G j Lj) as (a & l & Ll & _ & Al & _ & -> & _).
    assert (Lc : 0 < length cs).
    { destruct (length cs) eqn:Z0; [|lia]. rewrite T, tags_len0 in Al by assumption. cbn in Al. lia. }
    split; [exact Lc|]. rewrite T, tags_len in Al by assumption. exact Al.
  - assert (Rv : map (fun j => rint (ms (ce_of E) j) (nth j (me_of E) 0)) (seq 0 (length (me_of E))) = recvs E).
    { apply nth_error_ext. intros k. rewrite nth_error_map, nth_error_seq, Lme.
      destruct (Nat.ltb_spec k (length (recvs E))) as [Lk|Lk].
      - destruct (G k Lk) as (a & l & Ll & Ek & _ & Ms & Me & _). rewrite Ek. cbn. rewrite Ms, Me. unfold rint. f_equal. f_equal. lia.
      - symmetry. apply nth_error_None. exact Lk. }
    unfold ev. rewrite Rv, <- T, <- N. destruct E. reflexivity.
Qed.

(** ** DA25 *)
Lemma map_nth_id (l : list nat) : map (fun j => nth j l 0) (seq 0 (length l)) = l.
Proof.
  apply nth_error_ext. intros k. rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec k (length l)) as [L|L]; cbn; [symmetry; apply nth_error_nth', L|symmetry; apply nth_error_None, L].
Qed.

Theorem ev_roundtrip cs hs ce me gs : UWF cs hs -> DWF ce me gs ->
  cs_of (ev cs ce me) = cs /\ me_of (ev cs ce me) = me /\
  (forall j, S j < length me -> nth j (ce_of (ev cs ce me)) 0 = nth j ce 0) /\
  h1_r (ce_of (ev cs ce me)) (me_of (ev cs ce me)) = h1_r ce me.
Proof.
  intros (I & _) (L1 & L2 & D).
  assert (Me : me_of (ev cs ce me) = me).
  { unfold me_of, ev. cbn [recvs]. rewrite map_map. rewrite <- (map_nth_id me) at 2. apply map_ext_in.
    intros j Ij. apply in_seq in Ij. destruct (D j ltac:(lia)) as (D1 & D2 & _). unfold rint. rewrite hd_seq, length_seq by lia. lia. }
  assert (Ce : forall j, S j < length me -> nth j (ce_of (ev cs ce me)) 0 = nth j ce 0).
  { intros j Lj. rewrite (ce_of_nth (ev cs ce me) j _ (ev_recv' cs ce me j ltac:(lia))), (ev_recv' cs ce me (S j) Lj).
    destruct (D (S j) Lj) as (D1 & D2 & _). unfold rint. rewrite hd_seq by lia. reflexivity. }
  split; [apply cs_of_eq; split; [exact I|split; reflexivity]|]. split; [exact Me|]. split; [exact Ce|].
  unfold h1_r. rewrite Me. apply map_ext_in. intros j Ij. apply in_seq in Ij.
  assert (Ms : ms (ce_of (ev cs ce me)) j = ms ce j).
  { destruct j as [|j]; [reflexivity|]. unfold ms. cbn [prev]. apply Ce. lia. }
  rewrite Ms. reflexivity.
Qed.

Theorem ev_loses_ce : ev [2] [2] [2] = ev [2] [3] [2] /\ DWF [2] [2] [2] /\ DWF [3] [2] [2].
Proof.
  split; [reflexivity|]. split; (split; [reflexivity|split; [reflexivity|]]; intros j L; destruct j as [|j]; cbn in *; lia).
Qed.

(** ** DA26 *)
Lemma f2_map {A B} (P : B -> B -> Prop) (f g : A -> B) l : (forall x, In x l -> P (f x) (g x)) -> Forall2 P (map f l) (map g l).
Proof. induction l as [|x l IH]; intros H; constructor; [apply H; left; reflexivity|apply IH; intros y I; apply H; right; exact I]. Qed.

Theorem h1_alpha_heq cs hs ce me gs : UWF cs hs -> DWF ce me gs ->
  HopEq (alpha (ev cs ce me)) (SDTrans.Hop (h1_w cs) (h1_r ce me)).
Proof.
  intros (I & _) (L1 & L2 & D). split.
  - cbn [alpha hw ev nsend]. unfold h1_w. apply f2_map. intros i Ii. apply in_seq in Ii.
    pose proof (I i ltac:(lia)) as Hi. split; [reflexivity|split].
    + cbn. symmetry. apply (proj1 (firstof_iff (ev cs ce me) i (prev cs i))). split.
      * unfold Sent. cbn [tags ev]. apply sent_tags; [exact I|lia].
      * intros q' Lq S. unfold Sent in S. cbn [tags ev] in S. apply sent_tags in S; [lia|exact I].
    + intros u. cbn. unfold Sent. cbn [tags ev]. rewrite sent_tags by exact I. unfold iv. lia.
  - cbn [alpha hr ev recvs]. rewrite map_map. unfold h1_r. apply f2_map. intros j Ij. apply in_seq in Ij.
    destruct (D j ltac:(lia)) as (D1 & D2 & _). unfold rof, rint. split; cbn [r_anchor r_foot].
    + apply hd_seq. lia.
    + intros u. rewrite in_seq. unfold iv. lia.
Qed.

(** ** DA27 *)
Lemma ev_domain cs hs ce me gs : UWF cs hs -> DWF ce me gs -> DTags (ev cs ce me) /\ DRecv (ev cs ce me).
Proof.
  intros (I & _) (_ & _ & D). split.
  - intros i q S. unfold Sent in S. cbn [tags ev] in S |- *. apply sent_tags in S as (Li & _); [exact Li|exact I].
  - intros j r E Er. apply ev_recv in E as (Lj & ->). destruct (D j Lj) as (D1 & D2 & _).
    unfold rint in Er. destruct (nth j me 0 - ms ce j) eqn:X; [lia|discriminate].
Qed.

Theorem h1_nobv_k3 cs ce me gs : DWF ce me gs ->
  (NoBV (SDTrans.Hop (h1_w cs) (h1_r ce me)) <-> K3Formula cs ce me).
Proof.
  intros Dw. pose proof Dw as (_ & _ & D). assert (Ne : forall j, j < length me -> ms ce j < nth j me 0) by (intros j Lj; destruct (D j Lj); lia).
  rewrite <- (h1_si_formula cs ce me Ne). unfold NoBV, HopSI. cbn [hw hr].
  pose proof (h1_exclusive _ _ _ Dw). tauto.
Qed.

Theorem evsafe_k3formula cs hs ce me gs : UWF cs hs -> DWF ce me gs ->
  (EvSafe (ev cs ce me) <-> K3Formula cs ce me).
Proof.
  intros U D. destruct (ev_domain cs hs ce me gs U D) as (Dt & Dr).
  rewrite (evsafe_iff _ Dt Dr), <- (h1_nobv_k3 cs ce me gs D).
  pose proof (h1_alpha_heq cs hs ce me gs U D) as Q.
  split; [exact (nobv_respects _ _ Q)|exact (nobv_respects _ _ (heq_sym _ _ Q))].
Qed.

Theorem evsafe_k3 cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  (EvSafe (ev cs ce me) <-> SmugglingFree cs ce me).
Proof.
  intros U D R. rewrite (evsafe_k3formula cs hs ce me gs U D), (smuggling_free_iff cs hs ce me gs U D R). reflexivity.
Qed.

Theorem nobv_k3 cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  (NoBV (SDTrans.Hop (h1_w cs) (h1_r ce me)) <-> SmugglingFree cs ce me).
Proof.
  intros U D R. rewrite (h1_nobv_k3 cs ce me gs D), (smuggling_free_iff cs hs ce me gs U D R). reflexivity.
Qed.

Theorem k3_needs_inrange : UWF [] [] /\ DWF [1] [1] [1] /\ ~ InRange [] [1] /\
  SmugglingFree [] [1] [1] /\ ~ EvSafe (ev [] [1] [1]) /\ ~ K3Formula [] [1] [1].
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - split; [intros j L; cbn in L; lia|split; [reflexivity|intros i L; cbn in L; lia]].
  - split; [reflexivity|split; [reflexivity|]]. intros j L. destruct j as [|j]; cbn in *; lia.
  - intros R. destruct (R 0 ltac:(cbn; lia)) as (L & _). cbn in L. lia.
  - intros j _ i k (Li & _). cbn in Li. lia.
  - intros S. destruct (S 0 [0] eq_refl) as (i & (r & E & _ & A) & _). cbn in E. injection E as <-.
    specialize (A 0 (or_introl eq_refl)). unfold Sent in A. cbn in A. discriminate A.
  - intros K. destruct (K 0 ltac:(cbn; lia)) as (i & Li & _). cbn in Li. lia.
Qed.

Theorem ev_loss_harmless cs hs ce ce' me gs gs' : UWF cs hs -> DWF ce me gs -> DWF ce' me gs' ->
  ev cs ce me = ev cs ce' me -> (K3Formula cs ce me <-> K3Formula cs ce' me).
Proof.
  intros U D D' E. rewrite <- (evsafe_k3formula cs hs ce me gs U D), <- (evsafe_k3formula cs hs ce' me gs' U D'), E. reflexivity.
Qed.

(** ** DA21 *)
Theorem h1rep_seq E : H1Rep E -> SeqHist E.
Proof.
  intros ((cs & I & N & T) & R & _ & _). split.
  - exists (map (fun i => nth i cs 0 - prev cs i) (seq 0 (length cs))). rewrite N.
    split; [rewrite length_map; apply length_seq|split].
    + intros i Li. rewrite nth_map_seq by exact Li. pose proof (I i Li). lia.
    + rewrite T. unfold tags_of, blocks. f_equal. apply map_ext_in. intros i Ii. apply in_seq in Ii.
      rewrite nth_map_seq by lia. reflexivity.
  - intros j r Ej. destruct (R j r Ej) as (a & l & L & E' & _). exists a, l. split; assumption.
Qed.

Ltac seq_one n :=
  split; [exists [n]; split; [reflexivity|split; [intros i Li; cbn in Li; assert (i = 0) as -> by lia; cbn; lia|reflexivity]]|].

Theorem seq_missing_start : exists E, SeqHist E /\ ~ H1Rep E.
Proof.
  exists (Hist [0; 0] 1 [[1]]). split.
  - seq_one 2. intros j r E. destruct j as [|j]; cbn in E; [injection E as <-; exists 1, 1; split; [lia|reflexivity]|destruct j; discriminate].
  - intros (_ & _ & Z & _). specialize (Z [1] eq_refl). discriminate Z.
Qed.

Theorem seq_missing_order : exists E, SeqHist E /\ ~ H1Rep E.
Proof.
  exists (Hist [0; 0] 1 [[0; 1]; [0; 1]]). split.
  - seq_one 2. intros j r E. destruct j as [|[|j]]; cbn in E; [injection E as <-|injection E as <-|destruct j; discriminate];
      exists 0, 2; split; [lia|reflexivity|lia|reflexivity].
  - intros (_ & _ & _ & O). specialize (O 0 _ _ eq_refl eq_refl). cbn in O. lia.
Qed.

Theorem seq_missing_range : exists E, SeqHist E /\ ~ H1Rep E.
Proof.
  exists (Hist [0] 1 [[0; 1]]). split.
  - seq_one 1. intros j r E. destruct j as [|j]; cbn in E; [injection E as <-; exists 0, 2; split; [lia|reflexivity]|destruct j; discriminate].
  - intros (_ & R & _ & _). destruct (R 0 _ eq_refl) as (a & l & _ & E & A). cbn in A.
    destruct l as [|[|[|l]]]; cbn in E; try discriminate; injection E as -> ; lia.
Qed.
