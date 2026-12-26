(** * SD-II-O, second round (file SORead): where each response the client records comes from

    SDII-F107 found that [HSAttrib.ExceptionAttrib] compares the client's
    record with the server's decisions by value at the same index: two
    responses equal in content cannot be told apart, and an instance read
    for one request and recorded under another is not seen
    ([SOCtl.exception_values]).  The review of the first round also
    noted that [SOCtl.swap_r7p]'s record swaps the order of the reads
    themselves; a swap of the request a response is recorded under, with
    the reads in their normal order, was still to be expressed.

    Here every response the client records is read off the run of the
    whole connection with the octets it was parsed from (SD353-B): a
    labelled run [STRun] of [HFMulti.Steady], each step labelled by a
    function of the two states ([jlab]); the label of a step that records
    a response says the request it is recorded under (the client's
    [c_owner]) and the octets it took, [cpos] before and after.  The
    client's records in time order are [recs].

    [inst_source] (SD353-C): on every run of a whole connection that the
    client still reads, each response recorded under request [i] (one
    whose group is complete) was parsed from octets inside the server's
    text of the [i]-th group: after the texts [v0] of the groups before
    it ([HFMulti.GTexts]) and within [v1 = v0 ++ w], [w] the text the
    server wrote for group [i] ([HFDuplex.Wrote], [inst_group]).  The
    server decided that group for its [i]-th log entry
    ([HFMulti.group_interval]).  So the instance a request gets is the one
    produced for it, not one equal to it: the source is a matter of
    octets and places, not of values.

    [InstSrc] is the same statement on abstract records: a list of the
    groups' spans and the client's records, in time order, each with its
    request and span.  [owner_swap]: with the reads in their normal order
    and the two requests' records swapped, the values under each request
    can be the same ([swap_values]), and [InstSrc] fails. *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFDuplex HFMulti.
Import ListNotations.

Definition cpos (k : cconn) : nat := length (c_all k) - length (c_in k).

Inductive jev := JRec (i a e : nat) | JNone.

Definition jlab (b b' : cconn * sconn) : jev :=
  match nth_error (c_got (fst b')) (length (c_got (fst b))) with
  | Some (i, _) => JRec i (cpos (fst b)) (cpos (fst b'))
  | None => JNone
  end.

Inductive STRun (c : ccfg) (d : scfg) : list jev -> cconn * sconn -> Prop :=
| ST_here : STRun c d [] jfresh
| ST_step l b b' : STRun c d l b -> JStep c d b b' -> s_done (snd b') <= length (c_sent (fst b')) -> STRun c d (l ++ [jlab b b']) b'.

Theorem strun_steady c d l b : STRun c d l b -> Steady c d b.
Proof. induction 1 as [|l b b' _ IH H Dn]; [apply SY_here|exact (SY_step _ _ _ _ IH H Dn)]. Qed.

Theorem steady_strun c d b : Steady c d b -> exists l, STRun c d l b.
Proof.
  induction 1 as [|b b' _ [l IH] H Dn]; [exists []; apply ST_here|].
  exists (l ++ [jlab b b']). exact (ST_step _ _ _ _ _ IH H Dn).
Qed.

Definition recs (l : list jev) : list (nat * nat * nat) :=
  flat_map (fun x => match x with JRec i a e => [(i, a, e)] | JNone => [] end) l.

Lemma recs_snoc l x : recs (l ++ [x]) = recs l ++ match x with JRec i a e => [(i, a, e)] | JNone => [] end.
Proof. unfold recs. rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.

(** ** Facts of a step *)
Lemma says_cut ro e m x r x' c : ClientSays ro e m x (CRead r x' c) -> exists u, x = u ++ x' /\ u <> [].
Proof.
  intros H. destruct (client_reads _ _ _ _ _ _ _ H) as [(u & E & U)|(_ & _ & -> & _)].
  - exists u. split; [exact E|exact (proj1 (U false))].
  - exists x. split; [symmetry; apply app_nil_r|]. intros ->. inversion H; subst. eapply resp_nonempty; eassumption.
Qed.

Lemma reads_back c k k' : KStep c k k' -> reads k' -> reads k.
Proof.
  unfold reads. intros H Rk.
  destruct H as [y ? ?|e ? ?|q u cl M ? ? ? ? ?|v u Rd ?|q os r x' k0 Rd ? ? ?|q os r x' k0 Rd ? ? ?|q os st x' Rd ? ? ?|n Rd ? ? ?|M|];
    cbn [c_mode] in *; auto; try (left; exact M); destruct Rk as [E|E]; discriminate E.
Qed.

Lemma suffix_len k : (exists u, c_all k = u ++ c_in k) -> length (c_in k) <= length (c_all k).
Proof. intros (u & E). rewrite E, length_app. lia. Qed.

Lemma cpos_app k u : c_all k = u ++ c_in k -> cpos k = length u.
Proof. intros E. unfold cpos. rewrite E, length_app. lia. Qed.

Lemma skipped_cut m x st x' : Skipped m x st x' -> exists u, x = u ++ x'.
Proof.
  intros Sk. destruct Sk as (minor & rs & fs & x1 & b & tr & Hh & B & _). destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (v & E & _). remember CKeep as ck eqn:Ek.
  destruct B as [? _|? _ _|? _ _ _ _|? _ _ _ _ _|? ? ? ? f _ _ _ Bd]; try discriminate Ek; [exists v; exact E|].
  destruct (body_cut _ _ _ _ _ _ _ _ Bd) as (w & -> & _). exists (v ++ w). rewrite E, <- app_assoc. reflexivity.
Qed.

Lemma kstep_cpos c k k' : KInv c k -> KStep c k k' -> cpos k <= cpos k'.
Proof.
  intros KI H. pose proof (suffix_len _ (ki_suffix _ _ KI)) as L. unfold cpos in *.
  destruct H as [y ? ?|e ? ?|q u cl ? ? ? ? ? ?|v u ? ?|q os r x' k0 ? ? Cs ?|q os r x' k0 ? ? Cs ?|q os st x' ? ? ? Sk|n ? ? ? ?|?|];
    cbn [c_all c_in length] in *; rewrite ?length_app; try lia.
  - destruct (says_cut _ _ _ _ _ _ _ Cs) as (u & E & _). rewrite E, length_app in L |- *. lia.
  - destruct (says_cut _ _ _ _ _ _ _ Cs) as (u & E & _). rewrite E, length_app in L |- *. lia.
  - destruct (skipped_cut _ _ _ _ Sk) as (u & E). destruct (interim_up (offers_upgrade q) st); cbn [c_all c_in]; rewrite E, length_app in L |- *; lia.
Qed.

Lemma itext_nil m p : IText m [] p -> p = [].
Proof. intros T. remember [] as l0 eqn:El. destruct T as [|l p0 r u k0 _ _ _ _]; [reflexivity|destruct l; discriminate El]. Qed.

Lemma got_of_none i l : (forall j r, In (j, r) l -> j < i) -> got_of i l = [].
Proof.
  intros H. unfold got_of. destruct (filter (fun p => Nat.eqb (fst p) i) l) as [|[j r] t] eqn:E; [reflexivity|].
  assert (I : In (j, r) (filter (fun p => Nat.eqb (fst p) i) l)) by (rewrite E; left; reflexivity).
  apply filter_In in I as [I B]. apply Nat.eqb_eq in B. cbn in B. subst j. specialize (H _ _ I). lia.
Qed.

(** Where the client starts a group: right after the texts of the
    groups before it, with nothing of this one read. *)
Lemma owner_start c d k s : Steady c d (k, s) -> Framings k s -> reads k -> (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  exists v1, GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) v1 /\ c_all k = v1 ++ c_in k.
Proof.
  intros Sy F Rk Lt. destruct (steady_xinv _ _ _ Sy F Rk) as (V0 & pre & E & G & Z & I). cbn [fst snd] in *.
  exists V0. split; [exact G|]. rewrite E. f_equal.
  assert (Ep : pre = []).
  { destruct (nth_error (vgroups s) (c_owner k)) as [ws|] eqn:Nw; [|apply Z; first [exact Nw|reflexivity]].
    pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (_ & Rs & _).
    destruct (steady_minv _ _ _ Sy F) as (_ & Po & _). cbn [fst snd] in Po.
    pose proof (vgroups_len _ _ _ Rs (steady_done _ _ _ _ Sy) Po) as Lv.
    assert (Lo : c_owner k < length (vgroups s)) by (apply nth_error_Some; congruence).
    destruct (nth_error (c_sent k) (c_owner k)) as [q|] eqn:Nq; [|apply nth_error_None in Nq; exfalso; lia].
    assert (It : IText (req_method q) (firstn (length (got_of (c_owner k) (c_got k))) ws) pre) by (apply I; first [exact Nw|exact Nq|reflexivity]). rewrite (got_of_none _ _ Lt) in It. cbn in It. exact (itext_nil _ _ It). }
  rewrite Ep. reflexivity.
Qed.

Definition RecOK (k : cconn) (s : sconn) (i a e : nat) : Prop :=
  i <= c_owner k /\ S i <= length (c_sent k) /\ i <= vdone s /\
  (exists v0, GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\ Begins v0 (c_all k) /\ length v0 <= a) /\
  a < e /\ e <= cpos k /\
  (i < c_owner k -> exists v1, GTexts (firstn (S i) (c_sent k)) (firstn (S i) (vgroups s)) v1 /\ Begins v1 (c_all k) /\ e <= length v1).

Lemma firstn_grows {A : Type} n (l l' : list A) : n <= length l -> Grows l l' -> firstn n l' = firstn n l.
Proof. intros L (t & ->). exact (firstn_app_le _ _ _ L). Qed.

Lemma begins_grows x y y' : Begins x y -> Grows y y' -> Begins x y'.
Proof. intros (b & ->) (t & ->). exists (b ++ t). rewrite app_assoc. reflexivity. Qed.

Lemma grows_len {A : Type} (l l' : list A) : Grows l l' -> length l <= length l'.
Proof. intros (t & ->). rewrite length_app. lia. Qed.

Lemma firstn_stable {A : Type} n (l l' : list A) : (forall j, j < n -> nth_error l' j = nth_error l j) -> firstn n l' = firstn n l.
Proof.
  revert l l'. induction n as [|n IH]; intros l l' H; [reflexivity|].
  destruct l as [|x l], l' as [|x' l']; cbn; [reflexivity| |pose proof (H 0 ltac:(lia)) as E; discriminate E|].
  - pose proof (H 0 ltac:(lia)) as E. discriminate E.
  - pose proof (H 0 ltac:(lia)) as E. cbn in E. injection E as ->. f_equal. apply IH. intros j L. exact (H (S j) ltac:(lia)).
Qed.

(** A client step: what it records, how far the place of the first
    waiting request moves. *)
Lemma kstep_got c k k' : KInv c k -> KStep c k k' ->
  (c_got k' = c_got k /\ (c_owner k' = c_owner k \/ c_owner k' = S (c_owner k))) \/
  (exists r q os x' ck, reads k /\ c_wait k = q :: os /\ ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' ck) /\
     c_in k' = x' /\ c_all k' = c_all k /\ c_sent k' = c_sent k /\ c_got k' = c_got k ++ [(c_owner k, r)] /\
     (c_owner k' = c_owner k \/ c_owner k' = S (c_owner k))).
Proof.
  intros KI H. destruct (ki_waits _ _ KI) as (done & Wd). assert (Lw : length (c_wait k) <= length (c_sent k)) by (rewrite Wd, length_app; lia).
  unfold c_owner.
  destruct H as [y ? ?|e ? ?|q u cl ? ? ? ? ? ?|v u ? ?|q os r x' k0 Rd Ew Cs ?|q os r x' k0 Rd Ew Cs ?|q os st x' ? Ew ? ?|n ? Ew ? ?|?|];
    cbn [c_got c_sent c_wait c_in c_all] in *.
  - left. split; [reflexivity|left; reflexivity].
  - left. split; [reflexivity|left; reflexivity].
  - left. split; [reflexivity|left; rewrite !length_app; cbn [length]; lia].
  - left. split; [reflexivity|left; reflexivity].
  - right. exists r, q, os, x', k0. repeat split; auto.
  - right. exists r, q, os, x', k0. repeat split; auto. right. rewrite Ew in Lw |- *. cbn [length] in *. lia.
  - left. destruct (interim_up (offers_upgrade q) st); cbn [c_got c_sent c_wait]; (split; [reflexivity|]); [left; reflexivity|right; rewrite Ew in Lw |- *; cbn [length] in *; lia].
  - left. split; [reflexivity|left; rewrite Ew; reflexivity].
  - left. split; [reflexivity|left; reflexivity].
  - left. split; [reflexivity|left; reflexivity].
Qed.

Lemma recok_step k s k' s' i a e : RecOK k s i a e -> Grows (c_sent k) (c_sent k') ->
  vdone s <= vdone s' -> (forall j, j < vdone s -> nth_error (vgroups s') j = nth_error (vgroups s) j) -> Grows (c_all k) (c_all k') ->
  cpos k <= cpos k' -> c_owner k <= c_owner k' -> c_owner k <= vdone s ->
  (i < c_owner k' -> i < c_owner k \/ exists v1, GTexts (firstn (S i) (c_sent k')) (firstn (S i) (vgroups s')) v1 /\ Begins v1 (c_all k') /\ cpos k <= length v1) ->
  RecOK k' s' i a e.
Proof.
  intros Ok Gs Vd Vs Ga Cp Ow Ov Ow'. pose proof Ok as (Lo & Ls & Ld & (v0 & G0 & B0 & L0) & Ae & Ec & V1).
  split; [lia|]. split; [pose proof (grows_len _ _ Gs); lia|]. split; [lia|].
  split; [exists v0; rewrite (firstn_grows i (c_sent k) (c_sent k') ltac:(lia) Gs), (firstn_stable i (vgroups s) (vgroups s') (fun j L => Vs j ltac:(lia))); split; [exact G0|split; [exact (begins_grows _ _ _ B0 Ga)|exact L0]]|].
  split; [exact Ae|]. split; [lia|]. intros L. destruct (Ow' L) as [L'|(v1 & G1 & B1 & L1)].
  - destruct (V1 L') as (v1 & G1 & B1 & L1). exists v1.
    rewrite (firstn_grows _ _ _ Ls Gs), (firstn_stable (S i) (vgroups s) (vgroups s') (fun j L => Vs j ltac:(lia))). split; [exact G1|split; [exact (begins_grows _ _ _ B1 Ga)|exact L1]].
  - exists v1. split; [exact G1|]. split; [exact B1|lia].
Qed.

Lemma jlab_same b b' : c_got (fst b') = c_got (fst b) -> jlab b b' = JNone.
Proof. intros E. unfold jlab. rewrite E. replace (nth_error (c_got (fst b)) (length (c_got (fst b)))) with (@None (nat * response)) by (symmetry; apply nth_error_None; lia). reflexivity. Qed.

(** The invariant: every response recorded so far was parsed from octets
    after the texts of the groups before its request, and, once its
    group is complete, within the text of that group. *)
Theorem recs_ok c d l b : STRun c d l b -> Framings (fst b) (snd b) -> reads (fst b) -> forall i a e, In (i, a, e) (recs l) -> RecOK (fst b) (snd b) i a e.
Proof.
  induction 1 as [|l b b' T IH H Dn]; intros F Rk i a e I; [cbn in I; contradiction|].
  pose proof (strun_steady _ _ _ _ T) as Sy. pose proof (SY_step _ _ _ _ Sy H Dn) as Sy'.
  pose proof (framings_back _ _ _ _ H F) as F0.
  destruct (jstep_kept _ _ _ _ H) as (_ & Gd & Gs & Ow & _). destruct (jstep_streams _ _ _ _ H) as (Ga & _ & _).
  destruct b as [k s], b' as [k' s']. cbn [fst snd] in *.
  pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (Rk0 & Rs0 & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk0) as KI.
  destruct (steady_minv _ _ _ Sy F0) as (_ & _ & Ov & _). cbn [fst snd] in Ov.
  rewrite recs_snoc in I.
  inversion H as [k0 k1 s0 S1 B1 F1|k0 s0 s1 S1 B1 F1]; subst.
  - (* a client step *)
    pose proof (reads_back _ _ _ S1 Rk) as Rk'. pose proof (kstep_cpos _ _ _ KI S1) as Cp.
    pose proof (kstep_got _ _ _ KI S1) as Kg.
    assert (Ow1 : c_owner k' = c_owner k \/ c_owner k' = S (c_owner k)) by (destruct Kg as [(_ & O)|(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O)]; exact O).
    assert (St : c_owner k' = S (c_owner k) -> exists v1, GTexts (firstn (c_owner k') (c_sent k')) (firstn (c_owner k') (vgroups s')) v1 /\ c_all k' = v1 ++ c_in k').
    { intros E. apply (owner_start _ _ _ _ Sy' F Rk). intros j r Ij.
      destruct Kg as [(Eg & _)|(r0 & q & os & x' & ck & _ & _ & _ & _ & _ & _ & Eg & _)]; rewrite Eg in Ij.
      - destruct (ki_owns _ _ KI _ _ Ij) as [_ L]. lia.
      - apply in_app_or in Ij as [Ij|[Ij|[]]]; [destruct (ki_owns _ _ KI _ _ Ij) as [_ L]; lia|injection Ij as <- <-; lia]. }
    assert (Keep : forall i a e, RecOK k s' i a e -> i <= c_owner k -> RecOK k' s' i a e).
    { intros i0 a0 e0 Ok L0. apply (recok_step _ _ _ _ _ _ _ Ok Gs (le_n _) (fun j _ => eq_refl) Ga Cp Ow Ov). intros L.
      destruct (Nat.eq_dec i0 (c_owner k)) as [->|Ne]; [|left; lia]. right.
      destruct Ow1 as [E|E]; [lia|]. destruct (St E) as (v1 & G1 & E1). exists v1. rewrite <- E. split; [exact G1|].
      split; [exists (c_in k'); exact E1|]. rewrite <- (cpos_app _ _ E1). exact Cp. }
    apply in_app_or in I as [I|I].
    + pose proof (IH F0 Rk' _ _ _ I) as Ok. exact (Keep _ _ _ Ok (proj1 Ok)).
    + destruct Kg as [(Eg & _)|(r & q & os & x' & ck & _ & Ew & Cs & Ei & Ea & Es & Eg & _)].
      * rewrite (jlab_same (k, s') (k', s') Eg) in I. destruct I.
      * unfold jlab in I. cbn [fst] in I. rewrite Eg, nth_error_app2, Nat.sub_diag in I by lia. cbn in I.
        destruct I as [I|[]]. injection I as <- <- <-.
        destruct (steady_xinv _ _ _ Sy F0 Rk') as (V0 & pre & E0 & G0 & _ & _). cbn [fst snd] in *.
        destruct (says_cut _ _ _ _ _ _ _ Cs) as (u & Eu & Nu).
        pose proof (suffix_len _ (ki_suffix _ _ KI)) as Lk.
        destruct (steady_minv _ _ _ Sy' F) as [GI0 _]. unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
        assert (Ng : got_of (c_owner k) (c_got k') <> []) by (rewrite Eg, got_of_snoc, Nat.eqb_refl; intros Z; apply app_eq_nil in Z as [_ Z]; discriminate Z).
        destruct (GI0 (c_owner k) (or_introl Ng)) as (ws & Nw & _).
        destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo.
        split; [lia|]. split; [rewrite Es, Wd, Ew, length_app; cbn [length]; lia|].
        split; [exact Ov|].
        split; [exists V0; rewrite Es; split; [exact G0|split; [exists (pre ++ c_in k); rewrite Ea; exact E0|rewrite (cpos_app k (V0 ++ pre)) by (rewrite <- app_assoc; exact E0); rewrite length_app; lia]]|].
        split; [unfold cpos; rewrite Ea, Ei; rewrite Eu, length_app in Lk |- *; destruct u; [contradiction|cbn [length] in *; lia]|].
        split; [lia|]. intros L. destruct Ow1 as [E|E]; [lia|]. destruct (St E) as (v1 & G1 & E1). exists v1. rewrite <- E.
        split; [exact G1|]. split; [exists (c_in k'); exact E1|]. rewrite (cpos_app _ _ E1). lia.
  - (* a server step *)
    rewrite jlab_same in I by reflexivity. cbn -[recs] in I. rewrite app_nil_r in I. pose proof (IH F0 Rk _ _ _ I) as Ok.
    destruct (sstep_vstable _ _ _ _ Rs0 S1) as [Vd Vs].
    exact (recok_step _ _ _ _ _ _ _ Ok (grows_refl _) Vd Vs (grows_refl _) (le_n _) (le_n _) Ov (fun L => or_introl L)).
Qed.

Lemma gtexts_snoc_inv qs q rs ws v : GTexts (qs ++ [q]) (rs ++ [ws]) v ->
  exists v0 w h, v = v0 ++ w /\ GTexts qs rs v0 /\ Wrote (req_method q) (offers_upgrade q) ws w false h.
Proof.
  intros G. remember (qs ++ [q]) as Q eqn:EQ. remember (rs ++ [ws]) as Rs eqn:ER. destruct G as [|qs' rs' v' q' ws' w h G W].
  - destruct qs; discriminate EQ.
  - apply app_inj_tail in EQ as [-> ->]. apply app_inj_tail in ER as [-> ->]. exists v', w, h. auto.
Qed.

Lemma begins_unique_gtexts qs rs v v' y : GTexts qs rs v -> GTexts qs rs v' -> Begins v y -> Begins v' y -> v = v'.
Proof. intros G G' (b & E) (b' & E'). rewrite E in E'. exact (gtexts_unique _ _ _ _ _ _ G G' E'). Qed.

(** ** SD353-C: the source of each recorded response *)
Theorem inst_source c d l k s : STRun c d l (k, s) -> Framings k s -> reads k ->
  forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
  exists v0 w q ws h, GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\
    nth_error (c_sent k) i = Some q /\ nth_error (vgroups s) i = Some ws /\ Wrote (req_method q) (offers_upgrade q) ws w false h /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ length v0 <= a < e /\ e <= length v0 + length w.
Proof.
  intros T F Rk i a e I L. destruct (recs_ok _ _ _ _ T F Rk _ _ _ I) as (_ & Ls & Ld & (v0 & G0 & B0 & L0) & Ae & _ & V1). cbn [fst snd] in *.
  destruct (V1 L) as (v1 & G1 & B1 & L1).
  destruct (nth_error (c_sent k) i) as [q|] eqn:Nq; [|apply nth_error_None in Nq; lia].
  assert (Lg : S i <= length (vgroups s)).
  { pose proof (gtexts_length _ _ _ G1) as E. rewrite !length_firstn in E. lia. }
  destruct (nth_error (vgroups s) i) as [ws|] eqn:Nw; [|apply nth_error_None in Nw; lia].
  rewrite (firstn_S_nth _ _ _ Nq), (firstn_S_nth _ _ _ Nw) in G1. destruct (gtexts_snoc_inv _ _ _ _ _ G1) as (v0' & w & h & Ev & G0' & W).
  assert (B0' : Begins v0' (c_all k)) by (destruct B1 as (b & Eb); exists (w ++ b); rewrite Eb, Ev, app_assoc; reflexivity).
  pose proof (begins_unique_gtexts _ _ _ _ _ G0 G0' B0 B0') as <-. subst v1.
  pose proof (strun_steady _ _ _ _ T) as Sy. destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (_ & _ & _ & Bo).
  exists v0, w, q, ws, h. split; [exact G0|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact W|]. split; [exact B1|].
  split; [destruct B1 as (b & Eb); destruct Bo as (b' & Eb'); exists (b ++ b'); rewrite Eb', Eb, <- app_assoc; reflexivity|].
  rewrite length_app in L1. lia.
Qed.

(** ** Abstract records: a swap of the request, the reads in order *)
Definition InstSrc (g : list (nat * nat)) (rs : list (nat * nat * nat)) : Prop :=
  forall i a e, In (i, a, e) rs -> i < length g -> fst (nth i g (0, 0)) <= a /\ e <= snd (nth i g (0, 0)).

Definition g2 : list (nat * nat) := [(0, 1); (1, 2)].
Definition rs_ok : list (nat * nat * nat) := [(0, 0, 1); (1, 1, 2)].
Definition rs_swap : list (nat * nat * nat) := [(1, 0, 1); (0, 1, 2)].

Theorem owner_swap : InstSrc g2 rs_ok /\ ~ InstSrc g2 rs_swap /\ map (fun x => snd x) rs_ok = map (fun x => snd x) rs_swap /\
  map (fun x => snd (fst x)) rs_ok = map (fun x => snd (fst x)) rs_swap.
Proof.
  split; [intros i a e [E|[E|[]]] _; injection E as <- <- <-; cbn; lia|]. split; [|split; reflexivity].
  intros H. destruct (H 1 0 1 ltac:(left; reflexivity) ltac:(cbn; lia)) as [A _]. cbn in A. lia.
Qed.

(** What the client records is the same set of pairs: anything that
    reads the records only by value under each request cannot see the
    swap. *)
Theorem swap_values (r : response) : forall i r', In (i, r') [(1, r); (0, r)] <-> In (i, r') [(0, r); (1, r)].
Proof. intros i r'. cbn. tauto. Qed.

(** The group is the one the server decided for its [i]-th log entry,
    once the server has answered it ([i < s_done s]); before that, an
    early group (HF-III-H, [s_pre]) has no log entry yet: O-O1-6. *)
Corollary inst_entry c d l k s : STRun c d l (k, s) -> Framings k s -> reads k ->
  forall i a e, In (i, a, e) (recs l) -> i < c_owner k -> i < s_done s ->
  exists v0 w x ws h, GTexts (firstn i (c_sent k)) (firstn i (s_said s)) v0 /\ nth_error (s_log s) i = Some x /\ nth_error (s_said s) i = Some ws /\ Replied x ws w h /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ length v0 <= a < e /\ e <= length v0 + length w.
Proof.
  intros T F Rk i a e I L Ld. destruct (inst_source _ _ _ _ _ T F Rk _ _ _ I L) as (v0 & w & q & ws & h & G0 & Nq & Nw & W & B1 & B2 & La & Le).
  pose proof (strun_steady _ _ _ _ T) as Sy.
  destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (_ & Rs & _). pose proof (said_done _ _ Rs) as Ls.
  rewrite (firstn_vgroups s i Ls ltac:(lia)) in G0. rewrite (vgroups_below _ _ Ls Ld) in Nw.
  destruct (group_interval _ _ _ _ _ Sy F Rk L Ld) as (v0' & w' & t & t' & q' & x & ws' & h0 & h' & Ca & So & G' & _ & Nq' & Nx & Nw' & W' & Rp).
  rewrite Nq in Nq'. injection Nq' as <-. rewrite Nw in Nw'. injection Nw' as <-.
  assert (Ev : v0 = v0') by (apply (begins_unique_gtexts _ _ _ _ (c_all k) G0 G'); [destruct B1 as (b & Eb); exists (w ++ b); rewrite Eb, app_assoc; reflexivity|exists (w' ++ t ++ c_in k); exact Ca]).
  subst v0'. assert (Ew : w = w').
  { destruct B1 as (b & Eb). rewrite Ca, <- app_assoc in Eb. apply app_inv_head in Eb.
    exact (wrote_unique _ _ _ _ _ _ _ _ _ _ W W' (eq_sym (eq_trans Eb (f_equal _ eq_refl)))). }
  subst w'. exists v0, w, x, ws, h'. auto 10.
Qed.

(** ** SD357-D: an attribution candidate by source

    [InstAttrib k s l]: every response the client recorded under a request
    whose group is complete was parsed from octets of the text the server
    wrote for the log entry of the same index.  Unlike
    [HSAttrib.ExceptionAttrib], it names the entry and the octets, so the
    kind of the source (a request's record, or the connection's own, an
    Idled entry) is read off the entry ([src_kind]), not off the status
    code; and the instance, not only its value. *)
Definition InstAttrib (k : cconn) (s : sconn) (l : list jev) : Prop :=
  forall i a e, In (i, a, e) (recs l) -> i < c_owner k -> i < s_done s ->
  exists x ws w h v0, GTexts (firstn i (c_sent k)) (firstn i (s_said s)) v0 /\
    nth_error (s_log s) i = Some x /\ nth_error (s_said s) i = Some ws /\ Replied x ws w h /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ length v0 <= a < e /\ e <= length v0 + length w.

Theorem inst_attrib c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> InstAttrib k s l.
Proof.
  intros T F Rk i a e I L Ld. destruct (inst_entry _ _ _ _ _ T F Rk _ _ _ I L Ld) as (v0 & w & x & ws & h & G0 & Nx & Nw & Rp & B1 & B2 & La & Le).
  exists x, ws, w, h, v0. split; [exact G0|]. split; [exact Nx|]. split; [exact Nw|]. split; [exact Rp|]. split; [exact B1|]. split; [exact B2|]. split; [exact La|exact Le].
Qed.

(** SD357-E: the source's kind is that of the entry. *)
Theorem src_kind k s l i a e : InstAttrib k s l -> In (i, a, e) (recs l) -> i < c_owner k -> i < s_done s ->
  exists x, nth_error (s_log s) i = Some x /\ (asked x = false <-> exists m, x = Idled m).
Proof.
  intros IA I L Ld. destruct (IA _ _ _ I L Ld) as (x & _ & _ & _ & _ & _ & Nx & _). exists x. split; [exact Nx|].
  destruct x as [q|st m|m]; cbn; split; try discriminate; try (intros (m' & E); discriminate E); eauto.
Qed.

(** HF's pipeline: the source of both records. *)
(** ** O-O1-6: an early group, with no answered log entry

    After HF-III-H the client may read a group the server began before
    the request's record ([W_early]): the group is [vgroups s] at index
    [s_done s], complete once its final response is in ([vdone]).  Its
    request may have no record yet, get one later, or never get one (the
    early response closes, or the request is dropped).  [inst_early]: the
    source is then the request the client sent in that place, and the
    responses written early ([PreOk]); no log entry is asked for. *)
Lemma pre_final_nil : pre_final [] = false.
Proof. reflexivity. Qed.

Theorem inst_early c d l k s : STRun c d l (k, s) -> Framings k s -> reads k ->
  forall i a e, In (i, a, e) (recs l) -> i < c_owner k -> s_done s <= i ->
  i = s_done s /\ pre_final (s_pre s) = true /\
  exists v0 w q h, GTexts (firstn i (c_sent k)) (s_said s) v0 /\
    nth_error (c_sent k) i = Some q /\ PreWell (req_method q) (s_pre s) /\ nth_error (vgroups s) i = Some (map fst (s_pre s)) /\
    Wrote (req_method q) (offers_upgrade q) (map fst (s_pre s)) w false h /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ length v0 <= a < e /\ e <= length v0 + length w.
Proof.
  intros T F Rk i a e I L Ge. destruct (inst_source _ _ _ _ _ T F Rk _ _ _ I L) as (v0 & w & q & ws & h & G0 & Nq & Nw & W & B1 & B2 & La & Le).
  pose proof (strun_steady _ _ _ _ T) as Sy.
  destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (_ & Rs & _). pose proof (said_done _ _ Rs) as Ls.
  destruct (steady_minv _ _ _ Sy F) as (_ & Po & Ov & _). cbn [fst snd] in Po, Ov.
  assert (Pf : pre_final (s_pre s) = true) by (unfold vdone in Ov; destruct (pre_final (s_pre s)); [reflexivity|lia]).
  assert (Ei : i = s_done s) by (unfold vdone in Ov; rewrite Pf in Ov; lia). subst i.
  assert (Np : s_pre s <> []) by (intros X; rewrite X in Pf; discriminate Pf).
  assert (Ev : nth_error (vgroups s) (s_done s) = Some (map fst (s_pre s))).
  { unfold vgroups. rewrite nth_error_app2 by lia. rewrite Ls, Nat.sub_diag. destruct (s_pre s); [contradiction|reflexivity]. }
  rewrite Ev in Nw. injection Nw as <-.
  destruct (Po Np) as (q' & Nq' & Pw). rewrite Nq in Nq'. injection Nq' as <-.
  assert (Fv : firstn (s_done s) (vgroups s) = s_said s).
  { unfold vgroups. rewrite firstn_app, <- Ls, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r. }
  rewrite Fv in G0. split; [reflexivity|]. split; [exact Pf|].
  exists v0, w, q, h. auto 10.
Qed.

(** The candidate over [vgroups]: every response the client recorded under
    request [i] was read from the octets of group [i]; the group is the
    answer to log entry [i] ([i < s_done s]), or it is the early group of
    the request the client sent in place [i], whatever its record. *)
Definition InstAttribV (k : cconn) (s : sconn) (l : list jev) : Prop :=
  forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
  exists v0 w ws, GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\ nth_error (vgroups s) i = Some ws /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ length v0 <= a < e /\ e <= length v0 + length w /\
    ((i < s_done s /\ exists x h, nth_error (s_log s) i = Some x /\ nth_error (s_said s) i = Some ws /\ Replied x ws w h) \/
     (i = s_done s /\ pre_final (s_pre s) = true /\ ws = map fst (s_pre s) /\
      exists q h, nth_error (c_sent k) i = Some q /\ PreWell (req_method q) (s_pre s) /\ Wrote (req_method q) (offers_upgrade q) ws w false h)).

Theorem inst_attrib_v c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> InstAttribV k s l.
Proof.
  intros T F Rk i a e I L.
  pose proof (strun_steady _ _ _ _ T) as Sy.
  destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (_ & Rs & _). pose proof (said_done _ _ Rs) as Ls.
  destruct (Nat.lt_ge_cases i (s_done s)) as [Ld|Ge].
  - destruct (inst_entry _ _ _ _ _ T F Rk _ _ _ I L Ld) as (v0 & w & x & ws & h & G0 & Nx & Nw & Rp & B1 & B2 & La & Le).
    exists v0, w, ws. rewrite (firstn_vgroups s i Ls ltac:(lia)), (vgroups_below _ _ Ls Ld).
    split; [exact G0|]. split; [exact Nw|]. split; [exact B1|]. split; [exact B2|]. split; [exact La|]. split; [exact Le|].
    left. split; [exact Ld|]. exists x, h. auto.
  - destruct (inst_early _ _ _ _ _ T F Rk _ _ _ I L Ge) as (-> & Pf & v0 & w & q & h & G0 & Nq & Pw & Nw & W & B1 & B2 & La & Le).
    exists v0, w, (map fst (s_pre s)).
    assert (Fv : firstn (s_done s) (vgroups s) = s_said s).
    { unfold vgroups. rewrite firstn_app, <- Ls, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r. }
    rewrite Fv. split; [exact G0|]. split; [exact Nw|]. split; [exact B1|]. split; [exact B2|]. split; [exact La|]. split; [exact Le|].
    right. split; [reflexivity|]. split; [exact Pf|]. split; [reflexivity|]. exists q, h. auto.
Qed.

(** [InstAttribV] restricts to [InstAttrib] on the answered groups. *)
Corollary attrib_v_entry k s l i a e : InstAttribV k s l -> In (i, a, e) (recs l) -> i < c_owner k -> i < s_done s ->
  exists x ws w h, nth_error (s_log s) i = Some x /\ nth_error (s_said s) i = Some ws /\ Replied x ws w h.
Proof.
  intros IA I L Ld. destruct (IA _ _ _ I L) as (v0 & w & ws & _ & _ & _ & _ & _ & _ & [(_ & x & h & Nx & Nw & Rp)|(E & _)]); [|lia].
  exists x, ws, w, h. auto.
Qed.

From FvHttp Require Import Exec Mono Sound HFDuplexEx HFMultiEx.

Theorem pipeline_inst : exists l, STRun cl2 origin2 l (two_k, two_s) /\ InstAttrib two_k two_s l /\ c_owner two_k = 2.
Proof.
  destruct two_done as (Sy & F & Eo). destruct (steady_strun _ _ _ Sy) as (l & T).
  exists l. split; [exact T|]. split; [exact (inst_attrib _ _ _ _ _ T F (or_introl eq_refl))|exact Eo].
Qed.

(** ** The review of #696: the candidate itself, three regressions *)

Lemma ok3_wrote : Wrote (req_method gq) (offers_upgrade gq) [ok3_r] ok3 false CKeep.
Proof.
  assert (U : RspOctets rstrict (req_method gq) ok3 ok3_r CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (req_method gq) ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  apply W_final; [exact U|reflexivity|discriminate].
Qed.

Lemma gtexts_one q ws v : GTexts [q] [ws] v -> exists h, Wrote (req_method q) (offers_upgrade q) ws v false h.
Proof.
  intros G. change [q] with ([] ++ [q]) in G. change [ws] with ([] ++ [ws]) in G.
  destruct (gtexts_snoc_inv _ _ _ _ _ G) as (v0 & w & h & -> & G0 & W).
  assert (E : v0 = []) by (remember [] as e0 eqn:Ee; destruct G0 as [|qs rs v' q' ws' w' h' _ _]; [reflexivity|destruct qs; discriminate Ee]).
  subst v0. exists h. exact W.
Qed.

(** 1. Normal order: the pipeline's own run passes ([pipeline_inst]). *)

(** 2. Equal values, another instance: the client files the first group's
    octets under request 1 and the second's under request 0, reads in
    order, both responses [ok3_r].  The candidate fails, though by value
    the records are the same ([swap_values]). *)
Definition l_swap : list jev := [JRec 1 0 (length ok3); JRec 0 (length ok3) (length ok3 + length ok3)].

Theorem swap_not_inst : ~ InstAttrib two_k two_s l_swap.
Proof.
  intros IA. destruct (IA 1 0 (length ok3) ltac:(cbn; left; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; lia)) as (x & ws & w & h & v0 & G0 & _ & _ & _ & B1 & _ & La & _).
  cbn [firstn c_sent s_said two_k two_s] in G0. destruct (gtexts_one _ _ _ G0) as (h0 & W0).
  assert (E : v0 = ok3).
  { destruct B1 as (b & Eb). cbn [c_all two_k] in Eb. rewrite <- app_assoc in Eb.
    exact (wrote_unique _ _ _ _ _ _ _ _ _ _ W0 ok3_wrote (eq_sym Eb)). }
  subst v0. vm_compute in La. lia.
Qed.

(** 3. A connection's own response: the 408 of [idle_crosses], filed
    under request 0; the candidate names its source, an Idled entry. *)
Theorem idle_inst : exists k s m, Steady cl2 origin_idle (k, s) /\ s_log s = [Idled m] /\
  InstAttrib k s [JRec 0 0 (length t408)] /\
  (forall i a e, In (i, a, e) (recs [JRec 0 0 (length t408)]) -> exists x, nth_error (s_log s) i = Some x /\ asked x = false).
Proof.
  destruct idle_crosses as (k & s & m & Sy & _ & Lg & _ & Sd & So & _ & Sn & _ & Ca & Cg & _ & _ & _ & _).
  assert (Wr : Replied (Idled m) [r408] t408 CClose).
  { exists r408, false. split; [reflexivity|]. split; [reflexivity|]. apply bare_refusal. cbn [In]. tauto. }
  exists k, s, m. split; [exact Sy|]. split; [exact Lg|]. split.
  - intros i a e I L Ld. cbn in I. destruct I as [I|[]]. injection I as <- <- <-.
    exists (Idled m), [r408], t408, CClose, []. rewrite Lg, Sd, Sn. cbn [firstn nth_error app].
    split; [constructor|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Wr|].
    split; [rewrite Ca; exists []; symmetry; apply app_nil_r|]. split; [rewrite So; exists []; symmetry; apply app_nil_r|].
    split; [vm_compute; lia|cbn; lia].
  - intros i a e I. cbn in I. destruct I as [I|[]]. injection I as <- <- <-. exists (Idled m). rewrite Lg. split; reflexivity.
Qed.
