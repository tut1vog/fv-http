(** * INV91–INV99: the flow-control joint invariant

    [FInv] (INV91) on [ESFlow.fstate]: the termination invariant
    [INVMuxTerm.TInv] on the base; one flow record per slot; the window
    table has exactly the stream keys of the core, in the same order; and
    per slot [SlotOK]:

    - a closed slot has the fresh record;
    - INV92 connection accounting: sender window + DATA in flight +
      connection WINDOW_UPDATE in flight = receiver window;
    - settings accounting: the sender's initial window + SETTINGS deltas
      in flight = the receiver's;
    - INV93 stream accounting, for each stream of the current
      connection: sender window + its DATA in flight + its WINDOW_UPDATE
      in flight + SETTINGS deltas in flight = receiver window;
    - ranges (INV94, INV95): connection windows in [0, 2^31-1], initial
      windows in [0, 2^31-1], frames of length >= 0, updates >= 1; every
      stream window <= 2^31-1 (stream windows may be negative);
    - every frame and stream update in flight names a stream of the
      current connection.

    The windows of the two ends are not equal; they differ exactly by
    what is in flight. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow.
Import ListNotations.

Definition zsum {A} (g : A -> Z) (l : list A) : Z := fold_right (fun a acc => (g a + acc)%Z) 0%Z l.

Lemma zsum_app {A} (g : A -> Z) l1 l2 : zsum g (l1 ++ l2) = (zsum g l1 + zsum g l2)%Z.
Proof. unfold zsum. induction l1 as [|a l1 IH]; cbn; [lia|rewrite IH; lia]. Qed.

Lemma zsum_one {A} (g : A -> Z) a : zsum g [a] = g a.
Proof. cbn. lia. Qed.

Lemma zsum_zero {A} (g : A -> Z) l : (forall a, In a l -> g a = 0%Z) -> zsum g l = 0%Z.
Proof. unfold zsum. induction l as [|a l IH]; cbn; intros H; [reflexivity|]. rewrite (H a (or_introl eq_refl)), IH; auto. Qed.

Definition sumDall {R} (q : list (frame R)) : Z := zsum flen q.
Definition sumDs {R} (i : nat) (q : list (frame R)) : Z := zsum (fun f => if Nat.eqb (fsid f) i then flen f else 0%Z) q.
Definition sumUC (q : list upd) : Z := zsum (fun u => match u with UConn v => v | _ => 0%Z end) q.
Definition sumUS (i : nat) (q : list upd) : Z := zsum (fun u => match u with UStr j v => if Nat.eqb j i then v else 0%Z | _ => 0%Z end) q.
Definition sumSet (q : list upd) : Z := zsum (fun u => match u with USet d => d | _ => 0%Z end) q.

Definition upos (u : upd) : Prop := match u with UConn v | UStr _ v => (1 <= v)%Z | USet _ => True end.

(** ** Window tables *)

Lemma wfind_in ws x w : wfind ws x = Some w -> In w ws /\ wkey w = x.
Proof. unfold wfind. intros H. apply find_some in H as (H & E). apply keyeq_iff in E. auto. Qed.

Lemma wfind_none ws x : wfind ws x = None -> forall w, In w ws -> wkey w <> x.
Proof.
  unfold wfind. intros H w Hw E. pose proof (find_none _ _ H w Hw) as N. cbn beta in N.
  rewrite E, keyeq_refl in N. discriminate.
Qed.

Lemma wfind_unique ws w : NoDup (map wkey ws) -> In w ws -> wfind ws (wkey w) = Some w.
Proof.
  induction ws as [|a ws IH]; cbn; intros N H; [contradiction|]. inversion N as [|? ? Na N']; subst.
  destruct H as [<-|H]; [rewrite keyeq_refl; reflexivity|].
  destruct (keyeq (wkey a) (wkey w)) eqn:E.
  - apply keyeq_iff in E. exfalso. apply Na. rewrite E. apply in_map. exact H.
  - exact (IH N' H).
Qed.

Lemma wkey_wupd ws x da db : map wkey (wupd ws x da db) = map wkey ws.
Proof. unfold wupd. rewrite map_map. apply map_ext. intros w. destruct (keyeq _ _); reflexivity. Qed.

Lemma wkey_wall ws k gn da db : map wkey (wall ws k gn da db) = map wkey ws.
Proof. unfold wall. rewrite map_map. apply map_ext. intros w. destruct (oncur _ _ _); reflexivity. Qed.

Lemma in_wupd ws x da db w' : In w' (wupd ws x da db) <->
  exists w, In w ws /\ w' = if keyeq (wkey w) x then (wkey w, (wsw w + da)%Z, (wrw w + db)%Z) else w.
Proof. unfold wupd. rewrite in_map_iff. split; intros (w & A & B); exists w; auto. Qed.

Lemma in_wall ws k gn da db w' : In w' (wall ws k gn da db) <->
  exists w, In w ws /\ w' = if oncur k gn (wkey w) then (wkey w, (wsw w + da)%Z, (wrw w + db)%Z) else w.
Proof. unfold wall. rewrite in_map_iff. split; intros (w & A & B); exists w; auto. Qed.

Lemma wupd_other ws x da db w : In w ws -> wkey w <> x -> In w (wupd ws x da db).
Proof. intros H N. apply in_wupd. exists w. split; [exact H|]. rewrite keyeq_false by exact N. reflexivity. Qed.

Lemma oncur_key k gn x : oncur k gn x = true <-> kslot x = k /\ kgen x = gn.
Proof. unfold oncur. rewrite andb_true_iff, !Nat.eqb_eq. tauto. Qed.

Lemma key_parts x k gn i : x = (k, gn, i) <-> kslot x = k /\ kgen x = gn /\ ksid x = i.
Proof. destruct x as ((a, b), c). unfold kslot, kgen, ksid. cbn. split; [intros E; injection E as -> -> ->; auto|intros (-> & -> & ->); reflexivity]. Qed.

Section Inv.
Context {Q R : Type}.
Variable lim : nat.

Abbreviation fstep := (@fstep Q R lim).
Abbreviation tstep := (@tstep Q R lim).

Definition StrEq (k gn : nat) (c : fconn R) (w : key * Z * Z) : Prop :=
  (wsw w + sumDs (ksid (wkey w)) (dq c) + sumUS (ksid (wkey w)) (uq c) + sumSet (uq c))%Z = wrw w.

Record SlotOK (k : nat) (sl : slot) (c : fconn R) (ws : list (key * Z * Z)) : Prop := {
  so_dead : slive sl = false -> c = fresh;
  so_conn : (scw c + sumDall (dq c) + sumUC (uq c))%Z = rcw c;
  so_set : (sinit c + sumSet (uq c))%Z = rinit c;
  so_range : (0 <= scw c <= MAXW)%Z /\ (rcw c <= MAXW)%Z /\ (0 <= sinit c <= MAXW)%Z /\ (0 <= rinit c <= MAXW)%Z;
  so_dpos : forall f, In f (dq c) -> (0 <= flen f)%Z;
  so_upos : forall u, In u (uq c) -> upos u;
  so_str : slive sl = true -> forall w, In w ws -> oncur k (sgen sl) (wkey w) = true -> StrEq k (sgen sl) c w;
  so_dsid : forall f, In f (dq c) -> exists w, In w ws /\ wkey w = (k, sgen sl, fsid f);
  so_usid : forall i u, In (UStr i u) (uq c) -> exists w, In w ws /\ wkey w = (k, sgen sl, i) }.

Record FInv (s : fstate Q R) : Prop := {
  fi_t : TInv lim (base s);
  fi_len : length (fcs s) = length (mslots (core (base s)));
  fi_keys : map wkey (wins s) = map skey (mstr (core (base s)));
  fi_slot : forall k sl c, slot_at s k = Some sl -> fc_at s k = Some c -> SlotOK k sl c (wins s);
  fi_wmax : forall w, In w (wins s) -> (wsw w <= MAXW)%Z /\ (wrw w <= MAXW)%Z }.

Lemma finv_nodup s : FInv s -> NoDup (map wkey (wins s)).
Proof. intros I. rewrite (fi_keys _ I). exact (mi_keys _ _ (ti_core _ _ (fi_t _ I))). Qed.

Lemma fresh_ok k sl ws : slive sl = false -> SlotOK k sl fresh ws.
Proof.
  intros D. split; cbn; try (intros; contradiction); try (intros; reflexivity); try (unfold MAXW, INITW; lia).
  - intros E. congruence.
Qed.


Lemma wupd_keep ws x da db w : In w ws -> exists w', In w' (wupd ws x da db) /\ wkey w' = wkey w.
Proof.
  intros H. eexists. split; [apply in_wupd; exists w; split; [exact H|reflexivity]|].
  destruct (keyeq (wkey w) x); reflexivity.
Qed.

Lemma wall_keep ws k gn da db w : In w ws -> exists w', In w' (wall ws k gn da db) /\ wkey w' = wkey w.
Proof.
  intros H. eexists. split; [apply in_wall; exists w; split; [exact H|reflexivity]|].
  destruct (oncur k gn (wkey w)); reflexivity.
Qed.

Lemma sumDs_snoc i q (f : frame R) : sumDs i (q ++ [f]) = (sumDs i q + if Nat.eqb (fsid f) i then flen f else 0)%Z.
Proof. unfold sumDs. rewrite zsum_app, zsum_one. reflexivity. Qed.

Lemma sumDall_snoc q (f : frame R) : sumDall (q ++ [f]) = (sumDall q + flen f)%Z.
Proof. unfold sumDall. rewrite zsum_app, zsum_one. reflexivity. Qed.

Lemma sumDs_cons i (f : frame R) q : sumDs i (f :: q) = ((if Nat.eqb (fsid f) i then flen f else 0) + sumDs i q)%Z.
Proof. reflexivity. Qed.

Lemma sumDall_cons (f : frame R) q : sumDall (f :: q) = (flen f + sumDall q)%Z.
Proof. reflexivity. Qed.

Lemma sumU_snoc i q u :
  sumUC (q ++ [u]) = (sumUC q + match u with UConn v => v | _ => 0 end)%Z /\
  sumUS i (q ++ [u]) = (sumUS i q + match u with UStr j v => if Nat.eqb j i then v else 0 | _ => 0 end)%Z /\
  sumSet (q ++ [u]) = (sumSet q + match u with USet d => d | _ => 0 end)%Z.
Proof. unfold sumUC, sumUS, sumSet. rewrite !zsum_app, !zsum_one. auto. Qed.

Lemma sumU_cons i u q :
  sumUC (u :: q) = (match u with UConn v => v | _ => 0 end + sumUC q)%Z /\
  sumUS i (u :: q) = (match u with UStr j v => if Nat.eqb j i then v else 0 | _ => 0 end + sumUS i q)%Z /\
  sumSet (u :: q) = (match u with USet d => d | _ => 0 end + sumSet q)%Z.
Proof. auto. Qed.

(** A slot's condition depends on the window table only through the
    entries of that slot. *)
Lemma slotok_ws k sl c ws ws' : SlotOK k sl c ws ->
  (forall w, kslot (wkey w) = k -> In w ws' <-> In w ws) -> SlotOK k sl c ws'.
Proof.
  intros O E. destruct O as [D Cn St Rg Dp Up Sr Ds Us]. split; auto.
  - intros V w Hw Oc. apply (Sr V w); [|exact Oc]. apply oncur_key in Oc as (Ks & _). apply (E w Ks). exact Hw.
  - intros f Hf. destruct (Ds f Hf) as (w & Hw & Kw). exists w. split; [|exact Kw].
    apply (E w); [rewrite Kw; reflexivity|exact Hw].
  - intros i u Hu. destruct (Us i u Hu) as (w & Hw & Kw). exists w. split; [|exact Kw].
    apply (E w); [rewrite Kw; reflexivity|exact Hw].
Qed.

(** Steps that keep the slots and stream keys of the base and change one
    slot's record. *)
Lemma finv_local2 s b' k sl c c' ws' : FInv s -> TInv lim b' -> mslots (core b') = mslots (core (base s)) ->
  map skey (mstr (core b')) = map skey (mstr (core (base s))) ->
  slot_at s k = Some sl -> fc_at s k = Some c ->
  map wkey ws' = map wkey (wins s) ->
  (forall w, kslot (wkey w) <> k -> In w ws' <-> In w (wins s)) ->
  SlotOK k sl c' ws' -> (forall w, In w ws' -> (wsw w <= MAXW)%Z /\ (wrw w <= MAXW)%Z) ->
  FInv (mkFS b' (set_nth k c' (fcs s)) ws').
Proof.
  intros I Tb Sb Kb S C Kw Ew O M. split; cbn.
  - exact Tb.
  - rewrite set_nth_length, Sb. exact (fi_len _ I).
  - rewrite Kw, Kb. exact (fi_keys _ I).
  - intros j sl0 c0 S0 C0. unfold fc_at in C0. cbn in C0. unfold slot_at in S0. cbn in S0. rewrite Sb in S0.
    destruct (Nat.eq_dec k j) as [<-|N].
    + unfold slot_at in S. rewrite S in S0. injection S0 as <-. rewrite (set_nth_eq _ _ _ c C) in C0. injection C0 as <-. exact O.
    + rewrite set_nth_neq in C0 by exact N. apply (slotok_ws j sl0 c0 (wins s)).
      * exact (fi_slot _ I j sl0 c0 S0 C0).
      * intros w Kj. apply Ew. lia.
  - exact M.
Qed.

Lemma finv_local s k sl c c' ws' : FInv s -> slot_at s k = Some sl -> fc_at s k = Some c ->
  map wkey ws' = map wkey (wins s) ->
  (forall w, kslot (wkey w) <> k -> In w ws' <-> In w (wins s)) ->
  SlotOK k sl c' ws' -> (forall w, In w ws' -> (wsw w <= MAXW)%Z /\ (wrw w <= MAXW)%Z) ->
  FInv (mkFS (base s) (set_nth k c' (fcs s)) ws').
Proof. intros I. exact (finv_local2 s (base s) k sl c c' ws' I (fi_t _ I) eq_refl eq_refl). Qed.

Lemma wbound_le ws k gn pick d w : wbound ws k gn pick d = true -> In w ws -> oncur k gn (wkey w) = true ->
  (pick w + d <= MAXW)%Z.
Proof.
  unfold wbound. intros B Hw Oc. rewrite forallb_forall in B. specialize (B w Hw). rewrite Oc in B. cbn in B.
  apply Z.leb_le. exact B.
Qed.

Lemma wfind_same s w w0 x : FInv s -> wfind (wins s) x = Some w -> In w0 (wins s) -> wkey w0 = x -> w0 = w.
Proof.
  intros I W H0 K0. pose proof (wfind_unique _ _ (finv_nodup s I) H0) as U. rewrite K0, W in U. injection U as <-. reflexivity.
Qed.

Lemma wupd_slot ws x da db k : kslot x = k -> forall w, kslot (wkey w) <> k -> In w (wupd ws x da db) <-> In w ws.
Proof.
  intros Kx w N. split.
  - intros H. apply in_wupd in H as (w0 & H0 & ->). destruct (keyeq (wkey w0) x) eqn:E; [|exact H0].
    exfalso. apply keyeq_iff in E. apply N. cbn. unfold wkey. cbn. fold (wkey w0). rewrite E. exact Kx.
  - intros H. apply wupd_other; [exact H|]. intros E. apply N. rewrite E. exact Kx.
Qed.

Lemma wall_slot ws k gn da db : forall w, kslot (wkey w) <> k -> In w (wall ws k gn da db) <-> In w ws.
Proof.
  intros w N. split.
  - intros H. apply in_wall in H as (w0 & H0 & ->). destruct (oncur k gn (wkey w0)) eqn:E; [|exact H0].
    exfalso. apply oncur_key in E as (E & _). apply N. exact E.
  - intros H. apply in_wall. exists w. split; [exact H|]. destruct (oncur k gn (wkey w)) eqn:E; [|reflexivity].
    apply oncur_key in E as (E & _). contradiction.
Qed.

Lemma wkey_triple (w : key * Z * Z) a b : wkey (wkey w, a, b) = wkey w.
Proof. reflexivity. Qed.

Ltac gsplit H := repeat (apply andb_true_iff in H as (H & ?)).

Lemma finv_send s k sid n r fin s' l : FInv s -> fstep s (FSend k sid n r fin) = Some (s', l) -> FInv s'.
Proof.
  intros I H. cbn [ESFlow.fstep] in H.
  destruct (slot_at s k) as [sl|] eqn:S; [|discriminate]. destruct (fc_at s k) as [c|] eqn:C; [|discriminate].
  destruct (wfind (wins s) (k, sgen sl, sid)) as [w|] eqn:W; [|discriminate].
  destruct (slive sl && sendable (base s) (k, sgen sl, sid) && Z.leb 0 n && Z.leb n (scw c) && Z.leb n (wsw w)) eqn:G;
    [|discriminate].
  injection H as <- _. apply andb_true_iff in G as (G & G5). apply andb_true_iff in G as (G & G4).
  apply andb_true_iff in G as (G & G3). apply andb_true_iff in G as (V & _).
  apply Z.leb_le in G3, G4, G5. destruct (wfind_in _ _ _ W) as (Hw & Kw).
  pose proof (fi_slot _ I k sl c S C) as O. pose proof (finv_nodup s I) as Nd.
  assert (Kx : kslot (k, sgen sl, sid) = k) by reflexivity.
  apply (finv_local s k sl c); [exact I|exact S|exact C|apply wkey_wupd|exact (wupd_slot _ _ _ _ k Kx)| |].
  - destruct O as [Dd Cn St Rg Dp Up Sr Ds Us]. split; cbn [scw rcw sinit rinit dq uq].
    + intros D. congruence.
    + rewrite sumDall_snoc. cbn [flen]. lia.
    + exact St.
    + lia.
    + intros f Hf. apply in_app_or in Hf as [Hf|[<-|[]]]; [exact (Dp f Hf)|cbn; lia].
    + exact Up.
    + intros _ w' Hw' Oc. apply in_wupd in Hw' as (w0 & H0 & ->). unfold StrEq.
      destruct (keyeq (wkey w0) (k, sgen sl, sid)) eqn:E.
      * apply keyeq_iff in E. rewrite wkey_triple in Oc |- *. cbn [wsw wrw fst snd].
        pose proof (Sr V w0 H0 Oc) as Q0. unfold StrEq in Q0. cbn [dq uq]. rewrite sumDs_snoc. cbn [fsid flen].
        rewrite E in Q0 |- *. cbn [ksid] in Q0 |- *. unfold ksid in *. cbn in *. rewrite Nat.eqb_refl.
        unfold wsw, wrw in *. cbn in *. lia.
      * pose proof (Sr V w0 H0 Oc) as Q0. unfold StrEq in Q0. cbn [dq uq]. rewrite sumDs_snoc. cbn [fsid flen].
        assert (Ns : Nat.eqb sid (ksid (wkey w0)) = false).
        { apply Nat.eqb_neq. intros Es. apply oncur_key in Oc as (O1 & O2).
          assert (wkey w0 = (k, sgen sl, sid)) by (apply key_parts; auto). rewrite H, keyeq_refl in E. discriminate. }
        rewrite Ns. lia.
    + intros f Hf. apply in_app_or in Hf as [Hf|[<-|[]]].
      * destruct (Ds f Hf) as (w0 & H0 & K0). destruct (wupd_keep (wins s) (k, sgen sl, sid) (- n) 0 w0 H0) as (w1 & H1 & K1).
        exists w1. rewrite K1. auto.
      * destruct (wupd_keep (wins s) (k, sgen sl, sid) (- n) 0 w Hw) as (w1 & H1 & K1). exists w1. rewrite K1, Kw. auto.
    + intros i u Hu. destruct (Us i u Hu) as (w0 & H0 & K0).
      destruct (wupd_keep (wins s) (k, sgen sl, sid) (- n) 0 w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
  - intros w' Hw'. apply in_wupd in Hw' as (w0 & H0 & ->). pose proof (fi_wmax _ I w0 H0).
    destruct (keyeq _ _); cbn; unfold wsw, wrw in *; cbn in *; lia.
Qed.


Lemma finv_updconn s k u s' l : FInv s -> fstep s (FUpdConn k u) = Some (s', l) -> FInv s'.
Proof.
  intros I H. cbn [ESFlow.fstep] in H.
  destruct (slot_at s k) as [sl|] eqn:S; [|discriminate]. destruct (fc_at s k) as [c|] eqn:C; [|discriminate].
  destruct (slive sl && Z.leb 1 u && Z.leb (rcw c + u) MAXW) eqn:G; [|discriminate].
  injection H as <- _. apply andb_true_iff in G as (G & G3). apply andb_true_iff in G as (V & G2).
  apply Z.leb_le in G2, G3. pose proof (fi_slot _ I k sl c S C) as O.
  apply (finv_local s k sl c); [exact I|exact S|exact C|reflexivity|tauto| |exact (fi_wmax _ I)].
  destruct O as [Dd Cn St Rg Dp Up Sr Ds Us]. destruct (sumU_snoc 0 (uq c) (UConn u)) as (A1 & _ & A3).
  split; cbn [scw rcw sinit rinit dq uq].
  - intros D. congruence.
  - rewrite A1. lia.
  - rewrite A3. lia.
  - lia.
  - exact Dp.
  - intros v Hv. apply in_app_or in Hv as [Hv|[<-|[]]]; [exact (Up v Hv)|cbn; lia].
  - intros _ w Hw Oc. pose proof (Sr V w Hw Oc) as Q0. unfold StrEq in *. cbn [dq uq].
    destruct (sumU_snoc (ksid (wkey w)) (uq c) (UConn u)) as (_ & B2 & B3). rewrite B2, B3. lia.
  - exact Ds.
  - intros i v Hv. apply in_app_or in Hv as [Hv|[E|[]]]; [exact (Us i v Hv)|discriminate].
Qed.

Lemma finv_updstr s k sid u s' l : FInv s -> fstep s (FUpdStr k sid u) = Some (s', l) -> FInv s'.
Proof.
  intros I H. cbn [ESFlow.fstep] in H.
  destruct (slot_at s k) as [sl|] eqn:S; [|discriminate]. destruct (fc_at s k) as [c|] eqn:C; [|discriminate].
  destruct (wfind (wins s) (k, sgen sl, sid)) as [w|] eqn:W; [|discriminate].
  destruct (slive sl && Z.leb 1 u && Z.leb (wrw w + u) MAXW) eqn:G; [|discriminate].
  injection H as <- _. apply andb_true_iff in G as (G & G3). apply andb_true_iff in G as (V & G2).
  apply Z.leb_le in G2, G3. destruct (wfind_in _ _ _ W) as (Hw & Kw).
  pose proof (fi_slot _ I k sl c S C) as O.
  assert (Kx : kslot (k, sgen sl, sid) = k) by reflexivity.
  apply (finv_local s k sl c); [exact I|exact S|exact C|apply wkey_wupd|exact (wupd_slot _ _ _ _ k Kx)| |].
  - destruct O as [Dd Cn St Rg Dp Up Sr Ds Us]. destruct (sumU_snoc 0 (uq c) (UStr sid u)) as (A1 & _ & A3).
    split; cbn [scw rcw sinit rinit dq uq].
    + intros D. congruence.
    + rewrite A1. lia.
    + rewrite A3. lia.
    + lia.
    + exact Dp.
    + intros v Hv. apply in_app_or in Hv as [Hv|[<-|[]]]; [exact (Up v Hv)|cbn; lia].
    + intros _ w' Hw' Oc. apply in_wupd in Hw' as (w0 & H0 & ->). unfold StrEq. cbn [dq uq].
      destruct (sumU_snoc (ksid (wkey w0)) (uq c) (UStr sid u)) as (_ & B2 & B3). rewrite B3.
      destruct (keyeq (wkey w0) (k, sgen sl, sid)) eqn:E.
      * apply keyeq_iff in E. rewrite wkey_triple in Oc |- *. rewrite B2.
        pose proof (Sr V w0 H0 Oc) as Q0. unfold StrEq in Q0. rewrite E in Q0, B2 |- *. unfold ksid in *. cbn in *.
        rewrite Nat.eqb_refl. unfold wsw, wrw in *. cbn in *. lia.
      * rewrite B2. pose proof (Sr V w0 H0 Oc) as Q0. unfold StrEq in Q0.
        assert (Ns : Nat.eqb sid (ksid (wkey w0)) = false).
        { apply Nat.eqb_neq. intros Es. apply oncur_key in Oc as (O1 & O2).
          assert (wkey w0 = (k, sgen sl, sid)) by (apply key_parts; auto). rewrite H, keyeq_refl in E. discriminate. }
        rewrite Ns. lia.
    + intros f Hf. destruct (Ds f Hf) as (w0 & H0 & K0).
      destruct (wupd_keep (wins s) (k, sgen sl, sid) 0 u w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
    + intros i v Hv. apply in_app_or in Hv as [Hv|[E|[]]].
      * destruct (Us i v Hv) as (w0 & H0 & K0).
        destruct (wupd_keep (wins s) (k, sgen sl, sid) 0 u w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
      * injection E as -> ->. destruct (wupd_keep (wins s) (k, sgen sl, i) 0 v w Hw) as (w1 & H1 & K1).
        exists w1. rewrite K1, Kw. auto.
  - intros w' Hw'. apply in_wupd in Hw' as (w0 & H0 & ->). pose proof (fi_wmax _ I w0 H0) as M0.
    destruct (keyeq (wkey w0) (k, sgen sl, sid)) eqn:E; [|exact M0].
    apply keyeq_iff in E. rewrite (wfind_same s w w0 _ I W H0 E). unfold wsw, wrw in *. cbn in *.
    rewrite (wfind_same s w w0 _ I W H0 E) in M0. lia.
Qed.

Lemma finv_set s k v s' l : FInv s -> fstep s (FSet k v) = Some (s', l) -> FInv s'.
Proof.
  intros I H. cbn [ESFlow.fstep] in H.
  destruct (slot_at s k) as [sl|] eqn:S; [|discriminate]. destruct (fc_at s k) as [c|] eqn:C; [|discriminate].
  destruct (slive sl && Z.leb 0 v && Z.leb v MAXW && wbound (wins s) k (sgen sl) wrw (v - rinit c)) eqn:G; [|discriminate].
  injection H as <- _. apply andb_true_iff in G as (G & B). apply andb_true_iff in G as (G & G3).
  apply andb_true_iff in G as (V & G2). apply Z.leb_le in G2, G3.
  pose proof (fi_slot _ I k sl c S C) as O.
  apply (finv_local s k sl c); [exact I|exact S|exact C|apply wkey_wall|exact (wall_slot _ _ _ _ _)| |].
  - destruct O as [Dd Cn St Rg Dp Up Sr Ds Us]. destruct (sumU_snoc 0 (uq c) (USet (v - rinit c))) as (A1 & _ & A3).
    split; cbn [scw rcw sinit rinit dq uq].
    + intros D. congruence.
    + rewrite A1. lia.
    + rewrite A3. lia.
    + lia.
    + exact Dp.
    + intros u Hu. apply in_app_or in Hu as [Hu|[<-|[]]]; [exact (Up u Hu)|exact Logic.I].
    + intros _ w' Hw' Oc. apply in_wall in Hw' as (w0 & H0 & ->). unfold StrEq. cbn [dq uq].
      destruct (sumU_snoc (ksid (wkey w0)) (uq c) (USet (v - rinit c))) as (_ & B2 & B3).
      destruct (oncur k (sgen sl) (wkey w0)) eqn:E.
      * rewrite wkey_triple. rewrite B2, B3. pose proof (Sr V w0 H0 E) as Q0. unfold StrEq in Q0.
        unfold wsw, wrw in *. cbn in *. lia.
      * rewrite E in Oc. discriminate.
    + intros f Hf. destruct (Ds f Hf) as (w0 & H0 & K0).
      destruct (wall_keep (wins s) k (sgen sl) 0 (v - rinit c) w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
    + intros i u Hu. apply in_app_or in Hu as [Hu|[E|[]]]; [|discriminate].
      destruct (Us i u Hu) as (w0 & H0 & K0).
      destruct (wall_keep (wins s) k (sgen sl) 0 (v - rinit c) w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
  - intros w' Hw'. apply in_wall in Hw' as (w0 & H0 & ->). pose proof (fi_wmax _ I w0 H0) as M0.
    destruct (oncur k (sgen sl) (wkey w0)) eqn:E; [|exact M0].
    pose proof (wbound_le _ _ _ _ _ w0 B H0 E). unfold wsw, wrw in *. cbn in *. lia.
Qed.

Lemma finv_uarr s k s' l : FInv s -> fstep s (FUArr k) = Some (s', l) -> FInv s'.
Proof.
  intros I H. cbn [ESFlow.fstep] in H.
  destruct (slot_at s k) as [sl|] eqn:S; [|discriminate]. destruct (fc_at s k) as [c|] eqn:C; [|discriminate].
  destruct (slive sl) eqn:V; [|discriminate]. pose proof (fi_slot _ I k sl c S C) as O.
  destruct O as [Dd Cn St Rg Dp Up Sr Ds Us].
  destruct (uq c) as [|u0 rest] eqn:Uq; [discriminate|]. try rewrite Uq in Sr; try rewrite Uq in Up; try rewrite Uq in Us.
  assert (Up' : forall u, In u rest -> upos u) by (intros u Hu; apply Up; right; exact Hu).
  assert (Us' : forall i u, In (UStr i u) rest -> exists w, In w (wins s) /\ wkey w = (k, sgen sl, i))
    by (intros i u Hu; apply (Us i u); right; exact Hu).
  destruct u0 as [u|sid u|d].
  - destruct (Z.leb (scw c + u) MAXW) eqn:G; [|discriminate]. injection H as <- _. apply Z.leb_le in G.
    pose proof (Up _ (or_introl eq_refl)) as Pu. cbn in Pu.
    apply (finv_local s k sl c); [exact I|exact S|exact C|reflexivity|tauto| |exact (fi_wmax _ I)].
    split; cbn [scw rcw sinit rinit dq uq].
    + intros D. congruence.
    + cbn [sumUC zsum fold_right] in Cn. unfold sumUC, zsum in *. cbn in Cn. lia.
    + unfold sumSet, zsum in *. cbn in St. lia.
    + lia.
    + exact Dp.
    + exact Up'.
    + intros _ w Hw Oc. pose proof (Sr V w Hw Oc) as Q0. unfold StrEq in *. try rewrite Uq in Q0. cbn [dq uq].
      unfold sumUS, sumSet, zsum in *. cbn in Q0. lia.
    + exact Ds.
    + exact Us'.
  - destruct (wfind (wins s) (k, sgen sl, sid)) as [w|] eqn:W; [|discriminate].
    destruct (Z.leb (wsw w + u) MAXW) eqn:G; [|discriminate]. injection H as <- _. apply Z.leb_le in G.
    destruct (wfind_in _ _ _ W) as (Hw & Kw).
    assert (Kx : kslot (k, sgen sl, sid) = k) by reflexivity.
    apply (finv_local s k sl c); [exact I|exact S|exact C|apply wkey_wupd|exact (wupd_slot _ _ _ _ k Kx)| |].
    + split; cbn [scw rcw sinit rinit dq uq].
      * intros D. congruence.
      * unfold sumUC, zsum in *. cbn in Cn. lia.
      * unfold sumSet, zsum in *. cbn in St. lia.
      * lia.
      * exact Dp.
      * exact Up'.
      * intros _ w' Hw' Oc. apply in_wupd in Hw' as (w0 & H0 & ->). unfold StrEq.
        pose proof (Sr V w0 H0) as Q0. unfold StrEq in Q0. try rewrite Uq in Q0.
        destruct (keyeq (wkey w0) (k, sgen sl, sid)) eqn:E.
        -- apply keyeq_iff in E. rewrite wkey_triple in Oc |- *. specialize (Q0 Oc). rewrite E in Q0 |- *.
           unfold ksid in *. cbn [dq uq]. unfold sumUS, sumSet, zsum in *. cbn in Q0 |- *. rewrite Nat.eqb_refl in Q0.
           unfold wsw, wrw in *. cbn in *. lia.
        -- specialize (Q0 Oc). assert (Ns : Nat.eqb sid (ksid (wkey w0)) = false).
           { apply Nat.eqb_neq. intros Es. apply oncur_key in Oc as (O1 & O2).
             assert (wkey w0 = (k, sgen sl, sid)) by (apply key_parts; auto). rewrite H, keyeq_refl in E. discriminate. }
           cbn [dq uq]. unfold sumUS, sumSet, zsum in *. cbn in Q0 |- *. rewrite Ns in Q0. lia.
      * intros f Hf. destruct (Ds f Hf) as (w0 & H0 & K0).
        destruct (wupd_keep (wins s) (k, sgen sl, sid) u 0 w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
      * intros i v Hv. destruct (Us' i v Hv) as (w0 & H0 & K0).
        destruct (wupd_keep (wins s) (k, sgen sl, sid) u 0 w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
    + intros w' Hw'. apply in_wupd in Hw' as (w0 & H0 & ->). pose proof (fi_wmax _ I w0 H0) as M0.
      destruct (keyeq (wkey w0) (k, sgen sl, sid)) eqn:E; [|exact M0].
      apply keyeq_iff in E. rewrite (wfind_same s w w0 _ I W H0 E) in M0 |- *. unfold wsw, wrw in *. cbn in *. lia.
  - destruct (Z.leb 0 (sinit c + d) && Z.leb (sinit c + d) MAXW && wbound (wins s) k (sgen sl) wsw d) eqn:G; [|discriminate].
    injection H as <- _. apply andb_true_iff in G as (G & B). apply andb_true_iff in G as (G1 & G2).
    apply Z.leb_le in G1, G2.
    apply (finv_local s k sl c); [exact I|exact S|exact C|apply wkey_wall|exact (wall_slot _ _ _ _ _)| |].
    + split; cbn [scw rcw sinit rinit dq uq].
      * intros D. congruence.
      * unfold sumUC, zsum in *. cbn in Cn. lia.
      * unfold sumSet, zsum in *. cbn in St. lia.
      * lia.
      * exact Dp.
      * exact Up'.
      * intros _ w' Hw' Oc. apply in_wall in Hw' as (w0 & H0 & ->). unfold StrEq.
        destruct (oncur k (sgen sl) (wkey w0)) eqn:E; [|rewrite E in Oc; discriminate].
        pose proof (Sr V w0 H0 E) as Q0. unfold StrEq in Q0. try rewrite Uq in Q0. rewrite wkey_triple.
        cbn [dq uq]. unfold sumUS, sumSet, zsum in *. cbn in Q0 |- *. unfold wsw, wrw in *. cbn in *. lia.
      * intros f Hf. destruct (Ds f Hf) as (w0 & H0 & K0).
        destruct (wall_keep (wins s) k (sgen sl) d 0 w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
      * intros i v Hv. destruct (Us' i v Hv) as (w0 & H0 & K0).
        destruct (wall_keep (wins s) k (sgen sl) d 0 w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
    + intros w' Hw'. apply in_wall in Hw' as (w0 & H0 & ->). pose proof (fi_wmax _ I w0 H0) as M0.
      destruct (oncur k (sgen sl) (wkey w0)) eqn:E; [|exact M0].
      pose proof (wbound_le _ _ _ _ _ w0 B H0 E). unfold wsw, wrw in *. cbn in *. lia.
Qed.


(** ** Slots and stream keys under base steps *)

Lemma mstep_slot_live (c : mst Q) (e : mev Q R) c' l : mstep lim c e = Some (c', l) ->
  length (mslots c') = length (mslots c) /\
  forall k sl, nth_error (mslots c) k = Some sl -> exists sl', nth_error (mslots c') k = Some sl' /\
    ((e = MOpen k /\ slive sl' = true /\ snext sl' = 0) \/ (e = MClose k /\ slive sl' = false) \/
     (e <> MOpen k /\ e <> MClose k /\ sgen sl' = sgen sl /\ slive sl' = slive sl)).
Proof.
  intros H. destruct e as [c0 q|k0|g k0|k0 sid|k0 sid r fin|k0 sid|k0]; cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H.
  - injection H as <- _. split; [reflexivity|]. intros k sl E. exists sl. split; [exact E|]. right. right. repeat split; discriminate.
  - destruct (nth_error (mslots c) k0) as [sl0|] eqn:S0; [|discriminate]. destruct (slive sl0); [discriminate|].
    injection H as <- _. cbn. split; [apply set_nth_length|]. intros k sl E.
    destruct (Nat.eq_dec k0 k) as [<-|Ne].
    + eexists; split; [exact (set_nth_eq _ _ _ _ S0)|]. left. auto.
    + rewrite set_nth_neq by exact Ne. exists sl. split; [exact E|]. right. right. repeat split; try discriminate. intros Ex. injection Ex. exact Ne.
  - destruct (nth_error (mslots c) k0) as [sl0|] eqn:S0; [|discriminate].
    destruct (slive sl0 && _ && _ && _) eqn:G; [|discriminate].
    apply andb_true_iff in G as (G & _). apply andb_true_iff in G as (G & _). apply andb_true_iff in G as (V & _).
    injection H as <- _. cbn. split; [apply set_nth_length|]. intros k sl E.
    destruct (Nat.eq_dec k0 k) as [<-|Ne].
    + rewrite S0 in E. injection E as <-. eexists; split; [exact (set_nth_eq _ _ _ _ S0)|]. right. right. cbn.
      repeat split; try discriminate. rewrite V. reflexivity.
    + rewrite set_nth_neq by exact Ne. exists sl. split; [exact E|]. right. right. repeat split; discriminate.
  - apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & -> & _). split; [reflexivity|]. intros k sl E. exists sl. split; [exact E|]. right. right. repeat split; discriminate.
  - apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & -> & _). split; [reflexivity|]. intros k sl E. exists sl. split; [exact E|]. right. right. repeat split; discriminate.
  - apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & -> & _). split; [reflexivity|]. intros k sl E. exists sl. split; [exact E|]. right. right. repeat split; discriminate.
  - destruct (nth_error (mslots c) k0) as [sl0|] eqn:S0; [|discriminate]. destruct (slive sl0); [|discriminate].
    injection H as <- _. cbn. split; [apply set_nth_length|]. intros k sl E.
    destruct (Nat.eq_dec k0 k) as [<-|Ne].
    + eexists; split; [exact (set_nth_eq _ _ _ _ S0)|]. right. left. auto.
    + rewrite set_nth_neq by exact Ne. exists sl. split; [exact E|]. right. right. repeat split; try discriminate. intros Ex. injection Ex. exact Ne.
Qed.

Definition new_keys (c : mst Q) (e : mev Q R) : list key :=
  match e with
  | MStart _ k => match nth_error (mslots c) k with Some sl => [(k, sgen sl, 2 * snext sl + 1)] | None => [] end
  | _ => []
  end.

Lemma mstep_keys (c : mst Q) (e : mev Q R) c' l : mstep lim c e = Some (c', l) ->
  map skey (mstr c') = map skey (mstr c) ++ new_keys c e.
Proof.
  intros H. destruct e as [c0 q|k0|g k0|k0 sid|k0 sid r fin|k0 sid|k0]; cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H;
    cbn [new_keys]; rewrite ?app_nil_r.
  - injection H as <- _. reflexivity.
  - destruct (nth_error (mslots c) k0); [|discriminate]. destruct (slive _); [discriminate|]. injection H as <- _. reflexivity.
  - destruct (nth_error (mslots c) k0) as [sl0|]; [|discriminate]. destruct (_ && _); [|discriminate].
    injection H as <- _. cbn. rewrite map_app. reflexivity.
  - apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & -> & _). cbn. apply upd_keys.
  - apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & -> & _). cbn. apply upd_keys.
  - apply local_shape in H as (? & ? & ? & _ & _ & _ & _ & -> & _). cbn. apply upd_keys.
  - destruct (nth_error (mslots c) k0); [|discriminate]. destruct (slive _); [|discriminate]. injection H as <- _.
    cbn. apply map_pres. apply rst_on_key.
Qed.

Lemma run_resets_keys' (c : mst Q) k sids c' ls : run lim c (map (fun sid => @MReset Q R k sid) sids) = Some (c', ls) ->
  map skey (mstr c') = map skey (mstr c).
Proof.
  revert c ls. induction sids as [|sid sids IH]; cbn -[mstep]; intros c ls H.
  - injection H as <- _. reflexivity.
  - destruct (mstep lim c (@MReset Q R k sid)) as [(c1, l1)|] eqn:E; [|discriminate].
    destruct (run lim c1 _) as [(c2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    rewrite (IH _ _ F). rewrite (mstep_keys _ _ _ _ E). cbn. apply app_nil_r.
Qed.

Definition tnew_keys (b : tst Q) (e : tev Q R) : list key :=
  match e with TCore e0 => new_keys (core b) e0 | _ => [] end.

Lemma tstep_keys (b : tst Q) (e : tev Q R) b' l : tstep b e = Some (b', l) ->
  map skey (mstr (core b')) = map skey (mstr (core b)) ++ tnew_keys b e.
Proof.
  intros H. destruct e as [e0|k sid|k sid rf|k L|k|k sid]; cbn -[mstep run] in H; cbn [tnew_keys].
  - destruct (_ && _); [|discriminate]. destruct (mstep lim (core b) e0) as [(c', l0)|] eqn:M; [|discriminate].
    injection H as <- _. exact (mstep_keys _ _ _ _ M).
  - destruct (mstep lim (core b) _) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _. exact (mstep_keys _ _ _ _ M).
  - destruct (mstep lim (core b) _) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _. exact (mstep_keys _ _ _ _ M).
  - destruct (nth_error _ k); [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (run lim (core b) _) as [(c', ls)|] eqn:Rr; [|discriminate]. injection H as <- _.
    rewrite app_nil_r. exact (run_resets_keys' _ _ _ _ _ Rr).
  - destruct (mstep lim (core b) _) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _. exact (mstep_keys _ _ _ _ M).
  - destruct (nth_error _ k); [|discriminate]. destruct (slive _); [|discriminate].
    destruct (why_of b _) as [[| | |]|]; try discriminate. injection H as <- _. rewrite app_nil_r. reflexivity.
Qed.

Lemma tstep_slot_live (b : tst Q) (e : tev Q R) b' l : tstep b e = Some (b', l) ->
  length (mslots (core b')) = length (mslots (core b)) /\
  forall k sl, nth_error (mslots (core b)) k = Some sl -> exists sl', nth_error (mslots (core b')) k = Some sl' /\
    ((e = TCore (MOpen k) /\ slive sl' = true /\ snext sl' = 0) \/ (e = TDrop k /\ slive sl' = false) \/
     (e <> TCore (MOpen k) /\ e <> TDrop k /\ sgen sl' = sgen sl /\ slive sl' = slive sl)).
Proof.
  intros H. destruct e as [e0|k0 sid|k0 sid rf|k0 L|k0|k0 sid]; cbn -[mstep run] in H.
  - destruct (core_ok e0 && _) eqn:G; [|discriminate]. destruct (mstep lim (core b) e0) as [(c', l0)|] eqn:M; [|discriminate].
    injection H as <- _. destruct (mstep_slot_live _ _ _ _ M) as (Ln & Sl). split; [exact Ln|]. intros k sl E.
    destruct (Sl k sl E) as (sl' & E' & [(-> & A)|[(-> & A)|(N1 & N2 & A)]]); exists sl'; split; auto.
    + cbn in G. discriminate.
    + right. right. split; [intros Ex; injection Ex; exact N1|]. split; [discriminate|exact A].
  - destruct (mstep lim (core b) _) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _.
    destruct (mstep_slot_live _ _ _ _ M) as (Ln & Sl). split; [exact Ln|]. intros k sl E.
    destruct (Sl k sl E) as (sl' & E' & [(Ex & _)|[(Ex & _)|(_ & _ & A)]]); [discriminate|discriminate|]. exists sl'.
    split; [exact E'|]. right. right. split; [discriminate|]. split; [discriminate|exact A].
  - destruct (mstep lim (core b) _) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _.
    destruct (mstep_slot_live _ _ _ _ M) as (Ln & Sl). split; [exact Ln|]. intros k sl E.
    destruct (Sl k sl E) as (sl' & E' & [(Ex & _)|[(Ex & _)|(_ & _ & A)]]); [discriminate|discriminate|]. exists sl'.
    split; [exact E'|]. right. right. split; [discriminate|]. split; [discriminate|exact A].
  - destruct (nth_error _ k0); [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (run lim (core b) _) as [(c', ls)|] eqn:Rr; [|discriminate]. injection H as <- _.
    destruct (run_resets_slots lim _ _ _ _ _ Rr) as (Ss & _). cbn. rewrite Ss. split; [reflexivity|].
    intros k sl E. exists sl. split; [exact E|]. right. right. repeat split; discriminate.
  - destruct (mstep lim (core b) _) as [(c', l0)|] eqn:M; [|discriminate]. injection H as <- _.
    destruct (mstep_slot_live _ _ _ _ M) as (Ln & Sl). split; [exact Ln|]. intros k sl E.
    destruct (Sl k sl E) as (sl' & E' & [(Ex & _)|[(Ex & A)|(_ & N2 & A)]]); [discriminate| |]; exists sl'; split; auto.
    + injection Ex as ->. auto.
    + right. right. split; [discriminate|]. split; [intros Ex; injection Ex as ->; apply N2; reflexivity|exact A].
  - destruct (nth_error _ k0); [|discriminate]. destruct (slive _); [|discriminate].
    destruct (why_of b _) as [[| | |]|]; try discriminate. injection H as <- _. split; [reflexivity|].
    intros k sl E. exists sl. split; [exact E|]. right. right. repeat split; discriminate.
Qed.


Lemma recv_base (b : tst Q) k gn (f : frame R) b' l : tstep b (recv_ev b k gn f) = Some (b', l) ->
  mslots (core b') = mslots (core b) /\ map skey (mstr (core b')) = map skey (mstr (core b)).
Proof.
  unfold recv_ev. intros H. destruct (why_of b (k, gn, fsid f)) as [[| | |]|];
    try (destruct (late_no_delivery lim _ _ _ _ _ H) as (Ec & _); rewrite Ec; auto);
    (cbn -[mstep] in H; destruct (mstep lim (core b) _) as [(c', l0)|] eqn:M; [|discriminate]; injection H as <- _;
     cbn -[local] in M; pose proof M as M'; apply local_shape in M as (? & ? & ? & _ & _ & _ & _ & -> & _);
     split; [reflexivity|apply upd_keys]).
Qed.

Lemma finv_recv s k s' l : FInv s -> fstep s (FRecv k) = Some (s', l) -> FInv s'.
Proof.
  intros I H. cbn [ESFlow.fstep] in H.
  destruct (slot_at s k) as [sl|] eqn:S; [|discriminate]. destruct (fc_at s k) as [c|] eqn:C; [|discriminate].
  destruct (dq c) as [|f rest] eqn:Dq; [discriminate|].
  destruct (tstep (base s) (recv_ev (base s) k (sgen sl) f)) as [(b', l0)|] eqn:E; [|discriminate].
  injection H as <- _. pose proof (fi_slot _ I k sl c S C) as O. destruct O as [Dd Cn St Rg Dp Up Sr Ds Us].
  assert (V : slive sl = true).
  { destruct (slive sl) eqn:V; [reflexivity|]. specialize (Dd eq_refl). rewrite Dd in Dq. discriminate. }
  destruct (recv_base _ _ _ _ _ _ E) as (Sb & Kb).
  pose proof (Dp f ltac:(rewrite Dq; left; reflexivity)) as Pf.
  set (x := (k, sgen sl, fsid f)).
  assert (Kx : kslot x = k) by reflexivity.
  apply (finv_local2 s b' k sl c); [exact I|exact (tinv_step lim _ _ _ _ (fi_t _ I) E)|exact Sb|exact Kb|exact S|exact C
    |apply wkey_wupd|exact (wupd_slot _ _ _ _ k Kx)| |].
  - rewrite Dq in Cn, Dp, Ds. split; cbn [scw rcw sinit rinit dq uq].
    + intros D. congruence.
    + rewrite sumDall_cons in Cn. lia.
    + exact St.
    + lia.
    + intros g Hg. apply Dp. right. exact Hg.
    + exact Up.
    + intros _ w' Hw' Oc. apply in_wupd in Hw' as (w0 & H0 & ->). unfold StrEq.
      pose proof (Sr V w0 H0) as Q0. unfold StrEq in Q0. rewrite Dq in Q0.
      destruct (keyeq (wkey w0) x) eqn:Ex.
      * apply keyeq_iff in Ex. rewrite wkey_triple in Oc |- *. specialize (Q0 Oc). rewrite sumDs_cons in Q0.
        rewrite Ex in Q0 |- *. unfold x, ksid in *. cbn in *. rewrite Nat.eqb_refl in Q0. unfold sumDs, sumUS, sumSet, zsum, wsw, wrw in *. cbn in *. lia.
      * specialize (Q0 Oc). rewrite sumDs_cons in Q0.
        assert (Ns : Nat.eqb (fsid f) (ksid (wkey w0)) = false).
        { apply Nat.eqb_neq. intros Es. apply oncur_key in Oc as (O1 & O2).
          assert (wkey w0 = x) by (apply key_parts; auto). rewrite H, keyeq_refl in Ex. discriminate. }
        rewrite Ns in Q0. cbn [dq uq]. lia.
    + intros g Hg. destruct (Ds g (or_intror Hg)) as (w0 & H0 & K0).
      destruct (wupd_keep (wins s) x 0 (- flen f) w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
    + intros i u Hu. destruct (Us i u Hu) as (w0 & H0 & K0).
      destruct (wupd_keep (wins s) x 0 (- flen f) w0 H0) as (w1 & H1 & K1). exists w1. rewrite K1. auto.
  - intros w' Hw'. apply in_wupd in Hw' as (w0 & H0 & ->). pose proof (fi_wmax _ I w0 H0) as M0.
    destruct (keyeq _ _); [|exact M0]. unfold wsw, wrw in *. cbn in *. lia.
Qed.


Lemma nodup_snoc_notin {A} (l : list A) x : NoDup (l ++ [x]) -> ~ In x l.
Proof.
  induction l as [|a l IH]; cbn; intros N H; [contradiction|]. inversion N as [|? ? Na N']; subst.
  destruct H as [<-|H]; [apply Na; apply in_or_app; right; left; reflexivity|exact (IH N' H)].
Qed.

Lemma slotok_sl k sl sl' c ws : sgen sl' = sgen sl -> slive sl' = slive sl -> SlotOK k sl c ws -> SlotOK k sl' c ws.
Proof.
  intros G L [Dd Cn St Rg Dp Up Sr Ds Us]. split; auto.
  - rewrite L. exact Dd.
  - rewrite L, G. exact Sr.
  - rewrite G. exact Ds.
  - rewrite G. exact Us.
Qed.

Lemma slotok_app k sl c ws nw : SlotOK k sl c ws ->
  (forall w, In w nw -> slive sl = true -> oncur k (sgen sl) (wkey w) = true -> StrEq k (sgen sl) c w) ->
  SlotOK k sl c (ws ++ nw).
Proof.
  intros [Dd Cn St Rg Dp Up Sr Ds Us] N. split; auto.
  - intros V w Hw Oc. apply in_app_or in Hw as [Hw|Hw]; [exact (Sr V w Hw Oc)|exact (N w Hw V Oc)].
  - intros f Hf. destruct (Ds f Hf) as (w & Hw & K). exists w. split; [apply in_or_app; left; exact Hw|exact K].
  - intros i u Hu. destruct (Us i u Hu) as (w & Hw & K). exists w. split; [apply in_or_app; left; exact Hw|exact K].
Qed.

Lemma ft_wins_shape s (e : tev Q R) : FInv s ->
  exists nw, ft_wins s e = wins s ++ nw /\ map wkey nw = tnew_keys (base s) e /\
    forall w, In w nw -> exists g k sl c, e = TCore (MStart g k) /\ slot_at s k = Some sl /\ fc_at s k = Some c /\
      w = ((k, sgen sl, 2 * snext sl + 1), sinit c, rinit c).
Proof.
  intros I. destruct e as [[c0 q|k0|g k0|k0 sid|k0 sid r fin|k0 sid|k0]|k0 sid|k0 sid rf|k0 L|k0|k0 sid];
    try (exists []; rewrite app_nil_r; split; [reflexivity|split; [reflexivity|intros w []]]).
  cbn [ft_wins tnew_keys new_keys]. fold (slot_at s k0).
  destruct (slot_at s k0) as [sl|] eqn:S.
  - destruct (fc_at s k0) as [c|] eqn:C.
    + exists [((k0, sgen sl, 2 * snext sl + 1), sinit c, rinit c)]. split; [reflexivity|]. split; [reflexivity|].
      intros w [<-|[]]. exists g, k0, sl, c. auto.
    + exfalso. unfold fc_at in C. apply nth_error_None in C. rewrite (fi_len _ I) in C.
      unfold slot_at in S. assert (k0 < length (mslots (core (base s)))) by (apply nth_error_Some; congruence). lia.
  - exists []. rewrite app_nil_r. split; [reflexivity|split; [reflexivity|intros w []]].
Qed.

Lemma finv_ft s e0 s' l : FInv s -> fstep s (FT e0) = Some (s', l) -> FInv s'.
Proof.
  intros I H. cbn [ESFlow.fstep] in H.
  destruct (ft_ok s e0) eqn:Ok; [|discriminate].
  destruct (tstep (base s) e0) as [(b', l0)|] eqn:E; [|discriminate]. injection H as <- _.
  pose proof (tinv_step lim _ _ _ _ (fi_t _ I) E) as Tb.
  destruct (tstep_slot_live _ _ _ _ E) as (Ln & Sl).
  pose proof (tstep_keys _ _ _ _ E) as Kb.
  destruct (ft_wins_shape s e0 I) as (nw & Wn & Kn & Nw).
  pose proof (mi_keys _ _ (ti_core _ _ Tb)) as NdB.
  assert (Kall : map wkey (ft_wins s e0) = map skey (mstr (core b'))).
  { rewrite Wn, map_app, Kb, Kn, (fi_keys _ I). reflexivity. }
  split; cbn [base fcs wins].
  - exact Tb.
  - unfold ft_fcs. rewrite Ln, <- (fi_len _ I).
    destruct e0 as [[]| | | | |]; try reflexivity; apply set_nth_length.
  - exact Kall.
  - intros j sl' c' S' C'. unfold slot_at in S'. cbn in S'.
    assert (Hj : exists sl, nth_error (mslots (core (base s))) j = Some sl).
    { destruct (nth_error (mslots (core (base s))) j) as [sl|] eqn:Ej; [eauto|].
      apply nth_error_None in Ej. rewrite <- Ln in Ej. apply nth_error_None in Ej. congruence. }
    destruct Hj as (sl & Sj). destruct (Sl j sl Sj) as (sl'' & S'' & Cs). rewrite S' in S''. injection S'' as <-.
    assert (Cj : exists c, fc_at s j = Some c).
    { destruct (fc_at s j) as [c|] eqn:Cj; [eauto|]. unfold fc_at in Cj. apply nth_error_None in Cj.
      rewrite (fi_len _ I) in Cj. apply nth_error_None in Cj. congruence. }
    destruct Cj as (c & Cj). pose proof (fi_slot _ I j sl c Sj Cj) as O.
    unfold fc_at in C'. cbn in C'.
    destruct Cs as [(-> & Lv & Sn)|[(-> & Lv)|(N1 & N2 & Gs & Ls)]].
    + cbn [ft_fcs] in C'. rewrite (set_nth_eq _ _ _ c Cj) in C'. injection C' as <-.
      split; cbn; try (intros; contradiction); try (unfold MAXW, INITW; lia).
      * intros D. congruence.
      * intros _ w Hw Oc. exfalso. assert (Hk : In (wkey w) (map skey (mstr (core b')))) by (rewrite <- Kall; apply in_map; exact Hw).
        apply in_map_iff in Hk as (t & Kt & Ht). destruct (mi_slot _ _ (ti_core _ _ Tb) t Ht) as (sl0 & S0 & Gk).
        apply oncur_key in Oc as (O1 & O2). rewrite Kt, O1, S' in S0. injection S0 as <-. rewrite Kt in Gk. destruct Gk as [Gk|(Gk & n0 & _ & Ln0)]; lia.
    + cbn [ft_fcs] in C'. rewrite (set_nth_eq _ _ _ c Cj) in C'. injection C' as <-. exact (fresh_ok j sl' _ Lv).
    + assert (Cc : c' = c).
      { unfold ft_fcs in C'.
        assert (Gen : forall k1, (e0 = TCore (MOpen k1) \/ e0 = TDrop k1) -> k1 <> j).
        { intros k1 [Ex|Ex] Ek; subst k1; [exact (N1 Ex)|exact (N2 Ex)]. }
        destruct e0 as [[c0 q|k1|g k1|k1 sid|k1 sid r fin|k1 sid|k1]|k1 sid|k1 sid rf|k1 L|k1|k1 sid];
          first [rewrite set_nth_neq in C' by (apply Gen; auto)|idtac];
          unfold fc_at in Cj; rewrite Cj in C'; injection C' as <-; reflexivity. }
      subst c'. rewrite Wn. apply (slotok_sl j sl sl' c _ Gs Ls). apply slotok_app; [exact O|].
      intros w Hw V Oc. destruct (Nw w Hw) as (g & k & slk & ck & -> & Sk & Ck & ->).
      apply oncur_key in Oc as (O1 & O2). cbn in O1, O2. subst k. unfold slot_at in Sk. rewrite Sj in Sk. injection Sk as <-.
      rewrite Cj in Ck. injection Ck as <-.
      assert (Fr : ~ In (j, sgen sl, 2 * snext sl + 1) (map wkey (wins s))).
      { apply nodup_snoc_notin. cbn [tnew_keys new_keys] in Kn. rewrite Sj in Kn. rewrite <- Kn, <- map_app, <- Wn, Kall. exact NdB. }
      destruct O as [Dd Cn St Rg Dp Up Sr Ds Us].
      assert (D0 : sumDs (2 * snext sl + 1) (dq c) = 0%Z).
      { apply zsum_zero. intros f Hf. destruct (Nat.eqb_spec (fsid f) (2 * snext sl + 1)) as [Ef|]; [|reflexivity].
        exfalso. destruct (Ds f Hf) as (w0 & H0 & K0). apply Fr. rewrite <- Ef, <- K0. apply in_map. exact H0. }
      assert (U0 : sumUS (2 * snext sl + 1) (uq c) = 0%Z).
      { apply zsum_zero. intros [v|i v|d] Hu; try reflexivity. destruct (Nat.eqb_spec i (2 * snext sl + 1)) as [Ei|]; [|reflexivity].
        exfalso. destruct (Us i v Hu) as (w0 & H0 & K0). apply Fr. rewrite <- Ei, <- K0. apply in_map. exact H0. }
      unfold StrEq. cbn [wkey wsw wrw fst snd]. unfold ksid. cbn. unfold ksid in D0, U0. cbn in D0, U0.
      rewrite D0, U0. lia.
  - intros w Hw. rewrite Wn in Hw. apply in_app_or in Hw as [Hw|Hw]; [exact (fi_wmax _ I w Hw)|].
    destruct (Nw w Hw) as (g & k & slk & ck & _ & Sk & Ck & ->).
    destruct (so_range _ _ _ _ (fi_slot _ I k slk ck Sk Ck)) as (_ & _ & A & B). cbn. lia.
Qed.

(** INV91: the initial state. *)
Theorem finv_init s : FInit s -> FInv s.
Proof.
  intros (Ti & Fc & W). destruct Ti as (Mi & Ln & Dn & Wy & Gw) eqn:Ti'.
  split.
  - apply tinv_init. exact Ti.
  - rewrite Fc, length_map. reflexivity.
  - rewrite W, (proj1 (proj2 Mi)). reflexivity.
  - intros k sl c S C. unfold fc_at in C. rewrite Fc in C. rewrite nth_error_map in C. unfold slot_at in S.
    rewrite S in C. cbn in C. injection C as <-. apply fresh_ok. apply (proj2 (proj2 Mi)). exact (nth_error_In _ _ S).
  - rewrite W. intros w [].
Qed.

(** INV89: every step preserves [FInv]. *)
Theorem finv_step s e s' l : FInv s -> fstep s e = Some (s', l) -> FInv s'.
Proof.
  destruct e as [e0|k sid n r fin|k|k u|k sid u|k v|k].
  - apply finv_ft.
  - apply finv_send.
  - apply finv_recv.
  - apply finv_updconn.
  - apply finv_updstr.
  - apply finv_set.
  - apply finv_uarr.
Qed.

Theorem finv : Invariant (fstate Q R) (fev Q R) FInit (FStep lim) FInv.
Proof.
  apply ind_invariant. split; [exact finv_init|]. intros s e s' I (l & H). exact (finv_step s e s' l I H).
Qed.

Theorem finv_run s es s' ls : FInv s -> frun lim s es = Some (s', ls) -> FInv s'.
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[ESFlow.fstep]; intros s ls I H.
  - injection H as <- _. exact I.
  - destruct (ESFlow.fstep lim s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (frun lim s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    exact (IH s1 ls' (finv_step s e s1 l I E) F).
Qed.

End Inv.
