(** * Memory as a list of regions with facts, through stores and calls

    [KeepRun] walks a caller of [ngx_http_create_request] that writes to a
    dozen structs.  The state it carries is a list [ws] of regions, each with
    the facts known of it:

    - [St rdy ws m]: every region of [ws] belongs to the callers, its facts
      hold in [m], and [m] meets [rdy];
    - [Dj]: no two regions of the list meet;
    - [At]: the l-value [a] is at a constant offset from a pointer;
    - [s_store], [s_new], [s_bits], [s_keep]: an assignment through [a]
      rewrites the facts of one entry of the list; [s_rd] reads one;
    - [Frame], [st_frame]: what a callee owes that writes only in given
      places, and what then remains.  The contract names places, never the
      values left there. *)

From Stdlib Require Import List Permutation ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import RunTo ReqMem InitRun.
Import ListNotations.
Local Open Scope Z_scope.

Notation cell := (region * list fact)%type.

(** Bytes [d], ..., [d + k - 1] after a pointer. *)
Definition rgo (v : val) (d k : Z) : region := match v with Vptr b o => (b, Ptrofs.unsigned o + d, k) | _ => (1%positive, 0, 0) end.

Definition Dj (rs : list region) : Prop := ForallOrdPairs apart rs.
Lemma dj_in (ws : list cell) : Dj (map fst ws) -> forall w v, In w ws -> In v ws -> w = v \/ apart (fst w) (fst v).
Proof.
  unfold Dj. induction ws as [|x ws IH]; intros D w v Iw Iv; [destruct Iw|]. cbn in D. inv D. rewrite Forall_forall in *.
  destruct Iw as [<-|Iw], Iv as [<-|Iv]; auto.
  - right. auto using in_map.
  - right. apply apart_sym. auto using in_map.
Qed.
Lemma dj_perm a b : Permutation a b -> Dj a -> Dj b.
Proof.
  unfold Dj. induction 1; intros D; auto.
  - inv D. constructor; auto. eapply Permutation_Forall; eassumption.
  - inv D. match goal with H : Forall _ (_ :: _) |- _ => inv H end. match goal with H : ForallOrdPairs _ (_ :: _) |- _ => inv H end.
    constructor; [constructor; [apply apart_sym; assumption|assumption]|constructor; assumption].
Qed.
Lemma dj_app_r a b : Dj (a ++ b) -> Dj b.
Proof. unfold Dj. induction a; intros D; [exact D|]. inv D. auto. Qed.
Lemma dj_app_l a b : Dj (a ++ b) -> Dj a.
Proof. unfold Dj. induction a; intros D; [constructor|]. inv D. constructor; auto. rewrite Forall_app in *. tauto. Qed.

Lemma dj_mid A B C D0 (x : region) : Dj (A ++ B ++ x :: C ++ D0) -> Dj (A ++ x :: D0).
Proof.
  intros H. assert (H1 : Dj (B ++ A ++ x :: C ++ D0)) by (eapply dj_perm; [|exact H]; rewrite !app_assoc; apply Permutation_app_tail, Permutation_app_comm).
  apply dj_app_r in H1. assert (H2 : Dj (C ++ A ++ x :: D0)); [|exact (dj_app_r _ _ H2)]. eapply dj_perm; [|exact H1].
  transitivity (A ++ C ++ x :: D0); [apply Permutation_app_head; exact (Permutation_middle C D0 x)|]. rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
Qed.

Fixpoint upd (i : nat) (w : cell) (ws : list cell) : list cell :=
  match ws, i with
  | [], _ => []
  | _ :: ws, O => w :: ws
  | x :: ws, S i => x :: upd i w ws
  end.
Lemma upd_in w ws : forall i v, In v (upd i w ws) -> v = w \/ exists j, j <> i /\ nth_error ws j = Some v.
Proof.
  induction ws as [|x ws IH]; intros i v I; [destruct i; destruct I|]. destruct i; cbn in I.
  - destruct I as [<-|I]; [auto|]. right. apply In_nth_error in I. destruct I as [j I]. exists (S j). auto.
  - destruct I as [<-|I]; [right; exists O; auto|]. apply IH in I. destruct I as [->|(j & N & I)]; [auto|]. right. exists (S j). auto.
Qed.
Lemma dj_nth (ws : list cell) : Dj (map fst ws) -> forall i j w v, i <> j -> nth_error ws i = Some w -> nth_error ws j = Some v -> apart (fst w) (fst v).
Proof.
  unfold Dj. induction ws as [|x ws IH]; intros D i j w v N Iw Iv; [destruct i; discriminate|]. cbn in D. inv D. rewrite Forall_forall in *.
  destruct i, j; cbn in Iw, Iv; try congruence.
  - injection Iw as <-. apply nth_error_In in Iv. auto using in_map.
  - injection Iv as <-. apply nth_error_In in Iw. apply apart_sym. auto using in_map.
  - eauto.
Qed.

(** [Frame lost fp m m']: the callers keep every region that does not meet
    [lost], and there no byte outside the places [fp] has changed. *)
Definition Frame (own : mem -> region -> Prop) (lost : region) (fp : list region) (m m' : mem) : Prop :=
  forall x, own m x -> apart x lost -> own m' x /\ Mem.unchanged_on (fun b z => inr x b z /\ Forall (fun y => ~ inr y b z) fp) m m'.

Section Cells.
  Variable ge : genv.
  Variables create palloc pcalloc destroy : fundef.
  Hypothesis U : Unit ge create palloc pcalloc destroy.
  Variable A : Alloc ge create palloc pcalloc.
  Local Notation own := (own _ _ _ _ A).
  Local Notation E := empty_env.

  Variable rdy : mem -> Prop.
  Hypothesis rdy_store : forall m y ch b z v m', rdy m -> own m y -> (forall i, z <= i < z + size_chunk ch -> inr y b i) -> Mem.store ch m b z v = Some m' -> rdy m'.

  Definition St (ws : list cell) (m : mem) : Prop := rdy m /\ Forall (fun w => own m (fst w) /\ Facts m (fst w) (snd w)) ws.

  Lemma st_incl ws ws' m : incl ws' ws -> St ws m -> St ws' m.
  Proof. intros I [R H]. split; [exact R|]. rewrite Forall_forall in *. auto. Qed.
  Lemma st_nth ws m i x L : St ws m -> nth_error ws i = Some (x, L) -> own m x /\ Facts m x L.
  Proof. intros [_ H] I. rewrite Forall_forall in H. exact (H _ (nth_error_In _ _ I)). Qed.

  (** The l-value [a] is [p + d]. *)
  Definition At (le : temp_env) (m : mem) (a : expr) (p : val) (d : Z) (bf0 : bitfield) : Prop :=
    forall b' o' bf', eval_lvalue ge E le m a b' o' bf' -> exists b o, p = Vptr b o /\ b' = b /\ o' = Ptrofs.add o (Ptrofs.repr d) /\ bf' = bf0.
  Lemma at_lvp n le m a x d bf p : lvp ge a = Some (x, d, bf) -> le ! x = Some p -> fits_in p n -> At le m a p d bf.
  Proof.
    intros L X F b' o' bf' H. destruct p as [| | | | |b o]; try contradiction. exists b, o. split; [reflexivity|]. exact (lvp_sound _ _ _ _ _ _ _ _ _ _ L X _ _ _ H).
  Qed.
  (** A field of a global variable. *)
  Lemma at_glob le m g sid a f t d bq : foff ge sid f = Some (d, Full) -> Genv.find_symbol ge g = Some bq ->
    At le m (Efield (Evar g (Tstruct sid a)) f t) (Vptr bq Ptrofs.zero) d Full.
  Proof.
    intros Fo Fs b' o' bf' H. exists bq, Ptrofs.zero. split; [reflexivity|]. unfold foff in Fo.
    destruct ((genv_cenv ge) ! sid) as [co|] eqn:Co; [|discriminate]. destruct (co_su co) eqn:Su; [|discriminate].
    destruct (field_offset ge f (co_members co)) as [[d2 bf2]|] eqn:Fd; [|discriminate]. injection Fo as -> ->.
    assert (Q : forall l ofs, eval_expr ge E le m (Evar g (Tstruct sid a)) (Vptr l ofs) -> l = bq /\ ofs = Ptrofs.zero).
    { intros l ofs Ev. inv Ev. match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X; [match goal with Y : E ! _ = Some _ |- _ => discriminate Y end|] end.
      match goal with X : deref_loc _ _ _ _ _ _ |- _ => inv X; cbn in *; try discriminate end. rewrite Fs in *. split; congruence. }
    inversion H; subst; cbn [typeof] in *; [|congruence].
    match goal with X : eval_expr _ _ _ _ _ _ |- _ => destruct (Q _ _ X) as (-> & ->) end.
    match goal with X : Tstruct _ _ = Tstruct _ _ |- _ => injection X as <- <- end. match goal with X : _ ! _ = Some ?c, Y : field_offset _ _ (co_members ?c) = _ |- _ => rewrite Co in X; injection X as <-; rewrite Fd in Y; injection Y as <- <- end. auto.
  Qed.

  Lemma ofs_add o d n : 0 <= d -> d < n -> Ptrofs.unsigned o + n <= Ptrofs.max_unsigned -> Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d.
  Proof.
    intros D0 D1 F. pose proof (Ptrofs.unsigned_range o). unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr d) by lia. rewrite Ptrofs.unsigned_repr by lia. reflexivity.
  Qed.

  Section Steps.
    Context {TR : Run}.
    Variables (K0 : cont) (P : val -> mem -> Prop) (f : function).
    Local Notation Post := (Post ge K0 P).

    (** A store inside entry [i]. *)
    Lemma st_store ws m m' i p n L L' ch d v : Dj (map fst ws) -> nth_error ws i = Some (rg p n, L) -> fits_in p n -> 0 <= d -> d + size_chunk ch <= n ->
      St ws m -> (exists b o, p = Vptr b o /\ Mem.store ch m b (Ptrofs.unsigned o + d) v = Some m') ->
      (Facts m (rg p n) L -> Facts m' (rg p n) L') -> St (upd i (rg p n, L') ws) m'.
    Proof.
      intros D I Ft D0 D1 HS (b & o & -> & S) HL. pose proof (st_nth _ _ _ _ _ HS I) as [Oy Fy]. pose proof (size_chunk_pos ch).
      assert (In' : forall z, Ptrofs.unsigned o + d <= z < Ptrofs.unsigned o + d + size_chunk ch -> inr (rg (Vptr b o) n) b z) by (intros z Hz; cbn; lia).
      split; [exact (rdy_store _ _ _ _ _ _ _ (proj1 HS) Oy In' S)|]. apply Forall_forall. intros w Iw. apply upd_in in Iw. destruct Iw as [->|(j & N & Ij)].
      - split; [exact (al_own_store _ _ _ _ A _ _ _ _ _ _ _ _ Oy Oy In' S)|auto].
      - destruct w as [x Lx]. pose proof (st_nth _ _ _ _ _ HS Ij) as [Ox Fx]. split; [exact (al_own_store _ _ _ _ A _ _ _ _ _ _ _ _ Ox Oy In' S)|].
        exact (facts_other _ _ _ _ _ _ _ _ _ (dj_nth _ D _ _ _ _ N Ij I) In' S Fx).
    Qed.

    Lemma s_new (Q : val -> Prop) i ws a1 a2 k le m d ch p n L : St ws m -> Dj (map fst ws) -> At le m a1 p d Full -> nth_error ws i = Some (rg p n, L) -> fits_in p n ->
      access_mode (typeof a1) = By_value ch -> ((0 <=? d) && (d + size_chunk ch <=? n))%bool = true ->
      (forall v2 v, eval_expr ge E le m a2 v2 -> sem_cast v2 (typeof a2) (typeof a1) m = Some v -> Q (Val.load_result ch v)) -> 
      (forall m', St (upd i (rg p n, (d, ch, Q) :: drop d ch L) ws) m' -> Post (State f Sskip k E le m')) -> Post (State f (Sassign a1 a2) k E le m).
    Proof.
      intros HS D Ha I Ft Am Dd HQ H. apply andb_prop in Dd. rewrite !Z.leb_le in Dd. destruct Dd as [D0 D1]. pose proof (size_chunk_pos ch).
      apply p_assign. intros b1 o1 bf v2 v m' L1 E2 C As. destruct (Ha _ _ _ L1) as (b & o & -> & -> & -> & ->). cbn [fits_in] in Ft.
      inv As; [|congruence]. match goal with X : access_mode _ = By_value _ |- _ => rewrite Am in X; inv X end.
      match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => rename X into S end. unfold Mem.storev in S.
      destruct (zle _ _); [|discriminate S]. rewrite (ofs_add _ _ n) in S by lia.
      apply H. eapply st_store; [exact D|exact I|exact Ft|exact D0|exact D1|exact HS|exists b, o; split; [reflexivity|exact S]|]. intros F.
      exact (facts_new _ _ _ _ _ _ _ _ _ _ D0 D1 (HQ _ _ E2 C) S F).
    Qed.
    Lemma s_store i ws a1 a2 k le m d ch p n L : St ws m -> Dj (map fst ws) -> At le m a1 p d Full -> nth_error ws i = Some (rg p n, L) -> fits_in p n ->
      access_mode (typeof a1) = By_value ch -> ((0 <=? d) && (d + size_chunk ch <=? n))%bool = true -> 
      (forall m', St (upd i (rg p n, drop d ch L) ws) m' -> Post (State f Sskip k E le m')) -> Post (State f (Sassign a1 a2) k E le m).
    Proof.
      intros HS D Ha I Ft Am Dd H. apply andb_prop in Dd. rewrite !Z.leb_le in Dd. destruct Dd as [D0 D1]. pose proof (size_chunk_pos ch).
      apply p_assign. intros b1 o1 bf v2 v m' L1 E2 C As. destruct (Ha _ _ _ L1) as (b & o & -> & -> & -> & ->). cbn [fits_in] in Ft.
      inv As; [|congruence]. match goal with X : access_mode _ = By_value _ |- _ => rewrite Am in X; inv X end.
      match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => rename X into S end. unfold Mem.storev in S.
      destruct (zle _ _); [|discriminate S]. rewrite (ofs_add _ _ n) in S by lia.
      apply H. eapply st_store; [exact D|exact I|exact Ft|exact D0|exact D1|exact HS|exists b, o; split; [reflexivity|exact S]|]. intros F.
      exact (facts_same _ _ _ _ _ _ _ _ _ S F).
    Qed.
    (** The same into an entry known only to be in the list. *)
    Lemma s_keep ws a1 a2 k le m d ch p n L : St ws m -> Dj (map fst ws) -> At le m a1 p d Full -> In (rg p n, L) ws -> fits_in p n ->
      access_mode (typeof a1) = By_value ch -> ((0 <=? d) && (d + size_chunk ch <=? n))%bool = true -> drop d ch L = L -> 
      (forall m', St ws m' -> Post (State f Sskip k E le m')) -> Post (State f (Sassign a1 a2) k E le m).
    Proof.
      intros HS D Ha I Ft Am Dd Dr H. apply In_nth_error in I. destruct I as [i I]. eapply s_store; try eassumption. intros m' H'. apply H. rewrite Dr in H'.
      replace (upd i (rg p n, L) ws) with ws in H'; [exact H'|]. clear - I. revert i I. induction ws as [|x ws IH]; intros i I; [destruct i; discriminate|].
      destruct i; cbn in *; [injection I as ->; reflexivity|]. rewrite <- IH by exact I. reflexivity.
    Qed.

    (** A bitfield of the 32-bit unit at [d]: its facts are forgotten, or
        kept if they are of other bits. *)
    Lemma s_bits i ws a1 a2 k le m d q w p n L L' : St ws m -> Dj (map fst ws) -> At le m a1 p d (Bits I32 Unsigned q w) -> nth_error ws i = Some (rg p n, L) -> fits_in p n ->
      typeof a1 = tint -> ((0 <=? d) && (d + 4 <=? n))%bool = true -> 
      L' = drop d Mint32 L \/ (L' = L /\ exists L1 ps L2, L = L1 ++ (d, Mint32, bits0 ps) :: L2 /\ forallb (clear_of d Mint32) (L1 ++ L2) = true /\ Forall (fun i => i < q \/ q + w <= i) ps) ->
      (forall m', St (upd i (rg p n, L') ws) m' -> Post (State f Sskip k E le m')) -> Post (State f (Sassign a1 a2) k E le m).
    Proof.
      intros HS D Ha I Ft Ty Dd HL H. apply andb_prop in Dd. rewrite !Z.leb_le in Dd. destruct Dd as [D0 D1].
      apply p_assign. intros b1 o1 bf v2 v m' L1 E2 C As. destruct (Ha _ _ _ L1) as (b & o & -> & -> & -> & ->). cbn [fits_in] in Ft.
      rewrite Ty in As. inv As. match goal with X : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv X end.
      cbn [bitsize_intsize bitsize_carrier chunk_for_carrier] in *.
      match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => rename X into S end. match goal with X : Mem.loadv _ _ _ = Some _ |- _ => rename X into Ld end.
      unfold Mem.storev in S. unfold Mem.loadv in Ld. destruct (zle _ _); [|discriminate S]. rewrite (ofs_add _ _ n) in S, Ld by lia.
      change (first_bit I32 q w) with q in S.
      apply H. eapply (st_store ws m m' i _ n L L' Mint32 d); [exact D|exact I|exact Ft|exact D0|exact D1|exact HS|exists b, o; split; [reflexivity|exact S]|]. intros F.
      destruct HL as [->|(-> & M1 & ps & M2 & -> & Cl & Fp)]; [exact (facts_same _ _ _ _ _ _ _ _ _ S F)|].
      eapply facts_bits; [| | |exact Fp|exact Ld|exact S|exact Cl|exact F]; lia.
    Qed.

    Lemma s_rd i ws le m a p d ch v w n L : St ws m -> At le m a p d Full -> match a with Efield _ _ _ | Ederef _ _ => True | _ => False end ->
      nth_error ws i = Some (rg p n, L) -> fits_in p n -> access_mode (typeof a) = By_value ch -> In (d, ch, is w) L -> eval_expr ge E le m a v -> v = w.
    Proof.
      intros HS Ha Sh I Ft Am If Ev. destruct (st_nth _ _ _ _ _ HS I) as [_ F]. unfold Facts in F. rewrite Forall_forall in F. specialize (F _ If).
      inv Ev; try contradiction. match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (Ha _ _ _ X) as (b & o & -> & -> & -> & ->) end. cbn [fits_in rg] in *.
      cbn in F. destruct F as (D0 & D1 & w' & Ld & ->). pose proof (size_chunk_pos ch).
      match goal with X : deref_loc _ _ _ _ _ _ |- _ => inv X; try congruence end.
      match goal with X : access_mode _ = By_value _ |- _ => rewrite Am in X; inv X end.
      match goal with X : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in X; destruct (zle _ _); [|discriminate X]; rewrite (ofs_add _ _ n) in X by lia end.
      congruence.
    Qed.
  End Steps.

  (** ** Callees that write only in given places *)

  Definition fact_at (x : region) (g : fact) : region := let '(b, lo, _) := x in let '(d, ch, _) := g in (b, lo + d, size_chunk ch).

  Lemma facts_frame lost fp m m' x L : Frame own lost fp m m' -> own m x -> apart x lost ->
    Forall (fun g => Forall (apart (fact_at x g)) fp) L -> Facts m x L -> own m' x /\ Facts m' x L.
  Proof.
    intros Fr Ox Ax Cl F. destruct (Fr x Ox Ax) as [Ox' Un]. split; [exact Ox'|]. unfold Facts in *. rewrite Forall_forall in *. intros g Ig. specialize (F g Ig). specialize (Cl g Ig).
    destruct x as [[b lo] n], g as [[d ch] Q]. cbn in F, Cl |- *. destruct F as (D0 & D1 & v & Ld & Pv). split; [exact D0|]. split; [exact D1|]. exists v. split; [|exact Pv].
    eapply Mem.load_unchanged_on; [exact Un| |exact Ld]. intros i Hi. split; [cbn; lia|]. rewrite Forall_forall in *. intros y Iy Y. refine (Cl y Iy b i _ Y). cbn. lia.
  Qed.

  Lemma apart_sub x y y' : (forall b z, inr y' b z -> inr y b z) -> apart x y -> apart x y'.
  Proof. intros S Ap b z X Y. exact (Ap b z X (S _ _ Y)). Qed.
  Lemma fact_in x g L m : Facts m x L -> In g L -> forall b z, inr (fact_at x g) b z -> inr x b z.
  Proof. unfold Facts. rewrite Forall_forall. intros F I. specialize (F g I). destruct x as [[b lo] n], g as [[d ch] Q]. cbn in *. intros b' z. lia. Qed.

  (** Entry [w] of the list against the place [y], itself inside entry
      [i]: they are different entries, or the facts are outside [y]. *)
  Definition place_ok (ws : list cell) (y : region) : Prop :=
    exists i p n L d k, nth_error ws i = Some (rg p n, L) /\ y = rgo p d k /\ 0 <= d /\ d + k <= n /\
      Forall (fun g : fact => let '(d1, ch, _) := g in d1 + size_chunk ch <= d \/ d + k <= d1) L.

  Lemma st_frame ws lost fp m m' : St ws m -> Dj (map fst ws) -> Frame own lost fp m m' -> rdy m' ->
    Forall (fun w => apart (fst w) lost) ws -> Forall (place_ok ws) fp -> St ws m'.
  Proof.
    intros [R H] D Fr R' Lo Pl. split; [exact R'|]. rewrite Forall_forall in *. intros w Iw. destruct w as [x L]. destruct (H _ Iw) as [Ox Fx]. cbn [fst snd] in *.
    apply (facts_frame _ _ _ _ _ _ Fr Ox (Lo _ Iw)); [|exact Fx]. apply Forall_forall. intros g Ig. apply Forall_forall. intros y Iy.
    destruct (Pl y Iy) as (i & p & n & Lp & d & k & In' & -> & D0 & D1 & Out). apply In_nth_error in Iw. destruct Iw as [j Ij].
    destruct (Nat.eq_dec j i) as [->|N].
    - rewrite In' in Ij. injection Ij as <- <-. rewrite Forall_forall in Out. specialize (Out g Ig). destruct g as [[d1 ch] Q].
      destruct p; intros b' z X Y; cbn in X, Y; lia.
    - pose proof (dj_nth _ D _ _ _ _ N Ij In') as Ap. cbn [fst] in Ap. intros b' z X Y. apply (Ap b' z).
      + exact (fact_in _ _ _ _ Fx Ig _ _ X).
      + destruct p; cbn in *; lia.
  Qed.
End Cells.
