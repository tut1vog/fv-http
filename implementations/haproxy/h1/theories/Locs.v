(** * The locals of [h1_headers_to_hdr_list] at the exits

    At [return] the function frees every local.  [lin bf R id n]: the
    regions [R] hold the whole local [id], [n] bytes, as one Freeable
    region.  [frees_in] frees a list of blocks found that way, in any
    order, and keeps every other region. *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Definition lin (bf : ident -> block) (R : list massert) (id : ident) (n : nat) : Prop :=
  exists L, In (mb Freeable (bf id) 0 L) R /\ length L = n.

Lemma lin_here bf R id n L : length L = n -> lin bf (mb Freeable (bf id) 0 L :: R) id n.
Proof. intros H. exists L. split; [left; reflexivity | exact H]. Qed.

Lemma lin_cons bf R a id n : lin bf R id n -> lin bf (a :: R) id n.
Proof. intros (L & H1 & H2). exists L. split; [right; exact H1 | exact H2]. Qed.

Lemma lin_app_l bf R1 R2 id n : lin bf R1 id n -> lin bf (R1 ++ R2) id n.
Proof. intros (L & H1 & H2). exists L. split; [apply in_or_app; left; exact H1 | exact H2]. Qed.

Lemma lin_app_r bf R1 R2 id n : lin bf R2 id n -> lin bf (R1 ++ R2) id n.
Proof. intros (L & H1 & H2). exists L. split; [apply in_or_app; right; exact H1 | exact H2]. Qed.

Lemma lin_perm bf R R' id n : Permutation R R' -> lin bf R id n -> lin bf R' id n.
Proof. intros HP (L & H1 & H2). exists L. split; [eapply Permutation_in; eassumption | exact H2]. Qed.

(** The locals that the blocks from [complete_header] on use, with their
    sizes: [__res__26], the [complete_header] block's, the [last_lf]
    block's. *)
Definition LOCSZ : list (ident * nat) :=
  [(__res__26, 16%nat);
   (_n, 16%nat); (_v, 16%nat); (_body_len, 8%nat); (__res__13, 16%nat); (__res__14, 16%nat); (__res__15, 16%nat);
   (__res__16, 16%nat); (__res__17, 16%nat); (__res__18, 16%nat); (__res__19, 16%nat); (__res__20, 16%nat);
   (__res__21, 16%nat);
   (_parser, 24%nat); (_scheme, 16%nat); (_authority, 16%nat); (_host__1, 16%nat); (_uri_host, 16%nat);
   (_uri_port, 16%nat); (_new_host, 16%nat); (_port, 16%nat); (__res__1, 16%nat); (__res__2, 16%nat);
   (__res__3, 16%nat); (__res__4, 16%nat); (__res__5, 16%nat); (__res__6, 16%nat); (__res__7, 16%nat);
   (__res__8, 16%nat); (__res__9, 16%nat); (__res__10, 24%nat); (__res__11, 16%nat); (__res__12, 16%nat)].

Definition locs (bf : ident -> block) (R : list massert) : Prop :=
  forall id n, In (id, n) LOCSZ -> lin bf R id n.

Lemma locs_cons bf R a : locs bf R -> locs bf (a :: R).
Proof. intros H id n Hi. apply lin_cons, H, Hi. Qed.

Lemma locs_app_l bf R1 R2 : locs bf R1 -> locs bf (R1 ++ R2).
Proof. intros H id n Hi. apply lin_app_l, H, Hi. Qed.

Lemma locs_perm bf R R' : Permutation R R' -> locs bf R -> locs bf R'.
Proof. intros HP H id n Hi. eapply lin_perm; [exact HP | apply H, Hi]. Qed.

(** Closes [lin bf R id n] on a list whose regions are given, or from a
    hypothesis about an unknown part. *)
Ltac in_tac :=
  lazymatch goal with
  | |- In ?a (?a :: _) => left; reflexivity
  | |- In ?a (_ :: _) => right; in_tac
  | |- In ?a (?l1 ++ ?l2) =>
      apply in_or_app; lazymatch l1 with context [a] => left | _ => right end; in_tac
  end.

Ltac lin_hyp :=
  first
    [ assumption
    | lazymatch goal with H : locs ?bf ?R |- lin ?bf ?R _ _ => apply H; cbn [LOCSZ In]; tauto end
    | match goal with H : forall (_ : ident) (_ : nat), In _ LOCSZ -> ~ In _ _ -> lin _ _ _ _ |- lin _ _ _ _ =>
        apply H; [cbn [LOCSZ In]; tauto
                 | let Hc := fresh "Hc" in intros Hc; cbn [In] in Hc;
                   repeat (destruct Hc as [Hc | Hc]; [vm_compute in Hc; discriminate Hc |]); exact Hc] end ].

Ltac lin_tail :=
  lazymatch goal with
  | |- lin _ (_ :: _) _ _ => apply lin_cons; lin_tail
  | |- lin _ (_ ++ _) _ _ => first [apply lin_app_r; lin_tail | apply lin_app_l; lin_tail]
  | |- lin _ _ _ _ => lin_hyp
  end.

Ltac lin_tac :=
  cbn [app];
  lazymatch goal with
  | |- lin ?bf ?R ?id ?n =>
    first
      [ lin_hyp
      | lazymatch R with context [mb Freeable (bf id) 0 ?L] =>
          exists L; split; [in_tac | first [assumption | rewrite cmv_length; reflexivity | reflexivity]] end
      | lin_tail ]
  end.

Ltac locs_tac :=
  first
    [ assumption
    | let id := fresh "id" in let n := fresh "n" in let Hi := fresh "Hi" in
      intros id n Hi; cbn [LOCSZ In] in Hi;
      repeat (destruct Hi as [Hi | Hi]; [injection Hi as <- <-; solve [lin_tac] |]);
      lazymatch type of Hi with False => destruct Hi end ].

(** A region of the list, or of an unknown part of it by hypothesis. *)
Ltac keep_tac :=
  cbn [app];
  lazymatch goal with
  | |- In ?a (?a :: _) => left; reflexivity
  | |- In ?a (_ :: _) => right; keep_tac
  | |- In ?a (?l1 ++ _) => apply in_or_app; lazymatch l1 with context [a] => left; keep_tac | _ => right; keep_tac end
  | |- _ => assumption
  end.

(** ** Freeing *)

Lemma In_rm_nth {A} (l : list A) i x a : nth_error l i = Some x -> In a l -> a <> x -> In a (rm_nth i l).
Proof.
  revert i. induction l as [|y l IH]; intros [|i] Hn Ha Hne; cbn in *; try discriminate.
  - injection Hn as ->. destruct Ha as [-> | Ha]; [congruence | exact Ha].
  - destruct Ha as [-> | Ha]; [left; reflexivity | right; eapply IH; eassumption].
Qed.

Lemma mb_blk p b o L p' b' o' L' : mb p b o L = mb p' b' o' L' -> (0 < length L)%nat -> b = b'.
Proof.
  intros E Hl. assert (H : m_footprint (mb p b o L) b o) by (cbn; split; [reflexivity | lia]).
  rewrite E in H. cbn in H. destruct H as [H _]. exact H.
Qed.

Definition blk3 (t : block * Z * Z) : block := let '(b, _, _) := t in b.

Lemma frees_in m0 fpw bl : forall R m (Q : list massert -> mem -> Prop),
  minv m0 fpw R m -> NoDup (map blk3 bl) ->
  (forall b lo hi, In (b, lo, hi) bl ->
     lo = 0 /\ ~ Mem.valid_block m0 b /\ exists L, In (mb Freeable b 0 L) R /\ hi = Z.of_nat (length L) /\ (0 < length L)%nat) ->
  (forall R' m', minv m0 fpw R' m' ->
     (forall a, In a R -> (forall b lo hi L, In (b, lo, hi) bl -> a <> mb Freeable b 0 L) -> In a R') ->
     Q R' m') ->
  frees m0 fpw R m bl Q.
Proof.
  induction bl as [|[[b lo] hi] bl IH]; intros R m Q Hm Hnd Hin HQ; cbn [frees].
  - apply HQ; [exact Hm | intros a Ha _; exact Ha].
  - destruct (Hin b lo hi (or_introl eq_refl)) as (-> & Hv & L & HL & -> & Hpos).
    destruct (In_nth_error _ _ HL) as [i Hi].
    exists i, L. split; [exact Hi|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hv|].
    intros m' Hm'. cbn [map blk3] in Hnd. inversion Hnd as [|? ? Hnb Hnd']; subst.
    apply IH; [exact Hm' | exact Hnd' | |].
    + intros b' lo' hi' Hb'. destruct (Hin b' lo' hi' (or_intror Hb')) as (Hlo & Hv' & L' & HL' & Hhi & Hp').
      split; [exact Hlo|]. split; [exact Hv'|]. exists L'. split; [|split; [exact Hhi | exact Hp']].
      eapply In_rm_nth; [exact Hi | exact HL' |]. intros E. apply mb_blk in E; [|exact Hp']. apply Hnb. rewrite <- E.
      apply in_map_iff. exists (b', lo', hi'). split; [reflexivity | exact Hb'].
    + intros R' m'' Hm'' Hk. apply HQ; [exact Hm''|]. intros a Ha Hna. apply Hk.
      * eapply In_rm_nth; [exact Hi | exact Ha |]. apply (Hna b 0 (Z.of_nat (length L)) L). left. reflexivity.
      * intros b1 lo1 hi1 L1 H1. apply (Hna b1 lo1 hi1 L1). right. exact H1.
Qed.
