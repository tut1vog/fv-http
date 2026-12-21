(** * PC115, PC119: HAProxy's staged parsing as an instance of [PCStaged]

    [hap_staged]: [PCHapStage.scall] with residual [sres], the side
    condition "the header stage has handed nothing on", and [hap_req] as
    the whole-input parser satisfy [PCStaged.StagedContract].
    [hap_sinv_sinvg]: [PCHapStage.SInv] implies [PCStaged.SInvG] of this
    instance (SInv also records that the header stage has no history); [hap_staged_graph] is the latter for HAProxy.

    The local obligations are proved here from the same lemmas as
    [PCHapStage] ([head_dec_app], [lres_step], [kcall_go], [kcall_wait],
    [kcall_err], [kcall_fin]); nothing about HAProxy is added.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HapReq PCHapStage PCStaged.
Import ListNotations.

Inductive hk := KWait | KErr | KFin (t : meta) (b : bytes) (tr : list field) (r : bytes).

Definition gcall (p : phase) (B : bytes) : gout byte phase bytes hk :=
  match scall p B with
  | SGo c d p' => Go c d p'
  | SWait => Stop KWait
  | SErr => Stop KErr
  | SFin t b tr r => Stop (KFin t b tr r)
  end.

Definition hfin (k : hk) (out : bytes) : rres :=
  match k with
  | KWait => RMore
  | KErr => RErr
  | KFin t b tr r => RAccept (mm t) (mu t) (mv t) (mfs t) (out ++ b) tr r (mc t)
  end.

Definition hok (p : phase) (out : bytes) : Prop := p = PHead -> out = [].

Lemma hap_sc_go p a B c d p' : hok p a -> gcall p B = Go c d p' ->
  exists z, B = c ++ z /\ hok p' (a ++ d) /\ forall y, sres p a (B ++ y) = sres p' (a ++ d) (z ++ y).
Proof.
  intros P E. unfold gcall in E.
  destruct (scall p B) as [c0 d0 p0| | |t b tr r] eqn:Sc; try discriminate E. injection E as <- <- <-.
  destruct p as [|t k|t s]; cbn [scall] in Sc.
  - specialize (P eq_refl). subst a.
    destruct (head_dec B) as [t k z| |] eqn:Hd; try discriminate.
    destruct (head_suffix _ _ _ _ Hd) as (q & Eq).
    assert (Ec : firstn (length B - length z) B = q) by (rewrite Eq; apply firstn_suffix).
    destruct k as [|n|]; [discriminate| |]; rewrite Ec in Sc; injection Sc as <- <- <-;
      exists z; (split; [exact Eq|]); (split; [discriminate|]); intros y; cbn [sres app];
      rewrite hap_req_head, (head_dec_app _ _ _ _ y Hd); [reflexivity|].
    rewrite pre_nil. reflexivity.
  - destruct k as [|k']; [discriminate|]. destruct B as [|b0 B0]; [discriminate|].
    destruct (length (b0 :: B0) <? S k') eqn:Lt; injection Sc as <- <- <-.
    + exists []. split; [rewrite app_nil_r; reflexivity|]. split; [discriminate|].
      intros y. rewrite app_nil_l. cbn [sres]. rewrite (lres_step t (S k') a (b0 :: B0) y) by discriminate.
      rewrite Lt. reflexivity.
    + exists (skipn (S k') (b0 :: B0)). split; [symmetry; apply (firstn_skipn (S k') (b0 :: B0))|].
      split; [discriminate|]. intros y. cbn [sres].
      rewrite (lres_step t (S k') a (b0 :: B0) y) by discriminate. rewrite Lt. reflexivity.
  - destruct (kcall s B) as [c1 d1 s'| | |tr r] eqn:K; try discriminate. injection Sc as <- <- <-.
    destruct (kcall_go s B c1 d1 s' [] K) as (z & Eb & _). exists z. split; [exact Eb|].
    split; [discriminate|]. intros y.
    destruct (kcall_go s B c1 d1 s' y K) as (z' & Eb' & Hk).
    assert (Ez : z' = z) by (rewrite Eb in Eb'; apply app_inv_head in Eb'; symmetry; exact Eb'). subst z'.
    cbn [sres]. rewrite Hk, pre_pre. reflexivity.
Qed.

Lemma hap_sc_stop p a B k : hok p a -> gcall p B = Stop k -> sres p a B = hfin k a.
Proof.
  intros P E. unfold gcall in E.
  destruct (scall p B) as [c0 d0 p0| | |t b tr r] eqn:Sc; try discriminate E; injection E as <-; cbn [hfin].
  - destruct p as [|t k|t s]; cbn [scall sres] in *.
    + destruct (head_dec B) as [t k z| |] eqn:Hd; try discriminate.
      * destruct k; discriminate.
      * rewrite hap_req_head, Hd. reflexivity.
    + destruct k as [|k']; [discriminate|]. destruct B as [|b0 B0]; [reflexivity|].
      destruct (_ <? _); discriminate.
    + destruct (kcall s B) as [c1 d1 s'| | |tr r] eqn:K; try discriminate.
      rewrite (kcall_wait _ _ K). destruct a; reflexivity.
  - destruct p as [|t k|t s]; cbn [scall sres] in *.
    + destruct (head_dec B) as [t k z| |] eqn:Hd; try discriminate.
      * destruct k; discriminate.
      * rewrite hap_req_head, Hd. reflexivity.
    + destruct k as [|k']; [discriminate|]. destruct B as [|b0 B0]; [discriminate|].
      destruct (_ <? _); discriminate.
    + destruct (kcall s B) as [c1 d1 s'| | |tr r] eqn:K; try discriminate.
      rewrite (kcall_err _ _ K). reflexivity.
  - destruct p as [|t0 k|t0 s]; cbn [scall sres] in *.
    + specialize (P eq_refl). subst a.
      destruct (head_dec B) as [t1 k z| |] eqn:Hd; try discriminate.
      destruct k; try discriminate. injection Sc as <- <- <- <-.
      rewrite hap_req_head, Hd. reflexivity.
    + destruct k as [|k'].
      * injection Sc as <- <- <- <-. unfold lres. cbn. rewrite !app_nil_r. reflexivity.
      * destruct B as [|b0 B0]; [discriminate|]. destruct (_ <? _); discriminate.
    + destruct (kcall s B) as [c1 d1 s'| | |tr0 r0] eqn:K; try discriminate. injection Sc as <- <- <- <-.
      destruct (kcall_fin _ _ _ _ K) as [Hk _]. rewrite Hk. reflexivity.
Qed.

Theorem hap_staged :
  StagedContract byte phase bytes hk rres hap_req gcall sres hfin (@app byte) hok PHead [].
Proof.
  split.
  - split; [intros _; reflexivity|intros x; reflexivity].
  - exact hap_sc_go.
  - exact hap_sc_stop.
Qed.

Theorem hap_sinv_sinvg H B p a : SInv H B p a -> SInvG byte phase bytes rres hap_req sres hok H B p a.
Proof. intros [P I]. split; [intros Ep; exact (proj2 (P Ep))|exact I]. Qed.

(** [hap_staged_graph]: every staged decision of a run of calls is
    [hap_req]'s on the consumed history ++ buffer. *)
Theorem hap_staged_graph H B p a k :
  GRun byte phase bytes hk gcall (@app byte) PHead [] H B p a -> gcall p B = Stop k -> hap_req (H ++ B) = hfin k a.
Proof. exact (staged_graph byte phase bytes hk rres hap_req gcall sres hfin (@app byte) hok PHead [] hap_staged H B p a k). Qed.
