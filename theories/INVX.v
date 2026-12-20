(** * INV-XIV, part 1: write order on one HTTP/1.1 connection (INV137)

    In ES180's model a dispatch is the write of the request on the slot's
    current connection: the dispatch record [(k, gn, j, p)] says that
    dispatch [p] is the [j]-th request written on the connection of
    generation [gn] on slot [k].  [sent_order]: on one connection, a
    later dispatch is a later write ([j < j']).  Across connections no
    order is claimed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESTerm ESLife ESJoint.
Import ListNotations.

Section Ord.
Variables (A W Q' L : Type) (wb : W -> list A) (P : W -> Prop) (mr : mreader Q' A) (fwd : L -> W).
Variable N : nat.
Variable Rsp : Type.
Variable fin : Rsp -> bool.

Local Abbreviation V := (vst A W Q' L Rsp).
Local Abbreviation VSt := (VStep A W Q' L wb P mr fwd Rsp fin).
Local Abbreviation VI := (fun v : V => v = vinit A W Q' L N Rsp).
Local Abbreviation VReach := (Reach V (vev W L Rsp) VI VSt).
Local Abbreviation vsent := (v_sent A W Q' L Rsp).

Definition SentOrd (v : V) : Prop :=
  forall i i' k g j j' p p', i < i' -> nth_error (vsent v) i = Some (k, g, j, p) -> nth_error (vsent v) i' = Some (k, g, j', p') -> j < j'.

Lemma sentord_init : SentOrd (vinit A W Q' L N Rsp).
Proof. intros i i' k g j j' p p' _ E. destruct i; discriminate E. Qed.

Lemma sentord_step v e v' : VInv A W Q' L Rsp v -> SentOrd v -> VSt v e v' -> SentOrd v'.
Proof.
  intros Iv So St. destruct St as [sb ds sl lg f sn dl k g Ek|sb ds sl lg f sn dl k gn c g cl r s' Ek Op Bz Eg Nd Fifo Wr
                                  |u e u' f sn dl _ _ _|u f sn dl k g c x _|u f sn dl k g c j cl rest x _ _ _]; cbn [v_sent] in *;
    try exact So.
  intros i i' k0 g0 j j' p0 p' Lt E1 E2. cbn [v_sent] in E1, E2. destruct Iv as (Sl & _).
  pose proof (nth_some_lt _ _ _ E1) as L1. pose proof (nth_some_lt _ _ _ E2) as L2. rewrite length_app in L1, L2. cbn in L1, L2.
  destruct (Nat.eq_dec i' (length sn)) as [->|N'].
  - rewrite nth_error_app2 in E2 by lia. rewrite Nat.sub_diag in E2. cbn in E2. injection E2 as <- <- <- <-.
    rewrite nth_error_app1 in E1 by lia.
    destruct (Sl k (SL A W Q' gn (Some c)) Ek) as (_ & _ & Sc). destruct (Sc c eq_refl) as (_ & _ & Ix & _).
    pose proof (proj1 (Ix j p0) (nth_error_In _ _ E1)) as Ej. apply nth_some_lt in Ej. exact Ej.
  - rewrite nth_error_app1 in E1, E2 by lia. exact (So i i' k0 g0 j j' p0 p' Lt E1 E2).
Qed.

Theorem sent_order v : VReach v -> SentOrd v.
Proof.
  induction 1 as [v Iv|v e v' H IH St]; [subst v; exact sentord_init|].
  exact (sentord_step v e v' (vinv A W Q' L wb P mr fwd N Rsp fin v H) IH St).
Qed.
End Ord.
