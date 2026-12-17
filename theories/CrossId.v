(** * E04: identity across layers

    End-to-End Composition & Proof Migration, item E04.  The identity
    models of the layers already exist each on its own: the generator
    [CompIdent.Gen], per-stream agreement [CompMux], the protocol runs
    [InstIdent.H2Reach] and [InstIdent.H3X], positional identity and
    origin on HTTP/1.1 ([InstH1]).  This file connects them for the path
    an H2/H3 request takes through a downgrading front end onto an
    HTTP/1.1 back-end connection, and proves of the identity map from
    back-end positions to front-end streams:

    - domain completeness: every position the back end took maps to a
      stream that was opened and committed ([gen_downgrade_id],
      [h2_downgrade_id], [h3x_downgrade_id]);
    - uniqueness: the map is injective ([IdPreserving]);
    - origin preservation: the back end's origin of position i is the
      origin of the stream it maps to, given that the back end's origin
      record agrees with the front end's at the positions it read (the
      premise of [InstH1.h1_full_indep]);
    - commit correspondence: the request at position i is (on every
      [InstH1.W_h1] dimension) the translation of the i-th committed
      stream, for a front end whose i-th write is a translation of it
      ([DowngradeOrder], a model premise, see below);
    - lifecycle consistency: in the store-and-forward profile the stream
      was accepted, on its own bytes, at the QPACK state of its commit
      ([InstIdent.h3x_commit_accepted]), and the final state gives the
      same request.

    [h3x_h1_identity] puts the five together.  It re-proves the legacy
    [CompMux.h3_downgrade_id] (whose reader [H3Wire.h3_requests] reads a
    whole stream without the QPACK connection) over the commit log of
    [H3X]: the D-class item of [docs/legacy-proof-audit.md].

    What is a premise, not a theorem: [DowngradeOrder] -- that the front
    end writes, on the back-end connection, one translation of each
    committed stream, in commit order.  It is exactly the correspondence
    "downgrade write order = stream commit order" that
    [docs/assurance-e2e.md] lists as having no theorem; here it is named
    and used here.  [DownOrder] proves it of a front end that forwards a
    stream when it commits it ([DownOrder.h3xf_downgrade_order],
    [DownOrder.h3xf_h1_identity]; [docs/trusted-base.md], item U1). *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompIdent CompRefine InstIdent InstH1.
From FvHttp Require H2State H3Msg QpackH3 Qpack H2Msg.
Import ListNotations.

(** ** The generator gives an injective, complete downgrade map *)
Section GenDown.
  Variables (TOrg TCont TAuth TName TVal : Type).

  Lemma nth_In_map_id (st : list (lreq rid TOrg TCont TAuth TName TVal)) d i :
    i < length st -> In (lr_id (nth i st d)) (map lr_id st).
  Proof. intros L. apply in_map, nth_In, L. Qed.

  Theorem gen_downgrade_id al (st : list (lreq rid TOrg TCont TAuth TName TVal)) d :
    Gen _ _ _ _ _ al st ->
    IdPreserving (fun i => i < length st) (fun i => lr_id (nth i st d)) /\
    (forall i, i < length st -> mux (lr_id (nth i st d)) <> None -> In (lr_id (nth i st d)) al).
  Proof.
    intros G. split.
    - intros i j Li Lj E. exact (commit_once _ _ _ _ _ al st d i j G Li Lj E).
    - intros i Li M. exact (committed_allocated _ _ _ _ _ al st _ G (nth_In_map_id st d i Li) M).
  Qed.
End GenDown.

Definition tag3 (cn : nat) (s : nat) : lreq rid unit unit unit unit unit :=
  LReq (IdH3 cn s) tt 0 tt tt (fun _ => []).
Definition tag2 (cn : nat) (s : nat) : lreq rid unit unit unit unit unit :=
  LReq (IdH2 cn s) tt 0 tt tt (fun _ => []).

Lemma map_nth_tag (tag : nat -> lreq rid unit unit unit unit unit) (cm : list nat) i :
  nth i (map tag cm) (tag 0) = tag (nth i cm 0).
Proof. apply map_nth. Qed.

(** ** HTTP/2 *)
Theorem h2_downgrade_id p r limit early (cn : nat) c al en hb rs cm :
  H2Reach p r limit early c al en hb rs cm ->
  IdPreserving (fun i => i < length cm) (fun i => nth i cm 0) /\
  (forall i, i < length cm -> In (nth i cm 0) al).
Proof.
  intros R. pose proof (h2_reach_gen p r limit early cn (tag2 cn) (fun s => eq_refl) _ _ _ _ _ _ R) as G.
  destruct (gen_downgrade_id _ _ _ _ _ _ _ (tag2 cn 0) G) as [Inj Dom]. rewrite length_map in Inj, Dom.
  split.
  - intros i j Li Lj E. apply Inj; [exact Li|exact Lj|]. rewrite !map_nth_tag. cbn. rewrite E. reflexivity.
  - intros i Li. specialize (Dom i Li). rewrite map_nth_tag in Dom. cbn in Dom.
    specialize (Dom ltac:(discriminate)). apply in_map_iff in Dom as (s & Es & Is).
    injection Es as ->. exact Is.
Qed.

(** ** HTTP/3, on the execution with the QPACK connection *)
Section H3.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).

  Theorem h3x_downgrade_id (cn : nat) n sk dr cm c rb log :
    H3X lim early reject mp qpf sget promised n sk dr cm c rb log ->
    IdPreserving (fun i => i < length cm) (fun i => nth i cm 0) /\
    (forall i, i < length cm -> In (nth i cm 0) (h3_opened n)).
  Proof.
    intros R. pose proof (h3x_reach_gen lim early reject mp qpf sget promised cn (tag3 cn) (fun s => eq_refl) _ _ _ _ _ _ _ R) as G.
    destruct (gen_downgrade_id _ _ _ _ _ _ _ (tag3 cn 0) G) as [Inj Dom]. rewrite length_map in Inj, Dom.
    split.
    - intros i j Li Lj E. apply Inj; [exact Li|exact Lj|]. rewrite !map_nth_tag. cbn. rewrite E. reflexivity.
    - intros i Li. specialize (Dom i Li). rewrite map_nth_tag in Dom. cbn in Dom.
      specialize (Dom ltac:(discriminate)). apply in_map_iff in Dom as (s & Es & Is).
      injection Es as ->. exact Is.
  Qed.

  (** The front end's write order on the back-end connection: its i-th
      write is a translation [tr] of the i-th committed stream.  A model
      premise. *)
  Definition DowngradeOrder (tr : nat -> Bytes.bytes -> qwrite -> Prop) (cm : list nat) (rb : nat -> Bytes.bytes)
             (ws : list qwrite) : Prop :=
    length ws <= length cm /\ forall i w, nth_error ws i = Some w -> tr (nth i cm 0) (rb (nth i cm 0)) w.

  Lemma nth_error_h1_sent O conn (orgs : nat -> O) ws i b :
    nth_error (h1_sent O conn orgs ws) i = Some b ->
    exists w e, nth_error ws i = Some w /\ b = h1_lreq_of conn orgs i (qw_full w) e.
  Proof.
    unfold h1_sent. rewrite nth_error_imap. cbn.
    destruct (nth_error (ends qw_bytes ws 0) i) as [[w e]|] eqn:E; [|discriminate].
    intros H. injection H as <-. destruct (ends_nth _ _ qw_bytes ws 0 i w e E) as [Hw _]. eauto.
  Qed.

  Lemma nth_error_h1_read O conn (orgs : nat -> O) q fuel ws i a :
    nth_error (h1_read O conn orgs q fuel ws) i = Some a -> lr_id a = IdH1 conn i /\ lr_org a = orgs i.
  Proof.
    unfold h1_read. rewrite nth_error_imap. cbn.
    destruct (nth_error (mstream_at _ _ _ _) i) as [[r e]|]; [|discriminate].
    intros H. injection H as <-. split; reflexivity.
  Qed.

  (** The five properties at once, store-and-forward profile. *)
  Theorem h3x_h1_identity {O} (org : nat -> O) tr conn q fuel n sk dr cm c rb log ws (orgsB : nat -> O) :
    early = false ->
    H3X lim early reject mp qpf sget promised n sk dr cm c rb log ->
    Forall qw_ok ws -> DowngradeOrder tr cm rb ws ->
    (forall i, i < length (h1_read O conn orgsB q fuel ws) -> orgsB i = org (nth i cm 0)) ->
    let r := h1_read O conn orgsB q fuel ws in
    (* the hop is a full prefix, with the front end's origin table read off the streams *)
    Full _ _ _ _ _ _ W_h1 (fun _ => True) r (h1_sent O conn (fun i => org (nth i cm 0)) ws) /\
    (* uniqueness *)
    IdPreserving (fun i => i < length r) (fun i => nth i cm 0) /\
    (* completeness, origin, commit correspondence, lifecycle *)
    forall i a, nth_error r i = Some a ->
      exists s w, nth_error cm i = Some s /\ nth_error ws i = Some w /\
        lr_org a = org s /\ tr s (rb s) w /\ lr_content a = h1_content (qw_full w) /\
        In s (h3_opened n) /\ In s dr /\
        exists c0 q0, In (s, c0, rb s) log /\
          H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c0) mp true (rb s) = H3Msg.OAccept q0 /\
          H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c) mp true (rb s) = H3Msg.OAccept q0.
  Proof.
    intros Ea R Hws [Lw Hd] Ag rr.
    pose proof (h1_full_indep O conn (fun i => org (nth i cm 0)) orgsB q fuel ws Hws Ag) as F.
    destruct (h3x_downgrade_id 0 _ _ _ _ _ _ _ R) as [Inj Dom].
    assert (Lr : length rr <= length ws).
    { apply full_iff in F as [B _]. apply prefix_by_length in B. unfold h1_sent in B.
      rewrite imap_length, ends_length in B. exact B. }
    split; [exact F|]. split.
    - intros i j Li Lj E. apply Inj; [lia|lia|exact E].
    - intros i a Ea'. pose proof Ea' as Ei. apply nth_error_h1_read in Ei as [_ Eo].
      assert (Li : i < length rr) by (apply nth_error_Some; congruence).
      destruct (Forall2_nth_l _ _ _ (prefix_by_k _ _ _ F) i a Ea') as (b & Eb & He & Hm).
      apply nth_error_firstn_some in Eb.
      destruct (nth_error_h1_sent _ _ _ _ _ _ Eb) as (w & e & Ew & ->).
      assert (Lc : i < length cm) by lia.
      exists (nth i cm 0), w. split; [apply nth_error_nth'; exact Lc|]. split; [exact Ew|].
      split; [rewrite Eo; exact (Ag i Li)|]. split; [exact (Hd i w Ew)|].
      split; [destruct Hm as (Hc & _); cbn in Hc; symmetry; exact Hc|].
      split; [exact (Dom i Lc)|].
      destruct (h3x_commit_accepted lim early reject mp qpf sget promised _ _ _ _ _ _ _ (nth i cm 0) Ea R
                  (nth_In cm 0 Lc)) as (_ & Hdr & Hacc).
      split; [exact Hdr|exact Hacc].
  Qed.
End H3.

(** ** Composing identity maps across layers

    A layer map [f] from the identities a receiver committed to those a
    sender committed is good on [dom] when it is defined on [dom] and
    lands in the sender's committed set [cod] (completeness), is
    injective (uniqueness) and keeps the origin.  Good maps compose; this
    is what lets the per-layer results above be chained, e.g. gRPC
    message -> HTTP/2 stream -> HTTP/1.1 position. *)
Record GoodMap {A B O} (dom : A -> Prop) (cod : B -> Prop) (f : A -> B) (orgA : A -> O) (orgB : B -> O) : Prop := {
  gm_total : forall a, dom a -> cod (f a);
  gm_inj : IdPreserving dom f;
  gm_org : forall a, dom a -> orgA a = orgB (f a);
}.

Theorem goodmap_compose {A B C O} dom (mid : B -> Prop) cod (f : A -> B) (g : B -> C) orgA orgB orgC :
  @GoodMap A B O dom mid f orgA orgB -> @GoodMap B C O mid cod g orgB orgC ->
  GoodMap dom cod (fun a => g (f a)) orgA orgC.
Proof.
  intros [T1 I1 O1] [T2 I2 O2]. split.
  - intros a D. apply T2, T1, D.
  - intros a1 a2 D1 D2 E. apply I1; [exact D1|exact D2|]. apply I2; [apply T1, D1|apply T1, D2|exact E].
  - intros a D. rewrite O1 by exact D. apply O2, T1, D.
Qed.

(** Dropping injectivity in one layer breaks the composite: two
    positions mapped to one stream (two requests read off one H3 stream,
    [CompMux.two_per_stream_breaks]) cannot be told apart end to end. *)
Theorem goodmap_needs_inj :
  exists (f : nat -> nat) (g : nat -> nat),
    IdPreserving (fun _ => True) g /\ ~ IdPreserving (fun a => a < 2) (fun a => g (f a)).
Proof.
  exists (fun _ : nat => 0), (fun b : nat => b). split; [intros a b _ _ E; exact E|].
  intros H. specialize (H 0 1 ltac:(cbn; lia) ltac:(cbn; lia) eq_refl). discriminate H.
Qed.
