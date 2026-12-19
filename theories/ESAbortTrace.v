(** * ES29 (file ESAbortTrace): lifecycle integrity with explicit terminal states

    The ES-II trace ([ESTrace.gtrace]) has one terminal event per request,
    the write's end [GFin 2 j].  An extended run ([ESAbort.XStep]) ends a
    request in one of three ways, and [xtrace] records which:
    - written: [GStart 2 j j; GFin 2 j];
    - aborted: [GStart 2 j j; GAbort 2 j] (part of [fwd r] is on the wire);
    - cancelled: [GCancel 1 j] (never written; [ACancel j] on segment 1).
    The levels are those of ES-II, with level 3 counting resolved requests
    (written, aborted or cancelled) instead of written ones; [kind a j]
    says which, and is fixed once [j] is resolved ([kind_step], so the
    trace is prefix-stable as in ES22, [es_xtrace_prefix]).

    [XIntegrity] / [es_x_integrity], on every finite extended run:
    - [LifeSafe] on both segments, and [BReaderOK] on segment 1: every
      back-end commit follows its [BFin] and no [BAbort] of it (an aborted
      request is never committed);
    - [CommitOnce];
    - the terminal event of [j] exists iff [j] is resolved, and says how:
      [GFin 2 j] iff written, [GAbort 2 j] iff aborted, [GCancel 1 j] iff
      cancelled; at most one terminal event per request;
    - pending requests ([lv 3 <= j < lv 1]) have their commit and no
      terminal event.
    [es_x_resolved]: after the clean-up of ES26 every committed request has
    exactly one terminal event. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompRefine CompTrace SDMsg SDObsJoint SDTrans SDTransMulti
  SDTransH23 SDTransJoint ESAsync ESBlocks ESTrace ESAbort ESPrefix.
Import ListNotations.

Inductive xkind := KWr | KAb | KCa.

Section XTrace.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].
  Variable ncm : X -> nat.
  Hypothesis FInit : ncm x0 = 0.
  Hypothesis NMono : forall x x', StpX x x' -> ncm x <= ncm x'.
  Variable o : nat -> nat.

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation fcl s := (s_fclosed byte qwrite request s).
  Local Abbreviation XRunH := (XRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation XStep := (XStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation xst := (xst X).

  Definition lvx (k : nat) (a : xst) : nat :=
    match k with
    | 0 => ncm (xx X a)
    | 1 => length (got (s1 (xx X a)))
    | 2 => xn X a
    | 3 => length (fwds (xb X a)) + length (olist (xa X a)) + length (xc X a)
    | 4 => length (got (xb X a))
    | _ => 0
    end.

  Definition kind (a : xst) (j : nat) : xkind :=
    if Nat.ltb j (length (fwds (xb X a))) then KWr
    else match xa X a with Some _ => if Nat.eqb j (length (fwds (xb X a))) then KAb else KCa | None => KCa end.

  Definition evX (a : xst) (b : nat * nat) : list gev :=
    match b with
    | (0, c) => [GCommit 0 c (o c); GStart 1 c c; GFin 1 c]
    | (1, g) => [GCommit 1 g g]
    | (3, j) => match kind a j with KWr => [GStart 2 j j; GFin 2 j] | KAb => [GStart 2 j j; GAbort 2 j] | KCa => [GCancel 1 j] end
    | (4, g) => [GCommit 2 g g]
    | _ => []
    end.

  Definition xblk (hs : list (xst * list (obs X))) (a : xst) := blk xst 5 lvx (map fst hs ++ [a]).
  Definition xtrace (hs : list (xst * list (obs X))) (a : xst) : list gev := flat_map (evX a) (xblk hs a).

  Definition XBd (hs : list (xst * list (obs X))) (a : xst) : Prop :=
    forall Y, In Y (map fst hs ++ [a]) -> length (got (s1 (xx X Y))) <= ncm (xx X Y).

  Lemma evX_inv a b r g : nth_error (evX a b) r = Some g ->
    match g with
    | GCommit 0 c j => b = (0, c) /\ r = 0 /\ j = o c
    | GStart 1 j i => b = (0, j) /\ r = 1 /\ i = j
    | GFin 1 j => b = (0, j) /\ r = 2
    | GCommit 1 p j => b = (1, p) /\ r = 0 /\ j = p
    | GStart 2 j i => b = (3, j) /\ r = 0 /\ i = j /\ kind a j <> KCa
    | GFin 2 j => b = (3, j) /\ r = 1 /\ kind a j = KWr
    | GAbort 2 j => b = (3, j) /\ r = 1 /\ kind a j = KAb
    | GCancel 1 j => b = (3, j) /\ r = 0 /\ kind a j = KCa
    | GCommit 2 p j => b = (4, p) /\ r = 0 /\ j = p
    | _ => False
    end.
  Proof.
    destruct b as [k j]. intros E. destruct k as [|[|[|[|[|k]]]]]; cbn in E;
      [| | | destruct (kind a j) eqn:Ek | |];
      destruct r as [|[|[|r]]]; cbn in E; try discriminate E; try (destruct r; discriminate E);
      injection E as <-; repeat split; try congruence.
  Qed.

  (** ** The counters form a levelled run *)
  Lemma abort_got s w k s' : Step3 s (EAbort qwrite w k) s' -> got s' = got s /\ fwds s' = fwds s.
  Proof. intros St. inversion St; subst. auto. Qed.

  Lemma xchn a hs : XRunH a hs -> length (got (s1 (xx X a))) <= ncm (xx X a) -> Chn xst 5 lvx a.
  Proof.
    intros H B. destruct (es_xinv _ _ _ _ _ _ _ _ _ _ H) as (_ & (W & E & F) & Ln & _).
    destruct (es_x_received _ _ _ _ _ _ _ _ _ _ Hf3 Hs3 _ _ H) as (_ & Lg).
    pose proof (f_equal (@length _) E) as LE. rewrite length_firstn, !length_app in LE.
    assert (Lw : length (fwds (xb X a)) = length W) by (rewrite F, length_map; reflexivity).
    intros k Lk. destruct k as [|[|[|[|k]]]]; cbn [lvx]; lia.
  Qed.

  Lemma xlv_mono a l a' : XStep a l a' -> forall k, lvx k a <= lvx k a'.
  Proof.
    intros St k. destruct St as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                   |x r q n s s' k' c Ab|x r q n s ab c Fk];
      destruct k as [|[|[|[|[|k]]]]]; cbn [lvx xx xn xb xa xc olist]; try lia.
    - exact (NMono _ _ Sx).
    - rewrite G. lia.
    - exact (NMono _ _ Sx).
    - rewrite G, length_app. lia.
    - rewrite (proj1 (write_fwds _ _ _ _ _ _ Wr)), length_app. lia.
    - rewrite (write_got _ _ _ _ _ _ Wr). lia.
    - rewrite (proj1 (bev_fwds _ _ _ _ _ _ Bv Wr)). lia.
    - exact (step_got_mono _ _ _ _ _ _ Wr).
    - rewrite (proj2 (abort_got _ _ _ _ Ab)). cbn. lia.
    - rewrite (proj1 (abort_got _ _ _ _ Ab)). lia.
    - rewrite length_app. lia.
  Qed.

  Theorem xrun_lrun a hs : XRunH a hs -> XBd hs a -> LRun xst 5 lvx (map fst hs) a.
  Proof.
    induction 1 as [|a a' hs l H IH St]; intros B.
    - apply LR0.
      + intros k. destruct k as [|[|[|[|[|k]]]]]; cbn; rewrite ?FInit, ?X0; reflexivity.
      + intros k Lk. destruct k as [|[|[|[|k]]]]; cbn; rewrite ?FInit, ?X0; cbn; lia.
    - assert (Bp : XBd hs a).
      { intros Y I. apply B. rewrite map_app. cbn. rewrite <- app_assoc. apply in_app_or in I as [I|I]; apply in_or_app; [left; exact I|].
        right. destruct I as [<-|[]]. left. reflexivity. }
      rewrite map_app. cbn. apply LRS; [exact (IH Bp)|exact (xlv_mono _ _ _ St)|].
      apply (xchn _ _ (XRHS _ _ _ _ _ _ _ _ _ _ _ _ H St)). apply B. apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma xin_split {T} (B p s : list T) x : B = p ++ x :: s -> In x B.
  Proof. intros ->. apply in_or_app. right. left. reflexivity. Qed.

  Lemma kind_wr a j : j < length (fwds (xb X a)) -> kind a j = KWr.
  Proof. intros L. unfold kind. destruct (Nat.ltb_spec j (length (fwds (xb X a)))); [reflexivity|lia]. Qed.

  Lemma kind_spec a j :
    (kind a j = KWr <-> j < length (fwds (xb X a))) /\
    (kind a j = KAb <-> xa X a <> None /\ j = length (fwds (xb X a))) /\
    (kind a j = KCa <-> length (fwds (xb X a)) <= j /\ ~ (xa X a <> None /\ j = length (fwds (xb X a)))).
  Proof.
    unfold kind. destruct (Nat.ltb_spec j (length (fwds (xb X a)))) as [L|L];
      [split; [split; [lia|reflexivity]|split; split; intros E; try discriminate E; lia]|].
    destruct (xa X a) as [r|]; [destruct (Nat.eqb_spec j (length (fwds (xb X a)))) as [Ej|Ej]|].
    - split; [split; [discriminate|lia]|]. split; [split; [intros _; split; [discriminate|exact Ej]|reflexivity]|].
      split; [discriminate|]. intros (_ & N). exfalso. apply N. split; [discriminate|exact Ej].
    - split; [split; [discriminate|lia]|]. split; [split; [discriminate|intros (_ & E); contradiction]|].
      split; [intros _; split; [exact L|]; intros (_ & E); contradiction|reflexivity].
    - split; [split; [discriminate|lia]|]. split; [split; [discriminate|intros (N & _); contradiction]|].
      split; [intros _; split; [exact L|]; intros (N & _); contradiction|reflexivity].
  Qed.

  Section XProps.
    Variables (a : xst) (hs : list (xst * list (obs X))).
    Hypothesis H : XRunH a hs.
    Hypothesis B : XBd hs a.
    Let LR := xrun_lrun a hs H B.
    Let Bk := xblk hs a.
    Let ND : NoDup Bk := blk_nodup _ _ _ _ _ LR.

    Lemma xbk_in k j : In (k, j) Bk <-> k < 5 /\ j < lvx k a.
    Proof. exact (blk_in _ _ _ _ _ LR k j). Qed.

    Lemma xbk_before k k' j : k' < k -> In (k, j) Bk -> Before Bk (k', j) (k, j).
    Proof. exact (blk_before _ _ _ _ _ LR k k' j). Qed.

    Lemma xtr_g t g : nth_error (xtrace hs a) t = Some g -> exists b r, In b Bk /\ nth_error (evX a b) r = Some g.
    Proof. intros E. destruct (tr_inv _ _ (evX a) Bk t g E) as (p & b & s & r & Eb & _ & Er). exists b, r. split; [exact (xin_split _ _ _ _ Eb)|exact Er]. Qed.

    Lemma got_le_fwds : length (got (xb X a)) <= length (fwds (xb X a)).
    Proof. exact (proj2 (es_x_received _ _ _ _ _ _ _ _ _ _ Hf3 Hs3 _ _ H)). Qed.

    Lemma xlocal1 b : local 1 (evX a b) =
      match b with
      | (1, g) => [ACommit g]
      | (3, j) => match kind a j with KWr => [BStart j j; BFin j] | KAb => [BStart j j; BAbort j] | KCa => [ACancel j] end
      | (4, g) => [BCommit g]
      | _ => []
      end.
    Proof. destruct b as [k j]. destruct k as [|[|[|[|[|k]]]]]; try reflexivity. cbn. destruct (kind a j); reflexivity. Qed.

    Lemma xlocal0 b : local 0 (evX a b) =
      match b with (0, c) => [ACommit c; BStart c c; BFin c] | (1, g) => [BCommit g] | _ => [] end.
    Proof. destruct b as [k j]. destruct k as [|[|[|[|[|k]]]]]; try reflexivity. cbn. destruct (kind a j); reflexivity. Qed.

    Lemma xprod1 x r e j : nth_error (local 1 (evX a x)) r = Some e ->
      (e = BCommit j -> x = (4, j)) /\ (e = BAbort j -> x = (3, j) /\ kind a j = KAb) /\ (e = BFin j -> x = (3, j) /\ kind a j = KWr).
    Proof.
      intros E. rewrite xlocal1 in E. destruct x as [k jj]. destruct k as [|[|[|[|[|k]]]]];
        try (destruct r; discriminate E); try (destruct (kind a jj) eqn:Ek);
        destruct r as [|[|r]]; cbn in E; try discriminate E; try (destruct r; discriminate E); injection E as <-; intuition congruence.
    Qed.

    Theorem xlife0 : LifeSafe (local 0 (xtrace hs a)).
    Proof.
      unfold xtrace. rewrite local_flat_map. intros p j A. unfold At in A.
      assert (P : forall x r, nth_error (local 0 (evX a x)) r = Some (BCommit j) -> x = (1, j)).
      { intros x r E. rewrite xlocal0 in E. destruct x as [k jj]. destruct k as [|[|k]]; destruct r as [|[|[|r]]]; cbn in E;
          try discriminate E; try (destruct r; discriminate E); try (destruct k as [|[|[|k]]]; destruct r; discriminate E);
          injection E as ->; reflexivity. }
      destruct (tr_inv _ _ _ Bk p _ A) as (pp & x & s & r & Eb & _ & Ex). pose proof (P _ _ Ex) as ->.
      pose proof (xbk_before 1 0 j ltac:(lia) (xin_split _ _ _ _ Eb)) as Bf.
      destruct (tr_before _ _ _ Bk p _ (1, j) (0, j) 1 (BStart j j) ND A P Bf ltac:(reflexivity)) as (q & Lq & Eq).
      destruct (tr_before _ _ _ Bk p _ (1, j) (0, j) 0 (ACommit j) ND A P Bf ltac:(reflexivity)) as (q' & Lq' & Eq').
      exists j, q, q'. unfold At. auto.
    Qed.

    Lemma x4_wr j : In (4, j) Bk -> kind a j = KWr.
    Proof. intros I. apply xbk_in in I as (_ & L). cbn [lvx] in L. apply kind_wr. pose proof got_le_fwds. lia. Qed.

    Theorem xlife1 : LifeSafe (local 1 (xtrace hs a)) /\ BReaderOK (local 1 (xtrace hs a)).
    Proof.
      unfold xtrace. rewrite local_flat_map.
      assert (Ab : forall r j, At (flat_map (fun x => local 1 (evX a x)) Bk) r (BAbort j) -> kind a j = KAb).
      { intros r j A. destruct (tr_inv _ _ _ Bk r _ A) as (pp & x & s & r' & _ & _ & Ex). exact (proj2 (proj1 (proj2 (xprod1 _ _ _ j Ex)) eq_refl)). }
      split; intros p j A; unfold At in A;
        (assert (P : forall x r, nth_error (local 1 (evX a x)) r = Some (BCommit j) -> x = (4, j))
           by (intros x r E; exact (proj1 (xprod1 _ _ _ j E) eq_refl)));
        destruct (tr_inv _ _ _ Bk p _ A) as (pp & x & s & r & Eb & _ & Ex); pose proof (P _ _ Ex) as ->;
        pose proof (xin_split _ _ _ _ Eb) as I4; pose proof (x4_wr j I4) as Kw.
      - destruct (tr_before _ _ _ Bk p _ (4, j) (3, j) 0 (BStart j j) ND A P (xbk_before 4 3 j ltac:(lia) I4)
                    ltac:(cbv beta; rewrite xlocal1, Kw; reflexivity)) as (q & Lq & Eq).
        destruct (tr_before _ _ _ Bk p _ (4, j) (1, j) 0 (ACommit j) ND A P (xbk_before 4 1 j ltac:(lia) I4)
                    ltac:(reflexivity)) as (q' & Lq' & Eq').
        exists j, q, q'. unfold At. auto.
      - destruct (tr_before _ _ _ Bk p _ (4, j) (3, j) 1 (BFin j) ND A P (xbk_before 4 3 j ltac:(lia) I4)
                    ltac:(cbv beta; rewrite xlocal1, Kw; reflexivity)) as (q & Lq & Eq).
        exists q. split; [exact Lq|]. split; [exact Eq|]. intros r' _ Ar. rewrite (Ab r' j Ar) in Kw. discriminate Kw.
    Qed.

    Definition xcprod (k p : nat) : nat * nat := match k with 0 => (0, p) | 1 => (1, p) | _ => (4, p) end.

    Theorem xcommit_once : CommitOnce (xtrace hs a).
    Proof.
      intros t t' k p j j' E E'.
      assert (P : forall jj x r, nth_error (evX a x) r = Some (GCommit k p jj) -> x = xcprod k p /\ r = 0).
      { intros jj x r Ex. pose proof (evX_inv _ _ _ _ Ex) as I. destruct k as [|[|[|k]]]; cbn; try tauto; destruct I as (-> & -> & _); auto. }
      exact (tr_unique _ _ _ Bk t t' _ _ (xcprod k p) 0 ND E E' (P j) (P j')).
    Qed.

    Definition HasX (g : gev) : Prop := exists t, nth_error (xtrace hs a) t = Some g.

    Lemma hasX_in j r g : In (3, j) Bk -> nth_error (evX a (3, j)) r = Some g -> HasX g.
    Proof. intros I E. exact (tr_in _ _ _ Bk _ r g I E). Qed.

    (** The terminal events say how each resolved request ended. *)
    Theorem xterm j :
      (HasX (GFin 2 j) <-> j < length (fwds (xb X a))) /\
      (HasX (GAbort 2 j) <-> xa X a <> None /\ j = length (fwds (xb X a))) /\
      (HasX (GCancel 1 j) <-> length (fwds (xb X a)) + length (olist (xa X a)) <= j < lvx 3 a).
    Proof.
      destruct (kind_spec a j) as (Kw & Ka & Kc).
      split; [|split]; split.
      - intros (t & E). destruct (xtr_g _ _ E) as (b & r & _ & Eb). apply evX_inv in Eb as (_ & _ & K). apply Kw. exact K.
      - intros L. apply (hasX_in j 1); [apply xbk_in; cbn [lvx]; split; lia|]. cbn. rewrite (proj2 Kw L). reflexivity.
      - intros (t & E). destruct (xtr_g _ _ E) as (b & r & _ & Eb). apply evX_inv in Eb as (_ & _ & K). apply Ka. exact K.
      - intros D. pose proof (proj2 Ka D) as K. apply (hasX_in j 1); [apply xbk_in; cbn [lvx]; split; [lia|]|cbn; rewrite K; reflexivity].
        destruct D as (N & ->). destruct (xa X a); [cbn; lia|contradiction].
      - intros (t & E). destruct (xtr_g _ _ E) as (b & r & Ib & Eb). apply evX_inv in Eb as (-> & _ & K).
        apply xbk_in in Ib as (_ & L). apply Kc in K as (G & N). split; [|exact L].
        destruct (xa X a) eqn:Ea; cbn; [|lia]. destruct (Nat.eq_dec j (length (fwds (xb X a)))) as [E'|E']; [exfalso; apply N; split; [discriminate|exact E']|lia].
      - intros (G & L). assert (K : kind a j = KCa).
        { apply Kc. split; [lia|]. intros (N & E'). destruct (xa X a); [cbn in G; lia|contradiction]. }
        apply (hasX_in j 0); [apply xbk_in; split; [lia|exact L]|cbn; rewrite K; reflexivity].
    Qed.

    Definition Terminal (j : nat) (g : gev) : Prop := g = GFin 2 j \/ g = GAbort 2 j \/ g = GCancel 1 j.

    Theorem xterm_unique j t t' g g' : nth_error (xtrace hs a) t = Some g -> nth_error (xtrace hs a) t' = Some g' ->
      Terminal j g -> Terminal j g' -> t = t' /\ g = g'.
    Proof.
      intros E E' Tg Tg'.
      set (r0 := match kind a j with KCa => 0 | _ => 1 end).
      assert (P : forall g0, Terminal j g0 -> forall x r, nth_error (evX a x) r = Some g0 -> x = (3, j) /\ r = r0).
      { intros g0 T x r Ex. pose proof (evX_inv _ _ _ _ Ex) as I. unfold r0.
        destruct T as [ -> | [ -> | -> ] ]; destruct I as (-> & -> & K); rewrite K; auto. }
      assert (Et : t = t') by exact (tr_unique _ _ _ Bk t t' _ _ (3, j) r0 ND E E' (P g Tg) (P g' Tg')).
      subst t'. split; [reflexivity|congruence].
    Qed.

    (** Pending requests: committed, no terminal event. *)
    Theorem xpending j : lvx 3 a <= j < lvx 1 a ->
      HasX (GCommit 1 j j) /\ forall g, Terminal j g -> ~ HasX g.
    Proof.
      intros L. split; [apply (tr_in _ _ _ Bk (1, j) 0); [apply xbk_in; split; lia|reflexivity]|].
      destruct (xterm j) as (T1 & T2 & T3). intros g [ -> | [ -> | -> ] ] Hg.
      - apply T1 in Hg. cbn [lvx] in L. lia.
      - apply T2 in Hg as (N & ->). cbn [lvx] in L. destruct (xa X a); [cbn in L; lia|contradiction].
      - apply T3 in Hg. lia.
    Qed.
  End XProps.

  (** ** ES29: the bundle *)
  Definition XIntegrity (hs : list (xst * list (obs X))) (a : xst) : Prop :=
    let tr := xtrace hs a in
    LifeSafe (local 0 tr) /\ LifeSafe (local 1 tr) /\ BReaderOK (local 1 tr) /\ CommitOnce tr /\
    (forall j, (HasX a hs (GFin 2 j) <-> j < length (fwds (xb X a))) /\
               (HasX a hs (GAbort 2 j) <-> xa X a <> None /\ j = length (fwds (xb X a))) /\
               (HasX a hs (GCancel 1 j) <-> length (fwds (xb X a)) + length (olist (xa X a)) <= j < lvx 3 a)) /\
    (forall j t t' g g', nth_error tr t = Some g -> nth_error tr t' = Some g' -> Terminal j g -> Terminal j g' -> t = t' /\ g = g') /\
    (forall j, lvx 3 a <= j < lvx 1 a -> HasX a hs (GCommit 1 j j) /\ forall g, Terminal j g -> ~ HasX a hs g).

  Theorem es_x_integrity a hs : XRunH a hs -> XBd hs a -> XIntegrity hs a.
  Proof.
    intros H B. unfold XIntegrity. split; [exact (xlife0 a hs H B)|]. destruct (xlife1 a hs H B) as (L1 & R1).
    split; [exact L1|]. split; [exact R1|]. split; [exact (xcommit_once a hs H B)|].
    split; [exact (xterm a hs H B)|]. split; [intros j t t' g g'; exact (xterm_unique a hs H B j t t' g g')|].
    exact (xpending a hs H B).
  Qed.

  (** After the clean-up of ES26, every committed request has its terminal event. *)
  Theorem es_x_resolved a hs : XRunH a hs -> fcl (xb X a) = true ->
    exists ext a', XRunH a' (hs ++ ext) /\ lvx 3 a' = lvx 1 a' /\
      (XBd (hs ++ ext) a' -> forall j, j < lvx 1 a' -> exists g, Terminal j g /\ HasX a' (hs ++ ext) g).
  Proof.
    intros H Fc. destruct (es_cleanup _ _ _ _ _ _ _ _ _ _ H Fc) as (ext & a' & H' & _ & Ex & Eb & Ea & Eq & En & _).
    exists ext, a'. split; [exact H'|].
    destruct (es_xinv _ _ _ _ _ _ _ _ _ _ H') as (_ & (W & E & F) & Ln & _).
    assert (L3 : lvx 3 a' = lvx 1 a').
    { pose proof (f_equal (@length _) E) as LE. rewrite length_firstn, Nat.min_l in LE by exact Ln.
      rewrite !length_app, Eq in LE. cbn [length] in LE.
      assert (Lc : length (got (s1 (xx X a'))) = xn X a') by (rewrite En, Ex; reflexivity).
      cbn [lvx]. rewrite F, length_map. lia. }
    split; [exact L3|]. intros B j Lj. destruct (xterm a' _ H' B j) as (T1 & T2 & T3).
    destruct (Nat.lt_ge_cases j (length (fwds (xb X a')))) as [L|L]; [exists (GFin 2 j); split; [left; reflexivity|apply T1; exact L]|].
    destruct (xa X a') as [r|] eqn:Er.
    - destruct (Nat.eq_dec j (length (fwds (xb X a')))) as [->|N].
      + exists (GAbort 2 (length (fwds (xb X a')))). split; [right; left; reflexivity|]. apply T2. split; [discriminate|reflexivity].
      + exists (GCancel 1 j). split; [right; right; reflexivity|]. apply T3. cbn [lvx] in *. rewrite ?Er in *. cbn [olist length] in *. split; lia.
    - exists (GCancel 1 j). split; [right; right; reflexivity|]. apply T3. cbn [lvx] in *. rewrite ?Er in *. cbn [olist length] in *. split; lia.
  Qed.

  (** ** Prefix stability (ES22 for the extended trace) *)
  Lemma kind_step a hs l a' j : XRunH a hs -> XStep a l a' -> j < lvx 3 a -> kind a' j = kind a j.
  Proof.
    intros H St Lj. destruct (es_xinv _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & Cl).
    destruct St as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                   |x r q n s s' k c Ab|x r q n s ab c Fk]; try reflexivity; cbn [xb xa xc lvx] in *.
    - assert (Fo : fcl s = false) by (inversion Wr; subst; assumption).
      destruct Cl as [(-> & _ & _ & ->)|(r' & k & _ & D & _)]; [|cbn [xb] in D; congruence]. cbn in Lj.
      rewrite !kind_wr; [reflexivity|cbn; lia|]. cbn. rewrite (proj1 (write_fwds _ _ _ _ _ _ Wr)), length_app. lia.
    - unfold kind. cbn [xb xa]. rewrite (proj1 (bev_fwds _ _ _ _ _ _ Bv Wr)). reflexivity.
    - assert (Fo : fcl s = false) by (inversion Ab; subst; assumption).
      destruct Cl as [(_ & _ & _ & ->)|(r' & k' & D & _)]; [|discriminate D]. cbn in Lj.
      rewrite !kind_wr; [reflexivity|cbn; lia|]. cbn. rewrite (proj2 (abort_got _ _ _ _ Ab)). lia.
  Qed.

  Lemma kind_run a' H : XRunH a' H -> forall a, In a (map fst H ++ [a']) ->
    lvx 3 a <= lvx 3 a' /\ forall j, j < lvx 3 a -> kind a' j = kind a j.
  Proof.
    induction 1 as [|b a' H0 l HH IH St]; intros a I.
    - destruct I as [<-|[]]. split; [lia|reflexivity].
    - rewrite map_app in I. cbn in I. rewrite <- app_assoc in I. cbn in I.
      apply in_app_or in I as [I|[<-|[<-|[]]]].
      + destruct (IH a (in_or_app _ _ _ (or_introl I))) as (Le & K). pose proof (xlv_mono _ _ _ St 3) as M.
        split; [lia|]. intros j Lj. rewrite (kind_step b H0 l a' j HH St ltac:(lia)). exact (K j Lj).
      + pose proof (xlv_mono _ _ _ St 3) as M. split; [exact M|]. intros j Lj. exact (kind_step _ _ _ _ j HH St Lj).
      + split; [lia|reflexivity].
  Qed.

  Lemma xrunh_prefix a' H : XRunH a' H -> forall hs a l ext, H = hs ++ (a, l) :: ext -> XRunH a hs.
  Proof.
    induction 1 as [|b b' H0 l0 HH IH St]; intros hs a l ext E.
    - destruct hs; discriminate E.
    - induction ext as [|y ext' _] using rev_ind.
      + apply app_inj_tail in E as (-> & E). injection E as -> ->. exact HH.
      + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as (E & _). exact (IH _ _ _ _ E).
  Qed.

  (** Extending an extended run never changes the events already emitted, nor how a resolved request ended. *)
  Theorem es_xtrace_prefix a' hs a l ext : XRunH a' (hs ++ (a, l) :: ext) -> XBd (hs ++ (a, l) :: ext) a' ->
    XRunH a hs /\ exists R, xtrace (hs ++ (a, l) :: ext) a' = xtrace hs a ++ R.
  Proof.
    intros H B. pose proof (xrunh_prefix _ _ H hs a l ext eq_refl) as H'.
    assert (E : map fst (hs ++ (a, l) :: ext) ++ [a'] = map fst hs ++ a :: (map fst ext ++ [a'])).
    { rewrite map_app. cbn. rewrite <- app_assoc. reflexivity. }
    assert (B' : XBd hs a).
    { intros Y I. apply B. rewrite E. apply in_app_or in I as [I|[<-|[]]]; apply in_or_app; [left; exact I|right; left; reflexivity]. }
    split; [exact H'|]. unfold xtrace, xblk.
    rewrite E, blk_app, flat_map_app. eexists. f_equal.
    apply flat_map_ext_in'. intros (k, j) I.
    apply (blk_in _ _ _ _ _ (xrun_lrun a hs H' B')) in I as (Lk & Lj).
    destruct k as [|[|[|[|[|k]]]]]; try reflexivity. cbn [evX].
    assert (Ia : In a (map fst (hs ++ (a, l) :: ext) ++ [a'])) by (rewrite E; apply in_or_app; right; left; reflexivity).
    rewrite (proj2 (kind_run a' _ H a Ia) j Lj). reflexivity.
  Qed.
End XTrace.
