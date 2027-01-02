(** * DELTA-O92 (file OldKept): which older executions are in the latest model

    [TcpLift.lift] brings an execution of [OuterWorld.phist_o] into
    [TcpWorld.lhist] if no program of nginx lingers in it.  nginx lingers after
    each page that it makes for a bad request, so the instances with a refusal
    were not covered.  Here:

    - [tight_all]: nginx, in either role, writes nothing while it lingers.  It
      holds in each execution, by the count of the request ([Tight]);
    - [Untroubled], [Settled]: what is asked instead of [TcpLift.Calm]: at the
      end no client has seen an end and nginx has found no client gone; and a
      body that went on to the end of its connection ended behind the close of
      the origin, with all octets read;
    - [old_kept]: such an execution, with its counts within the limits at the
      end, is one of [CapWorld.chist] ([Kept_in]): the same states, in the same
      order, all at time 0, and no note names a timer.

    What [Kept_in] does not say: that the execution is there when time passes
    between its steps, and why nginx closed a connection; the notes of a close
    have [ReOther].  [OldEnd] looks at both where the instances need it.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryConn TryBook TcpLine TcpWorld TcpFail TcpFacts TcpLift LifeWorld LifeTime LifeEnd LifeOld CapWorld CapTime CapOld.
From IVPair Require CapTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Module CT := IVPair.CapTwo.

(** ** The count of a request *)
Definition b2 (b : bool) : nat := if b then 1 else 0.
(** All of the response was given to the system. *)
Definition Given (n : D.st) : Prop := D.s_out n = [] /\ forall o, D.s_cur n = Some o -> D.o_sent o = true /\ D.o_rest o = [] /\ D.o_more o = false.
Record Busy (n : D.st) : Prop := mkBusy {
  bu_cnt : D.k_end (D.s_ctl n) = false -> D.k_cnt (D.s_ctl n) = b2 (D.k_resp (D.s_ctl n)) + b2 (D.k_open (D.s_ctl n));
  bu_early : (D.k_call (D.s_ctl n) = D.NotCalled \/ exists h, D.k_call (D.s_ctl n) = D.Inside h) -> D.k_open (D.s_ctl n) = false /\ D.k_resp (D.s_ctl n) = true;
  bu_end : D.k_end (D.s_ctl n) = true -> D.k_resp (D.s_ctl n) = false /\ D.k_open (D.s_ctl n) = false;
  bu_ling : D.k_ling (D.s_ctl n) = true -> D.k_end (D.s_ctl n) = true;
  bu_given : D.k_resp (D.s_ctl n) = false -> Given n }.
Definition Tight (n : D.st) : Prop := D.s_ctl n = D.c0 \/ (D.s_cur n <> None /\ Busy n).
Ltac busy := unfold Given in *; cbn [D.s_ctl D.s_cur D.s_out D.k_cnt D.k_call D.k_open D.k_resp D.k_end D.k_ling D.k_gone D.k_disc D.k_read D.o_sent D.o_rest D.o_more D.with_call D.came_back D.ended D.gone D.lingers D.again b2] in *.
Ltac given := intros _; split; [reflexivity|]; intros ? [= <-]; cbn; auto.

Lemma tight_keeps cur nx out g w t k ls E F cur' nx' out' sh g' w' t' ls' E' F' : Tight (D.N cur nx out false g w t k ls E F) -> cur <> None -> cur' <> None ->
  (D.k_resp k = false -> Given (D.N cur nx out false g w t k ls E F) -> Given (D.N cur' nx' out' sh g' w' t' k ls' E' F')) -> Tight (D.N cur' nx' out' sh g' w' t' k ls' E' F').
Proof. intros [T|(_ & [A B C L G])] N N' K; [left; exact T|right]. split; [exact N'|]. busy. split; busy; auto. Qed.
Lemma tight_side cd n n' : D.side cd n n' -> Tight n -> Tight n'.
Proof.
  intros S. destruct S; subst; intros T;
    try (left; reflexivity);
    try (refine (tight_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _); [discriminate|discriminate|]; busy; intros _ (Q1 & Q2); destruct (Q2 _ eq_refl) as (? & ? & ?); cbn in *; try discriminate; try congruence; split; [assumption|]; intros ? [= <-]; cbn; auto; fail).
  - (* handler *) right. split; [discriminate|]. split; busy; auto; discriminate.
  - (* call *) right. split; [discriminate|]. unfold Tight in T; cbn [D.s_ctl] in T; destruct T as [->|(_ & [A B C L G])]; [discriminate|]. busy. destruct (B (or_introl H0)) as (B1 & B2). split; busy; auto.
  - (* 100 *) refine (tight_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _); [discriminate|discriminate|]. busy. intros _ (_ & Q). destruct (Q _ eq_refl) as (Q1 & _). congruence.
  - (* pass *) refine (tight_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _); [discriminate|discriminate|]. busy. intros _ (_ & Q). destruct (Q _ eq_refl) as (_ & Q1 & _). cbn in Q1. apply app_eq_nil in Q1 as (Q1 & _). contradiction.
  - (* send *) refine (tight_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _); [discriminate|discriminate|]. busy. intros _ (Q & _). apply app_eq_nil in Q as (Q & _). contradiction.
  - (* body end *) right. split; [discriminate|]. unfold Tight in T; cbn [D.s_ctl] in T; destruct T as [->|(_ & [A B C L G])]; [destruct H0 as (_ & [(h & Q)|[Q|Q]]); discriminate Q|]. split; busy; auto.
    + intros Q. apply B. destruct (D.k_call k); cbn in Q; destruct Q as [Q|(h0 & Q)]; try discriminate Q; auto.
    + intros Q. destruct (G Q) as (G1 & G2). split; [exact G1|]. intros o [= <-]. exact (G2 _ eq_refl).
  - (* again *) right. split; [discriminate|]. unfold Tight in T; cbn [D.s_ctl] in T; destruct T as [->|(_ & [A B C L G])]; [discriminate H0|]. busy. destruct (B (or_intror (ex_intro _ h H0))) as (B1 & B2). assert (En : D.k_end k = false) by (destruct (D.k_end k); [destruct (C eq_refl); congruence|reflexivity]). specialize (A En). rewrite B1, B2 in A. cbn in A.
    destruct h; split; busy; rewrite ?B1, ?B2, ?En, ?A in *; auto; try discriminate; try (intros [Q|(? & Q)]; discriminate Q).
  - (* gone *) right. split; [discriminate|]. unfold Tight in T; cbn [D.s_ctl] in T; destruct T as [->|(_ & [A B C L G])]; [destruct H0 as (_ & [(h & Q)|[Q|Q]]); discriminate Q|]. split; busy; auto.
    intros Q. apply B. destruct (D.k_call k); cbn in Q; destruct Q as [Q|(h0 & Q)]; try discriminate Q; auto.
  - (* the response is done *) right. split; [discriminate|]. unfold Tight in T; cbn [D.s_ctl] in T; destruct T as [->|(_ & [A B C L G])]; [discriminate H|]. busy. assert (En : D.k_end k = false) by (destruct (D.k_end k); [destruct (C eq_refl); congruence|reflexivity]). specialize (A En). rewrite H in A. cbn in A. unfold D.final.
    destruct (D.k_open k) eqn:Op; rewrite A; cbn; split; busy; rewrite ?En; auto; try discriminate; try given; try (intros [Q|(h & Q)]; [contradiction|destruct (H0 h Q)]); try (rewrite En; discriminate); intros Q; specialize (L Q); congruence.
  - (* the discarder is done *) right. split; [discriminate|]. unfold Tight in T; cbn [D.s_ctl] in T; destruct T as [->|(_ & [A B C L G])]; [discriminate H0|]. busy. assert (En : D.k_end k = false) by (destruct (D.k_end k); [destruct (C eq_refl); congruence|reflexivity]). specialize (A En). rewrite H0 in A. unfold D.final.
    assert (Nc : ~ (D.k_call k = D.NotCalled \/ exists h, D.k_call k = D.Inside h)) by (intros Q; destruct (B Q); congruence).
    destruct (D.k_resp k) eqn:Rs; cbn in A; rewrite A; cbn; split; busy; rewrite ?En, ?Rs; auto; try discriminate; try tauto; try (intros Q; specialize (L Q); congruence).
  - (* lingers *) right. split; [discriminate|]. unfold Tight in T; cbn [D.s_ctl] in T; destruct T as [->|(_ & [A B C L G])]; [discriminate H|]. split; busy; auto.
  - (* shut *) destruct T as [T|(N & [A B C L G])]; [left; exact T|right; split; [exact N|]; split; busy; auto].
Qed.
Lemma tight_chunk cd n n' : NgxChunk.chunk cd n n' -> Tight n -> Tight n'.
Proof.
  intros S. destruct S; subst; intros T; try (left; reflexivity).
  - right. split; [discriminate|]. split; busy; auto; discriminate.
  - refine (tight_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _); [discriminate|discriminate|]. busy. intros _ (Q1 & Q2). split; [exact Q1|]. intros o [= <-]. exact (Q2 _ eq_refl).
  - right. split; [discriminate|]. unfold Tight in T; cbn [D.s_ctl] in T; destruct T as [->|(_ & [A B C L G])]; [discriminate H0|]. busy. destruct (B (or_intror (ex_intro _ h H0))) as (B1 & B2). assert (En : D.k_end k = false) by (destruct (D.k_end k); [destruct (C eq_refl); congruence|reflexivity]). specialize (A En). rewrite B1, B2 in A. cbn in A.
    destruct h; split; busy; rewrite ?B1, ?B2, ?En, ?A in *; auto; try discriminate; try (intros [Q|(? & Q)]; discriminate Q).
  - right. split; [discriminate|]. unfold Tight in T; cbn [D.s_ctl] in T; destruct T as [->|(_ & [A B C L G])]; [destruct H0 as (_ & [(h & Q)|[Q|Q]]); discriminate Q|].
    assert (B' : (D.came_back (D.k_call k) = D.NotCalled \/ exists h, D.came_back (D.k_call k) = D.Inside h) -> D.k_open k = false /\ D.k_resp k = true) by (intros Q; apply B; cbn [D.s_ctl]; destruct (D.k_call k); cbn in Q; destruct Q as [Q|(h0 & Q)]; try discriminate Q; auto).
    assert (G' : D.k_resp k = false -> out = [] /\ sn = true /\ rs = [] /\ mo = false) by (intros Q; destruct (G Q) as (G1 & G2); split; [exact G1|exact (G2 _ eq_refl)]).
    unfold NgxChunk.spoiled. destruct (D.k_disc k); split; busy; auto; intros Q; destruct (G' Q) as (? & ?); split; try assumption; intros o [= <-]; assumption.
Qed.
Lemma tight_last cd n n' : NgxRefuse.last cd n n' -> Tight n'.
Proof. intros S. destruct S; right; (split; [discriminate|]); split; cbn; auto; try discriminate; intros [Q|(? & Q)]; discriminate Q. Qed.
Lemma tight_answer h b u n n' : D.answer h b u n n' -> Tight n -> Tight n'.
Proof. intros S T. destruct S. refine (tight_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _); [discriminate|discriminate|]. intros _ (_ & Q). destruct (Q _ eq_refl) as (Q1 & _). discriminate Q1. Qed.
Lemma tight_answer9 b u n n' : NgxProxyWide.answer9 b u n n' -> Tight n -> Tight n'.
Proof. intros S T. destruct S. refine (tight_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _); [discriminate|discriminate|]. intros _ (_ & Q). destruct (Q _ eq_refl) as (Q1 & _). discriminate Q1. Qed.
Lemma tight_piece x u n n' : X.piece x u n n' -> Tight n -> Tight n'.
Proof. intros S T. destruct S. refine (tight_keeps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _); [discriminate|discriminate|]. intros _ (_ & Q). destruct (Q _ eq_refl) as (_ & _ & Q1). discriminate Q1. Qed.

(** ** Each way that a side of nginx goes on *)
Inductive goes (cd : D.code) (n n' : D.st) : Prop :=
| GoSide : D.side cd n n' -> goes cd n n'
| GoChunk : NgxChunk.chunk cd n n' -> goes cd n n'
| GoLast : NgxRefuse.last cd n n' -> goes cd n n'
| GoAnswer h b u : D.answer h b u n n' -> goes cd n n'
| GoAnswer9 b u : NgxProxyWide.answer9 b u n n' -> goes cd n n'
| GoPiece x u : X.piece x u n n' -> goes cd n n'
| GoDrain a b : n' = NgxProxyWide.drained n a b -> goes cd n n'
| GoNine : NgxProxyWide.nines cd n n' -> goes cd n n'.
Lemma pool_goes cd host p p' : Y.pbody cd host p p' -> X.p_n p' = X.p_n p \/ goes cd (X.p_n p) (X.p_n p').
Proof.
  intros [W _|n' C ->]; [|right; exact (GoChunk _ _ _ C)]. destruct W as [s s' S _|n n' cs sr L N|n cs sr a b C Sh G Lt E|n n' cs sr S|n n' cs sr no x p k ca0 u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f A|n n' cs sr N (m & r & A & _)|n n' cs sr no x p k ca0 u N E (m & r & A & _)|n n' cs sr no x p N (m & r & A & _)]; cbn [X.p_n].
  - destruct (NgxProxyLife.pstep_moves _ _ _ _ S) as [E|[Sd|h b u A|x u Pc]]; [auto|right; exact (GoSide _ _ _ Sd)|right; exact (GoAnswer _ _ _ _ _ _ A)|right; exact (GoPiece _ _ _ _ _ Pc)].
  - right. exact (GoLast _ _ _ L).
  - right. exact (GoDrain _ _ _ a b eq_refl).
  - right. exact (GoNine _ _ _ S).
  - right. exact (GoAnswer9 _ _ _ _ _ A).
  - right. exact (GoAnswer9 _ _ _ _ _ A).
  - right. exact (GoAnswer9 _ _ _ _ _ A).
  - right. exact (GoAnswer9 _ _ _ _ _ A).
Qed.
Lemma origin_goes cd n n' : NB.body_step cd n n' -> goes cd n n'.
Proof.
  intros [[S|L|a b C Sh G Lt Ea ->] _|S]; [|exact (GoLast _ _ _ L)| |exact (GoChunk _ _ _ S)].
  - destruct (NgxRefuse.origin_base _ _ _ S) as [Sd|(h & b & u & A)]; [exact (GoSide _ _ _ Sd)|exact (GoAnswer _ _ _ _ _ _ A)].
  - refine (GoDrain _ _ _ a b _). reflexivity.
Qed.
Lemma tight_goes cd n n' : goes cd n n' -> Tight n -> Tight n'.
Proof.
  intros [S|S|S|h b u S|b u S|x u S|a b ->|S] T; [exact (tight_side _ _ _ S T)|exact (tight_chunk _ _ _ S T)|exact (tight_last _ _ _ S)|exact (tight_answer _ _ _ _ _ S T)|exact (tight_answer9 _ _ _ _ S T)|exact (tight_piece _ _ _ _ S T)| |].
  - destruct T as [T|(N & [A B C L G])]; [left; exact T|right; split; [exact N|split; assumption]].
  - destruct S. right. split; [discriminate|]. split; cbn; auto; try discriminate.
Qed.
(** nginx that lingers writes nothing. *)
Lemma ling_quiet cd n n' : goes cd n n' -> Tight n -> D.k_ling (D.s_ctl n) = true -> D.s_wire n' = D.s_wire n.
Proof.
  intros S T L. destruct T as [T|(N & [A B C L0 G])]; [rewrite T in L; discriminate L|]. destruct (G (proj1 (C (L0 L)))) as (G1 & G2). clear A B C L0 G N.
  destruct S as [S|S|S|h b u S|b u S|x u S|a b ->|S]; try (destruct S; reflexivity); [|reflexivity]. destruct S; try reflexivity; cbn in *.
  - destruct (G2 _ eq_refl) as (Q & _). congruence.
  - apply app_eq_nil in G1 as (Q & _). contradiction.
Qed.
Lemma gone_goes cd n n' : goes cd n n' -> D.k_gone (D.s_ctl n) = true -> D.k_gone (D.s_ctl n') = true.
Proof.
  intros [S|S|S|h b u S|b u S|x u S|a b ->|S]; try (destruct S; cbn; auto; fail).
  - destruct S; subst; cbn; auto; try congruence; try discriminate; [destruct h; auto|unfold D.final; destruct (D.k_cnt k =? 1); auto|unfold D.final; destruct (D.k_cnt k =? 1); auto].
  - destruct S; subst; cbn; auto; try congruence; try discriminate; [destruct h; auto|unfold NgxChunk.spoiled; destruct (D.k_disc k); cbn; auto].
  - exact (fun Q => Q).
Qed.
Lemma tight0 : Tight D.s0. Proof. left. reflexivity. Qed.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Hist_o := (phist_o rd cd1 cd2 hostv).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).
Local Abbreviation Chist ca ph := (chist ca ph rd cd1 cd2 hostv).

Lemma back_goes w w' i : Step w w' -> back w' i = back w i \/ exists cd, goes cd (back w i) (back w' i).
Proof.
  intros [k e ev _ _ _ _|k p' B _ _ _|c u o' _ B _]; [left; destruct i; reflexivity| |]; destruct i as [j|d]; cbn [back]; auto; unfold side_o; cbn [o_px o_or].
  - destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; auto]. rewrite after_at. cbn [q_n]. destruct (pool_goes _ _ _ _ B) as [->|G]; [left; reflexivity|right; exists cd1; exact G].
  - destruct (Nat.eq_dec d c) as [->|N]; [rewrite put_at; right; exists cd2; exact (origin_goes _ _ _ B)|rewrite put_off by exact N; auto].
Qed.
Theorem tight_all h M n i : Hist_o h M -> n <= M -> Tight (back (h n) i).
Proof.
  intros H. induction n as [|n IH]; intros L.
  - destruct (Hist.hi_start _ _ _ _ H) as [_ E2 E3]. destruct i as [k|d]; cbn [back]; unfold side_o; rewrite ?E2, ?E3; exact tight0.
  - specialize (IH ltac:(lia)). destruct (back_goes _ _ i (Hist.hi_step _ _ _ _ H n L)) as [->|(cd & G)]; [exact IH|exact (tight_goes _ _ _ G IH)].
Qed.
Theorem lived_any h M n i : Hist_o h M -> n <= M -> kepts (back (h n) i) <= len (D.s_lives (back (h n) i)).
Proof.
  intros H L. apply CT.lived_kept. induction n as [|n IH].
  - destruct (Hist.hi_start _ _ _ _ H) as [_ E2 E3]. destruct i as [k|d]; cbn [back]; unfold side_o; rewrite ?E2, ?E3; cbn; lia.
  - specialize (IH ltac:(lia)). destruct (Hist.hi_step _ _ _ _ H n L) as [k e ev _ _ _ _|k p' B _ _ _|c u o' _ B _]; destruct i as [j|d]; cbn [back] in *; unfold side_o in *; cbn [o_px o_or] in *; auto.
    + destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; exact IH]. rewrite after_at. cbn [q_n]. destruct (side_client cd1 hostv _ k p' B) as [->|C]; [exact IH|exact (CT.lived_client _ _ _ C IH)].
    + destruct (Nat.eq_dec d c) as [->|N]; [rewrite put_at; exact (CT.lived_client _ _ _ (NB.body_client _ _ _ B) IH)|rewrite put_off by exact N; exact IH].
Qed.

(** ** What is asked *)
Record Untroubled (w : oworld) : Prop := mkUntroubled { un_seen : forall k, seen (o_ev w k) = EOpen; un_gone : forall i, D.k_gone (D.s_ctl (back w i)) = false }.
Lemma untroubled_step w w' : Step w w' -> Untroubled w' -> Untroubled w.
Proof.
  intros S [A B]. split.
  - intros k. specialize (A k). destruct S as [j e ev Cn _ E O|j p' _ _ _ _|c u o' _ _ _]; cbn [o_ev] in A; auto. destruct (Nat.eq_dec k j) as [->|N]; [|now rewrite O in A by exact N]. rewrite E, seen_snoc in A. destruct e; cbn [saw_ev Can] in *; auto. apply Cn.
  - intros i. specialize (B i). destruct (D.k_gone (D.s_ctl (back w i))) eqn:G; [|reflexivity]. destruct (back_goes _ _ i S) as [Q|(cd & Q)]; [congruence|]. rewrite (gone_goes _ _ _ Q G) in B. discriminate B.
Qed.
Lemma untroubled_back h M n : Hist_o h M -> Untroubled (h M) -> n <= M -> Untroubled (h n).
Proof.
  intros H U L. remember (M - n) as d eqn:E. revert n L E. induction d as [|d IH]; intros n L E; [assert (n = M) as -> by lia; exact U|]. apply (untroubled_step _ (h (S n)) (Hist.hi_step _ _ _ _ H n ltac:(lia))). apply IH; lia.
Qed.
(** A body up to the end of the connection ended behind the close of the
    origin. *)
Definition Settled (h : nat -> oworld) (M : nat) : Prop := forall n k c, n < M -> Body_ends (h n) (h (S n)) k c ->
  (forall x f0 co cl, tx_of (h n) k = Some x -> X.t_ph x = X.TBody c f0 co cl -> f0 = X.FEnd) /\ quit (h n) (Up c) Back = true /\ quit (h n) (Up c) Front = false /\ took (h n) (Up c) Front = wrote (h n) (Up c) Back.
Lemma over_step w w' c u : brun cd1 (zs hostv) (o_px w) -> Step w w' -> con_o w c = Some u -> Over u -> exists u', con_o w' c = Some u' /\ Over u'.
Proof.
  intros R S U Ov. destruct S as [j e ev _ _ _ _|j p' S Al _ _|d v o' _ _ _]; try (exists u; split; assumption). unfold con_o in *. cbn [o_px after m_cs].
  destruct (fine_at cd1 hostv w j c (pool_fine _ _ _ R) R) as [(k & Nk & T)|F]; [destruct (Al _ _ Nk T) as (E & _); exists u; split; [congruence|exact Ov]|]. exact (over_stays _ _ _ _ c u S F U Ov).
Qed.
Lemma body_over w w' k c : brun cd1 (zs hostv) (o_px w) -> Step w w' -> Body_ends w w' k c -> exists u, con_o w' c = Some u /\ Over u.
Proof.
  intros R S (En & F & x & f0 & co & cl & E & Ph). destruct (ends_who _ _ _ _ _ _ _ _ S En) as (p' & P & Ew & T' & Aa). assert (T : X.tx_on (tx_of w k) = Some c) by exact (proj1 En).
  assert (Fa : FineAt (as_one (o_px w) k) c) by (apply (pool_fine _ _ _ R); intros j Nj Tj; apply Nj; exact (body_single _ _ _ R _ _ _ Tj T)).
  rewrite Ew in F. cbn [o_px] in F. rewrite Aa in F. destruct (done_over _ _ _ _ c x f0 co cl P Fa E Ph T' F) as (u & U & Ov). exists u. split; [rewrite Ew; exact U|exact Ov].
Qed.
Lemma over_on h M n m c u : Hist_o h M -> n <= m -> m <= M -> con_o (h n) c = Some u -> Over u -> exists u', con_o (h m) c = Some u' /\ Over u'.
Proof.
  intros H L Lm U Ov. induction L as [|m L IH]; [eauto|]. destruct (IH ltac:(lia)) as (v & V & Vo). exact (over_step _ _ _ _ (pool_run _ _ _ _ _ _ m H ltac:(lia)) (Hist.hi_step _ _ _ _ H m ltac:(lia)) V Vo).
Qed.
(** No connection that nginx closed has a whole last response: then there was
    no such body. *)
Lemma none_settled h M : Hist_o h M -> (forall c u, con_o (h M) c = Some u -> ~ Over u) -> Settled h M.
Proof.
  intros H N n k c L B. exfalso. destruct (body_over _ _ _ _ (pool_run _ _ _ _ _ _ n H ltac:(lia)) (Hist.hi_step _ _ _ _ H n L) B) as (u & U & Ov). destruct (over_on _ _ (S n) M c u H L (le_n M) U Ov) as (v & V & Vo). exact (N c v V Vo).
Qed.
Lemma wrote_or_quit w w' i s : (forall i, Tight (back w i)) -> Step w w' -> wrote w' i s = wrote w i s \/ quit w i s = false.
Proof.
  intros B S. destruct (quit w i s) eqn:Q; [left|auto]. destruct S as [j e ev C _ E O|j p' S _ _ _|c u o' _ S _]; destruct i as [k|d], s; cbn [wrote quit] in *; unfold con_o, side_o in *; cbn [o_ev o_px o_or] in *; auto.
  - destruct (Nat.eq_dec k j) as [->|N]; [|now rewrite O by exact N]. rewrite E, sent_snoc. destruct e; cbn [sent_ev Can] in *; rewrite ?app_nil_r; auto. congruence.
  - destruct (Nat.eq_dec k j) as [->|N]; [|now rewrite after_off by exact N]. rewrite after_at. cbn [q_n]. f_equal. unfold no_more in Q. apply orb_true_iff in Q as [Q|Q]; [refine (pool_shut _ _ _ _ S _); exact Q|].
    destruct (pool_goes _ _ _ _ S) as [->|G]; [reflexivity|]. exact (ling_quiet _ _ _ G (B (Dn j)) Q).
  - cbn [after m_cs]. destruct (nth_error (m_cs (o_px w)) d) as [u|] eqn:U; [|discriminate Q]. apply negb_true_iff in Q. destruct (pool_closed _ _ _ _ _ _ S U Q) as (u' & -> & _ & -> & _). reflexivity.
  - destruct (Nat.eq_dec d c) as [->|N]; [|now rewrite put_off by exact N]. rewrite put_at. f_equal. unfold no_more in Q. apply orb_true_iff in Q as [Q|Q]; [exact (origin_shut _ _ _ S Q)|]. exact (ling_quiet _ _ _ (origin_goes _ _ _ S) (B (Up c)) Q).
Qed.
Lemma mild_at h M n : Hist_o h M -> Untroubled (h M) -> Settled h M -> n < M -> Mild (h n) (h (S n)).
Proof.
  intros H U St L. destruct (untroubled_back h M n H U ltac:(lia)) as [A _]. destruct (untroubled_back h M (S n) H U L) as [A' B']. split.
  - intros k. now rewrite A', A.
  - intros i _. apply B'.
  - intros i s. apply wrote_or_quit; [intros j; exact (tight_all h M n j H ltac:(lia))|exact (Hist.hi_step _ _ _ _ H n L)].
  - intros k c. exact (St n k c L).
Qed.

(** ** In the latest model *)
Definition Bare (L : list note) : Prop := Forall (fun x => timed x = false) L.
Theorem mild_lift h M : Hist_o h M -> Untroubled (h M) -> Settled h M -> exists g N f, Lhist g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ forall n, n <= M -> l_w (g (f n)) = h n /\ (forall k, l_saw (g (f n)) k = false) /\ Bare (l_log (g (f n))) /\ Clean (g (f n)).
Proof.
  intros H U Se. set (l0 := LW (h 0) (fun _ _ => Dir 0 false None) (fun _ => false) (fun _ => false) (fun _ => false) []).
  assert (I0 : lstart l0) by (split; auto; exact (Hist.hi_start _ _ _ _ H)).
  destruct (follow Lstep (fun w l => l_w l = w /\ Clean l /\ (forall k, l_saw l k = false) /\ Bare (l_log l)) h M l0) as (g & N & f & G0 & G & Fm & Mo & A).
  - split; [reflexivity|]. split; [split; [exact (fit_start _ I0)|intros i s T; contradiction T; reflexivity|discriminate]|split; [reflexivity|constructor]].
  - intros n l L (E & Cl & Sa & Nf). destruct (mild_step rd cd1 cd2 hostv l (h (S n)) Cl) as (l' & St & E' & Cl' & Sa' & _ & _ & _ & _ & (Nn & Lg & Un)); rewrite ?E.
    + exact (took_wrote _ _ _ _ _ _ n H ltac:(lia)).
    + exact (pool_run _ _ _ _ _ _ n H ltac:(lia)).
    + exact (mild_at h M n H U Se L).
    + exact (Hist.hi_step _ _ _ _ H n L).
    + intros k Sk. rewrite Sa in Sk. discriminate Sk.
    + exists l'. split; [exact St|]. split; [exact E'|]. split; [exact Cl'|]. split; [intros k; now rewrite Sa'|]. rewrite Lg. apply Forall_app. split; [exact Nf|]. revert Un. apply Forall_impl. intros [c j k0 m x [[y|t| |]|]|i [|t| |]]; cbn; tauto.
  - exists g, N, f. split; [split; [rewrite G0; exact I0|exact G]|]. split; [exact Fm|]. split; [exact Mo|]. intros n L. destruct (A n L) as (Q1 & Q4 & Q2 & Q3). auto.
Qed.

(** [h] is in the latest model, with the limits [ca]: moment by moment the same
    states, no time passes, and no timer is named. *)
Definition Kept_in (ca : caps) (ph : nat) (h : nat -> oworld) (M : nat) : Prop := exists g N f, Chist ca ph g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\
  forall n, n <= M -> t_w (r_t (g (f n))) = h n /\ At0 (r_t (g (f n))) /\ Bare (l_log (t_l (r_t (g (f n))))).
Theorem old_kept ca ph h M : Hist_o h M -> Untroubled (h M) -> Settled h M -> Ends_few ca (h M) -> 0 < cp_req ca -> 0 < cu_req ca -> 5 <= c_drain ca -> Kept_in ca ph h M.
Proof.
  intros H U Se [F1 F2 F3] One Two L5. destruct (mild_lift h M H U Se) as (g & N & f & G & Fm & Mo & A). destruct (A M (le_n M)) as (EM & _). rewrite Fm in EM.
  destruct (old_enters ca ph rd cd1 cd2 hostv One Two g N G) as (c & K & f' & Cc & Fk & Mk & B); rewrite ?EM; try assumption.
  exists c, K, (fun n => f' (f n)). split; [exact Cc|]. split; [now rewrite Fm|]. split.
  { intros i j Lij Lj. apply Mk; [exact (Mo _ _ Lij Lj)|rewrite <- Fm; exact (Mo _ _ Lj (le_n M))]. }
  intros n L. destruct (A n L) as (En & _ & Bn & _). destruct (B (f n) ltac:(rewrite <- Fm; exact (Mo _ _ L (le_n M)))) as (Et & _ & Z). split; [unfold t_w; rewrite Et; exact En|]. split; [exact Z|]. rewrite Et. cbn [with_log l_log]. apply Forall_map. revert Bn. apply Forall_impl. intros x _. apply plain_untimed.
Qed.
(** With the defaults: at most 999 requests on each connection. *)
Corollary kept_default ph h M : Hist_o h M -> Untroubled (h M) -> Settled h M -> (forall i, len (D.s_lives (back (h M) i)) < 999) -> (forall d, asks (h M) d < 1000) -> len (m_cs (o_px (h M))) <= 32 -> Kept_in dcaps ph h M.
Proof.
  intros H U Se F1 F2 F3. apply old_kept; try assumption; try (cbn [dcaps cp_req cu_req c_drain]; lia). split; [|intros d; left; exact (F2 d)|exact F3]. intros i. left. pose proof (lived_any h M M i H (le_n M)). specialize (F1 i). cbn [dcaps cp_req]. lia.
Qed.
End WORLD.
